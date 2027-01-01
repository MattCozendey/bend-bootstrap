import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Theory/impl.bend as Th
import ../../Compiler/Names/impl.bend as Nm
import ../../solver_contract/spec.bend as Contract
import ../spec.bend as D
import ./impl.bend as C
import ./laws.bend as L
import ./solver_laws.bend as Sl
import ./rest.bend as Y
import ./shelf.bend as Sh
import ./ones.bend as O
import ./small.bend as Q
import ./write.bend as Wr
import ../../Shared/ctrl.bend as Ct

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

# What a run asks the core about: p, all that the defs of the names asked rest on. The core gets all of p, but it is not
# asked for the defs old: it accepted them before. step: how often the sizes of the core grew, since it
# gave up with less. The larger ones are asked for all of p. choices: the bodies of the holes in p. fit: each of these holes is there once, and
# the number of the defs is a U32
type Job is Data:
  Job{asked: List<&2, List<&2, Word(8n)>>, p: Part, old: Part, step: Nat, choices: List<&2, Sl.Choice>, fit: Bool}

# A run in which the core did not accept each def that it was asked for. why: the defs that it did not accept. sure: it
# accepted all others
type Failed is Data:
  Failed{j: Job, why: List<&2, Why>, sure: Bool}

# left: how many units of fuel are not paid, of which there is always one
type Run is Data:
  Run{j: Job, left: Nat}

# What the runs told of the defs ks. clear: they are proven, and else the hints say why not. To work it out, a look at all
# that the defs rest on is needed, so it is kept until the next run
type Glance is Data:
  Glance{ks: List<&2, List<&2, Word(8n)>>, clear: Bool, hints: List<&2, Sl.Hint>}

# All that is known in one world. x: the book with the bodies of the world, on a shelf. parts: each one has all that its
# defs name, and the core accepted these defs. ones: the defs that it accepted in a small book
type Tried is Data:
  Tried{world: List<&2, Bk.Term>, x: Sh.Shelf, parts: List<&2, Part>, ones: Nm.Trie<O.One>, fails: List<&2, Failed>, runs: List<&2, Run>, glances: Nm.Trie<Glance>}

# Bodies for some holes, which the core did not get yet. goals: new defs that they name, whose bodies are still to find.
# step: as in Job
type Try is Data:
  Try{choices: List<&2, Sl.Choice>, goals: List<&2, Bk.Def>, step: Nat}

# The best that some bodies did. n: how many defs of all that the question rests on the core did not accept. hint: a
# partial result, when these are the goals only
type Best is Data:
  Best{n: U32, hint: Maybe<&2, Sl.Hint>}

# The search for the bodies of the holes that the names ks rest on (./turns.bend).
# filled: the bodies that stay: the core accepted each one with the open holes as heads. Bodies that come later win over
# them. n: how many turns the proposer had with them. m: how many it had with no body
# left: what is to be tried. hints: what the core said of the bodies that it refused. paid: the units that are paid for
# the next step. stay: what filled did. split: the same for the best bodies with new goals
type Turn is Data:
  Turn{
    ks: List<&2, List<&2, Word(8n)>>, filled: List<&2, Sl.Choice>, n: U32, m: U32, left: List<&2, Try>, hints: List<&2, Sl.Hint>, paid: U32,
    stay: Best, split: Best}

# names: the names of the defs of the instance, each with whether two defs have it. bad: a hint for each def that names
# one that is not there or is there twice. whole: each hole has a def. over: the names that rest on a hole. They are
# worked out once, so that no question has to look at all that it rests on for this.
# t: the world of the bodies that the book has for its holes. more: other worlds
type Compiled is Data:
  Compiled{i: D.Instance, names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, whole: Bool, over: Nm.Trie<Bool>, t: Tried, more: List<&2, Tried>, turns: List<&2, Turn>}

# the answer to one question. told: the bodies, when the limits allow a witness
type Say is Data:
  Say.found{told: Maybe<&2, List<&2, Bk.Term>>}
  Say.unknown{hints: List<&2, Sl.Hint>}

# the answers to the questions from the position from on
type Page is Data:
  Page{from: Nat, says: List<&2, Say>}

# left: the questions from the position next on. again: each question had an answer
type Session is Data:
  Session{c: Compiled, batch: List<&2, D.Question>, left: List<&2, D.Question>, next: Nat, again: Bool}

# The core that stays with a compiled instance: it got the whole book of the world that the book gives, once, and a run
# with no choices asks it for each of its defs. at: the index of each name there. none: there is no such core yet
type Stay is Type:
  Stay.none{}
  Stay.kept{core: C.Core, at: Nm.Trie<U32>}

# Parts of a book
# ---------------

def Marks.of(ks: List<&2, List<&2, Word(8n)>>) -> Nm.Trie<Bool>:
  match ks:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{k, rest}:
      Y.Marks.put(k, Marks.of(rest))

# the defs of the book that the part has
def Part.book(p: Part, x: Sh.Shelf) -> List<&2, Bk.Def>:
  match p:
    case Part{ks, s}:
      Sh.Shelf.take(x, ks, s)

def Part.of(+ks: List<&2, List<&2, Word(8n)>>) -> Part:
  Part{ks, Marks.of(ks)}

def Part.size(p: Part) -> Nat:
  match p:
    case Part{ks, _}:
      List.length(&2, List<&2, Word(8n)>, ks)

def Part.ks(p: Part) -> List<&2, List<&2, Word(8n)>>:
  match p:
    case Part{ks, _}:
      ks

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
def Names.part(+ks: List<&2, List<&2, Word(8n)>>, +x: Sh.Shelf) -> Part:
  Part.seen(Y.Index.reach(Sh.Shelf.x(x), ks), u => Part.of(Y.Rest.names(Sh.Shelf.defs(x), Marks.of(ks))))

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
  Ask.open{at: D.Position, tag: Contract.Tag}
  Ask.goals{ks: List<&2, List<&2, Word(8n)>>}

# a tag with no way yet (Sl.Tag.Hard)
def Tag.is_hard(at: D.Position, tag: Contract.Tag) -> Bool:
  match at tag:
    case D.Position{_, D.Claim.Proven{}} Contract.Break{}:
      True{}
    case D.Position{_, D.Claim.True{}} Contract.Obey{}:
      True{}
    case D.Position{_, D.Claim.True{}} Contract.Break{}:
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

def Asked.longest(asked: List<&2, D.Asked>) -> Nat:
  match asked:
    case Nil{}:
      0n
    case Con{D.Asked{D.Position{k, _}, _}, rest}:
      Name.longer(k, Asked.longest(rest))

def Name.of(n: Nat) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Nil{}
    case 1n+m:
      Con{Sd.Byte.from_u32(120), Name.of(m)}

# a position that the question does not name: its name is longer than each one of the question
def Asked.other(asked: List<&2, D.Asked>) -> D.Position:
  D.Position{Name.of(1n+Asked.longest(asked)), D.Claim.True{}}

def Ask.if(hard: Bool, at: D.Position, tag: Contract.Tag, rest: Ask) -> Ask:
  match hard:
    case True{}:
      Ask.open{at, tag}
    case False{}:
      rest

def Ask.goal(p: D.Position, tag: Contract.Tag, rest: Ask) -> Ask:
  match p tag rest:
    case D.Position{k, D.Claim.Proven{}} Contract.Obey{} Ask.goals{ks}:
      Ask.goals{Con{k, ks}}
    case _ _ rest:
      rest

# the tag of a position that the question names twice is the first one: so a tag that looks hard is read again
def Hard.again(looks: Bool, +at: D.Position, +q: D.Question, rest: Ask) -> Ask:
  match looks:
    case True{}:
      +tag = D.tag(q, at)
      Ask.if(Tag.is_hard(at, tag), at, tag, rest)
    case False{}:
      rest

def Asked.ask(asked: List<&2, D.Asked>, +q: D.Question) -> Ask:
  match asked:
    case Nil{}:
      Ask.goals{Nil{}}
    case Con{D.Asked{+p, +t}, rest}:
      Hard.again(Tag.is_hard(p, t), p, q, Ask.goal(p, t, Asked.ask(rest, q)))

def Name.missing(m: Maybe<&2, Bool>, k: List<&2, Word(8n)>, rest: Maybe<&2, Misnamed>) -> Maybe<&2, Misnamed>:
  match m:
    case Some{_}:
      rest
    case None{}:
      Some{Misnamed{False{}, k}}

# the first one that the question names and that no def of the book has
def Asked.bad(asked: List<&2, D.Asked>, +names: Nm.Trie<Bool>) -> Maybe<&2, Misnamed>:
  match asked:
    case Nil{}:
      None{}
    case Con{D.Asked{D.Position{+k, _}, _}, rest}:
      Name.missing(Nm.Trie.get(Bool, k, names), k, Asked.bad(rest, names))

def Ask.rest(m: Maybe<&2, Misnamed>, +asked: List<&2, D.Asked>, rest: Contract.Tag) -> Ask:
  match m rest:
    case Some{m} _:
      Ask.bad{m}
    case None{} Contract.Ignore{}:
      Asked.ask(asked, D.Question{asked, Contract.Ignore{}})
    case None{} tag:
      Ask.open{Asked.other(asked), tag}

def Question.ask(q: D.Question, names: Nm.Trie<Bool>) -> Ask:
  match q:
    case D.Question{+asked, rest}:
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

# each def of the names is proven by itself: a part has it, or it has a 1 that stands (of a small book, or of the core that stays)
def Known.all(ks: List<&2, List<&2, Word(8n)>>, +ps: List<&2, Part>, +ones: Nm.Trie<O.One>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{+k, rest}:
      Bool.and(Bool.or(Parts.has(ps, k), O.Ones.has(ones, k)), Known.all(rest, ps, ones))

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

# the core that stays serves a run with no choices and the first sizes: its book is the one of all such runs.
# It asks for one def at a time, so the core of such a run did not decide on all defs at once
def Job.stays(j: Job) -> Bool:
  match j:
    case Job{_, _, _, step, choices, _}:
      Bool.and(Nat.is_eq(step, 0n), Bool.not(Choices.any(choices)))

# one of the names is in the part
def Part.meets(p: Part, ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match p:
    case Part{_, s}:
      Y.Names.meet(ks, s)

# The run is for these names, or it is one of a larger part that serves them too. A hint names all holes of the part, so
# a question that rests on no hole is not served by a part with holes
def Job.serves(j: Job, +ks: List<&2, List<&2, Word(8n)>>, c: Part, +open: List<&2, List<&2, Word(8n)>>) -> Bool:
  match j:
    case Job{asked, p, _, _, +choices, fit}:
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
    case Failed{Job{_, p, _, _, _, _}, why, sure}:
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

def Job.asked(j: Job) -> List<&2, List<&2, Word(8n)>>:
  match j:
    case Job{asked, _, _, _, _, _}:
      asked

def Job.old(j: Job) -> Part:
  match j:
    case Job{_, _, old, _, _, _}:
      old

# there is no def
def Part.is_empty(p: Part) -> Bool:
  match p:
    case Part{Nil{}, _}:
      True{}
    case Part{Con{_, _}, _}:
      False{}

# The core decided on each def of c when it was asked for all defs at once, or it had the largest sizes. When c has a hole, one refused def is
# enough: this world is no answer then, and what the others say changes with the body of the hole
def Failed.is_last(f: Failed, ks: List<&2, List<&2, Word(8n)>>, +c: Part, +open: List<&2, List<&2, Word(8n)>>) -> Bool:
  match f:
    case Failed{Job{+asked, +p, +old, +step, +choices, +fit}, +why, sure}:
      +all = Bool.and(Part.is_empty(old), Bool.not(Job.stays(Job{asked, p, old, step, choices, fit})))
      Bool.and(Job.serves(Job{asked, p, old, step, choices, fit}, ks, c, open), Bool.or(Nat.is_le(2n, step), Bool.or(Bool.and(sure, Bool.and(all, Bool.not(Whys.gave_up(why, Part.s(c))))), Bool.and(Part.meets(c, open), Whys.refuse(why, Part.s(c))))))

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
def Goals.put(ok: Bool, i: D.Instance, rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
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
    case Sl.Hint.headed{_, _, k, _}:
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
    case Sl.Hint.headed{_, _, _, _}:
      True{}
    case _:
      False{}

def Hint.said(h: Sl.Hint) -> List<&2, Word(8n)>:
  match h:
    case Sl.Hint.refused{_, k, b}:
      Con{b, k}
    case Sl.Hint.gave_up{_, k, b}:
      Con{b, k}
    case Sl.Hint.headed{_, _, k, b}:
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
    case Failed{Job{+asked, +p, +old, +step, +choices, +fit}, why, _}:
      Failed.hints.if(Bool.and(Bool.or(fit, Bool.not(Choices.any(choices))), Job.serves(Job{asked, p, old, step, choices, fit}, ks, c, open)), choices, why, c)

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

def Names.known.if(known: Bool, k: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match known:
    case True{}:
      Con{k, rest}
    case False{}:
      rest

# the names that a part has, or that have a 1 of their own
def Names.known(ks: List<&2, List<&2, Word(8n)>>, +ps: List<&2, Part>, +ones: Nm.Trie<O.One>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Names.known.if(Bool.or(Parts.has(ps, k), O.Ones.has(ones, k)), k, Names.known(rest, ps, ones))

# What the core does not have to be asked for. Larger sizes come after a run that failed, and are asked for all
def Part.known(step: Nat, ps: List<&2, Part>, ones: Nm.Trie<O.One>, p: Part) -> Part:
  match step p:
    case 0n Part{ks, _}:
      Part.of(Names.known(ks, ps, ones))
    case _ _:
      Part{Nil{}, Nm.Trie.empty{}}

def Job.with(asked: List<&2, List<&2, Word(8n)>>, old: Part, step: Nat, p: Part, +ds: List<&2, Bk.Def>, +open: List<&2, List<&2, Word(8n)>>) -> Job:
  +choices = Choices.of(ds, open)
  Job{asked, p, old, step, choices, Bool.and(Index.fits(List.length(&2, Bk.Def, ds)), Sl.Choices.fit(choices, open, Sl.Defs.names(ds)))}

# the run for just these names. ps, ones: what the core accepted
def Job.of(+asked: List<&2, List<&2, Word(8n)>>, +step: Nat, i: D.Instance, +x: Sh.Shelf, ps: List<&2, Part>, ones: Nm.Trie<O.One>) -> Job:
  +p = Names.part(asked, x)
  Job.with(asked, Part.known(step, ps, ones, p), step, p, Part.book(p, x), Sl.Instance.open(i))

def Job.p(j: Job) -> Part:
  match j:
    case Job{_, p, _, _, _, _}:
      p

# One unit for each def that the core is asked for: the ones of p that are not in old
def Part.units(p: Part, old: Part) -> U32:
  U32.from_nat(Nat.sub(Part.size(p), Part.size(old)))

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
    case Job{_, p, old, step, _, _}:
      U32.to_nat(U32.add(Step.units(step), Part.units(p, old)))

def Run.of(+j: Job) -> Run:
  Run{j, Job.units(j)}

def Left.units(left: Nat) -> U32:
  match left:
    case 0n:
      1
    case 1n+l:
      U32.from_nat(1n+l)

# the run serves the names, with the largest sizes when these are wanted
# A run of the core that stays asks for its own names only, so it serves no others
def Run.serves(r: Run, step: Nat, +ks: List<&2, List<&2, Word(8n)>>, c: Part, open: List<&2, List<&2, Word(8n)>>) -> Bool:
  match r:
    case Run{Job{+asked, +p, +old, +b, +choices, +fit}, _}:
      +j : Job = Job{asked, p, old, b, choices, fit}
      Bool.and(Nat.is_le(step, b), Bool.and(Job.serves(j, ks, c, open), Bool.or(Bool.not(Job.stays(j)), Names.same(asked, ks))))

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

# a run, and the ones that wait
type Taken is Data:
  Taken{r: Run, runs: List<&2, Run>}

def Taken.r(x: Taken) -> Run:
  match x:
    case Taken{r, _}:
      r

def Taken.if(less: Bool, r: Run, rest: List<&2, Run>, x: Taken) -> Taken:
  match less x:
    case True{} _:
      Taken{r, rest}
    case False{} Taken{s, more}:
      Taken{s, Con{r, more}}

# The run with the least left (Runs.least), or else a new one. The others keep their order, so a run that is paid in two
# parts leaves the same as one that is paid at once
def Runs.take(runs: List<&2, Run>, +step: Nat, +ks: List<&2, List<&2, Word(8n)>>, +c: Part, +open: List<&2, List<&2, Word(8n)>>, new: Run) -> Taken:
  match runs:
    case Nil{}:
      Taken{new, Nil{}}
    case Con{+r, +rest}:
      +x = Runs.take(rest, step, ks, c, open, new)
      Taken.if(Run.is_less(r, step, ks, c, open, Run.left(Taken.r(x))), r, rest, x)

def Name.first(ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match ks:
    case Con{k, _}:
      k
    case Nil{}:
      Nil{}

def Fuel.if(told: Bool, hs: List<&2, Sl.Hint>, limit: Unit -> List<&2, Sl.Hint>, fuel: Unit -> Sl.Hint) -> List<&2, Sl.Hint>:
  match told hs:
    case True{} Con{h, rest}:
      Con{h, rest}
    case True{} Nil{}:
      limit(Unit{})
    case False{} hs:
      Con{fuel(Unit{}), hs}

# When the runs gave no letter to tell of, the defs are too many for the core. `?` is its letter for a limit, and it says
# this of the first one
def Limit.hints(ds: List<&2, Bk.Def>, +open: List<&2, List<&2, Word(8n)>>) -> List<&2, Sl.Hint>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      [Sl.Hint.gave_up{Choices.of(Con{Bk.Def{k, T, v, o}, rest}, open), k, Sd.Byte.from_u32(63)}]

# Why the defs are not all proven: what is known, and, when no run tells of them, what a run costs
def Tried.hints(t: Tried, +open: List<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, +ks: List<&2, List<&2, Word(8n)>>, +c: Part) -> List<&2, Sl.Hint>:
  match t:
    case Tried{_, x, ps, ones, +fs, runs, _}:
      Fuel.if(Fails.told(fs, ks, c, open), Names.hints(ks, names, bad, fs, c, open), u => Limit.hints(Part.book(c, x), open),
        u => Sl.Hint.fuel{Name.first(ks), Left.units(Runs.least(runs, 0n, ks, c, open, U32.to_nat(Part.units(c, Part.known(0n, ps, ones, c)))))})

# Answers
# -------

def Tried.world(t: Tried) -> List<&2, Bk.Term>:
  match t:
    case Tried{world, _, _, _, _, _, _}:
      world

def Tried.x(t: Tried) -> Sh.Shelf:
  match t:
    case Tried{_, x, _, _, _, _, _}:
      x

def Tried.parts(t: Tried) -> List<&2, Part>:
  match t:
    case Tried{_, _, parts, _, _, _, _}:
      parts

def Tried.ones(t: Tried) -> Nm.Trie<O.One>:
  match t:
    case Tried{_, _, _, ones, _, _, _}:
      ones

def Tried.fails(t: Tried) -> List<&2, Failed>:
  match t:
    case Tried{_, _, _, _, fails, _, _}:
      fails

def Told.of(room: Bool, world: List<&2, Bk.Term>) -> Maybe<&2, List<&2, Bk.Term>>:
  match room:
    case True{}:
      Some{world}
    case False{}:
      None{}

# the world with the bodies of the choices, and else its own
def World.with(open: List<&2, List<&2, Word(8n)>>, world: List<&2, Bk.Term>, +cs: List<&2, Sl.Choice>) -> List<&2, Bk.Term>:
  match open world:
    case Con{+k, open} Con{v, world}:
      Con{Sh.Choice.get(cs, k, v), World.with(open, world, cs)}
    case _ _:
      Nil{}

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

# The instance with the bodies of the choices, and with the new defs. Its open defs are the holes that are left and the
# new ones
def Instance.with(i: D.Instance, +cs: List<&2, Sl.Choice>, +new: List<&2, Sh.New>) -> D.Instance:
  match i:
    case D.Instance{ds, open}:
      D.Instance{Sh.Defs.with(ds, cs, new), List.append(&2, List<&2, Word(8n)>, Names.left(open, Sh.Choices.names(cs)), Sh.News.names(new))}

def Best.put(b: Best, rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match b:
    case Best{_, Some{h}}:
      Con{h, rest}
    case Best{_, None{}}:
      rest

def Turn.hints.if(is_it: Bool, hints: Unit -> List<&2, Sl.Hint>, more: Unit -> List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match is_it:
    case True{}:
      hints(Unit{})
    case False{}:
      more(Unit{})

# what the search knows of the question: the partial results, and what was refused
def Turns.hints(ts: List<&2, Turn>, +ks: List<&2, List<&2, Word(8n)>>, +rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match ts:
    case Nil{}:
      rest
    case Con{Turn{js, _, _, _, _, hints, _, stay, split}, more}:
      Turn.hints.if(Names.same(js, ks), u => Best.put(stay, Best.put(split, List.append(&2, Sl.Hint, hints, rest))), v => Turns.hints(more, ks, rest))

def Say.if(by: Bool, room: Bool, world: List<&2, Bk.Term>, rest: Unit -> Say) -> Say:
  match by:
    case True{}:
      Say.found{Told.of(room, world)}
    case False{}:
      rest(Unit{})

# in the world, the defs of the names are all proven
def Tried.has(t: Tried, +ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match t:
    case Tried{_, x, ps, os, fs, _, _}:
      Bool.or(Known.all(ks, ps, os), Fails.clear(fs, ks, Names.part(ks, x)))

# the first of the worlds in which the defs of the names are all proven. room: the limits allow a witness
def Tried.say(ts: List<&2, Tried>, +ks: List<&2, List<&2, Word(8n)>>, +room: Bool, rest: Unit -> Say) -> Say:
  match ts:
    case Nil{}:
      rest(Unit{})
    case Con{+t, more}:
      Say.if(Tried.has(t, ks), room, Tried.world(t), u => Tried.say(more, ks, room, rest))

# a key for the names. Other names can have it too
def Names.key(ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      List.append(&2, Word(8n), k, Names.key(rest))

def Glance.if(clear: Bool, ks: List<&2, List<&2, Word(8n)>>, hints: Unit -> List<&2, Sl.Hint>) -> Glance:
  match clear:
    case True{}:
      Glance{ks, True{}, Nil{}}
    case False{}:
      Glance{ks, False{}, hints(Unit{})}

# c: all that the names rest on
def Glance.with(+t: Tried, open: List<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, +ks: List<&2, List<&2, Word(8n)>>, +c: Part) -> Glance:
  Glance.if(Fails.clear(Tried.fails(t), ks, c), ks, u => Tried.hints(t, open, names, bad, ks, c))

def Glance.of(+t: Tried, open: List<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, +ks: List<&2, List<&2, Word(8n)>>) -> Glance:
  Glance.with(t, open, names, bad, ks, Names.part(ks, Tried.x(t)))

def Glance.pick(same: Bool, k: Glance, new: Unit -> Glance) -> Glance:
  match same:
    case True{}:
      k
    case False{}:
      new(Unit{})

def Glance.or(m: Maybe<&2, Glance>, ks: List<&2, List<&2, Word(8n)>>, new: Unit -> Glance) -> Glance:
  match m:
    case Some{Glance{+js, clear, hints}}:
      Glance.pick(Names.same(js, ks), Glance{js, clear, hints}, new)
    case None{}:
      new(Unit{})

def Tried.glances(t: Tried) -> Nm.Trie<Glance>:
  match t:
    case Tried{_, _, _, _, _, _, glances}:
      glances

# the look that is kept, or else a new one
def Glance.get(+t: Tried, open: List<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, +ks: List<&2, List<&2, Word(8n)>>) -> Glance:
  Glance.or(Nm.Trie.get(Glance, Names.key(ks), Tried.glances(t)), ks, u => Glance.of(t, open, names, bad, ks))

def Goals.say(k: Glance, +i: D.Instance, names: Nm.Trie<Bool>, whole: Bool, world: List<&2, Bk.Term>, more: List<&2, Tried>, turns: List<&2, Turn>, +room: Bool, +ks: List<&2, List<&2, Word(8n)>>) -> Say:
  match k:
    case Glance{_, clear, hints}:
      Say.if(clear, room, world, u => Tried.say(more, ks, room, v => Say.unknown{
        Goals.put(Bool.and(whole, Bool.and(Names.are_once(ks, names), Names.within(ks, Sl.Instance.open(i)))), i, Turns.hints(turns, ks, hints))}))

def Ask.say(ask: Ask, +i: D.Instance, +names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, whole: Bool, +t: Tried, more: List<&2, Tried>, turns: List<&2, Turn>, +room: Bool) -> Say:
  match ask:
    case Ask.bad{m}:
      Say.unknown{[Misnamed.hint(m, None{})]}
    case Ask.open{at, tag}:
      Say.unknown{[Sl.Hint.open{at, tag}]}
    case Ask.goals{+ks}:
      Say.if(Known.all(ks, Tried.parts(t), Tried.ones(t)), room, Tried.world(t), u => Goals.say(Glance.get(t, Sl.Instance.open(i), names, bad, ks), i, names, whole, Tried.world(t), more, turns, room, ks))

def Say.of(c: Compiled, q: D.Question, room: Bool) -> Say:
  match c:
    case Compiled{i, +names, bad, whole, over, t, more, turns}:
      Ask.say(Question.ask(q, names), i, names, bad, whole, t, more, turns, room)

# the answers to the first m questions
def Says.of(m: Nat, qs: List<&2, D.Question>, +c: Compiled, +room: Bool) -> List<&2, Say>:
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

# a question that wants a run: the names that it asks for, and the least step
type Want is Data:
  Want{ks: List<&2, List<&2, Word(8n)>>, step: Nat}

def Want.if(done: Bool, ks: List<&2, List<&2, Word(8n)>>, step: Nat, rest: List<&2, Want>) -> List<&2, Want>:
  match done:
    case True{}:
      rest
    case False{}:
      Con{Want{ks, step}, rest}

def Failed.step(f: Failed) -> Nat:
  match f:
    case Failed{Job{_, _, _, step, _, _}, _, _}:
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

# the core gave up at one of the defs
def Whys.give_up(why: List<&2, Why>) -> Bool:
  match why:
    case Nil{}:
      False{}
    case Con{Why{_, _, b}, rest}:
      Bool.or(Sl.Letter.gives_up(Sd.Byte.to_u32(b)), Whys.give_up(rest))

# A run that tells enough of the question. holed: it rests on a hole. This only saves the look at all that the question
# rests on. With more, larger sizes can help after a run that was not asked for all defs at once (Failed.is_last)
def Fails.enough(+more: Bool, fs: List<&2, Failed>, +ks: List<&2, List<&2, Word(8n)>>, +holed: Bool) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{Failed{Job{+asked, +p, +old, +step, +choices, +fit}, why, _}, rest}:
      +each = Bool.or(Bool.not(Part.is_empty(old)), Job.stays(Job{asked, p, old, step, choices, fit}))
      Bool.or(
        Bool.and(
          Bool.and(fit, Bool.or(holed, Bool.not(Choices.any(choices)))),
          Bool.and(Y.Names.in(ks, Part.s(p)), Bool.not(Bool.and(more, Bool.or(each, Whys.give_up(why)))))),
        Fails.enough(more, rest, ks, holed))

# one of the runs can tell something of the names
def Fails.near(fs: List<&2, Failed>, +ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{Failed{Job{asked, p, _, _, _, _}, _, _}, rest}:
      Bool.or(Bool.or(Names.same(asked, ks), Y.Names.in(ks, Part.s(p))), Fails.near(rest, ks))

def Want.read(enough: Bool, near: Bool, more: Bool, x: Sh.Shelf, +fs: List<&2, Failed>, +ks: List<&2, List<&2, Word(8n)>>, +open: List<&2, List<&2, Word(8n)>>, rest: List<&2, Want>) -> List<&2, Want>:
  match enough near:
    case True{} _:
      rest
    case False{} False{}:
      Con{Want{ks, 0n}, rest}
    case False{} True{}:
      +c = Names.part(ks, x)
      Want.if(Bool.or(Fails.clear(fs, ks, c), Fails.are_done(more, fs, ks, c, open)), ks, Fails.step(fs, ks, c, open), rest)

def Want.look(proven: Bool, +more: Bool, x: Sh.Shelf, +fs: List<&2, Failed>, +ks: List<&2, List<&2, Word(8n)>>, open: List<&2, List<&2, Word(8n)>>, over: Nm.Trie<Bool>, rest: List<&2, Want>) -> List<&2, Want>:
  match proven:
    case True{}:
      rest
    case False{}:
      Want.read(Fails.enough(more, fs, ks, Y.Names.meet(ks, over)), Fails.near(fs, ks), more, x, fs, ks, open, rest)

def Want.ask(ask: Ask, more: Bool, x: Sh.Shelf, ps: List<&2, Part>, os: Nm.Trie<O.One>, fs: List<&2, Failed>, open: List<&2, List<&2, Word(8n)>>, over: Nm.Trie<Bool>, rest: List<&2, Want>) -> List<&2, Want>:
  match ask:
    case Ask.goals{+ks}:
      Want.look(Known.all(ks, ps, os), more, x, fs, ks, open, over, rest)
    case _:
      rest

# the questions that want a run
def Wants.of(qs: List<&2, D.Question>, +names: Nm.Trie<Bool>, +more: Bool, +x: Sh.Shelf, +ps: List<&2, Part>, +os: Nm.Trie<O.One>, +fs: List<&2, Failed>, +open: List<&2, List<&2, Word(8n)>>, +over: Nm.Trie<Bool>) -> List<&2, Want>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{q, rest}:
      Want.ask(Question.ask(q, names), more, x, ps, os, fs, open, over, Wants.of(rest, names, more, x, ps, os, fs, open, over))

def Wants.names(ws: List<&2, Want>) -> List<&2, List<&2, Word(8n)>>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{Want{ks, _}, rest}:
      List.append(&2, List<&2, Word(8n)>, ks, Wants.names(rest))

def Wants.plain.if(holed: Bool, ks: List<&2, List<&2, Word(8n)>>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match holed:
    case True{}:
      rest
    case False{}:
      List.append(&2, List<&2, Word(8n)>, ks, rest)

# the names of the questions that rest on no hole
def Wants.plain(ws: List<&2, Want>, +over: Nm.Trie<Bool>) -> List<&2, List<&2, Word(8n)>>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{Want{+ks, _}, rest}:
      Wants.plain.if(Y.Names.meet(ks, over), ks, Wants.plain(rest, over))

def Job.fit(j: Job, first: List<&2, List<&2, Word(8n)>>, step: Nat, i: D.Instance, x: Sh.Shelf, ps: List<&2, Part>, ones: Nm.Trie<O.One>) -> Job:
  match j:
    case Job{asked, p, old, b, choices, True{}}:
      Job{asked, p, old, b, choices, True{}}
    case Job{_, _, _, _, _, False{}}:
      Job.of(first, step, i, x, ps, ones)

# One run for all of the questions, but not for some with holes and some without them. When the holes of it do not fit,
# or it is too large, the first question comes alone
def Job.plain(plain: List<&2, List<&2, Word(8n)>>, j: Job, first: List<&2, List<&2, Word(8n)>>, +step: Nat, +i: D.Instance, +x: Sh.Shelf, +ps: List<&2, Part>, +ones: Nm.Trie<O.One>) -> Job:
  match plain:
    case Con{k, ks}:
      Job.fit(Job.of(Con{k, ks}, step, i, x, ps, ones), first, step, i, x, ps, ones)
    case Nil{}:
      Job.fit(j, first, step, i, x, ps, ones)

def Job.pick(j: Job, plain: Unit -> List<&2, List<&2, Word(8n)>>, first: List<&2, List<&2, Word(8n)>>, step: Nat, i: D.Instance, x: Sh.Shelf, ps: List<&2, Part>, ones: Nm.Trie<O.One>) -> Job:
  match j:
    case Job{asked, p, old, b, Nil{}, True{}}:
      Job{asked, p, old, b, Nil{}, True{}}
    case j:
      Job.plain(plain(Unit{}), j, first, step, i, x, ps, ones)

# What the core says of a part
# ---------------------------

def Byte.is_one(b: Word(8n)) -> Bool:
  Sd.Byte.is_eq(b, Sd.Byte.from_u32(49))

# The sizes of a run: the terms, the finder of the book, the names, and the letters of the names. When one is too small, the core gives up
# at each def of the run. They go by the number of the defs: 2^22 terms are enough for the 55,476 of our whole compiler, and 138,641 have
# about 2^23. The letters go by the names too, since a long path is in each name of its file. Each step takes larger ones
def Sizes.first(some: Bool, many: Bool, huge: Bool, most: Bool) -> Sl.Sizes:
  match some many huge most:
    case _ _ _ True{}:
      Sl.Sizes{24, 23, 20, 22}
    case _ _ True{} False{}:
      Sl.Sizes{23, 22, 18, 22}
    case _ True{} False{} False{}:
      Sl.Sizes{22, 21, 18, 21}
    case True{} False{} False{} False{}:
      Sl.Sizes{20, 18, 16, 18}
    case False{} False{} False{} False{}:
      Sl.Sizes{18, 16, 14, 16}

def Sizes.next(some: Bool, most: Bool) -> Sl.Sizes:
  match some most:
    case _ True{}:
      Sl.Sizes{24, 24, 22, 24}
    case True{} False{}:
      Sl.Sizes{23, 22, 20, 23}
    case False{} False{}:
      Sl.Sizes{21, 19, 17, 19}

# how many letters the names of the defs have
def Defs.letters(ds: List<&2, Bk.Def>, n: U32) -> U32:
  match ds:
    case Nil{}:
      n
    case Con{Bk.Def{k, _, _, _}, rest}:
      Defs.letters(rest, U32.add(n, U32.from_nat(List.length(&2, Word(8n), k))))

# how many bits n has, and b more
def Bits.of(k: Nat, +n: U32, +b: U32) -> U32:
  match k:
    case 0n:
      b
    case 1n+p:
      Bits.of(p, U32.shrn(n, 1n), Bool.pick(U32, U32.is_zero(n), b, U32.inc(b)))

# the sizes, with room for n letters of names, and for a quarter more: the labels have letters too
def Sizes.room(z: Sl.Sizes, +n: U32) -> Sl.Sizes:
  match z:
    case Sl.Sizes{a, b, c, d}:
      Sl.Sizes{a, b, c, U32.min(24, U32.max(d, Bits.of(32n, U32.add(n, U32.shrn(n, 2n)), 0)))}

def Sizes.of(step: Nat, +ds: List<&2, Bk.Def>) -> Sl.Sizes:
  match step:
    case 0n:
      +n = U32.from_nat(List.length(&2, Bk.Def, ds))
      Sizes.room(Sizes.first(U32.is_lt(1024, n), U32.is_lt(4096, n), U32.is_lt(32768, n), U32.is_lt(65536, n)), Defs.letters(ds, 0))
    case 1n:
      +n = U32.from_nat(List.length(&2, Bk.Def, ds))
      Sizes.room(Sizes.next(U32.is_lt(1024, n), U32.is_lt(65536, n)), U32.shln(Defs.letters(ds, 0), 1n))
    case 1n+(1n+_):
      Sl.Sizes{24, 24, 24, 24}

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

# the core after one more def
def Core.give(c: C.Core, d: Bk.Def) -> C.Core:
  L.Reply.core(C.Core.run(Con{Sd.Byte.from_u32(66), Wr.Write.def(d, Wr.Write.token(12, Nil{}))}, c))

def Core.sent(ds: List<&2, Bk.Def>, c: C.Core) -> C.Core:
  match ds:
    case Nil{}:
      c
    case Con{d, rest}:
      Core.give(Core.sent(rest, c), d)

# The core c after Sl.Commands.whole(n, ds). The bytes of a def are made when it is sent, so the bytes of the whole book are never
# there at once
def Core.book(n: Sl.Sizes, ds: List<&2, Bk.Def>, c: C.Core) -> C.Core:
  match n:
    case Sl.Sizes{x, y, z, w}:
      Core.sent(ds, L.Core.after(
        [
          Con{Sd.Byte.from_u32(73), C.Bytes.four(x, C.Bytes.four(y, C.Bytes.four(z, C.Bytes.four(w, Nil{}))))},
          Con{Sd.Byte.from_u32(66), Wr.Write.token(11, Nil{})}
        ],
        c))

# the letters of the core of the sizes n for all defs of the book: they start at the byte 12 of its reply (Sl.Letter)
def Core.letters(n: Sl.Sizes, +ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  Bytes.drop(12n, L.Reply.bytes(
    C.Core.run(L.Command.ask(0, Defs.count(ds)), Core.book(n, ds, C.Core.first()))))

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

# the letter of a reply to a command for one def, and then the others
def Letters.put(b: Maybe<&2, Word(8n)>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match b:
    case Some{b}:
      Con{b, rest}
    case None{}:
      Nil{}

def Letters.next(r: Maybe<&2, Word(8n)> & C.Core, rest: C.Core -> List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  (b, c) = r
  Letters.put(b, rest(c))

def Reply.next(r: C.Reply) -> Maybe<&2, Word(8n)> & C.Core:
  match r:
    case C.Reply{bs, c}:
      (L.Bytes.at(bs, 12n), c)

# the letter of the def at the index j. known: the core accepted it before
def Core.next(known: Bool, j: U32, c: C.Core) -> Maybe<&2, Word(8n)> & C.Core:
  match known:
    case True{}:
      (Some{Sd.Byte.from_u32(49)}, c)
    case False{}:
      Reply.next(C.Core.run(L.Command.ask(j, 1), c))

# The letters of the defs from the index j on, where the core is asked for one def at a time, and not for the ones that
# old has: they are accepted already
def Core.each(ds: List<&2, Bk.Def>, +old: Nm.Trie<Bool>, +j: U32, c: C.Core) -> List<&2, Word(8n)>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Letters.next(Core.next(Y.Marks.has(L.Def.name(d), old), j, c), c => Core.each(rest, old, U32.add(j, 1), c))

def Part.letters(n: Sl.Sizes, +ds: List<&2, Bk.Def>, old: Part) -> List<&2, Word(8n)>:
  match old:
    case Part{Nil{}, _}:
      Core.letters(n, ds)
    case Part{Con{_, _}, s}:
      Core.each(ds, s, 0, Core.book(n, ds, C.Core.first()))

def Part.heard(n: Sl.Sizes, +ds: List<&2, Bk.Def>, old: Part) -> Heard:
  Heard.of(ds, Part.letters(n, ds, old), 0n, Nil{}, True{})

def Job.heard.if(all: Bool, p: Part, old: Part, step: Nat, x: Sh.Shelf) -> Heard:
  match all:
    case True{}:
      Heard{Nil{}, True{}}
    case False{}:
      +part = Part.book(p, x)
      Part.heard(Sizes.of(step, part), part, old)

# what the core says of the defs of the part. It does not get the book when there is no def to ask for
def Job.heard(j: Job, x: Sh.Shelf) -> Heard:
  match j:
    case Job{_, p, +old, step, _, _}:
      +p = p
      Job.heard.if(Y.Names.in(Part.ks(p), Part.s(old)), p, old, step, x)

# What the checks read
# --------------------
#
# After a run the same core is asked once more for each def that it accepted, and for the bodies that this check read.
# It has the book already, so this costs little. The next check of the def then gets these bodies (Ones.small). In a small
# book it is asked for the others too: which bodies did the check want that are heads there?

# one: the def k was accepted, and its check read the bodies of ks. Else the check wanted the bodies of ks, and they are
# closed
type Shown is Data:
  Shown{one: Bool, k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>}

# The names of the defs from the index i on, each by the four bytes with which a reply to R tells of its body: 2 * i + 1,
# or 2 * i + 2 ^ 31 when the body is closed (bit)
def Reads.names(ds: List<&2, Bk.Def>, +bit: U32, +i: U32) -> Nm.Trie<List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{d, rest}:
      Nm.Trie.set(List<&2, Word(8n)>, C.Bytes.four(U32.or(U32.add(i, i), bit), Nil{}), Some{L.Def.name(d)}, Reads.names(rest, bit, U32.add(i, 1)))

# read, wants: the names by the bytes that tell of a body that was read, and of one that was wanted
type Tells is Data:
  Tells{read: Nm.Trie<List<&2, Word(8n)>>, wants: Nm.Trie<List<&2, Word(8n)>>}

# small: in a book with heads
def Tells.of(small: Bool, +ds: List<&2, Bk.Def>) -> Tells:
  match small:
    case True{}:
      Tells{Reads.names(ds, 1, 0), Reads.names(ds, 2147483648, 0)}
    case False{}:
      Tells{Reads.names(ds, 1, 0), Nm.Trie.empty{}}

def Tells.at(one: Bool, at: Tells) -> Nm.Trie<List<&2, Word(8n)>>:
  match one at:
    case True{} Tells{read, _}:
      read
    case False{} Tells{_, wants}:
      wants

def Reads.put(m: Maybe<&2, List<&2, Word(8n)>>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match m:
    case Some{k}:
      Con{k, ks}
    case None{}:
      ks

# the defs whose bodies the reply bs to R tells of
def Reads.of(bs: List<&2, Word(8n)>, +at: Nm.Trie<List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match bs:
    case Con{a, Con{b, Con{c, Con{d, rest}}}}:
      Reads.put(Nm.Trie.get(List<&2, Word(8n)>, [a, b, c, d], at), Reads.of(rest, at))
    case _:
      Nil{}

def Shown.read(r: C.Reply, +one: Bool, k: List<&2, Word(8n)>, at: Tells, rest: C.Core -> List<&2, Shown>) -> List<&2, Shown>:
  match r:
    case C.Reply{bs, c}:
      Con{Shown{one, k, Reads.of(bs, Tells.at(one, at))}, rest(c)}

def Letter.is_one(b: Maybe<&2, Word(8n)>) -> Bool:
  match b:
    case Some{b}:
      Byte.is_one(b)
    case None{}:
      False{}

def Shown.asked(r: C.Reply, k: List<&2, Word(8n)>, at: Tells, rest: C.Core -> List<&2, Shown>) -> List<&2, Shown>:
  match r:
    case C.Reply{bs, c}:
      Shown.read(C.Core.run([Sd.Byte.from_u32(82)], c), Letter.is_one(L.Bytes.at(bs, 12n)), k, at, rest)

def Shown.next(skip: Bool, k: List<&2, Word(8n)>, j: U32, c: C.Core, at: Tells, rest: C.Core -> List<&2, Shown>) -> List<&2, Shown>:
  match skip:
    case True{}:
      rest(c)
    case False{}:
      Shown.asked(C.Core.run(L.Command.ask(j, 1), c), k, at, rest)

# the defs from the index j on, but the ones of skip. c: the core with the book
def Core.shown(ds: List<&2, Bk.Def>, +skip: Nm.Trie<Bool>, +at: Tells, +j: U32, c: C.Core) -> List<&2, Shown>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      +k = L.Def.name(d)
      Shown.next(Y.Marks.has(k, skip), k, j, c, at, c => Core.shown(rest, skip, at, U32.add(j, 1), c))

# bs: the letters of a run (Part.letters)
type Ran is Data:
  Ran{bs: List<&2, Word(8n)>, shown: List<&2, Shown>}

def Skip.put.if(one: Bool, k: List<&2, Word(8n)>, skip: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match one:
    case True{}: skip
    case False{}: Y.Marks.put(k, skip)

def Skip.put(b: Maybe<&2, Word(8n)>, k: List<&2, Word(8n)>, +skip: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match b:
    case Some{b}:
      Skip.put.if(Byte.is_one(b), k, skip)
    case None{}:
      skip

# the defs whose letter is not a 1
def Skip.of(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>, skip: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match ds bs:
    case Con{d, ds} Con{b, bs}:
      Skip.of(ds, bs, Skip.put(Some{b}, L.Def.name(d), skip))
    case _ _:
      skip

def Ran.put(b: Maybe<&2, Word(8n)>, x: Ran) -> Ran:
  match b x:
    case Some{b} Ran{bs, shown}:
      Ran{Con{b, bs}, shown}
    case None{} Ran{_, shown}:
      Ran{Nil{}, shown}

def Ran.next(r: Maybe<&2, Word(8n)> & C.Core, k: List<&2, Word(8n)>, skip: Nm.Trie<Bool>, rest: Nm.Trie<Bool> -> C.Core -> Ran) -> Ran:
  (+b, c) = r
  Ran.put(b, rest(Skip.put(b, k, skip), c))

# as Core.each, and then what was read. all: the whole part. skip: old, and the defs before j that were not accepted.
# small: as in Tells.of
def Ran.each(ds: List<&2, Bk.Def>, +small: Bool, +all: List<&2, Bk.Def>, +old: Nm.Trie<Bool>, skip: Nm.Trie<Bool>, +j: U32, c: C.Core) -> Ran:
  match ds:
    case Nil{}:
      Ran{Nil{}, Core.shown(all, Bool.pick(Nm.Trie<Bool>, small, old, skip), Tells.of(small, all), 0, c)}
    case Con{d, rest}:
      +k = L.Def.name(d)
      Ran.next(Core.next(Y.Marks.has(k, old), j, c), k, skip, skip => c => Ran.each(rest, small, all, old, skip, U32.add(j, 1), c))

def Ran.skip(small: Bool, ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>) -> Nm.Trie<Bool>:
  match small:
    case True{}: Nm.Trie.empty{}
    case False{}: Skip.of(ds, bs, Nm.Trie.empty{})

def Ran.all(r: C.Reply, +small: Bool, +ds: List<&2, Bk.Def>) -> Ran:
  match r:
    case C.Reply{bs, c}:
      +bs = Bytes.drop(12n, bs)
      Ran{bs, Core.shown(ds, Ran.skip(small, ds, bs), Tells.of(small, ds), 0, c)}

# the letters of the part, and what was read for the ones that it asked for
def Part.ran(small: Bool, n: Sl.Sizes, +ds: List<&2, Bk.Def>, old: Part) -> Ran:
  match old:
    case Part{Nil{}, _}:
      Ran.all(C.Core.run(L.Command.ask(0, Defs.count(ds)), Core.book(n, ds, C.Core.first())), small, ds)
    case Part{Con{_, _}, +s}:
      Ran.each(ds, small, ds, s, s, 0, Core.book(n, ds, C.Core.first()))

# what a job heard (Job.heard), and what was read
type Told is Data:
  Told{h: Heard, shown: List<&2, Shown>}

def Told.ran(x: Ran, ds: List<&2, Bk.Def>) -> Told:
  match x:
    case Ran{bs, shown}:
      Told{Heard.of(ds, bs, 0n, Nil{}, True{}), shown}

def Job.told.if(all: Bool, p: Part, old: Part, step: Nat, x: Sh.Shelf) -> Told:
  match all:
    case True{}:
      Told{Heard{Nil{}, True{}}, Nil{}}
    case False{}:
      +part = Part.book(p, x)
      Told.ran(Part.ran(False{}, Sizes.of(step, part), part, old), part)

def Job.told(j: Job, x: Sh.Shelf) -> Told:
  match j:
    case Job{_, +p, +old, step, _, _}:
      Job.told.if(Y.Names.in(Part.ks(p), Part.s(old)), p, old, step, x)

# The core that stays
# -------------------

# the index of each def from the index j on. Of two defs with one name, the first one counts, as in the core
def At.of(ds: List<&2, Bk.Def>, +j: U32) -> Nm.Trie<U32>:
  match ds:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{d, rest}:
      Nm.Trie.set(U32, L.Def.name(d), Some{j}, At.of(rest, U32.add(j, 1)))

# the core that gets the whole book ds
def Stay.of(+ds: List<&2, Bk.Def>) -> Stay:
  Stay.kept{Core.book(Sizes.of(0n, ds), ds, C.Core.first()), At.of(ds, 0)}

# The core that stays, or a new one for all that the names ks rest on, which is a part of the book of the shelf. fits: the
# instance has no hole, and no def names one that is not there or is there twice. Then the part has all that its defs name
def Stay.new(fits: Bool, +x: Sh.Shelf, ks: Unit -> List<&2, List<&2, Word(8n)>>) -> Stay:
  match fits:
    case True{}:
      Stay.of(Part.book(Names.part(ks(Unit{}), x), x))
    case False{}:
      Stay.none{}

# A kept one stays: only an edit changes whether the instance fits, and an edit drops it. Each page of a session comes
# here, so fits and ks are looked at only for a new one
def Stay.or(fits: Unit -> Bool, st: Stay, +x: Sh.Shelf, ks: Unit -> List<&2, List<&2, Word(8n)>>) -> Stay:
  match st:
    case Stay.none{}:
      Stay.new(fits(Unit{}), x, ks)
    case Stay.kept{c, at}:
      Stay.kept{c, at}

# the letter of a def of the index m in the core that stays. known: the core accepted it before
def Kept.next(known: Bool, m: Maybe<&2, U32>, c: C.Core) -> Maybe<&2, Word(8n)> & C.Core:
  match known m:
    case True{} _:
      (Some{Sd.Byte.from_u32(49)}, c)
    case False{} Some{j}:
      Reply.next(C.Core.run(L.Command.ask(j, 1), c))
    case False{} None{}:
      (None{}, c)

def Kept.put(b: Maybe<&2, Word(8n)>, r: List<&2, Word(8n)> & C.Core) -> List<&2, Word(8n)> & C.Core:
  (bs, c) = r
  (Letters.put(b, bs), c)

def Kept.went(r: Maybe<&2, Word(8n)> & C.Core, rest: C.Core -> List<&2, Word(8n)> & C.Core) -> List<&2, Word(8n)> & C.Core:
  (b, c) = r
  Kept.put(b, rest(c))

# as Core.each, in the core that stays, where each def has its own index
def Kept.each(ds: List<&2, Bk.Def>, +old: Nm.Trie<Bool>, +at: Nm.Trie<U32>, c: C.Core) -> List<&2, Word(8n)> & C.Core:
  match ds:
    case Nil{}:
      (Nil{}, c)
    case Con{d, rest}:
      +k = L.Def.name(d)
      Kept.went(Kept.next(Y.Marks.has(k, old), Nm.Trie.get(U32, k, at), c), c => Kept.each(rest, old, at, c))

# The defs that a run of the core that stays asks for: the ones that it was asked for, in the order of the book. The core
# has all that they rest on, and is never asked for it: a def is proven by itself (Proven of ../spec.bend)
def Kept.book(+asked: List<&2, List<&2, Word(8n)>>, x: Sh.Shelf) -> List<&2, Bk.Def>:
  Part.book(Part.of(asked), x)

def Kept.index(m: Maybe<&2, U32>) -> Nat:
  match m:
    case Some{j}:
      1n+U32.to_nat(j)
    case None{}:
      0n

# one more than the highest index of the defs, or m
def Kept.top(ds: List<&2, Bk.Def>, +at: Nm.Trie<U32>, +m: Nat) -> Nat:
  match ds:
    case Nil{}:
      m
    case Con{d, rest}:
      Kept.top(rest, at, Nat.max(m, Kept.index(Nm.Trie.get(U32, L.Def.name(d), at))))

# the letter of the def at the index n, from the letters bs of the defs from the index i on. back: the def has no letter
# there, so the core is asked for it and the others one at a time
def Kept.drop(ok: Bool, bs: List<&2, Word(8n)>, +n: Nat, c: C.Core, go: Nat -> List<&2, Word(8n)> -> C.Core -> List<&2, Word(8n)> & C.Core, back: C.Core -> List<&2, Word(8n)> & C.Core) -> List<&2, Word(8n)> & C.Core:
  match ok bs:
    case True{} Con{b, more}:
      Kept.put(Some{b}, go(1n+n, more, c))
    case _ _:
      back(c)

def Kept.step(m: Maybe<&2, U32>, +i: Nat, bs: List<&2, Word(8n)>, c: C.Core, go: Nat -> List<&2, Word(8n)> -> C.Core -> List<&2, Word(8n)> & C.Core, back: C.Core -> List<&2, Word(8n)> & C.Core) -> List<&2, Word(8n)> & C.Core:
  match m:
    case Some{j}:
      +n = U32.to_nat(j)
      Kept.drop(Nat.is_le(i, n), Bytes.drop(Nat.sub(n, i), bs), n, c, go, back)
    case None{}:
      back(c)

# The letters of the defs, from the letters bs of one reply for all defs from the index i on. The defs come in the order
# of their indices, so the reply is read once
def Kept.walk(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>, +i: Nat, +at: Nm.Trie<U32>, c: C.Core) -> List<&2, Word(8n)> & C.Core:
  match ds:
    case Nil{}:
      (Nil{}, c)
    case Con{+d, +rest}:
      Kept.step(Nm.Trie.get(U32, L.Def.name(d), at), i, bs, c, n => more => c => Kept.walk(rest, more, n, at, c), c => Kept.each(Con{d, rest}, Nm.Trie.empty{}, at, c))

def Kept.read(r: C.Reply, ds: List<&2, Bk.Def>, +at: Nm.Trie<U32>) -> List<&2, Word(8n)> & C.Core:
  match r:
    case C.Reply{bs, c}:
      Kept.walk(ds, Bytes.drop(12n, bs), 0n, at, c)

# all: one command asks for the defs of the indices below m, and the core is not asked for others again
def Kept.ask(all: Bool, +m: Nat, ds: List<&2, Bk.Def>, +old: Nm.Trie<Bool>, +at: Nm.Trie<U32>, c: C.Core) -> List<&2, Word(8n)> & C.Core:
  match all:
    case True{}:
      Kept.read(C.Core.run(L.Command.ask(0, U32.from_nat(m)), c), ds, at)
    case False{}:
      Kept.each(ds, old, at, c)

# The letters of the defs of the run, from the core that stays. When none is known and they are most of the defs below
# their highest index (as all defs of the part that the core has), one command asks for all of them, which costs less than
# one command each
def Kept.job(j: Job, x: Sh.Shelf, +at: Nm.Trie<U32>, c: C.Core) -> List<&2, Word(8n)> & C.Core:
  match j:
    case Job{+asked, _, +old, _, _, _}:
      +ds = Kept.book(asked, x)
      +m = Kept.top(ds, at, 0n)
      +n = List.length(&2, Bk.Def, ds)
      Kept.ask(Bool.and(Part.is_empty(old), Bool.and(Nat.is_lt(0n, m), Nat.is_le(m, Nat.add(n, n)))), m, ds, Part.s(old), at, c)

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

def Work.taken(x: Taken, world: List<&2, Bk.Term>, at: Sh.Shelf, parts: List<&2, Part>, ones: Nm.Trie<O.One>, fails: List<&2, Failed>, glances: Nm.Trie<Glance>) -> Work:
  match x:
    case Taken{r, runs}:
      Work.run{Tried{world, at, parts, ones, fails, runs, glances}, r}

# the least of a new run and the ones that wait
def Runs.best(runs: List<&2, Run>, step: Nat, +j: Job, open: List<&2, List<&2, Word(8n)>>) -> Taken:
  match j:
    case Job{+asked, +p, old, b, choices, fit}:
      Runs.take(runs, step, asked, p, open, Run.of(Job{asked, p, old, b, choices, fit}))

def Wants.step(ws: List<&2, Want>) -> Nat:
  match ws:
    case Nil{}:
      0n
    case Con{Want{_, step}, rest}:
      Nat.max(step, Wants.step(rest))

def Work.job(ws: List<&2, Want>, ks: List<&2, List<&2, Word(8n)>>, +step: Nat, i: D.Instance, over: Nm.Trie<Bool>, world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, Part>, +ones: Nm.Trie<O.One>, fails: List<&2, Failed>, runs: List<&2, Run>, glances: Nm.Trie<Glance>) -> Work:
  +ws = ws
  +i = i
  +open = Sl.Instance.open(i)
  Work.taken(Runs.best(runs, step, Job.pick(Job.of(Wants.names(ws), step, i, x, parts, ones), u => Wants.plain(ws, over), ks, step, i, x, parts, ones), open), world, x, parts, ones, fails, glances)

def Work.want(ws: List<&2, Want>, i: D.Instance, over: Nm.Trie<Bool>, world: List<&2, Bk.Term>, x: Sh.Shelf, parts: List<&2, Part>, ones: Nm.Trie<O.One>, fails: List<&2, Failed>, runs: List<&2, Run>, glances: Nm.Trie<Glance>) -> Work:
  match ws:
    case Nil{}:
      Work.idle{Tried{world, x, parts, ones, fails, runs, glances}}
    case Con{Want{+ks, +step}, +rest}:
      Work.job(Con{Want{ks, step}, rest}, ks, Nat.max(step, Wants.step(rest)), i, over, world, x, parts, ones, fails, runs, glances)

def Wants.any(ws: List<&2, Want>) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def Work.then(first: Bool, ws: List<&2, Want>, more: Unit -> List<&2, Want>, i: D.Instance, over: Nm.Trie<Bool>, world: List<&2, Bk.Term>, x: Sh.Shelf, parts: List<&2, Part>, ones: Nm.Trie<O.One>, fails: List<&2, Failed>, runs: List<&2, Run>, glances: Nm.Trie<Glance>) -> Work:
  match first:
    case True{}:
      Work.want(ws, i, over, world, x, parts, ones, fails, runs, glances)
    case False{}:
      Work.want(more(Unit{}), i, over, world, x, parts, ones, fails, runs, glances)

# first a run for the questions of which nothing is told. again: each question had an answer, so then comes one with
# larger sizes for the ones where the core gave up
def Work.of(t: Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, again: Bool) -> Work:
  match t:
    case Tried{world, +x, +parts, +ones, +fails, runs, glances}:
      +open = Sl.Instance.open(i)
      +ws = Wants.of(qs, names, False{}, x, parts, ones, fails, open, over)
      Work.then(Bool.or(Wants.any(ws), Bool.not(again)), ws, u => Wants.of(qs, names, True{}, x, parts, ones, fails, open, over), i, over, world, x, parts, ones, fails, runs, glances)

def Fails.add(fs: List<&2, Failed>, f: Failed) -> List<&2, Failed>:
  match fs:
    case Nil{}:
      [f]
    case Con{x, rest}:
      Con{x, Fails.add(rest, f)}

def Tried.wait(t: Tried, r: Run) -> Tried:
  match t:
    case Tried{world, x, parts, ones, fails, runs, glances}:
      Tried{world, x, parts, ones, fails, Con{r, runs}, glances}

def Whys.marks(why: List<&2, Why>) -> Nm.Trie<Bool>:
  match why:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{Why{_, k, _}, rest}:
      Y.Marks.put(k, Whys.marks(rest))

# a part that has nothing more than p
def Part.is_less(x: Part, p: Part) -> Bool:
  match x:
    case Part{ks, _}:
      Y.Names.in(ks, Part.s(p))

def Parts.out.if(less: Bool, x: Part, rest: List<&2, Part>) -> List<&2, Part>:
  match less:
    case True{}:
      rest
    case False{}:
      Con{x, rest}

def Parts.out(ps: List<&2, Part>, +p: Part) -> List<&2, Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+x, rest}:
      Parts.out.if(Part.is_less(x, p), x, Parts.out(rest, p))

# one part more. The ones that have nothing more go, so there are never many
def Parts.add(+p: Part, ps: List<&2, Part>) -> List<&2, Part>:
  Con{p, Parts.out(ps, p)}

def Parts.put(ok: Bool, p: Part, parts: List<&2, Part>) -> List<&2, Part>:
  match ok:
    case True{}:
      Parts.add(p, parts)
    case False{}:
      parts

# The defs ks of a part that rest on no def that the core did not accept, when they are more than none. This only saves
# looks: what a run says of a question is read again from the run (Fails.clear)
def Parts.fine(ks: List<&2, List<&2, Word(8n)>>, sure: Bool, +why: List<&2, Why>, +x: Sh.Shelf, parts: List<&2, Part>) -> List<&2, Part>:
  match ks:
    case Nil{}:
      parts
    case Con{+k, +rest}:
      +p = Part.of(Con{k, rest})
      Parts.put(Bool.and(sure, Bool.and(Bool.not(Whys.meet(why, Part.s(p))), Y.Index.is_closed(Sh.Shelf.x(x), Con{k, rest}, Part.s(p)))), p, parts)

# The world after what the core said. A new failure is the last one, so that what a question was told stays
def Tried.heard(h: Heard, +j: Job, t: Tried) -> Tried:
  match h t:
    case Heard{Nil{}, True{}} Tried{world, x, parts, ones, fails, runs, glances}:
      Tried{world, x, Parts.add(Job.p(j), parts), ones, fails, runs, glances}
    case Heard{+why, +sure} Tried{world, +x, parts, ones, fails, runs, _}:
      Tried{world, x, Parts.fine(Y.Index.free(Sh.Shelf.x(x), Part.ks(Job.p(j)), Whys.marks(why)), sure, why, x, parts), ones, Fails.add(fails, Failed{j, why, sure}), runs, Nm.Trie.empty{}}

# Small books
# -----------
#
# After a change, few defs of a part have no 1. They get a small book first: it has the bodies that their last checks
# read, and heads for all others (./small.bend). A 1 there stands until one of its bodies changes, or one of its types.
# The bodies are a guess, so no 1 there tells nothing.

# what the last checks read
def Ones.read(xs: List<&2, Shown>, ones: Nm.Trie<O.One>) -> Nm.Trie<O.One>:
  match xs:
    case Nil{}:
      ones
    case Con{Shown{True{}, k, ks}, rest}:
      Ones.read(rest, O.Ones.read(ones, k, ks))
    case Con{Shown{False{}, _, _}, rest}:
      Ones.read(rest, ones)

def Defs.refs(ds: List<&2, Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  match ds:
    case Con{Bk.Def{_, _, v, _}, _}:
      Y.Term.refs(v)
    case Nil{}:
      Nil{}

def One.shown(o: Maybe<&2, O.One>, new: Unit -> List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match o:
    case Some{O.One{_, shown, _}}:
      shown
    case _:
      new(Unit{})

# real, with the bodies that the checks of the defs ks can need: what the last check of each read. Of a def with no check
# yet, what its body names
def Real.of(ks: List<&2, List<&2, Word(8n)>>, +x: Sh.Shelf, +ones: Nm.Trie<O.One>, real: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match ks:
    case Nil{}:
      real
    case Con{+k, rest}:
      Y.Marks.put(k, Q.Names.all(One.shown(Nm.Trie.get(O.One, k, ones), u => Defs.refs(Q.Shelf.names(x, [k]))), Real.of(rest, x, ones, real)))

def Defs.is_one(ds: List<&2, Bk.Def>) -> Bool:
  match ds:
    case Con{_, Nil{}}:
      True{}
    case _:
      False{}

def One.keep(m: Maybe<&2, List<&2, List<&2, Word(8n)>>>, +k: List<&2, Word(8n)>, real: Nm.Trie<Bool>, +ones: Nm.Trie<O.One>) -> Nm.Trie<O.One>:
  match m:
    case None{}:
      ones
    case Some{js}:
      Nm.Trie.set(O.One, k, Some{O.One.stand(Nm.Trie.get(O.One, k, ones), Q.Small.marks(js, real))}, ones)

def One.take(one: Bool, +k: List<&2, Word(8n)>, +real: Nm.Trie<Bool>, x: Sh.Shelf, ones: Nm.Trie<O.One>) -> Nm.Trie<O.One>:
  match one:
    case True{}:
      One.keep(Q.Small.names([k], real, x), k, real, ones)
    case False{}:
      ones

def One.take.if(bad: Bool, +k: List<&2, Word(8n)>, +real: Nm.Trie<Bool>, +x: Sh.Shelf, ones: Nm.Trie<O.One>) -> Nm.Trie<O.One>:
  match bad:
    case True{}: ones
    case False{}: One.take(Defs.is_one(Q.Shelf.names(x, [k])), k, real, x, ones)

# each def of ks that the core accepted in the small book keeps its 1, with what it rests on there. bad: the others
def Ones.take(ks: List<&2, List<&2, Word(8n)>>, +bad: Nm.Trie<Bool>, +real: Nm.Trie<Bool>, +x: Sh.Shelf, ones: Nm.Trie<O.One>) -> Nm.Trie<O.One>:
  match ks:
    case Nil{}:
      ones
    case Con{+k, rest}:
      One.take.if(Y.Marks.has(k, bad), k, real, x, Ones.take(rest, bad, real, x, ones))

def Ones.heard(h: Heard, ks: List<&2, List<&2, Word(8n)>>, real: Nm.Trie<Bool>, x: Sh.Shelf, ones: Nm.Trie<O.One>) -> Nm.Trie<O.One>:
  match h:
    case Heard{why, True{}}:
      Ones.take(ks, Whys.marks(why), real, x, ones)
    case Heard{_, False{}}:
      ones

def Ones.told(y: Told, ks: List<&2, List<&2, Word(8n)>>, real: Nm.Trie<Bool>, x: Sh.Shelf, ones: Nm.Trie<O.One>) -> Nm.Trie<O.One>:
  match y:
    case Told{h, shown}:
      Ones.read(shown, Ones.heard(h, ks, real, x, ones))

# the names of ks that are not in s
def Names.out(ks: List<&2, List<&2, Word(8n)>>, +s: Nm.Trie<Bool>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Names.left.if(Y.Marks.has(k, s), k, Names.out(rest, s))

# The core opens an opaque def only when it checks another opaque one. But a small book where an opaque def has its body has
# no such flags (Defs.made of ./small.bend). So the opaque defs get small books of their own, and in those of the others
# no opaque def has its body. sealed: the small book is for opaque defs

def Defs.are_sealed(ds: List<&2, Bk.Def>) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{Bk.Def{_, _, _, o}, rest}:
      Bool.or(o, Defs.are_sealed(rest))

# the names of the opaque defs of ds, or those of the others
def Defs.part(ds: List<&2, Bk.Def>, +sealed: Bool) -> List<&2, List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{k, _, _, +o}, rest}:
      Names.left.if(Bool.pick(Bool, sealed, Bool.not(o), o), k, Defs.part(rest, sealed))

# the names of ks whose bodies the small book may have
def Names.open(+sealed: Bool, ks: List<&2, List<&2, Word(8n)>>, +x: Sh.Shelf) -> List<&2, List<&2, Word(8n)>>:
  match sealed ks:
    case True{} ks:
      ks
    case False{} Nil{}:
      Nil{}
    case False{} Con{+k, rest}:
      Names.left.if(Defs.are_sealed(Q.Shelf.names(x, [k])), k, Names.open(False{}, rest, x))

def Real.open.at(m: Maybe<&2, Bool>, k: List<&2, Word(8n)>, x: Sh.Shelf) -> Maybe<&2, Bool>:
  match m:
    case Some{b}:
      Bool.pick(Maybe<&2, Bool>, Defs.are_sealed(Q.Shelf.names(x, [k])), None{}, Some{b})
    case None{}:
      None{}

# the same for real, where each name that has a value has its body
def Real.open(+sealed: Bool, real: Nm.Trie<Bool>, +x: Sh.Shelf) -> Nm.Trie<Bool>:
  match sealed real:
    case True{} real:
      real
    case False{} Nm.Trie.empty{}:
      Nm.Trie.empty{}
    case False{} Nm.Trie.node{h, +k, m, lo, hi}:
      Nm.Trie.node{h, k, Real.open.at(m, k, x), Real.open(False{}, lo, x), Real.open(False{}, hi, x)}

# The sizes for a small book. Each run makes new arrays, and a check that lacks a body can take all steps that there are,
# so these are not larger than what most need
def Small.sizes.if(few: Bool, some: Bool, many: Bool) -> Sl.Sizes:
  match few some many:
    case True{} _ _:
      Sl.Sizes{14, 13, 10, 14}
    case False{} True{} _:
      Sl.Sizes{15, 13, 11, 15}
    case False{} False{} True{}:
      Sl.Sizes{16, 14, 12, 16}
    case False{} False{} False{}:
      Sl.Sizes{20, 18, 16, 18}

def Small.sizes(ds: List<&2, Bk.Def>) -> Sl.Sizes:
  +n = List.length(&2, Bk.Def, ds)
  Small.sizes.if(Nat.is_le(n, 64n), Nat.is_le(n, 256n), Nat.is_le(n, 1024n))

# what the core says of the defs ks in one small book. js: its names
def Small.told(js: Maybe<&2, List<&2, List<&2, Word(8n)>>>, ks: List<&2, List<&2, Word(8n)>>, real: Nm.Trie<Bool>, x: Sh.Shelf) -> Told:
  match js:
    case None{}:
      Told{Heard{Nil{}, False{}}, Nil{}}
    case Some{+js}:
      +ds = Q.Small.book(js, real, x)
      Told.ran(Part.ran(True{}, Small.sizes(ds), ds, Part.of(Names.out(js, Marks.of(ks)))), ds)

# ks: defs that got no 1 in a small book, and whose checks wanted a body that is not in real. real: with these bodies
type Miss is Data:
  Miss{ks: List<&2, List<&2, Word(8n)>>, real: Nm.Trie<Bool>}

def Miss.ks(x: Miss) -> List<&2, List<&2, Word(8n)>>:
  match x:
    case Miss{ks, _}:
      ks

def Miss.real(x: Miss) -> Nm.Trie<Bool>:
  match x:
    case Miss{_, real}:
      real

def Miss.put(js: List<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>, x: Miss) -> Miss:
  match js x:
    case Nil{} x:
      x
    case Con{j, js} Miss{ks, real}:
      Miss{Con{k, ks}, Q.Names.all(Con{j, js}, real)}

def Miss.of(xs: List<&2, Shown>, +sealed: Bool, +real: Nm.Trie<Bool>, +x: Sh.Shelf) -> Miss:
  match xs:
    case Nil{}:
      Miss{Nil{}, real}
    case Con{Shown{True{}, _, _}, rest}:
      Miss.of(rest, sealed, real, x)
    case Con{Shown{False{}, k, js}, rest}:
      Miss.put(Names.open(sealed, Names.out(js, real), x), k, Miss.of(rest, sealed, real, x))

def Told.miss(y: Told, sealed: Bool, real: Nm.Trie<Bool>, x: Sh.Shelf) -> Miss:
  match y:
    case Told{_, shown}:
      Miss.of(shown, sealed, real, x)

# Small books for the defs ks. When a check wants a body that is a head, the next book has that body, if it may. n: at most
# so many
def Ones.try(n: Nat, ks: List<&2, List<&2, Word(8n)>>, +sealed: Bool, +real: Nm.Trie<Bool>, +x: Sh.Shelf, ones: Nm.Trie<O.One>) -> Nm.Trie<O.One>:
  match n ks:
    case 1n+m Con{k, rest}:
      +ks : List<&2, List<&2, Word(8n)>> = Con{k, rest}
      +y = Small.told(Q.Small.names(ks, real, x), ks, real, x)
      +miss = Told.miss(y, sealed, real, x)
      Ones.try(m, Miss.ks(miss), sealed, Miss.real(miss), x, Ones.told(y, ks, real, x, ones))
    case _ _:
      ones

# the names of ks for which no check is known
def Names.unread(ks: List<&2, List<&2, Word(8n)>>, +ones: Nm.Trie<O.One>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Names.left.if(Maybe.is_some(&2, O.One, Nm.Trie.get(O.One, k, ones)), k, Names.unread(rest, ones))

# T is the type of a def that makes types
def Term.is_kind(T: Bk.Term) -> Bool:
  match T:
    case Bk.Term.Typ{_}:
      True{}
    case Bk.Term.All{_, _, B}:
      Term.is_kind(B)
    case _:
      False{}

def Defs.is_kind(ds: List<&2, Bk.Def>) -> Bool:
  match ds:
    case Con{Bk.Def{_, T, _, _}, _}:
      Term.is_kind(T)
    case Nil{}:
      False{}

def Real.kind(is_kind: Bool, k: List<&2, Word(8n)>, real: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match is_kind:
    case True{}:
      Y.Marks.put(k, real)
    case False{}:
      real

# real, and each def that makes types among the names of x and all that they need (Q.Needs.go). n: at most so many looks
def Real.kinds(n: Nat, x: Y.Seen, real: Nm.Trie<Bool>, +book: Sh.Shelf) -> Nm.Trie<Bool>:
  match n x:
    case 1n+m Y.Seen{Con{+k, ks}, s}:
      +ds = Q.Shelf.names(book, [k])
      +real = Real.kind(Defs.is_kind(ds), k, real)
      Real.kinds(m, Q.Defs.seen(ds, Y.Marks.has(k, real), Y.Seen{ks, s}), real, book)
    case _ _:
      real

# Of the defs ks no check is known. A check unfolds the defs that make types, so real gets the bodies of the ones near ks
def Real.types(ks: List<&2, List<&2, Word(8n)>>, +x: Sh.Shelf, +real: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match ks:
    case Nil{}:
      real
    case Con{k, rest}:
      +ks : List<&2, List<&2, Word(8n)>> = Con{k, rest}
      Real.kinds(Nat.add(List.length(&2, List<&2, Word(8n)>, ks), Q.Index.n(Sh.Shelf.x(x))), Y.Seen{ks, Q.Names.all(ks, Nm.Trie.empty{})}, real, x)

# how many small books a group of defs gets at most
def TRIES() -> Nat:
  32n

def Ones.group(+ks: List<&2, List<&2, Word(8n)>>, +sealed: Bool, +x: Sh.Shelf, +ones: Nm.Trie<O.One>) -> Nm.Trie<O.One>:
  +real = Real.open(sealed, Real.types(Names.unread(ks, ones), x, Real.of(ks, x, ones, Nm.Trie.empty{})), x)
  Ones.try(TRIES(), ks, sealed, real, x, ones)

def Names.first(n: Nat, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match n ks:
    case 1n+m Con{k, rest}:
      Con{k, Names.first(m, rest)}
    case _ _:
      Nil{}

def Names.after(n: Nat, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match n ks:
    case 1n+m Con{_, rest}:
      Names.after(m, rest)
    case _ ks:
      ks

# how many defs a small book is for at most
def GROUP() -> Nat:
  64n

# The 1s that small books give for the defs ks, which are in the order of the book. n: at most so many small books
def Ones.small(n: Nat, ks: List<&2, List<&2, Word(8n)>>, +sealed: Bool, +x: Sh.Shelf, ones: Nm.Trie<O.One>) -> Nm.Trie<O.One>:
  match n ks:
    case 1n+m Con{k, rest}:
      +ks : List<&2, List<&2, Word(8n)>> = Con{k, rest}
      Ones.small(m, Names.after(GROUP(), ks), sealed, x, Ones.group(Names.first(GROUP(), ks), sealed, x, ones))
    case _ _:
      ones

# the same for the opaque defs of ds, or for the others
def Ones.part(ds: List<&2, Bk.Def>, +sealed: Bool, x: Sh.Shelf, ones: Nm.Trie<O.One>) -> Nm.Trie<O.One>:
  +ks = Defs.part(ds, sealed)
  Ones.small(List.length(&2, List<&2, Word(8n)>, ks), ks, sealed, x, ones)

def Tried.shown(shown: List<&2, Shown>, t: Tried) -> Tried:
  match t:
    case Tried{world, x, parts, ones, fails, runs, glances}:
      Tried{world, x, parts, Ones.read(shown, ones), fails, runs, glances}

def Tried.told(x: Told, +j: Job, t: Tried) -> Tried:
  match x:
    case Told{h, shown}:
      Tried.shown(shown, Tried.heard(h, j, t))

# the run of the whole part
def Tried.ask(+j: Job, +t: Tried) -> Tried:
  Tried.told(Job.told(j, Tried.x(t)), j, t)

def Job.again(j: Job, t: Tried) -> Job:
  match j t:
    case Job{asked, +p, _, +step, choices, fit} Tried{_, _, parts, ones, _, _, _}:
      Job{asked, p, Part.known(step, parts, ones, p), step, choices, fit}

def Tried.small(+ks: List<&2, List<&2, Word(8n)>>, t: Tried) -> Tried:
  match t:
    case Tried{world, +x, parts, ones, fails, runs, glances}:
      +ds = Q.Shelf.names(x, ks)
      Tried{world, x, parts, Ones.part(ds, True{}, x, Ones.part(ds, False{}, x, ones)), fails, runs, glances}

def Tried.few(few: Bool, ks: List<&2, List<&2, Word(8n)>>, j: Job, t: Tried) -> Tried:
  match few:
    case True{}:
      +t = Tried.small(ks, t)
      Tried.ask(Job.again(j, t), t)
    case False{}:
      +j = j
      +t = t
      Tried.heard(Job.heard(j, Tried.x(t)), j, t)

# How many defs a run asks for at most, when they get small books. Each small book costs its own core, so for more defs than
# this one run of the whole part is faster
def SMALL() -> Nat:
  256n

# ks: the defs that the run asks for. Small books are for a part of which more than the half is known
def Names.few(+ks: List<&2, List<&2, Word(8n)>>, step: Nat, all: List<&2, List<&2, Word(8n)>>) -> Bool:
  +n = List.length(&2, List<&2, Word(8n)>, ks)
  Bool.and(Nat.is_eq(step, 0n), Bool.and(Nat.is_lt(0n, n), Bool.and(Nat.is_le(n, SMALL()), Nat.is_le(Nat.add(n, n), List.length(&2, List<&2, Word(8n)>, all)))))

def Job.run(j: Job, t: Tried) -> Tried:
  match j:
    case Job{asked, +p, +old, +step, choices, fit}:
      +ks = Names.out(Part.ks(p), Part.s(old))
      Tried.few(Names.few(ks, step, Part.ks(p)), ks, Job{asked, p, old, step, choices, fit}, t)

def One.kept.put(one: Bool, +k: List<&2, Word(8n)>, ones: Nm.Trie<O.One>) -> Nm.Trie<O.One>:
  match one:
    case True{}:
      Nm.Trie.set(O.One, k, Some{O.One.kept{}}, ones)
    case False{}:
      ones

# each def of ds that the core that stays said 1 of, and that it was asked for, has a 1 that stands
def Ones.kept(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>, +old: Nm.Trie<Bool>, ones: Nm.Trie<O.One>) -> Nm.Trie<O.One>:
  match ds bs:
    case Con{d, rest} Con{b, more}:
      +k = L.Def.name(d)
      Ones.kept(rest, more, old, One.kept.put(Bool.and(Byte.is_one(b), Bool.not(Y.Marks.has(k, old))), k, ones))
    case _ _:
      ones

# The defs that the core that stays did not accept are a failure, which is never sure: the core was asked for none of the
# defs that they rest on. So it tells of them, and never makes a part
def Tried.kept.heard(h: Heard, +j: Job, t: Tried) -> Tried:
  match h t:
    case Heard{Nil{}, _} t:
      t
    case Heard{Con{+y, +ys}, _} Tried{world, x, parts, ones, fails, runs, _}:
      Tried{world, x, parts, ones, Fails.add(fails, Failed{j, Con{y, ys}, False{}}), runs, Nm.Trie.empty{}}

# what the run of the core that stays told, of the defs ds and their letters bs
def Tried.kept.of(+ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>, +j: Job, t: Tried) -> Tried:
  match t:
    case Tried{world, x, parts, ones, fails, runs, glances}:
      Tried.kept.heard(Heard.of(ds, bs, 0n, Nil{}, True{}), j, Tried{world, x, parts, Ones.kept(ds, bs, Part.s(Job.old(j)), ones), fails, runs, glances})

def Tried.kept(r: List<&2, Word(8n)> & C.Core, +j: Job, +t: Tried, +at: Nm.Trie<U32>) -> Tried & Stay:
  (+bs, c) = r
  (Tried.kept.of(Kept.book(Job.asked(j), Tried.x(t)), bs, j, t), Stay.kept{c, at})

def Tried.run(+j: Job, +t: Tried) -> Tried:
  Job.run(j, t)

# The run, in the core that stays when it serves the run. That core is not asked for the defs that are known when the
# run starts (Job.again), so these are known after it
# each name has an index in the core that stays
def Names.held(ks: List<&2, List<&2, Word(8n)>>, +at: Nm.Trie<U32>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{+k, rest}:
      Bool.and(Maybe.is_some(&2, U32, Nm.Trie.get(U32, k, at)), Names.held(rest, at))

# the run in the core that stays, when it has all names of the run, or in a new one
def Job.held(held: Bool, +j: Job, +t: Tried, c: C.Core, +at: Nm.Trie<U32>) -> Tried & Stay:
  match held:
    case True{}:
      +j = Job.again(j, t)
      Tried.kept(Kept.job(j, Tried.x(t), at, c), j, t, at)
    case False{}:
      (Tried.run(j, t), Stay.kept{c, at})

def Job.ran(stays: Bool, +j: Job, +t: Tried, st: Stay) -> Tried & Stay:
  match stays st:
    case True{} Stay.kept{c, +at}:
      Job.held(Names.held(Job.asked(j), at), j, t, c, at)
    case _ st:
      (Tried.run(j, t), st)

def Tried.go(+j: Job, +t: Tried, st: Stay) -> Tried & Stay:
  Job.ran(Job.stays(j), j, t, st)

def Work.ran(r: Tried & Stay, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, qs: List<&2, D.Question>, again: Bool) -> Work & Stay:
  (t, st) = r
  (Work.of(t, i, names, over, qs, again), st)

# one more unit is paid. The last one starts the core
def Work.pay(r: Run, t: Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, qs: List<&2, D.Question>, again: Bool, st: Stay) -> Work & Stay:
  match r:
    case Run{j, 1n+(1n+left)}:
      (Work.run{t, Run{j, 1n+left}}, st)
    case Run{j, _}:
      Work.ran(Tried.go(j, t, st), i, names, over, qs, again)

type Worked is Data:
  Worked{n: Nat, t: Tried}

def Work.paid(r: Work & Stay, go: Work -> Stay -> Worked & Stay) -> Worked & Stay:
  (w, st) = r
  go(w, st)

# at most n units, and how many are left. The run that is not paid whole waits
def Work.go(n: Nat, w: Work, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, st: Stay) -> Worked & Stay:
  match n w:
    case n Work.idle{t}:
      (Worked{n, t}, st)
    case 0n Work.run{t, r}:
      (Worked{0n, Tried.wait(t, r)}, st)
    case 1n+m Work.run{t, r}:
      Work.paid(Work.pay(r, t, i, names, over, qs, again, st), w => st => Work.go(m, w, i, names, over, qs, again, st))

def Ask.names(a: Ask, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match a:
    case Ask.goals{ks}:
      List.append(&2, List<&2, Word(8n)>, ks, rest)
    case _:
      rest

# the names that the questions ask for
def Asks.names(qs: List<&2, D.Question>, +names: Nm.Trie<Bool>) -> List<&2, List<&2, Word(8n)>>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{q, rest}:
      Ask.names(Question.ask(q, names), Asks.names(rest, names))

def Work.all(n: Nat, +t: Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, fits: Unit -> Bool, st: Stay) -> Worked & Stay:
  match n:
    case 0n:
      (Worked{0n, t}, st)
    case 1n+m:
      Work.go(1n+m, Work.of(t, i, names, over, qs, again), i, names, over, qs, again, Stay.or(fits, st, Tried.x(t), u => Asks.names(qs, names)))

# The operations
# --------------

def Tried.new(+world: List<&2, Bk.Term>, i: D.Instance) -> Tried:
  Tried{world, Sh.Shelf.of(D.Instance.fill(i, world)), Nil{}, Nm.Trie.empty{}, Nil{}, Nil{}, Nm.Trie.empty{}}

def Instance.tried(i: D.Instance) -> Tried:
  match i:
    case D.Instance{+ds, +open}:
      Tried.new(World.given(open, ds), D.Instance{ds, open})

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

def Names.over.if(free: Bool, k: List<&2, Word(8n)>, s: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match free:
    case True{}:
      s
    case False{}:
      Y.Marks.put(k, s)

# the names that are not in free
def Names.over(ks: List<&2, List<&2, Word(8n)>>, +free: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match ks:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{+k, rest}:
      Names.over.if(Y.Marks.has(k, free), k, Names.over(rest, free))

# the book has a def k
def Index.has(x: Y.Index, +k: List<&2, Word(8n)>) -> Bool:
  match x:
    case Y.Index{refs, _}:
      Maybe.is_some(&2, List<&2, List<&2, Word(8n)>>, Nm.Trie.get(List<&2, List<&2, Word(8n)>>, k, refs))

# the ones of the names that have a def in the book
def Names.there(ks: List<&2, List<&2, Word(8n)>>, +x: Y.Index) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Names.known.if(Index.has(x, k), k, Names.there(rest, x))

# The names of the book that rest on a hole. An open name with no def is no hole: it is a name that no book has
def Open.over(open: List<&2, List<&2, Word(8n)>>, +x: Sh.Shelf) -> Nm.Trie<Bool>:
  match open:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{k, rest}:
      +ks = Sl.Defs.names(Sh.Shelf.defs(x))
      Names.over(ks, Marks.of(Y.Index.free(Sh.Shelf.x(x), ks, Marks.of(Names.there(Con{k, rest}, Sh.Shelf.x(x))))))

def Compiled.at(+i: D.Instance, +names: Nm.Trie<Bool>, +t: Tried) -> Compiled:
  +open = Sl.Instance.open(i)
  Compiled{i, names, Hints.bad(Sl.Instance.book(i), names), Names.marked(open, names), Open.over(open, Tried.x(t)), t, Nil{}, Nil{}}

def Compiled.with(+i: D.Instance, names: Nm.Trie<Bool>) -> Compiled:
  Compiled.at(i, names, Instance.tried(i))

# operation 1 of the contract (./search.bend has them all, with the search)
def Compiled.of(+i: D.Instance) -> Compiled:
  Compiled.with(i, Names.of(Sl.Defs.names(Sl.Instance.book(i))))

def Solver.compile(i: D.Instance, fuel: U32) -> Compiled & U32:
  (Compiled.of(i), fuel)

# operation 2 of the contract. The implied verdict changes nothing: each question gets an answer
def Solver.start(c: Compiled, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict) -> Session:
  +b = batch
  Session{c, b, b, 0n, False{}}

# after the last question the first one comes again
def Session.of(rest: List<&2, D.Question>, c: Compiled, +batch: List<&2, D.Question>, next: Nat, +again: Bool, page: Page, fuel: U32) -> Contract.Solved<Page, Session>:
  match rest:
    case Nil{}:
      Contract.Solved{page, Session{c, batch, batch, 0n, True{}}, fuel, True{}}
    case Con{q, more}:
      Contract.Solved{page, Session{c, batch, Con{q, more}, next, again}, fuel, again}

def Solver.page.of(+c: Compiled, +fuel: U32, +m: Nat, room: Bool, batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, again: Bool) -> Contract.Solved<Page, Session>:
  Session.of(
    D.Questions.drop(m, left), c, batch, Nat.add(next, m), again, Page{next, Says.of(m, left, c, room)},
    fuel)

# the compiled instance after the work, and the fuel that is left of it
type Paid is Data:
  Paid{c: Compiled, fuel: U32}

def Hints.none(hs: List<&2, Sl.Hint>) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def Names.none(ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# The instance has no hole, no def names one that is not there or is there twice (bad: Hints.bad), no name is there
# twice, and a U32 is the index of each def. Then the core that stays has one index for each def
def Instance.fits(+i: D.Instance, +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>) -> Bool:
  Bool.and(Bool.and(Hints.none(bad), Names.none(Sl.Instance.open(i))), Bool.and(Names.are_once(Sl.Defs.names(Sl.Instance.book(i)), names), Index.fits(List.length(&2, Bk.Def, Sl.Instance.book(i)))))

def Paid.of(r: Worked & Stay, i: D.Instance, names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, whole: Bool, over: Nm.Trie<Bool>, more: List<&2, Tried>, turns: List<&2, Turn>, fuel: U32) -> Paid & Stay:
  (w, st) = r
  match w:
    case Worked{n, t}:
      (Paid{Compiled{i, names, bad, whole, over, t, more, turns}, U32.min(U32.from_nat(n), fuel)}, st)

# All fuel goes to the world that the book gives. st: the core that stays with the compiled instance
def Compiled.work(c: Compiled, +fuel: U32, qs: List<&2, D.Question>, again: Bool, st: Stay) -> Paid & Stay:
  match c:
    case Compiled{+i, +names, +bad, whole, +over, t, more, turns}:
      Paid.of(Work.all(U32.to_nat(fuel), t, i, names, over, qs, again, u => Instance.fits(i, names, bad), st), i, names, bad, whole, over, more, turns, fuel)

# The core that stays with a new compiled instance: none yet. The first work makes it, for all that its questions rest on
def Compiled.stay(c: Compiled) -> Stay:
  Stay.none{}

def Glance.is_for(m: Maybe<&2, Glance>, ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match m:
    case Some{Glance{js, _, _}}:
      Names.same(js, ks)
    case None{}:
      False{}

# What rests on a name
# --------------------
#
# What a run tells of a question depends on which refused defs, holes and misnamed defs the question rests on, and on no
# other def. For many questions it is cheaper to find what rests on each of these names, once, than all that each question
# rests on.

# s: the name k, and all that rests on it
type Near is Data:
  Near{k: List<&2, Word(8n)>, s: Nm.Trie<Bool>}

def Near.put(k: List<&2, Word(8n)>, s: Maybe<&2, Nm.Trie<Bool>>, rest: Maybe<&2, List<&2, Near>>) -> Maybe<&2, List<&2, Near>>:
  match s rest:
    case Some{s} Some{rest}:
      Some{Con{Near{k, s}, rest}}
    case _ _:
      None{}

# is_there: the book has a def k. Nothing rests on another name
def Near.of(is_there: Bool, x: Sh.Shelf, k: List<&2, Word(8n)>) -> Maybe<&2, Nm.Trie<Bool>>:
  match is_there:
    case True{}:
      Sh.Shelf.gone(x, k)
    case False{}:
      Some{Nm.Trie.empty{}}

# x: with its index (Sh.Shelf.users)
def Nears.of(ks: List<&2, List<&2, Word(8n)>>, +x: Sh.Shelf) -> Maybe<&2, List<&2, Near>>:
  match ks:
    case Nil{}:
      Some{Nil{}}
    case Con{+k, rest}:
      Near.put(k, Near.of(Index.has(Sh.Shelf.x(x), k), x, k), Nears.of(rest, x))

# the names of near that one of the names ks rests on
def Nears.at(near: List<&2, Near>, +ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match near:
    case Nil{}:
      Nil{}
    case Con{Near{k, s}, rest}:
      Names.known.if(Y.Names.meet(ks, s), k, Nears.at(rest, ks))

# all that the names ks rest on, but when near is known, only the names of near among them
def Nears.part(near: Maybe<&2, List<&2, Near>>, +ks: List<&2, List<&2, Word(8n)>>, +x: Sh.Shelf) -> Part:
  match near:
    case Some{near}:
      Part.of(Nears.at(near, ks))
    case None{}:
      Names.part(ks, x)

def Whys.names(why: List<&2, Why>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match why:
    case Nil{}:
      rest
    case Con{Why{_, k, _}, more}:
      Con{k, Whys.names(more, rest)}

def Fails.names(fs: List<&2, Failed>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match fs:
    case Nil{}:
      rest
    case Con{Failed{_, why, _}, more}:
      Whys.names(why, Fails.names(more, rest))

def Hints.names(hs: List<&2, Sl.Hint>) -> List<&2, List<&2, Word(8n)>>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{h, rest}:
      Con{Hint.name(h), Hints.names(rest)}

# the names that what is told of a question depends on
def Told.names(fs: List<&2, Failed>, open: List<&2, List<&2, Word(8n)>>, bad: List<&2, Sl.Hint>) -> List<&2, List<&2, Word(8n)>>:
  Fails.names(fs, List.append(&2, List<&2, Word(8n)>, open, Hints.names(bad)))

# no look at the question is kept
def Ask.is_new(ask: Ask, +t: Tried) -> Bool:
  match ask:
    case Ask.goals{+ks}:
      Bool.not(Bool.or(Known.all(ks, Tried.parts(t), Tried.ones(t)), Glance.is_for(Nm.Trie.get(Glance, Names.key(ks), Tried.glances(t)), ks)))
    case _:
      False{}

def Asks.are_new.if(is_new: Bool, left: Nat, go: Nat -> Bool) -> Bool:
  match is_new left:
    case True{} 0n:
      True{}
    case True{} 1n+left:
      go(left)
    case False{} left:
      go(left)

# more than left of the first m questions are new
def Asks.are_new(m: Nat, qs: List<&2, D.Question>, left: Nat, +t: Tried, +names: Nm.Trie<Bool>) -> Bool:
  match m qs:
    case 1n+m Con{q, rest}:
      Asks.are_new.if(Ask.is_new(Question.ask(q, names), t), left, left => Asks.are_new(m, rest, left, t, names))
    case _ _:
      False{}

# for how many names at most it is found what rests on them. A question looks at each one
def NEAR() -> Nat:
  32n

def Nears.if(many: Bool, ks: List<&2, List<&2, Word(8n)>>, x: Sh.Shelf) -> Maybe<&2, List<&2, Near>>:
  match many:
    case True{}:
      Nears.of(ks, Sh.Shelf.users(x))
    case False{}:
      None{}

def Nears.are_few(few: Bool, many: Unit -> Bool) -> Bool:
  match few:
    case True{}:
      many(Unit{})
    case False{}:
      False{}

# the first look for a name can make the index of the shelf, so a few questions are not worth it
def Tried.near(m: Nat, qs: List<&2, D.Question>, +t: Tried, open: List<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>) -> Maybe<&2, List<&2, Near>>:
  +ks = Told.names(Tried.fails(t), open, bad)
  +n = List.length(&2, List<&2, Word(8n)>, ks)
  Nears.if(Nears.are_few(Nat.is_le(n, NEAR()), u => Asks.are_new(m, qs, Nat.add(8n, n), t, names)), ks, Tried.x(t))

def Limit.if(hs: List<&2, Sl.Hint>, limit: Unit -> List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match hs:
    case Con{h, rest}:
      Con{h, rest}
    case Nil{}:
      limit(Unit{})

# Glance.of, when a run told something of the question. c: Nears.part
def Glance.told(+t: Tried, +open: List<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, +ks: List<&2, List<&2, Word(8n)>>, +c: Part) -> Glance:
  +x = Tried.x(t)
  Glance.if(Fails.clear(Tried.fails(t), ks, c), ks, u => Limit.if(Names.hints(ks, names, bad, Tried.fails(t), c, open), v => Limit.hints(Part.book(Names.part(ks, x), x), open)))

def Tried.glance.put(told: Bool, k: Unit -> Glance, t: Tried, +ks: List<&2, List<&2, Word(8n)>>) -> Tried:
  match told t:
    case True{} Tried{world, x, parts, ones, fails, runs, glances}:
      Tried{world, x, parts, ones, fails, runs, Nm.Trie.set(Glance, Names.key(ks), Some{k(Unit{})}, glances)}
    case False{} t:
      t

def Tried.glance.new(seen: Bool, +t: Tried, +open: List<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, near: Maybe<&2, List<&2, Near>>, +ks: List<&2, List<&2, Word(8n)>>) -> Tried:
  match seen:
    case True{}:
      t
    case False{}:
      +c = Nears.part(near, ks, Tried.x(t))
      Tried.glance.put(Fails.told(Tried.fails(t), ks, c, open), u => Glance.told(t, open, names, bad, ks, c), t, ks)

# keeps what the runs told of the question
def Ask.glance(ask: Ask, +t: Tried, open: List<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, near: Maybe<&2, List<&2, Near>>) -> Tried:
  match ask:
    case Ask.goals{+ks}:
      Tried.glance.new(Bool.or(Known.all(ks, Tried.parts(t), Tried.ones(t)), Glance.is_for(Nm.Trie.get(Glance, Names.key(ks), Tried.glances(t)), ks)), t, open, names, bad, near, ks)
    case _:
      t

# for the first m questions
def Tried.glance(m: Nat, qs: List<&2, D.Question>, t: Tried, +open: List<&2, List<&2, Word(8n)>>, +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +near: Maybe<&2, List<&2, Near>>) -> Tried:
  match m qs:
    case 1n+m Con{q, rest}:
      Tried.glance(m, rest, Ask.glance(Question.ask(q, names), t, open, names, bad, near), open, names, bad, near)
    case _ _:
      t

def Tried.glance.if(told: Bool, +m: Nat, +qs: List<&2, D.Question>, +t: Tried, +open: List<&2, List<&2, Word(8n)>>, +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>) -> Tried:
  match told:
    case True{}:
      Tried.glance(m, qs, t, open, names, bad, Tried.near(m, qs, t, open, names, bad))
    case False{}:
      t

def Fails.any(fs: List<&2, Failed>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def Compiled.glance(c: Compiled, m: Nat, qs: List<&2, D.Question>) -> Compiled:
  match c:
    case Compiled{+i, +names, +bad, whole, over, +t, more, turns}:
      Compiled{i, names, bad, whole, over, Tried.glance.if(Fails.any(Tried.fails(t)), m, qs, t, Sl.Instance.open(i), names, bad), more, turns}

# operation 4 of the contract
def Solver.end(s: Session) -> Compiled & List<&2, D.Question>:
  match s:
    case Session{c, batch, _, _, _}:
      (c, batch)

def Compiled.i(c: Compiled) -> D.Instance:
  match c:
    case Compiled{i, _, _, _, _, _, _, _}:
      i
