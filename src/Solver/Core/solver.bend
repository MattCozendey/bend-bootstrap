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
# a body for each hole. In it, the core gets the defs that some questions rest on as a book of their own, and says
# a letter for each one. This costs one unit of fuel for each def, and the core starts when all of them are paid. What
# is paid and what the core said stay in the compiled instance.

# Types
# -----

# some defs of a filled book: their names in the order of the book, and the set of these
type Part is Data:
  Part{ks: List<&2, List<&2, Word(8n)>>, s: Nm.Trie<Bool>}

# the core said the byte b, and not 1, of the def k, which has the index j in its part
type Why is Data:
  Why{j: Nat, k: List<&2, Word(8n)>, b: Word(8n)}

# A part that the core does not accept: what the defs of the names asked rest on. last: larger sizes of the core can not
# help. all: what the core said of each def that it did not accept. hints: for each def that can not be proven as it is,
# and for each one that rests on such a def, why not
type Failed is Data:
  Failed{asked: List<&2, List<&2, Word(8n)>>, last: Bool, all: List<&2, Sl.Hint>, hints: Nm.Trie<Sl.Hint>}

# The part that the defs of the names asked rest on, which the core is to be asked about. big: with the largest sizes
# of the core, since it gave up with less. left: how many units of fuel are not paid, of which there is always one
type Run is Data:
  Run{asked: List<&2, List<&2, Word(8n)>>, p: Part, big: Bool, left: Nat}

# all that is known in one world. parts: the core accepts each one
type Tried is Data:
  Tried{world: List<&2, Bk.Term>, parts: List<&2, Part>, fails: List<&2, Failed>, runs: List<&2, Run>}

# names: the names of the defs of the instance, each with whether two defs have it. whole: each hole is one of them.
# t: the world of the bodies that the book has for its holes. more: other worlds
type Compiled is Data:
  Compiled{i: S.Instance, names: Nm.Trie<Bool>, whole: Bool, t: Tried, more: List<&2, Tried>}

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

def Part.of(+ks: List<&2, List<&2, Word(8n)>>) -> Part:
  Part{ks, Marks.of(ks)}

def Part.book(p: Part, i: S.Instance, world: List<&2, Bk.Term>) -> List<&2, Bk.Def>:
  match p:
    case Part{_, s}:
      Defs.part(D.Instance.fill(i, world), s)

def Part.size(p: Part) -> Nat:
  match p:
    case Part{ks, _}:
      List.length(&2, List<&2, Word(8n)>, ks)

def Part.has(p: Part, k: List<&2, Word(8n)>) -> Bool:
  match p:
    case Part{_, s}:
      Y.Marks.has(k, s)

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

def Name.bad(m: Maybe<&2, Bool>, k: List<&2, Word(8n)>, rest: Maybe<&2, Misnamed>) -> Maybe<&2, Misnamed>:
  match m:
    case Some{False{}}:
      rest
    case Some{True{}}:
      Some{Misnamed{True{}, k}}
    case None{}:
      Some{Misnamed{False{}, k}}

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

def Hint.or(m: Maybe<&2, Sl.Hint>, rest: Maybe<&2, Sl.Hint>) -> Maybe<&2, Sl.Hint>:
  match m:
    case Some{h}:
      Some{h}
    case None{}:
      rest

# why the def can not be proven, when that is known
def Fails.hint(fs: List<&2, Failed>, +k: List<&2, Word(8n)>) -> Maybe<&2, Sl.Hint>:
  match fs:
    case Nil{}:
      None{}
    case Con{Failed{_, _, _, hints}, rest}:
      Hint.or(Nm.Trie.get(Sl.Hint, k, hints), Fails.hint(rest, k))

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

def Hint.cons(m: Maybe<&2, Sl.Hint>, rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match m:
    case None{}:
      rest
    case Some{h}:
      Con{h, rest}

# why the defs can not be proven
def Hints.of(ks: List<&2, List<&2, Word(8n)>>, +fs: List<&2, Failed>) -> List<&2, Sl.Hint>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Hint.cons(Fails.hint(fs, k), Hints.of(rest, fs))

def Names.same(a: List<&2, List<&2, Word(8n)>>, b: List<&2, List<&2, Word(8n)>>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{j, a} Con{k, b}:
      Bool.and(Sd.Name.is_eq(j, k), Names.same(a, b))
    case _ _:
      False{}

def Failed.if(is_it: Bool, all: List<&2, Sl.Hint>, rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match is_it:
    case True{}:
      List.append(&2, Sl.Hint, all, rest)
    case False{}:
      rest

# what the core said of all that the defs of these names rest on, when it was asked about just that
def Fails.own(fs: List<&2, Failed>, +ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Sl.Hint>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Failed{asked, _, all, _}, rest}:
      Failed.if(Names.same(asked, ks), all, Fails.own(rest, ks))

# what the failures say of why these defs are not all proven
def Fails.hints(+fs: List<&2, Failed>, +ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Sl.Hint>:
  Hints.once(List.append(&2, Sl.Hint, Fails.own(fs, ks), Hints.of(ks, fs)), Nm.Trie.empty{})

def Hints.any(hs: List<&2, Sl.Hint>) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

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
def Names.hints(+ks: List<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>, fs: List<&2, Failed>) -> List<&2, Sl.Hint>:
  Twice.put(Names.twice(ks, names), Fails.hints(fs, ks))

# Fuel
# ----

# one unit for each def
def Run.of(asked: List<&2, List<&2, Word(8n)>>, big: Bool, +p: Part) -> Run:
  Run{asked, p, big, U32.to_nat(U32.from_nat(Part.size(p)))}

def Fails.have(fs: List<&2, Failed>, +ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{Failed{asked, _, _, _}, rest}:
      Bool.or(Names.same(asked, ks), Fails.have(rest, ks))

# all that the defs of the names rest on
def Names.part(ks: List<&2, List<&2, Word(8n)>>, i: S.Instance, world: List<&2, Bk.Term>) -> Part:
  Part.of(Y.Rest.names(D.Instance.fill(i, world), Marks.of(ks)))

# a run for the defs of the names. When there was one, the core gave up in it
def Run.new(+ks: List<&2, List<&2, Word(8n)>>, fs: List<&2, Failed>, i: S.Instance, world: List<&2, Bk.Term>) -> Run:
  Run.of(ks, Fails.have(fs, ks), Names.part(ks, i, world))

def Run.is_for(r: Run, ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match r:
    case Run{asked, _, _, _}:
      Names.same(asked, ks)

def Run.units(r: Run) -> U32:
  match r:
    case Run{_, _, _, 0n}:
      1
    case Run{_, _, _, 1n+left}:
      U32.from_nat(1n+left)

# a run, and the ones that wait
type Taken is Data:
  Taken{r: Run, runs: List<&2, Run>}

def Taken.if(is_it: Bool, r: Run, runs: List<&2, Run>, rest: Taken) -> Taken:
  match is_it rest:
    case True{} _:
      Taken{r, runs}
    case False{} Taken{s, more}:
      Taken{s, Con{r, more}}

def Taken.r(x: Taken) -> Run:
  match x:
    case Taken{r, _}:
      r

# the first run for these names, or else a new one
def Runs.take(runs: List<&2, Run>, +ks: List<&2, List<&2, Word(8n)>>, new: Run) -> Taken:
  match runs:
    case Nil{}:
      Taken{new, Nil{}}
    case Con{+r, +rest}:
      Taken.if(Run.is_for(r, ks), r, rest, Runs.take(rest, ks, new))

def Name.first(ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match ks:
    case Con{k, _}:
      k
    case Nil{}:
      Nil{}

def Fuel.if(hs: List<&2, Sl.Hint>, fuel: Unit -> Sl.Hint) -> List<&2, Sl.Hint>:
  match hs:
    case Con{h, rest}:
      Con{h, rest}
    case Nil{}:
      [fuel(Unit{})]

# why the defs are not all proven: what is known, or else what the core costs that is asked about all they rest on
def Tried.hints(t: Tried, +i: S.Instance, names: Nm.Trie<Bool>, +ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Sl.Hint>:
  match t:
    case Tried{+world, _, +fs, +runs}:
      Fuel.if(Names.hints(ks, names, fs), u => Sl.Hint.fuel{Name.first(ks), Run.units(Taken.r(Runs.take(runs, ks, Run.new(ks, fs, i, world))))})

# Answers
# -------

def Told.of(room: Bool, world: List<&2, Bk.Term>) -> Maybe<&2, List<&2, Bk.Term>>:
  match room:
    case True{}:
      Some{world}
    case False{}:
      None{}

def Say.if(by: Bool, room: Bool, world: List<&2, Bk.Term>, rest: Unit -> Say) -> Say:
  match by:
    case True{}:
      Say.found{Told.of(room, world)}
    case False{}:
      rest(Unit{})

# the first world in which each def of the names is of a part that the core accepts. room: the limits allow a
# witness
def Tried.say(ts: List<&2, Tried>, +ks: List<&2, List<&2, Word(8n)>>, +room: Bool, rest: Unit -> Say) -> Say:
  match ts:
    case Nil{}:
      rest(Unit{})
    case Con{Tried{world, ps, _, _}, more}:
      Say.if(Parts.all(ks, ps), room, world, u => Tried.say(more, ks, room, rest))

def Ask.say(ask: Ask, +i: S.Instance, +names: Nm.Trie<Bool>, whole: Bool, +t: Tried, more: List<&2, Tried>, room: Bool) -> Say:
  match ask:
    case Ask.bad{m}:
      Say.unknown{[Misnamed.hint(m, None{})]}
    case Ask.open{at, tag}:
      Say.unknown{[Sl.Hint.open{at, tag}]}
    case Ask.goals{+ks}:
      Tried.say(Con{t, more}, ks, room, u => Say.unknown{
        Goals.put(Bool.and(whole, Bool.and(Names.are_once(ks, names), Names.within(ks, Sl.Instance.open(i)))), i, Tried.hints(t, i, names, ks))})

def Say.of(c: Compiled, q: S.Question, room: Bool) -> Say:
  match c:
    case Compiled{i, +names, whole, t, more}:
      Ask.say(Question.ask(q, names), i, names, whole, t, more, room)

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

# whether it is known of the defs that all are proven, or why not
def Names.are_told(+ks: List<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>, ps: List<&2, Part>, fs: List<&2, Failed>) -> Bool:
  Bool.or(Parts.all(ks, ps), Hints.any(Names.hints(ks, names, fs)))

def Failed.asked(f: Failed) -> List<&2, List<&2, Word(8n)>>:
  match f:
    case Failed{asked, _, _, _}:
      asked

def Failed.is_last(f: Failed, ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match f:
    case Failed{asked, last, _, _}:
      Bool.and(last, Names.same(asked, ks))

def Fails.are_last(fs: List<&2, Failed>, +ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{f, rest}:
      Bool.or(Failed.is_last(f, ks), Fails.are_last(rest, ks))

# whether the defs are all proven, or the core said all that it can say of what they rest on
def Names.are_done(+ks: List<&2, List<&2, Word(8n)>>, ps: List<&2, Part>, fs: List<&2, Failed>) -> Bool:
  Bool.or(Parts.all(ks, ps), Fails.are_last(fs, ks))

def Wants.if(told: Bool, ks: List<&2, List<&2, Word(8n)>>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match told:
    case True{}:
      rest
    case False{}:
      List.append(&2, List<&2, Word(8n)>, ks, rest)

def Wants.ask(ask: Ask, names: Nm.Trie<Bool>, ps: List<&2, Part>, fs: List<&2, Failed>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ask:
    case Ask.goals{+ks}:
      Wants.if(Names.are_told(ks, names, ps, fs), ks, rest)
    case _:
      rest

# the defs of all questions of which nothing is told yet: the core is asked about them at once
def Wants.of(qs: List<&2, S.Question>, +names: Nm.Trie<Bool>, +ps: List<&2, Part>, +fs: List<&2, Failed>) -> List<&2, List<&2, Word(8n)>>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{q, rest}:
      Wants.ask(Question.ask(q, names), names, ps, fs, Wants.of(rest, names, ps, fs))

def Own.if(done: Bool, ks: List<&2, List<&2, Word(8n)>>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match done:
    case True{}:
      rest
    case False{}:
      ks

def Own.ask(ask: Ask, ps: List<&2, Part>, fs: List<&2, Failed>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ask:
    case Ask.goals{+ks}:
      Own.if(Names.are_done(ks, ps, fs), ks, rest)
    case _:
      rest

# the defs of the first question that is not done, or else rest
def Own.of(qs: List<&2, S.Question>, +names: Nm.Trie<Bool>, +ps: List<&2, Part>, +fs: List<&2, Failed>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match qs:
    case Nil{}:
      rest
    case Con{q, more}:
      Own.ask(Question.ask(q, names), ps, fs, Own.of(more, names, ps, fs, rest))

# what the core is to be asked about. again: each question had an answer, so who asks for more wants all that the core
# says of each one
def Want.of(again: Bool, +qs: List<&2, S.Question>, +names: Nm.Trie<Bool>, +ps: List<&2, Part>, +fs: List<&2, Failed>) -> List<&2, List<&2, Word(8n)>>:
  match again:
    case True{}:
      Own.of(qs, names, ps, fs, Nil{})
    case False{}:
      Wants.of(qs, names, ps, fs)

# What the core says of a part
# ---------------------------

# the index i is a U32
def Index.fits(+i: Nat) -> Bool:
  Nat.is_eq(i, U32.to_nat(U32.add(0, U32.from_nat(i))))

def Byte.is_one(b: Word(8n)) -> Bool:
  Sd.Byte.is_eq(b, Sd.Byte.from_u32(49))

# The sizes that fit the book: 2^22 terms, 2^18 names and 2^21 bytes of names are enough for our own one. When they are
# too small, the core gives up, and the largest sizes come
def Sizes.fit(big: Bool, many: Bool) -> Sl.Sizes:
  match big many:
    case True{} _:
      Sl.Sizes{24, 24, 24, 24}
    case False{} True{}:
      Sl.Sizes{22, 21, 18, 21}
    case False{} False{}:
      Sl.Sizes{21, 19, 17, 19}

def Sizes.of(big: Bool, ds: List<&2, Bk.Def>) -> Sl.Sizes:
  Sizes.fit(big, Nat.is_gt(List.length(&2, Bk.Def, ds), 1024n))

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

# why: the defs that the core did not accept, the last one first. clean: it accepted all defs. gave_up: it gave up at one
type Heard is Data:
  Heard{why: List<&2, Why>, clean: Bool, gave_up: Bool}

# bad: the letter is not a 1, and the index is one that a command can name
def Why.put(bad: Bool, k: List<&2, Word(8n)>, j: Nat, b: Word(8n), why: List<&2, Why>) -> List<&2, Why>:
  match bad:
    case True{}:
      Con{Why{j, k, b}, why}
    case False{}:
      why

# the defs from the index from on, and their letters
def Heard.of(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>, +from: Nat, why: List<&2, Why>, clean: Bool, gave_up: Bool) -> Heard:
  match ds bs:
    case Nil{} _:
      Heard{why, clean, gave_up}
    case Con{_, _} Nil{}:
      Heard{why, False{}, True{}}
    case Con{d, rest} Con{+b, more}:
      +one = Byte.is_one(b)
      +fits = Index.fits(from)
      Heard.of(rest, more, 1n+from, Why.put(Bool.and(fits, Bool.not(one)), L.Def.name(d), from, b, why), Bool.and(clean, Bool.and(fits, one)),
        Bool.or(gave_up, Sl.Letter.gives_up(Sd.Byte.to_u32(b))))

def Core.heard(n: Sl.Sizes, +ds: List<&2, Bk.Def>) -> Heard:
  Heard.of(ds, Core.letters(n, ds), 0n, Nil{}, True{}, False{})

# what the core says of the part
def Part.heard(p: Part, +big: Bool, i: S.Instance, world: List<&2, Bk.Term>) -> Heard:
  +ds = Part.book(p, i, world)
  Core.heard(Sizes.of(big, ds), ds)

# Why a part fails
# ----------------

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

def Name.is_closed(+k: List<&2, Word(8n)>, s: Nm.Trie<Bool>, names: Nm.Trie<Bool>) -> Bool:
  Bool.or(Y.Marks.has(k, s), Bool.not(Y.Marks.has(k, names)))

# each name in the term is in s, or no def of the book has it
def Term.closed(t: Bk.Term, +s: Nm.Trie<Bool>, +names: Nm.Trie<Bool>) -> Bool:
  match t:
    case Bk.Term.Ref{k}:
      Name.is_closed(k, s, names)
    case Bk.Term.Ann{x, T}:
      Bool.and(Term.closed(x, s, names), Term.closed(T, s, names))
    case Bk.Term.Let{_, v, f}:
      Bool.and(Term.closed(v, s, names), Term.closed(f, s, names))
    case Bk.Term.Typ{q}:
      Term.closed(q, s, names)
    case Bk.Term.Min{a, b}:
      Bool.and(Term.closed(a, s, names), Term.closed(b, s, names))
    case Bk.Term.All{_, A, B}:
      Bool.and(Term.closed(A, s, names), Term.closed(B, s, names))
    case Bk.Term.Lam{_, f}:
      Term.closed(f, s, names)
    case Bk.Term.App{_, f, x}:
      Bool.and(Term.closed(f, s, names), Term.closed(x, s, names))
    case Bk.Term.Sig{_, A, B}:
      Bool.and(Term.closed(A, s, names), Term.closed(B, s, names))
    case Bk.Term.Tup{_, a, b}:
      Bool.and(Term.closed(a, s, names), Term.closed(b, s, names))
    case Bk.Term.Prj{h}:
      Term.closed(h, s, names)
    case Bk.Term.Mat{_, h, m}:
      Bool.and(Term.closed(h, s, names), Term.closed(m, s, names))
    case Bk.Term.Eql{a, b, T}:
      Bool.and(Term.closed(a, s, names), Bool.and(Term.closed(b, s, names), Term.closed(T, s, names)))
    case Bk.Term.Rwt{e, P, f}:
      Bool.and(Term.closed(e, s, names), Bool.and(Term.closed(P, s, names), Term.closed(f, s, names)))
    case _:
      True{}

def Defs.closed(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>, +names: Nm.Trie<Bool>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{_, T, v, _}, rest}:
      Bool.and(Term.closed(T, s, names), Bool.and(Term.closed(v, s, names), Defs.closed(rest, s, names)))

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

def Def.bad(is_in: Bool, k: List<&2, Word(8n)>, T: Bk.Term, v: Bk.Term, +names: Nm.Trie<Bool>) -> Maybe<&2, Sl.Hint>:
  match is_in:
    case True{}:
      Hint.bad(Term.bad(T, names, Term.bad(v, names, None{})), k)
    case False{}:
      None{}

# a hint for each def with a name in s that names a misnamed one
def Hints.bad(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>, +names: Nm.Trie<Bool>) -> List<&2, Sl.Hint>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, _}, rest}:
      Hint.cons(Def.bad(Y.Marks.has(k, s), k, T, v, names), Hints.bad(rest, s, names))

def Hint.said.if(refuses: Bool, choices: List<&2, Sl.Choice>, k: List<&2, Word(8n)>, b: Word(8n)) -> Sl.Hint:
  match refuses:
    case True{}:
      Sl.Hint.refused{choices, k, b}
    case False{}:
      Sl.Hint.gave_up{choices, k, b}

def Why.hint(w: Why, choices: List<&2, Sl.Choice>) -> Sl.Hint:
  match w:
    case Why{_, k, +b}:
      Hint.said.if(Sl.Letter.refuses(Sd.Byte.to_u32(b)), choices, k, b)

# what the core said of the defs that it did not accept, the first one first
def Hints.said(why: List<&2, Why>, +choices: List<&2, Sl.Choice>, rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match why:
    case Nil{}:
      rest
    case Con{w, more}:
      Hints.said(more, choices, Con{Why.hint(w, choices), rest})

# What the core said of a part holds in each world with the same bodies in it, when the part has all defs that it
# names, and no hole of it is there twice (sure). bad: what is known without the core
def Hints.first(sure: Bool, choices: List<&2, Sl.Choice>, why: List<&2, Why>, bad: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match sure:
    case True{}:
      Hints.said(why, choices, bad)
    case False{}:
      bad

def Hints.of_part(+s: Nm.Trie<Bool>, +ds: List<&2, Bk.Def>, i: S.Instance, +names: Nm.Trie<Bool>, why: List<&2, Why>) -> List<&2, Sl.Hint>:
  match i:
    case S.Instance{+book, +open}:
      +choices = Choices.of(ds, open)
      Hints.first(Bool.and(Defs.closed(ds, s, names), Sl.Choices.fit(choices, open, Sl.Defs.names(book))), choices, why, Hints.bad(book, s, names))

def Hints.trie(hs: List<&2, Sl.Hint>) -> Nm.Trie<Sl.Hint>:
  match hs:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{+h, rest}:
      Nm.Trie.set(Sl.Hint, Hint.name(h), Some{h}, Hints.trie(rest))

# why a def that the term names can not be proven, or else rest
def Term.hint(t: Bk.Term, +s: Nm.Trie<Sl.Hint>, rest: Maybe<&2, Sl.Hint>) -> Maybe<&2, Sl.Hint>:
  match t:
    case Bk.Term.Ref{+k}:
      Hint.or(Nm.Trie.get(Sl.Hint, k, s), rest)
    case Bk.Term.Ann{x, T}:
      Term.hint(x, s, Term.hint(T, s, rest))
    case Bk.Term.Let{_, v, f}:
      Term.hint(v, s, Term.hint(f, s, rest))
    case Bk.Term.Typ{q}:
      Term.hint(q, s, rest)
    case Bk.Term.Min{a, b}:
      Term.hint(a, s, Term.hint(b, s, rest))
    case Bk.Term.All{_, A, B}:
      Term.hint(A, s, Term.hint(B, s, rest))
    case Bk.Term.Lam{_, f}:
      Term.hint(f, s, rest)
    case Bk.Term.App{_, f, x}:
      Term.hint(f, s, Term.hint(x, s, rest))
    case Bk.Term.Sig{_, A, B}:
      Term.hint(A, s, Term.hint(B, s, rest))
    case Bk.Term.Tup{_, a, b}:
      Term.hint(a, s, Term.hint(b, s, rest))
    case Bk.Term.Prj{h}:
      Term.hint(h, s, rest)
    case Bk.Term.Mat{_, h, m}:
      Term.hint(h, s, Term.hint(m, s, rest))
    case Bk.Term.Eql{a, b, T}:
      Term.hint(a, s, Term.hint(b, s, Term.hint(T, s, rest)))
    case Bk.Term.Rwt{e, P, f}:
      Term.hint(e, s, Term.hint(P, s, Term.hint(f, s, rest)))
    case _:
      rest

# hints, and whether a pass over some defs added to them
type Passed is Data:
  Passed{hints: Nm.Trie<Sl.Hint>, more: Bool}

def Pass.put(known: Bool, h: Maybe<&2, Sl.Hint>, k: List<&2, Word(8n)>, hints: Nm.Trie<Sl.Hint>, more: Bool) -> Passed:
  match known h:
    case False{} Some{h}:
      Passed{Nm.Trie.set(Sl.Hint, k, Some{h}, hints), True{}}
    case _ _:
      Passed{hints, more}

def Hints.pass(ds: List<&2, Bk.Def>, x: Passed) -> Passed:
  match ds x:
    case Nil{} x:
      x
    case Con{Bk.Def{+k, T, v, _}, rest} Passed{+hints, more}:
      Hints.pass(rest, Pass.put(
        Maybe.is_some(&2, Sl.Hint, Nm.Trie.get(Sl.Hint, k, hints)), Term.hint(T, hints, Term.hint(v, hints, None{})), k, hints, more))

# at most n passes. After one that adds nothing, each other def names no def that has a hint
def Hints.close(n: Nat, +ds: List<&2, Bk.Def>, x: Passed) -> Nm.Trie<Sl.Hint>:
  match n x:
    case 1n+m Passed{hints, True{}}:
      Hints.close(m, ds, Hints.pass(ds, Passed{hints, False{}}))
    case _ Passed{hints, _}:
      hints

# the part, which the core did not accept, with the book ds
def Failed.of(asked: List<&2, List<&2, Word(8n)>>, last: Bool, p: Part, +ds: List<&2, Bk.Def>, i: S.Instance, names: Nm.Trie<Bool>, why: List<&2, Why>) -> Failed:
  match p:
    case Part{_, +s}:
      +all = Hints.of_part(s, ds, i, names, why)
      Failed{asked, last, all, Hints.close(List.length(&2, Bk.Def, ds), ds, Passed{Hints.trie(all), True{}})}

# Work
# ----

# what is done in a world: nothing is wanted, or a run is paid
type Work is Data:
  Work.idle{t: Tried}
  Work.run{t: Tried, r: Run}

def Work.taken(x: Taken, world: List<&2, Bk.Term>, parts: List<&2, Part>, fails: List<&2, Failed>) -> Work:
  match x:
    case Taken{r, runs}:
      Work.run{Tried{world, parts, fails, runs}, r}

def Work.want(ks: List<&2, List<&2, Word(8n)>>, i: S.Instance, +world: List<&2, Bk.Term>, parts: List<&2, Part>, +fails: List<&2, Failed>, runs: List<&2, Run>) -> Work:
  match ks:
    case Nil{}:
      Work.idle{Tried{world, parts, fails, runs}}
    case Con{+k, +rest}:
      Work.taken(Runs.take(runs, Con{k, rest}, Run.new(Con{k, rest}, fails, i, world)), world, parts, fails)

def Work.of(t: Tried, i: S.Instance, names: Nm.Trie<Bool>, qs: List<&2, S.Question>, again: Bool) -> Work:
  match t:
    case Tried{world, +parts, +fails, runs}:
      Work.want(Want.of(again, qs, names, parts, fails), i, world, parts, fails, runs)

def Fails.add(fs: List<&2, Failed>, f: Failed) -> List<&2, Failed>:
  match fs:
    case Nil{}:
      [f]
    case Con{x, rest}:
      Con{x, Fails.add(rest, f)}

def Tried.wait(t: Tried, r: Run) -> Tried:
  match t:
    case Tried{world, parts, fails, runs}:
      Tried{world, parts, fails, Con{r, runs}}

# The world after what the core said of the part, which has the defs ds. A new failure is the last one, so that what a
# question was told stays
def Tried.heard(x: Heard, big: Bool, asked: List<&2, List<&2, Word(8n)>>, p: Part, ds: List<&2, Bk.Def>, i: S.Instance, names: Nm.Trie<Bool>, t: Tried) -> Tried:
  match x t:
    case Heard{_, True{}, _} Tried{world, parts, fails, runs}:
      Tried{world, Con{p, parts}, fails, runs}
    case Heard{why, False{}, gave_up} Tried{world, parts, fails, runs}:
      Tried{world, parts, Fails.add(fails, Failed.of(asked, Bool.or(big, Bool.not(gave_up)), p, ds, i, names, why)), runs}

def Tried.world(t: Tried) -> List<&2, Bk.Term>:
  match t:
    case Tried{world, _, _, _}:
      world

def Tried.run(asked: List<&2, List<&2, Word(8n)>>, +p: Part, +big: Bool, +t: Tried, +i: S.Instance, names: Nm.Trie<Bool>) -> Tried:
  +world = Tried.world(t)
  Tried.heard(Part.heard(p, big, i, world), big, asked, p, Part.book(p, i, world), i, names, t)

# one more unit is paid. The last one starts the core
def Work.pay(r: Run, t: Tried, +i: S.Instance, +names: Nm.Trie<Bool>, qs: List<&2, S.Question>, again: Bool) -> Work:
  match r:
    case Run{asked, p, big, 1n+(1n+left)}:
      Work.run{t, Run{asked, p, big, 1n+left}}
    case Run{asked, p, big, _}:
      Work.of(Tried.run(asked, p, big, t, i, names), i, names, qs, again)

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

def Instance.tried(i: S.Instance) -> Tried:
  match i:
    case S.Instance{ds, open}:
      Tried{World.given(open, ds), Nil{}, Nil{}, Nil{}}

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
  Compiled{i, names, Names.marked(Sl.Instance.open(i), names), Instance.tried(i), Nil{}}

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

def Paid.of(w: Worked, i: S.Instance, names: Nm.Trie<Bool>, whole: Bool, more: List<&2, Tried>, fuel: U32) -> Paid:
  match w:
    case Worked{n, t}:
      Paid{Compiled{i, names, whole, t, more}, U32.min(U32.from_nat(n), fuel)}

# all fuel goes to the world that the book gives
def Compiled.work(c: Compiled, +fuel: U32, qs: List<&2, S.Question>, again: Bool) -> Paid:
  match c:
    case Compiled{+i, +names, whole, t, more}:
      Paid.of(Work.all(U32.to_nat(fuel), t, i, names, qs, again), i, names, whole, more, fuel)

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
    case Compiled{i, _, _, _, _}:
      i

# the compiled instance after a change. Nothing of the old one stays yet
def Solver.edit(c: Compiled, change: Sl.Change) -> Compiled:
  Compiled.of(Sl.Instance.change(Compiled.i(c), change))
