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
# a letter for each one: one unit of fuel each. All that it said stays in the compiled instance, also when the fuel
# ends in the middle.

# Types
# -----

# some defs of a filled book: their names in the order of the book, and the set of these
type Part is Data:
  Part{ks: List<&2, List<&2, Word(8n)>>, s: Nm.Trie<Bool>}

# the core said the byte b, and not 1, of the def k, which has the index j in its part
type Why is Data:
  Why{j: Nat, k: List<&2, Word(8n)>, b: Word(8n)}

# A part that the core does not accept. hints: for each def of it that can not be proven as it is, and for each one
# that rests on such a def, why not
type Failed is Data:
  Failed{p: Part, hints: Nm.Trie<Sl.Hint>}

# A part that the core is asked about. rest: its defs from the index from on, not asked yet. clean: each def before
# them has a 1
type Run is Data:
  Run{p: Part, rest: List<&2, Bk.Def>, from: Nat, why: Nm.Trie<Why>, clean: Bool}

# all that is known in one world. parts: the core accepts each one
type Tried is Data:
  Tried{world: List<&2, Bk.Term>, parts: List<&2, Part>, fails: List<&2, Failed>, runs: List<&2, Run>}

# names: the names of the defs of the instance, each with whether two defs have it. whole: each hole is one of them.
# t: the world of the bodies that the book has for its holes. more: other worlds
type Compiled is Data:
  Compiled{i: S.Instance, names: Nm.Trie<Bool>, whole: Bool, t: Tried, more: List<&2, Tried>}

# the answer to one question. told: the bodies, when the limits allow a witness
type Say is Data:
  Say.found{told: List<&2, List<&2, Bk.Term>>}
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

# what a question asks. bad: it has such a name. open: there is no way yet to establish the tag. goals: that each def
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

# the first misnamed one of the question
def Asked.bad(asked: List<&2, S.Asked>, +names: Nm.Trie<Bool>) -> Maybe<&2, Misnamed>:
  match asked:
    case Nil{}:
      None{}
    case Con{S.Asked{S.Position{+k, _}, _}, rest}:
      Name.bad(Nm.Trie.get(Bool, k, names), k, Asked.bad(rest, names))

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
    case Con{Failed{_, hints}, rest}:
      Hint.or(Nm.Trie.get(Sl.Hint, k, hints), Fails.hint(rest, k))

def Def.is_known(+k: List<&2, Word(8n)>, parts: List<&2, Part>, fails: List<&2, Failed>) -> Bool:
  Bool.or(Parts.has(parts, k), Maybe.is_some(&2, Sl.Hint, Fails.hint(fails, k)))

# Hints
# -----

def Names.within(ks: List<&2, List<&2, Word(8n)>>, +open: List<&2, List<&2, Word(8n)>>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.and(Th.Names.has(open, k), Names.within(rest, open))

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

def Hint.put(seen: Bool, h: Sl.Hint, rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match seen:
    case True{}:
      rest
    case False{}:
      Con{h, rest}

# the hint, unless one that speaks of the same def is listed already
def Hint.once(m: Maybe<&2, Sl.Hint>, +seen: Nm.Trie<Bool>, go: Nm.Trie<Bool> -> List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match m:
    case None{}:
      go(seen)
    case Some{+h}:
      +k = Hint.name(h)
      Hint.put(Y.Marks.has(k, seen), h, go(Y.Marks.put(k, seen)))

# why the defs can not be proven, and then the hints last
def Hints.of(ks: List<&2, List<&2, Word(8n)>>, +fs: List<&2, Failed>, seen: Nm.Trie<Bool>, last: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match ks:
    case Nil{}:
      last
    case Con{k, rest}:
      Hint.once(Fails.hint(fs, k), seen, s => Hints.of(rest, fs, s, last))

def Fuel.if(known: Bool, k: List<&2, Word(8n)>, rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match known:
    case True{}:
      rest
    case False{}:
      [Sl.Hint.fuel{k}]

# the first def that nothing is known of
def Fuel.at(ks: List<&2, List<&2, Word(8n)>>, +ps: List<&2, Part>, +fs: List<&2, Failed>) -> List<&2, Sl.Hint>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Fuel.if(Def.is_known(k, ps, fs), k, Fuel.at(rest, ps, fs))

def Fuel.of(spent: Bool, ks: List<&2, List<&2, Word(8n)>>, ps: List<&2, Part>, fs: List<&2, Failed>) -> List<&2, Sl.Hint>:
  match spent:
    case True{}:
      Fuel.at(ks, ps, fs)
    case False{}:
      Nil{}

# spent: the page has no fuel left
def Tried.hints(t: Tried, spent: Bool, +ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Sl.Hint>:
  match t:
    case Tried{_, ps, +fs, _}:
      Hints.of(ks, fs, Nm.Trie.empty{}, Fuel.of(spent, ks, ps, fs))

def Misnamed.hint(m: Misnamed, by: Maybe<&2, List<&2, Word(8n)>>) -> Sl.Hint:
  match m:
    case Misnamed{True{}, k}:
      Sl.Hint.twice{by, k}
    case Misnamed{False{}, k}:
      Sl.Hint.missing{by, k}

# Answers
# -------

def Told.of(room: Bool, world: List<&2, Bk.Term>) -> List<&2, List<&2, Bk.Term>>:
  match room:
    case True{}:
      [world]
    case False{}:
      Nil{}

def Say.if(by: Bool, room: Bool, world: List<&2, Bk.Term>, rest: Say) -> Say:
  match by:
    case True{}:
      Say.found{Told.of(room, world)}
    case False{}:
      rest

# the first world in which each def of the names is of a part that the core accepts. room: the limits allow a
# witness
def Tried.say(ts: List<&2, Tried>, +ks: List<&2, List<&2, Word(8n)>>, +room: Bool, rest: Say) -> Say:
  match ts:
    case Nil{}:
      rest
    case Con{Tried{world, ps, _, _}, more}:
      Say.if(Parts.all(ks, ps), room, world, Tried.say(more, ks, room, rest))

def Ask.say(ask: Ask, +i: S.Instance, whole: Bool, +t: Tried, more: List<&2, Tried>, room: Bool, spent: Bool) -> Say:
  match ask:
    case Ask.bad{m}:
      Say.unknown{[Misnamed.hint(m, None{})]}
    case Ask.open{at, tag}:
      Say.unknown{[Sl.Hint.open{at, tag}]}
    case Ask.goals{+ks}:
      Tried.say(Con{t, more}, ks, room, Say.unknown{
        Goals.put(Bool.and(whole, Names.within(ks, Sl.Instance.open(i))), i, Tried.hints(t, spent, ks))})

def Say.of(c: Compiled, q: S.Question, room: Bool, spent: Bool) -> Say:
  match c:
    case Compiled{i, names, whole, t, more}:
      Ask.say(Question.ask(q, names), i, whole, t, more, room, spent)

# the answers to the first m questions
def Says.of(m: Nat, qs: List<&2, S.Question>, +c: Compiled, +room: Bool, +spent: Bool) -> List<&2, Say>:
  match m qs:
    case 0n _:
      Nil{}
    case 1n+_ Nil{}:
      Nil{}
    case 1n+p Con{q, rest}:
      Con{Say.of(c, q, room, spent), Says.of(p, rest, c, room, spent)}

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

# What to ask
# -----------

# defs that nothing is known of yet, and the first one of them
type Want is Data:
  Want{first: Maybe<&2, List<&2, Word(8n)>>, s: Nm.Trie<Bool>}

def Want.put(known: Bool, k: List<&2, Word(8n)>, w: Want) -> Want:
  match known w:
    case True{} w:
      w
    case False{} Want{_, s}:
      +n = k
      Want{Some{n}, Y.Marks.put(n, s)}

def Want.names(ks: List<&2, List<&2, Word(8n)>>, +ps: List<&2, Part>, +fs: List<&2, Failed>, w: Want) -> Want:
  match ks:
    case Nil{}:
      w
    case Con{+k, rest}:
      Want.put(Def.is_known(k, ps, fs), k, Want.names(rest, ps, fs, w))

def Want.ask(ask: Ask, ps: List<&2, Part>, fs: List<&2, Failed>, w: Want) -> Want:
  match ask:
    case Ask.goals{ks}:
      Want.names(ks, ps, fs, w)
    case _:
      w

def Want.of(qs: List<&2, S.Question>, +names: Nm.Trie<Bool>, +ps: List<&2, Part>, +fs: List<&2, Failed>) -> Want:
  match qs:
    case Nil{}:
      Want{None{}, Nm.Trie.empty{}}
    case Con{q, rest}:
      Want.ask(Question.ask(q, names), ps, fs, Want.of(rest, names, ps, fs))

# a run of the part, from its first def on
def Run.of(+p: Part, i: S.Instance, world: List<&2, Bk.Term>) -> Run:
  Run{p, Part.book(p, i, world), 0n, Nm.Trie.empty{}, True{}}

# a run for the defs that are wanted, and all that they rest on
def Run.new(s: Nm.Trie<Bool>, +i: S.Instance, +world: List<&2, Bk.Term>) -> Run:
  Run.of(Part.of(Y.Rest.names(D.Instance.fill(i, world), s)), i, world)

def Run.has(r: Run, k: List<&2, Word(8n)>) -> Bool:
  match r:
    case Run{p, _, _, _, _}:
      Part.has(p, k)

# a run, and the ones that wait
type Taken is Data:
  Taken{r: Run, runs: List<&2, Run>}

def Taken.if(is_it: Bool, r: Run, runs: List<&2, Run>, rest: Taken) -> Taken:
  match is_it rest:
    case True{} _:
      Taken{r, runs}
    case False{} Taken{s, more}:
      Taken{s, Con{r, more}}

# the first run that has the def k, or else a new one
def Runs.take(runs: List<&2, Run>, +k: List<&2, Word(8n)>, new: Run) -> Taken:
  match runs:
    case Nil{}:
      Taken{new, Nil{}}
    case Con{+r, +rest}:
      Taken.if(Run.has(r, k), r, rest, Runs.take(rest, k, new))

# Work
# ----

# the index i is a U32
def Index.fits(+i: Nat) -> Bool:
  Nat.is_eq(i, U32.to_nat(U32.add(U32.from_nat(i), U32.from_nat(0n))))

def Byte.is_one(b: Maybe<&2, Word(8n)>) -> Bool:
  match b:
    case None{}:
      False{}
    case Some{x}:
      Sd.Byte.is_eq(x, Sd.Byte.from_u32(49))

# the command for a new book of so many bytes: 2^22 terms, 2^18 names and 2^21 bytes of names are enough for our
# own book
def Size.command(big: Bool) -> List<&2, Word(8n)>:
  match big:
    case True{}:
      Con{Sd.Byte.from_u32(73), C.Bytes.four(22, C.Bytes.four(21, C.Bytes.four(18, C.Bytes.four(21, Nil{}))))}
    case False{}:
      Con{Sd.Byte.from_u32(73), C.Bytes.four(21, C.Bytes.four(19, C.Bytes.four(17, C.Bytes.four(19, Nil{}))))}

# the commands that give the core a book
def Book.commands(+bs: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  [Size.command(U32.is_gt(U32.from_nat(List.length(&2, Word(8n), bs)), 16777216)), Con{Sd.Byte.from_u32(66), bs}]

# the core, with a part as its book
def Core.of(ds: List<&2, Bk.Def>) -> C.Core:
  L.Core.after(Book.commands(W.Write.book(ds)), C.Core.first())

# what is done in a world: nothing is wanted, or the core is asked about a part
type Work is Type:
  Work.idle{t: Tried}
  Work.run{t: Tried, r: Run, core: C.Core}

def Work.taken(x: Taken, i: S.Instance, +world: List<&2, Bk.Term>, parts: List<&2, Part>, fails: List<&2, Failed>) -> Work:
  match x:
    case Taken{Run{+p, rest, from, why, clean}, runs}:
      Work.run{Tried{world, parts, fails, runs}, Run{p, rest, from, why, clean}, Core.of(Part.book(p, i, world))}

def Work.want(w: Want, +i: S.Instance, +world: List<&2, Bk.Term>, parts: List<&2, Part>, fails: List<&2, Failed>, runs: List<&2, Run>) -> Work:
  match w:
    case Want{None{}, _}:
      Work.idle{Tried{world, parts, fails, runs}}
    case Want{Some{k}, s}:
      Work.taken(Runs.take(runs, k, Run.new(s, i, world)), i, world, parts, fails)

def Work.of(t: Tried, i: S.Instance, names: Nm.Trie<Bool>, qs: List<&2, S.Question>) -> Work:
  match t:
    case Tried{world, +parts, +fails, runs}:
      Work.want(Want.of(qs, names, parts, fails), i, world, parts, fails, runs)

# a def that the core did not accept. bad: the byte is not a 1, and the index is one that a command can name
def Def.why(bad: Bool, k: List<&2, Word(8n)>, j: Nat, b: Maybe<&2, Word(8n)>) -> Maybe<&2, Why>:
  match bad b:
    case True{} Some{b}:
      Some{Why{j, k, b}}
    case _ _:
      None{}

# the run after the byte b for the def of the name k, which was its next one
def Run.put(w: Maybe<&2, Why>, k: List<&2, Word(8n)>, p: Part, rest: List<&2, Bk.Def>, from: Nat, why: Nm.Trie<Why>, clean: Bool) -> Run:
  match w:
    case None{}:
      Run{p, rest, 1n+from, why, clean}
    case Some{w}:
      Run{p, rest, 1n+from, Nm.Trie.set(Why, k, Some{w}, why), clean}

def Run.next(+b: Maybe<&2, Word(8n)>, +k: List<&2, Word(8n)>, p: Part, rest: List<&2, Bk.Def>, +from: Nat, why: Nm.Trie<Why>, clean: Bool) -> Run:
  +one = Byte.is_one(b)
  +fits = Index.fits(from)
  Run.put(Def.why(Bool.and(fits, Bool.not(one)), k, from, b), k, p, rest, from, why, Bool.and(clean, Bool.and(fits, one)))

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

# each name in the term is in s (Sl.Term.within)
def Term.closed(t: Bk.Term, +s: Nm.Trie<Bool>) -> Bool:
  match t:
    case Bk.Term.Ref{k}:
      Y.Marks.has(k, s)
    case Bk.Term.Ann{x, T}:
      Bool.and(Term.closed(x, s), Term.closed(T, s))
    case Bk.Term.Let{_, v, f}:
      Bool.and(Term.closed(v, s), Term.closed(f, s))
    case Bk.Term.Typ{q}:
      Term.closed(q, s)
    case Bk.Term.Min{a, b}:
      Bool.and(Term.closed(a, s), Term.closed(b, s))
    case Bk.Term.All{_, A, B}:
      Bool.and(Term.closed(A, s), Term.closed(B, s))
    case Bk.Term.Lam{_, f}:
      Term.closed(f, s)
    case Bk.Term.App{_, f, x}:
      Bool.and(Term.closed(f, s), Term.closed(x, s))
    case Bk.Term.Sig{_, A, B}:
      Bool.and(Term.closed(A, s), Term.closed(B, s))
    case Bk.Term.Tup{_, a, b}:
      Bool.and(Term.closed(a, s), Term.closed(b, s))
    case Bk.Term.Prj{h}:
      Term.closed(h, s)
    case Bk.Term.Mat{_, h, m}:
      Bool.and(Term.closed(h, s), Term.closed(m, s))
    case Bk.Term.Eql{a, b, T}:
      Bool.and(Term.closed(a, s), Bool.and(Term.closed(b, s), Term.closed(T, s)))
    case Bk.Term.Rwt{e, P, f}:
      Bool.and(Term.closed(e, s), Bool.and(Term.closed(P, s), Term.closed(f, s)))
    case _:
      True{}

def Defs.closed(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{_, T, v, _}, rest}:
      Bool.and(Term.closed(T, s), Bool.and(Term.closed(v, s), Defs.closed(rest, s)))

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

def Hint.set(h: Maybe<&2, Sl.Hint>, k: List<&2, Word(8n)>, hints: Nm.Trie<Sl.Hint>) -> Nm.Trie<Sl.Hint>:
  match h:
    case None{}:
      hints
    case Some{h}:
      Nm.Trie.set(Sl.Hint, k, Some{h}, hints)

# the defs with a name in s that name a misnamed one
def Hints.bad(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>, +names: Nm.Trie<Bool>) -> Nm.Trie<Sl.Hint>:
  match ds:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{Bk.Def{+k, T, v, _}, rest}:
      Hint.set(Def.bad(Y.Marks.has(k, s), k, T, v, names), k, Hints.bad(rest, s, names))

def Hint.said.if(refuses: Bool, choices: List<&2, Sl.Choice>, k: List<&2, Word(8n)>, b: Word(8n)) -> Sl.Hint:
  match refuses:
    case True{}:
      Sl.Hint.refused{choices, k, b}
    case False{}:
      Sl.Hint.gave_up{choices, k, b}

def Why.hint(m: Maybe<&2, Why>, choices: List<&2, Sl.Choice>) -> Maybe<&2, Sl.Hint>:
  match m:
    case None{}:
      None{}
    case Some{Why{_, k, +b}}:
      Some{Hint.said.if(Sl.Letter.refuses(Sd.Byte.to_u32(b)), choices, k, b)}

# what the core said of the defs that it did not accept
def Hints.said(why: Nm.Trie<Why>, +choices: List<&2, Sl.Choice>) -> Nm.Trie<Sl.Hint>:
  match why:
    case Nm.Trie.empty{}:
      Nm.Trie.empty{}
    case Nm.Trie.node{h, k, v, lo, hi}:
      Nm.Trie.node{h, k, Why.hint(v, choices), Hints.said(lo, choices), Hints.said(hi, choices)}

# What the core said of a part holds in each world with the same bodies in it, when the part has all defs that it
# names, and no hole of it is there twice (sure)
def Hints.first(sure: Bool, choices: List<&2, Sl.Choice>, s: Nm.Trie<Bool>, why: Nm.Trie<Why>, book: List<&2, Bk.Def>, names: Nm.Trie<Bool>) -> Nm.Trie<Sl.Hint>:
  match sure:
    case True{}:
      Hints.said(why, choices)
    case False{}:
      Hints.bad(book, s, names)

def Hints.of_part(+s: Nm.Trie<Bool>, +ds: List<&2, Bk.Def>, i: S.Instance, names: Nm.Trie<Bool>, why: Nm.Trie<Why>) -> Nm.Trie<Sl.Hint>:
  match i:
    case S.Instance{+book, +open}:
      +choices = Choices.of(ds, open)
      Hints.first(Bool.and(Defs.closed(ds, s), Sl.Choices.fit(choices, open, Sl.Defs.names(book))), choices, s, why, book, names)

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
def Failed.of(p: Part, +ds: List<&2, Bk.Def>, i: S.Instance, names: Nm.Trie<Bool>, why: Nm.Trie<Why>) -> Failed:
  match p:
    case Part{ks, +s}:
      Failed{Part{ks, s}, Hints.close(List.length(&2, Bk.Def, ds), ds, Passed{Hints.of_part(s, ds, i, names, why), True{}})}

# the world after the run of the part
def Tried.put(clean: Bool, +p: Part, why: Nm.Trie<Why>, t: Tried, +i: S.Instance, names: Nm.Trie<Bool>) -> Tried:
  match clean t:
    case True{} Tried{world, parts, fails, runs}:
      Tried{world, Con{p, parts}, fails, runs}
    case False{} Tried{+world, parts, fails, runs}:
      Tried{world, parts, Con{Failed.of(p, Part.book(p, i, world), i, names, why), fails}, runs}

def Work.then(r: Run, core: C.Core, t: Tried, +i: S.Instance, +names: Nm.Trie<Bool>, qs: List<&2, S.Question>) -> Work:
  match r:
    case Run{p, Nil{}, _, why, clean}:
      Work.of(Tried.put(clean, p, why, t, i, names), i, names, qs)
    case Run{p, Con{d, rest}, from, why, clean}:
      Work.run{t, Run{p, Con{d, rest}, from, why, clean}, core}

def Work.said(x: C.Reply, r: Maybe<&2, Word(8n)> -> Run, t: Tried, i: S.Instance, names: Nm.Trie<Bool>, qs: List<&2, S.Question>) -> Work:
  match x:
    case C.Reply{bs, core}:
      Work.then(r(L.Bytes.at(bs, 12n)), core, t, i, names, qs)

# one more letter of the core
def Work.step(r: Run, core: C.Core, t: Tried, i: S.Instance, names: Nm.Trie<Bool>, qs: List<&2, S.Question>) -> Work:
  match r:
    case Run{p, Nil{}, from, why, clean}:
      Work.then(Run{p, Nil{}, from, why, clean}, core, t, i, names, qs)
    case Run{p, Con{d, rest}, +from, why, clean}:
      Work.said(C.Core.run(L.Command.ask(U32.from_nat(from), 1), core), b => Run.next(b, L.Def.name(d), p, rest, from, why, clean), t, i, names, qs)

type Worked is Data:
  Worked{n: Nat, t: Tried}

# at most n letters, and how many are left. The run that is not at its end waits
def Work.go(n: Nat, w: Work, +i: S.Instance, +names: Nm.Trie<Bool>, +qs: List<&2, S.Question>) -> Worked:
  match n w:
    case n Work.idle{t}:
      Worked{n, t}
    case 0n Work.run{Tried{world, parts, fails, runs}, r, _}:
      Worked{0n, Tried{world, parts, fails, Con{r, runs}}}
    case 1n+m Work.run{t, r, core}:
      Work.go(m, Work.step(r, core, t, i, names, qs), i, names, qs)

def Work.all(n: Nat, t: Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +qs: List<&2, S.Question>) -> Worked:
  match n:
    case 0n:
      Worked{0n, t}
    case 1n+m:
      Work.go(1n+m, Work.of(t, i, names, qs), i, names, qs)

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
    S.Questions.drop(m, left), c, batch, Nat.add(next, m), again, Page{next, Says.of(m, left, c, room, U32.is_zero(fuel))},
    fuel)

# the compiled instance after the work, and the fuel that is left of it
type Paid is Data:
  Paid{c: Compiled, fuel: U32}

def Paid.of(w: Worked, i: S.Instance, names: Nm.Trie<Bool>, whole: Bool, more: List<&2, Tried>, fuel: U32) -> Paid:
  match w:
    case Worked{n, t}:
      Paid{Compiled{i, names, whole, t, more}, U32.min(U32.from_nat(n), fuel)}

# all fuel goes to the world that the book gives
def Compiled.work(c: Compiled, +fuel: U32, qs: List<&2, S.Question>) -> Paid:
  match c:
    case Compiled{+i, +names, whole, t, more}:
      Paid.of(Work.all(U32.to_nat(fuel), t, i, names, qs), i, names, whole, more, fuel)

def Solver.page.paid(p: Paid, m: Nat, room: Bool, batch: List<&2, S.Question>, left: List<&2, S.Question>, next: Nat, again: Bool) -> Contract.Solved<Page, Session>:
  match p:
    case Paid{c, fuel}:
      Solver.page.of(c, fuel, m, room, batch, left, next, again)

# operation 3 of the contract: a letter of the core for each unit of fuel, and then as many answers as the limits
# allow
def Solver.page(s: Session, fuel: U32, limits: Contract.Limits) -> Contract.Solved<Page, Session>:
  match s limits:
    case Session{c, +batch, left, next, again} Contract.Limits{answers, witnesses, _, _}:
      Solver.page.paid(Compiled.work(c, fuel, batch), U32.to_nat(answers), Bool.not(U32.is_zero(witnesses)), batch, left, next, again)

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
