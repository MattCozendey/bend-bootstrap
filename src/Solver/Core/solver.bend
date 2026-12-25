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
  Why{j: Nat, k: List<&2, Word(8n)>, b: Maybe<&2, Word(8n)>}

# A part that the core does not accept. why: for each def that it refused, and for each one that rests on such a
# def, the refusal. choices: the bodies of the holes in the part. sure: the refusals hold in each world with these
# bodies: the part has all defs that it names, and no two of the same name
type Failed is Data:
  Failed{p: Part, choices: List<&2, Sl.Choice>, sure: Bool, why: Nm.Trie<Why>}

# A part that the core is asked about. rest: its defs from the index from on, not asked yet. clean: each def before
# them has a 1
type Run is Data:
  Run{p: Part, rest: List<&2, Bk.Def>, from: Nat, why: Nm.Trie<Why>, clean: Bool}

# all that is known in one world. parts: the core accepts each one
type Tried is Data:
  Tried{world: List<&2, Bk.Term>, parts: List<&2, Part>, fails: List<&2, Failed>, runs: List<&2, Run>}

# names: the names of the defs of the instance. whole: each hole is one of them
type Compiled is Data:
  Compiled{i: S.Instance, names: Nm.Trie<Bool>, whole: Bool, tried: List<&2, Tried>}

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

# what a question asks. missing: the book has no def of this name. open: there is no way yet to establish the tag.
# goals: that each def of the names is proven, and nothing else
type Ask is Data:
  Ask.missing{k: List<&2, Word(8n)>}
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

def Asked.kind(asked: List<&2, S.Asked>, +q: S.Question) -> Ask:
  match asked:
    case Nil{}:
      Ask.goals{Nil{}}
    case Con{S.Asked{+p, +t}, rest}:
      Hard.again(Tag.is_hard(p, t), p, q, Ask.goal(p, t, Asked.kind(rest, q)))

def Missing.if(is_in: Bool, k: List<&2, Word(8n)>, rest: Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Word(8n)>>:
  match is_in:
    case True{}:
      rest
    case False{}:
      Some{k}

# a name of the question that is not in the set
def Asked.missing(asked: List<&2, S.Asked>, +names: Nm.Trie<Bool>) -> Maybe<&2, List<&2, Word(8n)>>:
  match asked:
    case Nil{}:
      None{}
    case Con{S.Asked{S.Position{+k, _}, _}, rest}:
      Missing.if(Y.Marks.has(k, names), k, Asked.missing(rest, names))

def Ask.rest(m: Maybe<&2, List<&2, Word(8n)>>, +asked: List<&2, S.Asked>, rest: Contract.Tag) -> Ask:
  match m rest:
    case Some{k} _:
      Ask.missing{k}
    case None{} Contract.Ignore{}:
      Asked.kind(asked, S.Question{asked, Contract.Ignore{}})
    case None{} tag:
      Ask.open{Asked.other(asked), tag}

def Question.kind(q: S.Question, names: Nm.Trie<Bool>) -> Ask:
  match q:
    case S.Question{+asked, rest}:
      Ask.rest(Asked.missing(asked, names), asked, rest)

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

def Why.or(m: Maybe<&2, Why>, rest: Maybe<&2, Why>) -> Maybe<&2, Why>:
  match m:
    case Some{w}:
      Some{w}
    case None{}:
      rest

def Failed.why(f: Failed, k: List<&2, Word(8n)>) -> Maybe<&2, Why>:
  match f:
    case Failed{_, _, _, why}:
      Nm.Trie.get(Why, k, why)

def Fails.has(fs: List<&2, Failed>, +k: List<&2, Word(8n)>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{f, rest}:
      Bool.or(Maybe.is_some(&2, Why, Failed.why(f, k)), Fails.has(rest, k))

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

def Byte.refuses(b: Maybe<&2, Word(8n)>) -> Bool:
  match b:
    case None{}:
      False{}
    case Some{b}:
      Sl.Letter.refuses(Sd.Byte.to_u32(b))

# a refusal, unless it is listed already. The core has other letters, for a def that it gave up on
def Refusal.put(ok: Bool, choices: List<&2, Sl.Choice>, k: List<&2, Word(8n)>, b: Maybe<&2, Word(8n)>, seen: Nm.Trie<Bool>, go: Nm.Trie<Bool> -> List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match ok b:
    case True{} Some{b}:
      +n = k
      Con{Sl.Hint.refused{choices, n, b}, go(Y.Marks.put(n, seen))}
    case _ _:
      go(seen)

def Refusal.of(m: Maybe<&2, Why>, sure: Bool, choices: List<&2, Sl.Choice>, +seen: Nm.Trie<Bool>, go: Nm.Trie<Bool> -> List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match m:
    case None{}:
      go(seen)
    case Some{Why{_, +k, +b}}:
      Refusal.put(Bool.and(sure, Bool.and(Byte.refuses(b), Bool.not(Y.Marks.has(k, seen)))), choices, k, b, seen, go)

# why the def k is not proven, for each part that the core did not accept
def Refusals.def(fs: List<&2, Failed>, +k: List<&2, Word(8n)>, seen: Nm.Trie<Bool>, go: Nm.Trie<Bool> -> List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match fs:
    case Nil{}:
      go(seen)
    case Con{Failed{_, choices, sure, why}, rest}:
      Refusal.of(Nm.Trie.get(Why, k, why), sure, choices, seen, t => Refusals.def(rest, k, t, go))

def Refusals.of(ks: List<&2, List<&2, Word(8n)>>, +fs: List<&2, Failed>, seen: Nm.Trie<Bool>, last: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match ks:
    case Nil{}:
      last
    case Con{k, rest}:
      Refusals.def(fs, k, seen, t => Refusals.of(rest, fs, t, last))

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
      Fuel.if(Bool.or(Parts.has(ps, k), Fails.has(fs, k)), k, Fuel.at(rest, ps, fs))

def Fuel.of(spent: Bool, ks: List<&2, List<&2, Word(8n)>>, ps: List<&2, Part>, fs: List<&2, Failed>) -> List<&2, Sl.Hint>:
  match spent:
    case True{}:
      Fuel.at(ks, ps, fs)
    case False{}:
      Nil{}

# a page with no fuel left can always say this
def Fuel.or(spent: Bool, hs: List<&2, Sl.Hint>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Sl.Hint>:
  match spent hs ks:
    case True{} Nil{} Con{k, _}:
      [Sl.Hint.fuel{k}]
    case _ hs _:
      hs

# spent: the page has no fuel left
def Tried.hints(ts: List<&2, Tried>, +spent: Bool, +ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Sl.Hint>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{Tried{_, ps, +fs, _}, _}:
      Refusals.of(ks, fs, Nm.Trie.empty{}, Fuel.of(spent, ks, ps, fs))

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

def Ask.say(ask: Ask, +i: S.Instance, whole: Bool, +ts: List<&2, Tried>, room: Bool, +spent: Bool) -> Say:
  match ask:
    case Ask.missing{k}:
      Say.unknown{[Sl.Hint.missing{k}]}
    case Ask.open{at, tag}:
      Say.unknown{[Sl.Hint.open{at, tag}]}
    case Ask.goals{+ks}:
      Tried.say(ts, ks, room, Say.unknown{
        Fuel.or(spent, Goals.put(Bool.and(whole, Names.within(ks, Sl.Instance.open(i))), i, Tried.hints(ts, spent, ks)), ks)})

def Say.of(c: Compiled, q: S.Question, room: Bool, spent: Bool) -> Say:
  match c:
    case Compiled{i, names, whole, ts}:
      Ask.say(Question.kind(q, names), i, whole, ts, room, spent)

# the answers to the first m questions
def Says.of(m: Nat, qs: List<&2, S.Question>, +c: Compiled, +room: Bool, +spent: Bool) -> List<&2, Say>:
  match m qs:
    case 0n _:
      Nil{}
    case 1n+_ Nil{}:
      Nil{}
    case 1n+p Con{q, rest}:
      Con{Say.of(c, q, room, spent), Says.of(p, rest, c, room, spent)}

def Say.is_bare(y: Say) -> Bool:
  match y:
    case Say.unknown{Nil{}}:
      True{}
    case _:
      False{}

# an answer has no hint
def Says.bare(ys: List<&2, Say>) -> Bool:
  match ys:
    case Nil{}:
      False{}
    case Con{y, rest}:
      Bool.or(Say.is_bare(y), Says.bare(rest))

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
      Want.put(Bool.or(Parts.has(ps, k), Fails.has(fs, k)), k, Want.names(rest, ps, fs, w))

def Want.kind(kind: Ask, ps: List<&2, Part>, fs: List<&2, Failed>, w: Want) -> Want:
  match kind:
    case Ask.goals{ks}:
      Want.names(ks, ps, fs, w)
    case _:
      w

def Want.of(qs: List<&2, S.Question>, +names: Nm.Trie<Bool>, +ps: List<&2, Part>, +fs: List<&2, Failed>) -> Want:
  match qs:
    case Nil{}:
      Want{None{}, Nm.Trie.empty{}}
    case Con{q, rest}:
      Want.kind(Question.kind(q, names), ps, fs, Want.of(rest, names, ps, fs))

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

# a refusal that the term rests on, or else rest
def Term.why(t: Bk.Term, +s: Nm.Trie<Why>, rest: Maybe<&2, Why>) -> Maybe<&2, Why>:
  match t:
    case Bk.Term.Ref{k}:
      Why.or(Nm.Trie.get(Why, k, s), rest)
    case Bk.Term.Ann{x, T}:
      Term.why(x, s, Term.why(T, s, rest))
    case Bk.Term.Let{_, v, f}:
      Term.why(v, s, Term.why(f, s, rest))
    case Bk.Term.Typ{q}:
      Term.why(q, s, rest)
    case Bk.Term.Min{a, b}:
      Term.why(a, s, Term.why(b, s, rest))
    case Bk.Term.All{_, A, B}:
      Term.why(A, s, Term.why(B, s, rest))
    case Bk.Term.Lam{_, f}:
      Term.why(f, s, rest)
    case Bk.Term.App{_, f, x}:
      Term.why(f, s, Term.why(x, s, rest))
    case Bk.Term.Sig{_, A, B}:
      Term.why(A, s, Term.why(B, s, rest))
    case Bk.Term.Tup{_, a, b}:
      Term.why(a, s, Term.why(b, s, rest))
    case Bk.Term.Prj{h}:
      Term.why(h, s, rest)
    case Bk.Term.Mat{_, h, m}:
      Term.why(h, s, Term.why(m, s, rest))
    case Bk.Term.Eql{a, b, T}:
      Term.why(a, s, Term.why(b, s, Term.why(T, s, rest)))
    case Bk.Term.Rwt{e, P, f}:
      Term.why(e, s, Term.why(P, s, Term.why(f, s, rest)))
    case _:
      rest

def Def.why(ok: Bool, k: List<&2, Word(8n)>, j: Nat, b: Maybe<&2, Word(8n)>) -> Maybe<&2, Why>:
  match ok:
    case False{}:
      Some{Why{j, k, b}}
    case True{}:
      None{}

# the run after the byte b for the def of the name k, which was its next one
def Run.put(w: Maybe<&2, Why>, k: List<&2, Word(8n)>, p: Part, rest: List<&2, Bk.Def>, from: Nat, why: Nm.Trie<Why>, clean: Bool) -> Run:
  match w:
    case None{}:
      Run{p, rest, 1n+from, why, clean}
    case Some{w}:
      Run{p, rest, 1n+from, Nm.Trie.set(Why, k, Some{w}, why), False{}}

def Run.next(+b: Maybe<&2, Word(8n)>, +k: List<&2, Word(8n)>, p: Part, rest: List<&2, Bk.Def>, +from: Nat, why: Nm.Trie<Why>, clean: Bool) -> Run:
  Run.put(Def.why(Bool.and(Byte.is_one(b), Index.fits(from)), k, from, b), k, p, rest, from, why, clean)

# why, and whether a pass over some defs added to it
type Passed is Data:
  Passed{why: Nm.Trie<Why>, more: Bool}

def Why.put(known: Bool, w: Maybe<&2, Why>, k: List<&2, Word(8n)>, why: Nm.Trie<Why>, more: Bool) -> Passed:
  match known w:
    case False{} Some{w}:
      Passed{Nm.Trie.set(Why, k, Some{w}, why), True{}}
    case _ _:
      Passed{why, more}

def Why.pass(ds: List<&2, Bk.Def>, x: Passed) -> Passed:
  match ds x:
    case Nil{} x:
      x
    case Con{Bk.Def{+k, T, v, _}, rest} Passed{+why, more}:
      Why.pass(rest, Why.put(Maybe.is_some(&2, Why, Nm.Trie.get(Why, k, why)), Term.why(T, why, Term.why(v, why, None{})), k, why, more))

# at most n passes. After one that adds nothing, each other def names no def that has a refusal
def Why.close(n: Nat, +ds: List<&2, Bk.Def>, x: Passed) -> Nm.Trie<Why>:
  match n x:
    case 1n+m Passed{why, True{}}:
      Why.close(m, ds, Why.pass(ds, Passed{why, False{}}))
    case _ Passed{why, _}:
      why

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

# no two defs have the same name, and none has a name of s
def Defs.one(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{+k, _, _, _}, rest}:
      Bool.and(Bool.not(Y.Marks.has(k, s)), Defs.one(rest, Y.Marks.put(k, s)))

def Part.is_sure(p: Part, +ds: List<&2, Bk.Def>, choices: List<&2, Sl.Choice>, i: S.Instance) -> Bool:
  match p i:
    case Part{_, s} S.Instance{book, open}:
      Bool.and(Defs.closed(ds, s), Bool.and(Defs.one(ds, Nm.Trie.empty{}), Sl.Choices.fit(choices, open, Sl.Defs.names(book))))

def Failed.of(+p: Part, +ds: List<&2, Bk.Def>, +i: S.Instance, why: Nm.Trie<Why>) -> Failed:
  +choices = Choices.of(ds, Sl.Instance.open(i))
  Failed{p, choices, Part.is_sure(p, ds, choices, i), Why.close(List.length(&2, Bk.Def, ds), ds, Passed{why, True{}})}

# the world after the run of the part
def Tried.put(clean: Bool, +p: Part, why: Nm.Trie<Why>, t: Tried, +i: S.Instance) -> Tried:
  match clean t:
    case True{} Tried{world, parts, fails, runs}:
      Tried{world, Con{p, parts}, fails, runs}
    case False{} Tried{+world, parts, fails, runs}:
      Tried{world, parts, Con{Failed.of(p, Part.book(p, i, world), i, why), fails}, runs}

def Work.then(r: Run, core: C.Core, t: Tried, +i: S.Instance, names: Nm.Trie<Bool>, qs: List<&2, S.Question>) -> Work:
  match r:
    case Run{p, Nil{}, _, why, clean}:
      Work.of(Tried.put(clean, p, why, t, i), i, names, qs)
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

def Names.marked(ks: List<&2, List<&2, Word(8n)>>, +s: Nm.Trie<Bool>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.and(Y.Marks.has(k, s), Names.marked(rest, s))

def Compiled.with(+i: S.Instance, +names: Nm.Trie<Bool>) -> Compiled:
  Compiled{i, names, Names.marked(Sl.Instance.open(i), names), [Instance.tried(i)]}

# operation 1 of the contract
def Compiled.of(+i: S.Instance) -> Compiled:
  Compiled.with(i, Marks.of(Sl.Defs.names(Old.Instance.book(i))))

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

# The page, when each answer of ys has what it owes. Or else no fuel is left after it, and the hint says so: this is
# for a def that the core gave up on, with no letter that says why
def Page.hinted(bare: Bool, ys: List<&2, Say>, +c: Compiled, fuel: U32, +m: Nat, room: Bool, batch: List<&2, S.Question>, +left: List<&2, S.Question>, +next: Nat, again: Bool) -> Contract.Solved<Page, Session>:
  match bare:
    case False{}:
      Session.of(S.Questions.drop(m, left), c, batch, Nat.add(next, m), again, Page{next, ys}, fuel)
    case True{}:
      Session.of(S.Questions.drop(m, left), c, batch, Nat.add(next, m), again, Page{next, Says.of(m, left, c, room, True{})}, 0)

def Solver.page.of(+c: Compiled, +fuel: U32, +m: Nat, +room: Bool, batch: List<&2, S.Question>, +left: List<&2, S.Question>, +next: Nat, again: Bool) -> Contract.Solved<Page, Session>:
  +ys = Says.of(m, left, c, room, U32.is_zero(fuel))
  Page.hinted(Says.bare(ys), ys, c, fuel, m, room, batch, left, next, again)

# the compiled instance after the work, and the fuel that is left of it
type Paid is Data:
  Paid{c: Compiled, fuel: U32}

def Paid.of(w: Worked, i: S.Instance, names: Nm.Trie<Bool>, whole: Bool, more: List<&2, Tried>, fuel: U32) -> Paid:
  match w:
    case Worked{n, t}:
      Paid{Compiled{i, names, whole, Con{t, more}}, U32.min(U32.from_nat(n), fuel)}

# all fuel goes to the world that the book gives
def Compiled.work(c: Compiled, +fuel: U32, qs: List<&2, S.Question>) -> Paid:
  match c:
    case Compiled{i, names, whole, Nil{}}:
      Paid{Compiled{i, names, whole, Nil{}}, fuel}
    case Compiled{+i, +names, whole, Con{t, more}}:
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
    case Compiled{i, _, _, _}:
      i

# the compiled instance after a change. Nothing of the old one stays yet
def Solver.edit(c: Compiled, change: Sl.Change) -> Compiled:
  Compiled.of(Sl.Instance.change(Compiled.i(c), change))
