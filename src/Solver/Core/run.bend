import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Theory/impl.bend as Th
import ../../Compiler/Names/impl.bend as Nm
import ./impl.bend as C
import ./laws.bend as L
import ./write.bend as W

# One run
# =======
#
# The bytes of one question to the bytes of one answer: run_law.bend says what they are, and what an answer
# that says found owes.
#
# The bytes of a book are cut into those of its defs, and the core gets these as they are: only what a question
# with goals or open defs needs is read as terms. For goals, the defs that they reach are a book of their own.

# Parts
# -----

# tokens, the last one first
type Toks is Data:
  Toks.none{}
  Toks.tok{t: Word(8n), b: Word(8n), more: Toks}

# the bytes of the tokens, before the bytes bs
def Toks.onto(ts: Toks, bs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ts:
    case Toks.none{}:
      bs
    case Toks.tok{t, b, more}:
      Toks.onto(more, Con{t, Con{b, bs}})

# a token of a def, 1 the end of one, 2 the start of the defs
def Tag.way(n: Nat) -> Nat:
  match n:
    case 11n:
      2n
    case 12n:
      1n
    case _:
      0n

# ts: the tokens of the def that is not at its end. out: the bytes of each def that is
type Cut is Data:
  Cut{ts: Toks, out: Maybe<&2, List<&2, List<&2, Word(8n)>>>}

def Cut.end(bs: List<&2, Word(8n)>, out: Maybe<&2, List<&2, List<&2, Word(8n)>>>) -> Cut:
  match out:
    case None{}:
      Cut{Toks.none{}, None{}}
    case Some{ss}:
      Cut{Toks.none{}, Some{Con{bs, ss}}}

def Cut.next(way: Nat, t: Word(8n), b: Word(8n), c: Cut) -> Cut:
  match way c:
    case 0n Cut{ts, out}:
      Cut{Toks.tok{t, b, ts}, out}
    case 1n Cut{ts, out}:
      Cut.end(Toks.onto(ts, Con{t, Con{b, Nil{}}}), out)
    case _ _:
      Cut{Toks.none{}, None{}}

def Cut.out(c: Cut) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  match c:
    case Cut{_, out}:
      out

# the bytes of each def, the first def first: a book has its last def first
def Cut.go(xs: List<&2, Word(8n)>, c: Cut) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  match xs:
    case Nil{}:
      Cut.out(c)
    case Con{_, Nil{}}:
      None{}
    case Con{+t, Con{b, rest}}:
      Cut.go(rest, Cut.next(Tag.way(Word.to_nat(8n, t)), t, b, c))

def Cut.start(first: Nat, rest: List<&2, Word(8n)>) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  match first:
    case 2n:
      Cut.go(rest, Cut{Toks.none{}, Some{Nil{}}})
    case _:
      None{}

def Cut.of(bs: List<&2, Word(8n)>) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  match bs:
    case Con{t, Con{_, rest}}:
      Cut.start(Tag.way(Word.to_nat(8n, t)), rest)
    case _:
      None{}

# a def, and its bytes
type Part is Data:
  Part{d: Bk.Def, bs: List<&2, Word(8n)>}

def Part.put(ds: Maybe<List<&2, Bk.Def>>, bs: List<&2, Word(8n)>) -> Maybe<&2, Part>:
  match ds:
    case Some{Con{d, Nil{}}}:
      Some{Part{d, bs}}
    case _:
      None{}

def Part.of(+bs: List<&2, Word(8n)>) -> Maybe<&2, Part>:
  Part.put(Bk.Book.read.go(bs, Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}), bs)

def Parts.put(p: Maybe<&2, Part>, ps: Maybe<&2, List<&2, Part>>) -> Maybe<&2, List<&2, Part>>:
  match p ps:
    case Some{p} Some{ps}:
      Some{Con{p, ps}}
    case _ _:
      None{}

def Parts.of(ss: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Part>>:
  match ss:
    case Nil{}:
      Some{Nil{}}
    case Con{s, rest}:
      Parts.put(Part.of(s), Parts.of(rest))

def Parts.bytes(ps: List<&2, Part>) -> List<&2, List<&2, Word(8n)>>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Part{_, bs}, rest}:
      Con{bs, Parts.bytes(rest)}

def Def.name(d: Bk.Def) -> List<&2, Word(8n)>:
  match d:
    case Bk.Def{k, _, _, _}:
      k

# The found bodies
# ----------------

def World.at.if(is_k: Bool, x: Bk.Term, rest: Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>:
  match is_k:
    case True{}:
      Some{x}
    case False{}:
      rest

# the body for the def k, when it is open
def World.at(open: List<&2, List<&2, Word(8n)>>, world: List<&2, Bk.Term>, +k: List<&2, Word(8n)>) -> Maybe<&2, Bk.Term>:
  match open world:
    case Con{n, names} Con{x, xs}:
      World.at.if(Sd.Name.is_eq(n, k), x, World.at(names, xs, k))
    case _ _:
      None{}

def Part.new(+d: Bk.Def) -> Part:
  Part{d, W.Write.def(d, W.Write.token(12, Nil{}))}

def Part.fill(x: Maybe<&2, Bk.Term>, p: Part) -> Part:
  match x p:
    case None{} p:
      p
    case Some{v} Part{Bk.Def{k, T, _, o}, _}:
      Part.new(Bk.Def{k, T, v, o})

def Parts.fill(ps: List<&2, Part>, +open: List<&2, List<&2, Word(8n)>>, +world: List<&2, Bk.Term>) -> List<&2, Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Part{+d, bs}, rest}:
      Con{Part.fill(World.at(open, world, Def.name(d)), Part{d, bs}), Parts.fill(rest, open, world)}

# What the goals reach
# --------------------

def Marks.of(ks: List<&2, List<&2, Word(8n)>>) -> Nm.Trie<Bool>:
  match ks:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{k, rest}:
      Nm.Trie.set(Bool, k, Some{True{}}, Marks.of(rest))

def Marks.has(+k: List<&2, Word(8n)>, s: Nm.Trie<Bool>) -> Bool:
  Maybe.is_some(&2, Bool, Nm.Trie.get(Bool, k, s))

# the names that the term names, before the names ks
def Term.names(t: Bk.Term, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match t:
    case Bk.Term.Ref{k}:
      Con{k, ks}
    case Bk.Term.Ann{x, T}:
      Term.names(x, Term.names(T, ks))
    case Bk.Term.Let{_, v, f}:
      Term.names(v, Term.names(f, ks))
    case Bk.Term.Typ{q}:
      Term.names(q, ks)
    case Bk.Term.Min{a, b}:
      Term.names(a, Term.names(b, ks))
    case Bk.Term.All{_, A, B}:
      Term.names(A, Term.names(B, ks))
    case Bk.Term.Lam{_, f}:
      Term.names(f, ks)
    case Bk.Term.App{_, f, x}:
      Term.names(f, Term.names(x, ks))
    case Bk.Term.Sig{_, A, B}:
      Term.names(A, Term.names(B, ks))
    case Bk.Term.Tup{_, a, b}:
      Term.names(a, Term.names(b, ks))
    case Bk.Term.Prj{h}:
      Term.names(h, ks)
    case Bk.Term.Mat{_, h, m}:
      Term.names(h, Term.names(m, ks))
    case Bk.Term.Eql{a, b, T}:
      Term.names(a, Term.names(b, Term.names(T, ks)))
    case Bk.Term.Rwt{e, P, f}:
      Term.names(e, Term.names(P, Term.names(f, ks)))
    case _:
      ks

# the defs by name
def Parts.index(ps: List<&2, Part>, s: Nm.Trie<Bk.Def>) -> Nm.Trie<Bk.Def>:
  match ps:
    case Nil{}:
      s
    case Con{Part{+d, _}, rest}:
      Parts.index(rest, Nm.Trie.set(Bk.Def, Def.name(d), Some{d}, s))

def Reach.names(d: Maybe<&2, Bk.Def>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match d:
    case None{}:
      ks
    case Some{Bk.Def{_, T, v, _}}:
      Term.names(T, Term.names(v, ks))

# ks: the names to look at. s: the names out
type Reach is Data:
  Reach{ks: List<&2, List<&2, Word(8n)>>, s: Nm.Trie<Bool>, out: List<&2, List<&2, Word(8n)>>}

def Reach.next(is_in: Bool, +k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>, +index: Nm.Trie<Bk.Def>, s: Nm.Trie<Bool>, out: List<&2, List<&2, Word(8n)>>) -> Reach:
  match is_in:
    case True{}:
      Reach{ks, s, out}
    case False{}:
      Reach{Reach.names(Nm.Trie.get(Bk.Def, k, index), ks), Nm.Trie.set(Bool, k, Some{True{}}, s), Con{k, out}}

# the names out, and the names ks with all that they rest on, in at most n turns. A def may name a def on each side
# of it. Nothing of it is trusted: the core checks the defs of these names as a book of their own
def Reach.go(n: Nat, r: Reach, +index: Nm.Trie<Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  match n r:
    case 0n Reach{_, _, out}:
      out
    case 1n+_ Reach{Nil{}, _, out}:
      out
    case 1n+p Reach{Con{+k, rest}, +s, out}:
      Reach.go(p, Reach.next(Marks.has(k, s), k, rest, index, s, out), index)

def Parts.names(ps: List<&2, Part>) -> List<&2, List<&2, Word(8n)>>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Part{d, _}, rest}:
      Con{Def.name(d), Parts.names(rest)}

def Parts.keep.if(kept: Bool, p: Part, rest: List<&2, Part>) -> List<&2, Part>:
  match kept:
    case True{}:
      Con{p, rest}
    case False{}:
      rest

def Parts.keep(ps: List<&2, Part>, +s: Nm.Trie<Bool>) -> List<&2, Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Part{+d, bs}, rest}:
      Parts.keep.if(Marks.has(Def.name(d), s), Part{d, bs}, Parts.keep(rest, s))

def Names.in(ks: List<&2, List<&2, Word(8n)>>, +s: Nm.Trie<Bool>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.and(Marks.has(k, s), Names.in(rest, s))

def Goals.if(here: Bool, ps: List<&2, Part>) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  match here:
    case True{}:
      Some{Parts.bytes(ps)}
    case False{}:
      None{}

# the bytes of the parts ps, when each goal is one of them
def Goals.of(+ps: List<&2, Part>, goals: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  Goals.if(Names.in(goals, Marks.of(Parts.names(ps))), ps)

def Bytes.count(bs: List<&2, Word(8n)>, n: U32) -> U32:
  match bs:
    case Nil{}:
      n
    case Con{_, rest}:
      Bytes.count(rest, U32.inc(n))

# as many turns as can be, whatever x is. A proof has a variable for x: a check does not count to 2^32 then
def Reach.turns(x: U32) -> Nat:
  U32.to_nat(U32.or(x, 4294967295))

# the bytes of the defs that the core has to check
def Chosen.of(+ps: List<&2, Part>, goals: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  match goals:
    case Nil{}:
      Some{Parts.bytes(ps)}
    case Con{+g, +rest}:
      Goals.of(Parts.keep(ps, Marks.of(Reach.go(Reach.turns(Bytes.count(g, 0)), Reach{Con{g, rest}, Nm.Trie.empty{}, Nil{}}, Parts.index(ps, Nm.Trie.empty{})))), Con{g, rest})

def Chosen.parts(ps: Maybe<&2, List<&2, Part>>, open: List<&2, List<&2, Word(8n)>>, goals: List<&2, List<&2, Word(8n)>>, world: List<&2, Bk.Term>) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  match ps:
    case None{}:
      None{}
    case Some{ps}:
      Chosen.of(Parts.fill(ps, open, world), goals)

# the same for the bytes ss of the defs of the book. The whole book, with no def open, is not read
def Chosen(ss: List<&2, List<&2, Word(8n)>>, open: List<&2, List<&2, Word(8n)>>, goals: List<&2, List<&2, Word(8n)>>, world: List<&2, Bk.Term>) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  match open goals:
    case Nil{} Nil{}:
      Some{ss}
    case open goals:
      Chosen.parts(Parts.of(ss), open, goals, world)

# The check
# ---------

type Verdict is Data:
  Verdict.yes{}
  Verdict.no{}
  Verdict.open{}

# left: how many defs, from the index i on, have no 1. b: the byte of the first of them
type Stop is Data:
  Stop{left: Nat, i: Nat, b: U32}

def Byte.or(b: Maybe<&2, Word(8n)>) -> Word(8n):
  match b:
    case None{}:
      Sd.Byte.from_u32(63)
    case Some{x}:
      x

def Judge.if(ok: Bool, left: Nat, i: Nat, b: Word(8n), c: C.Core, go: C.Core -> Stop) -> Stop:
  match ok:
    case True{}:
      go(c)
    case False{}:
      Stop{left, i, Sd.Byte.to_u32(b)}

# the index i is a U32
def Index.fits(+i: Nat) -> Bool:
  Nat.is_eq(i, U32.to_nat(U32.add(U32.from_nat(i), U32.from_nat(0n))))

def Judge.next(r: C.Reply, left: Nat, +i: Nat, go: C.Core -> Stop) -> Stop:
  match r:
    case C.Reply{bs, c}:
      +b = Byte.or(L.Bytes.at(bs, 12n))
      Judge.if(Bool.and(Sd.Byte.is_eq(b, Sd.Byte.from_u32(49)), Index.fits(i)), left, i, b, c, go)

# the check of n defs from the index i on, to the first one that has no 1
def Judge.go(n: Nat, +i: Nat, c: C.Core) -> Stop:
  match n:
    case 0n:
      Stop{0n, i, 49}
    case 1n++p:
      Judge.next(C.Core.run(L.Command.ask(U32.from_nat(i), 1), c), 1n+p, i, d => Judge.go(p, 1n+i, d))

# a store of 2^rows terms
def Size.command(+rows: U32) -> List<&2, Word(8n)>:
  Con{
    Sd.Byte.from_u32(73),
    C.Bytes.four(rows, C.Bytes.four(U32.sub(rows, 2), C.Bytes.four(U32.sub(rows, 4), C.Bytes.four(U32.sub(rows, 2), Nil{}))))}

# the commands that give the core the defs of the bytes ss, before the commands cs: the last def goes first
def Book.commands(ss: List<&2, List<&2, Word(8n)>>, cs: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ss:
    case Nil{}:
      Con{Con{Sd.Byte.from_u32(66), W.Write.token(11, Nil{})}, cs}
    case Con{s, rest}:
      Book.commands(rest, Con{Con{Sd.Byte.from_u32(66), s}, cs})

def Run.commands(rows: U32, ss: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Con{Size.command(rows), Book.commands(ss, Nil{})}

def Judge.again(open: Bool, left: Nat, i: Nat, go: Nat -> Nat -> Verdict) -> Verdict:
  match open:
    case True{}:
      go(left, i)
    case False{}:
      Verdict.no{}

def Judge.stop(s: Stop, go: Nat -> Nat -> Verdict) -> Verdict:
  match s:
    case Stop{0n, _, _}:
      Verdict.yes{}
    case Stop{1n+p, i, +b}:
      Judge.again(Bool.or(U32.is_eq(b, 63), U32.is_eq(b, 49)), 1n+p, i, go)

# n defs from the index i on, with at most so many stores, each one of two times the size of the one before. A
# larger store goes on where the last one had no answer
def Judge.try(tries: Nat, +rows: U32, n: Nat, i: Nat, +ss: List<&2, List<&2, Word(8n)>>) -> Verdict:
  match tries:
    case 0n:
      Verdict.open{}
    case 1n+t:
      Judge.stop(Judge.go(n, i, L.Core.after(Run.commands(rows, ss), C.Core.first())), m => j => Judge.try(t, U32.inc(rows), m, j, ss))

def Bytes.all(ss: List<&2, List<&2, Word(8n)>>, n: U32) -> U32:
  match ss:
    case Nil{}:
      n
    case Con{s, rest}:
      Bytes.all(rest, Bytes.count(s, n))

# at least 2^16 terms and at most 2^24, the most that the core takes: a fourth of the bytes, or more
def Rows.of(n: U32) -> U32:
  U32.min(24, U32.sub(U32.from_nat(U32.log2(U32.max(n, 131072))), 1))

def Judge.rows(+rows: U32, +ss: List<&2, List<&2, Word(8n)>>) -> Verdict:
  Judge.try(U32.to_nat(U32.sub(25, rows)), rows, List.length(&2, List<&2, Word(8n)>, ss), 0n, ss)

# whether each def of the book holds
def Judge.of(+ss: List<&2, List<&2, Word(8n)>>) -> Verdict:
  Judge.rows(Rows.of(Bytes.all(ss, 0)), ss)

def Judge.chosen(ss: Maybe<&2, List<&2, List<&2, Word(8n)>>>) -> Verdict:
  match ss:
    case None{}:
      Verdict.open{}
    case Some{ss}:
      Judge.of(ss)

# The answer
# ----------

# the defs that carry the bodies
def Bodies.defs(vs: List<&2, Bk.Term>) -> List<&2, Bk.Def>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{v, rest}:
      Con{Bk.Def{Nil{}, Bk.Term.Enu{Nil{}}, v, False{}}, Bodies.defs(rest)}

def Answer.found(world: List<&2, Bk.Term>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(49), W.Write.book(Bodies.defs(world))}

# 0: a def of a book with no open def does not hold, as far as the core can tell. ?: no answer
def Answer.no(sure: Bool) -> List<&2, Word(8n)>:
  match sure:
    case True{}:
      Con{Sd.Byte.from_u32(48), Nil{}}
    case False{}:
      Con{Sd.Byte.from_u32(63), Nil{}}

def Tries.next(v: Verdict, world: List<&2, Bk.Term>, whole: Bool, go: Bool -> List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match v:
    case Verdict.yes{}:
      Answer.found(world)
    case Verdict.no{}:
      go(whole)
    case Verdict.open{}:
      go(False{})

# the first of the worlds in which the core accepts what the question asks for. sure: whether none can be there
def Tries.of(worlds: List<&2, List<&2, Bk.Term>>, sure: Bool, +ss: List<&2, List<&2, Word(8n)>>, +open: List<&2, List<&2, Word(8n)>>, +goals: List<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match worlds:
    case Nil{}:
      Answer.no(sure)
    case Con{+w, rest}:
      Tries.next(Judge.chosen(Chosen(ss, open, goals, w)), w, List.is_empty(&2, List<&2, Word(8n)>, open), s => Tries.of(rest, s, ss, open, goals))

# The run
# -------

# what gives the bodies to try, for the names of the open defs, the names of the goals and the bytes of each def.
# Nothing of it is trusted
def Search() -> Type:
  List<&2, List<&2, Word(8n)>> -> List<&2, List<&2, Word(8n)>> -> List<&2, List<&2, Word(8n)>> -> List<&2, List<&2, Bk.Term>>

# no search: only a book with no open def has bodies to try, and these are none
def Search.none(open: List<&2, List<&2, Word(8n)>>, goals: List<&2, List<&2, Word(8n)>>, ss: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Bk.Term>>:
  match open:
    case Nil{}:
      [Nil{}]
    case Con{_, _}:
      Nil{}

def Run.ask(q: Maybe<&2, Part>, +ss: List<&2, List<&2, Word(8n)>>, search: Search()) -> List<&2, Word(8n)>:
  match q:
    case Some{Part{Bk.Def{_, Bk.Term.Enu{+open}, Bk.Term.Enu{+goals}, _}, _}}:
      Tries.of(search(open, goals, ss), False{}, ss, open, goals)
    case _:
      Answer.no(False{})

def Run.cut(ss: Maybe<&2, List<&2, List<&2, Word(8n)>>>, search: Search()) -> List<&2, Word(8n)>:
  match ss:
    case Some{Con{q, rest}}:
      Run.ask(Part.of(q), rest, search)
    case _:
      Answer.no(False{})

def Run.if(is_ask: Bool, bs: List<&2, Word(8n)>, search: Search()) -> List<&2, Word(8n)>:
  match is_ask:
    case True{}:
      Run.cut(Cut.of(bs), search)
    case False{}:
      Answer.no(False{})

def Run.with(i: List<&2, Word(8n)>, search: Search()) -> List<&2, Word(8n)>:
  match i:
    case Nil{}:
      Answer.no(False{})
    case Con{b, bs}:
      Run.if(Sd.Byte.is_eq(b, Sd.Byte.from_u32(81)), bs, search)

def Run.run(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Run.with(i, open => goals => ss => Search.none(open, goals, ss))
