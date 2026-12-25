import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Solver/Core/impl.bend as So
import ../../Solver/Core/laws.bend as La
import ../../Solver/Core/write.bend as Wr
import ../Names/impl.bend as Nm

# Facts
# =====
#
# What the compiler asks our solver (src/Solver/Core) of a book: whether each def that main
# uses is typed and live, and main takes the bytes of an input. The answer is one Bool. True:
# the solver found it. False: it did not, or nobody asked.
#
# A def of the book says how much work the solver may do (%steps below). A book without it asks
# nothing, and pays nothing.

# Names
# -----
#
# `bend -o` writes no name with the byte %. So these name no def of a source.

def Name.own(k: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(37), k}

# %steps
def Name.steps() -> List<&2, Word(8n)>:
  Name.own([Sd.Byte.from_u32(115), Sd.Byte.from_u32(116), Sd.Byte.from_u32(101), Sd.Byte.from_u32(112), Sd.Byte.from_u32(115)])

def Name.list() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(76), Sd.Byte.from_u32(105), Sd.Byte.from_u32(115), Sd.Byte.from_u32(116)]

def Name.word() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(87), Sd.Byte.from_u32(111), Sd.Byte.from_u32(114), Sd.Byte.from_u32(100)]

def Name.bool() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(66), Sd.Byte.from_u32(111), Sd.Byte.from_u32(111), Sd.Byte.from_u32(108)]

def Name.nat() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(78), Sd.Byte.from_u32(97), Sd.Byte.from_u32(116)]

def Name.zero() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(90), Sd.Byte.from_u32(101), Sd.Byte.from_u32(114), Sd.Byte.from_u32(111)]

def Name.succ() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(83), Sd.Byte.from_u32(117), Sd.Byte.from_u32(99), Sd.Byte.from_u32(99)]

def Name.q2() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(81), Sd.Byte.from_u32(50)]

def Name.do() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(68), Sd.Byte.from_u32(111)]

def Def.name(d: Bk.Def) -> List<&2, Word(8n)>:
  match d:
    case Bk.Def{k, _, _, _}:
      k

# Work
# ----
#
# The def %steps has a Nat k as its body: with 0 nobody asks. With more, the solver begins with a
# store for the size of the book, and may take a larger one, of up to 2^k terms, when it needs it.

# the Nat of a term: a pair in a pair is a successor
def Term.nat(t: Bk.Term) -> Nat:
  match t:
    case Bk.Term.Tup{_, _, Bk.Term.Tup{_, p, _}}:
      1n+Term.nat(p)
    case _:
      0n

def Steps.of(d: Maybe<&2, Bk.Def>) -> Nat:
  match d:
    case Some{Bk.Def{_, _, v, _}}:
      Term.nat(v)
    case None{}:
      0n

# Used defs
# ---------
#
# The defs that main uses, in its body or in a type. The solver wants a def after those that its
# body calls. So the walk goes into the names that run before it puts a def down, and into the
# other names later. It reads the book by name only: the order of its defs, and those that main
# does not use, change nothing.

# which names of a term to take: those in the parts that run, those in the other parts, all, or
# none
type Part is Data:
  Part.runs{}
  Part.rest{}
  Part.all{}
  Part.none{}

# what m wants of a part that does not run, in a part that does
def Part.dead(m: Part) -> Part:
  match m:
    case Part.runs{}:
      Part.none{}
    case Part.rest{}:
      Part.all{}
    case n:
      n

def Quan.part(q: Bk.Quan, m: Part) -> Part:
  match q:
    case Bk.Quan.Q0{}:
      Part.dead(m)
    case _:
      m

# the names that m wants of t, then ks
def Term.names(t: Bk.Term, +m: Part, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match t m:
    case _ Part.none{}:
      ks
    case Bk.Term.Ref{_} Part.rest{}:
      ks
    case Bk.Term.Ref{k} _:
      Con{k, ks}
    case Bk.Term.Ann{x, T} _:
      Term.names(x, m, Term.names(T, Part.dead(m), ks))
    case Bk.Term.Let{q, v, f} _:
      Term.names(v, Quan.part(q, m), Term.names(f, m, ks))
    case Bk.Term.Typ{q} _:
      Term.names(q, Part.dead(m), ks)
    case Bk.Term.Min{a, b} _:
      Term.names(a, m, Term.names(b, m, ks))
    case Bk.Term.All{_, A, B} _:
      Term.names(A, Part.dead(m), Term.names(B, Part.dead(m), ks))
    case Bk.Term.Lam{_, f} _:
      Term.names(f, m, ks)
    case Bk.Term.App{q, f, x} _:
      Term.names(f, m, Term.names(x, Quan.part(q, m), ks))
    case Bk.Term.Sig{_, A, B} _:
      Term.names(A, Part.dead(m), Term.names(B, Part.dead(m), ks))
    case Bk.Term.Tup{q, a, b} _:
      Term.names(a, Quan.part(q, m), Term.names(b, m, ks))
    case Bk.Term.Prj{h} _:
      Term.names(h, m, ks)
    case Bk.Term.Mat{_, h, x} _:
      Term.names(h, m, Term.names(x, m, ks))
    case Bk.Term.Eql{a, b, T} _:
      Term.names(a, Part.dead(m), Term.names(b, Part.dead(m), Term.names(T, Part.dead(m), ks)))
    case Bk.Term.Rwt{e, P, f} _:
      Term.names(e, m, Term.names(P, Part.dead(m), Term.names(f, m, ks)))
    case _ _:
      ks

# the names that run in a def
def Def.runs(d: Bk.Def) -> List<&2, List<&2, Word(8n)>>:
  match d:
    case Bk.Def{_, _, v, _}:
      Term.names(v, Part.runs{}, Nil{})

# its other names, then ks
def Def.rest(d: Bk.Def, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match d:
    case Bk.Def{_, T, v, _}:
      Term.names(T, Part.all{}, Term.names(v, Part.rest{}, ks))

# seen: the names that the walk went into. out: the defs that it put down, the last one first.
# more: names for later. ok: each name had a def, and the walk came to its end
type Walk is Data:
  Walk{seen: Nm.Trie<Unit>, out: List<&2, Bk.Def>, more: List<&2, List<&2, Word(8n)>>, ok: Bool}

# what the walk finds at a name
type Look is Data:
  # it was there before
  Look.old{}
  # the book has no def of the name
  Look.none{}
  Look.new{d: Bk.Def}

def Look.of(d: Maybe<&2, Bk.Def>) -> Look:
  match d:
    case Some{d0}:
      Look.new{d0}
    case None{}:
      Look.none{}

def Look.if(seen: Bool, k: List<&2, Word(8n)>, t: Nm.Trie<Bk.Def>) -> Look:
  match seen:
    case True{}:
      Look.old{}
    case False{}:
      Look.of(Nm.Trie.get(Bk.Def, k, t))

def Walk.seen(w: Walk, k: List<&2, Word(8n)>) -> Bool:
  match w:
    case Walk{seen, _, _, _}:
      Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, seen))

def Walk.look(w: Walk, +k: List<&2, Word(8n)>, t: Nm.Trie<Bk.Def>) -> Look:
  Look.if(Walk.seen(w, k), k, t)

# the names that the walk goes into before it puts the def down
def Look.names(l: Look) -> List<&2, List<&2, Word(8n)>>:
  match l:
    case Look.new{d}:
      Def.runs(d)
    case _:
      Nil{}

def Walk.fail(w: Walk) -> Walk:
  match w:
    case Walk{seen, out, more, _}:
      Walk{seen, out, more, False{}}

def Walk.enter(l: Look, k: List<&2, Word(8n)>, w: Walk) -> Walk:
  match l w:
    case Look.new{d} Walk{seen, out, more, ok}:
      Walk{Nm.Trie.set(Unit, k, Some{Unit{}}, seen), out, Def.rest(d, more), ok}
    case Look.old{} w0:
      w0
    case Look.none{} w0:
      Walk.fail(w0)

def Walk.leave(l: Look, w: Walk) -> Walk:
  match l w:
    case Look.new{d} Walk{seen, out, more, ok}:
      Walk{seen, Con{d, out}, more, ok}
    case _ w0:
      w0

# w after the names ks. n: how deep a call may be
def Walk.go(n: Nat, ks: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<Bk.Def>, +w: Walk) -> Walk:
  match n ks:
    case _ Nil{}:
      w
    case 0n Con{_, _}:
      Walk.fail(w)
    case 1n++p Con{+k, rest}:
      +l = Walk.look(w, k, t)
      Walk.go(1n+p, rest, t, Walk.leave(l, Walk.go(p, Look.names(l), t, Walk.enter(l, k, w))))

# a round goes into the names that the last one left
def Walk.rounds(m: Nat, +n: Nat, +t: Nm.Trie<Bk.Def>, w: Walk) -> Walk:
  match m w:
    case _ Walk{seen, out, Nil{}, ok}:
      Walk{seen, out, Nil{}, ok}
    case 0n Walk{seen, out, Con{k, ks}, _}:
      Walk{seen, out, Con{k, ks}, False{}}
    case 1n+l Walk{seen, out, Con{k, ks}, ok}:
      Walk.rounds(l, n, t, Walk.go(n, Con{k, ks}, t, Walk{seen, out, Nil{}, ok}))

# how deep a call, and how many rounds, a book may have. Past it, no question is asked
def Walk.room() -> Nat:
  U32.to_nat(65536)

# the walk from main. n: its room
def Used.walk(+n: Nat, t: Nm.Trie<Bk.Def>) -> Walk:
  Walk.rounds(n, n, t, Walk{Nm.Trie.empty{}, Nil{}, [Pg.Program.name.main()], True{}})

# Defs of the start
# -----------------
#
# "Typed and live" does not say that main takes the bytes of an input. These defs say it. A
# value of a list of bytes is made of the first ones, and the last ones apply main to it. No
# def names them, and they trust no name of the source: when Word is not the Word of a run, the
# solver does not find them.

def Term.lam(f: Bk.Term) -> Bk.Term:
  Bk.Term.Lam{Bk.Quan.Q1{}, f}

def Term.all(A: Bk.Term, B: Bk.Term) -> Bk.Term:
  Bk.Term.All{Bk.Quan.Q1{}, A, B}

# Word of n
def Type.word(n: Bk.Term) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Name.word()}, n}

def Term.of_nat(n: Nat) -> Bk.Term:
  match n:
    case 0n:
      Pg.Program.ctor(Name.zero(), [])
    case 1n+p:
      Pg.Program.ctor(Name.succ(), [Term.of_nat(p)])

def Type.byte() -> Bk.Term:
  Type.word(Term.of_nat(8n))

# the type of an input
def Type.bytes() -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{Name.list()}, Bk.Term.Lab{Name.q2()}}, Type.byte()}

def Def.own(k: List<&2, Word(8n)>, T: Bk.Term, v: Bk.Term) -> Bk.Def:
  Bk.Def{Name.own(k), T, v, False{}}

def Def.wcon() -> Bk.Def:
  Def.own(Pg.Program.name.wcon(),
    Bk.Term.All{Bk.Quan.Q0{}, Bk.Term.Ref{Name.nat()},
      Term.all(Bk.Term.Ref{Name.bool()}, Term.all(Type.word(Bk.Term.Var{1n}), Type.word(Pg.Program.ctor(Name.succ(), [Bk.Term.Var{2n}]))))},
    Bk.Term.Lam{Bk.Quan.Q0{}, Term.lam(Term.lam(Pg.Program.ctor(Pg.Program.name.wcon(), [Bk.Term.Var{1n}, Bk.Term.Var{0n}])))})

def Def.con() -> Bk.Def:
  Def.own(Pg.Program.name.con(), Term.all(Type.byte(), Term.all(Type.bytes(), Type.bytes())),
    Term.lam(Term.lam(Pg.Program.ctor(Pg.Program.name.con(), [Bk.Term.Var{1n}, Bk.Term.Var{0n}]))))

# main on an input, at the quantity of its binder
def Def.main(+q: Bk.Quan, C: Bk.Term) -> Bk.Def:
  Def.own(Pg.Program.name.main(), Term.all(Type.bytes(), C),
    Bk.Term.Lam{q, Bk.Term.App{q, Bk.Term.Ref{Pg.Program.name.main()}, Bk.Term.Var{0n}}})

# the next state of a session, from the one that wants an answer and the answer. It takes a
# state apart by the constructor Do, as the host does
def Def.turn(+C: Bk.Term) -> Bk.Def:
  Def.own(Name.do(), Term.all(C, Term.all(Type.bytes(), C)),
    Bk.Term.Prj{Bk.Term.Mat{Name.do(),
      Bk.Term.Prj{Term.lam(Bk.Term.Prj{Term.lam(Bk.Term.Mat{Pg.Program.name.unit(),
        Term.lam(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Var{0n}}), Bk.Term.Efq{}})})},
      Term.lam(Term.lam(Term.lam(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{2n}, Bk.Term.Var{1n}})))}})

# whether a type is a list by the name of its head
def Term.is_list(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.App{_, f, _}:
      Term.is_list(f)
    case Bk.Term.Ref{k}:
      Nm.Name.same(k, Name.list())
    case _:
      False{}

# the defs that take what main gives: a list of bytes, or a state of a session
def Ends.defs(list: Bool, q: Bk.Quan, +C: Bk.Term) -> List<&2, Bk.Def>:
  match list:
    case True{}:
      [Def.main(q, Type.bytes())]
    case False{}:
      [Def.main(q, C), Def.turn(C)]

def Type.ends(T: Bk.Term) -> List<&2, Bk.Def>:
  match T:
    case Bk.Term.All{q, _, +C}:
      Ends.defs(Term.is_list(C), q, C)
    # the solver finds no main with another type
    case _:
      [Def.main(Bk.Quan.Q1{}, Bk.Term.Efq{})]

# the defs of the start, for a main of the type T
def Start.defs(T: Bk.Term) -> List<&2, Bk.Def>:
  Con{Def.own(Pg.Program.name.nil(), Type.bytes(), Pg.Program.ctor(Pg.Program.name.nil(), [])),
    Con{Def.own(Pg.Program.name.true(), Bk.Term.Ref{Name.bool()}, Pg.Program.bit(True{})),
      Con{Def.own(Pg.Program.name.false(), Bk.Term.Ref{Name.bool()}, Pg.Program.bit(False{})),
        Con{Def.own(Pg.Program.name.wnil(), Type.word(Term.of_nat(0n)), Pg.Program.ctor(Pg.Program.name.wnil(), [])),
          Con{Def.wcon(), Con{Def.con(), Type.ends(T)}}}}}}

# the defs of rs, the last one first, then ds
def Defs.back(rs: List<&2, Bk.Def>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match rs:
    case Nil{}:
      ds
    case Con{d, rest}:
      Defs.back(rest, Con{d, ds})

# the book that the solver gets. out: the defs that main uses, the last one first; T: its type
def Used.book(T: Bk.Term, out: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  Defs.back(out, Start.defs(T))

# The question
# ------------

# n and the parts of t
def Term.size(t: Bk.Term, n: U32) -> U32:
  match t:
    case Bk.Term.Ann{x, T}:
      Term.size(x, Term.size(T, U32.inc(n)))
    case Bk.Term.Let{_, v, f}:
      Term.size(v, Term.size(f, U32.inc(n)))
    case Bk.Term.Typ{q}:
      Term.size(q, U32.inc(n))
    case Bk.Term.Min{a, b}:
      Term.size(a, Term.size(b, U32.inc(n)))
    case Bk.Term.All{_, A, B}:
      Term.size(A, Term.size(B, U32.inc(n)))
    case Bk.Term.Lam{_, f}:
      Term.size(f, U32.inc(n))
    case Bk.Term.App{_, f, x}:
      Term.size(f, Term.size(x, U32.inc(n)))
    case Bk.Term.Sig{_, A, B}:
      Term.size(A, Term.size(B, U32.inc(n)))
    case Bk.Term.Tup{_, a, b}:
      Term.size(a, Term.size(b, U32.inc(n)))
    case Bk.Term.Prj{h}:
      Term.size(h, U32.inc(n))
    case Bk.Term.Mat{_, h, m}:
      Term.size(h, Term.size(m, U32.inc(n)))
    case Bk.Term.Eql{a, b, T}:
      Term.size(a, Term.size(b, Term.size(T, U32.inc(n))))
    case Bk.Term.Rwt{e, P, f}:
      Term.size(e, Term.size(P, Term.size(f, U32.inc(n))))
    case _:
      U32.inc(n)

def Defs.size(ds: List<&2, Bk.Def>, n: U32) -> U32:
  match ds:
    case Nil{}:
      n
    case Con{Bk.Def{_, T, v, _}, rest}:
      Defs.size(rest, Term.size(T, Term.size(v, n)))

# about how many bytes the book ds has: 2^e
def Defs.log(ds: List<&2, Bk.Def>) -> U32:
  U32.add(U32.from_nat(U32.log2(Defs.size(ds, 1))), 4)

# the command that makes the solver's store, for a book of about 2^e bytes: 2^rows terms, and with them
# as many steps of a check. When a size is too small, the solver does not find the book
def Command.sizes(+rows: U32, +e: U32) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(73),
    So.Bytes.four(rows, So.Bytes.four(U32.sub(rows, 2), So.Bytes.four(U32.sub(U32.max(e, 14), 4), So.Bytes.four(U32.sub(U32.max(e, 14), 2), Nil{}))))}

# a command that gives the solver the next bytes of the book
def Command.more(bs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(66), bs}

# the command that gives the solver a def
def Command.def(d: Bk.Def) -> List<&2, Word(8n)>:
  Command.more(Wr.Write.def(d, Wr.Write.token(12, Nil{})))

# c after it got the defs rs. The solver reads the bytes of a def before the next ones are there, so
# the bytes of the whole book are never in memory at once
def Defs.feed(rs: List<&2, Bk.Def>, c: So.Core) -> So.Core:
  match rs:
    case Nil{}:
      c
    case Con{d, rest}:
      Defs.feed(rest, La.Reply.core(So.Core.run(Command.def(d), c)))

# the solver c with the book ds. The bytes of a book begin with its last def
def Book.core(rows: U32, e: U32, ds: List<&2, Bk.Def>, c: So.Core) -> So.Core:
  Defs.feed(Defs.back(ds, Nil{}),
    La.Reply.core(So.Core.run(Command.more(Wr.Write.token(11, Nil{})), La.Reply.core(So.Core.run(Command.sizes(rows, e), c)))))

# what the solver says of the count defs of that book, a byte for each: in the words of its laws
def Book.marks(rows: U32, e: U32, ds: List<&2, Bk.Def>, count: U32) -> List<&2, Word(8n)>:
  List.drop(&2, Word(8n), La.Reply.bytes(So.Core.run(La.Command.ask(0, count), Book.core(rows, e, ds, So.Core.first()))), 12n)

# whether bs begins with n bytes 1: each one says that the solver found a def
def Marks.are_found(n: Nat, bs: List<&2, Word(8n)>) -> Bool:
  match n bs:
    case 0n _:
      True{}
    case 1n+p Con{b, rest}:
      Bool.and(U32.is_eq(Sd.Byte.to_u32(b), 49), Marks.are_found(p, rest))
    case _ Nil{}:
      False{}

# whether one of the bytes says that the solver had no more steps
def Marks.are_short(bs: List<&2, Word(8n)>) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case Con{b, rest}:
      Bool.or(U32.is_eq(Sd.Byte.to_u32(b), 63), Marks.are_short(rest))

def Try.if(found: Bool, short: Bool, next: Unit -> Bool) -> Bool:
  match found short:
    case True{} _:
      True{}
    case False{} True{}:
      next(Unit{})
    case False{} False{}:
      False{}

# whether the solver finds all n defs of the book ds. When it had too few steps, it may try again
# with 4 times the store, m times
def Book.try(m: Nat, +rows: U32, +e: U32, +ds: List<&2, Bk.Def>, +n: Nat) -> Bool:
  match m:
    case 0n:
      Marks.are_found(n, Book.marks(rows, e, ds, U32.from_nat(n)))
    case 1n+p:
      +r = Book.marks(rows, e, ds, U32.from_nat(n))
      Try.if(Marks.are_found(n, r), Marks.are_short(r), u => Book.try(p, U32.add(rows, 2), e, ds, n))

# the first store has room for the terms of each book that we measured. The parameter k says how
# large the last one may be
def Defs.try(k: U32, +e: U32, ds: List<&2, Bk.Def>, n: Nat) -> Bool:
  +rows = U32.sub(U32.max(e, 16), 4)
  Book.try(U32.to_nat(U32.shr(U32.sub(U32.max(k, rows), rows))), rows, e, ds, n)

# whether the solver finds each def of the book ds
def Defs.are_found(k: U32, +ds: List<&2, Bk.Def>) -> Bool:
  +n = List.length(&2, Bk.Def, ds)
  # the question has the count as a U32
  Bool.and(Nat.is_eq(U32.to_nat(U32.from_nat(n)), n), Defs.try(k, Defs.log(ds), ds, n))

# Facts
# -----

def Walk.is_found(k: U32, T: Bk.Term, w: Walk) -> Bool:
  match w:
    case Walk{_, out, _, True{}}:
      Defs.are_found(k, Used.book(T, out))
    case Walk{_, _, _, False{}}:
      False{}

def Main.is_found(k: U32, m: Maybe<&2, Bk.Def>, t: Nm.Trie<Bk.Def>) -> Bool:
  match m:
    case Some{Bk.Def{_, T, _, _}}:
      Walk.is_found(k, T, Used.walk(Walk.room(), t))
    case None{}:
      False{}

# whether the solver finds the book of the defs t, with their types
def Trie.is_found(k: Nat, +t: Nm.Trie<Bk.Def>) -> Bool:
  Main.is_found(U32.from_nat(k), Nm.Trie.get(Bk.Def, Pg.Program.name.main(), t), t)

def Found.if(k: Nat, t: Unit -> Nm.Trie<Bk.Def>) -> Bool:
  match k:
    case 0n:
      False{}
    case 1n+p:
      Trie.is_found(1n+p, t(Unit{}))

# the work that the defs t allow
def Trie.steps(t: Nm.Trie<Bk.Def>) -> Nat:
  Steps.of(Nm.Trie.get(Bk.Def, Name.steps(), t))

def Trie.found(+t: Nm.Trie<Bk.Def>) -> Bool:
  Found.if(Trie.steps(t), u => t)

# the defs ds by name; the first def of a name counts
def Defs.of(ds: List<&2, Bk.Def>) -> Nm.Trie<Bk.Def>:
  match ds:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{+d, rest}:
      Nm.Trie.set(Bk.Def, Def.name(d), Some{d}, Defs.of(rest))

# whether the solver finds the book ds. k: the work that it allows
def Book.is_found(k: Nat, ds: List<&2, Bk.Def>) -> Bool:
  Found.if(k, u => Defs.of(ds))
