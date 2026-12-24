import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ./impl.bend as T
import ./subst.bend as Sb
import ./machine.bend as M
import ./quote.bend as Q
import ./show.bend as Sh

# Compute
# =======
#
# What the session asks of its host for the comparisons that defs owe (Solver.owing of
# Solver/impl.bend), so that compiled code runs them and not the evaluator. The host knows
# nothing of terms: it compiles the bytes of a book, runs the module on the bytes of an input,
# and gives back the output (README 1.6). All else is here.
#
# The compute book has the body of each def that the comparisons reach and that runs, under
# the def's own name, and a main that is a stack machine. The input is code for that machine,
# in postfix form: an operation is one byte, and an index is the three bytes after it, the
# highest first.
#
#   0 i   push the def of the index i          3     as 2, with the argument marked +
#   1 i   push the label of the index i        4     pop b, pop a, push (a, b)
#   2     pop x, pop f, push (f x)             5 i   pop y, pop x, compare them with the
#   6     give ? as an answer                        comparer of the index i, give 1 or 0
#
# The output has the answers, the last one first. A comparer is made from the head form of a
# type: labels; a pair whose first part is a label that chooses the comparer of the second
# part; a pair of two comparers. It gives True only when the two values are the same tree of
# pairs and labels, and False only when they are two such trees with two labels at one place.
# So an answer says whether the two sides convert, with any type: the type chooses only
# which comparer runs.
#
# Each name that this file makes starts with "Compute.", but main. A def of the book with
# such a name does not run here.

# Types
# -----

# an arm of a datatype: the label, and the comparer of what comes after it
type Arm is Data:
  Arm{k: T.Label, node: Nat}

# what compares two values of a type
type Node is Data:
  Node.enu{ks: List<&2, T.Label>}
  Node.data{arms: List<&2, Arm>}
  Node.pair{a: Nat, b: Nat}

# a closed type, and the index of its comparer
type Slot is Data:
  Slot{t: T.Tm, i: Nat}

# the comparers in work: the index of each type, the nodes by index (a type with no node
# has no comparer), how many indexes, the types whose node is not made yet, and the index of
# the type that was asked last
type Nodes is Data:
  Nodes{keys: List<&2, Slot>, nodes: M.Table<Node>, count: Nat, todo: List<&2, Slot>, last: Nat}

# the indexes that have no comparer, and whether the last pass found one more
type Bad is Data:
  Bad{bad: M.Table<Bool>, changed: Bool}

# what is left of a walk over the defs that the comparisons reach. An entry of the stack is
# twice a def's index to enter it, and one more to leave it. held: each def that was
# entered. runs: each def that runs. order: the defs that run, each one after the defs that
# its body names
type Trek is Data:
  Trek.next{stack: List<&2, Nat>, held: M.Table<Bool>, runs: M.Table<Bool>, order: List<&2, Nat>}
  Trek.enter{d: Nat, known: Bool, stack: List<&2, Nat>, held: M.Table<Bool>, runs: M.Table<Bool>, order: List<&2, Nat>}
  Trek.leave{d: Nat, ok: Bool, stack: List<&2, Nat>, held: M.Table<Bool>, runs: M.Table<Bool>, order: List<&2, Nat>}

# the leaves of a trie of the machine: the index of each def or label that has one, the
# term of each leaf by index, and how many
type Leaves is Data:
  Leaves{at: M.Table<Nat>, terms: M.Table<Bk.Term>, count: Nat}

# where the leaves of a trie come from: a table, or the chunks of the trie of a kind
type Source is Data:
  Source.terms{terms: M.Table<Bk.Term>}
  Source.chunks{kind: U32}

# what the session keeps of the compute book that it wrote last. off: the host runs no
# compiled code, so nothing is asked. key: the number of the book. live: the host has it,
# and no def that it holds changed since. held: each def that the book was made from. order:
# the defs that it has. refs and labs: the index of each def and of each label that an input
# can push. types: the index of each type that has a comparer
type Kept is Data:
  Kept{off: Bool, key: Nat, live: Bool, held: M.Table<Bool>, order: List<&2, Nat>, refs: M.Table<Nat>, labs: M.Table<Nat>, types: List<&2, Slot>}

# what the session does for the comparisons that are owed
type Plan is Data:
  # nothing is asked: each comparison runs in the session
  Plan.none{kept: Kept}
  # the request of the host, and what is kept when the host has answered
  Plan.ask{request: List<&2, Word(8n)>, kept: Kept}

# The bytes of a book
# -------------------
#
# The form is the one of Write of src/Shared/DataForm.lean, which Book.read of
# src/Book/impl.bend reads. Each function gives the bytes of a part, then rest.

def Put.tok(tag: U32, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(tag), Con{Sd.Byte.from_u32(0), rest}}

# the bytes of a name, the last one first
def Put.bytes(k: List<&2, Word(8n)>, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match k:
    case Nil{}:
      acc
    case Con{b, more}:
      Put.bytes(more, Con{Sd.Byte.from_u32(6), Con{b, acc}})

def Put.name(k: List<&2, Word(8n)>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put.tok(5, Put.bytes(k, rest))

def Put.succs(n: Nat, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      rest
    case 1n+m:
      Put.tok(4, Put.succs(m, rest))

def Put.quan(q: Bk.Quan, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match q:
    case Bk.Quan.Q0{}:
      Put.tok(0, rest)
    case Bk.Quan.Q1{}:
      Put.tok(1, rest)
    case Bk.Quan.Q2{}:
      Put.tok(2, rest)

# the names, the last one first
def Put.names(ks: List<&2, List<&2, Word(8n)>>, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ks:
    case Nil{}:
      acc
    case Con{k, more}:
      Put.names(more, Put.name(k, Put.tok(8, acc)))

def Put.term(t: Bk.Term, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Var{i}:
      Put.tok(3, Put.succs(i, Put.tok(14, rest)))
    case Bk.Term.Ref{k}:
      Put.name(k, Put.tok(15, rest))
    case Bk.Term.Ann{x, A}:
      Put.term(x, Put.term(A, Put.tok(16, rest)))
    case Bk.Term.Let{q, v, f}:
      Put.quan(q, Put.term(v, Put.term(f, Put.tok(17, rest))))
    case Bk.Term.Typ{q}:
      Put.term(q, Put.tok(18, rest))
    case Bk.Term.Min{a, b}:
      Put.term(a, Put.term(b, Put.tok(19, rest)))
    case Bk.Term.All{q, A, B}:
      Put.quan(q, Put.term(A, Put.term(B, Put.tok(20, rest))))
    case Bk.Term.Lam{q, f}:
      Put.quan(q, Put.term(f, Put.tok(21, rest)))
    case Bk.Term.App{q, f, x}:
      Put.quan(q, Put.term(f, Put.term(x, Put.tok(22, rest))))
    case Bk.Term.Sig{q, A, B}:
      Put.quan(q, Put.term(A, Put.term(B, Put.tok(23, rest))))
    case Bk.Term.Tup{q, a, b}:
      Put.quan(q, Put.term(a, Put.term(b, Put.tok(24, rest))))
    case Bk.Term.Prj{h}:
      Put.term(h, Put.tok(25, rest))
    case Bk.Term.Enu{ks}:
      Put.tok(7, Put.names(ks, Put.tok(26, rest)))
    case Bk.Term.Lab{k}:
      Put.name(k, Put.tok(27, rest))
    case Bk.Term.Mat{k, h, m}:
      Put.name(k, Put.term(h, Put.term(m, Put.tok(28, rest))))
    case Bk.Term.Efq{}:
      Put.tok(29, rest)
    case Bk.Term.Eql{a, b, A}:
      Put.term(a, Put.term(b, Put.term(A, Put.tok(30, rest))))
    case Bk.Term.Rfl{}:
      Put.tok(31, rest)
    case Bk.Term.Rwt{e, P, f}:
      Put.term(e, Put.term(P, Put.term(f, Put.tok(32, rest))))

# a def of the compute book that unfolds, of the name k and the body v. No run reads a type,
# so each def has the type <()>
def Put.def(k: List<&2, Word(8n)>, v: Bk.Term, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put.name(k, Put.term(Bk.Term.Enu{[Pg.Program.name.unit()]}, Put.term(v, Put.tok(9, Put.tok(13, Put.tok(12, rest))))))

# A term of the solver as a term of the book
# ------------------------------------------

# the names of the labels by number
def Ln.go(names: List<&2, List<&2, Word(8n)>>, n: Nat, t: M.Table<List<&2, Word(8n)>>) -> M.Table<List<&2, Word(8n)>>:
  match names n:
    case Con{k, rest} 1n++m:
      Ln.go(rest, m, M.Table.set(List<&2, Word(8n)>, m, t, Some{k}))
    case _ _:
      t

def Ln.of(ls: T.Labels) -> M.Table<List<&2, Word(8n)>>:
  match ls:
    case T.Labels{_, names, count}:
      Ln.go(names, count, M.Table.none{})

def Back.label(ln: M.Table<List<&2, Word(8n)>>, l: T.Label) -> List<&2, Word(8n)>:
  match l:
    case T.Label{i}:
      Sh.Names.key(M.Table.get(List<&2, Word(8n)>, ln, i))

def Back.labels(+ln: M.Table<List<&2, Word(8n)>>, ks: List<&2, T.Label>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{Back.label(ln, k), Back.labels(ln, rest)}

# the term of the book that t stands for: Tm.back of meaning.bend, with the names of the
# defs and of the labels in tables
def Back.tm(+keys: M.Table<List<&2, Word(8n)>>, +ln: M.Table<List<&2, Word(8n)>>, t: T.Tm) -> Bk.Term:
  match t:
    case T.Tm.Var{i}:
      Bk.Term.Var{i}
    case T.Tm.Ref{d}:
      Bk.Term.Ref{Sh.Names.key(M.Table.get(List<&2, Word(8n)>, keys, d))}
    case T.Tm.Out{k}:
      Bk.Term.Ref{k}
    case T.Tm.Ann{x, A}:
      Bk.Term.Ann{Back.tm(keys, ln, x), Back.tm(keys, ln, A)}
    case T.Tm.Let{q, v, f}:
      Bk.Term.Let{q, Back.tm(keys, ln, v), Back.tm(keys, ln, f)}
    case T.Tm.Typ{q}:
      Bk.Term.Typ{Back.tm(keys, ln, q)}
    case T.Tm.Min{a, b}:
      Bk.Term.Min{Back.tm(keys, ln, a), Back.tm(keys, ln, b)}
    case T.Tm.All{q, A, B}:
      Bk.Term.All{q, Back.tm(keys, ln, A), Back.tm(keys, ln, B)}
    case T.Tm.Lam{q, f}:
      Bk.Term.Lam{q, Back.tm(keys, ln, f)}
    case T.Tm.App{q, f, x}:
      Bk.Term.App{q, Back.tm(keys, ln, f), Back.tm(keys, ln, x)}
    case T.Tm.Sig{q, A, B}:
      Bk.Term.Sig{q, Back.tm(keys, ln, A), Back.tm(keys, ln, B)}
    case T.Tm.Tup{q, a, b}:
      Bk.Term.Tup{q, Back.tm(keys, ln, a), Back.tm(keys, ln, b)}
    case T.Tm.Prj{h}:
      Bk.Term.Prj{Back.tm(keys, ln, h)}
    case T.Tm.Enu{ks}:
      Bk.Term.Enu{Back.labels(ln, ks)}
    case T.Tm.Lab{k}:
      Bk.Term.Lab{Back.label(ln, k)}
    case T.Tm.Mat{k, h, m}:
      Bk.Term.Mat{Back.label(ln, k), Back.tm(keys, ln, h), Back.tm(keys, ln, m)}
    case T.Tm.Efq{}:
      Bk.Term.Efq{}
    case T.Tm.Eql{a, b, A}:
      Bk.Term.Eql{Back.tm(keys, ln, a), Back.tm(keys, ln, b), Back.tm(keys, ln, A)}
    case T.Tm.Rfl{}:
      Bk.Term.Rfl{}
    case T.Tm.Rwt{e, P, f}:
      Bk.Term.Rwt{Back.tm(keys, ln, e), Back.tm(keys, ln, P), Back.tm(keys, ln, f)}

# Names and parts of the terms that this file makes
# -------------------------------------------------

# "Compute."
def Gen.prefix() -> List<&2, U32>:
  [67, 111, 109, 112, 117, 116, 101, 46]

# the name of a def of the machine: "Compute." and the codes
def Gen.name(cs: List<&2, U32>) -> List<&2, Word(8n)>:
  Sh.Show.codes(Gen.prefix(), Sh.Show.codes(cs, Nil{}))

def Gen.digits(n: Nat, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Con{Sd.Byte.from_u32(48), rest}
    case 1n+m:
      Sh.Show.digits(20n, 1n+m, rest)

# the name of a numbered def: "Compute.", the letter and the number
def Gen.numbered(letter: U32, n: Nat) -> List<&2, Word(8n)>:
  Sh.Show.codes(Gen.prefix(), Con{Sd.Byte.from_u32(letter), Gen.digits(n, Nil{})})

# the comparer of an index
def Gen.eq(i: Nat) -> Bk.Term:
  Bk.Term.Ref{Gen.numbered(101, i)}

def Gen.starts(k: List<&2, Word(8n)>, p: List<&2, Word(8n)>) -> Bool:
  match k p:
    case _ Nil{}:
      True{}
    case Nil{} Con{_, _}:
      False{}
    case Con{b, more} Con{c, q}:
      Bool.and(Sd.Byte.is_eq(b, c), Gen.starts(more, q))

# the compute book has its own def of this name
def Gen.taken(+k: List<&2, Word(8n)>) -> Bool:
  Bool.or(Sd.Name.is_eq(k, Pg.Program.name.main()), Gen.starts(k, Gen.name(Nil{})))

def Gen.raw() -> Bk.Term:
  Bk.Term.Ref{Gen.name([114, 97, 119])}

def Gen.byte() -> Bk.Term:
  Bk.Term.Ref{Gen.name([98, 121, 116, 101])}

# feed1, feed2 and feed3
def Gen.feed(n: U32) -> Bk.Term:
  Bk.Term.Ref{Gen.name([102, 101, 101, 100, U32.add(48, n)])}

def Gen.push() -> Bk.Term:
  Bk.Term.Ref{Gen.name([112, 117, 115, 104])}

# app1 and app2
def Gen.app(n: U32) -> Bk.Term:
  Bk.Term.Ref{Gen.name([97, 112, 112, U32.add(48, n)])}

def Gen.tup() -> Bk.Term:
  Bk.Term.Ref{Gen.name([116, 117, 112])}

def Gen.verdict() -> Bk.Term:
  Bk.Term.Ref{Gen.name([118, 101, 114, 100, 105, 99, 116])}

def Gen.test() -> Bk.Term:
  Bk.Term.Ref{Gen.name([116, 101, 115, 116])}

def Gen.none() -> Bk.Term:
  Bk.Term.Ref{Gen.name([110, 111, 110, 101])}

def Gen.op() -> Bk.Term:
  Bk.Term.Ref{Gen.name([111, 112])}

def Gen.go() -> Bk.Term:
  Bk.Term.Ref{Gen.name([103, 111])}

def G.var(i: Nat) -> Bk.Term:
  Bk.Term.Var{i}

def G.lam(f: Bk.Term) -> Bk.Term:
  Bk.Term.Lam{Bk.Quan.Q1{}, f}

def G.app(f: Bk.Term, x: Bk.Term) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, f, x}

def G.app2(f: Bk.Term, x: Bk.Term, y: Bk.Term) -> Bk.Term:
  G.app(G.app(f, x), y)

def G.app3(f: Bk.Term, x: Bk.Term, y: Bk.Term, z: Bk.Term) -> Bk.Term:
  G.app(G.app2(f, x, y), z)

def G.tup(a: Bk.Term, b: Bk.Term) -> Bk.Term:
  Bk.Term.Tup{Bk.Quan.Q1{}, a, b}

def G.unit() -> Bk.Term:
  Bk.Term.Lab{Pg.Program.name.unit()}

def G.true() -> Bk.Term:
  Bk.Term.Lab{Pg.Program.name.true()}

def G.false() -> Bk.Term:
  Bk.Term.Lab{Pg.Program.name.false()}

# λ{(,): λx => f}: f with the first part of a pair as its variable 0, on the second part
def G.part(f: Bk.Term) -> Bk.Term:
  Bk.Term.Prj{G.lam(f)}

# λ{(): x; λ{}}: x, on the () that ends the fields of a constructor
def G.end(x: Bk.Term) -> Bk.Term:
  Bk.Term.Mat{Pg.Program.name.unit(), x, Bk.Term.Efq{}}

def G.flag(b: Bool) -> Bk.Term:
  match b:
    case True{}:
      G.true()
    case False{}:
      G.false()

# what takes a bit and gives zero for False and one for True
def G.bit(zero: Bk.Term, one: Bk.Term) -> Bk.Term:
  Bk.Term.Mat{Pg.Program.name.false(), zero, Bk.Term.Mat{Pg.Program.name.true(), one, Bk.Term.Efq{}}}

# a word of the w low bits of n, as an input has it: the lowest bit first
def G.word(w: Nat, +n: Nat) -> Bk.Term:
  match w:
    case 0n:
      G.tup(Bk.Term.Lab{Pg.Program.name.wnil()}, G.unit())
    case 1n+v:
      G.tup(
        Bk.Term.Lab{Pg.Program.name.wcon()},
        G.tup(
          G.tup(G.flag(Nat.is_eq(Nat.mod(n, 2n), 1n)), G.unit()),
          G.tup(G.word(v, Nat.div(n, 2n)), G.unit())
        )
      )

# the output o with the byte n in front
def G.out(n: Nat, o: Bk.Term) -> Bk.Term:
  G.tup(Bk.Term.Lab{Pg.Program.name.con()}, G.tup(G.word(8n, n), G.tup(o, G.unit())))

# The machine
# -----------

# raw: the label of a bit
def Machine.raw() -> Bk.Term:
  G.part(G.end(G.var(0n)))

# byte f w: f on the bits of the word w, the highest first
def Machine.byte() -> Bk.Term:
  G.lam(
    Bk.Term.Prj{
      Bk.Term.Mat{
        Pg.Program.name.wcon(),
        G.part(G.part(G.end(G.app3(Gen.byte(), G.var(2n), G.var(0n), G.app(Gen.raw(), G.var(1n)))))),
        Bk.Term.Mat{Pg.Program.name.wnil(), G.end(G.var(0n)), Bk.Term.Efq{}}
      }
    }
  )

# a function of f and of an input that is not empty: inner has f as its variable 2, the
# first byte b as 1, and the input r after it as 0
def Machine.feed(inner: Bk.Term) -> Bk.Term:
  G.lam(Bk.Term.Prj{Bk.Term.Mat{Pg.Program.name.con(), G.part(G.part(G.end(inner))), Bk.Term.Efq{}}})

# feed1 f input: f on the 8 bits of the first byte, then on the rest of the input. feed2 and
# feed3: on the bits of 2 and of 3 bytes
def Machine.feed1() -> Bk.Term:
  Machine.feed(G.app3(Gen.byte(), G.var(2n), G.var(1n), G.var(0n)))

def Machine.feeds(n: U32) -> Bk.Term:
  Machine.feed(G.app2(Gen.feed(n), G.app2(Gen.byte(), G.var(2n), G.var(1n)), G.var(0n)))

# push v r s o: goes on with the input r, the value v on the stack s, and the output o
def Machine.push() -> Bk.Term:
  G.lam(G.lam(G.lam(G.lam(G.app3(Gen.go(), G.var(2n), G.tup(G.var(3n), G.var(1n)), G.var(0n))))))

# a function of the input r, of a stack with two values and of the output o: top has r as
# its variable 4, the upper value as 3, the lower one as 2, the rest of the stack as 1,
# and o as 0
def Machine.two(top: Bk.Term) -> Bk.Term:
  G.lam(G.part(G.part(G.lam(G.lam(top)))))

# app1 and app2: the lower value on the upper one, with the quantity q
def Machine.app(q: Bk.Quan) -> Bk.Term:
  Machine.two(G.app3(Gen.go(), G.var(4n), G.tup(Bk.Term.App{q, G.var(2n), G.var(3n)}, G.var(1n)), G.var(0n)))

def Machine.tup() -> Bk.Term:
  Machine.two(G.app3(Gen.go(), G.var(4n), G.tup(G.tup(G.var(2n), G.var(3n)), G.var(1n)), G.var(0n)))

# verdict: the byte 1 for True, 0 for False
def Machine.verdict() -> Bk.Term:
  Bk.Term.Mat{Pg.Program.name.true(), G.word(8n, 49n), Bk.Term.Mat{Pg.Program.name.false(), G.word(8n, 48n), Bk.Term.Efq{}}}

# test e: the comparer e on the two values of the top of the stack, and its verdict as one
# more byte of the output
def Machine.test() -> Bk.Term:
  G.lam(
    Machine.two(
      G.app3(
        Gen.go(),
        G.var(4n),
        G.var(1n),
        Bk.Term.Tup{
          Bk.Quan.Q1{},
          Bk.Term.Lab{Pg.Program.name.con()},
          G.tup(G.app(Gen.verdict(), G.app2(G.var(5n), G.var(2n), G.var(3n))), G.tup(G.var(0n), G.unit()))
        }
      )
    )
  )

# none r s o: goes on with ? as one more byte of the output
def Machine.none() -> Bk.Term:
  G.lam(G.lam(G.lam(G.app3(Gen.go(), G.var(2n), G.var(1n), G.out(63n, G.var(0n))))))

# op: what runs an operation, from the 8 bits of its byte, the highest first. R, L and Q are
# the tries of the defs, of the labels and of the comparers
def Machine.op() -> Bk.Term:
  G.lam(
    G.lam(
      G.lam(
        G.lam(
          G.lam(
            G.bit(
              G.bit(
                G.bit(G.app(Gen.feed(3), Bk.Term.Ref{Gen.name([82])}), G.app(Gen.feed(3), Bk.Term.Ref{Gen.name([76])})),
                G.bit(Gen.app(1), Gen.app(2))
              ),
              G.bit(G.bit(Gen.tup(), G.app(Gen.feed(3), Bk.Term.Ref{Gen.name([81])})), G.bit(Gen.none(), Bk.Term.Efq{}))
            )
          )
        )
      )
    )
  )

# go input stack output: the output when the input ends, else the operation of the first
# byte on the rest
def Machine.go() -> Bk.Term:
  Bk.Term.Prj{
    Bk.Term.Mat{
      Pg.Program.name.nil(),
      G.end(G.lam(G.lam(G.var(0n)))),
      Bk.Term.Mat{
        Pg.Program.name.con(),
        G.part(G.part(G.end(G.app3(Gen.byte(), Gen.op(), G.var(1n), G.var(0n))))),
        Bk.Term.Efq{}
      }
    }
  }

def Machine.main() -> Bk.Term:
  G.lam(G.app3(Gen.go(), G.var(0n), G.unit(), G.tup(Bk.Term.Lab{Pg.Program.name.nil()}, G.unit())))

def Put.ref(r: Bk.Term, v: Bk.Term, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match r:
    case Bk.Term.Ref{k}:
      Put.def(k, v, rest)
    case _:
      rest

# the defs of the machine
def Machine.put(rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put.ref(
    Gen.raw(),
    Machine.raw(),
    Put.ref(
      Gen.byte(),
      Machine.byte(),
      Put.ref(
        Gen.feed(1),
        Machine.feed1(),
        Put.ref(
          Gen.feed(2),
          Machine.feeds(1),
          Put.ref(
            Gen.feed(3),
            Machine.feeds(2),
            Put.ref(
              Gen.push(),
              Machine.push(),
              Put.ref(
                Gen.app(1),
                Machine.app(Bk.Quan.Q1{}),
                Put.ref(
                  Gen.app(2),
                  Machine.app(Bk.Quan.Q2{}),
                  Put.ref(
                    Gen.tup(),
                    Machine.tup(),
                    Put.ref(
                      Gen.verdict(),
                      Machine.verdict(),
                      Put.ref(
                        Gen.test(),
                        Machine.test(),
                        Put.ref(
                          Gen.none(),
                          Machine.none(),
                          Put.ref(Gen.op(), Machine.op(), Put.ref(Gen.go(), Machine.go(), Put.def(Pg.Program.name.main(), Machine.main(), rest)))
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
  )

# The tries
# ---------

def Pow.two(n: Nat) -> Nat:
  match n:
    case 0n:
      1n
    case 1n+m:
      Nat.mul(2n, Pow.two(m))

def Trie.term.of(t: Maybe<&2, Bk.Term>) -> Bk.Term:
  match t:
    case Some{x}:
      x
    case None{}:
      Bk.Term.Efq{}

def Trie.leaf(s: Source, +i: Nat) -> Bk.Term:
  match s:
    case Source.terms{terms}:
      Trie.term.of(M.Table.get(Bk.Term, terms, i))
    case Source.chunks{kind}:
      Bk.Term.Ref{Gen.numbered(kind, i)}

def Trie.cut(inside: Bool, node: Unit -> Bk.Term) -> Bk.Term:
  match inside:
    case True{}:
      node(Unit{})
    case False{}:
      Bk.Term.Efq{}

# the term that takes h bits, the highest first, and gives the leaf of the index base and
# the bits. No leaf has an index from n on, and a part with no leaf is λ{}
def Trie.term(h: Nat, +base: Nat, +n: Nat, +s: Source) -> Bk.Term:
  match h:
    case 0n:
      Trie.leaf(s, base)
    case 1n++g:
      Trie.cut(Nat.is_lt(base, n), u => G.bit(Trie.term(g, base, n, s), Trie.term(g, Nat.add(base, Pow.two(g)), n, s)))

# the defs of the chunks below c: each one is the trie of 16 leaves
def Trie.chunks(c: Nat, +kind: U32, +n: Nat, +terms: M.Table<Bk.Term>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match c:
    case 0n:
      rest
    case 1n++b:
      Trie.chunks(
        b,
        kind,
        n,
        terms,
        Put.def(Gen.numbered(kind, b), Trie.term(4n, Nat.mul(16n, b), n, Source.terms{terms}), rest)
      )

# the defs of the trie of n leaves, by 24 bits: one def for each 16 leaves, with the letter
# kind and its number as its name, and the def of the name top that chooses among those, since
# the compiler is slow on a def with many calls in a row
def Trie.put(top: U32, +kind: U32, +n: Nat, terms: M.Table<Bk.Term>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  +chunks = Nat.div(Nat.add(n, 15n), 16n)
  Trie.chunks(chunks, kind, n, terms, Put.def(Gen.name([top]), Trie.term(20n, 0n, chunks, Source.chunks{kind}), rest))

# The comparers
# -------------

def Eq.enu(+ln: M.Table<List<&2, Word(8n)>>, ks: List<&2, T.Label>) -> Bk.Term:
  match ks:
    case Nil{}:
      Bk.Term.Efq{}
    case Con{k, rest}:
      +name = Back.label(ln, k)
      Bk.Term.Mat{name, Bk.Term.Mat{name, G.true(), G.lam(G.false())}, Eq.enu(ln, rest)}

def Eq.arms(+ln: M.Table<List<&2, Word(8n)>>, arms: List<&2, Arm>) -> Bk.Term:
  match arms:
    case Nil{}:
      Bk.Term.Efq{}
    case Con{Arm{k, node}, rest}:
      +name = Back.label(ln, k)
      Bk.Term.Mat{
        name,
        G.lam(Bk.Term.Prj{Bk.Term.Mat{name, G.lam(G.app2(Gen.eq(node), G.var(1n), G.var(0n))), G.lam(G.lam(G.false()))}}),
        Eq.arms(ln, rest)
      }

# the comparer of a node: a function of two values that gives True or False
def Eq.term(node: Node, ln: M.Table<List<&2, Word(8n)>>) -> Bk.Term:
  match node:
    case Node.enu{ks}:
      Eq.enu(ln, ks)
    case Node.data{arms}:
      Bk.Term.Prj{Eq.arms(ln, arms)}
    case Node.pair{a, b}:
      G.part(
        G.lam(
          G.part(
            G.lam(
              G.app3(
                Bk.Term.Mat{
                  Pg.Program.name.true(),
                  G.lam(G.lam(G.app2(Gen.eq(b), G.var(1n), G.var(0n)))),
                  Bk.Term.Mat{Pg.Program.name.false(), G.lam(G.lam(G.false())), Bk.Term.Efq{}}
                },
                G.app2(Gen.eq(a), G.var(3n), G.var(1n)),
                G.var(2n),
                G.var(0n)
              )
            )
          )
        )
      )

def Flag.on(b: Maybe<&2, Bool>) -> Bool:
  match b:
    case Some{x}:
      x
    case None{}:
      False{}

def Eq.def(bad: Bool, i: Nat, node: Maybe<&2, Node>, ln: M.Table<List<&2, Word(8n)>>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match bad node:
    case False{} Some{x}:
      Put.def(Gen.numbered(101, i), Eq.term(x, ln), rest)
    case _ _:
      rest

# the defs of the comparers of the indexes below n
def Eq.defs(n: Nat, +nodes: M.Table<Node>, +bad: M.Table<Bool>, +ln: M.Table<List<&2, Word(8n)>>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      rest
    case 1n++i:
      Eq.defs(i, nodes, bad, ln, Eq.def(Flag.on(M.Table.get(Bool, bad, i)), i, M.Table.get(Node, nodes, i), ln, rest))

def Eq.leaf(bad: Bool, +i: Nat, terms: M.Table<Bk.Term>) -> M.Table<Bk.Term>:
  match bad:
    case True{}:
      terms
    case False{}:
      M.Table.set(Bk.Term, i, terms, Some{G.app(Gen.test(), Gen.eq(i))})

# the leaves of the trie of the comparers of the indexes below n
def Eq.leaves(n: Nat, +bad: M.Table<Bool>, terms: M.Table<Bk.Term>) -> M.Table<Bk.Term>:
  match n:
    case 0n:
      terms
    case 1n++i:
      Eq.leaves(i, bad, Eq.leaf(Flag.on(M.Table.get(Bool, bad, i)), i, terms))

# The nodes of the types
# ----------------------

def Keys.pick(same: Bool, i: Nat, rest: Unit -> Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match same:
    case True{}:
      Some{i}
    case False{}:
      rest(Unit{})

# the index of the type t
def Keys.find(keys: List<&2, Slot>, +t: T.Tm) -> Maybe<&2, Nat>:
  match keys:
    case Nil{}:
      None{}
    case Con{Slot{u, i}, rest}:
      Keys.pick(Sb.Tm.is_eq(u, t), i, x => Keys.find(rest, t))

def Nodes.keys(s: Nodes) -> List<&2, Slot>:
  match s:
    case Nodes{keys, _, _, _, _}:
      keys

def Nodes.count(s: Nodes) -> Nat:
  match s:
    case Nodes{_, _, count, _, _}:
      count

def Nodes.table(s: Nodes) -> M.Table<Node>:
  match s:
    case Nodes{_, nodes, _, _, _}:
      nodes

def Nodes.last(s: Nodes) -> Nat:
  match s:
    case Nodes{_, _, _, _, last}:
      last

def Nodes.put(old: Maybe<&2, Nat>, +t: T.Tm, s: Nodes) -> Nodes:
  match old s:
    case Some{i} Nodes{keys, nodes, count, todo, _}:
      Nodes{keys, nodes, count, todo, i}
    case None{} Nodes{keys, nodes, +count, todo, _}:
      Nodes{Con{Slot{t, count}, keys}, nodes, 1n+count, Con{Slot{t, count}, todo}, count}

# the nodes with an index for the type t, as the last one. A type that did not come back
# from its value has a new index with no node
def Nodes.add(t: Maybe<&2, T.Tm>, +s: Nodes) -> Nodes:
  match t:
    case Some{+u}:
      Nodes.put(Keys.find(Nodes.keys(s), u), u, s)
    case None{}:
      Nodes.put(None{}, T.Tm.Efq{}, s)

def Nodes.set(s: Nodes, i: Nat, node: Node) -> Nodes:
  match s:
    case Nodes{keys, nodes, count, todo, last}:
      Nodes{keys, M.Table.set(Node, i, nodes, Some{node}), count, todo, last}

def Arms.rev(xs: List<&2, Arm>, acc: List<&2, Arm>) -> List<&2, Arm>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      Arms.rev(rest, Con{x, acc})

# the node i of a datatype: for each label of the first part, the type of the second part
# at that label gives the arm
def Node.arms(ks: List<&2, T.Label>, +B: T.Tm, +env: List<&2, M.Val>, i: Nat, arms: List<&2, Arm>, s: Nodes) -> Nodes:
  match ks:
    case Nil{}:
      Nodes.set(s, i, Node.data{Arms.rev(arms, Nil{})})
    case Con{+k, rest}:
      +next = Nodes.add(Q.Val.quote(0n, M.Val.Lazy{B, Con{M.Val.Lab{k}, env}}), s)
      Node.arms(rest, B, env, i, Con{Arm{k, Nodes.last(next)}, arms}, next)

# the node i of a pair whose first part is no label: the second type is taken at a value
# that nothing is known of, the name of no def. A second type that reads it has no head
# form, and so no node
def Node.pair(+A: M.Val, B: T.Tm, env: List<&2, M.Val>, +i: Nat, s: Nodes) -> Nodes:
  +first = Nodes.add(Q.Val.quote(0n, A), s)
  +second = Nodes.add(Q.Val.quote(0n, M.Val.Lazy{B, Con{M.Val.Rigid{M.Head.Out{Nil{}}, Nil{}}, env}}), first)
  Nodes.set(second, i, Node.pair{Nodes.last(first), Nodes.last(second)})

def Node.sig(first: M.Val, A: M.Val, B: T.Tm, env: List<&2, M.Val>, i: Nat, s: Nodes) -> Nodes:
  match first:
    case M.Val.Enu{ks}:
      Node.arms(ks, B, env, i, Nil{}, s)
    case _:
      Node.pair(A, B, env, i, s)

# the nodes, with the node i of the type whose head form is v
def Node.of(tb: M.Table<T.Tm>, i: Nat, v: M.Val, s: Nodes) -> Nodes:
  match v:
    case M.Val.Enu{ks}:
      Nodes.set(s, i, Node.enu{ks})
    case M.Val.Sig{Bk.Quan.Q0{}, _, _, _}:
      s
    case M.Val.Sig{_, +A, B, env}:
      Node.sig(M.Ran.val(M.Val.force(100000n, tb, A, Nil{})), A, B, env, i, s)
    case _:
      s

# the nodes, with the node of each type that has none yet, and of each type that those
# name: at most n of them
def Nodes.go(n: Nat, +tb: M.Table<T.Tm>, s: Nodes) -> Nodes:
  match n s:
    case 0n x:
      x
    case 1n+_ Nodes{keys, nodes, count, Nil{}, last}:
      Nodes{keys, nodes, count, Nil{}, last}
    case 1n+m Nodes{keys, nodes, count, Con{Slot{t, i}, todo}, last}:
      Nodes.go(
        m,
        tb,
        Node.of(tb, i, M.Ran.val(M.Machine.run(100000n, tb, M.Mode.eval{t, Nil{}}, Nil{}, Nil{})), Nodes{keys, nodes, count, todo, last})
      )

def Arms.bad(arms: List<&2, Arm>, +bad: M.Table<Bool>) -> Bool:
  match arms:
    case Nil{}:
      False{}
    case Con{Arm{_, node}, rest}:
      Bool.or(Flag.on(M.Table.get(Bool, bad, node)), Arms.bad(rest, bad))

# the index has no node, or a node that names an index that has no comparer
def Node.bad(node: Maybe<&2, Node>, +bad: M.Table<Bool>) -> Bool:
  match node:
    case None{}:
      True{}
    case Some{Node.enu{_}}:
      False{}
    case Some{Node.data{arms}}:
      Arms.bad(arms, bad)
    case Some{Node.pair{a, b}}:
      Bool.or(Flag.on(M.Table.get(Bool, bad, a)), Flag.on(M.Table.get(Bool, bad, b)))

def Bad.mark(now: Bool, i: Nat, bad: M.Table<Bool>, changed: Bool) -> Bad:
  match now:
    case True{}:
      Bad{M.Table.set(Bool, i, bad, Some{True{}}), True{}}
    case False{}:
      Bad{bad, changed}

def Bad.at(+i: Nat, node: Maybe<&2, Node>, b: Bad) -> Bad:
  match b:
    case Bad{+bad, changed}:
      Bad.mark(Bool.and(Bool.not(Flag.on(M.Table.get(Bool, bad, i))), Node.bad(node, bad)), i, bad, changed)

# one pass over the indexes below n
def Bad.pass(n: Nat, +nodes: M.Table<Node>, b: Bad) -> Bad:
  match n:
    case 0n:
      b
    case 1n++i:
      Bad.pass(i, nodes, Bad.at(i, M.Table.get(Node, nodes, i), b))

def Bad.next(b: Bad, again: M.Table<Bool> -> M.Table<Bool>) -> M.Table<Bool>:
  match b:
    case Bad{bad, True{}}:
      again(bad)
    case Bad{bad, False{}}:
      bad

# the indexes that have no comparer: each one that reaches an index with no node. n: at
# most how many passes, and count passes are enough
def Bad.all(n: Nat, +count: Nat, +nodes: M.Table<Node>, bad: M.Table<Bool>) -> M.Table<Bool>:
  match n:
    case 0n:
      bad
    case 1n+m:
      Bad.next(Bad.pass(count, nodes, Bad{bad, False{}}), t => Bad.all(m, count, nodes, t))

def Keys.keep(bad: Bool, key: Slot, rest: List<&2, Slot>) -> List<&2, Slot>:
  match bad:
    case True{}:
      rest
    case False{}:
      Con{key, rest}

# the types that have a comparer
def Keys.good(keys: List<&2, Slot>, +bad: M.Table<Bool>) -> List<&2, Slot>:
  match keys:
    case Nil{}:
      Nil{}
    case Con{Slot{t, +i}, rest}:
      Keys.keep(Flag.on(M.Table.get(Bool, bad, i)), Slot{t, i}, Keys.good(rest, bad))

# The defs that the comparisons reach
# -----------------------------------

# an entry to enter each def that the term names, then acc
def Tm.enters(t: T.Tm, acc: List<&2, Nat>) -> List<&2, Nat>:
  match t:
    case T.Tm.Ref{d}:
      Con{Nat.mul(2n, d), acc}
    case T.Tm.Ann{x, A}:
      Tm.enters(x, Tm.enters(A, acc))
    case T.Tm.Let{_, v, f}:
      Tm.enters(v, Tm.enters(f, acc))
    case T.Tm.Typ{q}:
      Tm.enters(q, acc)
    case T.Tm.Min{a, b}:
      Tm.enters(a, Tm.enters(b, acc))
    case T.Tm.All{_, A, B}:
      Tm.enters(A, Tm.enters(B, acc))
    case T.Tm.Lam{_, f}:
      Tm.enters(f, acc)
    case T.Tm.App{_, f, x}:
      Tm.enters(f, Tm.enters(x, acc))
    case T.Tm.Sig{_, A, B}:
      Tm.enters(A, Tm.enters(B, acc))
    case T.Tm.Tup{_, a, b}:
      Tm.enters(a, Tm.enters(b, acc))
    case T.Tm.Prj{h}:
      Tm.enters(h, acc)
    case T.Tm.Mat{_, h, m}:
      Tm.enters(h, Tm.enters(m, acc))
    case T.Tm.Eql{a, b, A}:
      Tm.enters(a, Tm.enters(b, Tm.enters(A, acc)))
    case T.Tm.Rwt{e, P, f}:
      Tm.enters(e, Tm.enters(P, Tm.enters(f, acc)))
    case _:
      acc

def Enters.of(t: Maybe<&2, T.Tm>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match t:
    case Some{x}:
      Tm.enters(x, acc)
    case None{}:
      acc

# each def that the term names is the def d itself, or a def above it that runs; and the
# term has the name of no def
def Tm.runs(t: T.Tm, +d: Nat, +runs: M.Table<Bool>) -> Bool:
  match t:
    case T.Tm.Ref{+r}:
      Bool.or(Nat.is_eq(r, d), Bool.and(Nat.is_lt(r, d), Flag.on(M.Table.get(Bool, runs, r))))
    case T.Tm.Out{_}:
      False{}
    case T.Tm.Ann{x, A}:
      Bool.and(Tm.runs(x, d, runs), Tm.runs(A, d, runs))
    case T.Tm.Let{_, v, f}:
      Bool.and(Tm.runs(v, d, runs), Tm.runs(f, d, runs))
    case T.Tm.Typ{q}:
      Tm.runs(q, d, runs)
    case T.Tm.Min{a, b}:
      Bool.and(Tm.runs(a, d, runs), Tm.runs(b, d, runs))
    case T.Tm.All{_, A, B}:
      Bool.and(Tm.runs(A, d, runs), Tm.runs(B, d, runs))
    case T.Tm.Lam{_, f}:
      Tm.runs(f, d, runs)
    case T.Tm.App{_, f, x}:
      Bool.and(Tm.runs(f, d, runs), Tm.runs(x, d, runs))
    case T.Tm.Sig{_, A, B}:
      Bool.and(Tm.runs(A, d, runs), Tm.runs(B, d, runs))
    case T.Tm.Tup{_, a, b}:
      Bool.and(Tm.runs(a, d, runs), Tm.runs(b, d, runs))
    case T.Tm.Prj{h}:
      Tm.runs(h, d, runs)
    case T.Tm.Mat{_, h, m}:
      Bool.and(Tm.runs(h, d, runs), Tm.runs(m, d, runs))
    case T.Tm.Eql{a, b, A}:
      Bool.and(Tm.runs(a, d, runs), Bool.and(Tm.runs(b, d, runs), Tm.runs(A, d, runs)))
    case T.Tm.Rwt{e, P, f}:
      Bool.and(Tm.runs(e, d, runs), Bool.and(Tm.runs(P, d, runs), Tm.runs(f, d, runs)))
    case _:
      True{}

# the def d of the name k runs: it unfolds with the body v, the compute book has no def of
# its name, and each def that v names runs
def Def.runs(d: Nat, k: Maybe<&2, List<&2, Word(8n)>>, v: Maybe<&2, T.Tm>, runs: M.Table<Bool>) -> Bool:
  match k v:
    case Some{n} Some{t}:
      Bool.and(Bool.not(Gen.taken(n)), Tm.runs(t, d, runs))
    case _ _:
      False{}

def Trek.step(
  enter: Bool,
  +d: Nat,
  +keys: M.Table<List<&2, Word(8n)>>,
  +tb: M.Table<T.Tm>,
  stack: List<&2, Nat>,
  +held: M.Table<Bool>,
  +runs: M.Table<Bool>,
  order: List<&2, Nat>
) -> Trek:
  match enter:
    case True{}:
      Trek.enter{d, Flag.on(M.Table.get(Bool, held, d)), stack, held, runs, order}
    case False{}:
      Trek.leave{d, Def.runs(d, M.Table.get(List<&2, Word(8n)>, keys, d), M.Table.get(T.Tm, tb, d), runs), stack, held, runs, order}

# the walk from the defs of the stack through the bodies that unfold. A def is left after
# each def that its body names, but those that the walk is in: such a def is above it in no
# book in which both run
def Trek.go(n: Nat, +keys: M.Table<List<&2, Word(8n)>>, +tb: M.Table<T.Tm>, job: Trek) -> Trek:
  match n job:
    case 0n j:
      j
    case 1n+_ Trek.next{Nil{}, held, runs, order}:
      Trek.next{Nil{}, held, runs, order}
    case 1n+m Trek.next{Con{+e, rest}, held, runs, order}:
      Trek.go(m, keys, tb, Trek.step(Nat.is_eq(Nat.mod(e, 2n), 0n), Nat.div(e, 2n), keys, tb, rest, held, runs, order))
    case 1n+m Trek.enter{_, True{}, rest, held, runs, order}:
      Trek.go(m, keys, tb, Trek.next{rest, held, runs, order})
    case 1n+m Trek.enter{+d, False{}, rest, held, runs, order}:
      Trek.go(
        m,
        keys,
        tb,
        Trek.next{
          Enters.of(M.Table.get(T.Tm, tb, d), Con{1n+Nat.mul(2n, d), rest}),
          M.Table.set(Bool, d, held, Some{True{}}),
          runs,
          order
        }
      )
    case 1n+m Trek.leave{+d, True{}, rest, held, runs, order}:
      Trek.go(m, keys, tb, Trek.next{rest, held, M.Table.set(Bool, d, runs, Some{True{}}), Con{d, order}})
    case 1n+m Trek.leave{_, False{}, rest, held, runs, order}:
      Trek.go(m, keys, tb, Trek.next{rest, held, runs, order})

def Trek.held(t: Trek) -> M.Table<Bool>:
  match t:
    case Trek.next{_, held, _, _}:
      held
    case Trek.enter{_, _, _, held, _, _}:
      held
    case Trek.leave{_, _, _, held, _, _}:
      held

def Trek.order(t: Trek) -> List<&2, Nat>:
  match t:
    case Trek.next{_, _, _, order}:
      order
    case Trek.enter{_, _, _, _, _, order}:
      order
    case Trek.leave{_, _, _, _, _, order}:
      order

# an entry for each def that the sides and the type of an equation name, then acc
def Roots.type(A: Maybe<&2, T.Tm>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match A:
    case Some{T.Tm.Eql{a, b, D}}:
      Tm.enters(a, Tm.enters(b, Tm.enters(D, acc)))
    case _:
      acc

def Roots.of(owing: List<&2, Nat>, +tt: M.Table<T.Tm>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match owing:
    case Nil{}:
      acc
    case Con{i, rest}:
      Roots.of(rest, tt, Roots.type(M.Table.get(T.Tm, tt, i), acc))

# The leaves of the defs and of the labels
# ----------------------------------------

def Leaves.at(s: Leaves) -> M.Table<Nat>:
  match s:
    case Leaves{at, _, _}:
      at

def Leaves.terms(s: Leaves) -> M.Table<Bk.Term>:
  match s:
    case Leaves{_, terms, _}:
      terms

def Leaves.count(s: Leaves) -> Nat:
  match s:
    case Leaves{_, _, count}:
      count

# the leaves, with a leaf that pushes v for the index i when it has none
def Leaves.add(old: Maybe<&2, Nat>, i: Nat, v: Unit -> Bk.Term, s: Leaves) -> Leaves:
  match old s:
    case Some{_} x:
      x
    case None{} Leaves{at, terms, +count}:
      Leaves{M.Table.set(Nat, i, at, Some{count}), M.Table.set(Bk.Term, count, terms, Some{G.app(Gen.push(), v(Unit{}))}), 1n+count}

def Tm.is_rfl(t: Maybe<&2, T.Tm>) -> Bool:
  match t:
    case Some{T.Tm.Rfl{}}:
      True{}
    case _:
      False{}

# a def whose body is {==} is a value already, so no input pushes it
def Refs.add(rfl: Bool, +d: Nat, k: List<&2, Word(8n)>, +s: Leaves) -> Leaves:
  match rfl:
    case True{}:
      s
    case False{}:
      Leaves.add(M.Table.get(Nat, Leaves.at(s), d), d, u => Bk.Term.Ref{k}, s)

# a leaf for each def of the order
def Refs.go(order: List<&2, Nat>, +keys: M.Table<List<&2, Word(8n)>>, +tb: M.Table<T.Tm>, s: Leaves) -> Leaves:
  match order:
    case Nil{}:
      s
    case Con{+d, rest}:
      Refs.go(rest, keys, tb, Refs.add(Tm.is_rfl(M.Table.get(T.Tm, tb, d)), d, Sh.Names.key(M.Table.get(List<&2, Word(8n)>, keys, d)), s))

def Labs.add(l: T.Label, ln: M.Table<List<&2, Word(8n)>>, +s: Leaves) -> Leaves:
  match l:
    case T.Label{+i}:
      Leaves.add(M.Table.get(Nat, Leaves.at(s), i), i, u => Bk.Term.Lab{Back.label(ln, T.Label{i})}, s)

def Labs.list(ks: List<&2, T.Label>, +ln: M.Table<List<&2, Word(8n)>>, s: Leaves) -> Leaves:
  match ks:
    case Nil{}:
      s
    case Con{k, rest}:
      Labs.list(rest, ln, Labs.add(k, ln, s))

# a leaf for each label of the term
def Labs.tm(t: T.Tm, +ln: M.Table<List<&2, Word(8n)>>, s: Leaves) -> Leaves:
  match t:
    case T.Tm.Ann{x, A}:
      Labs.tm(A, ln, Labs.tm(x, ln, s))
    case T.Tm.Let{_, v, f}:
      Labs.tm(f, ln, Labs.tm(v, ln, s))
    case T.Tm.Typ{q}:
      Labs.tm(q, ln, s)
    case T.Tm.Min{a, b}:
      Labs.tm(b, ln, Labs.tm(a, ln, s))
    case T.Tm.All{_, A, B}:
      Labs.tm(B, ln, Labs.tm(A, ln, s))
    case T.Tm.Lam{_, f}:
      Labs.tm(f, ln, s)
    case T.Tm.App{_, f, x}:
      Labs.tm(x, ln, Labs.tm(f, ln, s))
    case T.Tm.Sig{_, A, B}:
      Labs.tm(B, ln, Labs.tm(A, ln, s))
    case T.Tm.Tup{_, a, b}:
      Labs.tm(b, ln, Labs.tm(a, ln, s))
    case T.Tm.Prj{h}:
      Labs.tm(h, ln, s)
    case T.Tm.Enu{ks}:
      Labs.list(ks, ln, s)
    case T.Tm.Lab{k}:
      Labs.add(k, ln, s)
    case T.Tm.Mat{k, h, m}:
      Labs.tm(m, ln, Labs.tm(h, ln, Labs.add(k, ln, s)))
    case T.Tm.Eql{a, b, A}:
      Labs.tm(A, ln, Labs.tm(b, ln, Labs.tm(a, ln, s)))
    case T.Tm.Rwt{e, P, f}:
      Labs.tm(f, ln, Labs.tm(P, ln, Labs.tm(e, ln, s)))
    case _:
      s

def Labs.of(t: Maybe<&2, T.Tm>, ln: M.Table<List<&2, Word(8n)>>, s: Leaves) -> Leaves:
  match t:
    case Some{x}:
      Labs.tm(x, ln, s)
    case None{}:
      s

# a leaf for each label of the types and of the bodies of the defs
def Labs.go(ds: List<&2, Nat>, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +ln: M.Table<List<&2, Word(8n)>>, s: Leaves) -> Leaves:
  match ds:
    case Nil{}:
      s
    case Con{+d, rest}:
      Labs.go(rest, tt, tb, ln, Labs.of(M.Table.get(T.Tm, tb, d), ln, Labs.of(M.Table.get(T.Tm, tt, d), ln, s)))

# The input
# ---------

# an index as three bytes, the highest first
def Code.index(+i: Nat, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{
    Sd.Word.from_nat(8n, Nat.mod(Nat.div(i, 65536n), 256n)),
    Con{Sd.Word.from_nat(8n, Nat.mod(Nat.div(i, 256n), 256n)), Con{Sd.Word.from_nat(8n, Nat.mod(i, 256n)), rest}}
  }

def Code.push(op: U32, i: Maybe<&2, Nat>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match i:
    case Some{n}:
      Con{Sd.Byte.from_u32(op), Code.index(n, rest)}
    case None{}:
      rest

def Code.has(i: Maybe<&2, Nat>) -> Bool:
  match i:
    case Some{_}:
      True{}
    case None{}:
      False{}

# the term has code: it is made of defs and labels that have a leaf, of calls with a live
# argument, and of pairs with no mark
def Code.ok(t: T.Tm, +refs: M.Table<Nat>, +labs: M.Table<Nat>) -> Bool:
  match t:
    case T.Tm.Ref{d}:
      Code.has(M.Table.get(Nat, refs, d))
    case T.Tm.Lab{T.Label{i}}:
      Code.has(M.Table.get(Nat, labs, i))
    case T.Tm.App{Bk.Quan.Q0{}, _, _}:
      False{}
    case T.Tm.App{_, f, x}:
      Bool.and(Code.ok(f, refs, labs), Code.ok(x, refs, labs))
    case T.Tm.Tup{Bk.Quan.Q1{}, a, b}:
      Bool.and(Code.ok(a, refs, labs), Code.ok(b, refs, labs))
    case _:
      False{}

def Code.app(q: Bk.Quan) -> Word(8n):
  match q:
    case Bk.Quan.Q2{}:
      Sd.Byte.from_u32(3)
    case _:
      Sd.Byte.from_u32(2)

# the code that leaves the value of a term that has code on the stack
def Code.put(t: T.Tm, +refs: M.Table<Nat>, +labs: M.Table<Nat>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match t:
    case T.Tm.Ref{d}:
      Code.push(0, M.Table.get(Nat, refs, d), rest)
    case T.Tm.Lab{T.Label{i}}:
      Code.push(1, M.Table.get(Nat, labs, i), rest)
    case T.Tm.App{q, f, x}:
      Code.put(f, refs, labs, Code.put(x, refs, labs, Con{Code.app(q), rest}))
    case T.Tm.Tup{_, a, b}:
      Code.put(a, refs, labs, Code.put(b, refs, labs, Con{Sd.Byte.from_u32(4), rest}))
    case _:
      rest

def Owed.find(ok: Bool, types: List<&2, Slot>, D: T.Tm) -> Maybe<&2, Nat>:
  match ok:
    case True{}:
      Keys.find(types, D)
    case False{}:
      None{}

# the index of the comparer of the comparison that a def of the type A owes, when its two
# sides have code and its type has a comparer
def Owed.type(A: Maybe<&2, T.Tm>, +refs: M.Table<Nat>, +labs: M.Table<Nat>, types: List<&2, Slot>) -> Maybe<&2, Nat>:
  match A:
    case Some{T.Tm.Eql{a, b, D}}:
      Owed.find(Bool.and(Code.ok(a, refs, labs), Code.ok(b, refs, labs)), types, D)
    case _:
      None{}

# the code of the comparison that a def of the type A owes, with the comparer at: it gives
# one answer. With no comparer the code gives the answer ?
def Owed.put(A: Maybe<&2, T.Tm>, at: Maybe<&2, Nat>, +refs: M.Table<Nat>, +labs: M.Table<Nat>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match A at:
    case Some{T.Tm.Eql{a, b, _}} Some{i}:
      Code.put(a, refs, labs, Code.put(b, refs, labs, Con{Sd.Byte.from_u32(5), Code.index(i, rest)}))
    case _ _:
      Con{Sd.Byte.from_u32(6), rest}

# the input for the comparisons of the defs owing, the one of the last def first, then acc:
# so the output has the answers in the order of the defs
def Input.go(owing: List<&2, Nat>, +tt: M.Table<T.Tm>, +refs: M.Table<Nat>, +labs: M.Table<Nat>, +types: List<&2, Slot>, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match owing:
    case Nil{}:
      acc
    case Con{+i, rest}:
      Input.go(
        rest,
        tt,
        refs,
        labs,
        types,
        Owed.put(M.Table.get(T.Tm, tt, i), Owed.type(M.Table.get(T.Tm, tt, i), refs, labs, types), refs, labs, acc)
      )

# each comparison of the defs owing has a comparer
def Input.all(owing: List<&2, Nat>, +tt: M.Table<T.Tm>, +refs: M.Table<Nat>, +labs: M.Table<Nat>, +types: List<&2, Slot>) -> Bool:
  match owing:
    case Nil{}:
      True{}
    case Con{i, rest}:
      Bool.and(Code.has(Owed.type(M.Table.get(T.Tm, tt, i), refs, labs, types)), Input.all(rest, tt, refs, labs, types))

# a comparison of the defs owing has a comparer
def Input.any(owing: List<&2, Nat>, +tt: M.Table<T.Tm>, +refs: M.Table<Nat>, +labs: M.Table<Nat>, +types: List<&2, Slot>) -> Bool:
  match owing:
    case Nil{}:
      False{}
    case Con{i, rest}:
      Bool.or(Code.has(Owed.type(M.Table.get(T.Tm, tt, i), refs, labs, types)), Input.any(rest, tt, refs, labs, types))

# The request
# -----------

# a number as four bytes, the highest first
def Request.number(+n: Nat, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Word.from_nat(8n, Nat.mod(Nat.div(n, 16777216n), 256n)), Code.index(n, rest)}

def Kept.new() -> Kept:
  Kept{False{}, 0n, False{}, M.Table.none{}, Nil{}, M.Table.none{}, M.Table.none{}, Nil{}}

# what is kept when the session keeps a new book: the host still has the last compute book,
# so the next one has a new number
def Kept.clear(k: Kept) -> Kept:
  match k:
    case Kept{off, key, _, _, _, _, _, _}:
      Kept{off, key, False{}, M.Table.none{}, Nil{}, M.Table.none{}, M.Table.none{}, Nil{}}

def Kept.live(live: Bool, k: Kept) -> Kept:
  match k:
    case Kept{off, key, _, held, order, refs, labs, types}:
      Kept{off, key, live, held, order, refs, labs, types}

def Kept.is_live(k: Kept) -> Bool:
  match k:
    case Kept{_, _, live, _, _, _, _, _}:
      live

def Kept.holds(k: Kept, i: Maybe<&2, Nat>) -> Bool:
  match k i:
    case Kept{_, _, _, held, _, _, _, _} Some{d}:
      Flag.on(M.Table.get(Bool, held, d))
    case _ None{}:
      False{}

# what is kept after an edit of the def at the index i: a compute book that was made from
# that def is not written for the book as it is now
def Kept.edit(+k: Kept, i: Maybe<&2, Nat>) -> Kept:
  Kept.live(Bool.and(Kept.is_live(k), Bool.not(Kept.holds(k, i))), k)

# the request with the input alone: the host has the book of the number key
def Request.run(key: Nat, input: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Request.number(key, Request.number(0n, input))

# the request with the bytes of a book in front of its input. all: the two, and size: how
# many bytes the input has
def Request.book(key: Nat, +all: List<&2, Word(8n)>, size: Nat) -> List<&2, Word(8n)>:
  Request.number(key, Request.number(Nat.sub(List.length(&2, Word(8n), all), size), all))

def Plan.send(ok: Bool, ask: Unit -> Plan, old: Kept) -> Plan:
  match ok:
    case True{}:
      ask(Unit{})
    case False{}:
      Plan.none{old}

def Defs.body(k: List<&2, Word(8n)>, v: Maybe<&2, T.Tm>, keys: M.Table<List<&2, Word(8n)>>, ln: M.Table<List<&2, Word(8n)>>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match v:
    case Some{t}:
      Put.def(k, Back.tm(keys, ln, t), rest)
    case None{}:
      rest

# the defs of the order, each one with its own name and its own body
def Defs.put(order: List<&2, Nat>, +keys: M.Table<List<&2, Word(8n)>>, +ln: M.Table<List<&2, Word(8n)>>, +tb: M.Table<T.Tm>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match order:
    case Nil{}:
      rest
    case Con{+d, more}:
      Defs.put(more, keys, ln, tb, Defs.body(Sh.Names.key(M.Table.get(List<&2, Word(8n)>, keys, d)), M.Table.get(T.Tm, tb, d), keys, ln, rest))

# the compute book of the defs owing, then its input; and what is kept of it. nodes: the
# comparers of the types of the comparisons; bad: the indexes with no comparer; refs and
# labs: the leaves
def Plan.book(
  +owing: List<&2, Nat>,
  +keys: M.Table<List<&2, Word(8n)>>,
  +tt: M.Table<T.Tm>,
  +tb: M.Table<T.Tm>,
  +ln: M.Table<List<&2, Word(8n)>>,
  +order: List<&2, Nat>,
  held: M.Table<Bool>,
  +nodes: Nodes,
  +bad: M.Table<Bool>,
  +refs: Leaves,
  +labs: Leaves,
  +old: Kept
) -> Plan:
  match nodes old:
    case Nodes{node_keys, table, +count, _, _} Kept{off, +key, _, _, _, _, _, _}:
      +types = Keys.good(node_keys, bad)
      +input = Input.go(owing, tt, Leaves.at(refs), Leaves.at(labs), types, Nil{})
      Plan.send(
        Bool.and(
          Input.any(owing, tt, Leaves.at(refs), Leaves.at(labs), types),
          Bool.and(Nat.is_lt(Leaves.count(refs), 16777216n), Bool.and(Nat.is_lt(Leaves.count(labs), 16777216n), Nat.is_lt(count, 16777216n)))
        ),
        u => Plan.ask{
          Request.book(
            1n+key,
            Put.tok(
              11,
              Defs.put(
                order,
                keys,
                ln,
                tb,
                Eq.defs(
                  count,
                  table,
                  bad,
                  ln,
                  Trie.put(
                    82,
                    114,
                    Leaves.count(refs),
                    Leaves.terms(refs),
                    Trie.put(
                      76,
                      108,
                      Leaves.count(labs),
                      Leaves.terms(labs),
                      Trie.put(81, 113, count, Eq.leaves(count, bad, M.Table.none{}), Machine.put(input))
                    )
                  )
                )
              )
            ),
            List.length(&2, Word(8n), input)
          ),
          Kept{off, 1n+key, True{}, held, order, Leaves.at(refs), Leaves.at(labs), types}
        },
        old
      )

def Types.add(A: Maybe<&2, T.Tm>, s: Nodes) -> Nodes:
  match A:
    case Some{T.Tm.Eql{_, _, D}}:
      Nodes.add(Some{D}, s)
    case _:
      s

# the index of the type of each comparison of the defs owing
def Types.of(owing: List<&2, Nat>, +tt: M.Table<T.Tm>, s: Nodes) -> Nodes:
  match owing:
    case Nil{}:
      s
    case Con{i, rest}:
      Types.of(rest, tt, Types.add(M.Table.get(T.Tm, tt, i), s))

# an entry to enter each def
def Seeds.of(ds: List<&2, Nat>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match ds:
    case Nil{}:
      acc
    case Con{d, rest}:
      Seeds.of(rest, Con{Nat.mul(2n, d), acc})

# an index for each type of the slots
def Types.old(types: List<&2, Slot>, s: Nodes) -> Nodes:
  match types:
    case Nil{}:
      s
    case Con{Slot{t, _}, rest}:
      Types.old(rest, Nodes.add(Some{t}, s))

def Kept.order(k: Kept) -> List<&2, Nat>:
  match k:
    case Kept{_, _, _, _, order, _, _, _}:
      order

def Kept.types(k: Kept) -> List<&2, Slot>:
  match k:
    case Kept{_, _, _, _, _, _, _, types}:
      types

# a new compute book for the defs owing, and for what the last compute book had: so the
# book of a session grows, and a comparison that had code keeps it while its defs run
def Plan.new(
  +owing: List<&2, Nat>,
  labels: T.Labels,
  +keys: M.Table<List<&2, Word(8n)>>,
  +tt: M.Table<T.Tm>,
  +tb: M.Table<T.Tm>,
  +old: Kept
) -> Plan:
  +ln = Ln.of(labels)
  +trek = Trek.go(4000000000n, keys, tb, Trek.next{Roots.of(owing, tt, Seeds.of(Kept.order(old), Nil{})), M.Table.none{}, M.Table.none{}, Nil{}})
  +order = Trek.order(trek)
  +nodes = Nodes.go(4096n, tb, Types.of(owing, tt, Types.old(Kept.types(old), Nodes{Nil{}, M.Table.none{}, 0n, Nil{}, 0n})))
  Plan.book(
    owing,
    keys,
    tt,
    tb,
    ln,
    order,
    Trek.held(trek),
    nodes,
    Bad.all(Nodes.count(nodes), Nodes.count(nodes), Nodes.table(nodes), M.Table.none{}),
    Refs.go(order, keys, tb, Leaves{M.Table.none{}, M.Table.none{}, 0n}),
    Labs.go(order, tt, tb, ln, Labs.go(owing, tt, tb, ln, Leaves{M.Table.none{}, M.Table.none{}, 0n})),
    old
  )

def Plan.kept(
  fits: Bool,
  +owing: List<&2, Nat>,
  labels: T.Labels,
  keys: M.Table<List<&2, Word(8n)>>,
  +tt: M.Table<T.Tm>,
  tb: M.Table<T.Tm>,
  +k: Kept
) -> Plan:
  match fits k:
    case True{} Kept{_, key, _, _, _, refs, labs, types}:
      Plan.ask{Request.run(key, Input.go(owing, tt, refs, labs, types, Nil{})), k}
    case False{} _:
      Plan.new(owing, labels, keys, tt, tb, k)

def Kept.fits(k: Kept, owing: List<&2, Nat>, tt: M.Table<T.Tm>) -> Bool:
  match k:
    case Kept{_, _, True{}, _, _, refs, labs, types}:
      Input.all(owing, tt, refs, labs, types)
    case _:
      False{}

# what the session does for the comparisons that the defs owing owe (the type of each one
# is its equation, in tt), with what it keeps of the last compute book. keys: the names of
# the defs; tb: the bodies that unfold. The request is a number of four bytes, the highest
# first: the number of a compute book; a number of four bytes: how many bytes of a book come
# next, or 0 when the host is to have the book of that number; the book; and the input of
# its main. A new book is written when the kept one is not live, or when a comparison has no
# code for it; then each def that the comparisons reach is in it, and each def of the last
# book. Nothing is asked when the host runs no compiled code, or when no comparison has code
def Compute.plan(
  +owing: List<&2, Nat>,
  labels: T.Labels,
  keys: M.Table<List<&2, Word(8n)>>,
  +tt: M.Table<T.Tm>,
  tb: M.Table<T.Tm>,
  +k: Kept
) -> Plan:
  match k:
    case Kept{True{}, _, _, _, _, _, _, _}:
      Plan.none{k}
    case _:
      Plan.kept(Kept.fits(k, owing, tt), owing, labels, keys, tt, tb, k)

# The response
# ------------

def Answers.if(ok: Bool, out: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ok:
    case True{}:
      out
    case False{}:
      Nil{}

# the answers of a response of the host for count comparisons: the output of the compute
# book's main after the byte 1, when it has a byte for each comparison. Else no answer
def Compute.answers(response: List<&2, Word(8n)>, count: Nat) -> List<&2, Word(8n)>:
  match response:
    case Nil{}:
      Nil{}
    case Con{b, +out}:
      Answers.if(Bool.and(U32.is_eq(Sd.Byte.to_u32(b), 49), Nat.is_eq(List.length(&2, Word(8n), out), count)), out)

def Kept.off(k: Kept) -> Kept:
  match k:
    case Kept{_, key, live, held, order, refs, labs, types}:
      Kept{True{}, key, live, held, order, refs, labs, types}

# what is kept after a response of the host: no byte says that the host runs no compiled
# code; the byte 1 that it has the compute book; any other byte that it gave no output, and
# then the next request has the book again
def Kept.heard(k: Kept, response: List<&2, Word(8n)>) -> Kept:
  match response:
    case Nil{}:
      Kept.off(k)
    case Con{b, _}:
      Kept.live(U32.is_eq(Sd.Byte.to_u32(b), 49), k)
