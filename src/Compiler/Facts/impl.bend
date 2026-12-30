import Base
import ../../Shared/shared.bend as Sd
import ../../Shared/leaf.bend as Lf
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Solver/Core/impl.bend as So
import ../../Solver/Core/laws.bend as La
import ../../Solver/Core/write.bend as Wr
import ../../Solver/Core/rest.bend as Y
import ../../Solver/Core/shelf.bend as Sh
import ../../Solver/Core/small.bend as Sb
import ../Flow/impl.bend as Fw
import ../Names/impl.bend as Nm
import ../../Eval/impl.bend as Ev
import ../../Theory/impl.bend as Th
import ../../Theory/form.bend as Fo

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

# Fast laws
# ---------
#
# The def fast of the source's main file names the laws that the compiler may use
# (src/Compiler/Fast): its body uses each, as in `-l = twice.fast`, and of the names in it, those
# of laws count. The walk goes into them too, so that the solver asks of them, and of the defs
# that they name, what it asks of main's.

# fast
def Name.fast() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(102), Sd.Byte.from_u32(97), Sd.Byte.from_u32(115), Sd.Byte.from_u32(116)]

def Laws.of(d: Maybe<&2, Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  match d:
    case Some{Bk.Def{_, _, v, _}}:
      Term.names(v, Part.all{}, Nil{})
    case None{}:
      Nil{}

# the laws that the defs t let the compiler use
def Trie.laws(t: Nm.Trie<Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  Laws.of(Nm.Trie.get(Bk.Def, Name.fast(), t))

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

def Walk.seen.at(w: Walk, k: List<&2, Word(8n)>, +h: U32) -> Bool:
  match w:
    case Walk{seen, _, _, _}:
      Maybe.is_some(&2, Unit, Nm.Trie.find(Unit, seen, h, h, k))

def Walk.seen(w: Walk, +k: List<&2, Word(8n)>) -> Bool:
  Walk.seen.at(w, k, Nm.Name.hash(k))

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

# The walk from the names ks; Used.walk, from main. n: its room. The compiler does it on links (Links.walk below), which
# have the names of each def. That gives the same (./proofs/links.bend), and these defs say what it is
def Used.walk.from(+n: Nat, t: Nm.Trie<Bk.Def>, ks: List<&2, List<&2, Word(8n)>>) -> Walk:
  Walk.rounds(n, n, t, Walk{Nm.Trie.empty{}, Nil{}, ks, True{}})

def Used.walk(+n: Nat, t: Nm.Trie<Bk.Def>) -> Walk:
  Used.walk.from(n, t, [Pg.Program.name.main()])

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
      Sd.Name.same(k, Name.list())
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

# Links
# -----
#
# What the walk and the small books need of a def, so that its terms are read once. An engine keeps the links of a def
# until the def changes.

def Type.is_last(T: Bk.Term) -> Bool:
  match T:
    case Bk.Term.All{_, _, B}:
      Type.is_last(B)
    case Bk.Term.Typ{_}:
      True{}
    case _:
      False{}

def Names.seen(ks: List<&2, List<&2, Word(8n)>>, x: Y.Seen) -> Y.Seen:
  match ks:
    case Nil{}:
      x
    case Con{k, rest}:
      Names.seen(rest, Y.Seen.put(x, k))

# x, and each label that the term has
def Term.labels(t: Bk.Term, x: Y.Seen) -> Y.Seen:
  match t:
    case Bk.Term.Lab{k}:
      Y.Seen.put(x, k)
    case Bk.Term.Mat{k, h, m}:
      Y.Seen.put(Term.labels(h, Term.labels(m, x)), k)
    case Bk.Term.Enu{ks}:
      Names.seen(ks, x)
    case Bk.Term.Ann{x0, T}:
      Term.labels(x0, Term.labels(T, x))
    case Bk.Term.Let{_, v, f}:
      Term.labels(v, Term.labels(f, x))
    case Bk.Term.Typ{q}:
      Term.labels(q, x)
    case Bk.Term.Min{a, b}:
      Term.labels(a, Term.labels(b, x))
    case Bk.Term.All{_, A, B}:
      Term.labels(A, Term.labels(B, x))
    case Bk.Term.Lam{_, f}:
      Term.labels(f, x)
    case Bk.Term.App{_, f, a}:
      Term.labels(f, Term.labels(a, x))
    case Bk.Term.Sig{_, A, B}:
      Term.labels(A, Term.labels(B, x))
    case Bk.Term.Tup{_, a, b}:
      Term.labels(a, Term.labels(b, x))
    case Bk.Term.Prj{h}:
      Term.labels(h, x)
    case Bk.Term.Eql{a, b, T}:
      Term.labels(a, Term.labels(b, Term.labels(T, x)))
    case Bk.Term.Rwt{e, P, f}:
      Term.labels(e, Term.labels(P, Term.labels(f, x)))
    case _:
      x

def Seen.none() -> Y.Seen:
  Y.Seen{Nil{}, Nm.Trie.empty{}}

def Names.join(js: List<&2, List<&2, Word(8n)>>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  List.append(&2, List<&2, Word(8n)>, js, ks)

# A link can survive many edits. Keep each reference's hash with its
# name so the walk hashes only its starting names.
type Runs is Data:
  Runs.end{}
  Runs.use{k: List<&2, Word(8n)>, h: U32, rest: Runs}

def Runs.of(ks: List<&2, List<&2, Word(8n)>>) -> Runs:
  match ks:
    case Nil{}:
      Runs.end{}
    case Con{+k, rest}:
      Runs.use{k, Nm.Name.hash(k), Runs.of(rest)}

# runs, rest: the names of Def.runs and Def.rest. refs: each name in the def, one time. T: those in its type. is_type:
# the def makes types, since its type ends in Type. told: the labels in its type. own: those in its body
type Link is Data:
  Link{d: Bk.Def, runs: Runs, rest: Runs, refs: List<&2, List<&2, Word(8n)>>,
    T: List<&2, List<&2, Word(8n)>>, is_type: Bool, told: List<&2, List<&2, Word(8n)>>, own: List<&2, List<&2, Word(8n)>>}

def Link.on(+d: Bk.Def, +T: Bk.Term, +v: Bk.Term) -> Link:
  Link{d, Runs.of(Def.runs(d)), Runs.of(Def.rest(d, Nil{})), Y.Seen.ks(Y.Term.seen(v, Y.Term.seen(T, Seen.none()))), Y.Term.refs(T), Type.is_last(T), Y.Seen.ks(Term.labels(T, Seen.none())), Y.Seen.ks(Term.labels(v, Seen.none()))}

def Link.of(d: Bk.Def) -> Link:
  match d:
    case Bk.Def{+k, +T, +v, +o}:
      Link.on(Bk.Def{k, T, v, o}, T, v)

def Link.may(d: Maybe<&2, Bk.Def>) -> Maybe<&2, Link>:
  match d:
    case Some{d}:
      Some{Link.of(d)}
    case None{}:
      None{}

# the link of each def of t
def Trie.links(t: Nm.Trie<Bk.Def>) -> Nm.Trie<Link>:
  match t:
    case Nm.Trie.empty{}:
      Nm.Trie.empty{}
    case Nm.Trie.node{h, k, d, lo, hi}:
      Nm.Trie.node{h, k, Link.may(d), Trie.links(lo), Trie.links(hi)}

# ls with the links of the defs ds
def Links.put(ds: List<&2, Bk.Def>, +ls: Nm.Trie<Link>) -> Nm.Trie<Link>:
  match ds:
    case Nil{}:
      ls
    case Con{+d, rest}:
      Nm.Trie.set(Link, Def.name(d), Some{Link.of(d)}, Links.put(rest, ls))

# what the walk finds at a name: Look, with the link
type Stop is Data:
  Stop.old{}
  Stop.none{}
  Stop.new{d: Bk.Def, runs: Runs, rest: Runs}

def Stop.of(l: Maybe<&2, Link>) -> Stop:
  match l:
    case Some{Link{d, runs, rest, _, _, _, _, _}}:
      Stop.new{d, runs, rest}
    case None{}:
      Stop.none{}

def Stop.look(+h: U32, seen: Bool, k: List<&2, Word(8n)>, ls: Nm.Trie<Link>) -> Stop:
  match seen:
    case True{}:
      Stop.old{}
    case False{}:
      Stop.of(Nm.Trie.find(Link, ls, h, h, k))

def Stop.if(seen: Bool, +k: List<&2, Word(8n)>, ls: Nm.Trie<Link>) -> Stop:
  Stop.look(Nm.Name.hash(k), seen, k, ls)

def Stop.runs(l: Stop) -> Runs:
  match l:
    case Stop.new{_, runs, _}:
      runs
    case _:
      Runs.end{}

def Runs.join(ks: Runs, tail: Runs) -> Runs:
  match ks:
    case Runs.end{}:
      tail
    case Runs.use{k, h, rest}:
      Runs.use{k, h, Runs.join(rest, tail)}

def Runs.names(ks: Runs) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Runs.end{}:
      Nil{}
    case Runs.use{k, _, rest}:
      Con{k, Runs.names(rest)}

# A Walk with the hashes for the next round still in place.
type Visit is Data:
  Visit{seen: Nm.Trie<Unit>, out: List<&2, Bk.Def>, more: Runs, ok: Bool}

def Visit.has(w: Visit, k: List<&2, Word(8n)>, +h: U32) -> Bool:
  match w:
    case Visit{seen, _, _, _}:
      Maybe.is_some(&2, Unit, Nm.Trie.find(Unit, seen, h, h, k))

def Visit.fail(w: Visit) -> Visit:
  match w:
    case Visit{seen, out, more, _}:
      Visit{seen, out, more, False{}}

def Stop.mark(+h: U32, l: Stop, k: List<&2, Word(8n)>, w: Visit) -> Visit:
  match l w:
    case Stop.new{_, _, rest} Visit{seen, out, more, ok}:
      Visit{Nm.Trie.put(Unit, seen, h, h, k, Some{Unit{}}), out, Runs.join(rest, more), ok}
    case Stop.old{} w0:
      w0
    case Stop.none{} w0:
      Visit.fail(w0)

def Stop.enter(l: Stop, +k: List<&2, Word(8n)>, w: Visit) -> Visit:
  Stop.mark(Nm.Name.hash(k), l, k, w)

def Stop.leave(l: Stop, w: Visit) -> Visit:
  match l w:
    case Stop.new{d, _, _} Visit{seen, out, more, ok}:
      Visit{seen, Con{d, out}, more, ok}
    case _ w0:
      w0

def Links.go(n: Nat, ks: Runs, +ls: Nm.Trie<Link>, +w: Visit) -> Visit:
  match n ks:
    case _ Runs.end{}:
      w
    case 0n Runs.use{_, _, _}:
      Visit.fail(w)
    case 1n++p Runs.use{+k, +h, rest}:
      +l = Stop.look(h, Visit.has(w, k, h), k, ls)
      Links.go(1n+p, rest, ls, Stop.leave(l, Links.go(p, Stop.runs(l), ls, Stop.mark(h, l, k, w))))

def Links.rounds(m: Nat, +n: Nat, +ls: Nm.Trie<Link>, w: Visit) -> Walk:
  match m w:
    case _ Visit{seen, out, Runs.end{}, ok}:
      Walk{seen, out, Nil{}, ok}
    case 0n Visit{seen, out, Runs.use{k, _, ks}, _}:
      Walk{seen, out, Con{k, Runs.names(ks)}, False{}}
    case 1n+l Visit{seen, out, Runs.use{k, h, ks}, ok}:
      Links.rounds(l, n, ls, Links.go(n, Runs.use{k, h, ks}, ls, Visit{seen, out, Runs.end{}, ok}))

def Links.walk.from(+n: Nat, ls: Nm.Trie<Link>, ks: List<&2, List<&2, Word(8n)>>) -> Walk:
  Links.rounds(n, n, ls, Visit{Nm.Trie.empty{}, Nil{}, Runs.of(ks), True{}})

def Links.walk(+n: Nat, ls: Nm.Trie<Link>) -> Walk:
  Links.walk.from(n, ls, [Pg.Program.name.main()])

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
    # a name has as many bytes as a few parts
    case Bk.Term.Ref{_}:
      U32.add(n, 4)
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

# what the solver says of count defs of that book, from the place at on, a byte for each: in the words of its laws
def Book.marks(rows: U32, e: U32, ds: List<&2, Bk.Def>, at: U32, count: U32) -> List<&2, Word(8n)>:
  List.drop(&2, Word(8n), La.Reply.bytes(So.Core.run(La.Command.ask(at, count), Book.core(rows, e, ds, So.Core.first()))), 12n)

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

# whether the solver finds the n defs of the book ds from the place at on. When it had too few steps, it may try again
# with 4 times the store and 4 times the tables for names, m times
def Book.try(m: Nat, +rows: U32, +e: U32, +ds: List<&2, Bk.Def>, +at: Nat, +n: Nat) -> Bool:
  match m:
    case 0n:
      Marks.are_found(n, Book.marks(rows, e, ds, U32.from_nat(at), U32.from_nat(n)))
    case 1n+p:
      +r = Book.marks(rows, e, ds, U32.from_nat(at), U32.from_nat(n))
      Try.if(Marks.are_found(n, r), Marks.are_short(r), u => Book.try(p, U32.add(rows, 2), U32.add(e, 2), ds, at, n))

# the first store has room for the terms of each book that we measured. The parameter k says how
# large the last one may be
def Defs.try(k: U32, +e: U32, ds: List<&2, Bk.Def>, at: Nat, n: Nat) -> Bool:
  +rows = U32.sub(U32.max(e, 14), 4)
  Book.try(U32.to_nat(U32.shr(U32.sub(U32.max(k, rows), rows))), rows, e, ds, at, n)

# Small books
# -----------
#
# The solver gets the book in groups of defs, and a new small book for each group: the defs of the group, and what
# their check may need. The rest has no part in the answer. So after an edit only the groups are asked again
# that have the def in their small book. Which defs a group has, and what its small book has, rests on the book alone,
# and never on what was asked before: an answer that was kept is the one that a new compile gets.

# What a small book needs is a guess: a bad one can cost the answer, and never gives a wrong one. The defs that the
# types name are there, and so are those that the bodies in it name. A body of another def is there when the def makes
# types, and either has no labels or shares one with the group: a check opens a type to build or to match a value of it.

# ls: the links of the defs. room: how many looks a small book may have. Past it, defs are left out, and the solver may
# not find the group
type Links is Data:
  Links{ls: Nm.Trie<Link>, room: U32}

def Links.room(ls: Links) -> Nat:
  match ls:
    case Links{_, room}:
      U32.to_nat(room)

def Links.get(+k: List<&2, Word(8n)>, ls: Links) -> Maybe<&2, Link>:
  match ls:
    case Links{ls, _}:
      Nm.Trie.get(Link, k, ls)

# how many bodies a small book has. few, wide: what a check may need, by two guesses. all: each one that the group reaches,
# so that a group which the solver finds in the whole book is never lost to a guess
type Width is Data:
  Width.few{}
  Width.wide{}
  Width.all{}

# What opens a body: open, the names of defs that keep theirs; labels, those of the group
type Rule is Data:
  Rule{open: Nm.Trie<Bool>, labels: Nm.Trie<Bool>, w: Width}

def Names.are_open(ks: List<&2, List<&2, Word(8n)>>, labels: Nm.Trie<Bool>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Y.Names.meet(Con{k, rest}, labels)

def Or.else(a: Bool, b: Unit -> Bool) -> Bool:
  match a:
    case True{}:
      True{}
    case False{}:
      b(Unit{})

def Width.is_open(w: Width, is_type: Bool, open: Nm.Trie<Bool>, labels: Nm.Trie<Bool>, own: List<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>) -> Bool:
  match w is_type:
    case Width.all{} _:
      True{}
    case Width.wide{} True{}:
      True{}
    case Width.few{} True{}:
      Or.else(Names.are_open(own, labels), u => Y.Marks.has(k, open))
    case _ False{}:
      Y.Marks.has(k, open)

def Rule.is_open(r: Rule, is_type: Bool, own: List<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>) -> Bool:
  match r:
    case Rule{open, labels, w}:
      Width.is_open(w, is_type, open, labels, own, k)

# ks: the names of a small book. real: those that keep their bodies. seen: all names that were looked at
type Need is Data:
  Need{ks: List<&2, List<&2, Word(8n)>>, real: Nm.Trie<Bool>, seen: Nm.Trie<Bool>}

# a need, and the names to look at after it
type Next is Data:
  Next{x: Need, ks: List<&2, List<&2, Word(8n)>>}

def Need.put(is_open: Bool, T: List<&2, List<&2, Word(8n)>>, refs: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>, x: Need) -> Next:
  match is_open x:
    case True{} Need{js, real, seen}:
      Next{Need{Con{k, js}, Y.Marks.put(k, real), seen}, Names.join(refs, ks)}
    case False{} Need{js, real, seen}:
      Next{Need{Con{k, js}, real, seen}, Names.join(T, ks)}

def Need.look(old: Bool, l: Maybe<&2, Link>, +k: List<&2, Word(8n)>, r: Rule, ks: List<&2, List<&2, Word(8n)>>, x: Need) -> Next:
  match old l x:
    case False{} Some{Link{_, _, _, refs, T, is_type, _, own}} Need{js, real, seen}:
      Need.put(Rule.is_open(r, is_type, own, k), T, refs, k, ks, Need{js, real, Y.Marks.put(k, seen)})
    case _ _ x:
      Next{x, ks}

def Need.has(x: Need, k: List<&2, Word(8n)>) -> Bool:
  match x:
    case Need{_, _, seen}:
      Y.Marks.has(k, seen)

# all that the names of l need. n: at most so many looks
def Need.go(n: Nat, l: Next, +r: Rule, +ls: Links) -> Need:
  match n l:
    case _ Next{x, Nil{}}:
      x
    case 0n Next{x, Con{_, _}}:
      x
    case 1n+m Next{+x, Con{+k, ks}}:
      Need.go(m, Need.look(Need.has(x, k), Links.get(k, ls), k, r, ks, x), r, ls)

def Link.types(l: Maybe<&2, Link>) -> List<&2, List<&2, Word(8n)>>:
  match l:
    case Some{Link{_, _, _, _, T, _, _, _}}:
      T
    case None{}:
      Nil{}

def Link.told(l: Maybe<&2, Link>) -> List<&2, List<&2, Word(8n)>>:
  match l:
    case Some{Link{_, _, _, _, _, _, told, _}}:
      told
    case None{}:
      Nil{}

def Link.own(l: Maybe<&2, Link>) -> List<&2, List<&2, Word(8n)>>:
  match l:
    case Some{Link{_, _, _, _, _, _, _, own}}:
      own
    case None{}:
      Nil{}

def Link.refs(l: Maybe<&2, Link>) -> List<&2, List<&2, Word(8n)>>:
  match l:
    case Some{Link{_, _, _, refs, _, _, _, _}}:
      refs
    case None{}:
      Nil{}

# s, and the names in the types of the defs js
def Links.types(js: List<&2, List<&2, Word(8n)>>, +ls: Links, s: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match js:
    case Nil{}:
      s
    case Con{k, rest}:
      Sb.Names.all(Link.types(Links.get(k, ls)), Links.types(rest, ls, s))

# s, and the labels in the types of the defs js
def Links.told(js: List<&2, List<&2, Word(8n)>>, +ls: Links, s: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match js:
    case Nil{}:
      s
    case Con{k, rest}:
      Sb.Names.all(Link.told(Links.get(k, ls)), Links.told(rest, ls, s))

# s, and the names in the types of all that the defs js name
def Links.near(js: List<&2, List<&2, Word(8n)>>, +ls: Links, s: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match js:
    case Nil{}:
      s
    case Con{k, rest}:
      Links.types(Link.refs(Links.get(k, ls)), ls, Links.near(rest, ls, s))

def Width.near(w: Width, js: List<&2, List<&2, Word(8n)>>, ls: Links) -> Nm.Trie<Bool>:
  match w:
    case Width.wide{}:
      Links.near(js, ls, Nm.Trie.empty{})
    case _:
      Nm.Trie.empty{}

# the labels in the defs js, and in the types of all that these name
def Links.labels(js: List<&2, List<&2, Word(8n)>>, +ls: Links) -> Nm.Trie<Bool>:
  match js:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{+k, rest}:
      Sb.Names.all(Link.own(Links.get(k, ls)), Links.told(Con{k, Link.refs(Links.get(k, ls))}, ls, Links.labels(rest, ls)))

# what the group js needs. The defs that its types name keep their bodies. When it is wide, so do those that the types of
# all that it names name: a Nat.add in the type of a function that a body calls
def Need.of(+js: List<&2, List<&2, Word(8n)>>, +ls: Links, +w: Width) -> Need:
  Need.go(Links.room(ls), Next{Need{Nil{}, Nm.Trie.empty{}, Nm.Trie.empty{}}, js},
    Rule{Sb.Names.all(js, Links.types(js, ls, Width.near(w, js, ls))), Links.labels(js, ls), w}, ls)

# The solver opens an opaque def only when it checks another opaque one. A small book where an opaque def has its body has
# no such flags at all (Small.book). So opaque defs and the others are never in one group, and in the small books of the
# others no opaque def has its body.

def Link.is_sealed(l: Maybe<&2, Link>) -> Bool:
  match l:
    case Some{Link{Bk.Def{_, _, _, o}, _, _, _, _, _, _, _}}:
      o
    case None{}:
      False{}

# whether the defs of the group js are opaque: all are when the first one is
def Names.are_sealed(js: List<&2, List<&2, Word(8n)>>, ls: Links) -> Bool:
  match js:
    case Nil{}:
      False{}
    case Con{k, _}:
      Link.is_sealed(Links.get(k, ls))

def Marks.sealed(ks: List<&2, List<&2, Word(8n)>>, +ls: Links, +real: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match ks:
    case Nil{}:
      real
    case Con{+k, rest}:
      Marks.sealed(rest, ls, Bool.pick(Unit -> Nm.Trie<Bool>, Link.is_sealed(Links.get(k, ls)), u => Nm.Trie.set(Bool, k, None{}, real), u => real)(Unit{}))

def Need.sealed(sealed: Bool, need: Need, ls: Links) -> Need:
  match sealed need:
    case True{} need:
      need
    case False{} Need{+ks, real, seen}:
      Need{ks, Marks.sealed(ks, ls, real), seen}

# what the small book of the group js has
def Need.group(+js: List<&2, List<&2, Word(8n)>>, +ls: Links, w: Width) -> Need:
  Need.sealed(Names.are_sealed(js, ls), Need.of(js, ls, w), ls)

def And.then(a: Bool, b: Unit -> Bool) -> Bool:
  match a:
    case True{}:
      b(Unit{})
    case False{}:
      False{}

# whether the defs ds begin with those of the names js
def Defs.begin(js: List<&2, List<&2, Word(8n)>>, ds: List<&2, Bk.Def>) -> Bool:
  match js ds:
    case Nil{} _:
      True{}
    case Con{k, rest} Con{Bk.Def{j, _, _, _}, more}:
      And.then(Sd.Name.same(j, k), u => Defs.begin(rest, more))
    case Con{_, _} Nil{}:
      False{}

def At.if(is_here: Bool, at: Nat, rest: Unit -> Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match is_here:
    case True{}:
      Some{at}
    case False{}:
      rest(Unit{})

# where the defs js are in ds, one after the other. at: the place of the first one of ds
def Defs.at(+ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +at: Nat) -> Maybe<&2, Nat>:
  match ds:
    case Nil{}:
      None{}
    case Con{d, +rest}:
      At.if(Defs.begin(js, Con{d, rest}), at, u => Defs.at(rest, js, 1n+at))

# whether the solver finds the n defs of the small book ds that are at the place at
def Asked.is_found(k: U32, at: Maybe<&2, Nat>, +ds: List<&2, Bk.Def>, n: Nat) -> Bool:
  match at:
    case Some{at}:
      +c = List.length(&2, Bk.Def, ds)
      # the question has its numbers as U32
      And.then(Nat.is_eq(U32.to_nat(U32.from_nat(c)), c), u => Defs.try(k, Defs.log(ds), ds, at, n))
    case None{}:
      False{}

def Small.is_found(k: U32, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>) -> Bool:
  Asked.is_found(k, Defs.at(ds, js, 0n), ds, List.length(&2, List<&2, Word(8n)>, js))

def Need.is_found(k: U32, x: Sh.Shelf, js: List<&2, List<&2, Word(8n)>>, need: Need) -> Bool:
  match need:
    case Need{ks, real, _}:
      Small.is_found(k, js, Sb.Small.book(ks, real, x))

def Name.is_own(k: List<&2, Word(8n)>) -> Bool:
  match k:
    case Con{b, _}:
      U32.is_eq(Sd.Byte.to_u32(b), 37)
    case Nil{}:
      False{}

def Names.are_own(js: List<&2, List<&2, Word(8n)>>) -> Bool:
  match js:
    case Nil{}:
      False{}
    case Con{k, _}:
      Name.is_own(k)

# the small books of a group, in the order in which the solver is asked
def Widths() -> List<&2, Width>:
  [Width.all{}]

def Widths.pick(own: Bool) -> List<&2, Width>:
  match own:
    case True{}:
      [Width.few{}, Width.wide{}, Width.all{}]
    case False{}:
      Widths()

def Widths.for(js: List<&2, List<&2, Word(8n)>>) -> List<&2, Width>:
  Widths.pick(Names.are_own(js))

# whether the solver finds the defs js of the book on the shelf x in one of their small books ws
def Widths.are_found(ws: List<&2, Width>, +k: U32, +x: Sh.Shelf, +js: List<&2, List<&2, Word(8n)>>, +ls: Links) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{w, rest}:
      Or.else(Need.is_found(k, x, js, Need.group(js, ls, w)), u => Widths.are_found(rest, k, x, js, ls))

def Group.is_found(+k: U32, +x: Sh.Shelf, +js: List<&2, List<&2, Word(8n)>>, +ls: Links) -> Bool:
  Widths.are_found(Widths.for(js), k, x, js, ls)

# Groups
# ------
#
# A group ends at a def when the hash of its name says so, or when one of the def and the next one is opaque. So a new
# def, or one that goes away, changes the groups beside it, and no others.

# about how many defs a group has: a power of 2 (large enough to amortize Core.new's fixed Weak/Same tables)
def Group.size() -> U32:
  16384

# at most so many
def Group.most() -> U32:
  32768

# n: how many names the group has
type Group is Data:
  Group{n: U32, js: List<&2, List<&2, Word(8n)>>}

def Name.ends(k: List<&2, Word(8n)>) -> Bool:
  U32.is_zero(U32.and(Nm.Name.hash(k), U32.sub(Group.size(), 1)))

def Groups.new(ends: Bool, k: List<&2, Word(8n)>, +n: U32, js: List<&2, List<&2, Word(8n)>>, rest: List<&2, Group>) -> List<&2, Group>:
  match ends:
    case True{}:
      Con{Group{1, [k]}, Con{Group{n, js}, rest}}
    case False{}:
      Con{Group{U32.inc(n), Con{k, js}}, rest}

# gs with the name before it, alone when it ends a group
def Groups.put(ends: Bool, k: List<&2, Word(8n)>, gs: List<&2, Group>) -> List<&2, Group>:
  match gs:
    case Nil{}:
      [Group{1, [k]}]
    case Con{Group{+n, js}, rest}:
      Groups.new(Bool.or(ends, U32.is_ge(n, Group.most())), k, n, js, rest)

# whether the first one of ds is opaque and a def before it, with the flag o, is not, or the other way
def Defs.turn(ds: List<&2, Bk.Def>, o: Bool) -> Bool:
  match ds o:
    case Nil{} _:
      False{}
    case Con{Bk.Def{_, _, _, p}, _} True{}:
      Bool.not(p)
    case Con{Bk.Def{_, _, _, p}, _} False{}:
      p

# whether the first one of ds is an own (%-prefixed) def and the def before it is not, or the other way
def Defs.own_turn(ds: List<&2, Bk.Def>, own: Bool) -> Bool:
  match ds own:
    case Nil{} _:
      False{}
    case Con{Bk.Def{j, _, _, _}, _} True{}:
      Bool.not(Name.is_own(j))
    case Con{Bk.Def{j, _, _, _}, _} False{}:
      Name.is_own(j)

def Groups.of.turn(turn: Bool, rest: List<&2, Bk.Def>, k: List<&2, Word(8n)>) -> Bool:
  match turn:
    case True{}:
      True{}
    case False{}:
      Defs.own_turn(rest, Name.is_own(k))

def Groups.of.ends(ends: Bool, +rest: List<&2, Bk.Def>, o: Bool, k: List<&2, Word(8n)>) -> Bool:
  match ends:
    case True{}:
      True{}
    case False{}:
      Groups.of.turn(Defs.turn(rest, o), rest, k)

def Groups.of(ds: List<&2, Bk.Def>) -> List<&2, Group>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, _, _, o}, +rest}:
      Groups.put(Groups.of.ends(Name.ends(k), rest, o, k), k, Groups.of(rest))

def Groups.are_found(+k: U32, gs: List<&2, Group>, +x: Sh.Shelf, +ls: Links) -> Bool:
  match gs:
    case Nil{}:
      True{}
    case Con{Group{_, js}, rest}:
      And.then(Group.is_found(k, x, js, ls), u => Groups.are_found(k, rest, x, ls))

# whether no name is there twice, and none is in s
def Defs.are_new(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{+k, _, _, _}, rest}:
      And.then(Bool.not(Y.Marks.has(k, s)), u => Defs.are_new(rest, Y.Marks.put(k, s)))

# the shelf of ds without its index, which only the solver reads
def Defs.shelf(+ds: List<&2, Bk.Def>) -> Sh.Shelf:
  +t = Sh.Tree.of(ds)
  Sh.Shelf{t, Sh.At.of(t, Nil{}, Nm.Trie.empty{}), Y.Index{Nm.Trie.empty{}, 0n}, None{}}

# whether the solver finds each def of the book ds. ls: the links of its defs
def Defs.are_found(k: U32, +ds: List<&2, Bk.Def>, ls: Links) -> Bool:
  And.then(Defs.are_new(ds, Nm.Trie.empty{}), u => Groups.are_found(k, Groups.of(ds), Defs.shelf(ds), ls))

# Facts
# -----

# what the solver is asked: the book ds, and the links of its defs
type Question is Data:
  Question{ds: List<&2, Bk.Def>, ls: Links}

# ls, with the links of the defs ds
def Links.on(ds: List<&2, Bk.Def>, ls: Nm.Trie<Link>) -> Links:
  Links{Links.put(ds, ls), 1048576}

def Walk.question(T: Bk.Term, w: Walk, ls: Links) -> Maybe<&2, Question>:
  match w:
    case Walk{_, out, _, True{}}:
      Some{Question{Used.book(T, out), ls}}
    case Walk{_, _, _, False{}}:
      None{}

# the defs that stand before the program of main
def Link.starts(m: Maybe<&2, Link>) -> List<&2, Bk.Def>:
  match m:
    case Some{Link{Bk.Def{_, T, _, _}, _, _, _, _, _, _, _}}:
      Start.defs(T)
    case None{}:
      Nil{}

def Main.question(m: Maybe<&2, Link>, ls: Nm.Trie<Link>, x: Links) -> Maybe<&2, Question>:
  match m:
    case Some{Link{Bk.Def{_, T, _, _}, _, _, _, _, _, _, _}}:
      Walk.question(T, Links.walk(Walk.room(), ls), x)
    case None{}:
      None{}

# the book of the defs with these links, with their types
def Links.question(+ls: Nm.Trie<Link>) -> Maybe<&2, Question>:
  +m = Nm.Trie.get(Link, Pg.Program.name.main(), ls)
  Main.question(m, ls, Links.on(Link.starts(m), ls))

def Question.is_found(k: U32, q: Maybe<&2, Question>) -> Bool:
  match q:
    case Some{Question{ds, ls}}:
      Defs.are_found(k, ds, ls)
    case None{}:
      False{}

# whether the solver finds the book of the defs t
def Trie.is_found(k: Nat, t: Nm.Trie<Bk.Def>) -> Bool:
  Question.is_found(U32.from_nat(k), Links.question(Trie.links(t)))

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

# The laws
# --------
#
# The same question for the walk from main and the laws js: whether each def that these use is
# typed and live, and main takes the bytes of an input.

def Laws.question.of(m: Maybe<&2, Link>, ls: Nm.Trie<Link>, js: List<&2, List<&2, Word(8n)>>, x: Links) -> Maybe<&2, Question>:
  match m:
    case Some{Link{Bk.Def{_, T, _, _}, _, _, _, _, _, _, _}}:
      Walk.question(T, Links.walk.from(Walk.room(), ls, Con{Pg.Program.name.main(), js}), x)
    case None{}:
      None{}

def Laws.question(+ls: Nm.Trie<Link>, js: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, Question>:
  +m = Nm.Trie.get(Link, Pg.Program.name.main(), ls)
  Laws.question.of(m, ls, js, Links.on(Link.starts(m), ls))

# the book that the solver gets for the defs t and the laws js; None{} when the walk fails
def Laws.book(+t: Nm.Trie<Bk.Def>, js: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, Question>:
  Laws.question(Trie.links(t), js)

# whether the solver finds the book of the defs ds with the laws js, with the work k
def Laws.are_found(k: Nat, +ds: List<&2, Bk.Def>, js: List<&2, List<&2, Word(8n)>>) -> Bool:
  match k:
    case 0n:
      False{}
    case 1n+p:
      Question.is_found(U32.from_nat(1n+p), Laws.book(Defs.of(ds), js))

# Arrays in types
# ---------------
#
# Whether a value of a type may hold an array: a constructor ALeaf or ANode (as Flow knows an array), or a part whose type
# is not known here (a function, a type, a variable). A def that gives a type has a tree of what it gives at each answer
# for its type arguments, from a fixpoint over the bodies of the defs. The compiled code may use the answer False only for
# a book that the solver found.

# what is known of a term: a label, a pair, or else whether it may hold an array
type Arg is Data:
  Arg.any{h: Bool}
  Arg.lab{k: List<&2, Word(8n)>}
  Arg.tup{a: Arg, b: Arg}

# ts: for each argument of the def, whether the tree answers for it
type Fam is Data:
  Fam{ts: List<&2, Bool>, tree: Lf.Leaf<Bool>}

# the next table, and whether the fam of each def is within the table that the round read
type Round is Data:
  Round{tab: Nm.Trie<Fam>, ok: Bool}

def Arg.hold(a: Arg) -> Bool:
  match a:
    case Arg.any{h}:
      h
    case _:
      True{}

def Arg.top() -> Arg:
  Arg.any{True{}}

def Env.get(e: List<&2, Arg>, i: Nat) -> Arg:
  match e i:
    case Nil{} _:
      Arg.top()
    case Con{a, _} 0n:
      a
    case Con{_, rest} 1n+j:
      Env.get(rest, j)

def Label.holds.if(hit: Bool, k: List<&2, Word(8n)>) -> Bool:
  match hit:
    case True{}:
      True{}
    case False{}:
      Sd.Name.is_eq(k, Fw.Name.node())

def Label.holds(+k: List<&2, Word(8n)>) -> Bool:
  Label.holds.if(Sd.Name.is_eq(k, Fw.Name.leaf()), k)

def Labels.hold.go(ks: List<&2, List<&2, Word(8n)>>, hit: Bool) -> Bool:
  match ks hit:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{k, rest} False{}:
      Labels.hold.go(rest, Label.holds(k))

def Labels.hold(ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  Labels.hold.go(ks, False{})

# what the tree t gives on the arguments args. An argument that may hold an array takes both answers, so that more known
# of the arguments never gives more
def Tree.look(ts: List<&2, Bool>, t: Lf.Leaf<Bool>, args: List<&2, Arg>) -> Bool:
  match ts t args:
    case Nil{} Lf.Leaf.one{h} Nil{}:
      h
    case Con{True{}, +rest} Lf.Leaf.two{no, yes} Con{a, +more}:
      Bool.or(Tree.look(rest, no, more), Bool.and(Arg.hold(a), Tree.look(rest, yes, more)))
    case Con{False{}, rest} t0 Con{_, more}:
      Tree.look(rest, t0, more)
    case _ _ _:
      True{}

def Fam.look(m: Maybe<&2, Fam>, args: List<&2, Arg>) -> Bool:
  match m:
    case Some{Fam{ts, t}}:
      Tree.look(ts, t, args)
    case None{}:
      True{}

# what is known of the term t on the arguments args, the next one first, where e is known of its variables
def Arg.of(t: Bk.Term, args: List<&2, Arg>, +e: List<&2, Arg>, +tab: Nm.Trie<Fam>) -> Arg:
  match t args:
    case Bk.Term.Var{i} Nil{}:
      Env.get(e, i)
    case Bk.Term.Lab{k} Nil{}:
      Arg.lab{k}
    case Bk.Term.Tup{_, a, b} Nil{}:
      Arg.tup{Arg.of(a, Nil{}, e, tab), Arg.of(b, Nil{}, e, tab)}
    case Bk.Term.App{_, f, x} xs:
      Arg.of(f, Con{Arg.of(x, Nil{}, e, tab), xs}, e, tab)
    case Bk.Term.Lam{_, f} Con{a, xs}:
      Arg.of(f, xs, Con{a, e}, tab)
    case Bk.Term.Mat{k, h, m} Con{Arg.lab{+j}, +xs}:
      Bool.pick(Arg, Sd.Name.is_eq(j, k), Arg.of(h, xs, e, tab), Arg.of(m, Con{Arg.lab{j}, xs}, e, tab))
    case Bk.Term.Mat{_, h, m} Con{a, +xs}:
      Arg.any{Bool.or(Arg.hold(Arg.of(h, xs, e, tab)), Arg.hold(Arg.of(m, Con{a, xs}, e, tab)))}
    case Bk.Term.Prj{h} Con{Arg.tup{a, b}, xs}:
      Arg.of(h, Con{a, Con{b, xs}}, e, tab)
    case Bk.Term.Prj{h} Con{_, xs}:
      Arg.of(h, Con{Arg.top(), Con{Arg.top(), xs}}, e, tab)
    case Bk.Term.Efq{} Con{_, _}:
      Arg.any{False{}}
    case Bk.Term.Ref{k} xs:
      Arg.any{Fam.look(Nm.Trie.get(Fam, k, tab), xs)}
    case Bk.Term.Sig{_, A, B} Nil{}:
      Arg.any{Bool.or(Arg.hold(Arg.of(A, Nil{}, e, tab)), Arg.hold(Arg.of(B, Nil{}, Con{Arg.top(), e}, tab)))}
    case Bk.Term.Enu{ks} Nil{}:
      Arg.any{Labels.hold(ks)}
    case Bk.Term.Eql{_, _, _} Nil{}:
      Arg.any{False{}}
    case _ _:
      Arg.top()

def Type.gives(T: Bk.Term) -> Bool:
  match T:
    case Bk.Term.All{_, _, B}:
      Type.gives(B)
    case Bk.Term.Typ{_}:
      True{}
    case _:
      False{}

def Fam.most() -> Nat:
  4n

# for each argument of the type T, whether it is a type, among the first Fam.most ones; n: the ones before
def Type.ts(T: Bk.Term, +n: Nat) -> List<&2, Bool>:
  match T:
    case Bk.Term.All{_, Bk.Term.Typ{_}, B}:
      Con{Nat.is_lt(n, Fam.most()), Type.ts(B, 1n+n)}
    case Bk.Term.All{_, _, B}:
      Con{False{}, Type.ts(B, n)}
    case _:
      Nil{}

# pre, the last one first, then xs
def Args.back(pre: List<&2, Arg>, xs: List<&2, Arg>) -> List<&2, Arg>:
  match pre:
    case Nil{}:
      xs
    case Con{a, rest}:
      Args.back(rest, Con{a, xs})

# the tree of the body v, where pre is known of the arguments before, the last one first
def Tree.of(ts: List<&2, Bool>, +v: Bk.Term, +pre: List<&2, Arg>, +tab: Nm.Trie<Fam>) -> Lf.Leaf<Bool>:
  match ts:
    case Nil{}:
      Lf.Leaf.one{Arg.hold(Arg.of(v, Args.back(pre, Nil{}), Nil{}, tab))}
    case Con{True{}, +rest}:
      Lf.Leaf.two{Tree.of(rest, v, Con{Arg.any{False{}}, pre}, tab), Tree.of(rest, v, Con{Arg.any{True{}}, pre}, tab)}
    case Con{False{}, rest}:
      Tree.of(rest, v, Con{Arg.top(), pre}, tab)

def Tree.zero(ts: List<&2, Bool>) -> Lf.Leaf<Bool>:
  match ts:
    case Nil{}:
      Lf.Leaf.one{False{}}
    case Con{True{}, +rest}:
      Lf.Leaf.two{Tree.zero(rest), Tree.zero(rest)}
    case Con{False{}, rest}:
      Tree.zero(rest)

def Fam.if(gives: Bool, +ts: List<&2, Bool>, v: Bk.Term, +tab: Nm.Trie<Fam>) -> Maybe<&2, Fam>:
  match gives:
    case True{}:
      Some{Fam{ts, Tree.of(ts, v, Nil{}, tab)}}
    case False{}:
      None{}

# the fam of the def d from the table tab, when d gives a type that its body says
def Def.fam(d: Bk.Def, +tab: Nm.Trie<Fam>) -> Maybe<&2, Fam>:
  match d:
    case Bk.Def{_, +T, v, False{}}:
      Fam.if(Type.gives(T), Type.ts(T, 0n), v, tab)
    case Bk.Def{_, _, _, True{}}:
      None{}

def Bools.is_eq(a: List<&2, Bool>, b: List<&2, Bool>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{True{}, x} Con{True{}, y}:
      Bools.is_eq(x, y)
    case Con{False{}, x} Con{False{}, y}:
      Bools.is_eq(x, y)
    case _ _:
      False{}

def Tree.le(a: Lf.Leaf<Bool>, b: Lf.Leaf<Bool>) -> Bool:
  match a b:
    case Lf.Leaf.one{x} Lf.Leaf.one{y}:
      Bool.or(Bool.not(x), y)
    case Lf.Leaf.two{p, q} Lf.Leaf.two{r, s}:
      Bool.and(Tree.le(p, r), Tree.le(q, s))
    case _ _:
      False{}

# whether the fam a is within b
def Fam.le(a: Maybe<&2, Fam>, b: Maybe<&2, Fam>) -> Bool:
  match a b:
    case None{} None{}:
      True{}
    case Some{Fam{ts, t}} Some{Fam{us, u}}:
      Bool.and(Bools.is_eq(ts, us), Tree.le(t, u))
    case _ _:
      False{}

def Start.put(gives: Bool, +ts: List<&2, Bool>, +k: List<&2, Word(8n)>, tab: Nm.Trie<Fam>) -> Nm.Trie<Fam>:
  match gives:
    case True{}:
      Nm.Trie.set(Fam, k, Some{Fam{ts, Tree.zero(ts)}}, tab)
    case False{}:
      tab

# the fams of ds that hold nothing, where the rounds begin
def Defs.start(ds: List<&2, Bk.Def>, tab: Nm.Trie<Fam>) -> Nm.Trie<Fam>:
  match ds:
    case Nil{}:
      tab
    case Con{Bk.Def{+k, +T, _, o}, rest}:
      Defs.start(rest, Start.put(Bool.and(Bool.not(o), Type.gives(T)), Type.ts(T, 0n), k, tab))

def Round.next(m: Maybe<&2, Fam>, +k: List<&2, Word(8n)>, tab: Nm.Trie<Fam>) -> Nm.Trie<Fam>:
  match m:
    case Some{f}:
      Nm.Trie.set(Fam, k, Some{f}, tab)
    case None{}:
      tab

def Round.put(+m: Maybe<&2, Fam>, +k: List<&2, Word(8n)>, +old: Nm.Trie<Fam>, r: Round) -> Round:
  match r:
    case Round{tab, ok}:
      Round{Round.next(m, k, tab), Bool.and(ok, Fam.le(m, Nm.Trie.get(Fam, k, old)))}

# a round over ds: each def's fam from the table old
def Defs.round(ds: List<&2, Bk.Def>, +old: Nm.Trie<Fam>, r: Round) -> Round:
  match ds:
    case Nil{}:
      r
    case Con{+d, rest}:
      Defs.round(rest, old, Round.put(Def.fam(d, old), Def.name(d), old, r))

def Types.rounds() -> Nat:
  64n

def Round.empty() -> Round:
  Round{Nm.Trie.empty{}, True{}}

# old, when the round r over it found each fam within it; else the next rounds, at most m: then every type may hold an
# array
def Rounds.go(m: Nat, +ds: List<&2, Bk.Def>, old: Nm.Trie<Fam>, r: Round) -> Nm.Trie<Fam>:
  match m r:
    case _ Round{_, True{}}:
      old
    case 0n _:
      Nm.Trie.empty{}
    case 1n+k Round{+tab, False{}}:
      Rounds.go(k, ds, tab, Defs.round(ds, tab, Round.empty()))

def Types.from(+ds: List<&2, Bk.Def>, +start: Nm.Trie<Fam>) -> Nm.Trie<Fam>:
  Rounds.go(Types.rounds(), ds, start, Defs.round(ds, start, Round.empty()))

# what each def of ds that gives a type gives
def Types.of(+ds: List<&2, Bk.Def>) -> Nm.Trie<Fam>:
  Types.from(ds, Defs.start(ds, Nm.Trie.empty{}))

# whether a value of the type T may hold an array; tab: Types.of of the book. Each free variable of T may be any type
def Type.may_array(tab: Nm.Trie<Fam>, T: Bk.Term) -> Bool:
  Arg.hold(Arg.of(T, Nil{}, Nil{}, tab))

# Halts of a session
# ------------------
#
# A session state that is no Do halts with the bytes that it holds (README 1.3), which Program.unbytes reads at pairs of Q1
# only; a Do asks with bytes, which Nu.Val.ask reads the same way. Code.whole tells Q2 from Q1 nowhere, so the compiler
# uses it only where these hold pairs of Q1: a main of a list of bytes, or a session main whose state's arms Nil and Con,
# where its labels have them, are those of a list of bytes and whose arm Do holds the bytes of a request (as Fo.Main.fits
# reads a type), or a main of no function type. A state whose labels the form does not read passes no check.

# the fields of Con: a byte, and the rest, a list of bytes
def Halt.two(+bk: List<&2, Bk.Def>, x: Maybe<&2, Fo.Two>) -> Bool:
  match x:
    case Some{Fo.Two{+F, +G}}:
      Bool.and(Fo.Word.is_type(8n, bk, Fo.Type.form(bk, F)), Fo.Bytes.is_type(bk, Fo.Type.form(bk, G)))
    case None{}:
      False{}

def Halt.arms(+bk: List<&2, Bk.Def>, +E: Bk.Term, +S: Bk.Term) -> Bool:
  Bool.and(Bool.or(Bool.not(Fo.Type.has(E, Pg.Program.name.nil())), Fo.Type.none(Fo.Type.arm(bk, S, Pg.Program.name.nil()))),
    Bool.or(Bool.not(Fo.Type.has(E, Pg.Program.name.con())), Halt.two(bk, Fo.Type.two(bk, Fo.Type.arm(bk, S, Pg.Program.name.con())))))

# the labels E of a state S: only labels that the form reads say which arms there are
def Halt.enu(+bk: List<&2, Bk.Def>, E: Bk.Term, +S: Bk.Term) -> Bool:
  match E:
    case Bk.Term.Enu{+ks}:
      Halt.arms(bk, Bk.Term.Enu{ks}, S)
    case _:
      False{}

# whether each halt of a state of the form S holds pairs of Q1 where unbytes reads
def Halt.is_type(+bk: List<&2, Bk.Def>, S: Bk.Term) -> Bool:
  match S:
    case Bk.Term.Sig{Bk.Quan.Q1{}, +A, +B}:
      Halt.enu(bk, Fo.Type.form(bk, A), Bk.Term.Sig{Bk.Quan.Q1{}, A, B})
    case _:
      False{}

# the fields of Do: the bytes of a request, and the function that takes the answer
def Ask.two(+bk: List<&2, Bk.Def>, x: Maybe<&2, Fo.Two>) -> Bool:
  match x:
    case Some{Fo.Two{+F, _}}:
      Fo.Bytes.is_type(bk, Fo.Type.form(bk, F))
    case None{}:
      False{}

def Ask.enu(+bk: List<&2, Bk.Def>, E: Bk.Term, +S: Bk.Term) -> Bool:
  match E:
    case Bk.Term.Enu{+ks}:
      Bool.or(Bool.not(Fo.Type.has(Bk.Term.Enu{ks}, Name.do())), Ask.two(bk, Fo.Type.two(bk, Fo.Type.arm(bk, S, Name.do()))))
    case _:
      False{}

# whether each request of a state of the form S holds pairs of Q1 where Nu.Val.ask reads: its arm Do, where it has one,
# is a pair of Q1 of the bytes of a request and of a function
def Ask.is_type(+bk: List<&2, Bk.Def>, S: Bk.Term) -> Bool:
  match S:
    case Bk.Term.Sig{Bk.Quan.Q1{}, +A, +B}:
      Ask.enu(bk, Fo.Type.form(bk, A), Bk.Term.Sig{Bk.Quan.Q1{}, A, B})
    case _:
      False{}

# the same for the closed type C of the defs ds, read in the defs that it reaches
def Halt.ok(+ds: List<&2, Bk.Def>, +C: Bk.Term) -> Bool:
  +bk = Fo.Book.reach(256n, Fo.Term.refs(C, Nil{}), ds, Nil{})
  Bool.and(Th.Term.is_closed(C, 0n), Bool.and(Halt.is_type(bk, Fo.Type.form(bk, C)), Ask.is_type(bk, Fo.Type.form(bk, C))))

# whether a type's form has labels that do not include Do (for a list main, which has no %do)
def NoDo.enu(E: Bk.Term) -> Bool:
  match E:
    case Bk.Term.Enu{ks}:
      Bool.not(Th.Names.has(ks, Name.do()))
    case _:
      False{}

def NoDo.is_type(+bk: List<&2, Bk.Def>, S: Bk.Term) -> Bool:
  match S:
    case Bk.Term.Sig{Bk.Quan.Q1{}, A, _}:
      NoDo.enu(Fo.Type.form(bk, A))
    case _:
      False{}

def List.no_do(+ds: List<&2, Bk.Def>) -> Bool:
  +bk = Fo.Book.reach(256n, Fo.Term.refs(Type.bytes(), Nil{}), ds, Nil{})
  NoDo.is_type(bk, Fo.Type.form(bk, Type.bytes()))

def Whole.ends(list: Bool, +ds: List<&2, Bk.Def>, +C: Bk.Term) -> Bool:
  match list:
    case True{}:
      List.no_do(ds)
    case False{}:
      Halt.ok(ds, C)

def Whole.type(+ds: List<&2, Bk.Def>, M: Bk.Term) -> Bool:
  match M:
    case Bk.Term.All{_, _, +C}:
      Whole.ends(Term.is_list(C), ds, C)
    case _:
      True{}

def Whole.def(+ds: List<&2, Bk.Def>, m: Maybe<Bk.Def>) -> Bool:
  match m:
    case Some{Bk.Def{_, M, _, _}}:
      Whole.type(ds, M)
    case None{}:
      True{}

# whether each halt of the main of the book ds holds pairs of Q1
def Book.whole(+ds: List<&2, Bk.Def>) -> Bool:
  Whole.def(ds, Ev.Book.get(ds, Pg.Program.name.main()))

def Question.whole(q: Maybe<&2, Question>) -> Bool:
  match q:
    case Some{Question{ds, _}}:
      Book.whole(ds)
    case None{}:
      False{}

# whether each halt of the book that the solver gets for the defs ds holds pairs of Q1: the compiler may use Code.whole
# when this and Book.is_found say True
def Book.is_whole(+ds: List<&2, Bk.Def>) -> Bool:
  Question.whole(Links.question(Trie.links(Defs.of(ds))))

def Question.both(k: U32, +q: Maybe<&2, Question>) -> Bool:
  And.then(Question.whole(q), u => Question.is_found(k, q))

# Book.is_found and Book.is_whole from one Defs.of, Trie.links, and Links.question
def Book.is_found_whole(k: Nat, ds: List<&2, Bk.Def>) -> Bool:
  match k:
    case 0n:
      False{}
    case 1n+p:
      Question.both(U32.from_nat(1n+p), Links.question(Trie.links(Defs.of(ds))))
