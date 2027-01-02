# names for the terms that the proofs of this area write again and again

import Base
import ../../../Book/impl.bend as Im
import ../solver_laws.bend as So
import ../../../Theory/impl.bend as Im2
import ../eval.bend as Ev
import ../../spec.bend as Sp
import ../impl.bend as Im3
import ../laws.bend as La
import ../solver.bend as So2
import ../../../Compiler/Names/impl.bend as Im4
import ../shelf.bend as Sh
import ../ones.bend as On
import ../known.bend as Kn
import ../../../Theory/swaps.bend as Sw
import ../store.bend as St
import ../turns.bend as Tu
import ../../../Theory/live.bend as Li
import ../write.bend as Wr
import ../../../Eval/impl.bend as Im5
import ../rest.bend as Re
import ../../../Shared/shared.bend as Sh2

def and.of5(+self: U32) -> Bool:
  Bool.and(U32.is_eq(0, self), Bool.not(U32.is_zero(self)))

def pick.asks(+c: So2.Compiled, qs: List<&2, Sp.Question>) -> Maybe<&2, So2.Turn>:
  Tu.Turns.pick(Tu.Compiled.asks(c, qs), Tu.Compiled.turns(c))

def fuel.first(+ks: List<&2, List<&2, Word(8n)>>, runs: List<&2, So2.Run>, +c: So2.Part, open: List<&2, List<&2, Word(8n)>>, ps: List<&2, So2.Part>, os: Im4.Trie<On.One>) -> So.Hint:
  So.Hint.fuel{So2.Name.first(ks), So2.Left.units(So2.Runs.least(runs, 0n, ks, c, open, U32.to_nat(So2.Part.units(c, So2.Part.known(0n, ps, os, c)))))}

def of.book(j: So2.Job, x: Sh.Shelf, bs: List<&2, Word(8n)>) -> So2.Heard:
  So2.Heard.of(So2.Kept.book(So2.Job.asked(j), x), bs, 0n, Nil{}, True{})

def marked.open(i: Sp.Instance, names: Im4.Trie<Bool>) -> Bool:
  So2.Names.marked(So.Instance.open(i), names)

def not.of2(open: List<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>) -> Bool:
  Bool.not(Im2.Names.has(open, k))

def and.is_one(from: Nat, b: Word(8n)) -> Bool:
  Bool.and(So2.Index.fits(from), Bool.not(So2.Byte.is_one(b)))

def and.has2(b: Word(8n), j: List<&2, Word(8n)>, old: Im4.Trie<Bool>) -> Bool:
  Bool.and(So2.Byte.is_one(b), Bool.not(Re.Marks.has(j, old)))

def is_eq.name(d: Im.Def, k: List<&2, Word(8n)>) -> Bool:
  Sh2.Name.is_eq(Sh.Def.name(d), k)

def if.has(+js: List<&2, List<&2, Word(8n)>>, +n: List<&2, Word(8n)>, T: Im.Term, v: Im.Term, o: Bool, r: List<&2, Im.Def>) -> List<&2, Im.Def>:
  Sp.Defs.keep.if(Im2.Names.has(js, n), Im.Def{n, T, v, o}, Sp.Defs.keep(r, js))

def within.names4(rest: List<&2, Sp.Asked>, js: List<&2, List<&2, Word(8n)>>) -> Bool:
  Im2.Names.within(So.Asked.names(rest), js)

def is_opaque.keep(ds: List<&2, Im.Def>, ls: List<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>) -> Bool:
  So.Defs.is_opaque(Sp.Defs.keep(ds, ls), k)

def term.token8(f: Im.Term, s: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Wr.Write.term(f, Wr.Write.token(32, s))

def term.token7(T: Im.Term, s: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Wr.Write.term(T, Wr.Write.token(30, s))

def term.token6(m: Im.Term, s: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Wr.Write.term(m, Wr.Write.token(28, s))

def term.token5(b: Im.Term, s: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Wr.Write.term(b, Wr.Write.token(24, s))

def term.token4(B: Im.Term, s: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Wr.Write.term(B, Wr.Write.token(23, s))

def term.token3(x: Im.Term, s: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Wr.Write.term(x, Wr.Write.token(22, s))

def term.token2(B: Im.Term, s: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Wr.Write.term(B, Wr.Write.token(20, s))

def term.token(f: Im.Term, s: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Wr.Write.term(f, Wr.Write.token(17, s))

def same.ks(t: So2.Turn, js: List<&2, List<&2, Word(8n)>>) -> Bool:
  So2.Names.same(Tu.Turn.ks(t), js)

def get.key(ks: List<&2, List<&2, Word(8n)>>, t: So2.Tried) -> Maybe<&2, (So2.Glance)>:
  Im4.Trie.get(So2.Glance, So2.Names.key(ks), So2.Tried.glances(t))

def refuses.to_u32(c: Word(8n)) -> Bool:
  So.Letter.refuses(Sh2.Byte.to_u32(c))

def keep.keep(ds: List<&2, Im.Def>, js: List<&2, List<&2, Word(8n)>>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Im.Def>:
  Sp.Defs.keep(Sp.Defs.keep(ds, js), ks)

def book.change(i: Sp.Instance, c: So.Change) -> List<&2, Im.Def>:
  So.Instance.book(So.Instance.change(i, c))

def or.has3(i: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>) -> Bool:
  Bool.or(Sh2.Name.is_eq(i, j), Im2.Names.has(rest, j))

def free.x(x: Sh.Shelf, j: So2.Job, why: List<&2, So2.Why>) -> List<&2, List<&2, Word(8n)>>:
  Re.Index.free(Sh.Shelf.x(x), So2.Part.ks(So2.Job.p(j)), So2.Whys.marks(why))

def within.names3(rest: List<&2, List<&2, Word(8n)>>, ds: List<&2, Im.Def>) -> Bool:
  Im2.Names.within(rest, So.Defs.names(ds))

def first.new(+rows: Nat, book: Nat, names: Nat) -> St.St & U32:
  Im3.St.first(Im3.St.new(rows, book, names, U32.sub(U32.shln(1, rows), 1)))

def if.count(b: Bool, rest: List<&2, Im.Def>, k: List<&2, Word(8n)>) -> Nat:
  So.Defs.count.if(b, So.Defs.count(rest, k))

def keep.fill2(xs: List<&2, Im.Def>, open: List<&2, List<&2, Word(8n)>>, w: List<&2, Im.Term>, r: List<&2, List<&2, Word(8n)>>) -> List<&2, Im.Def>:
  Sp.Defs.keep(Sp.Defs.fill(xs, open, w), r)

def is_some.of2(ds: List<&2, Im.Def>, k: List<&2, Word(8n)>) -> Bool:
  Maybe.is_some(&1, Im.Def, Im5.Book.get(ds, k))

def and.of4(i: U32, +self: U32) -> Bool:
  Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self)))

def length.of2(book: List<&2, Im.Def>, r: List<&2, List<&2, Word(8n)>>) -> Nat:
  List.length(&2, Im.Def, Sp.Defs.keep(book, r))

def get.name(c: So.Change, s: Im4.Trie<Bool>) -> Maybe<&2, Bool>:
  Im4.Trie.get(Bool, So.Change.name(c), s)

def flag.token(o: Bool, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Wr.Write.flag(o, Wr.Write.token(13, rest))

def get.turns(c: So2.Compiled, ks: List<&2, List<&2, Word(8n)>>) -> So2.Turn:
  Tu.Turns.get(Tu.Compiled.turns(c), ks)

def Def.body(+k: List<&2, Word(8n)>, T: Im.Term, open: List<&2, List<&2, Word(8n)>>, w: List<&2, Im.Term>, v: Im.Term, o: Bool) -> Im.Def:
  Im.Def{k, T, Sp.World.body(open, w, k, v), o}

def names.keep(ds: List<&2, Im.Def>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  So.Defs.names(Sp.Defs.keep(ds, ks))

def index.keep(ds: List<&2, Im.Def>, ks: List<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>) -> Maybe<&2, Nat>:
  Li.Book.index(Sp.Defs.keep(ds, ks), k)

def trial.Try(c: So2.Compiled, cs: List<&2, So.Choice>, goals: List<&2, Im.Def>, step: Nat, +t5: So2.Turn) -> Tu.Trial:
  Tu.Compiled.trial(c, So2.Try{cs, goals, step}, Tu.Turn.filled(t5), Tu.Turn.ks(t5))

def keep.fill(i: Sp.Instance, w: List<&2, Im.Term>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Im.Def>:
  Sp.Defs.keep(Sp.Instance.fill(i, w), ks)

def Var.at(b: U32) -> Im.Term:
  Im.Term.Var{U32.to_nat(St.Ref.at(b))}

def and.has(open: List<&2, List<&2, Word(8n)>>, +j: List<&2, Word(8n)>, names: List<&2, List<&2, Word(8n)>>) -> Bool:
  Bool.and(Im2.Names.has(open, j), Im2.Names.has(names, j))

def clear.part(fs: List<&2, So2.Failed>, +ks: List<&2, List<&2, Word(8n)>>, x: Sh.Shelf) -> Bool:
  So2.Fails.clear(fs, ks, So2.Names.part(ks, x))

def refs.refs(x: Im.Term, y: Im.Term, l: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Sw.Term.refs(x, Sw.Term.refs(y, l))

def Known.of2() -> Kn.Known:
  Kn.Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}

def bad.book(i: Sp.Instance, names: Im4.Trie<Bool>) -> List<&2, So.Hint>:
  So2.Hints.bad(So.Instance.book(i), names)

def or.has2(ja: List<&2, List<&2, Word(8n)>>, +n: List<&2, Word(8n)>, jb: List<&2, List<&2, Word(8n)>>) -> Bool:
  Bool.or(Im2.Names.has(ja, n), Im2.Names.has(jb, n))

def within.names2(ds: List<&2, Im.Def>, all: List<&2, Im.Def>) -> Bool:
  Im2.Names.within(So.Defs.names(ds), So.Defs.names(all))

def or.of2(b: Bool, rest: List<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>) -> Bool:
  Bool.or(b, Im2.Names.has(rest, k))

def or.has(ps: List<&2, So2.Part>, +k: List<&2, Word(8n)>, ones: Im4.Trie<On.One>) -> Bool:
  Bool.or(So2.Parts.has(ps, k), On.Ones.has(ones, k))

def gone.users(x0: Sh.Shelf, c: So.Change) -> Maybe<&2, Im4.Trie<Bool>>:
  Sh.Shelf.gone(Sh.Shelf.users(x0), So.Change.name(c))

def within.names(r: List<&2, Im.Def>, ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  Im2.Names.within(So.Defs.names(r), ks)

def append.of2(hints: List<&2, So.Hint>, rest: List<&2, So.Hint>) -> List<&2,  So.Hint>:
  List.append(&2, So.Hint, hints, rest)

def part.x(ks: List<&2, List<&2, Word(8n)>>, t: So2.Tried) -> So2.Part:
  So2.Names.part(ks, So2.Tried.x(t))

def told.fails(+t: So2.Tried, +ks: List<&2, List<&2, Word(8n)>>, i: Sp.Instance) -> Bool:
  So2.Fails.told(So2.Tried.fails(t), ks, part.x(ks, t), So.Instance.open(i))

def clear.fails(+t: So2.Tried, +ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  So2.Fails.clear(So2.Tried.fails(t), ks, part.x(ks, t))

def all.parts(ks: List<&2, List<&2, Word(8n)>>, +t: So2.Tried) -> Bool:
  So2.Known.all(ks, So2.Tried.parts(t), So2.Tried.ones(t))

def names.book(i: Sp.Instance) -> List<&2, List<&2, Word(8n)>>:
  So.Defs.names(So.Instance.book(i))

def given.open(+i: Sp.Instance) -> List<&2, Im.Term>:
  So2.World.given(So.Instance.open(i), So.Instance.book(i))

def over.open(i: Sp.Instance, t: So2.Tried) -> Im4.Trie<Bool>:
  So2.Open.over(So.Instance.open(i), So2.Tried.x(t))

def after.first(cs: List<&2, List<&2, Word(8n)>>) -> Im3.Core:
  La.Core.after(cs, Im3.Core.first())

def and.of3(l: Bool) -> Bool:
  Bool.and(Bool.or(l, False{}), True{})

def add.of2(a: U32, c: U32) -> Nat:
  Nat.add(U32.to_nat(a), U32.to_nat(c))

def within.keep(ds: List<&2, Im.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  So.Defs.within(Sp.Defs.keep(ds, ks), ks)

def if.Def(b: Bool, n: List<&2, Word(8n)>, T: Im.Term, v: Im.Term, o: Bool, r: List<&2, Im.Def>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Im.Def>:
  Sp.Defs.keep.if(b, Im.Def{n, T, v, o}, Sp.Defs.keep(r, ks))

def arg.arg(q: U32, z: U32, q2: U32, y: U32, ys: Ev.Args) -> Ev.Args:
  Ev.Args.arg{q, z, Ev.Args.arg{q2, y, ys}}

def has.names(ds: List<&2, Im.Def>, n: List<&2, Word(8n)>) -> Bool:
  Im2.Names.has(So.Defs.names(ds), n)

def and.within(T: Im.Term, +ks: List<&2, List<&2, Word(8n)>>, v: Im.Term) -> Bool:
  Bool.and(So.Term.within(T, ks), So.Term.within(v, ks))

def and.of2(b: U32) -> U32:
  U32.and(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(b)))))))))))))))))))))))), 31)

