# compiler: the bytes that the reader takes for a book
# =====================================================
#
# Each token of Book.read is two bytes, and it is somewhere in what the reader makes: a
# token pushes an item, or puts the items of a constructor in one. So the bytes of a book
# can be counted again from its data form, exactly.

import Base
import ../../Book/impl.bend as Bk
import ../Naive/proofs/kit.bend as K
import ../../Shared/proofs/lin.bend as Li

# Bytes
# -----
#
# How many bytes the reader took for a thing, and a more. The parts stand as on the
# reader's stack: the last one outermost.

def Idx.bytes(i: Nat, a: Nat) -> Nat:
  match i:
    case 0n:
      2n+a
    case 1n+p:
      2n+Idx.bytes(p, a)

def Name.bytes(k: List<&2, Word(8n)>, a: Nat) -> Nat:
  match k:
    case Nil{}:
      2n+a
    case Con{_, rest}:
      2n+Name.bytes(rest, a)

def Names.bytes(ks: List<&2, List<&2, Word(8n)>>, a: Nat) -> Nat:
  match ks:
    case Nil{}:
      2n+a
    case Con{k, rest}:
      2n+Name.bytes(k, Names.bytes(rest, a))

# a quantity takes two bytes
def Term.bytes(t: Bk.Term, a: Nat) -> Nat:
  match t:
    case Bk.Term.Var{i}:
      2n+Idx.bytes(i, a)
    case Bk.Term.Ref{k}:
      2n+Name.bytes(k, a)
    case Bk.Term.Ann{x, T}:
      2n+Term.bytes(T, Term.bytes(x, a))
    case Bk.Term.Let{_, v, f}:
      2n+Term.bytes(f, Term.bytes(v, 2n+a))
    case Bk.Term.Typ{q}:
      2n+Term.bytes(q, a)
    case Bk.Term.Min{x, y}:
      2n+Term.bytes(y, Term.bytes(x, a))
    case Bk.Term.All{_, A, B}:
      2n+Term.bytes(B, Term.bytes(A, 2n+a))
    case Bk.Term.Lam{_, f}:
      2n+Term.bytes(f, 2n+a)
    case Bk.Term.App{_, f, x}:
      2n+Term.bytes(x, Term.bytes(f, 2n+a))
    case Bk.Term.Sig{_, A, B}:
      2n+Term.bytes(B, Term.bytes(A, 2n+a))
    case Bk.Term.Tup{_, x, y}:
      2n+Term.bytes(y, Term.bytes(x, 2n+a))
    case Bk.Term.Prj{h}:
      2n+Term.bytes(h, a)
    case Bk.Term.Enu{ks}:
      2n+Names.bytes(ks, a)
    case Bk.Term.Lab{k}:
      2n+Name.bytes(k, a)
    case Bk.Term.Mat{k, h, m}:
      2n+Term.bytes(m, Term.bytes(h, Name.bytes(k, a)))
    case Bk.Term.Efq{}:
      2n+a
    case Bk.Term.Eql{x, y, T}:
      2n+Term.bytes(T, Term.bytes(y, Term.bytes(x, a)))
    case Bk.Term.Rfl{}:
      2n+a
    case Bk.Term.Rwt{e, P, f}:
      2n+Term.bytes(f, Term.bytes(P, Term.bytes(e, a)))

# one token for the def, and one for its flag
def Def.bytes(d: Bk.Def, a: Nat) -> Nat:
  match d:
    case Bk.Def{k, T, v, _}:
      4n+Term.bytes(v, Term.bytes(T, Name.bytes(k, a)))

def Defs.bytes(ds: List<&2, Bk.Def>, a: Nat) -> Nat:
  match ds:
    case Nil{}:
      2n+a
    case Con{d, rest}:
      2n+Def.bytes(d, Defs.bytes(rest, a))

def Item.bytes(i: Bk.Item, a: Nat) -> Nat:
  match i:
    case Bk.Item.quan{_}:
      2n+a
    case Bk.Item.nat{n}:
      Idx.bytes(n, a)
    case Bk.Item.name{k}:
      Name.bytes(k, a)
    case Bk.Item.names{ks}:
      Names.bytes(ks, a)
    case Bk.Item.bool{_}:
      2n+a
    case Bk.Item.term{t}:
      Term.bytes(t, a)
    case Bk.Item.def{d}:
      Def.bytes(d, a)
    case Bk.Item.defs{ds}:
      Defs.bytes(ds, a)

def Stack.bytes(st: List<&2, Bk.Item>) -> Nat:
  match st:
    case Nil{}:
      0n
    case Con{i, rest}:
      Item.bytes(i, Stack.bytes(rest))

# Tokens
# ------

# a token that gives r took two bytes more than the w bytes before it
def Adds(r: Maybe<List<&2, Bk.Item>>, -w: Nat) -> Data:
  match r:
    case Some{st}:
      {2n+w == Stack.bytes(st) : Nat}
    case None{}:
      Unit

# The reader looks at the kinds of the items on top. So a proof on it looks at them too:
# P holds of the stack st when it holds of the empty one, and of each kind on top
def top(-P: List<&2, Bk.Item> -> Type, st: List<&2, Bk.Item>, nil: P(Nil{}),
  on.quan: @+q: Bk.Quan -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.quan{q}, rest}),
  on.nat: @+n: Nat -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.nat{n}, rest}),
  on.name: @+k: List<&2, Word(8n)> -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.name{k}, rest}),
  on.names: @+ks: List<&2, List<&2, Word(8n)>> -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.names{ks}, rest}),
  on.bool: @+b: Bool -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.bool{b}, rest}),
  on.term: @+t: Bk.Term -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.term{t}, rest}),
  on.def: @+d: Bk.Def -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.def{d}, rest}),
  on.defs: @+ds: List<&2, Bk.Def> -> @+rest: List<&2, Bk.Item> -> P(Con{Bk.Item.defs{ds}, rest})) -> P(st):
  match st:
    case Nil{}:
      nil
    case Con{Bk.Item.quan{+x}, +rest}:
      on.quan(x)(rest)
    case Con{Bk.Item.nat{+x}, +rest}:
      on.nat(x)(rest)
    case Con{Bk.Item.name{+x}, +rest}:
      on.name(x)(rest)
    case Con{Bk.Item.names{+x}, +rest}:
      on.names(x)(rest)
    case Con{Bk.Item.bool{+x}, +rest}:
      on.bool(x)(rest)
    case Con{Bk.Item.term{+x}, +rest}:
      on.term(x)(rest)
    case Con{Bk.Item.def{+x}, +rest}:
      on.def(x)(rest)
    case Con{Bk.Item.defs{+x}, +rest}:
      on.defs(x)(rest)

def succ.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.succ(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.succ(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})

def byte.adds(st: List<&2, Bk.Item>, +b: Word(8n)) -> Adds(Bk.Book.read.byte(st, b), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.byte(s, b), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})

def names.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.names(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.names(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
    x1 => s1 => top(s => Adds(Bk.Book.read.names(Con{Bk.Item.name{x1}, s}), Stack.bytes(Con{Bk.Item.name{x1}, s})), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})

def defs.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.defs(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.defs(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
    x1 => s1 => top(s => Adds(Bk.Book.read.defs(Con{Bk.Item.def{x1}, s}), Stack.bytes(Con{Bk.Item.def{x1}, s})), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => {==}), _ => _ => Unit{})

def def.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.def(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.def(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
    x1 => s1 => top(s => Adds(Bk.Book.read.def(Con{Bk.Item.bool{x1}, s}), Stack.bytes(Con{Bk.Item.bool{x1}, s})), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
      x2 => s2 => top(s => Adds(Bk.Book.read.def(Con{Bk.Item.bool{x1}, Con{Bk.Item.term{x2}, s}}), Stack.bytes(Con{Bk.Item.bool{x1}, Con{Bk.Item.term{x2}, s}})), s2, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
        x3 => s3 => top(s => Adds(Bk.Book.read.def(Con{Bk.Item.bool{x1}, Con{Bk.Item.term{x2}, Con{Bk.Item.term{x3}, s}}}), Stack.bytes(Con{Bk.Item.bool{x1}, Con{Bk.Item.term{x2}, Con{Bk.Item.term{x3}, s}}})), s3, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x4 => s4 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})

def var.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.var(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.var(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})

def ref.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.ref(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.ref(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})

def ann.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.ann(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.ann(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
    x1 => s1 => top(s => Adds(Bk.Book.read.ann(Con{Bk.Item.term{x1}, s}), Stack.bytes(Con{Bk.Item.term{x1}, s})), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => {==}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def let.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.let(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.let(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
    x1 => s1 => top(s => Adds(Bk.Book.read.let(Con{Bk.Item.term{x1}, s}), Stack.bytes(Con{Bk.Item.term{x1}, s})), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
      x2 => s2 => top(s => Adds(Bk.Book.read.let(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Stack.bytes(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}})), s2, Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def typ.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.typ(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.typ(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{})

def min.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.min(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.min(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
    x1 => s1 => top(s => Adds(Bk.Book.read.min(Con{Bk.Item.term{x1}, s}), Stack.bytes(Con{Bk.Item.term{x1}, s})), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => {==}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def all.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.all(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.all(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
    x1 => s1 => top(s => Adds(Bk.Book.read.all(Con{Bk.Item.term{x1}, s}), Stack.bytes(Con{Bk.Item.term{x1}, s})), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
      x2 => s2 => top(s => Adds(Bk.Book.read.all(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Stack.bytes(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}})), s2, Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def lam.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.lam(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.lam(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
    x1 => s1 => top(s => Adds(Bk.Book.read.lam(Con{Bk.Item.term{x1}, s}), Stack.bytes(Con{Bk.Item.term{x1}, s})), s1, Unit{}, x2 => s2 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def app.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.app(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.app(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
    x1 => s1 => top(s => Adds(Bk.Book.read.app(Con{Bk.Item.term{x1}, s}), Stack.bytes(Con{Bk.Item.term{x1}, s})), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
      x2 => s2 => top(s => Adds(Bk.Book.read.app(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Stack.bytes(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}})), s2, Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def sig.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.sig(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.sig(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
    x1 => s1 => top(s => Adds(Bk.Book.read.sig(Con{Bk.Item.term{x1}, s}), Stack.bytes(Con{Bk.Item.term{x1}, s})), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
      x2 => s2 => top(s => Adds(Bk.Book.read.sig(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Stack.bytes(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}})), s2, Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def tup.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.tup(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.tup(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
    x1 => s1 => top(s => Adds(Bk.Book.read.tup(Con{Bk.Item.term{x1}, s}), Stack.bytes(Con{Bk.Item.term{x1}, s})), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
      x2 => s2 => top(s => Adds(Bk.Book.read.tup(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Stack.bytes(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}})), s2, Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def prj.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.prj(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.prj(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{})

def enu.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.enu(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.enu(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})

def lab.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.lab(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.lab(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})

def mat.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.mat(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.mat(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
    x1 => s1 => top(s => Adds(Bk.Book.read.mat(Con{Bk.Item.term{x1}, s}), Stack.bytes(Con{Bk.Item.term{x1}, s})), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
      x2 => s2 => top(s => Adds(Bk.Book.read.mat(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Stack.bytes(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}})), s2, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def eql.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.eql(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.eql(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
    x1 => s1 => top(s => Adds(Bk.Book.read.eql(Con{Bk.Item.term{x1}, s}), Stack.bytes(Con{Bk.Item.term{x1}, s})), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
      x2 => s2 => top(s => Adds(Bk.Book.read.eql(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Stack.bytes(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}})), s2, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

def rwt.adds(st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.rwt(st), Stack.bytes(st)):
  top(s => Adds(Bk.Book.read.rwt(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
    x1 => s1 => top(s => Adds(Bk.Book.read.rwt(Con{Bk.Item.term{x1}, s}), Stack.bytes(Con{Bk.Item.term{x1}, s})), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{},
      x2 => s2 => top(s => Adds(Bk.Book.read.rwt(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Stack.bytes(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}})), s2, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})

# the tag n, in the groups of Book.read
def token32.adds(n: Nat, +st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.token32(n, st), Stack.bytes(st)):
  match n:
    case 0n:
      rwt.adds(st)
    case 1n+_:
      Unit{}

def token24.adds(n: Nat, +st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.token24(n, st), Stack.bytes(st)):
  match n:
    case 0n:
      tup.adds(st)
    case 1n:
      prj.adds(st)
    case 2n:
      enu.adds(st)
    case 3n:
      lab.adds(st)
    case 4n:
      mat.adds(st)
    case 5n:
      {==}
    case 6n:
      eql.adds(st)
    case 7n:
      {==}
    case 8n+p:
      token32.adds(p, st)

def token16.adds(n: Nat, +st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.token16(n, st), Stack.bytes(st)):
  match n:
    case 0n:
      ann.adds(st)
    case 1n:
      let.adds(st)
    case 2n:
      typ.adds(st)
    case 3n:
      min.adds(st)
    case 4n:
      all.adds(st)
    case 5n:
      lam.adds(st)
    case 6n:
      app.adds(st)
    case 7n:
      sig.adds(st)
    case 8n+p:
      token24.adds(p, st)

def token8.adds(n: Nat, +st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.token8(n, st), Stack.bytes(st)):
  match n:
    case 0n:
      names.adds(st)
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      defs.adds(st)
    case 5n:
      def.adds(st)
    case 6n:
      var.adds(st)
    case 7n:
      ref.adds(st)
    case 8n+p:
      token16.adds(p, st)

def token.adds(n: Nat, +st: List<&2, Bk.Item>, +b: Word(8n)) -> Adds(Bk.Book.read.token(n, st, b), Stack.bytes(st)):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      succ.adds(st)
    case 5n:
      {==}
    case 6n:
      byte.adds(st, b)
    case 7n:
      {==}
    case 8n+p:
      token8.adds(p, st)

# The reading
# -----------

def Read.bytes(st: Maybe<List<&2, Bk.Item>>) -> Nat:
  match st:
    case Some{s}:
      Stack.bytes(s)
    case None{}:
      0n

def is_read(r: Maybe<List<&2, Bk.Def>>) -> Bool:
  match r:
    case Some{_}:
      True{}
    case None{}:
      False{}

def none.no(-G: Type, -ds: List<&2, Bk.Def>, e: {None{} == Some{ds} : Maybe<List<&2, Bk.Def>>}) -> G:
  K.ff(G, Equal.cong(Maybe<List<&2, Bk.Def>>, Bool, r => is_read(r), None{}, Some{ds}, e))

# after a token that is wrong, nothing is read
def go.none(xs: List<&2, Word(8n)>, -G: Type, -ds: List<&2, Bk.Def>, e: {Bk.Book.read.go(xs, None{}) == Some{ds} : Maybe<List<&2, Bk.Def>>}) -> G:
  match xs:
    case Nil{}:
      none.no(G, ds, e)
    case Con{_, Nil{}}:
      none.no(G, ds, e)
    case Con{_, Con{_, rest}}:
      go.none(rest, G, ds, e)

def the.defs(r: Maybe<List<&2, Bk.Def>>) -> List<&2, Bk.Def>:
  match r:
    case Some{ds}:
      ds
    case None{}:
      Nil{}

def one.took(+ds0: List<&2, Bk.Def>, rest: List<&2, Bk.Item>, +ds: List<&2, Bk.Def>, e: {Bk.Book.read.done(Some{Con{Bk.Item.defs{ds0}, rest}}) == Some{ds} : Maybe<List<&2, Bk.Def>>}) -> {Defs.bytes(ds0, Stack.bytes(rest)) == Defs.bytes(ds, 0n) : Nat}:
  match rest:
    case Nil{}:
      Equal.cong(Maybe<List<&2, Bk.Def>>, Nat, r => Defs.bytes(the.defs(r), 0n), Some{ds0}, Some{ds}, e)
    case Con{+i, +s}:
      none.no({Defs.bytes(ds0, Stack.bytes(Con{i, s})) == Defs.bytes(ds, 0n) : Nat}, ds, e)

# at the end the stack has the book, and nothing else
def done.took(st: List<&2, Bk.Item>, +ds: List<&2, Bk.Def>, e: {Bk.Book.read.done(Some{st}) == Some{ds} : Maybe<List<&2, Bk.Def>>}) -> {Stack.bytes(st) == Defs.bytes(ds, 0n) : Nat}:
  top(s => @e: {Bk.Book.read.done(Some{s}) == Some{ds} : Maybe<List<&2, Bk.Def>>} -> {Stack.bytes(s) == Defs.bytes(ds, 0n) : Nat}, st,
    e => none.no({0n == Defs.bytes(ds, 0n) : Nat}, ds, e),
    x => s => e => none.no({Stack.bytes(Con{Bk.Item.quan{x}, s}) == Defs.bytes(ds, 0n) : Nat}, ds, e),
    x => s => e => none.no({Stack.bytes(Con{Bk.Item.nat{x}, s}) == Defs.bytes(ds, 0n) : Nat}, ds, e),
    x => s => e => none.no({Stack.bytes(Con{Bk.Item.name{x}, s}) == Defs.bytes(ds, 0n) : Nat}, ds, e),
    x => s => e => none.no({Stack.bytes(Con{Bk.Item.names{x}, s}) == Defs.bytes(ds, 0n) : Nat}, ds, e),
    x => s => e => none.no({Stack.bytes(Con{Bk.Item.bool{x}, s}) == Defs.bytes(ds, 0n) : Nat}, ds, e),
    x => s => e => none.no({Stack.bytes(Con{Bk.Item.term{x}, s}) == Defs.bytes(ds, 0n) : Nat}, ds, e),
    x => s => e => none.no({Stack.bytes(Con{Bk.Item.def{x}, s}) == Defs.bytes(ds, 0n) : Nat}, ds, e),
    x => s => e => one.took(x, s, ds, e))(e)

# r: what the token after the w bytes gives. l: how many bytes come after it
def next.took(r: Maybe<List<&2, Bk.Item>>, +l: Nat, +w: Nat, -d: Nat, a: Adds(r, w), h: {Nat.add(l, Read.bytes(r)) == d : Nat}, no: @e: {r == None{} : Maybe<List<&2, Bk.Item>>} -> {2n+Nat.add(l, w) == d : Nat}) -> {2n+Nat.add(l, w) == d : Nat}:
  match r:
    case None{}:
      no({==})
    case Some{+s}:
      Equal.trans(Nat, 2n+Nat.add(l, w), Nat.add(l, 2n+w), d, Li.lineq([l, w], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, {==}),
        (%Equal.sym(Nat, 2n+w, Stack.bytes(s), a) : {Nat.add(l, _) == d : Nat}; h))

def done.any(st: Maybe<List<&2, Bk.Item>>, +ds: List<&2, Bk.Def>, e: {Bk.Book.read.done(st) == Some{ds} : Maybe<List<&2, Bk.Def>>}) -> {Read.bytes(st) == Defs.bytes(ds, 0n) : Nat}:
  match st:
    case Some{s}:
      done.took(s, ds, e)
    case None{}:
      none.no({0n == Defs.bytes(ds, 0n) : Nat}, ds, e)

# the bytes that come, and those that the stack took, are those of the book
def go.took(xs: List<&2, Word(8n)>, st: Maybe<List<&2, Bk.Item>>, +ds: List<&2, Bk.Def>, +e: {Bk.Book.read.go(xs, st) == Some{ds} : Maybe<List<&2, Bk.Def>>}) -> {Nat.add(List.length(&2, Word(8n), xs), Read.bytes(st)) == Defs.bytes(ds, 0n) : Nat}:
  match xs:
    case Nil{}:
      done.any(st, ds, e)
    case Con{_, Nil{}}:
      none.no({1n+Read.bytes(st) == Defs.bytes(ds, 0n) : Nat}, ds, e)
    case Con{+tag, Con{+b, +rest}}:
      match st:
        case None{}:
          go.none(rest, {2n+Nat.add(List.length(&2, Word(8n), rest), 0n) == Defs.bytes(ds, 0n) : Nat}, ds, e)
        case Some{+s}:
          +n = Word.to_nat(8n, tag)
          next.took(Bk.Book.read.token(n, s, b), List.length(&2, Word(8n), rest), Stack.bytes(s), Defs.bytes(ds, 0n), token.adds(n, s, b), go.took(rest, Bk.Book.read.token(n, s, b), ds, e),
            q => go.none(rest, {2n+Nat.add(List.length(&2, Word(8n), rest), Stack.bytes(s)) == Defs.bytes(ds, 0n) : Nat}, ds, (%q : {Bk.Book.read.go(rest, _) == Some{ds} : Maybe<List<&2, Bk.Def>>}; e)))

# the bytes of a book are the ones that the reader took for its defs
def read.took(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, e: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}) -> {List.length(&2, Word(8n), p) == Defs.bytes(ds, 0n) : Nat}:
  %K.add_zero(List.length(&2, Word(8n), p)) : {_ == Defs.bytes(ds, 0n) : Nat}
  go.took(p, Some{Nil{}}, ds, e)
