# compiler: the bytes that the reader takes for a book
# =====================================================
#
# Each token of Book.read is two bytes, and it is somewhere in what the reader makes: a
# token pushes an item, or puts the items of a constructor in one. So the bytes of a book
# can be counted again from its data form, exactly.

import Base
import ../../Book/impl.bend as Bk
import ../Naive/proofs/kit.bend as K
import ../../Shared/proofs/lin.bend as L
import ../../Shared/proofs/split.bend as By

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

def token24.adds(n: Nat, +st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.token24(n, st), Stack.bytes(st)):
  match n:
    case 0n:
      top(s => Adds(Bk.Book.read.tup(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => top(s => Adds(Bk.Book.read.tup(Con{Bk.Item.term{x1}, s}), Stack.bytes(Con{Bk.Item.term{x1}, s})), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => top(s => Adds(Bk.Book.read.tup(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}}), Stack.bytes(Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, s}})), s2, Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
    case 1n:
      top(s4 => Adds(Bk.Book.read.prj(s4), Stack.bytes(s4)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x12 => s12 => {==}, _ => _ => Unit{}, _ => _ => Unit{})
    case 2n:
      top(s5 => Adds(Bk.Book.read.enu(s5), Stack.bytes(s5)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x13 => s13 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})
    case 3n:
      top(s6 => Adds(Bk.Book.read.lab(s6), Stack.bytes(s6)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x14 => s14 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})
    case 4n:
      top(s7 => Adds(Bk.Book.read.mat(s7), Stack.bytes(s7)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x15 => s15 => top(s7 => Adds(Bk.Book.read.mat(Con{Bk.Item.term{x15}, s7}), Stack.bytes(Con{Bk.Item.term{x15}, s7})), s15, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x22 => s22 => top(s7 => Adds(Bk.Book.read.mat(Con{Bk.Item.term{x15}, Con{Bk.Item.term{x22}, s7}}), Stack.bytes(Con{Bk.Item.term{x15}, Con{Bk.Item.term{x22}, s7}})), s22, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x32 => s32 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
    case 5n:
      {==}
    case 6n:
      top(s8 => Adds(Bk.Book.read.eql(s8), Stack.bytes(s8)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x16 => s16 => top(s8 => Adds(Bk.Book.read.eql(Con{Bk.Item.term{x16}, s8}), Stack.bytes(Con{Bk.Item.term{x16}, s8})), s16, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x23 => s23 => top(s8 => Adds(Bk.Book.read.eql(Con{Bk.Item.term{x16}, Con{Bk.Item.term{x23}, s8}}), Stack.bytes(Con{Bk.Item.term{x16}, Con{Bk.Item.term{x23}, s8}})), s23, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x33 => s33 => {==}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
    case 7n:
      {==}
    case 8n+p:
      By.nat(p, n2 => Adds(Bk.Book.read.token32(n2, st), Stack.bytes(st)), top(s9 => Adds(Bk.Book.read.rwt(s9), Stack.bytes(s9)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x17 => s17 => top(s9 => Adds(Bk.Book.read.rwt(Con{Bk.Item.term{x17}, s9}), Stack.bytes(Con{Bk.Item.term{x17}, s9})), s17, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x24 => s24 => top(s9 => Adds(Bk.Book.read.rwt(Con{Bk.Item.term{x17}, Con{Bk.Item.term{x24}, s9}}), Stack.bytes(Con{Bk.Item.term{x17}, Con{Bk.Item.term{x24}, s9}})), s24, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x34 => s34 => {==}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => Unit{})

def token16.adds(n: Nat, +st: List<&2, Bk.Item>) -> Adds(Bk.Book.read.token16(n, st), Stack.bytes(st)):
  match n:
    case 0n:
      top(s => Adds(Bk.Book.read.ann(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x1 => s1 => top(s => Adds(Bk.Book.read.ann(Con{Bk.Item.term{x1}, s}), Stack.bytes(Con{Bk.Item.term{x1}, s})), s1, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s2 => {==}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
    case 1n:
      top(s4 => Adds(Bk.Book.read.let(s4), Stack.bytes(s4)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x12 => s12 => top(s4 => Adds(Bk.Book.read.let(Con{Bk.Item.term{x12}, s4}), Stack.bytes(Con{Bk.Item.term{x12}, s4})), s12, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x22 => s22 => top(s4 => Adds(Bk.Book.read.let(Con{Bk.Item.term{x12}, Con{Bk.Item.term{x22}, s4}}), Stack.bytes(Con{Bk.Item.term{x12}, Con{Bk.Item.term{x22}, s4}})), s22, Unit{}, x3 => s3 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
    case 2n:
      top(s5 => Adds(Bk.Book.read.typ(s5), Stack.bytes(s5)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x13 => s13 => {==}, _ => _ => Unit{}, _ => _ => Unit{})
    case 3n:
      top(s6 => Adds(Bk.Book.read.min(s6), Stack.bytes(s6)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x14 => s14 => top(s6 => Adds(Bk.Book.read.min(Con{Bk.Item.term{x14}, s6}), Stack.bytes(Con{Bk.Item.term{x14}, s6})), s14, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x23 => s23 => {==}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
    case 4n:
      top(s7 => Adds(Bk.Book.read.all(s7), Stack.bytes(s7)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x15 => s15 => top(s7 => Adds(Bk.Book.read.all(Con{Bk.Item.term{x15}, s7}), Stack.bytes(Con{Bk.Item.term{x15}, s7})), s15, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x24 => s24 => top(s7 => Adds(Bk.Book.read.all(Con{Bk.Item.term{x15}, Con{Bk.Item.term{x24}, s7}}), Stack.bytes(Con{Bk.Item.term{x15}, Con{Bk.Item.term{x24}, s7}})), s24, Unit{}, x32 => s32 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
    case 5n:
      top(s8 => Adds(Bk.Book.read.lam(s8), Stack.bytes(s8)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x16 => s16 => top(s8 => Adds(Bk.Book.read.lam(Con{Bk.Item.term{x16}, s8}), Stack.bytes(Con{Bk.Item.term{x16}, s8})), s16, Unit{}, x25 => s25 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
    case 6n:
      top(s9 => Adds(Bk.Book.read.app(s9), Stack.bytes(s9)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x17 => s17 => top(s9 => Adds(Bk.Book.read.app(Con{Bk.Item.term{x17}, s9}), Stack.bytes(Con{Bk.Item.term{x17}, s9})), s17, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x26 => s26 => top(s9 => Adds(Bk.Book.read.app(Con{Bk.Item.term{x17}, Con{Bk.Item.term{x26}, s9}}), Stack.bytes(Con{Bk.Item.term{x17}, Con{Bk.Item.term{x26}, s9}})), s26, Unit{}, x33 => s33 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
    case 7n:
      top(s10 => Adds(Bk.Book.read.sig(s10), Stack.bytes(s10)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x18 => s18 => top(s10 => Adds(Bk.Book.read.sig(Con{Bk.Item.term{x18}, s10}), Stack.bytes(Con{Bk.Item.term{x18}, s10})), s18, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x27 => s27 => top(s10 => Adds(Bk.Book.read.sig(Con{Bk.Item.term{x18}, Con{Bk.Item.term{x27}, s10}}), Stack.bytes(Con{Bk.Item.term{x18}, Con{Bk.Item.term{x27}, s10}})), s27, Unit{}, x34 => s34 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{})
    case 8n+p:
      token24.adds(p, st)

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
      top(s => Adds(Bk.Book.read.succ(s), Stack.bytes(s)), st, Unit{}, _ => _ => Unit{}, x1 => s1 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})
    case 5n:
      {==}
    case 6n:
      top(s2 => Adds(Bk.Book.read.byte(s2, b), Stack.bytes(s2)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x12 => s12 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})
    case 7n:
      {==}
    case 8n+p:
      match p:
        case 0n:
          top(s8 => Adds(Bk.Book.read.names(s8), Stack.bytes(s8)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x16 => s16 => top(s8 => Adds(Bk.Book.read.names(Con{Bk.Item.name{x16}, s8}), Stack.bytes(Con{Bk.Item.name{x16}, s8})), s16, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x2 => s24 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})
        case 1n:
          {==}
        case 2n:
          {==}
        case 3n:
          {==}
        case 4n:
          top(s3 => Adds(Bk.Book.read.defs(s3), Stack.bytes(s3)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x122 => s122 => top(s3 => Adds(Bk.Book.read.defs(Con{Bk.Item.def{x122}, s3}), Stack.bytes(Con{Bk.Item.def{x122}, s3})), s122, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x22 => s22 => {==}), _ => _ => Unit{})
        case 5n:
          top(s5 => Adds(Bk.Book.read.def(s5), Stack.bytes(s5)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x13 => s13 => top(s5 => Adds(Bk.Book.read.def(Con{Bk.Item.bool{x13}, s5}), Stack.bytes(Con{Bk.Item.bool{x13}, s5})), s13, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x23 => s23 => top(s5 => Adds(Bk.Book.read.def(Con{Bk.Item.bool{x13}, Con{Bk.Item.term{x23}, s5}}), Stack.bytes(Con{Bk.Item.bool{x13}, Con{Bk.Item.term{x23}, s5}})), s23, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x3 => s32 => top(s5 => Adds(Bk.Book.read.def(Con{Bk.Item.bool{x13}, Con{Bk.Item.term{x23}, Con{Bk.Item.term{x3}, s5}}}), Stack.bytes(Con{Bk.Item.bool{x13}, Con{Bk.Item.term{x23}, Con{Bk.Item.term{x3}, s5}}})), s32, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x4 => s4 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}), _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})
        case 6n:
          top(s6 => Adds(Bk.Book.read.var(s6), Stack.bytes(s6)), st, Unit{}, _ => _ => Unit{}, x14 => s14 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})
        case 7n:
          top(s7 => Adds(Bk.Book.read.ref(s7), Stack.bytes(s7)), st, Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, x15 => s15 => {==}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{}, _ => _ => Unit{})
        case 8n+p2:
          token16.adds(p2, st)

# The reading
# -----------

def Read.bytes(st: Maybe<List<&2, Bk.Item>>) -> Nat:
  match st:
    case Some{s}:
      Stack.bytes(s)
    case None{}:
      0n

def none.no(-G: Type, -ds: List<&2, Bk.Def>, e: {None{} == Some{ds} : Maybe<List<&2, Bk.Def>>}) -> G:
  K.ff(G, Equal.cong(Maybe<List<&2, Bk.Def>>, Bool, r => {\{Some: _ => True{}; \{None: False{}; \{}}} : @r2: Maybe<List<&2, Bk.Def>> -> Bool}(r), None{}, Some{ds}, e))

# after a token that is wrong, nothing is read
def go.none(xs: List<&2, Word(8n)>, -G: Type, -ds: List<&2, Bk.Def>, e: {Bk.Book.read.go(xs, None{}) == Some{ds} : Maybe<List<&2, Bk.Def>>}) -> G:
  match xs:
    case Nil{}:
      none.no(G, ds, e)
    case Con{_, Nil{}}:
      none.no(G, ds, e)
    case Con{_, Con{_, rest}}:
      go.none(rest, G, ds, e)

# r: what the token after the w bytes gives. l: how many bytes come after it
def next.took(r: Maybe<List<&2, Bk.Item>>, +l: Nat, +w: Nat, -d: Nat, a: Adds(r, w), h: {Nat.add(l, Read.bytes(r)) == d : Nat}, no: @e: {r == None{} : Maybe<List<&2, Bk.Item>>} -> {2n+Nat.add(l, w) == d : Nat}) -> {2n+Nat.add(l, w) == d : Nat}:
  match r:
    case None{}:
      no({==})
    case Some{+s}:
      Equal.trans(Nat, 2n+Nat.add(l, w), Nat.add(l, 2n+w), d, L.eq([l, w], [], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, {==}),
        (%Equal.sym(Nat, 2n+w, Stack.bytes(s), a) : {Nat.add(l, _) == d : Nat}; h))

# the bytes that come, and those that the stack took, are those of the book
def go.took(xs: List<&2, Word(8n)>, st: Maybe<List<&2, Bk.Item>>, +ds: List<&2, Bk.Def>, +e: {Bk.Book.read.go(xs, st) == Some{ds} : Maybe<List<&2, Bk.Def>>}) -> {Nat.add(List.length(&2, Word(8n), xs), Read.bytes(st)) == Defs.bytes(ds, 0n) : Nat}:
  match xs:
    case Nil{}:
      match st:
        case Some{s4}:
          top(s3 => @e3: {Bk.Book.read.done(Some{s3}) == Some{ds} : Maybe<List<&2, Bk.Def>>} -> {Stack.bytes(s3) == Defs.bytes(ds, 0n) : Nat}, s4, e3 => none.no({0n == Defs.bytes(ds, 0n) : Nat}, ds, e3), x => s3 => e3 => none.no({Stack.bytes(Con{Bk.Item.quan{x}, s3}) == Defs.bytes(ds, 0n) : Nat}, ds, e3), x => s3 => e3 => none.no({Stack.bytes(Con{Bk.Item.nat{x}, s3}) == Defs.bytes(ds, 0n) : Nat}, ds, e3), x => s3 => e3 => none.no({Stack.bytes(Con{Bk.Item.name{x}, s3}) == Defs.bytes(ds, 0n) : Nat}, ds, e3), x => s3 => e3 => none.no({Stack.bytes(Con{Bk.Item.names{x}, s3}) == Defs.bytes(ds, 0n) : Nat}, ds, e3), x => s3 => e3 => none.no({Stack.bytes(Con{Bk.Item.bool{x}, s3}) == Defs.bytes(ds, 0n) : Nat}, ds, e3), x => s3 => e3 => none.no({Stack.bytes(Con{Bk.Item.term{x}, s3}) == Defs.bytes(ds, 0n) : Nat}, ds, e3), x => s3 => e3 => none.no({Stack.bytes(Con{Bk.Item.def{x}, s3}) == Defs.bytes(ds, 0n) : Nat}, ds, e3), +x => s3 => e3 => {\{Nil: e2 => Equal.cong(Maybe<List<&2, Bk.Def>>, Nat, r => Defs.bytes({\{Some: ds2 => ds2; \{None: Nil{}; \{}}} : @r2: Maybe<List<&2, Bk.Def>> -> List<&2, Bk.Def>}(r), 0n), Some{x}, Some{ds}, e2); \{Con: +i => +s2 => e2 => none.no({Defs.bytes(x, Stack.bytes(Con{i, s2})) == Defs.bytes(ds, 0n) : Nat}, ds, e2); \{}}} : @rest2: List<&2, Bk.Item> -> @e2: {Bk.Book.read.done(Some{Con{Bk.Item.defs{x}, rest2}}) == Some{ds} : Maybe<List<&2, Bk.Def>>} -> {Defs.bytes(x, Stack.bytes(rest2)) == Defs.bytes(ds, 0n) : Nat}}(s3, e3))(e)
        case None{}:
          none.no({0n == Defs.bytes(ds, 0n) : Nat}, ds, e)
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
