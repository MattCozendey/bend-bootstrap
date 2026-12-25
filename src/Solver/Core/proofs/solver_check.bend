import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../../impl.bend as S
import ../../../Theory/impl.bend as Th
import ../impl.bend as C
import ../laws.bend as L
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../write.bend as W
import ../solver.bend as V
import ./write.bend as Wp

# What the core says of a part
# ===========================
#
# What the letters of the core's reply for all defs of a book show.

def one_some(+b: Word(8n), h: {V.Byte.is_one(b) == True{} : Bool}) -> {b == Sd.Byte.from_u32(49) : Word(8n)}:
  Np.word.eq(8n, b, Sd.Byte.from_u32(49), h)

def Reads(-ds: List<&2, Bk.Def>, -cs: List<&2, List<&2, Word(8n)>>) -> Data:
  {Bk.Book.read(L.Commands.book(cs, Nil{})) == Some{ds} : Maybe<List<&2, Bk.Def>>}

def at_drop(n: Nat, bs: List<&2, Word(8n)>, -j: Nat) -> {L.Bytes.at(bs, Nat.add(n, j)) == L.Bytes.at(V.Bytes.drop(n, bs), j) : Maybe<&2, Word(8n)>}:
  match n bs:
    case 0n _:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+m Con{_, rest}:
      at_drop(m, rest, j)

# the reply to the question for all defs
def Reply(n: Sl.Sizes, +ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  L.Reply.bytes(C.Core.run(L.Command.ask(0, U32.from_nat(List.length(&2, Bk.Def, ds))), L.Core.after(Sl.Commands.whole(n, ds), C.Core.first())))

# bs is the reply, which stays a name here: a check must not run the core
def Is.reply(-bs: List<&2, Word(8n)>, n: Sl.Sizes, +ds: List<&2, Bk.Def>) -> Data:
  {bs == Reply(n, ds) : List<&2, Word(8n)>}

# b is the letter at the index j
def Letter(+bs: List<&2, Word(8n)>, +j: Nat, +b: Word(8n)) -> Data:
  {L.Bytes.at(V.Bytes.drop(12n, bs), j) == Some{b} : Maybe<&2, Word(8n)>}

def letter(-n: Sl.Sizes, -ds: List<&2, Bk.Def>, +j: Nat, +bs: List<&2, Word(8n)>, -b: Word(8n), eb: Is.reply(bs, n, ds), said: Letter(bs, j, b)) ->
  {Sl.Letter(n, ds, j) == Some{b} : Maybe<&2, Word(8n)>}:
  %eb : {L.Bytes.at(_, Nat.add(12n, j)) == Some{b} : Maybe<&2, Word(8n)>}
  Equal.trans(Maybe<&2, Word(8n)>, L.Bytes.at(bs, Nat.add(12n, j)), L.Bytes.at(V.Bytes.drop(12n, bs), j), Some{b}, at_drop(12n, bs, j), said)

def told_of(+n: Sl.Sizes, +ds: List<&2, Bk.Def>, +j: Nat, +bs: List<&2, Word(8n)>, -b: Word(8n), read: Reads(ds, Sl.Commands.whole(n, ds)), eb: Is.reply(bs, n, ds),
  fits: {V.Index.fits(j) == True{} : Bool}, said: Letter(bs, j, b)) -> Sl.Told<ds, j, b>:
  Sl.Told{
    Sl.Commands.whole(n, ds), 0, U32.from_nat(List.length(&2, Bk.Def, ds)), j, read,
    K.eq.nat(j, U32.to_nat(U32.add(0, U32.from_nat(j))), fits), letter(n, ds, j, bs, b, eb, said)}

def found_of(+n: Sl.Sizes, +ds: List<&2, Bk.Def>, +j: Nat, +bs: List<&2, Word(8n)>, +b: Word(8n), read: Reads(ds, Sl.Commands.whole(n, ds)), eb: Is.reply(bs, n, ds),
  fits: {V.Index.fits(j) == True{} : Bool}, one: {V.Byte.is_one(b) == True{} : Bool}, said: Letter(bs, j, b)) -> L.Found<ds, j>:
  L.Found{
    Sl.Commands.whole(n, ds), 0, U32.from_nat(List.length(&2, Bk.Def, ds)), j, read,
    K.eq.nat(j, U32.to_nat(U32.add(0, U32.from_nat(j))), fits),
    (%one_some(b, one) : {Sl.Letter(n, ds, j) == Some{_} : Maybe<&2, Word(8n)>}
    letter(n, ds, j, bs, b, eb, said))}

# Parts of a book
# ===============

def keep_if(a: Bool, b: Bool, -d: Bk.Def, -xs: List<&2, Bk.Def>, -ys: List<&2, Bk.Def>, eb: {a == b : Bool}, e: {xs == ys : List<&2, Bk.Def>}) ->
  {D.Defs.keep.if(a, d, xs) == D.Defs.keep.if(b, d, ys) : List<&2, Bk.Def>}:
  %eb : {D.Defs.keep.if(a, d, xs) == D.Defs.keep.if(_, d, ys) : List<&2, Bk.Def>}
  %e : {D.Defs.keep.if(a, d, xs) == D.Defs.keep.if(a, d, _) : List<&2, Bk.Def>}
  {==}

def is_marked(m: Maybe<&2, Bool>) -> Bool:
  Maybe.is_some(&2, Bool, m)

def marks_put(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +s: Nm.Trie<Bool>, -r: Bool, ih: {Y.Marks.has(k, s) == r : Bool}, +e: {Sd.Name.is_eq(j, k) == b : Bool}) ->
  {Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{True{}}, s)) == Bool.or(b, r) : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Y.Marks.has(_, Nm.Trie.set(Bool, j, Some{True{}}, s)) == True{} : Bool}
      Equal.cong(Maybe<&2, Bool>, Bool, m => is_marked(m), Nm.Trie.get(Bool, j, Nm.Trie.set(Bool, j, Some{True{}}, s)), Some{True{}}, Np.get.same(Bool, j, Some{True{}}, s))
    case False{}:
      Equal.trans(Bool, Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{True{}}, s)), Y.Marks.has(k, s), r,
        Equal.cong(Maybe<&2, Bool>, Bool, m => is_marked(m), Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, j, Some{True{}}, s)), Nm.Trie.get(Bool, k, s),
          Np.get.other(Bool, k, j, Some{True{}}, s, Np.name.sym(j, k, e))), ih)

def marks_empty(+k: List<&2, Word(8n)>) -> {Y.Marks.has(k, Nm.Trie.empty{}) == False{} : Bool}:
  Np.to.get(Bool, m => {is_marked(m) == False{} : Bool}, k, Nm.Trie.empty{}, {==})

def marks(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> {Y.Marks.has(k, V.Marks.of(ks)) == Th.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}:
      marks_empty(k)
    case Con{+j, +rest}:
      marks_put(Sd.Name.is_eq(j, k), j, k, V.Marks.of(rest), Th.Names.has(rest, k), marks(rest, k), {==})

def part_keep(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> {V.Defs.part(ds, V.Marks.of(ks)) == D.Defs.keep(ds, ks) : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, T, v, o}, +rest}:
      keep_if(Y.Marks.has(k, V.Marks.of(ks)), Th.Names.has(ks, k), Bk.Def{k, T, v, o}, V.Defs.part(rest, V.Marks.of(ks)), D.Defs.keep(rest, ks), marks(ks, k), part_keep(rest, ks))
