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
# A session that got the book ds, and what one more letter of it shows.

def one_some(b: Maybe<&2, Word(8n)>, h: {V.Byte.is_one(b) == True{} : Bool}) -> {b == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}:
  match b:
    case None{}:
      K.ff({None{} == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}, h)
    case Some{x}:
      Equal.cong(Word(8n), Maybe<&2, Word(8n)>, y => Some{y}, x, Sd.Byte.from_u32(49), Np.word.eq(8n, x, Sd.Byte.from_u32(49), h))

# One more command
# ----------------

def after_snoc(cs: List<&2, List<&2, Word(8n)>>, -x: List<&2, Word(8n)>, -c: C.Core) ->
  {L.Core.after(List.append(&2, List<&2, Word(8n)>, cs, [x]), c) == L.Reply.core(C.Core.run(x, L.Core.after(cs, c))) : C.Core}:
  match cs:
    case Nil{}:
      {==}
    case Con{y, rest}:
      after_snoc(rest, x, L.Reply.core(C.Core.run(y, c)))

def book_snoc(cs: List<&2, List<&2, Word(8n)>>, -from: U32, -count: U32, -bs: List<&2, Word(8n)>) ->
  {L.Commands.book(List.append(&2, List<&2, Word(8n)>, cs, [L.Command.ask(from, count)]), bs) == L.Commands.book(cs, bs) : List<&2, Word(8n)>}:
  match cs:
    case Nil{}:
      {==}
    case Con{y, rest}:
      book_snoc(rest, from, count, L.Command.book(y, bs))

def Reads(-ds: List<&2, Bk.Def>, -cs: List<&2, List<&2, Word(8n)>>) -> Data:
  {Bk.Book.read(L.Commands.book(cs, Nil{})) == Some{ds} : Maybe<List<&2, Bk.Def>>}

def reads_snoc(-ds: List<&2, Bk.Def>, +cs: List<&2, List<&2, Word(8n)>>, -from: U32, -count: U32, h: Reads(ds, cs)) ->
  Reads(ds, List.append(&2, List<&2, Word(8n)>, cs, [L.Command.ask(from, count)])):
  %Equal.sym(List<&2, Word(8n)>, L.Commands.book(List.append(&2, List<&2, Word(8n)>, cs, [L.Command.ask(from, count)]), Nil{}), L.Commands.book(cs, Nil{}), book_snoc(cs, from, count, Nil{})) :
    {Bk.Book.read(_) == Some{ds} : Maybe<List<&2, Bk.Def>>}
  h

# All defs
# --------

def Ask(+i: Nat) -> List<&2, Word(8n)>:
  L.Command.ask(U32.from_nat(i), 1)

# the core after the commands cs, which stays a name here: a check must not run it
def Is.after(-c: C.Core, -cs: List<&2, List<&2, Word(8n)>>) -> Data:
  {c == L.Core.after(cs, C.Core.first()) : C.Core}

def after_next(+cs: List<&2, List<&2, Word(8n)>>, -x: List<&2, Word(8n)>, -c: C.Core, ec: Is.after(c, cs)) ->
  Is.after(L.Reply.core(C.Core.run(x, c)), List.append(&2, List<&2, Word(8n)>, cs, [x])):
  Equal.trans(C.Core, L.Reply.core(C.Core.run(x, c)), L.Reply.core(C.Core.run(x, L.Core.after(cs, C.Core.first()))),
    L.Core.after(List.append(&2, List<&2, Word(8n)>, cs, [x]), C.Core.first()),
    Equal.cong(C.Core, C.Core, d => L.Reply.core(C.Core.run(x, d)), c, L.Core.after(cs, C.Core.first()), ec),
    Equal.sym(C.Core, L.Core.after(List.append(&2, List<&2, Word(8n)>, cs, [x]), C.Core.first()),
      L.Reply.core(C.Core.run(x, L.Core.after(cs, C.Core.first()))), after_snoc(cs, x, C.Core.first())))

def one_at(+i: Nat, d: C.Core, -c: C.Core, ec: {c == d : C.Core}, one: {V.Byte.is_one(L.Bytes.at(L.Reply.bytes(C.Core.run(Ask(i), c)), 12n)) == True{} : Bool}) ->
  {L.Bytes.at(L.Reply.bytes(C.Core.run(Ask(i), d)), 12n) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}:
  one_some(L.Bytes.at(L.Reply.bytes(C.Core.run(Ask(i), d)), 12n),
    (%ec : {V.Byte.is_one(L.Bytes.at(L.Reply.bytes(C.Core.run(Ask(i), _)), 12n)) == True{} : Bool}
    one))

def found_of(-ds: List<&2, Bk.Def>, +i: Nat, +cs: List<&2, List<&2, Word(8n)>>, -c: C.Core, ec: Is.after(c, cs), read: Reads(ds, cs),
  fits: {V.Index.fits(i) == True{} : Bool}, one: {V.Byte.is_one(L.Bytes.at(L.Reply.bytes(C.Core.run(Ask(i), c)), 12n)) == True{} : Bool}) -> L.Found<ds, i>:
  L.Found{
    cs, U32.from_nat(i), 1, 0n, read, K.eq.nat(i, U32.to_nat(U32.add(U32.from_nat(i), U32.from_nat(0n))), fits),
    one_at(i, L.Core.after(cs, C.Core.first()), c, ec, one)}

# the letter of the core at the byte 12 of its reply to a question for one def
def said_at(+i: Nat, d: C.Core, -c: C.Core, ec: {c == d : C.Core}, -b: Word(8n), one: {L.Bytes.at(L.Reply.bytes(C.Core.run(Ask(i), c)), 12n) == Some{b} : Maybe<&2, Word(8n)>}) ->
  {L.Bytes.at(L.Reply.bytes(C.Core.run(Ask(i), d)), 12n) == Some{b} : Maybe<&2, Word(8n)>}:
  %ec : {L.Bytes.at(L.Reply.bytes(C.Core.run(Ask(i), _)), 12n) == Some{b} : Maybe<&2, Word(8n)>}
  one

def told_of(-ds: List<&2, Bk.Def>, +i: Nat, +cs: List<&2, List<&2, Word(8n)>>, -c: C.Core, ec: Is.after(c, cs), read: Reads(ds, cs), fits: {V.Index.fits(i) == True{} : Bool},
  -b: Word(8n), one: {L.Bytes.at(L.Reply.bytes(C.Core.run(Ask(i), c)), 12n) == Some{b} : Maybe<&2, Word(8n)>}) -> Sl.Told<ds, i, b>:
  Sl.Told{
    cs, U32.from_nat(i), 1, 0n, read, K.eq.nat(i, U32.to_nat(U32.add(U32.from_nat(i), U32.from_nat(0n))), fits),
    said_at(i, L.Core.after(cs, C.Core.first()), c, ec, b, one)}

# the book, and the core that got it
# --------------------------------

def size_book(big: Bool, -bs: List<&2, Word(8n)>) -> {L.Command.book(V.Size.command(big), bs) == Nil{} : List<&2, Word(8n)>}:
  match big:
    case True{}:
      {==}
    case False{}:
      {==}

def commands_book(+bs: List<&2, Word(8n)>) -> {L.Commands.book(V.Book.commands(bs), Nil{}) == bs : List<&2, Word(8n)>}:
  Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => List.append(&2, Word(8n), xs, bs),
    L.Command.book(V.Size.command(U32.is_gt(U32.from_nat(List.length(&2, Word(8n), bs)), 16777216)), Nil{}), Nil{},
    size_book(U32.is_gt(U32.from_nat(List.length(&2, Word(8n), bs)), 16777216), Nil{}))

def commands_read(+ds: List<&2, Bk.Def>) -> Reads(ds, V.Book.commands(W.Write.book(ds))):
  %Equal.sym(List<&2, Word(8n)>, L.Commands.book(V.Book.commands(W.Write.book(ds)), Nil{}), W.Write.book(ds), commands_book(W.Write.book(ds))) :
    {Bk.Book.read(_) == Some{ds} : Maybe<List<&2, Bk.Def>>}
  Wp.read_write(ds)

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
