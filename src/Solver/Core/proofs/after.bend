import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as C
import ../laws.bend as L

# The core after one more command
# ===============================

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

# A byte
# ------

def one_some(b: Maybe<&2, Word(8n)>, h: {Sd.Byte.is_eq(L.Byte.or(b), Sd.Byte.from_u32(49)) == True{} : Bool}) -> {b == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}:
  match b:
    case None{}:
      K.ff({None{} == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}, h)
    case Some{x}:
      Equal.cong(Word(8n), Maybe<&2, Word(8n)>, y => Some{y}, x, Sd.Byte.from_u32(49), Np.word.eq(8n, x, Sd.Byte.from_u32(49), h))
