import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/impl.bend as C
import ../../Solver/spec.bend as D
import ../../Solver/Core/laws.bend as La
import ../Text/impl.bend as X
import ./impl.bend as G

# Gate: its law
# =============
#
# The kernel has no syntax of a source, so no law can say that a front end reads a source right. This one holds for
# each front end, right or wrong.

# whether bs begins with the bytes as
def Bytes.begin(as: List<&2, Word(8n)>, bs: List<&2, Word(8n)>) -> Bool:
  match as bs:
    case Nil{} _:
      True{}
    case Con{_, _} Nil{}:
      False{}
    case Con{a, r} Con{b, s}:
      Bool.and(U32.is_eq(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), Bytes.begin(r, s))

# the command that asks for the module of the program with these source files
def Command.module(files: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(77), files}

# LAW, a module comes from a good book: whatever the front end write is, when the program answers m and that is no error,
# then write gave the defs ds of a book for these files, each of them is well typed and live, and no name is there twice.
# And there are bytes p that our reader reads as ds, such that m is what our compiler gives for p
law a_module_comes_from_a_good_book:
  for write: List<&2, Word(8n)> -> G.Written
  for +files: List<&2, Word(8n)>
  for +m: List<&2, Word(8n)>
  for e: {G.Gate.main(write, Command.module(files)) == m : List<&2, Word(8n)>}
  for no: {Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}
  exs p: List<&2, Word(8n)>
  exs ds: List<&2, Bk.Def>
  {write(files) == G.Written.book{ds} : G.Written} &
    {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>} &
    D.Defs.Good(ds, 0n, ds) &
    La.Defs.Distinct(ds) &
    {m == C.Compiler.compile(p) : List<&2, Word(8n)>}
