import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/impl.bend as C
import ../../Compiler/Build/impl.bend as Bd
import ../../Compiler/Facts/impl.bend as Fa
import ../../Solver/Core/write.bend as Wr
import ../Text/impl.bend as X
import ./size.bend as Z

# Gate
# ====
#
# The one way from what a front end writes to a result: our solver has to find each def of the book first.

# what a front end makes of the source files of a program
type Written is Data:
  # the defs of a book
  Written.book{ds: List<&2, Bk.Def>}
  Written.refused{why: List<&2, Word(8n)>}

# "Error: ", and then r
def Error.of(r: X.Bytes) -> X.Bytes:
  X.Bytes.cat(X.Bytes.of("Error: "), r)

# The solver
# ----------

# the largest store that the solver may take has 2^26 terms
def Store.most() -> U32:
  26

def Book.is_found(+ds: List<&2, Bk.Def>) -> Bool:
  +n = List.length(&2, Bk.Def, ds)
  # the question has its numbers as U32
  Fa.And.then(Nat.is_eq(U32.to_nat(U32.from_nat(n)), n), u => Fa.Defs.try(Store.most, Fa.Defs.log(ds), ds, 0n, n))

# the name of the first def of ds whose mark is not 1
def Marks.first(ds: List<&2, Bk.Def>, bs: X.Bytes) -> X.Bytes:
  match ds bs:
    case Con{Bk.Def{k, _, _, _}, r} Con{b, s}:
      Bool.pick(X.Bytes, U32.is_eq(Sd.Byte.to_u32(b), 49), Marks.first(r, s), k)
    case _ _:
      X.Bytes.of("a def")

# The result
# ----------

# what C.Compiler.compile gives for the bytes of the book ds, which nobody writes
def Module.build(+ds: List<&2, Bk.Def>) -> X.Bytes:
  Bd.Bytes.build.of(Bd.Own{}, Z.Size.is_under(ds, 67108864), C.Compiler.fuel(), Some{ds})

def Module.if(found: Bool, module: Bool, +ds: List<&2, Bk.Def>) -> X.Bytes:
  match found module:
    case True{} True{}:
      Module.build(ds)
    case True{} False{}:
      Wr.Write.book(ds)
    case False{} _:
      +e = U32.max(Fa.Defs.log(ds), 16)
      Error.of(X.Bytes.cat(Marks.first(ds, Fa.Book.marks(e, e, ds, 0, U32.from_nat(List.length(&2, Bk.Def, ds)))),
        X.Bytes.of(": expected a def that the solver finds")))

def Module.of(w: Written, module: Bool) -> X.Bytes:
  match w:
    case Written.book{+ds}:
      Module.if(Book.is_found(ds), module, ds)
    case Written.refused{why}:
      Error.of(why)

# the program with the front end write. p: the command, one byte, and then the source files
#
#   M   the WASM module of the program
#   any other byte   the bytes of its book
def Gate.main(write: List<&2, Word(8n)> -> Written, p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match p:
    case Nil{}:
      Error.of(X.Bytes.of("no command"))
    case Con{b, r}:
      Module.of(write(r), U32.is_eq(Sd.Byte.to_u32(b), 77))
