# The compiler with the swaps of %fast (src/Compiler/Fast), as a program: the bytes of a book in,
# the bytes of its module out. Not the compiler of README 2.5: a book that it swaps may need more
# memory than Program.need asks, until a run that runs out of memory runs the plain book again
import Base
import ../../src/Book/impl.bend as Bk
import ../../src/Compiler/impl.bend as C
import ../../src/Compiler/Build/impl.bend as Bd
import ../../src/Compiler/Native/impl.bend as Nt
import ../../src/Compiler/Fast/impl.bend as Fs

def build(+o: Bd.Own, few: Bool, n: Nat, ds: Maybe<List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
  match few ds:
    case False{} _:
      Bd.Status.module(Bd.Own.runtime(o), Nt.Status.memory())
    case True{} None{}:
      Bd.Status.module(Bd.Own.runtime(o), Nt.Status.none())
    case True{} Some{+ds0}:
      Bd.Book.build(Bd.Own.runtime(o), n, Fs.Fast.book(ds0))

def main(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  build(Bd.Own{}, Bd.Bytes.are_few(p, 0), C.Compiler.fuel(), Bk.Book.read(p))
