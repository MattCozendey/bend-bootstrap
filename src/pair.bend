# pair: from a book to the programs of its pair
# =============================================
#
# main takes the bytes of a book that a module can run (tools/compile.ts), and gives those of main on WASM, of its helper on WASM
# and of its helper on SPIR-V, each after its size. It gives nothing when the book has no pair. Targets/Pair/make.bend makes them.

import Base
import ./Shared/wire.bend as Wi
import ./Book/impl.bend as Bk
import ./Compiler/Flow/spec.bend as Fs
import ./Compiler/Build/impl.bend as Bd
import ./Targets/shared/target.bend as T
import ./Targets/Wasm/impl.bend as C
import ./Targets/Pair/make.bend as Mk

def Part.write(+w: T.Bytes(), r: T.Bytes()) -> T.Bytes():
  Wi.Put.u32(U32.from_nat(List.length(&2, Word(8n), w)), List.append(&2, Word(8n), w, r))

def Files.write(a: Maybe<&2, T.Bytes()>, b: Maybe<&2, T.Bytes()>, c: Maybe<&2, T.Bytes()>) -> T.Bytes():
  match a b c:
    case Some{x} Some{y} Some{z}:
      Part.write(x, Part.write(y, Part.write(z, Nil{})))
    case _ _ _:
      Nil{}

def Prog.files(+p: Fs.Prog) -> T.Bytes():
  Files.write(Mk.Wasm.main(p), Mk.Wasm.helper(p), Mk.Spirv.helper(p))

# few: whether a module has the memory for the book
def Book.files(few: Bool, ds: Maybe<List<&2, Bk.Def>>) -> T.Bytes():
  match few ds:
    case True{} Some{x}:
      Prog.files(Mk.Book.prog(C.Compiler.fuel(), x))
    case _ _:
      Nil{}

def main(+i: T.Bytes()) -> T.Bytes():
  Book.files(Bd.Bytes.are_few(i, 0), Bk.Book.read(i))
