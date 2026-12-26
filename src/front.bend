# The compiler with its own parser
# ================================
#
# main takes the source files of a program (Front/Load/impl.bend says how) after one byte, the command:
#
#   M   the WASM module of the program: its source is checked, our solver finds each def of its book, and our
#       compiler compiles that book
#   B   the bytes of the book alone, as the Lean writer writes them (README 2.3), and the solver is not asked
#
# When the program is refused, the result is a text that begins with "Error: ". No module and no book begins
# so. A place in it is the path of a file, and how many bytes are before the place.

import Base
import ./Shared/shared.bend as Sd
import ./Book/impl.bend as Bk
import ./Compiler/impl.bend as C
import ./Compiler/Facts/impl.bend as Fa
import ./Front/Text/impl.bend as X
import ./Front/Parse/state.bend as P
import ./Front/Load/impl.bend as L
import ./Front/Check/state.bend as S
import ./Front/Check/book.bend as B
import ./Front/Emit/impl.bend as E

# "Error: ", and then r
def Error.of(r: X.Bytes) -> X.Bytes:
  X.Bytes.cat(X.Bytes.of("Error: "), r)

# the largest store that the solver may take has 2^26 terms
def Store.most() -> U32:
  26

# the solver has to find each def of the book ds, or there is no module
def Module.if(found: Bool, p: X.Bytes) -> X.Bytes:
  match found:
    case True{}:
      C.Compiler.compile(p)
    case False{}:
      Error.of(X.Bytes.of("the solver does not find each def of the program's book"))

def Module.read(ds: Maybe<List<&2, Bk.Def>>, p: X.Bytes) -> X.Bytes:
  match ds:
    case Some{+ds}:
      Module.if(Fa.Defs.try(Store.most, Fa.Defs.log(ds), ds, 0n, List.length(&2, Bk.Def, ds)), p)
    case None{}:
      Error.of(X.Bytes.of("the bytes of the book are no book"))

# the module of the book with the bytes p
def Module.of(+p: X.Bytes) -> X.Bytes:
  Module.read(Bk.Book.read(p), p)

def Book.then(module: Bool, p: X.Bytes) -> X.Bytes:
  match module:
    case True{}:
      Module.of(p)
    case False{}:
      p

def Program.end(r: S.Out<X.Bytes>, module: Bool) -> X.Bytes:
  match r:
    case S.Got{_, p}:
      Book.then(module, p)
    case S.Exc{s, S.Exn.bad{k, why}}:
      Error.of(X.Bytes.cat(X.Names.text(S.St.names(s), k), X.Bytes.cat(X.Bytes.of(": expected "), X.Bytes.of(why))))
    case S.Exc{_, S.Exn.out{_, why}}:
      Error.of(X.Bytes.cat(X.Bytes.of("the kernel cannot say this program: "), X.Bytes.of(why)))
    case S.Exc{_, _}:
      Error.of(X.Bytes.of("a circle of defs"))

def Program.of(r: L.Res, module: Bool) -> X.Bytes:
  match r:
    case L.Res.bad{path, at, why}:
      Error.of(X.Bytes.cat(path, X.Bytes.cat(X.Bytes.of(":"), X.Bytes.cat(X.Bytes.num(at), X.Bytes.cat(X.Bytes.of(": expected "), why)))))
    case L.Res.ok{+l}:
      +w = L.Load.world(l)
      Program.end(S.C.bind(Unit, X.Bytes, B.Book.check(), u => E.Book.emit())(B.St.first(P.World.book(w), P.World.names(w))), module)

def main(p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match p:
    case Nil{}:
      Error.of(X.Bytes.of("no command"))
    case Con{b, r}:
      Program.of(L.Load.bundle(r), U32.is_eq(Sd.Byte.to_u32(b), 77))
