# The compiler with its own parser
# ================================
#
# main takes the source files of a program (Front/Load/impl.bend says how) after one byte, the command:
#
#   M   the WASM module of the program: our solver finds each def of its book, and our compiler compiles that book
#   B   the bytes of the same book, as the Lean writer writes them (README 2.3), after the same answer of the solver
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
import ./Front/Emit/state.bend as S
import ./Front/Emit/laws.bend as La
import ./Front/Emit/impl.bend as E

# "Error: ", and then r
def Error.of(r: X.Bytes) -> X.Bytes:
  X.Bytes.cat(X.Bytes.of("Error: "), r)

# the largest store that the solver may take has 2^26 terms
def Store.most() -> U32:
  26

# the name of the first def of ds whose mark is not 1
def Marks.first(ds: List<&2, Bk.Def>, bs: X.Bytes) -> X.Bytes:
  match ds bs:
    case Con{Bk.Def{k, _, _, _}, r} Con{b, s}:
      Bool.pick(X.Bytes, U32.is_eq(Sd.Byte.to_u32(b), 49), Marks.first(r, s), k)
    case _ _:
      X.Bytes.of("a def")

# the solver has to find each def of the book ds, or there is no result
def Module.if(found: Bool, module: Bool, +ds: List<&2, Bk.Def>, p: X.Bytes) -> X.Bytes:
  match found module:
    case True{} True{}:
      C.Compiler.compile(p)
    case True{} False{}:
      p
    case False{} _:
      +e = U32.max(Fa.Defs.log(ds), 16)
      Error.of(X.Bytes.cat(Marks.first(ds, Fa.Book.marks(e, e, ds, 0, U32.from_nat(List.length(&2, Bk.Def, ds)))),
        X.Bytes.of(": expected a def that the solver finds")))

def Module.read(ds: Maybe<List<&2, Bk.Def>>, module: Bool, p: X.Bytes) -> X.Bytes:
  match ds:
    case Some{+ds}:
      Module.if(Fa.Defs.try(Store.most, Fa.Defs.log(ds), ds, 0n, List.length(&2, Bk.Def, ds)), module, ds, p)
    case None{}:
      Error.of(X.Bytes.of("the bytes of the book are no book"))

# what the command asks of the book with the bytes p
def Module.of(module: Bool, +p: X.Bytes) -> X.Bytes:
  Module.read(Bk.Book.read(p), module, p)

def Program.end(r: S.Out<X.Bytes>, module: Bool) -> X.Bytes:
  match r:
    case S.Got{_, p}:
      Module.of(module, p)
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
      Program.end(S.C.bind(Unit, X.Bytes, La.Book.laws(), u => E.Book.emit())(S.St.first(P.World.book(w), P.World.names(w))), module)

def main(p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match p:
    case Nil{}:
      Error.of(X.Bytes.of("no command"))
    case Con{b, r}:
      Program.of(L.Load.bundle(r), U32.is_eq(Sd.Byte.to_u32(b), 77))
