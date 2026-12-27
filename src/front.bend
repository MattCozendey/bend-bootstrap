# The compiler with its own parser
# ================================
#
# main takes the source files of a program (Front/Load/impl.bend says how) after one byte, the command:
#
#   M   the WASM module of the program: our solver finds each def of its book, and our compiler compiles that book
#   B   the bytes of the same book, as the Lean writer writes them (README 2.3), after the same answer of the solver
#
# A foreign def has no body in Bend, and neither have Base's operations of F32 and of Array.atomic. In a book for B such a def
# goes out as a term of its type that does nothing. For M, some of Base's have a body: an effect asks the host
# (Front/Host/impl.bend), and a main that is an IO becomes a session (README 1.3); an operation of F32 computes
# (Front/Host/float.bend, README 5.3), and so does one of Array.atomic (Front/Host/atomic.bend, README 5.5). A program whose main runs
# another one has no module, and neither has one with a main that no host can run.
#
# Front/Gate/impl.bend goes from the book to the result, and Front/Gate/spec.bend has its law.
#
# When the program is refused, the result is a text that begins with "Error: ". No module and no book begins
# so. A place in it is the path of a file, and how many bytes are before the place.

import Base
import ./Shared/shared.bend as Sd
import ./Front/Text/impl.bend as X
import ./Front/Parse/state.bend as P
import ./Front/Load/impl.bend as L
import ./Front/Emit/kernel.bend as Kr
import ./Front/Emit/state.bend as S
import ./Front/Emit/laws.bend as La
import ./Front/Emit/solve.bend as Q
import ./Front/Emit/impl.bend as E
import ./Front/Gate/impl.bend as G

def Written.of(r: S.Out<List<&2, Kr.Def>>) -> G.Written:
  match r:
    case S.Got{S.Run{s, _}, ds}:
      G.Written.book{Kr.Defs.book(ds, S.St.names(s), Nil{})}
    case S.Exc{S.Run{s, _}, S.Exn.bad{k, why}}:
      G.Written.refused{X.Bytes.cat(X.Names.text(S.St.names(s), k), X.Bytes.cat(X.Bytes.of(": expected "), X.Bytes.of(why)))}
    case S.Exc{_, S.Exn.out{_, why}}:
      G.Written.refused{X.Bytes.cat(X.Bytes.of("the kernel cannot say this program: "), X.Bytes.of(why))}
    case S.Exc{S.Run{s, _}, S.Exn.model{k}}:
      G.Written.refused{X.Bytes.cat(X.Bytes.of("the kernel cannot say this program: no term was found for the type of "), X.Names.text(S.St.names(s), k))}
    case S.Exc{_, _}:
      G.Written.refused{X.Bytes.of("a circle of defs")}

# the book of the program that was read, for a module or not
def Program.write(r: L.Res, module: Bool) -> G.Written:
  match r:
    case L.Res.bad{path, at, why}:
      G.Written.refused{X.Bytes.cat(path, X.Bytes.cat(X.Bytes.of(":"), X.Bytes.cat(X.Bytes.num(at), X.Bytes.cat(X.Bytes.of(": expected "), why))))}
    case L.Res.ok{+l}:
      +w = L.Load.program(l)
      Written.of(S.C.bind(Unit, List<&2, Kr.Def>, La.Book.laws(), u => do S.C<List<&2, Kr.Def>>:
        +ds : List<&2, Kr.Def> <- E.Book.emit()
        S.C.if(Unit, module, u => S.C.bind(Unit, Unit, La.Book.no_bare(ds), u => La.Book.runs()), u => S.C.pure(Unit, Unit{}))
        return ds)(S.Run{S.St.first(P.World.book(w), P.World.names(w)), Q.Ses.first}))

# what the command c, and then the files of a program, ask for: the front end of Gate/spec.bend's law
def Front.write(c: Word(8n), files: List<&2, Word(8n)>) -> G.Written:
  Program.write(L.Load.bundle(files), U32.is_eq(Sd.Byte.to_u32(c), 77))

def main(p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match p:
    case Nil{}:
      G.Gate.main(files => G.Written.refused{files}, Nil{})
    case Con{+c, files}:
      G.Gate.main(files => Front.write(c, files), Con{c, files})
