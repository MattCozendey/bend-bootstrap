# The compiler with its own parser
# ================================
#
# main takes the source files of a program (Front/Load/impl.bend says how) after one byte, the command:
#
#   M   the WASM module of the program: our solver finds each def of the book of R, and our compiler compiles that book
#   S   the SPIR-V program of the program: same checks and host defs as M, compiled by Compiler/Spirv
#   B   the same book, with each name once (Front/Short/impl.bend), after the same answer of the solver
#   U   the book for a judge that checks each def itself (tools/verdict.ts), with no answer of the solver. It has the text that
#       `bend -o` gives: a type that the source wrote and the kernel does not need is left out. For M and B, the solver judges it
#   C   the same book as for U, as its compact bytes (Front/Short/compact.bend), which our solver's sessions read
#   R   the book of U, of only the defs that main needs and their parts (Front/Load/reach.bend)
#
# A foreign def has no body in Bend, and neither have Base's operations of F32 and of Array.atomic. In a book for B or U such a def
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
import ./Front/Emit/pack.bend as Pk
import ./Front/Emit/state.bend as S
import ./Front/Emit/laws.bend as La
import ./Front/Emit/solve.bend as Q
import ./Front/Emit/impl.bend as E
import ./Front/Short/ids.bend as Id
import ./Front/Short/compact.bend as Cp
import ./Front/Gate/impl.bend as G

def Written.ok(short: Bool, compact: Bool, ds: List<&2, Pk.Def>, +ns: X.Names) -> G.Written:
  match short compact:
    case True{} True{}:
      G.Written.short{Cp.Compact.book(Pk.Defs.unpack(ds), ns)}
    case True{} False{}:
      G.Written.short{Id.Ids.book_packed(ds, ns)}
    case False{} _:
      G.Written.book{Kr.Defs.book(Pk.Defs.unpack(ds), ns, Nil{})}

# short: the book goes out as its bytes with each name once, for the command U
def Written.of(r: S.Out<List<&2, Pk.Def>>, short: Bool, compact: Bool) -> G.Written:
  match r:
    case S.Got{S.Run{s, _}, ds}:
      Written.ok(short, compact, ds, S.St.names(s))
    case S.Exc{S.Run{s, _}, S.Exn.bad{k, why}}:
      G.Written.refused{X.Bytes.cat(X.Names.text(S.St.names(s), k), X.Bytes.cat(X.Bytes.of(": expected "), X.Bytes.of(why)))}
    case S.Exc{_, S.Exn.out{_, why}}:
      G.Written.refused{X.Bytes.cat(X.Bytes.of("the kernel cannot say this program: "), X.Bytes.of(why))}
    case S.Exc{S.Run{s, _}, S.Exn.model{k}}:
      G.Written.refused{X.Bytes.cat(X.Bytes.of("the kernel cannot say this program: no term was found for the type of "), X.Names.text(S.St.names(s), k))}
    case S.Exc{_, _}:
      G.Written.refused{X.Bytes.of("a circle of defs")}

# the book of the program that was read, for a module or not. said: whether each type that the source wrote is in it; without
# them, the book goes out as the bytes of the command U
def Program.write(r: L.Res, module: Bool, +said: Bool, compact: Bool) -> G.Written:
  match r:
    case L.Res.bad{path, at, why}:
      G.Written.refused{X.Bytes.cat(path, X.Bytes.cat(X.Bytes.of(":"), X.Bytes.cat(X.Bytes.num(at), X.Bytes.cat(X.Bytes.of(": expected "), why))))}
    case L.Res.ok{+l}:
      +w = L.Load.program(l)
      Written.of(S.C.bind(Unit, List<&2, Pk.Def>, La.Book.laws(), u => do S.C<List<&2, Pk.Def>>:
        +ds : List<&2, Pk.Def> <- E.Book.emit_packed()
        S.C.if(Unit, module, u => S.C.bind(Unit, Unit, La.Book.no_bare(Pk.Defs.unpack(ds)), u => La.Book.runs()), u => S.C.pure(Unit, Unit{}))
        return ds)(S.Run{S.St.first(P.World.book(w), P.World.names(w), said), Q.Ses.first}), Bool.not(said), compact)

# the declarations of the files: all of them, or for reach only those that main needs (Front/Load/reach.bend). A module
# needs only these
def Files.load(reach: Bool, files: List<&2, Word(8n)>) -> L.Res:
  match reach:
    case True{}:
      L.Load.bundle.reach(files, [X.Bytes.of("main")])
    case False{}:
      L.Load.bundle(files)

# what the command c, and then the files of a program, ask for: the front end of Gate/spec.bend's law
def Front.write(c: Word(8n), files: List<&2, Word(8n)>) -> G.Written:
  +k : U32 = Sd.Byte.to_u32(c)
  +c = U32.is_eq(k, 67)
  +r = U32.is_eq(k, 82)
  +m = Bool.or(U32.is_eq(k, 77), U32.is_eq(k, 83))
  Program.write(Files.load(Bool.or(r, m), files), m, Bool.not(Bool.or(Bool.or(U32.is_eq(k, 85), c), r)), c)

def main(p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match p:
    case Nil{}:
      G.Gate.main(files => G.Written.refused{files}, Nil{})
    case Con{+c, files}:
      G.Gate.main(files => Front.write(c, files), Con{c, files})
