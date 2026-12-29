import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/Wasm/impl.bend as C
import ../../Compiler/Spirv/impl.bend as Cs
import ../../Compiler/Spirv/Link/impl.bend as Slk
import ../../Compiler/Spirv/Build/impl.bend as Sb
import ../../Compiler/Build/impl.bend as Bd
import ../../Compiler/Names/impl.bend as Nm
import ../Short/impl.bend as Sh
import ../Text/impl.bend as X
import ./ask.bend as A
import ./fast.bend as Fa
import ./part.bend as P
import ./size.bend as Z
import ../../Compiler/Wasm/Build/impl.bend as Bui

# Gate
# ====
#
# The one way from what a front end writes to a result: our solver has to find each def of the book first. Only the command
# U gives a book with no such answer, for a judge that asks about each def itself.

# what a front end makes of the source files of a program
type Written is Data:
  # the defs of a book
  Written.book{ds: List<&2, Bk.Def>}
  Written.refused{why: List<&2, Word(8n)>}
  # the bytes of a book with each name once (../Short/impl.bend), for the command U only: no module and no answer of the solver
  # comes from them
  Written.short{bs: List<&2, Word(8n)>}

# "Error: ", and then r
def Error.of(r: X.Bytes) -> X.Bytes:
  X.Bytes.cat(X.Bytes.of("Error: "), r)

# The result
# ----------

# what C.Compiler.compile gives for the bytes of the book ds, which nobody writes
def Module.build(+ds: List<&2, Bk.Def>) -> X.Bytes:
  Bui.Bytes.build.of(Bd.Own{}, Z.Size.is_under(ds, 67108864), C.Compiler.fuel(), Some{ds})

# the same, given core trie t = Bd.Defs.of(ds) and proven found flag fd
def Module.build.in(+ds: List<&2, Bk.Def>, t: Nm.Trie<Bk.Def>, fd: Bool) -> X.Bytes:
  Bui.Bytes.build.in(Bd.Own{}, Z.Size.is_under(ds, 67108864), C.Compiler.fuel(), ds, t, fd)

# left: the names that the solver does not find
def Module.if(left: A.Names(), module: Bool, +part: List<&2, Bk.Def>) -> X.Bytes:
  match left module:
    case Nil{} True{}:
      Module.build(part)
    case Nil{} False{}:
      Sh.Short.book(part)
    case Con{k, _} _:
      Error.of(X.Bytes.cat(k, X.Bytes.of(": expected a def that the solver finds")))

def Module.fast(ok: Bool, +part: List<&2, Bk.Def>, t: Nm.Trie<Bk.Def>) -> X.Bytes:
  match ok:
    case True{}:
      Module.build.in(part, t, True{})
    case False{}:
      Module.if(A.Book.left(part), True{}, part)

def Module.go(module: Bool, +part: List<&2, Bk.Def>) -> X.Bytes:
  match module:
    case True{}:
      +t = Bd.Defs.of(part)
      Module.fast(Fa.Book.fast(Bd.Known.work(t), part), part, t)
    case False{}:
      Module.if(A.Book.left(part), False{}, part)

# what the solver is asked about: for a module, the part that main reaches (part.bend), as a book of its own; for a book,
# all of it
def Book.asked(module: Bool, +ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match module:
    case True{}:
      P.Book.part(ds)
    case False{}:
      ds

def Module.of(w: Written, +module: Bool) -> X.Bytes:
  match w:
    case Written.book{ds}:
      Module.go(module, Book.asked(module, ds))
    case Written.refused{why}:
      Error.of(why)
    case Written.short{_}:
      Error.of(X.Bytes.of("a book that the solver can judge"))

# the book of w, which nobody checked
def Unchecked.of(w: Written) -> X.Bytes:
  match w:
    case Written.book{ds}:
      Sh.Short.book(ds)
    case Written.refused{why}:
      Error.of(why)
    case Written.short{bs}:
      bs

def Gate.of(unchecked: Bool, w: Written, +module: Bool) -> X.Bytes:
  match unchecked:
    case True{}:
      Unchecked.of(w)
    case False{}:
      Module.of(w, module)

# what Cs.Compiler.compile gives for the bytes of the book ds, which nobody writes
def Spirv.build(+ds: List<&2, Bk.Def>) -> X.Bytes:
  Sb.Bytes.build.of(Slk.Box{}, Bd.Own{}, Z.Size.is_under(ds, 67108864), Cs.Compiler.fuel(), Some{ds})

# the same, given core trie t = Bd.Defs.of(ds) and proven found flag fd
def Spirv.build.in(+ds: List<&2, Bk.Def>, t: Nm.Trie<Bk.Def>, fd: Bool) -> X.Bytes:
  Sb.Bytes.build.in(Slk.Box{}, Bd.Own{}, Z.Size.is_under(ds, 67108864), Cs.Compiler.fuel(), ds, t, fd)

def Spirv.if(left: A.Names(), +part: List<&2, Bk.Def>) -> X.Bytes:
  match left:
    case Nil{}:
      Spirv.build(part)
    case Con{k, _}:
      Error.of(X.Bytes.cat(k, X.Bytes.of(": expected a def that the solver finds")))

def Spirv.fast(ok: Bool, +part: List<&2, Bk.Def>, t: Nm.Trie<Bk.Def>) -> X.Bytes:
  match ok:
    case True{}:
      Spirv.build.in(part, t, True{})
    case False{}:
      Spirv.if(A.Book.left(part), part)

def Spirv.go(+part: List<&2, Bk.Def>) -> X.Bytes:
  +t = Bd.Defs.of(part)
  Spirv.fast(Fa.Book.fast(Bd.Known.work(t), part), part, t)

def Spirv.of(w: Written) -> X.Bytes:
  match w:
    case Written.book{ds}:
      Spirv.go(P.Book.part(ds))
    case Written.refused{why}:
      Error.of(why)
    case Written.short{_}:
      Error.of(X.Bytes.of("a book that the solver can judge"))

def Gate.spirv(spirv: Bool, unchecked: Bool, w: Written, +module: Bool) -> X.Bytes:
  match spirv:
    case True{}:
      Spirv.of(w)
    case False{}:
      Gate.of(unchecked, w, module)

# the program with the front end write. p: the command, one byte, and then the source files
#
#   M   the WASM module of the program
#   S   the SPIR-V program of the program
#   U   its book, with each name once (../Short/impl.bend), and no answer of the solver
#   C   the same, as the compact bytes that the front end writes
#   R   the same, of only the defs that main needs
#   any other byte   the same book, when the solver finds each def
def Gate.main(write: List<&2, Word(8n)> -> Written, p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match p:
    case Nil{}:
      Error.of(X.Bytes.of("no command"))
    case Con{+b, r}:
      +k = Sd.Byte.to_u32(b)
      Gate.spirv(U32.is_eq(k, 83), Bool.or(U32.is_eq(k, 85), Bool.or(U32.is_eq(k, 67), U32.is_eq(k, 82))), write(r), U32.is_eq(k, 77))
