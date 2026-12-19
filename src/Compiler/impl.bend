import Base
import ../Book/impl.bend as Bk
import ./Cir/impl.bend as Cr
import ./Machine/impl.bend as Mc
import ./Codegen/impl.bend as Cg
import ./Fast/impl.bend as F

# Compiler
# ========
#
# The compiler of AGENTS.md 3.8.4: a fixed machine (Machine, below) with the
# program's book as the data of its memory, plus compiled Cir functions
# (Codegen) for eligible defs. The machine is written in Cir, which Cir.module
# translates to a module of the subset of WASM that the Bend version of WASM models.

# Compile
# -------

# a module whose run ends at once with the status s
def Compiler.halt(s: U32) -> List<&2, Word(8n)>:
  Cr.Wasm.encode(Cr.Cir.module(Cr.Cir.Stmt.halt{s}, 0n, []))

# the module of the Cir program prog of regs registers and helper funcs, with the image's cells
def Compiler.module.of(prog: Cr.Cir.Stmt, regs: Nat, funcs: List<&2, Cr.Cir.Func>, cells: List<&2, Cr.Cir.Cell>) -> List<&2, Word(8n)>:
  Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))

# the module of the machine with the image's cells (no extra compiled defs)
def Compiler.module(cells: List<&2, Cr.Cir.Cell>) -> List<&2, Word(8n)>:
  Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells)

def Compiler.module.cg(r: Cg.Cg.Result) -> List<&2, Word(8n)>:
  match r:
    case Cg.Cg.Result{funcs, cells}:
      Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), funcs, cells)

# Keep the reference call inside the miss branch. Bend evaluates arguments eagerly.
def Compiler.reference(+ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  Compiler.module.cg(Cg.Cg.compile(ds))

def Compiler.choose(+ds: List<&2, Bk.Def>, candidate: Maybe<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match candidate:
    case None{}:
      Compiler.reference(ds)
    case Some{wasm}:
      wasm

# the module of the book that Book.read reads, r, by the cases of the compiler
def Compiler.compile.of(small: Bool, r: Maybe<List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
  match small r:
    case False{} _:
      Compiler.halt(1)
    case True{} None{}:
      Compiler.halt(2)
    case True{} Some{+ds}:
      Compiler.choose(ds, F.Fast.compile(ds))

# The payload of the opening defs token is ignored by Book.read.
# The canonical writer puts zero here. No extra tag, size or copy.
def Compiler.budget(p: List<&2, Word(8n)>) -> Nat:
  match p:
    case Con{_, Con{b, _}}: Word.to_nat(8n, b)
    case _: 0n

def Compiler.fueled(fuel: Nat, small: Bool, r: Maybe<List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
  match small r:
    case False{} _: Compiler.halt(1)
    case True{} None{}: Compiler.halt(2)
    case True{} Some{+ds}: Compiler.choose(ds, F.Fast.probe(fuel, ds))

# the compiler of AGENTS.md 3.8.4: the bytes of the module of the program whose
# book has the bytes p (3.6.4). A book of 2^26 bytes or more needs more memory
# than a module can have (Img.small): its module runs out of memory at once. Bytes that
# are no book give a module that gives no result
def Compiler.compile(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Compiler.fueled(Compiler.budget(p), Mc.Img.small(p, 0), Bk.Book.read(p))
