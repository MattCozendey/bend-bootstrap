import Base
import ../Book/impl.bend as Bk
import ./Cir/impl.bend as Cr
import ./Machine/impl.bend as Mc
import ./Codegen/impl.bend as Cg

# Compiler
# ========
#
# The compiler of README 2.5: a fixed machine (Machine, below) with the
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

# the module of the machine and the compiled defs of r, with the names of its
# functions (Wasm.encode.named)
def Compiler.module.cg(r: Cg.Cg.Result) -> List<&2, Word(8n)>:
  match r:
    case Cg.Cg.Result{funcs, cells, names}:
      Cr.Wasm.encode.named(Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), funcs, cells),
        List.append(&2, List<&2, Word(8n)>, Cr.Cir.names(), names))

# the module of the book that Book.read reads, r, by the cases of the compiler
def Compiler.compile.of(small: Bool, r: Maybe<List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
  match small r:
    case False{} _:
      Compiler.halt(1)
    case True{} None{}:
      Compiler.halt(2)
    case True{} Some{+ds}:
      Compiler.module.cg(Cg.Cg.compile(ds))

# the compiler of README 2.5: the bytes of the module of the program whose
# book has the bytes p (2.3). A book of 2^26 bytes or more needs more memory
# than a module can have (Img.small): its module runs out of memory at once. Bytes that
# are no book give a module that gives no result
def Compiler.compile(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Compiler.compile.of(Mc.Img.small(p, 0), Bk.Book.read(p))

# Depth
# -----

# the most frames that the call stack of a compiled program's run holds
# (Wasm.grants.call): the host's invocation of run, the machine's dispatch of
# compiled defs (Machine, Fn.cg_dispatch), and the frames of a compiled def
# (Cg.frames)
def Compiler.depth() -> Nat:
  2n+Cg.Cg.frames()
