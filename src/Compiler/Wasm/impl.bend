import Base
import ./Build/impl.bend as Bui

# Compiler
# ========
#
# The compiler of README 2.5: src/Compiler/Build with one amount of optimization.

# how many defs the optimizer may put in place of calls, in each def
def Compiler.fuel() -> Nat:
  1000n

# the bytes of the module of the program whose book has the bytes p (README 2.3)
def Compiler.compile(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Bui.Bytes.build(Compiler.fuel(), p)
