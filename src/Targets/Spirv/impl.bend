import Base
import ./Build/impl.bend as Bui

# The compiler to SPIR-V
# ======================
#
# ./Build with one amount of optimization.

# how many defs the optimizer may put in place of calls, in each def
def Compiler.fuel() -> Nat:
  1000n

# the bytes of the program (Targets/Spirv/Model/impl.bend) of the book whose bytes are p
def Compiler.compile(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Bui.Bytes.build(Compiler.fuel(), p)
