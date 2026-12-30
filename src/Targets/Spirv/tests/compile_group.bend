import Base
import ../Build/group.bend as Co

# The compiler for many lanes as a program (UNFINISHED: ../Machine/group.bend)
def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Co.Compiler.compile(i)
