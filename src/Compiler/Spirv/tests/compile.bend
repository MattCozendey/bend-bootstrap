import Base
import ../impl.bend as Co

# The compiler of this target as a program: from the bytes of a book to those of its program
def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Co.Compiler.compile(i)
