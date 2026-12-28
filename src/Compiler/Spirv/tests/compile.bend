import Base
import ../Build/impl.bend as Bu

# The compiler of this target as a program: from the bytes of a book to those of its program
def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Bu.Bytes.build(1000n, i)
