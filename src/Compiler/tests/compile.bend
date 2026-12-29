# the compiler of README 2.5 as a program: the bytes of a book in, the bytes of its
# module out
import Base
import ../../Targets/Wasm/impl.bend as C

def main(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  C.Compiler.compile(p)
