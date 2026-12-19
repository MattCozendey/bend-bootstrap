import Base
import ../../src/Book/impl.bend as B
import ../../src/Compiler/Fast/impl.bend as F
import ../../src/Compiler/Machine/impl.bend as M

def choose(candidate: Maybe<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match candidate:
    case Some{bytes}: bytes
    case None{}: []

def compile(small: Bool, r: Maybe<List<&2, B.Def>>) -> List<&2, Word(8n)>:
  match small r:
    case True{} Some{+ds}: choose(F.Fast.compile(ds))
    case _ _: []

def main(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  compile(M.Img.small(p, 0), B.Book.read(p))
