import Base
import ../../../Book/impl.bend as B
import ../../impl.bend as C
import ../../Machine/impl.bend as M
import ../impl.bend as F
import ./link.bend as Link

# Only for building the compiler itself. Never apply this transformation
# to the output of a user compilation.
def chosen(ds: List<&2, B.Def>, candidate: Maybe<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match candidate:
    case Some{w}: w
    case None{}: Link.main(C.Compiler.reference(ds))

def emit(fuel: Nat, small: Bool, r: Maybe<List<&2, B.Def>>) -> List<&2, Word(8n)>:
  match small r:
    case False{} _: C.Compiler.halt(1)
    case True{} None{}: C.Compiler.halt(2)
    case True{} Some{+ds}: chosen(ds, F.Fast.probe(fuel, ds))

def main(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  emit(C.Compiler.budget(p), M.Img.small(p, 0), B.Book.read(p))
