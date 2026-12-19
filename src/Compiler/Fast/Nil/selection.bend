import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Machine/impl.bend as Mc
import ../../impl.bend as C
import ./emit.bend as Emit

# The type and all later definitions are unconstrained. They cannot
# change which definition is selected or which bytes are emitted.
def selection(+p: List<&2, Word(8n)>, +ty: Bk.Term, +ds: List<&2, Bk.Def>,
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  read: {Bk.Book.read(p) == Some{Con{Bk.Def{Pg.Program.name.main(), ty,
    Bk.Term.Lam{Bk.Quan.Q1{}, Pg.Program.bytes([])}, False{}}, ds}} : Maybe<List<&2, Bk.Def>>}) ->
  {C.Compiler.compile(p) == Emit.bytes() : List<&2, Word(8n)>}:
  %Equal.sym(Bool, Mc.Img.small(p, 0), True{}, small) :
    {C.Compiler.fueled(C.Compiler.budget(p), _, Bk.Book.read(p)) == Emit.bytes() : List<&2, Word(8n)>}
  %Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{Con{Bk.Def{Pg.Program.name.main(), ty,
    Bk.Term.Lam{Bk.Quan.Q1{}, Pg.Program.bytes([])}, False{}}, ds}}, read) :
    {C.Compiler.fueled(C.Compiler.budget(p), True{}, _) == Emit.bytes() : List<&2, Word(8n)>}
  {==}
