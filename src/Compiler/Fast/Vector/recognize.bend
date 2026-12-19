import Base
import ../../../Book/impl.bend as Bk
import ../../Machine/impl.bend as Mc
import ./code.bend as C

# The linker supplies the qualified names of the helpers. Match the actual
# de Bruijn bodies, including quantities, regardless of the wrapper's name.
type Symbols is Data:
  Symbols{pos: List<&2, Word(8n)>, load: List<&2, Word(8n)>, from_nat: List<&2, Word(8n)>, write32: List<&2, Word(8n)>}

def body(op: C.Access, names: Symbols) -> Bk.Term:
  match op names:
    case C.Access.read{} Symbols{pos, load, _, _}:
      Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.lam(
        Mc.Pt.app_2(Mc.Pt.r(load), Mc.Pt.v(2n), Mc.Pt.app_2(Mc.Pt.r(pos), Mc.Pt.v(0n), Mc.Pt.v(1n))))))
    case C.Access.write{} Symbols{pos, _, from_nat, write32}:
      at = Mc.Pt.app_2(Mc.Pt.r(pos), Mc.Pt.v(1n), Mc.Pt.v(2n))
      raw = Mc.Pt.app(Mc.Pt.r(from_nat), at)
      Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.lam(
        Mc.Pt.app2(Mc.Pt.app2(Mc.Pt.app(Mc.Pt.r(write32), Mc.Pt.v(3n)), raw), Mc.Pt.v(0n))))))

# This is a candidate filter only. Before lowering a Book the compiler must
# also justify the helper bindings, memory ownership, and slot bounds.
def candidate(ds: List<&2, Bk.Def>, refs: Mc.Img.Trie, key: List<&2, Word(8n)>, op: C.Access, names: Symbols) -> Bool:
  Mc.Img.has_body(ds, refs, key, u => body(op, names))
