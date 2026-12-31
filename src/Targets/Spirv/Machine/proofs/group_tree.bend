import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/decode.bend as De
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../impl.bend as Ma
import ../group.bend as G
import ./raws.bend as Rw
import ./tree.bend as Td
import ./dispatch_tree.bend as Dt
import ./group_ok.bend as Go
import ./group_ids.bend as Gi

# The module of the lane machine
# ==============================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def parts() -> {G.Group.shader() == Sh.Shader{Gi.Count(), Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z()} : Sh.Shader}:
  {==}

def struct.a() -> Yes(Td.StructOk(Go.A(), False{})):
  {==}

def struct.b() -> Yes(Td.StructOk(Go.Turns(), False{})):
  {==}

def struct.z() -> Yes(Td.StructOk(Go.Z(), False{})):
  {==}

def switch.a() -> Yes(Rw.SwOk(Go.A())):
  {==}

def switch.b() -> Yes(Rw.SwOk(Go.Turns())):
  {==}

def switch.z() -> Yes(Rw.SwOk(Go.Z())):
  {==}

def constants() -> {Tt.Shader.ks(G.Group.shader()) == Go.Constants() : List<&2, U32>}:
  {==}

def reads() -> Dt.Reads(Go.Wide()):
  +rest => {==}

def adds() -> Dt.Adds(Go.Wide()):
  +cs => +rest => {==}

def facts() -> Dt.Facts(Go.Wide()):
  (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), ({==}, ({==}, ({==}, {==}))))

def Module(words: Nat) -> Sx.Module:
  Dt.Module(words, Gi.Count(), Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), Go.Constants(), Go.Wide())

# LEMMA: the module that the host gives to the driver is the one whose shader Go.ok and Go.placed are of
def tree() -> {De.Module.decode(G.Group.words(), [1852399981, 0]) == Some{Module(List.length(&2, U32, G.Group.words()))} : Maybe<&2, Sx.Module>}:
  Dt.shader(G.Group.shader(), Gi.Count(), Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), Go.Constants(), Go.Wide(), parts(), constants(), {==}, {==}, struct.a(), struct.b(), struct.z(), switch.a(), switch.b(), switch.z(),
    reads(), adds(), facts())
