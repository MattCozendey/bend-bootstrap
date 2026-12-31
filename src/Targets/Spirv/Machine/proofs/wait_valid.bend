import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/decode.bend as De
import ../../Model/shared/valid.bend as Va
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../impl.bend as Ma
import ../group.bend as G
import ./ks.bend as Ks
import ./raws.bend as Rw
import ./tree.bend as Td
import ./dispatch_tree.bend as Dt
import ./dispatch_valid.bend as Dv

# The module that a program with forks starts in is valid
# ========================================================
#
# Our solver computes each check of ./dispatch_valid.bend for the whole shader.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def A() -> Sh.Code:
  Ks.A(G.Wait.shader())

def Z() -> Sh.Code:
  Ks.Z(G.Wait.shader())

def Constants() -> List<&2, U32>:
  Tt.Shader.ks(G.Wait.shader())

# the variable with the number of groups
def Wide() -> U32:
  U32.add(U32.add(U32.add(18, U32.from_nat(List.length(&2, U32, Constants()))), Ma.Vars.count()), 2)

def parts() -> {G.Wait.shader() == Sh.Shader{Ma.Vars.count(), A(), Ma.V(Ma.Run()), Ma.Turn(), Z()} : Sh.Shader}: {==}
def struct.a() -> Yes(Td.StructOk(A(), False{})): {==}
def struct.b() -> Yes(Td.StructOk(Ma.Turn(), False{})): {==}
def struct.z() -> Yes(Td.StructOk(Z(), False{})): {==}
def switch.a() -> Yes(Rw.SwOk(A())): {==}
def switch.b() -> Yes(Rw.SwOk(Ma.Turn())): {==}
def switch.z() -> Yes(Rw.SwOk(Z())): {==}

def reads() -> Dt.Reads(Wide()):
  +rest => {==}

def adds() -> Dt.Adds(Wide()):
  +cs => +rest => {==}

def facts() -> Dt.Facts(Wide()):
  (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), ({==}, ({==}, ({==}, {==}))))

def Whole() -> Dv.Whole:
  Dv.Whole{Ma.Vars.count(), A(), Ma.V(Ma.Run()), Ma.Turn(), Z(), Constants(), Wide()}

# LEMMA: the words of the shader decode to this module
def tree() -> {De.Module.decode(G.Wait.words(), [1852399981, 0]) == Some{Dv.Module(List.length(&2, U32, G.Wait.words()), Whole())} : Maybe<&2, Sx.Module>}:
  Dt.shader(G.Wait.shader(), Ma.Vars.count(), A(), Ma.V(Ma.Run()), Ma.Turn(), Z(), Constants(), Wide(), parts(), {==}, {==}, {==}, struct.a(), struct.b(), struct.z(), switch.a(), switch.b(), switch.z(), reads(), adds(), facts())

def ordered() -> Yes(Dv.is_ordered(Whole())): {==}
def right() -> Yes(Dv.are_right(Whole())): {==}
def head() -> Yes(Dv.has_head(Whole())): {==}
def run() -> Yes(Dv.is_run(Whole())): {==}

# LAW: the host takes the words of the first module of a program with forks
def valid() -> Yes(Va.Module.is_valid(G.Wait.words(), [1852399981, 0])):
  Dv.valid(G.Wait.words(), Ma.Vars.count(), A(), Ma.V(Ma.Run()), Ma.Turn(), Z(), Constants(), Wide(),
    Dt.words.of(G.Wait.shader(), Ma.Vars.count(), A(), Ma.V(Ma.Run()), Ma.Turn(), Z(), Constants(), parts(), {==}), {==}, switch.a(), switch.b(), switch.z(), tree(),
    (ordered(), (right(), (head(), run()))))
