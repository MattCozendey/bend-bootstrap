import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/decode.bend as De
import ../../Shader/proofs/tree.bend as Tt
import ../impl.bend as Ma
import ../group.bend as G
import ./dispatch_tree.bend as Dt
import ./dispatch_valid.bend as Dv
import ./wait_ids.bend as Gi
import ./wait_ok.bend as Go
import ./wait_valid.bend as Wv

# The module of the first shader of a program with forks
# ======================================================
#
# As ./group_tree.bend. ./wait_valid.bend says what its words decode to; here the constants are written out.

def constants() -> {Tt.Shader.ks(G.Wait.shader()) == Go.Constants() : List<&2, U32>}:
  {==}

def Module(words: Nat) -> Sx.Module:
  Dt.Module(words, Gi.Count(), Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), Go.Constants(), Go.Wide())

def whole() -> {Wv.Whole() == Dv.Whole{Gi.Count(), Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), Go.Constants(), Go.Wide()} : Dv.Whole}:
  {==}

def same(+words: Nat) -> {Dv.Module(words, Wv.Whole()) == Module(words) : Sx.Module}:
  Equal.cong(Dv.Whole, Sx.Module, s => Dv.Module(words, s), Wv.Whole(), Dv.Whole{Gi.Count(), Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), Go.Constants(), Go.Wide()}, whole())

# LEMMA: the module that the host gives to the driver is the one whose shader Go.ok and Go.placed are of
def tree() -> {De.Module.decode(G.Wait.words(), [1852399981, 0]) == Some{Module(List.length(&2, U32, G.Wait.words()))} : Maybe<&2, Sx.Module>}:
  %same(List.length(&2, U32, G.Wait.words())) : {De.Module.decode(G.Wait.words(), [1852399981, 0]) == Some{_} : Maybe<&2, Sx.Module>}
  Wv.tree()
