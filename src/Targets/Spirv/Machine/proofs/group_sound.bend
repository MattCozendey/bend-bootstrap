import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Model/shared/valid.bend as Va
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../impl.bend as Ma
import ../group.bend as G
import ./ks.bend as Ks
import ./raws.bend as Rw
import ./module.bend as Mo
import ./group_ids.bend as Gi
import ./group_ok.bend as Go
import ./group_tree.bend as Gt
import ./group_walk.bend as Gw
import ./group_valid.bend as Gv
import ./dispatch_tree.bend as Dt
import ./dispatch_valid.bend as Dv

# The host takes the module of the lane machine
# =============================================
#
# ./group_valid.bend, checked: for any code whose constants and variables are those of the module. Here: the code of the lane machine is such a code, part by part.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def ok.a() -> Yes(Gw.CodeOk(Go.A(), False{})): {==}
def ok.t() -> Yes(Gw.ExpOk(Ma.V(Ma.Run()))): {==}
def ok.z() -> Yes(Gw.CodeOk(Go.Z(), False{})): {==}
def ok.b() -> Yes(Gw.CodeOk(Go.Turns(), False{})): {==}

def End() -> Nat:
  Gv.End(Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z())

def end.is() -> {U32.from_nat(End()) == 21351 : U32}: {==}
def end.fits() -> Yes(N.fits(32n, End())): {==}
def bound.is() -> {Dv.Bound(Dv.Whole{Gi.Count(), Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), Go.Constants(), Go.Wide()}) == 21351 : U32}: {==}

def Whole() -> Dv.Whole:
  Dv.Whole{Gi.Count(), Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), Go.Constants(), Go.Wide()}

# the premises come as parameters, so that nobody computes the code here
def check.of(+words: Nat, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +e: {Dv.Bound(Dv.Whole{86, a, t, b, c, Gi.Constants(), 277}) == 21351 : U32},
  h: Yes(Va.Module.check(Gv.Before(Gv.Body(a, t, b, c)), 66816, 21351, Dt.Module(words, 86, a, t, b, c, Gi.Constants(), 277)))) ->
  Yes(Va.Module.check(Dv.Raws(Dv.Whole{86, a, t, b, c, Gi.Constants(), 277}), 66816, Dv.Bound(Dv.Whole{86, a, t, b, c, Gi.Constants(), 277}), Dv.Module(words, Dv.Whole{86, a, t, b, c, Gi.Constants(), 277}))):
  %Equal.sym(U32, Dv.Bound(Dv.Whole{86, a, t, b, c, Gi.Constants(), 277}), 21351, e) : Yes(Va.Module.check(Gv.Before(Gv.Body(a, t, b, c)), 66816, _, Dt.Module(words, 86, a, t, b, c, Gi.Constants(), 277)))
  h

def check(+words: Nat) -> Yes(Va.Module.check(Dv.Raws(Whole()), 66816, Dv.Bound(Whole()), Dv.Module(words, Whole()))):
  check.of(words, Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), bound.is(),
    Gv.checked(words, Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), Gt.struct.a(), Gt.struct.b(), Gt.struct.z(), ok.a(), ok.t(), ok.b(), ok.z(), end.fits(), end.is()))

def low() -> Yes(U32.is_lt(Dv.Bound(Whole()), 4194304)):
  %Equal.sym(U32, Dv.Bound(Whole()), 21351, bound.is()) : Yes(U32.is_lt(_, 4194304))
  {==}

# LAW: the host takes the words of the module for many lanes
def valid() -> Yes(Va.Module.is_valid(G.Group.words(), [1852399981, 0])):
  Dv.valid.by(G.Group.words(), Gi.Count(), Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), Go.Constants(), Go.Wide(),
    Dt.words.of(G.Group.shader(), Gi.Count(), Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), Go.Constants(), Gt.parts(), Gt.constants()), {==}, Gt.switch.a(), Gt.switch.b(), Gt.switch.z(), Gt.tree(), low(), check(List.length(&2, U32, G.Group.words())))
