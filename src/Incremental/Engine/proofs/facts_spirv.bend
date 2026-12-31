# The engine: what it takes from the SPIR-V target
# ================================================

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/Spirv/Build/impl.bend as C
import ../../../Targets/Spirv/Code/impl.bend as Cd
import ../../../Targets/Spirv/Link/edit.bend as Ed
import ../../../Targets/Spirv/Link/proofs/homes.bend as Ho
import ../spirv.bend as Es
import ./owed.bend as Ow
import ./prog_one.bend as Po

def O() -> Data:
  List<&2, Cd.Body>

def have.is(hs: List<&2, Nt.Home>, +h: Nt.Home) -> {Ho.Homes.have(hs, h) == Be.Homes.are_in.by(~Nt.Home.is_eq, hs, h) : Bool}:
  match hs:
    case Nil{}:
      {==}
    case Con{+i, +rest}:
      %Po.homes.or(i, rest, h) : {Ho.Homes.have(Con{i, rest}, h) == _ : Bool}
      Equal.cong(Bool, Bool, b => Bool.or(Nt.Home.is_eq(i, h), b), Ho.Homes.have(rest, h), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, h), have.is(rest, h))

def names.is(+o: O(), +h: Nt.Home) -> {Ed.Bodies.names(o, h) == Be.Homes.are_in.by(~Nt.Home.is_eq, C.Bodies.homes(o), h) : Bool}:
  Equal.trans(Bool, Ed.Bodies.names(o, h), Ho.Homes.have(C.Bodies.homes(o), h), Be.Homes.are_in.by(~Nt.Home.is_eq, C.Bodies.homes(o), h), Ho.names.have(o, h), have.is(C.Bodies.homes(o), h))

# FACT: a home that an object names is among its homes
def names.in(+o: O(), +h: Nt.Home, e: {Es.Obj.names(o, h) == True{} : Bool}) -> {Be.Homes.are_in.by(~Nt.Home.is_eq, C.Bodies.homes(o), h) == True{} : Bool}:
  %names.is(o, h) : {_ == True{} : Bool}
  e

# FACT: and the other way round
def names.found(+fs: List<&2, Nt.Fun>, +h: Nt.Home, e: {Be.Homes.are_in.by(~Nt.Home.is_eq, C.Bodies.homes(C.Obj.of(fs)), h) == True{} : Bool}) -> {Es.Obj.names(C.Obj.of(fs), h) == True{} : Bool}:
  %Equal.sym(Bool, Ed.Bodies.names(C.Obj.of(fs), h), Be.Homes.are_in.by(~Nt.Home.is_eq, C.Bodies.homes(C.Obj.of(fs)), h), names.is(C.Obj.of(fs), h)) : {_ == True{} : Bool}
  e

def defs.is(hs: List<&2, Nt.Home>, h: Ho.Homes.are_defs(hs)) -> Ow.All.defs(hs):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{_, _}, +rest}:
      (_, r) = h
      defs.is(rest, r)
    case Con{Nt.Home.rt{}, _}:
      (e, _) = h
      e

# FACT: an object names defs only
def obj.defs(+o: O()) -> Ow.All.defs(C.Bodies.homes(o)):
  defs.is(C.Bodies.homes(o), Ho.bodies.defs(o))

# FACT: the start is no part of the empty program
def none.start(r: Ed.Runtime, -fs: List<&2, Nt.Fun>) -> {Es.Link.none(Ed.Runtime.with(r, fs)) == Es.Link.none(r) : Ed.Linked}:
  Ho.start.empty(r, fs)
