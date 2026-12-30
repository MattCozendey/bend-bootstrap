# SPIR-V compile server
# =====================
#
# Instantiates the target-agnostic compile server (./core.bend) with the incremental
# SPIR-V engine (Incremental/Engine/spirv.bend) and linker (Targets/Spirv/Link/edit.bend).

import Base
import ../../Book/impl.bend as Bk
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Build/impl.bend as Bd
import ../../Targets/Spirv/Code/impl.bend as Cd
import ../../Targets/Spirv/Link/impl.bend as Lk
import ../../Targets/Spirv/Link/edit.bend as Sp
import ../../Incremental/impl.bend as Inc
import ../../Incremental/Engine/core.bend as Ec
import ../../Incremental/Engine/spirv.bend as Es
import ./core.bend as Sc

def Server() -> Data:
  Sc.Server<Es.Engine(), Sp.Patch>

def Turn() -> Data:
  Sc.Turn<Es.Engine(), Sp.Patch, Sc.Made>

def Server.open(b: Lk.Box, o: Bd.Own, n: Nat) -> Server():
  Sc.Server.open(Es.Engine(), Sp.Patch, Es.Engine.open(Sp.Runtime.own(b, o), n))

def Obj.count(bs: List<&2, Cd.Body>) -> Nat:
  List.length(&2, Cd.Body, bs)

def Engine.made(+st: Es.Engine()) -> List<&2, Sc.Made>:
  Sc.Homes.made(~Es.Obj(), ~Sc.Made, ~(s => k => n => sz => cs => Sc.Made{s, k, n, sz, cs}), ~Obj.count, ~Sp.Bodies.size,
    Ec.Notes.was(Ec.Engine.notes(Sp.Runtime, Es.Obj(), Sp.Linked, st)),
    Ec.Engine.entries(Sp.Runtime, Es.Obj(), Sp.Linked, st), Nil{})

def Server.compiled(c: Es.Compiled(), ps: List<&2, Sp.Patch>, rev: U32) -> Turn():
  match c:
    case Ec.Compiled{qs, st, _}:
      Sc.Server.compiled(~Es.Engine(), ~Sp.Patch, ~Sc.Made, ~Sp.Patch.room, ~Sp.Patch.put, qs, st, ps, rev)

def Compile.turn(st: Es.Engine(), ps: List<&2, Sp.Patch>, rev: U32) -> Turn():
  Server.compiled(Es.Engine.compile(st), ps, rev)

def Server.step(sv: Server(), c: Sc.Cmd) -> Turn():
  Sc.Server.step(~Es.Engine(), ~Sp.Patch, ~Sc.Made,
    ~Es.Engine.load, ~Es.Engine.edit, ~Compile.turn, ~Es.Engine.log,
    ~(st => Engine.made(st)), ~Sp.Patch.room, ~Sp.Patch.put, sv, c)

def Server.session(~L: Type, ~ask: List<&2, Word(8n)> -> (List<&2, Word(8n)> -> L) -> L, ~end: L, n: Nat, sv: Server(), q: List<&2, Word(8n)>) -> L:
  Sc.Server.session(~Es.Engine(), ~Sp.Patch, ~Sc.Made, ~Sc.Made.put, ~Server.step, ~L, ~ask, ~end, n, sv, q)

def Live.run(n: Nat, sv: Server(), q: List<&2, Word(8n)>) -> Sc.Live:
  Sc.Live.run(~Es.Engine(), ~Sp.Patch, ~Sc.Made, ~Sc.Made.put, ~Server.step, n, sv, q)
