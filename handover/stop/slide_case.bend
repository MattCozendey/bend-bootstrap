# A case for Rt.major of a lane when Reg.from is behind the start of the old space, as Rt.alloc leaves it between two turns when the old space is large (Exp.settled).
# before holds with the lanes.bend of today. With that of 5990bb6d (Reg.slide) the same run gives [Ptr(80n), Ptr(82n), Ptr(82n), Nt.Wd.nat{22n}]: the roots lie on the first cell, and its
# word 11 is lost.
import Base
import ../../src/Compiler/Native/impl.bend as Nt
import ../../src/Compiler/Select/impl.bend as Sel
import ../../src/Compiler/Runtime/impl.bend as Rt
import ../../src/Compiler/Runtime/lanes.bend as Rl
import ../../src/Compiler/Runtime/proofs/gc_spec.bend as Sp

def Words() -> Data:
  List<&2, Nt.Wd>

# start 40, nursery 40 words, so the old space starts at 80
def Y() -> Rt.Layout:
  Rt.Layout{40, 40, 8, 10, 1, 1, 1000, 0n}

# a cell of two words at 80, and one at 82; the roots at 84 point to both
def Mem() -> Words():
  +h = {Nt.Wd.hdr{2n, Nt.Fn.rt{Sel.Rt.done()}} : Nt.Wd}
  +m1 = {Nt.Wds.set(Nt.Wds.set(Nt.Wds.set(Nt.Wds.set(Nil{}, 80n, h), 81n, Nt.Wd.nat{11n}), 82n, h), 83n, Nt.Wd.nat{22n}) : Words()}
  Nt.Wds.set(Nt.Wds.set(m1, 84n, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, 80n, False{}}), 85n, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, 82n, False{}})

# Reg.from is 82: the cell at 80 is not young, as Rt.alloc leaves it. Reg.old and Reg.slide are 80
def State() -> Nt.State:
  +z = {Nt.Wd.num{0n} : Nt.Wd}
  Nt.State{Mem(), [Nt.Wd.adr{40n}, Nt.Wd.adr{72n}, Nt.Wd.adr{82n}, Nt.Wd.adr{84n}, Nt.Wd.adr{86n}, Nt.Wd.adr{200n}, Nt.Wd.adr{8192n}, z, z, z, z, z, Nt.Wd.adr{40n}, Nt.Wd.adr{80n}, z, z, z, Nt.Wd.adr{72n}, z, z, Nt.Wd.adr{80n}], 1n, 1n, Nil{}}

def At(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.ptr{_, _, a, _}:
      a
    case Nt.Wd.adr{a}:
      a
    case _:
      0n

# where both roots point to then, and the second words there
def Seen(r: Nt.Res) -> Words():
  match r:
    case Nt.Res.ret{+w, Nt.State{+m, _, _, _, _}}:
      +a = Nt.Mem.get(m, At(w))
      +b = Nt.Mem.get(m, 1n+At(w))
      [a, b, Nt.Mem.get(m, 1n+At(a)), Nt.Mem.get(m, 1n+At(b))]
    case Nt.Res.trap{}:
      [Nt.Wd.num{1n}]
    case Nt.Res.wrong{}:
      [Nt.Wd.num{2n}]
    case Nt.Res.more{}:
      [Nt.Wd.num{3n}]

def Major(fs: List<&2, Nt.Fun>) -> Words():
  Seen(Sp.Fn.run(60n, Nt.Fn.rt{Rt.Rt.major()}, [Nt.Wd.adr{84n}, Nt.Wd.num{2n}, Nt.Wd.num{1n}], State(), fs))

def Ptr(+a: Nat) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, False{}}

# the code of today: the roots go to 82, where Reg.from was, and the second cell to 84. The first cell is as it was, with its word 11
def before() -> {Major(Rl.Runtime.funs(Y())) == [Ptr(80n), Ptr(84n), Nt.Wd.nat{11n}, Nt.Wd.nat{22n}] : Words()}:
  {==}
