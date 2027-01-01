# How many steps a block has, at most
# ===================================

import Base
import ../../../../Compiler/Flow/impl.bend as Fl

def Code.size(c: Fl.Code) -> Nat:
  match c:
    case Fl.Code.op{_, d}:
      1n+Code.size(d)
    case Fl.Code.push{_, _, d}:
      1n+Code.size(d)
    case Fl.Code.open{_, d}:
      1n+Code.size(d)
    case Fl.Code.split{_, _, d}:
      1n+Code.size(d)
    case Fl.Code.unpair{_, d}:
      1n+Code.size(d)
    case Fl.Code.pair{_, _, d}:
      1n+Code.size(d)
    case Fl.Code.data{_, d}:
      1n+Code.size(d)
    case Fl.Code.rfl{_, d}:
      1n+Code.size(d)
    case Fl.Code.mat{_, _, h, m}:
      1n+Nat.add(Code.size(h), Code.size(m))
    case Fl.Code.norm{_, d}:
      1n+Code.size(d)
    case Fl.Code.arm{_, _, _, h, o, m}:
      1n+Nat.add(Code.size(h), Nat.add(Code.size(o), Code.size(m)))
    case Fl.Code.more{_, h, m}:
      1n+Nat.add(Code.size(h), Code.size(m))
    case Fl.Code.num{_, _, h, m}:
      1n+Nat.add(Code.size(h), Code.size(m))
    case Fl.Code.test{_, _, _, h, m}:
      1n+Nat.add(Code.size(h), Code.size(m))
    case Fl.Code.len{_, h, m}:
      1n+Nat.add(Code.size(h), Code.size(m))
    case Fl.Code.at{_, _, _, h, m}:
      1n+Nat.add(Code.size(h), Code.size(m))
    case Fl.Code.put{_, _, _, _, h, m}:
      1n+Nat.add(Code.size(h), Code.size(m))
    case Fl.Code.ret{_}:
      1n
    case Fl.Code.eval{_}:
      1n
    case Fl.Code.app{_, _, _}:
      1n
    case Fl.Code.apply{_, _, _}:
      1n
    case Fl.Code.jump{_, _}:
      1n
    case Fl.Code.min{_, _}:
      1n
    case Fl.Code.stuck{}:
      1n

def Block.size(b: Fl.Block) -> Nat:
  match b:
    case Fl.Block{_, _, _, c}:
      Code.size(c)
