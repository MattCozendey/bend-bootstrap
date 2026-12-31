# A real program with a fork
# ==========================
#
# The book that src/front.bend makes of this program, def by def:
#
#   def app(xs: List<&2, Word(8n)>, ys: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
#     match xs:
#       case Nil{}:
#         ys
#       case Con{x, rest}:
#         Con{x, app(rest, ys)}
#
#   def twice(xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
#     match xs:
#       case Nil{}:
#         Nil{}
#       case Con{x, +rest}:
#         Con{x, app(twice(rest), twice(rest))}
#
#   def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
#     twice(i)
#
# What the compiler for many lanes makes of it is computed here, with the 1000 calls that the compiler gives its optimizer.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Facts/impl.bend as Fx
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../Code/impl.bend as Cd
import ../group.bend as Bg
import ../impl.bend as Bui
import ../../Link/impl.bend as Lin
import ../../Link/proofs/fit_sizes.bend as Z
import ./lanes_linked.bend as Lk
import ./lanes_linker_takes.bend as Tk

# The book
# --------

def Name() -> Data:
  List<&2, Word(8n)>

def Text(cs: List<&2, U32>) -> Name():
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      Con{Sd.Byte.from_u32(c), Text(rest)}

def N.Q2() -> Name():
  Text([81, 50])

def N.Q1() -> Name():
  Text([81, 49])

def N.Q0() -> Name():
  Text([81, 48])

def N.Con() -> Name():
  Text([67, 111, 110])

def N.Nil() -> Name():
  Text([78, 105, 108])

def N.List.arms() -> Name():
  Text([76, 105, 115, 116, 46, 97, 114, 109, 115])

def N.List() -> Name():
  Text([76, 105, 115, 116])

def N.unit() -> Name():
  Text([40, 41])

def N.Succ() -> Name():
  Text([83, 117, 99, 99])

def N.Zero() -> Name():
  Text([90, 101, 114, 111])

def N.Nat.arms() -> Name():
  Text([78, 97, 116, 46, 97, 114, 109, 115])

def N.Nat() -> Name():
  Text([78, 97, 116])

def N.True() -> Name():
  Text([84, 114, 117, 101])

def N.False() -> Name():
  Text([70, 97, 108, 115, 101])

def N.Bool.arms() -> Name():
  Text([66, 111, 111, 108, 46, 97, 114, 109, 115])

def N.Bool() -> Name():
  Text([66, 111, 111, 108])

def N.Word.Nil() -> Name():
  Text([87, 111, 114, 100, 46, 78, 105, 108])

def N.Word.Con() -> Name():
  Text([87, 111, 114, 100, 46, 67, 111, 110])

def N.Word() -> Name():
  Text([87, 111, 114, 100])

def N.WCon() -> Name():
  Text([87, 67, 111, 110])

def N.Word.Con.arms() -> Name():
  Text([87, 111, 114, 100, 46, 67, 111, 110, 46, 97, 114, 109, 115])

def N.WNil() -> Name():
  Text([87, 78, 105, 108])

def N.Word.Nil.arms() -> Name():
  Text([87, 111, 114, 100, 46, 78, 105, 108, 46, 97, 114, 109, 115])

def N.twice() -> Name():
  Text([116, 119, 105, 99, 101])

def N.main() -> Name():
  Text([109, 97, 105, 110])

def N.app() -> Name():
  Text([97, 112, 112])

def D.app() -> Bk.Def:
  Bk.Def{N.app(), Bk.Term.All{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{N.List()}, Bk.Term.Lab{N.Q2()}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{N.Word()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Zero()}, Bk.Term.Lab{N.unit()}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}}}, Bk.Term.All{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{N.List()}, Bk.Term.Lab{N.Q2()}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{N.Word()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Zero()}, Bk.Term.Lab{N.unit()}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}}}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{N.List()}, Bk.Term.Lab{N.Q2()}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{N.Word()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Zero()}, Bk.Term.Lab{N.unit()}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}}}}}, Bk.Term.Prj{Bk.Term.Mat{N.Nil(), Bk.Term.Mat{N.unit(), Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Var{0n}}, Bk.Term.Efq{}}, Bk.Term.Mat{N.Con(), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{N.unit(), Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Con()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{2n}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{N.app()}, Bk.Term.Var{1n}}, Bk.Term.Var{0n}}, Bk.Term.Lab{N.unit()}}}}}, Bk.Term.Efq{}}}}}}, Bk.Term.Efq{}}}}, False{}}

def D.twice() -> Bk.Def:
  Bk.Def{N.twice(), Bk.Term.All{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{N.List()}, Bk.Term.Lab{N.Q2()}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{N.Word()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Zero()}, Bk.Term.Lab{N.unit()}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}}}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{N.List()}, Bk.Term.Lab{N.Q2()}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{N.Word()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Zero()}, Bk.Term.Lab{N.unit()}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}}}}, Bk.Term.Prj{Bk.Term.Mat{N.Nil(), Bk.Term.Mat{N.unit(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Nil()}, Bk.Term.Lab{N.unit()}}, Bk.Term.Efq{}}, Bk.Term.Mat{N.Con(), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q2{}, Bk.Term.Mat{N.unit(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Con()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{N.app()}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{N.twice()}, Bk.Term.Var{0n}}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{N.twice()}, Bk.Term.Var{0n}}}, Bk.Term.Lab{N.unit()}}}}, Bk.Term.Efq{}}}}}}, Bk.Term.Efq{}}}}, False{}}

def D.main() -> Bk.Def:
  Bk.Def{N.main(), Bk.Term.All{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{N.List()}, Bk.Term.Lab{N.Q2()}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{N.Word()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Zero()}, Bk.Term.Lab{N.unit()}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}}}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{N.List()}, Bk.Term.Lab{N.Q2()}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{N.Word()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{N.Zero()}, Bk.Term.Lab{N.unit()}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}, Bk.Term.Lab{N.unit()}}}}}}, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{N.twice()}, Bk.Term.Var{0n}}}, False{}}

def D.Word.Nil.arms() -> Bk.Def:
  Bk.Def{N.Word.Nil.arms(), Bk.Term.All{Bk.Quan.Q1{}, Bk.Term.Enu{[N.WNil()]}, Bk.Term.Typ{Bk.Term.Lab{N.Q2()}}}, Bk.Term.Mat{N.WNil(), Bk.Term.Enu{[N.unit()]}, Bk.Term.Efq{}}, False{}}

def D.Word.Nil() -> Bk.Def:
  Bk.Def{N.Word.Nil(), Bk.Term.Typ{Bk.Term.Lab{N.Q2()}}, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.Enu{[N.WNil()]}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{N.Word.Nil.arms()}, Bk.Term.Var{0n}}}, False{}}

def D.Word.Con.arms() -> Bk.Def:
  Bk.Def{N.Word.Con.arms(), Bk.Term.All{Bk.Quan.Q0{}, Bk.Term.Ref{N.Nat()}, Bk.Term.All{Bk.Quan.Q1{}, Bk.Term.Enu{[N.WCon()]}, Bk.Term.Typ{Bk.Term.Lab{N.Q2()}}}}, Bk.Term.Lam{Bk.Quan.Q0{}, Bk.Term.Mat{N.WCon(), Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.Ref{N.Bool()}, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{N.Word()}, Bk.Term.Var{1n}}, Bk.Term.Enu{[N.unit()]}}}, Bk.Term.Efq{}}}, False{}}

def D.Word.Con() -> Bk.Def:
  Bk.Def{N.Word.Con(), Bk.Term.All{Bk.Quan.Q0{}, Bk.Term.Ref{N.Nat()}, Bk.Term.Typ{Bk.Term.Lab{N.Q2()}}}, Bk.Term.Lam{Bk.Quan.Q0{}, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.Enu{[N.WCon()]}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{N.Word.Con.arms()}, Bk.Term.Var{1n}}, Bk.Term.Var{0n}}}}, False{}}

def D.Word() -> Bk.Def:
  Bk.Def{N.Word(), Bk.Term.All{Bk.Quan.Q1{}, Bk.Term.Ref{N.Nat()}, Bk.Term.Typ{Bk.Term.Lab{N.Q2()}}}, Bk.Term.Prj{Bk.Term.Mat{N.Zero(), Bk.Term.Mat{N.unit(), Bk.Term.Ref{N.Word.Nil()}, Bk.Term.Efq{}}, Bk.Term.Mat{N.Succ(), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{N.unit(), Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{N.Word.Con()}, Bk.Term.Var{0n}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}, False{}}

def D.Bool.arms() -> Bk.Def:
  Bk.Def{N.Bool.arms(), Bk.Term.All{Bk.Quan.Q1{}, Bk.Term.Enu{[N.False(), N.True()]}, Bk.Term.Typ{Bk.Term.Lab{N.Q2()}}}, Bk.Term.Mat{N.False(), Bk.Term.Enu{[N.unit()]}, Bk.Term.Mat{N.True(), Bk.Term.Enu{[N.unit()]}, Bk.Term.Efq{}}}, False{}}

def D.Bool() -> Bk.Def:
  Bk.Def{N.Bool(), Bk.Term.Typ{Bk.Term.Lab{N.Q2()}}, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.Enu{[N.False(), N.True()]}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{N.Bool.arms()}, Bk.Term.Var{0n}}}, False{}}

def D.Nat.arms() -> Bk.Def:
  Bk.Def{N.Nat.arms(), Bk.Term.All{Bk.Quan.Q1{}, Bk.Term.Enu{[N.Zero(), N.Succ()]}, Bk.Term.Typ{Bk.Term.Lab{N.Q2()}}}, Bk.Term.Mat{N.Zero(), Bk.Term.Enu{[N.unit()]}, Bk.Term.Mat{N.Succ(), Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.Ref{N.Nat()}, Bk.Term.Enu{[N.unit()]}}, Bk.Term.Efq{}}}, False{}}

def D.Nat() -> Bk.Def:
  Bk.Def{N.Nat(), Bk.Term.Typ{Bk.Term.Lab{N.Q2()}}, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.Enu{[N.Zero(), N.Succ()]}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{N.Nat.arms()}, Bk.Term.Var{0n}}}, False{}}

def D.List.arms() -> Bk.Def:
  Bk.Def{N.List.arms(), Bk.Term.All{Bk.Quan.Q0{}, Bk.Term.Enu{[N.Q0(), N.Q1(), N.Q2()]}, Bk.Term.All{Bk.Quan.Q0{}, Bk.Term.Typ{Bk.Term.Var{0n}}, Bk.Term.All{Bk.Quan.Q1{}, Bk.Term.Enu{[N.Nil(), N.Con()]}, Bk.Term.Typ{Bk.Term.Var{2n}}}}}, Bk.Term.Lam{Bk.Quan.Q0{}, Bk.Term.Lam{Bk.Quan.Q0{}, Bk.Term.Mat{N.Nil(), Bk.Term.Enu{[N.unit()]}, Bk.Term.Mat{N.Con(), Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{N.List()}, Bk.Term.Var{2n}}, Bk.Term.Var{1n}}, Bk.Term.Enu{[N.unit()]}}}, Bk.Term.Efq{}}}}}, False{}}

def D.List() -> Bk.Def:
  Bk.Def{N.List(), Bk.Term.All{Bk.Quan.Q0{}, Bk.Term.Enu{[N.Q0(), N.Q1(), N.Q2()]}, Bk.Term.All{Bk.Quan.Q0{}, Bk.Term.Typ{Bk.Term.Var{0n}}, Bk.Term.Typ{Bk.Term.Var{1n}}}}, Bk.Term.Lam{Bk.Quan.Q0{}, Bk.Term.Lam{Bk.Quan.Q0{}, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.Enu{[N.Nil(), N.Con()]}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{N.List.arms()}, Bk.Term.Var{2n}}, Bk.Term.Var{1n}}, Bk.Term.Var{0n}}}}}, False{}}

# the book
def Defs() -> List<&2, Bk.Def>:
  [D.app(), D.twice(), D.main(), D.Word.Nil.arms(), D.Word.Nil(), D.Word.Con.arms(), D.Word.Con(), D.Word(), D.Bool.arms(), D.Bool(), D.Nat.arms(), D.Nat(), D.List.arms(), D.List()]

# The compiler
# ------------

# the linker takes the bodies bs of a program for many lanes, at the first try of the compiler
def Coded(+bs: List<&2, Cd.Body>) -> Data:
  Sigma<&2, &2, List<&2, U32>, code => {Bg.Program.code(bs, True{}, Lk.Top(bs), Bui.Locals.few()) == Some{code} : Maybe<&2, List<&2, U32>>}>

# what the compiler knows of the book, when its optimizer may put n calls in place, and fd says that our solver finds the book
def Known(+n: Nat, +fd: Bool) -> Bd.Known:
  Bd.Known.of.with(~Tune.limits(), n, Defs(), Bd.Defs.of(Defs()), fd)

# all its bodies: those of its homes, the runtime and its start
def Bodies(+n: Nat, +fd: Bool) -> List<&2, Cd.Body>:
  Bg.Book.bodies(Rl.Runtime.funs(Bg.Layout()), Bd.Defs.of(Defs()), Known(n, fd))

# all bodies that the linker gets of the program
def Got(+fd: Bool) -> List<&2, Cd.Body>:
  Bg.Bodies.bulk(Bodies(1000n, fd))

# FACT: they have a fork, and frames of at most 256 words. So the program is one for many lanes
def many(+fd: Bool) -> {Bool.and(Bg.Bodies.fork(Bodies(1000n, fd)), Nat.is_le(Lk.Top(Got(fd)), 256n)) == True{} : Bool}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

# FACT: the frames fit
def top(+fd: Bool) -> {Nat.is_le(Lk.Top(Got(fd)), U32.to_nat(Lk.Cap(Bui.Locals.few()))) == True{} : Bool}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

# FACT: no two bodies have the same name
def apart(+fd: Bool) -> {Tk.Apart(Tk.Keys(Lk.All(Got(fd), True{}))) == True{} : Bool}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

# FACT: the labels have their room
def labels(+fd: Bool) -> {Lin.Labels.fit(Lk.Labels(Got(fd), True{})) == True{} : Bool}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

# FACT: the words of the code are fewer than the host takes
def few(+fd: Bool) -> {Nat.is_le(Nat.add(5n, Z.Lens(Lk.All(Got(fd), True{}))), U32.to_nat(Lin.Code.limit())) == True{} : Bool}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def coded.of(+bs: List<&2, Cd.Body>, +top: {Nat.is_le(Lk.Top(bs), U32.to_nat(Lk.Cap(Bui.Locals.few()))) == True{} : Bool}, +names: {Tk.Apart(Tk.Keys(Lk.All(bs, True{}))) == True{} : Bool}, +ls: {Lin.Labels.fit(Lk.Labels(bs, True{})) == True{} : Bool},
  +w: Tk.Few(bs, True{}, Lin.Code.limit())) -> Coded(bs):
  (Tk.Code(Lk.All(bs, True{}), U32.from_nat(Lk.Top(bs)), Lk.Places(bs, True{})), Tk.taken(bs, True{}, Bui.Locals.few(), top, names, ls, w))

# FACT: the linker gives a code for many lanes, whether our solver finds the book or not. This is the premise of `runs` of ./lanes_session.bend on the code
def coded(+fd: Bool) -> Coded(Got(fd)):
  coded.of(Got(fd), top(fd), apart(fd), labels(fd), few(fd))

# The compiler itself asks our solver for fd
# ------------------------------------------

# what is made of the book ds, of which kn is known, is a program for many lanes, and the linker takes it
def Taken(+ds: List<&2, Bk.Def>, +kn: Bd.Known) -> Data:
  K.P2({Bool.and(Bg.Bodies.fork(Bg.Book.bodies(Rl.Runtime.funs(Bg.Layout()), Bd.Defs.of(ds), kn)), Nat.is_le(Lk.Top(Bg.Bodies.bulk(Bg.Book.bodies(Rl.Runtime.funs(Bg.Layout()), Bd.Defs.of(ds), kn))), 256n)) == True{} : Bool},
    Coded(Bg.Bodies.bulk(Bg.Book.bodies(Rl.Runtime.funs(Bg.Layout()), Bd.Defs.of(ds), kn))))

# ds is a variable here, so that no step of our solver on the book is computed
def taken.of(+n: Nat, +ds: List<&2, Bk.Def>, h: @+fd: Bool -> Taken(ds, Bd.Known.of.with(~Tune.limits(), n, ds, Bd.Defs.of(ds), fd))) -> Taken(ds, Bd.Known.of(~Tune.limits(), n, ds)):
  h(Fx.Book.is_found_whole(Bd.Known.work(Bd.Defs.of(ds)), ds))

# FACT: this holds for what the compiler makes of the book
def taken() -> Taken(Defs(), Bd.Known.of(~Tune.limits(), 1000n, Defs())):
  taken.of(1000n, Defs(), fd => (many(fd), coded(fd)))
