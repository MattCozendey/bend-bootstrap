import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ./meaning.bend as Mg

# The bodies with a fast rule
# ===========================
#
# The terms of the token lists of ../known.bend.

def Nm(bs: List<&2, U32>) -> Mg.Name:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      Con{Sd.Byte.from_u32(b), Nm(rest)}

# Q0, Q1, Q2, (), Succ, Zero, Nat.add, Nat.double, Nat.cmp, Nat.sub, Nat.mul
def Kt.names() -> Mg.Names:
  [
    Nm([81, 48]), Nm([81, 49]), Nm([81, 50]), Nm([40, 41]), Nm([83, 117, 99, 99]), Nm([90, 101, 114, 111]),
    Nm([78, 97, 116, 46, 97, 100, 100]), Nm([78, 97, 116, 46, 100, 111, 117, 98, 108, 101]), Nm([78, 97, 116, 46, 99, 109, 112]),
    Nm([78, 97, 116, 46, 115, 117, 98]), Nm([78, 97, 116, 46, 109, 117, 108])]

def Kt.add() -> Bk.Term:
  Bk.Term.Prj{Bk.Term.Mat{Nm([90, 101, 114, 111]), Bk.Term.Mat{Nm([40, 41]), Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Var{0n}}, Bk.Term.Efq{}}, Bk.Term.Mat{Nm([83, 117, 99, 99]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([83, 117, 99, 99])}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Nm([78, 97, 116, 46, 97, 100, 100])}, Bk.Term.Var{1n}}, Bk.Term.Var{0n}}, Bk.Term.Lab{Nm([40, 41])}}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}

def Kt.double() -> Bk.Term:
  Bk.Term.Prj{Bk.Term.Mat{Nm([90, 101, 114, 111]), Bk.Term.Mat{Nm([40, 41]), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([90, 101, 114, 111])}, Bk.Term.Lab{Nm([40, 41])}}, Bk.Term.Efq{}}, Bk.Term.Mat{Nm([83, 117, 99, 99]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([83, 117, 99, 99])}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([83, 117, 99, 99])}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Nm([78, 97, 116, 46, 100, 111, 117, 98, 108, 101])}, Bk.Term.Var{0n}}, Bk.Term.Lab{Nm([40, 41])}}}, Bk.Term.Lab{Nm([40, 41])}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}

def Kt.cmp() -> Bk.Term:
  Bk.Term.Prj{Bk.Term.Mat{Nm([90, 101, 114, 111]), Bk.Term.Mat{Nm([40, 41]), Bk.Term.Prj{Bk.Term.Mat{Nm([90, 101, 114, 111]), Bk.Term.Mat{Nm([40, 41]), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([69, 81])}, Bk.Term.Lab{Nm([40, 41])}}, Bk.Term.Efq{}}, Bk.Term.Mat{Nm([83, 117, 99, 99]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([76, 84])}, Bk.Term.Lab{Nm([40, 41])}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}, Bk.Term.Mat{Nm([83, 117, 99, 99]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.Prj{Bk.Term.Mat{Nm([90, 101, 114, 111]), Bk.Term.Mat{Nm([40, 41]), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([71, 84])}, Bk.Term.Lab{Nm([40, 41])}}, Bk.Term.Efq{}}, Bk.Term.Mat{Nm([83, 117, 99, 99]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Nm([78, 97, 116, 46, 99, 109, 112])}, Bk.Term.Var{1n}}, Bk.Term.Var{0n}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}

def Kt.sub() -> Bk.Term:
  Bk.Term.Prj{Bk.Term.Mat{Nm([90, 101, 114, 111]), Bk.Term.Mat{Nm([40, 41]), Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([90, 101, 114, 111])}, Bk.Term.Lab{Nm([40, 41])}}}, Bk.Term.Efq{}}, Bk.Term.Mat{Nm([83, 117, 99, 99]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q2{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.Prj{Bk.Term.Mat{Nm([90, 101, 114, 111]), Bk.Term.Mat{Nm([40, 41]), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([83, 117, 99, 99])}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Nm([40, 41])}}}, Bk.Term.Efq{}}, Bk.Term.Mat{Nm([83, 117, 99, 99]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Nm([78, 97, 116, 46, 115, 117, 98])}, Bk.Term.Var{1n}}, Bk.Term.Var{0n}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}

def Kt.mul() -> Bk.Term:
  Bk.Term.Prj{Bk.Term.Mat{Nm([90, 101, 114, 111]), Bk.Term.Mat{Nm([40, 41]), Bk.Term.Lam{Bk.Quan.Q2{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([90, 101, 114, 111])}, Bk.Term.Lab{Nm([40, 41])}}}, Bk.Term.Efq{}}, Bk.Term.Mat{Nm([83, 117, 99, 99]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.Lam{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Nm([78, 97, 116, 46, 97, 100, 100])}, Bk.Term.Var{0n}}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Nm([78, 97, 116, 46, 109, 117, 108])}, Bk.Term.Var{1n}}, Bk.Term.Var{0n}}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}
