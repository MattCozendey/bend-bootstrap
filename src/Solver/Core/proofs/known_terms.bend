import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/numop.bend as Q
import ./meaning.bend as Mg
import ../../../Shared/proofs/nums.bend as Nu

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

# Q0, Q1, Q2, (), Succ, Zero, Nat.add, Nat.double, Nat.cmp, Nat.sub, Nat.mul, U32.from__nat, U32.inc, Word.inc,
# U32.lit0, U32, WCon, WNil, False, True, Word.zero, Shared_2f_shared_3a_Word.from__nat, Tuple, Nat.divmod.go, Nat.divmod
def Kt.names() -> Mg.Names:
  [
    Nm([81, 48]), Nm([81, 49]), Nm([81, 50]), Nm([40, 41]), Nm([83, 117, 99, 99]), Nm([90, 101, 114, 111]),
    Nm([78, 97, 116, 46, 97, 100, 100]), Nm([78, 97, 116, 46, 100, 111, 117, 98, 108, 101]), Nm([78, 97, 116, 46, 99, 109, 112]),
    Nm([78, 97, 116, 46, 115, 117, 98]), Nm([78, 97, 116, 46, 109, 117, 108]),
    Nm([85, 51, 50, 46, 102, 114, 111, 109, 95, 95, 110, 97, 116]), Nm([85, 51, 50, 46, 105, 110, 99]), Nm([87, 111, 114, 100, 46, 105, 110, 99]), Nm([85, 51, 50, 46, 108, 105, 116, 48]), Nm([85, 51, 50]),
    Nm([87, 67, 111, 110]), Nm([87, 78, 105, 108]), Nm([70, 97, 108, 115, 101]), Nm([84, 114, 117, 101]), Nm([87, 111, 114, 100, 46, 122, 101, 114, 111]),
    Nm([83, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 51, 97, 95, 87, 111, 114, 100, 46, 102, 114, 111, 109, 95, 95, 110, 97, 116]),
    Nm([84, 117, 112, 108, 101]), Nm([78, 97, 116, 46, 100, 105, 118, 109, 111, 100, 46, 103, 111]), Nm([78, 97, 116, 46, 100, 105, 118, 109, 111, 100])]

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

# U32.from__nat
def Kt.nat() -> Bk.Term:
  Bk.Term.Prj{Bk.Term.Mat{Nm([90, 101, 114, 111]), Bk.Term.Mat{Nm([40, 41]), Bk.Term.Ref{Nm([85, 51, 50, 46, 108, 105, 116, 48])}, Bk.Term.Efq{}}, Bk.Term.Mat{Nm([83, 117, 99, 99]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Nm([85, 51, 50, 46, 105, 110, 99])}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Nm([85, 51, 50, 46, 102, 114, 111, 109, 95, 95, 110, 97, 116])}, Bk.Term.Var{0n}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}

# U32.inc
def Kt.inc() -> Bk.Term:
  Bk.Term.Prj{Bk.Term.Mat{Nm([85, 51, 50]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([85, 51, 50])}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Nm([87, 111, 114, 100, 46, 105, 110, 99])}, Mg.Sucs(Nu.n32(), Nm([83, 117, 99, 99]), Nm([40, 41]), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([90, 101, 114, 111])}, Bk.Term.Lab{Nm([40, 41])}})}, Bk.Term.Var{0n}}, Bk.Term.Lab{Nm([40, 41])}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}

# Word.inc
def Kt.step() -> Bk.Term:
  Bk.Term.Prj{Bk.Term.Mat{Nm([90, 101, 114, 111]), Bk.Term.Mat{Nm([40, 41]), Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([87, 78, 105, 108])}, Bk.Term.Lab{Nm([40, 41])}}}, Bk.Term.Efq{}}, Bk.Term.Mat{Nm([83, 117, 99, 99]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.Prj{Bk.Term.Mat{Nm([87, 67, 111, 110]), Bk.Term.Prj{Bk.Term.Prj{Bk.Term.Mat{Nm([70, 97, 108, 115, 101]), Bk.Term.Mat{Nm([40, 41]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([87, 67, 111, 110])}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([84, 114, 117, 101])}, Bk.Term.Lab{Nm([40, 41])}}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Nm([40, 41])}}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}, Bk.Term.Mat{Nm([84, 114, 117, 101]), Bk.Term.Mat{Nm([40, 41]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([87, 67, 111, 110])}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([70, 97, 108, 115, 101])}, Bk.Term.Lab{Nm([40, 41])}}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Nm([87, 111, 114, 100, 46, 105, 110, 99])}, Bk.Term.Var{1n}}, Bk.Term.Var{0n}}, Bk.Term.Lab{Nm([40, 41])}}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}, Bk.Term.Efq{}}}}}, Bk.Term.Efq{}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}

# Word.zero
def Kt.wzero() -> Bk.Term:
  Bk.Term.Prj{Bk.Term.Mat{Nm([90, 101, 114, 111]), Bk.Term.Mat{Nm([40, 41]), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([87, 78, 105, 108])}, Bk.Term.Lab{Nm([40, 41])}}, Bk.Term.Efq{}}, Bk.Term.Mat{Nm([83, 117, 99, 99]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([87, 67, 111, 110])}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([70, 97, 108, 115, 101])}, Bk.Term.Lab{Nm([40, 41])}}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Nm([87, 111, 114, 100, 46, 122, 101, 114, 111])}, Bk.Term.Var{0n}}, Bk.Term.Lab{Nm([40, 41])}}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}

# Word.from_nat of Shared
def Kt.wnat() -> Bk.Term:
  Bk.Term.Lam{Bk.Quan.Q2{}, Bk.Term.Prj{Bk.Term.Mat{Nm([90, 101, 114, 111]), Bk.Term.Mat{Nm([40, 41]), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Nm([87, 111, 114, 100, 46, 122, 101, 114, 111])}, Bk.Term.Var{0n}}, Bk.Term.Efq{}}, Bk.Term.Mat{Nm([83, 117, 99, 99]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Nm([87, 111, 114, 100, 46, 105, 110, 99])}, Bk.Term.Var{1n}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.Ref{Nm([83, 104, 97, 114, 101, 100, 95, 50, 102, 95, 115, 104, 97, 114, 101, 100, 95, 51, 97, 95, 87, 111, 114, 100, 46, 102, 114, 111, 109, 95, 95, 110, 97, 116])}, Bk.Term.Var{1n}}, Bk.Term.Var{0n}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}}

# Nat.divmod.go
def Kt.divgo() -> Bk.Term:
  Bk.Term.Prj{Bk.Term.Mat{Nm([90, 101, 114, 111]), Bk.Term.Mat{Nm([40, 41]), Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([84, 117, 112, 108, 101])}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Nm([40, 41])}}}}}}}, Bk.Term.Efq{}}, Bk.Term.Mat{Nm([83, 117, 99, 99]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q2{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.Prj{Bk.Term.Mat{Nm([90, 101, 114, 111]), Bk.Term.Mat{Nm([40, 41]), Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Nm([78, 97, 116, 46, 100, 105, 118, 109, 111, 100, 46, 103, 111])}, Bk.Term.Var{2n}}, Bk.Term.Var{0n}}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([83, 117, 99, 99])}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Lab{Nm([40, 41])}}}}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([90, 101, 114, 111])}, Bk.Term.Lab{Nm([40, 41])}}}}}, Bk.Term.Efq{}}, Bk.Term.Mat{Nm([83, 117, 99, 99]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Nm([78, 97, 116, 46, 100, 105, 118, 109, 111, 100, 46, 103, 111])}, Bk.Term.Var{3n}}, Bk.Term.Var{2n}}, Bk.Term.Var{1n}}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([83, 117, 99, 99])}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Nm([40, 41])}}}}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}

# Nat.divmod
def Kt.divmod() -> Bk.Term:
  Bk.Term.Lam{Bk.Quan.Q2{}, Bk.Term.Prj{Bk.Term.Mat{Nm([90, 101, 114, 111]), Bk.Term.Mat{Nm([40, 41]), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([84, 117, 112, 108, 101])}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([90, 101, 114, 111])}, Bk.Term.Lab{Nm([40, 41])}}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Nm([40, 41])}}}}, Bk.Term.Efq{}}, Bk.Term.Mat{Nm([83, 117, 99, 99]), Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{Nm([40, 41]), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Nm([78, 97, 116, 46, 100, 105, 118, 109, 111, 100, 46, 103, 111])}, Bk.Term.Var{1n}}, Bk.Term.Var{0n}}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([90, 101, 114, 111])}, Bk.Term.Lab{Nm([40, 41])}}}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Nm([90, 101, 114, 111])}, Bk.Term.Lab{Nm([40, 41])}}}, Bk.Term.Efq{}}}}, Bk.Term.Efq{}}}}}

# The literals of U32
# -------------------

def Kt.pair(a: Bk.Term, b: Bk.Term) -> Bk.Term:
  Bk.Term.Tup{Bk.Quan.Q1{}, a, b}

def Kt.end() -> Bk.Term:
  Bk.Term.Lab{Nm([40, 41])}

def Kt.bit(b: Bool) -> Bk.Term:
  match b:
    case True{}:
      Kt.pair(Bk.Term.Lab{Nm([84, 114, 117, 101])}, Kt.end())
    case False{}:
      Kt.pair(Bk.Term.Lab{Nm([70, 97, 108, 115, 101])}, Kt.end())

# the word of the n lowest bits of k
def Kt.word(n: Nat, +k: Nat) -> Bk.Term:
  match n:
    case 0n:
      Kt.pair(Bk.Term.Lab{Nm([87, 78, 105, 108])}, Kt.end())
    case 1n+p:
      Kt.pair(Bk.Term.Lab{Nm([87, 67, 111, 110])}, Kt.pair(Kt.bit(Q.odd(k)), Kt.pair(Kt.word(p, Q.half(k)), Kt.end())))

def Kt.u32(k: Nat) -> Bk.Term:
  Kt.pair(Bk.Term.Lab{Nm([85, 51, 50])}, Kt.pair(Kt.word(Nu.n32(), k), Kt.end()))
