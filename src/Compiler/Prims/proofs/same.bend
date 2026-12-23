# Prims: the comparison of a body
# ===============================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../impl.bend as Pm
import ./kit.bend as K

def all.l(a: Bool, -b: Unit -> Bool, h: {Pm.Bool.all(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def all.r(a: Bool, -b: Unit -> Bool, h: {Pm.Bool.all(a, b) == True{} : Bool}) -> {b(Unit{}) == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({b(Unit{}) == True{} : Bool}, h)

def nat.eq(a: Nat, b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n++q:
      K.ff({0n == 1n+q : Nat}, h)
    case 1n++p 0n:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n++p 1n++q:
      Equal.cong(Nat, Nat, z => 1n+z, p, q, nat.eq(p, q, h))

def quan.eq(a: Bk.Quan, b: Bk.Quan, h: {Pm.Quan.is_eq(a, b) == True{} : Bool}) -> {a == b : Bk.Quan}:
  match a b:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.ff({Bk.Quan.Q0{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.ff({Bk.Quan.Q0{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.ff({Bk.Quan.Q1{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.ff({Bk.Quan.Q1{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.ff({Bk.Quan.Q2{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.ff({Bk.Quan.Q2{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

# terms that compare equal are equal
def term.eq(a: Bk.Term, b: Bk.Term, +h: {Pm.Term.is_eq(a, b) == True{} : Bool}) -> {a == b : Bk.Term}:
  match a b:
    case Bk.Term.Var{+x0} Bk.Term.Var{+y0}:
      +h0 = {h : {Nat.is_eq(x0, y0) == True{} : Bool}}
      %nat.eq(x0, y0, h0) : {Bk.Term.Var{x0} == Bk.Term.Var{_} : Bk.Term}
      {==}
    case Bk.Term.Var{+x0} Bk.Term.Ref{+y0}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.Ref{y0} : Bk.Term}, h)
    case Bk.Term.Var{+x0} Bk.Term.Ann{+y0, +y1}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.Ann{y0, y1} : Bk.Term}, h)
    case Bk.Term.Var{+x0} Bk.Term.Let{+y0, +y1, +y2}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.Let{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Var{+x0} Bk.Term.Typ{+y0}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.Typ{y0} : Bk.Term}, h)
    case Bk.Term.Var{+x0} Bk.Term.Min{+y0, +y1}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.Min{y0, y1} : Bk.Term}, h)
    case Bk.Term.Var{+x0} Bk.Term.All{+y0, +y1, +y2}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.All{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Var{+x0} Bk.Term.Lam{+y0, +y1}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.Lam{y0, y1} : Bk.Term}, h)
    case Bk.Term.Var{+x0} Bk.Term.App{+y0, +y1, +y2}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.App{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Var{+x0} Bk.Term.Sig{+y0, +y1, +y2}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.Sig{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Var{+x0} Bk.Term.Tup{+y0, +y1, +y2}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.Tup{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Var{+x0} Bk.Term.Prj{+y0}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.Prj{y0} : Bk.Term}, h)
    case Bk.Term.Var{+x0} Bk.Term.Enu{+y0}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.Enu{y0} : Bk.Term}, h)
    case Bk.Term.Var{+x0} Bk.Term.Lab{+y0}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.Lab{y0} : Bk.Term}, h)
    case Bk.Term.Var{+x0} Bk.Term.Mat{+y0, +y1, +y2}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.Mat{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Var{+x0} Bk.Term.Efq{}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Var{+x0} Bk.Term.Eql{+y0, +y1, +y2}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.Eql{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Var{+x0} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Var{+x0} Bk.Term.Rwt{+y0, +y1, +y2}:
      K.ff({Bk.Term.Var{x0} == Bk.Term.Rwt{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.Var{+y0}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.Var{y0} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.Ref{+y0}:
      +h0 = {h : {Sd.Name.is_eq(x0, y0) == True{} : Bool}}
      %K.name.eq(x0, y0, h0) : {Bk.Term.Ref{x0} == Bk.Term.Ref{_} : Bk.Term}
      {==}
    case Bk.Term.Ref{+x0} Bk.Term.Ann{+y0, +y1}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.Ann{y0, y1} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.Let{+y0, +y1, +y2}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.Let{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.Typ{+y0}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.Typ{y0} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.Min{+y0, +y1}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.Min{y0, y1} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.All{+y0, +y1, +y2}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.All{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.Lam{+y0, +y1}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.Lam{y0, y1} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.App{+y0, +y1, +y2}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.App{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.Sig{+y0, +y1, +y2}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.Sig{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.Tup{+y0, +y1, +y2}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.Tup{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.Prj{+y0}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.Prj{y0} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.Enu{+y0}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.Enu{y0} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.Lab{+y0}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.Lab{y0} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.Mat{+y0, +y1, +y2}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.Mat{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.Efq{}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.Eql{+y0, +y1, +y2}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.Eql{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Ref{+x0} Bk.Term.Rwt{+y0, +y1, +y2}:
      K.ff({Bk.Term.Ref{x0} == Bk.Term.Rwt{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.Var{+y0}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.Var{y0} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.Ref{+y0}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.Ref{y0} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.Ann{+y0, +y1}:
      +h0 = all.l(Pm.Term.is_eq(x0, y0), u => Pm.Term.is_eq(x1, y1), h)
      +r0 = all.r(Pm.Term.is_eq(x0, y0), u => Pm.Term.is_eq(x1, y1), h)
      +h1 = {r0 : {Pm.Term.is_eq(x1, y1) == True{} : Bool}}
      %term.eq(x0, y0, h0) : {Bk.Term.Ann{x0, x1} == Bk.Term.Ann{_, y1} : Bk.Term}
      %term.eq(x1, y1, h1) : {Bk.Term.Ann{x0, x1} == Bk.Term.Ann{x0, _} : Bk.Term}
      {==}
    case Bk.Term.Ann{+x0, +x1} Bk.Term.Let{+y0, +y1, +y2}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.Let{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.Typ{+y0}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.Typ{y0} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.Min{+y0, +y1}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.Min{y0, y1} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.All{+y0, +y1, +y2}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.All{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.Lam{+y0, +y1}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.Lam{y0, y1} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.App{+y0, +y1, +y2}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.App{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.Sig{+y0, +y1, +y2}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.Sig{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.Tup{+y0, +y1, +y2}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.Tup{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.Prj{+y0}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.Prj{y0} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.Enu{+y0}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.Enu{y0} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.Lab{+y0}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.Lab{y0} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.Mat{+y0, +y1, +y2}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.Mat{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.Efq{}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.Eql{+y0, +y1, +y2}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.Eql{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Ann{+x0, +x1} Bk.Term.Rwt{+y0, +y1, +y2}:
      K.ff({Bk.Term.Ann{x0, x1} == Bk.Term.Rwt{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.Var{+y0}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.Var{y0} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.Ref{+y0}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.Ref{y0} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.Ann{+y0, +y1}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.Ann{y0, y1} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.Let{+y0, +y1, +y2}:
      +h0 = all.l(Pm.Quan.is_eq(x0, y0), u => Pm.Bool.all(Pm.Term.is_eq(x1, y1), u => Pm.Term.is_eq(x2, y2)), h)
      +r0 = {all.r(Pm.Quan.is_eq(x0, y0), u => Pm.Bool.all(Pm.Term.is_eq(x1, y1), u => Pm.Term.is_eq(x2, y2)), h) : {Pm.Bool.all(Pm.Term.is_eq(x1, y1), u => Pm.Term.is_eq(x2, y2)) == True{} : Bool}}
      +h1 = all.l(Pm.Term.is_eq(x1, y1), u => Pm.Term.is_eq(x2, y2), r0)
      +h2 = {all.r(Pm.Term.is_eq(x1, y1), u => Pm.Term.is_eq(x2, y2), r0) : {Pm.Term.is_eq(x2, y2) == True{} : Bool}}
      %quan.eq(x0, y0, h0) : {Bk.Term.Let{x0, x1, x2} == Bk.Term.Let{_, y1, y2} : Bk.Term}
      %term.eq(x1, y1, h1) : {Bk.Term.Let{x0, x1, x2} == Bk.Term.Let{x0, _, y2} : Bk.Term}
      %term.eq(x2, y2, h2) : {Bk.Term.Let{x0, x1, x2} == Bk.Term.Let{x0, x1, _} : Bk.Term}
      {==}
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.Typ{+y0}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.Typ{y0} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.Min{+y0, +y1}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.Min{y0, y1} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.All{+y0, +y1, +y2}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.All{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.Lam{+y0, +y1}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.Lam{y0, y1} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.App{+y0, +y1, +y2}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.App{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.Sig{+y0, +y1, +y2}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.Sig{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.Tup{+y0, +y1, +y2}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.Tup{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.Prj{+y0}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.Prj{y0} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.Enu{+y0}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.Enu{y0} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.Lab{+y0}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.Lab{y0} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.Mat{+y0, +y1, +y2}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.Mat{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.Efq{}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.Eql{+y0, +y1, +y2}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.Eql{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Let{+x0, +x1, +x2} Bk.Term.Rwt{+y0, +y1, +y2}:
      K.ff({Bk.Term.Let{x0, x1, x2} == Bk.Term.Rwt{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Typ{+x0} +b0:
      K.ff({Bk.Term.Typ{x0} == b0 : Bk.Term}, h)
    case Bk.Term.Min{+x0, +x1} +b0:
      K.ff({Bk.Term.Min{x0, x1} == b0 : Bk.Term}, h)
    case Bk.Term.All{+x0, +x1, +x2} +b0:
      K.ff({Bk.Term.All{x0, x1, x2} == b0 : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.Var{+y0}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.Var{y0} : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.Ref{+y0}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.Ref{y0} : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.Ann{+y0, +y1}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.Ann{y0, y1} : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.Let{+y0, +y1, +y2}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.Let{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.Typ{+y0}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.Typ{y0} : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.Min{+y0, +y1}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.Min{y0, y1} : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.All{+y0, +y1, +y2}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.All{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.Lam{+y0, +y1}:
      +h0 = all.l(Pm.Quan.is_eq(x0, y0), u => Pm.Term.is_eq(x1, y1), h)
      +r0 = all.r(Pm.Quan.is_eq(x0, y0), u => Pm.Term.is_eq(x1, y1), h)
      +h1 = {r0 : {Pm.Term.is_eq(x1, y1) == True{} : Bool}}
      %quan.eq(x0, y0, h0) : {Bk.Term.Lam{x0, x1} == Bk.Term.Lam{_, y1} : Bk.Term}
      %term.eq(x1, y1, h1) : {Bk.Term.Lam{x0, x1} == Bk.Term.Lam{x0, _} : Bk.Term}
      {==}
    case Bk.Term.Lam{+x0, +x1} Bk.Term.App{+y0, +y1, +y2}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.App{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.Sig{+y0, +y1, +y2}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.Sig{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.Tup{+y0, +y1, +y2}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.Tup{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.Prj{+y0}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.Prj{y0} : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.Enu{+y0}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.Enu{y0} : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.Lab{+y0}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.Lab{y0} : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.Mat{+y0, +y1, +y2}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.Mat{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.Efq{}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.Eql{+y0, +y1, +y2}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.Eql{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Lam{+x0, +x1} Bk.Term.Rwt{+y0, +y1, +y2}:
      K.ff({Bk.Term.Lam{x0, x1} == Bk.Term.Rwt{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.Var{+y0}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.Var{y0} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.Ref{+y0}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.Ref{y0} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.Ann{+y0, +y1}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.Ann{y0, y1} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.Let{+y0, +y1, +y2}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.Let{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.Typ{+y0}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.Typ{y0} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.Min{+y0, +y1}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.Min{y0, y1} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.All{+y0, +y1, +y2}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.All{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.Lam{+y0, +y1}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.Lam{y0, y1} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.App{+y0, +y1, +y2}:
      +h0 = all.l(Pm.Quan.is_eq(x0, y0), u => Pm.Bool.all(Pm.Term.is_eq(x1, y1), u => Pm.Term.is_eq(x2, y2)), h)
      +r0 = all.r(Pm.Quan.is_eq(x0, y0), u => Pm.Bool.all(Pm.Term.is_eq(x1, y1), u => Pm.Term.is_eq(x2, y2)), h)
      +h1 = all.l(Pm.Term.is_eq(x1, y1), u => Pm.Term.is_eq(x2, y2), r0)
      +r1 = all.r(Pm.Term.is_eq(x1, y1), u => Pm.Term.is_eq(x2, y2), r0)
      +h2 = {r1 : {Pm.Term.is_eq(x2, y2) == True{} : Bool}}
      %quan.eq(x0, y0, h0) : {Bk.Term.App{x0, x1, x2} == Bk.Term.App{_, y1, y2} : Bk.Term}
      %term.eq(x1, y1, h1) : {Bk.Term.App{x0, x1, x2} == Bk.Term.App{x0, _, y2} : Bk.Term}
      %term.eq(x2, y2, h2) : {Bk.Term.App{x0, x1, x2} == Bk.Term.App{x0, x1, _} : Bk.Term}
      {==}
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.Sig{+y0, +y1, +y2}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.Sig{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.Tup{+y0, +y1, +y2}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.Tup{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.Prj{+y0}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.Prj{y0} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.Enu{+y0}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.Enu{y0} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.Lab{+y0}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.Lab{y0} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.Mat{+y0, +y1, +y2}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.Mat{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.Efq{}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.Eql{+y0, +y1, +y2}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.Eql{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.App{+x0, +x1, +x2} Bk.Term.Rwt{+y0, +y1, +y2}:
      K.ff({Bk.Term.App{x0, x1, x2} == Bk.Term.Rwt{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Sig{+x0, +x1, +x2} +b0:
      K.ff({Bk.Term.Sig{x0, x1, x2} == b0 : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.Var{+y0}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.Var{y0} : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.Ref{+y0}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.Ref{y0} : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.Ann{+y0, +y1}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.Ann{y0, y1} : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.Let{+y0, +y1, +y2}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.Let{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.Typ{+y0}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.Typ{y0} : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.Min{+y0, +y1}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.Min{y0, y1} : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.All{+y0, +y1, +y2}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.All{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.Lam{+y0, +y1}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.Lam{y0, y1} : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.App{+y0, +y1, +y2}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.App{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.Sig{+y0, +y1, +y2}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.Sig{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.Tup{+y0, +y1, +y2}:
      +h0 = all.l(Pm.Quan.is_eq(x0, y0), u => Pm.Bool.all(Pm.Term.is_eq(x1, y1), u => Pm.Term.is_eq(x2, y2)), h)
      +r0 = all.r(Pm.Quan.is_eq(x0, y0), u => Pm.Bool.all(Pm.Term.is_eq(x1, y1), u => Pm.Term.is_eq(x2, y2)), h)
      +h1 = all.l(Pm.Term.is_eq(x1, y1), u => Pm.Term.is_eq(x2, y2), r0)
      +r1 = all.r(Pm.Term.is_eq(x1, y1), u => Pm.Term.is_eq(x2, y2), r0)
      +h2 = {r1 : {Pm.Term.is_eq(x2, y2) == True{} : Bool}}
      %quan.eq(x0, y0, h0) : {Bk.Term.Tup{x0, x1, x2} == Bk.Term.Tup{_, y1, y2} : Bk.Term}
      %term.eq(x1, y1, h1) : {Bk.Term.Tup{x0, x1, x2} == Bk.Term.Tup{x0, _, y2} : Bk.Term}
      %term.eq(x2, y2, h2) : {Bk.Term.Tup{x0, x1, x2} == Bk.Term.Tup{x0, x1, _} : Bk.Term}
      {==}
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.Prj{+y0}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.Prj{y0} : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.Enu{+y0}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.Enu{y0} : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.Lab{+y0}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.Lab{y0} : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.Mat{+y0, +y1, +y2}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.Mat{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.Efq{}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.Eql{+y0, +y1, +y2}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.Eql{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Tup{+x0, +x1, +x2} Bk.Term.Rwt{+y0, +y1, +y2}:
      K.ff({Bk.Term.Tup{x0, x1, x2} == Bk.Term.Rwt{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.Var{+y0}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.Var{y0} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.Ref{+y0}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.Ref{y0} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.Ann{+y0, +y1}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.Ann{y0, y1} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.Let{+y0, +y1, +y2}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.Let{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.Typ{+y0}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.Typ{y0} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.Min{+y0, +y1}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.Min{y0, y1} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.All{+y0, +y1, +y2}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.All{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.Lam{+y0, +y1}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.Lam{y0, y1} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.App{+y0, +y1, +y2}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.App{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.Sig{+y0, +y1, +y2}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.Sig{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.Tup{+y0, +y1, +y2}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.Tup{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.Prj{+y0}:
      +h0 = {h : {Pm.Term.is_eq(x0, y0) == True{} : Bool}}
      %term.eq(x0, y0, h0) : {Bk.Term.Prj{x0} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Prj{+x0} Bk.Term.Enu{+y0}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.Enu{y0} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.Lab{+y0}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.Lab{y0} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.Mat{+y0, +y1, +y2}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.Mat{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.Efq{}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.Eql{+y0, +y1, +y2}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.Eql{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Prj{+x0} Bk.Term.Rwt{+y0, +y1, +y2}:
      K.ff({Bk.Term.Prj{x0} == Bk.Term.Rwt{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Enu{+x0} +b0:
      K.ff({Bk.Term.Enu{x0} == b0 : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.Var{+y0}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.Var{y0} : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.Ref{+y0}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.Ref{y0} : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.Ann{+y0, +y1}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.Ann{y0, y1} : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.Let{+y0, +y1, +y2}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.Let{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.Typ{+y0}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.Typ{y0} : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.Min{+y0, +y1}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.Min{y0, y1} : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.All{+y0, +y1, +y2}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.All{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.Lam{+y0, +y1}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.Lam{y0, y1} : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.App{+y0, +y1, +y2}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.App{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.Sig{+y0, +y1, +y2}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.Sig{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.Tup{+y0, +y1, +y2}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.Tup{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.Prj{+y0}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.Prj{y0} : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.Enu{+y0}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.Enu{y0} : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.Lab{+y0}:
      +h0 = {h : {Sd.Name.is_eq(x0, y0) == True{} : Bool}}
      %K.name.eq(x0, y0, h0) : {Bk.Term.Lab{x0} == Bk.Term.Lab{_} : Bk.Term}
      {==}
    case Bk.Term.Lab{+x0} Bk.Term.Mat{+y0, +y1, +y2}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.Mat{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.Efq{}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.Eql{+y0, +y1, +y2}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.Eql{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Lab{+x0} Bk.Term.Rwt{+y0, +y1, +y2}:
      K.ff({Bk.Term.Lab{x0} == Bk.Term.Rwt{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.Var{+y0}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.Var{y0} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.Ref{+y0}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.Ref{y0} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.Ann{+y0, +y1}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.Ann{y0, y1} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.Let{+y0, +y1, +y2}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.Let{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.Typ{+y0}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.Typ{y0} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.Min{+y0, +y1}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.Min{y0, y1} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.All{+y0, +y1, +y2}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.All{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.Lam{+y0, +y1}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.Lam{y0, y1} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.App{+y0, +y1, +y2}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.App{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.Sig{+y0, +y1, +y2}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.Sig{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.Tup{+y0, +y1, +y2}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.Tup{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.Prj{+y0}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.Prj{y0} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.Enu{+y0}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.Enu{y0} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.Lab{+y0}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.Lab{y0} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.Mat{+y0, +y1, +y2}:
      +h0 = all.l(Sd.Name.is_eq(x0, y0), u => Pm.Bool.all(Pm.Term.is_eq(x1, y1), u => Pm.Term.is_eq(x2, y2)), h)
      +r0 = all.r(Sd.Name.is_eq(x0, y0), u => Pm.Bool.all(Pm.Term.is_eq(x1, y1), u => Pm.Term.is_eq(x2, y2)), h)
      +h1 = all.l(Pm.Term.is_eq(x1, y1), u => Pm.Term.is_eq(x2, y2), r0)
      +r1 = all.r(Pm.Term.is_eq(x1, y1), u => Pm.Term.is_eq(x2, y2), r0)
      +h2 = {r1 : {Pm.Term.is_eq(x2, y2) == True{} : Bool}}
      %K.name.eq(x0, y0, h0) : {Bk.Term.Mat{x0, x1, x2} == Bk.Term.Mat{_, y1, y2} : Bk.Term}
      %term.eq(x1, y1, h1) : {Bk.Term.Mat{x0, x1, x2} == Bk.Term.Mat{x0, _, y2} : Bk.Term}
      %term.eq(x2, y2, h2) : {Bk.Term.Mat{x0, x1, x2} == Bk.Term.Mat{x0, x1, _} : Bk.Term}
      {==}
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.Efq{}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.Eql{+y0, +y1, +y2}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.Eql{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Mat{+x0, +x1, +x2} Bk.Term.Rwt{+y0, +y1, +y2}:
      K.ff({Bk.Term.Mat{x0, x1, x2} == Bk.Term.Rwt{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Var{+y0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Var{y0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Ref{+y0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Ref{y0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Ann{+y0, +y1}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Ann{y0, y1} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Let{+y0, +y1, +y2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Let{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Typ{+y0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Typ{y0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Min{+y0, +y1}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Min{y0, y1} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.All{+y0, +y1, +y2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.All{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Lam{+y0, +y1}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Lam{y0, y1} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.App{+y0, +y1, +y2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.App{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Sig{+y0, +y1, +y2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Sig{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Tup{+y0, +y1, +y2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Tup{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Prj{+y0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Prj{y0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Enu{+y0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Enu{y0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Lab{+y0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Lab{y0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Mat{+y0, +y1, +y2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Mat{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Efq{}:
      {==}
    case Bk.Term.Efq{} Bk.Term.Eql{+y0, +y1, +y2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Eql{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Rwt{+y0, +y1, +y2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Rwt{y0, y1, y2} : Bk.Term}, h)
    case Bk.Term.Eql{+x0, +x1, +x2} +b0:
      K.ff({Bk.Term.Eql{x0, x1, x2} == b0 : Bk.Term}, h)
    case Bk.Term.Rfl{} +b0:
      K.ff({Bk.Term.Rfl{} == b0 : Bk.Term}, h)
    case Bk.Term.Rwt{+x0, +x1, +x2} +b0:
      K.ff({Bk.Term.Rwt{x0, x1, x2} == b0 : Bk.Term}, h)
