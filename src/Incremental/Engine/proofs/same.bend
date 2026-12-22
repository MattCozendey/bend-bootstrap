# The engine: the tests of equality
# =================================
#
# What a test takes for equal is equal.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg

def nat.eq(a: Nat, b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      K.ff({0n == 1n+q : Nat}, h)
    case 1n+p 0n:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, x => 1n+x, p, q, nat.eq(p, q, h))

def bool.eq(x: Bool, y: Bool, +h: {Eg.Bool.same(x, y) == True{} : Bool}) -> {x == y : Bool}:
  match x y:
    case True{} True{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} False{}:
      {==}
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)

def quan.eq(x: Bk.Quan, y: Bk.Quan, +h: {Eg.Quan.same(x, y) == True{} : Bool}) -> {x == y : Bk.Quan}:
  match x y:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.ff({Bk.Quan.Q0{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.ff({Bk.Quan.Q0{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.ff({Bk.Quan.Q1{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.ff({Bk.Quan.Q1{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.ff({Bk.Quan.Q2{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.ff({Bk.Quan.Q2{} == Bk.Quan.Q1{} : Bk.Quan}, h)

def names.eq(x: List<&2, List<&2, Word(8n)>>, y: List<&2, List<&2, Word(8n)>>, +h: {Eg.Names.same(x, y) == True{} : Bool}) -> {x == y : List<&2, List<&2, Word(8n)>>}:
  match x y:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{d0, d1}:
      K.ff({Nil{} == Con{d0, d1} : List<&2, List<&2, Word(8n)>>}, h)
    case Con{+a0, +a1} Con{+b0, +b1}:
      %Np.name.eq(a0, b0, K.and.l(Sd.Name.is_eq(a0, b0), Eg.Names.same(a1, b1), h)) : {Con{a0, a1} == Con{_, b1} : List<&2, List<&2, Word(8n)>>}
      %names.eq(a1, b1, K.and.r(Sd.Name.is_eq(a0, b0), Eg.Names.same(a1, b1), h)) : {Con{a0, a1} == Con{a0, _} : List<&2, List<&2, Word(8n)>>}
      {==}
    case Con{c0, c1} Nil{}:
      K.ff({Con{c0, c1} == Nil{} : List<&2, List<&2, Word(8n)>>}, h)

def term.eq(x: Bk.Term, y: Bk.Term, +h: {Eg.Term.same(x, y) == True{} : Bool}) -> {x == y : Bk.Term}:
  match x y:
    case Bk.Term.Var{+a0} Bk.Term.Var{+b0}:
      %nat.eq(a0, b0, h) : {Bk.Term.Var{a0} == Bk.Term.Var{_} : Bk.Term}
      {==}
    case Bk.Term.Var{c0} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.Var{c0} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.Var{c0} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Var{c0} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.Var{c0} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.Var{c0} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Var{c0} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.Var{c0} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Var{c0} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Var{c0} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Var{c0} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.Var{c0} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.Var{c0} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.Var{c0} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Var{c0} Bk.Term.Efq{}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Var{c0} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Var{c0} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Var{c0} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.Var{c0} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Ref{+a0} Bk.Term.Ref{+b0}:
      %Np.name.eq(a0, b0, h) : {Bk.Term.Ref{a0} == Bk.Term.Ref{_} : Bk.Term}
      {==}
    case Bk.Term.Ref{c0} Bk.Term.Var{d0}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.Ref{c0} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.Ref{c0} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Ref{c0} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.Ref{c0} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.Ref{c0} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Ref{c0} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.Ref{c0} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Ref{c0} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Ref{c0} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Ref{c0} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.Ref{c0} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.Ref{c0} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.Ref{c0} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Ref{c0} Bk.Term.Efq{}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Ref{c0} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Ref{c0} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Ref{c0} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.Ref{c0} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Ann{+a0, +a1} Bk.Term.Ann{+b0, +b1}:
      %term.eq(a0, b0, K.and.l(Eg.Term.same(a0, b0), Eg.Term.same(a1, b1), h)) : {Bk.Term.Ann{a0, a1} == Bk.Term.Ann{_, b1} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Eg.Term.same(a0, b0), Eg.Term.same(a1, b1), h)) : {Bk.Term.Ann{a0, a1} == Bk.Term.Ann{a0, _} : Bk.Term}
      {==}
    case Bk.Term.Ann{c0, c1} Bk.Term.Var{d0}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.Ann{c0, c1} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.Ann{c0, c1} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Ann{c0, c1} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.Ann{c0, c1} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.Ann{c0, c1} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Ann{c0, c1} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.Ann{c0, c1} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Ann{c0, c1} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Ann{c0, c1} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Ann{c0, c1} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.Ann{c0, c1} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.Ann{c0, c1} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.Ann{c0, c1} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Ann{c0, c1} Bk.Term.Efq{}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Ann{c0, c1} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Ann{c0, c1} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Ann{c0, c1} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.Ann{c0, c1} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Let{+a0, +a1, +a2} Bk.Term.Let{+b0, +b1, +b2}:
      %quan.eq(a0, b0, K.and.l(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1), K.and.l(Bool.and(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h))) : {Bk.Term.Let{a0, a1, a2} == Bk.Term.Let{_, b1, b2} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1), K.and.l(Bool.and(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h))) : {Bk.Term.Let{a0, a1, a2} == Bk.Term.Let{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, K.and.r(Bool.and(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h)) : {Bk.Term.Let{a0, a1, a2} == Bk.Term.Let{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.Let{c0, c1, c2} Bk.Term.Var{d0}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.Let{c0, c1, c2} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.Let{c0, c1, c2} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.Let{c0, c1, c2} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.Let{c0, c1, c2} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.Let{c0, c1, c2} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Let{c0, c1, c2} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.Let{c0, c1, c2} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Let{c0, c1, c2} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Let{c0, c1, c2} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Let{c0, c1, c2} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.Let{c0, c1, c2} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.Let{c0, c1, c2} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.Let{c0, c1, c2} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Let{c0, c1, c2} Bk.Term.Efq{}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Let{c0, c1, c2} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Let{c0, c1, c2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Let{c0, c1, c2} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.Let{c0, c1, c2} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Typ{+a0} Bk.Term.Typ{+b0}:
      %term.eq(a0, b0, h) : {Bk.Term.Typ{a0} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Typ{c0} Bk.Term.Var{d0}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.Typ{c0} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.Typ{c0} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.Typ{c0} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Typ{c0} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.Typ{c0} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Typ{c0} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.Typ{c0} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Typ{c0} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Typ{c0} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Typ{c0} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.Typ{c0} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.Typ{c0} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.Typ{c0} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Typ{c0} Bk.Term.Efq{}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Typ{c0} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Typ{c0} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Typ{c0} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.Typ{c0} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Min{+a0, +a1} Bk.Term.Min{+b0, +b1}:
      %term.eq(a0, b0, K.and.l(Eg.Term.same(a0, b0), Eg.Term.same(a1, b1), h)) : {Bk.Term.Min{a0, a1} == Bk.Term.Min{_, b1} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Eg.Term.same(a0, b0), Eg.Term.same(a1, b1), h)) : {Bk.Term.Min{a0, a1} == Bk.Term.Min{a0, _} : Bk.Term}
      {==}
    case Bk.Term.Min{c0, c1} Bk.Term.Var{d0}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.Min{c0, c1} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.Min{c0, c1} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.Min{c0, c1} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Min{c0, c1} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.Min{c0, c1} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Min{c0, c1} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.Min{c0, c1} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Min{c0, c1} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Min{c0, c1} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Min{c0, c1} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.Min{c0, c1} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.Min{c0, c1} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.Min{c0, c1} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Min{c0, c1} Bk.Term.Efq{}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Min{c0, c1} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Min{c0, c1} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Min{c0, c1} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.Min{c0, c1} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.All{+a0, +a1, +a2} Bk.Term.All{+b0, +b1, +b2}:
      %quan.eq(a0, b0, K.and.l(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1), K.and.l(Bool.and(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h))) : {Bk.Term.All{a0, a1, a2} == Bk.Term.All{_, b1, b2} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1), K.and.l(Bool.and(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h))) : {Bk.Term.All{a0, a1, a2} == Bk.Term.All{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, K.and.r(Bool.and(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h)) : {Bk.Term.All{a0, a1, a2} == Bk.Term.All{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.All{c0, c1, c2} Bk.Term.Var{d0}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.All{c0, c1, c2} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.All{c0, c1, c2} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.All{c0, c1, c2} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.All{c0, c1, c2} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.All{c0, c1, c2} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.All{c0, c1, c2} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.All{c0, c1, c2} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.All{c0, c1, c2} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.All{c0, c1, c2} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.All{c0, c1, c2} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.All{c0, c1, c2} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.All{c0, c1, c2} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.All{c0, c1, c2} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.All{c0, c1, c2} Bk.Term.Efq{}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.All{c0, c1, c2} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.All{c0, c1, c2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.All{c0, c1, c2} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.All{c0, c1, c2} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Lam{+a0, +a1} Bk.Term.Lam{+b0, +b1}:
      %quan.eq(a0, b0, K.and.l(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1), h)) : {Bk.Term.Lam{a0, a1} == Bk.Term.Lam{_, b1} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1), h)) : {Bk.Term.Lam{a0, a1} == Bk.Term.Lam{a0, _} : Bk.Term}
      {==}
    case Bk.Term.Lam{c0, c1} Bk.Term.Var{d0}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.Lam{c0, c1} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.Lam{c0, c1} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.Lam{c0, c1} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Lam{c0, c1} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.Lam{c0, c1} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.Lam{c0, c1} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Lam{c0, c1} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Lam{c0, c1} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Lam{c0, c1} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Lam{c0, c1} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.Lam{c0, c1} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.Lam{c0, c1} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.Lam{c0, c1} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Lam{c0, c1} Bk.Term.Efq{}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Lam{c0, c1} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Lam{c0, c1} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Lam{c0, c1} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.Lam{c0, c1} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.App{+a0, +a1, +a2} Bk.Term.App{+b0, +b1, +b2}:
      %quan.eq(a0, b0, K.and.l(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1), K.and.l(Bool.and(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h))) : {Bk.Term.App{a0, a1, a2} == Bk.Term.App{_, b1, b2} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1), K.and.l(Bool.and(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h))) : {Bk.Term.App{a0, a1, a2} == Bk.Term.App{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, K.and.r(Bool.and(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h)) : {Bk.Term.App{a0, a1, a2} == Bk.Term.App{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.App{c0, c1, c2} Bk.Term.Var{d0}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.App{c0, c1, c2} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.App{c0, c1, c2} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.App{c0, c1, c2} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.App{c0, c1, c2} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.App{c0, c1, c2} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.App{c0, c1, c2} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.App{c0, c1, c2} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.App{c0, c1, c2} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.App{c0, c1, c2} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.App{c0, c1, c2} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.App{c0, c1, c2} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.App{c0, c1, c2} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.App{c0, c1, c2} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.App{c0, c1, c2} Bk.Term.Efq{}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.App{c0, c1, c2} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.App{c0, c1, c2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.App{c0, c1, c2} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.App{c0, c1, c2} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Sig{+a0, +a1, +a2} Bk.Term.Sig{+b0, +b1, +b2}:
      %quan.eq(a0, b0, K.and.l(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1), K.and.l(Bool.and(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h))) : {Bk.Term.Sig{a0, a1, a2} == Bk.Term.Sig{_, b1, b2} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1), K.and.l(Bool.and(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h))) : {Bk.Term.Sig{a0, a1, a2} == Bk.Term.Sig{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, K.and.r(Bool.and(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h)) : {Bk.Term.Sig{a0, a1, a2} == Bk.Term.Sig{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.Var{d0}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.Efq{}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Sig{c0, c1, c2} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.Sig{c0, c1, c2} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Tup{+a0, +a1, +a2} Bk.Term.Tup{+b0, +b1, +b2}:
      %quan.eq(a0, b0, K.and.l(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1), K.and.l(Bool.and(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h))) : {Bk.Term.Tup{a0, a1, a2} == Bk.Term.Tup{_, b1, b2} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1), K.and.l(Bool.and(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h))) : {Bk.Term.Tup{a0, a1, a2} == Bk.Term.Tup{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, K.and.r(Bool.and(Eg.Quan.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h)) : {Bk.Term.Tup{a0, a1, a2} == Bk.Term.Tup{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.Var{d0}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.Efq{}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Tup{c0, c1, c2} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.Tup{c0, c1, c2} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Prj{+a0} Bk.Term.Prj{+b0}:
      %term.eq(a0, b0, h) : {Bk.Term.Prj{a0} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Prj{c0} Bk.Term.Var{d0}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.Prj{c0} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.Prj{c0} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.Prj{c0} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Prj{c0} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.Prj{c0} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.Prj{c0} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Prj{c0} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.Prj{c0} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Prj{c0} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Prj{c0} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Prj{c0} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.Prj{c0} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.Prj{c0} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Prj{c0} Bk.Term.Efq{}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Prj{c0} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Prj{c0} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Prj{c0} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.Prj{c0} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Enu{+a0} Bk.Term.Enu{+b0}:
      %names.eq(a0, b0, h) : {Bk.Term.Enu{a0} == Bk.Term.Enu{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{c0} Bk.Term.Var{d0}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.Enu{c0} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.Enu{c0} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.Enu{c0} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Enu{c0} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.Enu{c0} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.Enu{c0} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Enu{c0} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.Enu{c0} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Enu{c0} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Enu{c0} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Enu{c0} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.Enu{c0} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.Enu{c0} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Enu{c0} Bk.Term.Efq{}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Enu{c0} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Enu{c0} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Enu{c0} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.Enu{c0} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Lab{+a0} Bk.Term.Lab{+b0}:
      %Np.name.eq(a0, b0, h) : {Bk.Term.Lab{a0} == Bk.Term.Lab{_} : Bk.Term}
      {==}
    case Bk.Term.Lab{c0} Bk.Term.Var{d0}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.Lab{c0} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.Lab{c0} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.Lab{c0} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Lab{c0} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.Lab{c0} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.Lab{c0} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Lab{c0} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.Lab{c0} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Lab{c0} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Lab{c0} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Lab{c0} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.Lab{c0} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.Lab{c0} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Lab{c0} Bk.Term.Efq{}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Lab{c0} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Lab{c0} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Lab{c0} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.Lab{c0} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Mat{+a0, +a1, +a2} Bk.Term.Mat{+b0, +b1, +b2}:
      %Np.name.eq(a0, b0, K.and.l(Sd.Name.is_eq(a0, b0), Eg.Term.same(a1, b1), K.and.l(Bool.and(Sd.Name.is_eq(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h))) : {Bk.Term.Mat{a0, a1, a2} == Bk.Term.Mat{_, b1, b2} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Sd.Name.is_eq(a0, b0), Eg.Term.same(a1, b1), K.and.l(Bool.and(Sd.Name.is_eq(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h))) : {Bk.Term.Mat{a0, a1, a2} == Bk.Term.Mat{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, K.and.r(Bool.and(Sd.Name.is_eq(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h)) : {Bk.Term.Mat{a0, a1, a2} == Bk.Term.Mat{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.Var{d0}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.Efq{}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Mat{c0, c1, c2} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.Mat{c0, c1, c2} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Efq{}:
      {==}
    case Bk.Term.Efq{} Bk.Term.Var{d0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Eql{+a0, +a1, +a2} Bk.Term.Eql{+b0, +b1, +b2}:
      %term.eq(a0, b0, K.and.l(Eg.Term.same(a0, b0), Eg.Term.same(a1, b1), K.and.l(Bool.and(Eg.Term.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h))) : {Bk.Term.Eql{a0, a1, a2} == Bk.Term.Eql{_, b1, b2} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Eg.Term.same(a0, b0), Eg.Term.same(a1, b1), K.and.l(Bool.and(Eg.Term.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h))) : {Bk.Term.Eql{a0, a1, a2} == Bk.Term.Eql{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, K.and.r(Bool.and(Eg.Term.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h)) : {Bk.Term.Eql{a0, a1, a2} == Bk.Term.Eql{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.Var{d0}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.Efq{}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Eql{c0, c1, c2} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.Eql{c0, c1, c2} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rfl{} Bk.Term.Var{d0}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Efq{}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Rwt{d0, d1, d2}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Rwt{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Rwt{+a0, +a1, +a2} Bk.Term.Rwt{+b0, +b1, +b2}:
      %term.eq(a0, b0, K.and.l(Eg.Term.same(a0, b0), Eg.Term.same(a1, b1), K.and.l(Bool.and(Eg.Term.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h))) : {Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Rwt{_, b1, b2} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Eg.Term.same(a0, b0), Eg.Term.same(a1, b1), K.and.l(Bool.and(Eg.Term.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h))) : {Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Rwt{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, K.and.r(Bool.and(Eg.Term.same(a0, b0), Eg.Term.same(a1, b1)), Eg.Term.same(a2, b2), h)) : {Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Rwt{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.Var{d0}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.Var{d0} : Bk.Term}, h)
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.Ref{d0}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.Ref{d0} : Bk.Term}, h)
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.Ann{d0, d1}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.Ann{d0, d1} : Bk.Term}, h)
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.Let{d0, d1, d2}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.Let{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.Typ{d0}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.Typ{d0} : Bk.Term}, h)
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.Min{d0, d1}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.Min{d0, d1} : Bk.Term}, h)
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.All{d0, d1, d2}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.All{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.Lam{d0, d1}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.Lam{d0, d1} : Bk.Term}, h)
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.App{d0, d1, d2}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.App{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.Sig{d0, d1, d2}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.Sig{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.Tup{d0, d1, d2}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.Tup{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.Prj{d0}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.Prj{d0} : Bk.Term}, h)
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.Enu{d0}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.Enu{d0} : Bk.Term}, h)
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.Lab{d0}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.Lab{d0} : Bk.Term}, h)
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.Mat{d0, d1, d2}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.Mat{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.Efq{}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.Eql{d0, d1, d2}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.Eql{d0, d1, d2} : Bk.Term}, h)
    case Bk.Term.Rwt{c0, c1, c2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Rwt{c0, c1, c2} == Bk.Term.Rfl{} : Bk.Term}, h)

def defs.eq(x: Maybe<&2, Bk.Def>, y: Maybe<&2, Bk.Def>, +h: {Eg.Def.same(x, y) == True{} : Bool}) -> {x == y : Maybe<&2, Bk.Def>}:
  match x y:
    case None{} None{}:
      {==}
    case None{} Some{Bk.Def{d0, d1, d2, d3}}:
      K.ff({None{} == Some{Bk.Def{d0, d1, d2, d3}} : Maybe<&2, Bk.Def>}, h)
    case Some{Bk.Def{+a0, +a1, +a2, +a3}} Some{Bk.Def{+b0, +b1, +b2, +b3}}:
      %Np.name.eq(a0, b0, K.and.l(Sd.Name.is_eq(a0, b0), Eg.Term.same(a2, b2), K.and.l(Bool.and(Sd.Name.is_eq(a0, b0), Eg.Term.same(a2, b2)), Eg.Term.same(a1, b1), K.and.l(Bool.and(Bool.and(Sd.Name.is_eq(a0, b0), Eg.Term.same(a2, b2)), Eg.Term.same(a1, b1)), Eg.Bool.same(a3, b3), h)))) : {Some{Bk.Def{a0, a1, a2, a3}} == Some{Bk.Def{_, b1, b2, b3}} : Maybe<&2, Bk.Def>}
      %term.eq(a2, b2, K.and.r(Sd.Name.is_eq(a0, b0), Eg.Term.same(a2, b2), K.and.l(Bool.and(Sd.Name.is_eq(a0, b0), Eg.Term.same(a2, b2)), Eg.Term.same(a1, b1), K.and.l(Bool.and(Bool.and(Sd.Name.is_eq(a0, b0), Eg.Term.same(a2, b2)), Eg.Term.same(a1, b1)), Eg.Bool.same(a3, b3), h)))) : {Some{Bk.Def{a0, a1, a2, a3}} == Some{Bk.Def{a0, b1, _, b3}} : Maybe<&2, Bk.Def>}
      %term.eq(a1, b1, K.and.r(Bool.and(Sd.Name.is_eq(a0, b0), Eg.Term.same(a2, b2)), Eg.Term.same(a1, b1), K.and.l(Bool.and(Bool.and(Sd.Name.is_eq(a0, b0), Eg.Term.same(a2, b2)), Eg.Term.same(a1, b1)), Eg.Bool.same(a3, b3), h))) : {Some{Bk.Def{a0, a1, a2, a3}} == Some{Bk.Def{a0, _, a2, b3}} : Maybe<&2, Bk.Def>}
      %bool.eq(a3, b3, K.and.r(Bool.and(Bool.and(Sd.Name.is_eq(a0, b0), Eg.Term.same(a2, b2)), Eg.Term.same(a1, b1)), Eg.Bool.same(a3, b3), h)) : {Some{Bk.Def{a0, a1, a2, a3}} == Some{Bk.Def{a0, a1, a2, _}} : Maybe<&2, Bk.Def>}
      {==}
    case Some{Bk.Def{c0, c1, c2, c3}} None{}:
      K.ff({Some{Bk.Def{c0, c1, c2, c3}} == None{} : Maybe<&2, Bk.Def>}, h)

def sigs.eq(x: Maybe<&2, Nv.Sig>, y: Maybe<&2, Nv.Sig>, +h: {Eg.Sig.same(x, y) == True{} : Bool}) -> {x == y : Maybe<&2, Nv.Sig>}:
  match x y:
    case None{} None{}:
      {==}
    case None{} Some{Nv.Sig.run{}}:
      K.ff({None{} == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>}, h)
    case None{} Some{Nv.Sig.fun{d0}}:
      K.ff({None{} == Some{Nv.Sig.fun{d0}} : Maybe<&2, Nv.Sig>}, h)
    case Some{Nv.Sig.run{}} Some{Nv.Sig.run{}}:
      {==}
    case Some{Nv.Sig.run{}} None{}:
      K.ff({Some{Nv.Sig.run{}} == None{} : Maybe<&2, Nv.Sig>}, h)
    case Some{Nv.Sig.run{}} Some{Nv.Sig.fun{d0}}:
      K.ff({Some{Nv.Sig.run{}} == Some{Nv.Sig.fun{d0}} : Maybe<&2, Nv.Sig>}, h)
    case Some{Nv.Sig.fun{+a0}} Some{Nv.Sig.fun{+b0}}:
      %nat.eq(a0, b0, h) : {Some{Nv.Sig.fun{a0}} == Some{Nv.Sig.fun{_}} : Maybe<&2, Nv.Sig>}
      {==}
    case Some{Nv.Sig.fun{c0}} None{}:
      K.ff({Some{Nv.Sig.fun{c0}} == None{} : Maybe<&2, Nv.Sig>}, h)
    case Some{Nv.Sig.fun{c0}} Some{Nv.Sig.run{}}:
      K.ff({Some{Nv.Sig.fun{c0}} == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>}, h)

def flags.eq(x: List<&2, Bool>, y: List<&2, Bool>, +h: {Eg.Flags.same(x, y) == True{} : Bool}) -> {x == y : List<&2, Bool>}:
  match x y:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{d0, d1}:
      K.ff({Nil{} == Con{d0, d1} : List<&2, Bool>}, h)
    case Con{+a0, +a1} Con{+b0, +b1}:
      %bool.eq(a0, b0, K.and.l(Eg.Bool.same(a0, b0), Eg.Flags.same(a1, b1), h)) : {Con{a0, a1} == Con{_, b1} : List<&2, Bool>}
      %flags.eq(a1, b1, K.and.r(Eg.Bool.same(a0, b0), Eg.Flags.same(a1, b1), h)) : {Con{a0, a1} == Con{a0, _} : List<&2, Bool>}
      {==}
    case Con{c0, c1} Nil{}:
      K.ff({Con{c0, c1} == Nil{} : List<&2, Bool>}, h)
