import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Np
import ../../Compiler/Prims/proofs/same.bend as Ps
import ../impl.bend as Th
import ../claims.bend as Cl
import ../swaps.bend as Sw
import ./typed_data.bend as TD
import ./swap_rule.bend as SR

# A rule that passes the test holds
# =================================

def names.eq(x: List<&2, List<&2, Word(8n)>>, y: List<&2, List<&2, Word(8n)>>, +h: {Sw.Names.are_eq(x, y) == True{} : Bool}) -> {x == y : List<&2, List<&2, Word(8n)>>}:
  match x y:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{d0, d1}:
      K.ff({Nil{} == Con{d0, d1} : List<&2, List<&2, Word(8n)>>}, h)
    case Con{+a0, +a1} Con{+b0, +b1}:
      %Np.name.eq(a0, b0, K.and.l(Sd.Name.is_eq(a0, b0), Sw.Names.are_eq(a1, b1), h)) : {Con{a0, a1} == Con{_, b1} : List<&2, List<&2, Word(8n)>>}
      %names.eq(a1, b1, K.and.r(Sd.Name.is_eq(a0, b0), Sw.Names.are_eq(a1, b1), h)) : {Con{a0, a1} == Con{a0, _} : List<&2, List<&2, Word(8n)>>}
      {==}
    case Con{c0, c1} Nil{}:
      K.ff({Con{c0, c1} == Nil{} : List<&2, List<&2, Word(8n)>>}, h)

def term.eq(x: Bk.Term, y: Bk.Term, +h: {Sw.Term.is_eq(x, y) == True{} : Bool}) -> {x == y : Bk.Term}:
  match x y:
    case Bk.Term.Var{+a0} Bk.Term.Var{+b0}:
      %Ps.nat.eq(a0, b0, h) : {Bk.Term.Var{a0} == Bk.Term.Var{_} : Bk.Term}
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
      %term.eq(a0, b0, K.and.l(Sw.Term.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), h)) : {Bk.Term.Ann{a0, a1} == Bk.Term.Ann{_, b1} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Sw.Term.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), h)) : {Bk.Term.Ann{a0, a1} == Bk.Term.Ann{a0, _} : Bk.Term}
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
      %SR.quan.eq(a0, b0, K.and.l(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), K.and.l(Bool.and(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h))) : {Bk.Term.Let{a0, a1, a2} == Bk.Term.Let{_, b1, b2} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), K.and.l(Bool.and(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h))) : {Bk.Term.Let{a0, a1, a2} == Bk.Term.Let{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, K.and.r(Bool.and(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h)) : {Bk.Term.Let{a0, a1, a2} == Bk.Term.Let{a0, a1, _} : Bk.Term}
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
      %term.eq(a0, b0, K.and.l(Sw.Term.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), h)) : {Bk.Term.Min{a0, a1} == Bk.Term.Min{_, b1} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Sw.Term.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), h)) : {Bk.Term.Min{a0, a1} == Bk.Term.Min{a0, _} : Bk.Term}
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
      %SR.quan.eq(a0, b0, K.and.l(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), K.and.l(Bool.and(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h))) : {Bk.Term.All{a0, a1, a2} == Bk.Term.All{_, b1, b2} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), K.and.l(Bool.and(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h))) : {Bk.Term.All{a0, a1, a2} == Bk.Term.All{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, K.and.r(Bool.and(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h)) : {Bk.Term.All{a0, a1, a2} == Bk.Term.All{a0, a1, _} : Bk.Term}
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
      %SR.quan.eq(a0, b0, K.and.l(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), h)) : {Bk.Term.Lam{a0, a1} == Bk.Term.Lam{_, b1} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), h)) : {Bk.Term.Lam{a0, a1} == Bk.Term.Lam{a0, _} : Bk.Term}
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
      %SR.quan.eq(a0, b0, K.and.l(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), K.and.l(Bool.and(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h))) : {Bk.Term.App{a0, a1, a2} == Bk.Term.App{_, b1, b2} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), K.and.l(Bool.and(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h))) : {Bk.Term.App{a0, a1, a2} == Bk.Term.App{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, K.and.r(Bool.and(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h)) : {Bk.Term.App{a0, a1, a2} == Bk.Term.App{a0, a1, _} : Bk.Term}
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
      %SR.quan.eq(a0, b0, K.and.l(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), K.and.l(Bool.and(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h))) : {Bk.Term.Sig{a0, a1, a2} == Bk.Term.Sig{_, b1, b2} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), K.and.l(Bool.and(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h))) : {Bk.Term.Sig{a0, a1, a2} == Bk.Term.Sig{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, K.and.r(Bool.and(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h)) : {Bk.Term.Sig{a0, a1, a2} == Bk.Term.Sig{a0, a1, _} : Bk.Term}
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
      %SR.quan.eq(a0, b0, K.and.l(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), K.and.l(Bool.and(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h))) : {Bk.Term.Tup{a0, a1, a2} == Bk.Term.Tup{_, b1, b2} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), K.and.l(Bool.and(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h))) : {Bk.Term.Tup{a0, a1, a2} == Bk.Term.Tup{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, K.and.r(Bool.and(Th.Quan.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h)) : {Bk.Term.Tup{a0, a1, a2} == Bk.Term.Tup{a0, a1, _} : Bk.Term}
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
      %Np.name.eq(a0, b0, K.and.l(Sd.Name.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), K.and.l(Bool.and(Sd.Name.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h))) : {Bk.Term.Mat{a0, a1, a2} == Bk.Term.Mat{_, b1, b2} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Sd.Name.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), K.and.l(Bool.and(Sd.Name.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h))) : {Bk.Term.Mat{a0, a1, a2} == Bk.Term.Mat{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, K.and.r(Bool.and(Sd.Name.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h)) : {Bk.Term.Mat{a0, a1, a2} == Bk.Term.Mat{a0, a1, _} : Bk.Term}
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
      %term.eq(a0, b0, K.and.l(Sw.Term.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), K.and.l(Bool.and(Sw.Term.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h))) : {Bk.Term.Eql{a0, a1, a2} == Bk.Term.Eql{_, b1, b2} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Sw.Term.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), K.and.l(Bool.and(Sw.Term.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h))) : {Bk.Term.Eql{a0, a1, a2} == Bk.Term.Eql{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, K.and.r(Bool.and(Sw.Term.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h)) : {Bk.Term.Eql{a0, a1, a2} == Bk.Term.Eql{a0, a1, _} : Bk.Term}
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
      %term.eq(a0, b0, K.and.l(Sw.Term.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), K.and.l(Bool.and(Sw.Term.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h))) : {Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Rwt{_, b1, b2} : Bk.Term}
      %term.eq(a1, b1, K.and.r(Sw.Term.is_eq(a0, b0), Sw.Term.is_eq(a1, b1), K.and.l(Bool.and(Sw.Term.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h))) : {Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Rwt{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, K.and.r(Bool.and(Sw.Term.is_eq(a0, b0), Sw.Term.is_eq(a1, b1)), Sw.Term.is_eq(a2, b2), h)) : {Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Rwt{a0, a1, _} : Bk.Term}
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

def has.of(m: Maybe<Bk.Def>, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, +T: Bk.Term, h: {Sw.Def.is_of(m, T) == True{} : Bool}, e: {Ev.Book.get(ds, k) == m : Maybe<Bk.Def>}) -> Sw.Has(ds, k, T):
  match m:
    case Some{Bk.Def{+n, +U, +v, +o}}:
      %term.eq(U, T, h) : Sw.Has(ds, k, _)
      (n, (v, (o, e)))
    case None{}:
      K.ff(Sw.Has(ds, k, T), h)

def rule.parts(+ds: List<&2, Bk.Def>, +o: Bool, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +bs: List<&2, Sw.Bind>, +b: Bk.Term, +A: Bk.Term, +R: Bk.Term, +h: {Bool.and(Bool.and(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs)), Cl.Term.is_live(ds, Sw.Binds.lam(bs, b))) == True{} : Bool}) -> Sw.Rule.Holds(ds, Sw.Rule{o, k, n, bs, b, A, R}):
  (has.of(Ev.Book.get(ds, k), ds, k, Sw.Binds.fun(bs, R), K.and.l(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A))), K.and.l(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R), K.and.l(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs), K.and.l(Bool.and(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs)), Cl.Term.is_live(ds, Sw.Binds.lam(bs, b)), h)))), {==}),
    (has.of(Ev.Book.get(ds, n), ds, n, Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)), K.and.r(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A))), K.and.l(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R), K.and.l(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs), K.and.l(Bool.and(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs)), Cl.Term.is_live(ds, Sw.Binds.lam(bs, b)), h)))), {==}),
      ((%term.eq(A, R, K.and.r(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R), K.and.l(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs), K.and.l(Bool.and(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs)), Cl.Term.is_live(ds, Sw.Binds.lam(bs, b)), h)))) : TD.ConvD<ds, A, _>; TD.ConvD.refl(ds, A)), (K.and.r(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs), K.and.l(Bool.and(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs)), Cl.Term.is_live(ds, Sw.Binds.lam(bs, b)), h)), K.and.r(Bool.and(Bool.and(Bool.and(Sw.Def.is_of(Ev.Book.get(ds, k), Sw.Binds.fun(bs, R)), Sw.Def.is_of(Ev.Book.get(ds, n), Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A)))), Sw.Term.is_eq(A, R)), Sw.Binds.fit(bs)), Cl.Term.is_live(ds, Sw.Binds.lam(bs, b)), h)))))

def rule.held(+ds: List<&2, Bk.Def>, r: Sw.Rule, h: {Sw.Rule.is_held(ds, r) == True{} : Bool}) -> Sw.Rule.Holds(ds, r):
  match r:
    case Sw.Rule{+o, +k, +n, +bs, +b, +A, +R}:
      rule.parts(ds, o, k, n, bs, b, A, R, h)

def held(+ds: List<&2, Bk.Def>, rs: List<&2, Sw.Rule>, +h: {Sw.Rules.are_held(ds, rs) == True{} : Bool}) -> Sw.Rules.Hold(ds, rs):
  match rs:
    case Nil{}:
      Unit{}
    case Con{+r, +rest}:
      (rule.held(ds, r, K.and.l(Sw.Rule.is_held(ds, r), Sw.Rules.are_held(ds, rest), h)), held(ds, rest, K.and.r(Sw.Rule.is_held(ds, r), Sw.Rules.are_held(ds, rest), h)))

def rules_held() -> Sw.Claim.held():
  ds => rs => h => held(ds, rs, h)
