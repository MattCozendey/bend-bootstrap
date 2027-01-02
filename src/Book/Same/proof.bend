import Base
import ../../Shared/shared.bend as Sd
import ../impl.bend as Bk
import ../../Compiler/Names/proof.bend as Np
import ./impl.bend as Sm
import ../../Shared/proofs/kit.bend as K1
import ../../Shared/proofs/bools.bend as Bo
import ../../Compiler/Build/proofs/kit.bend as K

# Terms that are the same are equal
# =================================


def quan.eq(x: Bk.Quan, y: Bk.Quan, +h: K1.Yes(Sm.Quan.same(x, y))) -> {x == y : Bk.Quan}:
  match x y:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K1.ff({x == y : Bk.Quan}, h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K1.ff({x == y : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K1.ff({x == y : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K1.ff({x == y : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K1.ff({x == y : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K1.ff({x == y : Bk.Quan}, h)

def then.r(a: Bool, -b: Unit -> Bool, h: {Sm.Bool.then(a, b) == True{} : Bool}) -> {b(Unit{}) == True{} : Bool}:
  match a:
    case False{}:
      Empty.absurd({b(Unit{}) == True{} : Bool}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case True{}:
      h

def then.l(a: Bool, -b: Unit -> Bool, h: {Sm.Bool.then(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      {==}

def names.eq(x: List<&2, List<&2, Word(8n)>>, y: List<&2, List<&2, Word(8n)>>, +h: {Sm.Names.same(x, y) == True{} : Bool}) -> {x == y : List<&2, List<&2, Word(8n)>>}:
  match x y:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({x == y : List<&2, List<&2, Word(8n)>>}, h)
    case Con{+a0, +a1} Con{+b0, +b1}:
      %Np.name.eq(a0, b0, then.l(Sd.Name.is_eq(a0, b0), _ => Sm.Names.same(a1, b1), h)) : {x == Con{_, b1} : List<&2, List<&2, Word(8n)>>}
      %names.eq(a1, b1, then.r(Sd.Name.is_eq(a0, b0), _ => Sm.Names.same(a1, b1), h)) : {x == Con{a0, _} : List<&2, List<&2, Word(8n)>>}
      {==}
    case Con{_, _} Nil{}:
      K.ff({x == y : List<&2, List<&2, Word(8n)>>}, h)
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

def term.eq(x: Bk.Term, y: Bk.Term, +h: {Sm.Term.same(x, y) == True{} : Bool}) -> {x == y : Bk.Term}:
  match x y:
    case Bk.Term.Var{+a0} Bk.Term.Var{+b0}:
      %nat.eq(a0, b0, h) : {x == Bk.Term.Var{_} : Bk.Term}
      {==}
    case Bk.Term.Var{_} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Var{_} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Var{_} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Var{_} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Var{_} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Var{_} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Var{_} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Var{_} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Var{_} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Var{_} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Var{_} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Var{_} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Var{_} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Var{_} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Var{_} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Var{_} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Var{_} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Var{_} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{+a0} Bk.Term.Ref{+b0}:
      %Np.name.eq(a0, b0, h) : {x == Bk.Term.Ref{_} : Bk.Term}
      {==}
    case Bk.Term.Ref{_} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{_} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{_} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{_} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{_} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{_} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{_} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{_} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{_} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{_} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{_} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{_} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{_} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{_} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{_} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{_} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{_} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ref{_} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{+a0, +a1} Bk.Term.Ann{+b0, +b1}:
      +h1 = {then.r(Sm.Term.same(a0, b0), _ => Sm.Term.same(a1, b1), h) : {Sm.Term.same(a1, b1) == True{} : Bool}}
      %term.eq(a0, b0, then.l(Sm.Term.same(a0, b0), _ => Sm.Term.same(a1, b1), h)) : {x == Bk.Term.Ann{_, b1} : Bk.Term}
      %term.eq(a1, b1, h1) : {x == Bk.Term.Ann{a0, _} : Bk.Term}
      {==}
    case Bk.Term.Ann{_, _} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{_, _} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{_, _} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{_, _} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{_, _} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{_, _} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{_, _} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{_, _} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{_, _} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{_, _} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{_, _} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{_, _} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{_, _} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{_, _} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{_, _} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{_, _} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{_, _} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Ann{_, _} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{+a0, +a1, +a2} Bk.Term.Let{+b0, +b1, +b2}:
      +h1 = {then.r(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h) : {Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)) == True{} : Bool}}
      %quan.eq(a0, b0, then.l(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h)) : {x == Bk.Term.Let{_, b1, b2} : Bk.Term}
      +h2 = {then.r(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1) : {Sm.Term.same(a2, b2) == True{} : Bool}}
      %term.eq(a1, b1, then.l(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1)) : {x == Bk.Term.Let{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, h2) : {x == Bk.Term.Let{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.Let{_, _, _} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{_, _, _} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{_, _, _} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{_, _, _} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{_, _, _} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{_, _, _} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{_, _, _} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{_, _, _} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{_, _, _} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{_, _, _} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{_, _, _} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{_, _, _} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{_, _, _} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{_, _, _} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{_, _, _} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{_, _, _} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{_, _, _} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Let{_, _, _} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{+a0} Bk.Term.Typ{+b0}:
      %term.eq(a0, b0, h) : {x == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Typ{_} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{_} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{_} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{_} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{_} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{_} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{_} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{_} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{_} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{_} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{_} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{_} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{_} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{_} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{_} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{_} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{_} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Typ{_} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{+a0, +a1} Bk.Term.Min{+b0, +b1}:
      +h1 = {then.r(Sm.Term.same(a0, b0), _ => Sm.Term.same(a1, b1), h) : {Sm.Term.same(a1, b1) == True{} : Bool}}
      %term.eq(a0, b0, then.l(Sm.Term.same(a0, b0), _ => Sm.Term.same(a1, b1), h)) : {x == Bk.Term.Min{_, b1} : Bk.Term}
      %term.eq(a1, b1, h1) : {x == Bk.Term.Min{a0, _} : Bk.Term}
      {==}
    case Bk.Term.Min{_, _} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{_, _} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{_, _} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{_, _} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{_, _} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{_, _} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{_, _} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{_, _} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{_, _} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{_, _} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{_, _} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{_, _} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{_, _} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{_, _} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{_, _} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{_, _} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{_, _} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Min{_, _} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{+a0, +a1, +a2} Bk.Term.All{+b0, +b1, +b2}:
      +h1 = {then.r(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h) : {Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)) == True{} : Bool}}
      %quan.eq(a0, b0, then.l(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h)) : {x == Bk.Term.All{_, b1, b2} : Bk.Term}
      +h2 = {then.r(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1) : {Sm.Term.same(a2, b2) == True{} : Bool}}
      %term.eq(a1, b1, then.l(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1)) : {x == Bk.Term.All{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, h2) : {x == Bk.Term.All{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.All{_, _, _} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{_, _, _} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{_, _, _} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{_, _, _} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{_, _, _} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{_, _, _} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{_, _, _} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{_, _, _} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{_, _, _} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{_, _, _} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{_, _, _} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{_, _, _} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{_, _, _} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{_, _, _} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{_, _, _} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{_, _, _} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{_, _, _} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.All{_, _, _} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{+a0, +a1} Bk.Term.Lam{+b0, +b1}:
      +h1 = {then.r(Sm.Quan.same(a0, b0), _ => Sm.Term.same(a1, b1), h) : {Sm.Term.same(a1, b1) == True{} : Bool}}
      %quan.eq(a0, b0, then.l(Sm.Quan.same(a0, b0), _ => Sm.Term.same(a1, b1), h)) : {x == Bk.Term.Lam{_, b1} : Bk.Term}
      %term.eq(a1, b1, h1) : {x == Bk.Term.Lam{a0, _} : Bk.Term}
      {==}
    case Bk.Term.Lam{_, _} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{_, _} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{_, _} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{_, _} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{_, _} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{_, _} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{_, _} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{_, _} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{_, _} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{_, _} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{_, _} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{_, _} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{_, _} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{_, _} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{_, _} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{_, _} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{_, _} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lam{_, _} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{+a0, +a1, +a2} Bk.Term.App{+b0, +b1, +b2}:
      +h1 = {then.r(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h) : {Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)) == True{} : Bool}}
      %quan.eq(a0, b0, then.l(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h)) : {x == Bk.Term.App{_, b1, b2} : Bk.Term}
      +h2 = {then.r(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1) : {Sm.Term.same(a2, b2) == True{} : Bool}}
      %term.eq(a1, b1, then.l(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1)) : {x == Bk.Term.App{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, h2) : {x == Bk.Term.App{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.App{_, _, _} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{_, _, _} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{_, _, _} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{_, _, _} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{_, _, _} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{_, _, _} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{_, _, _} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{_, _, _} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{_, _, _} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{_, _, _} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{_, _, _} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{_, _, _} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{_, _, _} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{_, _, _} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{_, _, _} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{_, _, _} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{_, _, _} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.App{_, _, _} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{+a0, +a1, +a2} Bk.Term.Sig{+b0, +b1, +b2}:
      +h1 = {then.r(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h) : {Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)) == True{} : Bool}}
      %quan.eq(a0, b0, then.l(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h)) : {x == Bk.Term.Sig{_, b1, b2} : Bk.Term}
      +h2 = {then.r(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1) : {Sm.Term.same(a2, b2) == True{} : Bool}}
      %term.eq(a1, b1, then.l(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1)) : {x == Bk.Term.Sig{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, h2) : {x == Bk.Term.Sig{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.Sig{_, _, _} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{+a0, +a1, +a2} Bk.Term.Tup{+b0, +b1, +b2}:
      +h1 = {then.r(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h) : {Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)) == True{} : Bool}}
      %quan.eq(a0, b0, then.l(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h)) : {x == Bk.Term.Tup{_, b1, b2} : Bk.Term}
      +h2 = {then.r(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1) : {Sm.Term.same(a2, b2) == True{} : Bool}}
      %term.eq(a1, b1, then.l(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1)) : {x == Bk.Term.Tup{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, h2) : {x == Bk.Term.Tup{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.Tup{_, _, _} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{+a0} Bk.Term.Prj{+b0}:
      %term.eq(a0, b0, h) : {x == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Prj{_} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{_} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{_} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{_} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{_} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{_} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{_} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{_} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{_} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{_} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{_} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{_} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{_} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{_} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{_} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{_} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{_} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Prj{_} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{+a0} Bk.Term.Enu{+b0}:
      %names.eq(a0, b0, h) : {x == Bk.Term.Enu{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{_} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{_} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{_} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{_} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{_} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{_} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{_} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{_} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{_} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{_} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{_} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{_} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{_} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{_} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{_} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{_} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{_} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Enu{_} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{+a0} Bk.Term.Lab{+b0}:
      %Np.name.eq(a0, b0, h) : {x == Bk.Term.Lab{_} : Bk.Term}
      {==}
    case Bk.Term.Lab{_} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{_} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{_} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{_} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{_} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{_} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{_} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{_} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{_} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{_} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{_} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{_} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{_} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{_} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{_} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{_} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{_} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Lab{_} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{+a0, +a1, +a2} Bk.Term.Mat{+b0, +b1, +b2}:
      +h1 = {then.r(Sd.Name.is_eq(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h) : {Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)) == True{} : Bool}}
      %Np.name.eq(a0, b0, then.l(Sd.Name.is_eq(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h)) : {x == Bk.Term.Mat{_, b1, b2} : Bk.Term}
      +h2 = {then.r(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1) : {Sm.Term.same(a2, b2) == True{} : Bool}}
      %term.eq(a1, b1, then.l(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1)) : {x == Bk.Term.Mat{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, h2) : {x == Bk.Term.Mat{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.Mat{_, _, _} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Efq{}:
      {==}
    case Bk.Term.Efq{} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{+a0, +a1, +a2} Bk.Term.Eql{+b0, +b1, +b2}:
      +h1 = {then.r(Sm.Term.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h) : {Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)) == True{} : Bool}}
      %term.eq(a0, b0, then.l(Sm.Term.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h)) : {x == Bk.Term.Eql{_, b1, b2} : Bk.Term}
      +h2 = {then.r(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1) : {Sm.Term.same(a2, b2) == True{} : Bool}}
      %term.eq(a1, b1, then.l(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1)) : {x == Bk.Term.Eql{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, h2) : {x == Bk.Term.Eql{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.Eql{_, _, _} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rfl{} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Rwt{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{+a0, +a1, +a2} Bk.Term.Rwt{+b0, +b1, +b2}:
      +h1 = {then.r(Sm.Term.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h) : {Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)) == True{} : Bool}}
      %term.eq(a0, b0, then.l(Sm.Term.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h)) : {x == Bk.Term.Rwt{_, b1, b2} : Bk.Term}
      +h2 = {then.r(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1) : {Sm.Term.same(a2, b2) == True{} : Bool}}
      %term.eq(a1, b1, then.l(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1)) : {x == Bk.Term.Rwt{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, h2) : {x == Bk.Term.Rwt{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.Rwt{_, _, _} Bk.Term.Var{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _} Bk.Term.Ref{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _} Bk.Term.Ann{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _} Bk.Term.Let{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _} Bk.Term.Typ{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _} Bk.Term.Min{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _} Bk.Term.All{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _} Bk.Term.Lam{_, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _} Bk.Term.App{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _} Bk.Term.Sig{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _} Bk.Term.Tup{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _} Bk.Term.Prj{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _} Bk.Term.Enu{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _} Bk.Term.Lab{_}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _} Bk.Term.Mat{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _} Bk.Term.Efq{}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _} Bk.Term.Eql{_, _, _}:
      K.ff({x == y : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _} Bk.Term.Rfl{}:
      K.ff({x == y : Bk.Term}, h)
