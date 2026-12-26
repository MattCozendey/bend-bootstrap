import Base
import ../../Shared/shared.bend as Sd
import ../impl.bend as Bk
import ../../Compiler/Names/proof.bend as Np
import ../../Compiler/Build/proofs/kit.bend as K
import ./impl.bend as Sm

# Terms that are the same are equal
# =================================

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

def then.l(a: Bool, -b: Unit -> Bool, h: {Sm.Bool.then(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      {==}

def then.r(a: Bool, -b: Unit -> Bool, h: {Sm.Bool.then(a, b) == True{} : Bool}) -> {b(Unit{}) == True{} : Bool}:
  match a:
    case False{}:
      Empty.absurd({b(Unit{}) == True{} : Bool}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case True{}:
      h

def quan.eq(x: Bk.Quan, y: Bk.Quan, +h: {Sm.Quan.same(x, y) == True{} : Bool}) -> {x == y : Bk.Quan}:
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

def names.eq(x: List<&2, List<&2, Word(8n)>>, y: List<&2, List<&2, Word(8n)>>, +h: {Sm.Names.same(x, y) == True{} : Bool}) -> {x == y : List<&2, List<&2, Word(8n)>>}:
  match x y:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{d0, d1}:
      K.ff({Nil{} == Con{d0, d1} : List<&2, List<&2, Word(8n)>>}, h)
    case Con{+a0, +a1} Con{+b0, +b1}:
      %Np.name.eq(a0, b0, then.l(Sd.Name.is_eq(a0, b0), _ => Sm.Names.same(a1, b1), h)) : {Con{a0, a1} == Con{_, b1} : List<&2, List<&2, Word(8n)>>}
      %names.eq(a1, b1, then.r(Sd.Name.is_eq(a0, b0), _ => Sm.Names.same(a1, b1), h)) : {Con{a0, a1} == Con{a0, _} : List<&2, List<&2, Word(8n)>>}
      {==}
    case Con{c0, c1} Nil{}:
      K.ff({Con{c0, c1} == Nil{} : List<&2, List<&2, Word(8n)>>}, h)

def term.eq(x: Bk.Term, y: Bk.Term, +h: {Sm.Term.same(x, y) == True{} : Bool}) -> {x == y : Bk.Term}:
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
      +h1 = {then.r(Sm.Term.same(a0, b0), _ => Sm.Term.same(a1, b1), h) : {Sm.Term.same(a1, b1) == True{} : Bool}}
      %term.eq(a0, b0, then.l(Sm.Term.same(a0, b0), _ => Sm.Term.same(a1, b1), h)) : {Bk.Term.Ann{a0, a1} == Bk.Term.Ann{_, b1} : Bk.Term}
      %term.eq(a1, b1, h1) : {Bk.Term.Ann{a0, a1} == Bk.Term.Ann{a0, _} : Bk.Term}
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
      +h1 = {then.r(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h) : {Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)) == True{} : Bool}}
      %quan.eq(a0, b0, then.l(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h)) : {Bk.Term.Let{a0, a1, a2} == Bk.Term.Let{_, b1, b2} : Bk.Term}
      +h2 = {then.r(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1) : {Sm.Term.same(a2, b2) == True{} : Bool}}
      %term.eq(a1, b1, then.l(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1)) : {Bk.Term.Let{a0, a1, a2} == Bk.Term.Let{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, h2) : {Bk.Term.Let{a0, a1, a2} == Bk.Term.Let{a0, a1, _} : Bk.Term}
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
      +h1 = {then.r(Sm.Term.same(a0, b0), _ => Sm.Term.same(a1, b1), h) : {Sm.Term.same(a1, b1) == True{} : Bool}}
      %term.eq(a0, b0, then.l(Sm.Term.same(a0, b0), _ => Sm.Term.same(a1, b1), h)) : {Bk.Term.Min{a0, a1} == Bk.Term.Min{_, b1} : Bk.Term}
      %term.eq(a1, b1, h1) : {Bk.Term.Min{a0, a1} == Bk.Term.Min{a0, _} : Bk.Term}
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
      +h1 = {then.r(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h) : {Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)) == True{} : Bool}}
      %quan.eq(a0, b0, then.l(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h)) : {Bk.Term.All{a0, a1, a2} == Bk.Term.All{_, b1, b2} : Bk.Term}
      +h2 = {then.r(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1) : {Sm.Term.same(a2, b2) == True{} : Bool}}
      %term.eq(a1, b1, then.l(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1)) : {Bk.Term.All{a0, a1, a2} == Bk.Term.All{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, h2) : {Bk.Term.All{a0, a1, a2} == Bk.Term.All{a0, a1, _} : Bk.Term}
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
      +h1 = {then.r(Sm.Quan.same(a0, b0), _ => Sm.Term.same(a1, b1), h) : {Sm.Term.same(a1, b1) == True{} : Bool}}
      %quan.eq(a0, b0, then.l(Sm.Quan.same(a0, b0), _ => Sm.Term.same(a1, b1), h)) : {Bk.Term.Lam{a0, a1} == Bk.Term.Lam{_, b1} : Bk.Term}
      %term.eq(a1, b1, h1) : {Bk.Term.Lam{a0, a1} == Bk.Term.Lam{a0, _} : Bk.Term}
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
      +h1 = {then.r(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h) : {Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)) == True{} : Bool}}
      %quan.eq(a0, b0, then.l(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h)) : {Bk.Term.App{a0, a1, a2} == Bk.Term.App{_, b1, b2} : Bk.Term}
      +h2 = {then.r(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1) : {Sm.Term.same(a2, b2) == True{} : Bool}}
      %term.eq(a1, b1, then.l(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1)) : {Bk.Term.App{a0, a1, a2} == Bk.Term.App{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, h2) : {Bk.Term.App{a0, a1, a2} == Bk.Term.App{a0, a1, _} : Bk.Term}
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
      +h1 = {then.r(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h) : {Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)) == True{} : Bool}}
      %quan.eq(a0, b0, then.l(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h)) : {Bk.Term.Sig{a0, a1, a2} == Bk.Term.Sig{_, b1, b2} : Bk.Term}
      +h2 = {then.r(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1) : {Sm.Term.same(a2, b2) == True{} : Bool}}
      %term.eq(a1, b1, then.l(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1)) : {Bk.Term.Sig{a0, a1, a2} == Bk.Term.Sig{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, h2) : {Bk.Term.Sig{a0, a1, a2} == Bk.Term.Sig{a0, a1, _} : Bk.Term}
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
      +h1 = {then.r(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h) : {Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)) == True{} : Bool}}
      %quan.eq(a0, b0, then.l(Sm.Quan.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h)) : {Bk.Term.Tup{a0, a1, a2} == Bk.Term.Tup{_, b1, b2} : Bk.Term}
      +h2 = {then.r(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1) : {Sm.Term.same(a2, b2) == True{} : Bool}}
      %term.eq(a1, b1, then.l(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1)) : {Bk.Term.Tup{a0, a1, a2} == Bk.Term.Tup{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, h2) : {Bk.Term.Tup{a0, a1, a2} == Bk.Term.Tup{a0, a1, _} : Bk.Term}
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
      +h1 = {then.r(Sd.Name.is_eq(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h) : {Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)) == True{} : Bool}}
      %Np.name.eq(a0, b0, then.l(Sd.Name.is_eq(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h)) : {Bk.Term.Mat{a0, a1, a2} == Bk.Term.Mat{_, b1, b2} : Bk.Term}
      +h2 = {then.r(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1) : {Sm.Term.same(a2, b2) == True{} : Bool}}
      %term.eq(a1, b1, then.l(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1)) : {Bk.Term.Mat{a0, a1, a2} == Bk.Term.Mat{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, h2) : {Bk.Term.Mat{a0, a1, a2} == Bk.Term.Mat{a0, a1, _} : Bk.Term}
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
      +h1 = {then.r(Sm.Term.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h) : {Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)) == True{} : Bool}}
      %term.eq(a0, b0, then.l(Sm.Term.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h)) : {Bk.Term.Eql{a0, a1, a2} == Bk.Term.Eql{_, b1, b2} : Bk.Term}
      +h2 = {then.r(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1) : {Sm.Term.same(a2, b2) == True{} : Bool}}
      %term.eq(a1, b1, then.l(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1)) : {Bk.Term.Eql{a0, a1, a2} == Bk.Term.Eql{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, h2) : {Bk.Term.Eql{a0, a1, a2} == Bk.Term.Eql{a0, a1, _} : Bk.Term}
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
      +h1 = {then.r(Sm.Term.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h) : {Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)) == True{} : Bool}}
      %term.eq(a0, b0, then.l(Sm.Term.same(a0, b0), _ => Sm.Bool.then(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2)), h)) : {Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Rwt{_, b1, b2} : Bk.Term}
      +h2 = {then.r(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1) : {Sm.Term.same(a2, b2) == True{} : Bool}}
      %term.eq(a1, b1, then.l(Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h1)) : {Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Rwt{a0, _, b2} : Bk.Term}
      %term.eq(a2, b2, h2) : {Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Rwt{a0, a1, _} : Bk.Term}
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
