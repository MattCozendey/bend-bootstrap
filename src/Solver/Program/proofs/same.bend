import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../Core/solver_laws.bend as Sl
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/proof.bend as Np
import ../same.bend as Same

# What the comparison takes for the same is the same
# ==================================================

def then_l(a: Bool, -b: Unit -> Bool, h: {Same.Bool.then(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      {==}

def then_r(a: Bool, -b: Unit -> Bool, h: {Same.Bool.then(a, b) == True{} : Bool}) -> {b(Unit{}) == True{} : Bool}:
  match a:
    case False{}:
      Empty.absurd({b(Unit{}) == True{} : Bool}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case True{}:
      h

def bool(x: Bool, y: Bool, +h: {Same.Bool.same(x, y) == True{} : Bool}) -> {x == y : Bool}:
  match x:
    case False{}:
      match y:
        case False{}:
          {==}
        case True{}:
          h
    case True{}:
      match y:
        case False{}:
          Equal.sym(Bool, False{}, True{}, h)
        case True{}:
          {==}

def quan(x: Bk.Quan, y: Bk.Quan, +h: {Th.Quan.is_eq(x, y) == True{} : Bool}) -> {x == y : Bk.Quan}:
  match x:
    case Bk.Quan.Q0{}:
      match y:
        case Bk.Quan.Q0{}:
          {==}
        case Bk.Quan.Q1{}:
          Empty.absurd({Bk.Quan.Q0{} == Bk.Quan.Q1{} : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Bk.Quan.Q2{}:
          Empty.absurd({Bk.Quan.Q0{} == Bk.Quan.Q2{} : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Bk.Quan.Q1{}:
      match y:
        case Bk.Quan.Q0{}:
          Empty.absurd({Bk.Quan.Q1{} == Bk.Quan.Q0{} : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Bk.Quan.Q1{}:
          {==}
        case Bk.Quan.Q2{}:
          Empty.absurd({Bk.Quan.Q1{} == Bk.Quan.Q2{} : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Bk.Quan.Q2{}:
      match y:
        case Bk.Quan.Q0{}:
          Empty.absurd({Bk.Quan.Q2{} == Bk.Quan.Q0{} : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Bk.Quan.Q1{}:
          Empty.absurd({Bk.Quan.Q2{} == Bk.Quan.Q1{} : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Bk.Quan.Q2{}:
          {==}

def names(x: List<&2, List<&2, Word(8n)>>, y: List<&2, List<&2, Word(8n)>>, +h: {Same.Names.same(x, y) == True{} : Bool}) -> {x == y : List<&2, List<&2, Word(8n)>>}:
  match x y:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{b0, b1}:
      K.ff({Nil{} == Con{b0, b1} : List<&2, List<&2, Word(8n)>>}, h)
    case Con{+a0, +a1} Con{+b0, +b1}:
      %Np.name.eq(a0, b0, then_l(Sd.Name.is_eq(a0, b0), _ => Same.Names.same(a1, b1), h)) : {Con{a0, a1} == Con{_, b1} : List<&2, List<&2, Word(8n)>>}
      %names(a1, b1, then_r(Sd.Name.is_eq(a0, b0), _ => Same.Names.same(a1, b1), h)) : {Con{a0, a1} == Con{a0, _} : List<&2, List<&2, Word(8n)>>}
      {==}
    case Con{a0, a1} Nil{}:
      K.ff({Con{a0, a1} == Nil{} : List<&2, List<&2, Word(8n)>>}, h)

def term(x: Bk.Term, y: Bk.Term, +h: {Same.Term.same(x, y) == True{} : Bool}) -> {x == y : Bk.Term}:
  match x y:
    case Bk.Term.Var{+a0} Bk.Term.Var{+b0}:
      %K.eq.nat(a0, b0, h) : {Bk.Term.Var{a0} == Bk.Term.Var{_} : Bk.Term}
      {==}
    case Bk.Term.Var{a0} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.Var{a0} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.Var{a0} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Var{a0} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.Var{a0} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.Var{a0} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Var{a0} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.Var{a0} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Var{a0} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Var{a0} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Var{a0} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.Var{a0} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.Var{a0} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.Var{a0} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Var{a0} Bk.Term.Efq{}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Var{a0} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Var{a0} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Var{a0} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.Var{a0} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Ref{a0} Bk.Term.Var{b0}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.Ref{+a0} Bk.Term.Ref{+b0}:
      %Np.name.eq(a0, b0, h) : {Bk.Term.Ref{a0} == Bk.Term.Ref{_} : Bk.Term}
      {==}
    case Bk.Term.Ref{a0} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.Ref{a0} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Ref{a0} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.Ref{a0} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.Ref{a0} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Ref{a0} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.Ref{a0} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Ref{a0} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Ref{a0} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Ref{a0} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.Ref{a0} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.Ref{a0} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.Ref{a0} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Ref{a0} Bk.Term.Efq{}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Ref{a0} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Ref{a0} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Ref{a0} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.Ref{a0} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Ann{a0, a1} Bk.Term.Var{b0}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.Ann{a0, a1} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.Ann{+a0, +a1} Bk.Term.Ann{+b0, +b1}:
      +h1 = {then_r(Same.Term.same(a0, b0), _ => Same.Term.same(a1, b1), h) : {Same.Term.same(a1, b1) == True{} : Bool}}
      %term(a0, b0, then_l(Same.Term.same(a0, b0), _ => Same.Term.same(a1, b1), h)) : {Bk.Term.Ann{a0, a1} == Bk.Term.Ann{_, b1} : Bk.Term}
      %term(a1, b1, h1) : {Bk.Term.Ann{a0, a1} == Bk.Term.Ann{a0, _} : Bk.Term}
      {==}
    case Bk.Term.Ann{a0, a1} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Ann{a0, a1} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.Ann{a0, a1} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.Ann{a0, a1} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Ann{a0, a1} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.Ann{a0, a1} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Ann{a0, a1} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Ann{a0, a1} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Ann{a0, a1} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.Ann{a0, a1} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.Ann{a0, a1} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.Ann{a0, a1} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Ann{a0, a1} Bk.Term.Efq{}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Ann{a0, a1} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Ann{a0, a1} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Ann{a0, a1} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.Ann{a0, a1} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Let{a0, a1, a2} Bk.Term.Var{b0}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.Let{a0, a1, a2} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.Let{a0, a1, a2} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.Let{+a0, +a1, +a2} Bk.Term.Let{+b0, +b1, +b2}:
      +h1 = {then_r(Th.Quan.is_eq(a0, b0), _ => Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)), h) : {Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)) == True{} : Bool}}
      %quan(a0, b0, then_l(Th.Quan.is_eq(a0, b0), _ => Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)), h)) : {Bk.Term.Let{a0, a1, a2} == Bk.Term.Let{_, b1, b2} : Bk.Term}
      +h2 = {then_r(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2), h1) : {Same.Term.same(a2, b2) == True{} : Bool}}
      %term(a1, b1, then_l(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2), h1)) : {Bk.Term.Let{a0, a1, a2} == Bk.Term.Let{a0, _, b2} : Bk.Term}
      %term(a2, b2, h2) : {Bk.Term.Let{a0, a1, a2} == Bk.Term.Let{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.Let{a0, a1, a2} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.Let{a0, a1, a2} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.Let{a0, a1, a2} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Let{a0, a1, a2} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.Let{a0, a1, a2} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Let{a0, a1, a2} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Let{a0, a1, a2} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Let{a0, a1, a2} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.Let{a0, a1, a2} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.Let{a0, a1, a2} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.Let{a0, a1, a2} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Let{a0, a1, a2} Bk.Term.Efq{}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Let{a0, a1, a2} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Let{a0, a1, a2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Let{a0, a1, a2} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.Let{a0, a1, a2} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Typ{a0} Bk.Term.Var{b0}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.Typ{a0} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.Typ{a0} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.Typ{a0} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Typ{+a0} Bk.Term.Typ{+b0}:
      %term(a0, b0, h) : {Bk.Term.Typ{a0} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Typ{a0} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.Typ{a0} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Typ{a0} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.Typ{a0} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Typ{a0} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Typ{a0} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Typ{a0} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.Typ{a0} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.Typ{a0} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.Typ{a0} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Typ{a0} Bk.Term.Efq{}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Typ{a0} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Typ{a0} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Typ{a0} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.Typ{a0} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Min{a0, a1} Bk.Term.Var{b0}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.Min{a0, a1} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.Min{a0, a1} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.Min{a0, a1} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Min{a0, a1} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.Min{+a0, +a1} Bk.Term.Min{+b0, +b1}:
      +h1 = {then_r(Same.Term.same(a0, b0), _ => Same.Term.same(a1, b1), h) : {Same.Term.same(a1, b1) == True{} : Bool}}
      %term(a0, b0, then_l(Same.Term.same(a0, b0), _ => Same.Term.same(a1, b1), h)) : {Bk.Term.Min{a0, a1} == Bk.Term.Min{_, b1} : Bk.Term}
      %term(a1, b1, h1) : {Bk.Term.Min{a0, a1} == Bk.Term.Min{a0, _} : Bk.Term}
      {==}
    case Bk.Term.Min{a0, a1} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Min{a0, a1} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.Min{a0, a1} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Min{a0, a1} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Min{a0, a1} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Min{a0, a1} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.Min{a0, a1} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.Min{a0, a1} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.Min{a0, a1} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Min{a0, a1} Bk.Term.Efq{}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Min{a0, a1} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Min{a0, a1} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Min{a0, a1} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.Min{a0, a1} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.All{a0, a1, a2} Bk.Term.Var{b0}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.All{a0, a1, a2} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.All{a0, a1, a2} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.All{a0, a1, a2} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.All{a0, a1, a2} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.All{a0, a1, a2} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.All{+a0, +a1, +a2} Bk.Term.All{+b0, +b1, +b2}:
      +h1 = {then_r(Th.Quan.is_eq(a0, b0), _ => Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)), h) : {Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)) == True{} : Bool}}
      %quan(a0, b0, then_l(Th.Quan.is_eq(a0, b0), _ => Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)), h)) : {Bk.Term.All{a0, a1, a2} == Bk.Term.All{_, b1, b2} : Bk.Term}
      +h2 = {then_r(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2), h1) : {Same.Term.same(a2, b2) == True{} : Bool}}
      %term(a1, b1, then_l(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2), h1)) : {Bk.Term.All{a0, a1, a2} == Bk.Term.All{a0, _, b2} : Bk.Term}
      %term(a2, b2, h2) : {Bk.Term.All{a0, a1, a2} == Bk.Term.All{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.All{a0, a1, a2} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.All{a0, a1, a2} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.All{a0, a1, a2} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.All{a0, a1, a2} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.All{a0, a1, a2} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.All{a0, a1, a2} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.All{a0, a1, a2} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.All{a0, a1, a2} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.All{a0, a1, a2} Bk.Term.Efq{}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.All{a0, a1, a2} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.All{a0, a1, a2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.All{a0, a1, a2} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.All{a0, a1, a2} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Lam{a0, a1} Bk.Term.Var{b0}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.Lam{a0, a1} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.Lam{a0, a1} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.Lam{a0, a1} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Lam{a0, a1} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.Lam{a0, a1} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.Lam{a0, a1} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Lam{+a0, +a1} Bk.Term.Lam{+b0, +b1}:
      +h1 = {then_r(Th.Quan.is_eq(a0, b0), _ => Same.Term.same(a1, b1), h) : {Same.Term.same(a1, b1) == True{} : Bool}}
      %quan(a0, b0, then_l(Th.Quan.is_eq(a0, b0), _ => Same.Term.same(a1, b1), h)) : {Bk.Term.Lam{a0, a1} == Bk.Term.Lam{_, b1} : Bk.Term}
      %term(a1, b1, h1) : {Bk.Term.Lam{a0, a1} == Bk.Term.Lam{a0, _} : Bk.Term}
      {==}
    case Bk.Term.Lam{a0, a1} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Lam{a0, a1} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Lam{a0, a1} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Lam{a0, a1} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.Lam{a0, a1} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.Lam{a0, a1} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.Lam{a0, a1} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Lam{a0, a1} Bk.Term.Efq{}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Lam{a0, a1} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Lam{a0, a1} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Lam{a0, a1} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.Lam{a0, a1} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.App{a0, a1, a2} Bk.Term.Var{b0}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.App{a0, a1, a2} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.App{a0, a1, a2} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.App{a0, a1, a2} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.App{a0, a1, a2} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.App{a0, a1, a2} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.App{a0, a1, a2} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.App{a0, a1, a2} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.App{+a0, +a1, +a2} Bk.Term.App{+b0, +b1, +b2}:
      +h1 = {then_r(Th.Quan.is_eq(a0, b0), _ => Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)), h) : {Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)) == True{} : Bool}}
      %quan(a0, b0, then_l(Th.Quan.is_eq(a0, b0), _ => Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)), h)) : {Bk.Term.App{a0, a1, a2} == Bk.Term.App{_, b1, b2} : Bk.Term}
      +h2 = {then_r(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2), h1) : {Same.Term.same(a2, b2) == True{} : Bool}}
      %term(a1, b1, then_l(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2), h1)) : {Bk.Term.App{a0, a1, a2} == Bk.Term.App{a0, _, b2} : Bk.Term}
      %term(a2, b2, h2) : {Bk.Term.App{a0, a1, a2} == Bk.Term.App{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.App{a0, a1, a2} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.App{a0, a1, a2} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.App{a0, a1, a2} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.App{a0, a1, a2} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.App{a0, a1, a2} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.App{a0, a1, a2} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.App{a0, a1, a2} Bk.Term.Efq{}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.App{a0, a1, a2} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.App{a0, a1, a2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.App{a0, a1, a2} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.App{a0, a1, a2} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.Var{b0}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Sig{+a0, +a1, +a2} Bk.Term.Sig{+b0, +b1, +b2}:
      +h1 = {then_r(Th.Quan.is_eq(a0, b0), _ => Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)), h) : {Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)) == True{} : Bool}}
      %quan(a0, b0, then_l(Th.Quan.is_eq(a0, b0), _ => Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)), h)) : {Bk.Term.Sig{a0, a1, a2} == Bk.Term.Sig{_, b1, b2} : Bk.Term}
      +h2 = {then_r(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2), h1) : {Same.Term.same(a2, b2) == True{} : Bool}}
      %term(a1, b1, then_l(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2), h1)) : {Bk.Term.Sig{a0, a1, a2} == Bk.Term.Sig{a0, _, b2} : Bk.Term}
      %term(a2, b2, h2) : {Bk.Term.Sig{a0, a1, a2} == Bk.Term.Sig{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.Efq{}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Sig{a0, a1, a2} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.Sig{a0, a1, a2} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.Var{b0}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Tup{+a0, +a1, +a2} Bk.Term.Tup{+b0, +b1, +b2}:
      +h1 = {then_r(Th.Quan.is_eq(a0, b0), _ => Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)), h) : {Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)) == True{} : Bool}}
      %quan(a0, b0, then_l(Th.Quan.is_eq(a0, b0), _ => Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)), h)) : {Bk.Term.Tup{a0, a1, a2} == Bk.Term.Tup{_, b1, b2} : Bk.Term}
      +h2 = {then_r(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2), h1) : {Same.Term.same(a2, b2) == True{} : Bool}}
      %term(a1, b1, then_l(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2), h1)) : {Bk.Term.Tup{a0, a1, a2} == Bk.Term.Tup{a0, _, b2} : Bk.Term}
      %term(a2, b2, h2) : {Bk.Term.Tup{a0, a1, a2} == Bk.Term.Tup{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.Efq{}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Tup{a0, a1, a2} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.Tup{a0, a1, a2} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Prj{a0} Bk.Term.Var{b0}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.Prj{a0} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.Prj{a0} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.Prj{a0} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Prj{a0} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.Prj{a0} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.Prj{a0} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Prj{a0} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.Prj{a0} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Prj{a0} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Prj{a0} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Prj{+a0} Bk.Term.Prj{+b0}:
      %term(a0, b0, h) : {Bk.Term.Prj{a0} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Prj{a0} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.Prj{a0} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.Prj{a0} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Prj{a0} Bk.Term.Efq{}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Prj{a0} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Prj{a0} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Prj{a0} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.Prj{a0} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Enu{a0} Bk.Term.Var{b0}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.Enu{a0} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.Enu{a0} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.Enu{a0} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Enu{a0} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.Enu{a0} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.Enu{a0} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Enu{a0} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.Enu{a0} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Enu{a0} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Enu{a0} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Enu{a0} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.Enu{+a0} Bk.Term.Enu{+b0}:
      %names(a0, b0, h) : {Bk.Term.Enu{a0} == Bk.Term.Enu{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{a0} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.Enu{a0} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Enu{a0} Bk.Term.Efq{}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Enu{a0} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Enu{a0} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Enu{a0} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.Enu{a0} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Lab{a0} Bk.Term.Var{b0}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.Lab{a0} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.Lab{a0} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.Lab{a0} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Lab{a0} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.Lab{a0} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.Lab{a0} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Lab{a0} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.Lab{a0} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Lab{a0} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Lab{a0} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Lab{a0} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.Lab{a0} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.Lab{+a0} Bk.Term.Lab{+b0}:
      %Np.name.eq(a0, b0, h) : {Bk.Term.Lab{a0} == Bk.Term.Lab{_} : Bk.Term}
      {==}
    case Bk.Term.Lab{a0} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Lab{a0} Bk.Term.Efq{}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Lab{a0} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Lab{a0} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Lab{a0} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.Lab{a0} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.Var{b0}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.Mat{+a0, +a1, +a2} Bk.Term.Mat{+b0, +b1, +b2}:
      +h1 = {then_r(Sd.Name.is_eq(a0, b0), _ => Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)), h) : {Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)) == True{} : Bool}}
      %Np.name.eq(a0, b0, then_l(Sd.Name.is_eq(a0, b0), _ => Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)), h)) : {Bk.Term.Mat{a0, a1, a2} == Bk.Term.Mat{_, b1, b2} : Bk.Term}
      +h2 = {then_r(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2), h1) : {Same.Term.same(a2, b2) == True{} : Bool}}
      %term(a1, b1, then_l(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2), h1)) : {Bk.Term.Mat{a0, a1, a2} == Bk.Term.Mat{a0, _, b2} : Bk.Term}
      %term(a2, b2, h2) : {Bk.Term.Mat{a0, a1, a2} == Bk.Term.Mat{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.Efq{}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Mat{a0, a1, a2} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.Mat{a0, a1, a2} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Var{b0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Efq{}:
      {==}
    case Bk.Term.Efq{} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Efq{} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.Var{b0}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.Efq{}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Eql{+a0, +a1, +a2} Bk.Term.Eql{+b0, +b1, +b2}:
      +h1 = {then_r(Same.Term.same(a0, b0), _ => Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)), h) : {Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)) == True{} : Bool}}
      %term(a0, b0, then_l(Same.Term.same(a0, b0), _ => Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)), h)) : {Bk.Term.Eql{a0, a1, a2} == Bk.Term.Eql{_, b1, b2} : Bk.Term}
      +h2 = {then_r(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2), h1) : {Same.Term.same(a2, b2) == True{} : Bool}}
      %term(a1, b1, then_l(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2), h1)) : {Bk.Term.Eql{a0, a1, a2} == Bk.Term.Eql{a0, _, b2} : Bk.Term}
      %term(a2, b2, h2) : {Bk.Term.Eql{a0, a1, a2} == Bk.Term.Eql{a0, a1, _} : Bk.Term}
      {==}
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Eql{a0, a1, a2} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.Eql{a0, a1, a2} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Var{b0}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Efq{}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Rfl{} Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rfl{} Bk.Term.Rwt{b0, b1, b2}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Rwt{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.Var{b0}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Var{b0} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.Ref{b0}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Ref{b0} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.Ann{b0, b1}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Ann{b0, b1} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.Let{b0, b1, b2}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Let{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.Typ{b0}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Typ{b0} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.Min{b0, b1}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Min{b0, b1} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.All{b0, b1, b2}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.All{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.Lam{b0, b1}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Lam{b0, b1} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.App{b0, b1, b2}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.App{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.Sig{b0, b1, b2}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Sig{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.Tup{b0, b1, b2}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Tup{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.Prj{b0}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Prj{b0} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.Enu{b0}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Enu{b0} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.Lab{b0}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Lab{b0} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.Mat{b0, b1, b2}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Mat{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.Efq{}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.Eql{b0, b1, b2}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Eql{b0, b1, b2} : Bk.Term}, h)
    case Bk.Term.Rwt{a0, a1, a2} Bk.Term.Rfl{}:
      K.ff({Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Rwt{+a0, +a1, +a2} Bk.Term.Rwt{+b0, +b1, +b2}:
      +h1 = {then_r(Same.Term.same(a0, b0), _ => Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)), h) : {Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)) == True{} : Bool}}
      %term(a0, b0, then_l(Same.Term.same(a0, b0), _ => Same.Bool.then(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2)), h)) : {Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Rwt{_, b1, b2} : Bk.Term}
      +h2 = {then_r(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2), h1) : {Same.Term.same(a2, b2) == True{} : Bool}}
      %term(a1, b1, then_l(Same.Term.same(a1, b1), _ => Same.Term.same(a2, b2), h1)) : {Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Rwt{a0, _, b2} : Bk.Term}
      %term(a2, b2, h2) : {Bk.Term.Rwt{a0, a1, a2} == Bk.Term.Rwt{a0, a1, _} : Bk.Term}
      {==}

# defs of one name that the comparison takes for the same are the same
def defn(d: Bk.Def, e: Bk.Def, n: {Sl.Def.name(d) == Sl.Def.name(e) : List<&2, Word(8n)>}, +h: {Same.Def.same(d, e) == True{} : Bool}) -> {d == e : Bk.Def}:
  match d e:
    case Bk.Def{+k, +T, +v, +o} Bk.Def{+j, +U, +w, +p}:
      +h1 = {then_r(Same.Bool.same(o, p), _ => Same.Bool.then(Same.Term.same(v, w), _ => Same.Term.same(T, U)), h) : {Same.Bool.then(Same.Term.same(v, w), _ => Same.Term.same(T, U)) == True{} : Bool}}
      %n : {Bk.Def{k, T, v, o} == Bk.Def{_, U, w, p} : Bk.Def}
      %bool(o, p, then_l(Same.Bool.same(o, p), _ => Same.Bool.then(Same.Term.same(v, w), _ => Same.Term.same(T, U)), h)) : {Bk.Def{k, T, v, o} == Bk.Def{k, U, w, _} : Bk.Def}
      %term(v, w, then_l(Same.Term.same(v, w), _ => Same.Term.same(T, U), h1)) : {Bk.Def{k, T, v, o} == Bk.Def{k, U, _, o} : Bk.Def}
      %term(T, U, then_r(Same.Term.same(v, w), _ => Same.Term.same(T, U), h1)) : {Bk.Def{k, T, v, o} == Bk.Def{k, _, v, o} : Bk.Def}
      {==}
