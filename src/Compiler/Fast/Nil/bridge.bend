import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Shared/shared.bend as Sd
import ../../Machine/impl.bend as Mc
import ../../impl.bend as C
import ../../need_big.bend as N
import ../../img_small.bend as G
import ./emit.bend as Emit
import ../impl.bend as F
import ./impl.bend as I
import ./bounded.bend as B

def guard(r: Maybe<List<&2, Bk.Def>>) -> Bool:
  match r:
    case Some{Con{Bk.Def{k, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{nil}, Bk.Term.Lab{unit}}}, False{}}, _}}:
      Sd.Name.is_eq(k, Pg.Program.name.main()) &&
        (Sd.Name.is_eq(nil, Pg.Program.name.nil()) && Sd.Name.is_eq(unit, Pg.Program.name.unit()))
    case _:
      False{}

def reject(+p: List<&2, Word(8n)>, e: {False{} == True{} : Bool}) ->
  {C.Compiler.compile(p) == Emit.bytes() : List<&2, Word(8n)>}:
  Empty.absurd({C.Compiler.compile(p) == Emit.bytes() : List<&2, Word(8n)>}, N.false_ne_true(e))

def guarded(+p: List<&2, Word(8n)>, r: Maybe<List<&2, Bk.Def>>,
  bound: N.Le(1n+List.length(&2, Word(8n), p), N.D(26n, 1n)),
  read: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>},
  ok: {guard(r) == True{} : Bool}) ->
  {C.Compiler.compile(p) == Emit.bytes() : List<&2, Word(8n)>}:
  match r:
    case Some{Con{Bk.Def{+k, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+nil}, Bk.Term.Lab{+unit}}}, False{}}, +tail}}:
      +ds : List<&2, Bk.Def> = Bk.Def{k, ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{nil}, Bk.Term.Lab{unit}}}, False{}} <> tail
      +small = B.fits(p, Mc.Img.small(p, 0), bound, {==})
      %Equal.sym(Bool, Mc.Img.small(p, 0), True{}, small) :
        {C.Compiler.fueled(C.Compiler.budget(p), _, Bk.Book.read(p)) == Emit.bytes() : List<&2, Word(8n)>}
      %Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, read) :
        {C.Compiler.fueled(C.Compiler.budget(p), True{}, _) == Emit.bytes() : List<&2, Word(8n)>}
      %Equal.sym(Bool, guard(Some{ds}), True{}, ok) :
        {C.Compiler.choose(ds, F.Fast.select(I.extend(_, C.Compiler.budget(p), ds))) == Emit.bytes() : List<&2, Word(8n)>}
      {==}
    case None{}: reject(p, ok)
    case Some{Nil{}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Lab{_}}}, True{}}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Var{_}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{_}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Var{_}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Var{_}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Ref{_}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{_}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Ref{_}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Ref{_}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Ann{_, _}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{_, _}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Ann{_, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Ann{_, _}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Let{_, _, _}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{_, _, _}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Let{_, _, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Let{_, _, _}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Typ{_}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{_}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Typ{_}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Typ{_}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Min{_, _}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{_, _}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Min{_, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Min{_, _}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.All{_, _, _}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{_, _, _}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.All{_, _, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.All{_, _, _}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Lam{_, _}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{_, _}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Lam{_, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.App{_, _, _}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{_, _, _}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.App{_, _, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.App{_, _, _}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Sig{_, _, _}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{_, _, _}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Sig{_, _, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Sig{_, _, _}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{_, _, _}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{_, _, _}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Tup{_, _, _}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Prj{_}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{_}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Prj{_}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Prj{_}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Enu{_}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{_}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Enu{_}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Enu{_}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Lab{_}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lab{_}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Mat{_, _, _}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{_, _, _}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{_, _, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Mat{_, _, _}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Efq{}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Efq{}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Efq{}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Eql{_, _, _}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{_, _, _}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Eql{_, _, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Eql{_, _, _}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Rfl{}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Rfl{}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Rfl{}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Rwt{_, _, _}}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{_, _, _}, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Rwt{_, _, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Rwt{_, _, _}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q0{}, _}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q0{}, _, _}}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q2{}, _}, _}, _}}: reject(p, ok)
    case Some{Con{Bk.Def{_, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q2{}, _, _}}, _}, _}}: reject(p, ok)

def bridge(+p: List<&2, Word(8n)>,
  length: {Nat.is_le(1n+List.length(&2, Word(8n), p), U32.to_nat(67108864)) == True{} : Bool},
  hit: {guard(Bk.Book.read(p)) == True{} : Bool}) ->
  {C.Compiler.compile(p) == Emit.bytes() : List<&2, Word(8n)>}:
  +n : Nat = 1n+List.length(&2, Word(8n), p)
  +bound = N.le_rw_r(n, U32.to_nat(67108864), N.D(26n, 1n), G.val_M2(), N.toLe(n, U32.to_nat(67108864), length))
  guarded(p, Bk.Book.read(p), bound, {==}, hit)
