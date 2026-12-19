import Base
import ../../../Book/impl.bend as B
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Shared/shared.bend as Sd
import ../Nil/impl.bend as I
import ./recognize.bend as R
import ./journal.bend as J

def select(+b: Bool, +d: B.Def, r: Maybe<B.Def>) ->
  {R.accepts(b, El.Book.get.if(b, d, r)) == (b && I.accepts([d])) : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def absorb(+b: Bool, +c: Bool) -> {(b && (b && c)) == (b && c) : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def reject(+b: Bool) -> {(b && False{}) == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def first(+k: List<&2, Word(8n)>, +ty: B.Term, +v: B.Term, +o: Bool, +ds: List<&2, B.Def>) ->
  {(Sd.Name.is_eq(k, Pg.Program.name.main()) && I.accepts([B.Def{k, ty, v, o}])) ==
    I.accepts(B.Def{k, ty, v, o} <> ds) : Bool}:
  match v:
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{nil}, B.Term.Lab{unit}}}:
      absorb(Sd.Name.is_eq(k, Pg.Program.name.main()),
        Sd.Name.is_eq(nil, Pg.Program.name.nil()) && Sd.Name.is_eq(unit, Pg.Program.name.unit()))
    case B.Term.Var{_}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Ref{_}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Ann{_, _}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Let{_, _, _}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Typ{_}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Min{_, _}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.All{_, _, _}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.App{_, _, _}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Sig{_, _, _}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Tup{_, _, _}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Prj{_}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Enu{_}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lab{_}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Mat{_, _, _}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Efq{}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Eql{_, _, _}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Rfl{}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Rwt{_, _, _}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q0{}, _}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q2{}, _}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Var{_}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Ref{_}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Ann{_, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Let{_, _, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Typ{_}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Min{_, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.All{_, _, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Lam{_, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.App{_, _, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Sig{_, _, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Prj{_}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Enu{_}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Lab{_}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Mat{_, _, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Efq{}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Eql{_, _, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Rfl{}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Rwt{_, _, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q0{}, _, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q2{}, _, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Var{_}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Ref{_}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Ann{_, _}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Let{_, _, _}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Typ{_}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Min{_, _}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.All{_, _, _}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lam{_, _}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.App{_, _, _}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Sig{_, _, _}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Tup{_, _, _}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Prj{_}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Enu{_}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Mat{_, _, _}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Efq{}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Eql{_, _, _}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Rfl{}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Rwt{_, _, _}, _}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.Var{_}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.Ref{_}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.Ann{_, _}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.Let{_, _, _}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.Typ{_}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.Min{_, _}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.All{_, _, _}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.Lam{_, _}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.App{_, _, _}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.Sig{_, _, _}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.Tup{_, _, _}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.Prj{_}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.Enu{_}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.Mat{_, _, _}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.Efq{}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.Eql{_, _, _}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.Rfl{}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))
    case B.Term.Lam{B.Quan.Q1{}, B.Term.Tup{B.Quan.Q1{}, B.Term.Lab{_}, B.Term.Rwt{_, _, _}}}: reject(Sd.Name.is_eq(k, Pg.Program.name.main()))

def same(+ds: List<&2, B.Def>) ->
  {R.accepts(J.head(ds), El.Book.get(ds, Pg.Program.name.main())) == I.accepts(ds) : Bool}:
  match ds:
    case Nil{}: {==}
    case Con{B.Def{+k, +ty, +v, +o}, +rest}:
      +d : B.Def = B.Def{k, ty, v, o}
      +b = Sd.Name.is_eq(k, Pg.Program.name.main())
      Equal.trans(Bool, R.accepts(b, El.Book.get(d <> rest, Pg.Program.name.main())),
        b && I.accepts([d]), I.accepts(d <> rest),
        select(b, d, El.Book.get(rest, Pg.Program.name.main())), first(k, ty, v, o, rest))
