import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Shared/shared.bend as Sd
import ./impl.bend as I

# The argument is evaluated before dispatch, even when the body ignores it.
def ready(+ds: List<&2, Bk.Def>, +x: Bk.Term) -> Type:
  {El.Eval.step(ds, x) == None{} : Maybe<Bk.Term>} & {El.Eval.vals(ds, x, False{}) == True{} : Bool}

def pair(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, p: ready(ds, a), q: ready(ds, b)) ->
  ready(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}):
  (+sa, +va) = p
  (+sb, +vb) = q
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, sa) :
    {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>} &
    {Bool.and(El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{})) == True{} : Bool}
  %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, va) :
    {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, None{}, _, El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>} &
    {Bool.and(_, El.Eval.vals(ds, b, False{})) == True{} : Bool}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, sb) :
    {El.Eval.step.tup_b(Bk.Quan.Q1{}, a, _) == None{} : Maybe<Bk.Term>} &
    {El.Eval.vals(ds, b, False{}) == True{} : Bool}
  ({==}, vb)

def two(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term, p: ready(ds, a), q: ready(ds, b)) ->
  ready(ds, Pg.Program.ctor(k, [a, b])):
  +end : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
  pair(ds, Bk.Term.Lab{k}, Pg.Program.fields([a, b]), ({==}, {==}),
    pair(ds, a, Pg.Program.fields([b]), p, pair(ds, b, end, q, ({==}, {==}))))

def bit(+ds: List<&2, Bk.Def>, b: Bool) -> ready(ds, Pg.Program.bit(b)):
  match b:
    case True{}: ({==}, {==})
    case False{}: ({==}, {==})

def word(+ds: List<&2, Bk.Def>, n: Nat, w: Word(n)) -> ready(ds, Pg.Program.word(n, w)):
  match n:
    case 0n:
      match w:
        case WNil{}: ({==}, {==})
    case 1n++p:
      match w:
        case WCon{+b, +r}:
          two(ds, Pg.Program.name.wcon(), Pg.Program.bit(b), Pg.Program.word(p, r), bit(ds, b), word(ds, p, r))

def bytes(+ds: List<&2, Bk.Def>, i: List<&2, Word(8n)>) -> ready(ds, Pg.Program.bytes(i)):
  match i:
    case Nil{}: ({==}, {==})
    case Con{+b, +r}:
      two(ds, Pg.Program.name.con(), Pg.Program.word(8n, b), Pg.Program.bytes(r), word(ds, 8n, b), bytes(ds, r))

def apply(m: Maybe<Bk.Def>, n: Maybe<Bk.Def>, r: Maybe<Bk.Def>, +x: Bk.Term, sx: Maybe<Bk.Term>, +vx: Bool) -> Maybe<Bk.Term>:
  El.Eval.step.app(Bk.Quan.Q1{}, Bk.Term.Ref{Pg.Program.name.main()}, x,
    El.Eval.call.if(True{}, El.Eval.callWalk.def(m, [])), El.Eval.waits(El.Eval.callWalk.def(n, [])),
    True{}, sx, vx, El.Eval.call.if(vx, El.Eval.callWalk.def(r, [El.Arg{Bk.Quan.Q1{}, x}])))

def literal(k: List<&2, Word(8n)>, u: List<&2, Word(8n)>) -> Bk.Term:
  Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}}

def dispatch(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +name: List<&2, Word(8n)>, +ty: Bk.Term, +op: Bool,
  +k: List<&2, Word(8n)>, +u: List<&2, Word(8n)>,
  input: ready(ds, Pg.Program.bytes(i)), hit: {El.Book.get(ds, Pg.Program.name.main()) == Some{Bk.Def{name, ty, Bk.Term.Lam{Bk.Quan.Q1{}, literal(k, u)}, op}} : Maybe<Bk.Def>}) ->
  {El.Eval.step(ds, Pg.Program.start(i)) == Some{literal(k, u)} : Maybe<Bk.Term>}:
  (+sx, +vx) = input
  +x = Pg.Program.bytes(i)
  +d : Bk.Def = Bk.Def{name, ty, Bk.Term.Lam{Bk.Quan.Q1{}, literal(k, u)}, op}
  %Equal.sym(Maybe<Bk.Def>, El.Book.get(ds, Pg.Program.name.main()), Some{d}, hit) :
    {apply(_, _, _, x, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{})) == Some{literal(k, u)} : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), None{}, sx) :
    {apply(Some{d}, Some{d}, Some{d}, x, _, El.Eval.vals(ds, x, False{})) == Some{literal(k, u)} : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(ds, x, False{}), True{}, vx) :
    {apply(Some{d}, Some{d}, Some{d}, x, None{}, _) == Some{literal(k, u)} : Maybe<Bk.Term>}
  {==}

def answer(m: Nat) -> Maybe<&2, List<&2, Word(8n)>>:
  match m:
    case 0n: Some{[]}
    case 1n+_: None{}

def done(+ds: List<&2, Bk.Def>, m: Nat, +k: List<&2, Word(8n)>, +u: List<&2, Word(8n)>,
  eq: {Sd.Name.is_eq(k, Pg.Program.name.nil()) && Sd.Name.is_eq(u, Pg.Program.name.unit()) == True{} : Bool}) ->
  {Pg.Program.result(ds, El.Eval.run(m, ds, Some{literal(k, u)})) == answer(m) : Maybe<&2, List<&2, Word(8n)>>}:
  match m:
    case 0n:
      %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.nil()), Sd.Name.is_eq(u, Pg.Program.name.unit())), True{}, eq) :
        {Pg.Program.unbytes.nil(_) == Some{[]} : Maybe<&2, List<&2, Word(8n)>>}
      {==}
    case 1n+r:
      match r:
        case 0n: {==}
        case 1n+_: {==}

def false_only(b: Bool) -> Type:
  match b:
    case False{}: Unit
    case True{}: Empty

def contradiction(e: {False{} == True{} : Bool}) -> Empty:
  %e : false_only(_)
  Unit{}

def accepted(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: Nat) -> Type:
  {Pg.Program.gives.of(Some{ds}, i, 1n+m) == answer(m) : Maybe<&2, List<&2, Word(8n)>>}

def found(+full: List<&2, Bk.Def>, +name: List<&2, Word(8n)>, +ty: Bk.Term, +op: Bool,
  +k: List<&2, Word(8n)>, +u: List<&2, Word(8n)>, +tail: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: Nat, b: Bool,
  same: {El.Book.get(full, Pg.Program.name.main()) == El.Book.get(Bk.Def{name, ty, Bk.Term.Lam{Bk.Quan.Q1{}, literal(k, u)}, op} <> tail, Pg.Program.name.main()) : Maybe<Bk.Def>},
  first: {Sd.Name.is_eq(name, Pg.Program.name.main()) == b : Bool},
  ok: {Bool.and(b, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.nil()), Sd.Name.is_eq(u, Pg.Program.name.unit()))) == True{} : Bool}) ->
  accepted(full, i, m):
  match b:
    case False{}:
      Empty.absurd(accepted(full, i, m), contradiction(ok))
    case True{}:
      +d : Bk.Def = Bk.Def{name, ty, Bk.Term.Lam{Bk.Quan.Q1{}, literal(k, u)}, op}
      +ds : List<&2, Bk.Def> = d <> tail
      +hit = {(%Equal.sym(Bool, Sd.Name.is_eq(name, Pg.Program.name.main()), True{}, first) :
        {El.Book.get.if(_, d, El.Book.get(tail, Pg.Program.name.main())) == Some{d} : Maybe<Bk.Def>}; {==}) :
          {El.Book.get(ds, Pg.Program.name.main()) == Some{d} : Maybe<Bk.Def>}}
      +lookup = Equal.trans(Maybe<Bk.Def>, El.Book.get(full, Pg.Program.name.main()), El.Book.get(ds, Pg.Program.name.main()), Some{d}, same, hit)
      +step = dispatch(full, i, name, ty, op, k, u, bytes(full, i), lookup)
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(full, Pg.Program.start(i)), Some{literal(k, u)}, step) :
        {Pg.Program.result(full, El.Eval.run(m, full, _)) == answer(m) : Maybe<&2, List<&2, Word(8n)>>}
      done(full, m, k, u, ok)

def head(+full: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: Nat,
  same: {El.Book.get(full, Pg.Program.name.main()) == El.Book.get(ds, Pg.Program.name.main()) : Maybe<Bk.Def>}, ok: {I.accepts(ds) == True{} : Bool}) ->
  accepted(full, i, m):
  match ds:
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+k}, Bk.Term.Lab{+u}}}, +op}, +tail}:
      found(full, name, ty, op, k, u, tail, i, m, Sd.Name.is_eq(name, Pg.Program.name.main()), same, {==}, ok)
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Var{_}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{_}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Var{_}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Var{_}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Ref{_}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{_}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Ref{_}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Ref{_}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Ann{_, _}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{_, _}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Ann{_, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Ann{_, _}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Let{_, _, _}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{_, _, _}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Let{_, _, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Let{_, _, _}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Typ{_}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{_}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Typ{_}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Typ{_}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Min{_, _}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{_, _}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Min{_, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Min{_, _}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.All{_, _, _}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{_, _, _}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.All{_, _, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.All{_, _, _}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Lam{_, _}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{_, _}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Lam{_, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.App{_, _, _}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{_, _, _}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.App{_, _, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.App{_, _, _}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Sig{_, _, _}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{_, _, _}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Sig{_, _, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Sig{_, _, _}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{_, _, _}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{_, _, _}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Tup{_, _, _}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Prj{_}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{_}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Prj{_}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Prj{_}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Enu{_}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{_}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Enu{_}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Enu{_}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Lab{_}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lab{_}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Mat{_, _, _}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{_, _, _}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Mat{_, _, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Mat{_, _, _}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Efq{}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Efq{}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Efq{}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Eql{_, _, _}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{_, _, _}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Eql{_, _, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Eql{_, _, _}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Rfl{}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Rfl{}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Rfl{}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Rwt{_, _, _}}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{_, _, _}, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Rwt{_, _, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Rwt{_, _, _}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q0{}, _}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q0{}, _, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q2{}, _}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Con{Bk.Def{+name, +ty, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q2{}, _, _}}, +op}, +tail}: Empty.absurd(accepted(full, i, m), contradiction(ok))
    case Nil{}: Empty.absurd(accepted(full, i, m), contradiction(ok))


def visible(+ds: List<&2, Bk.Def>) -> Maybe<Bk.Def>:
  El.Book.get(ds, Pg.Program.name.main())

def skip(+n: Nat, +d: Bk.Def, +tail: List<&2, Bk.Def>, b: Bool, same: {visible(d <> tail) == El.Book.get.if(b, d, visible(tail)) : Maybe<Bk.Def>}, ih: {visible(tail) == visible(I.seek(n, tail)) : Maybe<Bk.Def>}) ->
  {El.Book.get.if(b, d, visible(tail)) == visible(I.branch(b, d <> tail, u => I.seek(n, tail))) : Maybe<Bk.Def>}:
  match b:
    case False{}: ih
    case True{}: Equal.sym(Maybe<Bk.Def>, visible(d <> tail), Some{d}, same)

def keep(+n: Nat, +ds: List<&2, Bk.Def>) -> {visible(ds) == visible(I.seek(n, ds)) : Maybe<Bk.Def>}:
  match n ds:
    case 0n _: {==}
    case 1n+_ Nil{}: {==}
    case 1n++j Con{Bk.Def{+k, +t, +v, +o}, +tail}:
      skip(j, Bk.Def{k,t,v,o}, tail, Sd.Name.is_eq(k, Pg.Program.name.main()), {==}, keep(j, tail))

def check(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: Nat, b: Bool, fuel: Nat,
  first: {I.accepts(ds) == b : Bool}, ok: {I.extend(b, fuel, ds) == True{} : Bool}) -> accepted(ds, i, m):
  match b fuel:
    case True{} _: head(ds, ds, i, m, {==}, first)
    case False{} 0n: Empty.absurd(accepted(ds, i, m), contradiction(ok))
    case False{} 1n++j: head(ds, I.seek(1n+j, ds), i, m, keep(1n+j, ds), ok)

def after(+fuel: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: Nat, ok: {I.probe(fuel, ds) == True{} : Bool}) ->
  accepted(ds, i, m):
  check(ds, i, m, I.accepts(ds), fuel, {==}, ok)

def gives(+fuel: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, ok: {I.probe(fuel, ds) == True{} : Bool}) ->
  {Pg.Program.gives.of(Some{ds}, i, 1n) == Some{[]} : Maybe<&2, List<&2, Word(8n)>>}:
  after(fuel, ds, i, 0n, ok)

def output(x: Maybe<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match x:
    case None{}: []
    case Some{o}: o

def before(b: Bool, +i: List<&2, Word(8n)>) ->
  {output(Pg.Program.result.if(b, Pg.Program.start(i))) == [] : List<&2, Word(8n)>}:
  match b:
    case True{}: {==}
    case False{}: {==}

def empty(m: Nat) -> {output(answer(m)) == [] : List<&2, Word(8n)>}:
  match m:
    case 0n: {==}
    case 1n+_: {==}

def only(+fuel: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, n: Nat, ok: {I.probe(fuel, ds) == True{} : Bool}) ->
  {output(Pg.Program.gives.of(Some{ds}, i, n)) == [] : List<&2, Word(8n)>}:
  match n:
    case 0n:
      before(El.Eval.vals(ds, Pg.Program.start(i), False{}), i)
    case 1n++m:
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.gives.of(Some{ds}, i, 1n+m), answer(m), after(fuel, ds, i, m, ok)) :
        {output(_) == [] : List<&2, Word(8n)>}
      empty(m)

def unique(+fuel: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>,
  ok: {I.probe(fuel, ds) == True{} : Bool}, e: {Pg.Program.gives.of(Some{ds}, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {o == [] : List<&2, Word(8n)>}:
  %e : {output(_) == [] : List<&2, Word(8n)>}
  only(fuel, ds, i, n, ok)
