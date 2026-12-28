import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/num.bend as Nu
import ../../spec.bend as S
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../rest.bend as Y
import ../solver.bend as V
import ../turns.bend as T
import ../search.bend as F
import ../solver_spec.bend as Sp
import ./solver_page.bend as P
import ./checks_bare.bend as B
import ./checks_go.bend as Go

# A page of one question that rests on no hole
# ============================================

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Marks() -> Data:
  Nm.Trie<Bool>

type Shape<-X: Type, -held: P.Held(X)> is Data:
  Shape.none{e: {held == None{} : P.Held(X)}}
  Shape.some{-h: F.Held<X>, e: {held == Some{h} : P.Held(X)}}

def shape(-X: Type, held: P.Held(X)) -> Shape<X, held>:
  match held:
    case None{}:
      Shape.none{{==}}
    case Some{h}:
      Shape.some{h, {==}}

# the search has nothing to do for the question
# ---------------------------------------------

def none_put(a: Bool, -b: Bool, -ks: Names(), -rest: List<&2, Names()>) -> {T.Asks.put(Bool.and(a, Bool.and(False{}, b)), ks, rest) == rest : List<&2, Names()>}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def none_of(+q: S.Question, +names: Marks(), +over: Marks(), +once: Bool, +t: V.Tried, +more: List<&2, V.Tried>, +ks: Names(), +ea: Go.Asks(q, names, ks), +nh: {Y.Names.meet(ks, over) == False{} : Bool}) -> {T.Asks.of([q], names, over, once, t, more) == Nil{} : List<&2, Names()>}:
  %Equal.sym(V.Ask, V.Question.ask(q, names), V.Ask.goals{ks}, ea) : {T.Ask.wants(_, names, over, once, t, more, Nil{}) == Nil{} : List<&2, Names()>}
  %Equal.sym(Bool, Y.Names.meet(ks, over), False{}, nh) : {T.Asks.put(Bool.and(Bool.not(T.Tried.any(Con{t, more}, ks)), Bool.and(_, T.Bool.else(once, u => V.Names.are_once(V.Part.ks(V.Names.part(ks, V.Tried.x(t))), names)))), ks, Nil{}) == Nil{} : List<&2, Names()>}
  none_put(Bool.not(T.Tried.any(Con{t, more}, ks)), T.Bool.else(once, u => V.Names.are_once(V.Part.ks(V.Names.part(ks, V.Tried.x(t))), names)), ks, Nil{})

def none_if(whole: Bool, i: S.Instance, +q: S.Question, +names: Marks(), +over: Marks(), +t: V.Tried, +more: List<&2, V.Tried>, +ks: Names(), +ea: Go.Asks(q, names, ks), +nh: {Y.Names.meet(ks, over) == False{} : Bool}) -> {T.Asks.if(whole, i, [q], names, over, t, more) == Nil{} : List<&2, Names()>}:
  match whole i:
    case True{} S.Instance{+ds, Con{_, _}}:
      none_of(q, names, over, V.Names.are_once(Sl.Defs.names(ds), names), t, more, ks, ea, nh)
    case True{} S.Instance{_, Nil{}}:
      {==}
    case False{} S.Instance{_, _}:
      {==}

# the question asks for its names, and none of them rests on a hole
def Plain(q: S.Question, +ks: Names(), c: V.Compiled) -> Data:
  match c:
    case V.Compiled{_, names, _, _, over, _, _, _}:
      Sp.And<Go.Asks(q, names, ks), {Y.Names.meet(ks, over) == False{} : Bool}>

def no_asks(c: V.Compiled, +q: S.Question, +ks: Names(), h: Plain(q, ks, c)) -> {T.Compiled.asks(c, [q]) == Nil{} : List<&2, Names()>}:
  match c h:
    case V.Compiled{i, +names, _, whole, +over, +t, +more, _} Sp.And{ea, nh}:
      none_if(whole, i, q, names, over, t, more, ks, ea, nh)

def steps_false(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Nat, -qs: List<&2, S.Question>, -asks: List<&2, Names()>, -n: Nat, -c: V.Compiled, -held: P.Held(X), -fuel: U32) ->
  {F.Steps.go(~X, ~make, ~edit, ~propose, ~steps, m, qs, asks, n, F.Step{c, held, fuel, False{}}) == F.Step{c, held, fuel, False{}} : F.Step<X>}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

# there was nothing to find, and a new look says so too
def now_none(same: Bool, -c: V.Compiled, -qs: List<&2, S.Question>, no: {T.Compiled.asks(c, qs) == Nil{} : List<&2, Names()>}) -> {F.Asks.now(same, Nil{}, c, qs) == Nil{} : List<&2, Names()>}:
  match same:
    case True{}:
      {==}
    case False{}:
      no

# the one step says that there is nothing to do
def step_none(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, -c: V.Compiled, -held: P.Held(X), +sh: Shape<X, held>, -fuel: U32) ->
  {F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, Nil{}, fuel) == F.Step{c, held, fuel, False{}} : F.Step<X>}:
  match sh:
    case Shape.none{+e}:
      %Equal.sym(P.Held(X), held, None{}, e) : {F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, _, Nil{}, fuel) == F.Step{c, _, fuel, False{}} : F.Step<X>}
      {==}
    case Shape.some{h, +e}:
      %Equal.sym(P.Held(X), held, Some{h}, e) : {F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, _, Nil{}, fuel) == F.Step{c, _, fuel, False{}} : F.Step<X>}
      {==}

def steps_none(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, again: Bool, m: Nat, +c: V.Compiled, -held: P.Held(X), +sh: Shape<X, held>, +q: S.Question, -fuel: U32,
  +no: {T.Compiled.asks(c, [q]) == Nil{} : List<&2, Names()>}) -> {F.Steps.all(~X, ~make, ~edit, ~propose, ~steps, again, m, c, held, [q], fuel) == F.Step{c, held, fuel, False{}} : F.Step<X>}:
  match again m:
    case True{} 1n++m:
      +n = F.Compiled.found(c)
      %Equal.sym(List<&2, Names()>, T.Compiled.asks(c, [q]), Nil{}, no) : {F.Steps.go(~X, ~make, ~edit, ~propose, ~steps, 1n+m, [q], _, n, F.Step{c, held, fuel, True{}}) == F.Step{c, held, fuel, False{}} : F.Step<X>}
      %Equal.sym(List<&2, Names()>, F.Asks.now(Nat.is_eq(n, n), Nil{}, c, [q]), Nil{}, now_none(Nat.is_eq(n, n), c, [q], no)) :
        {F.Steps.go(~X, ~make, ~edit, ~propose, ~steps, m, [q], _, n, F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, _, fuel)) == F.Step{c, held, fuel, False{}} : F.Step<X>}
      %Equal.sym(F.Step<X>, F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, Nil{}, fuel), F.Step{c, held, fuel, False{}}, step_none(~X, ~make, ~edit, ~propose, ~steps, c, held, sh, fuel)) :
        {F.Steps.go(~X, ~make, ~edit, ~propose, ~steps, m, [q], Nil{}, n, _) == F.Step{c, held, fuel, False{}} : F.Step<X>}
      steps_false(~X, ~make, ~edit, ~propose, ~steps, m, [q], Nil{}, n, c, held, fuel)
    case True{} 0n:
      {==}
    case False{} _:
      {==}

def work_none(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, p: V.Paid, -held: P.Held(X), +sh: Shape<X, held>, +q: S.Question, +again: Bool,
  +no: {T.Compiled.asks(P.Paid.c(p), [q]) == Nil{} : List<&2, Names()>}) -> {P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, [q], again) == F.Step{P.Paid.c(p), held, P.Paid.fuel(p), False{}} : F.Step<X>}:
  match p:
    case V.Paid{+c, +fuel}:
      steps_none(~X, ~make, ~edit, ~propose, ~steps, again, U32.to_nat(fuel), c, held, sh, q, fuel, no)

# The page
# --------

def Drops(-m: Nat) -> Data:
  {S.Questions.drop(m, Nil{}) == Nil{} : List<&2, S.Question>}

def drop_none(m: Nat) -> Drops(m):
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def drop_one(m: Nat, -q: S.Question, h: {Nat.is_eq(m, 0n) == False{} : Bool}) -> {S.Questions.drop(m, [q]) == Nil{} : List<&2, S.Question>}:
  match m:
    case 0n:
      K.ft({S.Questions.drop(0n, [q]) == Nil{} : List<&2, S.Question>}, h)
    case 1n+m:
      drop_none(m)

# what c is after the page. st: the core that stays
def Then(c: V.Compiled, +fuel: U32, +q: S.Question, again: Bool, limits: Contract.Limits, st: V.Stay) -> V.Compiled:
  P.Seen(B.Worked(c, fuel, [q], again, st), [q], limits)

def Open(-X: Type, c: V.Compiled, held: P.Held(X), +q: S.Question, again: Bool, st: V.Stay) -> F.Session<X>:
  F.Session{V.Session{c, [q], [q], 0n, again}, held, st}

def given_one(-X: Type, -c: V.Compiled, -held: P.Held(X), -q: S.Question, -again: Bool, -limits: Contract.Limits, -fuel: U32, -st: V.Stay, +hm: {S.Questions.drop(P.Limits.m(limits), [q]) == Nil{} : List<&2, S.Question>}) ->
  {P.Given(X, c, held, [q], [q], 0n, again, limits, fuel, st) == Contract.Solved{P.The(c, [q], 0n, limits), Open(X, c, held, q, True{}, st), fuel, True{}} : P.Solved(X)}:
  %Equal.sym(List<&2, S.Question>, S.Questions.drop(P.Limits.m(limits), [q]), Nil{}, hm) :
    {F.Solved.held(X, V.Session.of(_, c, [q], Nat.add(0n, P.Limits.m(limits)), again, P.The(c, [q], 0n, limits), fuel), held, st) == Contract.Solved{P.The(c, [q], 0n, limits), Open(X, c, held, q, True{}, st), fuel, True{}} : P.Solved(X)}
  {==}

def after_one(-X: Type, -c: V.Compiled, -held: P.Held(X), -fuel: U32, -q: S.Question, -again: Bool, limits: Contract.Limits, -st: V.Stay) -> {P.After(X, F.Step{c, held, fuel, False{}}, [q], [q], 0n, again, limits, st) == P.Given(X, P.Seen(c, [q], limits), held, [q], [q], 0n, again, limits, fuel, st) : P.Solved(X)}:
  match limits:
    case Contract.Limits{_, _, _, _}:
      {==}

# the page after the work r. The core that stays is linear, so r is split once
def paid(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, r: V.Paid & V.Stay, -held: P.Held(X), +sh: Shape<X, held>, +q: S.Question, +again: Bool, +limits: Contract.Limits,
  +hm: {S.Questions.drop(P.Limits.m(limits), [q]) == Nil{} : List<&2, S.Question>}, +ks: Names(), +pl: Plain(q, ks, P.Paid.c(Pair.fst(V.Paid, V.Stay, r)))) ->
  {F.Solver.page.paid(~X, ~make, ~edit, ~propose, ~steps, r, held, P.Limits.m(limits), P.Limits.room(limits), [q], [q], 0n, again)
    == Contract.Solved{P.The(P.Seen(P.Paid.c(Pair.fst(V.Paid, V.Stay, r)), [q], limits), [q], 0n, limits), Open(X, P.Seen(P.Paid.c(Pair.fst(V.Paid, V.Stay, r)), [q], limits), held, q, True{}, Pair.snd(V.Paid, V.Stay, r)), P.Paid.fuel(Pair.fst(V.Paid, V.Stay, r)), True{}} : P.Solved(X)}:
  match r limits:
    case (+p, st) Contract.Limits{+a, +w, +n, +o}:
      +l = {Contract.Limits{a, w, n, o} : Contract.Limits}
      +c2 = P.Seen(P.Paid.c(p), [q], l)
      Equal.trans(P.Solved(X), F.Solver.page.paid(~X, ~make, ~edit, ~propose, ~steps, (p, st), held, P.Limits.m(l), P.Limits.room(l), [q], [q], 0n, again), P.After(X, P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, [q], again), [q], [q], 0n, again, l, st),
        Contract.Solved{P.The(c2, [q], 0n, l), Open(X, c2, held, q, True{}, st), P.Paid.fuel(p), True{}},
        P.paid(~X, ~make, ~edit, ~propose, ~steps, (p, st), held, [q], [q], 0n, again, P.Limits.m(l), P.Limits.room(l)),
        (%Equal.sym(F.Step<X>, P.Work(~X, ~make, ~edit, ~propose, ~steps, p, held, [q], again), F.Step{P.Paid.c(p), held, P.Paid.fuel(p), False{}}, work_none(~X, ~make, ~edit, ~propose, ~steps, p, held, sh, q, again, no_asks(P.Paid.c(p), q, ks, pl))) :
           {P.After(X, _, [q], [q], 0n, again, l, st) == Contract.Solved{P.The(c2, [q], 0n, l), Open(X, c2, held, q, True{}, st), P.Paid.fuel(p), True{}} : P.Solved(X)};
         Equal.trans(P.Solved(X), P.After(X, F.Step{P.Paid.c(p), held, P.Paid.fuel(p), False{}}, [q], [q], 0n, again, l, st), P.Given(X, c2, held, [q], [q], 0n, again, l, P.Paid.fuel(p), st),
           Contract.Solved{P.The(c2, [q], 0n, l), Open(X, c2, held, q, True{}, st), P.Paid.fuel(p), True{}}, after_one(X, P.Paid.c(p), held, P.Paid.fuel(p), q, again, l, st), given_one(X, c2, held, q, again, l, P.Paid.fuel(p), st, hm))))

def page(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, -held: P.Held(X), +sh: Shape<X, held>, +q: S.Question, +again: Bool, +fuel: U32, +limits: Contract.Limits, st: V.Stay,
  +hm: {S.Questions.drop(P.Limits.m(limits), [q]) == Nil{} : List<&2, S.Question>}, +ks: Names(), +pl: Plain(q, ks, B.Worked(c, fuel, [q], again, st))) ->
  {F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, Open(X, c, held, q, again, st), fuel, limits)
    == Contract.Solved{P.The(Then(c, fuel, q, again, limits, st), [q], 0n, limits), Open(X, Then(c, fuel, q, again, limits, st), held, q, True{}, P.Stays(c, fuel, [q], again, st)), P.Paid.fuel(P.Ran(c, fuel, [q], again, st)), True{}} : P.Solved(X)}:
  match limits:
    case Contract.Limits{+a, +w, +n, +o}:
      paid(~X, ~make, ~edit, ~propose, ~steps, V.Compiled.work(c, fuel, [q], again, st), held, sh, q, again, Contract.Limits{a, w, n, o}, hm, ks, pl)
