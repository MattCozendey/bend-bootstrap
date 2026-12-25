import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/valid.bend as Va
import ../../impl.bend as S
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_page.bend as P

# Law.Answers
# ===========

def le_right(+m: Nat, +k: Nat, +p: Nat, h: {Nat.is_lt(Nat.add(m, k), p) == True{} : Bool}) -> {Nat.is_lt(k, p) == True{} : Bool}:
  match m:
    case 0n:
      h
    case 1n+m:
      le_right(m, k, p, K.lt.pred(Nat.add(m, k), p, h))

# with one more page to come, the question is among the first p of what is left
def lt_left(-m: Nat, +m0: Nat, +k: Nat, +p: Nat, -j: Nat, em: {m == 1n+m0 : Nat}, ej: {j == Nat.add(m, k) : Nat}, h: {Nat.is_lt(j, 1n+p) == True{} : Bool}) -> {Nat.is_lt(k, p) == True{} : Bool}:
  le_right(m0, k, p, (%em : {Nat.is_lt(Nat.add(_, k), 1n+p) == True{} : Bool}
    %ej : {Nat.is_lt(_, 1n+p) == True{} : Bool}
    h))

def at_left(+next: Nat, +m: Nat, +k: Nat, -j: Nat, -at: Nat, ea: {at == Nat.add(next, j) : Nat}, ej: {j == Nat.add(m, k) : Nat}) -> {at == Nat.add(Nat.add(next, m), k) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(next, m), k), Nat.add(next, Nat.add(m, k)), K.add.assoc(next, m, k)) : {at == _ : Nat}
  %ej : {at == Nat.add(next, _) : Nat}
  ea

def Rest(p: Nat, +fuel: U32, +limits: Contract.Limits, +at: Nat, s: V.Session) -> Type:
  P.Pages(p, s, fuel, limits, at)

def step(+p: Nat, +w: V.Paid, +batch: List<&2, S.Question>, +left: List<&2, S.Question>, +next: Nat, +again: Bool, +fuel: U32, +limits: Contract.Limits, +j: Nat, +q: S.Question, +at: Nat, +m0: Nat,
  +em: {P.Limits.m(limits) == 1n+m0 : Nat}, +lt: {Nat.is_lt(j, 1n+p) == True{} : Bool}, +ea: {at == Nat.add(next, j) : Nat},
  t: P.Turn<P.Limits.m(limits), left, j, q, P.Paid.c(w), P.Limits.room(limits), U32.is_zero(P.Paid.fuel(w))>,
  go: @k: Nat -> {Nat.is_lt(k, p) == True{} : Bool} -> P.At(S.Questions.drop(P.Limits.m(limits), left), k, q) -> {at == Nat.add(Nat.add(next, P.Limits.m(limits)), k) : Nat} ->
    P.Pages(p, V.Session{P.Paid.c(w), batch, S.Questions.drop(P.Limits.m(limits), left), Nat.add(next, P.Limits.m(limits)), again}, fuel, limits, at)) ->
  Sl.Solved.Say(Sp.solver(), P.After(w, batch, left, next, again, limits), y => P.Answered.On(at, y), s => Rest(p, fuel, limits, at, s)):
  match t:
    case P.Turn.here{_, e}:
      P.on_page(S.Questions.drop(P.Limits.m(limits), left), P.Paid.c(w), batch, Nat.add(next, P.Limits.m(limits)), again,
        V.Page{next, V.Says.of(P.Limits.m(limits), left, P.Paid.c(w), P.Limits.room(limits), U32.is_zero(P.Paid.fuel(w)))}, P.Paid.fuel(w), y => P.Answered.On(at, y), s => Rest(p, fuel, limits, at, s),
        P.answered(V.Says.of(P.Limits.m(limits), left, P.Paid.c(w), P.Limits.room(limits), U32.is_zero(P.Paid.fuel(w))), next, j,
          V.Say.of(P.Paid.c(w), q, P.Limits.room(limits), U32.is_zero(P.Paid.fuel(w))), at, ea, e))
    case P.Turn.later{+k, +ej, +e}:
      P.on_next(S.Questions.drop(P.Limits.m(limits), left), P.Paid.c(w), batch, Nat.add(next, P.Limits.m(limits)), again,
        V.Page{next, V.Says.of(P.Limits.m(limits), left, P.Paid.c(w), P.Limits.room(limits), U32.is_zero(P.Paid.fuel(w)))}, P.Paid.fuel(w), y => P.Answered.On(at, y), s => Rest(p, fuel, limits, at, s),
        k, q, e, go(k, lt_left(P.Limits.m(limits), m0, k, p, j, em, ej, lt), e, at_left(next, P.Limits.m(limits), k, j, at, ea, ej)))

def go(n: Nat, +c: V.Compiled, +batch: List<&2, S.Question>, +left: List<&2, S.Question>, +next: Nat, +again: Bool, +fuel: U32, +limits: Contract.Limits, +j: Nat, +q: S.Question, +at: Nat, +m0: Nat,
  +em: {P.Limits.m(limits) == 1n+m0 : Nat}, +lt: {Nat.is_lt(j, n) == True{} : Bool}, +h: P.At(left, j, q), +ea: {at == Nat.add(next, j) : Nat}) ->
  P.Pages(n, V.Session{c, batch, left, next, again}, fuel, limits, at):
  match n:
    case 0n:
      K.lt.zero(P.Pages(0n, V.Session{c, batch, left, next, again}, fuel, limits, at), j, lt)
    case 1n+(+p):
      %Equal.sym(P.Solved(), V.Solver.page(V.Session{c, batch, left, next, again}, fuel, limits), P.After(V.Compiled.work(c, fuel, batch), batch, left, next, again, limits), P.paged(c, batch, left, next, again, fuel, limits)) :
        Sl.Solved.Say(Sp.solver(), _, y => P.Answered.On(at, y), s => Rest(p, fuel, limits, at, s))
      step(p, V.Compiled.work(c, fuel, batch), batch, left, next, again, fuel, limits, j, q, at, m0, em, lt, ea,
        P.turn(P.Limits.m(limits), left, j, q, P.Paid.c(V.Compiled.work(c, fuel, batch)), P.Limits.room(limits), U32.is_zero(P.Paid.fuel(V.Compiled.work(c, fuel, batch))), h),
        k => lt2 => h2 => ea2 => go(p, P.Paid.c(V.Compiled.work(c, fuel, batch)), batch, S.Questions.drop(P.Limits.m(limits), left), Nat.add(next, P.Limits.m(limits)), again, fuel, limits, k, q, at, m0, em, lt2, h2, ea2))

def lt_length(qs: List<&2, S.Question>, j: Nat, -q: S.Question, h: P.At(qs, j, q)) -> {Nat.is_lt(j, List.length(&2, S.Question, qs)) == True{} : Bool}:
  match qs j:
    case Nil{} j:
      P.no_question({Nat.is_lt(j, 0n) == True{} : Bool}, q, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      lt_length(rest, j, q, h)

# a limit that allows an answer is a successor
type Pred<-m: Nat> is Data:
  Pred{m0: Nat, e: {m == 1n+m0 : Nat}}

def pred(m: Nat, +a: U32, e: {U32.to_nat(a) == m : Nat}, h: {U32.is_zero(a) == False{} : Bool}) -> Pred<m>:
  match m:
    case 0n:
      K.ft(Pred<0n>, (%Equal.trans(U32, a, U32.from_nat(U32.to_nat(a)), 0, Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, Va.back(a)), Equal.cong(Nat, U32, n => U32.from_nat(n), U32.to_nat(a), 0n, e)) :
        {U32.is_zero(_) == False{} : Bool}
      h))
    case 1n+m:
      +k = m
      Pred{k, {==}}

def with_pred(+c: V.Compiled, +batch: List<&2, S.Question>, +fuel: U32, +limits: Contract.Limits, +at: Nat, +q: S.Question, +h: P.At(batch, at, q), x: Pred<P.Limits.m(limits)>) ->
  P.Pages(List.length(&2, S.Question, batch), V.Session{c, batch, batch, 0n, False{}}, fuel, limits, at):
  match x:
    case Pred{m0, e}:
      go(List.length(&2, S.Question, batch), c, batch, batch, 0n, False{}, fuel, limits, at, q, at, m0, e, lt_length(batch, at, q, h), h, {==})

def answers(i: S.Instance, c: V.Compiled, r: Sp.Represents(c, i), batch: List<&2, S.Question>, implied: Contract.ImpliedVerdict, fuel: U32, limits: Contract.Limits,
  allowed: Sl.Some.Allowed(Contract.Limits.max_answers_per_page(limits)), at: Nat, q: S.Question, h: P.At(batch, at, q)) ->
  Either<P.Pages(List.length(&2, S.Question, batch), V.Session{c, batch, batch, 0n, False{}}, fuel, limits, at), Sl.Silence.True(i, q, implied)>:
  +l = limits
  Inl{with_pred(c, batch, fuel, l, at, q, h, pred(P.Limits.m(l), Contract.Limits.max_answers_per_page(l), {==}, allowed))}

# Law.Answers, whole
def law_answers() -> Sl.Law.Answers(Sp.solver()):
  i => c => r => batch => implied => fuel => limits => allowed => at => q => h => answers(i, c, r, batch, implied, fuel, limits, allowed, at, q, h)
