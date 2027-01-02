import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../search.bend as F
import ./solver_page.bend as P
import ../../../Shared/proofs/u32.bend as U321
import ./maker.bend as Mk
import ../solver_spec.bend as Sol

# Law.Answers
# ===========

def le_right(+m: Nat, +k: Nat, +p: Nat, h: K.Yes(Nat.is_lt(Nat.add(m, k), p))) -> K.Yes(Nat.is_lt(k, p)):
  match m:
    case 0n:
      h
    case 1n+m:
      le_right(m, k, p, K.lt.pred(Nat.add(m, k), p, h))

def Rest(~X: Type, ~ma: Mk.Maker<X>, p: Nat, +fuel: U32, +limits: Contract.Limits, +at: Nat, s: F.Session<X>) -> Type:
  P.Pages(~X, ~ma, p, s, fuel, limits, at)

def step(~X: Type, ~ma: Mk.Maker<X>, +p: Nat, +c: V.Compiled, -held: P.Held(X), +spare: U32, +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +again: Bool, +fuel: U32, +limits: Contract.Limits, -st: V.Stay, +j: Nat, +q: D.Question, +at: Nat, +m0: Nat,
  +em: {P.Limits.m(limits) == 1n+m0 : Nat}, +lt: K.Yes(Nat.is_lt(j, 1n+p)), +ea: {at == Nat.add(next, j) : Nat},
  t: P.Turn<P.Limits.m(limits), left, j, q, c, P.Limits.room(limits)>,
  go: @k: Nat -> K.Yes(Nat.is_lt(k, p)) -> P.At(D.Questions.drop(P.Limits.m(limits), left), k, q) -> {at == Nat.add(Nat.add(next, P.Limits.m(limits)), k) : Nat} ->
    P.Pages(~X, ~ma, p, F.Session{V.Session{c, batch, D.Questions.drop(P.Limits.m(limits), left), Nat.add(next, P.Limits.m(limits)), again}, held, st}, fuel, limits, at)) ->
  Sl.Solved.Say(Mk.solver(~X, ~ma), P.Given(X, c, held, batch, left, next, again, limits, spare, st), y => P.Answered.On(~X, ~ma, at, y), s => Rest(~X, ~ma, p, fuel, limits, at, s)):
  match t:
    case P.Turn.here{_, e}:
      -t1 = V.Says.of(P.Limits.m(limits), left, c, P.Limits.room(limits))
      P.on_page(~X, ~ma, D.Questions.drop(P.Limits.m(limits), left), c, held, batch, Nat.add(next, P.Limits.m(limits)), again, P.The(c, left, next, limits), spare, st, y => P.Answered.On(~X, ~ma, at, y), s => Rest(~X, ~ma, p, fuel, limits, at, s),
        (+z = V.Say.of(c, q, P.Limits.room(limits)); %Equal.sym(Nat, at, Nat.add(next, j), ea) : P.Answered.On(~X, ~ma, _, V.Page{next, t1}); Tuple{Sol.Say.verdict(z), Sol.Gives{z, (%e : {V.Says.at(t1, next, Nat.add(next, j)) == _ : Maybe<&2, V.Say>}; P.says_at(t1, next, j)), {==}}}))
    case P.Turn.later{+k, +ej, +e}:
      P.on_next(~X, ~ma, D.Questions.drop(P.Limits.m(limits), left), c, held, batch, Nat.add(next, P.Limits.m(limits)), again, P.The(c, left, next, limits), spare, st, y => P.Answered.On(~X, ~ma, at, y), s => Rest(~X, ~ma, p, fuel, limits, at, s),
        k, q, e, go(k, le_right(m0, k, p, (%em : K.Yes(Nat.is_lt(Nat.add(_, k), 1n+p)) %ej : K.Yes(Nat.is_lt(_, 1n+p)) lt)), e, (%Equal.sym(Nat, Nat.add(Nat.add(next, P.Limits.m(limits)), k), Nat.add(next, Nat.add(P.Limits.m(limits), k)), K.add.assoc(next, P.Limits.m(limits), k)) : {at == _ : Nat}; %ej : {at == Nat.add(next, _) : Nat}; ea)))

def walk(~X: Type, ~ma: Mk.Maker<X>, n: Nat, +c: V.Compiled, held: P.Held(X), +batch: List<&2, D.Question>, +left: List<&2, D.Question>, +next: Nat, +again: Bool, +fuel: U32, +limits: Contract.Limits, st: V.Stay, +j: Nat, +q: D.Question, +at: Nat, +m0: Nat,
  +em: {P.Limits.m(limits) == 1n+m0 : Nat}, +lt: K.Yes(Nat.is_lt(j, n)), +h: P.At(left, j, q), +ea: {at == Nat.add(next, j) : Nat}) ->
  P.Pages(~X, ~ma, n, F.Session{V.Session{c, batch, left, next, again}, held, st}, fuel, limits, at):
  match n:
    case 0n:
      K.lt.zero(P.Pages(~X, ~ma, 0n, F.Session{V.Session{c, batch, left, next, again}, held, st}, fuel, limits, at), j, lt)
    case 1n+(+p):
      P.paging(~X, ~ma, c, held, batch, left, next, again, fuel, limits, st, x => Sl.Solved.Say(Mk.solver(~X, ~ma), x, y => P.Answered.On(~X, ~ma, at, y), s => Rest(~X, ~ma, p, fuel, limits, at, s)),
        w => st2 => P.each(X, P.Work(~X, ~ma, w, held, batch, again), x => Sl.Solved.Say(Mk.solver(~X, ~ma), P.After(X, x, batch, left, next, again, limits, st2), y => P.Answered.On(~X, ~ma, at, y), s => Rest(~X, ~ma, p, fuel, limits, at, s)),
          +c2 => held2 => +spare => more => (+t1 = P.Seen(c2, left, limits); P.after(X, c2, held2, spare, more, batch, left, next, again, limits, st2, x => Sl.Solved.Say(Mk.solver(~X, ~ma), x, y => P.Answered.On(~X, ~ma, at, y), s => Rest(~X, ~ma, p, fuel, limits, at, s)),
            step(~X, ~ma, p, t1, held2, spare, batch, left, next, again, fuel, limits, st2, j, q, at, m0, em, lt, ea, P.turn(P.Limits.m(limits), left, j, q, t1, P.Limits.room(limits), h),
              k => lt2 => h2 => ea2 => walk(~X, ~ma, p, t1, held2, batch, D.Questions.drop(P.Limits.m(limits), left), Nat.add(next, P.Limits.m(limits)), again, fuel, limits, st2, k, q, at, m0, em, lt2, h2, ea2))))))

def lt_length(qs: List<&2, D.Question>, j: Nat, -q: D.Question, h: P.At(qs, j, q)) -> K.Yes(Nat.is_lt(j, List.length(&2, D.Question, qs))):
  match qs j:
    case Nil{} j:
      P.no_question(K.Yes(Nat.is_lt(j, 0n)), q, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      lt_length(rest, j, q, h)

# a limit that allows an answer is a successor
type Pred<-m: Nat> is Data:
  Pred{m0: Nat, e: {m == 1n+m0 : Nat}}

def pred(m: Nat, +a: U32, e: {U32.to_nat(a) == m : Nat}, h: K.No(U32.is_zero(a))) -> Pred<m>:
  match m:
    case 0n:
      K.ft(Pred<0n>, (%Equal.trans(U32, a, U32.from_nat(U32.to_nat(a)), 0, Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, U321.back(a)), Equal.cong(Nat, U32, n => U32.from_nat(n), U32.to_nat(a), 0n, e)) :
        K.No(U32.is_zero(_))
      h))
    case 1n+m:
      +k = m
      Pred{k, {==}}

def with_pred(~X: Type, ~ma: Mk.Maker<X>, +c: V.Compiled, held: P.Held(X), st: V.Stay, +batch: List<&2, D.Question>, +fuel: U32, +limits: Contract.Limits, +at: Nat, +q: D.Question, +h: P.At(batch, at, q), x: Pred<P.Limits.m(limits)>) ->
  P.Pages(~X, ~ma, List.length(&2, D.Question, batch), F.Session{V.Session{c, batch, batch, 0n, False{}}, held, st}, fuel, limits, at):
  match x:
    case Pred{m0, e}:
      walk(~X, ~ma, List.length(&2, D.Question, batch), c, held, batch, batch, 0n, False{}, fuel, limits, st, at, q, at, m0, e, lt_length(batch, at, q, h), h, {==})

def kept(~X: Type, ~ma: Mk.Maker<X>, i: D.Instance, c: F.Kept<X>, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict, fuel: U32, limits: Contract.Limits, allowed: Sl.Some.Allowed(Contract.Limits.max_answers_per_page(limits)), at: Nat, q: D.Question, h: P.At(batch, at, q)) ->
  Either<P.Pages(~X, ~ma, List.length(&2, D.Question, batch), F.Solver.start(~X, c, batch, implied), fuel, limits, at), Sl.Silence.True(i, q, implied)>:
  match c:
    case F.Kept{c, held, st}:
      +l = limits
      Inl{with_pred(~X, ~ma, c, held, st, batch, fuel, l, at, q, h, pred(P.Limits.m(l), Contract.Limits.max_answers_per_page(l), {==}, allowed))}

# Law.Answers, whole
def law_answers(~X: Type, ~ma: Mk.Maker<X>) -> Sl.Law.Answers(Mk.solver(~X, ~ma)):
  i => c => _ => batch => implied => fuel => limits => allowed => at => q => h => kept(~X, ~ma, i, c, batch, implied, fuel, limits, allowed, at, q, h)
