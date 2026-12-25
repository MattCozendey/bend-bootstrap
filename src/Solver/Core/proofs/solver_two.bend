import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../../laws.bend as Old
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../solver.bend as V
import ../turns.bend as T
import ../search.bend as F
import ./solver_fuel.bend as Fu
import ./solver_split.bend as Q
import ./solver_search.bend as Se
import ./solver_halves.bend as H
import ./solver_unseen.bend as U

# The search over a page break, and the looks of the first page
# =============================================================
#
#   master    what the search leaves with the units k, it leaves with f of them, and then with the g others when it goes
#             on from any instance that differs in the looks only
#
# A value of the proposer can be used one time only. So this is not an equality: it says that Q holds of both runs, when
# it holds of all that they can come to.

def Asks() -> Data:
  List<&2, List<&2, List<&2, Word(8n)>>>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Held(X: Type) -> Type:
  Maybe<&1, F.Held<X>>

# One step of two runs
# --------------------

def To(-X: Type, +c: V.Compiled, +d: V.Compiled, +qs: List<&2, S.Question>, -Q: Se.Two(X)) -> Type:
  @c2: V.Compiled -> @d2: V.Compiled -> @held2: Held(X) -> Se.Keeps(c, c2, qs) -> U.Kin(c, c2) -> U.Kin(d, d2) -> U.Near(c2, d2) -> Q(u => _ => Se.Made(X, c2, held2, u), u => _ => Se.Made(X, d2, held2, u))

def asked(-X: Type, r: X & List<&2, Pr.Proposal>, +c: V.Compiled, +d: V.Compiled, +ks: List<&2, List<&2, Word(8n)>>, +filled: List<&2, Sl.Choice>, -qs: List<&2, S.Question>, -Q: Se.Two(X), hg: @+ps: List<&2, Pr.Proposal> -> U.Near(T.Compiled.give(c, ks, ps), T.Compiled.give(d, ks, ps)), k: To(X, c, d, qs, Q)) ->
  Q(u => _ => F.Step.asked(X, r, c, ks, filled, u), u => _ => F.Step.asked(X, r, d, ks, filled, u)):
  match r:
    case Tuple{x, +ps}:
      +tc = T.Turn.give(T.Turn.is_kept(T.Turns.get(T.Compiled.turns(c), ks)), T.Turns.get(T.Compiled.turns(c), ks), ps)
      +td = T.Turn.give(T.Turn.is_kept(T.Turns.get(T.Compiled.turns(d), ks)), T.Turns.get(T.Compiled.turns(d), ks), ps)
      k(T.Compiled.give(c, ks, ps), T.Compiled.give(d, ks, ps), Some{F.Held{x, ks, filled}}, Se.keeps_with(c, tc, qs), U.kin_with(c, tc), U.kin_with(d, td), hg(ps))

def ask(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, o: T.Order, held: Held(X), +c: V.Compiled, +d: V.Compiled, -qs: List<&2, S.Question>, -Q: Se.Two(X), hg: @+ps: List<&2, Pr.Proposal> -> U.Near(T.Compiled.give(c, Se.Order.ks(o), ps), T.Compiled.give(d, Se.Order.ks(o), ps)), k: To(X, c, d, qs, Q)) ->
  Q(u => y => H.Of(~X, ~make, ~edit, ~propose, ~steps, T.Next.ask{c, u, o}, c, held, y), u => y => H.Of(~X, ~make, ~edit, ~propose, ~steps, T.Next.ask{d, u, o}, d, held, y)):
  match o:
    case T.Order{+ks, +filled, holes, n, ds}:
      asked(X, propose(F.Held.for(~X, ~make, ~edit, held, ks, filled, ds), holes, n), c, d, ks, filled, qs, Q, hg, k)

def took(+x: T.Trial, +c: V.Compiled, +t: V.Turn, +cs: List<&2, Sl.Choice>, +goals: List<&2, Bk.Def>, +step: Nat, -rest: List<&2, V.Try>, +i: S.Instance) -> U.Kin(c, T.Compiled.tried(x, c, t, cs, goals, step, rest, i)):
  U.kin_judged(T.Trial.judge(x, T.Turn.ks(t), i, T.Turn.stay(t), T.Turn.split(t)), c, T.Turn.rest(t, rest), cs, goals, step)

# the turn t of c and the turn t2 of d come to the same
def goes(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, left: List<&2, V.Try>, +t: V.Turn, +t2: V.Turn, +c: V.Compiled, +d: V.Compiled, held: Held(X), -qs: List<&2, S.Question>, -Q: Se.Two(X),
  hv: @+cs: List<&2, Sl.Choice> -> @+goals: List<&2, Bk.Def> -> @+step: Nat -> @+rest: List<&2, V.Try> -> U.Near(U.Tries(t, c, cs, goals, step, rest), U.Tries(t2, d, cs, goals, step, rest)),
  ho: {T.Turn.order(t2, d) == T.Turn.order(t, c) : T.Order}, hg: @+ps: List<&2, Pr.Proposal> -> U.Near(T.Compiled.give(c, T.Turn.ks(t), ps), T.Compiled.give(d, T.Turn.ks(t), ps)), k: To(X, c, d, qs, Q)) ->
  Q(u => y => H.Of(~X, ~make, ~edit, ~propose, ~steps, Se.Goes(left, t, c, u), c, held, y), u => y => H.Of(~X, ~make, ~edit, ~propose, ~steps, Se.Goes(left, t2, d, u), d, held, y)):
  match left:
    case Con{V.Try{+cs, +goals, +step}, +rest}:
      +x = T.Compiled.trial(c, V.Try{cs, goals, step}, T.Turn.filled(t), T.Turn.ks(t))
      +y = T.Compiled.trial(d, V.Try{cs, goals, step}, T.Turn.filled(t2), T.Turn.ks(t2))
      k(U.Tries(t, c, cs, goals, step, rest), U.Tries(t2, d, cs, goals, step, rest), held, Se.keeps_judged(T.Trial.judge(x, T.Turn.ks(t), V.Compiled.i(c), T.Turn.stay(t), T.Turn.split(t)), c, T.Turn.rest(t, rest), cs, goals, step, qs),
        took(x, c, t, cs, goals, step, rest, V.Compiled.i(c)), took(y, d, t2, cs, goals, step, rest, V.Compiled.i(d)), hv(cs, goals, step, rest))
    case Nil{}:
      +o = T.Turn.order(t, c)
      %Equal.sym(T.Order, T.Turn.order(t2, d), o, ho) : Q(u => y => H.Of(~X, ~make, ~edit, ~propose, ~steps, T.Next.ask{c, u, o}, c, held, y), u => y => H.Of(~X, ~make, ~edit, ~propose, ~steps, T.Next.ask{d, u, _}, d, held, y))
      ask(~X, ~make, ~edit, ~propose, ~steps, o, held, c, d, qs, Q, +ps => (%Equal.sym(List<&2, List<&2, Word(8n)>>, Se.Order.ks(o), T.Turn.ks(t), Se.order_ks(t, c)) : U.Near(T.Compiled.give(c, _, ps), T.Compiled.give(d, _, ps)); hg(ps)), k)

# the same turn of both
def goes_same(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +t: V.Turn, +c: V.Compiled, +d: V.Compiled, held: Held(X), -qs: List<&2, S.Question>, -Q: Se.Two(X), +n: U.Near(c, d), k: To(X, c, d, qs, Q)) ->
  Q(u => y => H.Of(~X, ~make, ~edit, ~propose, ~steps, Se.Goes(T.Turn.left(t), t, c, u), c, held, y), u => y => H.Of(~X, ~make, ~edit, ~propose, ~steps, Se.Goes(T.Turn.left(t), t, d, u), d, held, y)):
  goes(~X, ~make, ~edit, ~propose, ~steps, T.Turn.left(t), t, t, c, d, held, qs, Q, +cs => +goals => +step => +rest => U.near_tries(t, c, d, cs, goals, step, rest, n), U.near_order(t, d, c, Equal.sym(V.Compiled, U.bare(c), U.bare(d), n)),
    +ps => U.near_give(c, d, T.Turn.ks(t), ps, n), k)

def near_left(-c: V.Compiled, -e: V.Compiled, -d: V.Compiled, q: {e == c : V.Compiled}, n: U.Near(e, d)) -> U.Near(c, d):
  %q : U.Near(_, d)
  n

# the turn t of c, and of d after f units for it
def goes_later(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +t: V.Turn, +c: V.Compiled, +d: V.Compiled, held: Held(X), +f: U32, -qs: List<&2, S.Question>, -Q: Se.Two(X), +e: {T.Turns.get(T.Compiled.turns(c), T.Turn.ks(t)) == t : V.Turn}, +n: U.Near(H.Later(c, t, f), d), k: To(X, c, d, qs, Q)) ->
  Q(u => y => H.Of(~X, ~make, ~edit, ~propose, ~steps, Se.Goes(T.Turn.left(t), t, c, u), c, held, y), u => y => H.Of(~X, ~make, ~edit, ~propose, ~steps, Se.Goes(T.Turn.left(t), T.Turn.pay(t, f), d, u), d, held, y)):
  +l = H.Later(c, t, f)
  +u = T.Turn.pay(t, f)
  goes(~X, ~make, ~edit, ~propose, ~steps, T.Turn.left(t), t, u, c, d, held, qs, Q,
    +cs => +goals => +step => +rest => near_left(U.Tries(t, c, cs, goals, step, rest), U.Tries(u, l, cs, goals, step, rest), U.Tries(u, d, cs, goals, step, rest), Se.try_paid(c, t, f, cs, goals, step, rest), U.near_tries(u, l, d, cs, goals, step, rest, n)),
    Equal.trans(T.Order, T.Turn.order(u, d), T.Turn.order(u, l), T.Turn.order(t, c), U.near_order(u, d, l, Equal.sym(V.Compiled, U.bare(l), U.bare(d), n)), Se.order_paid(t, c, u, f)),
    +ps => near_left(T.Compiled.give(c, T.Turn.ks(t), ps), T.Compiled.give(l, T.Turn.ks(t), ps), T.Compiled.give(d, T.Turn.ks(t), ps), Se.give_paid(c, t, f, ps, e), U.near_give(l, d, T.Turn.ks(t), ps, n)), k)

# Two runs with the same fuel
# ---------------------------

# what two runs come to
def Fin(-X: Type, -c: V.Compiled, -d: V.Compiled, -R: F.Step<X> -> F.Step<X> -> Type) -> Type:
  @c2: V.Compiled -> @d2: V.Compiled -> @held2: Held(X) -> U.Kin(c, c2) -> U.Kin(d, d2) -> U.Near(c2, d2) -> R(F.Step{c2, held2, 0, False{}}, F.Step{d2, held2, 0, False{}})

# a step went on with less fuel, or it is the last one
type Left<-u: U32, -u2: U32, -more: Bool> is Data:
  Left.goes{em: {U32.is_lt(0, u2) == more : Bool}, le: Is(Nat.is_le(1n+U32.to_nat(u2), U32.to_nat(u)))}
  Left.stops{h: No(more)}

def Goes(-X: Type, -c: V.Compiled, -d: V.Compiled, -u: U32, -R: F.Step<X> -> F.Step<X> -> Type) -> Type:
  @c2: V.Compiled -> @d2: V.Compiled -> @held2: Held(X) -> @u2: U32 -> @more: Bool -> U.Kin(c, c2) -> U.Kin(d, d2) -> U.Near(c2, d2) -> Left<u, u2, more> -> R(F.Step{c2, held2, u2, more}, F.Step{d2, held2, u2, more})

def each_if(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, b: Bool, +need: U32, +t: V.Turn, +c: V.Compiled, +d: V.Compiled, held: Held(X), +u: U32, -R: F.Step<X> -> F.Step<X> -> Type, eb: {U32.is_le(need, u) == b : Bool}, h1: Is(Nat.is_le(1n, U32.to_nat(need))), +n: U.Near(c, d), k: Goes(X, c, d, u, R)) ->
  R(H.Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(b, t, c, need, u), c, held, u), H.Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(b, t, d, need, u), d, held, u)):
  match b:
    case True{}:
      goes_same(~X, ~make, ~edit, ~propose, ~steps, t, c, d, held, Nil{}, A => B => R(A(U32.sub(u, need), u), B(U32.sub(u, need), u)), n, c2 => d2 => held2 => _ => kc => kd => n2 => k(c2, d2, held2, U32.sub(u, need), U32.is_lt(0, U32.sub(u, need)), kc, kd, n2, Left.goes{{==}, H.less(need, u, h1, eb)}))
    case False{}:
      k(T.Compiled.with(c, T.Turn.pay(t, u)), T.Compiled.with(d, T.Turn.pay(t, u)), held, 0, False{}, U.kin_with(c, T.Turn.pay(t, u)), U.kin_with(d, T.Turn.pay(t, u)), U.near_with(c, d, T.Turn.pay(t, u), n), Left.stops{{==}})

def each_at(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m: Maybe<&2, V.Turn>, +making: U32, +c: V.Compiled, +d: V.Compiled, held: Held(X), +asks: Asks(), +u: U32, -R: F.Step<X> -> F.Step<X> -> Type, +n: U.Near(c, d), +e: {T.Turns.pick(asks, T.Compiled.turns(c)) == m : Maybe<&2, V.Turn>}, k: Goes(X, c, d, u, R)) ->
  R(H.Of(~X, ~make, ~edit, ~propose, ~steps, H.Next(~steps, making, c, asks, u), c, held, u), H.Of(~X, ~make, ~edit, ~propose, ~steps, H.Next(~steps, making, d, asks, u), d, held, u)):
  match m:
    case None{}:
      +e2 : {T.Turns.pick(asks, T.Compiled.turns(d)) == None{} : Maybe<&2, V.Turn>} = (%U.near_turns(c, d, n) : {T.Turns.pick(asks, _) == None{} : Maybe<&2, V.Turn>}; e)
      %Equal.sym(T.Next, H.Next(~steps, making, c, asks, u), T.Next.done{}, H.next_none(~steps, making, c, asks, u, e)) : R(H.Of(~X, ~make, ~edit, ~propose, ~steps, _, c, held, u), H.Of(~X, ~make, ~edit, ~propose, ~steps, H.Next(~steps, making, d, asks, u), d, held, u))
      %Equal.sym(T.Next, H.Next(~steps, making, d, asks, u), T.Next.done{}, H.next_none(~steps, making, d, asks, u, e2)) : R(F.Step{c, held, u, False{}}, H.Of(~X, ~make, ~edit, ~propose, ~steps, _, d, held, u))
      k(c, d, held, u, False{}, {==}, {==}, n, Left.stops{{==}})
    case Some{+t}:
      +a = H.Need(~steps, making, t, c)
      +e2 : {T.Turns.pick(asks, T.Compiled.turns(d)) == Some{t} : Maybe<&2, V.Turn>} = (%U.near_turns(c, d, n) : {T.Turns.pick(asks, _) == Some{t} : Maybe<&2, V.Turn>}; e)
      %Equal.sym(T.Next, H.Next(~steps, making, c, asks, u), Se.Act(U32.is_le(a, u), t, c, a, u), H.next_some(~steps, making, c, asks, u, t, e)) : R(H.Of(~X, ~make, ~edit, ~propose, ~steps, _, c, held, u), H.Of(~X, ~make, ~edit, ~propose, ~steps, H.Next(~steps, making, d, asks, u), d, held, u))
      %Equal.sym(T.Next, H.Next(~steps, making, d, asks, u), Se.Act(U32.is_le(H.Need(~steps, making, t, d), u), t, d, H.Need(~steps, making, t, d), u), H.next_some(~steps, making, d, asks, u, t, e2)) : R(H.Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(U32.is_le(a, u), t, c, a, u), c, held, u), H.Of(~X, ~make, ~edit, ~propose, ~steps, _, d, held, u))
      %U.near_need(~steps, making, t, c, d, n) : R(H.Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(U32.is_le(a, u), t, c, a, u), c, held, u), H.Of(~X, ~make, ~edit, ~propose, ~steps, Se.Act(U32.is_le(_, u), t, d, _, u), d, held, u))
      each_if(~X, ~make, ~edit, ~propose, ~steps, U32.is_le(a, u), a, t, c, d, held, u, R, {==}, H.need_one(~steps, making, t, c), n, k)

# R holds of a step of both, when it holds of each one that they can come to
def each(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +c: V.Compiled, +d: V.Compiled, held: Held(X), +asks: Asks(), +u: U32, -R: F.Step<X> -> F.Step<X> -> Type, +n: U.Near(c, d), k: Goes(X, c, d, u, R)) ->
  R(F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, asks, u), F.Step.go(~X, ~make, ~edit, ~propose, ~steps, d, held, asks, u)):
  match held:
    case None{}:
      %U.near_count(c, d, n) : R(H.Of(~X, ~make, ~edit, ~propose, ~steps, H.Next(~steps, F.Compiled.count(c), c, asks, u), c, None{}, u), H.Of(~X, ~make, ~edit, ~propose, ~steps, H.Next(~steps, _, d, asks, u), d, None{}, u))
      each_at(~X, ~make, ~edit, ~propose, ~steps, T.Turns.pick(asks, T.Compiled.turns(c)), F.Compiled.count(c), c, d, None{}, asks, u, R, n, {==}, k)
    case Some{h}:
      each_at(~X, ~make, ~edit, ~propose, ~steps, T.Turns.pick(asks, T.Compiled.turns(c)), 0, c, d, Some{h}, asks, u, R, n, {==}, k)

def both_stop(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m1: Nat, m2: Nat, -b: Bool, -qs: List<&2, S.Question>, -asks: Asks(), -n: Nat, c: V.Compiled, d: V.Compiled, held: Held(X), -u: U32, +h: No(b), -R: F.Step<X> -> F.Step<X> -> Type, kc: U.Near(c, d), fin: Fin(X, c, d, R)) ->
  R(H.strip(X, H.Go(~X, ~make, ~edit, ~propose, ~steps, m1, qs, asks, n, F.Step{c, held, u, b})), H.strip(X, H.Go(~X, ~make, ~edit, ~propose, ~steps, m2, qs, asks, n, F.Step{d, held, u, b}))):
  %Equal.sym(Bool, b, False{}, h) : R(H.strip(X, H.Go(~X, ~make, ~edit, ~propose, ~steps, m1, qs, asks, n, F.Step{c, held, u, _})), H.strip(X, H.Go(~X, ~make, ~edit, ~propose, ~steps, m2, qs, asks, n, F.Step{d, held, u, _})))
  %Equal.sym(F.Step<X>, H.Go(~X, ~make, ~edit, ~propose, ~steps, m1, qs, asks, n, F.Step{c, held, u, False{}}), F.Step{c, held, u, False{}}, H.go_stop(~X, ~make, ~edit, ~propose, ~steps, m1, qs, asks, n, c, held, u)) : R(H.strip(X, _), H.strip(X, H.Go(~X, ~make, ~edit, ~propose, ~steps, m2, qs, asks, n, F.Step{d, held, u, False{}})))
  %Equal.sym(F.Step<X>, H.Go(~X, ~make, ~edit, ~propose, ~steps, m2, qs, asks, n, F.Step{d, held, u, False{}}), F.Step{d, held, u, False{}}, H.go_stop(~X, ~make, ~edit, ~propose, ~steps, m2, qs, asks, n, d, held, u)) : R(F.Step{c, held, 0, False{}}, H.strip(X, _))
  fin(c, d, held, {==}, {==}, kc)

def fin_then(-X: Type, -c: V.Compiled, -d: V.Compiled, -c2: V.Compiled, -d2: V.Compiled, -R: F.Step<X> -> F.Step<X> -> Type, kc: U.Kin(c, c2), kd: U.Kin(d, d2), fin: Fin(X, c, d, R)) -> Fin(X, c2, d2, R):
  c3 => d3 => held3 => kc3 => kd3 => n3 => fin(c3, d3, held3, U.kin_then(c, c2, c3, kc, kc3), U.kin_then(d, d2, d3, kd, kd3), n3)

# there are steps for all the fuel, or the last step is done
type Room<-u: U32, -more: Bool, -m1: Nat, -m2: Nat> is Data:
  Room.goes{em: {U32.is_lt(0, u) == more : Bool}, h1: Is(Nat.is_le(U32.to_nat(u), m1)), h2: Is(Nat.is_le(U32.to_nat(u), m2))}
  Room.stops{h: No(more)}

def left_room(+u: U32, +u2: U32, -more: Bool, +m1: Nat, +m2: Nat, l: Left<u, u2, more>, h1: Is(Nat.is_le(U32.to_nat(u), 1n+m1)), h2: Is(Nat.is_le(U32.to_nat(u), 1n+m2))) -> Room<u2, more, m1, m2>:
  match l:
    case Left.goes{em, +le}:
      Room.goes{em, K.le.trans(1n+U32.to_nat(u2), U32.to_nat(u), 1n+m1, le, h1), K.le.trans(1n+U32.to_nat(u2), U32.to_nat(u), 1n+m2, le, h2)}
    case Left.stops{h}:
      Room.stops{h}

def now_near(b: Bool, -asks: Asks(), +c: V.Compiled, +d: V.Compiled, +qs: List<&2, S.Question>, n: U.Near(c, d)) -> {F.Asks.now(b, asks, c, qs) == F.Asks.now(b, asks, d, qs) : Asks()}:
  match b:
    case True{}:
      {==}
    case False{}:
      U.near_asks(c, d, qs, n)

# the steps of c and of d come to the same, with any number of steps that the fuel can pay
def near_run(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, m1: Nat, m2: Nat, more: Bool, +qs: List<&2, S.Question>, +asks: Asks(), +n: Nat, +c: V.Compiled, +d: V.Compiled, held: Held(X), +u: U32, -R: F.Step<X> -> F.Step<X> -> Type, room: Room<u, more, m1, m2>, +nr: U.Near(c, d), fin: Fin(X, c, d, R)) ->
  R(H.strip(X, H.Go(~X, ~make, ~edit, ~propose, ~steps, m1, qs, asks, n, F.Step{c, held, u, more})), H.strip(X, H.Go(~X, ~make, ~edit, ~propose, ~steps, m2, qs, asks, n, F.Step{d, held, u, more}))):
  match m1 m2 more room:
    case +m1 +m2 more Room.stops{h}:
      both_stop(~X, ~make, ~edit, ~propose, ~steps, m1, m2, more, qs, asks, n, c, d, held, u, h, R, nr, fin)
    case 0n +m2 more Room.goes{+em, +h1, +h2}:
      both_stop(~X, ~make, ~edit, ~propose, ~steps, 0n, m2, more, qs, asks, n, c, d, held, u, (%em : No(_); H.no_fuel(u, h1)), R, nr, fin)
    case 1n++m1 0n more Room.goes{+em, +h1, +h2}:
      both_stop(~X, ~make, ~edit, ~propose, ~steps, 1n+m1, 0n, more, qs, asks, n, c, d, held, u, (%em : No(_); H.no_fuel(u, h2)), R, nr, fin)
    case 1n++m1 1n++m2 False{} Room.goes{+em, +h1, +h2}:
      both_stop(~X, ~make, ~edit, ~propose, ~steps, 1n+m1, 1n+m2, False{}, qs, asks, n, c, d, held, u, {==}, R, nr, fin)
    case 1n++m1 1n++m2 True{} Room.goes{+em, +h1, +h2}:
      +now = F.Compiled.found(c)
      +asks2 = F.Asks.now(Nat.is_eq(n, now), asks, c, qs)
      %U.near_found(c, d, nr) :
        R(H.strip(X, H.Go(~X, ~make, ~edit, ~propose, ~steps, m1, qs, asks2, now, F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, asks2, u))), H.strip(X, H.Go(~X, ~make, ~edit, ~propose, ~steps, m2, qs, F.Asks.now(Nat.is_eq(n, _), asks, d, qs), _, F.Step.go(~X, ~make, ~edit, ~propose, ~steps, d, held, F.Asks.now(Nat.is_eq(n, _), asks, d, qs), u))))
      %now_near(Nat.is_eq(n, now), asks, c, d, qs, nr) :
        R(H.strip(X, H.Go(~X, ~make, ~edit, ~propose, ~steps, m1, qs, asks2, now, F.Step.go(~X, ~make, ~edit, ~propose, ~steps, c, held, asks2, u))), H.strip(X, H.Go(~X, ~make, ~edit, ~propose, ~steps, m2, qs, _, now, F.Step.go(~X, ~make, ~edit, ~propose, ~steps, d, held, _, u))))
      each(~X, ~make, ~edit, ~propose, ~steps, c, d, held, asks2, u, x => y => R(H.strip(X, H.Go(~X, ~make, ~edit, ~propose, ~steps, m1, qs, asks2, now, x)), H.strip(X, H.Go(~X, ~make, ~edit, ~propose, ~steps, m2, qs, asks2, now, y))), nr,
        +c2 => +d2 => held2 => +u2 => more2 => kc => kd => +n2 => l => near_run(~X, ~make, ~edit, ~propose, ~steps, m1, m2, more2, qs, asks2, now, c2, d2, held2, u2, R, left_room(u, u2, more2, m1, m2, l, h1, h2), n2, fin_then(X, c, d, c2, d2, R, kc, kd, fin)))
