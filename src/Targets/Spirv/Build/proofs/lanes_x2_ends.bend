# X2: how a run ends
# ==================
#
# The outcomes of the host at the end of a turn are those of Flow: R.Good of lanes_four.bend, from the turn at hand (F.At of turns_flow.bend) and what the host got so far, the last one first.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../shared/outcome.bend as Oc
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Link/spec.bend as Ls
import ../../spec.bend as Sp
import ./lanes_state.bend as S
import ./lanes_four.bend as R
import ./lanes_x2.bend as X

# The requests
# ------------

def go.app(xs: X.Bs(), +ys: X.Bs(), +zs: X.Bs()) -> {List.reverse.go(&2, T.Bytes(), xs, F.app(ys, zs)) == F.app(List.reverse.go(&2, T.Bytes(), xs, ys), zs) : X.Bs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      go.app(rest, Con{x, ys}, zs)

# the last request comes first in qs, and last in what the host says
def rev.con(+a: T.Bytes(), +qs: X.Bs(), +asked: X.Bs(), +e: {List.reverse(&2, T.Bytes(), qs) == asked : X.Bs()}) -> {List.reverse(&2, T.Bytes(), Con{a, qs}) == F.app(asked, [a]) : X.Bs()}:
  %e : {List.reverse(&2, T.Bytes(), Con{a, qs}) == F.app(_, [a]) : X.Bs()}
  go.app(qs, Nil{}, [a])

# The ends
# --------

def good.of(r: R.Run, +o: Oc.Outcome, +m: Nat, +bs: S.Blocks(), +y: Nt.End, +eb: {Fs.Prog.blocks(X.Run.q(r)) == bs : S.Blocks()}, +e: {Fs.Flow.run.of(m, bs, X.Run.i(r), X.Run.rs(r)) == y : Nt.End}, +ov: {R.End.is_over(y) == True{} : Bool}, +eo: {Ls.End.outcome(y) == o : Oc.Outcome}) -> R.Good(r, o):
  match r:
    case R.Run{+q, +i, +rs, +free}:
      Inl{Tuple{m, Tuple{y, Tuple{(%Equal.sym(S.Blocks(), Fs.Prog.blocks(q), bs, eb) : {Fs.Flow.run.of(m, _, i, rs) == y : Nt.End}; e), Tuple{ov, eo}}}}}

def limits.of(r: R.Run, +o: Oc.Outcome, +f: {X.Run.free(r) == False{} : Bool}, +l: {Sp.Outcome.is_limit(o) == True{} : Bool}) -> R.Good(r, o):
  match r:
    case R.Run{+q, +i, +rs, +free}:
      Inr{Tuple{f, l}}

def pre.none(asked: X.Bs()) -> {F.Pre(asked, Nt.End.none{}) == Nt.End.none{} : Nt.End}:
  match asked:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.cong(Nt.End, Nt.End, x => Nt.End.after(a, x), F.Pre(rest, Nt.End.none{}), Nt.End.none{}, pre.none(rest))

def turns.none(us: X.Bs(), +n: Nat, +bs: S.Blocks()) -> {Fs.Flow.turns(us, Fs.Turn.none{}, n, bs) == Nt.End.none{} : Nt.End}:
  match us:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def halt(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +qs: X.Bs(), +out: T.Bytes(), +fine: X.Fixed.fine(z), +h: X.Ended(z, t, n, us, asked, k, j, Fs.Turn.halt{out}), +eq: X.Said.qs(asked, qs)) -> R.Good(X.Fixed.run(z), Oc.Outcome.halt{List.reverse(&2, T.Bytes(), qs), out}):
  match fine h:
    case Tuple{Tuple{+eb, _}, _} Tuple{+at, Tuple{+m, +e}}:
      good.of(X.Fixed.run(z), Oc.Outcome.halt{List.reverse(&2, T.Bytes(), qs), out}, Nat.add(n, m), X.Fixed.blocks(z), Nt.End.halt{asked, out}, eb,
        F.halts(t, n, m, X.Fixed.blocks(z), X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), us, asked, k, j, out, at, e), {==}, (%eq : {Oc.Outcome.halt{_, out} == Oc.Outcome.halt{List.reverse(&2, T.Bytes(), qs), out} : Oc.Outcome}; {==}))

def none(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +fine: X.Fixed.fine(z), +h: X.Ended(z, t, n, us, asked, k, j, Fs.Turn.none{})) -> R.Good(X.Fixed.run(z), Oc.Outcome.no_result{}):
  match fine h:
    case Tuple{Tuple{+eb, _}, _} Tuple{+at, Tuple{+m, +e}}:
      +bs = {X.Fixed.blocks(z) : S.Blocks()}
      +n2 = {Nat.add(n, m) : Nat}
      good.of(X.Fixed.run(z), Oc.Outcome.no_result{}, n2, bs, Nt.End.none{}, eb,
        Equal.trans(Nt.End, Fs.Flow.run.of(n2, bs, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))), F.Pre(asked, Fs.Flow.turns(us, Fs.Turn.none{}, n2, bs)), Nt.End.none{}, F.ends(t, n, m, bs, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), us, asked, k, j, Fs.Turn.none{}, {==}, at, e),
          (%Equal.sym(Nt.End, Fs.Flow.turns(us, Fs.Turn.none{}, n2, bs), Nt.End.none{}, turns.none(us, n2, bs)) : {F.Pre(asked, _) == Nt.End.none{} : Nt.End}; pre.none(asked))), {==}, {==})

# the turn asks for a, and no response is left. ps: the requests before
def yield(+z: X.Fixed, +t: Nat, +n: Nat, +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +ps: X.Bs(), +a: T.Bytes(), +f: Fl.Val, +fine: X.Fixed.fine(z), +h: X.Ended(z, t, n, Nil{}, asked, k, j, Fs.Turn.ask{a, f}), +eq: X.Said.qs(asked, ps)) -> R.Good(X.Fixed.run(z), Oc.Outcome.yield{List.reverse(&2, T.Bytes(), Con{a, ps})}):
  match fine h:
    case Tuple{Tuple{+eb, _}, _} Tuple{+at, Tuple{+m, +e}}:
      +bs = {X.Fixed.blocks(z) : S.Blocks()}
      +n2 = {Nat.add(n, m) : Nat}
      good.of(X.Fixed.run(z), Oc.Outcome.yield{List.reverse(&2, T.Bytes(), Con{a, ps})}, n2, bs, Nt.End.yield{F.app(asked, [a])}, eb,
        Equal.trans(Nt.End, Fs.Flow.run.of(n2, bs, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))), F.Pre(asked, Nt.End.yield{[a]}), Nt.End.yield{F.app(asked, [a])},
          F.ends(t, n, m, bs, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), Nil{}, asked, k, j, Fs.Turn.ask{a, f}, {==}, at, e), F.pre.yield(asked, a)), {==},
        Equal.cong(X.Bs(), Oc.Outcome, x => Oc.Outcome.yield{x}, F.app(asked, [a]), List.reverse(&2, T.Bytes(), Con{a, ps}), Equal.sym(X.Bs(), List.reverse(&2, T.Bytes(), Con{a, ps}), F.app(asked, [a]), rev.con(a, ps, asked, eq))))

# LAW: the run ends for want of memory
def memory(+z: X.Fixed, +f: {X.Run.free(X.Fixed.run(z)) == False{} : Bool}) -> R.Good(X.Fixed.run(z), Oc.Outcome.out_of_memory{}):
  limits.of(X.Fixed.run(z), Oc.Outcome.out_of_memory{}, f, {==})
