# The first lane away takes an offer only when its task is one that it is about to begin
# ======================================================================================
#
# The deal of the dispatch (Taker.now of ./lanes_now.bend) says of each lane that it is not free, that there are no offers for it, or that it has a task that is due. A lane with a due task says 0 in the link 17. So a lane without a task, and one at work or about to leave, takes nothing.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/takes_text.bend as X
import ./lanes_away_words.bend as Aw
import ./lanes_left_which.bend as Lh
import ./lanes_now.bend as N
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def Ts() -> Data:
  List<&2, S.Task>

def None(+ts: Ts()) -> Data:
  {S.Nats.has(S.Tasks.lanes(ts), 0n) == False{} : Bool}

# the link 17 says that it has work
def Has(+two: Nat, +us: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Link.is(us, two, 17, x), {U32.is_eq(x, 0) == False{} : Bool}))

def or.r(a: Bool, +b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.l(+a: Bool, +b: Bool, +h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {Bool.or(_, b) == True{} : Bool}
  {==}

def own(+x: S.Task, +h: {S.Tasks.lanes([x]) == [0n] : List<&2, Nat>}) -> {S.Nats.has(S.Tasks.lanes([x]), 0n) == True{} : Bool}:
  %Equal.sym(List<&2, Nat>, S.Tasks.lanes([x]), [0n], h) : {S.Nats.has(_, 0n) == True{} : Bool}
  {==}

def has(ts: Ts(), +u: S.Task, +h: {S.Tasks.lanes([u]) == [0n] : List<&2, Nat>}, i: N.Task.in(ts, u)) -> {S.Nats.has(S.Tasks.lanes(ts), 0n) == True{} : Bool}:
  match ts i:
    case Nil{} i:
      Empty.absurd({S.Nats.has(S.Tasks.lanes(Nil{}), 0n) == True{} : Bool}, i)
    case Con{+x, +rest} Inl{+e}:
      %Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(Con{x, rest}), 0n), Bool.or(S.Nats.has(S.Tasks.lanes([x]), 0n), S.Nats.has(S.Tasks.lanes(rest), 0n)), Lh.one(x, rest, 0n)) : {_ == True{} : Bool}
      or.l(S.Nats.has(S.Tasks.lanes([x]), 0n), S.Nats.has(S.Tasks.lanes(rest), 0n), own(x, (%Equal.sym(S.Task, x, u, e) : {S.Tasks.lanes([_]) == [0n] : List<&2, Nat>}; h)))
    case Con{+x, +rest} Inr{j}:
      %Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(Con{x, rest}), 0n), Bool.or(S.Nats.has(S.Tasks.lanes([x]), 0n), S.Nats.has(S.Tasks.lanes(rest), 0n)), Lh.one(x, rest, 0n)) : {_ == True{} : Bool}
      or.r(S.Nats.has(S.Tasks.lanes([x]), 0n), S.Nats.has(S.Tasks.lanes(rest), 0n), has(rest, u, h, j))

# a lane with a due task says 0
def zero(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +cs: S.Cells, +us: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), u: S.Task, +h: {S.Tasks.lanes([u]) == [0n] : List<&2, Nat>}, d: N.Task.due(N.Turn{g, q, s, r, e, w}, 0n, cs, us, u)) -> S.Link.is(us, N.Prog.two(g), 17, 0):
  match u h d:
    case S.Task{Some{S.Own{+id, +f, +fs}}, S.Hand.runs{0n}, +p, +es} _ Tuple{Tuple{_, Tuple{Tuple{+v, Tuple{+vw, Tuple{+l, _}}}, _}}, _}:
      Aw.seen(N.Prog.two(g), us, v, 17n, 17, 0, sm, vw, {==}, l)
    case S.Task{Some{S.Own{+id, +f, +fs}}, S.Hand.runs{1n+(+m)}, +p, +es} +h _:
      K.ff(S.Link.is(us, N.Prog.two(g), 17, 0), own(S.Task{Some{S.Own{id, f, fs}}, S.Hand.runs{1n+m}, p, es}, h))
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.parks{}, _, _} _ d:
      Empty.absurd(S.Link.is(us, N.Prog.two(g), 17, 0), d)
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.leaves{_}, _, _} _ d:
      Empty.absurd(S.Link.is(us, N.Prog.two(g), 17, 0), d)
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.left{}, _, _} _ d:
      Empty.absurd(S.Link.is(us, N.Prog.two(g), 17, 0), d)
    case S.Task{None{}, _, _, _} _ d:
      Empty.absurd(S.Link.is(us, N.Prog.two(g), 17, 0), d)

def clash(+two: Nat, +us: Mm.Buffers, +z: S.Link.is(us, two, 17, 0), h: Has(two, us)) -> Empty:
  match h:
    case (+x, (+l, +n)):
      K.ff(Empty, Equal.trans(Bool, False{}, U32.is_eq(x, 0), True{}, Equal.sym(Bool, U32.is_eq(x, 0), False{}, n), (%K.some.inj(U32, 0, x, Equal.trans(Maybe<&2, U32>, Some{0}, S.Link(us, two, 17), Some{x}, Equal.sym(Maybe<&2, U32>, S.Link(us, two, 17), Some{0}, z), l)) : {U32.is_eq(_, 0) == True{} : Bool}; {==})))

# not taken
# ---------

def lt.no(m: Nat, h: Gc.Le(m, 0n)) -> {Nat.is_lt(0n, m) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+(+k):
      K.ff({Nat.is_lt(0n, 1n+k) == False{} : Bool}, h)

def NoGoes(+xs: Xs(), +p: U32) -> Data:
  {X.Goes(xs, 0n, p) == False{} : Bool}

def not.free(+xs: Xs(), +p: U32, +h: {As.Free(Gr.Nth(0n, xs)) == False{} : Bool}) -> NoGoes(xs, p):
  %Equal.sym(Bool, As.Free(Gr.Nth(0n, xs)), False{}, h) : {U32.is_ne(U32.or(Gr.U(0n), p), 0) && (_ && Nat.is_lt(As.Frees(As.First(0n, xs)), As.Opens(xs))) == False{} : Bool}
  K.and.f(U32.is_ne(U32.or(Gr.U(0n), p), 0))

def not.open(+xs: Xs(), +p: U32, +h: Gc.Le(As.Opens(xs), 0n)) -> NoGoes(xs, p):
  %Equal.sym(Bool, Nat.is_lt(0n, As.Opens(xs)), False{}, lt.no(As.Opens(xs), h)) : {U32.is_ne(U32.or(Gr.U(0n), p), 0) && (As.Free(Gr.Nth(0n, xs)) && _) == False{} : Bool}
  %Equal.sym(Bool, As.Free(Gr.Nth(0n, xs)) && False{}, False{}, K.and.f(As.Free(Gr.Nth(0n, xs)))) : {U32.is_ne(U32.or(Gr.U(0n), p), 0) && _ == False{} : Bool}
  K.and.f(U32.is_ne(U32.or(Gr.U(0n), p), 0))

# LEMMA
def not(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +cs: S.Cells, +us: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +ts: Ts(), +xs: Xs(), +p: U32, k: Gc.Alt(None(ts), Has(N.Prog.two(g), us)), d: N.Taker.now(N.Turn{g, q, s, r, e, w}, 0n, cs, us, xs, ts, 0n)) -> NoGoes(xs, p):
  match k d:
    case _ Inl{h}:
      not.free(xs, p, h)
    case _ Inr{Inl{h}}:
      not.open(xs, p, h)
    case Inl{n} Inr{Inr{Tuple{+u, Tuple{+i, Tuple{+l, +du}}}}}:
      K.ff(NoGoes(xs, p), Equal.trans(Bool, False{}, S.Nats.has(S.Tasks.lanes(ts), 0n), True{}, Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(ts), 0n), False{}, n), has(ts, u, l, i)))
    case Inr{n} Inr{Inr{Tuple{+u, Tuple{+i, Tuple{+l, +du}}}}}:
      Empty.absurd(NoGoes(xs, p), clash(N.Prog.two(g), us, zero(g, q, s, r, e, w, cs, us, sm, u, l, du), n))
