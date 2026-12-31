import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_left_which.bend as Lh

# A lane that said that it leaves has no open offers
# ==================================================
#
# In the state after some lanes, a lane with the link 17 = 4 runs no task: so the tasks give it no offer that it could show (S.Tasks.offers of ./lanes_state.bend).

def goes(+i: Maybe<&2, N.Far>, +m: Nat, own: Maybe<&2, S.Own>, p: S.Point, +es: List<&2, S.Entry>, +g: N.Prog, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +sa: Lh.Says(bs, N.Prog.two(g), m), a: N.Task.goes.far(i, g, e, said, cs, bs, S.Task{own, S.Hand.runs{m}, p, es})) -> Empty:
  match own p a:
    case None{} S.Point.call{_} Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{Tuple{+d, _}, _}}}}}:
      Lh.never(Empty, bs, N.Prog.two(g), m, v, 0, sm, vw, d, {==}, sa)
    case Some{_} S.Point.call{_} Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{Tuple{+d, _}, _}}}}}:
      Lh.never(Empty, bs, N.Prog.two(g), m, v, 1, sm, vw, d, {==}, sa)
    case None{} S.Point.waits{_, _, _, _} a:
      a
    case Some{_} S.Point.waits{_, _, _, _} a:
      a

def lent(m: Nat, +g: N.Prog, +b: U32, +e: U32, +cs: S.Cells, +bs: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +sa: Lh.Says(bs, N.Prog.two(g), m), a: N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), b, e, m, cs, bs)) -> Empty:
  match m a:
    case 0n Tuple{Tuple{+v, Tuple{+vw, Tuple{+d, _}}}, _}:
      Lh.never(Empty, bs, N.Prog.two(g), 0n, v, 0, sm, vw, d, {==}, sa)
    case 1n+(+k) Tuple{Tuple{+v, Tuple{+vw, Tuple{+d, _}}}, _}:
      Lh.never(Empty, bs, N.Prog.two(g), 1n+k, v, 0, sm, vw, d, {==}, sa)

def due(+m: Nat, own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +n: Nat, +cs: S.Cells, +bs: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +sa: Lh.Says(bs, N.Prog.two(g), m), a: N.Task.due(N.Turn{g, q, s, r, e, w}, n, cs, bs, S.Task{own, S.Hand.runs{m}, p, es})) -> Empty:
  match own a:
    case None{} a:
      a
    case Some{S.Own{_, _, _}} Tuple{Tuple{_, +a}, _}:
      lent(m, g, N.Other(r), e, cs, bs, sm, sa, a)

def parks(own: Maybe<&2, S.Own>, +m: Nat, +p: S.Point, +es: List<&2, S.Entry>, +g: N.Prog, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, a: N.Task.parks(g, said, cs, bs, S.Task{own, S.Hand.runs{m}, p, es})) -> Empty:
  match own a:
    case None{} a:
      a
    case Some{_} a:
      a

# no task that it runs
def runs(+i: Maybe<&2, N.Far>, +m: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +n: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +sa: Lh.Says(bs, N.Prog.two(g), m), a: N.Task.now.far(i, N.Turn{g, q, s, r, e, w}, n, said, cs, bs, S.Task{own, S.Hand.runs{m}, p, es})) -> Empty:
  match a:
    case Inl{+a}:
      goes(i, m, own, p, es, g, e, said, cs, bs, sm, sa, a)
    case Inr{Inl{+a}}:
      due(m, own, p, es, g, q, s, r, e, w, n, cs, bs, sm, sa, a)
    case Inr{Inr{Inl{+a}}}:
      a
    case Inr{Inr{Inr{Inl{+a}}}}:
      a
    case Inr{Inr{Inr{Inr{Inl{Tuple{+a, _}}}}}}:
      a
    case Inr{Inr{Inr{Inr{Inr{+a}}}}}:
      parks(own, m, p, es, g, said, cs, bs, a)

# One task
# --------

def pick(+i: Maybe<&2, N.Far>, z: Bool, +m: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +n: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +sa: Lh.Says(bs, N.Prog.two(g), l), +ez: {Nat.is_eq(m, l) == z : Bool}, a: N.Task.now.far(i, N.Turn{g, q, s, r, e, w}, n, said, cs, bs, S.Task{own, S.Hand.runs{m}, p, es})) -> {Bool.pick(List<&2, Nat>, z, S.Entries.open(es), Nil{}) == Nil{} : List<&2, Nat>}:
  match z:
    case True{}:
      Empty.absurd({S.Entries.open(es) == Nil{} : List<&2, Nat>}, runs(i, m, own, p, es, g, q, s, r, e, w, n, said, cs, bs, sm, (%Equal.sym(Nat, m, l, K.eq.nat(m, l, ez)) : Lh.Says(bs, N.Prog.two(g), _); sa), a))
    case False{}:
      {==}

def task(+i: Maybe<&2, N.Far>, u: S.Task, +l: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +n: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +sa: Lh.Says(bs, N.Prog.two(g), l), a: N.Task.now.far(i, N.Turn{g, q, s, r, e, w}, n, said, cs, bs, u)) -> {S.Task.offers(u, l) == Nil{} : List<&2, Nat>}:
  match u a:
    case S.Task{+own, S.Hand.runs{+m}, +p, +es} a:
      pick(i, Nat.is_eq(m, l), m, l, own, p, es, g, q, s, r, e, w, n, said, cs, bs, sm, sa, {==}, a)
    case S.Task{_, S.Hand.leaves{_}, _, _} _:
      {==}
    case S.Task{_, S.Hand.parks{}, _, _} _:
      {==}
    case S.Task{_, S.Hand.left{}, _, _} _:
      {==}

# LEMMA. After n lanes
def none(+i: Maybe<&2, N.Far>, ts: List<&2, S.Task>, +l: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +n: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +sa: Lh.Says(bs, N.Prog.two(g), l), a: N.Tasks.now.far(i, ts, N.Turn{g, q, s, r, e, w}, n, said, cs, bs)) -> {S.Tasks.offers(ts, l) == Nil{} : List<&2, Nat>}:
  match ts a:
    case Nil{} _:
      {==}
    case Con{+u, +rest} Tuple{b, +more}:
      %Equal.sym(List<&2, Nat>, S.Task.offers(u, l), Nil{}, task(i, u, l, g, q, s, r, e, w, n, said, cs, bs, sm, sa, b)) : {List.append(&2, Nat, _, S.Tasks.offers(rest, l)) == Nil{} : List<&2, Nat>}
      none(i, rest, l, g, q, s, r, e, w, n, said, cs, bs, sm, sa, more)

# LEMMA. The first task is of the first lane, so it is enough to know the state of the others
def rest(ts: List<&2, S.Task>, +k: Nat, h: S.Tasks.lead(ts), +no: {S.Tasks.offers(S.Tasks.rest(ts), 1n+k) == Nil{} : List<&2, Nat>}) -> {S.Tasks.offers(ts, 1n+k) == Nil{} : List<&2, Nat>}:
  match ts h:
    case Con{S.Task{None{}, S.Hand.runs{+m}, _, +es}, +more} +h:
      %Equal.sym(Nat, m, 0n, h) : {List.append(&2, Nat, Bool.pick(List<&2, Nat>, Nat.is_eq(_, 1n+k), S.Entries.open(es), Nil{}), S.Tasks.offers(more, 1n+k)) == Nil{} : List<&2, Nat>}
      no
    case Con{S.Task{None{}, S.Hand.parks{}, _, _}, _} _:
      no
    case Nil{} h:
      Empty.absurd({S.Tasks.offers(Nil{}, 1n+k) == Nil{} : List<&2, Nat>}, h)
    case Con{S.Task{None{}, S.Hand.leaves{_}, _, _}, +more} h:
      no
    case Con{S.Task{None{}, S.Hand.left{}, _, _}, +more} h:
      no
    case Con{S.Task{Some{+o}, +j, +p, +es}, +more} h:
      Empty.absurd({S.Tasks.offers(Con{S.Task{Some{o}, j, p, es}, more}, 1n+k) == Nil{} : List<&2, Nat>}, h)
