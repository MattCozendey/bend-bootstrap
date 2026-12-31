import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_reads.bend as Lr
import ./lanes_takes_on.bend as Tk

# Which task a lane has whose link 17 is 4
# ========================================
#
# The lane 1 + k knows the epoch, and its link 17 is 4: it said that it leaves. In the state (N.Tasks.now and N.Lanes.now of ./lanes_now.bend) it has a task that it is about to leave, or its offer was given up (N.Lane.gone).

def Tasks() -> Data:
  List<&2, S.Task>

def Nats() -> Data:
  List<&2, Nat>

# One word of the slice
# ---------------------

def Has17(+two: Nat) -> Data:
  {Ar.Has(D.Areas(Ln.Halves(two)), 1n, 17) == True{} : Bool}

def Addr17(+two: Nat, +l: Nat) -> U32:
  Ar.Addr(D.Areas(Ln.Halves(two)), Ln.Start(l, two), 1n, 17)

# two views of one slice agree
def agree(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +x: U32, +y: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +uw: S.View.of(bs, l, two, u), +h: S.Link.is(v, two, 17, x), +g: S.Link.is(u, two, 17, y)) -> {x == y : U32}:
  +a = Addr17(two, l)
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, Me.Read(bs, 0, a), Some{y}, Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, a), Some{x}, K.p2.fst({Me.Read(bs, 0, a) == Some{x} : Maybe<&2, U32>}, Has17(two), Tk.at(bs, two, l, v, 17n, 17, x, sm, vw, {==}, h, {==}))),
    K.p2.fst({Me.Read(bs, 0, a) == Some{y} : Maybe<&2, U32>}, Has17(two), Tk.at(bs, two, l, u, 17n, 17, y, sm, uw, {==}, g, {==}))))

# it says 4
def Says(+bs: Mm.Buffers, +two: Nat, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, two, v), S.Link.is(v, two, 17, 4)))

def never(-A: Type, +bs: Mm.Buffers, +two: Nat, +l: Nat, +u: Mm.Buffers, +y: U32, +sm: Sw.Small(two), +uw: S.View.of(bs, l, two, u), +g: S.Link.is(u, two, 17, y), +ne: {U32.is_eq(4, y) == False{} : Bool}, h: Says(bs, two, l)) -> A:
  match h:
    case Tuple{+v, Tuple{+vw, +a}}:
      K.ft(A, (%ne : {True{} == _ : Bool}; %agree(bs, two, l, v, u, 4, y, sm, vw, uw, a, g) : {True{} == U32.is_eq(4, _) : Bool}; {==}))

# The tasks
# ---------

# z: the task. The lane is about to leave it. b: the bank that says so
def Leaving(+z: S.Task, +g: N.Prog, +e: U32, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat) -> Data:
  Hp.Ex(Bool, b => Hp.Ex(Maybe<&2, S.Own>, own => Hp.Ex(Nat, id => Hp.Ex(S.Offer, o => Hp.Ex(Nc.Beside, q => Hp.Ex(S.Frames(), fs => Hp.Ex(List<&2, S.Entry>, es =>
    Gc.And({z == S.Task{own, S.Hand.leaves{l}, S.Point.waits{id, o, q, fs}, es} : S.Task}, N.Task.leaves(g, Me.Bit(b), e, said, cs, bs, S.Task{own, S.Hand.leaves{l}, S.Point.waits{id, o, q, fs}, es})))))))))

def own.lane(+l: Nat, +m: Nat, h: {S.Nats.has([m], l) == True{} : Bool}) -> {l == m : Nat}:
  K.eq.nat(l, m, (%K.or.f(Nat.is_eq(l, m)) : {_ == True{} : Bool}; h))

def goes(+i: Maybe<&2, N.Far>, +z: S.Task, +g: N.Prog, +r: U32, +e: U32, +w: Nat, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +sm: Sw.Small(N.Prog.two(g)), +sa: Says(bs, N.Prog.two(g), l), u: S.Task, h: {S.Nats.has(S.Tasks.lanes([u]), l) == True{} : Bool}, a: N.Task.goes.far(i, g, e, said, cs, bs, u)) -> Leaving(z, g, e, said, cs, bs, l):
  match u h a:
    case S.Task{None{}, S.Hand.runs{+m}, S.Point.call{_}, _} +h Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{Tuple{+d, _}, _}}}}}:
      never(Leaving(z, g, e, said, cs, bs, l), bs, N.Prog.two(g), l, v, 0, sm, (%Equal.sym(Nat, l, m, own.lane(l, m, h)) : S.View.of(bs, _, N.Prog.two(g), v); vw), d, {==}, sa)
    case S.Task{Some{_}, S.Hand.runs{+m}, S.Point.call{_}, _} +h Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{Tuple{+d, _}, _}}}}}:
      never(Leaving(z, g, e, said, cs, bs, l), bs, N.Prog.two(g), l, v, 1, sm, (%Equal.sym(Nat, l, m, own.lane(l, m, h)) : S.View.of(bs, _, N.Prog.two(g), v); vw), d, {==}, sa)
    case S.Task{_, S.Hand.runs{_}, S.Point.waits{_, _, _, _}, _} _ a:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)
    case S.Task{_, S.Hand.parks{}, _, _} _ a:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)
    case S.Task{_, S.Hand.leaves{_}, _, _} _ a:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)
    case S.Task{_, S.Hand.left{}, _, _} _ a:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)

def due(+z: S.Task, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +n: Nat, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +sm: Sw.Small(N.Prog.two(g)), +sa: Says(bs, N.Prog.two(g), l), u: S.Task, h: {S.Nats.has(S.Tasks.lanes([u]), l) == True{} : Bool}, a: N.Task.due(N.Turn{g, q, s, r, e, w}, n, cs, bs, u)) -> Leaving(z, g, e, said, cs, bs, l):
  match u h a:
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.runs{0n}, _, _} +h Tuple{Tuple{_, Tuple{Tuple{+v, Tuple{+vw, Tuple{+d, _}}}, _}}, _}:
      never(Leaving(z, g, e, said, cs, bs, l), bs, N.Prog.two(g), l, v, 0, sm, (%Equal.sym(Nat, l, 0n, own.lane(l, 0n, h)) : S.View.of(bs, _, N.Prog.two(g), v); vw), d, {==}, sa)
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.runs{1n+(+m)}, _, _} +h Tuple{Tuple{_, Tuple{Tuple{+v, Tuple{+vw, Tuple{+d, _}}}, _}}, _}:
      never(Leaving(z, g, e, said, cs, bs, l), bs, N.Prog.two(g), l, v, 0, sm, (%Equal.sym(Nat, l, 1n+m, own.lane(l, 1n+m, h)) : S.View.of(bs, _, N.Prog.two(g), v); vw), d, {==}, sa)
    case S.Task{None{}, _, _, _} _ a:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.parks{}, _, _} _ a:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.leaves{_}, _, _} _ a:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.left{}, _, _} _ a:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)

def leaving(+z: S.Task, +b: Bool, +g: N.Prog, +r: U32, +e: U32, +w: Nat, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, u: S.Task, +ez: {z == u : S.Task}, h: {S.Nats.has(S.Tasks.lanes([u]), l) == True{} : Bool}, a: N.Task.leaves(g, Me.Bit(b), e, said, cs, bs, u)) -> Leaving(z, g, e, said, cs, bs, l):
  match u ez h a:
    case S.Task{+own, S.Hand.leaves{+m}, S.Point.waits{+id, +o, +q, +fs}, +es} +ez +h +a:
      (b, (own, (id, (o, (q, (fs, (es, ((%Equal.sym(Nat, l, m, own.lane(l, m, h)) : {z == S.Task{own, S.Hand.leaves{_}, S.Point.waits{id, o, q, fs}, es} : S.Task}; ez), (%Equal.sym(Nat, l, m, own.lane(l, m, h)) : N.Task.leaves(g, Me.Bit(b), e, said, cs, bs, S.Task{own, S.Hand.leaves{_}, S.Point.waits{id, o, q, fs}, es}); a)))))))))
    case S.Task{_, S.Hand.leaves{_}, S.Point.call{_}, _} _ _ a:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)
    case S.Task{_, S.Hand.runs{_}, _, _} _ _ a:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)
    case S.Task{_, S.Hand.parks{}, _, _} _ _ a:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)
    case S.Task{_, S.Hand.left{}, _, _} _ _ a:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)

# nobody has it, or the first lane has parked it: then it is not the task of this lane
def nobody(+z: S.Task, +g: N.Prog, +r: U32, +e: U32, +w: Nat, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, u: S.Task, h: {S.Nats.has(S.Tasks.lanes([u]), l) == True{} : Bool}, a: Gc.Alt(Gc.And(N.Task.left(r, cs, bs, u), N.Task.left(N.Other(r), cs, bs, u)), N.Task.parks(g, said, cs, bs, u))) -> Leaving(z, g, e, said, cs, bs, l):
  match u h a:
    case S.Task{_, S.Hand.left{}, _, _} h _:
      K.ff(Leaving(z, g, e, said, cs, bs, l), h)
    case S.Task{_, S.Hand.parks{}, _, _} h _:
      K.ff(Leaving(z, g, e, said, cs, bs, l), h)
    case S.Task{_, S.Hand.runs{_}, _, _} _ Inl{Tuple{a, _}}:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)
    case S.Task{None{}, S.Hand.runs{_}, _, _} _ Inr{a}:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)
    case S.Task{Some{_}, S.Hand.runs{_}, _, _} _ Inr{a}:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)
    case S.Task{_, S.Hand.leaves{_}, _, _} _ Inl{Tuple{a, _}}:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)
    case S.Task{None{}, S.Hand.leaves{_}, _, _} _ Inr{a}:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)
    case S.Task{Some{_}, S.Hand.leaves{_}, _, _} _ Inr{a}:
      Empty.absurd(Leaving(z, g, e, said, cs, bs, l), a)

def turn(c: Bool) -> {Me.Bit(Bool.not(c)) == N.Other(Me.Bit(c)) : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def task(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +n: Nat, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +sm: Sw.Small(N.Prog.two(g)), +sa: Says(bs, N.Prog.two(g), l), +u: S.Task, +h: {S.Nats.has(S.Tasks.lanes([u]), l) == True{} : Bool}, a: N.Task.now.far(i, N.Turn{g, q, s, Me.Bit(c), e, w}, n, said, cs, bs, u)) -> Leaving(u, g, e, said, cs, bs, l):
  match a:
    case Inl{a}:
      goes(i, u, g, Me.Bit(c), e, w, said, cs, bs, l, sm, sa, u, h, a)
    case Inr{Inl{a}}:
      due(u, g, q, s, Me.Bit(c), e, w, n, said, cs, bs, l, sm, sa, u, h, a)
    case Inr{Inr{Inl{a}}}:
      leaving(u, c, g, Me.Bit(c), e, w, said, cs, bs, l, u, {==}, h, a)
    case Inr{Inr{Inr{Inl{a}}}}:
      leaving(u, Bool.not(c), g, Me.Bit(c), e, w, said, cs, bs, l, u, {==}, h, (%Equal.sym(U32, Me.Bit(Bool.not(c)), N.Other(Me.Bit(c)), turn(c)) : N.Task.leaves(g, _, e, said, cs, bs, u); a))
    case Inr{Inr{Inr{Inr{a}}}}:
      nobody(u, g, Me.Bit(c), e, w, said, cs, bs, l, u, h, a)

def one(u: S.Task, +rest: Tasks(), +l: Nat) -> {S.Nats.has(S.Tasks.lanes(Con{u, rest}), l) == Bool.or(S.Nats.has(S.Tasks.lanes([u]), l), S.Nats.has(S.Tasks.lanes(rest), l)) : Bool}:
  match u:
    case S.Task{_, S.Hand.runs{+m}, _, _}:
      %Equal.sym(Bool, Bool.or(Nat.is_eq(l, m), False{}), Nat.is_eq(l, m), K.or.f(Nat.is_eq(l, m))) : {Bool.or(Nat.is_eq(l, m), S.Nats.has(S.Tasks.lanes(rest), l)) == Bool.or(_, S.Nats.has(S.Tasks.lanes(rest), l)) : Bool}
      {==}
    case S.Task{_, S.Hand.leaves{+m}, _, _}:
      %Equal.sym(Bool, Bool.or(Nat.is_eq(l, m), False{}), Nat.is_eq(l, m), K.or.f(Nat.is_eq(l, m))) : {Bool.or(Nat.is_eq(l, m), S.Nats.has(S.Tasks.lanes(rest), l)) == Bool.or(_, S.Nats.has(S.Tasks.lanes(rest), l)) : Bool}
      {==}
    case S.Task{_, S.Hand.parks{}, _, _}:
      {==}
    case S.Task{_, S.Hand.left{}, _, _}:
      {==}

# one of the tasks is that one
def Leaving.in(+ts: Tasks(), +g: N.Prog, +e: U32, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat) -> Data:
  Hp.Ex(S.Task, z => Gc.And(N.Task.in(ts, z), Leaving(z, g, e, said, cs, bs, l)))

def in.head(+u: S.Task, +rest: Tasks(), +g: N.Prog, +e: U32, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, h: Leaving(u, g, e, said, cs, bs, l)) -> Leaving.in(Con{u, rest}, g, e, said, cs, bs, l):
  (u, (Inl{{==}}, h))

def in.rest(+u: S.Task, +rest: Tasks(), +g: N.Prog, +e: U32, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, h: Leaving.in(rest, g, e, said, cs, bs, l)) -> Leaving.in(Con{u, rest}, g, e, said, cs, bs, l):
  match h:
    case Tuple{+z, Tuple{+i, +a}}:
      (z, (Inr{i}, a))

def tasks.if(+i: Maybe<&2, N.Far>, z: Bool, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +n: Nat, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +sm: Sw.Small(N.Prog.two(g)), +sa: Says(bs, N.Prog.two(g), l), +u: S.Task, +rest: Tasks(), +ez: {S.Nats.has(S.Tasks.lanes([u]), l) == z : Bool}, h: {Bool.or(z, S.Nats.has(S.Tasks.lanes(rest), l)) == True{} : Bool}, a: N.Task.now.far(i, N.Turn{g, q, s, Me.Bit(c), e, w}, n, said, cs, bs, u),
    more: {S.Nats.has(S.Tasks.lanes(rest), l) == True{} : Bool} -> Leaving.in(rest, g, e, said, cs, bs, l)) -> Leaving.in(Con{u, rest}, g, e, said, cs, bs, l):
  match z:
    case True{}:
      in.head(u, rest, g, e, said, cs, bs, l, task(i, g, q, s, c, e, w, n, said, cs, bs, l, sm, sa, u, ez, a))
    case False{}:
      in.rest(u, rest, g, e, said, cs, bs, l, more(h))

def tasks(+i: Maybe<&2, N.Far>, ts: Tasks(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +n: Nat, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +sm: Sw.Small(N.Prog.two(g)), +sa: Says(bs, N.Prog.two(g), l), h: {S.Nats.has(S.Tasks.lanes(ts), l) == True{} : Bool}, a: N.Tasks.now.far(i, ts, N.Turn{g, q, s, Me.Bit(c), e, w}, n, said, cs, bs)) -> Leaving.in(ts, g, e, said, cs, bs, l):
  match ts h a:
    case Nil{} h _:
      K.ff(Leaving.in(Nil{}, g, e, said, cs, bs, l), h)
    case Con{+u, +rest} +h Tuple{+b, +more}:
      tasks.if(i, S.Nats.has(S.Tasks.lanes([u]), l), g, q, s, c, e, w, n, said, cs, bs, l, sm, sa, u, rest, {==}, (%one(u, rest, l) : {_ == True{} : Bool}; h), b, z => tasks(i, rest, g, q, s, c, e, w, n, said, cs, bs, l, sm, sa, z, more))

# The lane
# --------

# us: the tasks of which the state speaks. They are all tasks, or all but the first one, which is of the first lane
def Part(+us: Tasks(), +ts: Tasks()) -> Data:
  Gc.Alt({us == ts : Tasks()}, Gc.And({us == S.Tasks.rest(ts) : Tasks()}, S.Tasks.lead(ts)))

def rest.has(ts: Tasks(), +k: Nat, h: {S.Nats.has(S.Tasks.lanes(ts), 1n+k) == True{} : Bool}, l: S.Tasks.lead(ts)) -> {S.Nats.has(S.Tasks.lanes(S.Tasks.rest(ts)), 1n+k) == True{} : Bool}:
  match ts h l:
    case Con{S.Task{None{}, S.Hand.runs{+m}, _, _}, +more} h +e:
      (%e : {Bool.or(Nat.is_eq(1n+k, _), S.Nats.has(S.Tasks.lanes(more), 1n+k)) == True{} : Bool}; h)
    case Con{S.Task{None{}, S.Hand.parks{}, _, _}, +more} h _:
      h
    case Con{S.Task{None{}, S.Hand.leaves{_}, _, _}, +more} _ l:
      Empty.absurd({S.Nats.has(S.Tasks.lanes(more), 1n+k) == True{} : Bool}, l)
    case Con{S.Task{None{}, S.Hand.left{}, _, _}, +more} _ l:
      Empty.absurd({S.Nats.has(S.Tasks.lanes(more), 1n+k) == True{} : Bool}, l)
    case Con{S.Task{Some{_}, _, _, _}, +more} _ l:
      Empty.absurd({S.Nats.has(S.Tasks.lanes(more), 1n+k) == True{} : Bool}, l)
    case Nil{} _ l:
      Empty.absurd({S.Nats.has(S.Tasks.lanes(Nil{}), 1n+k) == True{} : Bool}, l)

def part.has(+us: Tasks(), +ts: Tasks(), +k: Nat, p: Part(us, ts), h: {S.Nats.has(S.Tasks.lanes(ts), 1n+k) == True{} : Bool}) -> {S.Nats.has(S.Tasks.lanes(us), 1n+k) == True{} : Bool}:
  match p:
    case Inl{+e}:
      %Equal.sym(Tasks(), us, ts, e) : {S.Nats.has(S.Tasks.lanes(_), 1n+k) == True{} : Bool}
      h
    case Inr{Tuple{+e, +l}}:
      %Equal.sym(Tasks(), us, S.Tasks.rest(ts), e) : {S.Nats.has(S.Tasks.lanes(_), 1n+k) == True{} : Bool}
      rest.has(ts, k, h, l)

# its offer was given up
def Gone(+g: N.Prog, +e: U32, +ts: Tasks(), +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, N.Prog.two(g), v), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), N.Lane.gone(N.Prog.two(g), v, bs, N.Cells.notes(cs), S.Tasks.owns(ts), S.Tasks.wants(ts), said))))

def Either.way(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +us: Tasks(), +ts: Tasks(), +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat) -> Data:
  Gc.Alt(Leaving.in(us, g, e, said, cs, bs, l), Gone(g, e, ts, said, cs, bs, l))

def free(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +us: Tasks(), +ts: Tasks(), +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +v: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +sa: Says(bs, N.Prog.two(g), l), +vw: S.View.of(bs, l, N.Prog.two(g), v), +ep: S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), h: N.Lane.free(N.Prog.two(g), v, bs, N.Cells.notes(cs), S.Tasks.owns(ts), S.Tasks.wants(ts), said)) -> Either.way(g, r, e, w, us, ts, said, cs, bs, l):
  match h:
    case Inl{Tuple{+a, _}}:
      never(Either.way(g, r, e, w, us, ts, said, cs, bs, l), bs, N.Prog.two(g), l, v, 0, sm, vw, a, {==}, sa)
    case Inr{+a}:
      Inr{(v, (vw, (ep, a)))}

def Hase(+two: Nat) -> Data:
  {Ar.Has(D.Areas(Ln.Halves(two)), 1n, G.At.epoch()) == True{} : Bool}

# a lane with an older epoch does not know this one
def epochs(+bs: Mm.Buffers, +two: Nat, +l: Nat, +e: U32, +x: U32, +u: Mm.Buffers, +sm: Sw.Small(two), +uw: S.View.of(bs, l, two, u), +h: S.Link.is(u, two, G.At.epoch(), x), +lt: {U32.is_lt(x, e) == True{} : Bool}, k: N.Lane.link(bs, two, l, G.At.epoch(), e)) -> Empty:
  match k:
    case Tuple{+v, Tuple{+vw, +a}}:
      +j = Ar.Addr(D.Areas(Ln.Halves(two)), Ln.Start(l, two), 1n, G.At.epoch())
      +p = Tk.at(bs, two, l, v, 47n, G.At.epoch(), e, sm, vw, {==}, a, {==})
      +o = Tk.at(bs, two, l, u, 47n, G.At.epoch(), x, sm, uw, {==}, h, {==})
      +ex = {K.some.inj(U32, x, e, Equal.trans(Maybe<&2, U32>, Some{x}, Me.Read(bs, 0, j), Some{e}, Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, j), Some{x}, K.p2.fst({Me.Read(bs, 0, j) == Some{x} : Maybe<&2, U32>}, Hase(two), o)), K.p2.fst({Me.Read(bs, 0, j) == Some{e} : Maybe<&2, U32>}, Hase(two), p))) : {x == e : U32}}
      +z = {(%ex : {U32.is_lt(_, e) == True{} : Bool}; lt) : {U32.is_lt(e, e) == True{} : Bool}}
      K.ft(Empty, Equal.trans(Bool, True{}, U32.is_lt(e, e), False{}, Equal.sym(Bool, U32.is_lt(e, e), True{}, z), No.lt.not(e, e, z)))

def lane(+i: Maybe<&2, N.Far>, +k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +n: Nat, +us: Tasks(), +ts: Tasks(), +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +m: U32, +d: U32, +sm: Sw.Small(N.Prog.two(g)), +sa: Says(bs, N.Prog.two(g), 1n+k), +kn: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +pt: Part(us, ts), +ta: N.Tasks.now.far(i, us, N.Turn{g, q, s, Me.Bit(c), e, w}, n, said, cs, bs),
    h: Lr.One(k, N.Turn{g, q, s, Me.Bit(c), e, w}, g, e, n, ts, said, cs, bs, p, m, d)) -> Either.way(g, Me.Bit(c), e, w, us, ts, said, cs, bs, 1n+k):
  match h:
    case Tuple{+v, Tuple{Tuple{+vw, _}, Inl{Tuple{Tuple{+x, Tuple{+a, +lt}}, _}}}}:
      Empty.absurd(Either.way(g, Me.Bit(c), e, w, us, ts, said, cs, bs, 1n+k), epochs(bs, N.Prog.two(g), 1n+k, e, x, v, sm, vw, a, lt, kn))
    case Tuple{+v, Tuple{Tuple{+vw, _}, Inr{Tuple{+ep, Tuple{_, Tuple{_, Tuple{Inl{+a}, _}}}}}}}:
      Inl{tasks(i, us, g, q, s, c, e, w, n, said, cs, bs, 1n+k, sm, sa, part.has(us, ts, k, pt, a), ta)}
    case Tuple{+v, Tuple{Tuple{+vw, _}, Inr{Tuple{+ep, Tuple{_, Tuple{_, Tuple{Inr{+a}, _}}}}}}}:
      free(g, Me.Bit(c), e, w, us, ts, said, cs, bs, 1n+k, v, sm, sa, vw, ep, a)

# LEMMA. From the state of all lanes and of the tasks us after n lanes. ts: all tasks
def which(+i: Maybe<&2, N.Far>, +k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +n: Nat, +us: Tasks(), +ts: Tasks(), +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +m: U32, +d: U32, +hk: Gc.Le(1n+k, 63n), +sm: Sw.Small(N.Prog.two(g)), +sa: Says(bs, N.Prog.two(g), 1n+k), +kn: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +pt: Part(us, ts), +ta: N.Tasks.now.far(i, us, N.Turn{g, q, s, Me.Bit(c), e, w}, n, said, cs, bs),
    +la: N.Lanes.now(63n, N.Turn{g, q, s, Me.Bit(c), e, w}, g, e, n, ts, said, cs, bs, p, m, d)) -> Either.way(g, Me.Bit(c), e, w, us, ts, said, cs, bs, 1n+k):
  lane(i, k, g, q, s, c, e, w, n, us, ts, said, cs, bs, p, m, d, sm, sa, kn, pt, ta, Lr.lane.at(63n, k, N.Turn{g, q, s, Me.Bit(c), e, w}, g, e, n, ts, said, cs, bs, p, m, d, la, hk))
