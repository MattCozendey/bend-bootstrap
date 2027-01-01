# The calm of the other lanes, in each mode but the one with many lanes
# =====================================================================
#
# N.Mode.now says N.Lanes.calm. LEMMA stays: same links, still calm. LEMMA start: when nobody but the first lane has a task and there is no record, all are. LEMMA drop leaves the lane l out, LEMMA fill puts it back.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/spared.bend as Sp
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_rest_word.bend as W

# One lane
# --------

def lane.fst(+cs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +bs: Mm.Buffers, f: @+x: U32 -> N.Lane.link(bs, two, l, G.At.epoch(), x) -> N.Lane.link(cs, two, l, G.At.epoch(), x), h: Hp.Ex(U32, x => Gc.And(N.Lane.link(bs, two, l, G.At.epoch(), x), {U32.is_eq(x, e) == False{} : Bool}))) -> N.Lane.calm(cs, two, e, l):
  match h:
    case Tuple{+x, Tuple{a, b}}:
      Inl{(x, (f(x)(a), b))}

# LEMMA. The three links of the lane l stay
def lane(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, f: @+x: U32 -> N.Lane.link(bs, two, l, G.At.epoch(), x) -> N.Lane.link(cs, two, l, G.At.epoch(), x), a: N.Lane.link(bs, two, l, 17, 0) -> N.Lane.link(cs, two, l, 17, 0),
  b: N.Lane.link(bs, two, l, G.At.echo(), 0) -> N.Lane.link(cs, two, l, G.At.echo(), 0), h: N.Lane.calm(bs, two, e, l)) -> N.Lane.calm(cs, two, e, l):
  match h:
    case Inl{x}:
      lane.fst(cs, two, e, l, bs, f, x)
    case Inr{Tuple{x, y}}:
      Inr{(a(x), b(y))}

def Same(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat) -> Data:
  Gc.And(Sp.Same(bs, cs, 0, W.Raw(l, two, G.At.epoch())), Gc.And(Sp.Same(bs, cs, 0, W.Raw(l, two, 17)), Sp.Same(bs, cs, 0, W.Raw(l, two, G.At.echo()))))

def same(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +sm: Sw.Small(two), s: Same(bs, cs, two, l), h: N.Lane.calm(bs, two, e, l)) -> N.Lane.calm(cs, two, e, l):
  match s:
    case Tuple{a, Tuple{b, c}}:
      lane(bs, cs, two, e, l, +x => h => W.lane.view(l, two, G.At.epoch(), x, bs, cs, sm, {==}, a, h), h => W.lane.view(l, two, 17, 0, bs, cs, sm, {==}, b, h), h => W.lane.view(l, two, G.At.echo(), 0, bs, cs, sm, {==}, c, h), h)

# All
# ---

# the links of the lanes from 1 to k, but for those of the lane l
def Sames(k: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Gc.Alt({Nat.is_eq(1n+p, l) == True{} : Bool}, Same(bs, cs, two, 1n+p)), Sames(p, l, bs, cs, two))

# LEMMA
def stays(k: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +e: U32, +sm: Sw.Small(two), s: Sames(k, l, bs, cs, two), h: N.Lanes.calm(k, l, bs, two, e)) -> N.Lanes.calm(k, l, cs, two, e):
  match k s h:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{Inl{a}, s} Tuple{_, h}:
      (Inl{a}, stays(p, l, bs, cs, two, e, sm, s, h))
    case 1n++p Tuple{Inr{_}, s} Tuple{Inl{a}, h}:
      (Inl{a}, stays(p, l, bs, cs, two, e, sm, s, h))
    case 1n++p Tuple{Inr{a}, s} Tuple{Inr{b}, h}:
      (Inr{same(bs, cs, two, e, 1n+p, sm, a, b)}, stays(p, l, bs, cs, two, e, sm, s, h))

# LEMMA
def drop(k: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, h: N.Lanes.calm(k, 0n, bs, two, e)) -> N.Lanes.calm(k, l, bs, two, e):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{Inl{a}, h}:
      K.ff(N.Lanes.calm(1n+p, l, bs, two, e), a)
    case 1n++p Tuple{Inr{a}, h}:
      (Inr{a}, drop(p, l, bs, two, e, h))

# LEMMA
def forget(+l: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +ts: List<&2, S.Task>, +o: Nat, +m: U32, h: N.Mode.now(bs, two, r, e, ts, o, m)) -> N.Mode.but(l, bs, two, r, e, ts, o, m):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, Tuple{b, c}}}:
      Inr{(a, (b, drop(63n, l, bs, two, e, c)))}

# the program is alone at the first lane, so the others have no task
def alone(ts: List<&2, S.Task>, +i: Nat, h: S.Tasks.are_one(ts), z: S.Yes(S.Nats.has(S.Tasks.lanes(ts), 0n))) -> {S.Nats.has(S.Tasks.lanes(ts), 1n+i) == False{} : Bool}:
  match ts h z:
    case Con{S.Task{None{}, S.Hand.runs{0n}, _, Nil{}}, Nil{}} _ _:
      {==}
    case Con{S.Task{None{}, S.Hand.leaves{0n}, _, Nil{}}, Nil{}} _ _:
      {==}
    case Con{S.Task{None{}, S.Hand.runs{1n+(+j)}, _, Nil{}}, Nil{}} _ z:
      K.ff({S.Nats.has([1n+j], 1n+i) == False{} : Bool}, z)
    case Con{S.Task{None{}, S.Hand.leaves{1n+(+j)}, _, Nil{}}, Nil{}} _ z:
      K.ff({S.Nats.has([1n+j], 1n+i) == False{} : Bool}, z)
    case Con{S.Task{None{}, S.Hand.parks{}, _, Nil{}}, Nil{}} _ z:
      {==}
    case Con{S.Task{None{}, S.Hand.left{}, _, Nil{}}, Nil{}} _ z:
      {==}
    case Nil{} h _:
      Empty.absurd({S.Nats.has(Nil{}, 1n+i) == False{} : Bool}, h)
    case Con{S.Task{Some{+o}, +x, +p, +es}, +rest} h _:
      Empty.absurd({S.Nats.has(S.Tasks.lanes(Con{S.Task{Some{o}, x, p, es}, rest}), 1n+i) == False{} : Bool}, h)
    case Con{S.Task{None{}, +x, +p, Con{+f, +es}}, +rest} h _:
      Empty.absurd({S.Nats.has(S.Tasks.lanes(Con{S.Task{None{}, x, p, Con{f, es}}, rest}), 1n+i) == False{} : Bool}, h)
    case Con{S.Task{None{}, +x, +p, Nil{}}, Con{+u, +rest}} h _:
      Empty.absurd({S.Nats.has(S.Tasks.lanes(Con{S.Task{None{}, x, p, Nil{}}, Con{u, rest}}), 1n+i) == False{} : Bool}, h)

# what the lane l says of itself
def Own(l: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32) -> Data:
  match l:
    case 0n:
      Unit
    case 1n++i:
      N.Lane.calm(bs, two, e, 1n+i)

def own.at(+l: Nat, +i: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +q: {1n+i == l : Nat}, h: Own(l, bs, two, e)) -> N.Lane.calm(bs, two, e, 1n+i):
  (%Equal.sym(Nat, 1n+i, l, q) : Own(_, bs, two, e); h)

# LEMMA
def fill(k: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +o: Own(l, bs, two, e), h: N.Lanes.calm(k, l, bs, two, e)) -> N.Lanes.calm(k, 0n, bs, two, e):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{Inl{a}, h}:
      (Inr{own.at(l, p, bs, two, e, K.eq.nat(1n+p, l, a), o)}, fill(p, l, bs, two, e, o, h))
    case 1n++p Tuple{Inr{a}, h}:
      (Inr{a}, fill(p, l, bs, two, e, o, h))

def at.if(q: Bool, +p: Nat, +i: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +eq: {Nat.is_eq(i, p) == q : Bool}, +ne: {Nat.is_eq(1n+i, l) == False{} : Bool}, a: Gc.Alt({Nat.is_eq(1n+p, l) == True{} : Bool}, N.Lane.calm(bs, two, e, 1n+p)), h: Gc.Le(1n+i, 1n+p), next: Gc.Le(1n+i, p) -> N.Lane.calm(bs, two, e, 1n+i)) -> N.Lane.calm(bs, two, e, 1n+i):
  match q a:
    case False{} _:
      next(K.lt.le(i, p, K.lt.before(i, p, K.le.lt(i, 1n+p, h), eq)))
    case True{} Inl{b}:
      K.ff(N.Lane.calm(bs, two, e, 1n+i), Equal.trans(Bool, False{}, Nat.is_eq(1n+i, l), True{}, Equal.sym(Bool, Nat.is_eq(1n+i, l), False{}, ne), (%Equal.sym(Nat, i, p, K.eq.nat(i, p, eq)) : {Nat.is_eq(1n+_, l) == True{} : Bool}; b)))
    case True{} Inr{b}:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, eq)) : N.Lane.calm(bs, two, e, 1n+_)
      b

# LEMMA. What the lane 1 + i has
def at(k: Nat, +i: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +ne: {Nat.is_eq(1n+i, l) == False{} : Bool}, h: N.Lanes.calm(k, l, bs, two, e), hi: Gc.Le(1n+i, k)) -> N.Lane.calm(bs, two, e, 1n+i):
  match k h:
    case 0n _:
      K.ff(N.Lane.calm(bs, two, e, 1n+i), hi)
    case 1n++p Tuple{a, +h}:
      at.if(Nat.is_eq(i, p), p, i, l, bs, two, e, {==}, ne, a, hi, g => at(p, i, l, bs, two, e, ne, h, g))

# The start
# ---------

def start.link(+v: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, +l: Nat, +i: U32, +x: U32, +vw: S.View.of(bs, l, two, v), h: S.Link.is(v, two, i, x)) -> N.Lane.link(bs, two, l, i, x):
  (v, (vw, h))

def start.echo(+t: N.Turn, +o: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +ts: List<&2, S.Task>, +said: List<&2, Nat>, h: N.Echo.now(t, o, two, v, bs, Nil{}, ts, said)) -> S.Link.is(v, two, G.At.echo(), 0):
  match h:
    case Inl{a}:
      a
    case Inr{Tuple{+id, Tuple{+i, Tuple{+x, Tuple{_, Tuple{_, Tuple{_, Tuple{z, _}}}}}}}}:
      Empty.absurd(S.Link.is(v, two, G.At.echo(), 0), z)

def start.free(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +owns: List<&2, Nat>, +wants: List<&2, Nat>, +said: List<&2, Nat>, h: N.Lane.free(two, v, bs, Nil{}, owns, wants, said)) -> S.Link.is(v, two, 17, 0):
  match h:
    case Inl{Tuple{a, _}}:
      a
    case Inr{Tuple{_, Tuple{_, Tuple{+id, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{z, _}}}}}}}}}:
      Empty.absurd(S.Link.is(v, two, 17, 0), z)

# nobody but the first lane has a task
def Free(+ts: List<&2, S.Task>) -> Data:
  Gc.Alt({ts == Nil{} : List<&2, S.Task>}, Gc.And(S.Tasks.are_one(ts), S.Yes(S.Nats.has(S.Tasks.lanes(ts), 0n))))

def free.no(+ts: List<&2, S.Task>, +i: Nat, h: Free(ts)) -> {S.Nats.has(S.Tasks.lanes(ts), 1n+i) == False{} : Bool}:
  match h:
    case Inl{e}:
      %Equal.sym(List<&2, S.Task>, ts, Nil{}, e) : {S.Nats.has(S.Tasks.lanes(_), 1n+i) == False{} : Bool}
      {==}
    case Inr{Tuple{a, z}}:
      alone(ts, i, a, z)

# LEMMA. Nobody but the first lane has a task, and there is no record: so nobody waits for one, and nobody has one to say
def start(k: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +m: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +no: Free(ts), h: N.Lanes.now(k, t, g, e, o, ts, said, S.Cells{m, shown, Nil{}, ss}, bs, p, n, c)) -> N.Lanes.calm(k, 0n, bs, N.Prog.two(g), e):
  match k h:
    case 0n _:
      Unit{}
    case 1n++l Tuple{Tuple{+v, Tuple{Tuple{+vw, _}, Inl{Tuple{Tuple{+x, Tuple{a, b}}, _}}}}, r}:
      (Inr{Inl{(x, (start.link(v, bs, N.Prog.two(g), 1n+l, G.At.epoch(), x, vw, a), No.lt.ne(x, e, b)))}}, start(l, t, g, e, o, ts, said, m, shown, ss, bs, p, n, c, no, r))
    case 1n++l Tuple{Tuple{+v, Tuple{Tuple{_, _}, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{Inl{a}, _}}}}}}}, _}:
      K.ff(N.Lanes.calm(1n+l, 0n, bs, N.Prog.two(g), e), Equal.trans(Bool, False{}, S.Nats.has(S.Tasks.lanes(ts), 1n+l), True{}, Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(ts), 1n+l), False{}, free.no(ts, l, no)), a))
    case 1n++l Tuple{Tuple{+v, Tuple{Tuple{+vw, _}, Inr{Tuple{_, Tuple{_, Tuple{a, Tuple{Inr{b}, _}}}}}}}, r}:
      (Inr{Inr{(start.link(v, bs, N.Prog.two(g), 1n+l, 17, 0, vw, start.free(N.Prog.two(g), v, bs, S.Tasks.owns(ts), S.Tasks.wants(ts), said, b)), start.link(v, bs, N.Prog.two(g), 1n+l, G.At.echo(), 0, vw, start.echo(t, o, N.Prog.two(g), v, bs, ts, said, a)))}}, start(l, t, g, e, o, ts, said, m, shown, ss, bs, p, n, c, no, r))
