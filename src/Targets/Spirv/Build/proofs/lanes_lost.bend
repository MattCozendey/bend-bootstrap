import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_went.bend as We
import ./lanes_all.bend as Al
import ./lanes_fold.bend as F
import ./lanes_table.bend as T
import ./lanes_all_proof.bend as P
import ./lanes_all_lists.bend as Ll
import ./lanes_given_up.bend as Gu
import ./lanes_all_more.bend as Am
import ./lanes_open.bend as Op
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W

# A lane that gives its work back did a step
# ==========================================
#
# The task of the lane is gone, and all else that the lanes stand for is as before (./lanes_given_up.bend). The record of its offer says 3, so the offer is lost (We.Lost) and no job any more, also when the lane that offered it
# has not seen yet that somebody had it. For the first lane this is progress: a job fell.

def Nats() -> Data:
  List<&2, Nat>

def Tasks() -> Data:
  List<&2, S.Task>

def No(+xs: Nats(), +i: Nat) -> Data:
  T.No(xs, i)

def On(+xs: Nats(), +ys: Nats()) -> Nats():
  List.append(&2, Nat, xs, ys)

# Numbers
# -------

def no.app(+xs: Nats(), +ys: Nats(), +i: Nat, a: No(xs, i), b: No(ys, i)) -> No(On(xs, ys), i):
  %Equal.sym(Bool, S.Nats.has(On(xs, ys), i), Bool.or(S.Nats.has(xs, i), S.Nats.has(ys, i)), T.has.on(xs, ys, i)) : {_ == False{} : Bool}
  F.no.join(S.Nats.has(xs, i), S.Nats.has(ys, i), a, b)

# i and j are not one number when only one of them is lost
def ne.if(q: Bool, +bs: Mm.Buffers, +i: Nat, +j: Nat, e: {Nat.is_eq(i, j) == q : Bool}, a: {We.Is.lost(bs, i) == False{} : Bool}, b: {We.Is.lost(bs, j) == True{} : Bool}) -> {q == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, (%b : {_ == False{} : Bool}; %K.eq.nat(i, j, e) : {We.Is.lost(bs, _) == False{} : Bool}; a))

def ne(+bs: Mm.Buffers, +i: Nat, +j: Nat, a: {We.Is.lost(bs, i) == False{} : Bool}, b: {We.Is.lost(bs, j) == True{} : Bool}) -> {Nat.is_eq(i, j) == False{} : Bool}:
  ne.if(Nat.is_eq(i, j), bs, i, j, {==}, a, b)

# the lost ones of a list
def lost.no.if(q: Bool, +bs: Mm.Buffers, +i: Nat, +j: Nat, +rest: Nats(), e: {We.Is.lost(bs, j) == q : Bool}, a: {We.Is.lost(bs, i) == False{} : Bool}, h: No(rest, i)) -> No(Bool.pick(Nats(), q, Con{j, rest}, rest), i):
  match q:
    case True{}:
      F.no.join(Nat.is_eq(i, j), S.Nats.has(rest, i), ne(bs, i, j, a, e), h)
    case False{}:
      h

def lost.no(ids: Nats(), +bs: Mm.Buffers, +i: Nat, +a: {We.Is.lost(bs, i) == False{} : Bool}) -> No(We.Lost.of(ids, bs), i):
  match ids:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      lost.no.if(We.Is.lost(bs, j), bs, i, j, We.Lost.of(rest, bs), {==}, a, lost.no(rest, bs, i, a))

def or.r(a: Bool, +b: Bool, h: S.Yes(b)) -> S.Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def lost.in.if(p: Bool, q: Bool, +bs: Mm.Buffers, +i: Nat, +j: Nat, +rest: Nats(), +r: Bool, +e: {Nat.is_eq(i, j) == p : Bool}, f: {We.Is.lost(bs, j) == q : Bool}, a: {We.Is.lost(bs, i) == True{} : Bool}, h: S.Yes(Bool.or(p, r)), next: S.Yes(r) -> S.Yes(S.Nats.has(rest, i))) -> S.Yes(S.Nats.has(Bool.pick(Nats(), q, Con{j, rest}, rest), i)):
  match p q:
    case True{} True{}:
      %Equal.sym(Bool, Nat.is_eq(i, j), True{}, e) : S.Yes(Bool.or(_, S.Nats.has(rest, i)))
      {==}
    case True{} False{}:
      K.ff(S.Yes(S.Nats.has(rest, i)), (%f : {_ == True{} : Bool}; %K.eq.nat(i, j, e) : {We.Is.lost(bs, _) == True{} : Bool}; a))
    case False{} True{}:
      or.r(Nat.is_eq(i, j), S.Nats.has(rest, i), next(h))
    case False{} False{}:
      next(h)

def lost.in(ids: Nats(), +bs: Mm.Buffers, +i: Nat, +a: {We.Is.lost(bs, i) == True{} : Bool}, h: S.Yes(S.Nats.has(ids, i))) -> S.Yes(S.Nats.has(We.Lost.of(ids, bs), i)):
  match ids:
    case Nil{}:
      K.ff(S.Yes(False{}), h)
    case Con{+j, +rest}:
      lost.in.if(Nat.is_eq(i, j), We.Is.lost(bs, j), bs, i, j, We.Lost.of(rest, bs), S.Nats.has(rest, i), {==}, {==}, a, h, g => lost.in(rest, bs, i, a, g))

# What was had is had
# -------------------

def Kept.one(+had: Nats(), +had1: Nats(), +i: Nat) -> Data:
  Gc.Alt(No(had, i), S.Yes(S.Nats.has(had1, i)))

def Kept(ids: Nats(), +had: Nats(), +had1: Nats()) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And(Kept.one(had, had1, i), Kept(rest, had, had1))

def kept.two(-a: Data, -b: Data, -c: Data, x: a, h: Gc.And(b, c)) -> Gc.And(Gc.And(a, b), c):
  (y, z) = h
  ((x, y), z)

def kept.app(xs: Nats(), +ys: Nats(), +had: Nats(), +had1: Nats(), h: Kept(On(xs, ys), had, had1)) -> Gc.And(Kept(xs, had, had1), Kept(ys, had, had1)):
  match xs h:
    case Nil{} h:
      (Unit{}, h)
    case Con{+i, +rest} Tuple{x, h}:
      kept.two(Kept.one(had, had1, i), Kept(rest, had, had1), Kept(ys, had, had1), x, kept.app(rest, ys, had, had1, h))

# So no offer of a task is new
# ----------------------------

def in.more(xs: We.Names(), +y: S.Named, +ys: We.Names(), h: We.All.in(xs, ys)) -> We.All.in(xs, Con{y, ys}):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, h}:
      (Inr{a}, in.more(rest, y, ys, h))

def free.if(p: Bool, q: Bool, +n: S.Named, +xs: We.Names(), +ys: We.Names(), x: Gc.Alt({p == False{} : Bool}, {q == True{} : Bool}), h: We.All.in(xs, ys)) -> We.All.in(Bool.pick(We.Names(), q, xs, Con{n, xs}), Bool.pick(We.Names(), p, ys, Con{n, ys})):
  match p q x:
    case True{} True{} _:
      h
    case True{} False{} Inl{e}:
      K.ft(We.All.in(Con{n, xs}, ys), e)
    case True{} False{} Inr{e}:
      K.ff(We.All.in(Con{n, xs}, ys), e)
    case False{} True{} _:
      in.more(xs, n, ys, h)
    case False{} False{} _:
      (Inl{{==}}, in.more(xs, n, ys, h))

def free(es: List<&2, S.Entry>, +had: Nats(), +had1: Nats(), h: Kept(S.Entries.ids(es), had, had1)) -> We.All.in(We.Entries.free(es, had1), We.Entries.free(es, had)):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry{+id, +o, S.Phase.open{}, _}, +rest} Tuple{x, h}:
      free.if(S.Nats.has(had, id), S.Nats.has(had1, id), S.Named{id, o}, We.Entries.free(rest, had1), We.Entries.free(rest, had), x, free(rest, had, had1, h))
    case Con{S.Entry{_, _, S.Phase.given{}, _}, +rest} Tuple{_, h}:
      free(rest, had, had1, h)
    case Con{S.Entry{_, _, S.Phase.self{_}, _}, +rest} Tuple{_, h}:
      free(rest, had, had1, h)
    case Con{S.Entry.closed{_, _}, +rest} h:
      free(rest, had, had1, h)

def run.none(+bl: S.Blocks(), s: Fl.Step) -> {Fl.State.run(0n, bl, s) == s : Fl.Step}:
  match s:
    case Fl.Step.next{_}:
      {==}
    case _:
      {==}

def point(own: Maybe<&2, S.Own>, +bl: S.Blocks(), +p: S.Point) -> We.Point.went(own, bl, p, p, 0n):
  match own:
    case None{}:
      run.none(bl, S.Point.step(bl, p))
    case Some{S.Own{_, _, _}}:
      Inl{({==}, Inl{{==}})}

# a task whose lane did nothing
def stays(+own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +bl: S.Blocks(), +had: Nats(), +had1: Nats(), h: Kept(S.Entries.ids(es), had, had1)) -> We.Task.went(bl, had, had1, S.Task{own, hd, p, es}, S.Task{own, hd, p, es}, 0n):
  ({==}, (point(own, bl, p), Inr{({==}, Inl{(K.le.refl(We.Point.passes(p)), free(es, had, had1, h))})}))

def Inc(us: Tasks(), +ts: Tasks()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{+u, rest}:
      Gc.And(We.Task.in(ts, u), Inc(rest, ts))

def inc.more(us: Tasks(), +t: S.Task, +ts: Tasks(), h: Inc(us, ts)) -> Inc(us, Con{t, ts}):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{+u, +rest} Tuple{a, h}:
      (Inr{a}, inc.more(rest, t, ts, h))

def inc.all(us: Tasks()) -> Inc(us, us):
  match us:
    case Nil{}:
      Unit{}
    case Con{+u, +rest}:
      (Inl{{==}}, inc.more(rest, u, rest, inc.all(rest)))

def inc.at(xs: Tasks(), +w: S.Task, +ys: Tasks()) -> Inc(List.append(&2, S.Task, xs, ys), Al.Tasks.at(xs, w, ys)):
  match xs:
    case Nil{}:
      inc.more(ys, w, ys, inc.all(ys))
    case Con{+x, +rest}:
      (Inl{{==}}, inc.more(List.append(&2, S.Task, rest, ys), x, Al.Tasks.at(rest, w, ys), inc.at(rest, w, ys)))

def snd(-a: Data, -b: Data, h: Gc.And(a, b)) -> b:
  (_, y) = h
  y

def fst(-a: Data, -b: Data, h: Gc.And(a, b)) -> a:
  (x, _) = h
  x

# what the first task wants of its offers, and what the others want
def parts(+own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +rest: Tasks(), +had: Nats(), +had1: Nats(), h: Kept(S.Tasks.wants(Con{S.Task{own, hd, p, es}, rest}), had, had1)) -> Gc.And(Kept(S.Entries.ids(es), had, had1), Kept(S.Tasks.wants(rest), had, had1)):
  +m = On(S.Entries.ids(es), S.Tasks.wants(rest))
  kept.app(S.Entries.ids(es), S.Tasks.wants(rest), had, had1, snd(Kept(S.Point.ids(p), had, had1), Kept(m, had, had1), kept.app(S.Point.ids(p), m, had, had1, h)))

def jobs.con(+own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +rest: Tasks(), +bl: S.Blocks(), +ts: Tasks(), +xs: We.Names(), +had: Nats(), +had1: Nats(), i: We.Task.in(ts, S.Task{own, hd, p, es}), h: Gc.And(Kept(S.Entries.ids(es), had, had1), Kept(S.Tasks.wants(rest), had, had1)),
  next: Kept(S.Tasks.wants(rest), had, had1) -> We.Jobs.went(rest, bl, ts, xs, had, had1)) -> We.Jobs.went(Con{S.Task{own, hd, p, es}, rest}, bl, ts, xs, had, had1):
  (a, b) = h
  ((S.Task{own, hd, p, es}, (0n, (Inl{i}, stays(own, hd, p, es, bl, had, had1, a)))), next(b))

def jobs(us: Tasks(), +bl: S.Blocks(), +ts: Tasks(), +xs: We.Names(), +had: Nats(), +had1: Nats(), c: Inc(us, ts), h: Kept(S.Tasks.wants(us), had, had1)) -> We.Jobs.went(us, bl, ts, xs, had, had1):
  match us c:
    case Nil{} _:
      Unit{}
    case Con{S.Task{+own, +hd, +p, +es}, +rest} Tuple{i, c}:
      jobs.con(own, hd, p, es, rest, bl, ts, xs, had, had1, i, parts(own, hd, p, es, rest, had, had1, h), k => jobs(rest, bl, ts, xs, had, had1, c, k))

# From the records
# ----------------

# a record of ids that was lost stays so
def Marked(ids: Nats(), +bs: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And(Gc.Alt({We.Is.lost(bs, i) == False{} : Bool}, {We.Is.lost(u, i) == True{} : Bool}), Marked(rest, bs, u))

def has.con(+j: Nat, +xs: Nats(), +i: Nat, h: S.Yes(S.Nats.has(xs, i))) -> S.Yes(S.Nats.has(Con{j, xs}, i)):
  or.r(Nat.is_eq(i, j), S.Nats.has(xs, i), h)

def Subs(ids: Nats(), +xs: Nats()) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And(S.Yes(S.Nats.has(xs, i)), Subs(rest, xs))

def subs.more(ids: Nats(), +j: Nat, +xs: Nats(), h: Subs(ids, xs)) -> Subs(ids, Con{j, xs}):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+i, +rest} Tuple{a, h}:
      (has.con(j, xs, i, a), subs.more(rest, j, xs, h))

def eq.self(i: Nat) -> S.Yes(Nat.is_eq(i, i)):
  match i:
    case 0n:
      {==}
    case 1n+p:
      eq.self(p)

def has.top(+i: Nat, +xs: Nats()) -> S.Yes(S.Nats.has(Con{i, xs}, i)):
  %Equal.sym(Bool, Nat.is_eq(i, i), True{}, eq.self(i)) : S.Yes(Bool.or(_, S.Nats.has(xs, i)))
  {==}

def subs.all(ids: Nats()) -> Subs(ids, ids):
  match ids:
    case Nil{}:
      Unit{}
    case Con{+i, +rest}:
      (has.top(i, rest), subs.more(rest, i, rest, subs.all(rest)))

# The state without the work of the lane
# --------------------------------------

def Had(+ts: Tasks(), +vs: Nats(), +bs: Mm.Buffers) -> Nats():
  On(S.Tasks.owns(ts), On(vs, We.Lost.of(S.Tasks.wants(ts), bs)))

def owns.two(+zs: Tasks(), w: S.Task, +ys: Tasks(), +i: Nat, h: K.P2(No(S.Tasks.owns(zs), i), No(S.Tasks.owns(ys), i)), a: No(S.Tasks.owns(Con{w, Nil{}}), i)) -> No(On(S.Tasks.owns(zs), S.Tasks.owns(Con{w, ys})), i):
  match w h:
    case S.Task{None{}, _, _, _} Tuple{x, y}:
      no.app(S.Tasks.owns(zs), S.Tasks.owns(ys), i, x, y)
    case S.Task{Some{S.Own{+id, _, _}}, _, _, _} Tuple{x, y}:
      no.app(S.Tasks.owns(zs), Con{id, S.Tasks.owns(ys)}, i, x, F.no.join(Nat.is_eq(i, id), S.Nats.has(S.Tasks.owns(ys), i), K.p2.fst({Nat.is_eq(i, id) == False{} : Bool}, {False{} == False{} : Bool}, F.or.no(Nat.is_eq(i, id), False{}, a)), y))

# nobody but the lane had the number i
def owns.at(+zs: Tasks(), +w: S.Task, +ys: Tasks(), +i: Nat, h: No(S.Tasks.owns(List.append(&2, S.Task, zs, ys)), i), a: No(S.Tasks.owns(Con{w, Nil{}}), i)) -> No(S.Tasks.owns(Al.Tasks.at(zs, w, ys)), i):
  +hh = {(%P.owns.app(zs, ys) : No(_, i); h) : No(On(S.Tasks.owns(zs), S.Tasks.owns(ys)), i)}
  %Equal.sym(Nats(), S.Tasks.owns(Al.Tasks.at(zs, w, ys)), On(S.Tasks.owns(zs), S.Tasks.owns(Con{w, ys})), P.owns.app(zs, Con{w, ys})) : No(_, i)
  owns.two(zs, w, ys, i, F.no.on(S.Tasks.owns(zs), S.Tasks.owns(ys), i, hh), a)

def not.lost(q: Bool, +ids: Nats(), +u: Mm.Buffers, +i: Nat, e: {We.Is.lost(u, i) == q : Bool}, w: S.Yes(S.Nats.has(ids, i)), n: No(We.Lost.of(ids, u), i)) -> {q == False{} : Bool}:
  match q:
    case True{}:
      %n : {True{} == _ : Bool}
      Equal.sym(Bool, S.Nats.has(We.Lost.of(ids, u), i), True{}, lost.in(ids, u, i, e, w))
    case False{}:
      {==}

def was.not(+bs: Mm.Buffers, +u: Mm.Buffers, +i: Nat, m: Gc.Alt({We.Is.lost(bs, i) == False{} : Bool}, {We.Is.lost(u, i) == True{} : Bool}), n: {We.Is.lost(u, i) == False{} : Bool}) -> {We.Is.lost(bs, i) == False{} : Bool}:
  match m:
    case Inl{e}:
      e
    case Inr{e}:
      K.ff({We.Is.lost(bs, i) == False{} : Bool}, (%n : {_ == True{} : Bool}; e))

def kept.last(+zs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +vs: Nats(), +bs: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +l: {We.Is.lost(u, id) == True{} : Bool}, +w: S.Yes(S.Nats.has(S.Tasks.wants(List.append(&2, S.Task, zs, ys)), i)),
  +m: Gc.Alt({We.Is.lost(bs, i) == False{} : Bool}, {We.Is.lost(u, i) == True{} : Bool}), +a: No(S.Tasks.owns(List.append(&2, S.Task, zs, ys)), i), h: K.P2(No(vs, i), No(We.Lost.of(S.Tasks.wants(List.append(&2, S.Task, zs, ys)), u), i))) -> No(Had(Al.Tasks.at(zs, Gu.Work(id, o, fs, hd, p, es), ys), vs, bs), i):
  (b, c) = h
  +as = Al.Tasks.at(zs, Gu.Work(id, o, fs, hd, p, es), ys)
  +n = {not.lost(We.Is.lost(u, i), S.Tasks.wants(List.append(&2, S.Task, zs, ys)), u, i, {==}, w, c) : {We.Is.lost(u, i) == False{} : Bool}}
  no.app(S.Tasks.owns(as), On(vs, We.Lost.of(S.Tasks.wants(as), bs)), i, owns.at(zs, Gu.Work(id, o, fs, hd, p, es), ys, i, a, F.no.join(Nat.is_eq(i, id), False{}, ne(u, i, id, n, l), {==})),
    no.app(vs, We.Lost.of(S.Tasks.wants(as), bs), i, b, lost.no(S.Tasks.wants(as), bs, i, was.not(bs, u, i, m, n))))

def kept.no(+zs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +vs: Nats(), +bs: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +l: {We.Is.lost(u, id) == True{} : Bool}, +w: S.Yes(S.Nats.has(S.Tasks.wants(List.append(&2, S.Task, zs, ys)), i)),
  +m: Gc.Alt({We.Is.lost(bs, i) == False{} : Bool}, {We.Is.lost(u, i) == True{} : Bool}), h: K.P2(No(S.Tasks.owns(List.append(&2, S.Task, zs, ys)), i), No(On(vs, We.Lost.of(S.Tasks.wants(List.append(&2, S.Task, zs, ys)), u)), i))) -> No(Had(Al.Tasks.at(zs, Gu.Work(id, o, fs, hd, p, es), ys), vs, bs), i):
  (a, b) = h
  kept.last(zs, ys, id, o, fs, hd, p, es, vs, bs, u, i, l, w, m, a, F.no.on(vs, We.Lost.of(S.Tasks.wants(List.append(&2, S.Task, zs, ys)), u), i, b))

def kept.if(q: Bool, +zs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +vs: Nats(), +bs: Mm.Buffers, +u: Mm.Buffers, +i: Nat, e: {S.Nats.has(Had(List.append(&2, S.Task, zs, ys), vs, u), i) == q : Bool}, +l: {We.Is.lost(u, id) == True{} : Bool},
  +w: S.Yes(S.Nats.has(S.Tasks.wants(List.append(&2, S.Task, zs, ys)), i)), +m: Gc.Alt({We.Is.lost(bs, i) == False{} : Bool}, {We.Is.lost(u, i) == True{} : Bool})) -> Gc.Alt(No(Had(Al.Tasks.at(zs, Gu.Work(id, o, fs, hd, p, es), ys), vs, bs), i), S.Yes(q)):
  match q:
    case True{}:
      Inr{{==}}
    case False{}:
      Inl{kept.no(zs, ys, id, o, fs, hd, p, es, vs, bs, u, i, l, w, m, F.no.on(S.Tasks.owns(List.append(&2, S.Task, zs, ys)), On(vs, We.Lost.of(S.Tasks.wants(List.append(&2, S.Task, zs, ys)), u)), i, e))}

def kept.all(ids: Nats(), +zs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +vs: Nats(), +bs: Mm.Buffers, +u: Mm.Buffers, +l: {We.Is.lost(u, id) == True{} : Bool},
  s: Subs(ids, S.Tasks.wants(List.append(&2, S.Task, zs, ys))), m: Marked(ids, bs, u)) -> Kept(ids, Had(Al.Tasks.at(zs, Gu.Work(id, o, fs, hd, p, es), ys), vs, bs), Had(List.append(&2, S.Task, zs, ys), vs, u)):
  match ids s m:
    case Nil{} _ _:
      Unit{}
    case Con{+i, +rest} Tuple{a, s} Tuple{b, m}:
      (kept.if(S.Nats.has(Had(List.append(&2, S.Task, zs, ys), vs, u), i), zs, ys, id, o, fs, hd, p, es, vs, bs, u, i, {==}, l, a, b), kept.all(rest, zs, ys, id, o, fs, hd, p, es, vs, bs, u, l, s, m))

# The job is gone
# ---------------

def Gone.at(+ids: Nats(), +had: Nats(), +id: Nat) -> Data:
  Gc.Alt(No(ids, id), S.Yes(S.Nats.has(had, id)))

def had.ne(q: Bool, +id: Nat, +i: Nat, +had: Nats(), e: {Nat.is_eq(id, i) == q : Bool}, n: No(had, i), x: Gc.Alt({q == False{} : Bool}, S.Yes(S.Nats.has(had, id)))) -> {q == False{} : Bool}:
  match q x:
    case False{} _:
      {==}
    case True{} Inl{a}:
      a
    case True{} Inr{a}:
      %n : {True{} == _ : Bool}
      %K.eq.nat(id, i, e) : {True{} == S.Nats.has(had, _) : Bool}
      Equal.sym(Bool, S.Nats.has(had, id), True{}, a)

def fresh.if(q: Bool, +i: Nat, +o: S.Offer, +rest: We.Names(), +id: Nat, +had: Nats(), e: {S.Nats.has(had, i) == q : Bool}, x: Gc.Alt({Nat.is_eq(id, i) == False{} : Bool}, S.Yes(S.Nats.has(had, id))), h: No(We.Named.ids(rest), id)) -> No(We.Named.ids(Bool.pick(We.Names(), q, rest, Con{S.Named{i, o}, rest})), id):
  match q:
    case True{}:
      h
    case False{}:
      F.no.join(Nat.is_eq(id, i), S.Nats.has(We.Named.ids(rest), id), had.ne(Nat.is_eq(id, i), id, i, had, {==}, e, x), h)

def gone.no(+i: Nat, +ids: Nats(), +had: Nats(), +id: Nat, h: K.P2({Nat.is_eq(id, i) == False{} : Bool}, No(ids, id))) -> Gc.And(Gc.Alt({Nat.is_eq(id, i) == False{} : Bool}, S.Yes(S.Nats.has(had, id))), Gone.at(ids, had, id)):
  (a, b) = h
  (Inl{a}, Inl{b})

def gone.one(+i: Nat, +ids: Nats(), +had: Nats(), +id: Nat, h: Gone.at(Con{i, ids}, had, id)) -> Gc.And(Gc.Alt({Nat.is_eq(id, i) == False{} : Bool}, S.Yes(S.Nats.has(had, id))), Gone.at(ids, had, id)):
  match h:
    case Inl{e}:
      gone.no(i, ids, had, id, F.or.no(Nat.is_eq(id, i), S.Nats.has(ids, id), e))
    case Inr{+e}:
      (Inr{e}, Inr{e})

def open.gone(+i: Nat, +o: S.Offer, +rest: List<&2, S.Entry>, +had: Nats(), +id: Nat, h: Gc.And(Gc.Alt({Nat.is_eq(id, i) == False{} : Bool}, S.Yes(S.Nats.has(had, id))), Gone.at(S.Entries.ids(rest), had, id)), next: Gone.at(S.Entries.ids(rest), had, id) -> No(We.Named.ids(We.Entries.free(rest, had)), id)) ->
  No(We.Named.ids(We.Entries.free(Con{S.Entry{i, o, S.Phase.open{}, Nil{}}, rest}, had)), id):
  (x, k) = h
  fresh.if(S.Nats.has(had, i), i, o, We.Entries.free(rest, had), id, had, {==}, x, next(k))

def entries.gone(es: List<&2, S.Entry>, +had: Nats(), +id: Nat, h: Gone.at(S.Entries.ids(es), had, id)) -> No(We.Named.ids(We.Entries.free(es, had)), id):
  match es:
    case Nil{}:
      {==}
    case Con{S.Entry{+i, +o, S.Phase.open{}, _}, +rest}:
      open.gone(i, o, rest, had, id, gone.one(i, S.Entries.ids(rest), had, id, h), k => entries.gone(rest, had, id, k))
    case Con{S.Entry{+i, _, S.Phase.given{}, _}, +rest}:
      entries.gone(rest, had, id, snd(Gc.Alt({Nat.is_eq(id, i) == False{} : Bool}, S.Yes(S.Nats.has(had, id))), Gone.at(S.Entries.ids(rest), had, id), gone.one(i, S.Entries.ids(rest), had, id, h)))
    case Con{S.Entry{+i, _, S.Phase.self{_}, _}, +rest}:
      entries.gone(rest, had, id, snd(Gc.Alt({Nat.is_eq(id, i) == False{} : Bool}, S.Yes(S.Nats.has(had, id))), Gone.at(S.Entries.ids(rest), had, id), gone.one(i, S.Entries.ids(rest), had, id, h)))
    case Con{S.Entry.closed{_, _}, +rest}:
      entries.gone(rest, had, id, h)

def gone.app.no(+xs: Nats(), +ys: Nats(), +had: Nats(), +id: Nat, h: K.P2(No(xs, id), No(ys, id))) -> Gc.And(Gone.at(xs, had, id), Gone.at(ys, had, id)):
  (a, b) = h
  (Inl{a}, Inl{b})

def gone.app(+xs: Nats(), +ys: Nats(), +had: Nats(), +id: Nat, h: Gone.at(On(xs, ys), had, id)) -> Gc.And(Gone.at(xs, had, id), Gone.at(ys, had, id)):
  match h:
    case Inl{e}:
      gone.app.no(xs, ys, had, id, F.no.on(xs, ys, id, e))
    case Inr{+e}:
      (Inr{e}, Inr{e})

def named.app(xs: We.Names(), +ys: We.Names()) -> {We.Named.ids(List.append(&2, S.Named, xs, ys)) == On(We.Named.ids(xs), We.Named.ids(ys)) : Nats()}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Named{+i, _}, +rest}:
      %named.app(rest, ys) : {Con{i, We.Named.ids(List.append(&2, S.Named, rest, ys))} == Con{i, _} : Nats()}
      {==}

def tasks.two(+es: List<&2, S.Entry>, +rest: Tasks(), +had: Nats(), +id: Nat, h: Gc.And(Gone.at(S.Entries.ids(es), had, id), Gone.at(S.Tasks.wants(rest), had, id)), next: Gone.at(S.Tasks.wants(rest), had, id) -> No(We.Named.ids(We.Tasks.free(rest, had)), id)) ->
  No(We.Named.ids(List.append(&2, S.Named, We.Entries.free(es, had), We.Tasks.free(rest, had))), id):
  (a, b) = h
  %Equal.sym(Nats(), We.Named.ids(List.append(&2, S.Named, We.Entries.free(es, had), We.Tasks.free(rest, had))), On(We.Named.ids(We.Entries.free(es, had)), We.Named.ids(We.Tasks.free(rest, had))), named.app(We.Entries.free(es, had), We.Tasks.free(rest, had))) : No(_, id)
  no.app(We.Named.ids(We.Entries.free(es, had)), We.Named.ids(We.Tasks.free(rest, had)), id, entries.gone(es, had, id, a), next(b))

def tasks.gone(ts: Tasks(), +had: Nats(), +id: Nat, h: Gone.at(S.Tasks.wants(ts), had, id)) -> No(We.Named.ids(We.Tasks.free(ts, had)), id):
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{_, _, +p, +es}, +rest}:
      +m = On(S.Entries.ids(es), S.Tasks.wants(rest))
      tasks.two(es, rest, had, id, gone.app(S.Entries.ids(es), S.Tasks.wants(rest), had, id, snd(Gone.at(S.Point.ids(p), had, id), Gone.at(m, had, id), gone.app(S.Point.ids(p), m, had, id, h))), k => tasks.gone(rest, had, id, k))

# the number id is wanted, and lost, or nobody wants it
def wanted(q: Bool, +ts: Tasks(), +vs: Nats(), +u: Mm.Buffers, +id: Nat, e: {S.Nats.has(S.Tasks.wants(ts), id) == q : Bool}, l: {We.Is.lost(u, id) == True{} : Bool}) -> Gone.at(S.Tasks.wants(ts), Had(ts, vs, u), id):
  match q:
    case True{}:
      Inr{T.has.right(S.Tasks.owns(ts), On(vs, We.Lost.of(S.Tasks.wants(ts), u)), id, T.has.right(vs, We.Lost.of(S.Tasks.wants(ts), u), id, lost.in(S.Tasks.wants(ts), u, id, l, e)))}
    case False{}:
      Inl{e}

# The steps
# ---------
# t: the program; xs and ys: the other tasks. r and q: the turns that the first lane has left in its call, before and after

def Bef(+t: S.Task, +xs: Tasks(), +w: S.Task, +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> S.All:
  S.All{Gu.Before(t, xs, w, ys), ss, ck}

def Aft(+t: S.Task, +xs: Tasks(), +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> S.All:
  S.All{Gu.Now(t, xs, ys), ss, ck}

def root(+t: S.Task, +rest: Tasks(), +more: Tasks(), +bl: S.Blocks(), +had: Nats(), +had1: Nats(), h: Kept(S.Tasks.wants(Con{t, rest}), had, had1)) -> We.Root.went(Con{t, more}, Con{t, rest}, bl, had, had1, 0n):
  match t:
    case S.Task{+own, +hd, +p, +es}:
      (Inl{{==}}, stays(own, hd, p, es, bl, had, had1, fst(Kept(S.Entries.ids(es), had, had1), Kept(S.Tasks.wants(rest), had, had1), parts(own, hd, p, es, rest, had, had1, h))))

def others(+t: S.Task, +rest: Tasks(), +bl: S.Blocks(), +ts: Tasks(), +xs: We.Names(), +had: Nats(), +had1: Nats(), i: Inc(rest, ts), h: Kept(S.Tasks.wants(Con{t, rest}), had, had1)) -> We.Jobs.went(rest, bl, ts, xs, had, had1):
  match t:
    case S.Task{+own, +hd, +p, +es}:
      jobs(rest, bl, ts, xs, had, had1, i, snd(Kept(S.Entries.ids(es), had, had1), Kept(S.Tasks.wants(rest), had, had1), parts(own, hd, p, es, rest, had, had1, h)))

# what the tasks did: nothing
def Same(+g: N.Prog, +a: S.All, +bs: Mm.Buffers, +b: S.All, +u: Mm.Buffers) -> Data:
  Gc.And(We.Root.went(N.All.tasks(a), N.All.tasks(b), N.Prog.blocks(g), We.Had(a, We.Lost(a, bs)), We.Had(b, We.Lost(b, u)), 0n),
    We.Jobs.went(S.Tasks.rest(N.All.tasks(b)), N.Prog.blocks(g), S.Tasks.rest(N.All.tasks(a)), We.Free(a, We.Lost(a, bs)), We.Had(a, We.Lost(a, bs)), We.Had(b, We.Lost(b, u))))

def same(+g: N.Prog, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers, +u: Mm.Buffers,
  l: {We.Is.lost(u, id) == True{} : Bool}, m: Marked(S.Tasks.wants(Gu.Now(t, xs, ys)), bs, u)) -> Same(g, Bef(t, xs, Gu.Work(id, o, fs, hd, p, es), ys, ss, ck), bs, Aft(t, xs, ys, ss, ck), u):
  +a = Bef(t, xs, Gu.Work(id, o, fs, hd, p, es), ys, ss, ck)
  +k = {kept.all(S.Tasks.wants(Gu.Now(t, xs, ys)), Con{t, xs}, ys, id, o, fs, hd, p, es, S.Said.ids(ss), bs, u, l, subs.all(S.Tasks.wants(Gu.Now(t, xs, ys))), m) :
    Kept(S.Tasks.wants(Gu.Now(t, xs, ys)), We.Had(a, We.Lost(a, bs)), We.Had(Aft(t, xs, ys, ss, ck), We.Lost(Aft(t, xs, ys, ss, ck), u)))}
  (root(t, List.append(&2, S.Task, xs, ys), Al.Tasks.at(xs, Gu.Work(id, o, fs, hd, p, es), ys), N.Prog.blocks(g), We.Had(a, We.Lost(a, bs)), We.Had(Aft(t, xs, ys, ss, ck), We.Lost(Aft(t, xs, ys, ss, ck), u)), k),
    others(t, List.append(&2, S.Task, xs, ys), N.Prog.blocks(g), Al.Tasks.at(xs, Gu.Work(id, o, fs, hd, p, es), ys), We.Free(a, We.Lost(a, bs)), We.Had(a, We.Lost(a, bs)), We.Had(Aft(t, xs, ys, ss, ck), We.Lost(Aft(t, xs, ys, ss, ck), u)), inc.at(xs, Gu.Work(id, o, fs, hd, p, es), ys), k))

def not.yes(b: Bool, h: S.Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# LEMMA: a job fell
def fell(+bl: S.Blocks(), +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers, +u: Mm.Buffers, l: {We.Is.lost(u, id) == True{} : Bool},
  k: Ll.Once(On(S.Tasks.owns(Al.Tasks.at(Con{t, xs}, Gu.Work(id, o, fs, hd, p, es), ys)), S.Said.ids(ss)))) -> We.Jobs.fell(bl, Bef(t, xs, Gu.Work(id, o, fs, hd, p, es), ys, ss, ck), We.Lost(Bef(t, xs, Gu.Work(id, o, fs, hd, p, es), ys, ss, ck), bs), Aft(t, xs, ys, ss, ck), We.Lost(Aft(t, xs, ys, ss, ck), u)):
  +a = Bef(t, xs, Gu.Work(id, o, fs, hd, p, es), ys, ss, ck)
  +ts = Gu.Now(t, xs, ys)
  +had = Had(ts, S.Said.ids(ss), u)
  Inl{(id, (Gu.owned(Con{t, xs}, id, o, fs, hd, p, es, ys, We.Named.ids(We.Free(a, We.Lost(a, bs)))),
    no.app(S.Tasks.owns(ts), We.Named.ids(We.Tasks.free(ts, had)), id, not.yes(S.Nats.has(S.Tasks.owns(ts), id), Gu.no.owner(Con{t, xs}, id, o, fs, hd, p, es, ys, S.Said.ids(ss), k)), tasks.gone(ts, had, id, wanted(S.Nats.has(S.Tasks.wants(ts), id), ts, S.Said.ids(ss), u, id, {==}, l)))))}

def other.of(+g: N.Prog, +a: S.All, +bs: Mm.Buffers, +b: S.All, +u: Mm.Buffers, +r: Nat, h: Same(g, a, bs, b, u), c: S.All.once(b), n: We.Other.went(N.Prog.two(g), 0n, a, r, bs, b, r, u)) ->
  Gc.And(We.Root.went(N.All.tasks(a), N.All.tasks(b), N.Prog.blocks(g), We.Had(a, We.Lost(a, bs)), We.Had(b, We.Lost(b, u)), 0n), Gc.And(Gc.And(S.All.once(b), We.Jobs.went(S.Tasks.rest(N.All.tasks(b)), N.Prog.blocks(g), S.Tasks.rest(N.All.tasks(a)), We.Free(a, We.Lost(a, bs)), We.Had(a, We.Lost(a, bs)), We.Had(b, We.Lost(b, u)))),
    We.Other.went(N.Prog.two(g), 0n, a, r, bs, b, r, u))):
  (x, y) = h
  (x, ((c, y), n))

# LEMMA: ANOTHER LANE THAN THE FIRST ONE gives its work back, and all that counts but the jobs is as before
def step.other(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: U32, +e: U32, +w: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers, +u: Mm.Buffers, +r: Nat,
  l: {We.Is.lost(u, id) == True{} : Bool}, m: Marked(S.Tasks.wants(Gu.Now(t, xs, ys)), bs, u), c: S.All.once(Aft(t, xs, ys, ss, ck)), n: We.Other.went(N.Prog.two(g), 0n, Bef(t, xs, Gu.Work(id, o, fs, hd, p, es), ys, ss, ck), r, bs, Aft(t, xs, ys, ss, ck), r, u)) ->
    We.Step(False{}, N.Turn{g, q, s, b, e, w}, Bef(t, xs, Gu.Work(id, o, fs, hd, p, es), ys, ss, ck), r, bs, Aft(t, xs, ys, ss, ck), r, u):
  other.of(g, Bef(t, xs, Gu.Work(id, o, fs, hd, p, es), ys, ss, ck), bs, Aft(t, xs, ys, ss, ck), u, r, same(g, t, xs, ys, id, o, fs, hd, p, es, ss, ck, bs, u, l, m), c, n)

def lex.self(xs: Nats(), -more: Data, h: more) -> We.Lex(xs, xs, more):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      Inr{({==}, lex.self(rest, more, h))}

def lex.same(+xs: Nats(), +ys: Nats(), -more: Data, +e: {xs == ys : Nats()}, h: more) -> We.Lex(xs, ys, more):
  %e : We.Lex(xs, _, more)
  lex.self(xs, more, h)

# as We.Step of a lane that makes progress
def Moves(+g: N.Prog, +s: Fl.Step, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers) -> Data:
  Gc.Alt(We.Back.went(N.Prog.blocks(g), s, N.Prog.two(g), a, bs, b, u), Hp.Ex(Nat, n => Gc.And(We.Root.went(N.All.tasks(a), N.All.tasks(b), N.Prog.blocks(g), We.Had(a, We.Lost(a, bs)), We.Had(b, We.Lost(b, u)), n),
    Gc.And(Gc.And(S.All.once(b), We.Jobs.went(S.Tasks.rest(N.All.tasks(b)), N.Prog.blocks(g), S.Tasks.rest(N.All.tasks(a)), We.Free(a, We.Lost(a, bs)), We.Had(a, We.Lost(a, bs)), We.Had(b, We.Lost(b, u)))), We.First.went(N.Prog.blocks(g), N.Prog.two(g), n, a, r, bs, b, q, u)))))

def Last(+bl: S.Blocks(), +two: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers) -> Data:
  Gc.Alt(We.Jobs.fell(bl, a, We.Lost(a, bs), b, We.Lost(b, u)), We.Lex(We.After(two, a, r, bs), We.After(two, b, q, u), We.No()))

def first.went(+bl: S.Blocks(), +two: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, f: We.Jobs.fell(bl, a, We.Lost(a, bs), b, We.Lost(b, u)), x: {We.Before(two, a, bs) == We.Before(two, b, u) : Nats()}, y: {We.Place(two, a, bs) == We.Place(two, b, u) : Nats()}) -> We.First.went(bl, two, 0n, a, r, bs, b, q, u):
  lex.same(We.Before(two, a, bs), We.Before(two, b, u), Gc.Alt(We.Ran(0n, a, b), We.Lex(We.Place(two, a, bs), We.Place(two, b, u), Last(bl, two, a, r, bs, b, q, u))), x, Inr{lex.same(We.Place(two, a, bs), We.Place(two, b, u), Last(bl, two, a, r, bs, b, q, u), y, Inl{f})})

def first.of(+g: N.Prog, +a: S.All, +bs: Mm.Buffers, +b: S.All, +u: Mm.Buffers, +r: Nat, +r1: Nat, +s: Fl.Step, h: Same(g, a, bs, b, u), c: S.All.once(b), f: We.Jobs.fell(N.Prog.blocks(g), a, We.Lost(a, bs), b, We.Lost(b, u)),
  +x: {We.Before(N.Prog.two(g), a, bs) == We.Before(N.Prog.two(g), b, u) : Nats()}, +y: {We.Place(N.Prog.two(g), a, bs) == We.Place(N.Prog.two(g), b, u) : Nats()}) -> Moves(g, s, a, r, bs, b, r1, u):
  (p, j) = h
  Inr{(0n, (p, ((c, j), first.went(N.Prog.blocks(g), N.Prog.two(g), a, r, bs, b, r1, u, f, x, y))))}

# LEMMA: THE FIRST LANE gives back the work that it did for others, with its own place parked: this is progress
def step.first(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: U32, +e: U32, +w: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers, +u: Mm.Buffers, +r: Nat, +r1: Nat,
  +l: {We.Is.lost(u, id) == True{} : Bool}, m: Marked(S.Tasks.wants(Gu.Now(t, xs, ys)), bs, u), k: Ll.Once(On(S.Tasks.owns(Al.Tasks.at(Con{t, xs}, Gu.Work(id, o, fs, hd, p, es), ys)), S.Said.ids(ss))), c: S.All.once(Aft(t, xs, ys, ss, ck)),
  +x: {We.Before(N.Prog.two(g), Bef(t, xs, Gu.Work(id, o, fs, hd, p, es), ys, ss, ck), bs) == We.Before(N.Prog.two(g), Aft(t, xs, ys, ss, ck), u) : Nats()}, +y: {We.Place(N.Prog.two(g), Bef(t, xs, Gu.Work(id, o, fs, hd, p, es), ys, ss, ck), bs) == We.Place(N.Prog.two(g), Aft(t, xs, ys, ss, ck), u) : Nats()}) ->
    We.Step(True{}, N.Turn{g, q, s, b, e, w}, Bef(t, xs, Gu.Work(id, o, fs, hd, p, es), ys, ss, ck), r, bs, Aft(t, xs, ys, ss, ck), r1, u):
  +a = Bef(t, xs, Gu.Work(id, o, fs, hd, p, es), ys, ss, ck)
  +z = Aft(t, xs, ys, ss, ck)
  first.of(g, a, bs, z, u, r, r1, s, same(g, t, xs, ys, id, o, fs, hd, p, es, ss, ck, bs, u, l, m), c, fell(N.Prog.blocks(g), t, xs, ys, id, o, fs, hd, p, es, ss, ck, bs, u, l, k), x, y)

# Their premises
# --------------

def got(-a: Type, -b: Data, h: a & b) -> b:
  (_, y) = h
  y

# LEMMA: no work is twice after it
def once.after(+bl: S.Blocks(), +s: Fl.Step, +t: S.Task, +xs: Tasks(), +w: S.Task, +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, h: S.All.fine(bl, s, Bef(t, xs, w, ys, ss, ck))) -> S.All.once(Aft(t, xs, ys, ss, ck)):
  got(S.All.fine(bl, s, Aft(t, xs, ys, ss, ck)), S.All.once(Aft(t, xs, ys, ss, ck)), Op.once.of(Aft(t, xs, ys, ss, ck), bl, s, Am.drop()(bl)(s)(t)(xs)(w)(ys)(ss)(ck)(h)))

# what the number reads of the buffers: links of the first lane, how large two buffers are, and the pages that it knows of
def Link.same(+two: Nat, +bs: Mm.Buffers, +u: Mm.Buffers, +i: U32) -> Data:
  {S.Link(bs, two, i) == S.Link(u, two, i) : Maybe<&2, U32>}

def Quiet(+two: Nat, +bs: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Link.same(two, bs, u, G.At.mode()), Gc.And(Link.same(two, bs, u, G.At.class()), Gc.And(Link.same(two, bs, u, G.At.less()), Gc.And(Link.same(two, bs, u, G.At.last()), Gc.And(Link.same(two, bs, u, G.At.short()), Link.same(two, bs, u, G.At.idle())))))),
    Gc.And({Me.Read(bs, 0, G.Pages.all()) == Me.Read(u, 0, G.Pages.all()) : Maybe<&2, U32>}, Gc.And({W.Size(bs, 1) == W.Size(u, 1) : Maybe<&2, U32>}, {W.Size(bs, 2) == W.Size(u, 2) : Maybe<&2, U32>})))

def Num(+m: Maybe<&2, U32>) -> Nat:
  U32.to_nat(Maybe.default(&2, U32, m, 0))

def room.same(+bs: Mm.Buffers, +u: Mm.Buffers, +b: U32, h: {W.Size(bs, b) == W.Size(u, b) : Maybe<&2, U32>}) -> {We.Room(bs, b) == We.Room(u, b) : Nat}:
  %h : {We.Room(bs, b) == Nat.sub(Nat.mul(N.Pages.most(), 16384n), U32.to_nat(Maybe.default(&2, U32, _, 0))) : Nat}
  {==}

def pages.same(+bs: Mm.Buffers, +u: Mm.Buffers, h: {Me.Read(bs, 0, G.Pages.all()) == Me.Read(u, 0, G.Pages.all()) : Maybe<&2, U32>}) -> {We.Pages(bs) == We.Pages(u) : Nat}:
  Equal.cong(Maybe<&2, U32>, Nat, m => Num(m), Me.Read(bs, 0, G.Pages.all()), Me.Read(u, 0, G.Pages.all()), h)

def at.same(+two: Nat, +bs: Mm.Buffers, +u: Mm.Buffers, +i: U32, h: Link.same(two, bs, u, i)) -> {We.At(two, bs, i) == We.At(two, u, i) : Nat}:
  Equal.cong(Maybe<&2, U32>, Nat, m => Num(m), S.Link(bs, two, i), S.Link(u, two, i), h)

def list.same(+x0: Nat, +a: Nat, +a1: Nat, +b: Nat, +b1: Nat, +c: Nat, +c1: Nat, +d: Nat, +d1: Nat, +e: Nat, +e1: Nat, +f: Nat, +f1: Nat, ha: {a == a1 : Nat}, hb: {b == b1 : Nat}, hc: {c == c1 : Nat}, hd: {d == d1 : Nat}, he: {e == e1 : Nat}, hf: {f == f1 : Nat}) ->
  {[x0, a, b, c, d, e, f] == [x0, a1, b1, c1, d1, e1, f1] : Nats()}:
  %ha : {[x0, a, b, c, d, e, f] == [x0, _, b1, c1, d1, e1, f1] : Nats()}
  %hb : {[x0, a, b, c, d, e, f] == [x0, a, _, c1, d1, e1, f1] : Nats()}
  %hc : {[x0, a, b, c, d, e, f] == [x0, a, b, _, d1, e1, f1] : Nats()}
  %hd : {[x0, a, b, c, d, e, f] == [x0, a, b, c, _, e1, f1] : Nats()}
  %he : {[x0, a, b, c, d, e, f] == [x0, a, b, c, d, _, f1] : Nats()}
  %hf : {[x0, a, b, c, d, e, f] == [x0, a, b, c, d, e, _] : Nats()}
  {==}

def less.same(+n: Nat, +x: Nat, +y: Nat, h: {x == y : Nat}) -> {Nat.sub(n, x) == Nat.sub(n, y) : Nat}:
  Equal.cong(Nat, Nat, z => Nat.sub(n, z), x, y, h)

def off.same(+x: Nat, +y: Nat, h: {x == y : Nat}) -> {Bool.pick(Nat, Nat.is_eq(x, U32.to_nat(G.Mode.off())), 0n, 1n) == Bool.pick(Nat, Nat.is_eq(y, U32.to_nat(G.Mode.off())), 0n, 1n) : Nat}:
  Equal.cong(Nat, Nat, z => Bool.pick(Nat, Nat.is_eq(z, U32.to_nat(G.Mode.off())), 0n, 1n), x, y, h)

def again.same(ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +zs: Tasks(), +ys: Tasks(), +ss: List<&2, S.Said>, +off: Bool) ->
  {We.Again(S.All{Con{S.Task{own, hd, p, es}, zs}, ss, ck}, off) == We.Again(S.All{Con{S.Task{own, hd, p, es}, ys}, ss, ck}, off) : Nat}:
  match ck:
    case Some{_}:
      {==}
    case None{}:
      {==}

# LEMMA: the program and the memory have the same numbers
def before.same(+two: Nat, +t: S.Task, +xs: Tasks(), +w: S.Task, +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers, +u: Mm.Buffers, h: Quiet(two, bs, u)) -> {We.Before(two, Bef(t, xs, w, ys, ss, ck), bs) == We.Before(two, Aft(t, xs, ys, ss, ck), u) : Nats()}:
  match t h:
    case S.Task{+own, +hd, +p, +es} Tuple{Tuple{+a, Tuple{+b, Tuple{+c, _}}}, Tuple{+d, Tuple{+e, +f}}}:
      +o = U32.to_nat(G.Mode.off())
      +m = N.Pages.most()
      +x = We.At(two, bs, G.At.mode())
      +x1 = We.At(two, u, G.At.mode())
      +y = We.At(two, bs, G.At.class())
      +y1 = We.At(two, u, G.At.class())
      +z = We.At(two, bs, G.At.less())
      +z1 = We.At(two, u, G.At.less())
      +l = We.Before(two, Bef(S.Task{own, hd, p, es}, xs, w, ys, ss, ck), bs)
      +vs = {[We.Point.live(p), Bool.pick(Nat, Nat.is_eq(x1, o), 0n, 1n), We.Room(u, 1), We.Room(u, 2), Nat.sub(m, We.Pages(u)), Nat.sub(3n, y1), Nat.sub(6n, z1)] : Nats()}
      %at.same(two, bs, u, G.At.mode(), a) : {l == Con{We.Again(Aft(S.Task{own, hd, p, es}, xs, ys, ss, ck), Nat.is_eq(_, o)), vs} : Nats()}
      %again.same(ck, own, hd, p, es, Al.Tasks.at(xs, w, ys), List.append(&2, S.Task, xs, ys), ss, Nat.is_eq(x, o)) : {l == Con{_, vs} : Nats()}
      Equal.cong(Nats(), Nats(), q => Con{We.Again(Bef(S.Task{own, hd, p, es}, xs, w, ys, ss, ck), Nat.is_eq(x, o)), q}, [We.Point.live(p), Bool.pick(Nat, Nat.is_eq(x, o), 0n, 1n), We.Room(bs, 1), We.Room(bs, 2), Nat.sub(m, We.Pages(bs)), Nat.sub(3n, y), Nat.sub(6n, z)], vs,
        list.same(We.Point.live(p), Bool.pick(Nat, Nat.is_eq(x, o), 0n, 1n), Bool.pick(Nat, Nat.is_eq(x1, o), 0n, 1n), We.Room(bs, 1), We.Room(u, 1), We.Room(bs, 2), We.Room(u, 2), Nat.sub(m, We.Pages(bs)), Nat.sub(m, We.Pages(u)), Nat.sub(3n, y), Nat.sub(3n, y1), Nat.sub(6n, z), Nat.sub(6n, z1),
        off.same(x, x1, at.same(two, bs, u, G.At.mode(), a)), room.same(bs, u, 1, e), room.same(bs, u, 2, f), less.same(m, We.Pages(bs), We.Pages(u), pages.same(bs, u, d)), less.same(3n, y, y1, at.same(two, bs, u, G.At.class(), b)), less.same(6n, z, z1, at.same(two, bs, u, G.At.less(), c))))

# LEMMA
def place.same(+two: Nat, +t: S.Task, +xs: Tasks(), +w: S.Task, +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers, +u: Mm.Buffers, h: Quiet(two, bs, u)) -> {We.Place(two, Bef(t, xs, w, ys, ss, ck), bs) == We.Place(two, Aft(t, xs, ys, ss, ck), u) : Nats()}:
  match t h:
    case S.Task{+own, +hd, +p, +es} Tuple{Tuple{+a, Tuple{_, Tuple{_, Tuple{+b, Tuple{+c, _}}}}}, _}:
      +l = We.Place(two, Bef(S.Task{own, hd, p, es}, xs, w, ys, ss, ck), bs)
      %a : {l == [We.Mode(We.At.is(two, u, G.At.last(), 2), Num(_)), Nat.sub(3n, We.At(two, u, G.At.short())), We.Point.parked(p)] : Nats()}
      %b : {l == [We.Mode(Nat.is_eq(Num(_), 2n), We.At(two, bs, G.At.mode())), Nat.sub(3n, We.At(two, u, G.At.short())), We.Point.parked(p)] : Nats()}
      %c : {l == [We.Mode(We.At.is(two, bs, G.At.last(), 2), We.At(two, bs, G.At.mode())), Nat.sub(3n, Num(_)), We.Point.parked(p)] : Nats()}
      {==}

def Task.hand(w: S.Task) -> S.Hand:
  match w:
    case S.Task{_, h, _, _}:
      h

def hands.top(w: S.Task, +ys: Tasks(), +idle: Nat, h: {We.Is.first(Task.hand(w)) == False{} : Bool}) -> {We.Hands(Con{w, ys}, idle) == We.Hands(ys, idle) : Nat}:
  match w:
    case S.Task{_, +hd, +p, _}:
      %Equal.sym(Bool, We.Is.first(hd), False{}, h) : {Bool.pick(Nat, _, We.Hand.number(hd, We.Point.is_new(p)), We.Hands(ys, idle)) == We.Hands(ys, idle) : Nat}
      {==}

# the first lane does the same work for others as before, when the task that goes was of another lane
def hands(xs: Tasks(), +w: S.Task, +ys: Tasks(), +idle: Nat, +h: {We.Is.first(Task.hand(w)) == False{} : Bool}) -> {We.Hands(Al.Tasks.at(xs, w, ys), idle) == We.Hands(List.append(&2, S.Task, xs, ys), idle) : Nat}:
  match xs:
    case Nil{}:
      hands.top(w, ys, idle, h)
    case Con{S.Task{_, +hd, +p, _}, +rest}:
      %hands(rest, w, ys, idle, h) : {Bool.pick(Nat, We.Is.first(hd), We.Hand.number(hd, We.Point.is_new(p)), We.Hands(Al.Tasks.at(rest, w, ys), idle)) == Bool.pick(Nat, We.Is.first(hd), We.Hand.number(hd, We.Point.is_new(p)), _) : Nat}
      {==}

def passes.top(w: S.Task, +ys: Tasks(), h: {We.Is.first(Task.hand(w)) == False{} : Bool}) -> {We.Passes(Con{w, ys}) == We.Passes(ys) : Nat}:
  match w:
    case S.Task{_, +hd, +p, _}:
      %Equal.sym(Bool, We.Is.first(hd), False{}, h) : {Bool.pick(Nat, _, We.Point.passes(p), We.Passes(ys)) == We.Passes(ys) : Nat}
      {==}

# and it is at the same call
def passes(xs: Tasks(), +w: S.Task, +ys: Tasks(), +h: {We.Is.first(Task.hand(w)) == False{} : Bool}) -> {We.Passes(Al.Tasks.at(xs, w, ys)) == We.Passes(List.append(&2, S.Task, xs, ys)) : Nat}:
  match xs:
    case Nil{}:
      passes.top(w, ys, h)
    case Con{S.Task{_, +hd, +p, _}, +rest}:
      %passes(rest, w, ys, h) : {Bool.pick(Nat, We.Is.first(hd), We.Point.passes(p), We.Passes(Al.Tasks.at(rest, w, ys))) == Bool.pick(Nat, We.Is.first(hd), We.Point.passes(p), _) : Nat}
      {==}

# LEMMA
def after.same(+two: Nat, +t: S.Task, +xs: Tasks(), +w: S.Task, +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers, +u: Mm.Buffers, +r: Nat, +f: {We.Is.first(Task.hand(w)) == False{} : Bool}, h: Quiet(two, bs, u)) -> {We.After(two, Bef(t, xs, w, ys, ss, ck), r, bs) == We.After(two, Aft(t, xs, ys, ss, ck), r, u) : Nats()}:
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +a}}}}}, _}:
      +l = We.After(two, Bef(t, xs, w, ys, ss, ck), r, bs)
      %a : {l == [We.Hands(List.append(&2, S.Task, xs, ys), Num(_)), We.Passes(Con{t, List.append(&2, S.Task, xs, ys)}), r] : Nats()}
      %hands(xs, w, ys, We.At(two, bs, G.At.idle()), f) : {l == [_, We.Passes(Con{t, List.append(&2, S.Task, xs, ys)}), r] : Nats()}
      %passes(Con{t, xs}, w, ys, f) : {l == [We.Hands(Al.Tasks.at(xs, w, ys), We.At(two, bs, G.At.idle())), _, r] : Nats()}
      {==}

# LEMMA: so another lane adds nothing
def other.went(+two: Nat, +t: S.Task, +xs: Tasks(), +w: S.Task, +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers, +u: Mm.Buffers, +r: Nat, +f: {We.Is.first(Task.hand(w)) == False{} : Bool}, +h: Quiet(two, bs, u)) -> We.Other.went(two, 0n, Bef(t, xs, w, ys, ss, ck), r, bs, Aft(t, xs, ys, ss, ck), r, u):
  ({==}, (before.same(two, t, xs, w, ys, ss, ck, bs, u, h), (place.same(two, t, xs, w, ys, ss, ck, bs, u, h), after.same(two, t, xs, w, ys, ss, ck, bs, u, r, f, h))))
