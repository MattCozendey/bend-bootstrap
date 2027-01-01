# Steps of Went, from one task that changed
# =========================================
#
# For the owners of Lane.law. A lane changes one task, and the others stay. FACT changed: the task t between xs and ys became u. FACT gone: it is there no more (its work has a value, or is lost). FACT taken: a new task is there, for
# an offer that was free. Each gives W.Jobs.went. Grown: who had an offer has it still, or it has a value or is lost. FACT quiet, forth: so a Step.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_table.bend as T
import ./lanes_went.bend as W

def Ids() -> Data:
  T.Ids()

def Cat(+xs: W.Tasks(), +ys: W.Tasks()) -> W.Tasks():
  List.append(&2, S.Task, xs, ys)

# each number of xs is one of ys
def Grown(xs: Ids(), +ys: Ids()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Gc.And({S.Nats.has(ys, x) == True{} : Bool}, Grown(rest, ys))

def grown.if(e: Bool, +rest: Ids(), +ys: Ids(), +i: Nat, +x: Nat, z: {Nat.is_eq(i, x) == e : Bool}, a: {S.Nats.has(ys, x) == True{} : Bool}, q: {Bool.or(e, S.Nats.has(rest, i)) == True{} : Bool}, f: {S.Nats.has(rest, i) == True{} : Bool} -> {S.Nats.has(ys, i) == True{} : Bool}) ->
  {S.Nats.has(ys, i) == True{} : Bool}:
  match e:
    case True{}:
      %Equal.sym(Nat, i, x, K.eq.nat(i, x, z)) : {S.Nats.has(ys, _) == True{} : Bool}
      a
    case False{}:
      f(q)

def grown.at(xs: Ids(), +ys: Ids(), +i: Nat, h: Grown(xs, ys), q: {S.Nats.has(xs, i) == True{} : Bool}) -> {S.Nats.has(ys, i) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.ff({S.Nats.has(ys, i) == True{} : Bool}, q)
    case Con{+x, +rest}:
      (+a, +b) = h
      grown.if(Nat.is_eq(i, x), rest, ys, i, x, {==}, a, q, r => grown.at(rest, ys, i, b, r))

# A task that stays
# -----------------

def in.up(+xs: W.Names(), ys: W.Names(), +y: S.Named, h: W.All.in(ys, xs)) -> W.All.in(ys, Con{y, xs}):
  match ys:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (a, b) = h
      (Inr{a}, in.up(xs, rest, y, b))

# b, c: whether the offer is taken before and now
def free.con(b: Bool, c: Bool, +xs: W.Names(), +ys: W.Names(), +y: S.Named, f: {b == True{} : Bool} -> {c == True{} : Bool}, h: W.All.in(ys, xs)) -> W.All.in(Bool.pick(W.Names(), c, ys, Con{y, ys}), Bool.pick(W.Names(), b, xs, Con{y, xs})):
  match b c:
    case True{} True{}:
      h
    case True{} False{}:
      K.ff(W.All.in(Con{y, ys}, xs), f({==}))
    case False{} True{}:
      in.up(xs, ys, y, h)
    case False{} False{}:
      (Inl{{==}}, in.up(xs, ys, y, h))

def entries.free(es: List<&2, S.Entry>, +had: Ids(), +had1: Ids(), +g: Grown(had, had1)) -> W.All.in(W.Entries.free(es, had1), W.Entries.free(es, had)):
  match es:
    case Nil{}:
      Unit{}
    case Con{S.Entry{+id, +o, S.Phase.open{}, +fs}, +rest}:
      free.con(S.Nats.has(had, id), S.Nats.has(had1, id), W.Entries.free(rest, had), W.Entries.free(rest, had1), S.Named{id, o}, q => grown.at(had, had1, id, g, q), entries.free(rest, had, had1, g))
    case Con{S.Entry{+id, +o, S.Phase.given{}, +fs}, +rest}:
      entries.free(rest, had, had1, g)
    case Con{S.Entry{+id, +o, S.Phase.self{+r}, +fs}, +rest}:
      entries.free(rest, had, had1, g)
    case Con{S.Entry.closed{+f, +fs}, +rest}:
      entries.free(rest, had, had1, g)

def point.stays(own: Maybe<&2, S.Own>, +bl: S.Blocks(), +p: S.Point) -> W.Point.went(own, bl, p, p, 0n):
  match own:
    case None{}:
      {==}
    case Some{S.Own{+id, +o, +fs}}:
      Inl{({==}, Inl{{==}})}

# FACT: with no step, and nobody lost an offer
def stays(u: S.Task, +bl: S.Blocks(), +had: Ids(), +had1: Ids(), +g: Grown(had, had1)) -> W.Task.went(bl, had, had1, u, u, 0n):
  match u:
    case S.Task{+own, +h, +p, +es}:
      ({==}, (point.stays(own, bl, p), Inr{({==}, Inl{(K.le.refl(W.Point.passes(p)), entries.free(es, had, had1, g))})}))

# The other tasks
# ---------------

def Comes(+bl: S.Blocks(), +ts: W.Tasks(), +xs: W.Names(), +had: Ids(), +had1: Ids(), +u: S.Task) -> Data:
  Hp.Ex(S.Task, t => Hp.Ex(Nat, n => Gc.And(Gc.Alt(W.Task.in(ts, t), W.Task.fresh(xs, t)), W.Task.went(bl, had, had1, t, u, n))))

# each task of us is one of ts
def Among(us: W.Tasks(), +ts: W.Tasks()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{u, rest}:
      Gc.And(W.Task.in(ts, u), Among(rest, ts))

def task.right(xs: W.Tasks(), +ys: W.Tasks(), +t: S.Task, h: W.Task.in(ys, t)) -> W.Task.in(Cat(xs, ys), t):
  match xs:
    case Nil{}:
      h
    case Con{_, +r}:
      Inr{task.right(r, ys, t, h)}

def among.up(us: W.Tasks(), +ts: W.Tasks(), +t: S.Task, h: Among(us, ts)) -> Among(us, Con{t, ts}):
  match us:
    case Nil{}:
      Unit{}
    case Con{+u, +r}:
      (a, b) = h
      (Inr{a}, among.up(r, ts, t, b))

def among.all(ts: W.Tasks()) -> Among(ts, ts):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +r}:
      (Inl{{==}}, among.up(r, r, t, among.all(r)))

def among.right(us: W.Tasks(), +xs: W.Tasks(), +ts: W.Tasks(), h: Among(us, ts)) -> Among(us, Cat(xs, ts)):
  match us:
    case Nil{}:
      Unit{}
    case Con{+u, +r}:
      (a, b) = h
      (task.right(xs, ts, u, a), among.right(r, xs, ts, b))

def among.left(us: W.Tasks(), +ts: W.Tasks()) -> Among(us, Cat(us, ts)):
  match us:
    case Nil{}:
      Unit{}
    case Con{+u, +r}:
      (Inl{{==}}, among.up(r, Cat(r, ts), u, among.left(r, ts)))

# FACT: tasks that all stay
def stay(us: W.Tasks(), +bl: S.Blocks(), +ts: W.Tasks(), +xs: W.Names(), +had: Ids(), +had1: Ids(), h: Among(us, ts), +g: Grown(had, had1)) -> W.Jobs.went(us, bl, ts, xs, had, had1):
  match us:
    case Nil{}:
      Unit{}
    case Con{+u, +r}:
      (a, b) = h
      ((u, (0n, (Inl{a}, stays(u, bl, had, had1, g)))), stay(r, bl, ts, xs, had, had1, b, g))

def jobs.on(us: W.Tasks(), +vs: W.Tasks(), +bl: S.Blocks(), +ts: W.Tasks(), +xs: W.Names(), +had: Ids(), +had1: Ids(), h: W.Jobs.went(us, bl, ts, xs, had, had1), k: W.Jobs.went(vs, bl, ts, xs, had, had1)) -> W.Jobs.went(Cat(us, vs), bl, ts, xs, had, had1):
  match us:
    case Nil{}:
      k
    case Con{+u, +r}:
      (a, b) = h
      (a, jobs.on(r, vs, bl, ts, xs, had, had1, b, k))

# FACT: the task t became u in n steps
def changed(+us: W.Tasks(), +t: S.Task, +u: S.Task, +vs: W.Tasks(), +n: Nat, +bl: S.Blocks(), +xs: W.Names(), +had: Ids(), +had1: Ids(), w: W.Task.went(bl, had, had1, t, u, n), +g: Grown(had, had1)) ->
  W.Jobs.went(Cat(us, Con{u, vs}), bl, Cat(us, Con{t, vs}), xs, had, had1):
  jobs.on(us, Con{u, vs}, bl, Cat(us, Con{t, vs}), xs, had, had1, stay(us, bl, Cat(us, Con{t, vs}), xs, had, had1, among.left(us, Con{t, vs}), g),
    ((t, (n, (Inl{task.right(us, Con{t, vs}, t, Inl{{==}})}, w))), stay(vs, bl, Cat(us, Con{t, vs}), xs, had, had1, among.right(vs, us, Con{t, vs}, among.up(vs, vs, t, among.all(vs))), g)))

# FACT: the task t is there no more
def gone(+us: W.Tasks(), +t: S.Task, +vs: W.Tasks(), +bl: S.Blocks(), +xs: W.Names(), +had: Ids(), +had1: Ids(), +g: Grown(had, had1)) -> W.Jobs.went(Cat(us, vs), bl, Cat(us, Con{t, vs}), xs, had, had1):
  jobs.on(us, vs, bl, Cat(us, Con{t, vs}), xs, had, had1, stay(us, bl, Cat(us, Con{t, vs}), xs, had, had1, among.left(us, Con{t, vs}), g), stay(vs, bl, Cat(us, Con{t, vs}), xs, had, had1, among.right(vs, us, Con{t, vs}, among.up(vs, vs, t, among.all(vs))), g))

# FACT: a lane l takes the free offer id
def taken(+ts: W.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +bl: S.Blocks(), +xs: W.Names(), +had: Ids(), +had1: Ids(), i: W.In(xs, S.Named{id, o}), +g: Grown(had, had1)) -> W.Jobs.went(Con{S.Task.new(id, o, fs, l), ts}, bl, ts, xs, had, had1):
  ((S.Task.new(id, o, fs, l), (0n, (Inr{(id, (o, (fs, (l, (i, {==})))))}, stays(S.Task.new(id, o, fs, l), bl, had, had1, g)))), stay(ts, bl, ts, xs, had, had1, among.all(ts), g))

# The step
# --------

# the program did not move, and has the same offers
def Same.root(ts: W.Tasks(), us: W.Tasks()) -> Data:
  match ts us:
    case Con{+t, _} Con{+u, _}:
      {t == u : S.Task}
    case _ _:
      W.No()

def root.stays(ts: W.Tasks(), us: W.Tasks(), +bl: S.Blocks(), +had: Ids(), +had1: Ids(), h: Same.root(ts, us), +g: Grown(had, had1)) -> W.Root.went(ts, us, bl, had, had1, 0n):
  match ts us:
    case Con{+t, +r} Con{+u, +q}:
      %h : W.Root.went(Con{t, r}, Con{_, q}, bl, had, had1, 0n)
      (Inl{{==}}, stays(t, bl, had, had1, g))
    case Nil{} +us0:
      K.ff(W.Root.went(Nil{}, us0, bl, had, had1, 0n), h)
    case Con{+t, +r} Nil{}:
      K.ff(W.Root.went(Con{t, r}, Nil{}, bl, had, had1, 0n), h)

def Jobs(+bl: S.Blocks(), +a: S.All, +bs: Mm.Buffers, +b: S.All, +u: Mm.Buffers) -> Data:
  W.Jobs.went(S.Tasks.rest(N.All.tasks(b)), bl, S.Tasks.rest(N.All.tasks(a)), W.Free(a, W.Lost(a, bs)), W.Had(a, W.Lost(a, bs)), W.Had(b, W.Lost(b, u)))

# FACT: a lane that is not the first one
def quiet(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +l: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +u: Mm.Buffers, h: Same.root(N.All.tasks(a), N.All.tasks(b)), +gr: Grown(W.Had(a, W.Lost(a, bs)), W.Had(b, W.Lost(b, u))), o: S.All.once(b),
  j: Jobs(N.Prog.blocks(g), a, bs, b, u), pb: {W.Before(N.Prog.two(g), a, bs) == W.Before(N.Prog.two(g), b, u) : W.Nats()}, pp: {W.Place(N.Prog.two(g), a, bs) == W.Place(N.Prog.two(g), b, u) : W.Nats()}, pa: {W.After(N.Prog.two(g), a, r, bs) == W.After(N.Prog.two(g), b, r, u) : W.Nats()}) ->
  W.Went(N.Turn{g, x, s, r0, e, w}, 1n+l, a, r, bs, b, r, u):
  W.one(False{}, N.Turn{g, x, s, r0, e, w}, a, r, bs, b, r, u, (root.stays(N.All.tasks(a), N.All.tasks(b), N.Prog.blocks(g), W.Had(a, W.Lost(a, bs)), W.Had(b, W.Lost(b, u)), h, gr), ((o, j), ({==}, (pb, (pp, pa))))))

# FACT: the first lane, where First.went says what moved
def forth(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +n: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, h: W.Root.went(N.All.tasks(a), N.All.tasks(b), N.Prog.blocks(g), W.Had(a, W.Lost(a, bs)), W.Had(b, W.Lost(b, u)), n), o: S.All.once(b),
  j: Jobs(N.Prog.blocks(g), a, bs, b, u), f: W.First.went(N.Prog.blocks(g), N.Prog.two(g), n, a, r, bs, b, q, u)) -> W.Went(N.Turn{g, x, s, r0, e, w}, 0n, a, r, bs, b, q, u):
  W.one(True{}, N.Turn{g, x, s, r0, e, w}, a, r, bs, b, q, u, Inr{(n, (h, ((o, j), f)))})
