# The table of the jobs after a step of a lane
# ============================================
#
# For the progress of the lanes (handover/progress.txt, part Work). FACT fold: the tasks us come from the tasks ts and the free offers xs, as W.Jobs.went says. t0 has a row for each of those, and then there is a table for the tasks us
# and their offers that weighs no more, and less when a job did a step. The numbers of us (in had0) are different ones, so no row is used two times.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/proofs/left.bend as L
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_state.bend as S
import ./lanes_table.bend as T
import ./lanes_went.bend as W
import ./lanes_costs.bend as C

def Ids() -> Data:
  T.Ids()

def Cat(+xs: Ids(), +ys: Ids()) -> Ids():
  List.append(&2, Nat, xs, ys)

# Numbers that are not there
# --------------------------

def or.no(a: Bool, +b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a:
    case True{}:
      K.ft(K.P2({True{} == False{} : Bool}, {b == False{} : Bool}), h)
    case False{}:
      ({==}, h)

def and.yes(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> K.P2({a == True{} : Bool}, {b == True{} : Bool}):
  match a:
    case True{}:
      ({==}, h)
    case False{}:
      K.ff(K.P2({False{} == True{} : Bool}, {b == True{} : Bool}), h)

def not.yes(a: Bool, h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def no.on(+xs: Ids(), +ys: Ids(), +i: Nat, h: T.No(Cat(xs, ys), i)) -> K.P2(T.No(xs, i), T.No(ys, i)):
  or.no(S.Nats.has(xs, i), S.Nats.has(ys, i), (%T.has.on(xs, ys, i) : {_ == False{} : Bool}; h))

def no.join(a: Bool, -b: Bool, x: {a == False{} : Bool}, y: {b == False{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  match a:
    case True{}:
      K.ft({True{} == False{} : Bool}, x)
    case False{}:
      y

def eq.back(a: Nat, b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      eq.back(p, q)

def Apart(+pre: Ids(), +i: Nat, +post: Ids()) -> Data:
  K.P2(T.No(pre, i), T.No(post, i))

def apart.up(+x: Nat, +r: Ids(), +i: Nat, +post: Ids(), n: K.P2(T.No(r, x), T.No(Con{i, post}, x)), h: Apart(r, i, post)) -> Apart(Con{x, r}, i, post):
  (_, b) = n
  (c, d) = h
  (no.join(Nat.is_eq(i, x), S.Nats.has(r, i), (%eq.back(x, i) : {_ == False{} : Bool}; K.p2.fst({Nat.is_eq(x, i) == False{} : Bool}, T.No(post, x), or.no(Nat.is_eq(x, i), S.Nats.has(post, x), b))), c), d)

def once.con.of(+x: Nat, +r: Ids(), h: K.P2({Bool.not(S.Nats.has(r, x)) == True{} : Bool}, {S.Nats.once(r) == True{} : Bool})) -> K.P2(T.No(r, x), {S.Nats.once(r) == True{} : Bool}):
  (a, b) = h
  (not.yes(S.Nats.has(r, x), a), b)

def once.con(+x: Nat, +r: Ids(), h: {S.Nats.once(Con{x, r}) == True{} : Bool}) -> K.P2(T.No(r, x), {S.Nats.once(r) == True{} : Bool}):
  once.con.of(x, r, and.yes(Bool.not(S.Nats.has(r, x)), S.Nats.once(r), h))

def once.apart.con(+x: Nat, +r: Ids(), +i: Nat, +post: Ids(), h: K.P2(T.No(Cat(r, Con{i, post}), x), {S.Nats.once(Cat(r, Con{i, post})) == True{} : Bool}), ih: {S.Nats.once(Cat(r, Con{i, post})) == True{} : Bool} -> Apart(r, i, post)) -> Apart(Con{x, r}, i, post):
  (a, b) = h
  apart.up(x, r, i, post, no.on(r, Con{i, post}, x, a), ih(b))

# a number of a list with no number two times is neither before nor behind its place
def once.apart(pre: Ids(), +i: Nat, +post: Ids(), h: {S.Nats.once(Cat(pre, Con{i, post})) == True{} : Bool}) -> Apart(pre, i, post):
  match pre:
    case Nil{}:
      ({==}, K.p2.fst(T.No(post, i), {S.Nats.once(post) == True{} : Bool}, once.con(i, post, h)))
    case Con{+x, +r}:
      once.apart.con(x, r, i, post, once.con(x, Cat(r, Con{i, post}), h), g => once.apart(r, i, post, g))

def cat.assoc(xs: Ids(), +ys: Ids(), +zs: Ids()) -> {Cat(Cat(xs, ys), zs) == Cat(xs, Cat(ys, zs)) : Ids()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(Ids(), Ids(), l => Con{x, l}, Cat(Cat(r, ys), zs), Cat(r, Cat(ys, zs)), cat.assoc(r, ys, zs))

# Offers in a table
# -----------------

# none of these offers has a number of ids
def Frees(xs: W.Names(), +ids: Ids()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{S.Named{i, _}, rest}:
      K.P2(T.No(ids, i), Frees(rest, ids))

def free.if(b: Bool, +xs: W.Names(), +had: Ids(), +id: Nat, +o: S.Offer, q: {S.Nats.has(had, id) == b : Bool}, h: Frees(xs, had)) -> Frees(Bool.pick(W.Names(), b, xs, Con{S.Named{id, o}, xs}), had):
  match b:
    case True{}:
      h
    case False{}:
      (q, h)

def entries.frees(es: List<&2, S.Entry>, +had: Ids()) -> Frees(W.Entries.free(es, had), had):
  match es:
    case Nil{}:
      Unit{}
    case Con{S.Entry{+id, +o, S.Phase.open{}, +fs}, +rest}:
      free.if(S.Nats.has(had, id), W.Entries.free(rest, had), had, id, o, {==}, entries.frees(rest, had))
    case Con{S.Entry{+id, +o, S.Phase.given{}, +fs}, +rest}:
      entries.frees(rest, had)
    case Con{S.Entry{+id, +o, S.Phase.self{+r}, +fs}, +rest}:
      entries.frees(rest, had)
    case Con{S.Entry.closed{+f, +fs}, +rest}:
      entries.frees(rest, had)

def task.frees(u: S.Task, +had: Ids()) -> Frees(W.Task.free(u, had), had):
  match u:
    case S.Task{_, _, _, +es}:
      entries.frees(es, had)

def frees.part.con(+i: Nat, +o: S.Offer, +rest: W.Names(), +pre: Ids(), +mid: Ids(), +post: Ids(), a: K.P2(T.No(pre, i), T.No(Cat(mid, post), i)), b: K.P2(Frees(rest, pre), Frees(rest, mid))) -> K.P2(Frees(Con{S.Named{i, o}, rest}, pre), Frees(Con{S.Named{i, o}, rest}, mid)):
  (x, y) = a
  (p, q) = b
  ((x, p), (K.p2.fst(T.No(mid, i), T.No(post, i), no.on(mid, post, i, y)), q))

def frees.part(xs: W.Names(), +had: Ids(), +pre: Ids(), +mid: Ids(), +post: Ids(), +e: {had == Cat(pre, Cat(mid, post)) : Ids()}, h: Frees(xs, had)) -> K.P2(Frees(xs, pre), Frees(xs, mid)):
  match xs:
    case Nil{}:
      (Unit{}, Unit{})
    case Con{S.Named{+i, +o}, +rest}:
      (a, b) = h
      frees.part.con(i, o, rest, pre, mid, post, no.on(pre, Cat(mid, post), i, (%e : T.No(_, i); a)), frees.part(rest, had, pre, mid, post, e, b))

def named.keep(xs: W.Names(), +bs: C.Bs(), +t: T.Rows(), +ids: Ids(), +u: T.Rows(), h: C.Named.in(xs, bs, t), +k: T.Keep(t, ids, u), n: Frees(xs, ids)) -> C.Named.in(xs, bs, u):
  match xs:
    case Nil{}:
      Unit{}
    case Con{S.Named{+i, +o}, +rest}:
      ((+c, (x, q)), r) = h
      (a, b) = n
      ((c, (T.kept(t, ids, u, i, c, x, k, a), q)), named.keep(rest, bs, t, ids, u, r, k, b))

def named.all(xs: W.Names(), +bs: C.Bs(), +t: T.Rows(), +u: T.Rows(), h: C.Named.in(xs, bs, t), +k: T.All.in(t, u)) -> C.Named.in(xs, bs, u):
  match xs:
    case Nil{}:
      Unit{}
    case Con{S.Named{+i, +o}, +rest}:
      ((+c, (x, q)), r) = h
      ((c, (T.kept(t, Nil{}, u, i, c, x, T.all.keep(t, Nil{}, u, k), {==}), q)), named.all(rest, bs, t, u, r, k))

def named.first(+id: Nat, +o: S.Offer, +rest: W.Names(), +bs: C.Bs(), +t: T.Rows(), h: C.Named.in(Con{S.Named{id, o}, rest}, bs, t)) -> Sigma<&2, &2, Nat, c => K.P2(T.In(t, T.Row{id, c}), C.Offer.costs(bs, o, c))>:
  (a, _) = h
  a

# the row of one of them
def named.at(xs: W.Names(), +bs: C.Bs(), +t: T.Rows(), +id: Nat, +o: S.Offer, i: W.In(xs, S.Named{id, o}), h: C.Named.in(xs, bs, t)) -> Sigma<&2, &2, Nat, c => K.P2(T.In(t, T.Row{id, c}), C.Offer.costs(bs, o, c))>:
  match xs i:
    case Nil{} +z:
      K.ff(Sigma<&2, &2, Nat, c => K.P2(T.In(t, T.Row{id, c}), C.Offer.costs(bs, o, c))>, z)
    case Con{+x, +rest} Inl{+e}:
      named.first(id, o, rest, bs, t, (%e : C.Named.in(Con{_, rest}, bs, t); h))
    case Con{S.Named{+j, +p}, +rest} Inr{y}:
      (_, r) = h
      named.at(rest, bs, t, id, o, y, r)

def named.some(ys: W.Names(), +bs: C.Bs(), +t: T.Rows(), +xs: W.Names(), +h: C.Named.in(xs, bs, t), i: W.All.in(ys, xs)) -> C.Named.in(ys, bs, t):
  match ys:
    case Nil{}:
      Unit{}
    case Con{S.Named{+id, +o}, +rest}:
      (a, b) = i
      (named.at(xs, bs, t, id, o, a, h), named.some(rest, bs, t, xs, h, b))

def named.on(xs: W.Names(), +ys: W.Names(), +bs: C.Bs(), +t: T.Rows(), h: C.Named.in(xs, bs, t), k: C.Named.in(ys, bs, t)) -> C.Named.in(List.append(&2, S.Named, xs, ys), bs, t):
  match xs:
    case Nil{}:
      k
    case Con{S.Named{+id, +o}, +rest}:
      (a, b) = h
      (a, named.on(rest, ys, bs, t, b, k))

def named.left.con(+id: Nat, +o: S.Offer, +rest: W.Names(), +ys: W.Names(), +bs: C.Bs(), +t: T.Rows(), a: Sigma<&2, &2, Nat, c => K.P2(T.In(t, T.Row{id, c}), C.Offer.costs(bs, o, c))>, h: K.P2(C.Named.in(rest, bs, t), C.Named.in(ys, bs, t))) ->
  K.P2(C.Named.in(Con{S.Named{id, o}, rest}, bs, t), C.Named.in(ys, bs, t)):
  (b, c) = h
  ((a, b), c)

def named.left(xs: W.Names(), +ys: W.Names(), +bs: C.Bs(), +t: T.Rows(), h: C.Named.in(List.append(&2, S.Named, xs, ys), bs, t)) -> K.P2(C.Named.in(xs, bs, t), C.Named.in(ys, bs, t)):
  match xs:
    case Nil{}:
      (Unit{}, h)
    case Con{S.Named{+id, +o}, +rest}:
      (a, b) = h
      named.left.con(id, o, rest, ys, bs, t, a, named.left(rest, ys, bs, t, b))


# The tasks in a table
# --------------------

def Row.of(own: Maybe<&2, S.Own>, +bs: C.Bs(), +p: S.Point, +t: T.Rows()) -> Data:
  match own:
    case None{}:
      {False{} == True{} : Bool}
    case Some{S.Own{+id, +o, +fs}}:
      Sigma<&2, &2, Nat, c => K.P2(T.In(t, T.Row{id, c}), C.Job(bs, Some{S.Own{id, o, fs}}, p, c))>

def Jobs.in(us: W.Tasks(), +bs: C.Bs(), +t: T.Rows()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{S.Task{+own, _, +p, _}, rest}:
      K.P2(Row.of(own, bs, p, t), Jobs.in(rest, bs, t))

def row.keep(+id: Nat, +o: S.Offer, +fs: C.Fs(), +bs: C.Bs(), +p: S.Point, +t: T.Rows(), +ids: Ids(), +u: T.Rows(), h: Row.of(Some{S.Own{id, o, fs}}, bs, p, t), k: T.Keep(t, ids, u), n: T.No(ids, id)) -> Row.of(Some{S.Own{id, o, fs}}, bs, p, u):
  (+c, (x, j)) = h
  (c, (T.kept(t, ids, u, id, c, x, k, n), j))

# where the task t was: it has a row, and so have its offers
def Was(+bs: C.Bs(), +had: Ids(), +t0: T.Rows(), t: S.Task) -> Data:
  match t:
    case S.Task{+own, +h, +p, +es}:
      K.P2(Row.of(own, bs, p, t0), C.Named.in(W.Task.free(S.Task{own, h, p, es}, had), bs, t0))

def was.at(+bs: C.Bs(), +had: Ids(), +t0: T.Rows(), +own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, a: Row.of(own, bs, p, t0), f: C.Named.in(W.Task.free(S.Task{own, hd, p, es}, had), bs, t0)) -> Was(bs, had, t0, S.Task{own, hd, p, es}):
  (a, f)

def frees.split(+t: S.Task, +rest: W.Tasks(), +bs: C.Bs(), +had: Ids(), +t0: T.Rows(), f: C.Named.in(W.Tasks.free(Con{t, rest}, had), bs, t0)) -> K.P2(C.Named.in(W.Task.free(t, had), bs, t0), C.Named.in(W.Tasks.free(rest, had), bs, t0)):
  named.left(W.Task.free(t, had), W.Tasks.free(rest, had), bs, t0, f)

def frees.first(+t: S.Task, +rest: W.Tasks(), +bs: C.Bs(), +had: Ids(), +t0: T.Rows(), f: C.Named.in(W.Tasks.free(Con{t, rest}, had), bs, t0)) -> C.Named.in(W.Task.free(t, had), bs, t0):
  K.p2.fst(C.Named.in(W.Task.free(t, had), bs, t0), C.Named.in(W.Tasks.free(rest, had), bs, t0), frees.split(t, rest, bs, had, t0, f))

def frees.rest(+t: S.Task, +rest: W.Tasks(), +bs: C.Bs(), +had: Ids(), +t0: T.Rows(), f: C.Named.in(W.Tasks.free(Con{t, rest}, had), bs, t0)) -> C.Named.in(W.Tasks.free(rest, had), bs, t0):
  K.p2.snd(C.Named.in(W.Task.free(t, had), bs, t0), C.Named.in(W.Tasks.free(rest, had), bs, t0), frees.split(t, rest, bs, had, t0, f))

def was.old(ts: W.Tasks(), +bs: C.Bs(), +had: Ids(), +t0: T.Rows(), +t: S.Task, i: W.Task.in(ts, t), h: Jobs.in(ts, bs, t0), f: C.Named.in(W.Tasks.free(ts, had), bs, t0)) -> Was(bs, had, t0, t):
  match ts i:
    case Nil{} +z:
      K.ff(Was(bs, had, t0, t), z)
    case Con{S.Task{+own, +hd, +p, +es}, +rest} Inl{+e}:
      (a, _) = h
      (%e : Was(bs, had, t0, _); was.at(bs, had, t0, own, hd, p, es, a, frees.first(S.Task{own, hd, p, es}, rest, bs, had, t0, f)))
    case Con{S.Task{+own, +hd, +p, +es}, +rest} Inr{y}:
      (_, b) = h
      was.old(rest, bs, had, t0, t, y, b, frees.rest(S.Task{own, hd, p, es}, rest, bs, had, t0, f))

def was.new(+bs: C.Bs(), +had: Ids(), +t0: T.Rows(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +l: Nat, h: Sigma<&2, &2, Nat, c => K.P2(T.In(t0, T.Row{id, c}), C.Offer.costs(bs, o, c))>) -> Was(bs, had, t0, S.Task.new(id, o, fs, l)):
  (+c, (x, q)) = h
  ((c, (x, C.job.new(bs, id, o, fs, c, q))), Unit{})

def was.fresh(+xs: W.Names(), +bs: C.Bs(), +had: Ids(), +t0: T.Rows(), +t: S.Task, i: W.Task.fresh(xs, t), h: C.Named.in(xs, bs, t0)) -> Was(bs, had, t0, t):
  (+id, (+o, (+fs, (+l, (x, +e))))) = i
  %Equal.sym(S.Task, t, S.Task.new(id, o, fs, l), e) : Was(bs, had, t0, _)
  was.new(bs, had, t0, id, o, fs, l, named.at(xs, bs, t0, id, o, x, h))

def From(+ts: W.Tasks(), +xs: W.Names(), +t: S.Task) -> Data:
  Gc.Alt(W.Task.in(ts, t), W.Task.fresh(xs, t))

def was(+ts: W.Tasks(), +xs: W.Names(), +bs: C.Bs(), +had: Ids(), +t0: T.Rows(), +t: S.Task, i: From(ts, xs, t), h: Jobs.in(ts, bs, t0), f: C.Named.in(W.Tasks.free(ts, had), bs, t0), g: C.Named.in(xs, bs, t0)) -> Was(bs, had, t0, t):
  match i:
    case Inl{x}:
      was.old(ts, bs, had, t0, t, x, h, f)
    case Inr{x}:
      was.fresh(xs, bs, had, t0, t, x, g)

# One task
# --------

# the task u in the table t2, that comes from t1
def Did(+bs: C.Bs(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +q: S.Point, +xs: W.Names(), +t1: T.Rows(), +n: Nat) -> Data:
  Sigma<&2, &2, T.Rows(), t2 => K.P2(Row.of(Some{S.Own{id, o, fs}}, bs, q, t2), K.P2(C.Named.in(xs, bs, t2), K.P2(T.Keep(t1, Con{id, Nil{}}, t2), Either<&2, &2, K.P2({n == 0n : Nat}, T.Le(T.Sum(t2), T.Sum(t1))), T.Le(1n+T.Sum(t2), T.Sum(t1))>)))>

# it is as far as it was
def did.same(+bs: C.Bs(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +q: S.Point, +xs: W.Names(), +t1: T.Rows(), +n: Nat, +c: Nat, z: {n == 0n : Nat}, x: T.In(t1, T.Row{id, c}), j: C.Job(bs, Some{S.Own{id, o, fs}}, q, c), f: C.Named.in(xs, bs, t1)) ->
  Did(bs, id, o, fs, q, xs, t1, n):
  (t1, ((c, (x, j)), (f, (T.keep.all(t1, Con{id, Nil{}}), Inl{(z, K.le.refl(T.Sum(t1)))}))))

def in.last.con(+y: T.Row, +r: T.Rows(), +x: T.Row, +u: T.Rows(), a: T.In(u, y), h: K.P2(T.All.in(r, u), T.In(u, x))) -> K.P2(T.All.in(Con{y, r}, u), T.In(u, x)):
  (b, c) = h
  ((a, b), c)

def in.last(ls: T.Rows(), +x: T.Row, +u: T.Rows(), k: T.All.in(T.On(ls, Con{x, Nil{}}), u)) -> K.P2(T.All.in(ls, u), T.In(u, x)):
  match ls:
    case Nil{}:
      (a, _) = k
      (Unit{}, a)
    case Con{+y, +r}:
      (a, b) = k
      in.last.con(y, r, x, u, a, in.last(r, x, u, b))

def step.frees(+bs: C.Bs(), +id: Nat, +xs: W.Names(), +t1: T.Rows(), +ls: T.Rows(), +t2: T.Rows(), k: T.Keep(t1, Con{id, Nil{}}, t2), a: T.All.in(ls, t2), f: Either<&2, &2, C.Named.in(xs, bs, ls), K.P2(C.Named.in(xs, bs, t1), Frees(xs, Con{id, Nil{}}))>) -> C.Named.in(xs, bs, t2):
  match f:
    case Inl{x}:
      named.all(xs, bs, ls, t2, x, a)
    case Inr{x}:
      (y, z) = x
      named.keep(xs, bs, t1, Con{id, Nil{}}, t2, y, k, z)

def did.stepped(+bs: C.Bs(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +q: S.Point, +xs: W.Names(), +t1: T.Rows(), +n: Nat, +d: Nat, +ls: T.Rows(), +t2: T.Rows(), j: C.Job(bs, Some{S.Own{id, o, fs}}, q, d),
  f: Either<&2, &2, C.Named.in(xs, bs, ls), K.P2(C.Named.in(xs, bs, t1), Frees(xs, Con{id, Nil{}}))>, +k: T.Keep(t1, Con{id, Nil{}}, t2), l: T.Le(1n+T.Sum(t2), T.Sum(t1)), a: K.P2(T.All.in(ls, t2), T.In(t2, T.Row{id, d}))) -> Did(bs, id, o, fs, q, xs, t1, n):
  (b, c) = a
  (t2, ((d, (c, j)), (step.frees(bs, id, xs, t1, ls, t2, k, b, f), (k, Inr{l}))))

# it did a step, and ls are the rows of its new offers. Or it has only old ones
def did.step(+bs: C.Bs(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +q: S.Point, +xs: W.Names(), +t1: T.Rows(), +n: Nat, +d: Nat, +ls: T.Rows(), j: C.Job(bs, Some{S.Own{id, o, fs}}, q, d), f: Either<&2, &2, C.Named.in(xs, bs, ls), K.P2(C.Named.in(xs, bs, t1), Frees(xs, Con{id, Nil{}}))>,
  w: T.Swapped(t1, id, T.On(ls, Con{T.Row{id, d}, Nil{}}), 1n)) -> Did(bs, id, o, fs, q, xs, t1, n):
  (+t2, (a, (+k, l))) = w
  did.stepped(bs, id, o, fs, q, xs, t1, n, d, ls, t2, j, f, k, l, in.last(ls, T.Row{id, d}, t2, a))

def zero.no(-G: Type, +n: Nat, l: T.Le(1n, n), z: {n == 0n : Nat}) -> G:
  K.ff(G, (%z : T.Le(1n, _); l))

# n steps, and rows for the new offers
def did.new.of(+bs: C.Bs(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +q: S.Point, +xs: W.Names(), +t1: T.Rows(), +n: Nat, +c: Nat, +d: Nat, x: T.In(t1, T.Row{id, c}), l: T.Le(1n+d, c), j: C.Job(bs, Some{S.Own{id, o, fs}}, q, d), w: C.News(xs, bs, 8n, d)) -> Did(bs, id, o, fs, q, xs, t1, n):
  (+ls, (f, i)) = w
  did.step(bs, id, o, fs, q, xs, t1, n, d, ls, j, Inl{i}, T.spent(t1, id, c, d, ls, x, l, f))

def job.news.at(+bs: C.Bs(), +had1: Ids(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +q: S.Point, +es: List<&2, S.Entry>, +c: Nat, j: C.Work(bs, Some{S.Own{id, o, fs}}, q, c), bg: W.Point.begun(Some{S.Own{id, o, fs}}, q), l: T.Le(List.length(&2, S.Entry, es), 8n),
  op: W.Entries.open(es, bs, q, Nc.Beside.frames(S.Offer.beside(o), fs))) -> C.News(W.Entries.free(es, had1), bs, 8n, C.Costs(q, c)):
  match j:
    case Inl{x}:
      (e, _) = x
      C.new.begun(o, C.News(W.Entries.free(es, had1), bs, 8n, C.Costs(q, c)), id, fs, q, bg, e)
    case Inr{x}:
      (_, (+st, +le)) = x
      C.news.up(W.Entries.free(es, had1), bs, 8n, q, c, C.news(es, 8n, bs, had1, Nc.Beside.frames(S.Offer.beside(o), fs), q, c, st, le, l, op))

def job.news(+bs: C.Bs(), +had1: Ids(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +q: S.Point, +es: List<&2, S.Entry>, +d: Nat, j: C.Job(bs, Some{S.Own{id, o, fs}}, q, d), bg: W.Point.begun(Some{S.Own{id, o, fs}}, q), l: T.Le(List.length(&2, S.Entry, es), 8n),
  op: W.Entries.open(es, bs, q, Nc.Beside.frames(S.Offer.beside(o), fs))) -> C.News(W.Entries.free(es, had1), bs, 8n, d):
  (+c, (e, x)) = j
  %Equal.sym(Nat, d, C.Costs(q, c), e) : C.News(W.Entries.free(es, had1), bs, 8n, _)
  job.news.at(bs, had1, id, o, fs, q, es, c, x, bg, l, op)

def did.new(+bs: C.Bs(), +had1: Ids(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +hd: S.Hand, +q: S.Point, +es: List<&2, S.Entry>, +t1: T.Rows(), +n: Nat, +c: Nat, x: T.In(t1, T.Row{id, c}), +tn: W.Task.new(bs, S.Task{Some{S.Own{id, o, fs}}, hd, q, es}),
  nx: C.Less(bs, Some{S.Own{id, o, fs}}, q, c)) -> Did(bs, id, o, fs, q, W.Entries.free(es, had1), t1, n):
  (bg, (l8, op)) = tn
  (+d, (l, +j)) = nx
  did.new.of(bs, id, o, fs, q, W.Entries.free(es, had1), t1, n, c, d, x, l, j, job.news(bs, had1, id, o, fs, q, es, d, j, bg, l8, op))

# no step: all its offers are old
def did.old.cmp(+bs: C.Bs(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +q: S.Point, +xs: W.Names(), +t1: T.Rows(), +n: Nat, +c: Nat, +d: Nat, x: T.In(t1, T.Row{id, c}), z: {n == 0n : Nat}, f: C.Named.in(xs, bs, t1), fr: Frees(xs, Con{id, Nil{}}),
  m: Either<&2, &2, K.P2({n == 0n : Nat}, {d == c : Nat}), T.Le(1n+d, c)>, j: C.Job(bs, Some{S.Own{id, o, fs}}, q, d)) -> Did(bs, id, o, fs, q, xs, t1, n):
  match m:
    case Inl{y}:
      (_, e) = y
      did.same(bs, id, o, fs, q, xs, t1, n, c, z, x, (%e : C.Job(bs, Some{S.Own{id, o, fs}}, q, _); j), f)
    case Inr{y}:
      did.step(bs, id, o, fs, q, xs, t1, n, d, Nil{}, j, Inr{(f, fr)}, T.spent(t1, id, c, d, Nil{}, x, y, Unit{}))

def did.old(+bs: C.Bs(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +q: S.Point, +xs: W.Names(), +t1: T.Rows(), +n: Nat, +c: Nat, x: T.In(t1, T.Row{id, c}), z: {n == 0n : Nat}, f: C.Named.in(xs, bs, t1), fr: Frees(xs, Con{id, Nil{}}), nx: C.Next(bs, Some{S.Own{id, o, fs}}, q, n, c)) ->
  Did(bs, id, o, fs, q, xs, t1, n):
  (+d, (m, j)) = nx
  did.old.cmp(bs, id, o, fs, q, xs, t1, n, c, d, x, z, f, fr, m, j)

def begun.of(+bs: C.Bs(), +own: Maybe<&2, S.Own>, +hd: S.Hand, +q: S.Point, +es: List<&2, S.Entry>, tn: W.Task.new(bs, S.Task{own, hd, q, es})) -> W.Point.begun(own, q):
  (a, _) = tn
  a

# the offers ys of the task at p, and those now after n steps
def Offers(+bs: C.Bs(), +own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +q: S.Point, +es: List<&2, S.Entry>, +had1: Ids(), +ys: W.Names(), +n: Nat) -> Data:
  Gc.Alt(Gc.And(Gc.Le(1n, n), W.Task.new(bs, S.Task{own, hd, q, es})), Gc.And({n == 0n : Nat}, Gc.Alt(Gc.And(Gc.Le(W.Point.passes(q), W.Point.passes(p)), W.All.in(W.Entries.free(es, had1), ys)), Gc.And(Gc.Le(1n+W.Point.passes(q), W.Point.passes(p)), W.Task.new(bs, S.Task{own, hd, q, es})))))

# the task at p came to q by n steps
def did.of(+bs: C.Bs(), +had: Ids(), +had1: Ids(), +t0: T.Rows(), +pre: Ids(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +hd: S.Hand, +q: S.Point, +es: List<&2, S.Entry>, +t1: T.Rows(), +n: Nat, +p: S.Point, +ys: W.Names(), +k: T.Keep(t0, pre, t1), a: T.No(pre, id),
  fr: Frees(W.Entries.free(es, had1), pre), fr2: Frees(W.Entries.free(es, had1), Con{id, Nil{}}), h: C.Named.in(ys, bs, t0), g: W.Point.went(Some{S.Own{id, o, fs}}, bs, p, q, n),
  w: Offers(bs, Some{S.Own{id, o, fs}}, hd, p, q, es, had1, ys, n), r: Row.of(Some{S.Own{id, o, fs}}, bs, p, t0)) -> Did(bs, id, o, fs, q, W.Entries.free(es, had1), t1, n):
  match w:
    case Inl{Tuple{+l, +tn}}:
      (+c, (x, j)) = r
      did.new(bs, had1, id, o, fs, hd, q, es, t1, n, c, T.kept(t0, pre, t1, id, c, x, k, a), tn, C.went.falls(bs, Some{S.Own{id, o, fs}}, p, q, n, c, j, Inr{(l, begun.of(bs, Some{S.Own{id, o, fs}}, hd, q, es, tn))}, g, Inl{l}))
    case Inr{Tuple{+z, Inr{Tuple{+l, +tn}}}}:
      (+c, (x, j)) = r
      did.new(bs, had1, id, o, fs, hd, q, es, t1, n, c, T.kept(t0, pre, t1, id, c, x, k, a), tn, C.went.falls(bs, Some{S.Own{id, o, fs}}, p, q, n, c, j, Inl{z}, g, Inr{l}))
    case Inr{Tuple{+z, Inl{Tuple{+l, +i}}}}:
      (+c, (x, j)) = r
      did.old(bs, id, o, fs, q, W.Entries.free(es, had1), t1, n, c, T.kept(t0, pre, t1, id, c, x, k, a), z, named.keep(W.Entries.free(es, had1), bs, t0, pre, t1, named.some(W.Entries.free(es, had1), bs, t0, ys, h, i), k, fr), fr2, C.went.stays(bs, Some{S.Own{id, o, fs}}, p, q, n, c, j, g, z, l))

def did.from(t: S.Task, +bs: C.Bs(), +had: Ids(), +had1: Ids(), +t0: T.Rows(), +pre: Ids(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +hd: S.Hand, +q: S.Point, +es: List<&2, S.Entry>, +t1: T.Rows(), +n: Nat, k: T.Keep(t0, pre, t1), a: T.No(pre, id),
  fr: Frees(W.Entries.free(es, had1), pre), fr2: Frees(W.Entries.free(es, had1), Con{id, Nil{}}), s: Was(bs, had, t0, t), w: W.Task.went(bs, had, had1, t, S.Task{Some{S.Own{id, o, fs}}, hd, q, es}, n)) -> Did(bs, id, o, fs, q, W.Entries.free(es, had1), t1, n):
  match t:
    case S.Task{+own, +h0, +p, +es0}:
      (r, h) = s
      (+e, (g, v)) = w
      did.of(bs, had, had1, t0, pre, id, o, fs, hd, q, es, t1, n, p, W.Entries.free(es0, had), k, a, fr, fr2, h, (%e : W.Point.went(_, bs, p, q, n); g), v, (%e : Row.of(_, bs, p, t0); r))

# All tasks
# ---------

def Bit(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

# the task u came from one that was there, by n steps, and must: n is not 0
def Moves(must: Bool, +bs: C.Bs(), +ts: W.Tasks(), +xs: W.Names(), +had: Ids(), +had1: Ids(), +u: S.Task) -> Data:
  Hp.Ex(S.Task, t => Hp.Ex(Nat, n => Gc.And(T.Le(Bit(must), n), Gc.And(From(ts, xs, t), W.Task.went(bs, had, had1, t, u, n)))))

# must: one of the tasks us did a step
def Must(must: Bool, +us: W.Tasks(), +bs: C.Bs(), +ts: W.Tasks(), +xs: W.Names(), +had: Ids(), +had1: Ids()) -> Data:
  match must:
    case True{}:
      Hp.Ex(S.Task, u => Gc.And(W.Task.in(us, u), Moves(True{}, bs, ts, xs, had, had1, u)))
    case False{}:
      Unit

# the head of us, in a table after t1
def Done(+must: Bool, +bs: C.Bs(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +q: S.Point, +xs: W.Names(), +t1: T.Rows()) -> Data:
  Sigma<&2, &2, T.Rows(), t2 => K.P2(Row.of(Some{S.Own{id, o, fs}}, bs, q, t2), K.P2(C.Named.in(xs, bs, t2), K.P2(T.Keep(t1, Con{id, Nil{}}, t2), T.Le(Nat.add(Bit(must), T.Sum(t2)), T.Sum(t1)))))>

def bit.le(must: Bool, +a: Nat, +b: Nat, h: T.Le(1n+a, b)) -> T.Le(Nat.add(Bit(must), a), b):
  match must:
    case True{}:
      h
    case False{}:
      K.le.trans(a, 1n+a, b, K.le.succ(a, a, K.le.refl(a)), h)

def bit.zero(must: Bool, +a: Nat, +b: Nat, +n: Nat, l: T.Le(Bit(must), n), z: {n == 0n : Nat}, h: T.Le(a, b)) -> T.Le(Nat.add(Bit(must), a), b):
  match must:
    case True{}:
      zero.no(T.Le(1n+a, b), n, l, z)
    case False{}:
      h

def done.le(+must: Bool, +n: Nat, +a: Nat, +b: Nat, l: T.Le(Bit(must), n), h: Either<&2, &2, K.P2({n == 0n : Nat}, T.Le(a, b)), T.Le(1n+a, b)>) -> T.Le(Nat.add(Bit(must), a), b):
  match h:
    case Inl{x}:
      (z, y) = x
      bit.zero(must, a, b, n, l, z, y)
    case Inr{x}:
      bit.le(must, a, b, x)

def done.of(+must: Bool, +n: Nat, +bs: C.Bs(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +q: S.Point, +xs: W.Names(), +t1: T.Rows(), l: T.Le(Bit(must), n), h: Did(bs, id, o, fs, q, xs, t1, n)) -> Done(must, bs, id, o, fs, q, xs, t1):
  (+t2, (a, (b, (c, d)))) = h
  (t2, (a, (b, (c, done.le(must, n, T.Sum(t2), T.Sum(t1), l, d)))))

# the tasks us in a table after t1
def Folded(+must: Bool, +us: W.Tasks(), +bs: C.Bs(), +had1: Ids(), +t1: T.Rows()) -> Data:
  Sigma<&2, &2, T.Rows(), t2 => K.P2(Jobs.in(us, bs, t2), K.P2(C.Named.in(W.Tasks.free(us, had1), bs, t2), K.P2(T.Keep(t1, S.Tasks.owns(us), t2), T.Le(Nat.add(Bit(must), T.Sum(t2)), T.Sum(t1)))))>

def le.two(+a: Nat, +b: Nat, +x: Nat, +y: Nat, +z: Nat, h: T.Le(Nat.add(a, y), z), k: T.Le(Nat.add(b, x), y)) -> T.Le(Nat.add(Nat.add(a, b), x), z):
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), x), Nat.add(a, Nat.add(b, x)), K.add.assoc(a, b, x)) : T.Le(_, z)
  K.le.trans(Nat.add(a, Nat.add(b, x)), Nat.add(a, y), z, K.le.mono(a, Nat.add(b, x), y, k), h)

def fold.join(+a: Bool, +b: Bool, +must: Bool, +em: {Nat.add(Bit(a), Bit(b)) == Bit(must) : Nat}, +bs: C.Bs(), +had1: Ids(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +hd: S.Hand, +q: S.Point, +es: List<&2, S.Entry>, +rest: W.Tasks(), +t1: T.Rows(), +t2: T.Rows(),
  r: Row.of(Some{S.Own{id, o, fs}}, bs, q, t2), f: C.Named.in(W.Entries.free(es, had1), bs, t2), k: T.Keep(t1, Con{id, Nil{}}, t2), l: T.Le(Nat.add(Bit(a), T.Sum(t2)), T.Sum(t1)), n: T.No(S.Tasks.owns(rest), id), fr: Frees(W.Entries.free(es, had1), S.Tasks.owns(rest)),
  h: Folded(b, rest, bs, had1, t2)) -> Folded(must, Con{S.Task{Some{S.Own{id, o, fs}}, hd, q, es}, rest}, bs, had1, t1):
  (+t3, (js, (ns, (+k2, l2)))) = h
  (t3, ((row.keep(id, o, fs, bs, q, t2, S.Tasks.owns(rest), t3, r, k2, n), js), (named.on(W.Entries.free(es, had1), W.Tasks.free(rest, had1), bs, t3, named.keep(W.Entries.free(es, had1), bs, t2, S.Tasks.owns(rest), t3, f, k2, fr), ns),
    (T.keep.then(t1, Con{id, Nil{}}, S.Tasks.owns(rest), t2, t3, k, k2), (%em : T.Le(Nat.add(_, T.Sum(t3)), T.Sum(t1)); le.two(Bit(a), Bit(b), T.Sum(t3), T.Sum(t2), T.Sum(t1), l, l2))))))

def fold.head(+must: Bool, +bs: C.Bs(), +ts: W.Tasks(), +xs: W.Names(), +had: Ids(), +had1: Ids(), +t0: T.Rows(), +pre: Ids(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +hd: S.Hand, +q: S.Point, +es: List<&2, S.Entry>, +t1: T.Rows(), k: T.Keep(t0, pre, t1), a: T.No(pre, id),
  fr: Frees(W.Entries.free(es, had1), pre), fr2: Frees(W.Entries.free(es, had1), Con{id, Nil{}}), j: Jobs.in(ts, bs, t0), f: C.Named.in(W.Tasks.free(ts, had), bs, t0), g: C.Named.in(xs, bs, t0), m: Moves(must, bs, ts, xs, had, had1, S.Task{Some{S.Own{id, o, fs}}, hd, q, es})) ->
  Done(must, bs, id, o, fs, q, W.Entries.free(es, had1), t1):
  (+t, (+n, (l, (i, w)))) = m
  done.of(must, n, bs, id, o, fs, q, W.Entries.free(es, had1), t1, l, did.from(t, bs, had, had1, t0, pre, id, o, fs, hd, q, es, t1, n, k, a, fr, fr2, was(ts, xs, bs, had, t0, t, i, j, f, g), w))

# who does the step: the head u (a), or one of the rest (b)
def Pick(+must: Bool, +u: S.Task, +rest: W.Tasks(), +bs: C.Bs(), +ts: W.Tasks(), +xs: W.Names(), +had: Ids(), +had1: Ids()) -> Data:
  Sigma<&2, &2, Bool, a => Sigma<&2, &2, Bool, b => K.P2({Nat.add(Bit(a), Bit(b)) == Bit(must) : Nat}, K.P2(Moves(a, bs, ts, xs, had, had1, u), Must(b, rest, bs, ts, xs, had, had1)))>>

def pick.in(+u: S.Task, +rest: W.Tasks(), +bs: C.Bs(), +ts: W.Tasks(), +xs: W.Names(), +had: Ids(), +had1: Ids(), +v: S.Task, i: Gc.Alt({u == v : S.Task}, W.Task.in(rest, v)), m: Moves(False{}, bs, ts, xs, had, had1, u), n: Moves(True{}, bs, ts, xs, had, had1, v)) ->
  Pick(True{}, u, rest, bs, ts, xs, had, had1):
  match i:
    case Inl{e}:
      (True{}, (False{}, ({==}, ((%Equal.sym(S.Task, u, v, e) : Moves(True{}, bs, ts, xs, had, had1, _); n), Unit{}))))
    case Inr{x}:
      (False{}, (True{}, ({==}, (m, (v, (x, n))))))

def pick(must: Bool, +u: S.Task, +rest: W.Tasks(), +bs: C.Bs(), +ts: W.Tasks(), +xs: W.Names(), +had: Ids(), +had1: Ids(), m: Moves(False{}, bs, ts, xs, had, had1, u), w: Must(must, Con{u, rest}, bs, ts, xs, had, had1)) -> Pick(must, u, rest, bs, ts, xs, had, had1):
  match must:
    case True{}:
      (+v, (i, n)) = w
      pick.in(u, rest, bs, ts, xs, had, had1, v, i, m, n)
    case False{}:
      (False{}, (False{}, ({==}, (m, Unit{}))))

def moves.of(+bs: C.Bs(), +ts: W.Tasks(), +xs: W.Names(), +had: Ids(), +had1: Ids(), +u: S.Task, h: Hp.Ex(S.Task, t => Hp.Ex(Nat, n => Gc.And(From(ts, xs, t), W.Task.went(bs, had, had1, t, u, n))))) -> Moves(False{}, bs, ts, xs, had, had1, u):
  (+t, (+n, x)) = h
  (t, (n, (K.le.of_zero(n), x)))

def fold.tail(+a: Bool, +b: Bool, +must: Bool, +em: {Nat.add(Bit(a), Bit(b)) == Bit(must) : Nat}, +bs: C.Bs(), +had1: Ids(), +pre: Ids(), +t0: T.Rows(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +hd: S.Hand, +q: S.Point, +es: List<&2, S.Entry>, +rest: W.Tasks(), +t1: T.Rows(),
  +k0: T.Keep(t0, pre, t1), n: T.No(S.Tasks.owns(rest), id), fr: Frees(W.Entries.free(es, had1), S.Tasks.owns(rest)), d: Done(a, bs, id, o, fs, q, W.Entries.free(es, had1), t1),
  ih: @+t2: T.Rows() -> T.Keep(t0, Cat(pre, Con{id, Nil{}}), t2) -> Folded(b, rest, bs, had1, t2)) -> Folded(must, Con{S.Task{Some{S.Own{id, o, fs}}, hd, q, es}, rest}, bs, had1, t1):
  (+t2, (r, (f, (+k, l)))) = d
  fold.join(a, b, must, em, bs, had1, id, o, fs, hd, q, es, rest, t1, t2, r, f, k, l, n, fr, ih(t2)(T.keep.then(t0, pre, Con{id, Nil{}}, t1, t2, k0, k)))

def help.of(u: S.Task, +rest: W.Tasks(), h: S.Tasks.help(Con{u, rest})) -> S.Tasks.help(rest):
  match u:
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.runs{_}, _, _}:
      h
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.leaves{_}, _, _}:
      h
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.left{}, _, _}:
      h
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.parks{}, _, _}:
      Empty.absurd(S.Tasks.help(rest), h)
    case S.Task{None{}, S.Hand.runs{_}, _, _}:
      Empty.absurd(S.Tasks.help(rest), h)
    case S.Task{None{}, S.Hand.leaves{_}, _, _}:
      Empty.absurd(S.Tasks.help(rest), h)
    case S.Task{None{}, S.Hand.left{}, _, _}:
      Empty.absurd(S.Tasks.help(rest), h)
    case S.Task{None{}, S.Hand.parks{}, _, _}:
      Empty.absurd(S.Tasks.help(rest), h)

# The numbers around the head: had1 = pre, id, those of the rest, post
def Around(+had1: Ids(), +pre: Ids(), +id: Nat, +mid: Ids(), +post: Ids()) -> Data:
  K.P2({had1 == Cat(pre, Cat(Con{id, Nil{}}, Cat(mid, post))) : Ids()}, {had1 == Cat(Cat(pre, Con{id, Nil{}}), Cat(mid, post)) : Ids()})

def around(+had1: Ids(), +pre: Ids(), +id: Nat, +mid: Ids(), +post: Ids(), +e: {had1 == Cat(pre, Con{id, Cat(mid, post)}) : Ids()}) -> Around(had1, pre, id, mid, post):
  (e, Equal.trans(Ids(), had1, Cat(pre, Con{id, Cat(mid, post)}), Cat(Cat(pre, Con{id, Nil{}}), Cat(mid, post)), e, Equal.sym(Ids(), Cat(Cat(pre, Con{id, Nil{}}), Cat(mid, post)), Cat(pre, Con{id, Cat(mid, post)}), cat.assoc(pre, Con{id, Nil{}}, Cat(mid, post)))))

def help.none(hd: S.Hand, +q: S.Point, +es: List<&2, S.Entry>, +rest: W.Tasks(), h: S.Tasks.help(Con{S.Task{None{}, hd, q, es}, rest})) -> Empty:
  match hd:
    case S.Hand.runs{_}:
      h
    case S.Hand.parks{}:
      h
    case S.Hand.leaves{_}:
      h
    case S.Hand.left{}:
      h

def fold.none(must: Bool, +bs: C.Bs(), +ts: W.Tasks(), +xs: W.Names(), +had: Ids(), +had1: Ids(), +t1: T.Rows(), w: Must(must, Nil{}, bs, ts, xs, had, had1)) -> Folded(must, Nil{}, bs, had1, t1):
  match must:
    case True{}:
      (_, (z, _)) = w
      K.ff(Folded(True{}, Nil{}, bs, had1, t1), z)
    case False{}:
      (t1, (Unit{}, (Unit{}, (T.keep.all(t1, Nil{}), K.le.refl(T.Sum(t1))))))

def fold.one(+must: Bool, +bs: C.Bs(), +ts: W.Tasks(), +xs: W.Names(), +had: Ids(), +had1: Ids(), +t0: T.Rows(), +pre: Ids(), +post: Ids(), +t1: T.Rows(), +id: Nat, +o: S.Offer, +fs: C.Fs(), +hd: S.Hand, +q: S.Point, +es: List<&2, S.Entry>, +rest: W.Tasks(),
  ar: Around(had1, pre, id, S.Tasks.owns(rest), post), +had0: Ids(), +post0: Ids(), ar0: Around(had0, pre, id, S.Tasks.owns(rest), post0), +on: {S.Nats.once(had0) == True{} : Bool}, +k: T.Keep(t0, pre, t1), +j: Jobs.in(ts, bs, t0), +f: C.Named.in(W.Tasks.free(ts, had), bs, t0), +g: C.Named.in(xs, bs, t0), p: Pick(must, S.Task{Some{S.Own{id, o, fs}}, hd, q, es}, rest, bs, ts, xs, had, had1),
  ih: @+b: Bool -> @+t2: T.Rows() -> @+k2: T.Keep(t0, Cat(pre, Con{id, Nil{}}), t2) -> @+w2: Must(b, rest, bs, ts, xs, had, had1) -> @+e2: {had1 == Cat(Cat(pre, Con{id, Nil{}}), Cat(S.Tasks.owns(rest), post)) : Ids()} -> @+e3: {had0 == Cat(Cat(pre, Con{id, Nil{}}), Cat(S.Tasks.owns(rest), post0)) : Ids()} -> Folded(b, rest, bs, had1, t2)) ->
  Folded(must, Con{S.Task{Some{S.Own{id, o, fs}}, hd, q, es}, rest}, bs, had1, t1):
  (+e1, +e2) = ar
  (+e0, +e3) = ar0
  (+a, (+b, (+em, (m, +w2)))) = p
  +ow = S.Tasks.owns(rest)
  +ap = {once.apart(pre, id, Cat(ow, post0), (%e0 : {S.Nats.once(_) == True{} : Bool}; on)) : Apart(pre, id, Cat(ow, post0))}
  +fx = {entries.frees(es, had1) : Frees(W.Entries.free(es, had1), had1)}
  +f1 = {frees.part(W.Entries.free(es, had1), had1, pre, Con{id, Nil{}}, Cat(ow, post), e1, fx) : K.P2(Frees(W.Entries.free(es, had1), pre), Frees(W.Entries.free(es, had1), Con{id, Nil{}}))}
  +f2 = {frees.part(W.Entries.free(es, had1), had1, Cat(pre, Con{id, Nil{}}), ow, post, e2, fx) : K.P2(Frees(W.Entries.free(es, had1), Cat(pre, Con{id, Nil{}})), Frees(W.Entries.free(es, had1), ow))}
  fold.tail(a, b, must, em, bs, had1, pre, t0, id, o, fs, hd, q, es, rest, t1, k, K.p2.fst(T.No(ow, id), T.No(post0, id), no.on(ow, post0, id, K.p2.snd(T.No(pre, id), T.No(Cat(ow, post0), id), ap))), K.p2.snd(Frees(W.Entries.free(es, had1), Cat(pre, Con{id, Nil{}})), Frees(W.Entries.free(es, had1), ow), f2),
    fold.head(a, bs, ts, xs, had, had1, t0, pre, id, o, fs, hd, q, es, t1, k, K.p2.fst(T.No(pre, id), T.No(Cat(ow, post0), id), ap), K.p2.fst(Frees(W.Entries.free(es, had1), pre), Frees(W.Entries.free(es, had1), Con{id, Nil{}}), f1), K.p2.snd(Frees(W.Entries.free(es, had1), pre), Frees(W.Entries.free(es, had1), Con{id, Nil{}}), f1), j, f, g, m),
    +t2 => k2 => ih(b)(t2)(k2)(w2)(e2)(e3))

# FACT
def fold(us: W.Tasks(), +must: Bool, +bs: C.Bs(), +ts: W.Tasks(), +xs: W.Names(), +had: Ids(), +had1: Ids(), +t0: T.Rows(), +pre: Ids(), +post: Ids(), +t1: T.Rows(), +eh: {had1 == Cat(pre, Cat(S.Tasks.owns(us), post)) : Ids()}, +had0: Ids(), +post0: Ids(), +eo: {had0 == Cat(pre, Cat(S.Tasks.owns(us), post0)) : Ids()}, +on: {S.Nats.once(had0) == True{} : Bool},
  hp: S.Tasks.help(us), go: W.Jobs.went(us, bs, ts, xs, had, had1), w: Must(must, us, bs, ts, xs, had, had1), +k: T.Keep(t0, pre, t1), +j: Jobs.in(ts, bs, t0), +f: C.Named.in(W.Tasks.free(ts, had), bs, t0), +g: C.Named.in(xs, bs, t0)) -> Folded(must, us, bs, had1, t1):
  match us:
    case Nil{}:
      fold.none(must, bs, ts, xs, had, had1, t1, w)
    case Con{S.Task{Some{S.Own{+id, +o, +fs}}, +hd, +q, +es}, +rest}:
      (m, more) = go
      fold.one(must, bs, ts, xs, had, had1, t0, pre, post, t1, id, o, fs, hd, q, es, rest, around(had1, pre, id, S.Tasks.owns(rest), post, eh), had0, post0, around(had0, pre, id, S.Tasks.owns(rest), post0, eo), on, k, j, f, g, pick(must, S.Task{Some{S.Own{id, o, fs}}, hd, q, es}, rest, bs, ts, xs, had, had1, moves.of(bs, ts, xs, had, had1, S.Task{Some{S.Own{id, o, fs}}, hd, q, es}, m), w),
        +b => +t2 => +k2 => +w2 => +e2 => +e3 => fold(rest, b, bs, ts, xs, had, had1, t0, Cat(pre, Con{id, Nil{}}), post, t2, e2, had0, post0, e3, on, help.of(S.Task{Some{S.Own{id, o, fs}}, hd, q, es}, rest, hp), more, w2, k2, j, f, g))
    case Con{S.Task{None{}, +hd, +q, +es}, +rest}:
      Empty.absurd(Folded(must, Con{S.Task{None{}, hd, q, es}, rest}, bs, had1, t1), help.none(hd, q, es, rest, hp))
