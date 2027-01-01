# The offers that a dispatch gives
# ================================
#
# For Open.law (lanes_open.bend). Before the first lane has its turn, each lane that will get an offer of the boards gets its task, all at once: here is which ones these are.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_all.bend as Al
import ./lanes_all_lists.bend as L
import ./lanes_all_proof.bend as P
import ./lanes_owners.bend as O
import ./lanes_boards.bend as B
import ./lanes_now.bend as N

def Nats() -> Data:
  List<&2, Nat>

def Tasks() -> Data:
  List<&2, S.Task>

def Entries() -> Data:
  List<&2, S.Entry>

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# Places in a list
# ----------------

def Pick(xs: Nats(), k: Nat) -> Maybe<&2, Nat>:
  match xs k:
    case Nil{} _:
      None{}
    case Con{x, _} 0n:
      Some{x}
    case Con{_, rest} 1n+p:
      Pick(rest, p)

def At(xs: Nats(), +k: Nat, +id: Nat) -> Data:
  {Pick(xs, k) == Some{id} : Maybe<&2, Nat>}

def Either.at(+xs: Nats(), +ys: Nats(), +id: Nat) -> Data:
  Gc.Alt(Hp.Ex(Nat, i => At(xs, i, id)), Hp.Ex(Nat, i => At(ys, i, id)))

def at.next(+x: Nat, +rest: Nats(), +ys: Nats(), +id: Nat, h: Either.at(rest, ys, id)) -> Either.at(Con{x, rest}, ys, id):
  match h:
    case Inl{(+i, e)}:
      Inl{(1n+i, e)}
    case Inr{r}:
      Inr{r}

# a place of xs and then ys is one of xs or one of ys
def at.app(xs: Nats(), +ys: Nats(), k: Nat, +id: Nat, h: At(List.append(&2, Nat, xs, ys), k, id)) -> Either.at(xs, ys, id):
  match xs k:
    case Nil{} +k0:
      Inr{(k0, h)}
    case Con{+x, _} 0n:
      Inl{(0n, h)}
    case Con{+x, +rest} 1n+(+p):
      at.next(x, rest, ys, id, at.app(rest, ys, p, id, h))

# the places of xs stay when ys comes behind it
def at.more(xs: Nats(), +ys: Nats(), k: Nat, +id: Nat, h: At(xs, k, id)) -> At(List.append(&2, Nat, xs, ys), k, id):
  match xs k:
    case Nil{} _:
      K.none.some(Nat, At(ys, k, id), id, h)
    case Con{_, _} 0n:
      h
    case Con{_, +rest} 1n+(+p):
      at.more(rest, ys, p, id, h)

def bit.same(+x: Nat, +y: Nat, e: {y == x : Nat}) -> {1n == L.Bit(Nat.is_eq(x, y)) : Nat}:
  %Equal.sym(Nat, y, x, e) : {1n == L.Bit(Nat.is_eq(x, _)) : Nat}
  Equal.cong(Bool, Nat, b => L.Bit(b), True{}, Nat.is_eq(x, x), Equal.sym(Bool, Nat.is_eq(x, x), True{}, K.eq.refl(x)))

def at.count(xs: Nats(), k: Nat, +id: Nat, h: At(xs, k, id)) -> Gc.Le(1n, Al.Count(xs, id)):
  match xs k:
    case Nil{} _:
      K.none.some(Nat, Gc.Le(1n, 0n), id, h)
    case Con{+x, +rest} 0n:
      %bit.same(id, x, K.some.inj(Nat, x, id, h)) : Gc.Le(1n, Nat.add(_, Al.Count(rest, id)))
      K.le.of_zero(Al.Count(rest, id))
    case Con{+x, +rest} 1n+(+p):
      K.le.trans(1n, Al.Count(rest, id), Nat.add(L.Bit(Nat.is_eq(id, x)), Al.Count(rest, id)), at.count(rest, p, id, h), K.le.right(L.Bit(Nat.is_eq(id, x)), Al.Count(rest, id)))

# a number that is there once is in one place
def twice(-G: Type, +x: Nat, +rest: Nats(), +p: Nat, +id: Nat, e: At(Con{x, rest}, 0n, id), h: At(rest, p, id), f: Gc.Le(Al.Count(Con{x, rest}, id), 1n)) -> G:
  K.lt.zero(G, 0n, K.le.trans(1n, Al.Count(rest, id), 0n, at.count(rest, p, id, h), (%Equal.sym(Nat, 1n, L.Bit(Nat.is_eq(id, x)), bit.same(id, x, K.some.inj(Nat, x, id, e))) : Gc.Le(Nat.add(_, Al.Count(rest, id)), 1n); f)))

def at.one(xs: Nats(), k: Nat, j: Nat, +id: Nat, +a: At(xs, k, id), +b: At(xs, j, id), +f: Gc.Le(Al.Count(xs, id), 1n)) -> {k == j : Nat}:
  match xs k j:
    case Nil{} +k0 +j0:
      K.none.some(Nat, {k0 == j0 : Nat}, id, a)
    case Con{_, _} 0n 0n:
      {==}
    case Con{+x, +rest} 0n 1n+(+q):
      twice({0n == 1n+q : Nat}, x, rest, q, id, a, b, f)
    case Con{+x, +rest} 1n+(+p) 0n:
      twice({1n+p == 0n : Nat}, x, rest, p, id, b, a, f)
    case Con{+x, +rest} 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, z => 1n+z, p, q, at.one(rest, p, q, id, a, b, K.le.trans(Al.Count(rest, id), Nat.add(L.Bit(Nat.is_eq(id, x)), Al.Count(rest, id)), 1n, K.le.right(L.Bit(Nat.is_eq(id, x)), Al.Count(rest, id)), f)))

# Offers of the tasks
# -------------------

# id is an open offer among es
def Split(+es: Entries(), +id: Nat) -> Data:
  Hp.Ex(Entries(), as => Hp.Ex(S.Offer, o => Hp.Ex(S.Frames(), fs => Hp.Ex(Entries(), more => {es == List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more}) : Entries()}))))

def split.con(+e: S.Entry, +rest: Entries(), +id: Nat, h: Split(rest, id)) -> Split(Con{e, rest}, id):
  match h:
    case (+as, (+o, (+fs, (+more, q)))):
      (Con{e, as}, (o, (fs, (more, Equal.cong(Entries(), Entries(), z => Con{e, z}, rest, List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more}), q)))))

def split(es: Entries(), k: Nat, +id: Nat, h: At(S.Entries.open(es), k, id)) -> Split(es, id):
  match es k:
    case Nil{} _:
      K.none.some(Nat, Split(Nil{}, id), id, h)
    case Con{S.Entry{+i, +o, S.Phase.open{}, +fs}, +rest} 0n:
      %K.some.inj(Nat, i, id, h) : Split(Con{S.Entry{i, o, S.Phase.open{}, fs}, rest}, _)
      (Nil{}, (o, (fs, (rest, {==}))))
    case Con{S.Entry{+i, +o, S.Phase.open{}, +fs}, +rest} 1n+(+p):
      split.con(S.Entry{i, o, S.Phase.open{}, fs}, rest, id, split(rest, p, id, h))
    case Con{S.Entry{+i, +o, S.Phase.given{}, +fs}, +rest} +k0:
      split.con(S.Entry{i, o, S.Phase.given{}, fs}, rest, id, split(rest, k0, id, h))
    case Con{S.Entry{+i, +o, S.Phase.self{+r}, +fs}, +rest} +k0:
      split.con(S.Entry{i, o, S.Phase.self{r}, fs}, rest, id, split(rest, k0, id, h))
    case Con{S.Entry.closed{+f, +fs}, +rest} +k0:
      split.con(S.Entry.closed{f, fs}, rest, id, split(rest, k0, id, h))

# a task that the lane j runs has the open offer id, at the frame of o on fs
def Offered(+ts: Tasks(), +j: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames()) -> Data:
  Hp.Ex(Maybe<&2, S.Own>, own => Hp.Ex(S.Point, p => Hp.Ex(Entries(), as => Hp.Ex(Entries(), more => O.Has(ts, S.Task{own, S.Hand.runs{j}, p, List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more})})))))

def Offers(+ts: Tasks(), +j: Nat, +id: Nat) -> Data:
  Hp.Ex(S.Offer, o => Hp.Ex(S.Frames(), fs => Offered(ts, j, id, o, fs)))

def offers.rest(+t: S.Task, +rest: Tasks(), +j: Nat, +id: Nat, h: Offers(rest, j, id)) -> Offers(Con{t, rest}, j, id):
  match h:
    case (+o, (+fs, (+own, (+p, (+as, (+more, i)))))):
      (o, (fs, (own, (p, (as, (more, Inr{i}))))))

def task.split(+own: Maybe<&2, S.Own>, +k: Nat, +p: S.Point, +es: Entries(), +rest: Tasks(), +j: Nat, +id: Nat, +e: {k == j : Nat}, h: Split(es, id)) -> Offers(Con{S.Task{own, S.Hand.runs{k}, p, es}, rest}, j, id):
  match h:
    case (+as, (+o, (+fs, (+more, q)))):
      (o, (fs, (own, (p, (as, (more, Inl{(%e : {S.Task{own, S.Hand.runs{k}, p, es} == S.Task{own, S.Hand.runs{_}, p, List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more})} : S.Task};
        Equal.cong(Entries(), S.Task, z => S.Task{own, S.Hand.runs{k}, p, z}, es, List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more}), q))}))))))

def task.if(b: Bool, +own: Maybe<&2, S.Own>, +k: Nat, +p: S.Point, +es: Entries(), +rest: Tasks(), +j: Nat, +i: Nat, +id: Nat, e: {Nat.is_eq(k, j) == b : Bool}, h: At(Bool.pick(Nats(), b, S.Entries.open(es), Nil{}), i, id)) ->
  Offers(Con{S.Task{own, S.Hand.runs{k}, p, es}, rest}, j, id):
  match b:
    case True{}:
      task.split(own, k, p, es, rest, j, id, K.eq.nat(k, j, e), split(es, i, id, h))
    case False{}:
      K.none.some(Nat, Offers(Con{S.Task{own, S.Hand.runs{k}, p, es}, rest}, j, id), id, h)

def task.offered(t: S.Task, +rest: Tasks(), +j: Nat, +i: Nat, +id: Nat, h: At(S.Task.offers(t, j), i, id)) -> Offers(Con{t, rest}, j, id):
  match t:
    case S.Task{+own, S.Hand.runs{+k}, +p, +es}:
      task.if(Nat.is_eq(k, j), own, k, p, es, rest, j, i, id, {==}, h)
    case S.Task{+own, S.Hand.leaves{+k}, +p, +es}:
      K.none.some(Nat, Offers(Con{S.Task{own, S.Hand.leaves{k}, p, es}, rest}, j, id), id, h)
    case S.Task{+own, S.Hand.left{}, +p, +es}:
      K.none.some(Nat, Offers(Con{S.Task{own, S.Hand.left{}, p, es}, rest}, j, id), id, h)
    case S.Task{+own, S.Hand.parks{}, +p, +es}:
      K.none.some(Nat, Offers(Con{S.Task{own, S.Hand.parks{}, p, es}, rest}, j, id), id, h)

def offers.app(+t: S.Task, +rest: Tasks(), +j: Nat, +id: Nat, h: Either.at(S.Task.offers(t, j), S.Tasks.offers(rest, j), id), f: @+i: Nat -> At(S.Tasks.offers(rest, j), i, id) -> Offers(rest, j, id)) -> Offers(Con{t, rest}, j, id):
  match h:
    case Inl{(+i, a)}:
      task.offered(t, rest, j, i, id, a)
    case Inr{(+i, a)}:
      offers.rest(t, rest, j, id, f(i, a))

# LEMMA: an open offer of the lane j is one of a task that j runs
def offered(ts: Tasks(), +j: Nat, +k: Nat, +id: Nat, h: At(S.Tasks.offers(ts, j), k, id)) -> Offers(ts, j, id):
  match ts:
    case Nil{}:
      K.none.some(Nat, Offers(Nil{}, j, id), id, h)
    case Con{+t, +rest}:
      offers.app(t, rest, j, id, at.app(S.Task.offers(t, j), S.Tasks.offers(rest, j), k, id, h), +i => a => offered(rest, j, i, id, a))

# How often an offer is there
# ---------------------------

def le.add(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: Gc.Le(a, c), g: Gc.Le(b, d)) -> Gc.Le(Nat.add(a, b), Nat.add(c, d)):
  Li.lin([a, b, c, d], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, {==}, (h, (g, {==})))

def skip.le(+a: Nat, +b: Nat, +c: Nat, h: Gc.Le(a, c)) -> Gc.Le(a, Nat.add(b, c)):
  K.le.trans(a, c, Nat.add(b, c), h, K.le.right(b, c))

def entries.count(es: Entries(), +id: Nat) -> Gc.Le(Al.Count(S.Entries.open(es), id), Al.Count(S.Entries.ids(es), id)):
  match es:
    case Nil{}:
      {==}
    case Con{S.Entry{+i, _, S.Phase.open{}, _}, +rest}:
      le.add(L.Bit(Nat.is_eq(id, i)), Al.Count(S.Entries.open(rest), id), L.Bit(Nat.is_eq(id, i)), Al.Count(S.Entries.ids(rest), id), K.le.refl(L.Bit(Nat.is_eq(id, i))), entries.count(rest, id))
    case Con{S.Entry{+i, _, S.Phase.given{}, _}, +rest}:
      skip.le(Al.Count(S.Entries.open(rest), id), L.Bit(Nat.is_eq(id, i)), Al.Count(S.Entries.ids(rest), id), entries.count(rest, id))
    case Con{S.Entry{+i, _, S.Phase.self{_}, _}, +rest}:
      skip.le(Al.Count(S.Entries.open(rest), id), L.Bit(Nat.is_eq(id, i)), Al.Count(S.Entries.ids(rest), id), entries.count(rest, id))
    case Con{S.Entry.closed{_, _}, +rest}:
      entries.count(rest, id)

def app.le(+a: Nats(), +b: Nats(), +c: Nats(), +d: Nats(), +id: Nat, h: Gc.Le(Al.Count(a, id), Al.Count(c, id)), g: Gc.Le(Al.Count(b, id), Al.Count(d, id))) -> Gc.Le(Al.Count(L.On(a, b), id), Al.Count(L.On(c, d), id)):
  %Equal.sym(Nat, Al.Count(L.On(a, b), id), Nat.add(Al.Count(a, id), Al.Count(b, id)), L.count.app(a, b, id)) : Gc.Le(_, Al.Count(L.On(c, d), id))
  %Equal.sym(Nat, Al.Count(L.On(c, d), id), Nat.add(Al.Count(c, id), Al.Count(d, id)), L.count.app(c, d, id)) : Gc.Le(Nat.add(Al.Count(a, id), Al.Count(b, id)), _)
  le.add(Al.Count(a, id), Al.Count(b, id), Al.Count(c, id), Al.Count(d, id), h, g)

def right.le(+a: Nats(), +c: Nats(), +d: Nats(), +id: Nat, h: Gc.Le(Al.Count(a, id), Al.Count(d, id))) -> Gc.Le(Al.Count(a, id), Al.Count(L.On(c, d), id)):
  %Equal.sym(Nat, Al.Count(L.On(c, d), id), Nat.add(Al.Count(c, id), Al.Count(d, id)), L.count.app(c, d, id)) : Gc.Le(Al.Count(a, id), _)
  skip.le(Al.Count(a, id), Al.Count(c, id), Al.Count(d, id), h)

def pick.le(b: Bool, +xs: Nats(), +id: Nat) -> Gc.Le(Al.Count(Bool.pick(Nats(), b, xs, Nil{}), id), Al.Count(xs, id)):
  match b:
    case True{}:
      K.le.refl(Al.Count(xs, id))
    case False{}:
      K.le.of_zero(Al.Count(xs, id))

def task.count(h: S.Hand, +own: Maybe<&2, S.Own>, +p: S.Point, +es: Entries(), +j: Nat, +id: Nat) -> Gc.Le(Al.Count(S.Task.offers(S.Task{own, h, p, es}, j), id), Al.Count(S.Entries.open(es), id)):
  match h:
    case S.Hand.runs{+k}:
      pick.le(Nat.is_eq(k, j), S.Entries.open(es), id)
    case S.Hand.leaves{_}:
      K.le.of_zero(Al.Count(S.Entries.open(es), id))
    case S.Hand.left{}:
      K.le.of_zero(Al.Count(S.Entries.open(es), id))
    case S.Hand.parks{}:
      K.le.of_zero(Al.Count(S.Entries.open(es), id))

# the offers of one lane are open ones, and each open one is wanted
def offers.count(ts: Tasks(), +j: Nat, +id: Nat) -> Gc.Le(Al.Count(S.Tasks.offers(ts, j), id), Al.Count(N.Tasks.open(ts), id)):
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{+own, +h, +p, +es}, +rest}:
      app.le(S.Task.offers(S.Task{own, h, p, es}, j), S.Tasks.offers(rest, j), S.Entries.open(es), N.Tasks.open(rest), id, task.count(h, own, p, es, j, id), offers.count(rest, j, id))

def open.count(ts: Tasks(), +id: Nat) -> Gc.Le(Al.Count(N.Tasks.open(ts), id), Al.Count(S.Tasks.wants(ts), id)):
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{_, _, +p, +es}, +rest}:
      right.le(N.Tasks.open(Con{S.Task{None{}, S.Hand.left{}, p, es}, rest}), S.Point.ids(p), L.On(S.Entries.ids(es), S.Tasks.wants(rest)), id,
        app.le(S.Entries.open(es), N.Tasks.open(rest), S.Entries.ids(es), S.Tasks.wants(rest), id, entries.count(es, id), open.count(rest, id)))

def less.none(+xs: Nats(), +ys: Nats(), +id: Nat, le: Gc.Le(Al.Count(xs, id), Al.Count(ys, id)), h: No(S.Nats.has(ys, id))) -> No(S.Nats.has(xs, id)):
  L.none.has(xs, id, K.le.zero(Al.Count(xs, id), (%L.has.none(ys, id, h) : Gc.Le(Al.Count(xs, id), _); le)))

# nobody wants it, so it is no open offer
def open.none(+ts: Tasks(), +id: Nat, h: No(S.Nats.has(S.Tasks.wants(ts), id))) -> No(S.Nats.has(N.Tasks.open(ts), id)):
  less.none(N.Tasks.open(ts), S.Tasks.wants(ts), id, open.count(ts, id), h)

def offers.once(+ts: Tasks(), +j: Nat, +id: Nat, +o: L.Once(S.Tasks.wants(ts))) -> Gc.Le(Al.Count(S.Tasks.offers(ts, j), id), 1n):
  K.le.trans(Al.Count(S.Tasks.offers(ts, j), id), Al.Count(N.Tasks.open(ts), id), 1n, offers.count(ts, j, id),
    K.le.trans(Al.Count(N.Tasks.open(ts), id), Al.Count(S.Tasks.wants(ts), id), 1n, open.count(ts, id), L.once.count(S.Tasks.wants(ts), id, o)))

def has.if(b: Bool, +xs: Nats(), +id: Nat, +e: {S.Nats.has(xs, id) == b : Bool}, h: Gc.Le(1n, Al.Count(xs, id))) -> S.Yes(S.Nats.has(xs, id)):
  match b:
    case True{}:
      e
    case False{}:
      K.lt.zero(S.Yes(S.Nats.has(xs, id)), 0n, (%L.has.none(xs, id, e) : Gc.Le(1n, _); h))

# an offer of a lane is an open one
def at.open(+ts: Tasks(), +j: Nat, +k: Nat, +id: Nat, h: At(S.Tasks.offers(ts, j), k, id)) -> S.Yes(S.Nats.has(N.Tasks.open(ts), id)):
  has.if(S.Nats.has(N.Tasks.open(ts), id), N.Tasks.open(ts), id, {==}, K.le.trans(1n, Al.Count(S.Tasks.offers(ts, j), id), Al.Count(N.Tasks.open(ts), id), at.count(S.Tasks.offers(ts, j), k, id, h), offers.count(ts, j, id)))

# Who shows the offer with a number
# ---------------------------------

# the offer r of all, counted from the first lane on
def Spot(+xs: List<&2, U32>, +r: Nat) -> Data:
  Hp.Ex(Nat, j => Hp.Ex(Nat, k => Gc.And({Nat.add(As.Opens(As.First(j, xs)), k) == r : Nat}, S.Yes(Nat.is_lt(k, As.Open(Gr.Nth(j, xs)))))))

def spot.next(+x: U32, +rest: List<&2, U32>, +q: Nat, h: Spot(rest, q)) -> Spot(Con{x, rest}, Nat.add(As.Open(x), q)):
  match h:
    case (+j, (+k, (+e, l))):
      (1n+j, (k, (Equal.trans(Nat, Nat.add(Nat.add(As.Open(x), As.Opens(As.First(j, rest))), k), Nat.add(As.Open(x), Nat.add(As.Opens(As.First(j, rest)), k)), Nat.add(As.Open(x), q), K.add.assoc(As.Open(x), As.Opens(As.First(j, rest)), k),
        Equal.cong(Nat, Nat, z => Nat.add(As.Open(x), z), Nat.add(As.Opens(As.First(j, rest)), k), q, e)), l)))

def spot.if(b: Bool, +x: U32, +rest: List<&2, U32>, +r: Nat, +e: {Nat.is_lt(r, As.Open(x)) == b : Bool}, +h: Gc.Le(1n+r, Nat.add(As.Open(x), As.Opens(rest))), f: @+q: Nat -> Gc.Le(1n+q, As.Opens(rest)) -> Spot(rest, q)) -> Spot(Con{x, rest}, r):
  match b:
    case True{}:
      (0n, (r, ({==}, e)))
    case False{}:
      +o = As.Open(x)
      +q = Nat.sub(r, o)
      +s = {K.le.sub(o, r, K.lt.not(r, o, e)) : {Nat.add(o, q) == r : Nat}}
      (%s : Spot(Con{x, rest}, _); spot.next(x, rest, q, f(q, Li.lin([o, q, As.Opens(rest)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==},
        ((%Equal.sym(Nat, Nat.add(o, q), r, s) : Gc.Le(1n+_, Nat.add(o, As.Opens(rest))); h), {==})))))

def spot(xs: List<&2, U32>, +r: Nat, +h: Gc.Le(1n+r, As.Opens(xs))) -> Spot(xs, r):
  match xs:
    case Nil{}:
      K.ff(Spot(Nil{}, r), h)
    case Con{+x, +rest}:
      spot.if(Nat.is_lt(r, As.Open(x)), x, rest, r, {==}, h, +q => g => spot(rest, q, g))

# What the boards say
# -------------------

def seen.at(j: Nat, xs: List<&2, U32>, +l: Nat, +e: U32, +ts: Tasks(), +bs: Mm.Buffers, +two: Nat, +b: Bool, h: B.All.seen(xs, l, e, ts, bs, two, b)) -> B.Seen(Gr.Nth(j, xs), e, ts, bs, two, Nat.add(j, l), b):
  match j xs h:
    case _ Nil{} _:
      Inl{{==}}
    case 0n Con{_, _} Tuple{a, _}:
      a
    case 1n+(+p) Con{_, +rest} Tuple{_, r}:
      %K.add.succ(p, l) : B.Seen(Gr.Nth(p, rest), e, ts, bs, two, _, b)
      seen.at(p, rest, 1n+l, e, ts, bs, two, b, r)

# the offer k on the board of the lane j, which the tasks have too
def Shown(+k: Nat, +ts: Tasks(), +bs: Mm.Buffers, +two: Nat, +j: Nat, +b: Bool) -> Data:
  Hp.Ex(Nat, id => Gc.And(Bt.Slot.is(bs, two, j, Bt.Place(b, 1n+k), S.Bytes(id)), At(S.Tasks.offers(ts, j), k, id)))

def Listed(+ids: Nats(), +k: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +j: Nat) -> Data:
  Hp.Ex(Nat, id => Gc.And(Bt.Slot.is(bs, two, l, Bt.Place(b, 1n+Nat.add(k, j)), S.Bytes(id)), At(ids, k, id)))

def listed.next(+x: Nat, +ids: Nats(), +k: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +j: Nat, h: Listed(ids, k, bs, two, l, b, 1n+j)) -> Listed(Con{x, ids}, 1n+k, bs, two, l, b, j):
  match h:
    case (+id, (a, c)):
      (id, ((%K.add.succ(k, j) : Bt.Slot.is(bs, two, l, Bt.Place(b, 1n+_), S.Bytes(id)); a), c))

def listed(ids: Nats(), k: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +j: Nat, h: B.Records(ids, bs, two, l, b, j), f: S.Yes(Nat.is_lt(k, List.length(&2, Nat, ids)))) -> Listed(ids, k, bs, two, l, b, j):
  match ids k h:
    case Nil{} +k0 _:
      K.lt.zero(Listed(Nil{}, k0, bs, two, l, b, j), k0, f)
    case Con{+x, _} 0n Tuple{a, _}:
      (x, (a, {==}))
    case Con{+x, +rest} 1n+(+p) Tuple{_, r}:
      listed.next(x, rest, p, bs, two, l, b, j, listed(rest, p, bs, two, l, b, 1n+j, r, f))

def shown.at(+ids: Nats(), +ys: Nats(), +k: Nat, +ts: Tasks(), +bs: Mm.Buffers, +two: Nat, +j: Nat, +b: Bool, +eq: {S.Tasks.offers(ts, j) == List.append(&2, Nat, ids, ys) : Nats()}, h: Listed(ids, k, bs, two, j, b, 0n)) -> Shown(k, ts, bs, two, j, b):
  match h:
    case (+id, (a, c)):
      (id, ((%K.add.zero(k) : Bt.Slot.is(bs, two, j, Bt.Place(b, 1n+_), S.Bytes(id)); a), (%Equal.sym(Nats(), S.Tasks.offers(ts, j), List.append(&2, Nat, ids, ys), eq) : At(_, k, id); at.more(ids, ys, k, id, c))))

def shown(+x: U32, +k: Nat, +e: U32, +ts: Tasks(), +bs: Mm.Buffers, +two: Nat, +j: Nat, +b: Bool, h: B.Seen(x, e, ts, bs, two, j, b), +f: S.Yes(Nat.is_lt(k, As.Open(x)))) -> Shown(k, ts, bs, two, j, b):
  match h:
    case Inl{+z}:
      K.lt.zero(Shown(k, ts, bs, two, j, b), k, (%z : S.Yes(Nat.is_lt(k, As.Open(_))); f))
    case Inr{(S.Board{+free, +ids, +full, +pages}, (_, (((_, (+ys, +eq)), _), (_, (+ho, re)))))}:
      shown.at(ids, ys, k, ts, bs, two, j, b, eq, listed(ids, k, bs, two, j, b, 0n, re, (%ho : S.Yes(Nat.is_lt(k, _)); f)))

# a lane that shows that it is free has no task
def free.none(+x: U32, +e: U32, +ts: Tasks(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, h: B.Seen(x, e, ts, bs, two, l, b), +f: S.Yes(As.Free(x))) -> No(S.Nats.has(S.Tasks.lanes(ts), l)):
  match h:
    case Inl{+z}:
      K.ff(No(S.Nats.has(S.Tasks.lanes(ts), l)), (%z : S.Yes(As.Free(_)); f))
    case Inr{(S.Board{+free, +ids, +full, +pages}, (_, ((_, Inl{+q}), (+hf, _))))}:
      K.ff(No(S.Nats.has(S.Tasks.lanes(ts), l)), (%q : S.Yes(_); (%hf : S.Yes(_); f)))
    case Inr{(S.Board{+free, +ids, +full, +pages}, (_, ((_, Inr{a}), _)))}:
      K.not.t(S.Nats.has(S.Tasks.lanes(ts), l), a)

# The last dispatch is over
# -------------------------

def taken.none(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, +id: Nat, h: N.Taken(N.Turn{g, q, s, r, e, w}, w, bs, id)) -> Empty:
  match h:
    case (+xs, (+l, (+j, (+k, ((a, b), _))))):
      As.never(j, K.le.trans(1n+j, w, j, b, a))

def opens.first(+x: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, +owns: Nats(), h: Gc.Alt(S.Yes(Bool.not(S.Nats.has(owns, x))), N.Taken(N.Turn{g, q, s, r, e, w}, w, bs, x))) -> No(S.Nats.has(owns, x)):
  match h:
    case Inl{a}:
      K.not.t(S.Nats.has(owns, x), a)
    case Inr{a}:
      Empty.absurd(No(S.Nats.has(owns, x)), taken.none(g, q, s, r, e, w, bs, x, a))

def opens.if(c: Bool, +x: Nat, +rest: Nats(), +id: Nat, +owns: Nats(), +e: {Nat.is_eq(id, x) == c : Bool}, a: No(S.Nats.has(owns, x)), h: S.Yes(Bool.or(c, S.Nats.has(rest, id))), f: S.Yes(S.Nats.has(rest, id)) -> No(S.Nats.has(owns, id))) -> No(S.Nats.has(owns, id)):
  match c:
    case True{}:
      %Equal.sym(Nat, id, x, K.eq.nat(id, x, e)) : No(S.Nats.has(owns, _))
      a
    case False{}:
      f(h)

# LEMMA: between two dispatches nobody works for an open offer, and it has no value
def opens.at(ids: Nats(), +id: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, +owns: Nats(), h: N.Opens.now(ids, N.Turn{g, q, s, r, e, w}, w, owns, bs), i: S.Yes(S.Nats.has(ids, id))) -> No(S.Nats.has(owns, id)):
  match ids h:
    case Nil{} _:
      K.ff(No(S.Nats.has(owns, id)), i)
    case Con{+x, +rest} Tuple{a, +b}:
      opens.if(Nat.is_eq(id, x), x, rest, id, owns, {==}, opens.first(x, g, q, s, r, e, w, bs, owns, a), i, z => opens.at(rest, id, g, q, s, r, e, w, bs, owns, b, z))

def no.less(l: Nat, h: Gc.Le(1n+l, l)) -> S.Yes(Nat.is_lt(0n, 0n)):
  match l:
    case 0n:
      h
    case 1n+p:
      no.less(p, h)

# no lane from w0 on is one of the first w0
def due.none(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w0: Nat, +cs: S.Cells, +bs: Mm.Buffers, u: S.Task, h: N.Task.due(N.Turn{g, q, s, r, e, w0}, w0, cs, bs, u)) -> Empty:
  match u h:
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.runs{+l}, _, _} Tuple{Tuple{Tuple{a, b}, _}, _}:
      K.lt.zero(Empty, 0n, no.less(l, K.le.trans(1n+l, w0, l, b, a)))
    case S.Task{None{}, S.Hand.runs{_}, _, _} z:
      z
    case S.Task{None{}, S.Hand.parks{}, _, _} z:
      z
    case S.Task{None{}, S.Hand.leaves{_}, _, _} z:
      z
    case S.Task{None{}, S.Hand.left{}, _, _} z:
      z
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.parks{}, _, _} z:
      z
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.leaves{_}, _, _} z:
      z
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.left{}, _, _} z:
      z

def records.goes(+fr: Maybe<&2, N.Far>, p: S.Point, +own: Maybe<&2, S.Own>, +j: Nat, +es: Entries(), +g: N.Prog, +e: U32, +vs: Nats(), +cs: S.Cells, +bs: Mm.Buffers, h: N.Task.goes.far(fr, g, e, vs, cs, bs, S.Task{own, S.Hand.runs{j}, p, es})) -> S.Records.at(es, cs):
  match p h:
    case S.Point.call{_} Tuple{a, _}:
      a
    case S.Point.waits{_, _, _, _} z:
      Empty.absurd(S.Records.at(es, cs), z)

def leaves.none(+own: Maybe<&2, S.Own>, +j: Nat, +p: S.Point, +es: Entries(), +g: N.Prog, +b: U32, +e: U32, +vs: Nats(), +cs: S.Cells, +bs: Mm.Buffers, h: N.Task.leaves(g, b, e, vs, cs, bs, S.Task{own, S.Hand.runs{j}, p, es})) -> Empty:
  h

def left.none(+own: Maybe<&2, S.Own>, +j: Nat, +p: S.Point, +es: Entries(), +b: U32, +cs: S.Cells, +bs: Mm.Buffers, h: N.Task.left(b, cs, bs, S.Task{own, S.Hand.runs{j}, p, es})) -> Empty:
  h

def parks.none(own: Maybe<&2, S.Own>, +j: Nat, +p: S.Point, +es: Entries(), +g: N.Prog, +vs: Nats(), +cs: S.Cells, +bs: Mm.Buffers, h: N.Task.parks(g, vs, cs, bs, S.Task{own, S.Hand.runs{j}, p, es})) -> Empty:
  match own:
    case None{}:
      h
    case Some{_}:
      h

# a task that a lane runs has its records
def records.of(+fr: Maybe<&2, N.Far>, +own: Maybe<&2, S.Own>, +j: Nat, +p: S.Point, +es: Entries(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +vs: Nats(), +cs: S.Cells, +bs: Mm.Buffers, h: N.Task.now.far(fr, N.Turn{g, q, s, r, e, w}, w, vs, cs, bs, S.Task{own, S.Hand.runs{j}, p, es})) -> S.Records.at(es, cs):
  match h:
    case Inl{a}:
      records.goes(fr, p, own, j, es, g, e, vs, cs, bs, a)
    case Inr{Inl{a}}:
      Empty.absurd(S.Records.at(es, cs), due.none(g, q, s, r, e, w, cs, bs, S.Task{own, S.Hand.runs{j}, p, es}, a))
    case Inr{Inr{Inl{a}}}:
      Empty.absurd(S.Records.at(es, cs), leaves.none(own, j, p, es, g, r, e, vs, cs, bs, a))
    case Inr{Inr{Inr{Inl{a}}}}:
      Empty.absurd(S.Records.at(es, cs), leaves.none(own, j, p, es, g, N.Other(r), e, vs, cs, bs, a))
    case Inr{Inr{Inr{Inr{Inl{(a, _)}}}}}:
      Empty.absurd(S.Records.at(es, cs), left.none(own, j, p, es, r, cs, bs, a))
    case Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(S.Records.at(es, cs), parks.none(own, j, p, es, g, vs, cs, bs, a))

def record.split(as: Entries(), +more: Entries(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cs: S.Cells, h: S.Records.at(List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more}), cs)) -> S.Record.at(cs, id, S.Offer.frame(o), fs):
  match as h:
    case Nil{} Tuple{a, _}:
      a
    case Con{S.Entry{_, _, _, _}, +rest} Tuple{_, b}:
      record.split(rest, more, id, o, fs, cs, b)
    case Con{S.Entry.closed{_, _}, +rest} b:
      record.split(rest, more, id, o, fs, cs, b)

def now.at(+fr: Maybe<&2, N.Far>, ts: Tasks(), +u: S.Task, +t: N.Turn, +w: Nat, +vs: Nats(), +cs: S.Cells, +bs: Mm.Buffers, i: O.Has(ts, u), h: N.Tasks.now.far(fr, ts, t, w, vs, cs, bs)) -> N.Task.now.far(fr, t, w, vs, cs, bs, u):
  match ts i h:
    case Nil{} z _:
      Empty.absurd(N.Task.now.far(fr, t, w, vs, cs, bs, u), z)
    case Con{_, _} Inl{e} Tuple{a, _}:
      %e : N.Task.now.far(fr, t, w, vs, cs, bs, _)
      a
    case Con{_, +rest} Inr{j} Tuple{_, b}:
      now.at(fr, rest, u, t, w, vs, cs, bs, j, b)

def record.of(+fr: Maybe<&2, N.Far>, +ts: Tasks(), +j: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +vs: Nats(), +cs: S.Cells, +bs: Mm.Buffers, h: Offered(ts, j, id, o, fs), n: N.Tasks.now.far(fr, ts, N.Turn{g, q, s, r, e, w}, w, vs, cs, bs)) ->
  S.Record.at(cs, id, S.Offer.frame(o), fs):
  match h:
    case (+own, (+p, (+as, (+more, i)))):
      +es = {List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more}) : Entries()}
      record.split(as, more, id, o, fs, cs, records.of(fr, own, j, p, es, g, q, s, r, e, w, vs, cs, bs, now.at(fr, ts, S.Task{own, S.Hand.runs{j}, p, es}, N.Turn{g, q, s, r, e, w}, w, vs, cs, bs, i, n)))

# WHO GETS WHAT
# -------------

# the lane l gets the offer id, which is o at the frame of o on fs
type Got is Data:
  Got{l: Nat, id: Nat, o: S.Offer, fs: S.Frames()}

def Gots() -> Data:
  List<&2, Got>

# what does not change: xs: what the boards show; ts: the tasks between the two dispatches; b: the bank with these boards; vs: the offers with a value
type See is Data:
  See{xs: List<&2, U32>, ts: Tasks(), cs: S.Cells, bs: Mm.Buffers, two: Nat, b: Bool, vs: Nats()}

# the lane j shows it as its offer k
def Gives(v: See, +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +j: Nat, +k: Nat) -> Data:
  match v:
    case See{+xs, +ts, _, +bs, +two, +b, _}:
      Gc.And(As.Takes(xs, l, j, k), Gc.And(Bt.Slot.is(bs, two, j, Bt.Place(b, 1n+k), S.Bytes(id)), Gc.And(At(S.Tasks.offers(ts, j), k, id), Offered(ts, j, id, o, fs))))

# the lane was free, and nobody works for the offer
def Free(v: See, +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames()) -> Data:
  match v:
    case See{_, +ts, +cs, _, _, _, +vs}:
      Gc.And(S.Record.at(cs, id, S.Offer.frame(o), fs), Gc.And(No(S.Nats.has(S.Tasks.lanes(ts), l)), No(S.Nats.has(L.On(S.Tasks.owns(ts), vs), id))))

def Fact(+v: See, +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames()) -> Data:
  Gc.And(Hp.Ex(Nat, j => Hp.Ex(Nat, k => Gives(v, l, id, o, fs, j, k))), Free(v, l, id, o, fs))

# the lanes of gs are between lo and hi, one after the other
def Facts(gs: Gots(), +v: See, +lo: Nat, +hi: Nat) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Got{+l, +id, +o, +fs}, rest}:
      Gc.And(Gc.And(Gc.Le(lo, l), Gc.Le(1n+l, hi)), Gc.And(Fact(v, l, id, o, fs), Facts(rest, v, 1n+l, hi)))

def See.ts(v: See) -> Tasks():
  match v:
    case See{_, ts, _, _, _, _, _}:
      ts

def ids.has(as: Entries(), +more: Entries(), +id: Nat, +o: S.Offer, +fs: S.Frames()) -> S.Yes(S.Nats.has(S.Entries.ids(List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more})), id)):
  match as:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_eq(id, id), True{}, K.eq.refl(id)) : S.Yes(Bool.or(_, S.Nats.has(S.Entries.ids(more), id)))
      {==}
    case Con{S.Entry{+i, _, _, _}, +rest}:
      %Equal.sym(Bool, S.Nats.has(S.Entries.ids(List.append(&2, S.Entry, rest, Con{S.Entry{id, o, S.Phase.open{}, fs}, more})), id), True{}, ids.has(rest, more, id, o, fs)) : S.Yes(Bool.or(Nat.is_eq(id, i), _))
      K.or.t(Nat.is_eq(id, i))
    case Con{S.Entry.closed{_, _}, +rest}:
      ids.has(rest, more, id, o, fs)

# the lane that wants the value
def waiter(+ts: Tasks(), +j: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +once: L.Once(S.Tasks.wants(ts)), h: Offered(ts, j, id, o, fs)) -> {O.Waiter(ts, id) == 1n+j : Nat}:
  match h:
    case (+own, (+p, (+as, (+more, +i)))):
      +es = {List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more}) : Entries()}
      O.waiter(ts, S.Task{own, S.Hand.runs{j}, p, es}, id, i, O.right.has(S.Point.ids(p), S.Entries.ids(es), id, ids.has(as, more, id, o, fs)), once)

def same.lane(+xs: List<&2, U32>, +ts: Tasks(), +l: Nat, +m: Nat, +j: Nat, +i: Nat, +k: Nat, +h: Nat, +id: Nat, +e: {j == i : Nat}, a: As.Takes(xs, l, j, k), b: As.Takes(xs, m, i, h), p: At(S.Tasks.offers(ts, j), k, id), q: At(S.Tasks.offers(ts, i), h, id), +once: L.Once(S.Tasks.wants(ts))) -> {l == m : Nat}:
  +q2 = {(%Equal.sym(Nat, j, i, e) : At(S.Tasks.offers(ts, _), h, id); q) : At(S.Tasks.offers(ts, j), h, id)}
  +e2 = at.one(S.Tasks.offers(ts, j), k, h, id, p, q2, offers.once(ts, j, id, once))
  As.one.lane()(xs, l, m, j, k, a, (%Equal.sym(Nat, k, h, e2) : As.Takes(xs, m, j, _); (%Equal.sym(Nat, j, i, e) : As.Takes(xs, m, _, h); b)))

# LEMMA: one offer goes to one lane
def one.got(+v: See, +l: Nat, +m: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +u: S.Offer, +gs: S.Frames(), +once: L.Once(S.Tasks.wants(See.ts(v))), a: Fact(v, l, id, o, fs), b: Fact(v, m, id, u, gs)) -> {l == m : Nat}:
  match v a b:
    case See{+xs, +ts, +cs, +bs, +two, +c, +vs} Tuple{(+j, (+k, (+ta, (_, (+pa, +oa))))), _} Tuple{(+i, (+h, (+tb, (_, (+pb, +ob))))), _}:
      same.lane(xs, ts, l, m, j, i, k, h, id, K.succ.inj(j, i, Equal.trans(Nat, 1n+j, O.Waiter(ts, id), 1n+i, Equal.sym(Nat, O.Waiter(ts, id), 1n+j, waiter(ts, j, id, o, fs, once, oa)), waiter(ts, i, id, u, gs, once, ob))), ta, tb, pa, pb, once)

# The lanes, one after the other
# ------------------------------

def Got.in(gs: Gots(), +g: Got) -> Data:
  match gs:
    case Nil{}:
      Empty
    case Con{x, rest}:
      Gc.Alt({x == g : Got}, Got.in(rest, g))

# as N.Taker.now
def Done(+xs: List<&2, U32>, +gs: Gots(), +l: Nat) -> Data:
  Gc.Alt(No(As.Free(Gr.Nth(l, xs))), Gc.Alt(Gc.Le(As.Opens(xs), As.Frees(As.First(l, xs))), Hp.Ex(Nat, id => Hp.Ex(S.Offer, o => Hp.Ex(S.Frames(), fs => Got.in(gs, Got{l, id, o, fs}))))))

def Dones(n: Nat, +l: Nat, +xs: List<&2, U32>, +gs: Gots()) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Done(xs, gs, l), Dones(p, 1n+l, xs, gs))

def done.more(+xs: List<&2, U32>, +g: Got, +gs: Gots(), +l: Nat, h: Done(xs, gs, l)) -> Done(xs, Con{g, gs}, l):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{(+id, (+o, (+fs, i)))}}:
      Inr{Inr{(id, (o, (fs, Inr{i})))}}

def dones.more(n: Nat, +l: Nat, +xs: List<&2, U32>, +g: Got, +gs: Gots(), h: Dones(n, l, xs, gs)) -> Dones(n, l, xs, Con{g, gs}):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, b}:
      (done.more(xs, g, gs, l, a), dones.more(p, 1n+l, xs, g, gs, b))

def facts.less(gs: Gots(), +v: See, +lo: Nat, +hi: Nat, h: Facts(gs, v, 1n+lo, hi)) -> Facts(gs, v, lo, hi):
  match gs h:
    case Nil{} _:
      Unit{}
    case Con{Got{+l, +id, +o, +fs}, +rest} Tuple{Tuple{a, u}, b}:
      ((K.le.trans(lo, 1n+lo, l, K.le.right(1n, lo), a), u), b)

# n lanes from l on, up to hi
def Dealt(+n: Nat, +l: Nat, +v: See, +xs: List<&2, U32>, +hi: Nat) -> Data:
  Hp.Ex(Gots(), gs => Gc.And(Facts(gs, v, l, hi), Dones(n, l, xs, gs)))

def dealt.skip(+n: Nat, +l: Nat, +v: See, +xs: List<&2, U32>, +hi: Nat, a: Gc.Alt(No(As.Free(Gr.Nth(l, xs))), Gc.Le(As.Opens(xs), As.Frees(As.First(l, xs)))), h: Dealt(n, 1n+l, v, xs, hi)) -> Dealt(1n+n, l, v, xs, hi):
  match a h:
    case Inl{b} Tuple{+gs, (f, d)}:
      (gs, (facts.less(gs, v, l, hi, f), (Inl{b}, d)))
    case Inr{b} Tuple{+gs, (f, d)}:
      (gs, (facts.less(gs, v, l, hi, f), (Inr{Inl{b}}, d)))

def Some.fact(+v: See, +l: Nat) -> Data:
  Hp.Ex(Nat, id => Hp.Ex(S.Offer, o => Hp.Ex(S.Frames(), fs => Fact(v, l, id, o, fs))))

def dealt.gets(+n: Nat, +l: Nat, +v: See, +xs: List<&2, U32>, +hi: Nat, +u: Gc.Le(1n+l, hi), a: Some.fact(v, l), h: Dealt(n, 1n+l, v, xs, hi)) -> Dealt(1n+n, l, v, xs, hi):
  match a h:
    case Tuple{+id, (+o, (+fs, f))} Tuple{+gs, (r, d)}:
      (Con{Got{l, id, o, fs}, gs}, (((K.le.refl(l), u), (f, r)), (Inr{Inr{(id, (o, (fs, Inl{{==}})))}}, dones.more(n, 1n+l, xs, Got{l, id, o, fs}, gs, d))))

def dealt.some(c: Bool, +n: Nat, +l: Nat, +v: See, +xs: List<&2, U32>, +hi: Nat, +u: Gc.Le(1n+l, hi), +e: {Nat.is_le(As.Opens(xs), As.Frees(As.First(l, xs))) == c : Bool}, f: No(Nat.is_le(As.Opens(xs), As.Frees(As.First(l, xs)))) -> Some.fact(v, l), h: Dealt(n, 1n+l, v, xs, hi)) -> Dealt(1n+n, l, v, xs, hi):
  match c:
    case True{}:
      dealt.skip(n, l, v, xs, hi, Inr{e}, h)
    case False{}:
      dealt.gets(n, l, v, xs, hi, u, f(e), h)

def dealt.if(c: Bool, +n: Nat, +l: Nat, +v: See, +xs: List<&2, U32>, +hi: Nat, +u: Gc.Le(1n+l, hi), +e: {As.Free(Gr.Nth(l, xs)) == c : Bool}, f: S.Yes(As.Free(Gr.Nth(l, xs))) -> No(Nat.is_le(As.Opens(xs), As.Frees(As.First(l, xs)))) -> Some.fact(v, l), h: Dealt(n, 1n+l, v, xs, hi)) -> Dealt(1n+n, l, v, xs, hi):
  match c:
    case True{}:
      dealt.some(Nat.is_le(As.Opens(xs), As.Frees(As.First(l, xs))), n, l, v, xs, hi, u, {==}, f(e), h)
    case False{}:
      dealt.skip(n, l, v, xs, hi, Inl{e}, h)

# What makes a fact
# -----------------

def le.not(a: Nat, b: Nat, h: No(Nat.is_le(a, b))) -> Gc.Le(1n+b, a):
  match a b:
    case 0n +b0:
      K.ft(Gc.Le(1n+b0, 0n), (%K.le.of_zero(b0) : No(_); h))
    case 1n+a0 0n:
      K.le.of_zero(a0)
    case 1n+a0 1n+b0:
      le.not(a0, b0, h)

# the state between the two dispatches says all of this
def Known(+fr: Maybe<&2, N.Far>, v: See, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w0: Nat) -> Data:
  match v:
    case See{+xs, +ts, +cs, +bs, +two, +b, +vs}:
      Gc.And(B.All.seen(xs, 0n, e, ts, bs, two, b), Gc.And(N.Opens.now(N.Tasks.open(ts), N.Turn{g, q, s, r, e, w0}, w0, L.On(S.Tasks.owns(ts), vs), bs), Gc.And(N.Tasks.now.far(fr, ts, N.Turn{g, q, s, r, e, w0}, w0, vs, cs, bs), L.Once(S.Tasks.wants(ts)))))

def fact.of(+fr: Maybe<&2, N.Far>, +xs: List<&2, U32>, +ts: Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +vs: Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w0: Nat, +l: Nat, +id: Nat, +j: Nat, +k: Nat, +kn: Known(fr, See{xs, ts, cs, bs, two, b, vs}, g, q, s, r, e, w0), +none: No(S.Nats.has(S.Tasks.lanes(ts), l)),
  +tk: As.Takes(xs, l, j, k), +sl: Bt.Slot.is(bs, two, j, Bt.Place(b, 1n+k), S.Bytes(id)), +at: At(S.Tasks.offers(ts, j), k, id), h: Offers(ts, j, id)) -> Some.fact(See{xs, ts, cs, bs, two, b, vs}, l):
  match kn h:
    case Tuple{_, (+op, (+now, _))} Tuple{+o, (+fs, +of)}:
      (id, (o, (fs, ((j, (k, (tk, (sl, (at, of))))), (record.of(fr, ts, j, id, o, fs, g, q, s, r, e, w0, vs, cs, bs, of, now), (none, opens.at(N.Tasks.open(ts), id, g, q, s, r, e, w0, bs, L.On(S.Tasks.owns(ts), vs), op, at.open(ts, j, k, id, at))))))))

def fact.shown(+fr: Maybe<&2, N.Far>, +xs: List<&2, U32>, +ts: Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +vs: Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w0: Nat, +l: Nat, +j: Nat, +k: Nat, +kn: Known(fr, See{xs, ts, cs, bs, two, b, vs}, g, q, s, r, e, w0), +none: No(S.Nats.has(S.Tasks.lanes(ts), l)),
  +tk: As.Takes(xs, l, j, k), h: Shown(k, ts, bs, two, j, b)) -> Some.fact(See{xs, ts, cs, bs, two, b, vs}, l):
  match h:
    case (+id, (+sl, +at)):
      fact.of(fr, xs, ts, cs, bs, two, b, vs, g, q, s, r, e, w0, l, id, j, k, kn, none, tk, sl, at, offered(ts, j, k, id, at))

def fact.spot(+fr: Maybe<&2, N.Far>, +xs: List<&2, U32>, +ts: Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +vs: Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w0: Nat, +l: Nat, +kn: Known(fr, See{xs, ts, cs, bs, two, b, vs}, g, q, s, r, e, w0), +free: S.Yes(As.Free(Gr.Nth(l, xs))), h: Spot(xs, As.Frees(As.First(l, xs)))) ->
  Some.fact(See{xs, ts, cs, bs, two, b, vs}, l):
  match h:
    case (+j, (+k, (+eq, +lt))):
      +seen = K.p2.fst(B.All.seen(xs, 0n, e, ts, bs, two, b), Gc.And(N.Opens.now(N.Tasks.open(ts), N.Turn{g, q, s, r, e, w0}, w0, L.On(S.Tasks.owns(ts), vs), bs), Gc.And(N.Tasks.now.far(fr, ts, N.Turn{g, q, s, r, e, w0}, w0, vs, cs, bs), L.Once(S.Tasks.wants(ts)))), kn)
      fact.shown(fr, xs, ts, cs, bs, two, b, vs, g, q, s, r, e, w0, l, j, k, kn, free.none(Gr.Nth(l, xs), e, ts, bs, two, l, b, (%K.add.zero(l) : B.Seen(Gr.Nth(l, xs), e, ts, bs, two, _, b); seen.at(l, xs, 0n, e, ts, bs, two, b, seen)), free), (free, (eq, lt)),
        shown(Gr.Nth(j, xs), k, e, ts, bs, two, j, b, (%K.add.zero(j) : B.Seen(Gr.Nth(j, xs), e, ts, bs, two, _, b); seen.at(j, xs, 0n, e, ts, bs, two, b, seen)), lt))

# LEMMA: each free lane gets its offer, as long as there are offers
def deal(+fr: Maybe<&2, N.Far>, n: Nat, +xs: List<&2, U32>, +ts: Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +vs: Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w0: Nat, +l: Nat, +hi: Nat, +eq: {Nat.add(n, l) == hi : Nat}, +kn: Known(fr, See{xs, ts, cs, bs, two, b, vs}, g, q, s, r, e, w0)) -> Dealt(n, l, See{xs, ts, cs, bs, two, b, vs}, xs, hi):
  match n:
    case 0n:
      (Nil{}, (Unit{}, Unit{}))
    case 1n+(+p):
      dealt.if(As.Free(Gr.Nth(l, xs)), p, l, See{xs, ts, cs, bs, two, b, vs}, xs, hi, (%eq : Gc.Le(1n+l, _); K.le.right(p, l)), {==},
        +fy => +no => fact.spot(fr, xs, ts, cs, bs, two, b, vs, g, q, s, r, e, w0, l, kn, fy, spot(xs, As.Frees(As.First(l, xs)), le.not(As.Opens(xs), As.Frees(As.First(l, xs)), no))),
        deal(fr, p, xs, ts, cs, bs, two, b, vs, g, q, s, r, e, w0, 1n+l, hi, Equal.trans(Nat, Nat.add(p, 1n+l), 1n+Nat.add(p, l), hi, K.add.succ(p, l), eq), kn))
