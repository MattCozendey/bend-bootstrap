# What a lane did that gave its work up
# =====================================
#
# LEMMA went: the measure of ./lanes_went.bend does not see it: one task is in no hand any more, one word of a record that is no value changed, and the words of the first lane stay (Quiet of ./lanes_lost.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_gives_off.bend as Of
import ./lanes_lost.bend as Lo
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_state.bend as S
import ./lanes_turned.bend as T
import ./lanes_went.bend as We
import ./lanes_went_steps.bend as Ws

def Saids() -> Data:
  List<&2, S.Said>

def Ck() -> Data:
  Maybe<&2, Ss.Call>

def A(+t0: S.Task, +xs: Re.Tasks(), +ss: Saids(), +ck: Ck()) -> S.All:
  S.All{Con{t0, xs}, ss, ck}

# a task in no hand
def Dummy() -> S.Task:
  S.Task{None{}, S.Hand.left{}, S.Point.call{Ss.Call.done{Fl.Val.rfl{}}}, Nil{}}

# The memory
# ----------

def quiet.self(+two: Nat, +u: Mm.Buffers) -> Lo.Quiet(two, u, u):
  (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), ({==}, ({==}, {==})))

def before.mem(+two: Nat, +t: S.Task, +ys: Re.Tasks(), +ss: Saids(), +ck: Ck(), +u: Mm.Buffers, +w: Mm.Buffers, +q: Lo.Quiet(two, u, w)) -> {We.Before(two, A(t, ys, ss, ck), u) == We.Before(two, A(t, ys, ss, ck), w) : We.Nats()}:
  +b = {Lo.Bef(t, Nil{}, Dummy(), ys, ss, ck) : S.All}
  Equal.trans(We.Nats(), We.Before(two, A(t, ys, ss, ck), u), We.Before(two, b, u), We.Before(two, A(t, ys, ss, ck), w), Equal.sym(We.Nats(), We.Before(two, b, u), We.Before(two, A(t, ys, ss, ck), u), Lo.before.same(two, t, Nil{}, Dummy(), ys, ss, ck, u, u, quiet.self(two, u))), Lo.before.same(two, t, Nil{}, Dummy(), ys, ss, ck, u, w, q))

def place.mem(+two: Nat, +t: S.Task, +ys: Re.Tasks(), +ss: Saids(), +ck: Ck(), +u: Mm.Buffers, +w: Mm.Buffers, +q: Lo.Quiet(two, u, w)) -> {We.Place(two, A(t, ys, ss, ck), u) == We.Place(two, A(t, ys, ss, ck), w) : We.Nats()}:
  +b = {Lo.Bef(t, Nil{}, Dummy(), ys, ss, ck) : S.All}
  Equal.trans(We.Nats(), We.Place(two, A(t, ys, ss, ck), u), We.Place(two, b, u), We.Place(two, A(t, ys, ss, ck), w), Equal.sym(We.Nats(), We.Place(two, b, u), We.Place(two, A(t, ys, ss, ck), u), Lo.place.same(two, t, Nil{}, Dummy(), ys, ss, ck, u, u, quiet.self(two, u))), Lo.place.same(two, t, Nil{}, Dummy(), ys, ss, ck, u, w, q))

def after.mem(+two: Nat, +t: S.Task, +ys: Re.Tasks(), +ss: Saids(), +ck: Ck(), +r: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +q: Lo.Quiet(two, u, w)) -> {We.After(two, A(t, ys, ss, ck), r, u) == We.After(two, A(t, ys, ss, ck), r, w) : We.Nats()}:
  +b = {Lo.Bef(t, Nil{}, Dummy(), ys, ss, ck) : S.All}
  Equal.trans(We.Nats(), We.After(two, A(t, ys, ss, ck), r, u), We.After(two, b, r, u), We.After(two, A(t, ys, ss, ck), r, w), Equal.sym(We.Nats(), We.After(two, b, r, u), We.After(two, A(t, ys, ss, ck), r, u), Lo.after.same(two, t, Nil{}, Dummy(), ys, ss, ck, u, u, r, {==}, quiet.self(two, u))), Lo.after.same(two, t, Nil{}, Dummy(), ys, ss, ck, u, w, r, {==}, q))

# The tasks
# ---------

def before.tail(+two: Nat, t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: Saids(), ck: Ck(), +u: Mm.Buffers) -> {We.Before(two, A(t, xs, ss, ck), u) == We.Before(two, A(t, ys, ss, ck), u) : We.Nats()}:
  match t ck:
    case S.Task{_, _, _, _} None{}:
      {==}
    case S.Task{_, _, _, _} Some{_}:
      {==}

def place.tail(+two: Nat, t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: Saids(), +ck: Ck(), +u: Mm.Buffers) -> {We.Place(two, A(t, xs, ss, ck), u) == We.Place(two, A(t, ys, ss, ck), u) : We.Nats()}:
  match t:
    case S.Task{_, _, _, _}:
      {==}

def hands.if(b: Bool, +k: Nat, +j: Nat, +new: Bool, +x: Nat) -> {Bool.pick(Nat, We.Is.first(S.Hand.leaves{1n+j}), We.Hand.number(S.Hand.leaves{1n+j}, new), x) == Bool.pick(Nat, We.Is.first(T.Hand.if(b, 1n+j)), We.Hand.number(T.Hand.if(b, 1n+j), new), x) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def hands(xs: Re.Tasks(), +k: Nat, +i: Nat) -> {We.Hands(xs, i) == We.Hands(T.Tasks(1n+k, xs), i) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Task{_, S.Hand.runs{+l}, +p, _}, +r}:
      Equal.cong(Nat, Nat, x => Bool.pick(Nat, We.Is.first(S.Hand.runs{l}), We.Hand.number(S.Hand.runs{l}, We.Point.is_new(p)), x), We.Hands(r, i), We.Hands(T.Tasks(1n+k, r), i), hands(r, k, i))
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +r}:
      hands(r, k, i)
    case Con{S.Task{_, S.Hand.left{}, _, _}, +r}:
      hands(r, k, i)
    case Con{S.Task{_, S.Hand.leaves{0n}, +p, _}, +r}:
      {==}
    case Con{S.Task{+o, S.Hand.leaves{1n++j}, +p, +es}, +r}:
      Equal.trans(Nat, We.Hands(r, i), We.Hands(T.Tasks(1n+k, r), i), We.Hands(T.Tasks(1n+k, Con{S.Task{o, S.Hand.leaves{1n+j}, p, es}, r}), i), hands(r, k, i), hands.if(Nat.is_eq(1n+k, 1n+j), k, j, We.Point.is_new(p), We.Hands(T.Tasks(1n+k, r), i)))

def passes.if(b: Bool, +j: Nat, +p: S.Point, +x: Nat) -> {x == Bool.pick(Nat, We.Is.first(T.Hand.if(b, 1n+j)), We.Point.passes(p), x) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def passes(xs: Re.Tasks(), +k: Nat) -> {We.Passes(xs) == We.Passes(T.Tasks(1n+k, xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Task{_, S.Hand.runs{+l}, +p, _}, +r}:
      Equal.cong(Nat, Nat, x => Bool.pick(Nat, We.Is.first(S.Hand.runs{l}), We.Point.passes(p), x), We.Passes(r), We.Passes(T.Tasks(1n+k, r)), passes(r, k))
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +r}:
      passes(r, k)
    case Con{S.Task{_, S.Hand.left{}, _, _}, +r}:
      passes(r, k)
    case Con{S.Task{_, S.Hand.leaves{0n}, +p, _}, +r}:
      {==}
    case Con{S.Task{+o, S.Hand.leaves{1n++j}, +p, +es}, +r}:
      Equal.trans(Nat, We.Passes(r), We.Passes(T.Tasks(1n+k, r)), We.Passes(T.Tasks(1n+k, Con{S.Task{o, S.Hand.leaves{1n+j}, p, es}, r})), passes(r, k), passes.if(Nat.is_eq(1n+k, 1n+j), j, p, We.Passes(T.Tasks(1n+k, r))))

def after.tail(+two: Nat, t: S.Task, +xs: Re.Tasks(), +k: Nat, +ss: Saids(), +ck: Ck(), +r: Nat, +u: Mm.Buffers) -> {We.After(two, A(t, xs, ss, ck), r, u) == We.After(two, A(t, T.Tasks(1n+k, xs), ss, ck), r, u) : We.Nats()}:
  match t:
    case S.Task{+own, +h, +p, +es}:
      +i = We.At(two, u, G.At.idle())
      +t = {S.Task{own, h, p, es} : S.Task}
      %hands(xs, k, i) : {We.After(two, A(t, xs, ss, ck), r, u) == [_, We.Passes(Con{t, T.Tasks(1n+k, xs)}), r] : We.Nats()}
      Equal.cong(Nat, We.Nats(), x => [We.Hands(xs, i), Bool.pick(Nat, We.Is.first(h), We.Point.passes(p), x), r], We.Passes(xs), We.Passes(T.Tasks(1n+k, xs)), passes(xs, k))

# The jobs
# --------

def task(u: S.Task, +l: Nat, +bl: S.Blocks(), +had: Ws.Ids(), +had1: Ws.Ids(), +g: Ws.Grown(had, had1)) -> We.Task.went(bl, had, had1, u, T.Task(l, u), 0n):
  match u:
    case S.Task{+own, S.Hand.leaves{+j}, +p, +es}:
      Ws.stays(S.Task{own, S.Hand.leaves{j}, p, es}, bl, had, had1, g)
    case S.Task{+own, S.Hand.runs{+j}, +p, +es}:
      Ws.stays(S.Task{own, S.Hand.runs{j}, p, es}, bl, had, had1, g)
    case S.Task{+own, S.Hand.parks{}, +p, +es}:
      Ws.stays(S.Task{own, S.Hand.parks{}, p, es}, bl, had, had1, g)
    case S.Task{+own, S.Hand.left{}, +p, +es}:
      Ws.stays(S.Task{own, S.Hand.left{}, p, es}, bl, had, had1, g)

def jobs(us: Re.Tasks(), +l: Nat, +bl: S.Blocks(), +ts: Re.Tasks(), +xs: We.Names(), +had: Ws.Ids(), +had1: Ws.Ids(), h: Ws.Among(us, ts), +g: Ws.Grown(had, had1)) -> We.Jobs.went(T.Tasks(l, us), bl, ts, xs, had, had1):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{+u, +r} Tuple{a, b}:
      ((u, (0n, (Inl{a}, task(u, l, bl, had, had1, g)))), jobs(r, l, bl, ts, xs, had, had1, b, g))

# The step
# --------

# the offers that are lost are the same
def Losts(+ids: We.Nats(), +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  {We.Lost.of(ids, u) == We.Lost.of(ids, w) : We.Nats()}

def grown.up(xs: Ws.Ids(), +ys: Ws.Ids(), +y: Nat, h: Ws.Grown(xs, ys)) -> Ws.Grown(xs, Con{y, ys}):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, rest} Tuple{a, b}:
      ((%Equal.sym(Bool, S.Nats.has(ys, x), True{}, a) : {Bool.or(Nat.is_eq(x, y), _) == True{} : Bool}; K.or.t(Nat.is_eq(x, y))), grown.up(rest, ys, y, b))

def grown.all(xs: Ws.Ids()) -> Ws.Grown(xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      ((%Equal.sym(Bool, Nat.is_eq(x, x), True{}, K.eq.refl(x)) : {Bool.or(_, S.Nats.has(rest, x)) == True{} : Bool}; {==}), grown.up(rest, rest, x, grown.all(rest)))

def had(+ts: Re.Tasks(), +l: Nat, +ss: Saids(), +ck: Ck(), +u: Mm.Buffers, +w: Mm.Buffers, +ls: Losts(S.Tasks.wants(ts), u, w)) -> {We.Had(S.All{ts, ss, ck}, We.Lost(S.All{ts, ss, ck}, u)) == We.Had(S.All{T.Tasks(l, ts), ss, ck}, We.Lost(S.All{T.Tasks(l, ts), ss, ck}, w)) : We.Nats()}:
  +h = We.Had(S.All{ts, ss, ck}, We.Lost(S.All{ts, ss, ck}, u))
  %T.owns(ts, l) : {h == List.append(&2, Nat, _, List.append(&2, Nat, S.Said.ids(ss), We.Lost.of(S.Tasks.wants(T.Tasks(l, ts)), w))) : We.Nats()}
  %T.wants(ts, l) : {h == List.append(&2, Nat, S.Tasks.owns(ts), List.append(&2, Nat, S.Said.ids(ss), We.Lost.of(_, w))) : We.Nats()}
  %ls : {h == List.append(&2, Nat, S.Tasks.owns(ts), List.append(&2, Nat, S.Said.ids(ss), _)) : We.Nats()}
  {==}

def grown(+ts: Re.Tasks(), +l: Nat, +ss: Saids(), +ck: Ck(), +u: Mm.Buffers, +w: Mm.Buffers, +ls: Losts(S.Tasks.wants(ts), u, w)) -> Ws.Grown(We.Had(S.All{ts, ss, ck}, We.Lost(S.All{ts, ss, ck}, u)), We.Had(S.All{T.Tasks(l, ts), ss, ck}, We.Lost(S.All{T.Tasks(l, ts), ss, ck}, w))):
  +h = We.Had(S.All{ts, ss, ck}, We.Lost(S.All{ts, ss, ck}, u))
  %had(ts, l, ss, ck, u, w, ls) : Ws.Grown(h, _)
  grown.all(h)

def step(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +j: Nat, +k: Nat, +t0: S.Task, +xs: Re.Tasks(), +ss: Saids(), +ck: Ck(), +r: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +on: S.All.once(A(t0, xs, ss, ck)), +qu: Lo.Quiet(N.Prog.two(g), u, w), +ls: Losts(S.Tasks.wants(Con{t0, xs}), u, w)) ->
  We.Went(N.Turn{g, q, s, r0, e, wd}, 1n+j, A(t0, xs, ss, ck), r, u, S.All{T.Tasks(1n+k, Con{t0, xs}), ss, ck}, r, w):
  +two = N.Prog.two(g)
  +l = {1n+k : Nat}
  +ys = {T.Tasks(l, xs) : Re.Tasks()}
  +e0 = {Equal.sym(S.Task, T.Task(l, t0), t0, Of.first(t0, xs, ss, ck, k, on)) : {t0 == T.Task(l, t0) : S.Task}}
  +gr = {grown(Con{t0, xs}, l, ss, ck, u, w, ls) : Ws.Grown(We.Had(A(t0, xs, ss, ck), We.Lost(A(t0, xs, ss, ck), u)), We.Had(S.All{T.Tasks(l, Con{t0, xs}), ss, ck}, We.Lost(S.All{T.Tasks(l, Con{t0, xs}), ss, ck}, w)))}
  Ws.quiet(g, q, s, r0, e, wd, j, A(t0, xs, ss, ck), r, u, S.All{T.Tasks(l, Con{t0, xs}), ss, ck}, w, e0, gr, T.once(Con{t0, xs}, ss, ck, l, on),
    jobs(xs, l, N.Prog.blocks(g), xs, We.Free(A(t0, xs, ss, ck), We.Lost(A(t0, xs, ss, ck), u)), We.Had(A(t0, xs, ss, ck), We.Lost(A(t0, xs, ss, ck), u)), We.Had(S.All{T.Tasks(l, Con{t0, xs}), ss, ck}, We.Lost(S.All{T.Tasks(l, Con{t0, xs}), ss, ck}, w)), Ws.among.all(xs), gr),
    (%e0 : {We.Before(two, A(t0, xs, ss, ck), u) == We.Before(two, A(_, ys, ss, ck), w) : We.Nats()}; Equal.trans(We.Nats(), We.Before(two, A(t0, xs, ss, ck), u), We.Before(two, A(t0, ys, ss, ck), u), We.Before(two, A(t0, ys, ss, ck), w), before.tail(two, t0, xs, ys, ss, ck, u), before.mem(two, t0, ys, ss, ck, u, w, qu))),
    (%e0 : {We.Place(two, A(t0, xs, ss, ck), u) == We.Place(two, A(_, ys, ss, ck), w) : We.Nats()}; Equal.trans(We.Nats(), We.Place(two, A(t0, xs, ss, ck), u), We.Place(two, A(t0, ys, ss, ck), u), We.Place(two, A(t0, ys, ss, ck), w), place.tail(two, t0, xs, ys, ss, ck, u), place.mem(two, t0, ys, ss, ck, u, w, qu))),
    (%e0 : {We.After(two, A(t0, xs, ss, ck), r, u) == We.After(two, A(_, ys, ss, ck), r, w) : We.Nats()}; Equal.trans(We.Nats(), We.After(two, A(t0, xs, ss, ck), r, u), We.After(two, A(t0, ys, ss, ck), r, u), We.After(two, A(t0, ys, ss, ck), r, w), after.tail(two, t0, xs, k, ss, ck, r, u), after.mem(two, t0, ys, ss, ck, r, u, w, qu))))

# The program alone, when the first lane went back
# ------------------------------------------------

def Sees(+x: Bool, +a: S.All) -> S.All:
  Bool.pick(S.All, x, S.All.back(a), a)

def seen(x: Bool, ck: Ck(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +j: Nat, +k: Nat, +t0: S.Task, +xs: Re.Tasks(), +ss: Saids(), +r: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +on: S.All.once(A(t0, xs, ss, ck)), +qu: Lo.Quiet(N.Prog.two(g), u, w), +ls: Losts(S.Tasks.wants(Con{t0, xs}), u, w)) ->
  We.Went(N.Turn{g, q, s, r0, e, wd}, 1n+j, Sees(x, A(t0, xs, ss, ck)), r, u, Sees(x, S.All{T.Tasks(1n+k, Con{t0, xs}), ss, ck}), r, w):
  match x ck on:
    case False{} +ck +on:
      step(g, q, s, r0, e, wd, j, k, t0, xs, ss, ck, r, u, w, on, qu, ls)
    case True{} None{} +on:
      step(g, q, s, r0, e, wd, j, k, t0, xs, ss, None{}, r, u, w, on, qu, ls)
    case True{} Some{+c} _:
      step(g, q, s, r0, e, wd, j, k, S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}, Nil{}, Nil{}, None{}, r, u, w, ({==}, (Unit{}, ({==}, ({==}, {==})))), qu, {==})

# LEMMA
def went(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +j: Nat, +k: Nat, +t0: S.Task, +xs: Re.Tasks(), +ss: Saids(), +ck: Ck(), +r: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +on: S.All.once(A(t0, xs, ss, ck)), +qu: Lo.Quiet(N.Prog.two(g), u, w), +gr: Lo.Link.same(N.Prog.two(g), u, w, G.At.ground()), +ls: Losts(S.Tasks.wants(Con{t0, xs}), u, w)) ->
  We.Went(N.Turn{g, q, s, r0, e, wd}, 1n+j, We.Seen(N.Prog.two(g), A(t0, xs, ss, ck), u), r, u, We.Seen(N.Prog.two(g), S.All{T.Tasks(1n+k, Con{t0, xs}), ss, ck}, w), r, w):
  +two = N.Prog.two(g)
  %Lo.at.same(two, u, w, G.At.ground(), gr) : We.Went(N.Turn{g, q, s, r0, e, wd}, 1n+j, We.Seen(two, A(t0, xs, ss, ck), u), r, u, Sees(Nat.is_eq(_, U32.to_nat(0)), S.All{T.Tasks(1n+k, Con{t0, xs}), ss, ck}), r, w)
  seen(We.At.is(two, u, G.At.ground(), 0), ck, g, q, s, r0, e, wd, j, k, t0, xs, ss, r, u, w, on, qu, ls)
