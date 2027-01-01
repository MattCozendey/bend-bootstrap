# The offers that lanes take when a dispatch begins
# =================================================
#
# ./lanes_open.bend says what the tasks are when a dispatch begins: the lanes that had no work have the offers of the boards (With of ./lanes_given_tasks.bend). FACT deal: that is a step as ./lanes_went.bend counts it. It is progress when the first lane takes an offer, and no step up when only others do.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_owners.bend as O
import ./lanes_taken.bend as T
import ./lanes_given_tasks.bend as V
import ./lanes_went.bend as W
import ./lanes_went_steps.bend as St
import ./lanes_went_still.bend as Sl

# Each offer that is taken was free
# ---------------------------------

def Ins(gs: T.Gots(), +xs: W.Names()) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{T.Got{_, +id, +o, _}, rest}:
      Gc.And(W.In(xs, S.Named{id, o}), Ins(rest, xs))

def in.left(xs: W.Names(), +ys: W.Names(), +n: S.Named, h: W.In(xs, n)) -> W.In(List.append(&2, S.Named, xs, ys), n):
  match xs h:
    case Nil{} h:
      K.ff(W.In(ys, n), h)
    case Con{_, +r} Inl{e}:
      Inl{e}
    case Con{_, +r} Inr{i}:
      Inr{in.left(r, ys, n, i)}

def in.right(xs: W.Names(), +ys: W.Names(), +n: S.Named, h: W.In(ys, n)) -> W.In(List.append(&2, S.Named, xs, ys), n):
  match xs:
    case Nil{}:
      h
    case Con{_, +r}:
      Inr{in.right(r, ys, n, h)}

def in.if(b: Bool, +xs: W.Names(), +y: S.Named, +n: S.Named, h: W.In(xs, n)) -> W.In(Bool.pick(W.Names(), b, xs, Con{y, xs}), n):
  match b:
    case True{}:
      h
    case False{}:
      Inr{h}

def in.entries(as: List<&2, S.Entry>, +more: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +had: W.Nats(), +no: {S.Nats.has(had, id) == False{} : Bool}) -> W.In(W.Entries.free(List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more}), had), S.Named{id, o}):
  match as:
    case Nil{}:
      %Equal.sym(Bool, S.Nats.has(had, id), False{}, no) : W.In(Bool.pick(W.Names(), _, W.Entries.free(more, had), Con{S.Named{id, o}, W.Entries.free(more, had)}), S.Named{id, o})
      Inl{{==}}
    case Con{S.Entry{+i, +u, S.Phase.open{}, _}, +r}:
      in.if(S.Nats.has(had, i), W.Entries.free(List.append(&2, S.Entry, r, Con{S.Entry{id, o, S.Phase.open{}, fs}, more}), had), S.Named{i, u}, S.Named{id, o}, in.entries(r, more, id, o, fs, had, no))
    case Con{S.Entry{_, _, S.Phase.given{}, _}, +r}:
      in.entries(r, more, id, o, fs, had, no)
    case Con{S.Entry{_, _, S.Phase.self{_}, _}, +r}:
      in.entries(r, more, id, o, fs, had, no)
    case Con{S.Entry.closed{_, _}, +r}:
      in.entries(r, more, id, o, fs, had, no)

def in.tasks(ts: W.Tasks(), +u: S.Task, +had: W.Nats(), +n: S.Named, i: O.Has(ts, u), +h: W.In(W.Task.free(u, had), n)) -> W.In(W.Tasks.free(ts, had), n):
  match ts i:
    case Nil{} i:
      Empty.absurd(W.In(Nil{}, n), i)
    case Con{+x, +r} Inl{e}:
      in.left(W.Task.free(x, had), W.Tasks.free(r, had), n, (%Equal.sym(S.Task, x, u, e) : W.In(W.Task.free(_, had), n); h))
    case Con{+x, +r} Inr{i}:
      in.right(W.Task.free(x, had), W.Tasks.free(r, had), n, in.tasks(r, u, had, n, i, h))

# The new tasks
# -------------

def news(gs: T.Gots(), +bl: S.Blocks(), +ts: W.Tasks(), +xs: W.Names(), +had: W.Nats(), +had1: W.Nats(), h: Ins(gs, xs), +g: St.Grown(had, had1)) -> W.Jobs.went(V.News(gs), bl, ts, xs, had, had1):
  match gs h:
    case Nil{} _:
      Unit{}
    case Con{T.Got{+l, +id, +o, +fs}, +rest} Tuple{i, k}:
      ((S.Task.new(id, o, fs, l), (0n, (Inr{(id, (o, (fs, (l, (i, {==})))))}, St.stays(S.Task.new(id, o, fs, l), bl, had, had1, g)))), news(rest, bl, ts, xs, had, had1, k, g))

# Who had an offer has it
# -----------------------

def On(xs: W.Nats(), ys: W.Nats()) -> W.Nats():
  List.append(&2, Nat, xs, ys)

# What the first lane has
# -----------------------

def hands.con(+own: Maybe<&2, S.Own>, hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +r: W.Tasks(), +i: Nat, h: {S.Nats.has(S.Tasks.lanes(Con{S.Task{own, hd, p, es}, r}), 0n) == False{} : Bool}) ->
  Gc.And({W.Hands(Con{S.Task{own, hd, p, es}, r}, i) == W.Hands(r, i) : Nat}, {S.Nats.has(S.Tasks.lanes(r), 0n) == False{} : Bool}):
  match hd h:
    case S.Hand.runs{0n} h:
      K.ft(Gc.And({W.Hands(Con{S.Task{own, S.Hand.runs{0n}, p, es}, r}, i) == W.Hands(r, i) : Nat}, {S.Nats.has(S.Tasks.lanes(r), 0n) == False{} : Bool}), h)
    case S.Hand.runs{1n+_} h:
      ({==}, h)
    case S.Hand.leaves{0n} h:
      K.ft(Gc.And({W.Hands(Con{S.Task{own, S.Hand.leaves{0n}, p, es}, r}, i) == W.Hands(r, i) : Nat}, {S.Nats.has(S.Tasks.lanes(r), 0n) == False{} : Bool}), h)
    case S.Hand.leaves{1n+_} h:
      ({==}, h)
    case S.Hand.left{} h:
      ({==}, h)
    case S.Hand.parks{} h:
      ({==}, h)

# it has nothing to do
def hands.then(-f: W.Tasks() -> Nat, +a: W.Tasks(), +r: W.Tasks(), +n: Nat, h: Gc.And({f(a) == f(r) : Nat}, {S.Nats.has(S.Tasks.lanes(r), 0n) == False{} : Bool}), k: {S.Nats.has(S.Tasks.lanes(r), 0n) == False{} : Bool} -> {f(r) == n : Nat}) -> {f(a) == n : Nat}:
  match h:
    case Tuple{e, z}:
      Equal.trans(Nat, f(a), f(r), n, e, k(z))

def hands.none(ts: W.Tasks(), +i: Nat, h: {S.Nats.has(S.Tasks.lanes(ts), 0n) == False{} : Bool}) -> {W.Hands(ts, i) == W.Hands(Nil{}, i) : Nat}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{+own, +hd, +p, +es}, +r}:
      hands.then(ts0 => W.Hands(ts0, i), Con{S.Task{own, hd, p, es}, r}, r, W.Hands(Nil{}, i), hands.con(own, hd, p, es, r, i, h), k => hands.none(r, i, k))

# no lane of gs is the first one
def Past(gs: T.Gots()) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{T.Got{0n, _, _, _}, _}:
      Empty
    case Con{T.Got{1n+_, _, _, _}, rest}:
      Past(rest)

def past.hands(gs: T.Gots(), +r: W.Tasks(), +i: Nat, h: Past(gs)) -> {W.Hands(r, i) == W.Hands(V.And(V.News(gs), r), i) : Nat}:
  match gs h:
    case Nil{} _:
      {==}
    case Con{T.Got{0n, +id, +o, +fs}, +rest} h:
      Empty.absurd({W.Hands(r, i) == W.Hands(V.And(V.News(Con{T.Got{0n, id, o, fs}, rest}), r), i) : Nat}, h)
    case Con{T.Got{1n+_, _, _, _}, +rest} h:
      past.hands(rest, r, i, h)

def past.passes(gs: T.Gots(), +r: W.Tasks(), h: Past(gs)) -> {W.Passes(r) == W.Passes(V.And(V.News(gs), r)) : Nat}:
  match gs h:
    case Nil{} _:
      {==}
    case Con{T.Got{0n, +id, +o, +fs}, +rest} h:
      Empty.absurd({W.Passes(r) == W.Passes(V.And(V.News(Con{T.Got{0n, id, o, fs}, rest}), r)) : Nat}, h)
    case Con{T.Got{1n+_, _, _, _}, +rest} h:
      past.passes(rest, r, h)

# The step
# --------

def before(+two: Nat, u: S.Task, +r: W.Tasks(), +q: W.Tasks(), +ss: List<&2, S.Said>, ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers) -> {W.Before(two, S.All{Con{u, r}, ss, ck}, bs) == W.Before(two, S.All{Con{u, q}, ss, ck}, bs) : W.Nats()}:
  match u ck:
    case S.Task{_, _, _, _} None{}:
      {==}
    case S.Task{_, _, _, _} Some{_}:
      {==}

def place(+two: Nat, u: S.Task, +r: W.Tasks(), +q: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers) -> {W.Place(two, S.All{Con{u, r}, ss, ck}, bs) == W.Place(two, S.All{Con{u, q}, ss, ck}, bs) : W.Nats()}:
  match u:
    case S.Task{_, _, _, _}:
      {==}

def after(+two: Nat, u: S.Task, +gs: T.Gots(), +rest: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +bs: Mm.Buffers, +h: Past(gs)) -> {W.After(two, S.All{Con{u, rest}, ss, ck}, r, bs) == W.After(two, S.All{V.With(u, gs, rest), ss, ck}, r, bs) : W.Nats()}:
  match u:
    case S.Task{+own, +hd, +p, +es}:
      +i = {W.At(two, bs, G.At.idle()) : Nat}
      +pa = {S.All{Con{S.Task{own, hd, p, es}, rest}, ss, ck} : S.All}
      %past.hands(gs, rest, i, h) : {W.After(two, pa, r, bs) == [_, Bool.pick(Nat, W.Is.first(hd), W.Point.passes(p), W.Passes(V.And(V.News(gs), rest))), r] : W.Nats()}
      %past.passes(gs, rest, h) : {W.After(two, pa, r, bs) == [W.Hands(rest, i), Bool.pick(Nat, W.Is.first(hd), W.Point.passes(p), _), r] : W.Nats()}
      {==}

# the first lane has the first offer: it had nothing to do, and now it has work that is new
def falls(+two: Nat, u: S.Task, +id: Nat, +o: S.Offer, +fs: S.Frames(), +gs: T.Gots(), +rest: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +bs: Mm.Buffers, no: {S.Nats.has(S.Tasks.lanes(rest), 0n) == False{} : Bool}) ->
  W.Lex(W.After(two, S.All{Con{u, rest}, ss, ck}, r, bs), W.After(two, S.All{V.With(u, Con{T.Got{0n, id, o, fs}, gs}, rest), ss, ck}, q, bs), W.No()):
  match u o:
    case S.Task{+own, +hd, +p, +es} S.Offer{Fl.Frame{_, _}, _}:
      +i = {W.At(two, bs, G.At.idle()) : Nat}
      Inl{(%Equal.sym(Nat, W.Hands(rest, i), W.Hands(Nil{}, i), hands.none(rest, i, no)) : Gc.Le(67n, _); {==})}

def lex(xs: W.Nats(), -more: Data, h: more) -> W.Lex(xs, xs, more):
  match xs:
    case Nil{}:
      h
    case Con{_, +r}:
      Inr{({==}, lex(r, more, h))}

def lex.same(+xs: W.Nats(), +ys: W.Nats(), -more: Data, +e: {xs == ys : W.Nats()}, h: more) -> W.Lex(xs, ys, more):
  %e : W.Lex(xs, _, more)
  lex(xs, more, h)

# either the first lane takes one, or none of them is the first lane
def Takes(gs: T.Gots()) -> Data:
  Gc.Alt(Past(gs), Hp.Ex(Nat, id => Hp.Ex(S.Offer, o => Hp.Ex(S.Frames(), fs => Hp.Ex(T.Gots(), more => {gs == Con{T.Got{0n, id, o, fs}, more} : T.Gots()})))))

def past(gs: T.Gots(), +v: T.See, +lo: Nat, +hi: Nat, h: T.Facts(gs, v, 1n+lo, hi)) -> Past(gs):
  match gs h:
    case Nil{} _:
      Unit{}
    case Con{T.Got{0n, +id, +o, +fs}, +rest} Tuple{Tuple{a, _}, _}:
      K.ff(Past(Con{T.Got{0n, id, o, fs}, rest}), a)
    case Con{T.Got{1n++l, _, _, _}, +rest} Tuple{_, Tuple{_, k}}:
      past(rest, v, 1n+l, hi, k)

def takes(gs: T.Gots(), +v: T.See, +lo: Nat, +hi: Nat, h: T.Facts(gs, v, lo, hi)) -> Takes(gs):
  match gs h:
    case Nil{} _:
      Inl{Unit{}}
    case Con{T.Got{0n, +id, +o, +fs}, +rest} _:
      Inr{(id, (o, (fs, (rest, {==}))))}
    case Con{T.Got{1n++l, _, _, _}, +rest} Tuple{_, Tuple{_, k}}:
      Inl{past(rest, v, 1n+l, hi, k)}

def Losts(+ts: W.Tasks(), +bs: Mm.Buffers) -> W.Nats():
  W.Lost.of(S.Tasks.wants(ts), bs)

# the offers that somebody has: the lists of the two states
def had(+t: S.Task, +gs: T.Gots(), +rest: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers, g: St.Grown(W.Had(S.All{Con{t, rest}, ss, ck}, W.Lost(S.All{Con{t, rest}, ss, ck}, bs)), On(S.Tasks.owns(V.With(t, gs, rest)), On(S.Said.ids(ss), Losts(Con{t, rest}, bs))))) ->
  St.Grown(W.Had(S.All{Con{t, rest}, ss, ck}, W.Lost(S.All{Con{t, rest}, ss, ck}, bs)), W.Had(S.All{V.With(t, gs, rest), ss, ck}, W.Lost(S.All{V.With(t, gs, rest), ss, ck}, bs))):
  %Equal.sym(W.Nats(), S.Tasks.wants(V.With(t, gs, rest)), S.Tasks.wants(Con{t, rest}), V.wants.with(t, gs, rest)) : St.Grown(W.Had(S.All{Con{t, rest}, ss, ck}, W.Lost(S.All{Con{t, rest}, ss, ck}, bs)), On(S.Tasks.owns(V.With(t, gs, rest)), On(S.Said.ids(ss), W.Lost.of(_, bs))))
  g

def more.if(a: Bool, +b: Bool, +n: Bool, h: {Bool.or(a, b) == True{} : Bool}) -> {Bool.or(Bool.or(n, a), b) == True{} : Bool}:
  match a n:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      h

def or.assoc(a: Bool, +b: Bool, +c: Bool) -> {Bool.or(a, Bool.or(b, c)) == Bool.or(Bool.or(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def has.on(xs: W.Nats(), +ys: W.Nats(), +x: Nat) -> {S.Nats.has(On(xs, ys), x) == Bool.or(S.Nats.has(xs, x), S.Nats.has(ys, x)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +r}:
      %Equal.sym(Bool, S.Nats.has(On(r, ys), x), Bool.or(S.Nats.has(r, x), S.Nats.has(ys, x)), has.on(r, ys, x)) : {Bool.or(Nat.is_eq(x, y), _) == Bool.or(Bool.or(Nat.is_eq(x, y), S.Nats.has(r, x)), S.Nats.has(ys, x)) : Bool}
      or.assoc(Nat.is_eq(x, y), S.Nats.has(r, x), S.Nats.has(ys, x))

def grown.owns(xs: W.Nats(), +t: S.Task, +gs: T.Gots(), +rest: W.Tasks(), +ls: W.Nats(), h: St.Grown(xs, On(S.Tasks.owns(Con{t, rest}), ls))) -> St.Grown(xs, On(S.Tasks.owns(V.With(t, gs, rest)), ls)):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +r} Tuple{a, b}:
      +ns = {S.Nats.has(S.Tasks.owns(V.News(gs)), x) : Bool}
      +os = {S.Nats.has(S.Tasks.owns(Con{t, rest}), x) : Bool}
      ((%Equal.sym(Bool, S.Nats.has(On(S.Tasks.owns(V.With(t, gs, rest)), ls), x), Bool.or(S.Nats.has(S.Tasks.owns(V.With(t, gs, rest)), x), S.Nats.has(ls, x)), has.on(S.Tasks.owns(V.With(t, gs, rest)), ls, x)) : {_ == True{} : Bool}; %Equal.sym(Bool, S.Nats.has(S.Tasks.owns(V.With(t, gs, rest)), x), Bool.or(ns, os), V.owns.with(t, gs, rest, x)) : {Bool.or(_, S.Nats.has(ls, x)) == True{} : Bool}; more.if(os, S.Nats.has(ls, x), ns, (%has.on(S.Tasks.owns(Con{t, rest}), ls, x) : {_ == True{} : Bool}; a))), grown.owns(r, t, gs, rest, ls, b))

def grown(+t: S.Task, +gs: T.Gots(), +rest: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers) ->
  St.Grown(W.Had(S.All{Con{t, rest}, ss, ck}, W.Lost(S.All{Con{t, rest}, ss, ck}, bs)), W.Had(S.All{V.With(t, gs, rest), ss, ck}, W.Lost(S.All{V.With(t, gs, rest), ss, ck}, bs))):
  had(t, gs, rest, ss, ck, bs, grown.owns(W.Had(S.All{Con{t, rest}, ss, ck}, W.Lost(S.All{Con{t, rest}, ss, ck}, bs)), t, gs, rest, On(S.Said.ids(ss), Losts(Con{t, rest}, bs)), Sl.grown.all(W.Had(S.All{Con{t, rest}, ss, ck}, W.Lost(S.All{Con{t, rest}, ss, ck}, bs)))))

# the other lanes work on, and some have new work
def jobs(+bl: S.Blocks(), +t: S.Task, +gs: T.Gots(), +rest: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers, i: Ins(gs, W.Free(S.All{Con{t, rest}, ss, ck}, W.Lost(S.All{Con{t, rest}, ss, ck}, bs)))) -> St.Jobs(bl, S.All{Con{t, rest}, ss, ck}, bs, S.All{V.With(t, gs, rest), ss, ck}, bs):
  +a = {S.All{Con{t, rest}, ss, ck} : S.All}
  +b = {S.All{V.With(t, gs, rest), ss, ck} : S.All}
  +g = grown(t, gs, rest, ss, ck, bs)
  St.jobs.on(V.News(gs), rest, bl, rest, W.Free(a, W.Lost(a, bs)), W.Had(a, W.Lost(a, bs)), W.Had(b, W.Lost(b, bs)), news(gs, bl, rest, W.Free(a, W.Lost(a, bs)), W.Had(a, W.Lost(a, bs)), W.Had(b, W.Lost(b, bs)), i, g),
    St.stay(rest, bl, rest, W.Free(a, W.Lost(a, bs)), W.Had(a, W.Lost(a, bs)), W.Had(b, W.Lost(b, bs)), St.among.all(rest), g))

# FACT deal
def deal(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +t: S.Task, +gs: T.Gots(), +rest: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +bs: Mm.Buffers, o: S.All.once(S.All{V.With(t, gs, rest), ss, ck}), i: Ins(gs, W.Free(S.All{Con{t, rest}, ss, ck}, W.Lost(S.All{Con{t, rest}, ss, ck}, bs))),
  no: Gc.Alt(Past(gs), {S.Nats.has(S.Tasks.lanes(rest), 0n) == False{} : Bool}), k: Takes(gs)) -> Hp.Ex(Bool, m => W.Moved(m, N.Turn{g, x, s, r0, e, w}, S.All{Con{t, rest}, ss, ck}, r, bs, S.All{V.With(t, gs, rest), ss, ck}, r, bs)):
  match no k:
    case _ Inl{+p}:
      +two = {N.Prog.two(g) : Nat}
      +bl = {N.Prog.blocks(g) : S.Blocks()}
      +a = {S.All{Con{t, rest}, ss, ck} : S.All}
      +b = {S.All{V.With(t, gs, rest), ss, ck} : S.All}
      (False{}, St.quiet(g, x, s, r0, e, w, 0n, a, r, bs, b, bs, {==}, grown(t, gs, rest, ss, ck, bs), o, jobs(bl, t, gs, rest, ss, ck, bs, i), before(two, t, rest, V.And(V.News(gs), rest), ss, ck, bs), place(two, t, rest, V.And(V.News(gs), rest), ss, ck, bs), after(two, t, gs, rest, ss, ck, r, bs, p)))
    case Inl{z} Inr{Tuple{+id, Tuple{+of, Tuple{+fs, Tuple{+more, +q}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +bl = {N.Prog.blocks(g) : S.Blocks()}
      +a = {S.All{Con{t, rest}, ss, ck} : S.All}
      Empty.absurd(Hp.Ex(Bool, m => W.Moved(m, N.Turn{g, x, s, r0, e, w}, a, r, bs, S.All{V.With(t, gs, rest), ss, ck}, r, bs)), (%q : Past(_); z))
    case Inr{z} Inr{Tuple{+id, Tuple{+of, Tuple{+fs, Tuple{+more, +q}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +bl = {N.Prog.blocks(g) : S.Blocks()}
      +a = {S.All{Con{t, rest}, ss, ck} : S.All}
      +b = {S.All{V.With(t, gs, rest), ss, ck} : S.All}
      (True{}, St.forth(g, x, s, r0, e, w, 0n, a, r, bs, b, r, bs, St.root.stays(Con{t, rest}, V.With(t, gs, rest), bl, W.Had(a, W.Lost(a, bs)), W.Had(b, W.Lost(b, bs)), {==}, grown(t, gs, rest, ss, ck, bs)), o, jobs(bl, t, gs, rest, ss, ck, bs, i),
        lex.same(W.Before(two, a, bs), W.Before(two, b, bs), Gc.Alt(Gc.Le(1n, 0n), W.Lex(W.Place(two, a, bs), W.Place(two, b, bs), Gc.Alt(W.Jobs.fell(bl, a, W.Lost(a, bs), b, W.Lost(b, bs)), W.Lex(W.After(two, a, r, bs), W.After(two, b, r, bs), W.No())))), before(two, t, rest, V.And(V.News(gs), rest), ss, ck, bs),
          Inr{lex.same(W.Place(two, a, bs), W.Place(two, b, bs), Gc.Alt(W.Jobs.fell(bl, a, W.Lost(a, bs), b, W.Lost(b, bs)), W.Lex(W.After(two, a, r, bs), W.After(two, b, r, bs), W.No())), place(two, t, rest, V.And(V.News(gs), rest), ss, ck, bs),
            Inr{(%Equal.sym(T.Gots(), gs, Con{T.Got{0n, id, of, fs}, more}, q) : W.Lex(W.After(two, a, r, bs), W.After(two, S.All{V.With(t, _, rest), ss, ck}, r, bs), W.No()); falls(two, t, id, of, fs, more, rest, ss, ck, r, r, bs, z))})})))
