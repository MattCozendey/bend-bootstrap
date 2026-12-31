import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_offer_real.bend as Of
import ./lanes_jumps.bend as J
import ./lanes_say.bend as Sy
import ./lanes_all.bend as Al
import ./lanes_all_lists.bend as L
import ./lanes_all_proof.bend as P
import ./lanes_all_more.bend as M
import ./lanes_steps.bend as Ts
import ./lanes_failed.bend as Fd

# The state after a lane gave its work back
# ===========================================
#
# The task of the lane is gone (Drop.fine of ./lanes_all.bend). What the lanes stand for is as before. The clauses of N.Others.now that speak of the lane itself and of the records: it is free, it still has to write its 3 into the
# other bank and nobody works for that offer any more, and no record says that there is a value without one.

def Nats() -> Data:
  List<&2, Nat>

def Tasks() -> Data:
  List<&2, S.Task>

def Work(+id: Nat, +o: S.Offer, +fs: S.Frames(), +h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>) -> S.Task:
  S.Task{Some{S.Own{id, o, fs}}, h, p, es}

# t: the program; xs and ys: the other tasks
def Before(+t: S.Task, +xs: Tasks(), +w: S.Task, +ys: Tasks()) -> Tasks():
  Con{t, Al.Tasks.at(xs, w, ys)}

def Now(+t: S.Task, +xs: Tasks(), +ys: Tasks()) -> Tasks():
  Con{t, List.append(&2, S.Task, xs, ys)}

# STATEMENT. what the tasks mean
def Means.law() -> Type:
  @+x: N.Turn -> @+t: S.Task -> @+xs: Tasks() -> @+w: S.Task -> @+ys: Tasks() -> @+ss: List<&2, S.Said> -> @+ck: Maybe<&2, Ss.Call> -> N.Means(x, S.All{Before(t, xs, w, ys), ss, ck}) -> N.Means(x, S.All{Now(t, xs, ys), ss, ck})

# The slice when the lane has saved its words after it failed (L.Save.code): it still has to say 3 of its own work, it has no work and no entry, and no word of the memory became 2. Failed of ./lanes_failed.bend says the first
# three and the last one before the save; the save writes the words 44 and 45
def Gone(+v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +id: Nat, +b: U32) -> Data:
  Gc.And(Gc.And(S.Link.is(u, two, G.At.echo(), Sy.Back(id, b)), Gc.And(S.Link.is(u, two, U32.inc(G.At.echo()), 3), S.Link.is(u, two, 17, 0))), Gc.And(Gc.And(S.Link.is(u, two, 44, 0), S.Link.is(u, two, 45, 0)), Fd.Never.two(v, u)))

# STATEMENT. bs, cs: the buffers before and after; v, u: the views of the lane l; o: how many lanes had their turn; b: the bank that this dispatch reads; notes: the words that nobody but the lanes with a note writes.
# The clause of the open offers (Opens.now) is asked for the buffers after
def Free.law() -> Type:
  @+x: N.Turn -> @+o: Nat -> @+t: S.Task -> @+xs: Tasks() -> @+ys: Tasks() -> @+id: Nat -> @+f: S.Offer -> @+fs: S.Frames() -> @+h: S.Hand -> @+p: S.Point -> @+es: List<&2, S.Entry> -> @+vs: Nats() -> @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+v: Mm.Buffers -> @+u: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+notes: List<&2, Gc.Spot> -> @+b: U32 ->
    S.Yes(S.Nats.once(List.append(&2, Nat, S.Tasks.owns(Before(t, xs, Work(id, f, fs, h, p, es), ys)), vs))) -> {Bool.or(U32.is_eq(b, 0), U32.is_eq(b, 1)) == True{} : Bool} -> S.View.of(bs, l, two, v) -> S.View.of(cs, l, two, u) -> Gone(v, u, two, id, b) -> Gc.Spots.has(notes, id, S.Record.words()) ->
      N.Opens.now(N.Tasks.open(Before(t, xs, Work(id, f, fs, h, p, es), ys)), x, o, List.append(&2, Nat, S.Tasks.owns(Before(t, xs, Work(id, f, fs, h, p, es), ys)), vs), cs) -> N.Records.quiet(S.Tasks.wants(Before(t, xs, Work(id, f, fs, h, p, es), ys)), vs, bs) ->
        Gc.And(N.Lane.free(two, u, cs, notes, S.Tasks.owns(Now(t, xs, ys)), S.Tasks.wants(Now(t, xs, ys)), vs), Gc.And(N.Echo.now(x, o, two, u, cs, notes, Now(t, xs, ys), vs), N.Records.quiet(S.Tasks.wants(Now(t, xs, ys)), vs, cs)))

# What the tasks mean
# -------------------

def real.less(xs: Tasks(), +w: S.Task, +ys: Tasks(), +bs: S.Blocks(), +s: Fl.Step, h: N.Owns.real(Al.Tasks.at(xs, w, ys), bs, s)) -> N.Owns.real(List.append(&2, S.Task, xs, ys), bs, s):
  match xs w h:
    case Nil{} S.Task{_, _, _, _} Tuple{_, h}:
      h
    case Con{S.Task{+own, _, _, _}, +rest} +w Tuple{a, h}:
      (a, real.less(rest, w, ys, bs, s, h))

def of.turn(x: N.Turn, +t: S.Task, +xs: Tasks(), +w: S.Task, +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, h: N.Means(x, S.All{Before(t, xs, w, ys), ss, ck})) -> N.Means(x, S.All{Now(t, xs, ys), ss, ck}):
  match x h:
    case N.Turn{+g, _, +s, _, _, _} Tuple{a, Tuple{r, k}}:
      (M.drop()(N.Prog.blocks(g))(s)(t)(xs)(w)(ys)(ss)(ck)(a), (real.less(Con{t, xs}, w, ys, N.Prog.blocks(g), s, r), k))

def means() -> Means.law():
  +x => +t => +xs => +w => +ys => +ss => +ck => h => of.turn(x, t, xs, w, ys, ss, ck, h)

# Lists of numbers
# ----------------

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def or.no(a: Bool, +b: Bool, e: No(a), f: No(b)) -> No(Bool.or(a, b)):
  match a:
    case True{}:
      e
    case False{}:
      f

def left.none(a: Nat, +b: Nat, h: {Nat.add(a, b) == 0n : Nat}) -> {a == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      L.not.none({1n+p == 0n : Nat}, Nat.add(p, b), h)

# id is in neither part
def parts.none(+as: Nats(), +cs: Nats(), +id: Nat, +h: {Al.Count(L.On(as, cs), id) == 0n : Nat}) -> K.P2({Al.Count(as, id) == 0n : Nat}, {Al.Count(cs, id) == 0n : Nat}):
  +e = {(%L.count.app(as, cs, id) : {_ == 0n : Nat}; h) : {Nat.add(Al.Count(as, id), Al.Count(cs, id)) == 0n : Nat}}
  (left.none(Al.Count(as, id), Al.Count(cs, id), e), L.add.none(Al.Count(as, id), Al.Count(cs, id), e))

def both.none(+as: Nats(), +cs: Nats(), +id: Nat, +a: {Al.Count(as, id) == 0n : Nat}, +c: {Al.Count(cs, id) == 0n : Nat}) -> {Al.Count(L.On(as, cs), id) == 0n : Nat}:
  %Equal.sym(Nat, Al.Count(L.On(as, cs), id), Nat.add(Al.Count(as, id), Al.Count(cs, id)), L.count.app(as, cs, id)) : {_ == 0n : Nat}
  %Equal.sym(Nat, Al.Count(as, id), 0n, a) : {Nat.add(_, Al.Count(cs, id)) == 0n : Nat}
  c

def no.owner.of(+zs: Tasks(), +ys: Tasks(), +id: Nat, +vs: Nats(), h: K.P2({Al.Count(S.Tasks.owns(zs), id) == 0n : Nat}, {Al.Count(L.On(S.Tasks.owns(ys), vs), id) == 0n : Nat})) -> S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(List.append(&2, S.Task, zs, ys)), id))):
  (+a, +b) = h
  +c = K.p2.fst({Al.Count(S.Tasks.owns(ys), id) == 0n : Nat}, {Al.Count(vs, id) == 0n : Nat}, parts.none(S.Tasks.owns(ys), vs, id, b))
  %Equal.sym(Nats(), S.Tasks.owns(List.append(&2, S.Task, zs, ys)), L.On(S.Tasks.owns(zs), S.Tasks.owns(ys)), P.owns.app(zs, ys)) : S.Yes(Bool.not(S.Nats.has(_, id)))
  %Equal.sym(Bool, S.Nats.has(L.On(S.Tasks.owns(zs), S.Tasks.owns(ys)), id), False{}, L.none.has(L.On(S.Tasks.owns(zs), S.Tasks.owns(ys)), id, both.none(S.Tasks.owns(zs), S.Tasks.owns(ys), id, a, c))) : S.Yes(Bool.not(_))
  {==}

# nobody works for the offer any more
def no.owner(+zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +ys: Tasks(), +vs: Nats(), +k: L.Once(L.On(S.Tasks.owns(Al.Tasks.at(zs, Work(id, o, fs, h, p, es), ys)), vs))) -> S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(List.append(&2, S.Task, zs, ys)), id))):
  +n = {L.rest.none(S.Tasks.owns(zs), id, L.On(S.Tasks.owns(ys), vs), M.owns.around(zs, Work(id, o, fs, h, p, es), ys, vs, k)) : {Al.Count(L.On(S.Tasks.owns(zs), L.On(S.Tasks.owns(ys), vs)), id) == 0n : Nat}}
  no.owner.of(zs, ys, id, vs, parts.none(S.Tasks.owns(zs), L.On(S.Tasks.owns(ys), vs), id, n))

# The open offers
# ---------------

def or.at(a: Bool, +b: Bool, +x: Bool, h: S.Yes(Bool.or(a, b)), f: S.Yes(b) -> S.Yes(x)) -> S.Yes(Bool.or(a, x)):
  match a:
    case True{}:
      {==}
    case False{}:
      f(h)

def has.app(as: Nats(), +cs: Nats(), +id: Nat) -> {S.Nats.has(L.On(as, cs), id) == Bool.or(S.Nats.has(as, id), S.Nats.has(cs, id)) : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Bool, S.Nats.has(L.On(rest, cs), id), Bool.or(S.Nats.has(rest, id), S.Nats.has(cs, id)), has.app(rest, cs, id)) : {Bool.or(Nat.is_eq(id, x), _) == Bool.or(Bool.or(Nat.is_eq(id, x), S.Nats.has(rest, id)), S.Nats.has(cs, id)) : Bool}
      Ts.or.assoc(Nat.is_eq(id, x), S.Nats.has(rest, id), S.Nats.has(cs, id))

def or.right(a: Bool) -> {Bool.or(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# what is open now was open before
def open.more(xs: Tasks(), +w: S.Task, +ys: Tasks(), +id: Nat, h: S.Yes(S.Nats.has(N.Tasks.open(List.append(&2, S.Task, xs, ys)), id))) -> S.Yes(S.Nats.has(N.Tasks.open(Al.Tasks.at(xs, w, ys)), id)):
  match xs w:
    case Nil{} S.Task{_, _, _, +es}:
      %Equal.sym(Bool, S.Nats.has(L.On(S.Entries.open(es), N.Tasks.open(ys)), id), Bool.or(S.Nats.has(S.Entries.open(es), id), S.Nats.has(N.Tasks.open(ys), id)), has.app(S.Entries.open(es), N.Tasks.open(ys), id)) : S.Yes(_)
      %Equal.sym(Bool, S.Nats.has(N.Tasks.open(ys), id), True{}, h) : S.Yes(Bool.or(S.Nats.has(S.Entries.open(es), id), _))
      or.right(S.Nats.has(S.Entries.open(es), id))
    case Con{S.Task{_, _, _, +es}, +rest} +w:
      +a = N.Tasks.open(List.append(&2, S.Task, rest, ys))
      +c = N.Tasks.open(Al.Tasks.at(rest, w, ys))
      %Equal.sym(Bool, S.Nats.has(L.On(S.Entries.open(es), c), id), Bool.or(S.Nats.has(S.Entries.open(es), id), S.Nats.has(c, id)), has.app(S.Entries.open(es), c, id)) : S.Yes(_)
      or.at(S.Nats.has(S.Entries.open(es), id), S.Nats.has(a, id), S.Nats.has(c, id), (%has.app(S.Entries.open(es), a, id) : S.Yes(_); h), g => open.more(rest, w, ys, id, g))

def Open.one(+x: N.Turn, +o: Nat, +owns: Nats(), +cs: Mm.Buffers, +id: Nat) -> Data:
  Gc.Alt(S.Yes(Bool.not(S.Nats.has(owns, id))), N.Taken(x, o, cs, id))

def open.if(c: Bool, +i: Nat, +rest: Nats(), +x: N.Turn, +o: Nat, +owns: Nats(), +cs: Mm.Buffers, +id: Nat, +e: {Nat.is_eq(id, i) == c : Bool}, a: Open.one(x, o, owns, cs, i), h: S.Yes(Bool.or(c, S.Nats.has(rest, id))), f: S.Yes(S.Nats.has(rest, id)) -> Open.one(x, o, owns, cs, id)) -> Open.one(x, o, owns, cs, id):
  match c:
    case True{}:
      %Equal.sym(Nat, id, i, K.eq.nat(id, i, e)) : Open.one(x, o, owns, cs, _)
      a
    case False{}:
      f(h)

def open.at(ids: Nats(), +x: N.Turn, +o: Nat, +owns: Nats(), +cs: Mm.Buffers, +id: Nat, a: N.Opens.now(ids, x, o, owns, cs), h: S.Yes(S.Nats.has(ids, id))) -> Open.one(x, o, owns, cs, id):
  match ids a:
    case Nil{} _:
      K.ff(Open.one(x, o, owns, cs, id), h)
    case Con{+i, +rest} Tuple{a, +more}:
      open.if(Nat.is_eq(id, i), i, rest, x, o, owns, cs, id, {==}, a, h, g => open.at(rest, x, o, owns, cs, id, more, g))

def owned(+zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +ys: Tasks(), +vs: Nats()) -> S.Yes(S.Nats.has(L.On(S.Tasks.owns(Al.Tasks.at(zs, Work(id, o, fs, h, p, es), ys)), vs), id)):
  +w = Work(id, o, fs, h, p, es)
  %Equal.sym(Bool, S.Nats.has(L.On(S.Tasks.owns(Al.Tasks.at(zs, w, ys)), vs), id), Bool.or(S.Nats.has(S.Tasks.owns(Al.Tasks.at(zs, w, ys)), id), S.Nats.has(vs, id)), has.app(S.Tasks.owns(Al.Tasks.at(zs, w, ys)), vs, id)) : S.Yes(_)
  %Equal.sym(Nats(), S.Tasks.owns(Al.Tasks.at(zs, w, ys)), L.On(S.Tasks.owns(zs), Con{id, S.Tasks.owns(ys)}), P.owns.at(zs, w, ys)) : S.Yes(Bool.or(S.Nats.has(_, id), S.Nats.has(vs, id)))
  %Equal.sym(Bool, S.Nats.has(L.On(S.Tasks.owns(zs), Con{id, S.Tasks.owns(ys)}), id), Bool.or(S.Nats.has(S.Tasks.owns(zs), id), Bool.or(Nat.is_eq(id, id), S.Nats.has(S.Tasks.owns(ys), id))), has.app(S.Tasks.owns(zs), Con{id, S.Tasks.owns(ys)}, id)) : S.Yes(Bool.or(_, S.Nats.has(vs, id)))
  %Equal.sym(Bool, Nat.is_eq(id, id), True{}, K.eq.refl(id)) : S.Yes(Bool.or(Bool.or(S.Nats.has(S.Tasks.owns(zs), id), Bool.or(_, S.Nats.has(S.Tasks.owns(ys), id))), S.Nats.has(vs, id)))
  %Equal.sym(Bool, Bool.or(S.Nats.has(S.Tasks.owns(zs), id), True{}), True{}, or.right(S.Nats.has(S.Tasks.owns(zs), id))) : S.Yes(Bool.or(_, S.Nats.has(vs, id)))
  {==}

def taken.only(+owns: Nats(), +x: N.Turn, +o: Nat, +cs: Mm.Buffers, +id: Nat, +h: S.Yes(S.Nats.has(owns, id)), a: Open.one(x, o, owns, cs, id)) -> N.Taken(x, o, cs, id):
  match a:
    case Inl{e}:
      K.ff(N.Taken(x, o, cs, id), (%h : S.Yes(Bool.not(_)); e))
    case Inr{t}:
      t

def open.now(c: Bool, +zs: Tasks(), +ys: Tasks(), +id: Nat, +f: S.Offer, +fs: S.Frames(), +h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +vs: Nats(), +x: N.Turn, +o: Nat, +cs: Mm.Buffers, +e: {S.Nats.has(N.Tasks.open(List.append(&2, S.Task, zs, ys)), id) == c : Bool},
    a: N.Opens.now(N.Tasks.open(Al.Tasks.at(zs, Work(id, f, fs, h, p, es), ys)), x, o, L.On(S.Tasks.owns(Al.Tasks.at(zs, Work(id, f, fs, h, p, es), ys)), vs), cs)) -> Gc.Alt(S.Yes(Bool.not(S.Nats.has(N.Tasks.open(List.append(&2, S.Task, zs, ys)), id))), N.Taken(x, o, cs, id)):
  match c:
    case False{}:
      Inl{(%Equal.sym(Bool, S.Nats.has(N.Tasks.open(List.append(&2, S.Task, zs, ys)), id), False{}, e) : S.Yes(Bool.not(_)); {==})}
    case True{}:
      +w = Work(id, f, fs, h, p, es)
      Inr{taken.only(L.On(S.Tasks.owns(Al.Tasks.at(zs, w, ys)), vs), x, o, cs, id, owned(zs, id, f, fs, h, p, es, ys, vs), open.at(N.Tasks.open(Al.Tasks.at(zs, w, ys)), x, o, L.On(S.Tasks.owns(Al.Tasks.at(zs, w, ys)), vs), cs, id, a, open.more(zs, w, ys, id, e)))}

# The records
# -----------

def seen(+v: Mm.Buffers, +bs: Mm.Buffers, +j: U32, e: Sc.Buffer.same(v, bs, 1)) -> {Me.Read(v, 1, j) == Me.Read(bs, 1, j) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, j)), Mm.Buffers.at(v, 1), Mm.Buffers.at(bs, 1), e)

def shared(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, h: S.View.of(bs, l, two, v)) -> Sc.Buffer.same(v, bs, 1):
  match h:
    case (_, (_, (e, _))):
      e

# from the buffers to the view, over the writes, and back
def word(+bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +j: U32, +e: Sc.Buffer.same(v, bs, 1), +f: Sc.Buffer.same(u, cs, 1), +n: Fd.Never.two(v, u), h: Fd.Quiet.at(bs, j)) -> Fd.Quiet.at(cs, j):
  %seen(u, cs, j, f) : Fd.Quiet.got(_)
  Fd.quiet(v, u, j, n, (%Equal.sym(Maybe<&2, U32>, Me.Read(v, 1, j), Me.Read(bs, 1, j), seen(v, bs, j, e)) : Fd.Quiet.got(_); h))

def record(+id: Nat, +vs: Nats(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +e: Sc.Buffer.same(v, bs, 1), +f: Sc.Buffer.same(u, cs, 1), +n: Fd.Never.two(v, u), h: Gc.Alt(S.Yes(S.Nats.has(vs, id)), N.Record.quiet(bs, id))) -> Gc.Alt(S.Yes(S.Nats.has(vs, id)), N.Record.quiet(cs, id)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, b}}:
      Inr{(word(bs, cs, v, u, U32.add(Ls.At(id), 2), e, f, n, a), word(bs, cs, v, u, U32.add(Ls.At(id), 3), e, f, n, b))}

def records(ids: Nats(), +vs: Nats(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +e: Sc.Buffer.same(v, bs, 1), +f: Sc.Buffer.same(u, cs, 1), +n: Fd.Never.two(v, u), h: N.Records.quiet(ids, vs, bs)) -> N.Records.quiet(ids, vs, cs):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, +rest} Tuple{a, h}:
      (record(id, vs, bs, cs, v, u, e, f, n, a), records(rest, vs, bs, cs, v, u, e, f, n, h))

def quiet.last(as: Nats(), +ds: Nats(), +vs: Nats(), +bs: Mm.Buffers, h: N.Records.quiet(L.On(as, ds), vs, bs)) -> N.Records.quiet(ds, vs, bs):
  match as h:
    case Nil{} h:
      h
    case Con{_, +rest} Tuple{_, h}:
      quiet.last(rest, ds, vs, bs, h)

# without the part ds
def quiet.less(as: Nats(), +ds: Nats(), +es: Nats(), +vs: Nats(), +bs: Mm.Buffers, h: N.Records.quiet(L.On(as, L.On(ds, es)), vs, bs)) -> N.Records.quiet(L.On(as, es), vs, bs):
  match as h:
    case Nil{} h:
      quiet.last(ds, es, vs, bs, h)
    case Con{+x, +rest} Tuple{a, h}:
      (a, quiet.less(rest, ds, es, vs, bs, h))

def wants.less(+zs: Tasks(), +w: S.Task, +ys: Tasks(), +vs: Nats(), +bs: Mm.Buffers, h: N.Records.quiet(S.Tasks.wants(Al.Tasks.at(zs, w, ys)), vs, bs)) -> N.Records.quiet(S.Tasks.wants(List.append(&2, S.Task, zs, ys)), vs, bs):
  %Equal.sym(Nats(), S.Tasks.wants(List.append(&2, S.Task, zs, ys)), L.On(S.Tasks.wants(zs), S.Tasks.wants(ys)), P.wants.app(zs, ys)) : N.Records.quiet(_, vs, bs)
  quiet.less(S.Tasks.wants(zs), Al.Task.wants(w), S.Tasks.wants(ys), vs, bs, (%P.wants.at(zs, w, ys) : N.Records.quiet(_, vs, bs); h))

# All of it
# ---------

def bank.if(p: Bool, q: Bool, +b: U32, +e: {U32.is_eq(b, 0) == p : Bool}, +f: {U32.is_eq(b, 1) == q : Bool}, h: {Bool.or(p, q) == True{} : Bool}) -> Gc.Alt({U32.add(2, b) == 2 : U32}, {U32.add(2, b) == 3 : U32}):
  match p q h:
    case True{} _ _:
      Inl{(%Equal.sym(U32, b, 0, Q.eq.of(b, 0, e)) : {U32.add(2, _) == 2 : U32}; {==})}
    case False{} True{} _:
      Inr{(%Equal.sym(U32, b, 1, Q.eq.of(b, 1, f)) : {U32.add(2, _) == 3 : U32}; {==})}
    case False{} False{} h:
      K.ff((Gc.Alt({U32.add(2, b) == 2 : U32}, {U32.add(2, b) == 3 : U32})), h)

def free.of(+x: N.Turn, +o: Nat, +zs: Tasks(), +ys: Tasks(), +id: Nat, +f: S.Offer, +fs: S.Frames(), +h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +vs: Nats(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +l: Nat, +notes: List<&2, Gc.Spot>, +b: U32,
  +k: L.Once(L.On(S.Tasks.owns(Al.Tasks.at(zs, Work(id, f, fs, h, p, es), ys)), vs)), +hb: {Bool.or(U32.is_eq(b, 0), U32.is_eq(b, 1)) == True{} : Bool}, +vv: S.View.of(bs, l, two, v), +vu: S.View.of(cs, l, two, u), fd: Gone(v, u, two, id, b), +nt: Gc.Spots.has(notes, id, S.Record.words()),
  +op: N.Opens.now(N.Tasks.open(Al.Tasks.at(zs, Work(id, f, fs, h, p, es), ys)), x, o, L.On(S.Tasks.owns(Al.Tasks.at(zs, Work(id, f, fs, h, p, es), ys)), vs), cs), +qu: N.Records.quiet(S.Tasks.wants(Al.Tasks.at(zs, Work(id, f, fs, h, p, es), ys)), vs, bs)) ->
    Gc.And(N.Lane.free(two, u, cs, notes, S.Tasks.owns(List.append(&2, S.Task, zs, ys)), S.Tasks.wants(List.append(&2, S.Task, zs, ys)), vs), Gc.And(N.Echo.now(x, o, two, u, cs, notes, List.append(&2, S.Task, zs, ys), vs), N.Records.quiet(S.Tasks.wants(List.append(&2, S.Task, zs, ys)), vs, cs))):
  match fd:
    case ((+e1, (+e2, +e3)), ((+e4, +e5), +nv)):
      +ts = List.append(&2, S.Task, zs, ys)
      (Inl{(e3, (e4, e5))}, (Inr{(id, (U32.add(2, b), (3, (e1, (e2, (bank.if(U32.is_eq(b, 0), U32.is_eq(b, 1), b, {==}, {==}, hb), (nt, (no.owner(zs, id, f, fs, h, p, es, ys, vs, k), Inl{({==}, open.now(S.Nats.has(N.Tasks.open(ts), id), zs, ys, id, f, fs, h, p, es, vs, x, o, cs, {==}, op))}))))))))},
        records(S.Tasks.wants(ts), vs, bs, cs, v, u, shared(bs, l, two, v, vv), shared(cs, l, two, u, vu), nv, wants.less(zs, Work(id, f, fs, h, p, es), ys, vs, bs, qu))))

def free() -> Free.law():
  +x => +o => +t => +xs => +ys => +id => +f => +fs => +h => +p => +es => +vs => +bs => +cs => +v => +u => +two => +l => +notes => +b => +k => +hb => +vv => +vu => fd => +nt => +op => +qu =>
    free.of(x, o, Con{t, xs}, ys, id, f, fs, h, p, es, vs, bs, cs, v, u, two, l, notes, b, k, hb, vv, vu, fd, nt, op, qu)
