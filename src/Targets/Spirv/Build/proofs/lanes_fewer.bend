import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N

# A task goes away
# ================
#
# When a lane gives its work back, there is one task less, and nothing else is new. Each clause of ./lanes_now.bend that asks for a number of a task says that the number is not there, or says something of each one that is there.
# So with fewer numbers it still holds. ts: the tasks before, us: after.

def Nats() -> Data:
  List<&2, Nat>

def Tasks() -> Data:
  List<&2, S.Task>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(+xs: Nats(), +id: Nat) -> Data:
  Yes(Bool.not(S.Nats.has(xs, id)))

# each of xs is one of ys
def Fewer(xs: Nats(), +ys: Nats()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Gc.And(Yes(S.Nats.has(ys, x)), Fewer(rest, ys))

# Lists of numbers
# ----------------

def has.if(q: Bool, +id: Nat, +x: Nat, +more: Bool, +ys: Nats(), +e: {Nat.is_eq(id, x) == q : Bool}, a: Yes(S.Nats.has(ys, x)), h: Yes(Bool.or(q, more)), next: Yes(more) -> Yes(S.Nats.has(ys, id))) -> Yes(S.Nats.has(ys, id)):
  match q:
    case True{}:
      %Equal.sym(Nat, id, x, K.eq.nat(id, x, e)) : Yes(S.Nats.has(ys, _))
      a
    case False{}:
      next(h)

def has(xs: Nats(), +ys: Nats(), +id: Nat, f: Fewer(xs, ys), h: Yes(S.Nats.has(xs, id))) -> Yes(S.Nats.has(ys, id)):
  match xs f:
    case Nil{} _:
      K.ff(Yes(S.Nats.has(ys, id)), h)
    case Con{+x, +rest} Tuple{a, r}:
      has.if(Nat.is_eq(id, x), id, x, S.Nats.has(rest, id), ys, {==}, a, h, g => has(rest, ys, id, r, g))

def none.if(q: Bool, +xs: Nats(), +ys: Nats(), +id: Nat, +e: {S.Nats.has(xs, id) == q : Bool}, f: Fewer(xs, ys), n: No(ys, id)) -> Yes(Bool.not(q)):
  match q:
    case True{}:
      (%has(xs, ys, id, f, e) : Yes(Bool.not(_)); n)
    case False{}:
      {==}

# LEMMA: what is not among more is not among fewer
def none(+xs: Nats(), +ys: Nats(), +id: Nat, +f: Fewer(xs, ys), n: No(ys, id)) -> No(xs, id):
  none.if(S.Nats.has(xs, id), xs, ys, id, {==}, f, n)

def or.right(a: Bool, +b: Bool, h: Yes(b)) -> Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def more(xs: Nats(), +y: Nat, +ys: Nats(), f: Fewer(xs, ys)) -> Fewer(xs, Con{y, ys}):
  match xs f:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, r}:
      (or.right(Nat.is_eq(x, y), S.Nats.has(ys, x), a), more(rest, y, ys, r))

def self(xs: Nats()) -> Fewer(xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      ((%Equal.sym(Bool, Nat.is_eq(x, x), True{}, K.eq.refl(x)) : Yes(Bool.or(_, S.Nats.has(rest, x))); {==}), more(rest, x, rest, self(rest)))

def behind(as: Nats(), +xs: Nats(), +ys: Nats(), f: Fewer(xs, ys)) -> Fewer(xs, List.append(&2, Nat, as, ys)):
  match as:
    case Nil{}:
      f
    case Con{+a, +rest}:
      more(xs, a, List.append(&2, Nat, rest, ys), behind(rest, xs, ys, f))

def before.if(a: Bool, b: Bool, +c: Bool, h: Yes(Bool.or(a, b)), f: Yes(b) -> Yes(c)) -> Yes(Bool.or(a, c)):
  match a:
    case True{}:
      {==}
    case False{}:
      f(h)

def left(ys: Nats(), +zs: Nats(), +x: Nat, h: Yes(S.Nats.has(ys, x))) -> Yes(S.Nats.has(List.append(&2, Nat, ys, zs), x)):
  match ys:
    case Nil{}:
      K.ff(Yes(S.Nats.has(zs, x)), h)
    case Con{+y, +rest}:
      before.if(Nat.is_eq(x, y), S.Nats.has(rest, x), S.Nats.has(List.append(&2, Nat, rest, zs), x), h, g => left(rest, zs, x, g))

def ahead(xs: Nats(), +ys: Nats(), +zs: Nats(), f: Fewer(xs, ys)) -> Fewer(xs, List.append(&2, Nat, ys, zs)):
  match xs f:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, r}:
      (left(ys, zs, x, a), ahead(rest, ys, zs, r))

def app(xs: Nats(), +as: Nats(), +zs: Nats(), f: Fewer(xs, zs), g: Fewer(as, zs)) -> Fewer(List.append(&2, Nat, xs, as), zs):
  match xs f:
    case Nil{} _:
      g
    case Con{+x, +rest} Tuple{a, r}:
      (a, app(rest, as, zs, r, g))

# LEMMA: two parts, each with fewer
def both(+xs: Nats(), +ys: Nats(), +as: Nats(), +bs: Nats(), f: Fewer(xs, ys), g: Fewer(as, bs)) -> Fewer(List.append(&2, Nat, xs, as), List.append(&2, Nat, ys, bs)):
  app(xs, as, List.append(&2, Nat, ys, bs), ahead(xs, ys, bs, f), behind(ys, as, bs, g))

# LEMMA: the middle goes away
def middle(+as: Nats(), +ms: Nats(), +bs: Nats()) -> Fewer(List.append(&2, Nat, as, bs), List.append(&2, Nat, as, List.append(&2, Nat, ms, bs))):
  both(as, as, bs, List.append(&2, Nat, ms, bs), self(as), behind(ms, bs, bs, self(bs)))

# What the tasks have
# -------------------

def Few(+ts: Tasks(), +us: Tasks()) -> Data:
  Gc.And(Fewer(S.Tasks.owns(us), S.Tasks.owns(ts)), Gc.And(Fewer(S.Tasks.wants(us), S.Tasks.wants(ts)), Fewer(N.Tasks.open(us), N.Tasks.open(ts))))

def few.owns(+ts: Tasks(), +us: Tasks(), f: Few(ts, us)) -> Fewer(S.Tasks.owns(us), S.Tasks.owns(ts)):
  match f:
    case Tuple{a, _}:
      a

def few.wants(+ts: Tasks(), +us: Tasks(), f: Few(ts, us)) -> Fewer(S.Tasks.wants(us), S.Tasks.wants(ts)):
  match f:
    case Tuple{_, Tuple{a, _}}:
      a

def few.open(+ts: Tasks(), +us: Tasks(), f: Few(ts, us)) -> Fewer(N.Tasks.open(us), N.Tasks.open(ts)):
  match f:
    case Tuple{_, Tuple{_, a}}:
      a

# The clauses
# -----------

# the records are notes
def noted.at.if(q: Bool, +id: Nat, +x: Nat, +more: Bool, +notes: List<&2, Gc.Spot>, +e: {Nat.is_eq(id, x) == q : Bool}, a: Gc.Spots.has(notes, x, S.Record.words()), h: Yes(Bool.or(q, more)), next: Yes(more) -> Gc.Spots.has(notes, id, S.Record.words())) -> Gc.Spots.has(notes, id, S.Record.words()):
  match q:
    case True{}:
      %Equal.sym(Nat, id, x, K.eq.nat(id, x, e)) : Gc.Spots.has(notes, _, S.Record.words())
      a
    case False{}:
      next(h)

def noted.at(ys: Nats(), +notes: List<&2, Gc.Spot>, +id: Nat, n: N.Noted(ys, notes), h: Yes(S.Nats.has(ys, id))) -> Gc.Spots.has(notes, id, S.Record.words()):
  match ys n:
    case Nil{} _:
      K.ff(Gc.Spots.has(notes, id, S.Record.words()), h)
    case Con{+y, +rest} Tuple{a, r}:
      noted.at.if(Nat.is_eq(id, y), id, y, S.Nats.has(rest, id), notes, {==}, a, h, g => noted.at(rest, notes, id, r, g))

def noted(xs: Nats(), +ys: Nats(), +notes: List<&2, Gc.Spot>, f: Fewer(xs, ys), +n: N.Noted(ys, notes)) -> N.Noted(xs, notes):
  match xs f:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, r}:
      (noted.at(ys, notes, x, n, a), noted(rest, ys, notes, r, n))

# each wanted number is quiet
def Quiet.one(+id: Nat, +vs: Nats(), +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.Alt(S.Yes(S.Nats.has(vs, id)), N.Record.quiet(bs, id)), N.Record.needed(bs, id))

def quiet.if(q: Bool, +id: Nat, +x: Nat, +more: Bool, +vs: Nats(), +bs: Mm.Buffers, +e: {Nat.is_eq(id, x) == q : Bool}, a: Quiet.one(x, vs, bs), h: Yes(Bool.or(q, more)), next: Yes(more) -> Quiet.one(id, vs, bs)) -> Quiet.one(id, vs, bs):
  match q:
    case True{}:
      %Equal.sym(Nat, id, x, K.eq.nat(id, x, e)) : Quiet.one(_, vs, bs)
      a
    case False{}:
      next(h)

def quiet.at(ys: Nats(), +vs: Nats(), +bs: Mm.Buffers, +id: Nat, n: N.Records.quiet(ys, vs, bs), h: Yes(S.Nats.has(ys, id))) -> Quiet.one(id, vs, bs):
  match ys n:
    case Nil{} _:
      K.ff(Quiet.one(id, vs, bs), h)
    case Con{+y, +rest} Tuple{a, r}:
      quiet.if(Nat.is_eq(id, y), id, y, S.Nats.has(rest, id), vs, bs, {==}, a, h, g => quiet.at(rest, vs, bs, id, r, g))

def quiet(xs: Nats(), +ys: Nats(), +vs: Nats(), +bs: Mm.Buffers, f: Fewer(xs, ys), +n: N.Records.quiet(ys, vs, bs)) -> N.Records.quiet(xs, vs, bs):
  match xs f:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, r}:
      (quiet.at(ys, vs, bs, x, n, a), quiet(rest, ys, vs, bs, r, n))

# each open offer
def Open.one(+t: N.Turn, +o: Nat, +owns: Nats(), +bs: Mm.Buffers, +id: Nat) -> Data:
  Gc.Alt(No(owns, id), N.Taken(t, o, bs, id))

def open.if(q: Bool, +id: Nat, +x: Nat, +more: Bool, +t: N.Turn, +o: Nat, +owns: Nats(), +bs: Mm.Buffers, +e: {Nat.is_eq(id, x) == q : Bool}, a: Open.one(t, o, owns, bs, x), h: Yes(Bool.or(q, more)), next: Yes(more) -> Open.one(t, o, owns, bs, id)) -> Open.one(t, o, owns, bs, id):
  match q:
    case True{}:
      %Equal.sym(Nat, id, x, K.eq.nat(id, x, e)) : Open.one(t, o, owns, bs, _)
      a
    case False{}:
      next(h)

def open.at(ys: Nats(), +t: N.Turn, +o: Nat, +owns: Nats(), +bs: Mm.Buffers, +id: Nat, n: N.Opens.now(ys, t, o, owns, bs), h: Yes(S.Nats.has(ys, id))) -> Open.one(t, o, owns, bs, id):
  match ys n:
    case Nil{} _:
      K.ff(Open.one(t, o, owns, bs, id), h)
    case Con{+y, +rest} Tuple{a, r}:
      open.if(Nat.is_eq(id, y), id, y, S.Nats.has(rest, id), t, o, owns, bs, {==}, a, h, g => open.at(rest, t, o, owns, bs, id, r, g))

def open.less(+t: N.Turn, +o: Nat, +owns: Nats(), +less: Nats(), +bs: Mm.Buffers, +id: Nat, +f: Fewer(less, owns), h: Open.one(t, o, owns, bs, id)) -> Open.one(t, o, less, bs, id):
  match h:
    case Inl{n}:
      Inl{none(less, owns, id, f, n)}
    case Inr{k}:
      Inr{k}

def opens(xs: Nats(), +ys: Nats(), +t: N.Turn, +o: Nat, +owns: Nats(), +less: Nats(), +bs: Mm.Buffers, f: Fewer(xs, ys), +g: Fewer(less, owns), +n: N.Opens.now(ys, t, o, owns, bs)) -> N.Opens.now(xs, t, o, less, bs):
  match xs f:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, r}:
      (open.less(t, o, owns, less, bs, x, g, open.at(ys, t, o, owns, bs, x, n, a)), opens(rest, ys, t, o, owns, less, bs, r, g, n))

# each flag
def Flag.one(+lefts: Nats(), +bs: Mm.Buffers, +id: Nat) -> Data:
  Gc.Alt(S.Yes(S.Nats.has(lefts, id)), Gc.And(S.Note.is(bs, id, 6, 0), S.Note.is(bs, id, 7, 0)))

def flag.if(q: Bool, +id: Nat, +x: Nat, +more: Bool, +lefts: Nats(), +bs: Mm.Buffers, +e: {Nat.is_eq(id, x) == q : Bool}, a: Flag.one(lefts, bs, x), h: Yes(Bool.or(q, more)), next: Yes(more) -> Flag.one(lefts, bs, id)) -> Flag.one(lefts, bs, id):
  match q:
    case True{}:
      %Equal.sym(Nat, id, x, K.eq.nat(id, x, e)) : Flag.one(lefts, bs, _)
      a
    case False{}:
      next(h)

def flag.at(ys: Nats(), +lefts: Nats(), +bs: Mm.Buffers, +id: Nat, n: N.Flags.now(ys, lefts, bs), h: Yes(S.Nats.has(ys, id))) -> Flag.one(lefts, bs, id):
  match ys n:
    case Nil{} _:
      K.ff(Flag.one(lefts, bs, id), h)
    case Con{+y, +rest} Tuple{a, r}:
      flag.if(Nat.is_eq(id, y), id, y, S.Nats.has(rest, id), lefts, bs, {==}, a, h, g => flag.at(rest, lefts, bs, id, r, g))

# lefts: no lane had said that it leaves the task that goes away
def flags(xs: Nats(), +ys: Nats(), +lefts: Nats(), +bs: Mm.Buffers, f: Fewer(xs, ys), +n: N.Flags.now(ys, lefts, bs)) -> N.Flags.now(xs, lefts, bs):
  match xs f:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, r}:
      (flag.at(ys, lefts, bs, x, n, a), flags(rest, ys, lefts, bs, r, n))

# whether each of these offers has no result yet
def fresh.if(q: Bool, +id: Nat, +x: Nat, +more: Bool, +t: N.Turn, +o: Nat, +owns: Nats(), +bs: Mm.Buffers, +e: {Nat.is_eq(id, x) == q : Bool}, a: N.Fresh.one(t, o, owns, bs, x), h: Yes(Bool.or(q, more)), next: Yes(more) -> N.Fresh.one(t, o, owns, bs, id)) -> N.Fresh.one(t, o, owns, bs, id):
  match q:
    case True{}:
      %Equal.sym(Nat, id, x, K.eq.nat(id, x, e)) : N.Fresh.one(t, o, owns, bs, _)
      a
    case False{}:
      next(h)

def fresh.at(ys: Nats(), +t: N.Turn, +o: Nat, +owns: Nats(), +bs: Mm.Buffers, +id: Nat, n: N.Fresh.now(ys, t, o, owns, bs), h: Yes(S.Nats.has(ys, id))) -> N.Fresh.one(t, o, owns, bs, id):
  match ys n:
    case Nil{} _:
      K.ff(N.Fresh.one(t, o, owns, bs, id), h)
    case Con{+y, +rest} Tuple{a, r}:
      fresh.if(Nat.is_eq(id, y), id, y, S.Nats.has(rest, id), t, o, owns, bs, {==}, a, h, g => fresh.at(rest, t, o, owns, bs, id, r, g))

def fresh.less(t: N.Turn, +o: Nat, +owns: Nats(), +less: Nats(), +bs: Mm.Buffers, +id: Nat, +f: Fewer(less, owns), h: N.Fresh.one(t, o, owns, bs, id)) -> N.Fresh.one(t, o, less, bs, id):
  match t h:
    case N.Turn{_, _, _, _, _, _} Inl{a}:
      Inl{a}
    case N.Turn{_, _, _, _, _, _} Inr{Inl{Tuple{n, k}}}:
      Inr{Inl{(none(less, owns, id, f, n), k)}}
    case N.Turn{_, _, _, _, _, _} Inr{Inr{k}}:
      Inr{Inr{k}}

def freshes(xs: Nats(), +ys: Nats(), +t: N.Turn, +o: Nat, +owns: Nats(), +less: Nats(), +bs: Mm.Buffers, f: Fewer(xs, ys), +g: Fewer(less, owns), +n: N.Fresh.now(ys, t, o, owns, bs)) -> N.Fresh.now(xs, t, o, less, bs):
  match xs f:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, r}:
      (fresh.less(t, o, owns, less, bs, x, g, fresh.at(ys, t, o, owns, bs, x, n, a)), freshes(rest, ys, t, o, owns, less, bs, r, g, n))

# What a lane says a second time
# ------------------------------

def Said.first(+t: N.Turn, +o: Nat, +bs: Mm.Buffers, +ts: Tasks(), +said: Nats(), +id: Nat, +x: U32) -> Data:
  Gc.And(Gc.And({x == 3 : U32}, S.Yes(Bool.not(S.Nats.has(said, id)))), Gc.Alt(No(N.Tasks.open(ts), id), N.Taken(t, o, bs, id)))

def Said.next(+ts: Tasks(), +said: Nats(), +id: Nat, +x: U32) -> Data:
  Gc.And({x == 2 : U32}, Gc.Alt(S.Yes(S.Nats.has(said, id)), No(S.Tasks.wants(ts), id)))

def tells(+t: N.Turn, +o: Nat, +bs: Mm.Buffers, +ts: Tasks(), +us: Tasks(), +said: Nats(), +id: Nat, +x: U32, +f: Few(ts, us), h: Gc.Alt(Said.first(t, o, bs, ts, said, id, x), Said.next(ts, said, id, x))) -> Gc.Alt(Said.first(t, o, bs, us, said, id, x), Said.next(us, said, id, x)):
  match h:
    case Inl{Tuple{a, Inl{n}}}:
      Inl{(a, Inl{none(N.Tasks.open(us), N.Tasks.open(ts), id, few.open(ts, us, f), n)})}
    case Inl{Tuple{a, Inr{k}}}:
      Inl{(a, Inr{k})}
    case Inr{Tuple{k, Inl{a}}}:
      Inr{(k, Inl{a})}
    case Inr{Tuple{k, Inr{n}}}:
      Inr{(k, Inr{none(S.Tasks.wants(us), S.Tasks.wants(ts), id, few.wants(ts, us, f), n)})}

# LEMMA
def echo(+t: N.Turn, +o: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +ts: Tasks(), +us: Tasks(), +said: Nats(), +f: Few(ts, us), h: N.Echo.now(t, o, two, v, bs, notes, ts, said)) -> N.Echo.now(t, o, two, v, bs, notes, us, said):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+x, Tuple{a, Tuple{b, Tuple{c, Tuple{d, Tuple{n, e}}}}}}}}}:
      Inr{(id, (i, (x, (a, (b, (c, (d, (none(S.Tasks.owns(us), S.Tasks.owns(ts), id, few.owns(ts, us, f), n), tells(t, o, bs, ts, us, said, id, x, f, e)))))))))}

# A lane without a task
# ---------------------

# LEMMA
def free(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +ts: Tasks(), +us: Tasks(), +said: Nats(), +f: Few(ts, us), h: N.Lane.free(two, v, bs, notes, S.Tasks.owns(ts), S.Tasks.wants(ts), said)) -> N.Lane.free(two, v, bs, notes, S.Tasks.owns(us), S.Tasks.wants(us), said):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, Tuple{b, Tuple{+id, Tuple{+k, Tuple{c, Tuple{d, Tuple{e, Tuple{g, Tuple{n, Tuple{o, Tuple{p, Tuple{q, r}}}}}}}}}}}}}:
      Inr{(a, (b, (id, (k, (c, (d, (e, (g, (none(S.Tasks.wants(us), S.Tasks.wants(ts), id, few.wants(ts, us, f), n), (o, (p, (none(S.Tasks.owns(us), S.Tasks.owns(ts), id, few.owns(ts, us, f), q), r))))))))))))}

def Busy(+ts: Tasks(), +j: Nat) -> Bool:
  S.Nats.has(S.Tasks.lanes(ts), j)

def busy.free(+b: Bool, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +ts: Tasks(), +us: Tasks(), +said: Nats(), +f: Few(ts, us), h: Gc.Alt(S.Yes(b), N.Lane.free(two, v, bs, notes, S.Tasks.owns(ts), S.Tasks.wants(ts), said))) -> Gc.Alt(S.Yes(b), N.Lane.free(two, v, bs, notes, S.Tasks.owns(us), S.Tasks.wants(us), said)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{free(two, v, bs, notes, ts, us, said, f, a)}

# LEMMA: what the lane 1 + i has, when it has not the task that goes away
def lane(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Tasks(), +us: Tasks(), +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +n: U32, +c: U32, +i: Nat, +f: Few(ts, us), +y: {Busy(ts, 1n+i) == Busy(us, 1n+i) : Bool}, h: N.Lane.has(t, g, e, o, ts, said, cs, bs, v, p, n, c, i)) -> N.Lane.has(t, g, e, o, us, said, cs, bs, v, p, n, c, i):
  match h:
    case Tuple{a, Tuple{b, Tuple{d, k}}}:
      %y : Gc.And(N.Full.right(N.Prog.two(g), v), Gc.And(N.Echo.now(t, o, N.Prog.two(g), v, bs, N.Cells.notes(cs), us, said), Gc.And(Gc.Alt(S.Yes(_), N.Lane.free(N.Prog.two(g), v, bs, N.Cells.notes(cs), S.Tasks.owns(us), S.Tasks.wants(us), said)), N.Piece.now(g, e, i, cs, bs, v, p, n, c, _))))
      (a, (echo(t, o, N.Prog.two(g), v, bs, N.Cells.notes(cs), ts, us, said, f, b), (busy.free(Busy(ts, 1n+i), N.Prog.two(g), v, bs, N.Cells.notes(cs), ts, us, said, f, d), k)))
