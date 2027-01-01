# What stays of the state, in one
# ===============================
#
# UNFINISHED: statements, no proofs. See ./lanes_rest.bend. Two steps: from u and cs to w and cs2 with the same tasks and with holes at the lane l (Rest.law), then the holes are filled (Fill.law), also when the lane's own task is new.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_rest_cells.bend as Ce
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_root.bend as Ro

# this clause is of the first lane: when it has the turn, its owner says it again
def Not.first(l: Nat, p: Data) -> Data:
  match l:
    case 0n:
      Unit
    case 1n+_:
      p

# as N.Others.now, without the tasks in the hand of the lane l and without its clause among the lanes. us: the tasks that count
def Others.but(+nr: Maybe<&2, N.Far>, t: N.Turn, +l: Nat, +a: S.All, +us: Re.Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(Gc.And(Gc.And(S.Cells.fine(N.Prog.layout(g), cs), Gc.And(N.Cells.real(N.Prog.layout(g), bs, cs), Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), bs, cs))), Gc.And(Gc.And(N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), N.Spaces.few(N.Cells.lanes(cs))), S.All.once(a))),
        Gc.And(N.Tasks.now.far(nr, Re.Tasks.but(us, l), N.Turn{g, q, s, r, e, w}, 1n+l, S.Said.ids(N.All.said(a)), cs, bs), Gc.And(N.Saids.now(N.All.said(a), Con{l, S.Tasks.lanes(N.All.tasks(a))}, N.Turn{g, q, s, r, e, w}, 1n+l, cs, bs),
          Gc.And(Gc.And(Gc.And(N.Records.quiet(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), bs), N.Noted(N.Numbers(a), N.Cells.notes(cs))), Gc.And(N.Opens.now(N.Tasks.open(N.All.tasks(a)), N.Turn{g, q, s, r, e, w}, 1n+l, List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), S.Said.ids(N.All.said(a))), bs),
            Gc.And(N.Flags.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Tasks.lefts(N.All.tasks(a)), bs), N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Turn{g, q, s, r, e, w}, 1n+l, S.Tasks.owns(N.All.tasks(a)), bs)))),
            Gc.And(Not.first(l, N.Echo.now(N.Turn{g, q, s, r, e, w}, 1n+l, N.Prog.two(g), bs, bs, N.Cells.notes(cs), N.All.tasks(a), S.Said.ids(N.All.said(a)))),
              Re.Lanes.but(Nat.sub(N.Lanes.most(), 1n), l, N.Turn{g, q, s, r, e, w}, g, e, 1n+l, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, bs, p, k, c))))))

# as L.Body
def Body.but(+nr: Maybe<&2, N.Far>, t: N.Turn, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(Others.but(nr, N.Turn{g, q, s, r, e, w}, l, a, N.All.tasks(a), cs, bs, p, k, c), Gc.And(Gc.And(Gc.And(N.Boards.now(l, bs, N.Prog.two(g), r, e, N.All.tasks(a)), N.Lines(l, 0n, bs, N.Prog.two(g), r, e)), N.Boards.pages(Nat.sub(l, 1n), bs, N.Prog.two(g), r, e, cs, p, k, c)),
        Gc.And(Gc.And(N.Mode.but(l, bs, N.Prog.two(g), r, e, N.All.tasks(a), l, m), Gc.And(N.Done.mode(N.All.tasks(a), m), Gc.And(Not.first(l, N.New.now(bs, N.Prog.two(g), m)), N.Asked.now(bs, N.Prog.two(g), m)))), Gc.And(N.Memory.now(g, q, cs, bs, m, N.All.check(a)),
          Gc.And(Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), e), N.Root.now(bs, N.Prog.two(g))), Not.first(l, Gc.And(N.Root.idle(g, N.All.tasks(a), cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r)))), Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.mode(), m), Gc.And(N.Pieces.are(bs, N.Prog.two(g), m, p, k, c, cs), S.Yes(U32.is_lt(e, N.Epoch.top(m, N.All.check(a)))))))))))

# what L.Open.on says beside the body
def Reads(t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), bs), Gc.And(N.Deal.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), cs, bs), Gc.And(L.Heard.now(l, bs, N.Prog.two(g), w, cs, m, p, k, c), N.Read.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs)))),
        Gc.And(N.Said.first(l, N.Firsts(bs, N.Prog.two(g), r, e, w, m, p, k, c)), N.Banks.now(bs, N.Prog.two(g), r, l, w)))

# what the owner of the turn says of the records that it writes, from u to w. All of it is Unit when there are none
def Recs.right(+rs: Re.Recs(), +l: Nat, +a: S.All, +u: Mm.Buffers, +t: N.Turn, +w: Mm.Buffers) -> Data:
  +ts = N.All.tasks(a)
  +said = S.Said.ids(N.All.said(a))
  Gc.And(Re.Recs.harmless(rs, List.append(&2, Nat, S.Tasks.owns(Re.Tasks.but(ts, l)), S.Tasks.wants(Re.Tasks.but(ts, l))), u), Gc.And(Gc.And(Re.Recs.known(rs, List.append(&2, Nat, S.Tasks.owns(ts), List.append(&2, Nat, S.Tasks.wants(ts), said))), Rr.Works(rs, S.Tasks.owns(ts))),
    Gc.And(Rr.Values(rs, said), Gc.And(Rr.Quiets(rs, S.Tasks.wants(ts)), Rr.Marks(rs, List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), t, 1n+l, S.Tasks.owns(ts), w)))))

# all these numbers are records among the notes
def Ids.noted(+a: S.All, +cs: S.Cells) -> Data:
  +ts = N.All.tasks(a)
  Gc.And(Rr.Noted(S.Said.ids(N.All.said(a)), cs), Gc.And(Rr.Noted(S.Tasks.wants(ts), cs), Rr.Noted(List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), cs)))

# the words of the places that are new to tell
def Told.new(+g: N.Prog, +rs: Re.Recs(), +cs: S.Cells, +cs2: S.Cells, +w: Mm.Buffers) -> Data:
  Hp.Ex(Re.Spots(), js => Hp.Ex(Re.Spots(), ns => Hp.Ex(Re.Spots(), ks => Gc.And(Gc.And({Se.Cells.shown(cs2) == List.append(&2, Gc.Spot, js, Se.Cells.shown(cs)) : Re.Spots()}, Gc.And({N.Cells.notes(cs2) == List.append(&2, Gc.Spot, ns, ks) : Re.Spots()}, Re.All.had(ks, N.Cells.notes(cs)))),
    Se.Spots.told(Ce.Fresh(rs, List.append(&2, Gc.Spot, js, ns)), N.Prog.nums(g), N.Prog.marks(g), S.Cells.mem(cs2), w)))))

# LAW, open. All that is not of the lane l stays
def Rest.law() -> Type:
  @+nr: Maybe<&2, N.Far> -> @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers ->
    @+a: S.All -> @+w0: Nat -> @+m: U32 -> @+p: U32 -> @+k: U32 -> @+c: U32 -> Gc.Le(wd, 64n) -> Gc.Le(w0, 64n) -> S.Yes(U32.is_lt(r, 2)) ->
      Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) -> Re.Back.fine(l, g, rs, gone, cs, u) -> Re.Echo.right(g, l, ls, S.Tasks.owns(N.All.tasks(a)), u, w) -> Recs.right(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w) -> Ids.noted(a, cs) -> Ids.noted(a, cs2) -> Told.new(g, rs, cs, cs2, w) -> Ro.Grows(l, g, q, gone, cs, cs2, N.All.check(a)) -> Ro.Alone.right(l, g, r, gone, cs, cs2, u) -> Ro.Check.right(l, g, q, cs2, w, m, N.All.check(a)) ->
        L.Body.far(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c) -> Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, u, m, p, k, c) ->
          Gc.And(Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs2, w, m, p, k, c), Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs2, w, m, p, k, c))

# LAW. The same, when nothing is known yet of what the lane l has: a lane that decides has nothing of its own before its first pass ends
def Buts.law() -> Type:
  @+nr: Maybe<&2, N.Far> -> @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers ->
    @+a: S.All -> @+w0: Nat -> @+m: U32 -> @+p: U32 -> @+k: U32 -> @+c: U32 -> Gc.Le(wd, 64n) -> Gc.Le(w0, 64n) -> S.Yes(U32.is_lt(r, 2)) ->
      Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) -> Re.Back.fine(l, g, rs, gone, cs, u) -> Re.Echo.right(g, l, ls, S.Tasks.owns(N.All.tasks(a)), u, w) -> Recs.right(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w) -> Ids.noted(a, cs) -> Ids.noted(a, cs2) -> Told.new(g, rs, cs, cs2, w) -> Ro.Grows(l, g, q, gone, cs, cs2, N.All.check(a)) -> Ro.Alone.right(l, g, r, gone, cs, cs2, u) -> Ro.Check.right(l, g, q, cs2, w, m, N.All.check(a)) ->
        Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c) -> Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, u, m, p, k, c) ->
          Gc.And(Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs2, w, m, p, k, c), Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs2, w, m, p, k, c))

# a and b differ only in the task that the lane l has in its hand: what the others see of it is the same
def Alike(+a: S.All, +b: S.All, +l: Nat) -> Type:
  +ts = N.All.tasks(a)
  +us = N.All.tasks(b)
  Gc.And(Gc.And({Re.Tasks.but(ts, l) == Re.Tasks.but(us, l) : Re.Tasks()}, {S.Tasks.owns(ts) == S.Tasks.owns(us) : Re.Nats()}), Gc.And(Gc.And({S.Tasks.wants(ts) == S.Tasks.wants(us) : Re.Nats()}, {N.Tasks.open(ts) == N.Tasks.open(us) : Re.Nats()}),
    Gc.And({N.Tasks.lefts(ts) == N.Tasks.lefts(us) : Re.Nats()}, Gc.And({N.All.said(a) == N.All.said(b) : List<&2, S.Said>}, {N.All.check(a) == N.All.check(b) : Maybe<&2, Ss.Call>})))) & (@+j: Nat -> {S.Tasks.offers(ts, j) == S.Tasks.offers(us, j) : Re.Nats()})

# each task of ts that the lane l has in its hand holds
def Tasks.own(+nr: Maybe<&2, N.Far>, ts: Re.Tasks(), +l: Nat, +t: N.Turn, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{S.Task{+own, +h, +p, +es}, rest}:
      Gc.And(Gc.Alt(S.Yes(Re.Hand.not(Re.Hand.lanes(h), l)), N.Task.now.far(nr, t, 1n+l, said, cs, bs, S.Task{own, h, p, es})), Tasks.own(nr, rest, l, t, said, cs, bs))

# the clause of the lane l among the lanes: the first one has four of its own instead
def Slot.own(l: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +b: S.All, +cs: S.Cells, +bs: Mm.Buffers, +r: U32, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  match l:
    case 0n:
      Gc.And(Gc.And(N.Echo.now(t, 1n, N.Prog.two(g), bs, bs, N.Cells.notes(cs), N.All.tasks(b), S.Said.ids(N.All.said(b))), N.Root.idle(g, N.All.tasks(b), cs, bs)), Gc.And(N.New.now(bs, N.Prog.two(g), m), N.Echo.first(1n, bs, N.Prog.two(g), r)))
    case 1n++i:
      Gc.And(Re.Own.lane(t, g, e, 2n+i, N.All.tasks(b), S.Said.ids(N.All.said(b)), cs, bs, p, k, c, i), So.Gone.left(bs, N.Prog.two(g), e, S.Tasks.lanes(N.All.tasks(b)), 1n+i))

# LAW, open. With the lane's own two clauses the state is whole again. For a turn that stays in its call b is a. Alike does not see an entry that is no offer: so the owner says that it made none, or that the mode is many
def Fill.law() -> Type:
  @+nr: Maybe<&2, N.Far> -> @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+cs: S.Cells -> @+w: Mm.Buffers -> @+a: S.All -> @+b: S.All -> @+w0: Nat -> @+m: U32 -> @+p: U32 -> @+k: U32 -> @+c: U32 -> Alike(a, b, l) -> S.All.once(b) ->
    N.Done.mode(N.All.tasks(b), m) -> Gc.Alt({m == G.Mode.many() : U32}, S.Tasks.are_one(N.All.tasks(b))) -> Tasks.own(nr, N.All.tasks(b), l, N.Turn{g, q, s, r, e, wd}, S.Said.ids(N.All.said(b)), cs, w) -> Slot.own(l, N.Turn{g, q, s, r, e, wd}, g, e, b, cs, w, r, m, p, k, c) ->
      Gc.And(Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, w, m, p, k, c), Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, w, m, p, k, c)) -> L.Open.on.far(nr, N.Turn{g, q, s, r, e, wd}, l, w0, b, w)
