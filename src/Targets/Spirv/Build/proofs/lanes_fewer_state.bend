import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_lane_call.bend as Lc
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_rest_others.bend as Ot
import ./lanes_rest_whole.bend as Wh
import ./lanes_fewer.bend as Fw
import ./lanes_sole.bend as Ec

# The state without the work of one lane
# ======================================
#
# a: what the lanes stand for before the lane l gives its work back, b: after it. b has the tasks of a without that one, so only what the lane l has in its hand is different, and the lists of numbers got shorter. LEMMA fewer:
# when all that is not of the lane l holds with the tasks of a, and what is of the lane l holds with those of b, then the state holds with b. There are many lanes, as somebody works for an offer.

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Far() -> Data:
  Maybe<&2, N.Far>

# a clause on the first lane, that another lane keeps
def Not.first(l: Nat, C: Data) -> Data:
  match l:
    case 0n:
      Unit
    case 1n+_:
      C

# What is not of the lane l
# -------------------------

def Cells.but(+g: N.Prog, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Cells.fine(N.Prog.layout(g), cs), Gc.And(N.Cells.real(N.Prog.layout(g), bs, cs), Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), bs, cs))), Gc.And(N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), N.Spaces.few(N.Cells.lanes(cs))))

def Records.but(+t: N.Turn, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  +ts = N.All.tasks(a)
  +said = S.Said.ids(N.All.said(a))
  Gc.And(N.Saids.now(N.All.said(a), t, 1n+l, cs, bs), Gc.And(Gc.And(N.Records.quiet(S.Tasks.wants(ts), said, bs), N.Noted(N.Numbers(a), N.Cells.notes(cs))),
    Gc.And(N.Opens.now(N.Tasks.open(ts), t, 1n+l, List.append(&2, Nat, S.Tasks.owns(ts), said), bs), Gc.And(N.Flags.now(List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), N.Tasks.lefts(ts), bs), N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), t, 1n+l, S.Tasks.owns(ts), bs)))))

def Lanes.but(t: N.Turn, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      +ts = N.All.tasks(a)
      +said = S.Said.ids(N.All.said(a))
      Gc.And(Gc.And(Not.first(l, N.Echo.now(N.Turn{g, q, s, r, e, w}, 1n+l, N.Prog.two(g), bs, bs, N.Cells.notes(cs), ts, said)), Ec.Sole(N.Lanes.most(), bs, N.Prog.two(g), e)), Re.Lanes.but(Nat.sub(N.Lanes.most(), 1n), l, N.Turn{g, q, s, r, e, w}, g, e, 1n+l, ts, said, cs, bs, p, k, c))

def Boards.but(t: N.Turn, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Data:
  match t:
    case N.Turn{+g, _, _, +r, +e, _}:
      Gc.And(Gc.And(N.Boards.now(l, bs, N.Prog.two(g), r, e, N.All.tasks(a)), N.Lines(l, 0n, bs, N.Prog.two(g), r, e)), N.Boards.pages(Nat.sub(l, 1n), bs, N.Prog.two(g), r, e, cs, p, k, c))

def Root.but(t: N.Turn, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  match t:
    case N.Turn{+g, +q, _, +r, +e, _}:
      Gc.And(Gc.And(N.Done.mode(N.All.tasks(a), m), N.Memory.now(g, q, cs, bs, m, N.All.check(a))), Gc.And(Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), e), N.Root.now(bs, N.Prog.two(g))), Gc.And(Not.first(l, N.Root.idle(g, N.All.tasks(a), cs, bs)), Not.first(l, N.Echo.first(1n, bs, N.Prog.two(g), r)))),
        Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.mode(), m), Gc.And(N.Pieces.are(bs, N.Prog.two(g), m, p, k, c, cs), S.Yes(U32.is_lt(e, N.Epoch.top(m, N.All.check(a))))))))

def Reads.but(t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), bs), Gc.And(N.Deal.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), cs, bs), Gc.And(L.Heard.now(l, bs, N.Prog.two(g), w, cs, m, p, k, c), N.Read.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs)))),
        Gc.And(N.Said.first(l, N.Firsts(bs, N.Prog.two(g), r, e, w, m, p, k, c)), N.Banks.now(bs, N.Prog.two(g), r, l, w)))

def Two.prog(t: N.Turn) -> N.Prog:
  match t:
    case N.Turn{g, _, _, _, _, _}:
      g

def But(+i: Far(), +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(Cells.but(Two.prog(t), cs, bs), Gc.And(N.Tasks.now.far(i, Re.Tasks.but(N.All.tasks(a), l), t, 1n+l, S.Said.ids(N.All.said(a)), cs, bs), Gc.And(Records.but(t, l, a, cs, bs),
    Gc.And(Lanes.but(t, l, a, cs, bs, p, k, c), Gc.And(Boards.but(t, l, a, cs, bs, p, k, c), Gc.And(Root.but(t, l, a, cs, bs, m, p, k, c), Reads.but(t, l, w0, a, cs, bs, m, p, k, c)))))))

# What is of the lane l
# ---------------------

# as Tasks.own of ./lanes_rest_all.bend, with the turns of the first lane
def Tasks.own(ts: Re.Tasks(), +i: Far(), +l: Nat, +t: N.Turn, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{S.Task{+own, +h, +p, +es}, rest}:
      Gc.And(Gc.Alt(S.Yes(Re.Hand.not(Re.Hand.lanes(h), l)), N.Task.now.far(i, t, 1n+l, said, cs, bs, S.Task{own, h, p, es})), Tasks.own(rest, i, l, t, said, cs, bs))

def Slot.own(l: Nat, t: N.Turn, +b: S.All, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Data:
  match l t:
    case 0n N.Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(N.Echo.now(N.Turn{g, q, s, r, e, w}, 1n, N.Prog.two(g), bs, bs, N.Cells.notes(cs), N.All.tasks(b), S.Said.ids(N.All.said(b))), Gc.And(N.Root.idle(g, N.All.tasks(b), cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r)))
    case 1n++j N.Turn{+g, +q, +s, +r, +e, +w}:
      Re.Own.lane(N.Turn{g, q, s, r, e, w}, g, e, 2n+j, N.All.tasks(b), S.Said.ids(N.All.said(b)), cs, bs, p, k, c, j)

# What is different in a and b
# ----------------------------

# ts and us: the tasks of a and b. The offers with a value and the checkpoint are the same
def Less(+ts: Re.Tasks(), +us: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l: Nat, +m: U32) -> Data:
  Gc.And(Gc.And(Wh.Buts(ts, us, l), Fw.Few(ts, us)), Gc.And(Fw.Fewer(N.Numbers(S.All{us, ss, ck}), N.Numbers(S.All{ts, ss, ck})), Gc.And({N.Tasks.lefts(ts) == N.Tasks.lefts(us) : Re.Nats()}, Gc.And(N.Done.mode(us, m), S.All.once(S.All{us, ss, ck})))))

# The clauses
# -----------

def tasks.if(b: Bool, +i: Far(), +x: S.Task, +less: Re.Tasks(), +t: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, own: Gc.Alt(S.Yes(b), N.Task.now.far(i, t, o, said, cs, bs, x)), h: N.Tasks.now.far(i, Bool.pick(Re.Tasks(), b, Con{x, less}, less), t, o, said, cs, bs)) ->
  Gc.And(N.Task.now.far(i, t, o, said, cs, bs, x), N.Tasks.now.far(i, less, t, o, said, cs, bs)):
  match b own h:
    case True{} _ h:
      h
    case False{} Inl{no} _:
      K.ff(Gc.And(N.Task.now.far(i, t, o, said, cs, bs, x), N.Tasks.now.far(i, less, t, o, said, cs, bs)), no)
    case False{} Inr{y} h:
      (y, h)

def tasks.con(+i: Far(), +x: S.Task, +less: Re.Tasks(), +rest: Re.Tasks(), +t: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, ih: N.Tasks.now.far(i, less, t, o, said, cs, bs) -> N.Tasks.now.far(i, rest, t, o, said, cs, bs), h: Gc.And(N.Task.now.far(i, t, o, said, cs, bs, x), N.Tasks.now.far(i, less, t, o, said, cs, bs))) ->
  Gc.And(N.Task.now.far(i, t, o, said, cs, bs, x), N.Tasks.now.far(i, rest, t, o, said, cs, bs)):
  match h:
    case Tuple{a, b}:
      (a, ih(b))

def tasks(ts: Re.Tasks(), +i: Far(), +l: Nat, +t: N.Turn, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, own: Tasks.own(ts, i, l, t, said, cs, bs), h: N.Tasks.now.far(i, Re.Tasks.but(ts, l), t, 1n+l, said, cs, bs)) -> N.Tasks.now.far(i, ts, t, 1n+l, said, cs, bs):
  match ts own h:
    case Nil{} _ _:
      Unit{}
    case Con{S.Task{+ow, +h, +p, +es}, +rest} Tuple{a, r} x:
      tasks.con(i, S.Task{ow, h, p, es}, Re.Tasks.but(rest, l), rest, t, 1n+l, said, cs, bs, y => tasks(rest, i, l, t, said, cs, bs, r, y), tasks.if(Re.Hand.not(Re.Hand.lanes(h), l), i, S.Task{ow, h, p, es}, Re.Tasks.but(rest, l), t, 1n+l, said, cs, bs, a, x))

def own.lane(+ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat, +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), +y: Wh.Buts(ts, us, l), +f: Fw.Few(ts, us), +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, h: Re.Own.lane(t, g, e, o, ts, said, cs, bs, p, n, c, i)) -> Re.Own.lane(t, g, e, o, us, said, cs, bs, p, n, c, i):
  match h:
    case Tuple{+v, Tuple{a, Inl{b}}}:
      (v, (a, Inl{b}))
    case Tuple{+v, Tuple{a, Inr{Tuple{b, d}}}}:
      (v, (a, Inr{(b, Fw.lane(t, g, e, o, ts, us, said, cs, bs, v, p, n, c, i, f, Wh.busy(ts, us, l, 1n+i, ne, y), d))}))

def lane.if(b: Bool, +ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat, +i: Nat, +q: {Nat.is_eq(1n+i, l) == b : Bool}, +y: Wh.Buts(ts, us, l), +f: Fw.Few(ts, us), +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, h: Gc.Alt({1n+i == l : Nat}, Re.Own.lane(t, g, e, o, ts, said, cs, bs, p, n, c, i))) ->
  Gc.Alt({1n+i == l : Nat}, Re.Own.lane(t, g, e, o, us, said, cs, bs, p, n, c, i)):
  match b h:
    case True{} _:
      Inl{K.eq.nat(1n+i, l, q)}
    case False{} Inl{x}:
      Inl{x}
    case False{} Inr{x}:
      Inr{own.lane(ts, us, l, i, q, y, f, t, g, e, o, said, cs, bs, p, n, c, x)}

def lanes(k: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat, +y: Wh.Buts(ts, us, l), +f: Fw.Few(ts, us), +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, h: Re.Lanes.but(k, l, t, g, e, o, ts, said, cs, bs, p, n, c)) -> Re.Lanes.but(k, l, t, g, e, o, us, said, cs, bs, p, n, c):
  match k h:
    case 0n _:
      Unit{}
    case 1n++i Tuple{a, r}:
      (lane.if(Nat.is_eq(1n+i, l), ts, us, l, i, {==}, y, f, t, g, e, o, said, cs, bs, p, n, c, a), lanes(i, ts, us, l, y, f, t, g, e, o, said, cs, bs, p, n, c, r))

def read(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +bs: Mm.Buffers, +y: Wh.Buts(ts, us, l), h: N.Read.now(N.Turn{g, q, s, r, e, wd}, 1n+l, w0, ts, bs)) -> N.Read.now(N.Turn{g, q, s, r, e, wd}, 1n+l, w0, us, bs):
  match h:
    case Tuple{a, Tuple{f, Tuple{+ts0, Tuple{b, c}}}}:
      (a, (f, (ts0, (b, Wh.reads(Nat.sub(wd, 1n+l), 1n+l, ts, us, l, K.le.refl(1n+l), y, ts0, c)))))

def echo.old(l: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +f: Fw.Few(ts, us), +t: N.Turn, +two: Nat, +bs: Mm.Buffers, +notes: Re.Spots(), +said: Re.Nats(), h: Not.first(l, N.Echo.now(t, 1n+l, two, bs, bs, notes, ts, said))) -> Not.first(l, N.Echo.now(t, 1n+l, two, bs, bs, notes, us, said)):
  match l h:
    case 0n _:
      Unit{}
    case 1n+i h:
      Fw.echo(t, 2n+i, two, bs, bs, notes, ts, us, said, f, h)

def Idle.of(+g: N.Prog, +busy: Bool, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  Gc.Alt(S.Yes(busy), Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), 17, 0), Gc.And(S.Link.is(bs, N.Prog.two(g), 44, 0), S.Link.is(bs, N.Prog.two(g), 45, 0))), Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(cs), 0n) == Some{s} : Maybe<&2, S.Space>}, N.Room.rests(N.Prog.nums(g), cs, bs, s)))))

def idle.old(+ts: Re.Tasks(), +us: Re.Tasks(), l: Nat, +g: N.Prog, +cs: S.Cells, +bs: Mm.Buffers, +y: Wh.Buts(ts, us, l), h: Not.first(l, N.Root.idle(g, ts, cs, bs))) -> Not.first(l, N.Root.idle(g, us, cs, bs)):
  match l y h:
    case 0n _ _:
      Unit{}
    case 1n++i +y h:
      %Wh.busy(ts, us, 1n+i, 0n, {==}, y) : Idle.of(g, _, cs, bs)
      h

# the clauses that the first lane has for itself, and those of the other lanes
def heads(l: Nat, +k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +us: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, h: Re.Lanes.but(k, l, N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, us, S.Said.ids(ss), cs, bs, p, n, c),
  ec: Not.first(l, N.Echo.now(N.Turn{g, q, s, r, e, wd}, 1n+l, N.Prog.two(g), bs, bs, N.Cells.notes(cs), us, S.Said.ids(ss))), sl: Ec.Sole(N.Lanes.most(), bs, N.Prog.two(g), e), ro: Not.first(l, N.Root.idle(g, us, cs, bs)), fi: Not.first(l, N.Echo.first(1n, bs, N.Prog.two(g), r)), so: Slot.own(l, N.Turn{g, q, s, r, e, wd}, S.All{us, ss, ck}, cs, bs, p, n, c)) ->
  Gc.And(Gc.And(Gc.And(N.Echo.now(N.Turn{g, q, s, r, e, wd}, 1n+l, N.Prog.two(g), bs, bs, N.Cells.notes(cs), us, S.Said.ids(ss)), Ec.Sole(N.Lanes.most(), bs, N.Prog.two(g), e)), N.Lanes.now(k, N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, us, S.Said.ids(ss), cs, bs, p, n, c)), Gc.And(N.Root.idle(g, us, cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r))):
  match l h ec ro fi so:
    case 0n h _ _ _ Tuple{x, y}:
      (((x, sl), Wh.lanes.zero(k, N.Turn{g, q, s, r, e, wd}, g, e, 1n, us, S.Said.ids(ss), cs, bs, p, n, c, h)), y)
    case 1n++i h ec ro fi so:
      (((ec, sl), Ot.fill(k, N.Turn{g, q, s, r, e, wd}, g, e, i, us, S.Said.ids(ss), 2n+i, cs, bs, p, n, c, h, so)), (ro, fi))

def records(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +f: Fw.Few(ts, us), n: Fw.Fewer(N.Numbers(S.All{us, ss, ck}), N.Numbers(S.All{ts, ss, ck})), +y: {N.Tasks.lefts(ts) == N.Tasks.lefts(us) : Re.Nats()},
  h: Gc.And(Gc.And(N.Records.quiet(S.Tasks.wants(ts), S.Said.ids(ss), bs), N.Noted(N.Numbers(S.All{ts, ss, ck}), N.Cells.notes(cs))), Gc.And(N.Opens.now(N.Tasks.open(ts), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(ts), S.Said.ids(ss)), bs), Gc.And(N.Flags.now(List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), N.Tasks.lefts(ts), bs), N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Tasks.owns(ts), bs))))) ->
  Gc.And(Gc.And(N.Records.quiet(S.Tasks.wants(us), S.Said.ids(ss), bs), N.Noted(N.Numbers(S.All{us, ss, ck}), N.Cells.notes(cs))), Gc.And(N.Opens.now(N.Tasks.open(us), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(us), S.Said.ids(ss)), bs), Gc.And(N.Flags.now(List.append(&2, Nat, S.Tasks.owns(us), N.Tasks.open(us)), N.Tasks.lefts(us), bs), N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(us), N.Tasks.open(us)), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Tasks.owns(us), bs)))):
  match h:
    case Tuple{Tuple{+a, +b}, Tuple{+c, Tuple{+d, +fr}}}:
      +x = {S.Said.ids(ss) : Re.Nats()}
      ((Fw.quiet(S.Tasks.wants(us), S.Tasks.wants(ts), x, bs, Fw.few.wants(ts, us, f), a), Fw.noted(N.Numbers(S.All{us, ss, ck}), N.Numbers(S.All{ts, ss, ck}), N.Cells.notes(cs), n, b)),
        (Fw.opens(N.Tasks.open(us), N.Tasks.open(ts), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(ts), x), List.append(&2, Nat, S.Tasks.owns(us), x), bs, Fw.few.open(ts, us, f), Fw.both(S.Tasks.owns(us), S.Tasks.owns(ts), x, x, Fw.few.owns(ts, us, f), Fw.self(x)), c),
          ((%y : N.Flags.now(List.append(&2, Nat, S.Tasks.owns(us), N.Tasks.open(us)), _, bs); Fw.flags(List.append(&2, Nat, S.Tasks.owns(us), N.Tasks.open(us)), List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), N.Tasks.lefts(ts), bs, Fw.both(S.Tasks.owns(us), S.Tasks.owns(ts), N.Tasks.open(us), N.Tasks.open(ts), Fw.few.owns(ts, us, f), Fw.few.open(ts, us, f)), d)),
            Fw.freshes(List.append(&2, Nat, S.Tasks.owns(us), N.Tasks.open(us)), List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Tasks.owns(ts), S.Tasks.owns(us), bs, Fw.both(S.Tasks.owns(us), S.Tasks.owns(ts), N.Tasks.open(us), N.Tasks.open(ts), Fw.few.owns(ts, us, f), Fw.few.open(ts, us, f)), Fw.few.owns(ts, us, f), fr))))

def close(+i: Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +us: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  h1: Gc.And(Gc.And(Gc.And(S.Cells.fine(N.Prog.layout(g), cs), Gc.And(N.Cells.real(N.Prog.layout(g), bs, cs), Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), bs, cs))), Gc.And(Gc.And(N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), N.Spaces.few(N.Cells.lanes(cs))), S.All.once(S.All{us, ss, ck}))), N.Tasks.now.far(i, us, N.Turn{g, q, s, r, e, wd}, 1n+l, S.Said.ids(ss), cs, bs)),
  sa: N.Saids.now(ss, N.Turn{g, q, s, r, e, wd}, 1n+l, cs, bs),
  re: Gc.And(Gc.And(N.Records.quiet(S.Tasks.wants(us), S.Said.ids(ss), bs), N.Noted(N.Numbers(S.All{us, ss, ck}), N.Cells.notes(cs))), Gc.And(N.Opens.now(N.Tasks.open(us), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(us), S.Said.ids(ss)), bs), Gc.And(N.Flags.now(List.append(&2, Nat, S.Tasks.owns(us), N.Tasks.open(us)), N.Tasks.lefts(us), bs), N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(us), N.Tasks.open(us)), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Tasks.owns(us), bs)))),
  hd: Gc.And(Gc.And(Gc.And(N.Echo.now(N.Turn{g, q, s, r, e, wd}, 1n+l, N.Prog.two(g), bs, bs, N.Cells.notes(cs), us, S.Said.ids(ss)), Ec.Sole(N.Lanes.most(), bs, N.Prog.two(g), e)), N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, us, S.Said.ids(ss), cs, bs, p, k, c)), Gc.And(N.Root.idle(g, us, cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r))),
  bo: Gc.And(Gc.And(N.Boards.now(l, bs, N.Prog.two(g), r, e, us), N.Lines(l, 0n, bs, N.Prog.two(g), r, e)), N.Boards.pages(Nat.sub(l, 1n), bs, N.Prog.two(g), r, e, cs, p, k, c)), me: Gc.And(N.Done.mode(us, G.Mode.many()), N.Memory.now(g, q, cs, bs, G.Mode.many(), ck)),
  ro: Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), e), N.Root.now(bs, N.Prog.two(g))), Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.many()), Gc.And(N.Pieces.are(bs, N.Prog.two(g), G.Mode.many(), p, k, c, cs), S.Yes(U32.is_lt(e, N.Epoch.top(G.Mode.many(), ck)))))),
  rd: Gc.And(N.Read.now(N.Turn{g, q, s, r, e, wd}, 1n+l, w0, us, bs), Gc.And(N.Deal.now(N.Turn{g, q, s, r, e, wd}, 1n+l, w0, us, cs, bs), Gc.And(L.Heard.now(l, bs, N.Prog.two(g), wd, cs, G.Mode.many(), p, k, c), N.Read.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs)))), la: Gc.And(N.Said.first(l, N.Firsts(bs, N.Prog.two(g), r, e, wd, G.Mode.many(), p, k, c)), N.Banks.now(bs, N.Prog.two(g), r, l, wd))) ->
  Lc.On.with(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{us, ss, ck}, bs, cs):
  match h1 re hd me ro rd:
    case Tuple{c1, ta} Tuple{r1, r2} Tuple{Tuple{ec, ls}, Tuple{id, ef}} Tuple{dm, mm} Tuple{ep, Tuple{md, Tuple{pi, le}}} Tuple{x1, Tuple{x2, x3}}:
      (G.Mode.many(), (p, (k, (c, (((c1, (ta, (sa, ((r1, r2), (ec, ls))))), (bo, ((Inl{{==}}, (dm, (Inl{{==}}, Inl{{==}}))), (mm, ((ep, (id, ef)), (md, (pi, le))))))), ((x1, (x2, x3)), la))))))

# LEMMA
def fewer.with(+i: Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, le: Less(ts, us, ss, ck, l, G.Mode.many()), ow: Tasks.own(us, i, l, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs, bs),
  so: Slot.own(l, N.Turn{g, q, s, r, e, wd}, S.All{us, ss, ck}, cs, bs, p, k, c), h: But(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, cs, bs, G.Mode.many(), p, k, c)) -> Lc.On.with(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{us, ss, ck}, bs, cs):
  match le h:
    case Tuple{Tuple{+y, +f}, Tuple{n, Tuple{+lf, Tuple{dm, on}}}} Tuple{Tuple{c1, c2}, Tuple{ta, Tuple{Tuple{sa, re}, Tuple{Tuple{Tuple{ec, sl}, la}, Tuple{Tuple{Tuple{b1, b2}, b3}, Tuple{Tuple{Tuple{_, me}, Tuple{Tuple{r1, Tuple{r2, r3}}, r4}}, Tuple{Tuple{x1, Tuple{x2, x3}}, x4}}}}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      close(i, g, q, s, r, e, wd, l, w0, us, ss, ck, cs, bs, p, k, c, ((c1, (c2, on)), tasks(us, i, l, t, S.Said.ids(ss), cs, bs, ow, (%y : N.Tasks.now.far(i, _, t, 1n+l, S.Said.ids(ss), cs, bs); ta))), sa, records(g, q, s, r, e, wd, l, ts, us, ss, ck, cs, bs, f, n, lf, re),
        heads(l, Nat.sub(N.Lanes.most(), 1n), g, q, s, r, e, wd, us, ss, ck, cs, bs, p, k, c, lanes(Nat.sub(N.Lanes.most(), 1n), ts, us, l, y, f, t, g, e, 1n+l, S.Said.ids(ss), cs, bs, p, k, c, la), echo.old(l, ts, us, f, t, N.Prog.two(g), bs, N.Cells.notes(cs), S.Said.ids(ss), ec), sl, idle.old(ts, us, l, g, cs, bs, y, r2), r3, so),
        ((Wh.boards(l, ts, us, l, K.le.refl(l), y, bs, N.Prog.two(g), r, e, b1), b2), b3), (dm, me), (r1, r4), (read(g, q, s, r, e, wd, l, w0, ts, us, bs, y, x1), (Wh.deal(g, q, s, r, e, wd, l, w0, ts, us, cs, bs, y, x2), x3)), x4)

def fewer(+i: Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, le: Less(ts, us, ss, ck, l, G.Mode.many()), ow: Tasks.own(us, i, l, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs, bs),
  so: Slot.own(l, N.Turn{g, q, s, r, e, wd}, S.All{us, ss, ck}, cs, bs, p, k, c), h: But(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, cs, bs, G.Mode.many(), p, k, c)) -> L.Open.on.far(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{us, ss, ck}, bs):
  (cs, fewer.with(i, g, q, s, r, e, wd, l, w0, ts, us, ss, ck, cs, bs, p, k, c, le, ow, so, h))

# When the first lane has begun an epoch
# --------------------------------------
#
# Then the state is Open.off.far of ./lanes_lane.bend: the tasks that count are those of the other lanes, and the program is said alone (Root.stood). Only the task t of the program and the checkpoint are in it, so it is the same for both

def Off.but(t: N.Turn, +l: Nat, +w0: Nat, +ts: Re.Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, ts, bs), Gc.And(N.Deal.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, ts, cs, bs), N.Old.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs))),
        Gc.And(Gc.And(Gc.And(N.Boards.known(Nat.sub(l, 1n), bs, N.Prog.two(g), r, e), N.Board.quiet(bs, N.Prog.two(g), r, U32.inc(e), 0n)), N.Firsts(bs, N.Prog.two(g), r, U32.inc(e), w, 0, 0, 0, 0)),
          Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), N.Root.now(bs, N.Prog.two(g))), Gc.And(N.Banks.now(bs, N.Prog.two(g), r, l, w), Gc.And(S.Yes(U32.is_lt(e, 4294967294)), S.Yes(U32.is_lt(U32.inc(e), N.Epoch.end())))))))

def Program(+i: Far(), t: N.Turn, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, _, +r, +e, _}:
      N.Root.stood.far(i, g, q, r, e, a, cs, bs)

def But.off(+i: Far(), +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(Cells.but(Two.prog(t), cs, bs), Gc.And(N.Tasks.now.far(None{}, Re.Tasks.but(S.Tasks.rest(N.All.tasks(a)), l), t, 1n+l, S.Said.ids(N.All.said(a)), cs, bs), Gc.And(Records.but(t, l, a, cs, bs),
    Gc.And(Lanes.but(t, l, a, cs, bs, p, k, c), Gc.And(Off.but(t, l, w0, N.All.tasks(a), cs, bs, p, k, c), Program(i, t, a, cs, bs))))))

def program(+i: Far(), +g: N.Prog, +q: Ss.Fix, +r: U32, +e: U32, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, h: N.Root.stood.far(i, g, q, r, e, S.All{Con{t, xs}, ss, ck}, cs, bs)) -> N.Root.stood.far(i, g, q, r, e, S.All{Con{t, ys}, ss, ck}, cs, bs):
  match ck h:
    case None{} Tuple{+b, Tuple{ap, Inl{x}}}:
      (b, (ap, Inl{x}))
    case None{} Tuple{_, Tuple{_, Inr{Tuple{+d, Tuple{_, Tuple{e1, _}}}}}}:
      K.ft(N.Root.stood.far(i, g, q, r, e, S.All{Con{t, ys}, ss, None{}}, cs, bs), Equal.cong(Maybe<&2, Ss.Call>, Bool, x => Maybe.is_none(&2, Ss.Call, x), None{}, Some{d}, e1))
    case Some{+c0} Tuple{+b, Tuple{ap, Inl{x}}}:
      (b, (ap, Inl{x}))
    case Some{+c0} Tuple{+b, Tuple{ap, Inr{x}}}:
      (b, (ap, Inr{x}))

# LEMMA: for another lane than the first one
def fewer.off.with(+i: Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t0: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  le: Less(Con{t0, xs}, Con{t0, ys}, ss, ck, 1n+j, G.Mode.none()), +y1: Wh.Buts(xs, ys, 1n+j), ow: Tasks.own(ys, None{}, 1n+j, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs, bs), so: Slot.own(1n+j, N.Turn{g, q, s, r, e, wd}, S.All{Con{t0, ys}, ss, ck}, cs, bs, p, k, c),
  h: But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, xs}, ss, ck}, cs, bs, p, k, c)) -> Lc.Off.with(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, ys}, ss, ck}, bs, cs):
  match le h:
    case Tuple{Tuple{+y, +f}, Tuple{n, Tuple{+lf, Tuple{_, on}}}} Tuple{Tuple{c1, Tuple{c2, c3}}, Tuple{ta, Tuple{Tuple{sa, re}, Tuple{Tuple{Tuple{ec, sl}, la}, Tuple{Tuple{Tuple{x1, Tuple{x2, x3}}, Tuple{z1, z2}}, pr}}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +ts = {Con{t0, xs} : Re.Tasks()}
      +us = {Con{t0, ys} : Re.Tasks()}
      (p, (k, (c, (((c1, ((c2, c3), on)), (tasks(ys, None{}, 1n+j, t, S.Said.ids(ss), cs, bs, ow, (%y1 : N.Tasks.now.far(None{}, _, t, 2n+j, S.Said.ids(ss), cs, bs); ta)), (sa, (records(g, q, s, r, e, wd, 1n+j, ts, us, ss, ck, cs, bs, f, n, lf, re), ((echo.old(1n+j, ts, us, f, t, N.Prog.two(g), bs, N.Cells.notes(cs), S.Said.ids(ss), ec), sl),
        Ot.fill(Nat.sub(N.Lanes.most(), 1n), t, g, e, j, us, S.Said.ids(ss), 2n+j, cs, bs, p, k, c, lanes(Nat.sub(N.Lanes.most(), 1n), ts, us, 1n+j, y, f, t, g, e, 2n+j, S.Said.ids(ss), cs, bs, p, k, c, la), so)))))),
          ((read(g, q, s, r, e, wd, 1n+j, w0, ts, us, bs, y, x1), (Wh.deal(g, q, s, r, e, wd, 1n+j, w0, ts, us, cs, bs, y, x2), x3)), ((program(i, g, q, r, e, t0, xs, ys, ss, ck, cs, bs, pr), z1), z2))))))

def fewer.off(+i: Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t0: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  le: Less(Con{t0, xs}, Con{t0, ys}, ss, ck, 1n+j, G.Mode.none()), +y1: Wh.Buts(xs, ys, 1n+j), ow: Tasks.own(ys, None{}, 1n+j, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs, bs), so: Slot.own(1n+j, N.Turn{g, q, s, r, e, wd}, S.All{Con{t0, ys}, ss, ck}, cs, bs, p, k, c),
  h: But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, xs}, ss, ck}, cs, bs, p, k, c)) -> L.Open.off.far(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, ys}, ss, ck}, bs):
  (cs, fewer.off.with(i, g, q, s, r, e, wd, j, w0, t0, xs, ys, ss, ck, cs, bs, p, k, c, le, y1, ow, so, h))
