# A lane gives its offer back: what the state before says
# =======================================================
#
# For the state behind the turn. The lane l works on the task Bef(zs, ..) of lanes_quits_recs.bend, zs = the parked program and the tasks before it.
# LEMMA facts: the parts of Body.far. LEMMA many: the mode is many, as there are two tasks. LEMMA has: what `moves` of lanes_quits_on.bend takes. LEMMA nxt: the first lane that gave its offer back is not the last.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_all.bend as Ol
import ./lanes_all_lists.bend as Ls2
import ./lanes_all_proof.bend as P
import ./lanes_all_more.bend as Mo
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_state.bend as Fs
import ./lanes_fewer_task.bend as Ft
import ./lanes_given_up.bend as Gu
import ./lanes_joins_far.bend as Jf
import ./lanes_boots_act.bend as Ac
import ./lanes_quits_notes.bend as Qn
import ./lanes_quits_on.bend as Qon
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_state.bend as Q
import ./lanes_room_rest.bend as Rr2
import ./lanes_room_state.bend as Rs
import ./lanes_went.bend as We

def Tasks() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def Nats() -> Data:
  List<&2, Nat>

# The parts of the state
# ----------------------

def Facts(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +ts: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(Rr2.Has(g, q, S.All{ts, ss, ck}, cs, u, m), Gc.And(Gc.And(N.Records.quiet(S.Tasks.wants(ts), S.Said.ids(ss), u), N.Lanes.now(63n, N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, ts, S.Said.ids(ss), cs, u, p, k, c)),
    Gc.And(N.Tasks.now.far(i, ts, N.Turn{g, q, s, r, e, wd}, 1n+l, S.Said.ids(ss), cs, u), Gc.And(N.Done.mode(ts, m), S.Link.is(u, N.Prog.two(g), G.At.mode(), m)))))

# LEMMA
def facts(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +ts: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: L.Body.far(i, N.Turn{g, q, s, r, e, wd}, l, S.All{ts, ss, ck}, cs, u, m, p, k, c)) ->
  Facts(i, g, q, s, r, e, wd, l, ts, ss, ck, cs, u, m, p, k, c):
  match h:
    case Tuple{Tuple{Tuple{Tuple{f, Tuple{re, _}}, Tuple{Tuple{o, fw}, on}}, Tuple{ta, Tuple{_, Tuple{Tuple{Tuple{rq, n}, _}, Tuple{_, la}}}}}, Tuple{_, Tuple{Tuple{_, Tuple{dm, _}}, Tuple{me, Tuple{_, Tuple{md, _}}}}}}:
      ((f, (re, (o, (fw, (on, (n, me)))))), ((rq, la), (ta, (dm, md))))

def state(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +ts: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: Facts(i, g, q, s, r, e, wd, l, ts, ss, ck, cs, u, m, p, k, c)) -> Rr2.Has(g, q, S.All{ts, ss, ck}, cs, u, m):
  match h:
    case Tuple{a, _}:
      a

def cells(+g: N.Prog, +q: Ss.Fix, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, h: Rr2.Has(g, q, a, cs, u, m)) -> Gc.And(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs)):
  match h:
    case Tuple{f, Tuple{r, _}}:
      (f, r)

def once(+g: N.Prog, +q: Ss.Fix, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, h: Rr2.Has(g, q, a, cs, u, m)) -> S.All.once(a):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{o, _}}}}}:
      o

def numbers(+g: N.Prog, +q: Ss.Fix, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, h: Rr2.Has(g, q, a, cs, u, m)) -> N.Noted(N.Numbers(a), N.Cells.notes(cs)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{n, _}}}}}}:
      n

def last(+g: N.Prog, +q: Ss.Fix, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, h: Rr2.Has(g, q, a, cs, u, m)) -> N.Memory.now(g, q, cs, u, m, N.All.check(a)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, x}}}}}}:
      x

# The mode
# --------

def not.one(t: S.Task, xs: Tasks(), +w: S.Task, +ys: Tasks(), h: S.Tasks.are_one(Con{t, Ol.Tasks.at(xs, w, ys)})) -> Empty:
  match t xs h:
    case S.Task{None{}, _, _, Nil{}} Nil{} h:
      h
    case S.Task{None{}, _, _, Nil{}} Con{_, _} h:
      h
    case S.Task{None{}, _, _, Con{_, _}} _ h:
      h
    case S.Task{Some{_}, _, _, _} _ h:
      h

# LEMMA
def many(+t: S.Task, +xs: Tasks(), +w: S.Task, +ys: Tasks(), +u: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +l: Nat, +m: U32, h: N.Mode.now(u, two, r, e, Con{t, Ol.Tasks.at(xs, w, ys)}, l, m)) -> {m == G.Mode.many() : U32}:
  match h:
    case Inl{q}:
      q
    case Inr{Tuple{Tuple{a, _}, _}}:
      Empty.absurd({m == G.Mode.many() : U32}, not.one(t, xs, w, ys, a))

def mode.of(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +t: S.Task, +xs: Tasks(), +w: S.Task, +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32,
  h: L.Body.far(i, N.Turn{g, q, s, r, e, wd}, l, S.All{Con{t, Ol.Tasks.at(xs, w, ys)}, ss, ck}, cs, u, m, p, k, c)) -> {m == G.Mode.many() : U32}:
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{mo, _}, _}}}:
      many(t, xs, w, ys, u, N.Prog.two(g), r, e, l, m, mo)

# The ground
# ----------

def Base(+two: Nat, +u: Mm.Buffers, +ck: Maybe<&2, Ss.Call>) -> Data:
  Gc.And(Rs.Some.call(ck), {We.At.is(two, u, G.At.ground(), 0) == False{} : Bool})

def stands(+two: Nat, +u: Mm.Buffers, +x: U32, +h: S.Link.is(u, two, G.At.ground(), x), +n: {U32.is_eq(x, 0) == False{} : Bool}) -> {We.At.is(two, u, G.At.ground(), 0) == False{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, S.Link(u, two, G.At.ground()), Some{x}, h) : {Nat.is_eq(U32.to_nat(Maybe.default(&2, U32, _, 0)), U32.to_nat(0)) == False{} : Bool}
  Equal.trans(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(0)), U32.is_eq(x, 0), False{}, Equal.sym(Bool, U32.is_eq(x, 0), Nat.is_eq(U32.to_nat(x), U32.to_nat(0)), Na.eq.to(x, 0)), n)

def ground.of(+g: N.Prog, +q: Ss.Fix, cs: S.Cells, +u: Mm.Buffers, ck: Maybe<&2, Ss.Call>, +b: Nat, a: N.Check.at(g, q, cs, u, ck, b), k: N.Check.kept(N.Prog.layout(g), ck, b, G.Mode.many(), cs)) -> Base(N.Prog.two(g), u, ck):
  match g cs ck a k:
    case N.Prog{_, _, _, _, +two, _} S.Cells{_, _, _, _} None{} _ Tuple{e, _}:
      K.ft(Gc.And(Rs.Some.call(None{}), {We.At.is(two, u, G.At.ground(), 0) == False{} : Bool}), e)
    case N.Prog{_, _, _, _, +two, _} S.Cells{_, _, _, _} Some{+c} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+j, +n}, _}}}}} _:
      ((c, {==}), stands(two, u, S.Bytes(b), j, n))

# LEMMA
def ground(+g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +u: Mm.Buffers, +ck: Maybe<&2, Ss.Call>, h: N.Memory.now(g, q, cs, u, G.Mode.many(), ck)) -> Base(N.Prog.two(g), u, ck):
  match h:
    case Tuple{Tuple{+b, Tuple{a, Tuple{k, _}}}, _}:
      ground.of(g, q, cs, u, ck, b, a, k)

# What `moves` takes
# ------------------

def said.of(+as: Nats(), +ys: Nats(), +vs: Nats(), +id: Nat, h: K.P2({Ol.Count(as, id) == 0n : Nat}, {Ol.Count(Ls2.On(ys, vs), id) == 0n : Nat})) -> {S.Nats.has(vs, id) == False{} : Bool}:
  match h:
    case Tuple{_, b}:
      Ls2.none.has(vs, id, K.p2.snd({Ol.Count(ys, id) == 0n : Nat}, {Ol.Count(vs, id) == 0n : Nat}, Gu.parts.none(ys, vs, id, b)))

# a task that a lane works on has not said
def said.none(+zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Tasks(), +vs: Nats(), +k: Ls2.Once(Ls2.On(S.Tasks.owns(Qr.Bef(zs, id, o, fs, l, p, es, ys)), vs))) -> {S.Nats.has(vs, id) == False{} : Bool}:
  +n = {Ls2.rest.none(S.Tasks.owns(zs), id, Ls2.On(S.Tasks.owns(ys), vs), Mo.owns.around(zs, Ft.Work(id, o, fs, l, p, es), ys, vs, k)) : {Ol.Count(Ls2.On(S.Tasks.owns(zs), Ls2.On(S.Tasks.owns(ys), vs)), id) == 0n : Nat}}
  said.of(S.Tasks.owns(zs), S.Tasks.owns(ys), vs, id, Gu.parts.none(S.Tasks.owns(zs), Ls2.On(S.Tasks.owns(ys), vs), id, n))

# the numbers of its own offers
def own.wants(+zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Tasks()) -> Fw.Fewer(S.Entries.ids(es), S.Tasks.wants(Qr.Bef(zs, id, o, fs, l, p, es, ys))):
  +w = {Ft.Work(id, o, fs, l, p, es) : S.Task}
  %Equal.sym(Nats(), S.Tasks.wants(Ol.Tasks.at(zs, w, ys)), Ls2.On(S.Tasks.wants(zs), Ls2.On(Ol.Task.wants(w), S.Tasks.wants(ys))), P.wants.at(zs, w, ys)) : Fw.Fewer(S.Entries.ids(es), _)
  Fw.behind(S.Tasks.wants(zs), S.Entries.ids(es), Ls2.On(Ol.Task.wants(w), S.Tasks.wants(ys)), Fw.ahead(S.Entries.ids(es), Ol.Task.wants(w), S.Tasks.wants(ys), Fw.behind(S.Point.ids(p), S.Entries.ids(es), S.Entries.ids(es), Fw.self(S.Entries.ids(es)))))

# the wanted numbers have records
def noted.wants(+ts: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +xs: Nats(), +notes: H.Spots(), +f: Fw.Fewer(xs, S.Tasks.wants(ts)), +n: N.Noted(N.Numbers(S.All{ts, ss, ck}), notes)) -> N.Noted(xs, notes):
  Fw.noted(xs, N.Numbers(S.All{ts, ss, ck}), notes, Fw.behind(S.Tasks.owns(ts), xs, List.append(&2, Nat, S.Tasks.wants(ts), S.Said.ids(ss)), Fw.ahead(xs, S.Tasks.wants(ts), S.Said.ids(ss), f)), n)

# LEMMA
def has(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +pt: S.Point, +es: Es(), +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  +wh: M.Whole(u, 1), h: Facts(i, g, q, s, r, e, wd, l, Qr.Bef(zs, id, o, fs, l, pt, es, ys), ss, ck, cs, u, G.Mode.many(), p, k, c)) -> Qon.Has(g, l, zs, id, o, fs, pt, es, ys, ss, cs, u):
  match h:
    case Tuple{Tuple{_, Tuple{re, Tuple{_, Tuple{_, Tuple{+on, Tuple{+n, _}}}}}}, Tuple{Tuple{rq, _}, Tuple{_, Tuple{_, md}}}}:
      +ts = {Qr.Bef(zs, id, o, fs, l, pt, es, ys) : Tasks()}
      +ow = {Q.once.owns(S.All{ts, ss, ck}, on) : Ls2.Once(Ls2.On(S.Tasks.owns(ts), S.Said.ids(ss)))}
      ((re, wh), ((Q.noted(zs, ys, id, o, fs, l, pt, es, ss, ck, N.Cells.notes(cs), n), noted.wants(ts, ss, ck, S.Entries.ids(es), N.Cells.notes(cs), own.wants(zs, id, o, fs, l, pt, es, ys), n)), ((ow, said.none(zs, id, o, fs, l, pt, es, ys, S.Said.ids(ss), ow)), (rq, md))))

# the numbers that are wanted behind the turn
def left.noted(+t: S.Task, +xs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +pt: S.Point, +es: Es(), +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +notes: H.Spots(), +n: N.Noted(N.Numbers(S.All{Qr.Bef(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck}), notes)) -> N.Noted(S.Tasks.wants(Gu.Now(t, xs, ys)), notes):
  noted.wants(Qr.Bef(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck, S.Tasks.wants(Gu.Now(t, xs, ys)), notes, Ft.wants(Con{t, xs}, Ft.Work(id, o, fs, l, pt, es), ys), n)

def bank(+r: U32, hr: S.Yes(U32.is_lt(r, 2))) -> Qn.Bank(N.Other(r)):
  Ac.bit(r, q => Qn.Bank(N.Other(q)), hr, Inr{{==}}, Inl{{==}})

# Where the lane goes on
# ----------------------

# the first lane is not the last that arrives: a task is open
def Nxt(l: Nat, i: N.Far) -> N.Far:
  match l i:
    case 0n N.Far.on{+ag, +n, _}:
      N.Far.on{ag, n, False{}}
    case 0n N.Far.gathers{+n, _}:
      N.Far.gathers{n, False{}}
    case 0n N.Far.to{+n}:
      N.Far.to{n}
    case 1n+_ i:
      i

def walked(l: Nat, i: N.Far) -> L.Walked(True{}, l, Nxt(l, i)):
  match l i:
    case 0n N.Far.on{_, _, _}:
      {==}
    case 0n N.Far.gathers{_, _}:
      {==}
    case 0n N.Far.to{_}:
      Unit{}
    case 1n+_ N.Far.on{_, _, _}:
      Unit{}
    case 1n+_ N.Far.gathers{_, _}:
      Unit{}
    case 1n+_ N.Far.to{_}:
      Unit{}

def tasks(l: Nat, +ts: Tasks(), +i: N.Far, +t: N.Turn, +o: Nat, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, a: N.Tasks.now.far(Some{i}, Re.Tasks.but(ts, l), t, o, said, cs, bs)) -> N.Tasks.now.far(Some{Nxt(l, i)}, Re.Tasks.but(ts, l), t, o, said, cs, bs):
  match l a:
    case 0n a:
      Jf.tasks(ts, i, Nxt(0n, i), t, o, said, cs, bs, a)
    case 1n+_ a:
      a

# LEMMA
def nxt(+i: N.Far, +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: Fs.But(Some{i}, t, l, w0, a, cs, bs, m, p, k, c)) -> Fs.But(Some{Nxt(l, i)}, t, l, w0, a, cs, bs, m, p, k, c):
  match h:
    case Tuple{b, Tuple{x, r}}:
      (b, (tasks(l, N.All.tasks(a), i, t, 1n+l, S.Said.ids(N.All.said(a)), cs, bs, x), r))
