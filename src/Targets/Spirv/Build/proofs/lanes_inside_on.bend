# The state of an epoch that goes on, over a turn that stays in its call
# ======================================================================
#
# From ./lanes_inside_lens.bend and the frame ./lanes_rest_join.bend. What the state says of the task that l runs is new, and a premise here; so is its number of turns for the first lane.
#
#   Facts   what is asked of the pass: the lane wrote its zones, its slice is Steady, its memory does not shrink; and that it runs a task
#   on      LEMMA

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved_places.bend as Pl
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_join.bend as Rj
import ./lanes_rest_real.bend as Rr
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_view.bend as V
import ./lanes_rest_whole.bend as Wh
import ./lanes_lane_call.bend as Lc
import ./lanes_joins_on.bend as Jo
import ./lanes_rest_word.bend as Wo
import ./lanes_room_rest.bend as Rm
import ./lanes_room_state.bend as Rs
import ./lanes_ground.bend as E
import ./lanes_lane.bend as L
import ./lanes_reads.bend as Rd
import ./lanes_joins_count.bend as Jc
import ./lanes_joins_far.bend as Jf
import ./lanes_joins_step.bend as Js
import ./lanes_decide_rests.bend as Dr
import ./lanes_inside_law.bend as I
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_lens.bend as Le

def Mu() -> Data:
  Maybe<&2, U32>

# The first lane
# --------------

# a link of the first lane that is not in its zones
def first(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +hi: Gc.Le(1n+U32.to_nat(i), 128n), +n: Is.No(Zo.Zones.have(Wo.Rel(), Wo.At0(i))), k: Le.Wrote(g, 0n, cs, u, w)) -> Is.Link.same(N.Prog.two(g), u, w, i):
  ((_, +ro), (kp, _)) = k
  +two = N.Prog.two(g)
  +j = {U32.add(Gr.U(Sl.Slice.links(two)), i) : U32}
  V.same.read(u, w, 0, j, Pl.keeps(Is.Zones(g, 0n, cs), u, w, 0, j, Is.rest.no(g, 0n, cs, j, Is.high.no(0n, two, i, j, Jc.place(two, i, hi, ro), n)), kp, {==}))

def same.word(+x: U32, +y: U32, +m: Mu(), a: {m == Some{x} : Mu()}, b: {m == Some{y} : Mu()}) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, m, Some{y}, Equal.sym(Mu(), m, Some{x}, a), b))

def moved(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +y: U32, e: Is.Link.same(two, u, w, i), h: S.Link.is(u, two, i, y)) -> S.Link.is(w, two, i, y):
  Equal.trans(Mu(), S.Link(w, two, i), S.Link(u, two, i), Some{y}, e, h)

# in the mode new the entries of the first lane are 0
def new(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: U32, +k: Le.Wrote(g, 0n, cs, u, w), +lm: S.Link.is(u, N.Prog.two(g), G.At.mode(), m), s: Is.Steady(0n, N.Prog.two(g), u, w), h: N.New.now(u, N.Prog.two(g), m)) -> N.New.now(w, N.Prog.two(g), m):
  match s h:
    case _ Inl{a}:
      Inl{a}
    case Inl{Tuple{+x, Tuple{a, b}}} Inr{_}:
      Inl{(%same.word(x, m, S.Link(u, N.Prog.two(g), G.At.mode()), a, lm) : {U32.is_eq(_, G.Mode.new()) == False{} : Bool}; b)}
    case Inr{Tuple{Tuple{e1, e2}, Tuple{e3, e4}}} Inr{Tuple{a, Tuple{Tuple{b1, b2}, Tuple{b3, b4}}}}:
      +two = N.Prog.two(g)
      Inr{(moved(two, u, w, G.At.ground(), 0, first(g, cs, u, w, G.At.ground(), {==}, {==}, k), a), ((moved(two, u, w, 20, 0, e1, b1), moved(two, u, w, 21, 0, e2, b2)), (moved(two, u, w, 44, 0, e3, b3), moved(two, u, w, 45, 0, e4, b4))))}

# What the pass did
# -----------------

# the memory of the first lane does not shrink
def Up(l: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Type:
  match l:
    case 0n:
      E.Ends.up(u, w)
    case 1n+_:
      Unit

def Facts(+g: N.Prog, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Le.Wrote(g, l, cs, u, w), Gc.And(Is.Steady(l, N.Prog.two(g), u, w), Gc.And(S.Yes(S.Nats.has(S.Tasks.lanes(N.All.tasks(a)), l)), Gc.And(Hp.Ex(S.Space, s => {S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}), Re.Back.fine(l, g, Nil{}, Nil{}, cs, u)))))

def room(+g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, k: Le.Wrote(g, l, cs, u, w)) -> Gc.Le(1n+l, 64n):
  ((h, _), _) = k
  h

# LEMMA slot: what the state says of the slice of l
def slot(l: Nat, +nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +wr: Le.Wrote(g, l, cs, u, w), +sd: Is.Steady(l, N.Prog.two(g), u, w), +bu: S.Yes(S.Nats.has(S.Tasks.lanes(N.All.tasks(a)), l)),
  h: L.Body.far(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c)) -> Al.Slot.own(l, N.Turn{g, q, s, r, e, wd}, g, e, a, cs, w, r, m, p, k, c):
  match l wr sd bu h:
    case 0n +wr +sd +bu Tuple{Tuple{Tuple{Tuple{+fn, Tuple{+rl, _}}, _}, Tuple{_, Tuple{_, Tuple{_, Tuple{ec, _}}}}}, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{nw, _}}}, Tuple{_, Tuple{Tuple{_, Tuple{_, fi}}, Tuple{+lm, _}}}}}}:
      +two = N.Prog.two(g)
      +e4 = {first(g, cs, u, w, G.At.echo(), {==}, {==}, wr) : Is.Link.same(two, u, w, G.At.echo())}
      ((Le.echo(g, 0n, cs, u, w, q, s, r, e, wd, 1n, {==}, hw, hr, (rl, fn), wr, N.All.tasks(a), S.Said.ids(N.All.said(a)), two, u, w, e4, first(g, cs, u, w, U32.inc(G.At.echo()), {==}, {==}, wr), ec), Inl{bu}), (new(g, cs, u, w, m, wr, lm, sd, nw), Le.echo.first(two, u, w, r, e4, fi)))
    case 1n++i +wr +sd +bu Tuple{Tuple{Tuple{Tuple{+fn, Tuple{+rl, _}}, _}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, la}}}}}, _}:
      Le.lane(g, i, cs, u, w, q, s, r, e, wd, hw, hr, (rl, fn), wr, sd, N.All.tasks(a), S.Said.ids(N.All.said(a)), p, k, c, bu, Rd.lane.at(Nat.sub(N.Lanes.most(), 1n), i, N.Turn{g, q, s, r, e, wd}, g, e, 2n+i, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, u, p, k, c, la, room(g, 1n+i, cs, u, w, wr)))

# The state
# ---------

def dr(+g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Le.Wrote(g, l, cs, u, w)) -> Dr.Wrote(g, l, Nil{}, cs, u, w):
  (a, (k, f)) = h
  (a, (k, (Unit{}, (Unit{}, (Inl{({==}, ({==}, {==}))}, f)))))

def buts(l: Nat, +i: N.Far, t: N.Turn, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: Al.Body.but(Some{i}, t, l, a, cs, bs, m, p, k, c)) -> Al.Body.but(Some{I.Next(l, i)}, t, l, a, cs, bs, m, p, k, c):
  match l t h:
    case 0n N.Turn{+g, +q, +s, +r, +e, +w} Tuple{o, x}:
      (Jf.others(N.Turn{g, q, s, r, e, w}, i, I.Next(0n, i), a, N.All.tasks(a), cs, bs, p, k, c, o), x)
    case 1n+_ _ h:
      h

def alone(l: Nat, +g: N.Prog, +r: U32, +cs: S.Cells, +u: Mm.Buffers, h: Hp.Ex(S.Space, s => {S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>})) -> Ro.Alone.right(l, g, r, Nil{}, cs, cs, u):
  match l:
    case 0n:
      h
    case 1n+_:
      Inl{{==}}

def check.cs(+g: N.Prog, +q: Ss.Fix, cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: U32, +ck: Maybe<&2, Ss.Call>, +st: Re.Step(g, 0n, Nil{}, Nil{}, Nil{}, cs, cs, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), up: E.Ends.up(u, w), +lo: Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g))), h: N.Memory.now(g, q, cs, u, m, ck)) -> N.Check.now(g, q, cs, w, m, ck):
  match cs st re h:
    case S.Cells{+m0, +shown, +notes, +ss} +st +re h:
      Js.moved(g, 0n, Nil{}, m0, shown, notes, ss, S.Cells{m0, shown, notes, ss}, u, w, st, Unit{}, re, up, lo, q, m, ck, Rs.check.of(g, q, S.Cells{m0, shown, notes, ss}, u, m, ck, h))

def check(l: Nat, +g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: U32, +ck: Maybe<&2, Ss.Call>, +st: Re.Step(g, l, Nil{}, Nil{}, Nil{}, cs, cs, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), up: Up(l, u, w), +lo: Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g))), h: N.Memory.now(g, q, cs, u, m, ck)) -> Ro.Check.right(l, g, q, cs, w, m, ck):
  match l st up:
    case 0n +st up:
      check.cs(g, q, cs, u, w, m, ck, st, re, up, lo, h)
    case 1n+_ _ _:
      Unit{}

def reads(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +w0: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), f: Facts(g, l, a, cs, u, w), up: Up(l, u, w), +lo: Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g))), has: Rm.Has(g, q, a, cs, u, m),
  body: L.Body.far(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c), rd: Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, u, m, p, k, c)) -> Gc.And(Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, w, m, p, k, c), Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, w, m, p, k, c)):
  (+wr, (_, (_, (sp, bf)))) = f
  (+fi, (+re, (+od, (+fw, (_, (+no, +me)))))) = has
  +st = {Dr.step(g, l, Nil{}, cs, u, w, (fi, (re, (od, fw))), dr(g, l, cs, u, w, wr)) : Re.Step(g, l, Nil{}, Nil{}, Nil{}, cs, cs, u, w)}
  +ids = {Rm.ids(a, cs, no) : Al.Ids.noted(a, cs)}
  Rj.rest()(nr)(g)(q)(s)(r)(e)(wd)(l)(Nil{})(Nil{})(Nil{})(cs)(cs)(u)(w)(a)(w0)(m)(p)(k)(c)(hw)(h0)(hr)(st)(Unit{})(bf)(Inl{({==}, ({==}, {==}))})((Unit{}, ((Unit{}, Unit{}), (Unit{}, (Unit{}, Unit{})))))(ids)(ids)(Dr.told(g, cs, w))(Inl{{==}})(alone(l, g, r, cs, u, sp))(check(l, g, q, cs, u, w, m, N.All.check(a), st, re, up, lo, me))(body)(rd)

def self(+a: S.All, +l: Nat) -> Al.Alike(a, a, l):
  ((({==}, {==}), (({==}, {==}), ({==}, ({==}, {==})))), +j => {==})

def holds(l: Nat, +ts: Re.Tasks(), +m: U32, +bu: S.Yes(S.Nats.has(S.Tasks.lanes(ts), l)), +bs: Mm.Buffers, +two: Nat, +e: U32) -> Wh.Holds(l, ts, m, bs, two, e):
  match l bu:
    case 0n +bu:
      Inr{Inr{({==}, bu)}}
    case 1n+_ +bu:
      Inr{Inl{({==}, Inl{bu})}}

def Modes(+l: Nat, +a: S.All, +m: U32) -> Data:
  Gc.And(S.All.once(a), Gc.And(Gc.Alt({m == G.Mode.many() : U32}, S.Tasks.are_one(N.All.tasks(a))), N.Done.mode(N.All.tasks(a), m)))

def modes(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: L.Body.far(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c)) -> Modes(l, a, m):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{_, on}}, _}, Tuple{_, Tuple{Tuple{Inl{x}, Tuple{d, _}}, _}}}:
      (on, (Inl{x}, d))
    case Tuple{Tuple{Tuple{_, Tuple{_, on}}, _}, Tuple{_, Tuple{Tuple{Inr{Tuple{Tuple{x, _}, _}}, Tuple{d, _}}, _}}}:
      (on, (Inr{x}, d))

def steady(+g: N.Prog, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, f: Facts(g, l, a, cs, u, w)) -> Gc.And(Le.Wrote(g, l, cs, u, w), Gc.And(Is.Steady(l, N.Prog.two(g), u, w), S.Yes(S.Nats.has(S.Tasks.lanes(N.All.tasks(a)), l)))):
  (a, (b, (c, _))) = f
  (a, (b, c))

def join(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +w0: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), f: Gc.And(Le.Wrote(g, l, cs, u, w), Gc.And(Is.Steady(l, N.Prog.two(g), u, w), S.Yes(S.Nats.has(S.Tasks.lanes(N.All.tasks(a)), l)))),
  mo: Modes(l, a, m), ow: Al.Tasks.own(Some{I.Next(l, i)}, N.All.tasks(a), l, N.Turn{g, q, s, r, e, wd}, S.Said.ids(N.All.said(a)), cs, w), body: L.Body.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c), h: Gc.And(Al.Body.but(Some{i}, N.Turn{g, q, s, r, e, wd}, l, a, cs, w, m, p, k, c), Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, w, m, p, k, c))) ->
    Lc.On.with(Some{I.Next(l, i)}, N.Turn{g, q, s, r, e, wd}, l, w0, a, w, cs):
  (wr, (sd, +bu)) = f
  (on, (one, dm)) = mo
  (h1, h2) = h
  Jo.same(Some{I.Next(l, i)}, g, q, s, r, e, wd, l, cs, w, a, a, w0, m, p, k, c, Wh.both(a, a, l, self(a, l)), on, dm, one, holds(l, N.All.tasks(a), m, bu, w, N.Prog.two(g), e), ow, slot(l, Some{i}, g, q, s, r, e, wd, a, cs, u, w, m, p, k, c, hw, hr, wr, sd, bu, body), (buts(l, i, N.Turn{g, q, s, r, e, wd}, a, cs, w, m, p, k, c, h1), h2))

# LEMMA
def on(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +w0: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +f: Facts(g, l, a, cs, u, w), up: Up(l, u, w), +lo: Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g))), ow: Al.Tasks.own(Some{I.Next(l, i)}, N.All.tasks(a), l, N.Turn{g, q, s, r, e, wd}, S.Said.ids(N.All.said(a)), cs, w),
  +body: L.Body.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c), rd: Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, u, m, p, k, c)) -> Lc.On.with(Some{I.Next(l, i)}, N.Turn{g, q, s, r, e, wd}, l, w0, a, w, cs):
  join(i, g, q, s, r, e, wd, l, a, cs, u, w, w0, m, p, k, c, hw, hr, steady(g, l, a, cs, u, w, f), modes(Some{i}, g, q, s, r, e, wd, l, a, cs, u, m, p, k, c, body), ow, body, reads(Some{i}, g, q, s, r, e, wd, l, a, cs, u, w, w0, m, p, k, c, hw, h0, hr, f, up, lo, Rm.has(Some{i}, g, q, s, r, e, wd, l, a, cs, u, m, p, k, c, body), body, rd))
