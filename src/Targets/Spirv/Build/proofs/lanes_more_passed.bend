# The pass of a lane that shows
# =============================
#
# passed: Due, the rest of the pass and the save, for a lane at its call that has room (pass of ./lanes_more_runs_pass.bend), and what it saves is what it would have saved without Show, with the words of Show, of Top and its variables over it
# (orders of ./lanes_more_runs.bend).

import Base
import ./lanes_shows_asked.bend as Ak
import ./lanes_atop.bend as At
import ./lanes_shows_ends.bend as Ed
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_holds.bend as H
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_jumps.bend as J
import ./lanes_known_on.bend as Ko
import ./lanes_shows_late.bend as La
import ../../Machine/proofs/lets.bend as Lt
import ./lanes_more_behind.bend as Mbh
import ./lanes_more_due.bend as Mdu
import ./lanes_more_gaps.bend as Mga
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_runs.bend as Mr
import ./lanes_more_runs_pass.bend as Mru
import ./lanes_more_shown.bend as Msh
import ./lanes_more_sets.bend as Mss
import ./lanes_more_step.bend as Mst
import ./lanes_more_top.bend as Mto
import ./lanes_more_vars.bend as Mv
import ./lanes_more_writes.bend as Mw
import ./lanes_more_zones.bend as Mz
import ./lanes_more_news.bend as Ne
import ./lanes_note_run.bend as Nrx
import ./lanes_shows_quiet.bend as Qu
import ./lanes_records.bend as Rs
import ./lanes_state.bend as S
import ./lanes_saved.bend as Saxx
import ./lanes_saves_on.bend as So
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/slot_view.bend as Swx
import ./lanes_shows_swap.bend as Sx
import ./lanes_steps.bend as T
import ./lanes_shows_tail.bend as Tax
import ./lanes_topped.bend as Td2
import ./lanes_top.bend as Tp
import ./lanes_on_view.bend as V

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def apart.top(g: Tax.Gave, +j: U32, +xs: Vs(), +bb: Nat, +c: Nat) -> Sx.Apart(Tax.Gives(g, j), At.Cs(xs, bb, c)):
  match g:
    case Tax.Gave.none{}:
      Unit{}
    case Tax.Gave.one{_, _}:
      ({==}, ({==}, Unit{}))
    case Tax.Gave.two{_, _, _, _}:
      ({==}, ({==}, ({==}, ({==}, Unit{}))))

def apart.puts(g: Tax.Gave, +j: U32, +p: La.Two, +t: U32) -> Sx.Apart(Tax.Gives(g, j), La.Puts(p, t)):
  match g:
    case Tax.Gave.none{}:
      Unit{}
    case Tax.Gave.one{_, _}:
      (Ed.no.memory(p, t, U32.add(j, 1)), (Ed.no.memory(p, t, j), Unit{}))
    case Tax.Gave.two{_, _, _, _}:
      (Ed.no.memory(p, t, U32.add(j, 3)), (Ed.no.memory(p, t, U32.add(j, 2)), (Ed.no.memory(p, t, U32.add(j, 1)), (Ed.no.memory(p, t, j), Unit{}))))

def covers(+p: La.Two, +t: U32, +xs: Vs(), +bb: Nat, +c: Nat, +e: Mw.Two(t, bb)) -> Sx.Covers(La.Puts(p, t), At.Cs(xs, bb, c)):
  %Equal.sym(St.Stores(), At.Cs(xs, bb, c), Td2.Cs(bb, c, At.Keep(xs)), At.cs(xs, bb, c)) : Sx.Covers(La.Puts(p, t), _)
  Mw.hides(p, t, bb, c, At.Keep(xs), e)

def Hw(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat) -> St.Stores():
  Mdu.Hs(es, two, vs, v, hp)

def Uw(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat) -> Lt.Sets():
  Mdu.Us(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c))

# the variables at the end
def Ws(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +us: Lt.Sets()) -> Vs():
  Mv.End(vs, ws, us, Uw(es, two, vs, v, hp, bb, c))

# the slice and the memory as the lane sees them at the end
def Mem(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +gg: Tax.Gave, +i: Nat) -> Bs():
  Mr.Last(gg, i, Mbh.Ts(es, two, vs, v, hp, bb, c), Hw(es, two, vs, v, hp), v)

# What Top sets
def Tops(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +us: Lt.Sets()) -> Data:
  +xs = {Mbh.Xs(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)) : Vs()}
  Gc.And(Gc.And(Lt.Yes(Lt.Sets.ok(us)), Lt.Yes(Lt.Sets.of(us, J.Top.vars()))),
    Gc.And(Gc.And(S.Vars.has(Lt.Puts(us, xs), G.Fc(), Tp.Min(Gr.U(c), T.D(xs, G.Fc()))), S.Vars.has(Lt.Puts(us, xs), G.Ripe(), Tp.Min(Gr.U(c), T.D(xs, G.Ripe())))),
      Gc.And(S.Vars.has(Lt.Puts(us, xs), G.Spec(), 0), S.Vars.has(Lt.Puts(us, xs), G.Ready(), U32.and(T.D(xs, G.Ready()), Nrx.Mask(Gr.U(c)))))))

def Order(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +us: Lt.Sets(), +p: La.Two, +gg: Tax.Gave, +t: U32, +i: Nat) -> Data:
  +xs = {Ws(es, two, vs, v, hp, bb, c, ws, us) : Vs()}
  +m = {Mem(es, two, vs, v, hp, bb, c, gg, i) : Bs()}
  {St.After(So.Puts(two, xs, m), St.After(Mbh.Ts(es, two, vs, v, hp, bb, c), St.After(Hw(es, two, vs, v, hp), So.Out(two, ws, Ed.Last(p, gg, t, i, v))))) == So.Out(two, xs, m) : Bs()}

def Ran(+l: Nat, +es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +us: Lt.Sets(), +gg: Tax.Gave, +i: Nat) -> Data:
  Hp.Ex(Bs(), ds => Hp.Ex(Bs(), ys => Hp.Ex(Bs(), xs => Mr.Made(l, two, vs, v, bs, Lt.Puts(Uw(es, two, vs, v, hp, bb, c), vs), St.After(Hw(es, two, vs, v, hp), v), Ws(es, two, vs, v, hp, bb, c, ws, us), Mem(es, two, vs, v, hp, bb, c, gg, i), ds, ys, xs))))

def Passed(+l: Nat, +es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +p: La.Two, +gg: Tax.Gave, +t: U32, +i: Nat) -> Data:
  Hp.Ex(Lt.Sets(), us => Gc.And(Ran(l, es, two, vs, v, bs, hp, bb, c, ws, us, gg, i), Gc.And(Order(es, two, vs, v, hp, bb, c, ws, us, p, gg, t, i), Tops(es, two, vs, v, hp, bb, c, us))))

def order(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +us: Lt.Sets(), +p: La.Two, +gg: Tax.Gave, +t: U32, +i: Nat, +sz: So.Sized(two, v), +ln: Gc.Le(List.length(&2, Rs.One, es), 8n), +lo: Gc.Le(64n, i), +wi: Tax.Within(gg, i, Ed.Lk(two)), +tp: St.There(La.Puts(p, t), v), +e2: Mw.Two(t, bb), +ps: H.Spots(), +ce: Mz.All.cells(es, hp, Saxx.Spots(ps)), +th: St.There(Hw(es, two, vs, v, hp), v), +tt: St.There(Mbh.Ts(es, two, vs, v, hp, bb, c), v)) ->
  Order(es, two, vs, v, hp, bb, c, ws, us, p, gg, t, i):
  +xs = {Ws(es, two, vs, v, hp, bb, c, ws, us) : Vs()}
  +m = {Mem(es, two, vs, v, hp, bb, c, gg, i) : Bs()}
  +ys = {Mbh.Xs(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)) : Vs()}
  Mr.orders(two, ws, xs, t, i, p, gg, Mbh.Ts(es, two, vs, v, hp, bb, c), Hw(es, two, vs, v, hp), v, Mst.save.there(two, xs, m, v, sz), Mst.save.there(two, ws, Ed.Last(p, gg, t, i, v), v, sz), Qu.values(gg, two, v, i, sz, wi), tt, tp, th,
    apart.top(gg, Gr.U(i), ys, bb, c), Mga.apart(gg, i, es, two, vs, v, hp, ps, So.links.of(two, v, sz), ln, ce, lo, wi), apart.puts(gg, Gr.U(i), p, t), covers(p, t, ys, bb, c, e2))

def join(+l: Nat, +es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +zs: Vs(), +p: La.Two, +gg: Tax.Gave, +t: U32, +i: Nat, +se: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +sm: Swx.Small(two), +sz: So.Sized(two, v), +rv: Lt.Room(vs), +qt: So.Quiet(two, ws, Ed.Last(p, gg, t, i, v), 0), +s0: S.Control.is(v, 0, 0), +lo: Gc.Le(64n, i), +wi: Tax.Within(gg, i, Ed.Lk(two)), +tp: St.There(La.Puts(p, t), v), +la: La.Sets(La.Late.vars(), vs, zs),
  +ln: Gc.Le(List.length(&2, Rs.One, es), 8n), +e2: Mw.Two(t, bb), +ps: H.Spots(), +ce: Mz.All.cells(es, hp, Saxx.Spots(ps)), +sh: Msh.Shown(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)), +tt: St.There(Mbh.Ts(es, two, vs, v, hp, bb, c), v), +nt: {St.Not(Mbh.Ts(es, two, vs, v, hp, bb, c), 0, 0) == True{} : Bool}, h: Mto.Run(Mbh.Xs(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)), St.After(Hw(es, two, vs, v, hp), v), c, Mbh.Ts(es, two, vs, v, hp, bb, c)), f: Tax.Goes(Tax.End.code(), zs, ws, gg, Gr.U(i))) -> Passed(l, es, two, vs, v, bs, hp, bb, c, ws, p, gg, t, i):
  (+go, (+th, (+nh, _))) = sh
  (+us, ((+tr, _), ((+ok, +of), +b))) = h
  +pp = Mdu.P(es, hp)
  (us, (Mru.pass(l, two, vs, v, ws, t, i, p, gg, zs, bs, Uw(es, two, vs, v, hp, bb, c), Hw(es, two, vs, v, hp), Mbh.Ts(es, two, vs, v, hp, bb, c), us, se, sm, sz, rv, qt, s0, lo, wi, Qu.values(gg, two, v, i, sz, wi), la, go, Mv.shown(es, Ak.Limit(v), Mdu.Q(two, vs, v, pp), Ne.Ba(bb), pp, Mdu.Tp(v), Mdu.Nb(two, vs, v), Gr.U(c)),
      Mss.again(es, Ak.Limit(v), Mdu.Q(two, vs, v, pp), Ne.Ba(bb), pp, Mdu.Tp(v), Mdu.Nb(two, vs, v), Gr.U(c), vs, rv), th, nh, tr, tt, nt, ok, of, f),
    (order(es, two, vs, v, hp, bb, c, ws, us, p, gg, t, i, sz, ln, lo, wi, tp, e2, ps, ce, th, tt), ((ok, of), b))))

# LEMMA
def passed(+l: Nat, +es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +zs: Vs(), +p: La.Two, +gg: Tax.Gave, +t: U32, +i: Nat, +se: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +sm: Swx.Small(two), +sz: So.Sized(two, v), +rv: Lt.Room(vs), +qt: So.Quiet(two, ws, Ed.Last(p, gg, t, i, v), 0), +s0: S.Control.is(v, 0, 0), +lo: Gc.Le(64n, i), +wi: Tax.Within(gg, i, Ed.Lk(two)), +tp: St.There(La.Puts(p, t), v), +la: La.Sets(La.Late.vars(), vs, zs),
  +ln: Gc.Le(List.length(&2, Rs.One, es), 8n), +e2: Mw.Two(t, bb), +ps: H.Spots(), +ce: Mz.All.cells(es, hp, Saxx.Spots(ps)), +sh: Msh.Shown(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)), be: Mbh.Behind(es, two, vs, v, hp, bb, c), f: Tax.Goes(Tax.End.code(), zs, ws, gg, Gr.U(i))) -> Passed(l, es, two, vs, v, bs, hp, bb, c, ws, p, gg, t, i):
  (h, (tt, nt)) = be
  join(l, es, two, vs, v, bs, hp, bb, c, ws, zs, p, gg, t, i, se, sm, sz, rv, qt, s0, lo, wi, tp, la, ln, e2, ps, ce, sh, tt, nt, h, f)
