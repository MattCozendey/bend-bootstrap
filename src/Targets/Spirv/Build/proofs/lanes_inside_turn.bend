# The turn of a lane that stays in its call
# =========================================
#
# The walk makes one turn and is in the call still. Then the lane makes this turn on its slice (./lanes_inside_blank.bend, ./lanes_inside_did.bend), and knows the walk with one turn more (./lanes_inside_onward.bend): LEMMA turn, Went of ./lanes_inside_ahead.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_memory.bend as Mo
import ../../Machine/proofs/may_loose.bend as Ls
import ./lanes_state.bend as S
import ./lanes_keeps.bend as Kp
import ./lanes_now.bend as N
import ./lanes_own_view.bend as O
import ./lanes_own_notes.bend as On
import ./lanes_own_rule.bend as Os
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_track.bend as Tr
import ./lanes_walk_more.bend as Wm
import ./lanes_walk_reads.bend as Wr
import ./lanes_walk_turn.bend as Wt
import ./lanes_behind_sees.bend as Be
import ./lanes_inside_part.bend as Pt
import ./lanes_inside_store.bend as Sr
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_quit.bend as Qu
import ./lanes_inside_headed.bend as Hx
import ./lanes_inside_ended.bend as En
import ./lanes_inside_blank.bend as Bk
import ./lanes_inside_ahead.bend as Ah
import ./lanes_lane.bend as L
import ./lanes_inside_stays.bend as Sy
import ./lanes_inside_counts.bend as Ct
import ./lanes_inside_did.bend as Did
import ./lanes_inside_poor.bend as Poo
import ./lanes_inside_onward.bend as Onw
import ./lanes_done_touches.bend as Dts
import ./lanes_says.bend as Lss

def Vs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def goes.of(q: L.Deed, h: Mu.Mute(q)) -> Qu.Goes(q):
  match q h:
    case L.Deed.plain{} _:
      {==}
    case L.Deed.arrays{} _:
      {==}
    case L.Deed.fails{} h:
      K.ff(Qu.Goes(L.Deed.fails{}), h)
    case L.Deed.bulk{} h:
      K.ff(Qu.Goes(L.Deed.bulk{}), h)
    case L.Deed.pushes{} h:
      K.ff(Qu.Goes(L.Deed.pushes{}), h)
    case L.Deed.asks{} h:
      K.ff(Qu.Goes(L.Deed.asks{}), h)
    case L.Deed.again{} h:
      K.ff(Qu.Goes(L.Deed.again{}), h)
    case L.Deed.returns{} h:
      K.ff(Qu.Goes(L.Deed.returns{}), h)
    case L.Deed.inner{} h:
      K.ff(Qu.Goes(L.Deed.inner{}), h)
    case L.Deed.collected{} h:
      K.ff(Qu.Goes(L.Deed.collected{}), h)
    case L.Deed.last{} h:
      K.ff(Qu.Goes(L.Deed.last{}), h)
    case L.Deed.calls{} h:
      K.ff(Qu.Goes(L.Deed.calls{}), h)
    case L.Deed.notes{} h:
      K.ff(Qu.Goes(L.Deed.notes{}), h)
    case L.Deed.skips{} h:
      K.ff(Qu.Goes(L.Deed.skips{}), h)
    case L.Deed.joins{} h:
      K.ff(Qu.Goes(L.Deed.joins{}), h)
    case L.Deed.says{} h:
      K.ff(Qu.Goes(L.Deed.says{}), h)
    case L.Deed.adopts{} h:
      K.ff(Qu.Goes(L.Deed.adopts{}), h)
    case L.Deed.pops{} h:
      K.ff(Qu.Goes(L.Deed.pops{}), h)
    case L.Deed.gets{} h:
      K.ff(Qu.Goes(L.Deed.gets{}), h)
    case L.Deed.leaves{} h:
      K.ff(Qu.Goes(L.Deed.leaves{}), h)
    case L.Deed.parks{} h:
      K.ff(Qu.Goes(L.Deed.parks{}), h)
    case L.Deed.beside{} h:
      K.ff(Qu.Goes(L.Deed.beside{}), h)
    case L.Deed.learns{} h:
      K.ff(Qu.Goes(L.Deed.learns{}), h)
    case L.Deed.lates{} h:
      K.ff(Qu.Goes(L.Deed.lates{}), h)
    case L.Deed.halts{} h:
      K.ff(Qu.Goes(L.Deed.halts{}), h)
    case L.Deed.wants{} h:
      K.ff(Qu.Goes(L.Deed.wants{}), h)
    case L.Deed.shows{} h:
      K.ff(Qu.Goes(L.Deed.shows{}), h)

# What the walk says of its turn
# ------------------------------

def Says(+two: Nat, +last: Bool, +q: Ck.Rule, +ts: T.Touches()) -> Data:
  Gc.And(Yes(Ls.Touches.may(Gr.U(two), ts)), Gc.And(Mo.Yes(Mo.Touches.may(q, ts)), {Wr.Reads.own(ts, two, last) == True{} : Bool}))

# the walk says it of other variables of the same machine
def says(+goes: Bool, +last: Bool, +q: Ck.Rule, +two: Nat, +z: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +vs: Vs(), +ws: Vs(), fm: Tr.From(two, vs, z), +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1), h: Lss.Step.says(Tr.Act.turn{}, False{}, goes, last, q, two, z, w, z1, u1)) -> Says(two, last, q, Be.Touched(vs, w)):
  (+fv, (+cv, +tv)) = fm
  (_, (+us, ((+fu, (+cu, +tu)), (+lo, (+ma, +rd))))) = h
  %Equal.sym(T.Touches(), Be.Touched(vs, w), Be.Touched(us, w), Dts.turn(vs, us, w, Me.St{ws, u1}, Wm.agree(vs, us, z, Gr.U(two), fv, fu, cv, cu, tv, tu), fv, fu, run)) : Says(two, last, q, _)
  (lo, (ma, rd))

# What the lemmas on the turn want
# --------------------------------

def sees.of(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +x0: S.Cpu, +u0: Mm.Buffers, +m0: Os.Words(), +hs: N.Halfs(), +j: Nat, h: Onw.Told(g, l, cs, s, x0, u0, m0, ks, hs, ys, n, j, zh, w, t, last, vm, v)) -> Wt.Sees(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w, t, v):
  (_, ((_, ((_, +un), +ar)), (+kp, ((_, +vw), +sc)))) = h
  ((un, ar), (kp, (vw, sc)))

def cpu.of(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +x0: S.Cpu, +u0: Mm.Buffers, +m0: Os.Words(), +hs: N.Halfs(), +j: Nat, h: Onw.Told(g, l, cs, s, x0, u0, m0, ks, hs, ys, n, j, zh, w, t, last, vm, v)) -> S.Vars.cpu(vm, zh):
  (_, (((a, _), _), _)) = h
  a

def good.of(+l: Nat, +two: Nat, +last: Bool, +q: Ck.Rule, +ns: O.Ps(), +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u1: Mm.Buffers, a: Says(two, last, q, Be.Touched(vs, w)), h: Mr.More(l, two, q, ns, vs, w, ws, u1)) -> Pt.Good(q, ns, l, two, last, Be.Touched(vs, w)):
  (_, (ma, rd)) = a
  ((fr, fi), _) = h
  ((ma, rd), (fr, fi))

def low.of(+two: Nat, +last: Bool, +q: Ck.Rule, +ts: T.Touches(), a: Says(two, last, q, ts)) -> Yes(Ls.Touches.may(Gr.U(two), ts)):
  (b, _) = a
  b

def facts(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +x0: S.Cpu, +u0: Mm.Buffers, +m0: Os.Words(), +hs: N.Halfs(), +j: Nat, +ws: Vs(), +u1: Mm.Buffers, +sz: {W.Size(v, 0) == W.Size(w, 0) : Maybe<&2, U32>}, +st: Sr.Stand(n9, g, x, l, cs, m, ks, s, p), +sa: Says(N.Prog.two(g), last, Kr.Rule(n9, x, p), Be.Touched(vs, w)), +hm: Mr.More(l, N.Prog.two(g), Kr.Rule(n9, x, p), On.Notes(ys, n, s), vs, w, ws, u1), +fr: Tr.From(N.Prog.two(g), vs, zh), +fm: Gt.Full(vm), +tm: Wm.Two.is(vm, Gr.U(N.Prog.two(g))),
  +h: Onw.Told(g, l, cs, s, x0, u0, m0, ks, hs, ys, n, j, zh, w, t, last, vm, v)) -> Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v):
  ((sz, st), ((good.of(l, N.Prog.two(g), last, Kr.Rule(n9, x, p), On.Notes(ys, n, s), vs, w, ws, u1, sa, hm), sees.of(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, x0, u0, m0, hs, j, h)), (fr, (fm, (cpu.of(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, x0, u0, m0, hs, j, h), tm)))))

# The turn
# --------

# what else is known of it, and what is asked of it
def Asked(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +own: Maybe<&2, S.Own>, +more: Vs(), +ws: Vs(), +u1: Mm.Buffers, +z1: S.Cpu) -> Data:
  Gc.And(Gc.And(Gc.And(N.Turned(N.Prog.two(g), vs, w, ws, u1), S.Vars.cpu(ws, z1)), Gc.And(S.Placed(z1), N.Rests(g, z1, u1))), Gc.And(Gc.And(S.Control.is(v, 0, 0), S.Control.is(u1, 0, 0)), Gc.And(Gc.And(Gc.And(Ct.Near(s, p), Kp.Keeps(l, w, u1)), Yes(Ls.Touches.may(Gr.U(N.Prog.two(g)), Be.Touched(vs, w)))), Did.Lent(l, own, s, p, more, w, u1))))

# the numbers of the lane
def Mine(+l: Nat, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +n1: U32, +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32) -> Data:
  Gc.And(Qu.Lane(vm, more, v, bs, start, size, wd, me), Gc.And(Mu.Mute(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs})), En.Num.of(l, me)))

def status.of(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +cs: S.Cells, +s: S.Space, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +us: Vs(), +v3: Mm.Buffers, h: Ah.Did(g, l, own, cs, s, vm, more, v, us, v3)) -> S.Control.is(v3, 0, 0):
  ((_, a), _) = h
  a

def out(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +x0: S.Cpu, +u0: Mm.Buffers, +m0: Os.Words(), +hs: N.Halfs(), +j: Nat, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Vs(), +u1: Mm.Buffers, +z1: S.Cpu, +en: {n == N.Task.count(own, es, xs) : Nat}, +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +hm: Mr.More(l, N.Prog.two(g), Kr.Rule(n9, x, p), On.Notes(ys, n, s), vs, w, ws, u1), +mi: Mine(l, vm, more, v, n1, bs, start, size, wd, me), +as: Asked(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, own, more, ws, u1, z1),
  +on: Ah.Goes.on(g, l, own, es, cs, s, Ah.At{x0, u0, m0, ks, hs, xs, ys}, Ah.Now{j, zh, w, t, last}, vm, v), stop: Ah.Stops(N.Prog.two(g), x0, u0), ed: Sy.Ends(l, w, u1), h: En.Comes(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1)) -> Ah.Went(g, l, own, es, cs, s, Ah.At{x0, u0, m0, ks, hs, xs, ys}, j, vm, more, v):
  (+la, (+mu, +ne)) = mi
  (((+tu, +cz), (+pl, +re)), ((+q0, +q1), ((+nr, +lo), +le))) = as
  (+us, (+v3, (+t3, (+ts, +dn)))) = h
  +di = {Did.did(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, own, n1, more, bs, start, size, wd, me, ws, u1, us, v3, t3, ts, f, la, mu, hm, ((q0, q1), (lo, le)), dn) : Ah.Did(g, l, own, cs, s, vm, more, v, us, v3)}
  +ge = {Onw.onward(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, m0, own, es, xs, x0, u0, hs, j, more, ws, u1, z1, us, v3, t3, ts, en, f, hm, dn,
    ((tu, cz), ((Poo.poor(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, n1, more, bs, start, size, wd, me, ws, u1, Onw.run.of(g, vs, w, ws, u1, tu), f, la, goes.of(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs}), mu), ne), re), ((q1, pl), (nr, lo)))), status.of(g, l, own, cs, s, vm, more, v, us, v3, di), on)
    : Ah.Goes.on(g, l, own, es, cs, s, Ah.Forks(Ah.At{x0, u0, m0, ks, hs, xs, ys}, N.Turn.half(us, v3)), Ah.Now{1n+j, z1, u1, t3, False{}}, us, v3)}
  (us, (v3, (Ah.Now{1n+j, z1, u1, t3, False{}}, ((di, (({==}, {==}), ge)), (stop, Did.rises(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, more, ws, u1, us, v3, t3, ts, f, dn, ed))))))

# LEMMA. The lane makes its turn in the call
def turn(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +x0: S.Cpu, +u0: Mm.Buffers, +m0: Os.Words(), +hs: N.Halfs(), +j: Nat, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Vs(), +u1: Mm.Buffers, +z1: S.Cpu, +en: {n == N.Task.count(own, es, xs) : Nat}, +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +hm: Mr.More(l, N.Prog.two(g), Kr.Rule(n9, x, p), On.Notes(ys, n, s), vs, w, ws, u1), +mi: Mine(l, vm, more, v, n1, bs, start, size, wd, me), +as: Asked(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, own, more, ws, u1, z1),
  +on: Ah.Goes.on(g, l, own, es, cs, s, Ah.At{x0, u0, m0, ks, hs, xs, ys}, Ah.Now{j, zh, w, t, last}, vm, v), stop: Ah.Stops(N.Prog.two(g), x0, u0), ed: Sy.Ends(l, w, u1)) -> Ah.Went(g, l, own, es, cs, s, Ah.At{x0, u0, m0, ks, hs, xs, ys}, j, vm, more, v):
  (+la, (+mu, +ne)) = mi
  (((+tu, _), _), _) = as
  out(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, own, es, xs, x0, u0, m0, hs, j, n1, more, bs, start, size, wd, me, ws, u1, z1, en, f, hm, mi, as, on, stop, ed,
    Bk.ended(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, n1, more, bs, start, size, wd, me, ws, u1, Onw.run.of(g, vs, w, ws, u1, tu), f, la, goes.of(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs}), mu), ne, hm))
