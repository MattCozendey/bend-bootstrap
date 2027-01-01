# The memory of a stop, where the lane leaves it
# ==============================================
#
# What the state knows of the memory is said of bw, behind the pass without a stop, with the room word 0 (Cp.Out). The pass with the stop starts from bs, behind the operation: Halt (c2), the frame of the collection, the two words of Top, the values of
# the jump, and the save. LEMMA memory: the state of a stop that Halt makes of the first memory is the state of the last one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_words.bend as Lw
import ./lanes_known_on.bend as Ko
import ./lanes_saves_on.bend as So
import ./lanes_shows_late.bend as La
import ./lanes_shows_tail.bend as Ta
import ./lanes_shows_ends.bend as Ed
import ./lanes_more_writes.bend as Mw
import ./lanes_topped.bend as Td2
import ./lanes_halt_run.bend as Hr
import ./lanes_halt_same.bend as Hx
import ./lanes_halts_cap.bend as Cp
import ./lanes_halts_same.bend as Sa
import ./lanes_halts_near.bend as Ne
import ./lanes_halts_close.bend as Cl
import ./lanes_halts_twin.bend as Tw
import ./lanes_halts_heap.bend as Hp
import ./lanes_walks_start.bend as Ws
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_shows_quiet.bend as Sq
import ./lanes_halts_here.bend as He
import ./lanes_kept_back.bend as Kb
import ./lanes_behind_next.bend as Bn
import ./lanes_ready_sim.bend as Rs
import ./lanes_start_saved.bend as Ns

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# The writes behind Halt
# ----------------------

# the frame of the collection, at ia, with the size f of the function
def Call(+f: U32) -> Ta.Gave:
  Ta.Gave.two{0, 0, f, 1920}

def V1(+f: U32, +ia: Nat, +v: Bs()) -> Bs():
  St.After(Ta.Gives(Call(f), Gr.U(ia)), v)

def V2(+f: U32, +ia: Nat, +b: Nat, +c: U32, +v: Bs()) -> Bs():
  St.After(Hp.Cs(b, c), V1(f, ia, v))

def V3(+f: U32, +ia: Nat, +b: Nat, +c: U32, +g: Ta.Gave, +i: Nat, +v: Bs()) -> Bs():
  St.After(Ta.Gives(g, Gr.U(i)), V2(f, ia, b, c, v))

# where they go
def Writes(+two: Nat, +f: U32, +ia: Nat, +b: Nat, +c: U32, +g: Ta.Gave, +i: Nat, +v: Bs()) -> Data:
  Gc.And(Gc.And(So.Sized(two, v), Gc.And(Gc.Le(64n, ia), Gc.Le(4n+ia, Ed.Lk(two)))), Gc.And(Gc.And(Gc.Le(64n, i), Ta.Within(g, i, Ed.Lk(two))), Gc.And(St.There(Ta.Gives(Call(f), Gr.U(ia)), v), Gc.And(St.There(Hp.Cs(b, c), V1(f, ia, v)), St.There(Ta.Gives(g, Gr.U(i)), V2(f, ia, b, c, v))))))

# LEMMA
def wrote(+two: Nat, +f: U32, +ia: Nat, +b: Nat, +c: U32, +g: Ta.Gave, +i: Nat, +ws: Vs(), +v: Bs(), h: Writes(two, f, ia, b, c, g, i, v)) -> Ne.Near(v, So.Out(two, ws, V3(f, ia, b, c, g, i, v)), two):
  ((+sz, (+la, +ha)), ((+li, +wi), (+t1, (+t2, +t3)))) = h
  +v1 = V1(f, ia, v)
  +v2 = V2(f, ia, b, c, v)
  +v3 = V3(f, ia, b, c, g, i, v)
  +s1 = {Sq.sized.after(two, Ta.Gives(Call(f), Gr.U(ia)), v, t1, sz) : So.Sized(two, v1)}
  +s2 = {Sq.sized.after(two, Hp.Cs(b, c), v1, t2, s1) : So.Sized(two, v2)}
  +s3 = {Sq.sized.after(two, Ta.Gives(g, Gr.U(i)), v2, t3, s2) : So.Sized(two, v3)}
  Cl.trans(two, v, v1, So.Out(two, ws, v3), Cl.frame(two, Call(f), ia, v, la, sz, t1, ha),
    Cl.trans(two, v1, v2, So.Out(two, ws, v3), Cl.heap(two, Hp.Cs(b, c), v1, t2, ({==}, ({==}, Unit{})), ({==}, ({==}, Unit{})), ({==}, ({==}, Unit{}))),
      Cl.trans(two, v2, v3, So.Out(two, ws, v3), Cl.frame(two, g, i, v2, li, s2, t3, wi), Cl.save(two, ws, v3, s3))))

# The two runs
# ------------

def ONE(+q: Hr.Vals, +vs: Vs(), +two: Nat, +m: U32, +pc: U32, +wi: U32, +v: Bs(), +c: Bs()) -> Data:
  Tw.One(q, vs, two, Gr.U(0n), m, pc, wi, v, c)

# v0: what the lane sees of bs, cap: the last word of the frames of the lane, b: the first one, c1: what Halt makes of the memory that the state has, c2: what it makes of bs, v: what the lane sees of c2
def Runs(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs()) -> Data:
  Gc.And(Gc.And(Sw.Small(two), Sa.Passed(two, v0, bs, bw, w0, p, g0, t, i0)), Gc.And(Gc.And(Mw.Two(t, b), {cap == Td2.Late(b) : Nat}), Gc.And(Cp.Can(cap, bw), Gc.And(ONE(q, vs, two, m, pc, wi, Cp.Out(cap, bw), c1), Gc.And(ONE(q, vs, two, m, pc, wi, bs, c2), S.View.of(c2, 0n, two, v))))))

def two.low(p: La.Two, +t: U32, +k: U32, +n: {U32.is_eq(k, 1) == False{} : Bool}) -> Kb.Low(La.Puts(p, t), k):
  match p:
    case La.Two.none{}:
      Unit{}
    case La.Two.both{_, _}:
      (n, (n, Unit{}))

def out.sized(+two: Nat, +ws: Vs(), +v: Bs(), +sz: So.Sized(two, v)) -> So.Sized(two, So.Out(two, ws, v)):
  Sq.sized.after(two, So.Puts(two, ws, v), v, So.there(two, ws, v, sz), sz)

def seen(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, h: Sa.Passed(two, v0, bs, bw, w0, p, g0, t, i0)) -> Ne.Near(bs, v0, two):
  ((+v1, _), ((+sz, _), _)) = h
  Cl.view(two, v0, bs, sz, v1)

# LEMMA: behind the pass without a stop
def passed(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, h: Sa.Passed(two, v0, bs, bw, w0, p, g0, t, i0)) -> Ne.Near(v0, bw, two):
  ((_, +vw), ((+sz, +li), (+tp, (+tg, +wi)))) = h
  +m1 = St.After(La.Puts(p, t), v0)
  +m2 = Ed.Last(p, g0, t, i0, v0)
  +s1 = {Sq.sized.after(two, La.Puts(p, t), v0, tp, sz) : So.Sized(two, m1)}
  +s2 = {Sq.sized.after(two, Ta.Gives(g0, Gr.U(i0)), m1, tg, s1) : So.Sized(two, m2)}
  Cl.trans(two, v0, m1, bw, Cl.heap(two, La.Puts(p, t), v0, tp, two.low(p, t, 0, {==}), two.low(p, t, 2, {==}), two.low(p, t, 3, {==})),
    Cl.trans(two, m1, m2, bw, Cl.frame(two, g0, i0, m1, li, s1, tg, wi),
      Cl.trans(two, m2, So.Out(two, w0, m2), bw, Cl.save(two, w0, m2, s2), Cl.sym(two, bw, So.Out(two, w0, m2), Cl.view(two, So.Out(two, w0, m2), bw, out.sized(two, w0, m2, s2), vw)))))

# LEMMA
def near(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs(), +sv: So.Sized(two, v), h: Runs(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v)) -> Ne.Near(c1, v, two):
  ((+sm, +pa), (_, (+ca, (+o1, (+o2, +vw))))) = h
  Cl.trans(two, c1, c2, v, Tw.near(q, vs, two, Gr.U(0n), m, pc, wi, Cp.Out(cap, bw), c1, bs, c2, sm, o1, o2,
    Cl.trans(two, Cp.Out(cap, bw), bw, bs, Cl.sym(two, bw, Cp.Out(cap, bw), Cl.cap(two, cap, bw, ca)), Cl.trans(two, bw, v0, bs, Cl.sym(two, v0, bw, passed(two, v0, bs, bw, w0, p, g0, t, i0, pa)), Cl.sym(two, bs, v0, seen(two, v0, bs, bw, w0, p, g0, t, i0, pa))))),
    Cl.view(two, v, c2, sv, vw))
