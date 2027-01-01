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
import ../../Shader/proofs/meaning.bend as Me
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

# The words of the memory
# -----------------------

def At(+v: Bs(), +k: U32) -> Mb():
  Mm.Buffers.at(v, k)

def then.at(+a: Bs(), +b: Bs(), +c: Bs(), +k: U32, +x: Sc.Buffer.same(a, b, k), +y: Sc.Buffer.same(b, c, k)) -> Sc.Buffer.same(a, c, k):
  Equal.trans(Mb(), At(a, k), At(b, k), At(c, k), x, y)

def back.at(+a: Bs(), +b: Bs(), +k: U32, +x: Sc.Buffer.same(a, b, k)) -> Sc.Buffer.same(b, a, k):
  Equal.sym(Mb(), At(a, k), At(b, k), x)

def shared.one(+a: Bs(), +b: Bs(), h: Sc.Shared.same(a, b)) -> Sc.Buffer.same(a, b, 1):
  (x, _) = h
  x

def v.sized(+two: Nat, +f: U32, +ia: Nat, +b: Nat, +c: U32, +g: Ta.Gave, +i: Nat, +v: Bs(), h: Writes(two, f, ia, b, c, g, i, v)) -> So.Sized(two, v):
  ((a, _), _) = h
  a

def save.one(+two: Nat, +ws: Vs(), +v: Bs(), +sz: So.Sized(two, v)) -> Sc.Buffer.same(So.Out(two, ws, v), v, 1):
  shared.one(So.Out(two, ws, v), v, Rs.shared(two, v, So.Out(two, ws, v), Ns.sees(two, ws, v, sz)))

# LEMMA: the memory behind the pass without a stop
def passed.one(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, h: Sa.Passed(two, v0, bs, bw, w0, p, g0, t, i0)) -> Sc.Buffer.same(bw, St.After(La.Puts(p, t), v0), 1):
  ((_, (_, (_, +s1))), ((+sz, _), (+tp, (+tg, _)))) = h
  +m1 = St.After(La.Puts(p, t), v0)
  +m2 = Ed.Last(p, g0, t, i0, v0)
  +z2 = {Sq.sized.after(two, Ta.Gives(g0, Gr.U(i0)), m1, tg, Sq.sized.after(two, La.Puts(p, t), v0, tp, sz)) : So.Sized(two, m2)}
  then.at(bw, So.Out(two, w0, m2), m1, 1, back.at(So.Out(two, w0, m2), bw, 1, shared.one(So.Out(two, w0, m2), bw, s1)), then.at(So.Out(two, w0, m2), m2, m1, 1, save.one(two, w0, m2, z2), Kb.after.same(Ta.Gives(g0, Gr.U(i0)), m1, 1, tg, Cl.frame.low(g0, Gr.U(i0), 1, {==}))))

def bs.one(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, h: Sa.Passed(two, v0, bs, bw, w0, p, g0, t, i0)) -> Sc.Buffer.same(v0, bs, 1):
  (((_, (_, +s1)), _), _) = h
  shared.one(v0, bs, s1)

# LEMMA: and where Top writes
def start.one(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs(), +f: U32, +ia: Nat, +t1: St.There(Ta.Gives(Call(f), Gr.U(ia)), v), h: Runs(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v)) -> Sc.Buffer.same(V1(f, ia, v), v0, 1):
  ((_, +pa), (_, (_, (_, ((_, (+d2, _)), (_, (_, +s2))))))) = h
  then.at(V1(f, ia, v), v, v0, 1, Kb.after.same(Ta.Gives(Call(f), Gr.U(ia)), v, 1, t1, Cl.frame.low(Call(f), Gr.U(ia), 1, {==})),
    then.at(v, c2, v0, 1, shared.one(v, c2, s2), then.at(c2, bs, v0, 1, Hx.others(q, vs, bs, two, Gr.U(0n), 0, m, pc, wi, c2, 1, d2, {==}), back.at(v0, bs, 1, bs.one(two, v0, bs, bw, w0, p, g0, t, i0, pa)))))

def zeros.there(+cap: Nat, +b: Nat, +bw: Bs(), +e: {cap == Td2.Late(b) : Nat}, h: Cp.Can(cap, bw)) -> St.There(Hp.Zs(b), bw):
  (%e : Cp.Can(_, bw); h)

def cap.zeros(+cap: Nat, +b: Nat, +bw: Bs(), +e: {cap == Td2.Late(b) : Nat}) -> {Cp.Out(cap, bw) == St.After(Hp.Zs(b), bw) : Bs()}:
  %Equal.sym(Nat, cap, Td2.Late(b), e) : {Cp.Out(_, bw) == St.After(Hp.Zs(b), bw) : Bs()}
  {==}

def puts.there(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, h: Sa.Passed(two, v0, bs, bw, w0, p, g0, t, i0)) -> St.There(La.Puts(p, t), v0):
  (_, (_, (x, _))) = h
  x

# LEMMA. h1, h2: what the state says of the two words
def words(+ms: List<&2, Nt.Wd>, +n: Lr.Nums, +mk: Lw.Marks(), +two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs(), +f: U32, +ia: Nat, +c: U32, +g: Ta.Gave, +i: Nat, +ws: Vs(), +h: Runs(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v), wr: Writes(two, f, ia, b, c, g, i, v), +h1: {Me.Read(bw, 1, U32.add(Hp.Lim(b), 1)) == Some{0} : Mu()}, +h2: {Me.Read(bw, 1, Hp.Num(b)) == Some{c} : Mu()},
  lw: Lw.Words(ms, n, mk, Cp.Out(cap, bw), 1, 0n)) -> Lw.Words(ms, n, mk, So.Out(two, ws, V3(f, ia, b, c, g, i, v)), 1, 0n):
  ((_, +pa), ((+e, +ec), (+ca, _))) = h
  ((+sz, _), ((_, _), (+t1, (+t2, +t3)))) = wr
  +tp = {puts.there(two, v0, bs, bw, w0, p, g0, t, i0, pa) : St.There(La.Puts(p, t), v0)}
  +l = Nat.double(List.length(&2, Nt.Wd, ms))
  +v1 = V1(f, ia, v)
  +v2 = V2(f, ia, b, c, v)
  +v3 = V3(f, ia, b, c, g, i, v)
  +s3 = {Sq.sized.after(two, Ta.Gives(g, Gr.U(i)), v2, t3, Sq.sized.after(two, Hp.Cs(b, c), v1, t2, Sq.sized.after(two, Ta.Gives(Call(f), Gr.U(ia)), v, t1, sz))) : So.Sized(two, v3)}
  Ws.told(ms, n, mk, Cp.Out(cap, bw), So.Out(two, ws, v3),
    Bn.moved(l, Cp.Out(cap, bw), 1, 0n, v2, So.Out(two, ws, v3), 1, 0n, then.at(So.Out(two, ws, v3), v3, v2, 1, save.one(two, ws, v3, s3), Kb.after.same(Ta.Gives(g, Gr.U(i)), v2, 1, t3, Cl.frame.low(g, Gr.U(i), 1, {==}))),
      (%Equal.sym(Bs(), Cp.Out(cap, bw), St.After(Hp.Zs(b), bw), cap.zeros(cap, b, bw, ec)) : S.Words.both(l, _, 1, 0n, v2, 1, 0n);
        Hp.words(l, b, c, p, t, v0, bw, v1, e, tp, passed.one(two, v0, bs, bw, w0, p, g0, t, i0, pa), start.one(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, f, ia, t1, h), zeros.there(cap, b, bw, ec, ca), t2, h1, h2))), lw)

# LEMMA
def memory(g: N.Prog, +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +zs: List<&2, Nt.Wd>, +ms: List<&2, Nt.Wd>, +ps: Ne.Spots(), +two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs(), +e2: {N.Prog.two(g) == two : Nat}, +f: U32, +ia: Nat, +c: U32, +gg: Ta.Gave, +i: Nat, +ws: Vs(), +h: Runs(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v), +wr: Writes(two, f, ia, b, c, gg, i, v), me: N.Halted.memory(g, fx, k, Some{d}, zs, ms, c1, ps)) ->
  N.Halted.memory(g, fx, k, Some{d}, zs, ms, So.Out(two, ws, V3(f, ia, b, c, gg, i, v)), ps):
  +u = So.Out(two, ws, V3(f, ia, b, c, gg, i, v))
  Ne.memory(g, fx, k, d, zs, ms, c1, u, ps, (%Equal.sym(Nat, N.Prog.two(g), two, e2) : Ne.Near(c1, u, _); Cl.trans(two, c1, v, u, near(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, v.sized(two, f, ia, b, c, gg, i, v, wr), h), wrote(two, f, ia, b, c, gg, i, ws, v, wr))), me)
