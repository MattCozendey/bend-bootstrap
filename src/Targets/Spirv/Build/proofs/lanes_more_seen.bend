# The registers of a lane that shows
# ==================================
#
# regs: the registers 16 to 63 that the lane reads in its slice are those of its call, and the state says them as places. ends: where the memory of the lane ends, and how many pages the first lane has.

import Base
import ./lanes_shows_asked.bend as Ak
import ./lanes_boots_host.bend as Bh
import ./lanes_shows_ends.bend as Ed
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_holds.bend as H
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_known_on.bend as Ko
import ./lanes_shows_late.bend as La
import ../../Link/proofs/rel.bend as Lr
import ../../Shader/proofs/meaning.bend as Me
import ../../Model/shared/memory.bend as Mm
import ./lanes_make_memory.bend as Mm3
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_now.bend as N
import ./lanes_next_call.bend as Nc
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/num.bend as Nu
import ./lanes_shows_pages.bend as Pg
import ../../Machine/proofs/park_words.bend as Pw
import ./lanes_state.bend as S
import ../../Machine/proofs/group.bend as Sl
import ./lanes_saves_on.bend as So
import ../../Machine/proofs/stores.bend as St
import ./lanes_shows_tail.bend as Tax

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

# one register. i: how far from 16
def one(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +ws: Vs(), +t: U32, +i: Nat, +p: La.Two, +gg: Tax.Gave, +u: Bs(), +j: Nat, +x: U32, +hj: Gc.Le(1n+j, 48n), +sz: So.Sized(two, v), +li: Gc.Le(64n, i), +sl: So.Sized(two, Ed.Last(p, gg, t, i, v)), +tp: St.There(La.Puts(p, t), v), +tg: St.There(Tax.Gives(gg, Gr.U(i)), St.After(La.Puts(p, t), v)), +wi: Tax.Within(gg, i, Ed.Lk(two)),
  +f30: {Nu.fits(Nm.n30(), Ko.Size(two)) == True{} : Bool}, +se: Nc.Seen(l, two, u, So.Out(two, ws, Ed.Last(p, gg, t, i, v))), +h: {Me.Read(u, 0, Gr.U(16n+j)) == Some{x} : Mu()}) -> {Ak.Reg(v, Gr.U(16n+j)) == x : U32}:
  (_, (+b, _)) = se
  +w = So.Out(two, ws, Ed.Last(p, gg, t, i, v))
  +d = Nat.add(112n, Nat.mul(32n, two))
  +e1 = {Bh.both.at(Nat.sub(Sl.Slice.links(two), 16n), j, u, 0, 16n, w, K.le.lt(j, d, K.le.trans(1n+j, 48n, d, hj, K.le.trans(48n, 112n, d, {==}, K.le.add(112n, Nat.mul(32n, two))))), b) : {Me.Read(u, 0, Gr.U(Nat.add(16n, j))) == Me.Read(w, 0, Gr.U(Nat.add(16n, j))) : Mu()}}
  +e2 = Ed.machine.of(two, ws, t, i, p, gg, v, 16n+j, K.le.add(16n, j), K.le.mono(16n, 1n+j, 48n, hj), sz, li, sl, tp, tg, wi, f30)
  Equal.cong(Mu(), U32, z => Pw.Val(z), Me.Read(v, 0, Gr.U(16n+j)), Some{x}, Equal.trans(Mu(), Me.Read(v, 0, Gr.U(16n+j)), Me.Read(w, 0, Gr.U(16n+j)), Some{x}, Equal.sym(Mu(), Me.Read(w, 0, Gr.U(16n+j)), Me.Read(v, 0, Gr.U(16n+j)), e2),
    Equal.trans(Mu(), Me.Read(w, 0, Gr.U(16n+j)), Me.Read(u, 0, Gr.U(16n+j)), Some{x}, Equal.sym(Mu(), Me.Read(u, 0, Gr.U(16n+j)), Me.Read(w, 0, Gr.U(16n+j)), e1), h)))

def Regs(+v: Bs(), +start: Nat, +lim: Nat, +base: Nat, +hp: Nat, +lr: Nat, +tp: Nat, +en: Nat) -> Data:
  Gc.And(Gc.And({Ak.Reg(v, 16) == S.Bytes(hp) : U32}, Gc.And({Ak.Reg(v, 18) == S.Bytes(lr) : U32}, Gc.And({Ak.Reg(v, 24) == S.Bytes(tp) : U32}, {Ak.Reg(v, 28) == S.Bytes(en) : U32}))),
    Gc.And({Ak.Reg(v, 40) == S.Bytes(start) : U32}, Gc.And({Ak.Reg(v, 50) == S.Bytes(lim) : U32}, {Ak.Reg(v, 54) == S.Bytes(base) : U32})))

# LEMMA
def regs(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +ws: Vs(), +t: U32, +i: Nat, +p: La.Two, +gg: Tax.Gave, +u: Bs(), +n: Lr.Nums, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +lay: S.Lay, +sz: So.Sized(two, v), +li: Gc.Le(64n, i), +sl: So.Sized(two, Ed.Last(p, gg, t, i, v)), +tpu: St.There(La.Puts(p, t), v), +tg: St.There(Tax.Gives(gg, Gr.U(i)), St.After(La.Puts(p, t), v)), +wi: Tax.Within(gg, i, Ed.Lk(two)),
  +f30: {Nu.fits(Nm.n30(), Ko.Size(two)) == True{} : Bool}, +se: Nc.Seen(l, two, u, So.Out(two, ws, Ed.Last(p, gg, t, i, v))), h: S.Space.at(n, u, S.Space{start, lim, base, old, Gc.Regs{hp, lr, from, to, tp, full, en, next}, lay})) -> Regs(v, start, lim, base, hp, lr, tp, en):
  match h:
    case Tuple{Tuple{+r16, Tuple{+r18, Tuple{_, Tuple{_, Tuple{+r24, Tuple{_, Tuple{+r28, _}}}}}}}, Tuple{+r40, Tuple{_, Tuple{_, Tuple{+r50, +r54}}}}}:
      ((one(l, two, vs, v, ws, t, i, p, gg, u, 0n, S.Bytes(hp), {==}, sz, li, sl, tpu, tg, wi, f30, se, Mp.low(n, hp, u, 8n, r16)), (one(l, two, vs, v, ws, t, i, p, gg, u, 2n, S.Bytes(lr), {==}, sz, li, sl, tpu, tg, wi, f30, se, Mp.low(n, lr, u, 9n, r18)),
        (one(l, two, vs, v, ws, t, i, p, gg, u, 8n, S.Bytes(tp), {==}, sz, li, sl, tpu, tg, wi, f30, se, Mp.low(n, tp, u, 12n, r24)), one(l, two, vs, v, ws, t, i, p, gg, u, 12n, S.Bytes(en), {==}, sz, li, sl, tpu, tg, wi, f30, se, Mp.low(n, en, u, 14n, r28))))),
        (one(l, two, vs, v, ws, t, i, p, gg, u, 24n, S.Bytes(start), {==}, sz, li, sl, tpu, tg, wi, f30, se, Mp.low(n, start, u, 20n, r40)), (one(l, two, vs, v, ws, t, i, p, gg, u, 34n, S.Bytes(lim), {==}, sz, li, sl, tpu, tg, wi, f30, se, Mp.low(n, lim, u, 25n, r50)), one(l, two, vs, v, ws, t, i, p, gg, u, 38n, S.Bytes(base), {==}, sz, li, sl, tpu, tg, wi, f30, se, Mp.low(n, base, u, 27n, r54)))))

# The end of the memory
# ---------------------

def Pu(+u: Bs(), +v: Bs(), +en: Nat, +pu: Nat, +pa: Nat) -> Data:
  Gc.And(Gc.And({en == Mn.W(pu) : Nat}, Gc.And(Gc.Le(pu, pa), Gc.And(Gc.Le(pa, U32.to_nat(65535)), Pg.Size(u, pa)))),
    Gc.And(Gc.And(S.Control.is(u, 32, Gr.U(pu)), Gc.And(S.Control.is(u, 34, Gr.U(pa)), Gc.And(S.Control.is(u, 33, 0), S.Control.is(u, 35, 0)))), {Ak.Reg(v, 34) == Gr.U(pa) : U32}))

def End(l: Nat, +u: Bs(), +v: Bs(), +en: Nat) -> Data:
  match l:
    case 0n:
      Hp.Ex(Nat, pu => Hp.Ex(Nat, pa => Pu(u, v, en, pu, pa)))
    case 1n+_:
      Gc.And(Gc.And(S.Control.is(u, 32, 0), S.Control.is(u, 34, 0)), {Ak.Reg(v, 34) == 0 : U32})

def le.of(+a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> Gc.Le(a, b):
  h

def num(+u: Bs(), +j: U32, +x: Nat, h: S.Control.is(u, j, U32.from_nat(x))) -> S.Control.is(u, j, Gr.U(x)):
  %Nu.u32.from(x) : S.Control.is(u, j, _)
  h

# LEMMA
def ends(l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +ws: Vs(), +t: U32, +i: Nat, +p: La.Two, +gg: Tax.Gave, +u: Bs(), +n: Lr.Nums, +top: Nat, +m: H.Mem(), +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +lay: S.Lay, +sz: So.Sized(two, v), +li: Gc.Le(64n, i), +sl: So.Sized(two, Ed.Last(p, gg, t, i, v)), +tpu: St.There(La.Puts(p, t), v), +tg: St.There(Tax.Gives(gg, Gr.U(i)), St.After(La.Puts(p, t), v)), +wi: Tax.Within(gg, i, Ed.Lk(two)),
  +f30: {Nu.fits(Nm.n30(), Ko.Size(two)) == True{} : Bool}, +se: Nc.Seen(l, two, u, So.Out(two, ws, Ed.Last(p, gg, t, i, v))), h: S.Arrays.at(l, n, u, m, S.Space{start, lim, base, old, Gc.Regs{hp, lr, from, to, tp, full, en, next}, lay}), gr: N.Ground.frame(l, n, top, u)) -> End(l, u, v, en):
  match l se h gr:
    case 0n +se Tuple{_, Tuple{+pu, Tuple{+e, Tuple{+pa, Tuple{+a, Tuple{+b, Tuple{+c, Tuple{Tuple{+x, +y}, Tuple{+z, +w}}}}}}}}} _:
      (pu, (pa, ((e, (le.of(pu, pa, a), (Mm3.q.most(pa, b), c))), ((num(u, 32, pu, x), (num(u, 34, pa, z), (y, w))), one(0n, two, vs, v, ws, t, i, p, gg, u, 18n, Gr.U(pa), {==}, sz, li, sl, tpu, tg, wi, f30, se, num(u, 34, pa, z))))))
    case 1n+(+j) +se _ Tuple{_, Tuple{Tuple{+x, +y}, _}}:
      ((x, y), one(1n+j, two, vs, v, ws, t, i, p, gg, u, 18n, 0, {==}, sz, li, sl, tpu, tg, wi, f30, se, y))
