# The first lane at the collector
# ===============================
#
# LEMMA at: what the lane that stops leaves is the place Halted.at of ./lanes_now.bend. The words of the call are in its frame, and behind them the frame of the collection.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Gp
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Shader/proofs/meaning.bend as Me
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_halts_cap.bend as Cp
import ./lanes_boot_keep.bend as Bk
import ./lanes_boots_act.bend as Ba
import ./lanes_boots_words.bend as Bw
import ./lanes_enter_control.bend as Cc
import ./lanes_halt_run.bend as Hr
import ./lanes_halt_same.bend as Hx
import ./lanes_halts_close.bend as Cl
import ./lanes_halts_end.bend as He
import ./lanes_halts_heap.bend as Hp
import ./lanes_halts_near.bend as Ne
import ./lanes_halts_same.bend as Sa
import ./lanes_halts_slot.bend as Sl
import ./lanes_halts_twin.bend as Tw
import ./lanes_inside_clause.bend as Ic
import ./lanes_now.bend as N
import ./lanes_save_plain.bend as Sp
import ./lanes_saves_on.bend as So
import ./lanes_shows_ends.bend as Ed
import ./lanes_shows_late.bend as La
import ./lanes_shows_tail.bend as Ta
import ./lanes_shows_quiet.bend as Sq
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_words.bend as Lw

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Two places
# ----------

def off(+x: Nat, +j: Nat, +fx: Bw.Fits(x), +fj: Bw.Fits(j), +l: Gc.Le(1n+j, x)) -> {U32.is_eq(Gr.U(x), Gr.U(j)) == False{} : Bool}:
  Pp.other.word(x, j, fx, fj, (%No.neq.sym(j, x) : {_ == False{} : Bool}; K.lt.ne(j, x, K.le.lt(j, x, l))))

def nots(+x: Nat, +j: Nat, +fx: Bw.Fits(x), +fj: Bw.Fits(j), +l: Gc.Le(1n+j, x)) -> Yes(Bool.not(U32.is_eq(Gr.U(x), Gr.U(j)))):
  %Equal.sym(Bool, U32.is_eq(Gr.U(x), Gr.U(j)), False{}, off(x, j, fx, fj, l)) : Yes(Bool.not(_))
  {==}

def less(+k: Nat, +x: Nat, +y: Nat, +l: Gc.Le(x, y)) -> Gc.Le(x, Nat.add(y, k)):
  K.le.trans(x, y, Nat.add(y, k), l, K.le.add(y, k))

def fit(+k: Nat, +ia: Nat, +fi: Bw.Fits(Nat.add(ia, 3n)), +k3: Gc.Le(k, 3n)) -> Bw.Fits(Nat.add(ia, k)):
  Nu.fits.le(Nm.n32(), Nat.add(ia, k), Nat.add(ia, 3n), K.le.mono(ia, k, 3n, k3), fi)

# a word before the frame of the collection
def below(+f: U32, +ia: Nat, +j: Nat, +fi: Bw.Fits(Nat.add(ia, 3n)), +fj: Bw.Fits(j), +l: Gc.Le(1n+j, ia)) -> Yes(St.Not(Ta.Gives(He.Call(f), Gr.U(ia)), 0, Gr.U(j))):
  +q = Bool.not(U32.is_eq(Gr.U(ia), Gr.U(j)))
  +q1 = Bool.not(U32.is_eq(U32.add(Gr.U(ia), 1), Gr.U(j)))
  +q2 = Bool.not(U32.is_eq(U32.add(Gr.U(ia), 2), Gr.U(j)))
  +q3 = Bool.not(U32.is_eq(U32.add(Gr.U(ia), 3), Gr.U(j)))
  K.and.i(q3, Bool.and(q2, Bool.and(q1, Bool.and(q, True{}))), (%Gr.nat(ia, 3n) : Yes(Bool.not(U32.is_eq(_, Gr.U(j)))); nots(Nat.add(ia, 3n), j, fi, fj, less(3n, 1n+j, ia, l))),
    K.and.i(q2, Bool.and(q1, Bool.and(q, True{})), (%Gr.nat(ia, 2n) : Yes(Bool.not(U32.is_eq(_, Gr.U(j)))); nots(Nat.add(ia, 2n), j, fit(2n, ia, fi, {==}), fj, less(2n, 1n+j, ia, l))),
      K.and.i(q1, Bool.and(q, True{}), (%Gr.nat(ia, 1n) : Yes(Bool.not(U32.is_eq(_, Gr.U(j)))); nots(Nat.add(ia, 1n), j, fit(1n, ia, fi, {==}), fj, less(1n, 1n+j, ia, l))),
        K.and.i(q, True{}, nots(ia, j, (%K.add.zero(ia) : Bw.Fits(_); fit(0n, ia, fi, {==})), fj, l), {==}))))

# What the frame of the collection has
# ------------------------------------

def Mine(+f: U32, +ia: Nat) -> St.Stores():
  Ta.Gives(He.Call(f), Gr.U(ia))

def same(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  No.eq.same(x)

def got3(+f: U32, +ia: Nat, +v: Bs()) -> {St.Get(Mine(f, ia), v, 0, U32.add(Gr.U(ia), 3)) == Some{1920} : Mu()}:
  %Equal.sym(Bool, U32.is_eq(U32.add(Gr.U(ia), 3), U32.add(Gr.U(ia), 3)), True{}, same(U32.add(Gr.U(ia), 3))) : {Bool.pick(Mu(), _, Some{1920}, St.Get([St.Store{0, U32.add(Gr.U(ia), 2), f}, St.Store{0, U32.add(Gr.U(ia), 1), 0}, St.Store{0, Gr.U(ia), 0}], v, 0, U32.add(Gr.U(ia), 3))) == Some{1920} : Mu()}
  {==}

def apart(+ia: Nat, +k: Nat, +n: Nat, +fi: Bw.Fits(Nat.add(ia, 3n)), +kn: Gc.Le(1n+k, n), +n3: Gc.Le(n, 3n)) -> {U32.is_eq(U32.add(Gr.U(ia), Gr.U(n)), U32.add(Gr.U(ia), Gr.U(k))) == False{} : Bool}:
  %Gr.nat(ia, n) : {U32.is_eq(_, U32.add(Gr.U(ia), Gr.U(k))) == False{} : Bool}
  %Gr.nat(ia, k) : {U32.is_eq(Gr.U(Nat.add(ia, n)), _) == False{} : Bool}
  off(Nat.add(ia, n), Nat.add(ia, k), fit(n, ia, fi, n3), fit(k, ia, fi, K.le.trans(k, 1n+k, 3n, K.le.succ(k, k, K.le.refl(k)), K.le.trans(1n+k, n, 3n, kn, n3))), (%K.add.succ(ia, k) : Gc.Le(_, Nat.add(ia, n)); K.le.mono(ia, 1n+k, n, kn)))

def got2(+f: U32, +ia: Nat, +v: Bs(), +fi: Bw.Fits(Nat.add(ia, 3n))) -> {St.Get(Mine(f, ia), v, 0, U32.add(Gr.U(ia), 2)) == Some{f} : Mu()}:
  %Equal.sym(Bool, U32.is_eq(U32.add(Gr.U(ia), 3), U32.add(Gr.U(ia), 2)), False{}, apart(ia, 2n, 3n, fi, {==}, {==})) : {Bool.pick(Mu(), _, Some{1920}, St.Get([St.Store{0, U32.add(Gr.U(ia), 2), f}, St.Store{0, U32.add(Gr.U(ia), 1), 0}, St.Store{0, Gr.U(ia), 0}], v, 0, U32.add(Gr.U(ia), 2))) == Some{f} : Mu()}
  %Equal.sym(Bool, U32.is_eq(U32.add(Gr.U(ia), 2), U32.add(Gr.U(ia), 2)), True{}, same(U32.add(Gr.U(ia), 2))) : {Bool.pick(Mu(), _, Some{f}, St.Get([St.Store{0, U32.add(Gr.U(ia), 1), 0}, St.Store{0, Gr.U(ia), 0}], v, 0, U32.add(Gr.U(ia), 2))) == Some{f} : Mu()}
  {==}

def zero.if(b: Bool, c: Bool, +x: Mu(), h: Yes(Bool.or(b, c))) -> {Bool.pick(Mu(), b, Some{0}, Bool.pick(Mu(), c, Some{0}, x)) == Some{0} : Mu()}:
  match b c h:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} h:
      Empty.absurd({x == Some{0} : Mu()}, K.ff(Empty, h))

def got.low(+f: U32, +ia: Nat, +v: Bs(), +x: U32, +e3: {U32.is_eq(U32.add(Gr.U(ia), 3), x) == False{} : Bool}, +e2: {U32.is_eq(U32.add(Gr.U(ia), 2), x) == False{} : Bool}, +h: Yes(Bool.or(U32.is_eq(U32.add(Gr.U(ia), 1), x), U32.is_eq(Gr.U(ia), x)))) -> {St.Get(Mine(f, ia), v, 0, x) == Some{0} : Mu()}:
  %Equal.sym(Bool, U32.is_eq(U32.add(Gr.U(ia), 3), x), False{}, e3) : {Bool.pick(Mu(), _, Some{1920}, St.Get([St.Store{0, U32.add(Gr.U(ia), 2), f}, St.Store{0, U32.add(Gr.U(ia), 1), 0}, St.Store{0, Gr.U(ia), 0}], v, 0, x)) == Some{0} : Mu()}
  %Equal.sym(Bool, U32.is_eq(U32.add(Gr.U(ia), 2), x), False{}, e2) : {Bool.pick(Mu(), _, Some{f}, St.Get([St.Store{0, U32.add(Gr.U(ia), 1), 0}, St.Store{0, Gr.U(ia), 0}], v, 0, x)) == Some{0} : Mu()}
  zero.if(U32.is_eq(U32.add(Gr.U(ia), 1), x), U32.is_eq(Gr.U(ia), x), Me.Read(v, 0, x), h)

def got1(+f: U32, +ia: Nat, +v: Bs(), +fi: Bw.Fits(Nat.add(ia, 3n))) -> {St.Get(Mine(f, ia), v, 0, U32.add(Gr.U(ia), 1)) == Some{0} : Mu()}:
  got.low(f, ia, v, U32.add(Gr.U(ia), 1), apart(ia, 1n, 3n, fi, {==}, {==}), apart(ia, 1n, 2n, fi, {==}, {==}), (%Equal.sym(Bool, U32.is_eq(U32.add(Gr.U(ia), 1), U32.add(Gr.U(ia), 1)), True{}, same(U32.add(Gr.U(ia), 1))) : Yes(Bool.or(_, U32.is_eq(Gr.U(ia), U32.add(Gr.U(ia), 1)))); {==}))

def apart0(+ia: Nat, +n: Nat, +fi: Bw.Fits(Nat.add(ia, 3n)), +kn: Gc.Le(1n, n), +n3: Gc.Le(n, 3n)) -> {U32.is_eq(U32.add(Gr.U(ia), Gr.U(n)), Gr.U(ia)) == False{} : Bool}:
  %Gr.nat(ia, n) : {U32.is_eq(_, Gr.U(ia)) == False{} : Bool}
  off(Nat.add(ia, n), ia, fit(n, ia, fi, n3), (%K.add.zero(ia) : Bw.Fits(_); fit(0n, ia, fi, {==})), (%K.add.zero(ia) : Gc.Le(1n+_, Nat.add(ia, n)); (%K.add.succ(ia, 0n) : Gc.Le(_, Nat.add(ia, n)); K.le.mono(ia, 1n, n, kn))))

def got0(+f: U32, +ia: Nat, +v: Bs(), +fi: Bw.Fits(Nat.add(ia, 3n))) -> {St.Get(Mine(f, ia), v, 0, Gr.U(ia)) == Some{0} : Mu()}:
  got.low(f, ia, v, Gr.U(ia), apart0(ia, 3n, fi, {==}, {==}), apart0(ia, 2n, fi, {==}, {==}), (%Equal.sym(Bool, U32.is_eq(Gr.U(ia), Gr.U(ia)), True{}, same(Gr.U(ia))) : Yes(Bool.or(U32.is_eq(U32.add(Gr.U(ia), 1), Gr.U(ia)), _)); K.or.t(U32.is_eq(U32.add(Gr.U(ia), 1), Gr.U(ia)))))

# The words of the call
# ---------------------

def END(+two: Nat, +f: U32, +ia: Nat, +b: Nat, +c: U32, +g0: Ta.Gave, +i0: Nat, +ws: Vs(), +v: Bs()) -> Bs():
  So.Out(two, ws, He.V3(f, ia, b, c, g0, i0, v))

def small(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs(), h: He.Runs(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v)) -> Sw.Small(two):
  ((x, _), _) = h
  x

def fits3(+two: Nat, +ia: Nat, +sm: Sw.Small(two), +lk: Gc.Le(4n+ia, Ed.Lk(two))) -> Bw.Fits(Nat.add(ia, 3n)):
  %K.add.comm(3n, ia) : Bw.Fits(_)
  Sl.fits(two, 3n+ia, sm, lk)

def links.fit(+two: Nat, +sm: Sw.Small(two)) -> Bw.Fits(Ed.Lk(two)):
  Nu.fits.le(Nm.n32(), Ed.Lk(two), Gp.Slice.size(two), Ba.link.all(two), K.p2.fst(Bw.Fits(Gp.Slice.size(two)), {Nu.fits(Nm.n30(), Gp.Slice.size(two)) == True{} : Bool}, sm))

def under(+two: Nat, +ia: Nat, +j: Nat, +l: Gc.Le(1n+j, ia), +lk: Gc.Le(4n+ia, Ed.Lk(two))) -> Gc.Le(1n+j, Ed.Lk(two)):
  K.le.trans(1n+j, ia, Ed.Lk(two), l, K.le.trans(ia, 4n+ia, Ed.Lk(two), K.le.right(4n, ia), lk))

def one(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs(), +f: U32, +ia: Nat, +c: U32, +ws: Vs(), +j: Nat, +lo: Gc.Le(64n, j), +l: Gc.Le(1n+j, ia), +lk: Gc.Le(4n+ia, Ed.Lk(two)), +h: He.Runs(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v), +wr: He.Writes(two, f, ia, b, c, g0, i0, v)) -> {Me.Read(END(two, f, ia, b, c, g0, i0, ws, v), 0, Gr.U(j)) == Me.Read(bw, 0, Gr.U(j)) : Mu()}:
  +sm = {small(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, h) : Sw.Small(two)}
  +hi = {under(two, ia, j, l, lk) : Gc.Le(1n+j, Ed.Lk(two))}
  Sl.same(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, f, ia, c, ws, j, lo, hi, below(f, ia, j, fits3(two, ia, sm, lk), Sl.fits(two, j, sm, hi), l), h, wr)

# a word of two halves that are as they were
def has(+n: Lr.Nums, +w: Nt.Wd, +u: Bs(), +v: Bs(), +i: Nat, +x: {Me.Read(v, 0, Gr.U(Nat.double(i))) == Me.Read(u, 0, Gr.U(Nat.double(i))) : Mu()}, +y: {Me.Read(v, 0, Gr.U(1n+Nat.double(i))) == Me.Read(u, 0, Gr.U(1n+Nat.double(i))) : Mu()}, h: Ls.Has(n, w, u, 0, i)) -> Ls.Has(n, w, v, 0, i):
  (+lo, (+hi, (z, (+a, +b)))) = h
  (lo, (hi, (z, ((%Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : {Me.Read(v, 0, _) == Some{lo} : Mu()}; Equal.trans(Mu(), Me.Read(v, 0, Gr.U(Nat.double(i))), Me.Read(u, 0, Gr.U(Nat.double(i))), Some{lo}, x, (%Ls.at.u(i) : {Me.Read(u, 0, _) == Some{lo} : Mu()}; a))),
    (%Equal.sym(U32, U32.add(Ls.At(i), 1), Gr.U(1n+Nat.double(i)), Cc.one(i)) : {Me.Read(v, 0, _) == Some{hi} : Mu()}; Equal.trans(Mu(), Me.Read(v, 0, Gr.U(1n+Nat.double(i))), Me.Read(u, 0, Gr.U(1n+Nat.double(i))), Some{hi}, y, (%Cc.one(i) : {Me.Read(u, 0, _) == Some{hi} : Mu()}; b)))))))

# LEMMA
def words(zs: List<&2, Nt.Wd>, +n: Lr.Nums, +k: Nat, +two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs(), +f: U32, +ia: Nat, +c: U32, +ws: Vs(), +lo: Gc.Le(64n, Nat.double(k)), +hi: Gc.Le(Nat.double(Nat.add(List.length(&2, Nt.Wd, zs), k)), ia), +lk: Gc.Le(4n+ia, Ed.Lk(two)), +h: He.Runs(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v), +wr: He.Writes(two, f, ia, b, c, g0, i0, v), hw: Ls.Words(zs, n, bw, 0, k)) -> Ls.Words(zs, n, END(two, f, ia, b, c, g0, i0, ws, v), 0, k):
  match zs hi hw:
    case Nil{} _ _:
      Unit{}
    case Con{+w, +rest} +hi Tuple{x, tl}:
      +k1 = {K.le.trans(2n+Nat.double(k), Nat.double(1n+Nat.add(List.length(&2, Nt.Wd, rest), k)), ia, K.double.le(1n+k, 1n+Nat.add(List.length(&2, Nt.Wd, rest), k), K.le.right(List.length(&2, Nt.Wd, rest), k)), hi) : Gc.Le(2n+Nat.double(k), ia)}
      (has(n, w, bw, END(two, f, ia, b, c, g0, i0, ws, v), k, one(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, f, ia, c, ws, Nat.double(k), lo, K.le.trans(1n+Nat.double(k), 2n+Nat.double(k), ia, K.le.right(1n, 1n+Nat.double(k)), k1), lk, h, wr), one(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, f, ia, c, ws, 1n+Nat.double(k), K.le.trans(64n, Nat.double(k), 1n+Nat.double(k), lo, K.le.right(1n, Nat.double(k))), k1, lk, h, wr), x),
        words(rest, n, 1n+k, two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, f, ia, c, ws, K.le.trans(64n, Nat.double(k), 2n+Nat.double(k), lo, K.le.right(2n, Nat.double(k))), (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, rest), 1n+k), 1n+Nat.add(List.length(&2, Nt.Wd, rest), k), K.add.succ(List.length(&2, Nt.Wd, rest), k)) : Gc.Le(Nat.double(_), ia); hi), lk, h, wr, tl))

# The frame of the collection
# ---------------------------

def call.at(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs(), +f: U32, +ia: Nat, +c: U32, +ws: Vs(), +k: Nat, +x: U32, +k3: Gc.Le(k, 3n), +lo: Gc.Le(64n, ia), +lk: Gc.Le(4n+ia, Ed.Lk(two)), +li: Gc.Le(64n, i0), +gw: Ta.Within(g0, i0, ia), +e: {St.Get(Mine(f, ia), v, 0, Gr.U(Nat.add(ia, k))) == Some{x} : Mu()}, +h: He.Runs(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v), +wr: He.Writes(two, f, ia, b, c, g0, i0, v)) -> {Me.Read(END(two, f, ia, b, c, g0, i0, ws, v), 0, Gr.U(Nat.add(ia, k))) == Some{x} : Mu()}:
  +sm = {small(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, h) : Sw.Small(two)}
  +j = Nat.add(ia, k)
  +ge = {K.le.add(ia, k) : Gc.Le(ia, j)}
  +hi = {K.le.trans(1n+j, 4n+ia, Ed.Lk(two), (%K.add.comm(k, ia) : Gc.Le(1n+_, 4n+ia); (%K.add.comm(ia, k) : Gc.Le(1n+_, 4n+ia); (%K.add.comm(ia, 3n) : Gc.Le(1n+Nat.add(ia, k), 1n+_); K.le.mono(ia, k, 3n, k3)))), lk) : Gc.Le(1n+j, Ed.Lk(two))}
  +fi = {fits3(two, ia, sm, lk) : Bw.Fits(Nat.add(ia, 3n))}
  Sl.call(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, f, ia, c, ws, j, x, K.le.trans(64n, ia, j, lo, ge), hi, Ed.no.frame(g0, j, i0, ia, li, Sl.fits(two, j, sm, hi), (%K.add.zero(ia) : Bw.Fits(_); fit(0n, ia, fi, {==})), Inr{ge}, gw), e, h, wr)

# What the whole machine has
# --------------------------

def third(+two: Nat, +v: Bs(), +u: Bs(), h: Ne.Near(v, u, two)) -> Sc.Buffer.same(u, v, 3):
  (_, (_, (_, (x, _)))) = h
  x

# the tables of the program
def tables(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs(), +f: U32, +ia: Nat, +c: U32, +ws: Vs(), +h: He.Runs(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v), +wr: He.Writes(two, f, ia, b, c, g0, i0, v)) -> Sc.Buffer.same(END(two, f, ia, b, c, g0, i0, ws, v), bw, 3):
  ((+sm, +pa), (_, (_, (_, ((_, (+d2, _)), +vw))))) = h
  +sv = {He.v.sized(two, f, ia, b, c, g0, i0, v, wr) : So.Sized(two, v)}
  He.then.at(END(two, f, ia, b, c, g0, i0, ws, v), v, bw, 3, third(two, v, END(two, f, ia, b, c, g0, i0, ws, v), He.wrote(two, f, ia, b, c, g0, i0, ws, v, wr)),
    He.then.at(v, c2, bw, 3, third(two, c2, v, Cl.view(two, v, c2, sv, vw)),
      He.then.at(c2, bs, bw, 3, Hx.others(q, vs, bs, two, Gr.U(0n), 0, m, pc, wi, c2, 3, d2, {==}),
        He.then.at(bs, v0, bw, 3, He.back.at(v0, bs, 3, third(two, bs, v0, He.seen(two, v0, bs, bw, w0, p, g0, t, i0, pa))), He.back.at(bw, v0, 3, third(two, v0, bw, He.passed(two, v0, bs, bw, w0, p, g0, t, i0, pa)))))))

# the word j of control below 6, which neither Halt nor the save writes. st: Halt
def low(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs(), +f: U32, +ia: Nat, +c: U32, +ws: Vs(), +j: Nat, +lo: Gc.Le(64n, ia), +lk: Gc.Le(4n+ia, Ed.Lk(two)), +li: Gc.Le(64n, i0), +j6: Gc.Le(1n+j, 64n), +kn: {Me.Read(c2, 0, Gr.U(j)) == Me.Read(bs, 0, Gr.U(j)) : Mu()}, +no: Yes(St.Not(Sp.Low(T.D(ws, Ma.Pc()), T.D(ws, Ma.Fp()), T.D(ws, Ma.Alt()), T.D(ws, Ma.Sp()), T.D(ws, Ma.Acc())), 0, Gr.U(j))), +h: He.Runs(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v), wr: He.Writes(two, f, ia, b, c, g0, i0, v)) -> {Me.Read(END(two, f, ia, b, c, g0, i0, ws, v), 0, Gr.U(j)) == Me.Read(v0, 0, Gr.U(j)) : Mu()}:
  ((+sm, +pa), (_, (_, (_, (_, +vw))))) = h
  ((+sz, _), ((_, +gw), (+t1, (+t2, +t3)))) = wr
  +l1 = {K.le.trans(1n+j, 64n, ia, j6, lo) : Gc.Le(1n+j, ia)}
  +hi = {under(two, ia, j, l1, lk) : Gc.Le(1n+j, Ed.Lk(two))}
  +fj = {Sl.fits(two, j, sm, hi) : Bw.Fits(j)}
  +v1 = He.V1(f, ia, v)
  +v2 = He.V2(f, ia, b, c, v)
  +v3 = He.V3(f, ia, b, c, g0, i0, v)
  +s3 = {Sq.sized.after(two, Ta.Gives(g0, Gr.U(i0)), v2, t3, Sq.sized.after(two, Hp.Cs(b, c), v1, t2, Sq.sized.after(two, Mine(f, ia), v, t1, sz))) : So.Sized(two, v3)}
  Sl.chain(Sl.At(END(two, f, ia, b, c, g0, i0, ws, v), j), Sl.At(v3, j), Sl.At(v2, j), Sl.At(v0, j), Ic.low(two, ws, v3, j, s3, K.le.trans(1n+j, 64n, 66n, j6, {==}), no), St.kept(Ta.Gives(g0, Gr.U(i0)), v2, 0, Gr.U(j), t3, Ed.no.frame(g0, j, i0, Ed.Lk(two), li, fj, links.fit(two, sm), Inl{j6}, gw)),
    Sl.chain(Sl.At(v2, j), Sl.At(v1, j), Sl.At(v, j), Sl.At(v0, j), St.kept(Hp.Cs(b, c), v1, 0, Gr.U(j), t2, {==}), St.kept(Mine(f, ia), v, 0, Gr.U(j), t1, below(f, ia, j, fits3(two, ia, sm, lk), fj, l1)),
      Sl.chain(Sl.At(v, j), Sl.At(c2, j), Sl.At(bs, j), Sl.At(v0, j), Sa.seen(two, c2, v, j, Sl.size.hi(two, j, hi), vw), kn, Equal.sym(Mu(), Sl.At(v0, j), Sl.At(bs, j), Sl.before(two, v0, bs, bw, w0, p, g0, t, i0, j, hi, pa)))))

def halt.low(q: Hr.Vals, +vs: Vs(), +two: Nat, +m: U32, +pc: U32, +wi: U32, +v: Bs(), +c: Bs(), +sm: Sw.Small(two), +h: Tw.One(q, vs, two, Gr.U(0n), m, pc, wi, v, c)) -> Gc.And({Me.Read(c, 0, 0) == Me.Read(v, 0, 0) : Mu()}, {Me.Read(c, 0, 5) == Me.Read(v, 0, 5) : Mu()}):
  match q h:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} +h:
      +q0 = {Hr.Vals{la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st} : Hr.Vals}
      (Tw.free.stays(q0, vs, two, Gr.U(0n), m, pc, wi, v, c, 0n, 0, sm, {==}, {==}, {==}, h), Tw.free.stays(q0, vs, two, Gr.U(0n), m, pc, wi, v, c, 0n, 5, sm, {==}, {==}, {==}, h))

def two.run(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs(), h: He.Runs(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v)) -> Tw.One(q, vs, two, Gr.U(0n), m, pc, wi, bs, c2):
  (_, (_, (_, (_, (x, _))))) = h
  x

# LEMMA
def calm(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs(), +f: U32, +ia: Nat, +c: U32, +ws: Vs(), +lo: Gc.Le(64n, ia), +lk: Gc.Le(4n+ia, Ed.Lk(two)), +li: Gc.Le(64n, i0), +h: He.Runs(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v), +wr: He.Writes(two, f, ia, b, c, g0, i0, v), +k0: S.Control.is(v0, 0, 0), +k5: S.Control.is(v0, 5, 0)) -> N.Calm(END(two, f, ia, b, c, g0, i0, ws, v)):
  +kn = {halt.low(q, vs, two, m, pc, wi, bs, c2, small(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, h), two.run(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, h)) : Gc.And({Me.Read(c2, 0, 0) == Me.Read(bs, 0, 0) : Mu()}, {Me.Read(c2, 0, 5) == Me.Read(bs, 0, 5) : Mu()})}
  (Equal.trans(Mu(), Me.Read(END(two, f, ia, b, c, g0, i0, ws, v), 0, 0), Me.Read(v0, 0, 0), Some{0}, low(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, f, ia, c, ws, 0n, lo, lk, li, {==}, K.p2.fst({Me.Read(c2, 0, 0) == Me.Read(bs, 0, 0) : Mu()}, {Me.Read(c2, 0, 5) == Me.Read(bs, 0, 5) : Mu()}, kn), {==}, h, wr), k0),
    Equal.trans(Mu(), Me.Read(END(two, f, ia, b, c, g0, i0, ws, v), 0, 5), Me.Read(v0, 0, 5), Some{0}, low(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, f, ia, c, ws, 5n, lo, lk, li, {==}, K.p2.snd({Me.Read(c2, 0, 0) == Me.Read(bs, 0, 0) : Mu()}, {Me.Read(c2, 0, 5) == Me.Read(bs, 0, 5) : Mu()}, kn), {==}, h, wr), k5))

# The place
# ---------

def table(+u: Bs(), +v: Bs(), +x: U32, +y: U32, +e: Sc.Buffer.same(v, u, 3), +h: {Me.Read(u, 3, x) == Some{y} : Mu()}) -> {Me.Read(v, 3, x) == Some{y} : Mu()}:
  Equal.trans(Mu(), Me.Read(v, 3, x), Me.Read(u, 3, x), Some{y}, Bk.read.of(v, u, 3, x, e), h)

# the two words of the slot i, where the first one is at ia and k behind it
def holds(+v: Bs(), +i: Nat, +x: U32, +y: U32, +a: {Me.Read(v, 0, Gr.U(Nat.double(i))) == Some{x} : Mu()}, +b: {Me.Read(v, 0, Gr.U(1n+Nat.double(i))) == Some{y} : Mu()}) -> W.Holds(v, 0, Ls.At(i), x, y):
  ((%Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : {Me.Read(v, 0, _) == Some{x} : Mu()}; a), (%Equal.sym(U32, U32.add(Ls.At(i), 1), Gr.U(1n+Nat.double(i)), Cc.one(i)) : {Me.Read(v, 0, _) == Some{y} : Mu()}; b))

def to(+u: Bs(), +ia: Nat, +k: Nat, +x: U32, +h: {Me.Read(u, 0, Gr.U(Nat.add(ia, k))) == Some{x} : Mu()}) -> {Me.Read(u, 0, Gr.U(Nat.add(k, ia))) == Some{x} : Mu()}:
  (%K.add.comm(ia, k) : {Me.Read(u, 0, Gr.U(_)) == Some{x} : Mu()}; h)

# LEMMA. k: where the frame of the collection is, in words of 64 bits
def frame(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs(), +f: U32, +k: Nat, +c: U32, +ws: Vs(), +lo: Gc.Le(64n, Nat.double(k)), +lk: Gc.Le(4n+Nat.double(k), Ed.Lk(two)), +li: Gc.Le(64n, i0), +gw: Ta.Within(g0, i0, Nat.double(k)), +h: He.Runs(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v), +wr: He.Writes(two, f, Nat.double(k), b, c, g0, i0, v)) ->
  Gc.And(W.Holds(END(two, f, Nat.double(k), b, c, g0, i0, ws, v), 0, Ls.At(k), 0, 0), W.Holds(END(two, f, Nat.double(k), b, c, g0, i0, ws, v), 0, Ls.At(1n+k), f, 1920)):
  +ia = Nat.double(k)
  +sm = {small(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, h) : Sw.Small(two)}
  +fi = {fits3(two, ia, sm, lk) : Bw.Fits(Nat.add(ia, 3n))}
  +u = END(two, f, ia, b, c, g0, i0, ws, v)
  (holds(u, k, 0, 0, to(u, ia, 0n, 0, call.at(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, f, ia, c, ws, 0n, 0, {==}, lo, lk, li, gw, (%Equal.sym(Nat, Nat.add(ia, 0n), ia, K.add.zero(ia)) : {St.Get(Mine(f, ia), v, 0, Gr.U(_)) == Some{0} : Mu()}; got0(f, ia, v, fi)), h, wr)),
      to(u, ia, 1n, 0, call.at(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, f, ia, c, ws, 1n, 0, {==}, lo, lk, li, gw, (%Equal.sym(U32, Gr.U(Nat.add(ia, 1n)), U32.add(Gr.U(ia), 1), Gr.nat(ia, 1n)) : {St.Get(Mine(f, ia), v, 0, _) == Some{0} : Mu()}; got1(f, ia, v, fi)), h, wr))),
    holds(u, 1n+k, f, 1920, to(u, ia, 2n, f, call.at(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, f, ia, c, ws, 2n, f, {==}, lo, lk, li, gw, (%Equal.sym(U32, Gr.U(Nat.add(ia, 2n)), U32.add(Gr.U(ia), 2), Gr.nat(ia, 2n)) : {St.Get(Mine(f, ia), v, 0, _) == Some{f} : Mu()}; got2(f, ia, v, fi)), h, wr)),
      to(u, ia, 3n, 1920, call.at(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, f, ia, c, ws, 3n, 1920, {==}, lo, lk, li, gw, (%Equal.sym(U32, Gr.U(Nat.add(ia, 3n)), U32.add(Gr.U(ia), 3), Gr.nat(ia, 3n)) : {St.Get(Mine(f, ia), v, 0, _) == Some{1920} : Mu()}; got3(f, ia, v)), h, wr))))

def Slot(+top: Nat, +bank: Bool, +zs: List<&2, Nt.Wd>) -> Nat:
  Nat.add(Fr.Fp(1n, top, bank), List.length(&2, Nt.Wd, zs))

# LEMMA. zs: the words of the call, tb: where the table of the program is, i2: the code of the collection
def at(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs(), +f: U32, +c: U32, +ws: Vs(), +bk: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +kk: Ss.Call, +d: Ss.Call, +zs: List<&2, Nt.Wd>, +bank: Bool, +tb: U32, +i2: U32, +mm: List<&2, Nt.Wd>, +ps: Ne.Spots(),
  +lo: Gc.Le(64n, Nat.double(Fr.Fp(1n, top, bank))), +lk: Gc.Le(4n+Nat.double(Slot(top, bank, zs)), Ed.Lk(two)), +li: Gc.Le(64n, i0), +gw: Ta.Within(g0, i0, Nat.double(Slot(top, bank, zs))), +h: He.Runs(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v), +wr: He.Writes(two, f, Nat.double(Slot(top, bank, zs)), b, c, g0, i0, v),
  +k0: S.Control.is(v0, 0, 0), +k5: S.Control.is(v0, 5, 0), pl: Lr.Place.at(n, Ss.Call.fn(kk), f), +t1: {Me.Read(bw, 3, 1) == Some{tb} : Mu()}, +t2: {Me.Read(bw, 3, U32.add(tb, Gr.U(1n+List.length(&2, Nt.Wd, zs)))) == Some{i2} : Mu()}, hw: Ls.Words(zs, n, bw, 0, Fr.Fp(1n, top, bank)),
  +h1: {Me.Read(bw, 1, U32.add(Hp.Lim(b), 1)) == Some{0} : Mu()}, +h2: {Me.Read(bw, 1, Hp.Num(b)) == Some{c} : Mu()}, lw: Lw.Words(mm, n, ms, Cp.Out(cap, bw), 1, 0n), me: N.Halted.memory(N.Prog{bk, n, y, top, two, ms}, fx, kk, Some{d}, zs, mm, c1, ps)) ->
  N.Halted.at(N.Prog{bk, n, y, top, two, ms}, fx, kk, Some{d}, S.Cpu{U32.inc(i2), Gr.U(Fr.Fp(1n, top, bank)), Gr.U(Fr.Alt(1n, top, bank)), 1, 4294967295}, END(two, f, Nat.double(Slot(top, bank, zs)), b, c, g0, i0, ws, v), ps):
  +k = Slot(top, bank, zs)
  +ia = Nat.double(k)
  +u = END(two, f, ia, b, c, g0, i0, ws, v)
  +lk1 = {K.double.le(Fr.Fp(1n, top, bank), k, K.le.add(Fr.Fp(1n, top, bank), List.length(&2, Nt.Wd, zs))) : Gc.Le(Nat.double(Fr.Fp(1n, top, bank)), ia)}
  +lo2 = {K.le.trans(64n, Nat.double(Fr.Fp(1n, top, bank)), ia, lo, lk1) : Gc.Le(64n, ia)}
  +e3 = {tables(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, f, ia, c, ws, h, wr) : Sc.Buffer.same(u, bw, 3)}
  +fr = {frame(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, f, k, c, ws, lo2, lk, li, gw, h, wr) : Gc.And(W.Holds(u, 0, Ls.At(k), 0, 0), W.Holds(u, 0, Ls.At(1n+k), f, 1920))}
  (bank, (f, (tb, (i2, (zs, (mm, (({==}, ({==}, {==})), (({==}, calm(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, f, ia, c, ws, lo2, lk, li, h, wr, k0, k5)), (pl, ((table(bw, u, 1, tb, e3, t1), (table(bw, u, U32.add(tb, Gr.U(1n+List.length(&2, Nt.Wd, zs))), i2, e3, t2), {==})),
    (words(zs, n, Fr.Fp(1n, top, bank), two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, f, ia, c, ws, lo, (%K.add.comm(Fr.Fp(1n, top, bank), List.length(&2, Nt.Wd, zs)) : Gc.Le(Nat.double(_), ia); K.le.refl(ia)), lk, h, wr, hw), (K.p2.fst(W.Holds(u, 0, Ls.At(k), 0, 0), W.Holds(u, 0, Ls.At(1n+k), f, 1920), fr),
      ((%Equal.sym(Nat, Nat.add(Fr.Fp(1n, top, bank), 1n+List.length(&2, Nt.Wd, zs)), 1n+k, K.add.succ(Fr.Fp(1n, top, bank), List.length(&2, Nt.Wd, zs))) : W.Holds(u, 0, Ls.At(_), f, 1920); K.p2.snd(W.Holds(u, 0, Ls.At(k), 0, 0), W.Holds(u, 0, Ls.At(1n+k), f, 1920), fr)),
        (He.words(mm, n, ms, two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, f, ia, c, g0, i0, ws, h, wr, h1, h2, lw), He.memory(N.Prog{bk, n, y, top, two, ms}, fx, kk, d, zs, mm, ps, two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, {==}, f, ia, c, g0, i0, ws, h, wr, me)))))))))))))))
