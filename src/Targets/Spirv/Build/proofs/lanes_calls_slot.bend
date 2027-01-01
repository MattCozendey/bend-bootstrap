# The value of a sure return goes to the frame of the lane
# ========================================================
#
# xs: the variables after the head of the turn, p0: those behind it, in the new call z1. Aims (./lanes_aims.bend) says that the values of the jump lie in the words of the function that it enters, and the frame of z1 has room for these words.
# LEMMA given: this for the word of the instruction. LEMMA room: the place of the value is in the stack of the lane (Slot of ./lanes_pops_turn.bend). LEMMA after: Slot of ./lanes_lane_call.bend, behind the operation.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/frames.bend as Fr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_aims.bend as Ai
import ./lanes_behind_slot.bend as Bs
import ./lanes_calls_end.bend as Cn
import ./lanes_calls_pass.bend as Cp
import ./lanes_enter_places.bend as Ep
import ./lanes_jumps.bend as J
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_links.bend as Li2
import ./lanes_now.bend as N
import ./lanes_over_run.bend as Or
import ./lanes_plain_goto.bend as Pg
import ./lanes_pops_turn.bend as Pt
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_end.bend as Te
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# The word of the instruction
# ---------------------------

def same.var(+vs: Vs(), +i: U32, +a: U32, +b: U32, +ha: S.Vars.has(vs, i, a), +hb: S.Vars.has(vs, i, b)) -> {a == b : U32}:
  K.some.inj(U32, a, b, Equal.trans(Mu(), Some{a}, Me.At(U32, vs, i, 0), Some{b}, Equal.sym(Mu(), Me.At(U32, vs, i, 0), Some{a}, ha), hb))

def many(+k: U32, +e: {U32.and(k, 255) == 66 : U32}) -> {Ai.Many(k) == 1n : Nat}:
  %Equal.trans(U32, 66, U32.and(U32.and(k, 255), 127), U32.and(k, 127), (%Equal.sym(U32, U32.and(k, 255), 66, e) : {66 == U32.and(_, 127) : U32}; {==}), Ce.u32.and.assoc(k, 255, 127)) : {Bool.pick(Nat, U32.is_eq(_, 64), 2n, 1n) == 1n : Nat}
  {==}

def low(+k: U32, +xs: Vs(), +h: S.Vars.has(xs, Ma.Code(), U32.and(k, 255)), +hc: S.Vars.has(xs, Ma.Code(), J.Goto())) -> {U32.and(k, 255) == 66 : U32}:
  same.var(xs, Ma.Code(), U32.and(k, 255), 66, h, hc)

def goes.up(+k: U32, +c: {U32.and(k, 255) == 66 : U32}) -> {U32.is_eq(U32.and(k, 255), 66) == True{} : Bool}:
  %Equal.sym(U32, U32.and(k, 255), 66, c) : {U32.is_eq(_, 66) == True{} : Bool}
  {==}

def key(+xs: Vs(), +k: U32, +k2: U32, +pe: U32, +ek: {k == k2 : U32}, +e1: La.V(xs, Ma.PE(), Ai.First(k2)), +hp: S.Vars.has(xs, Ma.PE(), pe)) -> {Ai.First(k) == pe : U32}:
  same.var(xs, Ma.PE(), Ai.First(k), pe, (%Equal.sym(U32, k, k2, ek) : S.Vars.has(xs, Ma.PE(), Ai.First(_)); e1), hp)

def arity(+xs: Vs(), +v: Mm.Buffers, +f: U32, +d: U32, +p: U32, +p2: U32, +ep: {p == p2 : U32}, +e2: La.V(xs, Ma.PD(), p2), +pd: S.Vars.has(xs, Ma.PD(), d), +rd: Pg.Sure(v, f, d)) -> {Me.Read(v, 3, f) == Some{p} : Mu()}:
  %same.var(xs, Ma.PD(), d, p, pd, (%Equal.sym(U32, p, p2, ep) : S.Vars.has(xs, Ma.PD(), _); e2)) : {Me.Read(v, 3, f) == Some{_} : Mu()}
  rd

def given.in(+top: Nat, +pc: U32, +v: Mm.Buffers, +vs: Vs(), +xs: Vs(), +full: La.Fits(vs), +hv: La.V(vs, Ma.Pc(), pc), +run: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +f: U32, +d: U32, +rd: Pg.Sure(v, f, d), +pe: U32, +hp: S.Vars.has(xs, Ma.PE(), pe), +pd: S.Vars.has(xs, Ma.PD(), d),
  +k: U32, +p: U32, +n: U32, +k2: U32, +p2: U32, +r1: {Me.Read(v, 3, pc) == Some{k} : Mu()}, +r2: {Me.Read(v, 3, U32.add(pc, 3)) == Some{p} : Mu()}, +tk: Ai.Takes(v, k, p, n), +a: Gc.Le(Nat.add(Ai.Many(k), U32.to_nat(Ai.First(k))), U32.to_nat(n)), +b: Gc.Le(U32.to_nat(n), top), +wo: Bs.Words(pc, v, xs, k2, p2)) -> Bs.Given(top, v, f, pe, 1):
  match wo:
    case Tuple{+s1, Tuple{+s2, Tuple{+e1, +e2}}}:
      +c = {low(k, xs, Or.head.code(vs, v, pc, k, xs, v, full, hv, r1, run), hc) : {U32.and(k, 255) == 66 : U32}}
      %key(xs, k, k2, pe, Bs.word.eq(v, pc, k, k2, r1, s1), e1, hp) : Bs.Given(top, v, f, _, 1)
      Bs.goto.at(top, v, f, k, p, n, goes.up(k, c), many(k, c), arity(xs, v, f, d, p, p2, Bs.word.eq(v, U32.add(pc, 3), p, p2, r2, s2), e2, pd, rd), tk, a, b)

def given.of(+top: Nat, +pc: U32, +v: Mm.Buffers, +vs: Vs(), +xs: Vs(), +full: La.Fits(vs), +hv: La.V(vs, Ma.Pc(), pc), +run: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +f: U32, +d: U32, +rd: Pg.Sure(v, f, d), +pe: U32, +hp: S.Vars.has(xs, Ma.PE(), pe), +pd: S.Vars.has(xs, Ma.PD(), d), +wo: Bs.Worded(pc, v, xs),
  a: Hp.Ex(U32, k => Hp.Ex(U32, p => Hp.Ex(U32, n => Gc.And(Gc.And({Me.Read(v, 3, pc) == Some{k} : Mu()}, {Me.Read(v, 3, U32.add(pc, 3)) == Some{p} : Mu()}), Gc.And(Ai.Takes(v, k, p, n), Gc.And(Gc.Le(Nat.add(Ai.Many(k), U32.to_nat(Ai.First(k))), U32.to_nat(n)), Gc.Le(U32.to_nat(n), top)))))))) -> Bs.Given(top, v, f, pe, 1):
  match wo a:
    case Tuple{+k2, Tuple{+p2, +w}} Tuple{+k, Tuple{+p, Tuple{+n, Tuple{Tuple{+r1, +r2}, Tuple{+tk, Tuple{+x, +y}}}}}}:
      given.in(top, pc, v, vs, xs, full, hv, run, hc, f, d, rd, pe, hp, pd, k, p, n, k2, p2, r1, r2, tk, x, y, w)

# LEMMA. d: the machine where the turn starts
def given(+top: Nat, d: S.Cpu, +v: Mm.Buffers, +vs: Vs(), +xs: Vs(), +full: La.Fits(vs), +l: Pt.Long(xs), +hv: S.Vars.cpu(vs, d), +run: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +rd: Pg.Sure(v, T.D(xs, Ma.XL()), T.D(xs, Ma.PD())), a: Ai.Aims(top, d, v)) -> Bs.Given(top, v, T.D(xs, Ma.XL()), T.D(xs, Ma.PE()), 1):
  match d hv:
    case S.Cpu{+pc, _, _, _, _} Tuple{+h, _}:
      given.of(top, pc, v, vs, xs, full, h, run, hc, T.D(xs, Ma.XL()), T.D(xs, Ma.PD()), rd, T.D(xs, Ma.PE()), T.held(xs, Ma.PE(), T.room(xs, l), {==}), T.held(xs, Ma.PD(), T.room(xs, l), {==}), Bs.worded(pc, v, vs, xs, v, full, h, run), a)

# The frame of the new call
# -------------------------

def Framed(+top: Nat, +a: U32) -> Data:
  Hp.Ex(Bool, bank => {a == Gr.U(Fr.Fp(1n, top, bank)) : U32})

# what the start of a call says of the machine: its frame, and the place of its function
def Started(+n: Lr.Nums, +top: Nat, +e: Ss.Call, +fp: U32, +pc: U32) -> Data:
  Gc.And(Framed(top, fp), Hp.Ex(U32, at => Gc.And(Lr.Place.at(n, Ss.Call.fn(e), at), {pc == U32.inc(at) : U32})))

# The place of the value
# ----------------------

def Room(+two: Nat, +alt: U32, +e: U32) -> Data:
  Hp.Ex(Nat, i => Gc.And({Te.Spot(alt, e) == Gr.U(i) : U32}, Gc.And(Gc.Le(64n, i), Gc.Le(2n+i, Sl.Slice.links(two)))))

def room.of(+two: Nat, +top: Nat, +bank: Bool, +v: Mm.Buffers, +f: U32, +a: U32, +b: U32, +e: {two == Nat.double(top) : Nat}, +ea: {a == Gr.U(Fr.Fp(1n, top, bank)) : U32}, g: Bs.Given(top, v, f, b, 1)) -> Room(two, a, b):
  match g:
    case Tuple{+n, Tuple{_, Tuple{+l1, +l2}}}:
      +fn = Fr.Fp(1n, top, bank)
      +w = {Bs.frame(two, top, bank, e) : Gc.And(Gc.Le(64n, fn), Gc.Le(Nat.add(top, fn), Li2.Halves(two)))}
      +i = Nat.double(Nat.add(fn, U32.to_nat(b)))
      (i, (K.some.inj(U32, Te.Spot(a, b), Gr.U(i), Bs.spot(fn, a, b, ea)), (Bs.low(fn, U32.to_nat(b), K.p2.fst(Gc.Le(64n, fn), Gc.Le(Nat.add(top, fn), Li2.Halves(two)), w)),
        Bs.links(two, Nat.add(2n, i), Bs.over(1n, U32.to_nat(b), U32.to_nat(n), top, fn, Li2.Halves(two), l1, l2, K.p2.snd(Gc.Le(64n, fn), Gc.Le(Nat.add(top, fn), Li2.Halves(two)), w))))))

# LEMMA
def room(+two: Nat, +top: Nat, +v: Mm.Buffers, +f: U32, +a: U32, +b: U32, +e: {two == Nat.double(top) : Nat}, fr: Framed(top, a), +g: Bs.Given(top, v, f, b, 1)) -> Room(two, a, b):
  (+bank, +ea) = fr
  room.of(two, top, bank, v, f, a, b, e, ea, g)

def slot.in(+two: Nat, +v: Mm.Buffers, +a: U32, +i: Nat, +s: So.Sized(two, v), +sm: Sw.Small(two), +e: {a == Gr.U(i) : U32}, +h: Gc.Le(2n+i, Sl.Slice.links(two))) -> Gc.And(W.In(v, 0, a), W.In(v, 0, U32.add(a, 1))):
  +l2 = {K.le.trans(2n+i, Sl.Slice.links(two), Ko.Size(two), h, K.le.right(128n, Sl.Slice.links(two))) : Gc.Le(2n+i, Ko.Size(two))}
  +l1 = {K.le.trans(1n+i, 2n+i, Ko.Size(two), K.le.succ(i, i, K.le.refl(i)), l2) : Gc.Le(1n+i, Ko.Size(two))}
  %Equal.sym(U32, a, Gr.U(i), e) : Gc.And(W.In(v, 0, _), W.In(v, 0, U32.add(_, 1)))
  (So.in.at(two, v, i, s, l1), (%Equal.sym(U32, U32.add(Gr.U(i), Gr.U(1n)), Gr.U(Nat.add(i, 1n)), Ep.link(i, 1n)) : W.In(v, 0, _);
    So.in.at(two, v, Nat.add(i, 1n), s, (%Equal.sym(Nat, Nat.add(i, 1n), 1n+i, K.add.comm(i, 1n)) : Gc.Le(1n+_, Ko.Size(two)); l2))))

# LEMMA
def slot(+two: Nat, +v: Mm.Buffers, +a: U32, +b: U32, +s: So.Sized(two, v), +sm: Sw.Small(two), h: Room(two, a, b)) -> Pt.Slot(v, two, a, b):
  match h:
    case Tuple{+i, Tuple{+e, Tuple{+lo, +hi}}}:
      ((i, (e, (lo, hi))), (K.p2.fst({Nm.fits(Nu.n32(), Sl.Slice.size(two)) == True{} : Bool}, {Nm.fits(Nu.n30(), Sl.Slice.size(two)) == True{} : Bool}, sm), slot.in(two, v, Te.Spot(a, b), i, s, sm, e, hi)))

# the function is the same in a memory with the same program
def given.to(+top: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +f: U32, +b: U32, +y: U32, +e: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(w, 3) : Maybe<&2, Mm.Buffer>}, h: Bs.Given(top, v, f, b, y)) -> Bs.Given(top, w, f, b, y):
  match h:
    case Tuple{+n, Tuple{+r, +l}}:
      (n, ((%e : {W.Read.at(_, f) == Some{n} : Mu()}; r), l))

def after.of(+two: Nat, +top: Nat, +bank: Bool, +xs: Vs(), +ws: Vs(), +b: Mm.Buffers, +e: {two == Nat.double(top) : Nat}, +sm: Sw.Small(two), +ea: {T.D(xs, Ma.Alt()) == Gr.U(Fr.Fp(1n, top, bank)) : U32}, +r: Le.Room(ws), +hk: S.Vars.has(ws, G.KF(), Cp.XL(xs)), +g: Bs.Given(top, b, Cp.XL(xs), T.D(xs, Ma.PE()), 1)) -> Lc.Slot(two, Me.St{Cn.Ps(xs, ws), b}):
  Bs.slot(two, top, bank, Me.St{Cn.Ps(xs, ws), b}, T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()), 1, Cp.XL(xs), e, sm, ea, Le.knows(Cp.Gs(xs), ws, Ma.To(), T.D(xs, Ma.Alt()), r, {==}, {==}), Le.knows(Cp.Gs(xs), ws, Ma.Fp(), T.D(xs, Ma.Alt()), r, {==}, {==}), Le.knows(Cp.Gs(xs), ws, Ma.PD(), T.D(xs, Ma.PE()), r, {==}, {==}), Le.knows(Cp.Gs(xs), ws, Ma.Many.var(), 1, r, {==}, {==}),
    Le.knows(Cp.Gs(xs), ws, G.KF(), Cp.XL(xs), r, {==}, hk), Inl{{==}}, g)

# LEMMA. b: the memory of a pass, with the program of the lane
def after(+two: Nat, +top: Nat, +xs: Vs(), +ws: Vs(), +b: Mm.Buffers, +e: {two == Nat.double(top) : Nat}, +sm: Sw.Small(two), fr: Framed(top, T.D(xs, Ma.Alt())), +r: Le.Room(ws), +hk: S.Vars.has(ws, G.KF(), Cp.XL(xs)), +g: Bs.Given(top, b, Cp.XL(xs), T.D(xs, Ma.PE()), 1)) -> Lc.Slot(two, Me.St{Cn.Ps(xs, ws), b}):
  (+bank, +ea) = fr
  after.of(two, top, bank, xs, ws, b, e, sm, ea, r, hk, g)
