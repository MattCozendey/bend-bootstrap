# A first lane that stops the others runs the program
# ==================================================
#
# LEMMA none: a first lane that stops the others works for no offer. With an offer the program is parked (./lanes_inside_parked.bend), and the lane stops nothing while the variable Aside has the place where.

import Base
import ./lanes_still_off.bend as Sof
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/dry.bend as Dr
import ../../Machine/proofs/banks.bend as Bk
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_now.bend as N
import ./lanes_main.bend as Lms
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_end_facts.bend as Ef
import ./lanes_end_there.bend as Et
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd
import ./lanes_place_lane.bend as Pla
import ./lanes_steps.bend as T
import ./lanes_bridge.bend as Br
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_save_sees.bend as Sv
import ./lanes_shows_tail.bend as Ta
import ./lanes_shows_late.bend as La
import ./lanes_saves_on.bend as So
import ../../Machine/proofs/writes.bend as W
import ./lanes_end_from.bend as Fm
import ./lanes_end_law.bend as El
import ./lanes_inside_parked.bend as Pk
import ./lanes_halts_same.bend as Sa
import ./lanes_halts_arm.bend as Ar
import ./lanes_halts_facts.bend as Fa
import ./lanes_end_rests.bend as Er
import ../../../../Compiler/Flow/impl.bend as Fl
import ./lanes_next_call.bend as Nc

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

def Ts() -> Data:
  List<&2, S.Task>

def read.back(+b: U32, +i: U32, +x: Mu(), +bs: Bs(), +cs: Bs(), +e: {Mm.Buffers.at(cs, b) == Mm.Buffers.at(bs, b) : Maybe<&2, Mm.Buffer>}, h: {Me.Read(cs, b, i) == x : Mu()}) -> {Me.Read(bs, b, i) == x : Mu()}:
  El.read.back(b, i, x, bs, cs, e, h)

# the number of the group, at the operation
def two.at(d: M.Disp, +two: Nat, +w: Nat, +n: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +xs: Vs(), +us: Bs(), +rq: {L.Does(Lc.Quiet.code(), n, Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, +rs: {L.Does(L.Save.code(), n, Me.St{ws, cs}) == Some{Me.St{xs, us}} : Ms()}, +ft: M.Fits(d, two, w, us)) -> {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}:
  read.back(3, 4, Some{Gr.U(two)}, bs, cs, Dr.dry(Lc.Quiet.code(), 3, {==})(n)(vs)(bs)(ws)(cs)(rq), read.back(3, 4, Some{Gr.U(two)}, cs, us, Dr.dry(L.Save.code(), 3, {==})(n)(ws)(cs)(xs)(us)(rs), El.two.read(d, two, w, us, ft)))

def other(+r: U32, +vs: Vs(), +hr: {U32.is_lt(r, 2) == True{} : Bool}, h: Ef.Has(vs, G.Bank(), N.Other(r))) -> Ef.Has(vs, G.Bank(), Me.Bit(Bool.not(U32.is_eq(r, 1)))):
  %Bk.other(U32.is_eq(r, 1)) : Ef.Has(vs, G.Bank(), _)
  %Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, Br.bit.of(r, hr)) : Ef.Has(vs, G.Bank(), U32.xor(_, 1))
  h

# LEMMA. the variable Aside is the link park
def park(+d: M.Disp, +two: Nat, +r: U32, +w: Nat, +vs: Vs(), +bs: Bs(), +h3: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}, +lg: Et.Longs(two, bs), +rm: Le.Room(vs), +hr: {U32.is_lt(r, 2) == True{} : Bool},
  h: Gc.And({Me.Code.run(L.Fixed.code(), Gr.U(0n), 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Ms()}, Gc.And(Fm.Stays(L.Words.code(0n), Gr.U(0n), vs, bs), Gc.And(Ef.Has(vs, G.Bank(), N.Other(r)), Gc.And(Ef.Has(vs, G.Vars(), Gr.U(w)), {List.length(&2, U32, vs) == List.length(&2, U32, M.Vars(d)) : Nat}))))) -> Fm.Aside(two, vs, bs):
  (+fx, (+wo, (+hb, (+hw, _)))) = h
  +q = Bool.not(U32.is_eq(r, 1))
  K.p2.snd(Er.Mode(two, vs, bs), Fm.Aside(two, vs, bs), Fm.two.words(two, q, w, vs, bs, rm, lg, Fm.fix.of(0n, two, q, w, vs, other(r, vs, hr, hb), hw, Ef.four(0n, two, vs, bs, rm, {==}, h3, fx)), wo))

def ne.zero(+a: U32, +x: U32, +e: {U32.is_eq(a, 0) == True{} : Bool}, +i: {a == x : U32}, +n: {U32.is_eq(x, 0) == False{} : Bool}) -> Empty:
  K.ff(Empty, (%n : {_ == True{} : Bool}; %i : {U32.is_eq(_, 0) == True{} : Bool}; e))

def value(+vs: Vs(), +i: U32, +a: U32, +h: Ef.Has(vs, i, a)) -> {T.D(vs, i) == a : U32}:
  %Equal.sym(Mu(), Me.At(U32, vs, i, 0), Some{a}, h) : {Maybe.default(&2, U32, _, 0) == a : U32}
  {==}

# the link park behind the save is the one behind the operation
def not.parked(+two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +bw: Bs(), +ws: Vs(), +p: La.Two, +g: Ta.Gave, +t: U32, +i: Nat, +sm: Sw.Small(two), +pa: Sa.Passed(two, v, bs, bw, ws, p, g, t, i), +lg: Tl.Long(Me.St{vs, bs}), +due: {L.Is(G.Due(), Gr.U(0n), Me.St{vs, bs}) == True{} : Bool}, a: Fm.Aside(two, vs, bs), f: Pk.Found(two, bw)) -> Empty:
  match a f:
    case Tuple{+x, Tuple{+hv, +hl}} Tuple{+y, Tuple{+ly, +ny}}:
      +e1 = {Fa.read.same(S.Link(bw, two, G.At.park()), x, y, Equal.trans(Mu(), S.Link(bw, two, G.At.park()), S.Link(bs, two, G.At.park()), Some{x}, Equal.sym(Mu(), S.Link(bs, two, G.At.park()), S.Link(bw, two, G.At.park()), Sa.link.eq(two, v, bs, bw, ws, p, g, t, i, 119n, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), pa)), hl), Pla.root(two, bw, y, sm, ly)) : {x == y : U32}}
      ne.zero(T.D(vs, G.Aside()), y, Ar.aside(Gr.U(0n), Me.St{vs, bs}, lg, due), Equal.trans(U32, T.D(vs, G.Aside()), x, y, value(vs, G.Aside(), x, hv), e1), ny)

# an offer on the first lane parks the program
def found(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +bw: Bs(), +y: S.Own, +c: Ss.Call, +es: List<&2, S.Entry>, +xs: Ts(), +ys: Ts(), +wh: Lms.Whole(bw, 1), +et: {N.All.tasks(a) == Pk.At(xs, Some{y}, c, es, ys) : Ts()}, h: Lc.On.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 0n, w0, a, bw, cs)) -> Pk.Found(N.Prog.two(g), bw):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{Tuple{Tuple{_, Tuple{+re, _}}, Tuple{_, oc}}, Tuple{+tn, _}}, _}, _}}}}}:
      Pk.others(a, xs, y, c, es, ys, et, i, g, q, s, r, e, wd, cs, bw, wh, re, Pk.once(a, oc), tn)

# LEMMA. a first lane that starts on a call has not done its turn
def turns(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +i: Maybe<&2, N.Far>, +cs: S.Cells, +bw: Bs(), +a: S.All, +said: List<&2, Nat>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +sm: Sw.Small(N.Prog.two(g)), sa: Lc.Start.now(g, e, said, cs, bw, 0n, own, c, es), h: Lc.Off.with(i, N.Turn{g, q, s, r, e, wd}, 0n, w0, a, bw, cs)) -> Empty:
  match sa h:
    case Tuple{_, Tuple{+v, Tuple{+vo, Tuple{+ek, _}}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+ep, _}, _}}}}}}}:
      Sof.none(N.Prog.two(g), e, bw, v, sm, ep, vo, ek)

# LEMMA. no: the program is not parked
def none(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +bw: Bs(), own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +xs: Ts(), +ys: Ts(), +wh: Lms.Whole(bw, 1), et: {N.All.tasks(a) == Pk.At(xs, own, c, es, ys) : Ts()}, h: Lc.On.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 0n, w0, a, bw, cs), no: Pk.Found(N.Prog.two(g), bw) -> Empty) -> {own == None{} : Maybe<&2, S.Own>}:
  match own et:
    case None{} _:
      {==}
    case Some{+y} +et:
      Empty.absurd({Some{y} == None{} : Maybe<&2, S.Own>}, no(found(i, g, q, s, r, e, wd, w0, a, cs, bw, y, c, es, xs, ys, wh, et, h)))
