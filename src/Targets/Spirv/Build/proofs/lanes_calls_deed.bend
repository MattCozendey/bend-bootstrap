# What a sure jump of the kind calls says of the turn
# ====================================================
#
# When the jump goes on with a frame, it is the return (goto_one) to a frame that the lane does not watch, and the lane is not in the frame of its last entry. This is ./lanes_value_deed.bend for the kind calls of ./lanes_kind_calls.bend,
# with Firm of ./lanes_behind_firm.bend for the frame. FACT call.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../shared/word.bend as Wo
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/names.bend as Nm
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/slice.bend as Sc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_firm.bend as Fm
import ./lanes_firm_facts.bend as Ff
import ./lanes_jumps.bend as J
import ./lanes_kind_calls.bend as Kc
import ./lanes_kinds.bend as Kd
import ./lanes_lane.bend as L
import ./lanes_now.bend as Nw
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd

def D(+x: Me.St, +i: U32) -> U32:
  Tl.D(x, i)

# THE FACTS. bs: the buffers after the mark; w: the frame that the lane watches
def Facts(+bs: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +w: U32) -> Data:
  Gc.And({J.Jump.is_frame(yh) == True{} : Bool}, Gc.And({U32.is_eq(yl, w) == False{} : Bool}, Gc.And({Me.Read(bs, 1, U32.shrn(yl, 2n)) == Some{xl} : Maybe<&2, U32>}, Gc.And({U32.is_eq(xh, 1920) == False{} : Bool}, {U32.is_eq(yl, G.Bottom.bytes()) == False{} : Bool}))))

def facts(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +w: U32, +lg: Tl.Long(Me.St{vs, bs}), v: Vd.Vals(vs, xl, xh, yl, yh, w), no: {Kd.Collected(n, Me.St{vs, bs}) == False{} : Bool}, la: {Kd.Last(n, Me.St{vs, bs}) == False{} : Bool}, fr: {L.Is(G.IsFrame(G.V(G.KH())), n, Me.St{vs, bs}) == True{} : Bool},
  re: {Kd.Return(n, Me.St{vs, bs}) == True{} : Bool}, wa: {Kd.Watched(n, Me.St{vs, bs}) == False{} : Bool}) -> Facts(bs, xl, xh, yl, yh, w):
  match v:
    case Tuple{+hc, Tuple{+hx, Tuple{+hh, Tuple{+hl, Tuple{+hk, +hw}}}}}:
      +st = {Me.St{vs, bs} : Me.St}
      +g = {G.Op.is(Ma.Op.goto_one{}) : Sh.Exp}
      +rx = {Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()) : Sh.Exp}
      +rd = {Vd.reads(vs, bs, n, yl, xl, lg, hl, hx, K.p2.snd({L.Is(g, n, st) == True{} : Bool}, {L.Is(rx, n, st) == True{} : Bool}, Vd.both(L.Is(g, n, st), L.Is(rx, n, st), re))) : {Me.Read(bs, 1, U32.shrn(yl, 2n)) == Some{xl} : Maybe<&2, U32>}}
      (Vd.same(L.Is(G.IsFrame(G.V(G.KH())), n, st), J.Jump.is_frame(yh), True{}, Vd.bit(G.IsFrame(G.V(G.KH())), n, st, J.Jump.is_frame(yh), lg, Vd.frame(n, vs, bs, yh, hk)), fr),
        (Vd.same(Kd.Watched(n, st), U32.is_eq(yl, w), False{}, Vd.bit(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), n, st, U32.is_eq(yl, w), lg, Vd.eq.vars(G.KL(), G.Watch(), n, vs, bs, yl, w, hl, hw)), wa),
          (rd, (Vd.same(Kd.Collected(n, st), U32.is_eq(xh, 1920), False{}, Vd.bit(Ma.And(g, Ma.Eq(Ma.XH(), G.K(1920))), n, st, U32.is_eq(xh, 1920), lg, Vd.with.goto(Ma.XHi(), 1920, n, vs, bs, xh, hc, hh)), no),
            Vd.bottom(U32.is_eq(yl, G.Bottom.bytes()), n, vs, bs, xl, yl, lg, hc, hx, hl, {==}, rd, la)))))

# From the kind of the turn
# -------------------------

def To() -> Ma.Op:
  Ma.Op.goto_one{}

# the answers that lead to a value for a frame that is not watched, at the lane k with the keys
def Leads(+n: U32, +k: Me.St) -> Data:
  Gc.And({Kd.Collected(n, k) == False{} : Bool}, Gc.And({Kd.Last(n, k) == False{} : Bool}, Gc.And({L.Is(G.IsFrame(G.V(G.KH())), n, k) == True{} : Bool}, Kc.Passes(n, k))))

def Of(+x: Me.St, +y: Me.St) -> Data:
  Facts(C.St.bs(y), D(x, Ma.XL()), D(x, Ma.XHi()), D(x, Ma.YL()), D(x, Ma.YHi()), D(x, G.Watch()))

def goto.of(+n: U32, +k: Me.St, re: {Kd.Return(n, k) == True{} : Bool}) -> {L.Is(G.Op.is(Ma.Op.goto_one{}), n, k) == True{} : Bool}:
  +a = L.Is(G.Op.is(Ma.Op.goto_one{}), n, k)
  +b = L.Is(Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), n, k)
  K.p2.fst({a == True{} : Bool}, {b == True{} : Bool}, Vd.both(a, b, re))

def of.at(+n: U32, y: Me.St, +l: Tl.Long(y), +c: {D(y, Ma.Code()) == J.Goto() : U32}, +h: Leads(n, Me.St{Vd.Keyed(C.St.vs(y), D(y, Ma.XL()), D(y, Ma.YL()), D(y, Ma.YHi())), C.St.bs(y)})) -> Of(y, y):
  match y l c h:
    case Me.St{+vs, +bs} +l0 +c0 Tuple{a, Tuple{b, Tuple{f, Tuple{re, Tuple{_, wa}}}}}:
      +y0 = {Me.St{vs, bs} : Me.St}
      +r = {T.room(vs, l0) : Le.Room(vs)}
      +ks = {Vd.Keyed(vs, D(y0, Ma.XL()), D(y0, Ma.YL()), D(y0, Ma.YHi())) : List<&2, U32>}
      facts(n, ks, bs, D(y0, Ma.XL()), D(y0, Ma.XHi()), D(y0, Ma.YL()), D(y0, Ma.YHi()), D(y0, G.Watch()), Vd.long(vs, bs, D(y0, Ma.XL()), D(y0, Ma.YL()), D(y0, Ma.YHi()), l0),
        Vd.vals(vs, D(y0, Ma.XL()), D(y0, Ma.XHi()), D(y0, Ma.YL()), D(y0, Ma.YHi()), D(y0, G.Watch()), r, (%c0 : S.Vars.has(vs, Ma.Code(), _); Tl.has(y0, Ma.Code(), l0, {==})), Tl.has(y0, Ma.XL(), l0, {==}), Tl.has(y0, Ma.XHi(), l0, {==}), Tl.has(y0, G.Watch(), l0, {==})), a, b, f, re, wa)

def back.of(+n: U32, +k: Me.St, h: Leads(n, k)) -> {Kd.Return(n, k) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{re, _}}}}:
      re

# x: after the head, y: after the mark
def of(+n: U32, +x: Me.St, +l: Tl.Long(x), +h: Leads(n, Kd.Keys(n, Kd.Op(To(), n, x)))) -> Gc.And({D(x, Ma.Code()) == J.Goto() : U32}, Of(x, Kd.Op(To(), n, x))):
  +y = Kd.Op(To(), n, x)
  +ly = {Vd.len.op(To(), n, x, l) : Tl.Long(y)}
  +c = {Vd.code(To(), n, x, l, {==}, goto.of(n, Kd.Keys(n, y), back.of(n, Kd.Keys(n, y), h))) : {D(x, Ma.Code()) == J.Goto() : U32}}
  +cy = {Equal.trans(U32, D(y, Ma.Code()), D(x, Ma.Code()), J.Goto(), Vd.stay(G.Group.op(To()), n, x, Ma.Code(), {==}), c) : {D(y, Ma.Code()) == J.Goto() : U32}}
  +bs = C.St.bs(y)
  (c, (%Vd.stay(G.Group.op(To()), n, x, Ma.XL(), {==}) : Facts(bs, _, D(x, Ma.XHi()), D(x, Ma.YL()), D(x, Ma.YHi()), D(x, G.Watch()));
    %Vd.stay(G.Group.op(To()), n, x, Ma.XHi(), {==}) : Facts(bs, D(y, Ma.XL()), _, D(x, Ma.YL()), D(x, Ma.YHi()), D(x, G.Watch()));
    %Vd.stay(G.Group.op(To()), n, x, Ma.YL(), {==}) : Facts(bs, D(y, Ma.XL()), D(y, Ma.XHi()), _, D(x, Ma.YHi()), D(x, G.Watch()));
    %Vd.stay(G.Group.op(To()), n, x, Ma.YHi(), {==}) : Facts(bs, D(y, Ma.XL()), D(y, Ma.XHi()), D(y, Ma.YL()), _, D(x, G.Watch()));
    %Vd.stay(G.Group.op(To()), n, x, G.Watch(), {==}) : Facts(bs, D(y, Ma.XL()), D(y, Ma.XHi()), D(y, Ma.YL()), D(y, Ma.YHi()), _);
    of.at(n, y, ly, cy, (%Vd.keys(n, y, ly, cy) : Leads(n, _); h))))

# a variable whose question is no is 0
def zero.if(b: Bool, +i: U32, +x: Me.St, +e: {U32.is_eq(D(x, i), 0) == b : Bool}, h: {Bool.not(b) == False{} : Bool}) -> {D(x, i) == 0 : U32}:
  match b:
    case True{}:
      Q.eq.of(D(x, i), 0, e)
    case False{}:
      K.ft({D(x, i) == 0 : U32}, h)

# x: after the head
def Call(+n: U32, +x: Me.St) -> Data:
  +y = Kd.Op(To(), n, x)
  Gc.And(Gc.And({D(x, Ma.Code()) == J.Goto() : U32}, Of(x, y)), Gc.And({L.Is(G.V(G.Join()), n, Kd.Keys(n, y)) == False{} : Bool}, Gc.And({L.Is(G.V(G.Goes()), n, y) == True{} : Bool}, Gc.And({L.Is(G.Safe(), n, y) == True{} : Bool}, Kd.Quiet(n, Kd.Keys(n, y), Kd.Before(n, y), Kd.Done(n, y))))))

# with a frame the jump passes a value to it
def passes(+n: U32, +k: Me.St, +f: {Kc.Framed(n, k) == True{} : Bool}, h: Kc.Jump(n, k)) -> Leads(n, k):
  match h:
    case Tuple{a, Tuple{b, Inl{no}}}:
      K.ft(Leads(n, k), Equal.trans(Bool, True{}, Kc.Framed(n, k), False{}, Equal.sym(Bool, Kc.Framed(n, k), True{}, f), no))
    case Tuple{a, Tuple{b, Inr{Tuple{_, p}}}}:
      (a, (b, (f, p)))

def joins.of(+n: U32, +k: Me.St, h: Leads(n, k)) -> {L.Is(G.V(G.Join()), n, k) == False{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{jn, _}}}}}:
      jn

def to.with(+n: U32, +x: Me.St, +l: Tl.Long(x), +g: {L.Is(G.V(G.Goes()), n, Kd.Op(To(), n, x)) == True{} : Bool}, +s: {L.Is(G.Safe(), n, Kd.Op(To(), n, x)) == True{} : Bool}, +q: Kd.Quiet(n, Kd.Keys(n, Kd.Op(To(), n, x)), Kd.Before(n, Kd.Op(To(), n, x)), Kd.Done(n, Kd.Op(To(), n, x))), +h: Leads(n, Kd.Keys(n, Kd.Op(To(), n, x)))) -> Call(n, x):
  (of(n, x, l, h), (joins.of(n, Kd.Keys(n, Kd.Op(To(), n, x)), h), (g, (s, q))))

def to.of(+n: U32, +x: Me.St, +l: Tl.Long(x), +f: {Kc.Framed(n, Kd.Keys(n, Kd.Op(To(), n, x))) == True{} : Bool}, h: Kc.Marked(n, Kd.Op(To(), n, x))) -> Call(n, x):
  match h:
    case Tuple{g, Tuple{s, Tuple{q, j}}}:
      to.with(n, x, l, g, s, q, passes(n, Kd.Keys(n, Kd.Op(To(), n, x)), f, j))

# the other two jumps do not go back to a frame
def other(+o: Ma.Op, +n: U32, +x: Me.St, +l: Tl.Long(x), +w: {Nm.Never(G.Group.op(o), Ma.Code()) == True{} : Bool}, +far: {U32.is_eq(U32.and(J.Goto(), 127), Ma.Op.number(o)) == False{} : Bool}, +e: {Kd.Is.op(o, n, x) == True{} : Bool}, +f: {Kc.Framed(n, Kd.Keys(n, Kd.Op(o, n, x))) == True{} : Bool}, h: Kc.Marked(n, Kd.Op(o, n, x))) -> Call(n, x):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, j}}}:
      Vd.other(Call(n, x), o, n, x, l, w, far, e, back.of(n, Kd.Keys(n, Kd.Op(o, n, x)), passes(n, Kd.Keys(n, Kd.Op(o, n, x)), f, j)))

def framed(+o: Ma.Op, +n: U32, +x: Me.St, +l: Tl.Long(x), +f: {Kc.Framed(n, Kd.Keys(n, x)) == True{} : Bool}, +w1: {Nm.Never(G.Group.op(o), Ma.Code()) == True{} : Bool}, +w2: {Nm.Never(G.Group.op(o), Ma.XHi()) == True{} : Bool}, +w3: {Nm.Never(G.Group.op(o), Ma.YHi()) == True{} : Bool}) -> {Kc.Framed(n, Kd.Keys(n, Kd.Op(o, n, x))) == True{} : Bool}:
  Equal.trans(Bool, Kc.Framed(n, Kd.Keys(n, Kd.Op(o, n, x))), Kc.Framed(n, Kd.Keys(n, x)), True{}, Ff.framed(o, n, x, l, w1, w2, w3), f)

def jumps(+n: U32, +x: Me.St, +l: Tl.Long(x), +f: {Kc.Framed(n, Kd.Keys(n, x)) == True{} : Bool}, h: Kc.Jumps(n, x)) -> Call(n, x):
  match h:
    case Inl{Tuple{e, m}}:
      other(Ma.Op.jump_one{}, n, x, l, {==}, {==}, e, framed(Ma.Op.jump_one{}, n, x, l, f, {==}, {==}, {==}), m)
    case Inr{Inl{Tuple{e, m}}}:
      other(Ma.Op.jump_two{}, n, x, l, {==}, {==}, e, framed(Ma.Op.jump_two{}, n, x, l, f, {==}, {==}, {==}), m)
    case Inr{Inr{Tuple{_, m}}}:
      to.of(n, x, l, framed(To(), n, x, l, f, {==}, {==}, {==}), m)

def frames(+n: U32, +x: Me.St, h: {Fm.Firm(n, x) == True{} : Bool}) -> {Kc.Framed(n, Kd.Keys(n, Kd.Fetched(n, x))) == True{} : Bool}:
  +a = L.Is(Nw.Sure(), n, Kd.Fetched(n, x))
  +b = Kc.Framed(n, Kd.Keys(n, Kd.Fetched(n, x)))
  K.p2.snd({a == True{} : Bool}, {b == True{} : Bool}, Vd.both(a, b, Fm.framed(n, x, h)))

def turn(+n: U32, +x: Me.St, +l: Tl.Long(x), +f: {Fm.Firm(n, x) == True{} : Bool}, h: Kc.Is.calls(n, x)) -> Call(n, Kd.Fetched(n, x)):
  match h:
    case Tuple{_, j}:
      jumps(n, Kd.Fetched(n, x), Tl.len(L.Fetch.code(), n, x, l), frames(n, x, f), j)

# FACT. x: the lane before its turn
def call(+n: U32, +x: Me.St, +l: Tl.Long(x), h: Fm.Deeds(L.Deed.calls{}, n, x)) -> Call(n, Kd.Fetched(n, x)):
  match h:
    case Tuple{e, f}:
      turn(n, x, l, f, Kc.is.calls(n, x, e))
