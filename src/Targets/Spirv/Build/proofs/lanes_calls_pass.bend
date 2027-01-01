# The pass of a sure jump of calls
# ================================
#
# On what the lane sees of its slice, from Met of ./lanes_calls_turn.bend. Jumps knows the frame of the value and finds that the lane does not watch it, so it changes nothing else: LEMMA goes. Then comes the operation itself: LEMMA four gives what ./lanes_jump_steps.bend asks of a jump.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as Le
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_before.bend as Bf
import ./lanes_call_mark.bend as Cm
import ./lanes_calls_mark.bend as Mk
import ./lanes_calls_turn.bend as Ct
import ./lanes_goto.bend as Go
import ./lanes_joins.bend as Jo
import ./lanes_jump_op.bend as Jr
import ./lanes_jump_steps.bend as Js
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_last_jump.bend as Lj
import ./lanes_pass_behind.bend as Bh
import ./lanes_pops_turn.bend as Pt
import ./lanes_state.bend as S
import ./lanes_steps.bend as T

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Back() -> Bh.Jump:
  Bh.Jump.goto{}

# Before
# ------

# ys: with the mark; ws: where the operation begins
def Goes(+ys: Vs(), +v: Mm.Buffers, +ws: Vs(), +xl: U32, +yl: U32, +yh: U32) -> Data:
  Gc.And(J.Runs(G.Before(), Lj.Start(ys), v, ws, v), Gc.And(J.Sets(Lj.Start(ys), ws, Jo.Found()), Gc.And(Gc.And(S.Vars.has(ws, G.KL(), yl), S.Vars.has(ws, G.KH(), yh)), Gc.And(S.Vars.has(ws, G.KF(), xl), S.Vars.has(ws, G.Goes(), 1)))))

def Way(+ys: Vs(), +v: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32) -> Type:
  Sigma<Vs(), ws => J.Sets(Lj.Start(ys), ws, Jo.Found()) & S.Vars.has(ws, G.KL(), yl) & S.Vars.has(ws, G.KH(), yh) & S.Vars.has(ws, G.KF(), xl) & S.Vars.has(ws, G.Goes(), 1) &
    @+ds: Vs() -> @+u: Mm.Buffers -> J.Runs(J.Way.code(J.Jump.way(J.Goto(), xl, yh, xl)), ws, v, ds, u) -> @+p: U32 -> S.Vars.has(ds, G.Late.var(), p) -> {U32.and(p, 1) == 0 : U32} -> J.Runs(G.Before(), Lj.Start(ys), v, ds, u)>

def start.has(+ys: Vs(), +i: U32, +x: U32, +l: Pt.Long(ys), +f: {Bt.Numbers.has(Jo.Begun(), i) == False{} : Bool}, +h: S.Vars.has(ys, i, x)) -> S.Vars.has(Lj.Start(ys), i, x):
  T.sets.stay(ys, Lj.Start(ys), Jo.Begun(), i, x, T.room(ys, l), f, Jo.start(ys), h)

def long.start(+ys: Vs(), +l: Pt.Long(ys)) -> Pt.Long(Lj.Start(ys)):
  Jo.long.sets(ys, Lj.Start(ys), Jo.Begun(), l, Jo.start(ys))

def stays(+ys: Vs(), +ws: Vs(), +i: U32, +x: U32, +l: Pt.Long(ys), +j: J.Sets(Lj.Start(ys), ws, Jo.Found()), +f: {Bt.Numbers.has(Jo.Begun(), i) == False{} : Bool}, +g: {Bt.Numbers.has(Jo.Found(), i) == False{} : Bool}, +h: S.Vars.has(ys, i, x)) -> S.Vars.has(ws, i, x):
  T.sets.stay(Lj.Start(ys), ws, Jo.Found(), i, x, T.room(Lj.Start(ys), long.start(ys, l)), g, j, start.has(ys, i, x, l, f, h))

def way(+ys: Vs(), +v: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +q: U32, +k: U32, +l: Pt.Long(ys), h: Jo.Returns(ys, v, xl, xh, yl, yh, q, k)) -> Way(ys, v, xl, yl, yh):
  match h:
    case Tuple{Tuple{+c, Tuple{+x, Tuple{+x2, Tuple{+y, +y2}}}}, Tuple{Tuple{+lq, Tuple{+lk, _}}, Tuple{Tuple{+e1, Tuple{+e2, _}}, Tuple{+rd, Tuple{+nl, _}}}}}:
      +vs = {Lj.Start(ys) : Vs()}
      +l2 = {long.start(ys, l) : Pt.Long(vs)}
      Bf.before.law()(vs)(v)(J.Goto())(xl)(xh)(yl)(yh)(T.D(vs, Ma.PD()))(xl)(q)(k)(l2)(start.has(ys, Ma.Code(), J.Goto(), l, {==}, c))(start.has(ys, Ma.XL(), xl, l, {==}, x))(start.has(ys, Ma.XHi(), xh, l, {==}, x2))(start.has(ys, Ma.YL(), yl, l, {==}, y))(start.has(ys, Ma.YHi(), yh, l, {==}, y2))(T.held(vs, Ma.PD(), T.room(vs, l2), {==}))(start.has(ys, G.Late.var(), q, l, {==}, lq))(start.has(ys, Ma.Left(), k, l, {==}, lk))(e1)(e2)(Inr{(rd, nl)})

# w: the frame that the lane watches
def goes.of(+ys: Vs(), +v: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32, +q: U32, +w: U32, +l: Pt.Long(ys), +f: {J.Jump.is_frame(yh) == True{} : Bool}, +hq: S.Vars.has(ys, G.Late.var(), q), +eq: {U32.and(q, 1) == 0 : U32}, +hj: S.Vars.has(ys, G.Join(), 0), +hw: S.Vars.has(ys, G.Watch(), w), +nw: {U32.is_eq(yl, w) == False{} : Bool}, h: Way(ys, v, xl, yl, yh)) -> Hp.Ex(Vs(), ws => Goes(ys, v, ws, xl, yl, yh)):
  (+ws, h1) = h
  (+j, h2) = h1
  (+a, h3) = h2
  (+b, h4) = h3
  (+c, h5) = h4
  (+d, run) = h5
  +past = {Jp.past(ws, v, yl, w, stays(ys, ws, G.Join(), 0, l, j, {==}, {==}, hj), a, stays(ys, ws, G.Watch(), w, l, j, {==}, {==}, hw), nw) : J.Runs(G.Back(), ws, v, ws, v)}
  (ws, (run(ws)(v)((%Equal.sym(J.Way, J.Jump.way(J.Goto(), xl, yh, xl), J.Way.back{}, Jo.frame.way(J.Jump.is_frame(yh), xl, U32.is_eq(xl, xl), f, Q.eq.same(xl))) : J.Runs(J.Way.code(_), ws, v, ws, v); past))(q)(stays(ys, ws, G.Late.var(), q, l, j, {==}, {==}, hq))(eq), (j, ((a, b), (c, d)))))

def and.of(+ys: Vs(), +v: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +q: U32, +k: U32, h: Jo.Returns(ys, v, xl, xh, yl, yh, q, k)) -> Gc.And({J.Jump.is_frame(yh) == True{} : Bool}, Gc.And(S.Vars.has(ys, G.Late.var(), q), {U32.and(q, 1) == 0 : U32})):
  (_, ((hq, _), ((_, (_, f)), (_, (_, e))))) = h
  (f, (hq, e))

def goes.with(+ys: Vs(), +v: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32, +q: U32, +w: U32, +l: Pt.Long(ys), +hj: S.Vars.has(ys, G.Join(), 0), +hw: S.Vars.has(ys, G.Watch(), w), +nw: {U32.is_eq(yl, w) == False{} : Bool}, a: Gc.And({J.Jump.is_frame(yh) == True{} : Bool}, Gc.And(S.Vars.has(ys, G.Late.var(), q), {U32.and(q, 1) == 0 : U32})), h: Way(ys, v, xl, yl, yh)) -> Hp.Ex(Vs(), ws => Goes(ys, v, ws, xl, yl, yh)):
  (+f, (+hq, +e)) = a
  goes.of(ys, v, xl, yl, yh, q, w, l, f, hq, e, hj, hw, nw, h)

# LEMMA
def goes(+ys: Vs(), +v: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +q: U32, +k: U32, +w: U32, +l: Pt.Long(ys), +h: Jo.Returns(ys, v, xl, xh, yl, yh, q, k), +hj: S.Vars.has(ys, G.Join(), 0), +hw: S.Vars.has(ys, G.Watch(), w), +nw: {U32.is_eq(yl, w) == False{} : Bool}) -> Hp.Ex(Vs(), ws => Goes(ys, v, ws, xl, yl, yh)):
  goes.with(ys, v, xl, yl, yh, q, w, l, hj, hw, nw, and.of(ys, v, xl, xh, yl, yh, q, k, h), way(ys, v, xl, xh, yl, yh, q, k, l, h))

# The operation
# -------------

# the words of the return, in the variables xs after the head
def XL(+xs: Vs()) -> U32:
  T.D(xs, Ma.XL())

def Gs(+xs: Vs()) -> Le.Sets():
  Go.Gs(XL(xs), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PE()), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp()))

# g: the mark; ws: where the operation begins
def Four(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs()) -> Data:
  Gc.And(Js.Four(Back(), vs, v, xs, J.Goto(), g, 0, ws, v, Le.Puts(Gs(xs), ws)), Goes(Pt.On(xs, g), v, ws, XL(xs), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi())))

def Fours(+vs: Vs(), +v: Mm.Buffers, +xs: Vs()) -> Data:
  Hp.Ex(U32, g => Hp.Ex(Vs(), ws => Four(vs, v, xs, g, ws)))

def on.keeps(+xs: Vs(), +g: U32, +ws: Vs(), +i: U32, +l: Pt.Long(xs), +j: J.Sets(Lj.Start(Pt.On(xs, g)), ws, Jo.Found()), +ok: Le.Yes(Le.Ok(i)), +ne: {U32.is_eq(G.Goes(), i) == False{} : Bool}, +f: {Bt.Numbers.has(Jo.Begun(), i) == False{} : Bool}, +h: {Bt.Numbers.has(Jo.Found(), i) == False{} : Bool}) -> S.Vars.has(ws, i, T.D(xs, i)):
  stays(Pt.On(xs, g), ws, i, T.D(xs, i), Mk.long.on(xs, g, l), j, f, h, Ct.on.has(xs, g, l, i, ok, ne))

def op.of(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs(), +l: Pt.Long(vs), +jx: J.Sets(vs, xs, Pt.Head.vars()), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +st: S.Vars.has(vs, G.Stage(), 0), +ag: S.Vars.has(vs, G.Again(), 0), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +sp: S.Vars.has(xs, Ma.Sp(), 1), +hf: S.Vars.has(xs, G.Fail(), 0), +mk: J.Runs(Bh.Op(Back()), xs, v, Pt.On(xs, g), v), +gn: {U32.is_ne(g, 0) == True{} : Bool},
  +rd: {Me.Read(v, 3, XL(xs)) == Some{T.D(xs, Ma.PD())} : Mu()}, +h: Goes(Pt.On(xs, g), v, ws, XL(xs), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()))) -> Four(vs, v, xs, g, ws):
  match h:
    case Tuple{+bef, Tuple{+j, _}}:
      +ys = {Pt.On(xs, g) : Vs()}
      +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
      +ly = {Mk.long.on(xs, g, lx) : Pt.Long(ys)}
      +ls = {long.start(ys, ly) : Pt.Long(Lj.Start(ys))}
      +lw = {Jo.long.sets(Lj.Start(ys), ws, Jo.Found(), ls, j) : Pt.Long(ws)}
      +op = {Jr.run(Back(), ws, XL(xs), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), T.D(xs, Ma.PE()), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp()), v, lw, on.keeps(xs, g, ws, Ma.XL(), lx, j, {==}, {==}, {==}, {==}), on.keeps(xs, g, ws, Ma.YL(), lx, j, {==}, {==}, {==}, {==}), on.keeps(xs, g, ws, Ma.YHi(), lx, j, {==}, {==}, {==}, {==}),
        on.keeps(xs, g, ws, Ma.PD(), lx, j, {==}, {==}, {==}, {==}), on.keeps(xs, g, ws, Ma.PE(), lx, j, {==}, {==}, {==}, {==}), on.keeps(xs, g, ws, Ma.Alt(), lx, j, {==}, {==}, {==}, {==}), on.keeps(xs, g, ws, Ma.Fp(), lx, j, {==}, {==}, {==}, {==}), rd) : J.Runs(Ma.Op.code(Bh.Jump.op(Back())), ws, v, Le.Puts(Gs(xs), ws), v)}
      (((head, (mk, (bef, op))), ((st, (hc, {==})), ((gn, (Le.with.same(xs, G.Goes(), 0, g, Le.there(xs, G.Goes(), T.room(xs, lx), {==})), (Cm.put(xs, g, G.Again(), 0, {==}, T.sets.stay(vs, xs, Pt.Head.vars(), G.Again(), 0, T.room(vs, l), {==}, jx, ag)), start.has(ys, Ma.Sp(), 1, ly, {==}, Cm.put(xs, g, Ma.Sp(), 1, {==}, sp))))),
        (T.sets.stay(Lj.Start(ys), ws, Jo.Found(), G.Taken(), 0, T.room(Lj.Start(ys), ls), {==}, j, Jo.taken(ys, T.room(ys, ly))), (stays(ys, ws, G.Fail(), 0, ly, j, {==}, {==}, Cm.put(xs, g, G.Fail(), 0, {==}, hf)), stays(ys, ws, Ma.Code(), J.Goto(), ly, j, {==}, {==}, Cm.put(xs, g, Ma.Code(), J.Goto(), {==}, hc))))))), h)

def with.goes(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +g: U32, +l: Pt.Long(vs), +jx: J.Sets(vs, xs, Pt.Head.vars()), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +st: S.Vars.has(vs, G.Stage(), 0), +ag: S.Vars.has(vs, G.Again(), 0), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +sp: S.Vars.has(xs, Ma.Sp(), 1), +hf: S.Vars.has(xs, G.Fail(), 0), +mk: J.Runs(Bh.Op(Back()), xs, v, Pt.On(xs, g), v), +gn: {U32.is_ne(g, 0) == True{} : Bool},
  +rd: {Me.Read(v, 3, XL(xs)) == Some{T.D(xs, Ma.PD())} : Mu()}, h: Hp.Ex(Vs(), ws => Goes(Pt.On(xs, g), v, ws, XL(xs), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi())))) -> Fours(vs, v, xs):
  (+ws, +k) = h
  (g, (ws, op.of(vs, v, xs, g, ws, l, jx, head, st, ag, hc, sp, hf, mk, gn, rd, k)))

# LEMMA. rd: the function takes as many words as the return says
def four(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +q: U32, +l: Pt.Long(vs), +jx: J.Sets(vs, xs, Pt.Head.vars()), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +st: S.Vars.has(vs, G.Stage(), 0), +ag: S.Vars.has(vs, G.Again(), 0), +rd: {Me.Read(v, 3, XL(xs)) == Some{T.D(xs, Ma.PD())} : Mu()}, h: Ct.Met(xs, v, q)) -> Fours(vs, v, xs):
  match h:
    case Tuple{Tuple{Tuple{Tuple{+hc, _}, Tuple{Tuple{+hq, Tuple{+hk, Tuple{+sp, +hf}}}, +r3}}, +hj}, Tuple{+nw, Tuple{+g, Tuple{+mk, +gn}}}}:
      +ys = {Pt.On(xs, g) : Vs()}
      +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
      with.goes(vs, v, xs, g, l, jx, head, st, ag, hc, sp, hf, mk, gn, rd, goes(ys, v, XL(xs), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), q, T.D(xs, Ma.Left()), T.D(xs, G.Watch()), Mk.long.on(xs, g, lx),
        ((Cm.put(xs, g, Ma.Code(), J.Goto(), {==}, hc), (Ct.on.has(xs, g, lx, Ma.XL(), {==}, {==}), (Ct.on.has(xs, g, lx, Ma.XHi(), {==}, {==}), (Ct.on.has(xs, g, lx, Ma.YL(), {==}, {==}), Ct.on.has(xs, g, lx, Ma.YHi(), {==}, {==}))))),
          ((Cm.put(xs, g, G.Late.var(), q, {==}, hq), (Cm.put(xs, g, Ma.Left(), T.D(xs, Ma.Left()), {==}, hk), (Cm.put(xs, g, Ma.Sp(), 1, {==}, sp), Cm.put(xs, g, G.Fail(), 0, {==}, hf)))), r3)),
        Cm.put(xs, g, G.Join(), 0, {==}, hj), Ct.on.has(xs, g, lx, G.Watch(), {==}, {==}), nw))
