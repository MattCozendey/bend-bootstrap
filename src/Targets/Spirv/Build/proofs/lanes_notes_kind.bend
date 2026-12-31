# What the kind notes says of the turn
# ====================================
#
# From the answers of ./lanes_kinds.bend to what ./lanes_notes_jump.bend asks where Jumps begins (Nb.Says). LEMMA back: a return that finds its function in the frame is not of this kind. LEMMA met: so the instruction is jump_one or jump_two, the mark is there, its frame is a frame, and no call
# beside is to come.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../../shared/word.bend as Wo
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/names.bend as Nm
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/ks.bend as Ks
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_joins.bend as Jo
import ./lanes_lane.bend as L
import ./lanes_kinds.bend as Kd
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd
import ./lanes_value_met.bend as Vm
import ./lanes_asks_plain.bend as As
import ./lanes_on_view.bend as V
import ./lanes_pops_turn.bend as Pt
import ./lanes_pass_behind.bend as Bh
import ./lanes_jump_steps.bend as Js
import ./lanes_call_mark.bend as Cm
import ./lanes_notes_before.bend as Nb

def D(+x: Me.St, +i: U32) -> U32:
  Tl.D(x, i)

def Op(+o: Bh.Jump, +n: U32, +x: Me.St) -> Me.St:
  Kd.Op(Bh.Jump.op(o), n, x)

# The keys, for any instruction c
# -------------------------------

def pick.bit(b: Bool, +x: U32, +y: U32) -> {Some{Me.Pick(Me.Bit(b), x, y)} == Some{Bool.pick(U32, b, x, y)} : Maybe<&2, U32>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def is.one(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +c: U32, +hc: S.Vars.has(vs, Ma.Code(), c)) -> {Vd.On(L.Op.exp(Ma.Op.jump_one{}), n, Me.St{vs, bs}) == Some{Me.Bit(U32.is_eq(U32.and(c, 127), Ma.Op.number(Ma.Op.jump_one{})))} : Maybe<&2, U32>}:
  +k = Ma.Op.number(Ma.Op.jump_one{})
  Sc.eval.op(Sh.Bin.eq{}, Ma.And(G.V(Ma.Code()), G.K(127)), G.K(k), n, vs, bs, U32.and(c, 127), k, Me.Bit(U32.is_eq(U32.and(c, 127), k)), Sc.eval.op(Sh.Bin.and{}, G.V(Ma.Code()), G.K(127), n, vs, bs, c, 127, U32.and(c, 127), hc, {==}, {==}), {==}, {==})

def is.goto(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +c: U32, +hc: S.Vars.has(vs, Ma.Code(), c)) -> {Vd.On(G.Op.is(Ma.Op.goto_one{}), n, Me.St{vs, bs}) == Some{Me.Bit(J.Jump.is_goto(c))} : Maybe<&2, U32>}:
  Sc.eval.op(Sh.Bin.eq{}, G.V(Ma.Code()), G.K(J.Goto()), n, vs, bs, c, J.Goto(), Me.Bit(U32.is_eq(c, J.Goto())), hc, {==}, {==})

def pick.word(+i: U32, +j: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +c: U32, +a: U32, +b: U32, +hc: S.Vars.has(vs, Ma.Code(), c), +ha: S.Vars.has(vs, i, a), +hb: S.Vars.has(vs, j, b)) -> {Vd.On(G.Pick(L.Op.exp(Ma.Op.jump_one{}), Ma.V(i), Ma.V(j)), n, Me.St{vs, bs}) == Some{J.Jump.word(c, a, b)} : Maybe<&2, U32>}:
  +q = U32.is_eq(U32.and(c, 127), Ma.Op.number(Ma.Op.jump_one{}))
  Sc.eval.pick(L.Op.exp(Ma.Op.jump_one{}), Ma.V(i), Ma.V(j), n, vs, bs, Me.Bit(q), a, b, J.Jump.word(c, a, b), is.one(n, vs, bs, c, hc), ha, hb, pick.bit(q, a, b))

def Keyed(+vs: List<&2, U32>, +l: U32, +h: U32, +f: U32) -> List<&2, U32>:
  Me.With(U32, Me.With(U32, Me.With(U32, vs, G.KL(), 0, l), G.KH(), 0, h), G.KF(), 0, f)

def keyed(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +hc: S.Vars.has(vs, Ma.Code(), c), +h1: S.Vars.has(vs, Ma.XL(), xl), +h2: S.Vars.has(vs, Ma.XHi(), xh), +h3: S.Vars.has(vs, Ma.YL(), yl), +h4: S.Vars.has(vs, Ma.YHi(), yh), +h5: S.Vars.has(vs, Ma.PD(), d)) ->
  {L.Does(L.Keys.code(), n, Me.St{vs, bs}) == Some{Me.St{Keyed(vs, J.Jump.word(c, xl, yl), J.Jump.word(c, xh, yh), Bool.pick(U32, J.Jump.is_goto(c), xl, d)), bs}} : Maybe<&2, Me.St>}:
  +l = {J.Jump.word(c, xl, yl) : U32}
  +h = {J.Jump.word(c, xh, yh) : U32}
  +f = {Bool.pick(U32, J.Jump.is_goto(c), xl, d) : U32}
  +w1 = {Me.With(U32, vs, G.KL(), 0, l) : List<&2, U32>}
  +w2 = {Me.With(U32, w1, G.KH(), 0, h) : List<&2, U32>}
  +fin = {Some{Me.St{Keyed(vs, l, h, f), bs}} : Maybe<&2, Me.St>}
  +c3 = {Ma.Let(G.KF(), G.Pick(G.Op.is(Ma.Op.goto_one{}), Ma.X(), G.V(Ma.PD())), Ma.End()) : Sh.Code}
  +c2 = {Ma.Let(G.KH(), G.Pick(L.Op.exp(Ma.Op.jump_one{}), Ma.XH(), Ma.YH()), c3) : Sh.Code}
  +hc1 = {Vd.over(vs, G.KL(), l, Ma.Code(), c, {==}, hc) : S.Vars.has(w1, Ma.Code(), c)}
  +hc2 = {Vd.over(w1, G.KH(), h, Ma.Code(), c, {==}, hc1) : S.Vars.has(w2, Ma.Code(), c)}
  Equal.trans(Maybe<&2, Me.St>, L.Does(L.Keys.code(), n, Me.St{vs, bs}), L.Does(c2, n, Me.St{w1, bs}), fin, Vd.set(G.KL(), G.Pick(L.Op.exp(Ma.Op.jump_one{}), Ma.X(), Ma.Y()), c2, n, vs, bs, l, pick.word(Ma.XL(), Ma.YL(), n, vs, bs, c, xl, yl, hc, h1, h3)),
    Equal.trans(Maybe<&2, Me.St>, L.Does(c2, n, Me.St{w1, bs}), L.Does(c3, n, Me.St{w2, bs}), fin, Vd.set(G.KH(), G.Pick(L.Op.exp(Ma.Op.jump_one{}), Ma.XH(), Ma.YH()), c3, n, w1, bs, h, pick.word(Ma.XHi(), Ma.YHi(), n, w1, bs, c, xh, yh, hc1, Vd.over(vs, G.KL(), l, Ma.XHi(), xh, {==}, h2), Vd.over(vs, G.KL(), l, Ma.YHi(), yh, {==}, h4))),
      Vd.set(G.KF(), G.Pick(G.Op.is(Ma.Op.goto_one{}), Ma.X(), G.V(Ma.PD())), Ma.End(), n, w2, bs, f, Sc.eval.pick(G.Op.is(Ma.Op.goto_one{}), Ma.X(), G.V(Ma.PD()), n, w2, bs, Me.Bit(J.Jump.is_goto(c)), xl, d, f, is.goto(n, w2, bs, c, hc2),
        Vd.over(w1, G.KH(), h, Ma.XL(), xl, {==}, Vd.over(vs, G.KL(), l, Ma.XL(), xl, {==}, h1)), Vd.over(w1, G.KH(), h, Ma.PD(), d, {==}, Vd.over(vs, G.KL(), l, Ma.PD(), d, {==}, h5)), pick.bit(J.Jump.is_goto(c), xl, d)))))

def Low(+y: Me.St) -> U32:
  J.Jump.word(D(y, Ma.Code()), D(y, Ma.XL()), D(y, Ma.YL()))

def High(+y: Me.St) -> U32:
  J.Jump.word(D(y, Ma.Code()), D(y, Ma.XHi()), D(y, Ma.YHi()))

def At(+y: Me.St) -> U32:
  Bool.pick(U32, J.Jump.is_goto(D(y, Ma.Code())), D(y, Ma.XL()), D(y, Ma.PD()))

def keys(+n: U32, y: Me.St, +l: Tl.Long(y)) -> {Kd.Keys(n, y) == Me.St{Keyed(C.St.vs(y), Low(y), High(y), At(y)), C.St.bs(y)} : Me.St}:
  match y l:
    case Me.St{+vs, +bs} +l0:
      +y0 = {Me.St{vs, bs} : Me.St}
      Equal.cong(Maybe<&2, Me.St>, Me.St, m => L.From(m, y0), L.Does(L.Keys.code(), n, y0), Some{Me.St{Keyed(vs, Low(y0), High(y0), At(y0)), bs}},
        keyed(n, vs, bs, D(y0, Ma.Code()), D(y0, Ma.XL()), D(y0, Ma.XHi()), D(y0, Ma.YL()), D(y0, Ma.YHi()), D(y0, Ma.PD()), Tl.has(y0, Ma.Code(), l0, {==}), Tl.has(y0, Ma.XL(), l0, {==}), Tl.has(y0, Ma.XHi(), l0, {==}), Tl.has(y0, Ma.YL(), l0, {==}), Tl.has(y0, Ma.YHi(), l0, {==}), Tl.has(y0, Ma.PD(), l0, {==})))

def long(+vs: List<&2, U32>, +bs: Mm.Buffers, +l: U32, +h: U32, +f: U32, +g: Tl.Long(Me.St{vs, bs})) -> Tl.Long(Me.St{Keyed(vs, l, h, f), bs}):
  Equal.trans(Nat, List.length(&2, U32, Keyed(vs, l, h, f)), List.length(&2, U32, vs), Nat.add(U32.to_nat(G.Vars()), 2n), T.puts.len([Le.Known{G.KF(), f}, Le.Known{G.KH(), h}, Le.Known{G.KL(), l}], vs), g)

# the frame
def frame(+n: U32, y: Me.St, +l: Tl.Long(y), +h: {L.Is(G.IsFrame(G.V(G.KH())), n, Kd.Keys(n, y)) == True{} : Bool}) -> {J.Jump.is_frame(High(y)) == True{} : Bool}:
  match y l h:
    case Me.St{+vs, +bs} +l0 +h0:
      +y0 = {Me.St{vs, bs} : Me.St}
      +us = {[Le.Known{G.KF(), At(y0)}, Le.Known{G.KH(), High(y0)}, Le.Known{G.KL(), Low(y0)}] : Le.Sets()}
      +ks = {Keyed(vs, Low(y0), High(y0), At(y0)) : List<&2, U32>}
      +e = G.IsFrame(G.V(G.KH()))
      Vd.same(L.Is(e, n, Me.St{ks, bs}), J.Jump.is_frame(High(y0)), True{}, Vd.bit(e, n, Me.St{ks, bs}, J.Jump.is_frame(High(y0)), long(vs, bs, Low(y0), High(y0), At(y0), l0), Vd.frame(n, ks, bs, High(y0), Le.knows(us, vs, G.KH(), High(y0), T.room(vs, l0), {==}, {==}))), (%keys(n, y0, l0) : {L.Is(e, n, _) == True{} : Bool}; h0))

# a variable alone as a question
def not.not(b: Bool) -> {b == Bool.not(Bool.not(b)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def zero.of(+x: U32, h: {U32.is_ne(x, 0) == False{} : Bool}) -> {x == 0 : U32}:
  Q.eq.of(x, 0, Equal.trans(Bool, U32.is_eq(x, 0), Bool.not(Bool.not(U32.is_eq(x, 0))), True{}, not.not(U32.is_eq(x, 0)), Equal.cong(Bool, Bool, b => Bool.not(b), U32.is_ne(x, 0), False{}, h)))

def none(+i: U32, +n: U32, +x: Me.St, +l: Tl.Long(x), +ok: Le.Yes(Le.Ok(i)), +h: {L.Is(G.V(i), n, x) == False{} : Bool}) -> {D(x, i) == 0 : U32}:
  zero.of(D(x, i), (%Tl.ask.is(G.V(i), n, x, D(x, i), l, Tl.has(x, i, l, ok)) : {U32.is_ne(_, 0) == False{} : Bool}; h))

# The part of the kind, for one jump
# ----------------------------------

# x: after the head
def Part(+o: Bh.Jump, +n: U32, +x: Me.St) -> Data:
  Gc.And({Kd.Is.op(Bh.Jump.op(o), n, x) == True{} : Bool}, Gc.And({L.Is(G.V(G.Goes()), n, Op(o, n, x)) == True{} : Bool}, Gc.And({L.Is(G.Safe(), n, Op(o, n, x)) == True{} : Bool}, Kd.Jump(2n, n, Kd.Keys(n, Op(o, n, x))))))

def part(+o: Bh.Jump, +n: U32, +x: Me.St, +a: {Kd.Is.op(Bh.Jump.op(o), n, x) == True{} : Bool}, m: Kd.Marked(2n, n, Op(o, n, x))) -> Part(o, n, x):
  match m:
    case Tuple{g, Tuple{s, Tuple{_, j}}}:
      (a, (g, (s, j)))

def stay(o: Bh.Jump, +n: U32, +x: Me.St, +i: U32, +w1: {Nm.Never(Bh.Op(Bh.Jump.one{}), i) == True{} : Bool}, +w2: {Nm.Never(Bh.Op(Bh.Jump.two{}), i) == True{} : Bool}, +w3: {Nm.Never(Bh.Op(Bh.Jump.goto{}), i) == True{} : Bool}) -> {D(Op(o, n, x), i) == D(x, i) : U32}:
  match o:
    case Bh.Jump.one{}:
      Vd.stay(Bh.Op(Bh.Jump.one{}), n, x, i, w1)
    case Bh.Jump.two{}:
      Vd.stay(Bh.Op(Bh.Jump.two{}), n, x, i, w2)
    case Bh.Jump.goto{}:
      Vd.stay(Bh.Op(Bh.Jump.goto{}), n, x, i, w3)

def codes(o: Bh.Jump, +c: U32, ca: Cm.Calls(o), h: {U32.is_eq(U32.and(c, 127), Bh.Number(o)) == True{} : Bool}) -> Js.Codes(o, c):
  match o ca h:
    case Bh.Jump.one{} _ h0:
      Q.eq.of(U32.and(c, 127), Bh.Number(Bh.Jump.one{}), h0)
    case Bh.Jump.two{} _ h0:
      Q.eq.of(U32.and(c, 127), Bh.Number(Bh.Jump.two{}), h0)
    case Bh.Jump.goto{} no _:
      Empty.absurd(Js.Codes(Bh.Jump.goto{}, c), no)

def no.goto(o: Bh.Jump, +c: U32, ca: Cm.Calls(o), +h: {U32.is_eq(U32.and(c, 127), Bh.Number(o)) == True{} : Bool}) -> {J.Jump.is_goto(c) == False{} : Bool}:
  match o ca h:
    case Bh.Jump.one{} _ +h0:
      Js.far.if(U32.is_eq(c, J.Goto()), c, Bh.Number(Bh.Jump.one{}), {==}, {==}, h0)
    case Bh.Jump.two{} _ +h0:
      Js.far.if(U32.is_eq(c, J.Goto()), c, Bh.Number(Bh.Jump.two{}), {==}, {==}, h0)
    case Bh.Jump.goto{} no _:
      Empty.absurd({J.Jump.is_goto(c) == False{} : Bool}, no)

# the operand with the frame: X for jump_one, Y for jump_two
def Side(o: Bh.Jump, x: U32, y: U32) -> U32:
  match o:
    case Bh.Jump.one{}:
      x
    case _:
      y

def side(o: Bh.Jump, +c: U32, +x: U32, +y: U32, ca: Cm.Calls(o), h: Js.Codes(o, c)) -> {J.Jump.word(c, x, y) == Side(o, x, y) : U32}:
  match o ca h:
    case Bh.Jump.one{} _ h0:
      %Equal.sym(U32, U32.and(c, 127), Bh.Number(Bh.Jump.one{}), h0) : {Bool.pick(U32, U32.is_eq(_, Ma.Op.number(Ma.Op.jump_one{})), x, y) == x : U32}
      {==}
    case Bh.Jump.two{} _ h0:
      %Equal.sym(U32, U32.and(c, 127), Bh.Number(Bh.Jump.two{}), h0) : {Bool.pick(U32, U32.is_eq(_, Ma.Op.number(Ma.Op.jump_one{})), x, y) == y : U32}
      {==}
    case Bh.Jump.goto{} no _:
      Empty.absurd({J.Jump.word(c, x, y) == y : U32}, no)

def low.has(o: Bh.Jump, +xs: List<&2, U32>, +r: Le.Room(xs)) -> S.Vars.has(xs, Cm.Low(o), Side(o, T.D(xs, Ma.XL()), T.D(xs, Ma.YL()))):
  match o:
    case Bh.Jump.one{}:
      T.held(xs, Ma.XL(), r, {==})
    case Bh.Jump.two{}:
      T.held(xs, Ma.YL(), r, {==})
    case Bh.Jump.goto{}:
      T.held(xs, Ma.YL(), r, {==})

def high.has(o: Bh.Jump, +xs: List<&2, U32>, +r: Le.Room(xs)) -> S.Vars.has(xs, Cm.High(o), Side(o, T.D(xs, Ma.XHi()), T.D(xs, Ma.YHi()))):
  match o:
    case Bh.Jump.one{}:
      T.held(xs, Ma.XHi(), r, {==})
    case Bh.Jump.two{}:
      T.held(xs, Ma.YHi(), r, {==})
    case Bh.Jump.goto{}:
      T.held(xs, Ma.YHi(), r, {==})

# what it says of the variables after the head
def Told(+o: Bh.Jump, +x: Me.St) -> Data:
  Gc.And({U32.is_eq(U32.and(D(x, Ma.Code()), 127), Bh.Number(o)) == True{} : Bool}, Gc.And({J.Jump.is_frame(High(x)) == True{} : Bool}, Gc.And({D(x, G.Join()) == 0 : U32}, {D(x, Ma.Sp()) == 1 : U32})))

def told(+o: Bh.Jump, +n: U32, +x: Me.St, +l: Tl.Long(x), h: Part(o, n, x)) -> Told(o, x):
  match h:
    case Tuple{+a, Tuple{_, Tuple{+s, Tuple{_, Tuple{_, Tuple{+f, Tuple{_, +j}}}}}}}:
      +y = Op(o, n, x)
      +ly = {Vd.len.op(Bh.Jump.op(o), n, x, l) : Tl.Long(y)}
      (Tl.op.is(Bh.Jump.op(o), n, x, l, a), ((%stay(o, n, x, Ma.Code(), {==}, {==}, {==}) : {J.Jump.is_frame(J.Jump.word(_, D(x, Ma.XHi()), D(x, Ma.YHi()))) == True{} : Bool};
          %stay(o, n, x, Ma.XHi(), {==}, {==}, {==}) : {J.Jump.is_frame(J.Jump.word(D(y, Ma.Code()), _, D(x, Ma.YHi()))) == True{} : Bool};
          %stay(o, n, x, Ma.YHi(), {==}, {==}, {==}) : {J.Jump.is_frame(J.Jump.word(D(y, Ma.Code()), D(y, Ma.XHi()), _)) == True{} : Bool};
          frame(n, y, ly, f)),
        ((%stay(o, n, x, G.Join(), {==}, {==}, {==}) : {_ == 0 : U32}; %Vd.stay(L.Keys.code(), n, y, G.Join(), {==}) : {_ == 0 : U32}; none(G.Join(), n, Kd.Keys(n, y), Vd.len.keys(n, y, ly), {==}, j)),
          (%stay(o, n, x, Ma.Sp(), {==}, {==}, {==}) : {_ == 1 : U32}; Q.eq.of(D(y, Ma.Sp()), 1, Vd.is.eq(Ma.Sp(), 1, n, y, ly, {==}, True{}, s))))))

# On what the lane sees
# ---------------------

# g: the mark, g0: the first word of the frame. xs: after the head
def Met(+o: Bh.Jump, +v: Mm.Buffers, +xs: List<&2, U32>, +q: U32, +k: U32) -> Data:
  Hp.Ex(U32, g => Hp.Ex(U32, g0 => Gc.And(Gc.And(J.Runs(Bh.Op(o), xs, v, Pt.On(xs, g), v), {U32.is_ne(g, 0) == True{} : Bool}), Gc.And(Gc.And(Js.Codes(o, T.D(xs, Ma.Code())), S.Vars.has(xs, Ma.Sp(), 1)),
    Nb.Says(Pt.On(xs, g), v, T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), g0, q, k)))))

def Frame.reads(+v: Mm.Buffers, +l: U32) -> Data:
  Gc.And(J.Read.some(v, 1, U32.shrn(l, 2n)), J.Read.some(v, 1, U32.add(U32.shrn(l, 2n), 1)))

def and.no(+a: Bool, +b: Bool, e: {a == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, e) : {Bool.and(_, b) == False{} : Bool}
  {==}

def says(+o: Bh.Jump, +v: Mm.Buffers, +xs: List<&2, U32>, +q: U32, +k: U32, +g0: U32, +r: Le.Room(xs), +co: Js.Codes(o, T.D(xs, Ma.Code())), +ng: {J.Jump.is_goto(T.D(xs, Ma.Code())) == False{} : Bool}, +fr: {J.Jump.is_frame(J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YHi()))) == True{} : Bool}, +hj: S.Vars.has(xs, G.Join(), 0), +sp: S.Vars.has(xs, Ma.Sp(), 1),
  +hq: S.Vars.has(xs, G.Late.var(), q), +hk: S.Vars.has(xs, Ma.Left(), k), +nl: {J.Jump.learns(q, k) == False{} : Bool}, +r0: {Me.Read(v, 1, U32.shrn(J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.YL())), 2n)) == Some{g0} : Maybe<&2, U32>}, m: Cm.Marks(o, xs, v)) -> Met(o, v, xs, q, k):
  (+g, (+run, +gn)) = m
  +c = {T.D(xs, Ma.Code()) : U32}
  (g, (g0, ((run, gn), ((co, sp),
    ((Cm.put(xs, g, Ma.Code(), c, {==}, T.held(xs, Ma.Code(), r, {==})), (Cm.put(xs, g, Ma.XL(), T.D(xs, Ma.XL()), {==}, T.held(xs, Ma.XL(), r, {==})), (Cm.put(xs, g, Ma.XHi(), T.D(xs, Ma.XHi()), {==}, T.held(xs, Ma.XHi(), r, {==})), (Cm.put(xs, g, Ma.YL(), T.D(xs, Ma.YL()), {==}, T.held(xs, Ma.YL(), r, {==})),
        (Cm.put(xs, g, Ma.YHi(), T.D(xs, Ma.YHi()), {==}, T.held(xs, Ma.YHi(), r, {==})), Cm.put(xs, g, Ma.PD(), T.D(xs, Ma.PD()), {==}, T.held(xs, Ma.PD(), r, {==}))))))),
      ((Cm.put(xs, g, G.Late.var(), q, {==}, hq), (Cm.put(xs, g, Ma.Left(), k, {==}, hk), Cm.put(xs, g, G.Join(), 0, {==}, hj))),
        ((and.no(J.Jump.is_goto(c), U32.is_eq(T.D(xs, Ma.XHi()), 1920), ng), and.no(J.Jump.is_goto(c), U32.is_eq(J.Jump.word(c, T.D(xs, Ma.XL()), T.D(xs, Ma.YL())), G.Bottom.bytes()), ng)),
          ((fr, and.no(J.Jump.is_goto(c), U32.is_eq(g0, T.D(xs, Ma.XL())), ng)), (r0, nl)))))))))

def met.frame(+o: Bh.Jump, +n: U32, +v: Mm.Buffers, +xs: List<&2, U32>, +b1: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +q: U32, +k: U32, +l: Pt.Long(xs), +ca: Cm.Calls(o), +co: Js.Codes(o, T.D(xs, Ma.Code())), +ng: {J.Jump.is_goto(T.D(xs, Ma.Code())) == False{} : Bool}, +fr: {J.Jump.is_frame(J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YHi()))) == True{} : Bool},
  +hj: S.Vars.has(xs, G.Join(), 0), +sp: S.Vars.has(xs, Ma.Sp(), 1), +hw: S.Vars.has(xs, G.Vars(), w), +hq: S.Vars.has(xs, G.Late.var(), q), +hk: S.Vars.has(xs, Ma.Left(), k), +nl: {J.Jump.learns(q, k) == False{} : Bool}, s: V.Sees(xs, v, b1, start, size), +go: {L.Is(G.V(G.Goes()), n, Op(o, n, Me.St{xs, b1})) == True{} : Bool},
  f: Frame.reads(v, J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.YL())))) -> Met(o, v, xs, q, k):
  ((+g0, +r0), (+f1, +r1)) = f
  +c = {T.D(xs, Ma.Code()) : U32}
  +r = {T.room(xs, l) : Le.Room(xs)}
  says(o, v, xs, q, k, g0, r, co, ng, fr, hj, sp, hq, hk, nl, r0, Cm.mark(o, n, xs, v, b1, start, size, s, go,
    Cm.either(o, xs, v, Side(o, T.D(xs, Ma.XL()), T.D(xs, Ma.YL())), Side(o, T.D(xs, Ma.XHi()), T.D(xs, Ma.YHi())), f1, T.D(xs, Ma.PD()), T.D(xs, Ma.PE()), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp()), l, Vm.viewed(Cm.Asks(), n, xs, b1, v, As.value(Cm.Asks(), n, xs, b1, v, w, r, hw, {==})), ca, low.has(o, xs, r), high.has(o, xs, r),
      (%side(o, c, T.D(xs, Ma.XHi()), T.D(xs, Ma.YHi()), ca, co) : {J.Jump.is_frame(_) == True{} : Bool}; fr), (%side(o, c, T.D(xs, Ma.XL()), T.D(xs, Ma.YL()), ca, co) : {Me.Read(v, 1, U32.add(U32.shrn(_, 2n), 1)) == Some{f1} : Maybe<&2, U32>}; r1),
      T.held(xs, Ma.PD(), r, {==}), T.held(xs, Ma.PE(), r, {==}), T.held(xs, Ma.Alt(), r, {==}), T.held(xs, Ma.Fp(), r, {==}))))

def met.told(+o: Bh.Jump, +n: U32, +v: Mm.Buffers, +xs: List<&2, U32>, +b1: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +q: U32, +k: U32, +l: Pt.Long(xs), +ca: Cm.Calls(o), +hw: S.Vars.has(xs, G.Vars(), w), +hq: S.Vars.has(xs, G.Late.var(), q), +hk: S.Vars.has(xs, Ma.Left(), k), +nl: {J.Jump.learns(q, k) == False{} : Bool}, s: V.Sees(xs, v, b1, start, size),
  +go: {L.Is(G.V(G.Goes()), n, Op(o, n, Me.St{xs, b1})) == True{} : Bool}, f: Frame.reads(v, J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.YL()))), h: Told(o, Me.St{xs, b1})) -> Met(o, v, xs, q, k):
  (+c, (+fr, (+j, +sp))) = h
  +r = {T.room(xs, l) : Le.Room(xs)}
  met.frame(o, n, v, xs, b1, start, size, w, q, k, l, ca, codes(o, T.D(xs, Ma.Code()), ca, c), no.goto(o, T.D(xs, Ma.Code()), ca, c), fr, (%j : S.Vars.has(xs, G.Join(), _); T.held(xs, G.Join(), r, {==})), (%sp : S.Vars.has(xs, Ma.Sp(), _); T.held(xs, Ma.Sp(), r, {==})), hw, hq, hk, nl, s, go, f)

def goes.of(+o: Bh.Jump, +n: U32, +x: Me.St, h: Part(o, n, x)) -> {L.Is(G.V(G.Goes()), n, Op(o, n, x)) == True{} : Bool}:
  (_, (g, _)) = h
  g

# LEMMA met. xs: after the head, b1: the buffers there. q: the late value, k: the turns left; nl: no walk down the stack is to begin
def met(+o: Bh.Jump, +n: U32, +v: Mm.Buffers, +xs: List<&2, U32>, +b1: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +q: U32, +k: U32, +l: Pt.Long(xs), +ca: Cm.Calls(o), +hw: S.Vars.has(xs, G.Vars(), w), +hq: S.Vars.has(xs, G.Late.var(), q), +hk: S.Vars.has(xs, Ma.Left(), k), +nl: {J.Jump.learns(q, k) == False{} : Bool}, s: V.Sees(xs, v, b1, start, size),
  f: Frame.reads(v, J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.YL()))), +h: Part(o, n, Me.St{xs, b1})) -> Met(o, v, xs, q, k):
  met.told(o, n, v, xs, b1, start, size, w, q, k, l, ca, hw, hq, hk, nl, s, goes.of(o, n, Me.St{xs, b1}, h), f, told(o, n, Me.St{xs, b1}, l, h))

# A return
# --------

# the function of a return is that of its frame, in the buffers after the mark
def Returns(+n: U32, +x: Me.St) -> Data:
  {Me.Read(C.St.bs(Op(Bh.Jump.goto{}, n, x)), 1, U32.shrn(D(x, Ma.YL()), 2n)) == Some{D(x, Ma.XL())} : Maybe<&2, U32>}

def reads.back(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +l: U32, +x: U32, +lg: Tl.Long(Me.St{vs, bs}), +hl: S.Vars.has(vs, G.KL(), l), +hx: S.Vars.has(vs, Ma.XL(), x), +rd: {Me.Read(bs, 1, U32.shrn(l, 2n)) == Some{x} : Maybe<&2, U32>}) -> {L.Is(Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), n, Me.St{vs, bs}) == True{} : Bool}:
  Vd.bit(Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), n, Me.St{vs, bs}, True{}, lg, Sc.eval.op(Sh.Bin.eq{}, Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X(), n, vs, bs, x, x, 1,
    (%Equal.sym(Maybe<&2, U32>, Vd.On(Ma.Shr(G.V(G.KL()), 2), n, Me.St{vs, bs}), Some{U32.shrn(l, 2n)}, Vd.place(n, vs, bs, l, hl)) : {Maybe.bind(&2, U32, U32, _, i => Me.Read(bs, 1, i)) == Some{x} : Maybe<&2, U32>}; rd), hx, Equal.cong(Bool, Maybe<&2, U32>, b => Some{Me.Bit(b)}, U32.is_eq(x, x), True{}, Q.eq.same(x))))

def back.at(+n: U32, y: Me.St, +l: Tl.Long(y), +c: {D(y, Ma.Code()) == J.Goto() : U32}, +rd: {Me.Read(C.St.bs(y), 1, U32.shrn(D(y, Ma.YL()), 2n)) == Some{D(y, Ma.XL())} : Maybe<&2, U32>}) -> {Kd.Return(n, Kd.Keys(n, y)) == True{} : Bool}:
  match y l c rd:
    case Me.St{+vs, +bs} +l0 +c0 +r0:
      +y0 = {Me.St{vs, bs} : Me.St}
      +xl = {D(y0, Ma.XL()) : U32}
      +yl = {D(y0, Ma.YL()) : U32}
      +yh = {D(y0, Ma.YHi()) : U32}
      +ks = {Vd.Keyed(vs, xl, yl, yh) : List<&2, U32>}
      +k0 = {Me.St{ks, bs} : Me.St}
      +r = {T.room(vs, l0) : Le.Room(vs)}
      +us = {[Le.Known{G.KF(), xl}, Le.Known{G.KH(), yh}, Le.Known{G.KL(), yl}] : Le.Sets()}
      +lk = {Vd.long(vs, bs, xl, yl, yh, l0) : Tl.Long(k0)}
      +g = {Vd.bit(G.Op.is(Ma.Op.goto_one{}), n, k0, True{}, lk, is.goto(n, ks, bs, J.Goto(), Le.knows(us, vs, Ma.Code(), J.Goto(), r, {==}, (%c0 : S.Vars.has(vs, Ma.Code(), _); Tl.has(y0, Ma.Code(), l0, {==}))))) : {L.Is(G.Op.is(Ma.Op.goto_one{}), n, k0) == True{} : Bool}}
      %Equal.sym(Me.St, Kd.Keys(n, y0), k0, Vd.keys(n, y0, l0, c0)) : {Kd.Return(n, _) == True{} : Bool}
      %Equal.sym(Bool, L.Is(G.Op.is(Ma.Op.goto_one{}), n, k0), True{}, g) : {(_ && L.Is(Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), n, k0)) == True{} : Bool}
      reads.back(n, ks, bs, yl, xl, lk, Le.knows(us, vs, G.KL(), yl, r, {==}, {==}), Le.knows(us, vs, Ma.XL(), xl, r, {==}, Tl.has(y0, Ma.XL(), l0, {==})), r0)

def return.no(+o: Bh.Jump, +n: U32, +x: Me.St, h: Part(o, n, x)) -> {Kd.Return(n, Kd.Keys(n, Op(o, n, x))) == False{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{r, _}}}}}}}:
      r

# LEMMA back
def back(+n: U32, +x: Me.St, +l: Tl.Long(x), +rt: Returns(n, x), +c: {D(x, Ma.Code()) == J.Goto() : U32}, h: Part(Bh.Jump.goto{}, n, x)) -> Empty:
  +y = Op(Bh.Jump.goto{}, n, x)
  +ot = {Bh.Jump.goto{} : Bh.Jump}
  K.ff(Empty, Equal.trans(Bool, False{}, Kd.Return(n, Kd.Keys(n, y)), True{}, Equal.sym(Bool, Kd.Return(n, Kd.Keys(n, y)), False{}, return.no(ot, n, x, h)),
    back.at(n, y, Vd.len.op(Vd.To(), n, x, l), Equal.trans(U32, D(y, Ma.Code()), D(x, Ma.Code()), J.Goto(), Vd.stay(Bh.Op(ot), n, x, Ma.Code(), {==}), c),
      (%Equal.sym(U32, D(y, Ma.YL()), D(x, Ma.YL()), Vd.stay(Bh.Op(ot), n, x, Ma.YL(), {==})) : {Me.Read(C.St.bs(y), 1, U32.shrn(_, 2n)) == Some{D(y, Ma.XL())} : Maybe<&2, U32>}; %Equal.sym(U32, D(y, Ma.XL()), D(x, Ma.XL()), Vd.stay(Bh.Op(ot), n, x, Ma.XL(), {==})) : {Me.Read(C.St.bs(y), 1, U32.shrn(D(x, Ma.YL()), 2n)) == Some{_} : Maybe<&2, U32>}; rt))))

# From the kind of the turn
# -------------------------

# the call. x: after the head
def Which(+n: U32, +x: Me.St) -> Data:
  Hp.Ex(Bh.Jump, o => Gc.And(Cm.Calls(o), Part(o, n, x)))

def back.with(+n: U32, +x: Me.St, +l: Tl.Long(x), rt: Gc.And({D(x, Ma.Code()) == J.Goto() : U32}, Returns(n, x)), h: Part(Bh.Jump.goto{}, n, x)) -> Empty:
  (+c, +r) = rt
  back(n, x, l, r, c, h)

# rt: a return finds its function in its frame
def which(+n: U32, +x: Me.St, +l: Tl.Long(x), rt: {Kd.Is.op(Ma.Op.goto_one{}, n, x) == True{} : Bool} -> Gc.And({D(x, Ma.Code()) == J.Goto() : U32}, Returns(n, x)), h: Kd.Jumps(2n, n, x)) -> Which(n, x):
  match h:
    case Inl{Tuple{+a, m}}:
      (Bh.Jump.one{}, (Unit{}, part(Bh.Jump.one{}, n, x, a, m)))
    case Inr{Inl{Tuple{+a, m}}}:
      (Bh.Jump.two{}, (Unit{}, part(Bh.Jump.two{}, n, x, a, m)))
    case Inr{Inr{Tuple{+a, m}}}:
      Empty.absurd(Which(n, x), back.with(n, x, l, rt(a), part(Bh.Jump.goto{}, n, x, a, m)))
