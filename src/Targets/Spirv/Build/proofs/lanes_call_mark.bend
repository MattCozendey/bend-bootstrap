# The mark of a call that goes on under a frame
# =============================================
#
# G.Marked of ../../Machine/group.bend, for jump_one and jump_two. Such a jump has a mark for two reasons: the lane has something to do anyway (More), or the frame has a fork. LEMMA either: one of the two is so, or the operation does the jump in the turn itself. LEMMA mark: when the operation as the lane has it leaves
# Goes set, the operation did nothing else than to set it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Shared/proofs/u32_group.bend as Gr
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
import ../../Machine/proofs/decide.bend as Dc
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_joins.bend as Jo
import ./lanes_goto.bend as Go
import ./lanes_note.bend as No
import ./lanes_note_run.bend as Nr
import ./lanes_turn_marked.bend as Tm
import ./lanes_turn_last.bend as Tl
import ./lanes_pops_turn.bend as Pt
import ./lanes_asks_plain.bend as As
import ./lanes_value_met.bend as Vm
import ./lanes_lane.bend as L
import ./lanes_kinds.bend as Kd
import ./lanes_pass_behind.bend as Bh
import ./lanes_jump_op.bend as Jr
import ./lanes_on_view.bend as V
import ./lanes_jump_steps.bend as Js

# the variables of the frame of a call
def Low(o: Bh.Jump) -> U32:
  match o:
    case Bh.Jump.one{}:
      Ma.XL()
    case _:
      Ma.YL()

def High(o: Bh.Jump) -> U32:
  match o:
    case Bh.Jump.one{}:
      Ma.XHi()
    case _:
      Ma.YHi()

# it is a call, no return
def Calls(o: Bh.Jump) -> Data:
  match o:
    case Bh.Jump.goto{}:
      Empty
    case _:
      Unit

# as Pt.On: the operation only sets the mark g
def Marks(+o: Bh.Jump, +xs: List<&2, U32>, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, g => Gc.And(J.Runs(Bh.Op(o), xs, v, Pt.On(xs, g), v), {U32.is_ne(g, 0) == True{} : Bool}))

# or it does the jump in the turn itself
def Plain(+o: Bh.Jump, +xs: List<&2, U32>, +v: Mm.Buffers) -> Data:
  Hp.Ex(List<&2, U32>, ps => Gc.And(J.Runs(Bh.Op(o), xs, v, ps, v), Gc.And(S.Vars.has(ps, G.Goes(), 0), {List.length(&2, U32, ps) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat})))

def Goes0() -> Sh.Exp:
  Ma.Eq(G.V(G.Goes()), G.K(0))

def Asks() -> Sh.Exp:
  Ma.Join(G.K(0), Vm.More())

def Also() -> Sh.Exp:
  Asks()

def high(+i: U32, +xs: List<&2, U32>, +v: Mm.Buffers, +h: U32, hh: S.Vars.has(xs, i, h)) -> R.Is(G.IsFrame(Ma.V(i)), xs, v, Me.Bit(J.Jump.is_frame(h))):
  R.bin(Sh.Bin.eq{}, Ma.Shr(Ma.V(i), 7), G.K(Wo.Kind.frame()), xs, v, U32.shrn(h, 7n), Wo.Kind.frame(), Me.Bit(J.Jump.is_frame(h)), R.bin(Sh.Bin.shr{}, Ma.V(i), G.K(7), xs, v, h, 7, U32.shrn(h, 7n), hh, {==}, T.shr7(h)), {==}, {==})

# Goes is 0 in ys = On(xs, 0). f: the flags of the frame
def flagged(+l: U32, +i: U32, +xs: List<&2, U32>, +v: Mm.Buffers, +z: U32, +h: U32, +f: U32, +r: Le.Room(xs), +h0: S.Vars.has(Pt.On(xs, 0), G.Goes(), 0), +hl: S.Vars.has(Pt.On(xs, 0), l, z), +hh: S.Vars.has(Pt.On(xs, 0), i, h), +fr: {J.Jump.is_frame(h) == True{} : Bool}, +rf: {Me.Read(v, 1, U32.add(U32.shrn(z, 2n), 1)) == Some{f} : Maybe<&2, U32>}) ->
  Gt.Runs(G.When(Ma.And(G.IsFrame(Ma.V(i)), Goes0()), Ma.Let(G.Goes(), Ma.And(G.Flags(Ma.V(l)), G.K(1)), Ma.End())), 0, 0, Pt.On(xs, 0), v, Pt.On(xs, Me.Bit(Uw.Bit(f))), v):
  +ys = {Pt.On(xs, 0) : List<&2, U32>}
  +b = {Me.Bit(Uw.Bit(f)) : U32}
  +zs = {Me.With(U32, ys, G.Goes(), 0, b) : List<&2, U32>}
  %{Dc.twice(xs, G.Goes(), 0, 0, b) : {zs == Pt.On(xs, b) : List<&2, U32>}} : Gt.Runs(G.When(Ma.And(G.IsFrame(Ma.V(i)), Goes0()), Ma.Let(G.Goes(), Ma.And(G.Flags(Ma.V(l)), G.K(1)), Ma.End())), 0, 0, ys, v, _, v)
  +hq = {R.bin(Sh.Bin.eq{}, G.V(G.Goes()), G.K(0), ys, v, 0, 0, 1, h0, {==}, {==}) : R.Is(Goes0(), ys, v, 1)}
  +hi = {(%fr : R.Is(G.IsFrame(Ma.V(i)), ys, v, Me.Bit(_)); high(i, ys, v, h, hh)) : R.Is(G.IsFrame(Ma.V(i)), ys, v, 1)}
  Gt.take(Ma.And(G.IsFrame(Ma.V(i)), Goes0()), Ma.Let(G.Goes(), Ma.And(G.Flags(Ma.V(l)), G.K(1)), Ma.End()), 0, 0, ys, v, 1, zs, v, R.bin(Sh.Bin.and{}, G.IsFrame(Ma.V(i)), Goes0(), ys, v, 1, 1, 1, hi, hq, {==}), {==},
    R.set(q => {q == Some{Me.St{zs, v}} : R.End()}, G.Goes(), Ma.And(G.Flags(Ma.V(l)), G.K(1)), Ma.End(), 0, 0, ys, v, b, R.bin(Sh.Bin.and{}, G.Flags(Ma.V(l)), G.K(1), ys, v, f, 1, b, No.flags(l, ys, v, z, f, hl, rf), {==}, Nr.one(f)), {==}))

# the operation at the end, when there is no mark
def done(+p: Ma.Op, +l: U32, +i: U32, +xs: List<&2, U32>, +v: Mm.Buffers, +z: U32, +h: U32, +f: U32, +ps: List<&2, U32>, +r: Le.Room(xs), +ask: R.Is(Asks(), xs, v, 0), +hl: S.Vars.has(Pt.On(xs, 0), l, z), +hh: S.Vars.has(Pt.On(xs, 0), i, h), +fr: {J.Jump.is_frame(h) == True{} : Bool}, +rf: {Me.Read(v, 1, U32.add(U32.shrn(z, 2n), 1)) == Some{f} : Maybe<&2, U32>},
  last: Gt.Runs(G.When(Goes0(), Ma.Op.code(p)), 0, 0, Pt.On(xs, Me.Bit(Uw.Bit(f))), v, ps, v)) -> Gt.Runs(G.Marked(p, Ma.V(l), Ma.V(i), G.K(0)), 0, 0, xs, v, ps, v):
  +ys = {Pt.On(xs, 0) : List<&2, U32>}
  +a = {G.When(Ma.And(G.IsFrame(Ma.V(i)), Goes0()), Ma.Let(G.Goes(), Ma.And(G.Flags(Ma.V(l)), G.K(1)), Ma.End())) : Sh.Code}
  +b = {G.When(Goes0(), Ma.Op.code(p)) : Sh.Code}
  R.set(q => {q == Some{Me.St{ps, v}} : R.End()}, G.Goes(), Asks(), G.Seq(a, b), 0, 0, xs, v, 0, ask, Gt.both(a, b, 0, 0, ys, v, Pt.On(xs, Me.Bit(Uw.Bit(f))), v, ps, v, flagged(l, i, xs, v, z, h, f, r, Le.with.same(xs, G.Goes(), 0, 0, Le.there(xs, G.Goes(), r, {==})), hl, hh, fr, rf), last))

def goes(+xs: List<&2, U32>, +v: Mm.Buffers, +g: U32, +r: Le.Room(xs)) -> R.Is(Goes0(), Pt.On(xs, g), v, Me.Bit(U32.is_eq(g, 0))):
  R.bin(Sh.Bin.eq{}, G.V(G.Goes()), G.K(0), Pt.On(xs, g), v, g, 0, Me.Bit(U32.is_eq(g, 0)), Le.with.same(xs, G.Goes(), 0, g, Le.there(xs, G.Goes(), r, {==})), {==}, {==})

# b: the frame has a fork
def fork.if(b: Bool, +o: Bh.Jump, +l: U32, +i: U32, +xs: List<&2, U32>, +v: Mm.Buffers, +z: U32, +h: U32, +f: U32, +ps: List<&2, U32>, +r: Le.Room(xs), +e: {Uw.Bit(f) == b : Bool}, +ask: R.Is(Asks(), xs, v, 0), +hl: S.Vars.has(Pt.On(xs, 0), l, z), +hh: S.Vars.has(Pt.On(xs, 0), i, h), +fr: {J.Jump.is_frame(h) == True{} : Bool},
  +rf: {Me.Read(v, 1, U32.add(U32.shrn(z, 2n), 1)) == Some{f} : Maybe<&2, U32>}, +op: J.Runs(Ma.Op.code(Bh.Jump.op(o)), Pt.On(xs, 0), v, ps, v), +g0: S.Vars.has(ps, G.Goes(), 0), +lp: {List.length(&2, U32, ps) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +sm: {G.Marked(Bh.Jump.op(o), Ma.V(l), Ma.V(i), G.K(0)) == Bh.Op(o) : Sh.Code}) -> Gc.Alt(Marks(o, xs, v), Plain(o, xs, v)):
  match b:
    case True{}:
      Inl{(1, ((%sm : J.Runs(_, xs, v, Pt.On(xs, 1), v); done(Bh.Jump.op(o), l, i, xs, v, z, h, f, Pt.On(xs, 1), r, ask, hl, hh, fr, rf,
        (%Equal.sym(Bool, Uw.Bit(f), True{}, e) : Gt.Runs(G.When(Goes0(), Ma.Op.code(Bh.Jump.op(o))), 0, 0, Pt.On(xs, Me.Bit(_)), v, Pt.On(xs, 1), v); Gt.leave(Goes0(), Ma.Op.code(Bh.Jump.op(o)), 0, 0, Pt.On(xs, 1), v, 0, goes(xs, v, 1, r), {==})))), {==}))}
    case False{}:
      Inr{(ps, ((%sm : J.Runs(_, xs, v, ps, v); done(Bh.Jump.op(o), l, i, xs, v, z, h, f, ps, r, ask, hl, hh, fr, rf,
        (%Equal.sym(Bool, Uw.Bit(f), False{}, e) : Gt.Runs(G.When(Goes0(), Ma.Op.code(Bh.Jump.op(o))), 0, 0, Pt.On(xs, Me.Bit(_)), v, ps, v); Gt.take(Goes0(), Ma.Op.code(Bh.Jump.op(o)), 0, 0, Pt.On(xs, 0), v, 1, ps, v, goes(xs, v, 0, r), {==}, op)))), (g0, lp)))}

def ne(+g: U32, e: {U32.is_eq(g, 0) == False{} : Bool}) -> {U32.is_ne(g, 0) == True{} : Bool}:
  Equal.cong(Bool, Bool, b => Bool.not(b), U32.is_eq(g, 0), False{}, e)

def put(+xs: List<&2, U32>, +g: U32, +j: U32, +x: U32, +n: {U32.is_eq(G.Goes(), j) == False{} : Bool}, +y: S.Vars.has(xs, j, x)) -> S.Vars.has(Pt.On(xs, g), j, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, Pt.On(xs, g), j, 0), Me.At(U32, xs, j, 0), Some{x}, Le.with.other(xs, G.Goes(), j, 0, g, n), y)

# b: the lane has nothing to do anyway. k: the value of the question
def ask.if(b: Bool, +o: Bh.Jump, +l: U32, +i: U32, +xs: List<&2, U32>, +v: Mm.Buffers, +z: U32, +h: U32, +f: U32, +k: U32, +ps: List<&2, U32>, +r: Le.Room(xs), +e: {U32.is_eq(k, 0) == b : Bool}, +ask: R.Is(Asks(), xs, v, k), +hl: S.Vars.has(xs, l, z), +hh: S.Vars.has(xs, i, h), +nl: {U32.is_eq(G.Goes(), l) == False{} : Bool}, +ni: {U32.is_eq(G.Goes(), i) == False{} : Bool}, +fr: {J.Jump.is_frame(h) == True{} : Bool},
  +rf: {Me.Read(v, 1, U32.add(U32.shrn(z, 2n), 1)) == Some{f} : Maybe<&2, U32>}, +op: J.Runs(Ma.Op.code(Bh.Jump.op(o)), Pt.On(xs, 0), v, ps, v), +g0: S.Vars.has(ps, G.Goes(), 0), +lp: {List.length(&2, U32, ps) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +sm: {G.Marked(Bh.Jump.op(o), Ma.V(l), Ma.V(i), G.K(0)) == Bh.Op(o) : Sh.Code}) -> Gc.Alt(Marks(o, xs, v), Plain(o, xs, v)):
  match b:
    case True{}:
      fork.if(Uw.Bit(f), o, l, i, xs, v, z, h, f, ps, r, {==}, (%{Uw.u32.eq(k, 0, e) : {k == 0 : U32}} : R.Is(Asks(), xs, v, _); ask), put(xs, 0, l, z, nl, hl), put(xs, 0, i, h, ni, hh), fr, rf, op, g0, lp, sm)
    case False{}:
      Inl{(k, ((%sm : J.Runs(_, xs, v, Pt.On(xs, k), v); Tm.marked(Bh.Jump.op(o), Ma.V(l), Ma.V(i), G.K(0), 0, 0, xs, v, k, Me.Bit(J.Jump.is_frame(h)), Le.there(xs, G.Goes(), r, {==}), ask, high(i, Pt.On(xs, k), v, h, put(xs, k, i, h, ni, hh)), e)), ne(k, e)))}

# l, i: the variables of the frame
def call.of(+o: Bh.Jump, +l: U32, +i: U32, +xs: List<&2, U32>, +v: Mm.Buffers, +z: U32, +h: U32, +f: U32, +d: U32, +e: U32, +a: U32, +p: U32, +lg: {List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, m: Hp.Ex(U32, k => R.Is(Asks(), xs, v, k)), +hl: S.Vars.has(xs, l, z), +hh: S.Vars.has(xs, i, h),
  +nl: {U32.is_eq(G.Goes(), l) == False{} : Bool}, +ni: {U32.is_eq(G.Goes(), i) == False{} : Bool}, +fr: {J.Jump.is_frame(h) == True{} : Bool}, +rf: {Me.Read(v, 1, U32.add(U32.shrn(z, 2n), 1)) == Some{f} : Maybe<&2, U32>}, +hd: S.Vars.has(xs, Ma.PD(), d), +he: S.Vars.has(xs, Ma.PE(), e), +ha: S.Vars.has(xs, Ma.Alt(), a), +hp: S.Vars.has(xs, Ma.Fp(), p),
  +no: Jr.Reads(o, v, T.D(Pt.On(xs, 0), Ma.XL()), d), +sm: {G.Marked(Bh.Jump.op(o), Ma.V(l), Ma.V(i), G.K(0)) == Bh.Op(o) : Sh.Code}) -> Gc.Alt(Marks(o, xs, v), Plain(o, xs, v)):
  (+k, +ask) = m
  +r = {T.room(xs, lg) : Le.Room(xs)}
  +ys = {Pt.On(xs, 0) : List<&2, U32>}
  +ly = {Jo.long.sets(xs, ys, [G.Goes()], lg, Pt.on(xs, 0)) : {List.length(&2, U32, ys) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}}
  +ry = {T.room(ys, ly) : Le.Room(ys)}
  +xl = {T.D(ys, Ma.XL()) : U32}
  +yl = {T.D(ys, Ma.YL()) : U32}
  +yh = {T.D(ys, Ma.YHi()) : U32}
  +ps = {Le.Puts(Jr.Out(o, xl, yl, yh, d, e, a, p), ys) : List<&2, U32>}
  +js = {Jr.sets(o, ys, xl, yl, yh, d, e, a, p) : J.Sets(ys, ps, Go.Goto.vars())}
  +h0 = {Le.with.same(xs, G.Goes(), 0, 0, Le.there(xs, G.Goes(), r, {==})) : S.Vars.has(ys, G.Goes(), 0)}
  ask.if(U32.is_eq(k, 0), o, l, i, xs, v, z, h, f, k, ps, r, {==}, ask, hl, hh, nl, ni, fr, rf,
    Jr.run(o, ys, xl, yl, yh, d, e, a, p, v, ly, T.held(ys, Ma.XL(), ry, {==}), T.held(ys, Ma.YL(), ry, {==}), T.held(ys, Ma.YHi(), ry, {==}), put(xs, 0, Ma.PD(), d, {==}, hd), put(xs, 0, Ma.PE(), e, {==}, he), put(xs, 0, Ma.Alt(), a, {==}, ha), put(xs, 0, Ma.Fp(), p, {==}, hp), no),
    T.sets.stay(ys, ps, Go.Goto.vars(), G.Goes(), 0, ry, {==}, js, h0), Jo.long.sets(ys, ps, Go.Goto.vars(), ly, js), sm)

# LEMMA either
def either(o: Bh.Jump, +xs: List<&2, U32>, +v: Mm.Buffers, +z: U32, +h: U32, +f: U32, +d: U32, +e: U32, +a: U32, +p: U32, +lg: {List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, m: Hp.Ex(U32, k => R.Is(Asks(), xs, v, k)), ca: Calls(o), +hl: S.Vars.has(xs, Low(o), z), +hh: S.Vars.has(xs, High(o), h),
  +fr: {J.Jump.is_frame(h) == True{} : Bool}, +rf: {Me.Read(v, 1, U32.add(U32.shrn(z, 2n), 1)) == Some{f} : Maybe<&2, U32>}, +hd: S.Vars.has(xs, Ma.PD(), d), +he: S.Vars.has(xs, Ma.PE(), e), +ha: S.Vars.has(xs, Ma.Alt(), a), +hp: S.Vars.has(xs, Ma.Fp(), p)) -> Gc.Alt(Marks(o, xs, v), Plain(o, xs, v)):
  match o ca hl hh:
    case Bh.Jump.one{} _ +l1 +h1:
      call.of(Bh.Jump.one{}, Ma.XL(), Ma.XHi(), xs, v, z, h, f, d, e, a, p, lg, m, l1, h1, {==}, {==}, fr, rf, hd, he, ha, hp, Unit{}, {==})
    case Bh.Jump.two{} _ +l1 +h1:
      call.of(Bh.Jump.two{}, Ma.YL(), Ma.YHi(), xs, v, z, h, f, d, e, a, p, lg, m, l1, h1, {==}, {==}, fr, rf, hd, he, ha, hp, Unit{}, {==})
    case Bh.Jump.goto{} no _ _:
      Empty.absurd(Gc.Alt(Marks(Bh.Jump.goto{}, xs, v), Plain(Bh.Jump.goto{}, xs, v)), no)

# On the slice
# ------------

# the lane has set Goes, so it was the mark
def marks.of(+o: Bh.Jump, +n: U32, +xs: List<&2, U32>, +v: Mm.Buffers, +b1: Mm.Buffers, +start: U32, +size: Nat, +ps: List<&2, U32>, +g0: S.Vars.has(ps, G.Goes(), 0), +lp: {List.length(&2, U32, ps) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +go: {L.Is(G.V(G.Goes()), n, Kd.Op(Bh.Jump.op(o), n, Me.St{xs, b1})) == True{} : Bool}, h: V.Ended(Bh.Op(o), n, xs, b1, ps, v, start, size)) -> Marks(o, xs, v):
  (+b2, (+a, _)) = h
  +y = {Me.St{ps, b2} : Me.St}
  +e = {V.from(Bh.Op(o), n, Me.St{xs, b1}, y, Me.St{xs, b1}, a) : {Kd.Op(Bh.Jump.op(o), n, Me.St{xs, b1}) == y : Me.St}}
  K.ff(Marks(o, xs, v), Equal.trans(Bool, False{}, L.Is(G.V(G.Goes()), n, y), True{}, Equal.sym(Bool, L.Is(G.V(G.Goes()), n, y), False{}, (%Equal.sym(U32, L.Ask(G.V(G.Goes()), n, y), 0, Tl.ask.is(G.V(G.Goes()), n, y, 0, lp, g0)) : {U32.is_ne(_, 0) == False{} : Bool}; {==})), (%e : {L.Is(G.V(G.Goes()), n, _) == True{} : Bool}; go)))

# LEMMA mark
def mark(+o: Bh.Jump, +n: U32, +xs: List<&2, U32>, +v: Mm.Buffers, +b1: Mm.Buffers, +start: U32, +size: Nat, s: V.Sees(xs, v, b1, start, size), +go: {L.Is(G.V(G.Goes()), n, Kd.Op(Bh.Jump.op(o), n, Me.St{xs, b1})) == True{} : Bool}, h: Gc.Alt(Marks(o, xs, v), Plain(o, xs, v))) -> Marks(o, xs, v):
  match h:
    case Inl{m}:
      m
    case Inr{Tuple{+ps, Tuple{+run, Tuple{+g0, +lp}}}}:
      marks.of(o, n, xs, v, b1, start, size, ps, g0, lp, go, V.does(Bh.Op(o), n, xs, v, b1, ps, v, start, size, Js.local(o), s, run))
