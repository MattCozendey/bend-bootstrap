# A jump, before it goes on
# =========================
#
# The proof of Before of ./lanes_jumps.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/operand.bend as O
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../shared/word.bend as Wt
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/floats/numbers.bend as Fn
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T
import ./lanes_note_run.bend as Nr

def One() -> Sh.Exp:
  Ma.Eq(Ma.And(G.V(Ma.Code()), G.K(127)), G.K(Ma.Op.number(Ma.Op.jump_one{})))

def To() -> Sh.Exp:
  G.Op.is(Ma.Op.goto_one{})

# the last entry, at the end of a turn; the frame; the late value
def Ends() -> Sh.Code:
  G.When(Ma.And(To(), Ma.And(G.V(G.On()), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes())))), G.When(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()),
    G.Seq(G.When(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.off())), G.Mode.put(G.Mode.none(), Ma.End())), G.When(Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)), Ma.Let(G.Wish(), G.K(2), Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Join(), G.K(0), G.Tops())))))))

def Comes() -> Sh.Exp:
  Ma.And(To(), Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()))

def Ways() -> Sh.Code:
  Sh.Code.if{Comes(), G.Back(), G.Under(), Ma.End()}

def Learns() -> Sh.Exp:
  Ma.And(Ma.Shr(G.V(G.Late.var()), 1), Ma.Ne(G.V(Ma.Left()), G.K(0)))

def Framed() -> Sh.Code:
  Sh.Code.if{Learns(), G.Learn(), Ways(), Ma.End()}

def Goes() -> Sh.Code:
  G.When(G.IsFrame(G.V(G.KH())), Framed())

def Lates() -> Sh.Exp:
  Ma.And(G.V(G.Goes()), Ma.Lt(G.Changed(), Ma.And(G.V(G.Late.var()), G.K(1))))

def Rest() -> Sh.Code:
  G.Seq(Ends(), G.Seq(Goes(), G.When(Lates(), G.Late())))

def First() -> Sh.Exp:
  Ma.And(To(), Ma.Eq(Ma.XH(), G.K(1920)))

# Values
# ------

def Us0(+vs: List<&2, U32>, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +q: U32, +k: U32) -> Le.Sets():
  [Le.Known{Ma.Code(), c}, Le.Known{Ma.XL(), xl}, Le.Known{Ma.XHi(), xh}, Le.Known{Ma.YL(), yl}, Le.Known{Ma.YHi(), yh}, Le.Known{Ma.PD(), d}, Le.Known{G.On(), T.D(vs, G.On())}, Le.Known{G.Late.var(), q}, Le.Known{Ma.Left(), k}]

def Xs(+c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32) -> Le.Sets():
  [Le.Known{G.Goes(), U32.or(J.Bit(J.Jump.is_goto(c)), U32.shrn(c, 7n))}, Le.Known{G.KF(), Bool.pick(U32, J.Jump.is_goto(c), xl, d)}, Le.Known{G.KH(), J.Jump.word(c, xh, yh)}, Le.Known{G.KL(), J.Jump.word(c, xl, yl)}]

def picked(b: Bool, +x: U32, +y: U32) -> {Some{Me.Pick(Me.Bit(b), x, y)} == Some{Bool.pick(U32, b, x, y)} : Maybe<&2, U32>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def none(x: U32) -> {U32.and(x, 0) == 0 : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(Nu.n32()), U32, z => U32{z}, Word.and(Nu.n32(), w, Word.zero(Nu.n32())), Word.zero(Nu.n32()), Wd.and.zero(Nu.n32(), w))

def least(+x: U32) -> {U32.is_lt(x, 0) == False{} : Bool}:
  %Equal.sym(U32, x, Gr.U(U32.to_nat(x)), Fn.of(x)) : {U32.is_lt(_, 0) == False{} : Bool}
  Fn.lt.no(U32.to_nat(x), 0n, Na.to.fits(x), {==}, K.le.of_zero(U32.to_nat(x)))

# The late value
# --------------

def late(+ds: List<&2, U32>, +u: Mm.Buffers, +r: Le.Room(ds), +p: U32, +h: S.Vars.has(ds, G.Late.var(), p), +hp: {U32.and(p, 1) == 0 : U32}) -> J.Runs(G.When(Lates(), G.Late()), ds, u, ds, u):
  +a = T.D(ds, G.Taken())
  +b = T.D(ds, G.Fail())
  +g = T.D(ds, G.Goes())
  R.if.no(o => {o == Some{Me.St{ds, u}} : R.End()}, Lates(), G.Late(), Ma.End(), Ma.End(), 0, 0, ds, u, 0,
    R.bin(Sh.Bin.and{}, G.V(G.Goes()), Ma.Lt(G.Changed(), Ma.And(G.V(G.Late.var()), G.K(1))), ds, u, g, 0, 0, T.held(ds, G.Goes(), r, {==}),
      R.bin(Sh.Bin.lt{}, G.Changed(), Ma.And(G.V(G.Late.var()), G.K(1)), ds, u, U32.or(a, b), 0, 0, R.bin(Sh.Bin.or{}, G.V(G.Taken()), G.V(G.Fail()), ds, u, a, b, U32.or(a, b), T.held(ds, G.Taken(), r, {==}), T.held(ds, G.Fail(), r, {==}), {==}), R.bin(Sh.Bin.and{}, G.V(G.Late.var()), G.K(1), ds, u, p, 1, 0, h, {==}, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(p, 1), 0, hp)),
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Me.Bit(z)}, U32.is_lt(U32.or(a, b), 0), False{}, least(U32.or(a, b)))),
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(g, 0), 0, none(g))), {==}, {==})

# The frame
# ---------

def goes.to(+us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +c: U32, hc: {Le.Look(us, vs, Ma.Code()) == Some{c} : Maybe<&2, U32>}) -> T.Ev(To(), us, vs, Nil{}, v, Me.Bit(J.Jump.is_goto(c))):
  T.ev.op(Sh.Bin.eq{}, G.V(Ma.Code()), G.K(J.Goto()), us, vs, Nil{}, v, c, J.Goto(), Me.Bit(J.Jump.is_goto(c)), hc, {==}, {==})

# whether the jump is a return to the frame
def comes(+us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +c: U32, +xl: U32, +l: U32, +g: U32, hc: {Le.Look(us, vs, Ma.Code()) == Some{c} : Maybe<&2, U32>}, hx: {Le.Look(us, vs, Ma.XL()) == Some{xl} : Maybe<&2, U32>}, hl: {Le.Look(us, vs, G.KL()) == Some{l} : Maybe<&2, U32>}, rd: {Me.Read(v, 1, U32.shrn(l, 2n)) == Some{g} : Maybe<&2, U32>}) -> T.Ev(Comes(), us, vs, Nil{}, v, Me.Bit(Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl)))):
  T.ev.op(Sh.Bin.and{}, To(), Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), us, vs, Nil{}, v, Me.Bit(J.Jump.is_goto(c)), Me.Bit(U32.is_eq(g, xl)), Me.Bit(Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl))), goes.to(us, vs, v, c, hc),
    T.ev.op(Sh.Bin.eq{}, Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X(), us, vs, Nil{}, v, g, xl, Me.Bit(U32.is_eq(g, xl)), T.ev.at(1, Ma.Shr(G.V(G.KL()), 2), us, vs, Nil{}, v, U32.shrn(l, 2n), g, T.ev.op(Sh.Bin.shr{}, G.V(G.KL()), G.K(2), us, vs, Nil{}, v, l, 2, U32.shrn(l, 2n), hl, {==}, T.shr(l)), rd), hx, {==}),
    Nr.both(J.Jump.is_goto(c), U32.is_eq(g, xl)))

def Way.two(b: Bool) -> J.Way:
  Bool.pick(J.Way, b, J.Way.back{}, J.Way.under{})

def way(b2: Bool, +us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +c: U32, +xl: U32, +l: U32, +h: U32, +g: U32, +ds: List<&2, U32>, +u: Mm.Buffers, +r: Le.Room(vs), +ok: Le.Yes(Le.Sets.ok(us)), +hq: T.Ev(Comes(), us, vs, Nil{}, v, Me.Bit(Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl)))), +e2: {Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl)) == b2 : Bool}, run: J.Runs(J.Way.code(Way.two(b2)), Le.Puts(us, vs), v, ds, u)) ->
  J.Runs(Ways(), Le.Puts(us, vs), v, ds, u):
  match b2:
    case True{}:
      R.if.yes(o => {o == Some{Me.St{ds, u}} : R.End()}, Comes(), G.Back(), G.Under(), Ma.End(), 0, 0, Le.Puts(us, vs), v, Me.Bit(Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl))), T.ev.is(Comes(), us, vs, Nil{}, v, Me.Bit(Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl))), r, ok, Unit{}, hq), Wo.bit.yes(Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl)), e2),
        Equal.trans(R.End(), R.Then(Me.Code.run(G.Back(), 0, 0, 0, Le.Puts(us, vs), v), Ma.End(), 0, 0), Me.Code.run(G.Back(), 0, 0, 0, Le.Puts(us, vs), v), Some{Me.St{ds, u}}, Jp.nothing(Me.Code.run(G.Back(), 0, 0, 0, Le.Puts(us, vs), v), 0, 0), run))
    case False{}:
      R.if.no(o => {o == Some{Me.St{ds, u}} : R.End()}, Comes(), G.Back(), G.Under(), Ma.End(), 0, 0, Le.Puts(us, vs), v, Me.Bit(Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl))), T.ev.is(Comes(), us, vs, Nil{}, v, Me.Bit(Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl))), r, ok, Unit{}, hq), Wo.bit.no(Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl)), e2),
        Equal.trans(R.End(), R.Then(Me.Code.run(G.Under(), 0, 0, 0, Le.Puts(us, vs), v), Ma.End(), 0, 0), Me.Code.run(G.Under(), 0, 0, 0, Le.Puts(us, vs), v), Some{Me.St{ds, u}}, Jp.nothing(Me.Code.run(G.Under(), 0, 0, 0, Le.Puts(us, vs), v), 0, 0), run))

def not.one(z: Bool, +a: U32, +e: {U32.is_eq(a, 0) == z : Bool}, h: {Bool.and(U32.is_ne(a, 0), True{}) == False{} : Bool}) -> {U32.is_ne(U32.and(a, 1), 0) == False{} : Bool}:
  match z:
    case True{}:
      %Equal.sym(U32, a, 0, Q.eq.of(a, 0, e)) : {U32.is_ne(U32.and(_, 1), 0) == False{} : Bool}
      {==}
    case False{}:
      K.ft({U32.is_ne(U32.and(a, 1), 0) == False{} : Bool}, (%e : {Bool.and(Bool.not(_), True{}) == False{} : Bool}; h))

def shr1.is(x: U32) -> {O.Right(x, 1n) == U32.shrn(x, 1n) : U32}:
  match x:
    case U32{_}:
      {==}

def shr1(+x: U32) -> {Me.Bin.eval(Sh.Bin.shr{}, x, 1) == Some{U32.shrn(x, 1n)} : Maybe<&2, U32>}:
  %shr1.is(x) : {Me.Bin.eval(Sh.Bin.shr{}, x, 1) == Some{_} : Maybe<&2, U32>}
  Wo.shr(x, 1)

# the lane does not look which forks are there
def not.both(b: Bool, +a: U32, h: {Bool.and(U32.is_ne(a, 0), b) == False{} : Bool}) -> {U32.is_ne(U32.and(a, Me.Bit(b)), 0) == False{} : Bool}:
  match b:
    case False{}:
      %Equal.sym(U32, U32.and(a, 0), 0, none(a)) : {U32.is_ne(_, 0) == False{} : Bool}
      {==}
    case True{}:
      not.one(U32.is_eq(a, 0), a, {==}, h)

def framed(+us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +q: U32, +k: U32, +ds: List<&2, U32>, +u: Mm.Buffers, +r: Le.Room(vs), +ok: Le.Yes(Le.Sets.ok(us)), +hq: {Le.Look(us, vs, G.Late.var()) == Some{q} : Maybe<&2, U32>}, +hk: {Le.Look(us, vs, Ma.Left()) == Some{k} : Maybe<&2, U32>}, +no: {J.Jump.learns(q, k) == False{} : Bool},
  run: J.Runs(Ways(), Le.Puts(us, vs), v, ds, u)) -> J.Runs(Framed(), Le.Puts(us, vs), v, ds, u):
  +a = U32.shrn(q, 1n)
  +b = U32.is_ne(k, 0)
  +x = U32.and(a, Me.Bit(b))
  R.if.no(o => {o == Some{Me.St{ds, u}} : R.End()}, Learns(), G.Learn(), Ways(), Ma.End(), 0, 0, Le.Puts(us, vs), v, x,
    T.ev.is(Learns(), us, vs, Nil{}, v, x, r, ok, Unit{}, T.ev.op(Sh.Bin.and{}, Ma.Shr(G.V(G.Late.var()), 1), Ma.Ne(G.V(Ma.Left()), G.K(0)), us, vs, Nil{}, v, a, Me.Bit(b), x,
      T.ev.op(Sh.Bin.shr{}, G.V(G.Late.var()), G.K(1), us, vs, Nil{}, v, q, 1, a, hq, {==}, shr1(q)), T.ev.op(Sh.Bin.ne{}, G.V(Ma.Left()), G.K(0), us, vs, Nil{}, v, k, 0, Me.Bit(b), hk, {==}, {==}), {==})), not.both(b, a, no),
    Equal.trans(R.End(), R.Then(Me.Code.run(Ways(), 0, 0, 0, Le.Puts(us, vs), v), Ma.End(), 0, 0), Me.Code.run(Ways(), 0, 0, 0, Le.Puts(us, vs), v), Some{Me.St{ds, u}}, Jp.nothing(Me.Code.run(Ways(), 0, 0, 0, Le.Puts(us, vs), v), 0, 0), run))

def frame.at(b1: Bool, +b2: Bool, +us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +c: U32, +xl: U32, +l: U32, +h: U32, +g: U32, +q: U32, +k: U32, +ds: List<&2, U32>, +u: Mm.Buffers, +r: Le.Room(vs), +ok: Le.Yes(Le.Sets.ok(us)), +hq: {Le.Look(us, vs, G.Late.var()) == Some{q} : Maybe<&2, U32>}, +hk: {Le.Look(us, vs, Ma.Left()) == Some{k} : Maybe<&2, U32>}, +hc: {Le.Look(us, vs, Ma.Code()) == Some{c} : Maybe<&2, U32>}, +hx: {Le.Look(us, vs, Ma.XL()) == Some{xl} : Maybe<&2, U32>}, +hl: {Le.Look(us, vs, G.KL()) == Some{l} : Maybe<&2, U32>}, +asks: T.Ev(G.IsFrame(G.V(G.KH())), us, vs, Nil{}, v, Me.Bit(J.Jump.is_frame(h))), +e1: {J.Jump.is_frame(h) == b1 : Bool}, +e2: {Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl)) == b2 : Bool},
  rd: Gc.Alt({b1 == False{} : Bool}, Gc.And({Me.Read(v, 1, U32.shrn(l, 2n)) == Some{g} : Maybe<&2, U32>}, {J.Jump.learns(q, k) == False{} : Bool})), run: J.Runs(J.Way.code(Bool.pick(J.Way, b1, Way.two(b2), J.Way.none{})), Le.Puts(us, vs), v, ds, u)) -> J.Runs(Goes(), Le.Puts(us, vs), v, ds, u):
  match b1 rd run:
    case False{} _ run0:
      Equal.trans(R.End(), Me.Code.run(Goes(), 0, 0, 0, Le.Puts(us, vs), v), Some{Me.St{Le.Puts(us, vs), v}}, Some{Me.St{ds, u}},
        T.go.no(G.IsFrame(G.V(G.KH())), Framed(), us, vs, Nil{}, v, Me.Bit(J.Jump.is_frame(h)), r, ok, Unit{}, asks, Wo.bit.no(J.Jump.is_frame(h), e1)), run0)
    case True{} Inl{e} _:
      K.ft(J.Runs(Goes(), Le.Puts(us, vs), v, ds, u), e)
    case True{} Inr{Tuple{x, +no}} run0:
      T.go.yes(G.IsFrame(G.V(G.KH())), Framed(), us, vs, Nil{}, v, Me.Bit(J.Jump.is_frame(h)), Some{Me.St{ds, u}}, r, ok, Unit{}, asks, Wo.bit.yes(J.Jump.is_frame(h), e1),
        framed(us, vs, v, q, k, ds, u, r, ok, hq, hk, no, way(b2, us, vs, v, c, xl, l, h, g, ds, u, r, ok, comes(us, vs, v, c, xl, l, g, hc, hx, hl, x), e2, run0)))

def frame(b1: Bool, b2: Bool, +us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +c: U32, +xl: U32, +l: U32, +h: U32, +g: U32, +q: U32, +k: U32, +ds: List<&2, U32>, +u: Mm.Buffers, +r: Le.Room(vs), +ok: Le.Yes(Le.Sets.ok(us)),
  +hq: {Le.Look(us, vs, G.Late.var()) == Some{q} : Maybe<&2, U32>}, +hk: {Le.Look(us, vs, Ma.Left()) == Some{k} : Maybe<&2, U32>}, +hc: {Le.Look(us, vs, Ma.Code()) == Some{c} : Maybe<&2, U32>}, +hx: {Le.Look(us, vs, Ma.XL()) == Some{xl} : Maybe<&2, U32>}, +hl: {Le.Look(us, vs, G.KL()) == Some{l} : Maybe<&2, U32>}, +hh: {Le.Look(us, vs, G.KH()) == Some{h} : Maybe<&2, U32>},
  +e1: {J.Jump.is_frame(h) == b1 : Bool}, +e2: {Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl)) == b2 : Bool}, rd: Gc.Alt({b1 == False{} : Bool}, Gc.And({Me.Read(v, 1, U32.shrn(l, 2n)) == Some{g} : Maybe<&2, U32>}, {J.Jump.learns(q, k) == False{} : Bool})),
  run: J.Runs(J.Way.code(Bool.pick(J.Way, b1, Way.two(b2), J.Way.none{})), Le.Puts(us, vs), v, ds, u)) -> J.Runs(Goes(), Le.Puts(us, vs), v, ds, u):
  +asks = {T.ev.op(Sh.Bin.eq{}, Ma.Shr(G.V(G.KH()), 7), G.K(Wt.Kind.frame()), us, vs, Nil{}, v, U32.shrn(h, 7n), Wt.Kind.frame(), Me.Bit(J.Jump.is_frame(h)), T.ev.op(Sh.Bin.shr{}, G.V(G.KH()), G.K(7), us, vs, Nil{}, v, h, 7, U32.shrn(h, 7n), hh, {==}, T.shr7(h)), {==}, {==}) :
    T.Ev(G.IsFrame(G.V(G.KH())), us, vs, Nil{}, v, Me.Bit(J.Jump.is_frame(h)))}
  frame.at(b1, b2, us, vs, v, c, xl, l, h, g, q, k, ds, u, r, ok, hq, hk, hc, hx, hl, asks, e1, e2, rd, run)

# The law
# -------

def zero.and(x: U32) -> {U32.is_ne(U32.and(0, x), 0) == False{} : Bool}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def three(a: Bool, b: Bool, +o: U32, h: {Bool.and(a, b) == False{} : Bool}) -> {U32.is_ne(U32.and(Me.Bit(a), U32.and(o, Me.Bit(b))), 0) == False{} : Bool}:
  match a b:
    case True{} True{}:
      K.ft({U32.is_ne(U32.and(1, U32.and(o, 1)), 0) == False{} : Bool}, h)
    case True{} False{}:
      %Equal.sym(U32, U32.and(o, 0), 0, none(o)) : {U32.is_ne(U32.and(1, _), 0) == False{} : Bool}
      {==}
    case False{} +b0:
      zero.and(U32.and(o, Me.Bit(b0)))

def ends(+us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +c: U32, +l: U32, +o: U32, +r: Le.Room(vs), +ok: Le.Yes(Le.Sets.ok(us)), +hc: {Le.Look(us, vs, Ma.Code()) == Some{c} : Maybe<&2, U32>}, +ho: {Le.Look(us, vs, G.On()) == Some{o} : Maybe<&2, U32>}, +hl: {Le.Look(us, vs, G.KL()) == Some{l} : Maybe<&2, U32>}, +e: {Bool.and(J.Jump.is_goto(c), U32.is_eq(l, G.Bottom.bytes())) == False{} : Bool}) ->
  J.Runs(Ends(), Le.Puts(us, vs), v, Le.Puts(us, vs), v):
  +b = U32.is_eq(l, G.Bottom.bytes())
  +x = U32.and(Me.Bit(J.Jump.is_goto(c)), U32.and(o, Me.Bit(b)))
  T.go.no(Ma.And(To(), Ma.And(G.V(G.On()), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes())))), G.When(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()),
    G.Seq(G.When(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.off())), G.Mode.put(G.Mode.none(), Ma.End())), G.When(Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)), Ma.Let(G.Wish(), G.K(2), Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Join(), G.K(0), G.Tops())))))), us, vs, Nil{}, v, x, r, ok, Unit{},
    T.ev.op(Sh.Bin.and{}, To(), Ma.And(G.V(G.On()), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes()))), us, vs, Nil{}, v, Me.Bit(J.Jump.is_goto(c)), U32.and(o, Me.Bit(b)), x, goes.to(us, vs, v, c, hc),
      T.ev.op(Sh.Bin.and{}, G.V(G.On()), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes())), us, vs, Nil{}, v, o, Me.Bit(b), U32.and(o, Me.Bit(b)), ho, T.ev.op(Sh.Bin.eq{}, G.V(G.KL()), G.K(G.Bottom.bytes()), us, vs, Nil{}, v, l, G.Bottom.bytes(), Me.Bit(b), hl, {==}, {==}), {==}), {==}),
    three(J.Jump.is_goto(c), b, o, e))

def whole(+vs: List<&2, U32>, +v: Mm.Buffers, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +q: U32, +k: U32, +ds: List<&2, U32>, +u: Mm.Buffers, +es: List<&2, U32>, +w: Mm.Buffers, +r: Le.Room(vs), +e1920: {Bool.and(J.Jump.is_goto(c), U32.is_eq(xh, 1920)) == False{} : Bool},
  +e16: {Bool.and(J.Jump.is_goto(c), U32.is_eq(J.Jump.word(c, xl, yl), G.Bottom.bytes())) == False{} : Bool},
  +mid: J.Runs(Goes(), Le.Puts(Xs(c, xl, xh, yl, yh, d), Le.Puts(Us0(vs, c, xl, xh, yl, yh, d, q, k), vs)), v, ds, u), +tail: J.Runs(G.When(Lates(), G.Late()), ds, u, es, w)) -> J.Runs(G.Before(), Le.Puts(Us0(vs, c, xl, xh, yl, yh, d, q, k), vs), v, es, w):
  +l = J.Jump.word(c, xl, yl)
  +h = J.Jump.word(c, xh, yh)
  +one = U32.is_eq(U32.and(c, 127), Ma.Op.number(Ma.Op.jump_one{}))
  +to = J.Jump.is_goto(c)
  +kf = Bool.pick(U32, to, xl, d)
  +go = U32.or(J.Bit(to), U32.shrn(c, 7n))
  +fin = {Some{Me.St{es, w}} : R.End()}
  +u0 = {Us0(vs, c, xl, xh, yl, yh, d, q, k) : Le.Sets()}
  +u1 = {Con{Le.Known{G.KL(), l}, u0} : Le.Sets()}
  +u2 = {Con{Le.Known{G.KH(), h}, u1} : Le.Sets()}
  +u3 = {Con{Le.Known{G.KF(), kf}, u2} : Le.Sets()}
  +u4 = {Con{Le.Known{G.Goes(), go}, u3} : Le.Sets()}
  +ws = {Le.Puts(u4, vs) : List<&2, U32>}
  +c5 = {Sh.Code.if{First(), Ma.Let(G.Goes(), G.K(0), G.Collected()), Rest(), Ma.End()} : Sh.Code}
  +c4 = {Ma.Let(G.Goes(), Ma.Join(To(), Ma.Shr(G.V(Ma.Code()), 7)), c5) : Sh.Code}
  +c3 = {Ma.Let(G.KF(), G.Pick(To(), Ma.X(), G.V(Ma.PD())), c4) : Sh.Code}
  +c2 = {Ma.Let(G.KH(), G.Pick(One(), Ma.XH(), Ma.YH()), c3) : Sh.Code}
  +f = Bool.and(to, U32.is_eq(xh, 1920))
  T.go.set(G.KL(), G.Pick(One(), Ma.X(), Ma.Y()), c2, u0, vs, Nil{}, v, l, fin, r, {==}, Unit{}, picked(one, xl, yl),
  T.go.set(G.KH(), G.Pick(One(), Ma.XH(), Ma.YH()), c3, u1, vs, Nil{}, v, h, fin, r, {==}, Unit{}, picked(one, xh, yh),
  T.go.set(G.KF(), G.Pick(To(), Ma.X(), G.V(Ma.PD())), c4, u2, vs, Nil{}, v, kf, fin, r, {==}, Unit{}, picked(to, xl, d),
  T.go.set(G.Goes(), Ma.Join(To(), Ma.Shr(G.V(Ma.Code()), 7)), c5, u3, vs, Nil{}, v, go, fin, r, {==}, Unit{},
    T.ev.op(Sh.Bin.or{}, To(), Ma.Shr(G.V(Ma.Code()), 7), u3, vs, Nil{}, v, Me.Bit(to), U32.shrn(c, 7n), go, goes.to(u3, vs, v, c, {==}), T.ev.op(Sh.Bin.shr{}, G.V(Ma.Code()), G.K(7), u3, vs, Nil{}, v, c, 7, U32.shrn(c, 7n), {==}, {==}, T.shr7(c)), {==}),
  R.if.no(o => {o == fin : R.End()}, First(), Ma.Let(G.Goes(), G.K(0), G.Collected()), Rest(), Ma.End(), 0, 0, ws, v, Me.Bit(f),
    T.ev.is(First(), u4, vs, Nil{}, v, Me.Bit(f), r, {==}, Unit{}, T.ev.op(Sh.Bin.and{}, To(), Ma.Eq(Ma.XH(), G.K(1920)), u4, vs, Nil{}, v, Me.Bit(to), Me.Bit(U32.is_eq(xh, 1920)), Me.Bit(f), goes.to(u4, vs, v, c, {==}), {==}, Nr.both(to, U32.is_eq(xh, 1920)))), Wo.bit.no(f, e1920),
  Equal.trans(R.End(), R.Then(Me.Code.run(Rest(), 0, 0, 0, ws, v), Ma.End(), 0, 0), Me.Code.run(Rest(), 0, 0, 0, ws, v), fin, Jp.nothing(Me.Code.run(Rest(), 0, 0, 0, ws, v), 0, 0),
  Equal.trans(R.End(), Me.Code.run(Rest(), 0, 0, 0, ws, v), Me.Code.run(G.Seq(Goes(), G.When(Lates(), G.Late())), 0, 0, 0, ws, v), fin,
    Le.seq(Ends(), G.Seq(Goes(), G.When(Lates(), G.Late())), 0, ws, v, ws, v, ends(u4, vs, v, c, l, T.D(vs, G.On()), r, {==}, {==}, {==}, {==}, e16)),
  Equal.trans(R.End(), Me.Code.run(G.Seq(Goes(), G.When(Lates(), G.Late())), 0, 0, 0, ws, v), Me.Code.run(G.When(Lates(), G.Late()), 0, 0, 0, ds, u), fin,
    Le.seq(Goes(), G.When(Lates(), G.Late()), 0, ws, v, ds, u, mid),
    tail))))))))

def Us4(+vs: List<&2, U32>, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +q: U32, +k: U32) -> Le.Sets():
  Con{Le.Known{G.Goes(), U32.or(J.Bit(J.Jump.is_goto(c)), U32.shrn(c, 7n))}, Con{Le.Known{G.KF(), Bool.pick(U32, J.Jump.is_goto(c), xl, d)}, Con{Le.Known{G.KH(), J.Jump.word(c, xh, yh)}, Con{Le.Known{G.KL(), J.Jump.word(c, xl, yl)}, Us0(vs, c, xl, xh, yl, yh, d, q, k)}}}}

# with the way of the jump, and any end
def ways(+vs: List<&2, U32>, +v: Mm.Buffers, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +g: U32, +q: U32, +k: U32, +ds: List<&2, U32>, +u: Mm.Buffers, +es: List<&2, U32>, +w: Mm.Buffers, +r: Le.Room(vs), +e1920: {Bool.and(J.Jump.is_goto(c), U32.is_eq(xh, 1920)) == False{} : Bool},
  +e16: {Bool.and(J.Jump.is_goto(c), U32.is_eq(J.Jump.word(c, xl, yl), G.Bottom.bytes())) == False{} : Bool}, +rd: Gc.Alt({J.Jump.is_frame(J.Jump.word(c, xh, yh)) == False{} : Bool}, Gc.And({Me.Read(v, 1, U32.shrn(J.Jump.word(c, xl, yl), 2n)) == Some{g} : Maybe<&2, U32>}, {J.Jump.learns(q, k) == False{} : Bool})),
  +run: J.Runs(J.Way.code(J.Jump.way(c, xl, J.Jump.word(c, xh, yh), g)), Le.Puts(Xs(c, xl, xh, yl, yh, d), Le.Puts(Us0(vs, c, xl, xh, yl, yh, d, q, k), vs)), v, ds, u), +tail: J.Runs(G.When(Lates(), G.Late()), ds, u, es, w)) -> J.Runs(G.Before(), Le.Puts(Us0(vs, c, xl, xh, yl, yh, d, q, k), vs), v, es, w):
  +l = J.Jump.word(c, xl, yl)
  +h = J.Jump.word(c, xh, yh)
  whole(vs, v, c, xl, xh, yl, yh, d, q, k, ds, u, es, w, r, e1920, e16,
    frame(J.Jump.is_frame(h), Bool.and(J.Jump.is_goto(c), U32.is_eq(g, xl)), Us4(vs, c, xl, xh, yl, yh, d, q, k), vs, v, c, xl, l, h, g, q, k, ds, u, r, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, rd, run), tail)

# LEMMA
def before.law() -> J.Before.law():
  +vs => +v => +c => +xl => +xh => +yl => +yh => +d => +g => +q => +k => +long => +hc => +hx => +hxh => +hy => +hyh => +hd => +hq => +hk => +e1920 => +e16 => +rd =>
    +r = T.room(vs, long)
    +l = J.Jump.word(c, xl, yl)
    +h = J.Jump.word(c, xh, yh)
    +us = {Us0(vs, c, xl, xh, yl, yh, d, q, k) : Le.Sets()}
    +X = {Xs(c, xl, xh, yl, yh, d) : Le.Sets()}
    +self = Le.selfs(us, vs, (hc, (hx, (hxh, (hy, (hyh, (hd, (T.held(vs, G.On(), r, {==}), (hq, (hk, Unit{}))))))))))
    (Le.Puts(X, vs), ((X, ({==}, ({==}, {==}))), (Le.knows(X, vs, G.KL(), l, r, {==}, {==}), (Le.knows(X, vs, G.KH(), h, r, {==}, {==}), (Le.knows(X, vs, G.KF(), Bool.pick(U32, J.Jump.is_goto(c), xl, d), r, {==}, {==}), (Le.knows(X, vs, G.Goes(), U32.or(J.Bit(J.Jump.is_goto(c)), U32.shrn(c, 7n)), r, {==}, {==}),
      +ds => +u => +run => +p => +hl => +hp => (%self : J.Runs(G.Before(), _, v, ds, u);
        ways(vs, v, c, xl, xh, yl, yh, d, g, q, k, ds, u, ds, u, r, e1920, e16, rd, (%Equal.sym(List<&2, U32>, Le.Puts(us, vs), vs, self) : J.Runs(J.Way.code(J.Jump.way(c, xl, h, g)), Le.Puts(X, _), v, ds, u); run), late(ds, u, T.room.run(J.Way.code(J.Jump.way(c, xl, h, g)), Le.Puts(X, vs), v, ds, u, run, Equal.trans(Nat, List.length(&2, U32, Le.Puts(X, vs)), List.length(&2, U32, vs), Nat.add(U32.to_nat(G.Vars()), 2n), T.puts.len(X, vs), long)), p, hl, hp)))))))))

# A late result
# -------------

def lates.if(b: Bool, +ds: List<&2, U32>, +u: Mm.Buffers, +es: List<&2, U32>, +w: Mm.Buffers, +x: U32, h: R.Is(Lates(), ds, u, x), +e: {U32.is_ne(x, 0) == b : Bool}, run: J.Runs(J.Late.code(b), ds, u, es, w)) -> J.Runs(G.When(Lates(), G.Late()), ds, u, es, w):
  match b run:
    case True{} run0:
      R.if.yes(o => {o == Some{Me.St{es, w}} : R.End()}, Lates(), G.Late(), Ma.End(), Ma.End(), 0, 0, ds, u, x, h, e,
        Equal.trans(R.End(), R.Then(Me.Code.run(G.Late(), 0, 0, 0, ds, u), Ma.End(), 0, 0), Me.Code.run(G.Late(), 0, 0, 0, ds, u), Some{Me.St{es, w}}, Jp.nothing(Me.Code.run(G.Late(), 0, 0, 0, ds, u), 0, 0), run0))
    case False{} run0:
      R.if.no(o => {o == Some{Me.St{es, w}} : R.End()}, Lates(), G.Late(), Ma.End(), Ma.End(), 0, 0, ds, u, x, h, e, run0)

def lates(+ds: List<&2, U32>, +u: Mm.Buffers, +es: List<&2, U32>, +w: Mm.Buffers, +g: U32, +t: U32, +f: U32, +p: U32, hg: S.Vars.has(ds, G.Goes(), g), ht: S.Vars.has(ds, G.Taken(), t), hf: S.Vars.has(ds, G.Fail(), f), hp: S.Vars.has(ds, G.Late.var(), p), run: J.Runs(J.Late.code(J.Jump.lates(g, t, f, p)), ds, u, es, w)) -> J.Runs(G.When(Lates(), G.Late()), ds, u, es, w):
  +a = U32.or(t, f)
  +o = U32.and(p, 1)
  +b = J.Bit(U32.is_lt(a, o))
  lates.if(J.Jump.lates(g, t, f, p), ds, u, es, w, U32.and(g, b),
    R.bin(Sh.Bin.and{}, G.V(G.Goes()), Ma.Lt(G.Changed(), Ma.And(G.V(G.Late.var()), G.K(1))), ds, u, g, b, U32.and(g, b), hg,
      R.bin(Sh.Bin.lt{}, G.Changed(), Ma.And(G.V(G.Late.var()), G.K(1)), ds, u, a, o, b, R.bin(Sh.Bin.or{}, G.V(G.Taken()), G.V(G.Fail()), ds, u, t, f, a, ht, hf, {==}), R.bin(Sh.Bin.and{}, G.V(G.Late.var()), G.K(1), ds, u, p, 1, o, hp, {==}, {==}), {==}), {==}), {==}, run)

# LEMMA
def before.lates.law() -> J.Before.lates.law():
  +vs => +v => +c => +xl => +xh => +yl => +yh => +d => +g => +q => +k => +long => +hc => +hx => +hxh => +hy => +hyh => +hd => +hq => +hk => +e1920 => +e16 => +rd =>
    +r = T.room(vs, long)
    +l = J.Jump.word(c, xl, yl)
    +h = J.Jump.word(c, xh, yh)
    +us = {Us0(vs, c, xl, xh, yl, yh, d, q, k) : Le.Sets()}
    +self = Le.selfs(us, vs, (hc, (hx, (hxh, (hy, (hyh, (hd, (T.held(vs, G.On(), r, {==}), (hq, (hk, Unit{}))))))))))
    +X = {Xs(c, xl, xh, yl, yh, d) : Le.Sets()}
    (Le.Puts(X, vs), ((X, ({==}, ({==}, {==}))), (Le.knows(X, vs, G.KL(), l, r, {==}, {==}), (Le.knows(X, vs, G.KH(), h, r, {==}, {==}), (Le.knows(X, vs, G.KF(), Bool.pick(U32, J.Jump.is_goto(c), xl, d), r, {==}, {==}), (Le.knows(X, vs, G.Goes(), U32.or(J.Bit(J.Jump.is_goto(c)), U32.shrn(c, 7n)), r, {==}, {==}),
      +ds => +u => +run => +gs => +t => +f => +p => +hg => +ht => +hf => +hp => +es => +w => +end => (%self : J.Runs(G.Before(), _, v, es, w);
        ways(vs, v, c, xl, xh, yl, yh, d, g, q, k, ds, u, es, w, r, e1920, e16, rd, (%Equal.sym(List<&2, U32>, Le.Puts(us, vs), vs, self) : J.Runs(J.Way.code(J.Jump.way(c, xl, h, g)), Le.Puts(X, _), v, ds, u); run), lates(ds, u, es, w, gs, t, f, p, hg, ht, hf, hp, end)))))))))

# The walk begins
# ---------------

def Zs(+l: U32, +h: U32, +p: U32, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32) -> Le.Sets():
  Con{Le.Known{G.Taken(), 1}, Con{Le.Known{Ma.Many.var(), 0}, Con{Le.Known{Ma.Next(), p}, Con{Le.Known{G.Stage(), 12}, Con{Le.Known{G.Ent(), 0}, Con{Le.Known{G.J(), 0}, Con{Le.Known{G.KF(), 0}, Con{Le.Known{G.CH(), h}, Con{Le.Known{G.CL(), l}, Con{Le.Known{G.Late.var(), 0}, Xs(c, xl, xh, yl, yh, d)}}}}}}}}}}

def has.one(+b: Bool, +e: {b == True{} : Bool}) -> {U32.is_ne(U32.and(1, Me.Bit(b)), 0) == True{} : Bool}:
  %Equal.sym(Bool, b, True{}, e) : {U32.is_ne(U32.and(1, Me.Bit(_)), 0) == True{} : Bool}
  {==}

def begins(+vs: List<&2, U32>, +v: Mm.Buffers, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +k: U32, +p: U32, +l: U32, +h: U32, +r: Le.Room(vs), +el: {J.Jump.word(c, xl, yl) == l : U32}, +eh: {J.Jump.word(c, xh, yh) == h : U32}, +hp: S.Vars.has(vs, Ma.Pc(), p), +ef: {J.Jump.is_frame(h) == True{} : Bool}, +ek: {U32.is_ne(k, 0) == True{} : Bool}) ->
  J.Runs(Goes(), Le.Puts(Xs(c, xl, xh, yl, yh, d), Le.Puts(Us0(vs, c, xl, xh, yl, yh, d, 2, k), vs)), v, Le.Puts(Zs(l, h, p, c, xl, xh, yl, yh, d), Le.Puts(Us0(vs, c, xl, xh, yl, yh, d, 2, k), vs)), v):
  +us = {Us4(vs, c, xl, xh, yl, yh, d, 2, k) : Le.Sets()}
  +fin = {Some{Me.St{Le.Puts(Zs(l, h, p, c, xl, xh, yl, yh, d), Le.Puts(Us0(vs, c, xl, xh, yl, yh, d, 2, k), vs)), v}} : R.End()}
  +hl = {Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, J.Jump.word(c, xl, yl), l, el) : {Le.Look(us, vs, G.KL()) == Some{l} : Maybe<&2, U32>}}
  +hh = {Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, J.Jump.word(c, xh, yh), h, eh) : {Le.Look(us, vs, G.KH()) == Some{h} : Maybe<&2, U32>}}
  +x = U32.and(1, Me.Bit(U32.is_ne(k, 0)))
  +asks = {T.ev.op(Sh.Bin.eq{}, Ma.Shr(G.V(G.KH()), 7), G.K(Wt.Kind.frame()), us, vs, Nil{}, v, U32.shrn(h, 7n), Wt.Kind.frame(), Me.Bit(J.Jump.is_frame(h)), T.ev.op(Sh.Bin.shr{}, G.V(G.KH()), G.K(7), us, vs, Nil{}, v, h, 7, U32.shrn(h, 7n), hh, {==}, T.shr7(h)), {==}, {==}) :
    T.Ev(G.IsFrame(G.V(G.KH())), us, vs, Nil{}, v, Me.Bit(J.Jump.is_frame(h)))}
  +s1 = {Con{Le.Known{G.Late.var(), 0}, us} : Le.Sets()}
  +s2 = {Con{Le.Known{G.CL(), l}, s1} : Le.Sets()}
  +s3 = {Con{Le.Known{G.CH(), h}, s2} : Le.Sets()}
  +s4 = {Con{Le.Known{G.KF(), 0}, s3} : Le.Sets()}
  +s5 = {Con{Le.Known{G.J(), 0}, s4} : Le.Sets()}
  +s6 = {Con{Le.Known{G.Ent(), 0}, s5} : Le.Sets()}
  +s7 = {Con{Le.Known{G.Stage(), 12}, s6} : Le.Sets()}
  +s8 = {Con{Le.Known{Ma.Next(), p}, s7} : Le.Sets()}
  +s9 = {Con{Le.Known{Ma.Many.var(), 0}, s8} : Le.Sets()}
  +d9 = {Ma.Let(G.Taken(), G.K(1), Ma.End()) : Sh.Code}
  +d8 = {Ma.Let(Ma.Many.var(), G.K(0), d9) : Sh.Code}
  +d7 = {Ma.Let(Ma.Next(), G.V(Ma.Pc()), d8) : Sh.Code}
  +d6 = {Ma.Let(G.Stage(), G.K(12), d7) : Sh.Code}
  +d5 = {Ma.Let(G.Ent(), G.K(0), d6) : Sh.Code}
  +d4 = {Ma.Let(G.J(), G.K(0), d5) : Sh.Code}
  +d3 = {Ma.Let(G.KF(), G.K(0), d4) : Sh.Code}
  +d2 = {Ma.Let(G.CH(), G.V(G.KH()), d3) : Sh.Code}
  +d1 = {Ma.Let(G.CL(), G.V(G.KL()), d2) : Sh.Code}
  T.go.yes(G.IsFrame(G.V(G.KH())), Framed(), us, vs, Nil{}, v, Me.Bit(J.Jump.is_frame(h)), fin, r, {==}, Unit{}, asks, Wo.bit.yes(J.Jump.is_frame(h), ef),
    R.if.yes(o => {o == fin : R.End()}, Learns(), G.Learn(), Ways(), Ma.End(), 0, 0, Le.Puts(us, vs), v, x,
      T.ev.is(Learns(), us, vs, Nil{}, v, x, r, {==}, Unit{}, T.ev.op(Sh.Bin.and{}, Ma.Shr(G.V(G.Late.var()), 1), Ma.Ne(G.V(Ma.Left()), G.K(0)), us, vs, Nil{}, v, 1, Me.Bit(U32.is_ne(k, 0)), x, {==}, T.ev.op(Sh.Bin.ne{}, G.V(Ma.Left()), G.K(0), us, vs, Nil{}, v, k, 0, Me.Bit(U32.is_ne(k, 0)), {==}, {==}, {==}), {==})), has.one(U32.is_ne(k, 0), ek),
      Equal.trans(R.End(), R.Then(Me.Code.run(G.Learn(), 0, 0, 0, Le.Puts(us, vs), v), Ma.End(), 0, 0), Me.Code.run(G.Learn(), 0, 0, 0, Le.Puts(us, vs), v), fin, Jp.nothing(Me.Code.run(G.Learn(), 0, 0, 0, Le.Puts(us, vs), v), 0, 0),
        T.go.set(G.Late.var(), G.K(0), d1, us, vs, Nil{}, v, 0, fin, r, {==}, Unit{}, {==},
        T.go.set(G.CL(), G.V(G.KL()), d2, s1, vs, Nil{}, v, l, fin, r, {==}, Unit{}, hl,
        T.go.set(G.CH(), G.V(G.KH()), d3, s2, vs, Nil{}, v, h, fin, r, {==}, Unit{}, hh,
        T.go.set(G.KF(), G.K(0), d4, s3, vs, Nil{}, v, 0, fin, r, {==}, Unit{}, {==},
        T.go.set(G.J(), G.K(0), d5, s4, vs, Nil{}, v, 0, fin, r, {==}, Unit{}, {==},
        T.go.set(G.Ent(), G.K(0), d6, s5, vs, Nil{}, v, 0, fin, r, {==}, Unit{}, {==},
        T.go.set(G.Stage(), G.K(12), d7, s6, vs, Nil{}, v, 12, fin, r, {==}, Unit{}, {==},
        T.go.set(Ma.Next(), G.V(Ma.Pc()), d8, s7, vs, Nil{}, v, p, fin, r, {==}, Unit{}, hp,
        T.go.set(Ma.Many.var(), G.K(0), d9, s8, vs, Nil{}, v, 0, fin, r, {==}, Unit{}, {==},
        T.go.set(G.Taken(), G.K(1), Ma.End(), s9, vs, Nil{}, v, 1, fin, r, {==}, Unit{}, {==}, {==})))))))))))))

# LEMMA
def before.learns.law() -> J.Before.learns.law():
  +vs => +v => +c => +xl => +xh => +yl => +yh => +d => +k => +p => +long => +hc => +hx => +hxh => +hy => +hyh => +hd => +hq => +hk => +e1920 => +e16 => +hp => +ef => +ek =>
    +r = T.room(vs, long)
    +l = J.Jump.word(c, xl, yl)
    +h = J.Jump.word(c, xh, yh)
    +us = {Us0(vs, c, xl, xh, yl, yh, d, 2, k) : Le.Sets()}
    +self = Le.selfs(us, vs, (hc, (hx, (hxh, (hy, (hyh, (hd, (T.held(vs, G.On(), r, {==}), (hq, (hk, Unit{}))))))))))
    +Z = {Zs(l, h, p, c, xl, xh, yl, yh, d) : Le.Sets()}
    +ws = {Le.Puts(Z, vs) : List<&2, U32>}
    +run = {begins(vs, v, c, xl, xh, yl, yh, d, k, p, l, h, r, {==}, {==}, hp, ef, ek) : J.Runs(Goes(), Le.Puts(Xs(c, xl, xh, yl, yh, d), Le.Puts(us, vs)), v, Le.Puts(Z, Le.Puts(us, vs)), v)}
    (ws, ((%self : J.Runs(G.Before(), _, v, ws, v);
        whole(vs, v, c, xl, xh, yl, yh, d, 2, k, ws, v, ws, v, r, e1920, e16, (%self : J.Runs(Goes(), Le.Puts(Xs(c, xl, xh, yl, yh, d), Le.Puts(us, vs)), v, Le.Puts(Z, _), v); run), late(ws, v, Le.room.puts(Z, vs, r), 0, Le.knows(Z, vs, G.Late.var(), 0, r, {==}, {==}), {==}))),
      ((Z, ({==}, ({==}, {==}))), (Le.knows(Z, vs, G.KL(), l, r, {==}, {==}), (Le.knows(Z, vs, G.KH(), h, r, {==}, {==}), (Le.knows(Z, vs, G.CL(), l, r, {==}, {==}), (Le.knows(Z, vs, G.CH(), h, r, {==}, {==}), (Le.knows(Z, vs, G.KF(), 0, r, {==}, {==}), (Le.knows(Z, vs, G.J(), 0, r, {==}, {==}), (Le.knows(Z, vs, G.Ent(), 0, r, {==}, {==}),
        (Le.knows(Z, vs, G.Late.var(), 0, r, {==}, {==}), (Le.knows(Z, vs, G.Stage(), 12, r, {==}, {==}), (Le.knows(Z, vs, Ma.Next(), p, r, {==}, {==}), (Le.knows(Z, vs, Ma.Many.var(), 0, r, {==}, {==}), Le.knows(Z, vs, G.Taken(), 1, r, {==}, {==})))))))))))))))
