# A jump that Before leaves alone
# ===============================
#
# The first lane alone, before its first call: a jump at the depth 1 whose last word is no frame goes through Before of ../../Machine/group.bend when the late value is 2, or when the word is the one that the lane watches, or the bottom frame as a number.
# LEMMA before: then Before sets four variables of its own, and writes nothing. No checkpoint is there, and the mode is not off.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/lets.bend as Le
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T
import ./lanes_note_run.bend as Nr
import ./lanes_before.bend as Be
import ./lanes_bottom.bend as Bm

def Vs() -> Data:
  List<&2, U32>

def Ks0(+c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +two: Nat, +m: U32, +q: U32, +k: U32) -> Le.Sets():
  [Le.Known{Ma.Code(), c}, Le.Known{Ma.XL(), xl}, Le.Known{Ma.XHi(), xh}, Le.Known{Ma.YL(), yl}, Le.Known{Ma.YHi(), yh}, Le.Known{Ma.PD(), d}, Le.Known{G.On(), 1}, Le.Known{G.Mode(), m}, Le.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, Le.Known{G.Late.var(), q}, Le.Known{Ma.Left(), k}]

# what Before sets
def Xs(+c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32) -> Le.Sets():
  Be.Xs(c, xl, xh, yl, yh, d)

def Ks4(+c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +two: Nat, +m: U32, +q: U32, +k: U32) -> Le.Sets():
  List.append(&2, Le.Known, Be.Xs(c, xl, xh, yl, yh, d), Ks0(c, xl, xh, yl, yh, d, two, m, q, k))

# The first question: whether this is the end of a turn
# -----------------------------------------------------

def both.one(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {U32.is_ne(U32.and(Me.Bit(a), U32.and(1, Me.Bit(b))), 0) == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      K.ff({U32.is_ne(U32.and(Me.Bit(True{}), U32.and(1, Me.Bit(False{}))), 0) == True{} : Bool}, h)
    case False{} +b0:
      K.ff({U32.is_ne(U32.and(Me.Bit(False{}), U32.and(1, Me.Bit(b0))), 0) == True{} : Bool}, h)

def asks(+c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +two: Nat, +m: U32, +q: U32, +k: U32, +vs: Vs(), +v: Mm.Buffers) ->
  T.Ev(Ma.And(Be.To(), Ma.And(G.V(G.On()), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes())))), Ks4(c, xl, xh, yl, yh, d, two, m, q, k), vs, Nil{}, v, U32.and(Me.Bit(J.Jump.is_goto(c)), U32.and(1, Me.Bit(U32.is_eq(J.Jump.word(c, xl, yl), G.Bottom.bytes()))))):
  +us = {Ks4(c, xl, xh, yl, yh, d, two, m, q, k) : Le.Sets()}
  +l = J.Jump.word(c, xl, yl)
  +b = U32.is_eq(l, G.Bottom.bytes())
  T.ev.op(Sh.Bin.and{}, Be.To(), Ma.And(G.V(G.On()), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes()))), us, vs, Nil{}, v, Me.Bit(J.Jump.is_goto(c)), U32.and(1, Me.Bit(b)), U32.and(Me.Bit(J.Jump.is_goto(c)), U32.and(1, Me.Bit(b))), Be.goes.to(us, vs, v, c, {==}),
    T.ev.op(Sh.Bin.and{}, G.V(G.On()), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes())), us, vs, Nil{}, v, 1, Me.Bit(b), U32.and(1, Me.Bit(b)), {==}, T.ev.op(Sh.Bin.eq{}, G.V(G.KL()), G.K(G.Bottom.bytes()), us, vs, Nil{}, v, l, G.Bottom.bytes(), Me.Bit(b), {==}, {==}, {==}), {==}), {==})

# no mode to change, and no checkpoint
def inner(+c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +two: Nat, +m: U32, +q: U32, +k: U32, +vs: Vs(), +v: Mm.Buffers, +r: Le.Room(vs), +em: {U32.is_eq(m, G.Mode.off()) == False{} : Bool}, +no: S.Link.is(v, two, G.At.ground(), 0)) ->
  J.Runs(Bm.Inner(), Le.Puts(Ks4(c, xl, xh, yl, yh, d, two, m, q, k), vs), v, Le.Puts(Ks4(c, xl, xh, yl, yh, d, two, m, q, k), vs), v):
  +us = {Ks4(c, xl, xh, yl, yh, d, two, m, q, k) : Le.Sets()}
  +ws = {Le.Puts(us, vs) : Vs()}
  Equal.trans(R.End(), Me.Code.run(Bm.Inner(), 0, 0, 0, ws, v), Me.Code.run(G.When(Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)), Bm.Wishes()), 0, 0, 0, ws, v), Some{Me.St{ws, v}},
    Le.seq(Bm.Off(), G.When(Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)), Bm.Wishes()), 0, ws, v, ws, v,
      T.go.no(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.off())), G.Mode.put(G.Mode.none(), Ma.End()), us, vs, Nil{}, v, Me.Bit(U32.is_eq(m, G.Mode.off())), r, {==}, Unit{}, T.ev.op(Sh.Bin.eq{}, G.V(G.Mode()), G.K(G.Mode.off()), us, vs, Nil{}, v, m, G.Mode.off(), Me.Bit(U32.is_eq(m, G.Mode.off())), {==}, {==}, {==}), Wo.bit.no(U32.is_eq(m, G.Mode.off()), em))),
    Bm.alone.at(us, vs, v, two, r, {==}, {==}, no))

def ends.in(b: Bool, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +two: Nat, +m: U32, +q: U32, +k: U32, +vs: Vs(), +v: Mm.Buffers, +g: U32, +r: Le.Room(vs), +em: {U32.is_eq(m, G.Mode.off()) == False{} : Bool}, +no: S.Link.is(v, two, G.At.ground(), 0), +rd: {Me.Read(v, 1, Bm.Bottom.word()) == Some{g} : Maybe<&2, U32>}, +e: {U32.is_eq(g, xl) == b : Bool}) ->
  J.Runs(G.When(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), Bm.Inner()), Le.Puts(Ks4(c, xl, xh, yl, yh, d, two, m, q, k), vs), v, Le.Puts(Ks4(c, xl, xh, yl, yh, d, two, m, q, k), vs), v):
  match b:
    case True{}:
      +us = {Ks4(c, xl, xh, yl, yh, d, two, m, q, k) : Le.Sets()}
      T.go.yes(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), Bm.Inner(), us, vs, Nil{}, v, Me.Bit(U32.is_eq(g, xl)), Some{Me.St{Le.Puts(us, vs), v}}, r, {==}, Unit{},
        T.ev.op(Sh.Bin.eq{}, Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X(), us, vs, Nil{}, v, g, xl, Me.Bit(U32.is_eq(g, xl)), T.ev.at(1, G.K(U32.shrn(G.Bottom.bytes(), 2n)), us, vs, Nil{}, v, Bm.Bottom.word(), g, {==}, rd), {==}, {==}), Wo.bit.yes(U32.is_eq(g, xl), e),
        inner(c, xl, xh, yl, yh, d, two, m, q, k, vs, v, r, em, no))
    case False{}:
      +us = {Ks4(c, xl, xh, yl, yh, d, two, m, q, k) : Le.Sets()}
      T.go.no(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), Bm.Inner(), us, vs, Nil{}, v, Me.Bit(U32.is_eq(g, xl)), r, {==}, Unit{},
        T.ev.op(Sh.Bin.eq{}, Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X(), us, vs, Nil{}, v, g, xl, Me.Bit(U32.is_eq(g, xl)), T.ev.at(1, G.K(U32.shrn(G.Bottom.bytes(), 2n)), us, vs, Nil{}, v, Bm.Bottom.word(), g, {==}, rd), {==}, {==}), Wo.bit.no(U32.is_eq(g, xl), e))

def ends(b: Bool, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +two: Nat, +m: U32, +q: U32, +k: U32, +vs: Vs(), +v: Mm.Buffers, +g: U32, +r: Le.Room(vs), +em: {U32.is_eq(m, G.Mode.off()) == False{} : Bool}, +no: S.Link.is(v, two, G.At.ground(), 0), +rd: {Me.Read(v, 1, Bm.Bottom.word()) == Some{g} : Maybe<&2, U32>}, +e: {Bool.and(J.Jump.is_goto(c), U32.is_eq(J.Jump.word(c, xl, yl), G.Bottom.bytes())) == b : Bool}) ->
  J.Runs(Be.Ends(), Le.Puts(Ks4(c, xl, xh, yl, yh, d, two, m, q, k), vs), v, Le.Puts(Ks4(c, xl, xh, yl, yh, d, two, m, q, k), vs), v):
  match b:
    case True{}:
      +us = {Ks4(c, xl, xh, yl, yh, d, two, m, q, k) : Le.Sets()}
      T.go.yes(Ma.And(Be.To(), Ma.And(G.V(G.On()), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes())))), G.When(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), Bm.Inner()), us, vs, Nil{}, v,
        U32.and(Me.Bit(J.Jump.is_goto(c)), U32.and(1, Me.Bit(U32.is_eq(J.Jump.word(c, xl, yl), G.Bottom.bytes())))), Some{Me.St{Le.Puts(us, vs), v}}, r, {==}, Unit{}, asks(c, xl, xh, yl, yh, d, two, m, q, k, vs, v), both.one(J.Jump.is_goto(c), U32.is_eq(J.Jump.word(c, xl, yl), G.Bottom.bytes()), e),
        ends.in(U32.is_eq(g, xl), c, xl, xh, yl, yh, d, two, m, q, k, vs, v, g, r, em, no, rd, {==}))
    case False{}:
      Be.ends(Ks4(c, xl, xh, yl, yh, d, two, m, q, k), vs, v, c, J.Jump.word(c, xl, yl), 1, r, {==}, {==}, {==}, {==}, e)

# The rest
# --------

def goes(+c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +two: Nat, +m: U32, +q: U32, +k: U32, +vs: Vs(), +v: Mm.Buffers, +r: Le.Room(vs), +ef: {J.Jump.is_frame(J.Jump.word(c, xh, yh)) == False{} : Bool}) ->
  J.Runs(Be.Goes(), Le.Puts(Ks4(c, xl, xh, yl, yh, d, two, m, q, k), vs), v, Le.Puts(Ks4(c, xl, xh, yl, yh, d, two, m, q, k), vs), v):
  Be.frame(False{}, Bool.and(J.Jump.is_goto(c), U32.is_eq(0, xl)), Ks4(c, xl, xh, yl, yh, d, two, m, q, k), vs, v, c, xl, J.Jump.word(c, xl, yl), J.Jump.word(c, xh, yh), 0, q, k, Le.Puts(Ks4(c, xl, xh, yl, yh, d, two, m, q, k), vs), v, r, {==}, {==}, {==}, {==}, {==}, {==}, {==}, ef, {==}, Inl{{==}}, {==})

def whole(+c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +two: Nat, +m: U32, +q: U32, +k: U32, +vs: Vs(), +v: Mm.Buffers, +g: U32, +r: Le.Room(vs), +em: {U32.is_eq(m, G.Mode.off()) == False{} : Bool}, +no: S.Link.is(v, two, G.At.ground(), 0), +rd: {Me.Read(v, 1, Bm.Bottom.word()) == Some{g} : Maybe<&2, U32>},
  +ef: {J.Jump.is_frame(J.Jump.word(c, xh, yh)) == False{} : Bool}, +e1920: {Bool.and(J.Jump.is_goto(c), U32.is_eq(xh, 1920)) == False{} : Bool}, +eq: {U32.and(q, 1) == 0 : U32}) ->
  J.Runs(G.Before(), Le.Puts(Ks0(c, xl, xh, yl, yh, d, two, m, q, k), vs), v, Le.Puts(Ks4(c, xl, xh, yl, yh, d, two, m, q, k), vs), v):
  +l = J.Jump.word(c, xl, yl)
  +h = J.Jump.word(c, xh, yh)
  +one = U32.is_eq(U32.and(c, 127), Ma.Op.number(Ma.Op.jump_one{}))
  +to = J.Jump.is_goto(c)
  +kf = Bool.pick(U32, to, xl, d)
  +go = U32.or(J.Bit(to), U32.shrn(c, 7n))
  +u0 = {Ks0(c, xl, xh, yl, yh, d, two, m, q, k) : Le.Sets()}
  +u1 = {Con{Le.Known{G.KL(), l}, u0} : Le.Sets()}
  +u2 = {Con{Le.Known{G.KH(), h}, u1} : Le.Sets()}
  +u3 = {Con{Le.Known{G.KF(), kf}, u2} : Le.Sets()}
  +u4 = {Ks4(c, xl, xh, yl, yh, d, two, m, q, k) : Le.Sets()}
  +ws = {Le.Puts(u4, vs) : Vs()}
  +fin = {Some{Me.St{ws, v}} : R.End()}
  +c5 = {Sh.Code.if{Be.First(), Ma.Let(G.Goes(), G.K(0), G.Collected()), Be.Rest(), Ma.End()} : Sh.Code}
  +c4 = {Ma.Let(G.Goes(), Ma.Join(Be.To(), Ma.Shr(G.V(Ma.Code()), 7)), c5) : Sh.Code}
  +c3 = {Ma.Let(G.KF(), G.Pick(Be.To(), Ma.X(), G.V(Ma.PD())), c4) : Sh.Code}
  +c2 = {Ma.Let(G.KH(), G.Pick(Be.One(), Ma.XH(), Ma.YH()), c3) : Sh.Code}
  +f = Bool.and(to, U32.is_eq(xh, 1920))
  T.go.set(G.KL(), G.Pick(Be.One(), Ma.X(), Ma.Y()), c2, u0, vs, Nil{}, v, l, fin, r, {==}, Unit{}, Be.picked(one, xl, yl),
  T.go.set(G.KH(), G.Pick(Be.One(), Ma.XH(), Ma.YH()), c3, u1, vs, Nil{}, v, h, fin, r, {==}, Unit{}, Be.picked(one, xh, yh),
  T.go.set(G.KF(), G.Pick(Be.To(), Ma.X(), G.V(Ma.PD())), c4, u2, vs, Nil{}, v, kf, fin, r, {==}, Unit{}, Be.picked(to, xl, d),
  T.go.set(G.Goes(), Ma.Join(Be.To(), Ma.Shr(G.V(Ma.Code()), 7)), c5, u3, vs, Nil{}, v, go, fin, r, {==}, Unit{},
    T.ev.op(Sh.Bin.or{}, Be.To(), Ma.Shr(G.V(Ma.Code()), 7), u3, vs, Nil{}, v, Me.Bit(to), U32.shrn(c, 7n), go, Be.goes.to(u3, vs, v, c, {==}), T.ev.op(Sh.Bin.shr{}, G.V(Ma.Code()), G.K(7), u3, vs, Nil{}, v, c, 7, U32.shrn(c, 7n), {==}, {==}, T.shr7(c)), {==}),
  R.if.no(o => {o == fin : R.End()}, Be.First(), Ma.Let(G.Goes(), G.K(0), G.Collected()), Be.Rest(), Ma.End(), 0, 0, ws, v, Me.Bit(f),
    T.ev.is(Be.First(), u4, vs, Nil{}, v, Me.Bit(f), r, {==}, Unit{}, T.ev.op(Sh.Bin.and{}, Be.To(), Ma.Eq(Ma.XH(), G.K(1920)), u4, vs, Nil{}, v, Me.Bit(to), Me.Bit(U32.is_eq(xh, 1920)), Me.Bit(f), Be.goes.to(u4, vs, v, c, {==}), {==}, Nr.both(to, U32.is_eq(xh, 1920)))), Wo.bit.no(f, e1920),
  Equal.trans(R.End(), R.Then(Me.Code.run(Be.Rest(), 0, 0, 0, ws, v), Ma.End(), 0, 0), Me.Code.run(Be.Rest(), 0, 0, 0, ws, v), fin, Jp.nothing(Me.Code.run(Be.Rest(), 0, 0, 0, ws, v), 0, 0),
  Equal.trans(R.End(), Me.Code.run(Be.Rest(), 0, 0, 0, ws, v), Me.Code.run(G.Seq(Be.Goes(), G.When(Be.Lates(), G.Late())), 0, 0, 0, ws, v), fin,
    Le.seq(Be.Ends(), G.Seq(Be.Goes(), G.When(Be.Lates(), G.Late())), 0, ws, v, ws, v, ends(Bool.and(to, U32.is_eq(l, G.Bottom.bytes())), c, xl, xh, yl, yh, d, two, m, q, k, vs, v, g, r, em, no, rd, {==})),
  Equal.trans(R.End(), Me.Code.run(G.Seq(Be.Goes(), G.When(Be.Lates(), G.Late())), 0, 0, 0, ws, v), Me.Code.run(G.When(Be.Lates(), G.Late()), 0, 0, 0, ws, v), fin,
    Le.seq(Be.Goes(), G.When(Be.Lates(), G.Late()), 0, ws, v, ws, v, goes(c, xl, xh, yl, yh, d, two, m, q, k, vs, v, r, ef)),
    Be.late(ws, v, Le.room.puts(u4, vs, r), q, Le.knows(u4, vs, G.Late.var(), q, r, {==}, {==}), eq)))))))))

# LEMMA. vs has all of Ks0
def before(+c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +two: Nat, +m: U32, +q: U32, +k: U32, +vs: Vs(), +v: Mm.Buffers, +g: U32, +r: Le.Room(vs), has: Le.Has.all(Ks0(c, xl, xh, yl, yh, d, two, m, q, k), vs), +em: {U32.is_eq(m, G.Mode.off()) == False{} : Bool}, +no: S.Link.is(v, two, G.At.ground(), 0), +rd: {Me.Read(v, 1, Bm.Bottom.word()) == Some{g} : Maybe<&2, U32>},
  +ef: {J.Jump.is_frame(J.Jump.word(c, xh, yh)) == False{} : Bool}, +e1920: {Bool.and(J.Jump.is_goto(c), U32.is_eq(xh, 1920)) == False{} : Bool}, +eq: {U32.and(q, 1) == 0 : U32}) ->
  J.Runs(G.Before(), vs, v, Le.Puts(Xs(c, xl, xh, yl, yh, d), vs), v):
  +u0 = {Ks0(c, xl, xh, yl, yh, d, two, m, q, k) : Le.Sets()}
  +self = {Le.selfs(u0, vs, has) : {Le.Puts(u0, vs) == vs : Vs()}}
  %self : J.Runs(G.Before(), _, v, Le.Puts(Xs(c, xl, xh, yl, yh, d), _), v)
  whole(c, xl, xh, yl, yh, d, two, m, q, k, vs, v, g, r, em, no, rd, ef, e1920, eq)
