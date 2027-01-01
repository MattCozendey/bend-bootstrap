# The code before a jump with a frame, on the slice of a lane that has a late value to look for
# ----------------------------------------------------------------------------------------------
# The jump goes back to the frame. LEMMA before of this file: Before runs there, when Back runs and Late runs behind it. So a turn that is quiet has no such value: LEMMA late.no.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/words.bend as Wo
import ../../../shared/word.bend as Wd
import ../../Machine/proofs/operand.bend as O
import ../../../../Shared/proofs/numop.bend as Nu
import ./lanes_halt_second.bend as Hs
import ./lanes_jumps.bend as J
import ./lanes_lane.bend as L
import ./lanes_shows_pair.bend as Pr
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_steps_known.bend as Kn
import ../../Machine/proofs/lets.bend as Le

def Vs() -> Data:
  List<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

def Mu() -> Data:
  Maybe<&2, U32>

# Words
# -----

def seven(x: U32) -> {O.Right(x, 7n) == U32.shrn(x, 7n) : U32}:
  match x:
    case U32{_}:
      {==}

def two(x: U32) -> {O.Right(x, 2n) == U32.shrn(x, 2n) : U32}:
  match x:
    case U32{_}:
      {==}

def shr7(+x: U32) -> {Me.Bin.eval(Sh.Bin.shr{}, x, 7) == Some{U32.shrn(x, 7n)} : Mu()}:
  %seven(x) : {Me.Bin.eval(Sh.Bin.shr{}, x, 7) == Some{_} : Mu()}
  Wo.shr(x, 7)

def shr2(+x: U32) -> {Me.Bin.eval(Sh.Bin.shr{}, x, 2) == Some{U32.shrn(x, 2n)} : Mu()}:
  %two(x) : {Me.Bin.eval(Sh.Bin.shr{}, x, 2) == Some{_} : Mu()}
  Wo.shr(x, 2)

def eqs(+a: U32, +b: U32, +f: Bool, e: {U32.is_eq(a, b) == f : Bool}) -> {Me.Bin.eval(Sh.Bin.eq{}, a, b) == Some{Me.Bit(f)} : Mu()}:
  %e : {Me.Bin.eval(Sh.Bin.eq{}, a, b) == Some{Me.Bit(_)} : Mu()}
  {==}

# The parts of the code
# ---------------------

def Nxt(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.set{_, _, d}:
      d
    case _:
      Ma.End()

def Cond(c: Sh.Code) -> Sh.Exp:
  match c:
    case Sh.Code.if{t, _, _, _}:
      t
    case _:
      Ma.K(0)

def Then(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, a, _, _}:
      a
    case _:
      Ma.End()

def Else(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, _, b, _}:
      b
    case _:
      Ma.End()

def More(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, _, _, d}:
      d
    case _:
      Ma.End()

# the second value of an operation, and the operation
def Cond.b(e: Sh.Exp) -> Sh.Exp:
  match e:
    case Sh.Exp.op{_, _, y}:
      y
    case _:
      Ma.K(0)

def Cond.o(e: Sh.Exp) -> Sh.Bin:
  match e:
    case Sh.Exp.op{o, _, _}:
      o
    case _:
      Sh.Bin.eq{}

# behind the four words of the key: what a collection does, and what each other turn does
def Turns() -> Sh.Code:
  Nxt(Nxt(Nxt(Nxt(G.Before()))))

def Bottoms() -> Sh.Code:
  Then(Else(Turns()))

def Behind() -> Sh.Code:
  More(Else(Turns()))

def Frames() -> Sh.Code:
  Then(Behind())

def Lates() -> Sh.Code:
  More(Behind())

def Sl(c: Sh.Code) -> Sh.Code:
  G.Group.slice(c)

def Found(+xl: U32, +yl: U32, +yh: U32) -> Le.Sets():
  [Le.Known{G.Goes(), 1}, Le.Known{G.KF(), xl}, Le.Known{G.KH(), yh}, Le.Known{G.KL(), yl}, Le.Known{G.Goes(), 0}, Le.Known{G.Taken(), 0}]

# before: the late values
def lates(+n: U32, +ds: Vs(), +bs: Mm.Buffers, +z: Kn.At, +r: Le.Room(ds), +go: S.Vars.has(ds, G.Goes(), 1), +ta: S.Vars.has(ds, G.Taken(), 0), +fa: S.Vars.has(ds, G.Fail(), 0), +la: S.Vars.has(ds, G.Late.var(), 1), h: Kn.Does(Sl(G.Late()), Kn.At{n, Nil{}, ds, Nil{}, bs}, z)) -> Kn.Does(Sl(Lates()), Kn.At{n, Nil{}, ds, Nil{}, bs}, z):
  +c = {Kn.At{n, Nil{}, ds, Nil{}, bs} : Kn.At}
  +one = {Ma.K(1) : Sh.Exp}
  Kn.ask(True{}, Cond(Lates()), Sl(G.Late()), Ma.End(), c, 1, z, (r, ({==}, Unit{})),
    Kn.op(c, Sh.Bin.and{}, G.V(G.Goes()), Ma.Lt(G.Changed(), Ma.And(G.V(G.Late.var()), one)), 1, 1, 1, go,
      Kn.op(c, Sh.Bin.lt{}, G.Changed(), Ma.And(G.V(G.Late.var()), one), 0, 1, 1, Kn.op(c, Sh.Bin.or{}, G.V(G.Taken()), G.V(G.Fail()), 0, 0, 0, ta, fa, {==}), Kn.op(c, Sh.Bin.and{}, G.V(G.Late.var()), one, 1, 1, 1, la, {==}, {==}), {==}), {==}), {==}, h)

# the same where no value is late: Before ends
def none(+n: U32, +ds: Vs(), +bs: Mm.Buffers, +r: Le.Room(ds), +go: S.Vars.has(ds, G.Goes(), 1), +ta: S.Vars.has(ds, G.Taken(), 0), +fa: S.Vars.has(ds, G.Fail(), 0), +la: S.Vars.has(ds, G.Late.var(), 0)) -> Kn.Does(Sl(Lates()), Kn.At{n, Nil{}, ds, Nil{}, bs}, Kn.At{n, Nil{}, ds, Nil{}, bs}):
  +c = {Kn.At{n, Nil{}, ds, Nil{}, bs} : Kn.At}
  +one = {Ma.K(1) : Sh.Exp}
  Kn.ask(False{}, Cond(Lates()), Sl(G.Late()), Ma.End(), c, 0, c, (r, ({==}, Unit{})),
    Kn.op(c, Sh.Bin.and{}, G.V(G.Goes()), Ma.Lt(G.Changed(), Ma.And(G.V(G.Late.var()), one)), 1, 0, 0, go,
      Kn.op(c, Sh.Bin.lt{}, G.Changed(), Ma.And(G.V(G.Late.var()), one), 0, 0, 0, Kn.op(c, Sh.Bin.or{}, G.V(G.Taken()), G.V(G.Fail()), 0, 0, 0, ta, fa, {==}), Kn.op(c, Sh.Bin.and{}, G.V(G.Late.var()), one, 0, 1, 0, la, {==}, {==}), {==}), {==}), {==}, {==})

def At(+n: U32, +us: Le.Sets(), +vs: Vs(), +bs: Mm.Buffers) -> Kn.At:
  Kn.At{n, us, vs, Nil{}, bs}

# the two tests of a turn that goes back to a frame
def none.is(+o: U32) -> {U32.is_ne(U32.and(1, U32.and(o, 0)), 0) == False{} : Bool}:
  %Equal.sym(U32, U32.and(o, 0), 0, Hs.and.r(o)) : {U32.is_ne(U32.and(1, _), 0) == False{} : Bool}
  {==}

def less.is(+k: U32) -> {U32.is_ne(U32.and(0, k), 0) == False{} : Bool}:
  %Equal.sym(U32, U32.and(0, k), 0, Hs.and.l(k)) : {U32.is_ne(_, 0) == False{} : Bool}
  {==}

def Goto() -> U32:
  J.Goto()

def goto.is(c: Kn.At, h: Kn.Ev(c, G.V(Ma.Code()), Goto())) -> Kn.Ev(c, G.Op.is(Ma.Op.goto_one{}), 1):
  match c h:
    case Kn.At{+n, +us, +vs, +cs, +bs} +h:
      Kn.op(Kn.At{n, us, vs, cs, bs}, Sh.Bin.eq{}, G.V(Ma.Code()), Ma.K(Ma.Op.number(Ma.Op.goto_one{})), Goto(), Goto(), 1, h, {==}, {==})

# nothing of the bottom
def bottoms(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32, +o: U32, +r: Le.Room(vs), +hc: S.Vars.has(vs, Ma.Code(), Goto()), +ho: S.Vars.has(vs, G.On(), o), +nb: {U32.is_eq(yl, G.Bottom.bytes()) == False{} : Bool}) -> Kn.Does(Sl(Bottoms()), At(n, Found(xl, yl, yh), vs, bs), At(n, Found(xl, yl, yh), vs, bs)):
  +c = {At(n, Found(xl, yl, yh), vs, bs) : Kn.At}
  +e = {Ma.Eq(G.V(G.KL()), Ma.K(G.Bottom.bytes())) : Sh.Exp}
  Kn.ask(False{}, Cond(Bottoms()), Sl(Then(Bottoms())), Ma.End(), c, U32.and(1, U32.and(o, 0)), c, (r, ({==}, Unit{})),
    Kn.op(c, Sh.Bin.and{}, G.Op.is(Ma.Op.goto_one{}), Ma.And(G.V(G.On()), e), 1, U32.and(o, 0), U32.and(1, U32.and(o, 0)), goto.is(c, hc),
      Kn.op(c, Sh.Bin.and{}, G.V(G.On()), e, o, 0, U32.and(o, 0), ho, Kn.op(c, Sh.Bin.eq{}, G.V(G.KL()), Ma.K(G.Bottom.bytes()), yl, G.Bottom.bytes(), 0, {==}, {==}, eqs(yl, G.Bottom.bytes(), False{}, nb)), {==}), {==}), none.is(o), {==})

# the frame: nothing to learn, so it goes back
def Learns() -> Sh.Code:
  Then(Frames())

def Gives() -> Sh.Code:
  Else(Learns())

def one.eq(+xl: U32) -> {Me.Bin.eval(Sh.Bin.eq{}, xl, xl) == Some{1} : Mu()}:
  eqs(xl, xl, True{}, Nu.eq.same(xl))

def frames(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32, +k: U32, +z: Kn.At, +r: Le.Room(vs), +hc: S.Vars.has(vs, Ma.Code(), Goto()), +hx: S.Vars.has(vs, Ma.XL(), xl), +hk: S.Vars.has(vs, Ma.Left(), k), +lq: U32, +l0: {Me.Bin.eval(Sh.Bin.shr{}, lq, 1) == Some{0} : Mu()}, +la: S.Vars.has(vs, G.Late.var(), lq), +fr: {J.Jump.is_frame(yh) == True{} : Bool},
  +rd: {Me.Read(bs, 1, U32.shrn(yl, 2n)) == Some{xl} : Mu()}, b: Kn.Does(Sl(G.Back()), At(n, Found(xl, yl, yh), vs, bs), z)) -> Kn.Does(Sl(Frames()), At(n, Found(xl, yl, yh), vs, bs), z):
  +c = {At(n, Found(xl, yl, yh), vs, bs) : Kn.At}
  +f = {(r, ({==}, Unit{})) : Kn.Fine(c)}
  +q = {Me.Bit(U32.is_ne(k, 0)) : U32}
  Kn.ask(True{}, Cond(Frames()), Sl(Learns()), Ma.End(), c, 1, z, f, Kn.op(c, Sh.Bin.eq{}, Ma.Shr(G.V(G.KH()), 7), Cond.b(Cond(Frames())), U32.shrn(yh, 7n), Wd.Kind.frame(), 1, Kn.op(c, Sh.Bin.shr{}, G.V(G.KH()), Ma.K(7), yh, 7, U32.shrn(yh, 7n), {==}, {==}, shr7(yh)), {==}, eqs(U32.shrn(yh, 7n), Wd.Kind.frame(), True{}, fr)), {==},
    Kn.ask(False{}, Cond(Learns()), Sl(Then(Learns())), Sl(Gives()), c, U32.and(0, q), z, f,
      Kn.op(c, Sh.Bin.and{}, Ma.Shr(G.V(G.Late.var()), 1), Ma.Ne(G.V(Ma.Left()), Ma.K(0)), 0, q, U32.and(0, q), Kn.op(c, Sh.Bin.shr{}, G.V(G.Late.var()), Ma.K(1), lq, 1, 0, la, {==}, l0), Kn.op(c, Cond.o(Cond.b(Cond(Learns()))), G.V(Ma.Left()), Ma.K(0), k, 0, q, hk, {==}, {==}), {==}), less.is(q),
      Kn.ask(True{}, Cond(Gives()), Sl(G.Back()), Sl(Else(Gives())), c, 1, z, f,
        Kn.op(c, Sh.Bin.and{}, G.Op.is(Ma.Op.goto_one{}), Cond.b(Cond(Gives())), 1, 1, 1, goto.is(c, hc),
          Kn.op(c, Sh.Bin.eq{}, Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, G.V(Ma.XL()), xl, xl, 1, Kn.at(c, 1, Ma.Shr(G.V(G.KL()), 2), U32.shrn(yl, 2n), xl, Kn.op(c, Sh.Bin.shr{}, G.V(G.KL()), Ma.K(2), yl, 2, U32.shrn(yl, 2n), {==}, {==}, shr2(yl)), rd), hx, one.eq(xl)), {==}), {==}, b)))

# a turn that is no collection
def no.turn(+xh: U32, +h: {U32.is_eq(xh, 1920) == False{} : Bool}) -> {Me.Bin.eval(Sh.Bin.eq{}, xh, 1920) == Some{0} : Mu()}:
  eqs(xh, 1920, False{}, h)

def begun(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +o: U32, +k: U32, +ds: Vs(), +z: Kn.At, +r: Le.Room(vs), +hc: S.Vars.has(vs, Ma.Code(), Goto()), +hx: S.Vars.has(vs, Ma.XL(), xl), +hh: S.Vars.has(vs, Ma.XHi(), xh), +ho: S.Vars.has(vs, G.On(), o), +hk: S.Vars.has(vs, Ma.Left(), k), +lq: U32, +l0: {Me.Bin.eval(Sh.Bin.shr{}, lq, 1) == Some{0} : Mu()}, +la: S.Vars.has(vs, G.Late.var(), lq),
  +no: {U32.is_eq(xh, 1920) == False{} : Bool}, +nb: {U32.is_eq(yl, G.Bottom.bytes()) == False{} : Bool}, +fr: {J.Jump.is_frame(yh) == True{} : Bool}, +rd: {Me.Read(bs, 1, U32.shrn(yl, 2n)) == Some{xl} : Mu()}, b: Kn.Does(Sl(G.Back()), At(n, Found(xl, yl, yh), vs, bs), At(n, Nil{}, ds, bs)),
  l: Kn.Does(Sl(Lates()), At(n, Nil{}, ds, bs), z)) -> Kn.Does(Sl(Turns()), At(n, Found(xl, yl, yh), vs, bs), z):
  +c = {At(n, Found(xl, yl, yh), vs, bs) : Kn.At}
  Kn.ask(False{}, Cond(Turns()), Sl(Then(Turns())), Sl(Else(Turns())), c, 0, z, (r, ({==}, Unit{})),
    Kn.op(c, Sh.Bin.and{}, G.Op.is(Ma.Op.goto_one{}), Ma.Eq(Ma.XH(), Ma.K(1920)), 1, 0, 0, goto.is(c, hc), Kn.op(c, Sh.Bin.eq{}, Ma.XH(), Ma.K(1920), xh, 1920, 0, hh, {==}, no.turn(xh, no)), {==}), {==},
    Equal.trans(Ms(), Kn.Run(Sl(Else(Turns())), c), Kn.Run(Sl(Behind()), c), Some{Kn.State(z)}, Le.seq(Sl(Bottoms()), Sl(Behind()), n, Le.Puts(Found(xl, yl, yh), vs), bs, Le.Puts(Found(xl, yl, yh), vs), bs, bottoms(n, vs, bs, xl, yl, yh, o, r, hc, ho, nb)),
      Equal.trans(Ms(), Kn.Run(Sl(Behind()), c), Kn.Run(Sl(Lates()), At(n, Nil{}, ds, bs)), Some{Kn.State(z)}, Le.seq(Sl(Frames()), Sl(Lates()), n, Le.Puts(Found(xl, yl, yh), vs), bs, ds, bs, frames(n, vs, bs, xl, yl, yh, k, At(n, Nil{}, ds, bs), r, hc, hx, hk, lq, l0, la, fr, rd, b)), l)))

def Key(j: Nat) -> Sh.Code:
  match j:
    case 0n:
      G.Before()
    case 1n+p:
      Nxt(Key(p))

def Val(c: Sh.Code) -> Sh.Exp:
  match c:
    case Sh.Code.set{_, e, _}:
      e
    case _:
      Ma.K(0)

def Ones() -> Sh.Exp:
  Ma.Eq(Ma.And(G.V(Ma.Code()), Ma.K(127)), Ma.K(Ma.Op.number(Ma.Op.jump_one{})))

def is.one(c: Kn.At, h: Kn.Ev(c, G.V(Ma.Code()), Goto())) -> Kn.Ev(c, Ones(), 0):
  match c h:
    case Kn.At{+n, +us, +vs, +cs, +bs} +h:
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      Kn.op(c, Sh.Bin.eq{}, Ma.And(G.V(Ma.Code()), Ma.K(127)), Ma.K(Ma.Op.number(Ma.Op.jump_one{})), 66, 63, 0, Kn.op(c, Sh.Bin.and{}, G.V(Ma.Code()), Ma.K(127), Goto(), 127, 66, h, {==}, {==}), {==}, {==})

def U2() -> Le.Sets():
  [Le.Known{G.Goes(), 0}, Le.Known{G.Taken(), 0}]

def key4(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +o: U32, +k: U32, +ds: Vs(), +z: Kn.At, +r: Le.Room(vs), +hc: S.Vars.has(vs, Ma.Code(), Goto()), +hx: S.Vars.has(vs, Ma.XL(), xl), +hh: S.Vars.has(vs, Ma.XHi(), xh), +hy: S.Vars.has(vs, Ma.YL(), yl), +hz: S.Vars.has(vs, Ma.YHi(), yh), +hd: S.Vars.has(vs, Ma.PD(), d),
  +sp: S.Vars.has(vs, Ma.Sp(), 1), +ho: S.Vars.has(vs, G.On(), o), +hk: S.Vars.has(vs, Ma.Left(), k), +lq: U32, +l0: {Me.Bin.eval(Sh.Bin.shr{}, lq, 1) == Some{0} : Mu()}, +la: S.Vars.has(vs, G.Late.var(), lq), +no: {U32.is_eq(xh, 1920) == False{} : Bool}, +nb: {U32.is_eq(yl, G.Bottom.bytes()) == False{} : Bool}, +fr: {J.Jump.is_frame(yh) == True{} : Bool},
  +rd: {Me.Read(bs, 1, U32.shrn(yl, 2n)) == Some{xl} : Mu()}, b: Kn.Does(Sl(G.Back()), At(n, Found(xl, yl, yh), vs, bs), At(n, Nil{}, ds, bs)), l: Kn.Does(Sl(Lates()), At(n, Nil{}, ds, bs), z)) -> Kn.Does(Sl(Key(3n)), At(n, Con{Le.Known{G.KF(), xl}, Con{Le.Known{G.KH(), yh}, Con{Le.Known{G.KL(), yl}, U2()}}}, vs, bs), z):
  Kn.set(At(n, Con{Le.Known{G.KF(), xl}, Con{Le.Known{G.KH(), yh}, Con{Le.Known{G.KL(), yl}, U2()}}}, vs, bs), G.Goes(), Val(Key(3n)), Sl(Key(4n)), 1, z, (r, ({==}, Unit{})), Kn.op(At(n, Con{Le.Known{G.KF(), xl}, Con{Le.Known{G.KH(), yh}, Con{Le.Known{G.KL(), yl}, U2()}}}, vs, bs), Sh.Bin.or{}, G.Op.is(Ma.Op.goto_one{}), Ma.Shr(G.V(Ma.Code()), 7), 1, 0, 1, goto.is(At(n, Con{Le.Known{G.KF(), xl}, Con{Le.Known{G.KH(), yh}, Con{Le.Known{G.KL(), yl}, U2()}}}, vs, bs), hc), Kn.op(At(n, Con{Le.Known{G.KF(), xl}, Con{Le.Known{G.KH(), yh}, Con{Le.Known{G.KL(), yl}, U2()}}}, vs, bs), Sh.Bin.shr{}, G.V(Ma.Code()), Ma.K(7), Goto(), 7, 0, hc, {==}, {==}), {==}),
    begun(n, vs, bs, xl, xh, yl, yh, o, k, ds, z, r, hc, hx, hh, ho, hk, lq, l0, la, no, nb, fr, rd, b, l))

def key3(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +o: U32, +k: U32, +ds: Vs(), +z: Kn.At, +r: Le.Room(vs), +hc: S.Vars.has(vs, Ma.Code(), Goto()), +hx: S.Vars.has(vs, Ma.XL(), xl), +hh: S.Vars.has(vs, Ma.XHi(), xh), +hy: S.Vars.has(vs, Ma.YL(), yl), +hz: S.Vars.has(vs, Ma.YHi(), yh), +hd: S.Vars.has(vs, Ma.PD(), d),
  +sp: S.Vars.has(vs, Ma.Sp(), 1), +ho: S.Vars.has(vs, G.On(), o), +hk: S.Vars.has(vs, Ma.Left(), k), +lq: U32, +l0: {Me.Bin.eval(Sh.Bin.shr{}, lq, 1) == Some{0} : Mu()}, +la: S.Vars.has(vs, G.Late.var(), lq), +no: {U32.is_eq(xh, 1920) == False{} : Bool}, +nb: {U32.is_eq(yl, G.Bottom.bytes()) == False{} : Bool}, +fr: {J.Jump.is_frame(yh) == True{} : Bool},
  +rd: {Me.Read(bs, 1, U32.shrn(yl, 2n)) == Some{xl} : Mu()}, b: Kn.Does(Sl(G.Back()), At(n, Found(xl, yl, yh), vs, bs), At(n, Nil{}, ds, bs)), l: Kn.Does(Sl(Lates()), At(n, Nil{}, ds, bs), z)) -> Kn.Does(Sl(Key(2n)), At(n, Con{Le.Known{G.KH(), yh}, Con{Le.Known{G.KL(), yl}, U2()}}, vs, bs), z):
  Kn.set(At(n, Con{Le.Known{G.KH(), yh}, Con{Le.Known{G.KL(), yl}, U2()}}, vs, bs), G.KF(), Val(Key(2n)), Sl(Key(3n)), xl, z, (r, ({==}, Unit{})), Kn.pick(At(n, Con{Le.Known{G.KH(), yh}, Con{Le.Known{G.KL(), yl}, U2()}}, vs, bs), G.Op.is(Ma.Op.goto_one{}), Ma.X(), G.V(Ma.PD()), 1, xl, d, goto.is(At(n, Con{Le.Known{G.KH(), yh}, Con{Le.Known{G.KL(), yl}, U2()}}, vs, bs), hc), hx, hd), key4(n, vs, bs, xl, xh, yl, yh, d, o, k, ds, z, r, hc, hx, hh, hy, hz, hd, sp, ho, hk, lq, l0, la, no, nb, fr, rd, b, l))

def key2(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +o: U32, +k: U32, +ds: Vs(), +z: Kn.At, +r: Le.Room(vs), +hc: S.Vars.has(vs, Ma.Code(), Goto()), +hx: S.Vars.has(vs, Ma.XL(), xl), +hh: S.Vars.has(vs, Ma.XHi(), xh), +hy: S.Vars.has(vs, Ma.YL(), yl), +hz: S.Vars.has(vs, Ma.YHi(), yh), +hd: S.Vars.has(vs, Ma.PD(), d),
  +sp: S.Vars.has(vs, Ma.Sp(), 1), +ho: S.Vars.has(vs, G.On(), o), +hk: S.Vars.has(vs, Ma.Left(), k), +lq: U32, +l0: {Me.Bin.eval(Sh.Bin.shr{}, lq, 1) == Some{0} : Mu()}, +la: S.Vars.has(vs, G.Late.var(), lq), +no: {U32.is_eq(xh, 1920) == False{} : Bool}, +nb: {U32.is_eq(yl, G.Bottom.bytes()) == False{} : Bool}, +fr: {J.Jump.is_frame(yh) == True{} : Bool},
  +rd: {Me.Read(bs, 1, U32.shrn(yl, 2n)) == Some{xl} : Mu()}, b: Kn.Does(Sl(G.Back()), At(n, Found(xl, yl, yh), vs, bs), At(n, Nil{}, ds, bs)), l: Kn.Does(Sl(Lates()), At(n, Nil{}, ds, bs), z)) -> Kn.Does(Sl(Key(1n)), At(n, Con{Le.Known{G.KL(), yl}, U2()}, vs, bs), z):
  Kn.set(At(n, Con{Le.Known{G.KL(), yl}, U2()}, vs, bs), G.KH(), Val(Key(1n)), Sl(Key(2n)), yh, z, (r, ({==}, Unit{})), Kn.pick(At(n, Con{Le.Known{G.KL(), yl}, U2()}, vs, bs), Ones(), Ma.XH(), Ma.YH(), 0, xh, yh, is.one(At(n, Con{Le.Known{G.KL(), yl}, U2()}, vs, bs), hc), hh, hz), key3(n, vs, bs, xl, xh, yl, yh, d, o, k, ds, z, r, hc, hx, hh, hy, hz, hd, sp, ho, hk, lq, l0, la, no, nb, fr, rd, b, l))

def key1(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +o: U32, +k: U32, +ds: Vs(), +z: Kn.At, +r: Le.Room(vs), +hc: S.Vars.has(vs, Ma.Code(), Goto()), +hx: S.Vars.has(vs, Ma.XL(), xl), +hh: S.Vars.has(vs, Ma.XHi(), xh), +hy: S.Vars.has(vs, Ma.YL(), yl), +hz: S.Vars.has(vs, Ma.YHi(), yh), +hd: S.Vars.has(vs, Ma.PD(), d),
  +sp: S.Vars.has(vs, Ma.Sp(), 1), +ho: S.Vars.has(vs, G.On(), o), +hk: S.Vars.has(vs, Ma.Left(), k), +lq: U32, +l0: {Me.Bin.eval(Sh.Bin.shr{}, lq, 1) == Some{0} : Mu()}, +la: S.Vars.has(vs, G.Late.var(), lq), +no: {U32.is_eq(xh, 1920) == False{} : Bool}, +nb: {U32.is_eq(yl, G.Bottom.bytes()) == False{} : Bool}, +fr: {J.Jump.is_frame(yh) == True{} : Bool},
  +rd: {Me.Read(bs, 1, U32.shrn(yl, 2n)) == Some{xl} : Mu()}, b: Kn.Does(Sl(G.Back()), At(n, Found(xl, yl, yh), vs, bs), At(n, Nil{}, ds, bs)), l: Kn.Does(Sl(Lates()), At(n, Nil{}, ds, bs), z)) -> Kn.Does(Sl(Key(0n)), At(n, U2(), vs, bs), z):
  Kn.set(At(n, U2(), vs, bs), G.KL(), Val(Key(0n)), Sl(Key(1n)), yl, z, (r, ({==}, Unit{})), Kn.pick(At(n, U2(), vs, bs), Ones(), Ma.X(), Ma.Y(), 0, xl, yl, is.one(At(n, U2(), vs, bs), hc), hx, hy), key2(n, vs, bs, xl, xh, yl, yh, d, o, k, ds, z, r, hc, hx, hh, hy, hz, hd, sp, ho, hk, lq, l0, la, no, nb, fr, rd, b, l))

def safe(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +o: U32, +k: U32, +ds: Vs(), +z: Kn.At, +r: Le.Room(vs), +hc: S.Vars.has(vs, Ma.Code(), Goto()), +hx: S.Vars.has(vs, Ma.XL(), xl), +hh: S.Vars.has(vs, Ma.XHi(), xh), +hy: S.Vars.has(vs, Ma.YL(), yl), +hz: S.Vars.has(vs, Ma.YHi(), yh), +hd: S.Vars.has(vs, Ma.PD(), d),
  +sp: S.Vars.has(vs, Ma.Sp(), 1), +ho: S.Vars.has(vs, G.On(), o), +hk: S.Vars.has(vs, Ma.Left(), k), +lq: U32, +l0: {Me.Bin.eval(Sh.Bin.shr{}, lq, 1) == Some{0} : Mu()}, +la: S.Vars.has(vs, G.Late.var(), lq), +no: {U32.is_eq(xh, 1920) == False{} : Bool}, +nb: {U32.is_eq(yl, G.Bottom.bytes()) == False{} : Bool}, +fr: {J.Jump.is_frame(yh) == True{} : Bool},
  +rd: {Me.Read(bs, 1, U32.shrn(yl, 2n)) == Some{xl} : Mu()}, b: Kn.Does(Sl(G.Back()), At(n, Found(xl, yl, yh), vs, bs), At(n, Nil{}, ds, bs)), l: Kn.Does(Sl(Lates()), At(n, Nil{}, ds, bs), z)) -> Kn.Does(Sl(Nxt(Nxt(L.Before.code()))), At(n, U2(), vs, bs), z):
  Kn.ask(True{}, G.Safe(), Sl(G.Before()), Ma.End(), At(n, U2(), vs, bs), 1, z, (r, ({==}, Unit{})), Kn.op(At(n, U2(), vs, bs), Sh.Bin.eq{}, G.V(Ma.Sp()), Ma.K(1), 1, 1, 1, sp, {==}, {==}), {==}, key1(n, vs, bs, xl, xh, yl, yh, d, o, k, ds, z, r, hc, hx, hh, hy, hz, hd, sp, ho, hk, lq, l0, la, no, nb, fr, rd, b, l))

# LEMMA. vs, bs: the lane behind the marks of its jump; ds: behind Back; z: behind Late
def before(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +o: U32, +k: U32, +ds: Vs(), +z: Kn.At, +r: Le.Room(vs), +hc: S.Vars.has(vs, Ma.Code(), Goto()), +hx: S.Vars.has(vs, Ma.XL(), xl), +hh: S.Vars.has(vs, Ma.XHi(), xh), +hy: S.Vars.has(vs, Ma.YL(), yl), +hz: S.Vars.has(vs, Ma.YHi(), yh), +hd: S.Vars.has(vs, Ma.PD(), d),
  +sp: S.Vars.has(vs, Ma.Sp(), 1), +ho: S.Vars.has(vs, G.On(), o), +hk: S.Vars.has(vs, Ma.Left(), k), +lq: U32, +l0: {Me.Bin.eval(Sh.Bin.shr{}, lq, 1) == Some{0} : Mu()}, +la: S.Vars.has(vs, G.Late.var(), lq), +no: {U32.is_eq(xh, 1920) == False{} : Bool}, +nb: {U32.is_eq(yl, G.Bottom.bytes()) == False{} : Bool}, +fr: {J.Jump.is_frame(yh) == True{} : Bool},
  +rd: {Me.Read(bs, 1, U32.shrn(yl, 2n)) == Some{xl} : Mu()}, b: Kn.Does(Sl(G.Back()), At(n, Found(xl, yl, yh), vs, bs), At(n, Nil{}, ds, bs)), l: Kn.Does(Sl(Lates()), At(n, Nil{}, ds, bs), z)) -> Kn.Does(Sl(L.Before.code()), At(n, Nil{}, vs, bs), z):
  Kn.set(At(n, Nil{}, vs, bs), G.Taken(), Ma.K(0), Sl(Nxt(L.Before.code())), 0, z, (r, ({==}, Unit{})), {==}, Kn.set(At(n, [Le.Known{G.Taken(), 0}], vs, bs), G.Goes(), Ma.K(0), Sl(Nxt(Nxt(L.Before.code()))), 0, z, (r, ({==}, Unit{})), {==}, safe(n, vs, bs, xl, xh, yl, yh, d, o, k, ds, z, r, hc, hx, hh, hy, hz, hd, sp, ho, hk, lq, l0, la, no, nb, fr, rd, b, l)))
