# lanes: what comes for a function that is known, when the lane is to show
# =======================================================================
#
# Due.code of ./lanes_lane_call.bend, from the answers to its questions: the lane is not to stop, it is soon, and the lanes have no pieces to make. With room it is Shows.code of ./lanes_shows_run.bend; without it, Short.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ./lanes_steps_known.bend as Kn
import ./lanes_show_code.bend as Sc
import ./lanes_shows_run.bend as Sr
import ./lanes_lane_call.bend as Lc

# The answers
# -----------

# the answer to e is yes, or no
def Asks(+c: Kn.At, +e: Sh.Exp, +q: Bool) -> Type:
  Sigma<&2, &1, U32, x => Kn.Ev(c, e, x) & {U32.is_ne(x, 0) == q : Bool}>

def Free.exp() -> Sh.Exp:
  G.Pick(Ma.Eq(G.Reg(18), G.Reg(50)), G.Reg(16), G.Reg(40))

def no.bit(q: Bool) -> {Me.Bit(U32.is_eq(Me.Bit(q), 0)) == Me.Bit(Bool.not(q)) : U32}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def or.bits(a: Bool, b: Bool) -> {Me.Bin.eval(Sh.Bin.or{}, Me.Bit(a), Me.Bit(b)) == Some{Me.Bit(Bool.or(a, b))} : Maybe<&2, U32>}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def free.bit(b: Bool, +a: U32, +st: U32) -> {Me.Pick(Me.Bit(b), a, st) == Sc.Free(b, a, st) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# where the free memory of the nursery begins
def free(+c: Kn.At, +b: Bool, +a: U32, +x: U32, +st: U32, +lm: U32, h16: Kn.Reads(c, 0, 16, a), h18: Kn.Reads(c, 0, 18, x), h40: Kn.Reads(c, 0, 40, st), h50: Kn.Reads(c, 0, 50, lm), eb: {U32.is_eq(x, lm) == b : Bool}) -> Kn.Ev(c, Free.exp(), Sc.Free(b, a, st)):
  %eb : Kn.Ev(c, Free.exp(), Sc.Free(_, a, st))
  %free.bit(U32.is_eq(x, lm), a, st) : Kn.Ev(c, Free.exp(), _)
  Kn.pick(c, Ma.Eq(G.Reg(18), G.Reg(50)), G.Reg(16), G.Reg(40), Me.Bit(U32.is_eq(x, lm)), a, st, Kn.op(c, Sh.Bin.eq{}, G.Reg(18), G.Reg(50), x, lm, Me.Bit(U32.is_eq(x, lm)), Sc.reg(c, 18, x, h18), Sc.reg(c, 50, lm, h50), {==}), Sc.reg(c, 16, a, h16), Sc.reg(c, 40, st, h40))

# whether the lane has room
def Room(+b: Bool, +me: U32, +a: U32, +st: U32, +lm: U32, +tp: U32, +en: U32, +nd: U32, +al: U32, +nb: U32) -> Bool:
  Bool.or(Bool.not(Sc.Tight(lm, Sc.Free(b, a, st), nb)), Sc.Fits(me, tp, en, nd, al, nb))

def roomy(+b: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +me: U32, +rel: U32, +cl: U32, +nd: U32, +sh: U32, +z: U32, +a: U32, +x: U32, +tp: U32, +en: U32, +ud: U32, +al: U32, +st: U32, +lm: U32,
  +hl: Sc.Links(Kn.At{n, us, vs, cs, bs}, me, rel, cl, nd, sh), +hz: Sc.Sized(cl, z), hr: Sc.Regs(cs, bs, a, x, tp, en, ud, al, st, lm), +eb: {U32.is_eq(x, lm) == b : Bool}) -> Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.Roomy(), Me.Bit(Room(b, me, a, st, lm, tp, en, nd, al, Sc.Bytes(me, z)))):
  ((h16, (h18, (+h24, +h28))), ((_, +h34), (h40, +h50))) = hr
  +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
  +nb = Sc.Bytes(me, z)
  +hb = Sc.bytes(c, me, rel, cl, nd, sh, z, hl, hz)
  +t = Sc.Tight(lm, Sc.Free(b, a, st), nb)
  +f = Sc.Fits(me, tp, en, nd, al, nb)
  Kn.op(c, Sh.Bin.or{}, Ma.Eq(G.Cramped(Free.exp()), G.K(0)), G.Nursery.fits(), Me.Bit(Bool.not(t)), Me.Bit(f), Me.Bit(Bool.or(Bool.not(t), f)),
    (%no.bit(t) : Kn.Ev(c, Ma.Eq(G.Cramped(Free.exp()), G.K(0)), _);
      Kn.op(c, Sh.Bin.eq{}, G.Cramped(Free.exp()), G.K(0), Me.Bit(t), 0, Me.Bit(U32.is_eq(Me.Bit(t), 0)), Sc.tight(c, Free.exp(), Sc.Free(b, a, st), lm, nb, h50, free(c, b, a, x, st, lm, h16, h18, h40, h50, eb), hb), Sc.const(c, 0), {==})),
    Sc.fits(c, me, rel, cl, nd, sh, tp, en, al, nb, hl, hb, h24, h28, h34), or.bits(Bool.not(t), f))

# The run
# -------

def Room.code() -> Sh.Code:
  Sh.Code.if{G.Roomy(), Sr.Shows.code(), G.Short(), Ma.End()}

def Bare.code() -> Sh.Code:
  Sh.Code.if{G.Bare(), G.Pieces.want(G.V(G.KF())), Room.code(), Ma.End()}

def ask(+q: Bool, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +c: Kn.At, +z: Kn.At, +f: Kn.Fine(c), h: Asks(c, t, q), next: Kn.Does(Bool.pick(Sh.Code, q, a, b), c, z)) -> Kn.Does(Sh.Code.if{t, a, b, Ma.End()}, c, z):
  match h:
    case (+x, (+e, +n)):
      Kn.ask(q, t, a, b, c, x, z, f, e, n, next)

# LEMMA: down to the question of the room
def due(+c: Kn.At, +z: Kn.At, +f: Kn.Fine(c), hg: Asks(c, G.V(G.Goes()), True{}), hd: Asks(c, G.Due(), False{}), hs: Asks(c, G.Soon(), True{}), hb: Asks(c, G.Bare(), False{}), next: Kn.Does(Room.code(), c, z)) -> Kn.Does(Lc.Due.code(), c, z):
  ask(True{}, G.V(G.Goes()), Sh.Code.if{G.Due(), G.Halt(G.V(G.KF())), G.When(G.Soon(), Bare.code()), Ma.End()}, Ma.End(), c, z, f, hg,
    ask(False{}, G.Due(), G.Halt(G.V(G.KF())), G.When(G.Soon(), Bare.code()), c, z, f, hd,
      ask(True{}, G.Soon(), Bare.code(), Ma.End(), c, z, f, hs,
        ask(False{}, G.Bare(), G.Pieces.want(G.V(G.KF())), Room.code(), c, z, f, hb, next))))

# LEMMA: q: whether it has room
def room(+q: Bool, +c: Kn.At, +z: Kn.At, +f: Kn.Fine(c), +r: Bool, h: Kn.Ev(c, G.Roomy(), Me.Bit(r)), +e: {r == q : Bool}, next: Kn.Does(Bool.pick(Sh.Code, q, Sr.Shows.code(), G.Short()), c, z)) -> Kn.Does(Room.code(), c, z):
  Kn.ask(q, G.Roomy(), Sr.Shows.code(), G.Short(), c, Me.Bit(r), z, f, h, Sc.bit.is(r, q, e), next)

# LAW: without room the lane only says so: only its word full or short changes
def short(+b: Bool, +m: Bool, +b3: Bool, +b0: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +me: U32, +rel: U32, +cl: U32, +nd: U32, +sh: U32, +z: U32, +a: U32, +x: U32, +tp: U32, +en: U32, +ud: U32, +al: U32, +st: U32, +lm: U32,
  +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +pl: Sc.Places(bs, rel), +hl: Sc.Links(Kn.At{n, us, vs, cs, bs}, me, rel, cl, nd, sh), +hz: Sc.Sized(cl, z), +hr: Sc.Regs(cs, bs, a, x, tp, en, ud, al, st, lm), +eb: {U32.is_eq(x, lm) == b : Bool},
  +no: {Room(b, me, a, st, lm, tp, en, nd, al, Sc.Bytes(me, z)) == False{} : Bool}, +e1: {U32.is_ne(me, 0) == m : Bool}, +e3: {U32.is_eq(sh, 3) == b3 : Bool}, +e0: {U32.is_eq(sh, 0) == b0 : Bool},
  hg: Asks(Kn.At{n, us, vs, cs, bs}, G.V(G.Goes()), True{}), hd: Asks(Kn.At{n, us, vs, cs, bs}, G.Due(), False{}), hs: Asks(Kn.At{n, us, vs, cs, bs}, G.Soon(), True{}), hb: Asks(Kn.At{n, us, vs, cs, bs}, G.Bare(), False{})) ->
  Kn.Does(Lc.Due.code(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, us, vs, Kn.Over(Sc.Shorts(True{}, m, b3, b0, rel), cs), bs}):
  (+em, (+er, (_, (_, +h3)))) = hl
  +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
  +y = {Kn.At{n, us, vs, Kn.Over(Sc.Shorts(True{}, m, b3, b0, rel), cs), bs} : Kn.At}
  due(c, y, f, hg, hd, hs, hb, room(False{}, c, y, f, Room(b, me, a, st, lm, tp, en, nd, al, Sc.Bytes(me, z)), roomy(b, n, us, vs, cs, bs, me, rel, cl, nd, sh, z, a, x, tp, en, ud, al, st, lm, hl, hz, hr, eb), no,
    Sc.short(m, b3, b0, n, us, vs, cs, bs, me, rel, sh, f, pl, em, er, h3, e1, e3, e0)))

# LAW: with room it shows
def shows(+b: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +y: Kn.At, +me: U32, +rel: U32, +cl: U32, +nd: U32, +sh: U32, +z: U32, +a: U32, +x: U32, +tp: U32, +en: U32, +ud: U32, +al: U32, +st: U32, +lm: U32,
  +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +hl: Sc.Links(Kn.At{n, us, vs, cs, bs}, me, rel, cl, nd, sh), +hz: Sc.Sized(cl, z), +hr: Sc.Regs(cs, bs, a, x, tp, en, ud, al, st, lm), +eb: {U32.is_eq(x, lm) == b : Bool},
  +yes: {Room(b, me, a, st, lm, tp, en, nd, al, Sc.Bytes(me, z)) == True{} : Bool},
  hg: Asks(Kn.At{n, us, vs, cs, bs}, G.V(G.Goes()), True{}), hd: Asks(Kn.At{n, us, vs, cs, bs}, G.Due(), False{}), hs: Asks(Kn.At{n, us, vs, cs, bs}, G.Soon(), True{}), hb: Asks(Kn.At{n, us, vs, cs, bs}, G.Bare(), False{}), run: Kn.Does(Sr.Shows.code(), Kn.At{n, us, vs, cs, bs}, y)) ->
  Kn.Does(Lc.Due.code(), Kn.At{n, us, vs, cs, bs}, y):
  +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
  due(c, y, f, hg, hd, hs, hb, room(True{}, c, y, f, Room(b, me, a, st, lm, tp, en, nd, al, Sc.Bytes(me, z)), roomy(b, n, us, vs, cs, bs, me, rel, cl, nd, sh, z, a, x, tp, en, ud, al, st, lm, hl, hz, hr, eb), yes, run))
