import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/num/float.bend as Fl
import ../../../../../Shared/f32.bend as F32
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/word.bend as W
import ../../../../../Shared/proofs/half.bend as H
import ../../../../../Shared/proofs/double.bend as D
import ../../../../../Shared/proofs/divide.bend as Dv
import ../../../../../Shared/proofs/sums.bend as Su
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../run.bend as R
import ../operand.bend as O
import ../words.bend as Wo
import ../../../../../Shared/proofs/lin.bend as Li
import ../../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../../Shared/proofs/bools.bend as Bo
import ./digits.bend as Dg
import ./numbers.bend as Nu
import ./nearest.bend as Ne
import ./finish.bend as Fi
import ./round.bend as Ro
import ./put.bend as Pu
import ./rounded.bend as Rd
import ./meet.bend as Mt
import ./class.bend as Cl
import ./view.bend as Vi
import ./state.bend as St
import ./law.bend as Lw
import ./floats.bend as Fls
import ./common.bend as Cm
import ../../../../../Shared/proofs/nums.bend as Nms

# Rounding to an integer: floor, ceil and trunc
# =============================================

# what Float.whole computes, given away (0 or 1) and x
def Whole.mid(+aw: U32, +x: U32) -> U32:
  +u = O.Left(1, Wo.Bits(U32.sub(150, Vi.Field(x))))
  +w = U32.and(x, U32.sub(u, 1))
  U32.add(U32.sub(x, w), Me.Pick(U32.and(aw, Me.Bit(U32.is_ne(w, 0))), u, 0))

def Whole(+aw: U32, +x: U32) -> U32:
  Bool.pick(U32, U32.is_lt(Vi.Abs(x), 1258291200),
    Bool.pick(U32, U32.is_lt(Vi.Abs(x), 1065353216),
      U32.or(Vi.Sig(x), Me.Pick(U32.and(aw, Me.Bit(U32.is_ne(Vi.Abs(x), 0))), 1065353216, 0)),
      Whole.mid(aw, x)),
    Bool.pick(U32, U32.is_lt(2139095040, Vi.Abs(x)), 2143289344, x))

# Run of Float.whole
# ------------------

def run(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +away: Sh.Exp, +aw: U32, +r: U32,
  ha1: R.Is(away, St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m, aw),
  ha2: R.Is(away, St.V(o, xl, xh, yl, yh, xl, O.Left(1, Wo.Bits(U32.sub(150, Vi.Field(xl)))), U32.and(xl, U32.sub(O.Left(1, Wo.Bits(U32.sub(150, Vi.Field(xl)))), 1)), fs, fe, fm), m, aw),
  +e: {Whole(aw, xl) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Float.whole(away), 0, 0, St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m)):
  +sm = U32.or(Vi.Sig(xl), Me.Pick(U32.and(aw, Me.Bit(U32.is_ne(Vi.Abs(xl), 0))), 1065353216, 0))
  +b1 = Bool.pick(U32, U32.is_lt(Vi.Abs(xl), 1065353216), sm, Whole.mid(aw, xl))
  +b2 = Bool.pick(U32, U32.is_lt(2139095040, Vi.Abs(xl)), 2143289344, xl)
  +c_sm = Ma.Let(Ma.RL(), Ma.Join(Ma.And(Ma.X(), Ma.Sign()), Ma.Or0(Ma.And(away, Ma.Ne(Ma.Abs(Ma.X()), Ma.K(0))), Ma.K(1065353216))), Ma.End())
  +c_md = Ma.Let(Ma.U(), Ma.Shift(Sh.Bin.shl{}, Ma.K(1), Ma.Sub(Ma.K(150), Ma.And(Ma.Shr(Ma.X(), 23), Ma.K(255)))),
            Ma.Let(Ma.W(), Ma.And(Ma.X(), Ma.Sub(Ma.V(Ma.U()), Ma.K(1))),
              Ma.Let(Ma.RL(), Ma.Add(Ma.Sub(Ma.X(), Ma.V(Ma.W())), Ma.Or0(Ma.And(away, Ma.Ne(Ma.V(Ma.W()), Ma.K(0))), Ma.V(Ma.U()))), Ma.End())))
  St.if.bit(e0 => St.Ends(o, m, r, e0), Ma.Lt(Ma.Abs(Ma.X()), Ma.K(1258291200)),
    Sh.Code.if{Ma.Lt(Ma.Abs(Ma.X()), Ma.K(1065353216)), c_sm, c_md, Ma.End()},
    Sh.Code.if{Ma.Lt(Ma.Inf(), Ma.Abs(Ma.X())), Ma.Float.nan(), Ma.End(), Ma.End()}, Ma.End(),
    St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m, U32.is_lt(Vi.Abs(xl), 1258291200), {==},
    +y0 =>
      +e1 = St.pick.yes(U32.is_lt(Vi.Abs(xl), 1258291200), b1, b2, r, y0, e)
      St.if.bit(e1 => St.Ends(o, m, r, R.Then(e1, Ma.End(), 0, 0)), Ma.Lt(Ma.Abs(Ma.X()), Ma.K(1065353216)), c_sm, c_md, Ma.End(),
        St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m, U32.is_lt(Vi.Abs(xl), 1065353216), {==},
        +y1 =>
          R.set(e2 => St.Ends(o, m, r, R.Then(R.Then(e2, Ma.End(), 0, 0), Ma.End(), 0, 0)), Ma.RL(),
            Ma.Join(Ma.And(Ma.X(), Ma.Sign()), Ma.Or0(Ma.And(away, Ma.Ne(Ma.Abs(Ma.X()), Ma.K(0))), Ma.K(1065353216))), Ma.End(), 0, 0,
            St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m, sm,
            R.bin(Sh.Bin.or{}, Ma.And(Ma.X(), Ma.Sign()), Ma.Or0(Ma.And(away, Ma.Ne(Ma.Abs(Ma.X()), Ma.K(0))), Ma.K(1065353216)),
              St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m, Vi.Sig(xl), Me.Pick(U32.and(aw, Me.Bit(U32.is_ne(Vi.Abs(xl), 0))), 1065353216, 0), sm, {==},
              R.pick(Ma.And(away, Ma.Ne(Ma.Abs(Ma.X()), Ma.K(0))), Ma.K(1065353216), Ma.K(0),
                St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m, U32.and(aw, Me.Bit(U32.is_ne(Vi.Abs(xl), 0))), 1065353216, 0,
                R.bin(Sh.Bin.and{}, away, Ma.Ne(Ma.Abs(Ma.X()), Ma.K(0)), St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m, aw, Me.Bit(U32.is_ne(Vi.Abs(xl), 0)), U32.and(aw, Me.Bit(U32.is_ne(Vi.Abs(xl), 0))), ha1, {==}, {==}), {==}, {==}), {==}),
            St.ends(o, m, xl, xh, yl, yh, sm, u, w, fs, fe, fm, r, St.pick.yes(U32.is_lt(Vi.Abs(xl), 1065353216), sm, Whole.mid(aw, xl), r, y1, e1))),
        +y1 =>
          +u2 = O.Left(1, Wo.Bits(U32.sub(150, Vi.Field(xl))))
          +w2 = U32.and(xl, U32.sub(u2, 1))
          R.set(e2 => St.Ends(o, m, r, R.Then(R.Then(e2, Ma.End(), 0, 0), Ma.End(), 0, 0)), Ma.U(),
            Ma.Shift(Sh.Bin.shl{}, Ma.K(1), Ma.Sub(Ma.K(150), Ma.And(Ma.Shr(Ma.X(), 23), Ma.K(255)))),
            Ma.Let(Ma.W(), Ma.And(Ma.X(), Ma.Sub(Ma.V(Ma.U()), Ma.K(1))), Ma.Let(Ma.RL(), Ma.Add(Ma.Sub(Ma.X(), Ma.V(Ma.W())), Ma.Or0(Ma.And(away, Ma.Ne(Ma.V(Ma.W()), Ma.K(0))), Ma.V(Ma.U()))), Ma.End())),
            0, 0, St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m, u2,
            R.bin(Sh.Bin.shl{}, Ma.K(1), Ma.And(Ma.Sub(Ma.K(150), Ma.And(Ma.Shr(Ma.X(), 23), Ma.K(255))), Ma.K(31)),
              St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m, 1, U32.and(U32.sub(150, Vi.Field(xl)), 31), u2, {==}, {==}, Wo.shl(1, U32.sub(150, Vi.Field(xl)))),
          R.set(e2 => St.Ends(o, m, r, R.Then(R.Then(e2, Ma.End(), 0, 0), Ma.End(), 0, 0)), Ma.RL(),
            Ma.Add(Ma.Sub(Ma.X(), Ma.V(Ma.W())), Ma.Or0(Ma.And(away, Ma.Ne(Ma.V(Ma.W()), Ma.K(0))), Ma.V(Ma.U()))), Ma.End(),
            0, 0, St.V(o, xl, xh, yl, yh, xl, u2, w2, fs, fe, fm), m, Whole.mid(aw, xl),
            R.bin(Sh.Bin.add{}, Ma.Sub(Ma.X(), Ma.V(Ma.W())), Ma.Or0(Ma.And(away, Ma.Ne(Ma.V(Ma.W()), Ma.K(0))), Ma.V(Ma.U())),
              St.V(o, xl, xh, yl, yh, xl, u2, w2, fs, fe, fm), m, U32.sub(xl, w2), Me.Pick(U32.and(aw, Me.Bit(U32.is_ne(w2, 0))), u2, 0), Whole.mid(aw, xl), {==},
              R.pick(Ma.And(away, Ma.Ne(Ma.V(Ma.W()), Ma.K(0))), Ma.V(Ma.U()), Ma.K(0),
                St.V(o, xl, xh, yl, yh, xl, u2, w2, fs, fe, fm), m, U32.and(aw, Me.Bit(U32.is_ne(w2, 0))), u2, 0,
                R.bin(Sh.Bin.and{}, away, Ma.Ne(Ma.V(Ma.W()), Ma.K(0)), St.V(o, xl, xh, yl, yh, xl, u2, w2, fs, fe, fm), m, aw, Me.Bit(U32.is_ne(w2, 0)), U32.and(aw, Me.Bit(U32.is_ne(w2, 0))), ha2, {==}, {==}), {==}, {==}), {==}),
            St.ends(o, m, xl, xh, yl, yh, Whole.mid(aw, xl), u2, w2, fs, fe, fm, r, St.pick.no(U32.is_lt(Vi.Abs(xl), 1065353216), sm, Whole.mid(aw, xl), r, y1, e1))))),
    +y0 =>
      +e1 = St.pick.no(U32.is_lt(Vi.Abs(xl), 1258291200), b1, b2, r, y0, e)
      St.if.bit(e1 => St.Ends(o, m, r, R.Then(e1, Ma.End(), 0, 0)), Ma.Lt(Ma.Inf(), Ma.Abs(Ma.X())), Ma.Float.nan(), Ma.End(), Ma.End(),
        St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m, U32.is_lt(2139095040, Vi.Abs(xl)), {==},
        +y1 => St.ends(o, m, xl, xh, yl, yh, 2143289344, u, w, fs, fe, fm, r, St.pick.yes(U32.is_lt(2139095040, Vi.Abs(xl)), 2143289344, xl, r, y1, e1)),
        +y1 => St.ends(o, m, xl, xh, yl, yh, xl, u, w, fs, fe, fm, r, St.pick.no(U32.is_lt(2139095040, Vi.Abs(xl)), 2143289344, xl, r, y1, e1))))

# Direction
# ---------

def Away(d: Fl.Float.Dir, s: Bool) -> Bool:
  match d:
    case Fl.Float.Dir.floor{}: s
    case Fl.Float.Dir.ceil{}: Bool.not(s)
    case Fl.Float.Dir.trunc{}: False{}
    case Fl.Float.Dir.nearest{}: False{}

def Dir.code(d: Fl.Float.Dir) -> U32:
  match d:
    case Fl.Float.Dir.floor{}: 76
    case Fl.Float.Dir.ceil{}: 77
    case Fl.Float.Dir.trunc{}: 78
    case Fl.Float.Dir.nearest{}: 78

def dir.up(d: Fl.Float.Dir, s: Bool, rest: Bool, half: Bool, odd: Bool, no_near: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}) ->
  {Fl.Float.Dir.is_up(d, s, rest, half, odd) == Bool.and(Away(d, s), Bool.or(rest, half)) : Bool}:
  match d:
    case Fl.Float.Dir.floor{}: {==}
    case Fl.Float.Dir.ceil{}: {==}
    case Fl.Float.Dir.trunc{}: {==}
    case Fl.Float.Dir.nearest{}: Empty.absurd({Fl.Float.Dir.is_up(Fl.Float.Dir.nearest{}, s, rest, half, odd) == Bool.and(False{}, Bool.or(rest, half)) : Bool}, no_near({==}))

def away.eq(d: Fl.Float.Dir, s: Bool, no_near: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}) ->
  {Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, Me.Bit(s)))) == Me.Bit(Away(d, s)) : U32}:
  match d s:
    case Fl.Float.Dir.floor{} True{}: {==}
    case Fl.Float.Dir.floor{} False{}: {==}
    case Fl.Float.Dir.ceil{} True{}: {==}
    case Fl.Float.Dir.ceil{} False{}: {==}
    case Fl.Float.Dir.trunc{} True{}: {==}
    case Fl.Float.Dir.trunc{} False{}: {==}
    case Fl.Float.Dir.nearest{} _: Empty.absurd({Me.Bit(U32.is_eq(Dir.code(Fl.Float.Dir.nearest{}), U32.sub(77, Me.Bit(s)))) == Me.Bit(Away(Fl.Float.Dir.nearest{}, s)) : U32}, no_near({==}))

# Shifting and losing bits
# ------------------------

def lose.halved(+d: Nat, +g: Nat) -> Dg.Eq(Q.halved(2n, Dg.Lose(d, Q.times2(2n, g))), Q.halved(d, g)):
  %Equal.sym(Nat, Q.halved(2n, Dg.Lose(d, Q.times2(2n, g))), Q.halved(2n+d, Q.times2(2n, g)), Dg.halved.lose(1n, d, Q.times2(2n, g))) : Dg.Eq(_, Q.halved(d, g))
  %Equal.sym(Nat, Q.halved(Nat.add(2n, d), Q.times2(2n, g)), Q.halved(d, Q.halved(2n, Q.times2(2n, g))), Dg.halved.add(2n, d, Q.times2(2n, g))) : Dg.Eq(_, Q.halved(d, g))
  Equal.cong(Nat, Nat, x => Q.halved(d, x), Q.halved(2n, Q.times2(2n, g)), g, Dg.halved.times2(2n, g))

def lost.step(k: Nat, +g: Nat) -> {Bool.or(Dg.Lost(k, g), Q.odd(Q.halved(k, g))) == Dg.Lost(1n+k, g) : Bool}:
  match k:
    case 0n: Equal.sym(Bool, Bool.or(Q.odd(g), False{}), Q.odd(g), K.or.f(Q.odd(g)))
    case 1n++p:
      %Equal.sym(Bool, Bool.or(Bool.or(Q.odd(g), Dg.Lost(p, Q.half(g))), Q.odd(Q.halved(p, Q.half(g)))),
        Bool.or(Q.odd(g), Bool.or(Dg.Lost(p, Q.half(g)), Q.odd(Q.halved(p, Q.half(g))))),
        Dg.or.assoc(Q.odd(g), Dg.Lost(p, Q.half(g)), Q.odd(Q.halved(p, Q.half(g))))) : {_ == Dg.Lost(2n+p, g) : Bool}
      Equal.cong(Bool, Bool, x => Bool.or(Q.odd(g), x), Bool.or(Dg.Lost(p, Q.half(g)), Q.odd(Q.halved(p, Q.half(g)))), Dg.Lost(1n+p, Q.half(g)), lost.step(p, Q.half(g)))

def lose.two(+r: Nat, +g: Nat) -> Dg.Eq(Dg.Lose(2n+r, Q.times2(2n, g)), Dg.Lose(r, g)):
  %Equal.sym(Nat, Dg.Lose(Nat.add(2n, r), Q.times2(2n, g)), Dg.Lose(r, Dg.Lose(2n, Q.times2(2n, g))), Dg.lose.add(2n, r, Q.times2(2n, g))) : Dg.Eq(_, Dg.Lose(r, g))
  Equal.cong(Nat, Nat, x => Dg.Lose(r, x), Dg.Lose(2n, Q.times2(2n, g)), g, Dg.lose.times2(2n, g))

def lose.lost.r(r: Nat, +g: Nat) -> {Bool.or(Q.odd(Dg.Lose(r, g)), Q.odd(Q.half(Dg.Lose(r, g)))) == Dg.Lost(2n+r, g) : Bool}:
  match r:
    case 0n:
      %Equal.sym(Bool, Bool.or(Q.odd(Q.half(g)), False{}), Q.odd(Q.half(g)), K.or.f(Q.odd(Q.half(g)))) : {Bool.or(Q.odd(g), Q.odd(Q.half(g))) == Bool.or(Q.odd(g), _) : Bool}
      {==}
    case 1n++q:
      %Equal.sym(Nat, Dg.Lose(1n+q, g), Dg.Jam(Dg.Lost(1n+q, g), Q.halved(1n+q, g)), Dg.lose.is(q, g)) : {Bool.or(Q.odd(_), Q.odd(Q.half(_))) == Dg.Lost(3n+q, g) : Bool}
      %Equal.sym(Bool, Q.odd(Dg.Jam(Dg.Lost(1n+q, g), Q.halved(1n+q, g))), Bool.or(Dg.Lost(1n+q, g), Q.odd(Q.halved(1n+q, g))), Dg.jam.odd(Dg.Lost(1n+q, g), Q.halved(1n+q, g))) :
        {Bool.or(_, Q.odd(Q.half(Dg.Jam(Dg.Lost(1n+q, g), Q.halved(1n+q, g))))) == Dg.Lost(3n+q, g) : Bool}
      %Equal.sym(Nat, Q.half(Dg.Jam(Dg.Lost(1n+q, g), Q.halved(1n+q, g))), Q.half(Q.halved(1n+q, g)), Dg.half.jam(Dg.Lost(1n+q, g), Q.halved(1n+q, g))) :
        {Bool.or(Bool.or(Dg.Lost(1n+q, g), Q.odd(Q.halved(1n+q, g))), Q.odd(_)) == Dg.Lost(3n+q, g) : Bool}
      %Equal.sym(Bool, Bool.or(Dg.Lost(1n+q, g), Q.odd(Q.halved(1n+q, g))), Dg.Lost(2n+q, g), lost.step(1n+q, g)) :
        {Bool.or(_, Q.odd(Q.half(Q.halved(1n+q, g)))) == Dg.Lost(3n+q, g) : Bool}
      %Dg.halved.add(1n+q, 1n, g) : {Bool.or(Dg.Lost(2n+q, g), Q.odd(_)) == Dg.Lost(3n+q, g) : Bool}
      %K.add.comm(1n, 1n+q) : {Bool.or(Dg.Lost(2n+q, g), Q.odd(Q.halved(_, g))) == Dg.Lost(3n+q, g) : Bool}
      lost.step(2n+q, g)

def lose.lost(p: Nat, +g: Nat) -> {Bool.or(Q.odd(Dg.Lose(1n+p, Q.times2(2n, g))), Q.odd(Q.half(Dg.Lose(1n+p, Q.times2(2n, g))))) == Dg.Lost(1n+p, g) : Bool}:
  match p:
    case 0n:
      %Equal.sym(Bool, Q.odd(Nat.double(Nat.double(g))), False{}, Dg.odd.double(Nat.double(g))) : {Bool.or(Q.odd(Dg.Jam(_, Q.half(Nat.double(Nat.double(g))))), Q.odd(Q.half(Dg.Jam(_, Q.half(Nat.double(Nat.double(g))))))) == Bool.or(Q.odd(g), False{}) : Bool}
      %Equal.sym(Nat, Q.half(Nat.double(Nat.double(g))), Nat.double(g), Dg.half.double(Nat.double(g))) : {Bool.or(Q.odd(_), Q.odd(Q.half(_))) == Bool.or(Q.odd(g), False{}) : Bool}
      %Equal.sym(Bool, Q.odd(Nat.double(g)), False{}, Dg.odd.double(g)) : {Bool.or(_, Q.odd(Q.half(Nat.double(g)))) == Bool.or(Q.odd(g), False{}) : Bool}
      %Equal.sym(Nat, Q.half(Nat.double(g)), g, Dg.half.double(g)) : {Q.odd(_) == Bool.or(Q.odd(g), False{}) : Bool}
      Equal.sym(Bool, Bool.or(Q.odd(g), False{}), Q.odd(g), K.or.f(Q.odd(g)))
    case 1n++r:
      %Equal.sym(Nat, Dg.Lose(2n+r, Q.times2(2n, g)), Dg.Lose(r, g), lose.two(r, g)) : {Bool.or(Q.odd(_), Q.odd(Q.half(_))) == Dg.Lost(2n+r, g) : Bool}
      lose.lost.r(r, g)

def lost.all(+d: Nat, +g: Nat, +hz: Dg.Eq(Q.halved(d, g), 0n), +nz: {Nat.is_eq(g, 0n) == False{} : Bool}) -> {Dg.Lost(d, g) == True{} : Bool}:
  Cm.not.false(Dg.Lost(d, g),
    Equal.trans(Bool, Bool.not(Dg.Lost(d, g)), Nat.is_eq(Q.times2(d, Q.halved(d, g)), g), False{},
      Equal.sym(Bool, Nat.is_eq(Q.times2(d, Q.halved(d, g)), g), Bool.not(Dg.Lost(d, g)), Ro.lost(d, g)),
      (%Equal.sym(Nat, Q.halved(d, g), 0n, hz) : {Nat.is_eq(Q.times2(d, _), g) == False{} : Bool};
       %Equal.sym(Nat, Q.times2(d, 0n), 0n, Cm.times2.zero(d)) : {Nat.is_eq(_, g) == False{} : Bool};
       Equal.trans(Bool, Nat.is_eq(0n, g), Nat.is_eq(g, 0n), False{}, Q.neq.sym(0n, g), nz))))

def pick.inc(b: Bool, +i: Nat) -> {Bool.pick(Word(Nms.n24()), b, Word.inc(Nms.n24(), N.from(Nms.n24(), i)), N.from(Nms.n24(), i)) == N.from(Nms.n24(), Nat.add(Fi.One(b), i)) : Word(Nms.n24())}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def integral.step(+d: Fl.Float.Dir, +s: Bool, +g: Nat, +p: Nat, +fg: Ne.Fits(Nms.n24(), g), no_near: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}) ->
  {Fl.Float.Real.integral.of(d, Nms.n24(), s, Fl.Float.shr_jam(1n+p, Nms.n26(), WCon{False{}, WCon{False{}, N.from(Nms.n24(), g)}})) ==
    Fl.Float.Real{s, N.from(Nms.n24(), Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<Nms.n24()>}:
  +t = Dg.Lose(1n+p, Q.times2(2n, g))
  %Q.from.bit(False{}, g, Nms.n24()) : {Fl.Float.Real.integral.of(d, Nms.n24(), s, Fl.Float.shr_jam(1n+p, Nms.n26(), WCon{False{}, _})) == Fl.Float.Real{s, N.from(Nms.n24(), Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<Nms.n24()>}
  %Q.from.bit(False{}, Nat.double(g), Nms.n25()) : {Fl.Float.Real.integral.of(d, Nms.n24(), s, Fl.Float.shr_jam(1n+p, Nms.n26(), _)) == Fl.Float.Real{s, N.from(Nms.n24(), Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<Nms.n24()>}
  %Equal.sym(Word(Nms.n26()), Fl.Float.shr_jam(1n+p, Nms.n26(), N.from(Nms.n26(), Q.times2(2n, g))), N.from(Nms.n26(), t), Ne.lose.word(1n+p, Nms.n25(), Q.times2(2n, g), Q.fits.double(Nat.double(g), Nms.n25(), Q.fits.double(g, Nms.n24(), fg)))) :
    {Fl.Float.Real.integral.of(d, Nms.n24(), s, _) == Fl.Float.Real{s, N.from(Nms.n24(), Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<Nms.n24()>}
  %Equal.sym(Word(Nms.n26()), N.from(Nms.n26(), t), WCon{Q.odd(t), N.from(Nms.n25(), Q.half(t))}, Q.from.half(t, Nms.n25())) :
    {Fl.Float.Real.integral.of(d, Nms.n24(), s, _) == Fl.Float.Real{s, N.from(Nms.n24(), Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<Nms.n24()>}
  %Equal.sym(Word(Nms.n25()), N.from(Nms.n25(), Q.half(t)), WCon{Q.odd(Q.half(t)), N.from(Nms.n24(), Q.half(Q.half(t)))}, Q.from.half(Q.half(t), Nms.n24())) :
    {Fl.Float.Real.integral.of(d, Nms.n24(), s, WCon{Q.odd(t), _}) == Fl.Float.Real{s, N.from(Nms.n24(), Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<Nms.n24()>}
  %Equal.sym(Bool, Fl.Float.Dir.is_up(d, s, Q.odd(t), Q.odd(Q.half(t)), Fl.Float.lsb(Nms.n24(), N.from(Nms.n24(), Q.halved(2n, t)))), Bool.and(Away(d, s), Bool.or(Q.odd(t), Q.odd(Q.half(t)))), dir.up(d, s, Q.odd(t), Q.odd(Q.half(t)), Fl.Float.lsb(Nms.n24(), N.from(Nms.n24(), Q.halved(2n, t))), no_near)) :
    {Fl.Float.Real{s, Bool.pick(Word(Nms.n24()), _, Word.inc(Nms.n24(), N.from(Nms.n24(), Q.halved(2n, t))), N.from(Nms.n24(), Q.halved(2n, t))), 65536} == Fl.Float.Real{s, N.from(Nms.n24(), Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<Nms.n24()>}
  %Equal.sym(Bool, Bool.or(Q.odd(t), Q.odd(Q.half(t))), Dg.Lost(1n+p, g), lose.lost(p, g)) :
    {Fl.Float.Real{s, Bool.pick(Word(Nms.n24()), Bool.and(Away(d, s), _), Word.inc(Nms.n24(), N.from(Nms.n24(), Q.halved(2n, t))), N.from(Nms.n24(), Q.halved(2n, t))), 65536} == Fl.Float.Real{s, N.from(Nms.n24(), Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<Nms.n24()>}
  %Equal.sym(Nat, Q.halved(2n, t), Q.halved(1n+p, g), lose.halved(1n+p, g)) :
    {Fl.Float.Real{s, Bool.pick(Word(Nms.n24()), Bool.and(Away(d, s), Dg.Lost(1n+p, g)), Word.inc(Nms.n24(), N.from(Nms.n24(), _)), N.from(Nms.n24(), _)), 65536} == Fl.Float.Real{s, N.from(Nms.n24(), Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<Nms.n24()>}
  Equal.cong(Word(Nms.n24()), Fl.Float.Real<Nms.n24()>, w => Fl.Float.Real{s, w, 65536},
    Bool.pick(Word(Nms.n24()), Bool.and(Away(d, s), Dg.Lost(1n+p, g)), Word.inc(Nms.n24(), N.from(Nms.n24(), Q.halved(1n+p, g))), N.from(Nms.n24(), Q.halved(1n+p, g))),
    N.from(Nms.n24(), Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))),
    pick.inc(Bool.and(Away(d, s), Dg.Lost(1n+p, g)), Q.halved(1n+p, g)))

# Exact rounding
# --------------

def keep.four(+m: Nat) -> Dg.Eq(Fi.Keep(Q.times2(2n, m)), m):
  %Equal.sym(Nat, Q.half(Nat.double(Nat.double(m))), Nat.double(m), Dg.half.double(Nat.double(m))) : Dg.Eq(Nat.add(Fi.One(Bool.and(Q.odd(_), Bool.or(Q.odd(Nat.double(Nat.double(m))), Q.odd(Q.half(_))))), Q.half(_)), m)
  %Equal.sym(Bool, Q.odd(Nat.double(m)), False{}, Dg.odd.double(m)) : Dg.Eq(Nat.add(Fi.One(Bool.and(_, Bool.or(Q.odd(Nat.double(Nat.double(m))), Q.odd(Q.half(Nat.double(m)))))), Q.half(Nat.double(m))), m)
  Dg.half.double(m)

def exact.of(+s: Bool, +b: Nat, +k0: Nat, +j: Nat, +i: Nat, +q: U32, +c: Nat, +hc: {c == U32.to_nat(65410) : Nat},
  +top: Dg.Top(k0, i), +ej: Dg.Eq(Nat.add(k0, j), Nms.n23()), +lb: Li.Le(b, Nms.n253()), +eq: {U32.add(q, Gr.U(k0)) == Gr.U(Nat.add(b, c)) : U32}) ->
  {Mt.Out(Nms.n24(), Mt.Num(Nms.n23(), s, i, q)) == Vi.X(s, Cl.Size(b, Q.times2(j, i))) : U32}:
  +lk = Li.le([k0, j], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n23()}}], Li.E.v{0n}, Li.E.k{Nms.n23()}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, [k0, j]), Li.Ev(Li.E.k{Nms.n23()}, [k0, j]), ej), Unit{}), {==})
  +fi = {(%K.le.sub(1n+k0, Nms.n24(), lk) : Ne.Fits(_, i); N.fits.more(1n+k0, Nat.sub(Nms.n24(), 1n+k0), i, Dg.fits.of(k0, i, top))) : Ne.Fits(Nms.n24(), i)}
  +fx = Su.fits.sum(b, c, Nms.n30(), N.fits.le(Nms.n30(), b, Nms.n253(), lb, {==}), Cm.k.fits30(65410, c, hc, {==}))
  +m = Q.times2(j, i)
  +tm = {(%ej : Dg.Top(_, m); Dg.top.times2(k0, j, i, top)) : Dg.Top(Nms.n23(), m)}
  +t = Q.times2(2n, m)
  +ft = Q.fits.double(Nat.double(m), Nms.n25(), Q.fits.double(m, Nms.n24(), Dg.fits.of(Nms.n23(), m, tm)))
  +e25 = Li.eq([k0, j], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n23()}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.v{1n}}}, Li.E.k{Nms.n25()}, (ej, Unit{}), {==}, {==})
  +dl = {(%e25 : Dg.Eq(Dg.Lose(k0, Q.times2(_, i)), t);
      %Equal.sym(Nat, Q.times2(Nat.add(k0, 2n+j), i), Q.times2(2n+j, Q.times2(k0, i)), Dg.times2.add(k0, 2n+j, i)) : Dg.Eq(Dg.Lose(k0, _), t);
      %Dg.times2.swap(k0, 2n+j, i) : Dg.Eq(Dg.Lose(k0, _), t);
      %Equal.sym(Nat, Dg.Lose(k0, Q.times2(k0, Q.times2(2n+j, i))), Q.times2(2n+j, i), Dg.lose.times2(k0, Q.times2(2n+j, i))) : Dg.Eq(_, t);
      %K.add.comm(j, 2n) : Dg.Eq(Q.times2(_, i), t);
      Dg.times2.add(j, 2n, i)) : Dg.Eq(Dg.Lose(k0, Q.times2(Nms.n25(), i)), t)}
  %Equal.sym(U32, Mt.Out(Nms.n24(), Mt.Num(Nms.n23(), s, i, q)), U32{Ne.Near(s, k0, i, q)}, Mt.out.num(Nms.n23(), s, i, q, k0, Nat.add(b, c), top, fi, lk, fx, eq)) : {_ == Vi.X(s, Cl.Size(b, m)) : U32}
  %Equal.sym(Nat, Dg.Lose(k0, Q.times2(Nms.n25(), i)), t, dl) : {U32{Fl.Float.round.final(Nms.n23(), 8n, s, N.from(Nms.n26(), _), U32.sub(U32.add(q, Gr.U(k0)), 25))} == Vi.X(s, Cl.Size(b, m)) : U32}
  %Equal.sym(Fi.Bits(), Fl.Float.round.final(Nms.n23(), 8n, s, N.from(Nms.n26(), t), U32.sub(U32.add(q, Gr.U(k0)), 25)), Fi.Final(s, t, Gr.U(Nat.add(b, c)), U32.max(Gr.U(Nat.add(b, c)), 65410)),
    Fi.final.x(s, t, Nat.add(b, c), U32.sub(U32.add(q, Gr.U(k0)), 25),
      (%eq : {U32.add(U32.sub(U32.add(q, Gr.U(k0)), 25), 25) == _ : U32};
       Gr.eq([k0], [q], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{25}}, Gr.G.k{25}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.v{0n}}}, {==})))) : {U32{_} == Vi.X(s, Cl.Size(b, m)) : U32}
  %Equal.sym(Fi.Bits(), Fi.Final(s, t, Gr.U(Nat.add(b, c)), U32.max(Gr.U(Nat.add(b, c)), 65410)), Fi.Done(s, b, t),
    Fi.normal(s, t, b, c, ft, Rd.is.c(c, hc), Nu.small(Nms.n31(), Nat.add(b, c), {==}, fx))) : {U32{_} == Vi.X(s, Cl.Size(b, m)) : U32}
  %Equal.sym(Nat, Fi.Keep(t), m, keep.four(m)) : {U32{Bool.pick(Fi.Bits(), U32.is_ge(Gr.U(Nat.add(b, Q.halved(Nms.n23(), _))), 255), Fi.Inf(s), Fi.Float(s, Cl.Size(b, _)))} == Vi.X(s, Cl.Size(b, m)) : U32}
  %Equal.sym(Nat, Q.halved(Nms.n23(), m), 1n, tm) : {U32{Bool.pick(Fi.Bits(), U32.is_ge(Gr.U(Nat.add(b, _)), 255), Fi.Inf(s), Fi.Float(s, Cl.Size(b, m)))} == Vi.X(s, Cl.Size(b, m)) : U32}
  %Equal.sym(Bool, U32.is_ge(Gr.U(Nat.add(b, 1n)), 255), False{},
    Nu.ge.no(Nat.add(b, 1n), Nms.n255(), N.fits.le(Nms.n32(), Nat.add(b, 1n), Nms.n254(), Li.le([b], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n253()}}], Li.E.a{Li.E.v{0n}, Li.E.k{1n}}, Li.E.k{Nms.n254()}, (lb, Unit{}), {==}), {==}), {==},
      Li.le([b], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n253()}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{1n}}}, Li.E.k{Nms.n255()}, (lb, Unit{}), {==}))) : {U32{Bool.pick(Fi.Bits(), _, Fi.Inf(s), Fi.Float(s, Cl.Size(b, m)))} == Vi.X(s, Cl.Size(b, m)) : U32}
  {==}

# Bitwise mask for 1 <= k <= 23
# -----------------------------

def dec.zero(k: Nat, +p: Nat) ->
  {Word.adc(Nat.add(k, 1n+p), W.cat(k, 1n+p, Word.zero(k), WCon{True{}, Word.zero(p)}), Word.zero(Nat.add(k, 1n+p)), True{}, False{}) == W.cat(k, 1n+p, W.ones(k), Word.zero(1n+p)) : Word(Nat.add(k, 1n+p))}:
  match k:
    case 0n:
      W.con.eq(p, False{}, Word.adc(p, Word.zero(p), Word.zero(p), True{}, True{}), Word.zero(p), W.sbc.zero(p, Word.zero(p)))
    case 1n+q:
      W.con.eq(Nat.add(q, 1n+p), True{}, Word.adc(Nat.add(q, 1n+p), W.cat(q, 1n+p, Word.zero(q), WCon{True{}, Word.zero(p)}), Word.zero(Nat.add(q, 1n+p)), True{}, False{}), W.cat(q, 1n+p, W.ones(q), Word.zero(1n+p)), dec.zero(q, p))

def sub.one(q: Nat, +p: Nat) ->
  {Word.sub(Nat.add(1n+q, 1n+p), W.cat(1n+q, 1n+p, Word.zero(1n+q), WCon{True{}, Word.zero(p)}), N.from(Nat.add(1n+q, 1n+p), 1n)) == W.cat(1n+q, 1n+p, W.ones(1n+q), Word.zero(1n+p)) : Word(Nat.add(1n+q, 1n+p))}:
  W.con.eq(Nat.add(q, 1n+p), True{}, Word.adc(Nat.add(q, 1n+p), W.cat(q, 1n+p, Word.zero(q), WCon{True{}, Word.zero(p)}), Word.zero(Nat.add(q, 1n+p)), True{}, False{}), W.cat(q, 1n+p, W.ones(q), Word.zero(1n+p)), dec.zero(q, p))

def rem.zero(+k: Nat, +g: Nat) -> {Nat.is_eq(N.to(k, N.from(k, g)), 0n) == Bool.not(Dg.Lost(k, g)) : Bool}:
  %Cm.eq.self.add(Q.times2(k, Q.halved(k, g)), N.to(k, N.from(k, g))) : {_ == Bool.not(Dg.Lost(k, g)) : Bool}
  %Equal.sym(Nat, Nat.add(Q.times2(k, Q.halved(k, g)), N.to(k, N.from(k, g))), g, Cm.split(k, g)) : {Nat.is_eq(Q.times2(k, Q.halved(k, g)), _) == Bool.not(Dg.Lost(k, g)) : Bool}
  Ro.lost(k, g)

# Carry on incrementing a 1+k0-bit number
# ---------------------------------------

def inc.carry.odd(b: Bool, +p: Nat, +i: Nat, +h1: Dg.Top(1n+p, i), +h2: Dg.Eq(Q.halved(1n+p, 1n+i), 2n), +e: {Q.odd(i) == b : Bool},
  ih: @+h1: Dg.Top(p, Q.half(i)) -> @+h2: Dg.Eq(Q.halved(p, 1n+Q.half(i)), 2n) -> Dg.Eq(1n+Q.half(i), Q.times2(1n+p, 1n))) -> Dg.Eq(1n+i, Q.times2(2n+p, 1n)):
  match b:
    case False{}:
      +ei = {(%Q.halves(i) : Dg.Eq(1n+_, Q.bit(True{}, Q.half(i))); %Equal.sym(Bool, Q.odd(i), False{}, e) : Dg.Eq(1n+Q.bit(_, Q.half(i)), Q.bit(True{}, Q.half(i))); {==}) : Dg.Eq(1n+i, Q.bit(True{}, Q.half(i)))}
      +eh = Equal.trans(Nat, Q.half(1n+i), Q.half(Q.bit(True{}, Q.half(i))), Q.half(i), Equal.cong(Nat, Nat, x => Q.half(x), 1n+i, Q.bit(True{}, Q.half(i)), ei), Q.bit.half(True{}, Q.half(i)))
      K.zero.succ(Dg.Eq(1n+i, Q.times2(2n+p, 1n)), 0n,
        Equal.cong(Nat, Nat, x => K.pred(x), 1n, 2n,
          Equal.trans(Nat, 1n, Q.halved(p, Q.half(i)), 2n, Equal.sym(Nat, Q.halved(p, Q.half(i)), 1n, h1),
            Equal.trans(Nat, Q.halved(p, Q.half(i)), Q.halved(p, Q.half(1n+i)), 2n, Equal.cong(Nat, Nat, x => Q.halved(p, x), Q.half(i), Q.half(1n+i), Equal.sym(Nat, Q.half(1n+i), Q.half(i), eh)), h2))))
    case True{}:
      +ei = {(%Q.halves(i) : Dg.Eq(1n+_, Nat.double(1n+Q.half(i))); %Equal.sym(Bool, Q.odd(i), True{}, e) : Dg.Eq(1n+Q.bit(_, Q.half(i)), Nat.double(1n+Q.half(i))); {==}) : Dg.Eq(1n+i, Nat.double(1n+Q.half(i)))}
      +eh = Equal.trans(Nat, Q.half(1n+i), Q.half(Nat.double(1n+Q.half(i))), 1n+Q.half(i), Equal.cong(Nat, Nat, x => Q.half(x), 1n+i, Nat.double(1n+Q.half(i)), ei), Dg.half.double(1n+Q.half(i)))
      %Equal.sym(Nat, 1n+i, Nat.double(1n+Q.half(i)), ei) : Dg.Eq(_, Q.times2(2n+p, 1n))
      %Q.times2.out(1n+p, 1n) : Dg.Eq(Nat.double(1n+Q.half(i)), _)
      Equal.cong(Nat, Nat, x => Nat.double(x), 1n+Q.half(i), Q.times2(1n+p, 1n), ih(h1)((%eh : Dg.Eq(Q.halved(p, _), 2n); h2)))

def inc.carry(k0: Nat, +i: Nat, +h1: Dg.Top(k0, i), +h2: Dg.Eq(Q.halved(k0, 1n+i), 2n)) -> Dg.Eq(1n+i, Q.times2(1n+k0, 1n)):
  match k0:
    case 0n:
      %Equal.sym(Nat, i, 1n, h1) : Dg.Eq(1n+_, 2n)
      {==}
    case 1n++p:
      inc.carry.odd(Q.odd(i), p, i, h1, h2, {==}, +a => +b => inc.carry(p, Q.half(i), a, b))

def inc.split.of(n: Nat, +k0: Nat, +i: Nat, +h1: Dg.Top(k0, i), +e: Dg.Eq(Q.halved(k0, 1n+i), n)) -> Either<&2, &2, Dg.Top(k0, 1n+i), Dg.Eq(1n+i, Q.times2(1n+k0, 1n))>:
  match n:
    case 0n:
      +le = Dg.halved.mono(k0, i, 1n+i, K.le.succ(i, i, K.le.refl(i)))
      K.ff(Either<&2, &2, Dg.Top(k0, 1n+i), Dg.Eq(1n+i, Q.times2(1n+k0, 1n))>, (%h1 : Li.Le(_, 0n); %e : Li.Le(Q.halved(k0, i), _); le))
    case 1n:
      Inl{e}
    case 2n:
      Inr{inc.carry(k0, i, h1, e)}
    case 3n+m:
      +le = Dg.halved.next(k0, i)
      K.ff(Either<&2, &2, Dg.Top(k0, 1n+i), Dg.Eq(1n+i, Q.times2(1n+k0, 1n))>, (%e : Li.Le(_, 2n); %h1 : Li.Le(Q.halved(k0, 1n+i), 1n+_); le))

def inc.split(+k0: Nat, +i: Nat, +h1: Dg.Top(k0, i)) -> Either<&2, &2, Dg.Top(k0, 1n+i), Dg.Eq(1n+i, Q.times2(1n+k0, 1n))>:
  inc.split.of(Q.halved(k0, 1n+i), k0, i, h1, {==})

# Pure theorem: Whole matches Float.integral
# ------------------------------------------

def pick.and(a: Bool, b: Bool, +x: U32, +y: U32) -> {Me.Pick(U32.and(Me.Bit(a), Me.Bit(b)), x, y) == Bool.pick(U32, Bool.and(a, b), x, y) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def num.eq.high(+e: Nat, +g: Nat, +h: {Bool.or(Nat.is_eq(e, 0n), Nat.is_eq(Q.halved(Nms.n23(), g), 1n)) == True{} : Bool}, +l: Li.Le(1n, e)) -> Dg.Top(Nms.n23(), g):
  K.eq.nat(Q.halved(Nms.n23(), g), 1n, (%Vi.is.zero.no(e, l) : {Bool.or(_, Nat.is_eq(Q.halved(Nms.n23(), g), 1n)) == True{} : Bool}; h))

def size.high(+e: Nat, +g: Nat, +h: Dg.Top(Nms.n23(), g)) -> Dg.Eq(Q.halved(Nms.n23(), Cl.Size(e, g)), 1n+e):
  %Equal.sym(Nat, Q.halved(Nms.n23(), Cl.Size(e, g)), Nat.add(e, Q.halved(Nms.n23(), g)), Dg.halved.sum(Nms.n23(), e, g)) : Dg.Eq(_, 1n+e)
  %Equal.sym(Nat, Q.halved(Nms.n23(), g), 1n, h) : Dg.Eq(Nat.add(e, _), 1n+e)
  K.add.comm(e, 1n)

def size.cmp(+e: Nat, +g: Nat, +c: Nat, +ha: Ne.Fits(Nms.n31(), Cl.Size(e, g)), +hc: Ne.Fits(8n, c)) ->
  {U32.cmp(Gr.U(Cl.Size(e, g)), U32{Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), 0n), N.from(9n, c))}) == W.seq(Nat.cmp(Q.halved(Nms.n23(), Cl.Size(e, g)), c), Nat.cmp(N.to(Nms.n23(), N.from(Nms.n23(), Cl.Size(e, g))), 0n)) : Cmp}:
  %Cm.split(Nms.n23(), Cl.Size(e, g)) :
    {U32.cmp(Gr.U(_), U32{Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), 0n), N.from(9n, c))}) == W.seq(Nat.cmp(Q.halved(Nms.n23(), Cl.Size(e, g)), c), Nat.cmp(N.to(Nms.n23(), N.from(Nms.n23(), Cl.Size(e, g))), 0n)) : Cmp}
  Vi.cmp(Q.halved(Nms.n23(), Cl.Size(e, g)), N.to(Nms.n23(), N.from(Nms.n23(), Cl.Size(e, g))), c, 0n, Dg.halved.fits(Nms.n23(), 8n, Cl.Size(e, g), ha), D.fits.to(Nms.n23(), N.from(Nms.n23(), Cl.Size(e, g))), hc, {==})

def seq.ge(a: Cmp, -b: Cmp, h: {Cmp.is_lt(a) == False{} : Bool}) -> {Cmp.is_lt(W.seq(a, b)) == Bool.and(Cmp.is_eq(a), Cmp.is_lt(b)) : Bool}:
  match a:
    case LT{}:
      K.ft({True{} == False{} : Bool}, h)
    case EQ{}:
      {==}
    case GT{}:
      {==}

def size.lt(+e: Nat, +g: Nat, +c: Nat, +ha: Ne.Fits(Nms.n31(), Cl.Size(e, g)), +hc: Ne.Fits(8n, c), +hl: Li.Le(1n+Q.halved(Nms.n23(), Cl.Size(e, g)), c)) ->
  {U32.is_lt(Gr.U(Cl.Size(e, g)), U32{Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), 0n), N.from(9n, c))}) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(Gr.U(Cl.Size(e, g)), U32{Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), 0n), N.from(9n, c))}), W.seq(Nat.cmp(Q.halved(Nms.n23(), Cl.Size(e, g)), c), Nat.cmp(N.to(Nms.n23(), N.from(Nms.n23(), Cl.Size(e, g))), 0n)), size.cmp(e, g, c, ha, hc)) :
    {Cmp.is_lt(_) == True{} : Bool}
  %Equal.sym(Cmp, Nat.cmp(Q.halved(Nms.n23(), Cl.Size(e, g)), c), LT{}, Vi.lt.cmp(Q.halved(Nms.n23(), Cl.Size(e, g)), c, hl)) : {Cmp.is_lt(W.seq(_, Nat.cmp(N.to(Nms.n23(), N.from(Nms.n23(), Cl.Size(e, g))), 0n))) == True{} : Bool}
  {==}

def nat.lt.zero(n: Nat) -> {Cmp.is_lt(Nat.cmp(n, 0n)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def size.ge(+e: Nat, +g: Nat, +c: Nat, +ha: Ne.Fits(Nms.n31(), Cl.Size(e, g)), +hc: Ne.Fits(8n, c), +hl: Li.Le(c, Q.halved(Nms.n23(), Cl.Size(e, g)))) ->
  {U32.is_lt(Gr.U(Cl.Size(e, g)), U32{Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), 0n), N.from(9n, c))}) == False{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(Gr.U(Cl.Size(e, g)), U32{Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), 0n), N.from(9n, c))}), W.seq(Nat.cmp(Q.halved(Nms.n23(), Cl.Size(e, g)), c), Nat.cmp(N.to(Nms.n23(), N.from(Nms.n23(), Cl.Size(e, g))), 0n)), size.cmp(e, g, c, ha, hc)) :
    {Cmp.is_lt(_) == False{} : Bool}
  %Equal.sym(Bool, Cmp.is_lt(W.seq(Nat.cmp(Q.halved(Nms.n23(), Cl.Size(e, g)), c), Nat.cmp(N.to(Nms.n23(), N.from(Nms.n23(), Cl.Size(e, g))), 0n))),
    Bool.and(Cmp.is_eq(Nat.cmp(Q.halved(Nms.n23(), Cl.Size(e, g)), c)), Cmp.is_lt(Nat.cmp(N.to(Nms.n23(), N.from(Nms.n23(), Cl.Size(e, g))), 0n))),
    seq.ge(Nat.cmp(Q.halved(Nms.n23(), Cl.Size(e, g)), c), Nat.cmp(N.to(Nms.n23(), N.from(Nms.n23(), Cl.Size(e, g))), 0n), Q.nle(c, Q.halved(Nms.n23(), Cl.Size(e, g)), hl))) : {_ == False{} : Bool}
  %Equal.sym(Bool, Cmp.is_lt(Nat.cmp(N.to(Nms.n23(), N.from(Nms.n23(), Cl.Size(e, g))), 0n)), False{}, nat.lt.zero(N.to(Nms.n23(), N.from(Nms.n23(), Cl.Size(e, g))))) : {Bool.and(Cmp.is_eq(Nat.cmp(Q.halved(Nms.n23(), Cl.Size(e, g)), c)), _) == False{} : Bool}
  K.and.f(Cmp.is_eq(Nat.cmp(Q.halved(Nms.n23(), Cl.Size(e, g)), c)))

def low.add(+c0: Nat, +k: Nat, +c1: Nat, +hc0: {65387 == Gr.U(c0) : U32}, +f0: Ne.Fits(Nms.n30(), c0), +fk: Ne.Fits(Nms.n30(), k), +hc1: {U32.add(65387, Gr.U(k)) == Gr.U(c1) : U32}, +f1: Nu.Fits(c1)) -> Dg.Eq(Nat.add(c0, k), c1):
  +fa = Su.fits.sum(c0, k, Nms.n30(), f0, fk)
  %Nu.to(Nat.add(c0, k), Nu.small(Nms.n31(), Nat.add(c0, k), {==}, fa)) : Dg.Eq(_, c1)
  %Nu.to(c1, f1) : Dg.Eq(U32.to_nat(Gr.U(Nat.add(c0, k))), _)
  Equal.cong(U32, Nat, u => U32.to_nat(u), Gr.U(Nat.add(c0, k)), Gr.U(c1),
    Equal.trans(U32, Gr.U(Nat.add(c0, k)), U32.add(Gr.U(c0), Gr.U(k)), Gr.U(c1), Gr.nat(c0, k),
      (%hc0 : {U32.add(_, Gr.U(k)) == Gr.U(c1) : U32}; hc1)))

def pure.big.ge(+e: Nat, +c0: Nat, +c1: Nat, +most: Li.Le(e, Nms.n253()), +ge: Li.Le(Nms.n149(), e), +h0: {c0 == U32.to_nat(65387) : Nat}, +h1: {c1 == U32.to_nat(65536) : Nat}) ->
  {U32.is_ge(Vi.Low(e), 65536) == True{} : Bool}:
  +e0 = Cm.k.eq(65387, c0, h0)
  +f0 = Cm.k.fits30(65387, c0, h0, {==})
  +e1 = {(%Equal.sym(Nat, c1, U32.to_nat(65536), h1) : {65536 == Gr.U(_) : U32}; Nu.of(65536)) : {65536 == Gr.U(c1) : U32}}
  +f1 = {(%Equal.sym(Nat, c1, U32.to_nat(65536), h1) : Nu.Fits(_); Nu.to.fits(65536)) : Nu.Fits(c1)}
  +sum = low.add(c0, Nms.n149(), c1, e0, f0, {==}, e1, f1)
  +fa = Su.fits.sum(e, c0, Nms.n30(), N.fits.le(Nms.n30(), e, Nms.n253(), most, {==}), f0)
  %Equal.sym(U32, 65387, Gr.U(c0), e0) : {U32.is_ge(U32.add(Gr.U(e), _), 65536) == True{} : Bool}
  %Gr.nat(e, c0) : {U32.is_ge(_, 65536) == True{} : Bool}
  %Equal.sym(U32, 65536, Gr.U(c1), e1) : {U32.is_ge(Gr.U(Nat.add(e, c0)), _) == True{} : Bool}
  Nu.ge.yes(Nat.add(e, c0), c1, Nu.small(Nms.n31(), Nat.add(e, c0), {==}, fa), f1,
    Li.le([e, c0, c1], [Li.Two{Li.E.k{Nms.n149()}, Li.E.v{0n}}, Li.Two{Li.E.v{2n}, Li.E.a{Li.E.v{1n}, Li.E.k{Nms.n149()}}}], Li.E.v{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}},
      (ge, (Li.eq.le(Li.Ev(Li.E.v{2n}, [e, c0, c1]), Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.k{Nms.n149()}}, [e, c0, c1]), Equal.sym(Nat, Nat.add(c0, Nms.n149()), c1, sum)), Unit{})), {==}))

def pure.big.eq(+e: Nat, +c: Nat, +hc: {c == U32.to_nat(65410) : Nat}) -> {U32.add(Vi.Low(e), 23) == Gr.U(Nat.add(e, c)) : U32}:
  %Equal.sym(U32, 65410, Gr.U(c), Rd.is.c(c, hc)) : {U32.add(Vi.Low(e), 23) == Gr.U(Nat.add(e, c)) : U32}
  Equal.trans(U32, U32.add(U32.add(Gr.U(e), 65387), 23), U32.add(Gr.U(e), 65410), Gr.U(Nat.add(e, c)),
    Gr.eq([e], [], Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65387}}, Gr.G.k{23}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65410}}, {==}),
    (%Equal.sym(U32, 65410, Gr.U(c), Rd.is.c(c, hc)) : {U32.add(Gr.U(e), _) == Gr.U(Nat.add(e, c)) : U32}; Equal.sym(U32, Gr.U(Nat.add(e, c)), U32.add(Gr.U(e), Gr.U(c)), Gr.nat(e, c))))

# Case 1: e >= 149 (already an integer)
def pure.big(+d: Fl.Float.Dir, +s: Bool, +e: Nat, +g: Nat, +aw: U32, +h: Vi.Number<Vi.X(s, Cl.Size(e, g)), s, e, g>, +ge: Li.Le(Nms.n149(), e)) ->
  {Whole(aw, Vi.X(s, Cl.Size(e, g))) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}:
  match h:
    case Vi.Number{_, _, +fits, +most, +all, _, +full, _, _, +less}:
      +top = num.eq.high(e, g, full, Li.le([e], [Li.Two{Li.E.k{Nms.n149()}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (ge, Unit{}), {==}))
      +sh = size.high(e, g, top)
      +nlt = size.ge(e, g, Nms.n150(), all, {==}, (%Equal.sym(Nat, Q.halved(Nms.n23(), Cl.Size(e, g)), 1n+e, sh) : Li.Le(Nms.n150(), _); Li.le([e], [Li.Two{Li.E.k{Nms.n149()}, Li.E.v{0n}}], Li.E.k{Nms.n150()}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, (ge, Unit{}), {==})))
      +ninf = Cm.u32.lt.flip(Vi.Abs(Vi.X(s, Cl.Size(e, g))), 2139095040, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Vi.Abs(Vi.X(s, Cl.Size(e, g))), 2139095040), LT{}, less))
      %Equal.sym(U32, Vi.Abs(Vi.X(s, Cl.Size(e, g))), Gr.U(Cl.Size(e, g)), Vi.abs(s, Cl.Size(e, g), all)) :
        {Bool.pick(U32, U32.is_lt(_, 1258291200), Bool.pick(U32, U32.is_lt(_, 1065353216), U32.or(Vi.Sig(Vi.X(s, Cl.Size(e, g))), Me.Pick(U32.and(aw, Me.Bit(U32.is_ne(_, 0))), 1065353216, 0)), Whole.mid(aw, Vi.X(s, Cl.Size(e, g)))), Bool.pick(U32, U32.is_lt(2139095040, _), 2143289344, Vi.X(s, Cl.Size(e, g)))) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(Bool, U32.is_lt(Gr.U(Cl.Size(e, g)), 1258291200), False{}, nlt) :
        {Bool.pick(U32, _, Bool.pick(U32, U32.is_lt(Gr.U(Cl.Size(e, g)), 1065353216), U32.or(Vi.Sig(Vi.X(s, Cl.Size(e, g))), Me.Pick(U32.and(aw, Me.Bit(U32.is_ne(Gr.U(Cl.Size(e, g)), 0))), 1065353216, 0)), Whole.mid(aw, Vi.X(s, Cl.Size(e, g)))), Bool.pick(U32, U32.is_lt(2139095040, Gr.U(Cl.Size(e, g))), 2143289344, Vi.X(s, Cl.Size(e, g)))) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Vi.abs(s, Cl.Size(e, g), all) :
        {Bool.pick(U32, U32.is_lt(2139095040, _), 2143289344, Vi.X(s, Cl.Size(e, g))) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(Vi.X(s, Cl.Size(e, g)))), False{}, ninf) :
        {Bool.pick(U32, _, 2143289344, Vi.X(s, Cl.Size(e, g))) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      +qge = pure.big.ge(e, U32.to_nat(65387), U32.to_nat(65536), most, ge, {==}, {==})
      %Equal.sym(Bool, U32.is_ge(Vi.Low(e), 65536), True{}, qge) :
        {Vi.X(s, Cl.Size(e, g)) == Mt.Out(Nms.n24(), Fl.Float.Class.num{Fl.Float.normalize.if(Nms.n24(), _, Fl.Float.Real{s, N.from(Nms.n24(), g), Vi.Low(e)}, u => Fl.Float.Real.integral.of(d, Nms.n24(), s, Fl.Float.shr_jam(U32.to_nat(U32.min(U32.sub(65536, Vi.Low(e)), 26)), Nms.n26(), WCon{False{}, WCon{False{}, N.from(Nms.n24(), g)}})))}) : U32}
      Equal.sym(U32, Mt.Out(Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e))), Vi.X(s, Cl.Size(e, g)),
        exact.of(s, e, Nms.n23(), 0n, g, Vi.Low(e), U32.to_nat(65410), {==}, top, {==}, most,
          pure.big.eq(e, U32.to_nat(65410), {==})))

# Case 2: e <= 125 (0 < |x| < 1)
# ------------------------------

def low.lt(+e: Nat, +c0: Nat, +c1: Nat, +lt: Li.Le(1n+e, Nms.n149()), +h0: {c0 == U32.to_nat(65387) : Nat}, +h1: {c1 == U32.to_nat(65536) : Nat}) ->
  {U32.is_ge(Vi.Low(e), 65536) == False{} : Bool}:
  +e0 = Cm.k.eq(65387, c0, h0)
  +f0 = Cm.k.fits30(65387, c0, h0, {==})
  +e1 = {(%Equal.sym(Nat, c1, U32.to_nat(65536), h1) : {65536 == Gr.U(_) : U32}; Nu.of(65536)) : {65536 == Gr.U(c1) : U32}}
  +f1 = {(%Equal.sym(Nat, c1, U32.to_nat(65536), h1) : Nu.Fits(_); Nu.to.fits(65536)) : Nu.Fits(c1)}
  +sum = low.add(c0, Nms.n149(), c1, e0, f0, {==}, e1, f1)
  +fa = Su.fits.sum(e, c0, Nms.n30(), N.fits.le(Nms.n30(), e, Nms.n149(), Li.le([e], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n149()}}], Li.E.v{0n}, Li.E.k{Nms.n149()}, (lt, Unit{}), {==}), {==}), f0)
  %Equal.sym(U32, 65387, Gr.U(c0), e0) : {U32.is_ge(U32.add(Gr.U(e), _), 65536) == False{} : Bool}
  %Gr.nat(e, c0) : {U32.is_ge(_, 65536) == False{} : Bool}
  %Equal.sym(U32, 65536, Gr.U(c1), e1) : {U32.is_ge(Gr.U(Nat.add(e, c0)), _) == False{} : Bool}
  Nu.ge.no(Nat.add(e, c0), c1, Nu.small(Nms.n31(), Nat.add(e, c0), {==}, fa), f1,
    Li.le([e, c0, c1], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n149()}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.k{Nms.n149()}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n},
      (lt, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.k{Nms.n149()}}, [e, c0, c1]), Li.Ev(Li.E.v{2n}, [e, c0, c1]), sum), Unit{})), {==}))

def low.sub(+e: Nat, +k: Nat, +ek: Dg.Eq(Nat.add(e, k), Nms.n149())) -> {U32.sub(65536, Vi.Low(e)) == Gr.U(k) : U32}:
  %Equal.sym(U32, Gr.U(Nms.n149()), Gr.U(Nat.add(e, k)), Equal.cong(Nat, U32, x => Gr.U(x), Nms.n149(), Nat.add(e, k), Equal.sym(Nat, Nat.add(e, k), Nms.n149(), ek))) :
    {U32.sub(65536, U32.add(Gr.U(e), 65387)) == Gr.U(k) : U32}
  %Equal.sym(U32, 65536, U32.add(65387, Gr.U(Nat.add(e, k))),
    (%Equal.sym(Nat, Nat.add(e, k), Nms.n149(), ek) : {65536 == U32.add(65387, Gr.U(_)) : U32}; {==})) :
    {U32.sub(_, U32.add(Gr.U(e), 65387)) == Gr.U(k) : U32}
  Gr.eq([e, k], [], Gr.G.s{Gr.G.a{Gr.G.k{65387}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65387}}}, Gr.G.n{Li.E.v{1n}}, {==})

def small.one(s: Bool) -> {U32.or(Ro.Sign(s), 1065353216) == Mt.Out(Nms.n24(), Mt.Num(Nms.n23(), s, 1n, 65536)) : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def small.out(b: Bool, +s: Bool) -> {U32.or(Ro.Sign(s), Bool.pick(U32, b, 1065353216, 0)) == Mt.Out(Nms.n24(), Mt.Num(Nms.n23(), s, Fi.One(b), 65536)) : U32}:
  match b:
    case True{}:
      small.one(s)
    case False{}:
      Equal.trans(U32, U32.or(Ro.Sign(s), 0), Ro.Sign(s), Mt.Out(Nms.n24(), Mt.Num(Nms.n23(), s, 0n, 65536)),
        H.u32.or.zero(Ro.Sign(s)), Equal.sym(U32, Mt.Out(Nms.n24(), Mt.Num(Nms.n23(), s, 0n, 65536)), Ro.Sign(s), Mt.out.none(Nms.n23(), s, 65536)))

def min.u32(c: Bool, +a: Nat, +b: Nat, +fa: Nu.Fits(a), +fb: Nu.Fits(b), +e: {Nat.is_lt(a, b) == c : Bool}) ->
  {U32.min(Gr.U(a), Gr.U(b)) == Gr.U(Bool.pick(Nat, c, a, b)) : U32}:
  match c:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(Gr.U(a), Gr.U(b)), True{}, Equal.trans(Bool, U32.is_lt(Gr.U(a), Gr.U(b)), Nat.is_lt(a, b), True{}, Nu.lt(a, b, fa, fb), e)) :
        {Bool.pick(U32, _, Gr.U(a), Gr.U(b)) == Gr.U(a) : U32}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_lt(Gr.U(a), Gr.U(b)), False{}, Equal.trans(Bool, U32.is_lt(Gr.U(a), Gr.U(b)), Nat.is_lt(a, b), False{}, Nu.lt(a, b, fa, fb), e)) :
        {Bool.pick(U32, _, Gr.U(a), Gr.U(b)) == Gr.U(b) : U32}
      {==}

def halved.more(+k: Nat, +m: Nat, +g: Nat, +l: Li.Le(k, m), +fg: Ne.Fits(k, g)) -> Dg.Eq(Q.halved(m, g), 0n):
  %K.le.sub(k, m, l) : Dg.Eq(Q.halved(_, g), 0n)
  %Equal.sym(Nat, Q.halved(Nat.add(k, Nat.sub(m, k)), g), Q.halved(Nat.sub(m, k), Q.halved(k, g)), Dg.halved.add(k, Nat.sub(m, k), g)) : Dg.Eq(_, 0n)
  %Equal.sym(Nat, Q.halved(k, g), 0n, Cl.none(k, g, fg)) : Dg.Eq(Q.halved(Nat.sub(m, k), _), 0n)
  Dg.halved.zero(Nat.sub(m, k))

def small.sh.fits(c: Bool, +k: Nat, +fk: Nu.Fits(k)) -> Nu.Fits(Bool.pick(Nat, c, k, Nms.n26())):
  match c:
    case True{}:
      fk
    case False{}:
      {==}

def small.sh.le(c: Bool, +k: Nat, +lk: Li.Le(Nms.n24(), k), +e: {Nat.is_lt(k, Nms.n26()) == c : Bool}) -> K.P2(Li.Le(Nms.n24(), Bool.pick(Nat, c, k, Nms.n26())), Li.Le(Bool.pick(Nat, c, k, Nms.n26()), Nms.n26())):
  match c:
    case True{}:
      (lk, K.lt.weak(k, Nms.n26(), e))
    case False{}:
      ({==}, {==})

def small.sh(+k: Nat, +lk: Li.Le(Nms.n24(), k), +fk: Nu.Fits(k)) -> K.P2(Li.Le(Nms.n24(), U32.to_nat(U32.min(Gr.U(k), 26))), Li.Le(U32.to_nat(U32.min(Gr.U(k), 26)), Nms.n26())):
  +c = Nat.is_lt(k, Nms.n26())
  +m = Bool.pick(Nat, c, k, Nms.n26())
  +em = min.u32(c, k, Nms.n26(), fk, {==}, {==})
  +fm = small.sh.fits(c, k, fk)
  +et = Equal.trans(Nat, U32.to_nat(U32.min(Gr.U(k), 26)), U32.to_nat(Gr.U(m)), m, Equal.cong(U32, Nat, u => U32.to_nat(u), U32.min(Gr.U(k), 26), Gr.U(m), em), Nu.to(m, fm))
  (%Equal.sym(Nat, U32.to_nat(U32.min(Gr.U(k), 26)), m, et) : K.P2(Li.Le(Nms.n24(), _), Li.Le(_, Nms.n26())); small.sh.le(c, k, lk, {==}))

def small.step(+d: Fl.Float.Dir, +s: Bool, +g: Nat, +sh: Nat, +fg: Ne.Fits(Nms.n24(), g), +nz: {Nat.is_eq(g, 0n) == False{} : Bool}, +l24: Li.Le(Nms.n24(), sh), no_near: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}) ->
  {Fl.Float.Real.integral.of(d, Nms.n24(), s, Fl.Float.shr_jam(sh, Nms.n26(), WCon{False{}, WCon{False{}, N.from(Nms.n24(), g)}})) == Fl.Float.Real{s, N.from(Nms.n24(), Fi.One(Away(d, s))), 65536} : Fl.Float.Real<Nms.n24()>}:
  +p = Nat.sub(sh, 1n)
  +ep = K.le.sub(1n, sh, Li.le([sh], [Li.Two{Li.E.k{Nms.n24()}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (l24, Unit{}), {==}))
  +hz = halved.more(Nms.n24(), sh, g, l24, fg)
  +hl = lost.all(sh, g, hz, nz)
  %ep : {Fl.Float.Real.integral.of(d, Nms.n24(), s, Fl.Float.shr_jam(_, Nms.n26(), WCon{False{}, WCon{False{}, N.from(Nms.n24(), g)}})) == Fl.Float.Real{s, N.from(Nms.n24(), Fi.One(Away(d, s))), 65536} : Fl.Float.Real<Nms.n24()>}
  %Equal.sym(Fl.Float.Real<Nms.n24()>, Fl.Float.Real.integral.of(d, Nms.n24(), s, Fl.Float.shr_jam(1n+p, Nms.n26(), WCon{False{}, WCon{False{}, N.from(Nms.n24(), g)}})),
    Fl.Float.Real{s, N.from(Nms.n24(), Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536}, integral.step(d, s, g, p, fg, no_near)) :
    {_ == Fl.Float.Real{s, N.from(Nms.n24(), Fi.One(Away(d, s))), 65536} : Fl.Float.Real<Nms.n24()>}
  %Equal.sym(Nat, 1n+p, sh, ep) : {Fl.Float.Real{s, N.from(Nms.n24(), Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(_, g))), Q.halved(_, g))), 65536} == Fl.Float.Real{s, N.from(Nms.n24(), Fi.One(Away(d, s))), 65536} : Fl.Float.Real<Nms.n24()>}
  %Equal.sym(Nat, Q.halved(sh, g), 0n, hz) : {Fl.Float.Real{s, N.from(Nms.n24(), Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(sh, g))), _)), 65536} == Fl.Float.Real{s, N.from(Nms.n24(), Fi.One(Away(d, s))), 65536} : Fl.Float.Real<Nms.n24()>}
  %Equal.sym(Bool, Dg.Lost(sh, g), True{}, hl) : {Fl.Float.Real{s, N.from(Nms.n24(), Nat.add(Fi.One(Bool.and(Away(d, s), _)), 0n)), 65536} == Fl.Float.Real{s, N.from(Nms.n24(), Fi.One(Away(d, s))), 65536} : Fl.Float.Real<Nms.n24()>}
  %Equal.sym(Bool, Bool.and(Away(d, s), True{}), Away(d, s), K.and.t(Away(d, s))) : {Fl.Float.Real{s, N.from(Nms.n24(), Nat.add(Fi.One(_), 0n)), 65536} == Fl.Float.Real{s, N.from(Nms.n24(), Fi.One(Away(d, s))), 65536} : Fl.Float.Real<Nms.n24()>}
  %Equal.sym(Nat, Nat.add(Fi.One(Away(d, s)), 0n), Fi.One(Away(d, s)), K.add.zero(Fi.One(Away(d, s)))) : {Fl.Float.Real{s, N.from(Nms.n24(), _), 65536} == Fl.Float.Real{s, N.from(Nms.n24(), Fi.One(Away(d, s))), 65536} : Fl.Float.Real<Nms.n24()>}
  {==}

def pure.small(+d: Fl.Float.Dir, +s: Bool, +e: Nat, +g: Nat, +h: Vi.Number<Vi.X(s, Cl.Size(e, g)), s, e, g>, +le: Li.Le(e, Nms.n125()), no_near: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}) ->
  {Whole(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g))) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}:
  match h:
    case Vi.Number{_, _, +fits, _, +all, +some, _, _, _, _}:
      +hg = Pu.fits.one(Q.halved(Nms.n23(), g), Dg.halved.fits(Nms.n23(), 1n, g, fits))
      +hsum = Dg.halved.sum(Nms.n23(), e, g)
      +h126 = {(%Equal.sym(Nat, Q.halved(Nms.n23(), Cl.Size(e, g)), Nat.add(e, Q.halved(Nms.n23(), g)), hsum) : Li.Le(_, Nms.n126());
        Li.le([e, Q.halved(Nms.n23(), g)], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n125()}}, Li.Two{Li.E.v{1n}, Li.E.k{1n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n126()}, (le, (hg, Unit{})), {==})) : Li.Le(Q.halved(Nms.n23(), Cl.Size(e, g)), Nms.n126())}
      +lt150 = size.lt(e, g, Nms.n150(), all, {==}, Li.le([Q.halved(Nms.n23(), Cl.Size(e, g))], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n126()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n150()}, (h126, Unit{}), {==}))
      +lt127 = size.lt(e, g, Nms.n127(), all, {==}, Li.le([Q.halved(Nms.n23(), Cl.Size(e, g))], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n126()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n127()}, (h126, Unit{}), {==}))
      +nz = Equal.trans(Bool, U32.is_eq(Gr.U(Cl.Size(e, g)), 0), Nat.is_eq(Cl.Size(e, g), 0n), False{}, Nu.eq(Cl.Size(e, g), 0n, Nu.small(Nms.n31(), Cl.Size(e, g), {==}, all), {==}), Cm.size.nz(e, g, some))
      %Equal.sym(U32, Vi.Abs(Vi.X(s, Cl.Size(e, g))), Gr.U(Cl.Size(e, g)), Vi.abs(s, Cl.Size(e, g), all)) :
        {Bool.pick(U32, U32.is_lt(_, 1258291200), Bool.pick(U32, U32.is_lt(_, 1065353216), U32.or(Vi.Sig(Vi.X(s, Cl.Size(e, g))), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(_, 0))), 1065353216, 0)), Whole.mid(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g)))), Bool.pick(U32, U32.is_lt(2139095040, _), 2143289344, Vi.X(s, Cl.Size(e, g)))) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(Bool, U32.is_lt(Gr.U(Cl.Size(e, g)), 1258291200), True{}, lt150) :
        {Bool.pick(U32, _, Bool.pick(U32, U32.is_lt(Gr.U(Cl.Size(e, g)), 1065353216), U32.or(Vi.Sig(Vi.X(s, Cl.Size(e, g))), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(Gr.U(Cl.Size(e, g)), 0))), 1065353216, 0)), Whole.mid(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g)))), Bool.pick(U32, U32.is_lt(2139095040, Gr.U(Cl.Size(e, g))), 2143289344, Vi.X(s, Cl.Size(e, g)))) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(Bool, U32.is_lt(Gr.U(Cl.Size(e, g)), 1065353216), True{}, lt127) :
        {Bool.pick(U32, _, U32.or(Vi.Sig(Vi.X(s, Cl.Size(e, g))), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(Gr.U(Cl.Size(e, g)), 0))), 1065353216, 0)), Whole.mid(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g)))) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(U32, Vi.Sig(Vi.X(s, Cl.Size(e, g))), Ro.Sign(s), Vi.sign(s, Cl.Size(e, g))) :
        {U32.or(_, Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(Bool.not(U32.is_eq(Gr.U(Cl.Size(e, g)), 0)))), 1065353216, 0)) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(Bool, U32.is_eq(Gr.U(Cl.Size(e, g)), 0), False{}, nz) :
        {U32.or(Ro.Sign(s), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(Bool.not(_))), 1065353216, 0)) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(U32, Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(True{})), 1065353216, 0), Bool.pick(U32, Bool.and(Away(d, s), True{}), 1065353216, 0), pick.and(Away(d, s), True{}, 1065353216, 0)) :
        {U32.or(Ro.Sign(s), _) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(Bool, Bool.and(Away(d, s), True{}), Away(d, s), K.and.t(Away(d, s))) :
        {U32.or(Ro.Sign(s), Bool.pick(U32, _, 1065353216, 0)) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      +qlt = low.lt(e, U32.to_nat(65387), U32.to_nat(65536), Li.le([e], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n125()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n149()}, (le, Unit{}), {==}), {==}, {==})
      %Equal.sym(Bool, U32.is_ge(Vi.Low(e), 65536), False{}, qlt) :
        {U32.or(Ro.Sign(s), Bool.pick(U32, Away(d, s), 1065353216, 0)) == Mt.Out(Nms.n24(), Fl.Float.Class.num{Fl.Float.normalize.if(Nms.n24(), _, Fl.Float.Real{s, N.from(Nms.n24(), g), Vi.Low(e)}, u => Fl.Float.Real.integral.of(d, Nms.n24(), s, Fl.Float.shr_jam(U32.to_nat(U32.min(U32.sub(65536, Vi.Low(e)), 26)), Nms.n26(), WCon{False{}, WCon{False{}, N.from(Nms.n24(), g)}})))}) : U32}
      +k = Nat.sub(Nms.n149(), e)
      +ek = K.le.sub(e, Nms.n149(), Li.le([e], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n125()}}], Li.E.v{0n}, Li.E.k{Nms.n149()}, (le, Unit{}), {==}))
      +lk = Li.le([e, k], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n125()}}, Li.Two{Li.E.k{Nms.n149()}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}], Li.E.k{Nms.n24()}, Li.E.v{1n},
        (le, (Li.eq.le(Li.Ev(Li.E.k{Nms.n149()}, [e, k]), Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, [e, k]), Equal.sym(Nat, Nat.add(e, k), Nms.n149(), ek)), Unit{})), {==})
      +fk = N.fits.le(Nms.n32(), k, Nms.n149(), Li.le([e, k], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n149()}}], Li.E.v{1n}, Li.E.k{Nms.n149()},
        (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, [e, k]), Li.Ev(Li.E.k{Nms.n149()}, [e, k]), ek), Unit{}), {==}), {==})
      %Equal.sym(U32, U32.sub(65536, Vi.Low(e)), Gr.U(k), low.sub(e, k, ek)) :
        {U32.or(Ro.Sign(s), Bool.pick(U32, Away(d, s), 1065353216, 0)) == Mt.Out(Nms.n24(), Fl.Float.Class.num{Fl.Float.Real.integral.of(d, Nms.n24(), s, Fl.Float.shr_jam(U32.to_nat(U32.min(_, 26)), Nms.n26(), WCon{False{}, WCon{False{}, N.from(Nms.n24(), g)}}))}) : U32}
      +sh = U32.to_nat(U32.min(Gr.U(k), 26))
      +l24 = K.p2.fst(Li.Le(Nms.n24(), sh), Li.Le(sh, Nms.n26()), small.sh(k, lk, fk))
      %Equal.sym(Fl.Float.Real<Nms.n24()>, Fl.Float.Real.integral.of(d, Nms.n24(), s, Fl.Float.shr_jam(sh, Nms.n26(), WCon{False{}, WCon{False{}, N.from(Nms.n24(), g)}})), Fl.Float.Real{s, N.from(Nms.n24(), Fi.One(Away(d, s))), 65536},
        small.step(d, s, g, sh, fits, some, l24, no_near)) :
        {U32.or(Ro.Sign(s), Bool.pick(U32, Away(d, s), 1065353216, 0)) == Mt.Out(Nms.n24(), Fl.Float.Class.num{_}) : U32}
      small.out(Away(d, s), s)

# Case 3: 126 <= e <= 148 (1 <= |x| < 2^23)
# -----------------------------------------

def field.high.of(+s: Bool, +e: Nat, +t: Nat, +g: Nat, +et: Dg.Eq(1n+e, t), +top: Dg.Top(Nms.n23(), g), +most: Li.Le(e, Nms.n253())) -> {Vi.Field(Vi.X(s, Cl.Size(e, g))) == Gr.U(t) : U32}:
  +f = N.to(Nms.n23(), N.from(Nms.n23(), g))
  +hf = D.fits.to(Nms.n23(), N.from(Nms.n23(), g))
  +h8 = {(%et : Ne.Fits(8n, _); N.fits.le(8n, 1n+e, Nms.n254(), Li.le([e], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n253()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n254()}, (most, Unit{}), {==}), {==})) : Ne.Fits(8n, t)}
  +et2 = {(%Equal.sym(Nat, Q.halved(Nms.n23(), g), 1n, top) : Dg.Eq(Nat.add(e, _), t);
    Equal.trans(Nat, Nat.add(e, 1n), 1n+e, t, K.add.comm(e, 1n), et)) : Dg.Eq(Nat.add(e, Q.halved(Nms.n23(), g)), t)}
  +es = {(%Cm.split(Nms.n23(), g) : Dg.Eq(Cl.Size(e, _), Cl.Size(t, f));
    %Vi.size.lead(e, Q.halved(Nms.n23(), g), f) : Dg.Eq(_, Cl.Size(t, f));
    Equal.cong(Nat, Nat, u => Cl.Size(u, f), Nat.add(e, Q.halved(Nms.n23(), g)), t, et2)) : Dg.Eq(Cl.Size(e, g), Cl.Size(t, f))}
  %Equal.sym(Nat, Cl.Size(e, g), Cl.Size(t, f), es) : {Vi.Field(Vi.X(s, _)) == Gr.U(t) : U32}
  Vi.field(s, t, f, h8, hf)

def field.high(+s: Bool, +e: Nat, +g: Nat, +top: Dg.Top(Nms.n23(), g), +most: Li.Le(e, Nms.n253())) -> {Vi.Field(Vi.X(s, Cl.Size(e, g))) == Gr.U(1n+e) : U32}:
  field.high.of(s, e, 1n+e, g, {==}, top, most)

def mask.sub.w(+k: Nat, +p: Nat, +ek: Dg.Eq(k, 1n+p), +m: Nat) ->
  {Word.sub(Nat.add(k, 1n+m), N.from(Nat.add(k, 1n+m), Q.times2(k, 1n)), N.from(Nat.add(k, 1n+m), 1n)) == W.cat(k, 1n+m, W.ones(k), Word.zero(1n+m)) : Word(Nat.add(k, 1n+m))}:
  %Equal.sym(Word(Nat.add(k, 1n+m)), N.from(Nat.add(k, 1n+m), Q.times2(k, 1n)), W.cat(k, 1n+m, Word.zero(k), WCon{True{}, Word.zero(m)}),
    (%K.add.zero(Q.times2(k, 1n)) : {N.from(Nat.add(k, 1n+m), _) == W.cat(k, 1n+m, Word.zero(k), WCon{True{}, Word.zero(m)}) : Word(Nat.add(k, 1n+m))};
     %Equal.sym(Word(Nat.add(k, 1n+m)), N.from(Nat.add(k, 1n+m), Nat.add(Q.times2(k, 1n), 0n)), W.cat(k, 1n+m, N.from(k, 0n), N.from(1n+m, 1n)), Cl.join(k, 1n+m, 1n, 0n, N.eq.fits(k, 0n, N.to.zero(k)))) :
       {_ == W.cat(k, 1n+m, Word.zero(k), WCon{True{}, Word.zero(m)}) : Word(Nat.add(k, 1n+m))};
     {==})) :
    {Word.sub(Nat.add(k, 1n+m), _, N.from(Nat.add(k, 1n+m), 1n)) == W.cat(k, 1n+m, W.ones(k), Word.zero(1n+m)) : Word(Nat.add(k, 1n+m))}
  %Equal.sym(Nat, k, 1n+p, ek) : {Word.sub(Nat.add(_, 1n+m), W.cat(_, 1n+m, Word.zero(_), WCon{True{}, Word.zero(m)}), N.from(Nat.add(_, 1n+m), 1n)) == W.cat(_, 1n+m, W.ones(_), Word.zero(1n+m)) : Word(Nat.add(_, 1n+m))}
  sub.one(p, m)

def mask.and.w(+k: Nat, +p: Nat, +m: Nat, +hi: Nat, +r: Nat, +ek: Dg.Eq(k, 1n+p), +hr: Ne.Fits(k, r)) ->
  {Word.and(Nat.add(k, 1n+m), N.from(Nat.add(k, 1n+m), Nat.add(Q.times2(k, hi), r)), Word.sub(Nat.add(k, 1n+m), N.from(Nat.add(k, 1n+m), Q.times2(k, 1n)), N.from(Nat.add(k, 1n+m), 1n))) == N.from(Nat.add(k, 1n+m), r) : Word(Nat.add(k, 1n+m))}:
  %Equal.sym(Word(Nat.add(k, 1n+m)), Word.sub(Nat.add(k, 1n+m), N.from(Nat.add(k, 1n+m), Q.times2(k, 1n)), N.from(Nat.add(k, 1n+m), 1n)), W.cat(k, 1n+m, W.ones(k), Word.zero(1n+m)), mask.sub.w(k, p, ek, m)) :
    {Word.and(Nat.add(k, 1n+m), N.from(Nat.add(k, 1n+m), Nat.add(Q.times2(k, hi), r)), _) == N.from(Nat.add(k, 1n+m), r) : Word(Nat.add(k, 1n+m))}
  Vi.mask(k, 1n+m, hi, r, hr)

def mask.and(+s: Bool, +e: Nat, +g: Nat, +k: Nat, +p: Nat, +k0: Nat, +m: Nat, +all: Ne.Fits(Nms.n31(), Cl.Size(e, g)),
  +ek: Dg.Eq(k, 1n+p), +ek0: Dg.Eq(Nat.add(k0, k), Nms.n23()), +em: Dg.Eq(Nat.add(k, 1n+m), Nms.n32())) ->
  {U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(O.Left(1, k), 1)) == Gr.U(N.to(k, N.from(k, g))) : U32}:
  +r = N.to(k, N.from(k, g))
  +hr = D.fits.to(k, N.from(k, g))
  +hi = Nat.add(Q.times2(k0, Cl.High(s, e)), Q.halved(k, g))
  +ea = {(%Equal.sym(Nat, Cl.All(s, Cl.Size(e, g)), Nat.add(Q.times2(Nms.n23(), Cl.High(s, e)), g), Cl.all.parts(s, e, g)) : Dg.Eq(_, Nat.add(Q.times2(k, hi), r));
    %Cm.split(k, g) : Dg.Eq(Nat.add(Q.times2(Nms.n23(), Cl.High(s, e)), _), Nat.add(Q.times2(k, hi), r));
    %ek0 : Dg.Eq(Nat.add(Q.times2(_, Cl.High(s, e)), Nat.add(Q.times2(k, Q.halved(k, g)), r)), Nat.add(Q.times2(k, hi), r));
    %Equal.sym(Nat, Q.times2(Nat.add(k0, k), Cl.High(s, e)), Q.times2(k, Q.times2(k0, Cl.High(s, e))), Dg.times2.add(k0, k, Cl.High(s, e))) : Dg.Eq(Nat.add(_, Nat.add(Q.times2(k, Q.halved(k, g)), r)), Nat.add(Q.times2(k, hi), r));
    %K.add.assoc(Q.times2(k, Q.times2(k0, Cl.High(s, e))), Q.times2(k, Q.halved(k, g)), r) : Dg.Eq(_, Nat.add(Q.times2(k, hi), r));
    Equal.cong(Nat, Nat, x => Nat.add(x, r), Nat.add(Q.times2(k, Q.times2(k0, Cl.High(s, e))), Q.times2(k, Q.halved(k, g))), Q.times2(k, hi),
      Equal.sym(Nat, Q.times2(k, hi), Nat.add(Q.times2(k, Q.times2(k0, Cl.High(s, e))), Q.times2(k, Q.halved(k, g))), Cl.times2.sum(k, Q.times2(k0, Cl.High(s, e)), Q.halved(k, g))))) : Dg.Eq(Cl.All(s, Cl.Size(e, g)), Nat.add(Q.times2(k, hi), r))}
  %Equal.sym(U32, O.Left(1, k), Gr.U(Q.times2(k, 1n)), Nu.left(k, 1n)) : {U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(_, 1)) == Gr.U(r) : U32}
  %Equal.sym(Word(Nms.n32()), Fi.Float(s, Cl.Size(e, g)), N.from(Nms.n32(), Cl.All(s, Cl.Size(e, g))), Cl.all(s, Cl.Size(e, g), all)) : {U32.and(U32{_}, U32.sub(Gr.U(Q.times2(k, 1n)), 1)) == Gr.U(r) : U32}
  %Equal.sym(Nat, Cl.All(s, Cl.Size(e, g)), Nat.add(Q.times2(k, hi), r), ea) : {U32.and(Gr.U(_), U32.sub(Gr.U(Q.times2(k, 1n)), 1)) == Gr.U(r) : U32}
  Equal.cong(Word(Nms.n32()), U32, w => U32{w}, Word.and(Nms.n32(), N.from(Nms.n32(), Nat.add(Q.times2(k, hi), r)), Word.sub(Nms.n32(), N.from(Nms.n32(), Q.times2(k, 1n)), N.from(Nms.n32(), 1n))), N.from(Nms.n32(), r),
    (%em : {Word.and(_, N.from(_, Nat.add(Q.times2(k, hi), r)), Word.sub(_, N.from(_, Q.times2(k, 1n)), N.from(_, 1n))) == N.from(_, r) : Word(_)}; mask.and.w(k, p, m, hi, r, ek, hr)))

def mid.arith.of(up: Bool, +s: Bool, +e: Nat, +k: Nat, +q: Nat, +r: Nat) ->
  {U32.add(U32.sub(Gr.U(Cl.All(s, Cl.Size(e, Nat.add(Q.times2(k, q), r)))), Gr.U(r)), Bool.pick(U32, up, Gr.U(Q.times2(k, 1n)), 0)) == Gr.U(Cl.All(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), q))))) : U32}:
  match up:
    case False{}:
      Gr.eq([Q.times2(Nms.n31(), Fi.One(s)), Q.times2(Nms.n23(), e), Q.times2(k, q), r], [],
        Gr.G.a{Gr.G.s{Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}}, Gr.G.n{Li.E.v{3n}}}, Gr.G.k{0}},
        Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, {==})
    case True{}:
      %Equal.sym(Nat, Q.times2(k, 1n+q), Nat.add(Q.times2(k, 1n), Q.times2(k, q)), Cl.times2.sum(k, 1n, q)) :
        {U32.add(U32.sub(Gr.U(Cl.All(s, Cl.Size(e, Nat.add(Q.times2(k, q), r)))), Gr.U(r)), Gr.U(Q.times2(k, 1n))) == Gr.U(Cl.All(s, Cl.Size(e, _))) : U32}
      Gr.eq([Q.times2(Nms.n31(), Fi.One(s)), Q.times2(Nms.n23(), e), Q.times2(k, q), r, Q.times2(k, 1n)], [],
        Gr.G.a{Gr.G.s{Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}}, Gr.G.n{Li.E.v{3n}}}, Gr.G.n{Li.E.v{4n}}},
        Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{4n}, Li.E.v{2n}}}}}, {==})

def mid.arith(+up: Bool, +s: Bool, +e: Nat, +g: Nat, +k: Nat, +all: Ne.Fits(Nms.n31(), Cl.Size(e, g)), +all2: Ne.Fits(Nms.n31(), Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), Q.halved(k, g)))))) ->
  {U32.add(U32.sub(Vi.X(s, Cl.Size(e, g)), Gr.U(N.to(k, N.from(k, g)))), Bool.pick(U32, up, Gr.U(Q.times2(k, 1n)), 0)) == Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), Q.halved(k, g))))) : U32}:
  +r = N.to(k, N.from(k, g))
  +q = Q.halved(k, g)
  +er = Cm.split(k, g)
  %Equal.sym(Word(Nms.n32()), Fi.Float(s, Cl.Size(e, g)), N.from(Nms.n32(), Cl.All(s, Cl.Size(e, g))), Cl.all(s, Cl.Size(e, g), all)) :
    {U32.add(U32.sub(U32{_}, Gr.U(r)), Bool.pick(U32, up, Gr.U(Q.times2(k, 1n)), 0)) == Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), q)))) : U32}
  %Equal.sym(Word(Nms.n32()), Fi.Float(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), q)))), N.from(Nms.n32(), Cl.All(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), q))))), Cl.all(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), q))), all2)) :
    {U32.add(U32.sub(Gr.U(Cl.All(s, Cl.Size(e, g))), Gr.U(r)), Bool.pick(U32, up, Gr.U(Q.times2(k, 1n)), 0)) == U32{_} : U32}
  %er : {U32.add(U32.sub(Gr.U(Cl.All(s, Cl.Size(e, _))), Gr.U(r)), Bool.pick(U32, up, Gr.U(Q.times2(k, 1n)), 0)) == Gr.U(Cl.All(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), q))))) : U32}
  mid.arith.of(up, s, e, k, q, r)

def mid.round.eq(+e: Nat, +k0: Nat, +c: Nat, +ek: Dg.Eq(Nat.add(e, Nat.sub(Nms.n23(), k0)), Nms.n149()), +lk0: Li.Le(k0, Nms.n23()), +hc: {c == U32.to_nat(65410) : Nat}) ->
  {U32.add(65536, Gr.U(k0)) == Gr.U(Nat.add(e, c)) : U32}:
  +e1 = Rd.is.c(c, hc)
  +sum = Li.eq([e, k0, Nat.sub(Nms.n23(), k0)], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.k{Nms.n23()}}, Li.Two{Li.E.k{Nms.n149()}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}}],
    Li.E.a{Li.E.k{Nms.n126()}, Li.E.v{1n}}, Li.E.v{0n}, (K.le.sub(k0, Nms.n23(), lk0), (Equal.sym(Nat, Nat.add(e, Nat.sub(Nms.n23(), k0)), Nms.n149(), ek), Unit{})), {==}, {==})
  %sum : {U32.add(65536, Gr.U(k0)) == Gr.U(Nat.add(_, c)) : U32}
  %Equal.sym(U32, Gr.U(Nat.add(Nat.add(Nms.n126(), k0), c)), U32.add(Gr.U(Nat.add(Nms.n126(), k0)), Gr.U(c)), Gr.nat(Nat.add(Nms.n126(), k0), c)) : {U32.add(65536, Gr.U(k0)) == _ : U32}
  %e1 : {U32.add(65536, Gr.U(k0)) == U32.add(Gr.U(Nat.add(Nms.n126(), k0)), _) : U32}
  Gr.eq([k0], [], Gr.G.a{Gr.G.k{65536}, Gr.G.n{Li.E.v{0n}}}, Gr.G.a{Gr.G.n{Li.E.a{Li.E.k{Nms.n126()}, Li.E.v{0n}}}, Gr.G.k{65410}}, {==})

def mid.round.carry.size(+e: Nat, +t: Nat, +k: Nat, +p: Nat, +k0: Nat, +i: Nat, +one: Nat, +et: Dg.Eq(1n+e, t), +ho: Dg.Eq(1n, one), +ek: Dg.Eq(k, 1n+p), +e23: Dg.Eq(Nat.add(1n+k0, p), Nms.n23()), +ep: Dg.Eq(1n+i, Q.times2(1n+k0, one))) ->
  Dg.Eq(Cl.Size(t, Q.times2(p, 1n+i)), Cl.Size(e, Q.times2(k, 1n+i))):
  +eb = {(%Equal.sym(Nat, 1n+i, Q.times2(1n+k0, one), ep) : Dg.Eq(Q.times2(p, _), Q.times2(Nms.n23(), one));
    %Dg.times2.add(1n+k0, p, one) : Dg.Eq(_, Q.times2(Nms.n23(), one));
    Equal.cong(Nat, Nat, x => Q.times2(x, one), Nat.add(1n+k0, p), Nms.n23(), e23)) : Dg.Eq(Q.times2(p, 1n+i), Q.times2(Nms.n23(), one))}
  +ec = {(%Equal.sym(Nat, k, 1n+p, ek) : Dg.Eq(Q.times2(_, 1n+i), Nat.add(Q.times2(Nms.n23(), one), Q.times2(Nms.n23(), one)));
    %Q.times2.out(p, 1n+i) : Dg.Eq(_, Nat.add(Q.times2(Nms.n23(), one), Q.times2(Nms.n23(), one)));
    %Equal.sym(Nat, Q.times2(p, 1n+i), Q.times2(Nms.n23(), one), eb) : Dg.Eq(Nat.double(_), Nat.add(Q.times2(Nms.n23(), one), Q.times2(Nms.n23(), one)));
    Q.twice(Q.times2(Nms.n23(), one))) : Dg.Eq(Q.times2(k, 1n+i), Nat.add(Q.times2(Nms.n23(), one), Q.times2(Nms.n23(), one)))}
  +et2 = {(%ho : Dg.Eq(Nat.add(e, _), t); Equal.trans(Nat, Nat.add(e, 1n), 1n+e, t, K.add.comm(e, 1n), et)) : Dg.Eq(Nat.add(e, one), t)}
  %Equal.sym(Nat, Q.times2(p, 1n+i), Q.times2(Nms.n23(), one), eb) : Dg.Eq(Cl.Size(t, _), Cl.Size(e, Q.times2(k, 1n+i)))
  %Equal.sym(Nat, Q.times2(k, 1n+i), Nat.add(Q.times2(Nms.n23(), one), Q.times2(Nms.n23(), one)), ec) : Dg.Eq(Cl.Size(t, Q.times2(Nms.n23(), one)), Cl.Size(e, _))
  %et2 : Dg.Eq(Cl.Size(_, Q.times2(Nms.n23(), one)), Cl.Size(e, Nat.add(Q.times2(Nms.n23(), one), Q.times2(Nms.n23(), one))))
  %Equal.sym(Nat, Q.times2(Nms.n23(), Nat.add(e, one)), Nat.add(Q.times2(Nms.n23(), e), Q.times2(Nms.n23(), one)), Cl.times2.sum(Nms.n23(), e, one)) : Dg.Eq(Nat.add(_, Q.times2(Nms.n23(), one)), Cl.Size(e, Nat.add(Q.times2(Nms.n23(), one), Q.times2(Nms.n23(), one))))
  K.add.assoc(Q.times2(Nms.n23(), e), Q.times2(Nms.n23(), one), Q.times2(Nms.n23(), one))

def mid.round.carry.of(+s: Bool, +e: Nat, +t: Nat, +k: Nat, +p: Nat, +k0: Nat, +i: Nat, +et: Dg.Eq(1n+e, t), +le: Li.Le(e, Nms.n148()), +ek: Dg.Eq(k, 1n+p), +ek0: Dg.Eq(Nat.add(k0, k), Nms.n23()), +ee: Dg.Eq(Nat.add(e, k), Nms.n149()), +ep: Dg.Eq(1n+i, Q.times2(1n+k0, 1n))) ->
  {Mt.Out(Nms.n24(), Mt.Num(Nms.n23(), s, 1n+i, 65536)) == Vi.X(s, Cl.Size(e, Q.times2(k, 1n+i))) : U32}:
  +e23 = Li.eq([k0, p, k], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.k{Nms.n23()}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}],
    Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.k{Nms.n23()}, (ek0, (Equal.sym(Nat, k, 1n+p, ek), Unit{})), {==}, {==})
  +top2 = {(%Equal.sym(Nat, 1n+i, Q.times2(1n+k0, 1n), ep) : Dg.Top(1n+k0, _); Dg.halved.times2(1n+k0, 1n)) : Dg.Top(1n+k0, 1n+i)}
  +lb = {(%et : Li.Le(_, Nms.n253()); Li.le([e], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n148()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n253()}, (le, Unit{}), {==})) : Li.Le(t, Nms.n253())}
  +es = {(%et : Dg.Eq(Nat.add(_, p), Nms.n149());
    Li.eq([e, p, k], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.k{Nms.n149()}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}],
      Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.k{Nms.n149()}, (ee, (Equal.sym(Nat, k, 1n+p, ek), Unit{})), {==}, {==})) : Dg.Eq(Nat.add(t, p), Nms.n149())}
  +eq = mid.round.eq(t, 1n+k0, U32.to_nat(65410),
    (%Equal.sym(Nat, Nat.sub(Nms.n23(), 1n+k0), p,
      Li.eq([Nat.sub(Nms.n23(), 1n+k0), p, k0], [Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{0n}}, Li.E.k{Nms.n23()}}, Li.Two{Li.E.k{Nms.n23()}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{1n}}}],
        Li.E.v{0n}, Li.E.v{1n}, (K.le.sub(1n+k0, Nms.n23(), Li.le([k0, p], [Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.k{Nms.n23()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n23()}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, [k0, p]), Li.Ev(Li.E.k{Nms.n23()}, [k0, p]), e23), Unit{}), {==})), (Equal.sym(Nat, Nat.add(1n+k0, p), Nms.n23(), e23), Unit{})), {==}, {==})) : Dg.Eq(Nat.add(t, _), Nms.n149()); es),
    Li.le([k0, p], [Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.k{Nms.n23()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n23()}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, [k0, p]), Li.Ev(Li.E.k{Nms.n23()}, [k0, p]), e23), Unit{}), {==}), {==})
  +ex = exact.of(s, t, 1n+k0, p, 1n+i, 65536, U32.to_nat(65410), {==}, top2, e23, lb, eq)
  Equal.trans(U32, Mt.Out(Nms.n24(), Mt.Num(Nms.n23(), s, 1n+i, 65536)), Vi.X(s, Cl.Size(t, Q.times2(p, 1n+i))), Vi.X(s, Cl.Size(e, Q.times2(k, 1n+i))), ex,
    Equal.cong(Nat, U32, m => Vi.X(s, m), Cl.Size(t, Q.times2(p, 1n+i)), Cl.Size(e, Q.times2(k, 1n+i)),
      mid.round.carry.size(e, t, k, p, k0, i, 1n, et, {==}, ek, e23, ep)))

def mid.round.carry(+s: Bool, +e: Nat, +k: Nat, +p: Nat, +k0: Nat, +i: Nat, +le: Li.Le(e, Nms.n148()), +ek: Dg.Eq(k, 1n+p), +ek0: Dg.Eq(Nat.add(k0, k), Nms.n23()), +ee: Dg.Eq(Nat.add(e, k), Nms.n149()), +ep: Dg.Eq(1n+i, Q.times2(1n+k0, 1n))) ->
  {Mt.Out(Nms.n24(), Mt.Num(Nms.n23(), s, 1n+i, 65536)) == Vi.X(s, Cl.Size(e, Q.times2(k, 1n+i))) : U32}:
  mid.round.carry.of(s, e, 1n+e, k, p, k0, i, {==}, le, ek, ek0, ee, ep)

def mid.round.inc(+s: Bool, +e: Nat, +k: Nat, +p: Nat, +k0: Nat, +i: Nat, +le: Li.Le(e, Nms.n148()), +ek: Dg.Eq(k, 1n+p), +ek0: Dg.Eq(Nat.add(k0, k), Nms.n23()), +ee: Dg.Eq(Nat.add(e, k), Nms.n149()), +lb: Li.Le(e, Nms.n253()), +eq: {U32.add(65536, Gr.U(k0)) == Gr.U(Nat.add(e, U32.to_nat(65410))) : U32},
  sp: Either<&2, &2, Dg.Top(k0, 1n+i), Dg.Eq(1n+i, Q.times2(1n+k0, 1n))>) ->
  {Mt.Out(Nms.n24(), Mt.Num(Nms.n23(), s, 1n+i, 65536)) == Vi.X(s, Cl.Size(e, Q.times2(k, 1n+i))) : U32}:
  match sp:
    case Inl{t1}:
      exact.of(s, e, k0, k, 1n+i, 65536, U32.to_nat(65410), {==}, t1, ek0, lb, eq)
    case Inr{ep}:
      mid.round.carry(s, e, k, p, k0, i, le, ek, ek0, ee, ep)

def mid.round.of(up: Bool, +s: Bool, +e: Nat, +k: Nat, +p: Nat, +k0: Nat, +i: Nat, +le: Li.Le(e, Nms.n148()), +ek: Dg.Eq(k, 1n+p), +ek0: Dg.Eq(Nat.add(k0, k), Nms.n23()), +ee: Dg.Eq(Nat.add(e, k), Nms.n149()), +ti: Dg.Top(k0, i), +lb: Li.Le(e, Nms.n253()), +eq: {U32.add(65536, Gr.U(k0)) == Gr.U(Nat.add(e, U32.to_nat(65410))) : U32}) ->
  {Mt.Out(Nms.n24(), Mt.Num(Nms.n23(), s, Nat.add(Fi.One(up), i), 65536)) == Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))) : U32}:
  match up:
    case False{}:
      exact.of(s, e, k0, k, i, 65536, U32.to_nat(65410), {==}, ti, ek0, lb, eq)
    case True{}:
      mid.round.inc(s, e, k, p, k0, i, le, ek, ek0, ee, lb, eq, inc.split(k0, i, ti))

def mid.round(+up: Bool, +s: Bool, +e: Nat, +k: Nat, +p: Nat, +k0: Nat, +i: Nat, +le: Li.Le(e, Nms.n148()), +ek: Dg.Eq(k, 1n+p), +ek0: Dg.Eq(Nat.add(k0, k), Nms.n23()), +ee: Dg.Eq(Nat.add(e, k), Nms.n149()), +ti: Dg.Top(k0, i)) ->
  {Mt.Out(Nms.n24(), Mt.Num(Nms.n23(), s, Nat.add(Fi.One(up), i), 65536)) == Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))) : U32}:
  +lk0 = Li.le([k0, k], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n23()}}], Li.E.v{0n}, Li.E.k{Nms.n23()}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, [k0, k]), Li.Ev(Li.E.k{Nms.n23()}, [k0, k]), ek0), Unit{}), {==})
  +subk = Li.eq([Nat.sub(Nms.n23(), k0), k, k0], [Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.k{Nms.n23()}}, Li.Two{Li.E.k{Nms.n23()}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}}], Li.E.v{0n}, Li.E.v{1n}, (K.le.sub(k0, Nms.n23(), lk0), (Equal.sym(Nat, Nat.add(k0, k), Nms.n23(), ek0), Unit{})), {==}, {==})
  +eq = mid.round.eq(e, k0, U32.to_nat(65410), (%Equal.sym(Nat, Nat.sub(Nms.n23(), k0), k, subk) : Dg.Eq(Nat.add(e, _), Nms.n149()); ee), lk0, {==})
  +lb = Li.le([e], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n148()}}], Li.E.v{0n}, Li.E.k{Nms.n253()}, (le, Unit{}), {==})
  mid.round.of(up, s, e, k, p, k0, i, le, ek, ek0, ee, ti, lb, eq)

def halved.mid.of(up: Bool, +k0: Nat, +i: Nat, +ti: Dg.Top(k0, i)) -> Li.Le(Q.halved(k0, Nat.add(Fi.One(up), i)), 2n):
  match up:
    case False{}:
      %Equal.sym(Nat, Q.halved(k0, i), 1n, ti) : Li.Le(_, 2n)
      {==}
    case True{}:
      %ti : Li.Le(Q.halved(k0, 1n+i), 1n+_)
      Dg.halved.next(k0, i)

def halved.mid(+up: Bool, +k: Nat, +k0: Nat, +i: Nat, +ek0: Dg.Eq(Nat.add(k0, k), Nms.n23()), +ti: Dg.Top(k0, i)) ->
  Li.Le(Q.halved(Nms.n23(), Q.times2(k, Nat.add(Fi.One(up), i))), 2n):
  %ek0 : Li.Le(Q.halved(_, Q.times2(k, Nat.add(Fi.One(up), i))), 2n)
  %K.add.comm(k, k0) : Li.Le(Q.halved(_, Q.times2(k, Nat.add(Fi.One(up), i))), 2n)
  %Equal.sym(Nat, Q.halved(Nat.add(k, k0), Q.times2(k, Nat.add(Fi.One(up), i))), Q.halved(k0, Q.halved(k, Q.times2(k, Nat.add(Fi.One(up), i)))), Dg.halved.add(k, k0, Q.times2(k, Nat.add(Fi.One(up), i)))) : Li.Le(_, 2n)
  %Equal.sym(Nat, Q.halved(k, Q.times2(k, Nat.add(Fi.One(up), i))), Nat.add(Fi.One(up), i), Dg.halved.times2(k, Nat.add(Fi.One(up), i))) : Li.Le(Q.halved(k0, _), 2n)
  halved.mid.of(up, k0, i, ti)

def fits.size.mid(+up: Bool, +e: Nat, +k: Nat, +k0: Nat, +i: Nat, +le: Li.Le(e, Nms.n148()), +ek0: Dg.Eq(Nat.add(k0, k), Nms.n23()), +ti: Dg.Top(k0, i)) ->
  Ne.Fits(Nms.n31(), Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))):
  +m = Q.times2(k, Nat.add(Fi.One(up), i))
  Dg.fits.halved(Nms.n23(), 8n, Cl.Size(e, m),
    (%Equal.sym(Nat, Q.halved(Nms.n23(), Cl.Size(e, m)), Nat.add(e, Q.halved(Nms.n23(), m)), Dg.halved.sum(Nms.n23(), e, m)) : Ne.Fits(8n, _);
     N.fits.le(8n, Nat.add(e, Q.halved(Nms.n23(), m)), Nms.n150(),
       Li.le([e, Q.halved(Nms.n23(), m)], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n148()}}, Li.Two{Li.E.v{1n}, Li.E.k{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n150()}, (le, (halved.mid(up, k, k0, i, ek0, ti), Unit{})), {==}), {==})))

def pure.mid(+d: Fl.Float.Dir, +s: Bool, +e: Nat, +g: Nat, +h: Vi.Number<Vi.X(s, Cl.Size(e, g)), s, e, g>, +ge: Li.Le(Nms.n126(), e), +le: Li.Le(e, Nms.n148()), no_near: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}) ->
  {Whole(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g))) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}:
  match h:
    case Vi.Number{_, _, +fits, +most, +all, _, +full, _, _, _}:
      +top = num.eq.high(e, g, full, Li.le([e], [Li.Two{Li.E.k{Nms.n126()}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (ge, Unit{}), {==}))
      +sh = size.high(e, g, top)
      +lt150 = size.lt(e, g, Nms.n150(), all, {==}, (%Equal.sym(Nat, Q.halved(Nms.n23(), Cl.Size(e, g)), 1n+e, sh) : Li.Le(1n+_, Nms.n150()); Li.le([e], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n148()}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Li.E.k{Nms.n150()}, (le, Unit{}), {==})))
      +ge127 = size.ge(e, g, Nms.n127(), all, {==}, (%Equal.sym(Nat, Q.halved(Nms.n23(), Cl.Size(e, g)), 1n+e, sh) : Li.Le(Nms.n127(), _); Li.le([e], [Li.Two{Li.E.k{Nms.n126()}, Li.E.v{0n}}], Li.E.k{Nms.n127()}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, (ge, Unit{}), {==})))
      +k = Nat.sub(Nms.n149(), e)
      +ee = K.le.sub(e, Nms.n149(), Li.le([e], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n148()}}], Li.E.v{0n}, Li.E.k{Nms.n149()}, (le, Unit{}), {==}))
      +lk1 = Li.le([e, k], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n148()}}, Li.Two{Li.E.k{Nms.n149()}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}], Li.E.k{1n}, Li.E.v{1n}, (le, (Li.eq.le(Li.Ev(Li.E.k{Nms.n149()}, [e, k]), Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, [e, k]), Equal.sym(Nat, Nat.add(e, k), Nms.n149(), ee)), Unit{})), {==})
      +lk23 = Li.le([e, k], [Li.Two{Li.E.k{Nms.n126()}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n149()}}], Li.E.v{1n}, Li.E.k{Nms.n23()}, (ge, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, [e, k]), Li.Ev(Li.E.k{Nms.n149()}, [e, k]), ee), Unit{})), {==})
      +p = Nat.sub(k, 1n)
      +ek = Equal.sym(Nat, 1n+p, k, K.le.sub(1n, k, lk1))
      +k0 = Nat.sub(Nms.n23(), k)
      +ek0 = {(%K.add.comm(k, k0) : Dg.Eq(_, Nms.n23()); K.le.sub(k, Nms.n23(), lk23)) : Dg.Eq(Nat.add(k0, k), Nms.n23())}
      +m = Nat.sub(Nms.n31(), k)
      +em = {(%Equal.sym(Nat, Nat.add(k, 1n+m), 1n+Nat.add(k, m), K.add.succ(k, m)) : Dg.Eq(_, Nms.n32()); Equal.cong(Nat, Nat, x => 1n+x, Nat.add(k, m), Nms.n31(), K.le.sub(k, Nms.n31(), Li.le([k], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n23()}}], Li.E.v{0n}, Li.E.k{Nms.n31()}, (lk23, Unit{}), {==})))) : Dg.Eq(Nat.add(k, 1n+m), Nms.n32())}
      +fk = N.fits.le(Nms.n32(), k, Nms.n23(), lk23, {==})
      +esub = {(%ee : {U32.sub(Gr.U(1n+_), Gr.U(1n+e)) == Gr.U(k) : U32};
        Gr.eq([e, k], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, Gr.G.n{Li.E.v{1n}}, {==})) : {U32.sub(150, Gr.U(1n+e)) == Gr.U(k) : U32}}
      +ebits = Ro.amount(k, K.le.lt(k, Nms.n32(), Li.le([k], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n23()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n32()}, (lk23, Unit{}), {==})))
      +ew = mask.and(s, e, g, k, p, k0, m, all, ek, ek0, em)
      +r = N.to(k, N.from(k, g))
      +fr = Nu.small(k, r, Li.le([k], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n23()}}], Li.E.v{0n}, Li.E.k{Nms.n32()}, (lk23, Unit{}), {==}), D.fits.to(k, N.from(k, g)))
      +ewne = {(%Equal.sym(Bool, U32.is_eq(Gr.U(r), 0), Nat.is_eq(r, 0n), Nu.eq(r, 0n, fr, {==})) : {Bool.not(_) == Dg.Lost(k, g) : Bool};
        %Equal.sym(Bool, Nat.is_eq(r, 0n), Bool.not(Dg.Lost(k, g)), rem.zero(k, g)) : {Bool.not(_) == Dg.Lost(k, g) : Bool};
        Bo.not.not(Dg.Lost(k, g))) : {U32.is_ne(Gr.U(r), 0) == Dg.Lost(k, g) : Bool}}
      +up = Bool.and(Away(d, s), Dg.Lost(k, g))
      +i = Q.halved(k, g)
      +ti = {(%Dg.halved.add(k, k0, g) : Dg.Eq(_, 1n);
        %K.add.comm(k0, k) : Dg.Eq(Q.halved(_, g), 1n); %Equal.sym(Nat, Nat.add(k0, k), Nms.n23(), ek0) : Dg.Eq(Q.halved(_, g), 1n); top) : Dg.Top(k0, i)}
      +all2 = fits.size.mid(up, e, k, k0, i, le, ek0, ti)
      %Equal.sym(U32, Vi.Abs(Vi.X(s, Cl.Size(e, g))), Gr.U(Cl.Size(e, g)), Vi.abs(s, Cl.Size(e, g), all)) :
        {Bool.pick(U32, U32.is_lt(_, 1258291200), Bool.pick(U32, U32.is_lt(_, 1065353216), U32.or(Vi.Sig(Vi.X(s, Cl.Size(e, g))), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(_, 0))), 1065353216, 0)), Whole.mid(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g)))), Bool.pick(U32, U32.is_lt(2139095040, _), 2143289344, Vi.X(s, Cl.Size(e, g)))) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(Bool, U32.is_lt(Gr.U(Cl.Size(e, g)), 1258291200), True{}, lt150) :
        {Bool.pick(U32, _, Bool.pick(U32, U32.is_lt(Gr.U(Cl.Size(e, g)), 1065353216), U32.or(Vi.Sig(Vi.X(s, Cl.Size(e, g))), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(Gr.U(Cl.Size(e, g)), 0))), 1065353216, 0)), Whole.mid(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g)))), Bool.pick(U32, U32.is_lt(2139095040, Gr.U(Cl.Size(e, g))), 2143289344, Vi.X(s, Cl.Size(e, g)))) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(Bool, U32.is_lt(Gr.U(Cl.Size(e, g)), 1065353216), False{}, ge127) :
        {Bool.pick(U32, _, U32.or(Vi.Sig(Vi.X(s, Cl.Size(e, g))), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(Gr.U(Cl.Size(e, g)), 0))), 1065353216, 0)), Whole.mid(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g)))) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(U32, Vi.Field(Vi.X(s, Cl.Size(e, g))), Gr.U(1n+e), field.high(s, e, g, top, most)) :
        {U32.add(U32.sub(Vi.X(s, Cl.Size(e, g)), U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(O.Left(1, Wo.Bits(U32.sub(150, _))), 1))),
          Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(O.Left(1, Wo.Bits(U32.sub(150, _))), 1)), 0))), O.Left(1, Wo.Bits(U32.sub(150, _))), 0)) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(U32, U32.sub(150, Gr.U(1n+e)), Gr.U(k), esub) :
        {U32.add(U32.sub(Vi.X(s, Cl.Size(e, g)), U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(O.Left(1, Wo.Bits(_)), 1))),
          Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(O.Left(1, Wo.Bits(_)), 1)), 0))), O.Left(1, Wo.Bits(_)), 0)) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(Nat, Wo.Bits(Gr.U(k)), k, ebits) :
        {U32.add(U32.sub(Vi.X(s, Cl.Size(e, g)), U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(O.Left(1, _), 1))),
          Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(O.Left(1, _), 1)), 0))), O.Left(1, _), 0)) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(U32, U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(O.Left(1, k), 1)), Gr.U(r), ew) :
        {U32.add(U32.sub(Vi.X(s, Cl.Size(e, g)), _), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(_, 0))), O.Left(1, k), 0)) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(U32, O.Left(1, k), Gr.U(Q.times2(k, 1n)), Nu.left(k, 1n)) :
        {U32.add(U32.sub(Vi.X(s, Cl.Size(e, g)), Gr.U(r)), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(Gr.U(r), 0))), _, 0)) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(Bool, U32.is_ne(Gr.U(r), 0), Dg.Lost(k, g), ewne) :
        {U32.add(U32.sub(Vi.X(s, Cl.Size(e, g)), Gr.U(r)), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(_)), Gr.U(Q.times2(k, 1n)), 0)) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(U32, Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(Dg.Lost(k, g))), Gr.U(Q.times2(k, 1n)), 0), Bool.pick(U32, up, Gr.U(Q.times2(k, 1n)), 0), pick.and(Away(d, s), Dg.Lost(k, g), Gr.U(Q.times2(k, 1n)), 0)) :
        {U32.add(U32.sub(Vi.X(s, Cl.Size(e, g)), Gr.U(r)), _) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      %Equal.sym(U32, U32.add(U32.sub(Vi.X(s, Cl.Size(e, g)), Gr.U(r)), Bool.pick(U32, up, Gr.U(Q.times2(k, 1n)), 0)), Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))), mid.arith(up, s, e, g, k, all, all2)) :
        {_ == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
      +qlt = low.lt(e, U32.to_nat(65387), U32.to_nat(65536), Li.le([e], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n148()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n149()}, (le, Unit{}), {==}), {==}, {==})
      %Equal.sym(Bool, U32.is_ge(Vi.Low(e), 65536), False{}, qlt) :
        {Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))) == Mt.Out(Nms.n24(), Fl.Float.Class.num{Fl.Float.normalize.if(Nms.n24(), _, Fl.Float.Real{s, N.from(Nms.n24(), g), Vi.Low(e)}, u => Fl.Float.Real.integral.of(d, Nms.n24(), s, Fl.Float.shr_jam(U32.to_nat(U32.min(U32.sub(65536, Vi.Low(e)), 26)), Nms.n26(), WCon{False{}, WCon{False{}, N.from(Nms.n24(), g)}})))}) : U32}
      %Equal.sym(U32, U32.sub(65536, Vi.Low(e)), Gr.U(k), low.sub(e, k, ee)) :
        {Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))) == Mt.Out(Nms.n24(), Fl.Float.Class.num{Fl.Float.Real.integral.of(d, Nms.n24(), s, Fl.Float.shr_jam(U32.to_nat(U32.min(_, 26)), Nms.n26(), WCon{False{}, WCon{False{}, N.from(Nms.n24(), g)}}))}) : U32}
      +emin = min.u32(True{}, k, Nms.n26(), fk, {==}, K.le.lt(k, Nms.n26(), Li.le([k], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n23()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n26()}, (lk23, Unit{}), {==})))
      %Equal.sym(U32, U32.min(Gr.U(k), 26), Gr.U(k), emin) :
        {Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))) == Mt.Out(Nms.n24(), Fl.Float.Class.num{Fl.Float.Real.integral.of(d, Nms.n24(), s, Fl.Float.shr_jam(U32.to_nat(_), Nms.n26(), WCon{False{}, WCon{False{}, N.from(Nms.n24(), g)}}))}) : U32}
      %Equal.sym(Nat, U32.to_nat(Gr.U(k)), k, Nu.to(k, fk)) :
        {Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))) == Mt.Out(Nms.n24(), Fl.Float.Class.num{Fl.Float.Real.integral.of(d, Nms.n24(), s, Fl.Float.shr_jam(_, Nms.n26(), WCon{False{}, WCon{False{}, N.from(Nms.n24(), g)}}))}) : U32}
      %Equal.sym(Nat, k, 1n+p, ek) :
        {Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))) == Mt.Out(Nms.n24(), Fl.Float.Class.num{Fl.Float.Real.integral.of(d, Nms.n24(), s, Fl.Float.shr_jam(_, Nms.n26(), WCon{False{}, WCon{False{}, N.from(Nms.n24(), g)}}))}) : U32}
      %Equal.sym(Fl.Float.Real<Nms.n24()>, Fl.Float.Real.integral.of(d, Nms.n24(), s, Fl.Float.shr_jam(1n+p, Nms.n26(), WCon{False{}, WCon{False{}, N.from(Nms.n24(), g)}})),
        Fl.Float.Real{s, N.from(Nms.n24(), Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536}, integral.step(d, s, g, p, fits, no_near)) :
        {Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))) == Mt.Out(Nms.n24(), Fl.Float.Class.num{_}) : U32}
      %ek : {Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))) == Mt.Out(Nms.n24(), Mt.Num(Nms.n23(), s, Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(_, g))), Q.halved(_, g)), 65536)) : U32}
      Equal.sym(U32, Mt.Out(Nms.n24(), Mt.Num(Nms.n23(), s, Nat.add(Fi.One(up), i), 65536)), Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))),
        mid.round(up, s, e, k, p, k0, i, le, ek, ek0, ee, ti))

# Combining all cases
# -------------------

def pure.num.if(c1: Bool, c2: Bool, +d: Fl.Float.Dir, +s: Bool, +e: Nat, +g: Nat, +h: Vi.Number<Vi.X(s, Cl.Size(e, g)), s, e, g>,
  +e1: {Nat.is_lt(e, Nms.n149()) == c1 : Bool}, +e2: {Nat.is_lt(e, Nms.n126()) == c2 : Bool}, no_near: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}) ->
  {Whole(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g))) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}:
  match c1 c2:
    case False{} _:
      pure.big(d, s, e, g, Me.Bit(Away(d, s)), h, K.lt.not(e, Nms.n149(), e1))
    case True{} True{}:
      pure.small(d, s, e, g, h, K.lt.le(e, Nms.n126(), e2), no_near)
    case True{} False{}:
      pure.mid(d, s, e, g, h, K.lt.not(e, Nms.n126(), e2), K.lt.le(e, Nms.n149(), e1), no_near)

def pure.zero(s: Bool, +d: Fl.Float.Dir) -> {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(Ro.Sign(s), Nms.n31())))), Ro.Sign(s)) == U32{F32.Float32.out(Fl.Float.integral(d, Nms.n23(), 8n, Me.Word.of(Ro.Sign(s))))} : U32}:
  match s:
    case True{}:
      %Equal.sym(U32, U32.and(Me.Bit(U32.is_eq(Dir.code(d), 76)), 0), 0, H.u32.and.zero(Me.Bit(U32.is_eq(Dir.code(d), 76)))) : {U32.or(2147483648, Me.Pick(_, 1065353216, 0)) == 2147483648 : U32}
      {==}
    case False{}:
      %Equal.sym(U32, U32.and(Me.Bit(U32.is_eq(Dir.code(d), 77)), 0), 0, H.u32.and.zero(Me.Bit(U32.is_eq(Dir.code(d), 77)))) : {U32.or(0, Me.Pick(_, 1065353216, 0)) == 0 : U32}
      {==}

def pure.inf(s: Bool, +d: Fl.Float.Dir) -> {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(U32{Fi.Inf(s)}, Nms.n31())))), U32{Fi.Inf(s)}) == U32{F32.Float32.out(Fl.Float.integral(d, Nms.n23(), 8n, Me.Word.of(U32{Fi.Inf(s)})))} : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def pure.nan(+d: Fl.Float.Dir, +x: U32, +c: Bool, +cl: {Cl.Class(Me.Word.of(x)) == Fl.Float.Class.nan{c} : Fl.Float.Class<Nms.n24()>}, +gt: {U32.cmp(Vi.Abs(x), 2139095040) == GT{} : Cmp}) ->
  {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(x, Nms.n31())))), x) == U32{F32.Float32.out(Fl.Float.integral(d, Nms.n23(), 8n, Me.Word.of(x)))} : U32}:
  +ylt = Cm.u32.gt.lt(Vi.Abs(x), 2139095040, gt)
  +nlt = Cm.u32.lt.flip(1258291200, Vi.Abs(x), Q.lt.trans(1258291200, 2139095040, Vi.Abs(x), {==}, ylt))
  %Equal.sym(Bool, U32.is_lt(Vi.Abs(x), 1258291200), False{}, nlt) :
    {Bool.pick(U32, _, Bool.pick(U32, U32.is_lt(Vi.Abs(x), 1065353216), U32.or(Vi.Sig(x), Me.Pick(U32.and(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(x, Nms.n31())))), Me.Bit(U32.is_ne(Vi.Abs(x), 0))), 1065353216, 0)), Whole.mid(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(x, Nms.n31())))), x)), Bool.pick(U32, U32.is_lt(2139095040, Vi.Abs(x)), 2143289344, x)) == U32{F32.Float32.out(Fl.Float.integral(d, Nms.n23(), 8n, Me.Word.of(x)))} : U32}
  %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(x)), True{}, ylt) : {Bool.pick(U32, _, 2143289344, x) == U32{F32.Float32.out(Fl.Float.integral(d, Nms.n23(), 8n, Me.Word.of(x)))} : U32}
  %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(x)), Fl.Float.Class.nan{c}, cl) : {2143289344 == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), _)) : U32}
  {==}

def pure.view(+d: Fl.Float.Dir, +x: U32, v: Vi.View<x>, no_near1: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}, no_near2: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}) ->
  {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(x, Nms.n31())))), x) == U32{F32.Float32.out(Fl.Float.integral(d, Nms.n23(), 8n, Me.Word.of(x)))} : U32}:
  match v:
    case Vi.View.zero{+s, +hx}:
      %Equal.sym(U32, x, Ro.Sign(s), hx) : {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(_, Nms.n31())))), _) == U32{F32.Float32.out(Fl.Float.integral(d, Nms.n23(), 8n, Me.Word.of(_)))} : U32}
      pure.zero(s, d)
    case Vi.View.inf{+s, +hx}:
      %Equal.sym(U32, x, U32{Fi.Inf(s)}, hx) : {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(_, Nms.n31())))), _) == U32{F32.Float32.out(Fl.Float.integral(d, Nms.n23(), 8n, Me.Word.of(_)))} : U32}
      pure.inf(s, d)
    case Vi.View.nan{+c, +cl, +gt}:
      pure.nan(d, x, c, cl, gt)
    case Vi.View.number{+s, +e, +g, +h}:
      match h:
        case Vi.Number{+sz, +cl, +fits, +most, +all, +some, +full, +dig, +diga, +less}:
          %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(x)), Mt.Num(Nms.n23(), s, g, Vi.Low(e)), cl) :
            {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(x, Nms.n31())))), x) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), _)) : U32}
          %Equal.sym(U32, x, Vi.X(s, Cl.Size(e, g)), sz) :
            {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(_, Nms.n31())))), _) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
          %Equal.sym(U32, O.Right(Vi.X(s, Cl.Size(e, g)), Nms.n31()), Me.Bit(s), Cm.shr31.bit(s, N.from(Nms.n31(), Cl.Size(e, g)))) :
            {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, _))), Vi.X(s, Cl.Size(e, g))) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
          %Equal.sym(U32, Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, Me.Bit(s)))), Me.Bit(Away(d, s)), away.eq(d, s, no_near1)) :
            {Whole(_, Vi.X(s, Cl.Size(e, g))) == Mt.Out(Nms.n24(), Fl.Float.integral.class(d, Nms.n24(), Mt.Num(Nms.n23(), s, g, Vi.Low(e)))) : U32}
          pure.num.if(Nat.is_lt(e, Nms.n149()), Nat.is_lt(e, Nms.n126()), d, s, e, g,
            (%sz : Vi.Number<_, s, e, g>; Vi.Number{sz, cl, fits, most, all, some, full, dig, diga, less}),
            {==}, {==}, no_near2)

def pure(+d: Fl.Float.Dir, +x: U32, no_near1: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}, no_near2: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}) ->
  {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(x, Nms.n31())))), x) == U32{F32.Float32.out(Fl.Float.integral(d, Nms.n23(), 8n, Me.Word.of(x)))} : U32}:
  pure.view(d, x, Vi.view(x), no_near1, no_near2)

# The three laws
# --------------

def away.is(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +c: U32, hc: {St.Frame.code(o) == c : U32}) ->
  R.Is(Ma.Eq(Ma.V(Ma.Code()), Ma.Sub(Ma.K(77), Ma.Shr(Ma.X(), 31))), St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m, Me.Bit(U32.is_eq(c, U32.sub(77, O.Right(xl, Nms.n31()))))):
  %Equal.sym(U32, St.Frame.code(o), c, hc) : {Some{Me.Bit(U32.is_eq(_, U32.sub(77, O.Right(xl, Nms.n31()))))} == Some{Me.Bit(U32.is_eq(c, U32.sub(77, O.Right(xl, Nms.n31()))))} : Maybe<&2, U32>}
  {==}

def not.nearest(d: Fl.Float.Dir) -> Bool:
  match d:
    case Fl.Float.Dir.nearest{}: False{}
    case _: True{}

def whole.law(+f: F32.Flo, +d: Fl.Float.Dir, +hb: {Fls.Body(f) == Ma.Float.whole(Ma.Eq(Ma.V(Ma.Code()), Ma.Sub(Ma.K(77), Ma.Shr(Ma.X(), 31)))) : Sh.Code},
  +hc0: {Ma.Op.number(Ma.Op.flo{f}) == Dir.code(d) : U32},
  hlw: @+x1: U32 -> @+y1: U32 -> {U32{F32.Float32.out(Fl.Float.integral(d, Nms.n23(), 8n, Me.Word.of(x1)))} == Lw.Bits(f, x1, y1) : U32},
  no_near1: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}, no_near2: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}) -> Lw.Law(f):
  Fls.turn(f, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => +hc =>
    +hc2 : {St.Frame.code(o) == Dir.code(d) : U32} = Equal.trans(U32, St.Frame.code(o), Ma.Op.number(Ma.Op.flo{f}), Dir.code(d), hc, hc0)
    %Equal.sym(Sh.Code, Fls.Body(f), Ma.Float.whole(Ma.Eq(Ma.V(Ma.Code()), Ma.Sub(Ma.K(77), Ma.Shr(Ma.X(), 31)))), hb) :
      St.Ends(o, m, Lw.Bits(f, x1, y1), R.Run(_, 0, 0, St.V(o, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m))
    run(o, m, x1, x2, y1, y2, u, w, fs, fe, fm, Ma.Eq(Ma.V(Ma.Code()), Ma.Sub(Ma.K(77), Ma.Shr(Ma.X(), 31))), Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(x1, Nms.n31())))), Lw.Bits(f, x1, y1),
      away.is(o, m, x1, x2, y1, y2, u, w, fs, fe, fm, Dir.code(d), hc2),
      away.is(o, m, x1, x2, y1, y2, O.Left(1, Wo.Bits(U32.sub(150, Vi.Field(x1)))), U32.and(x1, U32.sub(O.Left(1, Wo.Bits(U32.sub(150, Vi.Field(x1)))), 1)), fs, fe, fm, Dir.code(d), hc2),
      Equal.trans(U32, Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(x1, Nms.n31())))), x1), U32{F32.Float32.out(Fl.Float.integral(d, Nms.n23(), 8n, Me.Word.of(x1)))}, Lw.Bits(f, x1, y1),
        pure(d, x1, no_near1, no_near2), hlw(x1)(y1))))

# LAW: floor gives Float32.floor
def floor() -> Lw.Law(F32.Flo.floor{}):
  whole.law(F32.Flo.floor{}, Fl.Float.Dir.floor{}, {==}, {==}, +x1 => +y1 => {==}, e => K.ft(Empty, Equal.cong(Fl.Float.Dir, Bool, d => not.nearest(d), Fl.Float.Dir.floor{}, Fl.Float.Dir.nearest{}, e)), e => K.ft(Empty, Equal.cong(Fl.Float.Dir, Bool, d => not.nearest(d), Fl.Float.Dir.floor{}, Fl.Float.Dir.nearest{}, e)))

# LAW: ceil gives Float32.ceil
def ceil() -> Lw.Law(F32.Flo.ceil{}):
  whole.law(F32.Flo.ceil{}, Fl.Float.Dir.ceil{}, {==}, {==}, +x1 => +y1 => {==}, e => K.ft(Empty, Equal.cong(Fl.Float.Dir, Bool, d => not.nearest(d), Fl.Float.Dir.ceil{}, Fl.Float.Dir.nearest{}, e)), e => K.ft(Empty, Equal.cong(Fl.Float.Dir, Bool, d => not.nearest(d), Fl.Float.Dir.ceil{}, Fl.Float.Dir.nearest{}, e)))

# LAW: trunc gives Float32.trunc
def trunc() -> Lw.Law(F32.Flo.trunc{}):
  whole.law(F32.Flo.trunc{}, Fl.Float.Dir.trunc{}, {==}, {==}, +x1 => +y1 => {==}, e => K.ft(Empty, Equal.cong(Fl.Float.Dir, Bool, d => not.nearest(d), Fl.Float.Dir.trunc{}, Fl.Float.Dir.nearest{}, e)), e => K.ft(Empty, Equal.cong(Fl.Float.Dir, Bool, d => not.nearest(d), Fl.Float.Dir.trunc{}, Fl.Float.Dir.nearest{}, e)))
