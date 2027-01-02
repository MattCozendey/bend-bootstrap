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
import ../../../../../Shared/proofs/sums.bend as Su
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../run.bend as R
import ../operand.bend as O
import ../words.bend as Wo
import ../../../../../Shared/proofs/lin.bend as L
import ./group.bend as Gr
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
import ../../../../../Shared/proofs/split.bend as By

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

def Aw() -> Sh.Exp:
  Ma.Eq(Ma.V(Ma.Code()), Ma.Sub(Ma.K(77), Ma.Shr(Ma.X(), 31)))

def Less() -> Sh.Code:
  Ma.Let(Ma.RL(), Ma.Join(Ma.And(Ma.X(), Ma.Sign()), Ma.Or0(Ma.And(Aw(), Ma.Ne(Ma.Abs(Ma.X()), Ma.K(0))), Ma.K(1065353216))), Ma.End())

def Cut() -> Sh.Code:
  Ma.Let(Ma.W(), Ma.And(Ma.X(), Ma.Sub(Ma.V(Ma.U()), Ma.K(1))), Ma.Let(Ma.RL(), Ma.Add(Ma.Sub(Ma.X(), Ma.V(Ma.W())), Ma.Or0(Ma.And(Aw(), Ma.Ne(Ma.V(Ma.W()), Ma.K(0))), Ma.V(Ma.U()))), Ma.End()))

def Field() -> Sh.Exp:
  Ma.Sub(Ma.K(150), Ma.And(Ma.Shr(Ma.X(), 23), Ma.K(255)))

def Mid() -> Sh.Code:
  Ma.Let(Ma.U(), Ma.Shift(Sh.Bin.shl{}, Ma.K(1), Field()), Cut())

def If.less() -> Sh.Code:
  Sh.Code.if{Ma.Lt(Ma.Abs(Ma.X()), Ma.K(1065353216)), Less(), Mid(), Ma.End()}

def If.nan() -> Sh.Code:
  Sh.Code.if{Ma.Lt(Ma.Inf(), Ma.Abs(Ma.X())), Ma.Float.nan(), Ma.End(), Ma.End()}

def run(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +c: U32, +r: U32,
  hc: {St.Frame.code(o) == c : U32}, +e: {Whole(Me.Bit(U32.is_eq(c, U32.sub(77, O.Right(xl, 31n)))), xl) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Float.whole(Aw()), 0, 0, St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m)):
  +aw = Me.Bit(U32.is_eq(St.Frame.code(o), U32.sub(77, O.Right(xl, 31n))))
  +e0 = {(%Equal.sym(U32, St.Frame.code(o), c, hc) : {Whole(Me.Bit(U32.is_eq(_, U32.sub(77, O.Right(xl, 31n)))), xl) == r : U32}; e) : {Whole(aw, xl) == r : U32}}
  +vs = St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm)
  +n = U32.sub(150, Vi.Field(xl))
  +k = O.Left(1, Wo.Bits(n))
  +less = U32.or(Vi.Sig(xl), Me.Pick(U32.and(aw, Me.Bit(U32.is_ne(Vi.Abs(xl), 0))), 1065353216, 0))
  +mid = Whole.mid(aw, xl)
  +some = Bool.pick(U32, U32.is_lt(Vi.Abs(xl), 1065353216), less, mid)
  +none = Bool.pick(U32, U32.is_lt(2139095040, Vi.Abs(xl)), 2143289344, xl)
  St.if.bit(z => St.Ends(o, m, r, z), Ma.Lt(Ma.Abs(Ma.X()), Ma.K(1258291200)), If.less(), If.nan(), Ma.End(), vs, m, U32.is_lt(Vi.Abs(xl), 1258291200), {==},
    +y =>
      +e1 = St.pick.yes(U32.is_lt(Vi.Abs(xl), 1258291200), some, none, r, y, e0)
      St.after.end(o, m, r, R.Run(If.less(), 0, 0, vs, m),
      St.if.bit(z => St.Ends(o, m, r, z), Ma.Lt(Ma.Abs(Ma.X()), Ma.K(1065353216)), Less(), Mid(), Ma.End(), vs, m, U32.is_lt(Vi.Abs(xl), 1065353216), {==},
        +y1 => St.ends(o, m, xl, xh, yl, yh, less, u, w, fs, fe, fm, r, St.pick.yes(U32.is_lt(Vi.Abs(xl), 1065353216), less, mid, r, y1, e1)),
        +y1 => St.after.end(o, m, r, R.Run(Mid(), 0, 0, vs, m),
          St.shift(z => St.Ends(o, m, r, z), Ma.U(), Ma.K(1), Field(), Cut(), vs, m, 1, n, {==}, {==},
          St.ends(o, m, xl, xh, yl, yh, mid, k, U32.and(xl, U32.sub(k, 1)), fs, fe, fm, r, St.pick.no(U32.is_lt(Vi.Abs(xl), 1065353216), less, mid, r, y1, e1)))))),
    +y =>
      +e1 = St.pick.no(U32.is_lt(Vi.Abs(xl), 1258291200), some, none, r, y, e0)
      St.after.end(o, m, r, R.Run(If.nan(), 0, 0, vs, m),
      St.if.bit(z => St.Ends(o, m, r, z), Ma.Lt(Ma.Inf(), Ma.Abs(Ma.X())), Ma.Float.nan(), Ma.End(), Ma.End(), vs, m, U32.is_lt(2139095040, Vi.Abs(xl)), {==},
        +y1 => St.ends(o, m, xl, xh, yl, yh, 2143289344, u, w, fs, fe, fm, r, St.pick.yes(U32.is_lt(2139095040, Vi.Abs(xl)), 2143289344, xl, r, y1, e1)),
        +y1 => St.ends(o, m, xl, xh, yl, yh, xl, u, w, fs, fe, fm, r, St.pick.no(U32.is_lt(2139095040, Vi.Abs(xl)), 2143289344, xl, r, y1, e1)))))

# Direction
# ---------

def Away(d: Fl.Float.Dir, s: Bool) -> Bool:
  match d:
    case Fl.Float.Dir.floor{}:
      s
    case Fl.Float.Dir.ceil{}:
      Bool.not(s)
    case Fl.Float.Dir.trunc{}:
      False{}
    case Fl.Float.Dir.nearest{}:
      False{}

def Dir.code(d: Fl.Float.Dir) -> U32:
  match d:
    case Fl.Float.Dir.floor{}:
      76
    case Fl.Float.Dir.ceil{}:
      77
    case Fl.Float.Dir.trunc{}:
      78
    case Fl.Float.Dir.nearest{}:
      78

def dir.up(d: Fl.Float.Dir, s: Bool, rest: Bool, half: Bool, odd: Bool, no_near: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}) ->
  {Fl.Float.Dir.is_up(d, s, rest, half, odd) == Bool.and(Away(d, s), Bool.or(rest, half)) : Bool}:
  match d:
    case Fl.Float.Dir.floor{}:
      {==}
    case Fl.Float.Dir.ceil{}:
      {==}
    case Fl.Float.Dir.trunc{}:
      {==}
    case Fl.Float.Dir.nearest{}:
      Empty.absurd({Fl.Float.Dir.is_up(d, s, rest, half, odd) == Bool.and(False{}, Bool.or(rest, half)) : Bool}, no_near({==}))

def sign.shr.b(s: Bool, lo: Word(31n)) -> {O.Right(U32{W.cat(31n, 1n, lo, WCon{s, WNil{}})}, 31n) == Me.Bit(s) : U32}:
  match s lo:
    case True{} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case False{} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def away.eq(d: Fl.Float.Dir, s: Bool, no_near: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}) ->
  {Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, Me.Bit(s)))) == Me.Bit(Away(d, s)) : U32}:
  match d s:
    case Fl.Float.Dir.floor{} True{}:
      {==}
    case Fl.Float.Dir.floor{} False{}:
      {==}
    case Fl.Float.Dir.ceil{} True{}:
      {==}
    case Fl.Float.Dir.ceil{} False{}:
      {==}
    case Fl.Float.Dir.trunc{} True{}:
      {==}
    case Fl.Float.Dir.trunc{} False{}:
      {==}
    case Fl.Float.Dir.nearest{} _:
      Empty.absurd({Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, Me.Bit(s)))) == Me.Bit(Away(d, s)) : U32}, no_near({==}))

def lost.step(k: Nat, +g: Nat) -> {Bool.or(Dg.Lost(k, g), Q.odd(Q.halved(k, g))) == Dg.Lost(1n+k, g) : Bool}:
  match k:
    case 0n:
      Equal.sym(Bool, Bool.or(Q.odd(g), False{}), Q.odd(g), K.or.f(Q.odd(g)))
    case 1n++p:
      %Equal.sym(Bool, Bool.or(Bool.or(Q.odd(g), Dg.Lost(p, Q.half(g))), Q.odd(Q.halved(p, Q.half(g)))),
        Bool.or(Q.odd(g), Bool.or(Dg.Lost(p, Q.half(g)), Q.odd(Q.halved(p, Q.half(g))))),
        Dg.or.assoc(Q.odd(g), Dg.Lost(p, Q.half(g)), Q.odd(Q.halved(p, Q.half(g))))) : {_ == Dg.Lost(2n+p, g) : Bool}
      Equal.cong(Bool, Bool, x => Bool.or(Q.odd(g), x), Bool.or(Dg.Lost(p, Q.half(g)), Q.odd(Q.halved(p, Q.half(g)))), Dg.Lost(1n+p, Q.half(g)), lost.step(p, Q.half(g)))

def times2.zero(d: Nat) -> Dg.Eq(Q.times2(d, 0n), 0n):
  match d:
    case 0n:
      {==}
    case 1n+p:
      times2.zero(p)

def integral.step(+d: Fl.Float.Dir, +s: Bool, +g: Nat, +p: Nat, +fg: Ne.Fits(24n, g), no_near: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}) ->
  {Fl.Float.Real.integral.of(d, 24n, s, Fl.Float.shr_jam(1n+p, 26n, WCon{False{}, WCon{False{}, N.from(24n, g)}})) ==
    Fl.Float.Real{s, N.from(24n, Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<24n>}:
  +t = Dg.Lose(1n+p, Q.times2(2n, g))
  %Q.from.bit(False{}, g, 24n) : {Fl.Float.Real.integral.of(d, 24n, s, Fl.Float.shr_jam(1n+p, 26n, WCon{False{}, _})) == Fl.Float.Real{s, N.from(24n, Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<24n>}
  %Q.from.bit(False{}, Nat.double(g), 25n) : {Fl.Float.Real.integral.of(d, 24n, s, Fl.Float.shr_jam(1n+p, 26n, _)) == Fl.Float.Real{s, N.from(24n, Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<24n>}
  %Equal.sym(Word(26n), Fl.Float.shr_jam(1n+p, 26n, N.from(26n, Q.times2(2n, g))), N.from(26n, t), Ne.lose.word(1n+p, 25n, Q.times2(2n, g), Q.fits.double(Nat.double(g), 25n, Q.fits.double(g, 24n, fg)))) :
    {Fl.Float.Real.integral.of(d, 24n, s, _) == Fl.Float.Real{s, N.from(24n, Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<24n>}
  %Equal.sym(Word(26n), N.from(26n, t), WCon{Q.odd(t), N.from(25n, Q.half(t))}, Q.from.half(t, 25n)) :
    {Fl.Float.Real.integral.of(d, 24n, s, _) == Fl.Float.Real{s, N.from(24n, Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<24n>}
  %Equal.sym(Word(25n), N.from(25n, Q.half(t)), WCon{Q.odd(Q.half(t)), N.from(24n, Q.half(Q.half(t)))}, Q.from.half(Q.half(t), 24n)) :
    {Fl.Float.Real.integral.of(d, 24n, s, WCon{Q.odd(t), _}) == Fl.Float.Real{s, N.from(24n, Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<24n>}
  %Equal.sym(Bool, Fl.Float.Dir.is_up(d, s, Q.odd(t), Q.odd(Q.half(t)), Fl.Float.lsb(24n, N.from(24n, Q.halved(2n, t)))), Bool.and(Away(d, s), Bool.or(Q.odd(t), Q.odd(Q.half(t)))), dir.up(d, s, Q.odd(t), Q.odd(Q.half(t)), Fl.Float.lsb(24n, N.from(24n, Q.halved(2n, t))), no_near)) :
    {Fl.Float.Real{s, Bool.pick(Word(24n), _, Word.inc(24n, N.from(24n, Q.halved(2n, t))), N.from(24n, Q.halved(2n, t))), 65536} == Fl.Float.Real{s, N.from(24n, Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<24n>}
  %Equal.sym(Bool, Bool.or(Q.odd(t), Q.odd(Q.half(t))), Dg.Lost(1n+p, g), By.nat(p, p2 => {Bool.or(Q.odd(Dg.Lose(1n+p2, Q.times2(2n, g))), Q.odd(Q.half(Dg.Lose(1n+p2, Q.times2(2n, g))))) == Dg.Lost(1n+p2, g) : Bool}, (%Equal.sym(Bool, Q.odd(Nat.double(Nat.double(g))), False{}, Dg.odd.double(Nat.double(g))) : {Bool.or(Q.odd(Dg.Jam(_, Q.half(Nat.double(Nat.double(g))))), Q.odd(Q.half(Dg.Jam(_, Q.half(Nat.double(Nat.double(g))))))) == Bool.or(Q.odd(g), False{}) : Bool}; %Equal.sym(Nat, Q.half(Nat.double(Nat.double(g))), Nat.double(g), Dg.half.double(Nat.double(g))) : {Bool.or(Q.odd(_), Q.odd(Q.half(_))) == Bool.or(Q.odd(g), False{}) : Bool}; %Equal.sym(Bool, Q.odd(Nat.double(g)), False{}, Dg.odd.double(g)) : {Bool.or(_, Q.odd(Q.half(Nat.double(g)))) == Bool.or(Q.odd(g), False{}) : Bool}; %Equal.sym(Nat, Q.half(Nat.double(g)), g, Dg.half.double(g)) : {Q.odd(_) == Bool.or(Q.odd(g), False{}) : Bool}; Equal.sym(Bool, Bool.or(Q.odd(g), False{}), Q.odd(g), K.or.f(Q.odd(g)))), +r => (%Equal.sym(Nat, Dg.Lose(2n+r, Q.times2(2n, g)), Dg.Lose(r, g), (%Equal.sym(Nat, Dg.Lose(Nat.add(2n, r), Q.times2(2n, g)), Dg.Lose(r, Dg.Lose(2n, Q.times2(2n, g))), Dg.lose.add(2n, r, Q.times2(2n, g))) : Dg.Eq(_, Dg.Lose(r, g)); Equal.cong(Nat, Nat, x2 => Dg.Lose(r, x2), Dg.Lose(2n, Q.times2(2n, g)), g, Dg.lose.times2(2n, g)))) : {Bool.or(Q.odd(_), Q.odd(Q.half(_))) == Dg.Lost(2n+r, g) : Bool}; By.nat(r, r2 => {Bool.or(Q.odd(Dg.Lose(r2, g)), Q.odd(Q.half(Dg.Lose(r2, g)))) == Dg.Lost(2n+r2, g) : Bool}, (%Equal.sym(Bool, Bool.or(Q.odd(Q.half(g)), False{}), Q.odd(Q.half(g)), K.or.f(Q.odd(Q.half(g)))) : {Bool.or(Q.odd(g), Q.odd(Q.half(g))) == Bool.or(Q.odd(g), _) : Bool}; {==}), +q => (%Equal.sym(Nat, Dg.Lose(1n+q, g), Dg.Jam(Dg.Lost(1n+q, g), Q.halved(1n+q, g)), Dg.lose.is(q, g)) : {Bool.or(Q.odd(_), Q.odd(Q.half(_))) == Dg.Lost(3n+q, g) : Bool}; %Equal.sym(Bool, Q.odd(Dg.Jam(Dg.Lost(1n+q, g), Q.halved(1n+q, g))), Bool.or(Dg.Lost(1n+q, g), Q.odd(Q.halved(1n+q, g))), Dg.jam.odd(Dg.Lost(1n+q, g), Q.halved(1n+q, g))) : {Bool.or(_, Q.odd(Q.half(Dg.Jam(Dg.Lost(1n+q, g), Q.halved(1n+q, g))))) == Dg.Lost(3n+q, g) : Bool}; %Equal.sym(Nat, Q.half(Dg.Jam(Dg.Lost(1n+q, g), Q.halved(1n+q, g))), Q.half(Q.halved(1n+q, g)), Dg.half.jam(Dg.Lost(1n+q, g), Q.halved(1n+q, g))) : {Bool.or(Bool.or(Dg.Lost(1n+q, g), Q.odd(Q.halved(1n+q, g))), Q.odd(_)) == Dg.Lost(3n+q, g) : Bool}; %Equal.sym(Bool, Bool.or(Dg.Lost(1n+q, g), Q.odd(Q.halved(1n+q, g))), Dg.Lost(2n+q, g), lost.step(1n+q, g)) : {Bool.or(_, Q.odd(Q.half(Q.halved(1n+q, g)))) == Dg.Lost(3n+q, g) : Bool}; %Dg.halved.add(1n+q, 1n, g) : {Bool.or(Dg.Lost(2n+q, g), Q.odd(_)) == Dg.Lost(3n+q, g) : Bool}; %K.add.comm(1n, 1n+q) : {Bool.or(Dg.Lost(2n+q, g), Q.odd(Q.halved(_, g))) == Dg.Lost(3n+q, g) : Bool}; lost.step(2n+q, g)))))) :
    {Fl.Float.Real{s, Bool.pick(Word(24n), Bool.and(Away(d, s), _), Word.inc(24n, N.from(24n, Q.halved(2n, t))), N.from(24n, Q.halved(2n, t))), 65536} == Fl.Float.Real{s, N.from(24n, Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<24n>}
  %Equal.sym(Nat, Q.halved(2n, t), Q.halved(1n+p, g), (%Equal.sym(Nat, Q.halved(2n, Dg.Lose(1n+p, Q.times2(2n, g))), Q.halved(2n+(1n+p), Q.times2(2n, g)), Dg.halved.lose(1n, 1n+p, Q.times2(2n, g))) : Dg.Eq(_, Q.halved(1n+p, g)); %Equal.sym(Nat, Q.halved(Nat.add(2n, 1n+p), Q.times2(2n, g)), Q.halved(1n+p, Q.halved(2n, Q.times2(2n, g))), Dg.halved.add(2n, 1n+p, Q.times2(2n, g))) : Dg.Eq(_, Q.halved(1n+p, g)); Equal.cong(Nat, Nat, x => Q.halved(1n+p, x), Q.halved(2n, Q.times2(2n, g)), g, Dg.halved.times2(2n, g)))) :
    {Fl.Float.Real{s, Bool.pick(Word(24n), Bool.and(Away(d, s), Dg.Lost(1n+p, g)), Word.inc(24n, N.from(24n, _)), N.from(24n, _)), 65536} == Fl.Float.Real{s, N.from(24n, Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536} : Fl.Float.Real<24n>}
  Equal.cong(Word(24n), Fl.Float.Real<24n>, w => Fl.Float.Real{s, w, 65536},
    Bool.pick(Word(24n), Bool.and(Away(d, s), Dg.Lost(1n+p, g)), Word.inc(24n, N.from(24n, Q.halved(1n+p, g))), N.from(24n, Q.halved(1n+p, g))),
    N.from(24n, Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))),
    By.bool(Bool.and(Away(d, s), Dg.Lost(1n+p, g)), b => {Bool.pick(Word(24n), b, Word.inc(24n, N.from(24n, Q.halved(1n+p, g))), N.from(24n, Q.halved(1n+p, g))) == N.from(24n, Nat.add(Fi.One(b), Q.halved(1n+p, g))) : Word(24n)}, {==}, {==}))

def exact.of(+s: Bool, +b: Nat, +k0: Nat, +j: Nat, +i: Nat, +q: U32, +c: Nat, +hc: {c == U32.to_nat(65410) : Nat},
  +top: Dg.Top(k0, i), +ej: Dg.Eq(Nat.add(k0, j), 23n), +lb: L.Le(b, 253n), +eq: {U32.add(q, Gr.U(k0)) == Gr.U(Nat.add(b, c)) : U32}) ->
  {Mt.Out(24n, Mt.Num(23n, s, i, q)) == Vi.X(s, Cl.Size(b, Q.times2(j, i))) : U32}:
  +lk = L.le([k0, j], [L.F{L.P{L.V{0n}, L.V{1n}}, L.C{23n}}], L.V{0n}, L.C{23n}, (L.eq.le(L.Ev(L.P{L.V{0n}, L.V{1n}}, [k0, j]), L.Ev(L.C{23n}, [k0, j]), ej), {==}))
  +fi = {(%K.le.sub(1n+k0, 24n, lk) : Ne.Fits(_, i); N.fits.more(1n+k0, Nat.sub(24n, 1n+k0), i, Dg.fits.of(k0, i, top))) : Ne.Fits(24n, i)}
  +fx = Su.fits.sum(b, c, 30n, N.fits.le(30n, b, 253n, lb, {==}), (%Equal.sym(Nat, c, U32.to_nat(65410), hc) : Ne.Fits(30n, _); Dg.fits.halved(30n, 0n, U32.to_nat(65410), (%Rd.zero.of(Q.halved(30n, U32.to_nat(65410)), N.fits.le(32n, Q.halved(30n, U32.to_nat(65410)), U32.to_nat(65410), Ro.halved.le(30n, U32.to_nat(65410)), Nu.to.fits(65410)), (%Nu.right(30n, U32.to_nat(65410), Nu.to.fits(65410)) : {0 == _ : U32}; %Nu.of(65410) : {0 == O.Right(_, 30n) : U32}; {==})) : Ne.Fits(0n, _); {==}))))
  +m = Q.times2(j, i)
  +tm = {(%ej : Dg.Top(_, m); Dg.top.times2(k0, j, i, top)) : Dg.Top(23n, m)}
  +t = Q.times2(2n, m)
  +ft = Q.fits.double(Nat.double(m), 25n, Q.fits.double(m, 24n, Dg.fits.of(23n, m, tm)))
  +e25 = L.eq([k0, j], [L.F{L.P{L.V{0n}, L.V{1n}}, L.C{23n}}], L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.C{25n}, (ej, {==}))
  +dl = {(%e25 : Dg.Eq(Dg.Lose(k0, Q.times2(_, i)), t);
      %Equal.sym(Nat, Q.times2(Nat.add(k0, 2n+j), i), Q.times2(2n+j, Q.times2(k0, i)), Dg.times2.add(k0, 2n+j, i)) : Dg.Eq(Dg.Lose(k0, _), t);
      %Dg.times2.swap(k0, 2n+j, i) : Dg.Eq(Dg.Lose(k0, _), t);
      %Equal.sym(Nat, Dg.Lose(k0, Q.times2(k0, Q.times2(2n+j, i))), Q.times2(2n+j, i), Dg.lose.times2(k0, Q.times2(2n+j, i))) : Dg.Eq(_, t);
      %K.add.comm(j, 2n) : Dg.Eq(Q.times2(_, i), t);
      Dg.times2.add(j, 2n, i)) : Dg.Eq(Dg.Lose(k0, Q.times2(25n, i)), t)}
  %Equal.sym(U32, Mt.Out(24n, Mt.Num(23n, s, i, q)), U32{Ne.Near(s, k0, i, q)}, Mt.out.num(23n, s, i, q, k0, Nat.add(b, c), top, fi, lk, fx, eq)) : {_ == Vi.X(s, Cl.Size(b, m)) : U32}
  %Equal.sym(Nat, Dg.Lose(k0, Q.times2(25n, i)), t, dl) : {U32{Fl.Float.round.final(23n, 8n, s, N.from(26n, _), U32.sub(U32.add(q, Gr.U(k0)), 25))} == Vi.X(s, Cl.Size(b, m)) : U32}
  %Equal.sym(Fi.Bits(), Fl.Float.round.final(23n, 8n, s, N.from(26n, t), U32.sub(U32.add(q, Gr.U(k0)), 25)), Fi.Final(s, t, Gr.U(Nat.add(b, c)), U32.max(Gr.U(Nat.add(b, c)), 65410)),
    Fi.final.x(s, t, Nat.add(b, c), U32.sub(U32.add(q, Gr.U(k0)), 25),
      (%eq : {U32.add(U32.sub(U32.add(q, Gr.U(k0)), 25), 25) == _ : U32};
       Gr.eq([k0], [q], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.n{L.V{0n}}}, Gr.G.k{25}}, Gr.G.k{25}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{L.V{0n}}}, {==})))) : {U32{_} == Vi.X(s, Cl.Size(b, m)) : U32}
  %Equal.sym(Fi.Bits(), Fi.Final(s, t, Gr.U(Nat.add(b, c)), U32.max(Gr.U(Nat.add(b, c)), 65410)), Fi.Done(s, b, t),
    Fi.normal(s, t, b, c, ft, Rd.is.c(c, hc), Nu.small(31n, Nat.add(b, c), {==}, fx))) : {U32{_} == Vi.X(s, Cl.Size(b, m)) : U32}
  %Equal.sym(Nat, Fi.Keep(t), m, (%Equal.sym(Nat, Q.half(Nat.double(Nat.double(m))), Nat.double(m), Dg.half.double(Nat.double(m))) : Dg.Eq(Nat.add(Fi.One(Bool.and(Q.odd(_), Bool.or(Q.odd(Nat.double(Nat.double(m))), Q.odd(Q.half(_))))), Q.half(_)), m); %Equal.sym(Bool, Q.odd(Nat.double(m)), False{}, Dg.odd.double(m)) : Dg.Eq(Nat.add(Fi.One(Bool.and(_, Bool.or(Q.odd(Nat.double(Nat.double(m))), Q.odd(Q.half(Nat.double(m)))))), Q.half(Nat.double(m))), m); Dg.half.double(m))) : {U32{Bool.pick(Fi.Bits(), U32.is_ge(Gr.U(Nat.add(b, Q.halved(23n, _))), 255), Fi.Inf(s), Fi.Float(s, Cl.Size(b, _)))} == Vi.X(s, Cl.Size(b, m)) : U32}
  %Equal.sym(Nat, Q.halved(23n, m), 1n, tm) : {U32{Bool.pick(Fi.Bits(), U32.is_ge(Gr.U(Nat.add(b, _)), 255), Fi.Inf(s), Fi.Float(s, Cl.Size(b, m)))} == Vi.X(s, Cl.Size(b, m)) : U32}
  %Equal.sym(Bool, U32.is_ge(Gr.U(Nat.add(b, 1n)), 255), False{},
    Nu.ge.no(Nat.add(b, 1n), 255n, N.fits.le(32n, Nat.add(b, 1n), 254n, L.le([b], [L.F{L.V{0n}, L.C{253n}}], L.P{L.V{0n}, L.C{1n}}, L.C{254n}, (lb, {==})), {==}), {==},
      L.le([b], [L.F{L.V{0n}, L.C{253n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.C{1n}}}, L.C{255n}, (lb, {==})))) : {U32{Bool.pick(Fi.Bits(), _, Fi.Inf(s), Fi.Float(s, Cl.Size(b, m)))} == Vi.X(s, Cl.Size(b, m)) : U32}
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

def rem.eq.bit(b: Bool, +p: Nat, +a: Nat, +w: Word(p), +h: Nat, e: Dg.Eq(Nat.add(a, N.to(p, w)), h)) -> Dg.Eq(Nat.add(Nat.double(a), N.to(1n+p, WCon{b, w})), Q.bit(b, h)):
  match b:
    case False{}:
      %D.double.add(a, N.to(p, w)) : Dg.Eq(_, Nat.double(h))
      Equal.cong(Nat, Nat, x => Nat.double(x), Nat.add(a, N.to(p, w)), h, e)
    case True{}:
      %Equal.sym(Nat, Nat.add(Nat.double(a), 1n+Nat.double(N.to(p, w))), 1n+Nat.add(Nat.double(a), Nat.double(N.to(p, w))), K.add.succ(Nat.double(a), Nat.double(N.to(p, w)))) : Dg.Eq(_, 1n+Nat.double(h))
      %D.double.add(a, N.to(p, w)) : Dg.Eq(1n+_, 1n+Nat.double(h))
      Equal.cong(Nat, Nat, x => 1n+Nat.double(x), Nat.add(a, N.to(p, w)), h, e)

def rem.eq(k: Nat, +g: Nat) -> Dg.Eq(Nat.add(Q.times2(k, Q.halved(k, g)), N.to(k, N.from(k, g))), g):
  match k:
    case 0n:
      %Equal.sym(Nat, N.to(0n, N.from(0n, g)), 0n, (%Ne.nil(N.from(0n, g)) : {N.to(0n, _) == 0n : Nat}; {==})) : Dg.Eq(Nat.add(g, _), g)
      K.add.zero(g)
    case 1n++p:
      %Equal.sym(Word(1n+p), N.from(1n+p, g), WCon{Q.odd(g), N.from(p, Q.half(g))}, Q.from.half(g, p)) : Dg.Eq(Nat.add(Q.times2(1n+p, Q.halved(p, Q.half(g))), N.to(1n+p, _)), g)
      %Q.times2.out(p, Q.halved(p, Q.half(g))) : Dg.Eq(Nat.add(_, N.to(1n+p, WCon{Q.odd(g), N.from(p, Q.half(g))})), g)
      %Q.halves(g) : Dg.Eq(Nat.add(Nat.double(Q.times2(p, Q.halved(p, Q.half(g)))), N.to(1n+p, WCon{Q.odd(g), N.from(p, Q.half(g))})), _)
      rem.eq.bit(Q.odd(g), p, Q.times2(p, Q.halved(p, Q.half(g))), N.from(p, Q.half(g)), Q.half(g), rem.eq(p, Q.half(g)))

def add.eq.left(a: Nat, +b: Nat) -> {Nat.is_eq(a, Nat.add(a, b)) == Nat.is_eq(b, 0n) : Bool}:
  match a:
    case 0n:
      match b:
        case 0n:
          {==}
        case 1n+_:
          {==}
    case 1n+p:
      add.eq.left(p, b)

def inc.carry(k0: Nat, +i: Nat, +h1: Dg.Top(k0, i), +h2: Dg.Eq(Q.halved(k0, 1n+i), 2n)) -> Dg.Eq(1n+i, Q.times2(1n+k0, 1n)):
  match k0:
    case 0n:
      %Equal.sym(Nat, i, 1n, h1) : Dg.Eq(1n+_, 2n)
      {==}
    case 1n++p:
      By.bool.of(Q.odd(i), b2 => Dg.Eq(1n+i, Q.times2(2n+p, 1n)), +e => (+ei = {(%Q.halves(i) : Dg.Eq(1n+_, Nat.double(1n+Q.half(i))); %Equal.sym(Bool, Q.odd(i), True{}, e) : Dg.Eq(1n+Q.bit(_, Q.half(i)), Nat.double(1n+Q.half(i))); {==}) : Dg.Eq(1n+i, Nat.double(1n+Q.half(i)))}; +eh = Equal.trans(Nat, Q.half(1n+i), Q.half(Nat.double(1n+Q.half(i))), 1n+Q.half(i), Equal.cong(Nat, Nat, x => Q.half(x), 1n+i, Nat.double(1n+Q.half(i)), ei), Dg.half.double(1n+Q.half(i))); %Equal.sym(Nat, 1n+i, Nat.double(1n+Q.half(i)), ei) : Dg.Eq(_, Q.times2(2n+p, 1n)); %Q.times2.out(1n+p, 1n) : Dg.Eq(Nat.double(1n+Q.half(i)), _); Equal.cong(Nat, Nat, x => Nat.double(x), 1n+Q.half(i), Q.times2(1n+p, 1n), inc.carry(p, Q.half(i), h1, (%eh : Dg.Eq(Q.halved(p, _), 2n); h2)))), +e => (+ei = {(%Q.halves(i) : Dg.Eq(1n+_, Q.bit(True{}, Q.half(i))); %Equal.sym(Bool, Q.odd(i), False{}, e) : Dg.Eq(1n+Q.bit(_, Q.half(i)), Q.bit(True{}, Q.half(i))); {==}) : Dg.Eq(1n+i, Q.bit(True{}, Q.half(i)))}; +eh = Equal.trans(Nat, Q.half(1n+i), Q.half(Q.bit(True{}, Q.half(i))), Q.half(i), Equal.cong(Nat, Nat, x => Q.half(x), 1n+i, Q.bit(True{}, Q.half(i)), ei), Q.bit.half(True{}, Q.half(i))); K.zero.succ(Dg.Eq(1n+i, Q.times2(2n+p, 1n)), 0n, Equal.cong(Nat, Nat, x => K.pred(x), 1n, 2n, Equal.trans(Nat, 1n, Q.halved(p, Q.half(i)), 2n, Equal.sym(Nat, Q.halved(p, Q.half(i)), 1n, h1), Equal.trans(Nat, Q.halved(p, Q.half(i)), Q.halved(p, Q.half(1n+i)), 2n, Equal.cong(Nat, Nat, x => Q.halved(p, x), Q.half(i), Q.half(1n+i), Equal.sym(Nat, Q.half(1n+i), Q.half(i), eh)), h2))))))

def inc.split.of(n: Nat, +k0: Nat, +i: Nat, +h1: Dg.Top(k0, i), +e: Dg.Eq(Q.halved(k0, 1n+i), n)) -> Either<&2, &2, Dg.Top(k0, 1n+i), Dg.Eq(1n+i, Q.times2(1n+k0, 1n))>:
  match n:
    case 0n:
      +le = Dg.halved.mono(k0, i, 1n+i, K.le.succ(i, i, K.le.refl(i)))
      K.ff(Either<&2, &2, Dg.Top(k0, 1n+i), Dg.Eq(1n+i, Q.times2(1n+k0, 1n))>, (%h1 : L.Le(_, 0n); %e : L.Le(Q.halved(k0, i), _); le))
    case 1n:
      Inl{e}
    case 2n:
      Inr{inc.carry(k0, i, h1, e)}
    case 3n+m:
      +le = Dg.halved.next(k0, i)
      K.ff(Either<&2, &2, Dg.Top(k0, 1n+i), Dg.Eq(1n+i, Q.times2(1n+k0, 1n))>, (%e : L.Le(_, 2n); %h1 : L.Le(Q.halved(k0, 1n+i), 1n+_); le))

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

def num.eq.high(+e: Nat, +g: Nat, +h: {Bool.or(Nat.is_eq(e, 0n), Nat.is_eq(Q.halved(23n, g), 1n)) == True{} : Bool}, +l: L.Le(1n, e)) -> Dg.Top(23n, g):
  K.eq.nat(Q.halved(23n, g), 1n, (%Vi.is.zero.no(e, l) : {Bool.or(_, Nat.is_eq(Q.halved(23n, g), 1n)) == True{} : Bool}; h))

def size.high(+e: Nat, +g: Nat, +h: Dg.Top(23n, g)) -> Dg.Eq(Q.halved(23n, Cl.Size(e, g)), 1n+e):
  %Equal.sym(Nat, Q.halved(23n, Cl.Size(e, g)), Nat.add(e, Q.halved(23n, g)), Dg.halved.sum(23n, e, g)) : Dg.Eq(_, 1n+e)
  %Equal.sym(Nat, Q.halved(23n, g), 1n, h) : Dg.Eq(Nat.add(e, _), 1n+e)
  K.add.comm(e, 1n)

def size.cmp(+e: Nat, +g: Nat, +c: Nat, +ha: Ne.Fits(31n, Cl.Size(e, g)), +hc: Ne.Fits(8n, c)) ->
  {U32.cmp(Gr.U(Cl.Size(e, g)), U32{Sd.Word.cat(23n, 9n, N.from(23n, 0n), N.from(9n, c))}) == W.seq(Nat.cmp(Q.halved(23n, Cl.Size(e, g)), c), Nat.cmp(N.to(23n, N.from(23n, Cl.Size(e, g))), 0n)) : Cmp}:
  %rem.eq(23n, Cl.Size(e, g)) :
    {U32.cmp(Gr.U(_), U32{Sd.Word.cat(23n, 9n, N.from(23n, 0n), N.from(9n, c))}) == W.seq(Nat.cmp(Q.halved(23n, Cl.Size(e, g)), c), Nat.cmp(N.to(23n, N.from(23n, Cl.Size(e, g))), 0n)) : Cmp}
  Vi.cmp(Q.halved(23n, Cl.Size(e, g)), N.to(23n, N.from(23n, Cl.Size(e, g))), c, 0n, Dg.halved.fits(23n, 8n, Cl.Size(e, g), ha), D.fits.to(23n, N.from(23n, Cl.Size(e, g))), hc, {==})

def size.lt(+e: Nat, +g: Nat, +c: Nat, +ha: Ne.Fits(31n, Cl.Size(e, g)), +hc: Ne.Fits(8n, c), +hl: L.Le(1n+Q.halved(23n, Cl.Size(e, g)), c)) ->
  {U32.is_lt(Gr.U(Cl.Size(e, g)), U32{Sd.Word.cat(23n, 9n, N.from(23n, 0n), N.from(9n, c))}) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(Gr.U(Cl.Size(e, g)), U32{Sd.Word.cat(23n, 9n, N.from(23n, 0n), N.from(9n, c))}), W.seq(Nat.cmp(Q.halved(23n, Cl.Size(e, g)), c), Nat.cmp(N.to(23n, N.from(23n, Cl.Size(e, g))), 0n)), size.cmp(e, g, c, ha, hc)) :
    {Cmp.is_lt(_) == True{} : Bool}
  %Equal.sym(Cmp, Nat.cmp(Q.halved(23n, Cl.Size(e, g)), c), LT{}, Vi.lt.cmp(Q.halved(23n, Cl.Size(e, g)), c, hl)) : {Cmp.is_lt(W.seq(_, Nat.cmp(N.to(23n, N.from(23n, Cl.Size(e, g))), 0n))) == True{} : Bool}
  {==}

def size.ge(+e: Nat, +g: Nat, +c: Nat, +ha: Ne.Fits(31n, Cl.Size(e, g)), +hc: Ne.Fits(8n, c), +hl: L.Le(c, Q.halved(23n, Cl.Size(e, g)))) ->
  {U32.is_lt(Gr.U(Cl.Size(e, g)), U32{Sd.Word.cat(23n, 9n, N.from(23n, 0n), N.from(9n, c))}) == False{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(Gr.U(Cl.Size(e, g)), U32{Sd.Word.cat(23n, 9n, N.from(23n, 0n), N.from(9n, c))}), W.seq(Nat.cmp(Q.halved(23n, Cl.Size(e, g)), c), Nat.cmp(N.to(23n, N.from(23n, Cl.Size(e, g))), 0n)), size.cmp(e, g, c, ha, hc)) :
    {Cmp.is_lt(_) == False{} : Bool}
  %Equal.sym(Bool, Cmp.is_lt(W.seq(Nat.cmp(Q.halved(23n, Cl.Size(e, g)), c), Nat.cmp(N.to(23n, N.from(23n, Cl.Size(e, g))), 0n))),
    Bool.and(Cmp.is_eq(Nat.cmp(Q.halved(23n, Cl.Size(e, g)), c)), Cmp.is_lt(Nat.cmp(N.to(23n, N.from(23n, Cl.Size(e, g))), 0n))),
    By.cmp(Nat.cmp(Q.halved(23n, Cl.Size(e, g)), c), a => @h: {Cmp.is_lt(a) == False{} : Bool} -> {Cmp.is_lt(W.seq(a, Nat.cmp(N.to(23n, N.from(23n, Cl.Size(e, g))), 0n))) == Bool.and(Cmp.is_eq(a), Cmp.is_lt(Nat.cmp(N.to(23n, N.from(23n, Cl.Size(e, g))), 0n))) : Bool}, h => K.ft({True{} == False{} : Bool}, h), h => {==}, h => {==})(Q.nle(c, Q.halved(23n, Cl.Size(e, g)), hl))) : {_ == False{} : Bool}
  %Equal.sym(Bool, Cmp.is_lt(Nat.cmp(N.to(23n, N.from(23n, Cl.Size(e, g))), 0n)), False{}, By.nat(N.to(23n, N.from(23n, Cl.Size(e, g))), n => {Cmp.is_lt(Nat.cmp(n, 0n)) == False{} : Bool}, {==}, _ => {==})) : {Bool.and(Cmp.is_eq(Nat.cmp(Q.halved(23n, Cl.Size(e, g)), c)), _) == False{} : Bool}
  K.and.f(Cmp.is_eq(Nat.cmp(Q.halved(23n, Cl.Size(e, g)), c)))

def u32.lt.flip(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_lt(b, a) == False{} : Bool}:
  %Equal.sym(U32, a, Gr.U(U32.to_nat(a)), Nu.of(a)) : {U32.is_lt(b, _) == False{} : Bool}
  %Equal.sym(U32, b, Gr.U(U32.to_nat(b)), Nu.of(b)) : {U32.is_lt(_, Gr.U(U32.to_nat(a))) == False{} : Bool}
  %Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(b)), Gr.U(U32.to_nat(a))), Nat.is_lt(U32.to_nat(b), U32.to_nat(a)), Nu.lt(U32.to_nat(b), U32.to_nat(a), Nu.to.fits(b), Nu.to.fits(a))) : {_ == False{} : Bool}
  Q.nle(U32.to_nat(a), U32.to_nat(b), K.lt.weak(U32.to_nat(a), U32.to_nat(b), Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(Gr.U(U32.to_nat(a)), Gr.U(U32.to_nat(b))), True{}, Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(a)), Gr.U(U32.to_nat(b))), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Nu.lt(U32.to_nat(a), U32.to_nat(b), Nu.to.fits(a), Nu.to.fits(b))), (%Nu.of(a) : {U32.is_lt(_, Gr.U(U32.to_nat(b))) == True{} : Bool}; %Nu.of(b) : {U32.is_lt(a, _) == True{} : Bool}; h))))

def low.eq(+c: Nat, h: {c == U32.to_nat(65387) : Nat}) -> {65387 == Gr.U(c) : U32}:
  %Equal.sym(Nat, c, U32.to_nat(65387), h) : {65387 == Gr.U(_) : U32}
  Nu.of(65387)

def low.fits30(+c: Nat, h: {c == U32.to_nat(65387) : Nat}) -> Ne.Fits(30n, c):
  %Equal.sym(Nat, c, U32.to_nat(65387), h) : Ne.Fits(30n, _)
  Dg.fits.halved(30n, 0n, U32.to_nat(65387), (%Rd.zero.of(Q.halved(30n, U32.to_nat(65387)), N.fits.le(32n, Q.halved(30n, U32.to_nat(65387)), U32.to_nat(65387), Ro.halved.le(30n, U32.to_nat(65387)), Nu.to.fits(65387)), (%Nu.right(30n, U32.to_nat(65387), Nu.to.fits(65387)) : {0 == _ : U32}; %Nu.of(65387) : {0 == O.Right(_, 30n) : U32}; {==})) : Ne.Fits(0n, _); {==}))

def low.add(+c0: Nat, +k: Nat, +c1: Nat, +hc0: {65387 == Gr.U(c0) : U32}, +f0: Ne.Fits(30n, c0), +fk: Ne.Fits(30n, k), +hc1: {U32.add(65387, Gr.U(k)) == Gr.U(c1) : U32}, +f1: Nu.Fits(c1)) -> Dg.Eq(Nat.add(c0, k), c1):
  +fa = Su.fits.sum(c0, k, 30n, f0, fk)
  %Nu.to(Nat.add(c0, k), Nu.small(31n, Nat.add(c0, k), {==}, fa)) : Dg.Eq(_, c1)
  %Nu.to(c1, f1) : Dg.Eq(U32.to_nat(Gr.U(Nat.add(c0, k))), _)
  Equal.cong(U32, Nat, u => U32.to_nat(u), Gr.U(Nat.add(c0, k)), Gr.U(c1),
    Equal.trans(U32, Gr.U(Nat.add(c0, k)), U32.add(Gr.U(c0), Gr.U(k)), Gr.U(c1), Gr.nat(c0, k),
      (%hc0 : {U32.add(_, Gr.U(k)) == Gr.U(c1) : U32}; hc1)))

def pure.big.ge(+e: Nat, +c0: Nat, +c1: Nat, +most: L.Le(e, 253n), +ge: L.Le(149n, e), +h0: {c0 == U32.to_nat(65387) : Nat}, +h1: {c1 == U32.to_nat(65536) : Nat}) ->
  {U32.is_ge(Vi.Low(e), 65536) == True{} : Bool}:
  +e0 = low.eq(c0, h0)
  +f0 = low.fits30(c0, h0)
  +e1 = {(%Equal.sym(Nat, c1, U32.to_nat(65536), h1) : {65536 == Gr.U(_) : U32}; Nu.of(65536)) : {65536 == Gr.U(c1) : U32}}
  +f1 = {(%Equal.sym(Nat, c1, U32.to_nat(65536), h1) : Nu.Fits(_); Nu.to.fits(65536)) : Nu.Fits(c1)}
  +sum = low.add(c0, 149n, c1, e0, f0, {==}, e1, f1)
  +fa = Su.fits.sum(e, c0, 30n, N.fits.le(30n, e, 253n, most, {==}), f0)
  %Equal.sym(U32, 65387, Gr.U(c0), e0) : {U32.is_ge(U32.add(Gr.U(e), _), 65536) == True{} : Bool}
  %Gr.nat(e, c0) : {U32.is_ge(_, 65536) == True{} : Bool}
  %Equal.sym(U32, 65536, Gr.U(c1), e1) : {U32.is_ge(Gr.U(Nat.add(e, c0)), _) == True{} : Bool}
  Nu.ge.yes(Nat.add(e, c0), c1, Nu.small(31n, Nat.add(e, c0), {==}, fa), f1,
    L.le([e, c0, c1], [L.F{L.C{149n}, L.V{0n}}, L.F{L.V{2n}, L.P{L.V{1n}, L.C{149n}}}], L.V{2n}, L.P{L.V{0n}, L.V{1n}}, (ge, (L.eq.le(L.Ev(L.V{2n}, [e, c0, c1]), L.Ev(L.P{L.V{1n}, L.C{149n}}, [e, c0, c1]), Equal.sym(Nat, Nat.add(c0, 149n), c1, sum)), {==}))))

# Case 2: e <= 125 (0 < |x| < 1)
# ------------------------------

def low.lt(+e: Nat, +c0: Nat, +c1: Nat, +lt: L.Le(1n+e, 149n), +h0: {c0 == U32.to_nat(65387) : Nat}, +h1: {c1 == U32.to_nat(65536) : Nat}) ->
  {U32.is_ge(Vi.Low(e), 65536) == False{} : Bool}:
  +e0 = low.eq(c0, h0)
  +f0 = low.fits30(c0, h0)
  +e1 = {(%Equal.sym(Nat, c1, U32.to_nat(65536), h1) : {65536 == Gr.U(_) : U32}; Nu.of(65536)) : {65536 == Gr.U(c1) : U32}}
  +f1 = {(%Equal.sym(Nat, c1, U32.to_nat(65536), h1) : Nu.Fits(_); Nu.to.fits(65536)) : Nu.Fits(c1)}
  +sum = low.add(c0, 149n, c1, e0, f0, {==}, e1, f1)
  +fa = Su.fits.sum(e, c0, 30n, N.fits.le(30n, e, 149n, L.le([e], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{149n}}], L.V{0n}, L.C{149n}, (lt, {==})), {==}), f0)
  %Equal.sym(U32, 65387, Gr.U(c0), e0) : {U32.is_ge(U32.add(Gr.U(e), _), 65536) == False{} : Bool}
  %Gr.nat(e, c0) : {U32.is_ge(_, 65536) == False{} : Bool}
  %Equal.sym(U32, 65536, Gr.U(c1), e1) : {U32.is_ge(Gr.U(Nat.add(e, c0)), _) == False{} : Bool}
  Nu.ge.no(Nat.add(e, c0), c1, Nu.small(31n, Nat.add(e, c0), {==}, fa), f1,
    L.le([e, c0, c1], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{149n}}, L.F{L.P{L.V{1n}, L.C{149n}}, L.V{2n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}, (lt, (L.eq.le(L.Ev(L.P{L.V{1n}, L.C{149n}}, [e, c0, c1]), L.Ev(L.V{2n}, [e, c0, c1]), sum), {==}))))

def low.sub(+e: Nat, +k: Nat, +ek: Dg.Eq(Nat.add(e, k), 149n)) -> {U32.sub(65536, Vi.Low(e)) == Gr.U(k) : U32}:
  %Equal.sym(U32, Gr.U(149n), Gr.U(Nat.add(e, k)), Equal.cong(Nat, U32, x => Gr.U(x), 149n, Nat.add(e, k), Equal.sym(Nat, Nat.add(e, k), 149n, ek))) :
    {U32.sub(65536, U32.add(Gr.U(e), 65387)) == Gr.U(k) : U32}
  %Equal.sym(U32, 65536, U32.add(65387, Gr.U(Nat.add(e, k))),
    (%Equal.sym(Nat, Nat.add(e, k), 149n, ek) : {65536 == U32.add(65387, Gr.U(_)) : U32}; {==})) :
    {U32.sub(_, U32.add(Gr.U(e), 65387)) == Gr.U(k) : U32}
  Gr.eq([e, k], [], Gr.G.s{Gr.G.a{Gr.G.k{65387}, Gr.G.n{L.P{L.V{0n}, L.V{1n}}}}, Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.k{65387}}}, Gr.G.n{L.V{1n}}, {==})

def min.u32(c: Bool, +a: Nat, +b: Nat, +fa: Nu.Fits(a), +fb: Nu.Fits(b), +e: {Nat.is_lt(a, b) == c : Bool}) ->
  {U32.min(Gr.U(a), Gr.U(b)) == Gr.U(Bool.pick(Nat, c, a, b)) : U32}:
  match c:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(Gr.U(a), Gr.U(b)), c, Equal.trans(Bool, U32.is_lt(Gr.U(a), Gr.U(b)), Nat.is_lt(a, b), c, Nu.lt(a, b, fa, fb), e)) :
        {Bool.pick(U32, _, Gr.U(a), Gr.U(b)) == Gr.U(a) : U32}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_lt(Gr.U(a), Gr.U(b)), c, Equal.trans(Bool, U32.is_lt(Gr.U(a), Gr.U(b)), Nat.is_lt(a, b), c, Nu.lt(a, b, fa, fb), e)) :
        {Bool.pick(U32, _, Gr.U(a), Gr.U(b)) == Gr.U(b) : U32}
      {==}

# Case 3: 126 <= e <= 148 (1 <= |x| < 2^23)
# -----------------------------------------

def field.high.of(+s: Bool, +e: Nat, +t: Nat, +g: Nat, +et: Dg.Eq(1n+e, t), +top: Dg.Top(23n, g), +most: L.Le(e, 253n)) -> {Vi.Field(Vi.X(s, Cl.Size(e, g))) == Gr.U(t) : U32}:
  +f = N.to(23n, N.from(23n, g))
  +hf = D.fits.to(23n, N.from(23n, g))
  +h8 = {(%et : Ne.Fits(8n, _); N.fits.le(8n, 1n+e, 254n, L.le([e], [L.F{L.V{0n}, L.C{253n}}], L.P{L.C{1n}, L.V{0n}}, L.C{254n}, (most, {==})), {==})) : Ne.Fits(8n, t)}
  +et2 = {(%Equal.sym(Nat, Q.halved(23n, g), 1n, top) : Dg.Eq(Nat.add(e, _), t);
    Equal.trans(Nat, Nat.add(e, 1n), 1n+e, t, K.add.comm(e, 1n), et)) : Dg.Eq(Nat.add(e, Q.halved(23n, g)), t)}
  +es = {(%rem.eq(23n, g) : Dg.Eq(Cl.Size(e, _), Cl.Size(t, f));
    %Vi.size.lead(e, Q.halved(23n, g), f) : Dg.Eq(_, Cl.Size(t, f));
    Equal.cong(Nat, Nat, u => Cl.Size(u, f), Nat.add(e, Q.halved(23n, g)), t, et2)) : Dg.Eq(Cl.Size(e, g), Cl.Size(t, f))}
  %Equal.sym(Nat, Cl.Size(e, g), Cl.Size(t, f), es) : {Vi.Field(Vi.X(s, _)) == Gr.U(t) : U32}
  Vi.field(s, t, f, h8, hf)

def mid.round.eq(+e: Nat, +k0: Nat, +c: Nat, +ek: Dg.Eq(Nat.add(e, Nat.sub(23n, k0)), 149n), +lk0: L.Le(k0, 23n), +hc: {c == U32.to_nat(65410) : Nat}) ->
  {U32.add(65536, Gr.U(k0)) == Gr.U(Nat.add(e, c)) : U32}:
  +e1 = Rd.is.c(c, hc)
  +sum = L.eq([e, k0, Nat.sub(23n, k0)], [L.F{L.P{L.V{1n}, L.V{2n}}, L.C{23n}}, L.F{L.C{149n}, L.P{L.V{0n}, L.V{2n}}}], L.P{L.C{126n}, L.V{1n}}, L.V{0n}, (K.le.sub(k0, 23n, lk0), (Equal.sym(Nat, Nat.add(e, Nat.sub(23n, k0)), 149n, ek), {==})))
  %sum : {U32.add(65536, Gr.U(k0)) == Gr.U(Nat.add(_, c)) : U32}
  %Equal.sym(U32, Gr.U(Nat.add(Nat.add(126n, k0), c)), U32.add(Gr.U(Nat.add(126n, k0)), Gr.U(c)), Gr.nat(Nat.add(126n, k0), c)) : {U32.add(65536, Gr.U(k0)) == _ : U32}
  %e1 : {U32.add(65536, Gr.U(k0)) == U32.add(Gr.U(Nat.add(126n, k0)), _) : U32}
  Gr.eq([k0], [], Gr.G.a{Gr.G.k{65536}, Gr.G.n{L.V{0n}}}, Gr.G.a{Gr.G.n{L.P{L.C{126n}, L.V{0n}}}, Gr.G.k{65410}}, {==})

def mid.round.carry.size(+e: Nat, +t: Nat, +k: Nat, +p: Nat, +k0: Nat, +i: Nat, +one: Nat, +et: Dg.Eq(1n+e, t), +ho: Dg.Eq(1n, one), +ek: Dg.Eq(k, 1n+p), +e23: Dg.Eq(Nat.add(1n+k0, p), 23n), +ep: Dg.Eq(1n+i, Q.times2(1n+k0, one))) ->
  Dg.Eq(Cl.Size(t, Q.times2(p, 1n+i)), Cl.Size(e, Q.times2(k, 1n+i))):
  +eb = {(%Equal.sym(Nat, 1n+i, Q.times2(1n+k0, one), ep) : Dg.Eq(Q.times2(p, _), Q.times2(23n, one));
    %Dg.times2.add(1n+k0, p, one) : Dg.Eq(_, Q.times2(23n, one));
    Equal.cong(Nat, Nat, x => Q.times2(x, one), Nat.add(1n+k0, p), 23n, e23)) : Dg.Eq(Q.times2(p, 1n+i), Q.times2(23n, one))}
  +ec = {(%Equal.sym(Nat, k, 1n+p, ek) : Dg.Eq(Q.times2(_, 1n+i), Nat.add(Q.times2(23n, one), Q.times2(23n, one)));
    %Q.times2.out(p, 1n+i) : Dg.Eq(_, Nat.add(Q.times2(23n, one), Q.times2(23n, one)));
    %Equal.sym(Nat, Q.times2(p, 1n+i), Q.times2(23n, one), eb) : Dg.Eq(Nat.double(_), Nat.add(Q.times2(23n, one), Q.times2(23n, one)));
    Q.twice(Q.times2(23n, one))) : Dg.Eq(Q.times2(k, 1n+i), Nat.add(Q.times2(23n, one), Q.times2(23n, one)))}
  +et2 = {(%ho : Dg.Eq(Nat.add(e, _), t); Equal.trans(Nat, Nat.add(e, 1n), 1n+e, t, K.add.comm(e, 1n), et)) : Dg.Eq(Nat.add(e, one), t)}
  %Equal.sym(Nat, Q.times2(p, 1n+i), Q.times2(23n, one), eb) : Dg.Eq(Cl.Size(t, _), Cl.Size(e, Q.times2(k, 1n+i)))
  %Equal.sym(Nat, Q.times2(k, 1n+i), Nat.add(Q.times2(23n, one), Q.times2(23n, one)), ec) : Dg.Eq(Cl.Size(t, Q.times2(23n, one)), Cl.Size(e, _))
  %et2 : Dg.Eq(Cl.Size(_, Q.times2(23n, one)), Cl.Size(e, Nat.add(Q.times2(23n, one), Q.times2(23n, one))))
  %Equal.sym(Nat, Q.times2(23n, Nat.add(e, one)), Nat.add(Q.times2(23n, e), Q.times2(23n, one)), Cl.times2.sum(23n, e, one)) : Dg.Eq(Nat.add(_, Q.times2(23n, one)), Cl.Size(e, Nat.add(Q.times2(23n, one), Q.times2(23n, one))))
  K.add.assoc(Q.times2(23n, e), Q.times2(23n, one), Q.times2(23n, one))

def mid.round.carry.of(+s: Bool, +e: Nat, +t: Nat, +k: Nat, +p: Nat, +k0: Nat, +i: Nat, +et: Dg.Eq(1n+e, t), +le: L.Le(e, 148n), +ek: Dg.Eq(k, 1n+p), +ek0: Dg.Eq(Nat.add(k0, k), 23n), +ee: Dg.Eq(Nat.add(e, k), 149n), +ep: Dg.Eq(1n+i, Q.times2(1n+k0, 1n))) ->
  {Mt.Out(24n, Mt.Num(23n, s, 1n+i, 65536)) == Vi.X(s, Cl.Size(e, Q.times2(k, 1n+i))) : U32}:
  +e23 = L.eq([k0, p, k], [L.F{L.P{L.V{0n}, L.V{2n}}, L.C{23n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}], L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.C{23n}, (ek0, (Equal.sym(Nat, k, 1n+p, ek), {==})))
  +top2 = {(%Equal.sym(Nat, 1n+i, Q.times2(1n+k0, 1n), ep) : Dg.Top(1n+k0, _); Dg.halved.times2(1n+k0, 1n)) : Dg.Top(1n+k0, 1n+i)}
  +lb = {(%et : L.Le(_, 253n); L.le([e], [L.F{L.V{0n}, L.C{148n}}], L.P{L.C{1n}, L.V{0n}}, L.C{253n}, (le, {==}))) : L.Le(t, 253n)}
  +es = {(%et : Dg.Eq(Nat.add(_, p), 149n);
    L.eq([e, p, k], [L.F{L.P{L.V{0n}, L.V{2n}}, L.C{149n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}], L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.C{149n}, (ee, (Equal.sym(Nat, k, 1n+p, ek), {==})))) : Dg.Eq(Nat.add(t, p), 149n)}
  +eq = mid.round.eq(t, 1n+k0, U32.to_nat(65410),
    (%Equal.sym(Nat, Nat.sub(23n, 1n+k0), p,
      L.eq([Nat.sub(23n, 1n+k0), p, k0], [L.F{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, L.C{23n}}, L.F{L.C{23n}, L.P{L.P{L.C{1n}, L.V{2n}}, L.V{1n}}}], L.V{0n}, L.V{1n}, (K.le.sub(1n+k0, 23n, L.le([k0, p], [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.C{23n}}], L.P{L.C{1n}, L.V{0n}}, L.C{23n}, (L.eq.le(L.Ev(L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, [k0, p]), L.Ev(L.C{23n}, [k0, p]), e23), {==}))), (Equal.sym(Nat, Nat.add(1n+k0, p), 23n, e23), {==})))) : Dg.Eq(Nat.add(t, _), 149n); es),
    L.le([k0, p], [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.C{23n}}], L.P{L.C{1n}, L.V{0n}}, L.C{23n}, (L.eq.le(L.Ev(L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, [k0, p]), L.Ev(L.C{23n}, [k0, p]), e23), {==})), {==})
  +ex = exact.of(s, t, 1n+k0, p, 1n+i, 65536, U32.to_nat(65410), {==}, top2, e23, lb, eq)
  Equal.trans(U32, Mt.Out(24n, Mt.Num(23n, s, 1n+i, 65536)), Vi.X(s, Cl.Size(t, Q.times2(p, 1n+i))), Vi.X(s, Cl.Size(e, Q.times2(k, 1n+i))), ex,
    Equal.cong(Nat, U32, m => Vi.X(s, m), Cl.Size(t, Q.times2(p, 1n+i)), Cl.Size(e, Q.times2(k, 1n+i)),
      mid.round.carry.size(e, t, k, p, k0, i, 1n, et, {==}, ek, e23, ep)))

def pure.mid(+d: Fl.Float.Dir, +s: Bool, +e: Nat, +g: Nat, +h: Vi.Number<Vi.X(s, Cl.Size(e, g)), s, e, g>, +ge: L.Le(126n, e), +le: L.Le(e, 148n), no_near: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}) ->
  {Whole(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g))) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}:
  match h:
    case Vi.Number{_, _, +fits, +most, +all, _, +full, _, _, _}:
      +top = num.eq.high(e, g, full, L.le([e], [L.F{L.C{126n}, L.V{0n}}], L.C{1n}, L.V{0n}, (ge, {==})))
      +sh = size.high(e, g, top)
      +lt150 = size.lt(e, g, 150n, all, {==}, (%Equal.sym(Nat, Q.halved(23n, Cl.Size(e, g)), 1n+e, sh) : L.Le(1n+_, 150n); L.le([e], [L.F{L.V{0n}, L.C{148n}}], L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}, L.C{150n}, (le, {==}))))
      +ge127 = size.ge(e, g, 127n, all, {==}, (%Equal.sym(Nat, Q.halved(23n, Cl.Size(e, g)), 1n+e, sh) : L.Le(127n, _); L.le([e], [L.F{L.C{126n}, L.V{0n}}], L.C{127n}, L.P{L.C{1n}, L.V{0n}}, (ge, {==}))))
      +k = Nat.sub(149n, e)
      +ee = K.le.sub(e, 149n, L.le([e], [L.F{L.V{0n}, L.C{148n}}], L.V{0n}, L.C{149n}, (le, {==})))
      +lk1 = L.le([e, k], [L.F{L.V{0n}, L.C{148n}}, L.F{L.C{149n}, L.P{L.V{0n}, L.V{1n}}}], L.C{1n}, L.V{1n}, (le, (L.eq.le(L.Ev(L.C{149n}, [e, k]), L.Ev(L.P{L.V{0n}, L.V{1n}}, [e, k]), Equal.sym(Nat, Nat.add(e, k), 149n, ee)), {==})))
      +lk23 = L.le([e, k], [L.F{L.C{126n}, L.V{0n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.C{149n}}], L.V{1n}, L.C{23n}, (ge, (L.eq.le(L.Ev(L.P{L.V{0n}, L.V{1n}}, [e, k]), L.Ev(L.C{149n}, [e, k]), ee), {==})))
      +p = Nat.sub(k, 1n)
      +ek = Equal.sym(Nat, 1n+p, k, K.le.sub(1n, k, lk1))
      +k0 = Nat.sub(23n, k)
      +ek0 = {(%K.add.comm(k, k0) : Dg.Eq(_, 23n); K.le.sub(k, 23n, lk23)) : Dg.Eq(Nat.add(k0, k), 23n)}
      +m = Nat.sub(31n, k)
      +em = {(%Equal.sym(Nat, Nat.add(k, 1n+m), 1n+Nat.add(k, m), K.add.succ(k, m)) : Dg.Eq(_, 32n); Equal.cong(Nat, Nat, x => 1n+x, Nat.add(k, m), 31n, K.le.sub(k, 31n, L.le([k], [L.F{L.V{0n}, L.C{23n}}], L.V{0n}, L.C{31n}, (lk23, {==}))))) : Dg.Eq(Nat.add(k, 1n+m), 32n)}
      +fk = N.fits.le(32n, k, 23n, lk23, {==})
      +esub = {(%ee : {U32.sub(Gr.U(1n+_), Gr.U(1n+e)) == Gr.U(k) : U32};
        Gr.eq([e, k], [], Gr.G.s{Gr.G.n{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}}, Gr.G.n{L.P{L.C{1n}, L.V{0n}}}}, Gr.G.n{L.V{1n}}, {==})) : {U32.sub(150, Gr.U(1n+e)) == Gr.U(k) : U32}}
      +ebits = Ro.amount(k, K.le.lt(k, 32n, L.le([k], [L.F{L.V{0n}, L.C{23n}}], L.P{L.C{1n}, L.V{0n}}, L.C{32n}, (lk23, {==}))))
      +ew = {(+r2 = N.to(k, N.from(k, g)); +hr = D.fits.to(k, N.from(k, g)); +hi = Nat.add(Q.times2(k0, Cl.High(s, e)), Q.halved(k, g)); +ea = {(%Equal.sym(Nat, Cl.All(s, Cl.Size(e, g)), Nat.add(Q.times2(23n, Cl.High(s, e)), g), Cl.all.parts(s, e, g)) : Dg.Eq(_, Nat.add(Q.times2(k, hi), r2)); %rem.eq(k, g) : Dg.Eq(Nat.add(Q.times2(23n, Cl.High(s, e)), _), Nat.add(Q.times2(k, hi), r2)); %ek0 : Dg.Eq(Nat.add(Q.times2(_, Cl.High(s, e)), Nat.add(Q.times2(k, Q.halved(k, g)), r2)), Nat.add(Q.times2(k, hi), r2)); %Equal.sym(Nat, Q.times2(Nat.add(k0, k), Cl.High(s, e)), Q.times2(k, Q.times2(k0, Cl.High(s, e))), Dg.times2.add(k0, k, Cl.High(s, e))) : Dg.Eq(Nat.add(_, Nat.add(Q.times2(k, Q.halved(k, g)), r2)), Nat.add(Q.times2(k, hi), r2)); %K.add.assoc(Q.times2(k, Q.times2(k0, Cl.High(s, e))), Q.times2(k, Q.halved(k, g)), r2) : Dg.Eq(_, Nat.add(Q.times2(k, hi), r2)); Equal.cong(Nat, Nat, x2 => Nat.add(x2, r2), Nat.add(Q.times2(k, Q.times2(k0, Cl.High(s, e))), Q.times2(k, Q.halved(k, g))), Q.times2(k, hi), Equal.sym(Nat, Q.times2(k, hi), Nat.add(Q.times2(k, Q.times2(k0, Cl.High(s, e))), Q.times2(k, Q.halved(k, g))), Cl.times2.sum(k, Q.times2(k0, Cl.High(s, e)), Q.halved(k, g))))) : Dg.Eq(Cl.All(s, Cl.Size(e, g)), Nat.add(Q.times2(k, hi), r2))}; %Equal.sym(U32, O.Left(1, k), Gr.U(Q.times2(k, 1n)), Nu.left(k, 1n)) : {U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(_, 1)) == Gr.U(r2) : U32}; %Equal.sym(Word(32n), Fi.Float(s, Cl.Size(e, g)), N.from(32n, Cl.All(s, Cl.Size(e, g))), Cl.all(s, Cl.Size(e, g), all)) : {U32.and(U32{_}, U32.sub(Gr.U(Q.times2(k, 1n)), 1)) == Gr.U(r2) : U32}; %Equal.sym(Nat, Cl.All(s, Cl.Size(e, g)), Nat.add(Q.times2(k, hi), r2), ea) : {U32.and(Gr.U(_), U32.sub(Gr.U(Q.times2(k, 1n)), 1)) == Gr.U(r2) : U32}; Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, N.from(32n, Nat.add(Q.times2(k, hi), r2)), Word.sub(32n, N.from(32n, Q.times2(k, 1n)), N.from(32n, 1n))), N.from(32n, r2), (%em : {Word.and(_, N.from(_, Nat.add(Q.times2(k, hi), r2)), Word.sub(_, N.from(_, Q.times2(k, 1n)), N.from(_, 1n))) == N.from(_, r2) : Word(_)}; (%Equal.sym(Word(Nat.add(k, 1n+m)), Word.sub(Nat.add(k, 1n+m), N.from(Nat.add(k, 1n+m), Q.times2(k, 1n)), N.from(Nat.add(k, 1n+m), 1n)), W.cat(k, 1n+m, W.ones(k), Word.zero(1n+m)), (%Equal.sym(Word(Nat.add(k, 1n+m)), N.from(Nat.add(k, 1n+m), Q.times2(k, 1n)), W.cat(k, 1n+m, Word.zero(k), WCon{True{}, Word.zero(m)}), (%K.add.zero(Q.times2(k, 1n)) : {N.from(Nat.add(k, 1n+m), _) == W.cat(k, 1n+m, Word.zero(k), WCon{True{}, Word.zero(m)}) : Word(Nat.add(k, 1n+m))}; %Equal.sym(Word(Nat.add(k, 1n+m)), N.from(Nat.add(k, 1n+m), Nat.add(Q.times2(k, 1n), 0n)), W.cat(k, 1n+m, N.from(k, 0n), N.from(1n+m, 1n)), Cl.join(k, 1n+m, 1n, 0n, N.eq.fits(k, 0n, N.to.zero(k)))) : {_ == W.cat(k, 1n+m, Word.zero(k), WCon{True{}, Word.zero(m)}) : Word(Nat.add(k, 1n+m))}; {==})) : {Word.sub(Nat.add(k, 1n+m), _, N.from(Nat.add(k, 1n+m), 1n)) == W.cat(k, 1n+m, W.ones(k), Word.zero(1n+m)) : Word(Nat.add(k, 1n+m))}; %Equal.sym(Nat, k, 1n+p, ek) : {Word.sub(Nat.add(_, 1n+m), W.cat(_, 1n+m, Word.zero(_), WCon{True{}, Word.zero(m)}), N.from(Nat.add(_, 1n+m), 1n)) == W.cat(_, 1n+m, W.ones(_), Word.zero(1n+m)) : Word(Nat.add(_, 1n+m))}; W.con.eq(Nat.add(p, 1n+m), True{}, Word.adc(Nat.add(p, 1n+m), W.cat(p, 1n+m, Word.zero(p), WCon{True{}, Word.zero(m)}), Word.zero(Nat.add(p, 1n+m)), True{}, False{}), W.cat(p, 1n+m, W.ones(p), Word.zero(1n+m)), dec.zero(p, m)))) : {Word.and(Nat.add(k, 1n+m), N.from(Nat.add(k, 1n+m), Nat.add(Q.times2(k, hi), r2)), _) == N.from(Nat.add(k, 1n+m), r2) : Word(Nat.add(k, 1n+m))}; Vi.mask(k, 1n+m, hi, r2, hr))))) : {U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(O.Left(1, k), 1)) == Gr.U(N.to(k, N.from(k, g))) : U32}}
      +r = N.to(k, N.from(k, g))
      +fr = Nu.small(k, r, L.le([k], [L.F{L.V{0n}, L.C{23n}}], L.V{0n}, L.C{32n}, (lk23, {==})), D.fits.to(k, N.from(k, g)))
      +ewne = {(%Equal.sym(Bool, U32.is_eq(Gr.U(r), 0), Nat.is_eq(r, 0n), Nu.eq(r, 0n, fr, {==})) : {Bool.not(_) == Dg.Lost(k, g) : Bool};
        %Equal.sym(Bool, Nat.is_eq(r, 0n), Bool.not(Dg.Lost(k, g)), (%add.eq.left(Q.times2(k, Q.halved(k, g)), N.to(k, N.from(k, g))) : {_ == Bool.not(Dg.Lost(k, g)) : Bool}; %Equal.sym(Nat, Nat.add(Q.times2(k, Q.halved(k, g)), N.to(k, N.from(k, g))), g, rem.eq(k, g)) : {Nat.is_eq(Q.times2(k, Q.halved(k, g)), _) == Bool.not(Dg.Lost(k, g)) : Bool}; Ro.lost(k, g))) : {Bool.not(_) == Dg.Lost(k, g) : Bool};
        By.bool(Dg.Lost(k, g), b => {Bool.not(Bool.not(b)) == b : Bool}, {==}, {==})) : {U32.is_ne(Gr.U(r), 0) == Dg.Lost(k, g) : Bool}}
      +up = Bool.and(Away(d, s), Dg.Lost(k, g))
      +i = Q.halved(k, g)
      +ti = {(%Dg.halved.add(k, k0, g) : Dg.Eq(_, 1n);
        %K.add.comm(k0, k) : Dg.Eq(Q.halved(_, g), 1n); %Equal.sym(Nat, Nat.add(k0, k), 23n, ek0) : Dg.Eq(Q.halved(_, g), 1n); top) : Dg.Top(k0, i)}
      +all2 = {(+m2 = Q.times2(k, Nat.add(Fi.One(up), i)); Dg.fits.halved(23n, 8n, Cl.Size(e, m2), (%Equal.sym(Nat, Q.halved(23n, Cl.Size(e, m2)), Nat.add(e, Q.halved(23n, m2)), Dg.halved.sum(23n, e, m2)) : Ne.Fits(8n, _); N.fits.le(8n, Nat.add(e, Q.halved(23n, m2)), 150n, L.le([e, Q.halved(23n, m2)], [L.F{L.V{0n}, L.C{148n}}, L.F{L.V{1n}, L.C{2n}}], L.P{L.V{0n}, L.V{1n}}, L.C{150n}, (le, ((%ek0 : L.Le(Q.halved(_, Q.times2(k, Nat.add(Fi.One(up), i))), 2n); %K.add.comm(k, k0) : L.Le(Q.halved(_, Q.times2(k, Nat.add(Fi.One(up), i))), 2n); %Equal.sym(Nat, Q.halved(Nat.add(k, k0), Q.times2(k, Nat.add(Fi.One(up), i))), Q.halved(k0, Q.halved(k, Q.times2(k, Nat.add(Fi.One(up), i)))), Dg.halved.add(k, k0, Q.times2(k, Nat.add(Fi.One(up), i)))) : L.Le(_, 2n); %Equal.sym(Nat, Q.halved(k, Q.times2(k, Nat.add(Fi.One(up), i))), Nat.add(Fi.One(up), i), Dg.halved.times2(k, Nat.add(Fi.One(up), i))) : L.Le(Q.halved(k0, _), 2n); By.bool(up, up23 => L.Le(Q.halved(k0, Nat.add(Fi.One(up23), i)), 2n), (%ti : L.Le(Q.halved(k0, 1n+i), 1n+_); Dg.halved.next(k0, i)), (%Equal.sym(Nat, Q.halved(k0, i), 1n, ti) : L.Le(_, 2n); {==}))), {==}))), {==})))) : Ne.Fits(31n, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i))))}
      %Equal.sym(U32, Vi.Abs(Vi.X(s, Cl.Size(e, g))), Gr.U(Cl.Size(e, g)), Vi.abs(s, Cl.Size(e, g), all)) :
        {Bool.pick(U32, U32.is_lt(_, 1258291200), Bool.pick(U32, U32.is_lt(_, 1065353216), U32.or(Vi.Sig(Vi.X(s, Cl.Size(e, g))), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(_, 0))), 1065353216, 0)), Whole.mid(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g)))), Bool.pick(U32, U32.is_lt(2139095040, _), 2143289344, Vi.X(s, Cl.Size(e, g)))) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}
      %Equal.sym(Bool, U32.is_lt(Gr.U(Cl.Size(e, g)), 1258291200), True{}, lt150) :
        {Bool.pick(U32, _, Bool.pick(U32, U32.is_lt(Gr.U(Cl.Size(e, g)), 1065353216), U32.or(Vi.Sig(Vi.X(s, Cl.Size(e, g))), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(Gr.U(Cl.Size(e, g)), 0))), 1065353216, 0)), Whole.mid(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g)))), Bool.pick(U32, U32.is_lt(2139095040, Gr.U(Cl.Size(e, g))), 2143289344, Vi.X(s, Cl.Size(e, g)))) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}
      %Equal.sym(Bool, U32.is_lt(Gr.U(Cl.Size(e, g)), 1065353216), False{}, ge127) :
        {Bool.pick(U32, _, U32.or(Vi.Sig(Vi.X(s, Cl.Size(e, g))), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(Gr.U(Cl.Size(e, g)), 0))), 1065353216, 0)), Whole.mid(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g)))) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}
      %Equal.sym(U32, Vi.Field(Vi.X(s, Cl.Size(e, g))), Gr.U(1n+e), field.high.of(s, e, 1n+e, g, {==}, top, most)) :
        {U32.add(U32.sub(Vi.X(s, Cl.Size(e, g)), U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(O.Left(1, Wo.Bits(U32.sub(150, _))), 1))),
          Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(O.Left(1, Wo.Bits(U32.sub(150, _))), 1)), 0))), O.Left(1, Wo.Bits(U32.sub(150, _))), 0)) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}
      %Equal.sym(U32, U32.sub(150, Gr.U(1n+e)), Gr.U(k), esub) :
        {U32.add(U32.sub(Vi.X(s, Cl.Size(e, g)), U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(O.Left(1, Wo.Bits(_)), 1))),
          Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(O.Left(1, Wo.Bits(_)), 1)), 0))), O.Left(1, Wo.Bits(_)), 0)) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}
      %Equal.sym(Nat, Wo.Bits(Gr.U(k)), k, ebits) :
        {U32.add(U32.sub(Vi.X(s, Cl.Size(e, g)), U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(O.Left(1, _), 1))),
          Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(O.Left(1, _), 1)), 0))), O.Left(1, _), 0)) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}
      %Equal.sym(U32, U32.and(Vi.X(s, Cl.Size(e, g)), U32.sub(O.Left(1, k), 1)), Gr.U(r), ew) :
        {U32.add(U32.sub(Vi.X(s, Cl.Size(e, g)), _), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(_, 0))), O.Left(1, k), 0)) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}
      %Equal.sym(U32, O.Left(1, k), Gr.U(Q.times2(k, 1n)), Nu.left(k, 1n)) :
        {U32.add(U32.sub(Vi.X(s, Cl.Size(e, g)), Gr.U(r)), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(Gr.U(r), 0))), _, 0)) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}
      %Equal.sym(Bool, U32.is_ne(Gr.U(r), 0), Dg.Lost(k, g), ewne) :
        {U32.add(U32.sub(Vi.X(s, Cl.Size(e, g)), Gr.U(r)), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(_)), Gr.U(Q.times2(k, 1n)), 0)) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}
      %Equal.sym(U32, Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(Dg.Lost(k, g))), Gr.U(Q.times2(k, 1n)), 0), Bool.pick(U32, up, Gr.U(Q.times2(k, 1n)), 0), pick.and(Away(d, s), Dg.Lost(k, g), Gr.U(Q.times2(k, 1n)), 0)) :
        {U32.add(U32.sub(Vi.X(s, Cl.Size(e, g)), Gr.U(r)), _) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}
      %Equal.sym(U32, U32.add(U32.sub(Vi.X(s, Cl.Size(e, g)), Gr.U(r)), Bool.pick(U32, up, Gr.U(Q.times2(k, 1n)), 0)), Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))), (+r3 = N.to(k, N.from(k, g)); +q = Q.halved(k, g); +er = rem.eq(k, g); %Equal.sym(Word(32n), Fi.Float(s, Cl.Size(e, g)), N.from(32n, Cl.All(s, Cl.Size(e, g))), Cl.all(s, Cl.Size(e, g), all)) : {U32.add(U32.sub(U32{_}, Gr.U(r3)), Bool.pick(U32, up, Gr.U(Q.times2(k, 1n)), 0)) == Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), q)))) : U32}; %Equal.sym(Word(32n), Fi.Float(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), q)))), N.from(32n, Cl.All(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), q))))), Cl.all(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), q))), all2)) : {U32.add(U32.sub(Gr.U(Cl.All(s, Cl.Size(e, g))), Gr.U(r3)), Bool.pick(U32, up, Gr.U(Q.times2(k, 1n)), 0)) == U32{_} : U32}; %er : {U32.add(U32.sub(Gr.U(Cl.All(s, Cl.Size(e, _))), Gr.U(r3)), Bool.pick(U32, up, Gr.U(Q.times2(k, 1n)), 0)) == Gr.U(Cl.All(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), q))))) : U32}; By.bool(up, up2 => {U32.add(U32.sub(Gr.U(Cl.All(s, Cl.Size(e, Nat.add(Q.times2(k, q), r3)))), Gr.U(r3)), Bool.pick(U32, up2, Gr.U(Q.times2(k, 1n)), 0)) == Gr.U(Cl.All(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up2), q))))) : U32}, (%Equal.sym(Nat, Q.times2(k, 1n+q), Nat.add(Q.times2(k, 1n), Q.times2(k, q)), Cl.times2.sum(k, 1n, q)) : {U32.add(U32.sub(Gr.U(Cl.All(s, Cl.Size(e, Nat.add(Q.times2(k, q), r3)))), Gr.U(r3)), Gr.U(Q.times2(k, 1n))) == Gr.U(Cl.All(s, Cl.Size(e, _))) : U32}; Gr.eq([Q.times2(31n, Fi.One(s)), Q.times2(23n, e), Q.times2(k, q), r3, Q.times2(k, 1n)], [], Gr.G.a{Gr.G.s{Gr.G.n{L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}}}, Gr.G.n{L.V{3n}}}, Gr.G.n{L.V{4n}}}, Gr.G.n{L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{4n}, L.V{2n}}}}}, {==})), Gr.eq([Q.times2(31n, Fi.One(s)), Q.times2(23n, e), Q.times2(k, q), r3], [], Gr.G.a{Gr.G.s{Gr.G.n{L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.V{3n}}}}}, Gr.G.n{L.V{3n}}}, Gr.G.k{0}}, Gr.G.n{L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}}, {==})))) :
        {_ == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}
      +qlt = low.lt(e, U32.to_nat(65387), U32.to_nat(65536), L.le([e], [L.F{L.V{0n}, L.C{148n}}], L.P{L.C{1n}, L.V{0n}}, L.C{149n}, (le, {==})), {==}, {==})
      %Equal.sym(Bool, U32.is_ge(Vi.Low(e), 65536), False{}, qlt) :
        {Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))) == Mt.Out(24n, Fl.Float.Class.num{Bool.pick(Fl.Float.Real<24n>, _, Fl.Float.Real{s, N.from(24n, g), Vi.Low(e)}, Fl.Float.Real.integral.of(d, 24n, s, Fl.Float.shr_jam(U32.to_nat(U32.min(U32.sub(65536, Vi.Low(e)), 26)), 26n, WCon{False{}, WCon{False{}, N.from(24n, g)}})))}) : U32}
      %Equal.sym(U32, U32.sub(65536, Vi.Low(e)), Gr.U(k), low.sub(e, k, ee)) :
        {Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))) == Mt.Out(24n, Fl.Float.Class.num{Fl.Float.Real.integral.of(d, 24n, s, Fl.Float.shr_jam(U32.to_nat(U32.min(_, 26)), 26n, WCon{False{}, WCon{False{}, N.from(24n, g)}}))}) : U32}
      +emin = min.u32(True{}, k, 26n, fk, {==}, K.le.lt(k, 26n, L.le([k], [L.F{L.V{0n}, L.C{23n}}], L.P{L.C{1n}, L.V{0n}}, L.C{26n}, (lk23, {==}))))
      %Equal.sym(U32, U32.min(Gr.U(k), 26), Gr.U(k), emin) :
        {Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))) == Mt.Out(24n, Fl.Float.Class.num{Fl.Float.Real.integral.of(d, 24n, s, Fl.Float.shr_jam(U32.to_nat(_), 26n, WCon{False{}, WCon{False{}, N.from(24n, g)}}))}) : U32}
      %Equal.sym(Nat, U32.to_nat(Gr.U(k)), k, Nu.to(k, fk)) :
        {Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))) == Mt.Out(24n, Fl.Float.Class.num{Fl.Float.Real.integral.of(d, 24n, s, Fl.Float.shr_jam(_, 26n, WCon{False{}, WCon{False{}, N.from(24n, g)}}))}) : U32}
      %Equal.sym(Nat, k, 1n+p, ek) :
        {Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))) == Mt.Out(24n, Fl.Float.Class.num{Fl.Float.Real.integral.of(d, 24n, s, Fl.Float.shr_jam(_, 26n, WCon{False{}, WCon{False{}, N.from(24n, g)}}))}) : U32}
      %Equal.sym(Fl.Float.Real<24n>, Fl.Float.Real.integral.of(d, 24n, s, Fl.Float.shr_jam(1n+p, 26n, WCon{False{}, WCon{False{}, N.from(24n, g)}})),
        Fl.Float.Real{s, N.from(24n, Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p, g))), Q.halved(1n+p, g))), 65536}, integral.step(d, s, g, p, fits, no_near)) :
        {Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))) == Mt.Out(24n, Fl.Float.Class.num{_}) : U32}
      %ek : {Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))) == Mt.Out(24n, Mt.Num(23n, s, Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(_, g))), Q.halved(_, g)), 65536)) : U32}
      Equal.sym(U32, Mt.Out(24n, Mt.Num(23n, s, Nat.add(Fi.One(up), i), 65536)), Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up), i)))),
        (+lk0 = L.le([k0, k], [L.F{L.P{L.V{0n}, L.V{1n}}, L.C{23n}}], L.V{0n}, L.C{23n}, (L.eq.le(L.Ev(L.P{L.V{0n}, L.V{1n}}, [k0, k]), L.Ev(L.C{23n}, [k0, k]), ek0), {==})); +subk = L.eq([Nat.sub(23n, k0), k, k0], [L.F{L.P{L.V{2n}, L.V{0n}}, L.C{23n}}, L.F{L.C{23n}, L.P{L.V{2n}, L.V{1n}}}], L.V{0n}, L.V{1n}, (K.le.sub(k0, 23n, lk0), (Equal.sym(Nat, Nat.add(k0, k), 23n, ek0), {==}))); +eq = mid.round.eq(e, k0, U32.to_nat(65410), (%Equal.sym(Nat, Nat.sub(23n, k0), k, subk) : Dg.Eq(Nat.add(e, _), 149n); ee), lk0, {==}); +lb = L.le([e], [L.F{L.V{0n}, L.C{148n}}], L.V{0n}, L.C{253n}, (le, {==})); By.bool(up, up22 => {Mt.Out(24n, Mt.Num(23n, s, Nat.add(Fi.One(up22), i), 65536)) == Vi.X(s, Cl.Size(e, Q.times2(k, Nat.add(Fi.One(up22), i)))) : U32}, {\{Inl: t1 => exact.of(s, e, k0, k, 1n+i, 65536, U32.to_nat(65410), {==}, t1, ek0, lb, eq); \{Inr: ep => mid.round.carry.of(s, e, 1n+e, k, p, k0, i, {==}, le, ek, ek0, ee, ep); \{}}} : @sp2: Either<&2, &2, Dg.Top(k0, 1n+i), Dg.Eq(1n+i, Q.times2(1n+k0, 1n))> -> {Mt.Out(24n, Mt.Num(23n, s, 1n+i, 65536)) == Vi.X(s, Cl.Size(e, Q.times2(k, 1n+i))) : U32}}(inc.split.of(Q.halved(k0, 1n+i), k0, i, ti, {==})), exact.of(s, e, k0, k, i, 65536, U32.to_nat(65410), {==}, ti, ek0, lb, eq))))

def nat.lt.gt(a: Nat, b: Nat) -> {Nat.is_lt(a, b) == Cmp.is_gt(Nat.cmp(b, a)) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      nat.lt.gt(p, q)

def u32.gt.lt(+a: U32, +b: U32, h: {U32.cmp(a, b) == GT{} : Cmp}) -> {U32.is_lt(b, a) == True{} : Bool}:
  %Equal.sym(U32, a, Gr.U(U32.to_nat(a)), Nu.of(a)) : {U32.is_lt(b, _) == True{} : Bool}
  %Equal.sym(U32, b, Gr.U(U32.to_nat(b)), Nu.of(b)) : {U32.is_lt(_, Gr.U(U32.to_nat(a))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(b)), Gr.U(U32.to_nat(a))), Nat.is_lt(U32.to_nat(b), U32.to_nat(a)), Nu.lt(U32.to_nat(b), U32.to_nat(a), Nu.to.fits(b), Nu.to.fits(a))) : {_ == True{} : Bool}
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), U32.to_nat(a)), Cmp.is_gt(Nat.cmp(U32.to_nat(a), U32.to_nat(b))), True{},
    nat.lt.gt(U32.to_nat(b), U32.to_nat(a)),
    Equal.cong(Cmp, Bool, q => Cmp.is_gt(q), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), GT{},
      Equal.trans(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(Gr.U(U32.to_nat(a)), Gr.U(U32.to_nat(b))), GT{},
        Equal.sym(Cmp, U32.cmp(Gr.U(U32.to_nat(a)), Gr.U(U32.to_nat(b))), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Nu.cmp(U32.to_nat(a), U32.to_nat(b), Nu.to.fits(a), Nu.to.fits(b))),
        (%Nu.of(a) : {U32.cmp(_, Gr.U(U32.to_nat(b))) == GT{} : Cmp}; %Nu.of(b) : {U32.cmp(a, _) == GT{} : Cmp}; h))))

def u32.lt.trans(+a: U32, +b: U32, +c: U32, h1: {U32.is_lt(a, b) == True{} : Bool}, h2: {U32.is_lt(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  %Equal.sym(U32, a, Gr.U(U32.to_nat(a)), Nu.of(a)) : {U32.is_lt(_, c) == True{} : Bool}
  %Equal.sym(U32, c, Gr.U(U32.to_nat(c)), Nu.of(c)) : {U32.is_lt(Gr.U(U32.to_nat(a)), _) == True{} : Bool}
  Nu.lt.yes(U32.to_nat(a), U32.to_nat(c), Nu.to.fits(a), Nu.to.fits(c),
    K.le.trans(1n+U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
      K.lt.le(U32.to_nat(a), U32.to_nat(b),
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(Gr.U(U32.to_nat(a)), Gr.U(U32.to_nat(b))), True{},
          Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(a)), Gr.U(U32.to_nat(b))), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Nu.lt(U32.to_nat(a), U32.to_nat(b), Nu.to.fits(a), Nu.to.fits(b))),
          (%Nu.of(a) : {U32.is_lt(_, Gr.U(U32.to_nat(b))) == True{} : Bool}; %Nu.of(b) : {U32.is_lt(a, _) == True{} : Bool}; h1))),
      K.lt.weak(U32.to_nat(b), U32.to_nat(c),
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), U32.to_nat(c)), U32.is_lt(Gr.U(U32.to_nat(b)), Gr.U(U32.to_nat(c))), True{},
          Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(b)), Gr.U(U32.to_nat(c))), Nat.is_lt(U32.to_nat(b), U32.to_nat(c)), Nu.lt(U32.to_nat(b), U32.to_nat(c), Nu.to.fits(b), Nu.to.fits(c))),
          (%Nu.of(b) : {U32.is_lt(_, Gr.U(U32.to_nat(c))) == True{} : Bool}; %Nu.of(c) : {U32.is_lt(b, _) == True{} : Bool}; h2)))))

def pure(+d: Fl.Float.Dir, +x: U32, no_near1: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}, no_near2: {d != Fl.Float.Dir.nearest{} : Fl.Float.Dir}) ->
  {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(x, 31n)))), x) == U32{F32.Float32.out(Fl.Float.integral(d, 23n, 8n, Me.Word.of(x)))} : U32}:
  {\{Vi.View.zero: +s => +hx => (%Equal.sym(U32, x, Ro.Sign(s), hx) : {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(_, 31n)))), _) == U32{F32.Float32.out(Fl.Float.integral(d, 23n, 8n, Me.Word.of(_)))} : U32}; By.bool(s, s2 => {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(Ro.Sign(s2), 31n)))), Ro.Sign(s2)) == U32{F32.Float32.out(Fl.Float.integral(d, 23n, 8n, Me.Word.of(Ro.Sign(s2))))} : U32}, (%Equal.sym(U32, U32.and(Me.Bit(U32.is_eq(Dir.code(d), 76)), 0), 0, H.u32.and.zero(Me.Bit(U32.is_eq(Dir.code(d), 76)))) : {U32.or(2147483648, Me.Pick(_, 1065353216, 0)) == 2147483648 : U32}; {==}), (%Equal.sym(U32, U32.and(Me.Bit(U32.is_eq(Dir.code(d), 77)), 0), 0, H.u32.and.zero(Me.Bit(U32.is_eq(Dir.code(d), 77)))) : {U32.or(0, Me.Pick(_, 1065353216, 0)) == 0 : U32}; {==}))); \{Vi.View.inf: +s => +hx => (%Equal.sym(U32, x, U32{Fi.Inf(s)}, hx) : {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(_, 31n)))), _) == U32{F32.Float32.out(Fl.Float.integral(d, 23n, 8n, Me.Word.of(_)))} : U32}; By.bool(s, s3 => {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(U32{Fi.Inf(s3)}, 31n)))), U32{Fi.Inf(s3)}) == U32{F32.Float32.out(Fl.Float.integral(d, 23n, 8n, Me.Word.of(U32{Fi.Inf(s3)})))} : U32}, {==}, {==})); \{Vi.View.nan: +c => +cl => +gt => (+ylt = u32.gt.lt(Vi.Abs(x), 2139095040, gt); +nlt2 = u32.lt.flip(1258291200, Vi.Abs(x), u32.lt.trans(1258291200, 2139095040, Vi.Abs(x), {==}, ylt)); %Equal.sym(Bool, U32.is_lt(Vi.Abs(x), 1258291200), False{}, nlt2) : {Bool.pick(U32, _, Bool.pick(U32, U32.is_lt(Vi.Abs(x), 1065353216), U32.or(Vi.Sig(x), Me.Pick(U32.and(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(x, 31n)))), Me.Bit(U32.is_ne(Vi.Abs(x), 0))), 1065353216, 0)), Whole.mid(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(x, 31n)))), x)), Bool.pick(U32, U32.is_lt(2139095040, Vi.Abs(x)), 2143289344, x)) == U32{F32.Float32.out(Fl.Float.integral(d, 23n, 8n, Me.Word.of(x)))} : U32}; %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(x)), True{}, ylt) : {Bool.pick(U32, _, 2143289344, x) == U32{F32.Float32.out(Fl.Float.integral(d, 23n, 8n, Me.Word.of(x)))} : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x)), Fl.Float.Class.nan{c}, cl) : {2143289344 == Mt.Out(24n, Fl.Float.integral.class(d, 24n, _)) : U32}; {==}); \{Vi.View.number: +s => +e => +g => \{Vi.Number: +sz => +cl => +fits => +most => +all => +some => +full => +dig => +diga => +less => (%Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x)), Mt.Num(23n, s, g, Vi.Low(e)), cl) : {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(x, 31n)))), x) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, _)) : U32}; %Equal.sym(U32, x, Vi.X(s, Cl.Size(e, g)), sz) : {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(_, 31n)))), _) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}; %Equal.sym(U32, O.Right(Vi.X(s, Cl.Size(e, g)), 31n), Me.Bit(s), sign.shr.b(s, N.from(31n, Cl.Size(e, g)))) : {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, _))), Vi.X(s, Cl.Size(e, g))) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}; %Equal.sym(U32, Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, Me.Bit(s)))), Me.Bit(Away(d, s)), away.eq(d, s, no_near1)) : {Whole(_, Vi.X(s, Cl.Size(e, g))) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}; {\{False: _ => \{Vi.Number: _ => _ => _ => +most2 => +all3 => _ => +full2 => _ => _ => +less2 => +e12 => +e23 => (+top = num.eq.high(e, g, full2, L.le([e], [L.F{L.C{149n}, L.V{0n}}], L.C{1n}, L.V{0n}, (K.lt.not(e, 149n, e12), {==}))); +sh = size.high(e, g, top); +nlt = size.ge(e, g, 150n, all3, {==}, (%Equal.sym(Nat, Q.halved(23n, Cl.Size(e, g)), 1n+e, sh) : L.Le(150n, _); L.le([e], [L.F{L.C{149n}, L.V{0n}}], L.C{150n}, L.P{L.C{1n}, L.V{0n}}, (K.lt.not(e, 149n, e12), {==})))); +ninf = u32.lt.flip(Vi.Abs(Vi.X(s, Cl.Size(e, g))), 2139095040, Equal.cong(Cmp, Bool, c5 => Cmp.is_lt(c5), U32.cmp(Vi.Abs(Vi.X(s, Cl.Size(e, g))), 2139095040), LT{}, less2)); %Equal.sym(U32, Vi.Abs(Vi.X(s, Cl.Size(e, g))), Gr.U(Cl.Size(e, g)), Vi.abs(s, Cl.Size(e, g), all3)) : {Bool.pick(U32, U32.is_lt(_, 1258291200), Bool.pick(U32, U32.is_lt(_, 1065353216), U32.or(Vi.Sig(Vi.X(s, Cl.Size(e, g))), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(_, 0))), 1065353216, 0)), Whole.mid(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g)))), Bool.pick(U32, U32.is_lt(2139095040, _), 2143289344, Vi.X(s, Cl.Size(e, g)))) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}; %Equal.sym(Bool, U32.is_lt(Gr.U(Cl.Size(e, g)), 1258291200), False{}, nlt) : {Bool.pick(U32, _, Bool.pick(U32, U32.is_lt(Gr.U(Cl.Size(e, g)), 1065353216), U32.or(Vi.Sig(Vi.X(s, Cl.Size(e, g))), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(Gr.U(Cl.Size(e, g)), 0))), 1065353216, 0)), Whole.mid(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g)))), Bool.pick(U32, U32.is_lt(2139095040, Gr.U(Cl.Size(e, g))), 2143289344, Vi.X(s, Cl.Size(e, g)))) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}; %Vi.abs(s, Cl.Size(e, g), all3) : {Bool.pick(U32, U32.is_lt(2139095040, _), 2143289344, Vi.X(s, Cl.Size(e, g))) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}; %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(Vi.X(s, Cl.Size(e, g)))), False{}, ninf) : {Bool.pick(U32, _, 2143289344, Vi.X(s, Cl.Size(e, g))) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}; +qge = pure.big.ge(e, U32.to_nat(65387), U32.to_nat(65536), most2, K.lt.not(e, 149n, e12), {==}, {==}); %Equal.sym(Bool, U32.is_ge(Vi.Low(e), 65536), True{}, qge) : {Vi.X(s, Cl.Size(e, g)) == Mt.Out(24n, Fl.Float.Class.num{Bool.pick(Fl.Float.Real<24n>, _, Fl.Float.Real{s, N.from(24n, g), Vi.Low(e)}, Fl.Float.Real.integral.of(d, 24n, s, Fl.Float.shr_jam(U32.to_nat(U32.min(U32.sub(65536, Vi.Low(e)), 26)), 26n, WCon{False{}, WCon{False{}, N.from(24n, g)}})))}) : U32}; Equal.sym(U32, Mt.Out(24n, Mt.Num(23n, s, g, Vi.Low(e))), Vi.X(s, Cl.Size(e, g)), exact.of(s, e, 23n, 0n, g, Vi.Low(e), U32.to_nat(65410), {==}, top, {==}, most2, (%Equal.sym(U32, 65410, Gr.U(U32.to_nat(65410)), Rd.is.c(U32.to_nat(65410), {==})) : {U32.add(Vi.Low(e), 23) == Gr.U(Nat.add(e, U32.to_nat(65410))) : U32}; Equal.trans(U32, U32.add(U32.add(Gr.U(e), 65387), 23), U32.add(Gr.U(e), 65410), Gr.U(Nat.add(e, U32.to_nat(65410))), Gr.eq([e], [], Gr.G.a{Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.k{65387}}, Gr.G.k{23}}, Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.k{65410}}, {==}), (%Equal.sym(U32, 65410, Gr.U(U32.to_nat(65410)), Rd.is.c(U32.to_nat(65410), {==})) : {U32.add(Gr.U(e), _) == Gr.U(Nat.add(e, U32.to_nat(65410))) : U32}; Equal.sym(U32, Gr.U(Nat.add(e, U32.to_nat(65410))), U32.add(Gr.U(e), Gr.U(U32.to_nat(65410))), Gr.nat(e, U32.to_nat(65410))))))))); \{}}; \{True: \{True: \{Vi.Number: _ => _ => +fits2 => _ => +all2 => +some2 => _ => _ => _ => _ => +e12 => +e23 => (+hg = Pu.fits.one(Q.halved(23n, g), Dg.halved.fits(23n, 1n, g, fits2)); +hsum = Dg.halved.sum(23n, e, g); +h126 = {(%Equal.sym(Nat, Q.halved(23n, Cl.Size(e, g)), Nat.add(e, Q.halved(23n, g)), hsum) : L.Le(_, 126n); L.le([e, Q.halved(23n, g)], [L.F{L.V{0n}, L.C{125n}}, L.F{L.V{1n}, L.C{1n}}], L.P{L.V{0n}, L.V{1n}}, L.C{126n}, (K.lt.le(e, 126n, e23), (hg, {==})))) : L.Le(Q.halved(23n, Cl.Size(e, g)), 126n)}; +lt150 = size.lt(e, g, 150n, all2, {==}, L.le([Q.halved(23n, Cl.Size(e, g))], [L.F{L.V{0n}, L.C{126n}}], L.P{L.C{1n}, L.V{0n}}, L.C{150n}, (h126, {==}))); +lt127 = size.lt(e, g, 127n, all2, {==}, L.le([Q.halved(23n, Cl.Size(e, g))], [L.F{L.V{0n}, L.C{126n}}], L.P{L.C{1n}, L.V{0n}}, L.C{127n}, (h126, {==}))); +nz = Equal.trans(Bool, U32.is_eq(Gr.U(Cl.Size(e, g)), 0), Nat.is_eq(Cl.Size(e, g), 0n), False{}, Nu.eq(Cl.Size(e, g), 0n, Nu.small(31n, Cl.Size(e, g), {==}, all2), {==}), By.nat(g, g2 => @+nz2: {Nat.is_eq(g2, 0n) == False{} : Bool} -> {Nat.is_eq(Cl.Size(e, g2), 0n) == False{} : Bool}, +nz2 => K.ft({Nat.is_eq(Cl.Size(e, 0n), 0n) == False{} : Bool}, nz2), p => +nz2 => (%Equal.sym(Nat, Nat.add(Q.times2(23n, e), 1n+p), 1n+Nat.add(Q.times2(23n, e), p), K.add.succ(Q.times2(23n, e), p)) : {Nat.is_eq(_, 0n) == False{} : Bool}; {==}))(some2)); %Equal.sym(U32, Vi.Abs(Vi.X(s, Cl.Size(e, g))), Gr.U(Cl.Size(e, g)), Vi.abs(s, Cl.Size(e, g), all2)) : {Bool.pick(U32, U32.is_lt(_, 1258291200), Bool.pick(U32, U32.is_lt(_, 1065353216), U32.or(Vi.Sig(Vi.X(s, Cl.Size(e, g))), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(_, 0))), 1065353216, 0)), Whole.mid(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g)))), Bool.pick(U32, U32.is_lt(2139095040, _), 2143289344, Vi.X(s, Cl.Size(e, g)))) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}; %Equal.sym(Bool, U32.is_lt(Gr.U(Cl.Size(e, g)), 1258291200), True{}, lt150) : {Bool.pick(U32, _, Bool.pick(U32, U32.is_lt(Gr.U(Cl.Size(e, g)), 1065353216), U32.or(Vi.Sig(Vi.X(s, Cl.Size(e, g))), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(Gr.U(Cl.Size(e, g)), 0))), 1065353216, 0)), Whole.mid(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g)))), Bool.pick(U32, U32.is_lt(2139095040, Gr.U(Cl.Size(e, g))), 2143289344, Vi.X(s, Cl.Size(e, g)))) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}; %Equal.sym(Bool, U32.is_lt(Gr.U(Cl.Size(e, g)), 1065353216), True{}, lt127) : {Bool.pick(U32, _, U32.or(Vi.Sig(Vi.X(s, Cl.Size(e, g))), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(U32.is_ne(Gr.U(Cl.Size(e, g)), 0))), 1065353216, 0)), Whole.mid(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g)))) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}; %Equal.sym(U32, Vi.Sig(Vi.X(s, Cl.Size(e, g))), Ro.Sign(s), Vi.sign(s, Cl.Size(e, g))) : {U32.or(_, Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(Bool.not(U32.is_eq(Gr.U(Cl.Size(e, g)), 0)))), 1065353216, 0)) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}; %Equal.sym(Bool, U32.is_eq(Gr.U(Cl.Size(e, g)), 0), False{}, nz) : {U32.or(Ro.Sign(s), Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(Bool.not(_))), 1065353216, 0)) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}; %Equal.sym(U32, Me.Pick(U32.and(Me.Bit(Away(d, s)), Me.Bit(True{})), 1065353216, 0), Bool.pick(U32, Bool.and(Away(d, s), True{}), 1065353216, 0), pick.and(Away(d, s), True{}, 1065353216, 0)) : {U32.or(Ro.Sign(s), _) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}; %Equal.sym(Bool, Bool.and(Away(d, s), True{}), Away(d, s), K.and.t(Away(d, s))) : {U32.or(Ro.Sign(s), Bool.pick(U32, _, 1065353216, 0)) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}; +qlt = low.lt(e, U32.to_nat(65387), U32.to_nat(65536), L.le([e], [L.F{L.V{0n}, L.C{125n}}], L.P{L.C{1n}, L.V{0n}}, L.C{149n}, (K.lt.le(e, 126n, e23), {==})), {==}, {==}); %Equal.sym(Bool, U32.is_ge(Vi.Low(e), 65536), False{}, qlt) : {U32.or(Ro.Sign(s), Bool.pick(U32, Away(d, s), 1065353216, 0)) == Mt.Out(24n, Fl.Float.Class.num{Bool.pick(Fl.Float.Real<24n>, _, Fl.Float.Real{s, N.from(24n, g), Vi.Low(e)}, Fl.Float.Real.integral.of(d, 24n, s, Fl.Float.shr_jam(U32.to_nat(U32.min(U32.sub(65536, Vi.Low(e)), 26)), 26n, WCon{False{}, WCon{False{}, N.from(24n, g)}})))}) : U32}; +k = Nat.sub(149n, e); +ek = K.le.sub(e, 149n, L.le([e], [L.F{L.V{0n}, L.C{125n}}], L.V{0n}, L.C{149n}, (K.lt.le(e, 126n, e23), {==}))); +lk = L.le([e, k], [L.F{L.V{0n}, L.C{125n}}, L.F{L.C{149n}, L.P{L.V{0n}, L.V{1n}}}], L.C{24n}, L.V{1n}, (K.lt.le(e, 126n, e23), (L.eq.le(L.Ev(L.C{149n}, [e, k]), L.Ev(L.P{L.V{0n}, L.V{1n}}, [e, k]), Equal.sym(Nat, Nat.add(e, k), 149n, ek)), {==}))); +fk = N.fits.le(32n, k, 149n, L.le([e, k], [L.F{L.P{L.V{0n}, L.V{1n}}, L.C{149n}}], L.V{1n}, L.C{149n}, (L.eq.le(L.Ev(L.P{L.V{0n}, L.V{1n}}, [e, k]), L.Ev(L.C{149n}, [e, k]), ek), {==})), {==}); %Equal.sym(U32, U32.sub(65536, Vi.Low(e)), Gr.U(k), low.sub(e, k, ek)) : {U32.or(Ro.Sign(s), Bool.pick(U32, Away(d, s), 1065353216, 0)) == Mt.Out(24n, Fl.Float.Class.num{Fl.Float.Real.integral.of(d, 24n, s, Fl.Float.shr_jam(U32.to_nat(U32.min(_, 26)), 26n, WCon{False{}, WCon{False{}, N.from(24n, g)}}))}) : U32}; +sh2 = U32.to_nat(U32.min(Gr.U(k), 26)); +l24 = K.p2.fst(L.Le(24n, sh2), L.Le(sh2, 26n), (+c4 = Nat.is_lt(k, 26n); +m = Bool.pick(Nat, c4, k, 26n); +em = min.u32(c4, k, 26n, fk, {==}, {==}); +fm = By.bool(c4, c22 => Nu.Fits(Bool.pick(Nat, c22, k, 26n)), fk, {==}); +et = Equal.trans(Nat, U32.to_nat(U32.min(Gr.U(k), 26)), U32.to_nat(Gr.U(m)), m, Equal.cong(U32, Nat, u => U32.to_nat(u), U32.min(Gr.U(k), 26), Gr.U(m), em), Nu.to(m, fm)); (%Equal.sym(Nat, U32.to_nat(U32.min(Gr.U(k), 26)), m, et) : K.P2(L.Le(24n, _), L.Le(_, 26n)); By.bool(c4, c3 => @+e22: {Nat.is_lt(k, 26n) == c3 : Bool} -> K.P2(L.Le(24n, Bool.pick(Nat, c3, k, 26n)), L.Le(Bool.pick(Nat, c3, k, 26n), 26n)), +e22 => (lk, K.lt.weak(k, 26n, e22)), +e22 => ({==}, {==}))({==})))); %Equal.sym(Fl.Float.Real<24n>, Fl.Float.Real.integral.of(d, 24n, s, Fl.Float.shr_jam(sh2, 26n, WCon{False{}, WCon{False{}, N.from(24n, g)}})), Fl.Float.Real{s, N.from(24n, Fi.One(Away(d, s))), 65536}, (+p2 = Nat.sub(sh2, 1n); +ep = K.le.sub(1n, sh2, L.le([sh2], [L.F{L.C{24n}, L.V{0n}}], L.C{1n}, L.V{0n}, (l24, {==}))); +hz = {(%K.le.sub(24n, sh2, l24) : Dg.Eq(Q.halved(_, g), 0n); %Equal.sym(Nat, Q.halved(Nat.add(24n, Nat.sub(sh2, 24n)), g), Q.halved(Nat.sub(sh2, 24n), Q.halved(24n, g)), Dg.halved.add(24n, Nat.sub(sh2, 24n), g)) : Dg.Eq(_, 0n); %Equal.sym(Nat, Q.halved(24n, g), 0n, Cl.none(24n, g, fits2)) : Dg.Eq(Q.halved(Nat.sub(sh2, 24n), _), 0n); Dg.halved.zero(Nat.sub(sh2, 24n))) : Dg.Eq(Q.halved(sh2, g), 0n)}; +hl = By.bool(Dg.Lost(sh2, g), b2 => @h2: {Bool.not(b2) == False{} : Bool} -> {b2 == True{} : Bool}, h2 => {==}, h2 => K.ft({False{} == True{} : Bool}, h2))(Equal.trans(Bool, Bool.not(Dg.Lost(sh2, g)), Nat.is_eq(Q.times2(sh2, Q.halved(sh2, g)), g), False{}, Equal.sym(Bool, Nat.is_eq(Q.times2(sh2, Q.halved(sh2, g)), g), Bool.not(Dg.Lost(sh2, g)), Ro.lost(sh2, g)), (%Equal.sym(Nat, Q.halved(sh2, g), 0n, hz) : {Nat.is_eq(Q.times2(sh2, _), g) == False{} : Bool}; %Equal.sym(Nat, Q.times2(sh2, 0n), 0n, times2.zero(sh2)) : {Nat.is_eq(_, g) == False{} : Bool}; By.nat(g, g22 => @h3: {Nat.is_eq(g22, 0n) == False{} : Bool} -> {Nat.is_eq(0n, g22) == False{} : Bool}, h3 => h3, _ => h3 => {==})(some2)))); %ep : {Fl.Float.Real.integral.of(d, 24n, s, Fl.Float.shr_jam(_, 26n, WCon{False{}, WCon{False{}, N.from(24n, g)}})) == Fl.Float.Real{s, N.from(24n, Fi.One(Away(d, s))), 65536} : Fl.Float.Real<24n>}; %Equal.sym(Fl.Float.Real<24n>, Fl.Float.Real.integral.of(d, 24n, s, Fl.Float.shr_jam(1n+p2, 26n, WCon{False{}, WCon{False{}, N.from(24n, g)}})), Fl.Float.Real{s, N.from(24n, Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(1n+p2, g))), Q.halved(1n+p2, g))), 65536}, integral.step(d, s, g, p2, fits2, no_near2)) : {_ == Fl.Float.Real{s, N.from(24n, Fi.One(Away(d, s))), 65536} : Fl.Float.Real<24n>}; %Equal.sym(Nat, 1n+p2, sh2, ep) : {Fl.Float.Real{s, N.from(24n, Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(_, g))), Q.halved(_, g))), 65536} == Fl.Float.Real{s, N.from(24n, Fi.One(Away(d, s))), 65536} : Fl.Float.Real<24n>}; %Equal.sym(Nat, Q.halved(sh2, g), 0n, hz) : {Fl.Float.Real{s, N.from(24n, Nat.add(Fi.One(Bool.and(Away(d, s), Dg.Lost(sh2, g))), _)), 65536} == Fl.Float.Real{s, N.from(24n, Fi.One(Away(d, s))), 65536} : Fl.Float.Real<24n>}; %Equal.sym(Bool, Dg.Lost(sh2, g), True{}, hl) : {Fl.Float.Real{s, N.from(24n, Nat.add(Fi.One(Bool.and(Away(d, s), _)), 0n)), 65536} == Fl.Float.Real{s, N.from(24n, Fi.One(Away(d, s))), 65536} : Fl.Float.Real<24n>}; %Equal.sym(Bool, Bool.and(Away(d, s), True{}), Away(d, s), K.and.t(Away(d, s))) : {Fl.Float.Real{s, N.from(24n, Nat.add(Fi.One(_), 0n)), 65536} == Fl.Float.Real{s, N.from(24n, Fi.One(Away(d, s))), 65536} : Fl.Float.Real<24n>}; %Equal.sym(Nat, Nat.add(Fi.One(Away(d, s)), 0n), Fi.One(Away(d, s)), K.add.zero(Fi.One(Away(d, s)))) : {Fl.Float.Real{s, N.from(24n, _), 65536} == Fl.Float.Real{s, N.from(24n, Fi.One(Away(d, s))), 65536} : Fl.Float.Real<24n>}; {==})) : {U32.or(Ro.Sign(s), Bool.pick(U32, Away(d, s), 1065353216, 0)) == Mt.Out(24n, Fl.Float.Class.num{_}) : U32}; By.bool(Away(d, s), b => {U32.or(Ro.Sign(s), Bool.pick(U32, b, 1065353216, 0)) == Mt.Out(24n, Mt.Num(23n, s, Fi.One(b), 65536)) : U32}, By.bool(s, s22 => {U32.or(Ro.Sign(s22), 1065353216) == Mt.Out(24n, Mt.Num(23n, s22, 1n, 65536)) : U32}, {==}, {==}), Equal.trans(U32, U32.or(Ro.Sign(s), 0), Ro.Sign(s), Mt.Out(24n, Mt.Num(23n, s, 0n, 65536)), H.u32.or.zero(Ro.Sign(s)), Equal.sym(U32, Mt.Out(24n, Mt.Num(23n, s, 0n, 65536)), Ro.Sign(s), Mt.out.none(23n, s, 65536))))); \{}}; \{False: +h4 => +e12 => +e23 => pure.mid(d, s, e, g, h4, K.lt.not(e, 126n, e23), K.lt.le(e, 149n, e12), no_near2); \{}}}; \{}}} : @c12: Bool -> @c23: Bool -> @+h4: Vi.Number<Vi.X(s, Cl.Size(e, g)), s, e, g> -> @+e12: {Nat.is_lt(e, 149n) == c12 : Bool} -> @+e23: {Nat.is_lt(e, 126n) == c23 : Bool} -> {Whole(Me.Bit(Away(d, s)), Vi.X(s, Cl.Size(e, g))) == Mt.Out(24n, Fl.Float.integral.class(d, 24n, Mt.Num(23n, s, g, Vi.Low(e)))) : U32}}(Nat.is_lt(e, 149n), Nat.is_lt(e, 126n), (%sz : Vi.Number<_, s, e, g>; Vi.Number{sz, cl, fits, most, all, some, full, dig, diga, less}), {==}, {==})); \{}}; \{}}}}} : @v2: Vi.View<x> -> {Whole(Me.Bit(U32.is_eq(Dir.code(d), U32.sub(77, O.Right(x, 31n)))), x) == U32{F32.Float32.out(Fl.Float.integral(d, 23n, 8n, Me.Word.of(x)))} : U32}}(Vi.view(x))

# The three laws
# --------------

def not.nearest(d: Fl.Float.Dir) -> Bool:
  match d:
    case Fl.Float.Dir.nearest{}:
      False{}
    case Fl.Float.Dir.floor{}:
      True{}
    case Fl.Float.Dir.ceil{}:
      True{}
    case Fl.Float.Dir.trunc{}:
      True{}

def no.floor(e: {Fl.Float.Dir.floor{} == Fl.Float.Dir.nearest{} : Fl.Float.Dir}) -> Empty:
  K.ft(Empty, Equal.cong(Fl.Float.Dir, Bool, d => not.nearest(d), Fl.Float.Dir.floor{}, Fl.Float.Dir.nearest{}, e))

def no.ceil(e: {Fl.Float.Dir.ceil{} == Fl.Float.Dir.nearest{} : Fl.Float.Dir}) -> Empty:
  K.ft(Empty, Equal.cong(Fl.Float.Dir, Bool, d => not.nearest(d), Fl.Float.Dir.ceil{}, Fl.Float.Dir.nearest{}, e))

def no.trunc(e: {Fl.Float.Dir.trunc{} == Fl.Float.Dir.nearest{} : Fl.Float.Dir}) -> Empty:
  K.ft(Empty, Equal.cong(Fl.Float.Dir, Bool, d => not.nearest(d), Fl.Float.Dir.trunc{}, Fl.Float.Dir.nearest{}, e))

# LAW: floor gives Float32.floor
def floor() -> Lw.Law(F32.Flo.floor{}):
  Fls.turn(F32.Flo.floor{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => +hc =>
    run(o, m, x1, x2, y1, y2, u, w, fs, fe, fm, 76, Lw.Bits(F32.Flo.floor{}, x1, y1), hc,
      pure(Fl.Float.Dir.floor{}, x1, no.floor, no.floor)))

# LAW: ceil gives Float32.ceil
def ceil() -> Lw.Law(F32.Flo.ceil{}):
  Fls.turn(F32.Flo.ceil{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => +hc =>
    run(o, m, x1, x2, y1, y2, u, w, fs, fe, fm, 77, Lw.Bits(F32.Flo.ceil{}, x1, y1), hc,
      pure(Fl.Float.Dir.ceil{}, x1, no.ceil, no.ceil)))

# LAW: trunc gives Float32.trunc
def trunc() -> Lw.Law(F32.Flo.trunc{}):
  Fls.turn(F32.Flo.trunc{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => +hc =>
    run(o, m, x1, x2, y1, y2, u, w, fs, fe, fm, 78, Lw.Bits(F32.Flo.trunc{}, x1, y1), hc,
      pure(Fl.Float.Dir.trunc{}, x1, no.trunc, no.trunc)))
