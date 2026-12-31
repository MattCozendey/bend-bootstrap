import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../run.bend as R
import ../fetch.bend as F
import ../operand.bend as O
import ../tail.bend as T
import ../step.bend as S
import ../changes.bend as Ch
import ../turn_same.bend as Ts
import ./model.bend as Md
import ./live.bend as Li
import ./sure.bend as Su

# The turn that makes a cell
# ==========================
#
# After it the variables RL and RH have the pointer to the cell, and Code the number of the operation: this is where the machine looks whether it pushed a fork.

# the variables vs have the pointer rl, rh of a new cell
def Holds(vs: List<&2, U32>, +rl: U32, +rh: U32) -> Data:
  +ws = vs
  K.P2({Me.At(U32, ws, Ma.RL(), 0) == Some{rl} : Maybe<&2, U32>}, K.P2({Me.At(U32, ws, Ma.RH(), 0) == Some{rh} : Maybe<&2, U32>}, {Me.At(U32, ws, Ma.Code(), 0) == Some{Ma.Op.number(Ma.Op.new{})} : Maybe<&2, U32>}))

def Left(e: R.End(), +rl: U32, +rh: U32) -> Data:
  match e:
    case None{}:
      Unit
    case Some{Me.St{vs, _}}:
      Holds(vs, rl, rh)

# the same of a state of the model
def Points(c: Md.Cfg, +rl: U32, +rh: U32) -> Data:
  match c:
    case Md.Cfg.on{vs, _, _, _}:
      Holds(vs, rl, rh)
    case _:
      Unit

# a code that sets none of the three
def Quiet(+c: Sh.Code) -> Data:
  K.P2(Ts.Yes(Ts.Code.keeps(c, Ma.RL())), K.P2(Ts.Yes(Ts.Code.keeps(c, Ma.RH())), Ts.Yes(Ts.Code.keeps(c, Ma.Code()))))

def left.of(e: R.End(), +c: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +rl: U32, +rh: U32, q: Quiet(c), h: Holds(vs, rl, rh), +run: {R.Run(c, k, i, vs, m) == e : R.End()}) -> Left(e, rl, rh):
  match e:
    case None{}:
      Unit{}
    case Some{Me.St{+ws, +u}}:
      (q0, (q1, q2)) = q
      (h0, (h1, h2)) = h
      (Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, Ma.RL(), 0), Me.At(U32, vs, Ma.RL(), 0), Some{rl}, Ts.stays(c, k, i, Ma.RL(), vs, m, Me.St{ws, u}, q0, run), h0),
        (Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, Ma.RH(), 0), Me.At(U32, vs, Ma.RH(), 0), Some{rh}, Ts.stays(c, k, i, Ma.RH(), vs, m, Me.St{ws, u}, q1, run), h1),
          Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, Ma.Code(), 0), Me.At(U32, vs, Ma.Code(), 0), Some{Ma.Op.number(Ma.Op.new{})}, Ts.stays(c, k, i, Ma.Code(), vs, m, Me.St{ws, u}, q2, run), h2)))

def left(+c: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +rl: U32, +rh: U32, q: Quiet(c), h: Holds(vs, rl, rh)) -> Left(R.Run(c, k, i, vs, m), rl, rh):
  left.of(R.Run(c, k, i, vs, m), c, k, i, vs, m, rl, rh, q, h, {==})

# Code has the number 49
def below(+ws: List<&2, U32>, +m: Mm.Buffers, +n: U32, c: {Me.At(U32, ws, Ma.Code(), 0) == Some{49} : Maybe<&2, U32>}) -> R.Is(Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(n)), ws, m, Bool.pick(U32, U32.is_lt(49, n), 1, 0)):
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, Ma.Code(), 0), Some{49}, c) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Some{127}, b => Me.Bin.eval(Sh.Bin.and{}, a, b))), +a => Maybe.bind(&2, U32, U32, Some{n}, b => Me.Bin.eval(Sh.Bin.lt{}, a, b))) == Some{Bool.pick(U32, U32.is_lt(49, n), 1, 0)} : Maybe<&2, U32>}
  {==}

def left.then(e: R.End(), +d: Sh.Code, +rl: U32, +rh: U32, q: Quiet(d), h: Left(e, rl, rh)) -> Left(R.Then(e, d, 0, 0), rl, rh):
  match e:
    case None{}:
      Unit{}
    case Some{Me.St{+vs, +m}}:
      left(d, 0, 0, vs, m, rl, rh, q, h)

# the end of a turn after an operation that is no test and not on floats
def left.end(+ws: List<&2, U32>, +m: Mm.Buffers, +rl: U32, +rh: U32, +h: Holds(ws, rl, rh)) -> Left(R.Run(Ma.Tested(T.Last()), 0, 0, ws, m), rl, rh):
  (_, (_, +c)) = h
  R.if.no(z => Left(z, rl, rh), Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(6)), Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()},
    Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}, T.Last(), 0, 0, ws, m, 0, below(ws, m, 6, c), {==},
    left.then(R.Run(Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}, 0, 0, ws, m), T.Last(), rl, rh, ({==}, ({==}, {==})),
      R.if.yes(z => Left(z, rl, rh), Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given(), 0, 0, ws, m, 1, below(ws, m, 71, c), {==},
        left(Ma.Given(), 0, 0, ws, m, rl, rh, ({==}, ({==}, {==})), h))))

# The turn
# --------

# the turn gives this pointer, whatever the other variables are
def Gives(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +rl: U32, +rh: U32) -> Type:
  @+run: U32 -> @+left: U32 -> @+next: U32 -> @+code: U32 -> @+pe: U32 -> @+pa: U32 -> @+pb: U32 -> @+pd: U32 -> @+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 -> @+rl0: U32 -> @+rh0: U32 -> @+many: U32 -> @+to: U32 -> @+ok: U32 -> @+u: U32 -> @+w: U32 -> @+fs: U32 -> @+fe: U32 -> @+fm: U32 -> Left(R.Run(Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl0, rh0, many, to, ok, u, w, fs, fe, fm], m), rl, rh)

# as S.Turns, with the pointer
def Turns(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +rl: U32, +rh: U32) -> Type:
  Sigma<&1, &1, Gives(two, pc, fp, alt, sp, acc, m, rl, rh), _ => S.Turns(two, pc, fp, alt, sp, acc, m, stop, pc2, fp2, alt2, sp2, acc2, m2)>

def rest(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +a: U32, +m2: Mm.Buffers, +run: U32, +left0: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  q: Sigma<&2, &2, U32, u2 => Sigma<&2, &2, U32, w2 => K.P2({S.Op.run(49, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left0, pa, pb, ok, u, w, fs, fe, fm) == Some{Me.St{[Bool.pick(U32, False{}, 0, run), left0, pc, U32.add(pc, 4), fp, alt, sp, two, 4294967295, 49, e1, pa, pb, d1, x1, x2, y1, y2, a, U32.add(y2, U32.and(acc, x1)), 1, fp, ok, u2, w2, fs, fe, fm], m2}} : R.End()}, S.Op.may(49, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left0, pa, pb, ok, u, w, fs, fe, fm))>>) ->
  Left(R.Run(S.Rest(), 0, 0, [run, left0, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 49, e1, pa, pb, d1, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m), a, U32.add(y2, U32.and(acc, x1))):
  (+u2, (+w2, (e, _))) = q
  +ws : List<&2, U32> = [run, left0, pc, U32.add(pc, 4), fp, alt, sp, two, 4294967295, 49, e1, pa, pb, d1, x1, x2, y1, y2, a, U32.add(y2, U32.and(acc, x1)), 1, fp, ok, u2, w2, fs, fe, fm]
  R.switch(z => Left(z, a, U32.add(y2, U32.and(acc, x1))), Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(T.Last()), 0, 0, [run, left0, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 49, e1, pa, pb, d1, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, 49, {==},
    R.then(z => Left(z, a, U32.add(y2, U32.and(acc, x1))), S.Op.run(49, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left0, pa, pb, ok, u, w, fs, fe, fm), Ma.Tested(T.Last()), 0, 0, ws, m2, e,
      left.end(ws, m2, a, U32.add(y2, U32.and(acc, x1)), ({==}, ({==}, {==})))))

def gives(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +h: U32, +m2: Mm.Buffers, i: S.Ins(m, pc, fp, 49, e1, d1, x1, x2, y1, y2), +g: F.At(m, 0, 16, h), +hw: {Me.Write(m, 0, 16, U32.add(h, y1)) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  Gives(two, pc, fp, alt, sp, acc, m, h, U32.add(y2, U32.and(acc, x1))):
  (+c, (+a, (+b, (+p, (+q, (((+h0, (+h1, (+h2, +h3)))), (((+k0, (+k1, (k2, k3)))), (g0, g1)))))))) = i
  +R0 = U32.add(y2, U32.and(acc, x1))
  +run => +left0 => +next => +code => +pe => +pa => +pb => +pd => +xl => +xh => +yl => +yh => +rl0 => +rh0 => +many => +to => +ok => +u => +w => +fs => +fe => +fm =>
    F.fetch(z => Left(z, h, R0), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), S.Rest()))))), 0, 0, m, run, left0, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl0, rh0, many, to, ok, u, w, fs, fe, fm, c, a, b, d1, e1, h0, h1, h2, h3, R.some(O.Right(c, 12n), e1, k1),
      O.x(z => Left(z, h, R0), p, Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), S.Rest())))), 0, 0, m, run, left0, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, xl, xh, yl, yh, rl0, rh0, 0, fp, ok, u, w, fs, fe, fm, x1, x2, k2, g0, +u3 => +w3 =>
        O.y(z => Left(z, h, R0), q, Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), S.Rest()))), 0, 0, m, run, left0, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, x1, x2, yl, yh, rl0, rh0, 0, fp, ok, u3, w3, fs, fe, fm, y1, y2, k3, g1, +u4 => +w4 =>
          R.set(z => Left(z, h, R0), Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), S.Rest(), 0, 0, [run, left0, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, x1, x2, y1, y2, x1, x2, 0, fp, ok, u4, w4, fs, fe, fm], m, 49, R.some(U32.and(c, 255), 49, k0),
            rest(two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, h, m2, run, left0, a, b, ok, u4, w4, fs, fe, fm, Ch.new(two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, h, m2, g, hw)(run)(left0)(a)(b)(ok)(u4)(w4)(fs)(fe)(fm))))))

# One step
# --------

def points.on(e: R.End(), +b: Nat, +r: Md.Rest, +rl: U32, +rh: U32, h: Left(e, rl, rh)) -> Points(Md.On(e, b, r), rl, rh):
  match e:
    case None{}:
      Unit{}
    case Some{Me.St{ws, u}}:
      h

def points.turn(b: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, +rl: U32, +rh: U32, h: Left(R.Run(Ma.Turn(), 0, 0, vs, m), rl, rh)) -> Points(Md.Turn(b, vs, m, r), rl, rh):
  match b:
    case 0n:
      Unit{}
    case 1n+p:
      points.on(R.Run(Ma.Turn(), 0, 0, vs, m), p, r, rl, rh, h)

def points.if(ok: Bool, +c: Md.Cfg, +rl: U32, +rh: U32, h: Points(c, rl, rh)) -> Points(Su.Turn.if(ok, c), rl, rh):
  match ok:
    case True{}:
      h
    case False{}:
      Unit{}

def points.vars(o: Li.Other, +left0: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +rl: U32, +rh: U32, h: Gives(two, pc, fp, alt, sp, acc, m, rl, rh)) ->
  Points(Su.Step(Md.Cfg.on{Li.Vars(T.Kept{1, left0, pc, fp, alt, sp, two, acc, m}, o), m, b, r}, most), rl, rh):
  match o:
    case Li.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl0, +rh0, +many, +to, +ok, +u, +w, +fs, +fe, +fm}:
      +vs : List<&2, U32> = [1, left0, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl0, rh0, many, to, ok, u, w, fs, fe, fm]
      points.if(Su.Turn.may(vs, m, r), Md.Turn(b, vs, m, r), rl, rh, points.turn(b, vs, m, r, rl, rh, h(1)(left0)(next)(code)(pe)(pa)(pb)(pd)(xl)(xh)(yl)(yh)(rl0)(rh0)(many)(to)(ok)(u)(w)(fs)(fe)(fm)))

# after a turn that comes and gives a pointer
def points(+c: Md.Cfg, +left0: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +rl: U32, +rh: U32, l: Li.Live(c, T.Kept{1, left0, pc, fp, alt, sp, two, acc, m}, b, r), h: Gives(two, pc, fp, alt, sp, acc, m, rl, rh)) -> Points(Su.Step(c, most), rl, rh):
  (+o, e) = l
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(T.Kept{1, left0, pc, fp, alt, sp, two, acc, m}, o), m, b, r}, e) : Points(Su.Step(_, most), rl, rh)
  points.vars(o, left0, pc, fp, alt, sp, two, acc, m, b, r, most, rl, rh, h)
