import Base
import ./valid.bend as Va
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Vw
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./nums.bend as Ln
import ./ops_base.bend as Ob
import ./ops_op.bend as Op
import ./tests.bend as Ts
import ./exp.bend as Ex
import ./ruled_exp.bend as Exq
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Machine/proofs/host/rule.bend as Qr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ./exp_wits.bend as Own

# Generated from exp_wits.bend by handover/tools/ruled/gen.py: the same lemmas for steps that keep the rule ru (../../Machine/proofs/host/rule.bend)

def compat.self(+ru: Qr.Rule, x: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32,
  rm: Exq.RefMatch(ru, x, n, m, fp, lo, hi)) -> Ex.Compat(x, x):
  match x rm:
    case Cd.Ref.cell{_, _} Tuple{_, Tuple{hlt, _}}: ({==}, hlt)
    case Cd.Ref.local{_} _: Unit{}
    case Cd.Ref.const{_, _} _: Unit{}
    case Cd.Ref.reg{_} _: Unit{}
    case Cd.Ref.any{} _: Unit{}

def compat.const.l(+ru: Qr.Rule, +wl: Cd.Word32, +wh: Cd.Word32, +y: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32,
  rm: Exq.RefMatch(ru, y, n, m, fp, lo, hi)) -> Ex.Compat(Cd.Ref.const{wl, wh}, y):
  Own.compat.sym(y, Cd.Ref.const{wl, wh}, Exq.compat.const.r(ru, y, wl, wh, n, m, fp, lo, hi, rm))

def compat.any.l(+ru: Qr.Rule, +y: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32,
  rm: Exq.RefMatch(ru, y, n, m, fp, lo, hi)) -> Ex.Compat(Cd.Ref.any{}, y):
  Own.compat.sym(y, Cd.Ref.any{}, Exq.compat.any.r(ru, y, n, m, fp, lo, hi, rm))

def src.match(+ru: Qr.Rule, s: Ob.Src, +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  rmx: Exq.RefMatch(ru, xr, n, m, fp, xl, xh), rmy: Exq.RefMatch(ru, yr, n, m, fp, yl, yh)) ->
  Exq.RefMatch(ru, Ob.Src.ref(s, xr, yr), n, m, fp, Own.Src.lo(s, xl, yl), Own.Src.hi(s, xh, yh)):
  match s:
    case Ob.Src.x{}: rmx
    case Ob.Src.y{}: rmy
    case Ob.Src.k{+lo, +hi}:
      (Equal.sym(U32, Re.Number(n, Cd.Word32.k{lo}), lo, Ex.number.k(n, lo)),
       Equal.sym(U32, Re.Number(n, Cd.Word32.k{hi}), hi, Ex.number.k(n, hi)))
    case Ob.Src.any{}: Unit{}

def src.compat(+ru: Qr.Rule, sx: Ob.Src, sy: Ob.Src, +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  hcomp: Ex.Compat(xr, yr), rmx: Exq.RefMatch(ru, xr, n, m, fp, xl, xh), rmy: Exq.RefMatch(ru, yr, n, m, fp, yl, yh)) ->
  Ex.Compat(Ob.Src.ref(sx, xr, yr), Ob.Src.ref(sy, xr, yr)):
  match sx sy:
    case Ob.Src.x{} Ob.Src.x{}: compat.self(ru, xr, n, m, fp, xl, xh, rmx)
    case Ob.Src.x{} Ob.Src.y{}: hcomp
    case Ob.Src.x{} Ob.Src.k{+lo, +hi}: Exq.compat.const.r(ru, xr, Cd.Word32.k{lo}, Cd.Word32.k{hi}, n, m, fp, xl, xh, rmx)
    case Ob.Src.x{} Ob.Src.any{}: Exq.compat.any.r(ru, xr, n, m, fp, xl, xh, rmx)
    case Ob.Src.y{} Ob.Src.x{}: Own.compat.sym(xr, yr, hcomp)
    case Ob.Src.y{} Ob.Src.y{}: compat.self(ru, yr, n, m, fp, yl, yh, rmy)
    case Ob.Src.y{} Ob.Src.k{+lo, +hi}: Exq.compat.const.r(ru, yr, Cd.Word32.k{lo}, Cd.Word32.k{hi}, n, m, fp, yl, yh, rmy)
    case Ob.Src.y{} Ob.Src.any{}: Exq.compat.any.r(ru, yr, n, m, fp, yl, yh, rmy)
    case Ob.Src.k{+lo, +hi} Ob.Src.x{}: compat.const.l(ru, Cd.Word32.k{lo}, Cd.Word32.k{hi}, xr, n, m, fp, xl, xh, rmx)
    case Ob.Src.k{+lo, +hi} Ob.Src.y{}: compat.const.l(ru, Cd.Word32.k{lo}, Cd.Word32.k{hi}, yr, n, m, fp, yl, yh, rmy)
    case Ob.Src.k{_, _} Ob.Src.k{_, _}: Unit{}
    case Ob.Src.k{_, _} Ob.Src.any{}: Unit{}
    case Ob.Src.any{} Ob.Src.x{}: compat.any.l(ru, xr, n, m, fp, xl, xh, rmx)
    case Ob.Src.any{} Ob.Src.y{}: compat.any.l(ru, yr, n, m, fp, yl, yh, rmy)
    case Ob.Src.any{} Ob.Src.k{_, _}: Unit{}
    case Ob.Src.any{} Ob.Src.any{}: Unit{}

def give.ready.of_srcs(+ru: Qr.Rule, +op: Ma.Op, +rx: Cd.Ref, +ry: Cd.Ref, +sx: Ob.Src, +sy: Ob.Src,
  +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32,
  +ex: {rx == Ob.Src.ref(sx, xr, yr) : Cd.Ref}, +ey: {ry == Ob.Src.ref(sy, xr, yr) : Cd.Ref},
  +nax: Ex.NotAny(xr), +nay: Ex.NotAny(yr), +hcomp: Ex.Compat(xr, yr),
  +rbx: Ex.RefBound(xr, top), +rby: Ex.RefBound(yr, top),
  +rmx: Exq.RefMatch(ru, xr, n, m, fp, xl, xh), +rmy: Exq.RefMatch(ru, yr, n, m, fp, yl, yh),
  bt: Ob.Src.bind(sx, xl, xh, yl, yh, +axl => +axh =>
    Ob.Src.bind(sy, xl, xh, yl, yh, +ayl => +ayh =>
      Ob.OpTurn(op, axl, axh, ayl, ayh, rl, rh)))) ->
  Exq.GiveReadyExact(ru, op, rx, ry, n, m, fp, top, rl, rh):
  %Equal.sym(Cd.Ref, rx, Ob.Src.ref(sx, xr, yr), ex) : Exq.GiveReadyExact(ru, op, _, ry, n, m, fp, top, rl, rh)
  %Equal.sym(Cd.Ref, ry, Ob.Src.ref(sy, xr, yr), ey) : Exq.GiveReadyExact(ru, op, Ob.Src.ref(sx, xr, yr), _, n, m, fp, top, rl, rh)
  +hc = src.compat(ru, sx, sy, xr, yr, n, m, fp, xl, xh, yl, yh, hcomp, rmx, rmy)
  +bx = Own.src.bound(sx, xr, yr, top, rbx, rby)
  +by = Own.src.bound(sy, xr, yr, top, rbx, rby)
  +mx = src.match(ru, sx, xr, yr, n, m, fp, xl, xh, yl, yh, rmx, rmy)
  +my = src.match(ru, sy, xr, yr, n, m, fp, xl, xh, yl, yh, rmx, rmy)
  R => k =>
    k(Own.Src.lo(sx, xl, yl))(Own.Src.hi(sx, xh, yh))(Own.Src.lo(sy, xl, yl))(Own.Src.hi(sy, xh, yh))(hc)(bx)(by)(mx)(my)(+ws => +m2 => +x1 => +x2 => +y1 => +y2 => _ => vx => vy =>
      Own.op.turn.to.give(op, x1, x2, y1, y2, rl, rh, m2,
        Own.src.apply(sy, xr, yr, xl, xh, yl, yh, y1, y2, +ayl => +ayh => Ob.OpTurn(op, x1, x2, ayl, ayh, rl, rh), nax, nay, vy,
          Own.src.apply(sx, xr, yr, xl, xh, yl, yh, x1, x2, +axl => +axh =>
            Ob.Src.bind(sy, xl, xh, yl, yh, +ayl => +ayh => Ob.OpTurn(op, axl, axh, ayl, ayh, rl, rh)), nax, nay, vx, bt))))

def calc.ok.ready(+ru: Qr.Rule, c: Cd.Calc, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat,
  +xr: Cd.Ref, +yr: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +w: Nt.Wd,
  +nlz: Own.CalcNoLocalZ(c),
  +nax: Ex.NotAny(xr), +nay: Ex.NotAny(yr), +hcomp: Ex.Compat(xr, yr),
  +rbx: Ex.RefBound(xr, top), +rby: Ex.RefBound(yr, top),
  +rmx: Exq.RefMatch(ru, xr, n, m, fp, xl, xh), +rmy: Exq.RefMatch(ru, yr, n, m, fp, yl, yh),
  cok: Ob.CalcOk(c, n, xr, yr, xl, xh, yl, yh, w)) ->
  Exq.CalcReady(ru, c, n, m, fp, top, w):
  match c nlz cok:
    case Cd.Calc{+op, +rx, +ry} _ cok0:
      (+sx, c1) = cok0
      (+sy, c2) = c1
      (+rl, c3) = c2
      (+rh, c4) = c3
      ((+ex, (+ey, rw)), bt) = c4
      R => k =>
        k(rl)(rh)(rw)(give.ready.of_srcs(ru, op, rx, ry, sx, sy, xr, yr, n, m, fp, top, xl, xh, yl, yh, rl, rh, ex, ey, nax, nay, hcomp, rbx, rby, rmx, rmy, bt))
    case Cd.Calc.two{+op, +rx, +ry, +p, +rz} +nlz0 cok0:
      (+sx, c1) = cok0
      (+sy, c2) = c1
      (+sz, c3) = c2
      (+tl, c4) = c3
      (+th, c5) = c4
      (+rl, c6) = c5
      (+rh, c7) = c6
      ((+ex, (+ey, (+ez, rw))), (t1, t2)) = c7
      +rmz : Exq.RefMatch(ru, rz, n, m, fp, Own.Src.lo(sz, xl, yl), Own.Src.hi(sz, xh, yh)) =
        (%Equal.sym(Cd.Ref, rz, Ob.Src.ref(sz, xr, yr), ez) : Exq.RefMatch(ru, _, n, m, fp, Own.Src.lo(sz, xl, yl), Own.Src.hi(sz, xh, yh));
         src.match(ru, sz, xr, yr, n, m, fp, xl, xh, yl, yh, rmx, rmy))
      gr1 = give.ready.of_srcs(ru, op, rx, ry, sx, sy, xr, yr, n, m, fp, top, xl, xh, yl, yh, tl, th, ex, ey, nax, nay, hcomp, rbx, rby, rmx, rmy, t1)
      R => k =>
        k(tl)(th)(Own.Src.lo(sz, xl, yl))(Own.Src.hi(sz, xh, yh))(rl)(rh)(gr1)(nlz0)(rmz)(rw)(+m1 => +ws => +m2 => +x1 => +x2 => +y1 => +y2 => _ => _ => vx1 => vx2 => vy =>
          Own.calc.two.second(p, rz, sz, xr, yr, xl, xh, yl, yh, tl, th, rl, rh, m2, x1, x2, y1, y2, ez, nax, nay, vx1, vx2, vy, t2))

def op.turn1(+ru: Qr.Rule, +o: Nt.Op, +n: Re.Nums) -> Exq.OpTurn1(ru, o, n):
  +xr => +yr => +xw => +yw => +w => +xl => +xh => +yl => +yh => +m => +fp => +top =>
    +hbool => +nax => +nay => +hcomp => +rbx => +rby => +rmx => +rmy => irx => iry => +erun =>
      calc.ok.ready(ru, Cd.Op.calc(o, xr, yr), n, m, fp, top, xr, yr, xl, xh, yl, yh, w,
        Own.op.calc.no_local_z(o, xr, yr), nax, nay, hcomp, rbx, rby, rmx, rmy,
        Op.op(o, n, xr, yr, xl, xh, yl, yh, xw, yw, w, Own.bool.labels(n, hbool), irx, iry, erun))

def ref.match.det(+ru: Qr.Rule, r: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo1: U32, +hi1: U32, +lo2: U32, +hi2: U32,
  na: Ex.NotAny(r),
  rm1: Exq.RefMatch(ru, r, n, m, fp, lo1, hi1),
  rm2: Exq.RefMatch(ru, r, n, m, fp, lo2, hi2)) ->
  K.P2({lo1 == lo2 : U32}, {hi1 == hi2 : U32}):
  match r na rm1 rm2:
    case Cd.Ref.any{} e _ _:
      Empty.absurd(K.P2({lo1 == lo2 : U32}, {hi1 == hi2 : U32}), e)
    case Cd.Ref.local{+i} _ h1 h2:
      Own.two.det(m, 0, St.At(Nat.add(i, fp)), lo1, hi1, lo2, hi2, h1, h2)
    case Cd.Ref.const{+wl, +wh} _ Tuple{el1, eh1} Tuple{el2, eh2}:
      (Equal.trans(U32, lo1, Re.Number(n, wl), lo2, el1, Equal.sym(U32, lo2, Re.Number(n, wl), el2)),
       Equal.trans(U32, hi1, Re.Hi.of(n, wl, wh), hi2, eh1, Equal.sym(U32, hi2, Re.Hi.of(n, wl, wh), eh2)))
    case Cd.Ref.cell{+j, +i} _ Tuple{+p1, Tuple{_, Tuple{ap1, Tuple{ot1, _}}}} Tuple{+p2, Tuple{_, Tuple{ap2, Tuple{ot2, _}}}}:
      +ep = Own.at.det(m, 0, St.At(Nat.add(j, fp)), p1, p2, ap1, ap2)
      +ot2b : O.Two(m, 1, U32.add(O.Right(p1, 2n), O.Left(U32.from_nat(i), 1n)), lo2, hi2) =
        (%Equal.sym(U32, p1, p2, ep) : O.Two(m, 1, U32.add(O.Right(_, 2n), O.Left(U32.from_nat(i), 1n)), lo2, hi2); ot2)
      Own.two.det(m, 1, U32.add(O.Right(p1, 2n), O.Left(U32.from_nat(i), 1n)), lo1, hi1, lo2, hi2, ot1, ot2b)
    case Cd.Ref.reg{+ridx} _ Tuple{+k1, Tuple{e1, Tuple{lt1, wh1}}} Tuple{+k2, Tuple{e2, Tuple{lt2, wh2}}}:
      +ek = Own.reg.idx.inj(k1, k2, ridx, lt1, lt2, e1, e2)
      +wh2b : W.Holds(m, 0, St.At(Nat.add(k1, 8n)), lo2, hi2) =
        (%Equal.sym(Nat, k1, k2, ek) : W.Holds(m, 0, St.At(Nat.add(_, 8n)), lo2, hi2); wh2)
      Own.two.det(m, 0, St.At(Nat.add(k1, 8n)), lo1, hi1, lo2, hi2, wh1, wh2b)

def ref.ok.x(+ru: Qr.Rule, xr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  nax: Ex.NotAny(xr), rmx: Exq.RefMatch(ru, xr, n, m, fp, xl, xh)) ->
  K.P2({Ts.Ref.lo(n, xr, xl, yl, xr) == xl : U32}, {Ts.Ref.hi(n, xr, xh, yh, xr) == xh : U32}):
  match xr nax rmx:
    case Cd.Ref.any{} e _:
      Empty.absurd(K.P2({Ts.Ref.lo(n, Cd.Ref.any{}, xl, yl, Cd.Ref.any{}) == xl : U32}, {Ts.Ref.hi(n, Cd.Ref.any{}, xh, yh, Cd.Ref.any{}) == xh : U32}), e)
    case Cd.Ref.const{+wl, +wh} _ Tuple{el, eh}:
      (Equal.sym(U32, xl, Re.Number(n, wl), el), Equal.sym(U32, xh, Re.Hi.of(n, wl, wh), eh))
    case Cd.Ref.local{+i} _ _:
      +eq = Ts.ref.eq.refl(Cd.Ref.local{i}, {==})
      ((%Equal.sym(Bool, Ts.Ref.is_eq(Cd.Ref.local{i}, Cd.Ref.local{i}), True{}, eq) : {Bool.pick(U32, _, xl, yl) == xl : U32}; {==}),
       (%Equal.sym(Bool, Ts.Ref.is_eq(Cd.Ref.local{i}, Cd.Ref.local{i}), True{}, eq) : {Bool.pick(U32, _, xh, yh) == xh : U32}; {==}))
    case Cd.Ref.cell{+j, +i} _ _:
      +eq = Ts.ref.eq.refl(Cd.Ref.cell{j, i}, {==})
      ((%Equal.sym(Bool, Ts.Ref.is_eq(Cd.Ref.cell{j, i}, Cd.Ref.cell{j, i}), True{}, eq) : {Bool.pick(U32, _, xl, yl) == xl : U32}; {==}),
       (%Equal.sym(Bool, Ts.Ref.is_eq(Cd.Ref.cell{j, i}, Cd.Ref.cell{j, i}), True{}, eq) : {Bool.pick(U32, _, xh, yh) == xh : U32}; {==}))
    case Cd.Ref.reg{+i} _ _:
      +eq = Ts.ref.eq.refl(Cd.Ref.reg{i}, {==})
      ((%Equal.sym(Bool, Ts.Ref.is_eq(Cd.Ref.reg{i}, Cd.Ref.reg{i}), True{}, eq) : {Bool.pick(U32, _, xl, yl) == xl : U32}; {==}),
       (%Equal.sym(Bool, Ts.Ref.is_eq(Cd.Ref.reg{i}, Cd.Ref.reg{i}), True{}, eq) : {Bool.pick(U32, _, xh, yh) == xh : U32}; {==}))

def ref.ok.y.nonconst(+ru: Qr.Rule, b: Bool, +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  eb: {Ts.Ref.is_eq(yr, xr) == b : Bool},
  nax: Ex.NotAny(xr), rmx: Exq.RefMatch(ru, xr, n, m, fp, xl, xh), rmy: Exq.RefMatch(ru, yr, n, m, fp, yl, yh)) ->
  K.P2({Bool.pick(U32, Ts.Ref.is_eq(yr, xr), xl, yl) == yl : U32}, {Bool.pick(U32, Ts.Ref.is_eq(yr, xr), xh, yh) == yh : U32}):
  match b eb:
    case False{} +ef:
      ((%Equal.sym(Bool, Ts.Ref.is_eq(yr, xr), False{}, ef) : {Bool.pick(U32, _, xl, yl) == yl : U32}; {==}),
       (%Equal.sym(Bool, Ts.Ref.is_eq(yr, xr), False{}, ef) : {Bool.pick(U32, _, xh, yh) == yh : U32}; {==}))
    case True{} +et:
      +eyx = Ts.ref.eq.of(yr, xr, et)
      +rmy2 : Exq.RefMatch(ru, xr, n, m, fp, yl, yh) = (%eyx : Exq.RefMatch(ru, _, n, m, fp, yl, yh); rmy)
      +det = ref.match.det(ru, xr, n, m, fp, xl, xh, yl, yh, nax, rmx, rmy2)
      ((%Equal.sym(Bool, Ts.Ref.is_eq(yr, xr), True{}, et) : {Bool.pick(U32, _, xl, yl) == yl : U32}; K.p2.fst({xl == yl : U32}, {xh == yh : U32}, det)),
       (%Equal.sym(Bool, Ts.Ref.is_eq(yr, xr), True{}, et) : {Bool.pick(U32, _, xh, yh) == yh : U32}; K.p2.snd({xl == yl : U32}, {xh == yh : U32}, det)))

def ref.ok.y(+ru: Qr.Rule, +xr: Cd.Ref, yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  nax: Ex.NotAny(xr), nay: Ex.NotAny(yr),
  rmx: Exq.RefMatch(ru, xr, n, m, fp, xl, xh), rmy: Exq.RefMatch(ru, yr, n, m, fp, yl, yh)) ->
  K.P2({Ts.Ref.lo(n, xr, xl, yl, yr) == yl : U32}, {Ts.Ref.hi(n, xr, xh, yh, yr) == yh : U32}):
  match yr nay rmy:
    case Cd.Ref.any{} e _:
      Empty.absurd(K.P2({Ts.Ref.lo(n, xr, xl, yl, Cd.Ref.any{}) == yl : U32}, {Ts.Ref.hi(n, xr, xh, yh, Cd.Ref.any{}) == yh : U32}), e)
    case Cd.Ref.const{+wl, +wh} _ Tuple{el, eh}:
      (Equal.sym(U32, yl, Re.Number(n, wl), el), Equal.sym(U32, yh, Re.Hi.of(n, wl, wh), eh))
    case Cd.Ref.local{+i} _ rmy0:
      ref.ok.y.nonconst(ru, Ts.Ref.is_eq(Cd.Ref.local{i}, xr), xr, Cd.Ref.local{i}, n, m, fp, xl, xh, yl, yh, {==}, nax, rmx, rmy0)
    case Cd.Ref.cell{+j, +i} _ rmy0:
      ref.ok.y.nonconst(ru, Ts.Ref.is_eq(Cd.Ref.cell{j, i}, xr), xr, Cd.Ref.cell{j, i}, n, m, fp, xl, xh, yl, yh, {==}, nax, rmx, rmy0)
    case Cd.Ref.reg{+i} _ rmy0:
      ref.ok.y.nonconst(ru, Ts.Ref.is_eq(Cd.Ref.reg{i}, xr), xr, Cd.Ref.reg{i}, n, m, fp, xl, xh, yl, yh, {==}, nax, rmx, rmy0)

def ref.ok.of(+ru: Qr.Rule, +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +nax: Ex.NotAny(xr), +nay: Ex.NotAny(yr),
  +rmx: Exq.RefMatch(ru, xr, n, m, fp, xl, xh), +rmy: Exq.RefMatch(ru, yr, n, m, fp, yl, yh)) ->
  Ts.RefOk(n, xr, yr, xl, xh, yl, yh):
  +px = ref.ok.x(ru, xr, n, m, fp, xl, xh, yl, yh, nax, rmx)
  +py = ref.ok.y(ru, xr, yr, n, m, fp, xl, xh, yl, yh, nax, nay, rmx, rmy)
  (K.p2.fst({Ts.Ref.lo(n, xr, xl, yl, xr) == xl : U32}, {Ts.Ref.hi(n, xr, xh, yh, xr) == xh : U32}, px),
   (K.p2.snd({Ts.Ref.lo(n, xr, xl, yl, xr) == xl : U32}, {Ts.Ref.hi(n, xr, xh, yh, xr) == xh : U32}, px),
    (K.p2.fst({Ts.Ref.lo(n, xr, xl, yl, yr) == yl : U32}, {Ts.Ref.hi(n, xr, xh, yh, yr) == yh : U32}, py),
     K.p2.snd({Ts.Ref.lo(n, xr, xl, yl, yr) == yl : U32}, {Ts.Ref.hi(n, xr, xh, yh, yr) == yh : U32}, py))))

def reftag.match(+ru: Qr.Rule, t: Own.RefTag, +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  hr: Ts.RefOk(n, xr, yr, xl, xh, yl, yh),
  rmx: Exq.RefMatch(ru, xr, n, m, fp, xl, xh), rmy: Exq.RefMatch(ru, yr, n, m, fp, yl, yh)) ->
  Exq.RefMatch(ru, Own.RefTag.ref(t, xr, yr), n, m, fp, Ts.Ref.lo(n, xr, xl, yl, Own.RefTag.ref(t, xr, yr)), Ts.Ref.hi(n, xr, xh, yh, Own.RefTag.ref(t, xr, yr))):
  match t hr:
    case Own.RefTag.x{} Tuple{exl, Tuple{exh, _}}:
      %Equal.sym(U32, Ts.Ref.lo(n, xr, xl, yl, xr), xl, exl) : Exq.RefMatch(ru, xr, n, m, fp, _, Ts.Ref.hi(n, xr, xh, yh, xr))
      %Equal.sym(U32, Ts.Ref.hi(n, xr, xh, yh, xr), xh, exh) : Exq.RefMatch(ru, xr, n, m, fp, xl, _)
      rmx
    case Own.RefTag.y{} Tuple{_, Tuple{_, Tuple{eyl, eyh}}}:
      %Equal.sym(U32, Ts.Ref.lo(n, xr, xl, yl, yr), yl, eyl) : Exq.RefMatch(ru, yr, n, m, fp, _, Ts.Ref.hi(n, xr, xh, yh, yr))
      %Equal.sym(U32, Ts.Ref.hi(n, xr, xh, yh, yr), yh, eyh) : Exq.RefMatch(ru, yr, n, m, fp, yl, _)
      rmy
    case Own.RefTag.k{_, _} _:
      ({==}, {==})

def reftag.compat(+ru: Qr.Rule, ta: Own.RefTag, tb: Own.RefTag, +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  hcomp: Ex.Compat(xr, yr), rmx: Exq.RefMatch(ru, xr, n, m, fp, xl, xh), rmy: Exq.RefMatch(ru, yr, n, m, fp, yl, yh)) ->
  Ex.Compat(Own.RefTag.ref(ta, xr, yr), Own.RefTag.ref(tb, xr, yr)):
  match ta tb:
    case Own.RefTag.x{} Own.RefTag.x{}: compat.self(ru, xr, n, m, fp, xl, xh, rmx)
    case Own.RefTag.x{} Own.RefTag.y{}: hcomp
    case Own.RefTag.x{} Own.RefTag.k{+wl, +wh}: Exq.compat.const.r(ru, xr, wl, wh, n, m, fp, xl, xh, rmx)
    case Own.RefTag.y{} Own.RefTag.x{}: Own.compat.sym(xr, yr, hcomp)
    case Own.RefTag.y{} Own.RefTag.y{}: compat.self(ru, yr, n, m, fp, yl, yh, rmy)
    case Own.RefTag.y{} Own.RefTag.k{+wl, +wh}: Exq.compat.const.r(ru, yr, wl, wh, n, m, fp, yl, yh, rmy)
    case Own.RefTag.k{+wl, +wh} Own.RefTag.x{}: compat.const.l(ru, wl, wh, xr, n, m, fp, xl, xh, rmx)
    case Own.RefTag.k{+wl, +wh} Own.RefTag.y{}: compat.const.l(ru, wl, wh, yr, n, m, fp, yl, yh, rmy)
    case Own.RefTag.k{_, _} Own.RefTag.k{_, _}: Unit{}

def step.need.ready(+ru: Qr.Rule, +o: Ma.Op, +a: Cd.Ref, +b: Cd.Ref, +xr: Cd.Ref, +yr: Cd.Ref,
  +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +nax: Ex.NotAny(xr), +nay: Ex.NotAny(yr), +hcomp: Ex.Compat(xr, yr),
  +rbx: Ex.RefBound(xr, top), +rby: Ex.RefBound(yr, top),
  +hr: Ts.RefOk(n, xr, yr, xl, xh, yl, yh),
  +rmx: Exq.RefMatch(ru, xr, n, m, fp, xl, xh), +rmy: Exq.RefMatch(ru, yr, n, m, fp, yl, yh),
  hg: Own.StepGood(Cd.Step.need{o, a, b}, xr, yr)) ->
  Exq.StepReady(ru, Cd.Step.need{o, a, b}, n, m, fp, top,
    Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b))):
  (+to, hg1) = hg
  (+ta, hg2) = hg1
  (+tb, +hg3) = hg2
  +eo = K.p2.fst({o == Ex.TestOp.op(to) : Ma.Op}, K.P2({a == Own.RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == Own.RefTag.ref(tb, xr, yr) : Cd.Ref}), hg3)
  +hg4 = K.p2.snd({o == Ex.TestOp.op(to) : Ma.Op}, K.P2({a == Own.RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == Own.RefTag.ref(tb, xr, yr) : Cd.Ref}), hg3)
  +ea = K.p2.fst({a == Own.RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == Own.RefTag.ref(tb, xr, yr) : Cd.Ref}, hg4)
  +eb = K.p2.snd({a == Own.RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == Own.RefTag.ref(tb, xr, yr) : Cd.Ref}, hg4)
  +a1 = Ts.Ref.lo(n, xr, xl, yl, a)
  +a2 = Ts.Ref.hi(n, xr, xh, yh, a)
  +b1 = Ts.Ref.lo(n, xr, xl, yl, b)
  +b2 = Ts.Ref.hi(n, xr, xh, yh, b)
  +hev : {Ex.TestOp.eval(to, a1, a2, b1, b2) == Ts.TestVal(o, a1, a2, b1, b2) : Bool} =
    (%Equal.sym(Ma.Op, o, Ex.TestOp.op(to), eo) : {Ex.TestOp.eval(to, a1, a2, b1, b2) == Ts.TestVal(_, a1, a2, b1, b2) : Bool};
     Own.test.op.val(to, a1, a2, b1, b2))
  +naa : Ex.NotAny(a) = (%Equal.sym(Cd.Ref, a, Own.RefTag.ref(ta, xr, yr), ea) : Ex.NotAny(_); Own.reftag.not_any(ta, xr, yr, nax, nay))
  +nab : Ex.NotAny(b) = (%Equal.sym(Cd.Ref, b, Own.RefTag.ref(tb, xr, yr), eb) : Ex.NotAny(_); Own.reftag.not_any(tb, xr, yr, nax, nay))
  +hc : Ex.Compat(a, b) =
    (%Equal.sym(Cd.Ref, a, Own.RefTag.ref(ta, xr, yr), ea) : Ex.Compat(_, b);
     %Equal.sym(Cd.Ref, b, Own.RefTag.ref(tb, xr, yr), eb) : Ex.Compat(Own.RefTag.ref(ta, xr, yr), _);
     reftag.compat(ru, ta, tb, xr, yr, n, m, fp, xl, xh, yl, yh, hcomp, rmx, rmy))
  +rba : Ex.RefBound(a, top) = (%Equal.sym(Cd.Ref, a, Own.RefTag.ref(ta, xr, yr), ea) : Ex.RefBound(_, top); Own.reftag.bound(ta, xr, yr, top, rbx, rby))
  +rbb : Ex.RefBound(b, top) = (%Equal.sym(Cd.Ref, b, Own.RefTag.ref(tb, xr, yr), eb) : Ex.RefBound(_, top); Own.reftag.bound(tb, xr, yr, top, rbx, rby))
  +rma : Exq.RefMatch(ru, a, n, m, fp, a1, a2) =
    (%Equal.sym(Cd.Ref, a, Own.RefTag.ref(ta, xr, yr), ea) : Exq.RefMatch(ru, _, n, m, fp, Ts.Ref.lo(n, xr, xl, yl, _), Ts.Ref.hi(n, xr, xh, yh, _));
     reftag.match(ru, ta, xr, yr, n, m, fp, xl, xh, yl, yh, hr, rmx, rmy))
  +rmb : Exq.RefMatch(ru, b, n, m, fp, b1, b2) =
    (%Equal.sym(Cd.Ref, b, Own.RefTag.ref(tb, xr, yr), eb) : Exq.RefMatch(ru, _, n, m, fp, Ts.Ref.lo(n, xr, xl, yl, _), Ts.Ref.hi(n, xr, xh, yh, _));
     reftag.match(ru, tb, xr, yr, n, m, fp, xl, xh, yl, yh, hr, rmx, rmy))
  (to, (a1, (a2, (b1, (b2, (eo, (hev, (naa, (nab, (hc, (rba, (rbb, (rma, rmb)))))))))))))

def step.hit.ready(+ru: Qr.Rule, +o: Ma.Op, +a: Cd.Ref, +b: Cd.Ref, +xr: Cd.Ref, +yr: Cd.Ref,
  +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +nax: Ex.NotAny(xr), +nay: Ex.NotAny(yr), +hcomp: Ex.Compat(xr, yr),
  +rbx: Ex.RefBound(xr, top), +rby: Ex.RefBound(yr, top),
  +hr: Ts.RefOk(n, xr, yr, xl, xh, yl, yh),
  +rmx: Exq.RefMatch(ru, xr, n, m, fp, xl, xh), +rmy: Exq.RefMatch(ru, yr, n, m, fp, yl, yh),
  hg: Own.StepGood(Cd.Step.hit{o, a, b}, xr, yr)) ->
  Exq.StepReady(ru, Cd.Step.hit{o, a, b}, n, m, fp, top,
    Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b))):
  (+bt, hg1) = hg
  (+ta, hg2) = hg1
  (+tb, +hg3) = hg2
  +eo = K.p2.fst({o == Ex.BaseTest.op(bt) : Ma.Op}, K.P2({a == Own.RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == Own.RefTag.ref(tb, xr, yr) : Cd.Ref}), hg3)
  +hg4 = K.p2.snd({o == Ex.BaseTest.op(bt) : Ma.Op}, K.P2({a == Own.RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == Own.RefTag.ref(tb, xr, yr) : Cd.Ref}), hg3)
  +ea = K.p2.fst({a == Own.RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == Own.RefTag.ref(tb, xr, yr) : Cd.Ref}, hg4)
  +eb = K.p2.snd({a == Own.RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == Own.RefTag.ref(tb, xr, yr) : Cd.Ref}, hg4)
  +a1 = Ts.Ref.lo(n, xr, xl, yl, a)
  +a2 = Ts.Ref.hi(n, xr, xh, yh, a)
  +b1 = Ts.Ref.lo(n, xr, xl, yl, b)
  +b2 = Ts.Ref.hi(n, xr, xh, yh, b)
  +hev : {Ex.BaseTest.eval(bt, a1, a2, b1, b2) == Ts.TestVal(o, a1, a2, b1, b2) : Bool} =
    (%Equal.sym(Ma.Op, o, Ex.BaseTest.op(bt), eo) : {Ex.BaseTest.eval(bt, a1, a2, b1, b2) == Ts.TestVal(_, a1, a2, b1, b2) : Bool};
     Own.base.test.val(bt, a1, a2, b1, b2))
  +naa : Ex.NotAny(a) = (%Equal.sym(Cd.Ref, a, Own.RefTag.ref(ta, xr, yr), ea) : Ex.NotAny(_); Own.reftag.not_any(ta, xr, yr, nax, nay))
  +nab : Ex.NotAny(b) = (%Equal.sym(Cd.Ref, b, Own.RefTag.ref(tb, xr, yr), eb) : Ex.NotAny(_); Own.reftag.not_any(tb, xr, yr, nax, nay))
  +hc : Ex.Compat(a, b) =
    (%Equal.sym(Cd.Ref, a, Own.RefTag.ref(ta, xr, yr), ea) : Ex.Compat(_, b);
     %Equal.sym(Cd.Ref, b, Own.RefTag.ref(tb, xr, yr), eb) : Ex.Compat(Own.RefTag.ref(ta, xr, yr), _);
     reftag.compat(ru, ta, tb, xr, yr, n, m, fp, xl, xh, yl, yh, hcomp, rmx, rmy))
  +rba : Ex.RefBound(a, top) = (%Equal.sym(Cd.Ref, a, Own.RefTag.ref(ta, xr, yr), ea) : Ex.RefBound(_, top); Own.reftag.bound(ta, xr, yr, top, rbx, rby))
  +rbb : Ex.RefBound(b, top) = (%Equal.sym(Cd.Ref, b, Own.RefTag.ref(tb, xr, yr), eb) : Ex.RefBound(_, top); Own.reftag.bound(tb, xr, yr, top, rbx, rby))
  +rma : Exq.RefMatch(ru, a, n, m, fp, a1, a2) =
    (%Equal.sym(Cd.Ref, a, Own.RefTag.ref(ta, xr, yr), ea) : Exq.RefMatch(ru, _, n, m, fp, Ts.Ref.lo(n, xr, xl, yl, _), Ts.Ref.hi(n, xr, xh, yh, _));
     reftag.match(ru, ta, xr, yr, n, m, fp, xl, xh, yl, yh, hr, rmx, rmy))
  +rmb : Exq.RefMatch(ru, b, n, m, fp, b1, b2) =
    (%Equal.sym(Cd.Ref, b, Own.RefTag.ref(tb, xr, yr), eb) : Exq.RefMatch(ru, _, n, m, fp, Ts.Ref.lo(n, xr, xl, yl, _), Ts.Ref.hi(n, xr, xh, yh, _));
     reftag.match(ru, tb, xr, yr, n, m, fp, xl, xh, yl, yh, hr, rmx, rmy))
  (bt, (a1, (a2, (b1, (b2, (eo, (hev, (naa, (nab, (hc, (rba, (rbb, (rma, rmb)))))))))))))

def steps.eval.need.branch(+ru: Qr.Rule, bv: Bool, +o: Ma.Op, +a: Cd.Ref, +b: Cd.Ref, +rest: List<&2, Cd.Step>,
  +xr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +res: Bool,
  eb: {Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b)) == bv : Bool},
  hrd: Exq.StepReady(ru, Cd.Step.need{o, a, b}, n, m, fp, top, Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b))),
  hres: {Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b)) && Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool},
  rec: {Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool} -> Exq.StepsEval(ru, rest, n, m, fp, top, res)) ->
  Exq.StepsEval(ru, Con{Cd.Step.need{o, a, b}, rest}, n, m, fp, top, res):
  match bv eb:
    case True{} +et:
      +hrd2 : Exq.StepReady(ru, Cd.Step.need{o, a, b}, n, m, fp, top, True{}) =
        (%et : Exq.StepReady(ru, Cd.Step.need{o, a, b}, n, m, fp, top, _); hrd)
      +hrest : {Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool} =
        (%et : {_ && Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool}; hres)
      (True{}, (hrd2, rec(hrest)))
    case False{} +ef:
      +hrd2 : Exq.StepReady(ru, Cd.Step.need{o, a, b}, n, m, fp, top, False{}) =
        (%ef : Exq.StepReady(ru, Cd.Step.need{o, a, b}, n, m, fp, top, _); hrd)
      +hfalse : {False{} == res : Bool} =
        (%ef : {_ && Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool}; hres)
      (False{}, (hrd2, Equal.sym(Bool, False{}, res, hfalse)))

def steps.eval.hit.branch(+ru: Qr.Rule, bv: Bool, +o: Ma.Op, +a: Cd.Ref, +b: Cd.Ref, +rest: List<&2, Cd.Step>,
  +xr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +res: Bool,
  eb: {Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b)) == bv : Bool},
  hrd: Exq.StepReady(ru, Cd.Step.hit{o, a, b}, n, m, fp, top, Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b))),
  hres: {Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b)) || Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool},
  rec: {Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool} -> Exq.StepsEval(ru, rest, n, m, fp, top, res)) ->
  Exq.StepsEval(ru, Con{Cd.Step.hit{o, a, b}, rest}, n, m, fp, top, res):
  match bv eb:
    case True{} +et:
      +hrd2 : Exq.StepReady(ru, Cd.Step.hit{o, a, b}, n, m, fp, top, True{}) =
        (%et : Exq.StepReady(ru, Cd.Step.hit{o, a, b}, n, m, fp, top, _); hrd)
      +htrue : {True{} == res : Bool} =
        (%et : {_ || Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool}; hres)
      (True{}, (hrd2, Equal.sym(Bool, True{}, res, htrue)))
    case False{} +ef:
      +hrd2 : Exq.StepReady(ru, Cd.Step.hit{o, a, b}, n, m, fp, top, False{}) =
        (%ef : Exq.StepReady(ru, Cd.Step.hit{o, a, b}, n, m, fp, top, _); hrd)
      +hrest : {Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool} =
        (%ef : {_ || Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool}; hres)
      (False{}, (hrd2, rec(hrest)))

def steps.result.eval(+ru: Qr.Rule, ss: List<&2, Cd.Step>, +xr: Cd.Ref, +yr: Cd.Ref,
  +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +res: Bool,
  +nax: Ex.NotAny(xr), +nay: Ex.NotAny(yr), +hcomp: Ex.Compat(xr, yr),
  +rbx: Ex.RefBound(xr, top), +rby: Ex.RefBound(yr, top),
  +hr: Ts.RefOk(n, xr, yr, xl, xh, yl, yh),
  +rmx: Exq.RefMatch(ru, xr, n, m, fp, xl, xh), +rmy: Exq.RefMatch(ru, yr, n, m, fp, yl, yh),
  hg: Own.StepsGood(ss, xr, yr),
  hres: {Ts.StepsResult(n, xr, xl, xh, yl, yh, ss) == res : Bool}) ->
  Exq.StepsEval(ru, ss, n, m, fp, top, res):
  match ss hg hres:
    case Nil{} _ h0:
      Equal.sym(Bool, True{}, res, h0)
    case Con{Cd.Step.need{+o, +a, +b}, +rest} Tuple{hg0, hgr} h0:
      steps.eval.need.branch(ru, Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b)),
        o, a, b, rest, xr, n, m, fp, top, xl, xh, yl, yh, res, {==},
        step.need.ready(ru, o, a, b, xr, yr, n, m, fp, top, xl, xh, yl, yh, nax, nay, hcomp, rbx, rby, hr, rmx, rmy, hg0),
        h0, hrest => steps.result.eval(ru, rest, xr, yr, n, m, fp, top, xl, xh, yl, yh, res, nax, nay, hcomp, rbx, rby, hr, rmx, rmy, hgr, hrest))
    case Con{Cd.Step.hit{+o, +a, +b}, +rest} Tuple{hg0, hgr} h0:
      steps.eval.hit.branch(ru, Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b)),
        o, a, b, rest, xr, n, m, fp, top, xl, xh, yl, yh, res, {==},
        step.hit.ready(ru, o, a, b, xr, yr, n, m, fp, top, xl, xh, yl, yh, nax, nay, hcomp, rbx, rby, hr, rmx, rmy, hg0),
        h0, hrest => steps.result.eval(ru, rest, xr, yr, n, m, fp, top, xl, xh, yl, yh, res, nax, nay, hcomp, rbx, rby, hr, rmx, rmy, hgr, hrest))

def test.val1(+ru: Qr.Rule, +o: Nt.Test, +n: Re.Nums, hinj: Ts.LabelsInj(n), +hv: {Nt.Test.is_valid(o) == True{} : Bool}) -> Exq.TestVal1(ru, o, n):
  +xr => +yr => +xw => +yw => +res => +xl => +xh => +yl => +yh => +m => +fp => +top =>
    +hbool => htok => +nax => +nay => +hcomp => +rbx => +rby => +rmx => +rmy => hx => hy => hrun =>
      +hr = ref.ok.of(ru, xr, yr, n, m, fp, xl, xh, yl, yh, nax, nay, rmx, rmy)
      +hres = Ts.test.sound(o, n, xr, yr, xw, yw, xl, xh, yl, yh, res, hinj, Own.bools.ok(n, hbool), Own.test.ok.of(o, n, htok, hv), hr, hx, hy, hrun)
      steps.result.eval(ru, Cd.Test.steps(o, xr, yr), xr, yr, n, m, fp, top, xl, xh, yl, yh, res, nax, nay, hcomp, rbx, rby, hr, rmx, rmy,
        Own.steps.good.test(o, xr, yr), hres)

def exp.wits(+ru: Qr.Rule, e: Nt.Exp, +n: Re.Nums, +hu: Ln.Inj(Ex.Nums.ls(n)), +hv: {Own.ExpTestsValid(e) == True{} : Bool}) -> Exq.ExpWits(ru, e, n):
  match e hv:
    case Nt.Exp.loc{_} _:
      Unit{}
    case Nt.Exp.imm{_} _:
      Unit{}
    case Nt.Exp.reg{_} _:
      Unit{}
    case Nt.Exp.load{+x, _} hv0:
      exp.wits(ru, x, n, hu, hv0)
    case Nt.Exp.field{_, +x, _} hv0:
      exp.wits(ru, x, n, hu, hv0)
    case Nt.Exp.byte{+x, +y} +hv0:
      Ex.pair_t(Exq.ExpWits(ru, x, n), Exq.ExpWits(ru, y, n),
        exp.wits(ru, x, n, hu, K.and.l(Own.ExpTestsValid(x), Own.ExpTestsValid(y), hv0)),
        exp.wits(ru, y, n, hu, K.and.r(Own.ExpTestsValid(x), Own.ExpTestsValid(y), hv0)))
    case Nt.Exp.op{+o, +x, +y} +hv0:
      Ex.pair_t(Exq.OpTurn1(ru, o, n), Ex.PairT(Exq.ExpWits(ru, x, n), Exq.ExpWits(ru, y, n)),
        op.turn1(ru, o, n),
        Ex.pair_t(Exq.ExpWits(ru, x, n), Exq.ExpWits(ru, y, n),
          exp.wits(ru, x, n, hu, K.and.l(Own.ExpTestsValid(x), Own.ExpTestsValid(y), hv0)),
          exp.wits(ru, y, n, hu, K.and.r(Own.ExpTestsValid(x), Own.ExpTestsValid(y), hv0))))
    case Nt.Exp.if{+o, +x, +y, +a, +b} +hv0:
      +hvo = K.and.l(Nt.Test.is_valid(o), Own.ExpTestsValid(x) && (Own.ExpTestsValid(y) && (Own.ExpTestsValid(a) && Own.ExpTestsValid(b))), hv0)
      +hv1 = K.and.r(Nt.Test.is_valid(o), Own.ExpTestsValid(x) && (Own.ExpTestsValid(y) && (Own.ExpTestsValid(a) && Own.ExpTestsValid(b))), hv0)
      +hvx = K.and.l(Own.ExpTestsValid(x), Own.ExpTestsValid(y) && (Own.ExpTestsValid(a) && Own.ExpTestsValid(b)), hv1)
      +hv2 = K.and.r(Own.ExpTestsValid(x), Own.ExpTestsValid(y) && (Own.ExpTestsValid(a) && Own.ExpTestsValid(b)), hv1)
      +hvy = K.and.l(Own.ExpTestsValid(y), Own.ExpTestsValid(a) && Own.ExpTestsValid(b), hv2)
      +hv3 = K.and.r(Own.ExpTestsValid(y), Own.ExpTestsValid(a) && Own.ExpTestsValid(b), hv2)
      +hva = K.and.l(Own.ExpTestsValid(a), Own.ExpTestsValid(b), hv3)
      +hvb = K.and.r(Own.ExpTestsValid(a), Own.ExpTestsValid(b), hv3)
      Ex.pair_t(Exq.TestVal1(ru, o, n), Ex.PairT(Ex.PairT(Exq.ExpWits(ru, x, n), Exq.ExpWits(ru, y, n)), Ex.PairT(Exq.ExpWits(ru, a, n), Exq.ExpWits(ru, b, n))),
        test.val1(ru, o, n, Own.labels.inj(n, hu), hvo),
        Ex.pair_t(Ex.PairT(Exq.ExpWits(ru, x, n), Exq.ExpWits(ru, y, n)), Ex.PairT(Exq.ExpWits(ru, a, n), Exq.ExpWits(ru, b, n)),
          Ex.pair_t(Exq.ExpWits(ru, x, n), Exq.ExpWits(ru, y, n), exp.wits(ru, x, n, hu, hvx), exp.wits(ru, y, n, hu, hvy)),
          Ex.pair_t(Exq.ExpWits(ru, a, n), Exq.ExpWits(ru, b, n), exp.wits(ru, a, n, hu, hva), exp.wits(ru, b, n, hu, hvb))))

def exp.wits.valid(+ru: Qr.Rule, +e: Nt.Exp, +n: Re.Nums, +nv: Nat, +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool}) -> Exq.ExpWits(ru, e, n):
  exp.wits(ru, e, n, hu, Own.exp.tests_valid.of_valid(e, nv, hv))

def exp.put.real(+ru: Qr.Rule, +e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +nv: Nat,
  +hgs: St.Regs(gs),
  +hvs_d: Li.Le(Vw.Wds.length(vs), d),
  +hvs_t: Li.Le(Vw.Wds.length(vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.put(e, d, t, r)), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)),
  +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool},
  +hok: Ex.ExpOk(e, n),
  +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.put(e, d, t, r)), n, m, pc, kc),
  +at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  Exq.PutRes(ru, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(e, d, t, r), Ex.Exp.budget(e), c, m, pc, acc, io, most):
  Exq.exp.put(ru, e, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, io, most,
    hgs, hvs_d, hvs_t, ht_top, htop_o, hsp, hbool, hok, exp.wits.valid(ru, e, n, nv, hu, hv), ev, hi, hb, at)

def exp.need.real(+ru: Qr.Rule, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +nv: Nat,
  +hgs: St.Regs(gs),
  +hvs_t: Li.Le(Vw.Wds.length(vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, ok, t, r)), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +hbool: Ln.Bools(Ex.Nums.ls(n)),
  +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Va.Exp.is_valid(e, nv) == True{} : Bool},
  +hok: Ex.ExpOk(e, n),
  +ev: {Ck.Exp.run(Qr.Rule.zo(ru), e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, ok, t, r)), n, m, pc, kc),
  +at: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io)) ->
  Exq.NeedRes(ru, e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, Ex.Exp.budget(e), c, m, pc, acc, io, most):
  Exq.exp.need(ru, e, ok, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, io, most,
    hgs, hvs_t, ht_top, htop_o, hsp, hbool, hok, exp.wits.valid(ru, e, n, nv, hu, hv), ev, hi, hb, at)
