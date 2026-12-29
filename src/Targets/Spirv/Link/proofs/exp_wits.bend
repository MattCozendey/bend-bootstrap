import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../../shared/word.bend as Wo
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/floats/linear.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/awake.bend as Aw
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

# L8 Expression Witness Bridge
# ============================
#
# Instantiates exp.bend's abstract OpTurn1, TestVal1, and ExpWits from the proven
# word-level operation soundness (ops_op.bend) and test soundness (tests.bend),
# exposing concrete exp.put.real and exp.need.real wrappers for ins.bend.

# Section 1: Label, Compat, and RefMatch helpers
# ----------------------------------------------

def bool.labels(n: Re.Nums, hb: Ln.Bools(Ex.Nums.ls(n))) -> Ob.BoolLabels(n):
  match n hb:
    case Re.Nums{_, _} hb0:
      hb0

def bools.ok(n: Re.Nums, hb: Ln.Bools(Ex.Nums.ls(n))) -> Ts.BoolsOk(n):
  match n hb:
    case Re.Nums{_, _} hb0:
      hb0

def labels.inj(n: Re.Nums, +hu: Ln.Inj(Ex.Nums.ls(n))) -> Ts.LabelsInj(n):
  match n hu:
    case Re.Nums{_, +ls} +hu0:
      +j => +k => +x => hj => hk => h63 => Ln.inj.get(ls, j, k, x, hu0, hj, hk, h63)

def compat.sym(x: Cd.Ref, y: Cd.Ref, h: Ex.Compat(x, y)) -> Ex.Compat(y, x):
  match x y h:
    case Cd.Ref.cell{_, +i} Cd.Ref.cell{_, +j} Tuple{+eij, +hlt}:
      (Equal.sym(Nat, i, j, eij), (%eij : {Nat.is_lt(_, 1000n) == True{} : Bool}; hlt))
    case Cd.Ref.cell{_, _} Cd.Ref.local{_} hlt: hlt
    case Cd.Ref.cell{_, _} Cd.Ref.const{_, _} hlt: hlt
    case Cd.Ref.cell{_, _} Cd.Ref.reg{_} hlt: hlt
    case Cd.Ref.cell{_, _} Cd.Ref.any{} hlt: hlt
    case Cd.Ref.local{_} Cd.Ref.cell{_, _} hlt: hlt
    case Cd.Ref.const{_, _} Cd.Ref.cell{_, _} hlt: hlt
    case Cd.Ref.reg{_} Cd.Ref.cell{_, _} hlt: hlt
    case Cd.Ref.any{} Cd.Ref.cell{_, _} hlt: hlt
    case Cd.Ref.local{_} Cd.Ref.local{_} _: Unit{}
    case Cd.Ref.local{_} Cd.Ref.const{_, _} _: Unit{}
    case Cd.Ref.local{_} Cd.Ref.reg{_} _: Unit{}
    case Cd.Ref.local{_} Cd.Ref.any{} _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.local{_} _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.const{_, _} _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.reg{_} _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.any{} _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.local{_} _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.const{_, _} _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.reg{_} _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.any{} _: Unit{}
    case Cd.Ref.any{} Cd.Ref.local{_} _: Unit{}
    case Cd.Ref.any{} Cd.Ref.const{_, _} _: Unit{}
    case Cd.Ref.any{} Cd.Ref.reg{_} _: Unit{}
    case Cd.Ref.any{} Cd.Ref.any{} _: Unit{}

def compat.self(x: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32,
  rm: Ex.RefMatch(x, n, m, fp, lo, hi)) -> Ex.Compat(x, x):
  match x rm:
    case Cd.Ref.cell{_, _} Tuple{_, Tuple{hlt, _}}: ({==}, hlt)
    case Cd.Ref.local{_} _: Unit{}
    case Cd.Ref.const{_, _} _: Unit{}
    case Cd.Ref.reg{_} _: Unit{}
    case Cd.Ref.any{} _: Unit{}

def compat.const.l(+wl: Cd.Word32, +wh: Cd.Word32, +y: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32,
  rm: Ex.RefMatch(y, n, m, fp, lo, hi)) -> Ex.Compat(Cd.Ref.const{wl, wh}, y):
  compat.sym(y, Cd.Ref.const{wl, wh}, Ex.compat.const.r(y, wl, wh, n, m, fp, lo, hi, rm))

def compat.any.l(+y: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32,
  rm: Ex.RefMatch(y, n, m, fp, lo, hi)) -> Ex.Compat(Cd.Ref.any{}, y):
  compat.sym(y, Cd.Ref.any{}, Ex.compat.any.r(y, n, m, fp, lo, hi, rm))

# Section 2: OpTurn1 bridge (ops_op.bend -> exp.bend CalcReady)
# -------------------------------------------------------------

def Src.lo(s: Ob.Src, xl: U32, yl: U32) -> U32:
  match s:
    case Ob.Src.x{}: xl
    case Ob.Src.y{}: yl
    case Ob.Src.k{lo, _}: lo
    case Ob.Src.any{}: 0

def Src.hi(s: Ob.Src, xh: U32, yh: U32) -> U32:
  match s:
    case Ob.Src.x{}: xh
    case Ob.Src.y{}: yh
    case Ob.Src.k{_, hi}: hi
    case Ob.Src.any{}: 0

def src.bound(s: Ob.Src, +xr: Cd.Ref, +yr: Cd.Ref, +top: Nat,
  rbx: Ex.RefBound(xr, top), rby: Ex.RefBound(yr, top)) -> Ex.RefBound(Ob.Src.ref(s, xr, yr), top):
  match s:
    case Ob.Src.x{}: rbx
    case Ob.Src.y{}: rby
    case Ob.Src.k{_, _}: Unit{}
    case Ob.Src.any{}: Unit{}

def src.match(s: Ob.Src, +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  rmx: Ex.RefMatch(xr, n, m, fp, xl, xh), rmy: Ex.RefMatch(yr, n, m, fp, yl, yh)) ->
  Ex.RefMatch(Ob.Src.ref(s, xr, yr), n, m, fp, Src.lo(s, xl, yl), Src.hi(s, xh, yh)):
  match s:
    case Ob.Src.x{}: rmx
    case Ob.Src.y{}: rmy
    case Ob.Src.k{+lo, +hi}:
      (Equal.sym(U32, Re.Number(n, Cd.Word32.k{lo}), lo, Ex.number.k(n, lo)),
       Equal.sym(U32, Re.Number(n, Cd.Word32.k{hi}), hi, Ex.number.k(n, hi)))
    case Ob.Src.any{}: Unit{}

def src.compat(sx: Ob.Src, sy: Ob.Src, +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  hcomp: Ex.Compat(xr, yr), rmx: Ex.RefMatch(xr, n, m, fp, xl, xh), rmy: Ex.RefMatch(yr, n, m, fp, yl, yh)) ->
  Ex.Compat(Ob.Src.ref(sx, xr, yr), Ob.Src.ref(sy, xr, yr)):
  match sx sy:
    case Ob.Src.x{} Ob.Src.x{}: compat.self(xr, n, m, fp, xl, xh, rmx)
    case Ob.Src.x{} Ob.Src.y{}: hcomp
    case Ob.Src.x{} Ob.Src.k{+lo, +hi}: Ex.compat.const.r(xr, Cd.Word32.k{lo}, Cd.Word32.k{hi}, n, m, fp, xl, xh, rmx)
    case Ob.Src.x{} Ob.Src.any{}: Ex.compat.any.r(xr, n, m, fp, xl, xh, rmx)
    case Ob.Src.y{} Ob.Src.x{}: compat.sym(xr, yr, hcomp)
    case Ob.Src.y{} Ob.Src.y{}: compat.self(yr, n, m, fp, yl, yh, rmy)
    case Ob.Src.y{} Ob.Src.k{+lo, +hi}: Ex.compat.const.r(yr, Cd.Word32.k{lo}, Cd.Word32.k{hi}, n, m, fp, yl, yh, rmy)
    case Ob.Src.y{} Ob.Src.any{}: Ex.compat.any.r(yr, n, m, fp, yl, yh, rmy)
    case Ob.Src.k{+lo, +hi} Ob.Src.x{}: compat.const.l(Cd.Word32.k{lo}, Cd.Word32.k{hi}, xr, n, m, fp, xl, xh, rmx)
    case Ob.Src.k{+lo, +hi} Ob.Src.y{}: compat.const.l(Cd.Word32.k{lo}, Cd.Word32.k{hi}, yr, n, m, fp, yl, yh, rmy)
    case Ob.Src.k{_, _} Ob.Src.k{_, _}: Unit{}
    case Ob.Src.k{_, _} Ob.Src.any{}: Unit{}
    case Ob.Src.any{} Ob.Src.x{}: compat.any.l(xr, n, m, fp, xl, xh, rmx)
    case Ob.Src.any{} Ob.Src.y{}: compat.any.l(yr, n, m, fp, yl, yh, rmy)
    case Ob.Src.any{} Ob.Src.k{_, _}: Unit{}
    case Ob.Src.any{} Ob.Src.any{}: Unit{}

def src.apply(s: Ob.Src, +xr: Cd.Ref, +yr: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +v1: U32, +v2: U32, P: @+a: U32 -> @+b: U32 -> Type,
  nax: Ex.NotAny(xr), nay: Ex.NotAny(yr),
  iv: Ex.IsVal(Ob.Src.ref(s, xr, yr), Src.lo(s, xl, yl), Src.hi(s, xh, yh), v1, v2),
  h: Ob.Src.bind(s, xl, xh, yl, yh, P)) -> P(v1)(v2):
  match s iv h:
    case Ob.Src.x{} iv0 h0:
      +eq = Ex.isval.eq(xr, xl, xh, v1, v2, nax, iv0)
      +e1 = K.p2.fst({v1 == xl : U32}, {v2 == xh : U32}, eq)
      +e2 = K.p2.snd({v1 == xl : U32}, {v2 == xh : U32}, eq)
      %Equal.sym(U32, v1, xl, e1) : P(_)(v2)
      %Equal.sym(U32, v2, xh, e2) : P(xl)(_)
      h0
    case Ob.Src.y{} iv0 h0:
      +eq = Ex.isval.eq(yr, yl, yh, v1, v2, nay, iv0)
      +e1 = K.p2.fst({v1 == yl : U32}, {v2 == yh : U32}, eq)
      +e2 = K.p2.snd({v1 == yl : U32}, {v2 == yh : U32}, eq)
      %Equal.sym(U32, v1, yl, e1) : P(_)(v2)
      %Equal.sym(U32, v2, yh, e2) : P(yl)(_)
      h0
    case Ob.Src.k{+lo, +hi} +iv0 h0:
      +e1 = K.p2.fst({v1 == lo : U32}, {v2 == hi : U32}, iv0)
      +e2 = K.p2.snd({v1 == lo : U32}, {v2 == hi : U32}, iv0)
      %Equal.sym(U32, v1, lo, e1) : P(_)(v2)
      %Equal.sym(U32, v2, hi, e2) : P(lo)(_)
      h0
    case Ob.Src.any{} _ h0:
      h0(v1)(v2)

def op.turn.to.give(+op: Ma.Op, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +rl: U32, +rh: U32, +m2: Mm.Buffers,
  t: Ob.OpTurn(op, x1, x2, y1, y2, rl, rh)) -> Ex.GiveTurn(op, x1, x2, y1, y2, rl, rh, m2):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +m3 => ins => hw =>
    t(two)(pc)(fp)(alt)(sp)(acc)(e)(d)(m2)(m3)(ins)(hw)

def give.ready.of_srcs(+op: Ma.Op, +rx: Cd.Ref, +ry: Cd.Ref, +sx: Ob.Src, +sy: Ob.Src,
  +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32,
  +ex: {rx == Ob.Src.ref(sx, xr, yr) : Cd.Ref}, +ey: {ry == Ob.Src.ref(sy, xr, yr) : Cd.Ref},
  +nax: Ex.NotAny(xr), +nay: Ex.NotAny(yr), +hcomp: Ex.Compat(xr, yr),
  +rbx: Ex.RefBound(xr, top), +rby: Ex.RefBound(yr, top),
  +rmx: Ex.RefMatch(xr, n, m, fp, xl, xh), +rmy: Ex.RefMatch(yr, n, m, fp, yl, yh),
  bt: Ob.Src.bind(sx, xl, xh, yl, yh, +axl => +axh =>
    Ob.Src.bind(sy, xl, xh, yl, yh, +ayl => +ayh =>
      Ob.OpTurn(op, axl, axh, ayl, ayh, rl, rh)))) ->
  Ex.GiveReadyExact(op, rx, ry, n, m, fp, top, rl, rh):
  %Equal.sym(Cd.Ref, rx, Ob.Src.ref(sx, xr, yr), ex) : Ex.GiveReadyExact(op, _, ry, n, m, fp, top, rl, rh)
  %Equal.sym(Cd.Ref, ry, Ob.Src.ref(sy, xr, yr), ey) : Ex.GiveReadyExact(op, Ob.Src.ref(sx, xr, yr), _, n, m, fp, top, rl, rh)
  +hc = src.compat(sx, sy, xr, yr, n, m, fp, xl, xh, yl, yh, hcomp, rmx, rmy)
  +bx = src.bound(sx, xr, yr, top, rbx, rby)
  +by = src.bound(sy, xr, yr, top, rbx, rby)
  +mx = src.match(sx, xr, yr, n, m, fp, xl, xh, yl, yh, rmx, rmy)
  +my = src.match(sy, xr, yr, n, m, fp, xl, xh, yl, yh, rmx, rmy)
  R => k =>
    k(Src.lo(sx, xl, yl))(Src.hi(sx, xh, yh))(Src.lo(sy, xl, yl))(Src.hi(sy, xh, yh))(hc)(bx)(by)(mx)(my)(+ws => +m2 => +x1 => +x2 => +y1 => +y2 => _ => vx => vy =>
      op.turn.to.give(op, x1, x2, y1, y2, rl, rh, m2,
        src.apply(sy, xr, yr, xl, xh, yl, yh, y1, y2, +ayl => +ayh => Ob.OpTurn(op, x1, x2, ayl, ayh, rl, rh), nax, nay, vy,
          src.apply(sx, xr, yr, xl, xh, yl, yh, x1, x2, +axl => +axh =>
            Ob.Src.bind(sy, xl, xh, yl, yh, +ayl => +ayh => Ob.OpTurn(op, axl, axh, ayl, ayh, rl, rh)), nax, nay, vx, bt))))

def CalcNoLocalZ(c: Cd.Calc) -> Data:
  match c:
    case Cd.Calc{_, _, _}:
      Unit
    case Cd.Calc.two{_, _, _, _, z}:
      Ex.RefNoLocal(z)

def prim.calc.no_local_z(p: Nt.Prim, +xr: Cd.Ref, +yr: Cd.Ref) -> CalcNoLocalZ(Cd.Prim.calc(p, xr, yr)):
  match p:
    case Nt.Prim.nat_add{}: Unit{}
    case Nt.Prim.nat_sub{}: Unit{}
    case Nt.Prim.nat_mul{}: Unit{}
    case Nt.Prim.nat_double{}: Unit{}
    case Nt.Prim.nat_pred{}: Unit{}
    case Nt.Prim.nat_div{}: Unit{}
    case Nt.Prim.nat_mod{}: Unit{}
    case Nt.Prim.u32_add{}: Unit{}
    case Nt.Prim.u32_sub{}: Unit{}
    case Nt.Prim.u32_mul{}: Unit{}
    case Nt.Prim.u32_div{}: Unit{}
    case Nt.Prim.u32_mod{}: Unit{}
    case Nt.Prim.u32_and{}: Unit{}
    case Nt.Prim.u32_or{}: Unit{}
    case Nt.Prim.u32_xor{}: Unit{}
    case Nt.Prim.u32_not{}: Unit{}
    case Nt.Prim.u32_inc{}: Unit{}
    case Nt.Prim.u32_shl{}: Unit{}
    case Nt.Prim.u32_shr{}: Unit{}
    case Nt.Prim.u32_shln{}: Unit{}
    case Nt.Prim.u32_shrn{}: Unit{}
    case Nt.Prim.u32_to_nat{}: Unit{}
    case Nt.Prim.u32_count{_}: Unit{}
    case Nt.Prim.u32_from_nat{}: Unit{}
    case Nt.Prim.u32_fit{_}: Unit{}
    case Nt.Prim.word_u32{_}: Unit{}
    case Nt.Prim.word_nat{_}: Unit{}
    case Nt.Prim.u32_word{}: Unit{}
    case Nt.Prim.word_tail{_}: Unit{}
    case Nt.Prim.f32{_}: Unit{}

def op.calc.no_local_z(o: Nt.Op, +xr: Cd.Ref, +yr: Cd.Ref) -> CalcNoLocalZ(Cd.Op.calc(o, xr, yr)):
  match o:
    case Nt.Op.q1{}: Unit{}
    case Nt.Op.succ{}: Unit{}
    case Nt.Op.cons{}: Unit{}
    case Nt.Op.snoc{}: Unit{}
    case Nt.Op.to_u32{}: Unit{}
    case Nt.Op.label{}: Unit{}
    case Nt.Op.build{}: Unit{}
    case Nt.Op.odd{}: Unit{}
    case Nt.Op.data{}: Unit{}
    case Nt.Op.prim{p}: prim.calc.no_local_z(p, xr, yr)
    case Nt.Op.move{}: Unit{}
    case Nt.Op.adr{}: Unit{}
    case Nt.Op.fwd{}: Unit{}
    case Nt.Op.size{}: Unit{}
    case Nt.Op.plus{}: Unit{}
    case Nt.Op.minus{}: Unit{}
    case Nt.Op.at{}: Unit{}
    case Nt.Op.span{}: Unit{}
    case Nt.Op.add{}: Unit{}
    case Nt.Op.sub{}: Unit{}
    case Nt.Op.half{}: Unit{}
    case Nt.Op.words{}: Unit{}
    case Nt.Op.slot{}: Unit{}
    case Nt.Op.left{}: Unit{}
    case Nt.Op.right{}: Unit{}
    case Nt.Op.from{}: Unit{}
    case Nt.Op.count{}: Unit{}
    case Nt.Op.arr{}: Unit{}
    case Nt.Op.num{}: Unit{}
    case Nt.Op.mul{}: Unit{}
    case Nt.Op.u32_of_num{}: Unit{}
    case Nt.Op.share{}: Unit{}
    case Nt.Op.keep{}: Unit{}
    case Nt.Op.own{}: Unit{}
    case Nt.Op.fresh{}: Unit{}

def calc.two.second(+p: Ma.Op, +rz: Cd.Ref, +sz: Ob.Src, +xr: Cd.Ref, +yr: Cd.Ref,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +tl: U32, +th: U32, +rl: U32, +rh: U32,
  +m2: Mm.Buffers, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +ez: {rz == Ob.Src.ref(sz, xr, yr) : Cd.Ref},
  +nax: Ex.NotAny(xr), +nay: Ex.NotAny(yr),
  +vx1: {x1 == tl : U32}, +vx2: {x2 == th : U32},
  vy: Ex.IsVal(rz, Src.lo(sz, xl, yl), Src.hi(sz, xh, yh), y1, y2),
  t2: Ob.Src.bind(sz, xl, xh, yl, yh, +azl => +azh => Ob.OpTurn(p, tl, th, azl, azh, rl, rh))) ->
  Ex.GiveTurn(p, x1, x2, y1, y2, rl, rh, m2):
  +vy2 : Ex.IsVal(Ob.Src.ref(sz, xr, yr), Src.lo(sz, xl, yl), Src.hi(sz, xh, yh), y1, y2) =
    (%ez : Ex.IsVal(_, Src.lo(sz, xl, yl), Src.hi(sz, xh, yh), y1, y2); vy)
  op.turn.to.give(p, x1, x2, y1, y2, rl, rh, m2,
    (%Equal.sym(U32, x1, tl, vx1) : Ob.OpTurn(p, _, x2, y1, y2, rl, rh);
     %Equal.sym(U32, x2, th, vx2) : Ob.OpTurn(p, tl, _, y1, y2, rl, rh);
     src.apply(sz, xr, yr, xl, xh, yl, yh, y1, y2, +azl => +azh => Ob.OpTurn(p, tl, th, azl, azh, rl, rh), nax, nay, vy2, t2)))

def calc.ok.ready(c: Cd.Calc, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat,
  +xr: Cd.Ref, +yr: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +w: Nt.Wd,
  +nlz: CalcNoLocalZ(c),
  +nax: Ex.NotAny(xr), +nay: Ex.NotAny(yr), +hcomp: Ex.Compat(xr, yr),
  +rbx: Ex.RefBound(xr, top), +rby: Ex.RefBound(yr, top),
  +rmx: Ex.RefMatch(xr, n, m, fp, xl, xh), +rmy: Ex.RefMatch(yr, n, m, fp, yl, yh),
  cok: Ob.CalcOk(c, n, xr, yr, xl, xh, yl, yh, w)) ->
  Ex.CalcReady(c, n, m, fp, top, w):
  match c nlz cok:
    case Cd.Calc{+op, +rx, +ry} _ cok0:
      (+sx, c1) = cok0
      (+sy, c2) = c1
      (+rl, c3) = c2
      (+rh, c4) = c3
      ((+ex, (+ey, rw)), bt) = c4
      R => k =>
        k(rl)(rh)(rw)(give.ready.of_srcs(op, rx, ry, sx, sy, xr, yr, n, m, fp, top, xl, xh, yl, yh, rl, rh, ex, ey, nax, nay, hcomp, rbx, rby, rmx, rmy, bt))
    case Cd.Calc.two{+op, +rx, +ry, +p, +rz} +nlz0 cok0:
      (+sx, c1) = cok0
      (+sy, c2) = c1
      (+sz, c3) = c2
      (+tl, c4) = c3
      (+th, c5) = c4
      (+rl, c6) = c5
      (+rh, c7) = c6
      ((+ex, (+ey, (+ez, rw))), (t1, t2)) = c7
      +rmz : Ex.RefMatch(rz, n, m, fp, Src.lo(sz, xl, yl), Src.hi(sz, xh, yh)) =
        (%Equal.sym(Cd.Ref, rz, Ob.Src.ref(sz, xr, yr), ez) : Ex.RefMatch(_, n, m, fp, Src.lo(sz, xl, yl), Src.hi(sz, xh, yh));
         src.match(sz, xr, yr, n, m, fp, xl, xh, yl, yh, rmx, rmy))
      gr1 = give.ready.of_srcs(op, rx, ry, sx, sy, xr, yr, n, m, fp, top, xl, xh, yl, yh, tl, th, ex, ey, nax, nay, hcomp, rbx, rby, rmx, rmy, t1)
      R => k =>
        k(tl)(th)(Src.lo(sz, xl, yl))(Src.hi(sz, xh, yh))(rl)(rh)(gr1)(nlz0)(rmz)(rw)(+m1 => +ws => +m2 => +x1 => +x2 => +y1 => +y2 => _ => _ => vx1 => vx2 => vy =>
          calc.two.second(p, rz, sz, xr, yr, xl, xh, yl, yh, tl, th, rl, rh, m2, x1, x2, y1, y2, ez, nax, nay, vx1, vx2, vy, t2))

# Deliverable 1: Concrete OpTurn1 witness from ops_op.bend
def op.turn1(+o: Nt.Op, +n: Re.Nums) -> Ex.OpTurn1(o, n):
  +xr => +yr => +xw => +yw => +w => +xl => +xh => +yl => +yh => +m => +fp => +top =>
    +hbool => +nax => +nay => +hcomp => +rbx => +rby => +rmx => +rmy => irx => iry => +erun =>
      calc.ok.ready(Cd.Op.calc(o, xr, yr), n, m, fp, top, xr, yr, xl, xh, yl, yh, w,
        op.calc.no_local_z(o, xr, yr), nax, nay, hcomp, rbx, rby, rmx, rmy,
        Op.op(o, n, xr, yr, xl, xh, yl, yh, xw, yw, w, bool.labels(n, hbool), irx, iry, erun))

# Section 3: TestVal1 bridge (tests.bend -> exp.bend StepsEval)
# -------------------------------------------------------------

def at.det(+m: Mm.Buffers, +b: U32, +i: U32, +x1: U32, +x2: U32,
  h1: F.At(m, b, i, x1), h2: F.At(m, b, i, x2)) -> {x1 == x2 : U32}:
  K.some.inj(U32, x1, x2,
    Equal.trans(Maybe<&2, U32>, Some{x1}, Me.Read(m, b, i), Some{x2},
      Equal.sym(Maybe<&2, U32>, Me.Read(m, b, i), Some{x1}, h1), h2))

def two.det(+m: Mm.Buffers, +b: U32, +i: U32, +l1: U32, +h1: U32, +l2: U32, +h2: U32,
  t1: O.Two(m, b, i, l1, h1), t2: O.Two(m, b, i, l2, h2)) -> K.P2({l1 == l2 : U32}, {h1 == h2 : U32}):
  (a1, b1) = t1
  (a2, b2) = t2
  (at.det(m, b, i, l1, l2, a1, a2), at.det(m, b, U32.add(i, 1), h1, h2, b1, b2))

def reg.to_nat(k: Nat, h: Li.Le(1n+k, 8n)) -> {U32.to_nat(U32.add(8, U32.from_nat(k))) == Nat.add(8n, k) : Nat}:
  match k h:
    case 0n _: {==}
    case 1n _: {==}
    case 2n _: {==}
    case 3n _: {==}
    case 4n _: {==}
    case 5n _: {==}
    case 6n _: {==}
    case 7n _: {==}
    case 8n++p hf: K.ff({U32.to_nat(U32.add(8, U32.from_nat(8n+p))) == Nat.add(8n, 8n+p) : Nat}, hf)

def Nat.drop8(n: Nat) -> Nat:
  match n:
    case 8n+p: p
    case _: 0n

def reg.idx.inj(+k1: Nat, +k2: Nat, +ridx: U32,
  h1: Li.Le(1n+k1, 8n), h2: Li.Le(1n+k2, 8n),
  e1: {ridx == U32.add(8, U32.from_nat(k1)) : U32},
  e2: {ridx == U32.add(8, U32.from_nat(k2)) : U32}) -> {k1 == k2 : Nat}:
  +eu : {U32.add(8, U32.from_nat(k1)) == U32.add(8, U32.from_nat(k2)) : U32} =
    Equal.trans(U32, U32.add(8, U32.from_nat(k1)), ridx, U32.add(8, U32.from_nat(k2)),
      Equal.sym(U32, ridx, U32.add(8, U32.from_nat(k1)), e1), e2)
  +en : {Nat.add(8n, k1) == Nat.add(8n, k2) : Nat} =
    Equal.trans(Nat, Nat.add(8n, k1), U32.to_nat(U32.add(8, U32.from_nat(k1))), Nat.add(8n, k2),
      Equal.sym(Nat, U32.to_nat(U32.add(8, U32.from_nat(k1))), Nat.add(8n, k1), reg.to_nat(k1, h1)),
      Equal.trans(Nat, U32.to_nat(U32.add(8, U32.from_nat(k1))), U32.to_nat(U32.add(8, U32.from_nat(k2))), Nat.add(8n, k2),
        Equal.cong(U32, Nat, u => U32.to_nat(u), U32.add(8, U32.from_nat(k1)), U32.add(8, U32.from_nat(k2)), eu),
        reg.to_nat(k2, h2)))
  Equal.cong(Nat, Nat, x => Nat.drop8(x), Nat.add(8n, k1), Nat.add(8n, k2), en)

def ref.match.det(r: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo1: U32, +hi1: U32, +lo2: U32, +hi2: U32,
  na: Ex.NotAny(r),
  rm1: Ex.RefMatch(r, n, m, fp, lo1, hi1),
  rm2: Ex.RefMatch(r, n, m, fp, lo2, hi2)) ->
  K.P2({lo1 == lo2 : U32}, {hi1 == hi2 : U32}):
  match r na rm1 rm2:
    case Cd.Ref.any{} e _ _:
      Empty.absurd(K.P2({lo1 == lo2 : U32}, {hi1 == hi2 : U32}), e)
    case Cd.Ref.local{+i} _ h1 h2:
      two.det(m, 0, St.At(Nat.add(i, fp)), lo1, hi1, lo2, hi2, h1, h2)
    case Cd.Ref.const{+wl, +wh} _ Tuple{el1, eh1} Tuple{el2, eh2}:
      (Equal.trans(U32, lo1, Re.Number(n, wl), lo2, el1, Equal.sym(U32, lo2, Re.Number(n, wl), el2)),
       Equal.trans(U32, hi1, Re.Number(n, wh), hi2, eh1, Equal.sym(U32, hi2, Re.Number(n, wh), eh2)))
    case Cd.Ref.cell{+j, +i} _ Tuple{+p1, Tuple{_, Tuple{ap1, ot1}}} Tuple{+p2, Tuple{_, Tuple{ap2, ot2}}}:
      +ep = at.det(m, 0, St.At(Nat.add(j, fp)), p1, p2, ap1, ap2)
      +ot2b : O.Two(m, 1, U32.add(O.Right(p1, 2n), O.Left(U32.from_nat(i), 1n)), lo2, hi2) =
        (%Equal.sym(U32, p1, p2, ep) : O.Two(m, 1, U32.add(O.Right(_, 2n), O.Left(U32.from_nat(i), 1n)), lo2, hi2); ot2)
      two.det(m, 1, U32.add(O.Right(p1, 2n), O.Left(U32.from_nat(i), 1n)), lo1, hi1, lo2, hi2, ot1, ot2b)
    case Cd.Ref.reg{+ridx} _ Tuple{+k1, Tuple{e1, Tuple{lt1, wh1}}} Tuple{+k2, Tuple{e2, Tuple{lt2, wh2}}}:
      +ek = reg.idx.inj(k1, k2, ridx, lt1, lt2, e1, e2)
      +wh2b : W.Holds(m, 0, St.At(Nat.add(k1, 8n)), lo2, hi2) =
        (%Equal.sym(Nat, k1, k2, ek) : W.Holds(m, 0, St.At(Nat.add(_, 8n)), lo2, hi2); wh2)
      two.det(m, 0, St.At(Nat.add(k1, 8n)), lo1, hi1, lo2, hi2, wh1, wh2b)

def ref.ok.x(xr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  nax: Ex.NotAny(xr), rmx: Ex.RefMatch(xr, n, m, fp, xl, xh)) ->
  K.P2({Ts.Ref.lo(n, xr, xl, yl, xr) == xl : U32}, {Ts.Ref.hi(n, xr, xh, yh, xr) == xh : U32}):
  match xr nax rmx:
    case Cd.Ref.any{} e _:
      Empty.absurd(K.P2({Ts.Ref.lo(n, Cd.Ref.any{}, xl, yl, Cd.Ref.any{}) == xl : U32}, {Ts.Ref.hi(n, Cd.Ref.any{}, xh, yh, Cd.Ref.any{}) == xh : U32}), e)
    case Cd.Ref.const{+wl, +wh} _ Tuple{el, eh}:
      (Equal.sym(U32, xl, Re.Number(n, wl), el), Equal.sym(U32, xh, Re.Number(n, wh), eh))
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

def ref.ok.y.nonconst(b: Bool, +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  eb: {Ts.Ref.is_eq(yr, xr) == b : Bool},
  nax: Ex.NotAny(xr), rmx: Ex.RefMatch(xr, n, m, fp, xl, xh), rmy: Ex.RefMatch(yr, n, m, fp, yl, yh)) ->
  K.P2({Bool.pick(U32, Ts.Ref.is_eq(yr, xr), xl, yl) == yl : U32}, {Bool.pick(U32, Ts.Ref.is_eq(yr, xr), xh, yh) == yh : U32}):
  match b eb:
    case False{} +ef:
      ((%Equal.sym(Bool, Ts.Ref.is_eq(yr, xr), False{}, ef) : {Bool.pick(U32, _, xl, yl) == yl : U32}; {==}),
       (%Equal.sym(Bool, Ts.Ref.is_eq(yr, xr), False{}, ef) : {Bool.pick(U32, _, xh, yh) == yh : U32}; {==}))
    case True{} +et:
      +eyx = Ts.ref.eq.of(yr, xr, et)
      +rmy2 : Ex.RefMatch(xr, n, m, fp, yl, yh) = (%eyx : Ex.RefMatch(_, n, m, fp, yl, yh); rmy)
      +det = ref.match.det(xr, n, m, fp, xl, xh, yl, yh, nax, rmx, rmy2)
      ((%Equal.sym(Bool, Ts.Ref.is_eq(yr, xr), True{}, et) : {Bool.pick(U32, _, xl, yl) == yl : U32}; K.p2.fst({xl == yl : U32}, {xh == yh : U32}, det)),
       (%Equal.sym(Bool, Ts.Ref.is_eq(yr, xr), True{}, et) : {Bool.pick(U32, _, xh, yh) == yh : U32}; K.p2.snd({xl == yl : U32}, {xh == yh : U32}, det)))

def ref.ok.y(+xr: Cd.Ref, yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  nax: Ex.NotAny(xr), nay: Ex.NotAny(yr),
  rmx: Ex.RefMatch(xr, n, m, fp, xl, xh), rmy: Ex.RefMatch(yr, n, m, fp, yl, yh)) ->
  K.P2({Ts.Ref.lo(n, xr, xl, yl, yr) == yl : U32}, {Ts.Ref.hi(n, xr, xh, yh, yr) == yh : U32}):
  match yr nay rmy:
    case Cd.Ref.any{} e _:
      Empty.absurd(K.P2({Ts.Ref.lo(n, xr, xl, yl, Cd.Ref.any{}) == yl : U32}, {Ts.Ref.hi(n, xr, xh, yh, Cd.Ref.any{}) == yh : U32}), e)
    case Cd.Ref.const{+wl, +wh} _ Tuple{el, eh}:
      (Equal.sym(U32, yl, Re.Number(n, wl), el), Equal.sym(U32, yh, Re.Number(n, wh), eh))
    case Cd.Ref.local{+i} _ rmy0:
      ref.ok.y.nonconst(Ts.Ref.is_eq(Cd.Ref.local{i}, xr), xr, Cd.Ref.local{i}, n, m, fp, xl, xh, yl, yh, {==}, nax, rmx, rmy0)
    case Cd.Ref.cell{+j, +i} _ rmy0:
      ref.ok.y.nonconst(Ts.Ref.is_eq(Cd.Ref.cell{j, i}, xr), xr, Cd.Ref.cell{j, i}, n, m, fp, xl, xh, yl, yh, {==}, nax, rmx, rmy0)
    case Cd.Ref.reg{+i} _ rmy0:
      ref.ok.y.nonconst(Ts.Ref.is_eq(Cd.Ref.reg{i}, xr), xr, Cd.Ref.reg{i}, n, m, fp, xl, xh, yl, yh, {==}, nax, rmx, rmy0)

def ref.ok.of(+xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +nax: Ex.NotAny(xr), +nay: Ex.NotAny(yr),
  +rmx: Ex.RefMatch(xr, n, m, fp, xl, xh), +rmy: Ex.RefMatch(yr, n, m, fp, yl, yh)) ->
  Ts.RefOk(n, xr, yr, xl, xh, yl, yh):
  +px = ref.ok.x(xr, n, m, fp, xl, xh, yl, yh, nax, rmx)
  +py = ref.ok.y(xr, yr, n, m, fp, xl, xh, yl, yh, nax, nay, rmx, rmy)
  (K.p2.fst({Ts.Ref.lo(n, xr, xl, yl, xr) == xl : U32}, {Ts.Ref.hi(n, xr, xh, yh, xr) == xh : U32}, px),
   (K.p2.snd({Ts.Ref.lo(n, xr, xl, yl, xr) == xl : U32}, {Ts.Ref.hi(n, xr, xh, yh, xr) == xh : U32}, px),
    (K.p2.fst({Ts.Ref.lo(n, xr, xl, yl, yr) == yl : U32}, {Ts.Ref.hi(n, xr, xh, yh, yr) == yh : U32}, py),
     K.p2.snd({Ts.Ref.lo(n, xr, xl, yl, yr) == yl : U32}, {Ts.Ref.hi(n, xr, xh, yh, yr) == yh : U32}, py))))

def test.ok.of(o: Nt.Test, +n: Re.Nums, hok: Ex.TestOk(o, n), hv: {Nt.Test.is_valid(o) == True{} : Bool}) -> Ts.TestOk(n, o):
  match o hok hv:
    case Nt.Test.ctor{_} hl _: hl
    case Nt.Test.exact{_, _} hl _: hl
    case Nt.Test.lab{_} hl _: hl
    case Nt.Test.num{Nt.Num.word{_}} _ hle: hle
    case Nt.Test.num{Nt.Num.nat{}} _ _: Unit{}
    case Nt.Test.num{Nt.Num.u32{}} _ _: Unit{}
    case Nt.Test.eq{} _ _: Unit{}
    case Nt.Test.lt{} _ _: Unit{}
    case Nt.Test.is_ctor{} _ _: Unit{}
    case Nt.Test.count{_, _} _ _: Unit{}
    case Nt.Test.is_pair{} _ _: Unit{}
    case Nt.Test.pair{_} _ _: Unit{}
    case Nt.Test.live{} _ _: Unit{}
    case Nt.Test.fun{} _ _: Unit{}
    case Nt.Test.exp{} _ _: Unit{}
    case Nt.Test.is_lab{} _ _: Unit{}
    case Nt.Test.same{} _ _: Unit{}
    case Nt.Test.rfl{} _ _: Unit{}
    case Nt.Test.nil{} _ _: Unit{}
    case Nt.Test.con{} _ _: Unit{}
    case Nt.Test.none{} _ _: Unit{}
    case Nt.Test.small{} _ _: Unit{}
    case Nt.Test.bits{} _ _: Unit{}
    case Nt.Test.rel{_} _ _: Unit{}
    case Nt.Test.ptr{} _ _: Unit{}
    case Nt.Test.data{} _ _: Unit{}
    case Nt.Test.fwd{} _ _: Unit{}
    case Nt.Test.arr{} _ _: Unit{}
    case Nt.Test.unique{} _ _: Unit{}

# Structural characterization of step operands and test opcodes in Cd.Test.steps
type RefTag is Data:
  RefTag.x{}
  RefTag.y{}
  RefTag.k{wl: Cd.Word32, wh: Cd.Word32}

def RefTag.ref(t: RefTag, xr: Cd.Ref, yr: Cd.Ref) -> Cd.Ref:
  match t:
    case RefTag.x{}: xr
    case RefTag.y{}: yr
    case RefTag.k{wl, wh}: Cd.Ref.const{wl, wh}

def StepGood(st: Cd.Step, +xr: Cd.Ref, +yr: Cd.Ref) -> Data:
  match st:
    case Cd.Step.need{o, a, b}:
      Sigma<&2, &2, Ex.TestOp, to => Sigma<&2, &2, RefTag, ta => Sigma<&2, &2, RefTag, tb =>
        K.P2({o == Ex.TestOp.op(to) : Ma.Op},
          K.P2({a == RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == RefTag.ref(tb, xr, yr) : Cd.Ref}))>>>
    case Cd.Step.hit{o, a, b}:
      Sigma<&2, &2, Ex.BaseTest, bt => Sigma<&2, &2, RefTag, ta => Sigma<&2, &2, RefTag, tb =>
        K.P2({o == Ex.BaseTest.op(bt) : Ma.Op},
          K.P2({a == RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == RefTag.ref(tb, xr, yr) : Cd.Ref}))>>>

def StepsGood(ss: List<&2, Cd.Step>, +xr: Cd.Ref, +yr: Cd.Ref) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{st, rest}:
      K.P2(StepGood(st, xr, yr), StepsGood(rest, xr, yr))

def base.test.val(bt: Ex.BaseTest, +x1: U32, +x2: U32, +y1: U32, +y2: U32) ->
  {Ex.BaseTest.eval(bt, x1, x2, y1, y2) == Ts.TestVal(Ex.BaseTest.op(bt), x1, x2, y1, y2) : Bool}:
  match bt:
    case Ex.BaseTest.eq{}: {==}
    case Ex.BaseTest.lt{}: {==}
    case Ex.BaseTest.kind{}: {==}
    case Ex.BaseTest.high{}: {==}
    case Ex.BaseTest.low{}: {==}
    case Ex.BaseTest.near{}: {==}

def test.op.val(to: Ex.TestOp, +x1: U32, +x2: U32, +y1: U32, +y2: U32) ->
  {Ex.TestOp.eval(to, x1, x2, y1, y2) == Ts.TestVal(Ex.TestOp.op(to), x1, x2, y1, y2) : Bool}:
  match to:
    case Ex.TestOp{bt, False{}}:
      base.test.val(bt, x1, x2, y1, y2)
    case Ex.TestOp{+bt, True{}}:
      Equal.cong(Bool, Bool, b => Bool.not(b), Ex.BaseTest.eval(bt, x1, x2, y1, y2), Ts.TestVal(Ex.BaseTest.op(bt), x1, x2, y1, y2),
        base.test.val(bt, x1, x2, y1, y2))

def reftag.not_any(t: RefTag, +xr: Cd.Ref, +yr: Cd.Ref, nax: Ex.NotAny(xr), nay: Ex.NotAny(yr)) ->
  Ex.NotAny(RefTag.ref(t, xr, yr)):
  match t:
    case RefTag.x{}: nax
    case RefTag.y{}: nay
    case RefTag.k{_, _}: Unit{}

def reftag.bound(t: RefTag, +xr: Cd.Ref, +yr: Cd.Ref, +top: Nat, rbx: Ex.RefBound(xr, top), rby: Ex.RefBound(yr, top)) ->
  Ex.RefBound(RefTag.ref(t, xr, yr), top):
  match t:
    case RefTag.x{}: rbx
    case RefTag.y{}: rby
    case RefTag.k{_, _}: Unit{}

def reftag.match(t: RefTag, +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  hr: Ts.RefOk(n, xr, yr, xl, xh, yl, yh),
  rmx: Ex.RefMatch(xr, n, m, fp, xl, xh), rmy: Ex.RefMatch(yr, n, m, fp, yl, yh)) ->
  Ex.RefMatch(RefTag.ref(t, xr, yr), n, m, fp, Ts.Ref.lo(n, xr, xl, yl, RefTag.ref(t, xr, yr)), Ts.Ref.hi(n, xr, xh, yh, RefTag.ref(t, xr, yr))):
  match t hr:
    case RefTag.x{} Tuple{exl, Tuple{exh, _}}:
      %Equal.sym(U32, Ts.Ref.lo(n, xr, xl, yl, xr), xl, exl) : Ex.RefMatch(xr, n, m, fp, _, Ts.Ref.hi(n, xr, xh, yh, xr))
      %Equal.sym(U32, Ts.Ref.hi(n, xr, xh, yh, xr), xh, exh) : Ex.RefMatch(xr, n, m, fp, xl, _)
      rmx
    case RefTag.y{} Tuple{_, Tuple{_, Tuple{eyl, eyh}}}:
      %Equal.sym(U32, Ts.Ref.lo(n, xr, xl, yl, yr), yl, eyl) : Ex.RefMatch(yr, n, m, fp, _, Ts.Ref.hi(n, xr, xh, yh, yr))
      %Equal.sym(U32, Ts.Ref.hi(n, xr, xh, yh, yr), yh, eyh) : Ex.RefMatch(yr, n, m, fp, yl, _)
      rmy
    case RefTag.k{_, _} _:
      ({==}, {==})

def reftag.compat(ta: RefTag, tb: RefTag, +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  hcomp: Ex.Compat(xr, yr), rmx: Ex.RefMatch(xr, n, m, fp, xl, xh), rmy: Ex.RefMatch(yr, n, m, fp, yl, yh)) ->
  Ex.Compat(RefTag.ref(ta, xr, yr), RefTag.ref(tb, xr, yr)):
  match ta tb:
    case RefTag.x{} RefTag.x{}: compat.self(xr, n, m, fp, xl, xh, rmx)
    case RefTag.x{} RefTag.y{}: hcomp
    case RefTag.x{} RefTag.k{+wl, +wh}: Ex.compat.const.r(xr, wl, wh, n, m, fp, xl, xh, rmx)
    case RefTag.y{} RefTag.x{}: compat.sym(xr, yr, hcomp)
    case RefTag.y{} RefTag.y{}: compat.self(yr, n, m, fp, yl, yh, rmy)
    case RefTag.y{} RefTag.k{+wl, +wh}: Ex.compat.const.r(yr, wl, wh, n, m, fp, yl, yh, rmy)
    case RefTag.k{+wl, +wh} RefTag.x{}: compat.const.l(wl, wh, xr, n, m, fp, xl, xh, rmx)
    case RefTag.k{+wl, +wh} RefTag.y{}: compat.const.l(wl, wh, yr, n, m, fp, yl, yh, rmy)
    case RefTag.k{_, _} RefTag.k{_, _}: Unit{}

def step.need.ready(+o: Ma.Op, +a: Cd.Ref, +b: Cd.Ref, +xr: Cd.Ref, +yr: Cd.Ref,
  +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +nax: Ex.NotAny(xr), +nay: Ex.NotAny(yr), +hcomp: Ex.Compat(xr, yr),
  +rbx: Ex.RefBound(xr, top), +rby: Ex.RefBound(yr, top),
  +hr: Ts.RefOk(n, xr, yr, xl, xh, yl, yh),
  +rmx: Ex.RefMatch(xr, n, m, fp, xl, xh), +rmy: Ex.RefMatch(yr, n, m, fp, yl, yh),
  hg: StepGood(Cd.Step.need{o, a, b}, xr, yr)) ->
  Ex.StepReady(Cd.Step.need{o, a, b}, n, m, fp, top,
    Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b))):
  (+to, hg1) = hg
  (+ta, hg2) = hg1
  (+tb, +hg3) = hg2
  +eo = K.p2.fst({o == Ex.TestOp.op(to) : Ma.Op}, K.P2({a == RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == RefTag.ref(tb, xr, yr) : Cd.Ref}), hg3)
  +hg4 = K.p2.snd({o == Ex.TestOp.op(to) : Ma.Op}, K.P2({a == RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == RefTag.ref(tb, xr, yr) : Cd.Ref}), hg3)
  +ea = K.p2.fst({a == RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == RefTag.ref(tb, xr, yr) : Cd.Ref}, hg4)
  +eb = K.p2.snd({a == RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == RefTag.ref(tb, xr, yr) : Cd.Ref}, hg4)
  +a1 = Ts.Ref.lo(n, xr, xl, yl, a)
  +a2 = Ts.Ref.hi(n, xr, xh, yh, a)
  +b1 = Ts.Ref.lo(n, xr, xl, yl, b)
  +b2 = Ts.Ref.hi(n, xr, xh, yh, b)
  +hev : {Ex.TestOp.eval(to, a1, a2, b1, b2) == Ts.TestVal(o, a1, a2, b1, b2) : Bool} =
    (%Equal.sym(Ma.Op, o, Ex.TestOp.op(to), eo) : {Ex.TestOp.eval(to, a1, a2, b1, b2) == Ts.TestVal(_, a1, a2, b1, b2) : Bool};
     test.op.val(to, a1, a2, b1, b2))
  +naa : Ex.NotAny(a) = (%Equal.sym(Cd.Ref, a, RefTag.ref(ta, xr, yr), ea) : Ex.NotAny(_); reftag.not_any(ta, xr, yr, nax, nay))
  +nab : Ex.NotAny(b) = (%Equal.sym(Cd.Ref, b, RefTag.ref(tb, xr, yr), eb) : Ex.NotAny(_); reftag.not_any(tb, xr, yr, nax, nay))
  +hc : Ex.Compat(a, b) =
    (%Equal.sym(Cd.Ref, a, RefTag.ref(ta, xr, yr), ea) : Ex.Compat(_, b);
     %Equal.sym(Cd.Ref, b, RefTag.ref(tb, xr, yr), eb) : Ex.Compat(RefTag.ref(ta, xr, yr), _);
     reftag.compat(ta, tb, xr, yr, n, m, fp, xl, xh, yl, yh, hcomp, rmx, rmy))
  +rba : Ex.RefBound(a, top) = (%Equal.sym(Cd.Ref, a, RefTag.ref(ta, xr, yr), ea) : Ex.RefBound(_, top); reftag.bound(ta, xr, yr, top, rbx, rby))
  +rbb : Ex.RefBound(b, top) = (%Equal.sym(Cd.Ref, b, RefTag.ref(tb, xr, yr), eb) : Ex.RefBound(_, top); reftag.bound(tb, xr, yr, top, rbx, rby))
  +rma : Ex.RefMatch(a, n, m, fp, a1, a2) =
    (%Equal.sym(Cd.Ref, a, RefTag.ref(ta, xr, yr), ea) : Ex.RefMatch(_, n, m, fp, Ts.Ref.lo(n, xr, xl, yl, _), Ts.Ref.hi(n, xr, xh, yh, _));
     reftag.match(ta, xr, yr, n, m, fp, xl, xh, yl, yh, hr, rmx, rmy))
  +rmb : Ex.RefMatch(b, n, m, fp, b1, b2) =
    (%Equal.sym(Cd.Ref, b, RefTag.ref(tb, xr, yr), eb) : Ex.RefMatch(_, n, m, fp, Ts.Ref.lo(n, xr, xl, yl, _), Ts.Ref.hi(n, xr, xh, yh, _));
     reftag.match(tb, xr, yr, n, m, fp, xl, xh, yl, yh, hr, rmx, rmy))
  (to, (a1, (a2, (b1, (b2, (eo, (hev, (naa, (nab, (hc, (rba, (rbb, (rma, rmb)))))))))))))

def step.hit.ready(+o: Ma.Op, +a: Cd.Ref, +b: Cd.Ref, +xr: Cd.Ref, +yr: Cd.Ref,
  +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +nax: Ex.NotAny(xr), +nay: Ex.NotAny(yr), +hcomp: Ex.Compat(xr, yr),
  +rbx: Ex.RefBound(xr, top), +rby: Ex.RefBound(yr, top),
  +hr: Ts.RefOk(n, xr, yr, xl, xh, yl, yh),
  +rmx: Ex.RefMatch(xr, n, m, fp, xl, xh), +rmy: Ex.RefMatch(yr, n, m, fp, yl, yh),
  hg: StepGood(Cd.Step.hit{o, a, b}, xr, yr)) ->
  Ex.StepReady(Cd.Step.hit{o, a, b}, n, m, fp, top,
    Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b))):
  (+bt, hg1) = hg
  (+ta, hg2) = hg1
  (+tb, +hg3) = hg2
  +eo = K.p2.fst({o == Ex.BaseTest.op(bt) : Ma.Op}, K.P2({a == RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == RefTag.ref(tb, xr, yr) : Cd.Ref}), hg3)
  +hg4 = K.p2.snd({o == Ex.BaseTest.op(bt) : Ma.Op}, K.P2({a == RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == RefTag.ref(tb, xr, yr) : Cd.Ref}), hg3)
  +ea = K.p2.fst({a == RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == RefTag.ref(tb, xr, yr) : Cd.Ref}, hg4)
  +eb = K.p2.snd({a == RefTag.ref(ta, xr, yr) : Cd.Ref}, {b == RefTag.ref(tb, xr, yr) : Cd.Ref}, hg4)
  +a1 = Ts.Ref.lo(n, xr, xl, yl, a)
  +a2 = Ts.Ref.hi(n, xr, xh, yh, a)
  +b1 = Ts.Ref.lo(n, xr, xl, yl, b)
  +b2 = Ts.Ref.hi(n, xr, xh, yh, b)
  +hev : {Ex.BaseTest.eval(bt, a1, a2, b1, b2) == Ts.TestVal(o, a1, a2, b1, b2) : Bool} =
    (%Equal.sym(Ma.Op, o, Ex.BaseTest.op(bt), eo) : {Ex.BaseTest.eval(bt, a1, a2, b1, b2) == Ts.TestVal(_, a1, a2, b1, b2) : Bool};
     base.test.val(bt, a1, a2, b1, b2))
  +naa : Ex.NotAny(a) = (%Equal.sym(Cd.Ref, a, RefTag.ref(ta, xr, yr), ea) : Ex.NotAny(_); reftag.not_any(ta, xr, yr, nax, nay))
  +nab : Ex.NotAny(b) = (%Equal.sym(Cd.Ref, b, RefTag.ref(tb, xr, yr), eb) : Ex.NotAny(_); reftag.not_any(tb, xr, yr, nax, nay))
  +hc : Ex.Compat(a, b) =
    (%Equal.sym(Cd.Ref, a, RefTag.ref(ta, xr, yr), ea) : Ex.Compat(_, b);
     %Equal.sym(Cd.Ref, b, RefTag.ref(tb, xr, yr), eb) : Ex.Compat(RefTag.ref(ta, xr, yr), _);
     reftag.compat(ta, tb, xr, yr, n, m, fp, xl, xh, yl, yh, hcomp, rmx, rmy))
  +rba : Ex.RefBound(a, top) = (%Equal.sym(Cd.Ref, a, RefTag.ref(ta, xr, yr), ea) : Ex.RefBound(_, top); reftag.bound(ta, xr, yr, top, rbx, rby))
  +rbb : Ex.RefBound(b, top) = (%Equal.sym(Cd.Ref, b, RefTag.ref(tb, xr, yr), eb) : Ex.RefBound(_, top); reftag.bound(tb, xr, yr, top, rbx, rby))
  +rma : Ex.RefMatch(a, n, m, fp, a1, a2) =
    (%Equal.sym(Cd.Ref, a, RefTag.ref(ta, xr, yr), ea) : Ex.RefMatch(_, n, m, fp, Ts.Ref.lo(n, xr, xl, yl, _), Ts.Ref.hi(n, xr, xh, yh, _));
     reftag.match(ta, xr, yr, n, m, fp, xl, xh, yl, yh, hr, rmx, rmy))
  +rmb : Ex.RefMatch(b, n, m, fp, b1, b2) =
    (%Equal.sym(Cd.Ref, b, RefTag.ref(tb, xr, yr), eb) : Ex.RefMatch(_, n, m, fp, Ts.Ref.lo(n, xr, xl, yl, _), Ts.Ref.hi(n, xr, xh, yh, _));
     reftag.match(tb, xr, yr, n, m, fp, xl, xh, yl, yh, hr, rmx, rmy))
  (bt, (a1, (a2, (b1, (b2, (eo, (hev, (naa, (nab, (hc, (rba, (rbb, (rma, rmb)))))))))))))

def steps.eval.need.branch(bv: Bool, +o: Ma.Op, +a: Cd.Ref, +b: Cd.Ref, +rest: List<&2, Cd.Step>,
  +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +res: Bool,
  eb: {Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b)) == bv : Bool},
  hrd: Ex.StepReady(Cd.Step.need{o, a, b}, n, m, fp, top, Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b))),
  hres: {Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b)) && Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool},
  rec: {Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool} -> Ex.StepsEval(rest, n, m, fp, top, res)) ->
  Ex.StepsEval(Con{Cd.Step.need{o, a, b}, rest}, n, m, fp, top, res):
  match bv eb:
    case True{} +et:
      +hrd2 : Ex.StepReady(Cd.Step.need{o, a, b}, n, m, fp, top, True{}) =
        (%et : Ex.StepReady(Cd.Step.need{o, a, b}, n, m, fp, top, _); hrd)
      +hrest : {Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool} =
        (%et : {_ && Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool}; hres)
      (True{}, (hrd2, rec(hrest)))
    case False{} +ef:
      +hrd2 : Ex.StepReady(Cd.Step.need{o, a, b}, n, m, fp, top, False{}) =
        (%ef : Ex.StepReady(Cd.Step.need{o, a, b}, n, m, fp, top, _); hrd)
      +hfalse : {False{} == res : Bool} =
        (%ef : {_ && Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool}; hres)
      (False{}, (hrd2, Equal.sym(Bool, False{}, res, hfalse)))

def steps.eval.hit.branch(bv: Bool, +o: Ma.Op, +a: Cd.Ref, +b: Cd.Ref, +rest: List<&2, Cd.Step>,
  +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +res: Bool,
  eb: {Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b)) == bv : Bool},
  hrd: Ex.StepReady(Cd.Step.hit{o, a, b}, n, m, fp, top, Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b))),
  hres: {Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b)) || Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool},
  rec: {Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool} -> Ex.StepsEval(rest, n, m, fp, top, res)) ->
  Ex.StepsEval(Con{Cd.Step.hit{o, a, b}, rest}, n, m, fp, top, res):
  match bv eb:
    case True{} +et:
      +hrd2 : Ex.StepReady(Cd.Step.hit{o, a, b}, n, m, fp, top, True{}) =
        (%et : Ex.StepReady(Cd.Step.hit{o, a, b}, n, m, fp, top, _); hrd)
      +htrue : {True{} == res : Bool} =
        (%et : {_ || Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool}; hres)
      (True{}, (hrd2, Equal.sym(Bool, True{}, res, htrue)))
    case False{} +ef:
      +hrd2 : Ex.StepReady(Cd.Step.hit{o, a, b}, n, m, fp, top, False{}) =
        (%ef : Ex.StepReady(Cd.Step.hit{o, a, b}, n, m, fp, top, _); hrd)
      +hrest : {Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool} =
        (%ef : {_ || Ts.StepsResult(n, xr, xl, xh, yl, yh, rest) == res : Bool}; hres)
      (False{}, (hrd2, rec(hrest)))

def steps.result.eval(ss: List<&2, Cd.Step>, +xr: Cd.Ref, +yr: Cd.Ref,
  +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +res: Bool,
  +nax: Ex.NotAny(xr), +nay: Ex.NotAny(yr), +hcomp: Ex.Compat(xr, yr),
  +rbx: Ex.RefBound(xr, top), +rby: Ex.RefBound(yr, top),
  +hr: Ts.RefOk(n, xr, yr, xl, xh, yl, yh),
  +rmx: Ex.RefMatch(xr, n, m, fp, xl, xh), +rmy: Ex.RefMatch(yr, n, m, fp, yl, yh),
  hg: StepsGood(ss, xr, yr),
  hres: {Ts.StepsResult(n, xr, xl, xh, yl, yh, ss) == res : Bool}) ->
  Ex.StepsEval(ss, n, m, fp, top, res):
  match ss hg hres:
    case Nil{} _ h0:
      Equal.sym(Bool, True{}, res, h0)
    case Con{Cd.Step.need{+o, +a, +b}, +rest} Tuple{hg0, hgr} h0:
      steps.eval.need.branch(Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b)),
        o, a, b, rest, xr, yr, n, m, fp, top, xl, xh, yl, yh, res, {==},
        step.need.ready(o, a, b, xr, yr, n, m, fp, top, xl, xh, yl, yh, nax, nay, hcomp, rbx, rby, hr, rmx, rmy, hg0),
        h0, hrest => steps.result.eval(rest, xr, yr, n, m, fp, top, xl, xh, yl, yh, res, nax, nay, hcomp, rbx, rby, hr, rmx, rmy, hgr, hrest))
    case Con{Cd.Step.hit{+o, +a, +b}, +rest} Tuple{hg0, hgr} h0:
      steps.eval.hit.branch(Ts.TestVal(o, Ts.Ref.lo(n, xr, xl, yl, a), Ts.Ref.hi(n, xr, xh, yh, a), Ts.Ref.lo(n, xr, xl, yl, b), Ts.Ref.hi(n, xr, xh, yh, b)),
        o, a, b, rest, xr, yr, n, m, fp, top, xl, xh, yl, yh, res, {==},
        step.hit.ready(o, a, b, xr, yr, n, m, fp, top, xl, xh, yl, yh, nax, nay, hcomp, rbx, rby, hr, rmx, rmy, hg0),
        h0, hrest => steps.result.eval(rest, xr, yr, n, m, fp, top, xl, xh, yl, yh, res, nax, nay, hcomp, rbx, rby, hr, rmx, rmy, hgr, hrest))

# StepsGood for all Cd.Test.steps combinators
def steps.good.append(xs: List<&2, Cd.Step>, +ys: List<&2, Cd.Step>, +xr: Cd.Ref, +yr: Cd.Ref,
  hx: StepsGood(xs, xr, yr), hy: StepsGood(ys, xr, yr)) -> StepsGood(List.append(&2, Cd.Step, xs, ys), xr, yr):
  match xs hx:
    case Nil{} _: hy
    case Con{_, +rest} Tuple{h0, hr}: (h0, steps.good.append(rest, ys, xr, yr, hr, hy))

def steps.good.pick(b: Bool, +xs: List<&2, Cd.Step>, +ys: List<&2, Cd.Step>, +xr: Cd.Ref, +yr: Cd.Ref,
  hx: StepsGood(xs, xr, yr), hy: StepsGood(ys, xr, yr)) -> StepsGood(Bool.pick(List<&2, Cd.Step>, b, xs, ys), xr, yr):
  match b:
    case True{}: hx
    case False{}: hy

def step.good.pick(b: Bool, +s1: Cd.Step, +s2: Cd.Step, +xr: Cd.Ref, +yr: Cd.Ref,
  h1: StepGood(s1, xr, yr), h2: StepGood(s2, xr, yr)) -> StepGood(Bool.pick(Cd.Step, b, s1, s2), xr, yr):
  match b:
    case True{}: h1
    case False{}: h2

def steps.good.special(s: Nt.Special, +xr: Cd.Ref, +yr: Cd.Ref) -> StepsGood(Cd.Special.is(s, xr), xr, yr):
  match s:
    case Nt.Special.zero{}:
      ((Ex.BaseTest.eq{}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{0}, Cd.Word32.k{Wo.High(16, 16)}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Special.succ{}:
      ((Ex.BaseTest.near{}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{1}, Cd.Word32.k{Wo.High(16, 16)}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Special.wnil{}:
      ((Ex.BaseTest.kind{}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{18}, Cd.Word32.k{1}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Special.wcon{}:
      ((Ex.BaseTest.kind{}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{19}, Cd.Word32.k{32}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Special.u32{}:
      ((Ex.BaseTest.kind{}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{17}, Cd.Word32.k{1}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Special.none{}:
      Unit{}

def steps.good.count(m: Nat, +xr: Cd.Ref, +yr: Cd.Ref) -> StepsGood(Cd.Count.is(m, xr), xr, yr):
  match m:
    case 0n:
      ((Ex.TestOp{Ex.BaseTest.high{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{63}, Cd.Word32.k{16}}, ({==}, ({==}, {==}))))), Unit{})
    case 1n++p:
      steps.good.pick(Nat.is_lt(p, 15n),
        [Cd.Step.need{Ma.Op.high{}, xr, Cd.Const(47, U32.or(32, U32.from_nat(1n+p)))}],
        Cd.Never(xr), xr, yr,
        ((Ex.TestOp{Ex.BaseTest.high{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{47}, Cd.Word32.k{U32.or(32, U32.from_nat(1n+p))}}, ({==}, ({==}, {==}))))), Unit{}),
        ((Ex.TestOp{Ex.BaseTest.lt{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{0}, Cd.Word32.k{0}}, ({==}, ({==}, {==}))))), Unit{}))

def steps.good.fields.sp(+s0: Nt.Special, +m: Nat, +xr: Cd.Ref, +yr: Cd.Ref) ->
  StepsGood(Con{Bool.pick(Cd.Step, Nat.is_eq(Cd.Special.count(s0), m), Cd.Step.hit{Ma.Op.kind{}, xr, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, xr, Cd.Packed()}), Cd.Count.is(m, xr)}, xr, yr):
  (step.good.pick(Nat.is_eq(Cd.Special.count(s0), m),
     Cd.Step.hit{Ma.Op.kind{}, xr, Cd.Packed()},
     Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, xr, Cd.Packed()}, xr, yr,
     (Ex.BaseTest.kind{}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{0}, Cd.Word32.k{64}}, ({==}, ({==}, {==}))))),
     (Ex.TestOp{Ex.BaseTest.kind{}, True{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{0}, Cd.Word32.k{64}}, ({==}, ({==}, {==})))))),
   steps.good.count(m, xr, yr))

def steps.good.fields(s: Nt.Special, +m: Nat, +xr: Cd.Ref, +yr: Cd.Ref) -> StepsGood(Cd.Fields.is(s, m, xr), xr, yr):
  match s:
    case Nt.Special.none{}: steps.good.count(m, xr, yr)
    case Nt.Special.zero{}: steps.good.fields.sp(Nt.Special.zero{}, m, xr, yr)
    case Nt.Special.succ{}: steps.good.fields.sp(Nt.Special.succ{}, m, xr, yr)
    case Nt.Special.wnil{}: steps.good.fields.sp(Nt.Special.wnil{}, m, xr, yr)
    case Nt.Special.wcon{}: steps.good.fields.sp(Nt.Special.wcon{}, m, xr, yr)
    case Nt.Special.u32{}: steps.good.fields.sp(Nt.Special.u32{}, m, xr, yr)

def steps.good.cell(m: Nat, +k: Re.Bs(), +xr: Cd.Ref, +yr: Cd.Ref) -> StepsGood(Cd.Cell.is(m, k, xr), xr, yr):
  match m:
    case 0n:
      ((Ex.TestOp{Ex.BaseTest.eq{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{0}, Cd.Word32.high{k, 16}}, ({==}, ({==}, {==}))))), Unit{})
    case 1n++p:
      steps.good.pick(Nat.is_lt(p, 15n),
        [Cd.Step.need{Ma.Op.high{}, xr, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}}}],
        Cd.Never(xr), xr, yr,
        ((Ex.TestOp{Ex.BaseTest.high{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{4294967215}, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}}, ({==}, ({==}, {==}))))), Unit{}),
        ((Ex.TestOp{Ex.BaseTest.lt{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{0}, Cd.Word32.k{0}}, ({==}, ({==}, {==}))))), Unit{}))

def steps.good.rel(r: Nt.Rel, +xr: Cd.Ref, +yr: Cd.Ref) -> StepsGood(Cd.Rel.steps(r, xr, yr), xr, yr):
  match r:
    case Nt.Rel.eq{}:
      ((Ex.TestOp{Ex.BaseTest.eq{}, False{}}, (RefTag.x{}, (RefTag.y{}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Rel.lt{}:
      ((Ex.TestOp{Ex.BaseTest.lt{}, False{}}, (RefTag.x{}, (RefTag.y{}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Rel.bit{}:
      ((Ex.TestOp{Ex.BaseTest.low{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{1}, Cd.Word32.k{1}}, ({==}, ({==}, {==}))))), Unit{})

def steps.good.test(o: Nt.Test, +xr: Cd.Ref, +yr: Cd.Ref) -> StepsGood(Cd.Test.steps(o, xr, yr), xr, yr):
  match o:
    case Nt.Test.eq{}:
      ((Ex.TestOp{Ex.BaseTest.eq{}, False{}}, (RefTag.x{}, (RefTag.y{}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.lt{}:
      ((Ex.TestOp{Ex.BaseTest.lt{}, False{}}, (RefTag.x{}, (RefTag.y{}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.is_ctor{}:
      ((Ex.TestOp{Ex.BaseTest.kind{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{16}, Cd.Word32.k{33554416}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.ctor{+k}:
      steps.good.append(Cd.Special.is(Nt.Special.of(k), xr), [Cd.Step.need{Ma.Op.kind{}, xr, Cd.Label(k)}], xr, yr,
        steps.good.special(Nt.Special.of(k), xr, yr),
        ((Ex.TestOp{Ex.BaseTest.kind{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.label{k}, Cd.Word32.k{1}}, ({==}, ({==}, {==}))))), Unit{}))
    case Nt.Test.count{+k, +m}:
      steps.good.fields(Nt.Special.of(k), m, xr, yr)
    case Nt.Test.exact{+k, +m}:
      steps.good.append(
        Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), Cd.Special.is(Nt.Special.of(k), xr), Nil{}),
        Cd.Cell.is(m, k, xr), xr, yr,
        steps.good.pick(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), Cd.Special.is(Nt.Special.of(k), xr), Nil{}, xr, yr,
          steps.good.special(Nt.Special.of(k), xr, yr), Unit{}),
        steps.good.cell(m, k, xr, yr))
    case Nt.Test.is_pair{}:
      ((Ex.TestOp{Ex.BaseTest.kind{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{6}, Cd.Word32.k{3}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.pair{+q}:
      ((Ex.TestOp{Ex.BaseTest.kind{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{Wo.Kind.pair(q)}, Cd.Word32.k{1}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.live{}:
      ((Ex.TestOp{Ex.BaseTest.kind{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{7}, Cd.Word32.k{2}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.fun{}:
      ((Ex.TestOp{Ex.BaseTest.kind{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{10}, Cd.Word32.k{1}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.exp{}:
      ((Ex.TestOp{Ex.BaseTest.kind{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{11}, Cd.Word32.k{1}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.is_lab{}:
      ((Ex.TestOp{Ex.BaseTest.kind{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{5}, Cd.Word32.k{1}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.lab{+k}:
      ((Ex.TestOp{Ex.BaseTest.eq{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.label{k}, Cd.Word32.k{Wo.High(5, 16)}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.same{}:
      ((Ex.TestOp{Ex.BaseTest.eq{}, False{}}, (RefTag.x{}, (RefTag.y{}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.rfl{}:
      ((Ex.TestOp{Ex.BaseTest.eq{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{0}, Cd.Word32.k{Wo.High(2, 16)}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.nil{}:
      ((Ex.TestOp{Ex.BaseTest.eq{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{0}, Cd.Word32.k{Wo.High(4, 0)}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.con{}:
      ((Ex.TestOp{Ex.BaseTest.kind{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{9}, Cd.Word32.k{1}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.none{}:
      ((Ex.TestOp{Ex.BaseTest.eq{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{4294967295}, Cd.Word32.k{4294967295}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.small{}:
      ((Ex.TestOp{Ex.BaseTest.near{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{0}, Cd.Word32.k{Wo.High(16, 16)}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.bits{}:
      ((Ex.TestOp{Ex.BaseTest.high{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{4294967167}, Cd.Word32.k{Wo.Word.false()}}, ({==}, ({==}, {==}))))),
       ((Ex.TestOp{Ex.BaseTest.kind{}, False{}}, (RefTag.y{}, (RefTag.k{Cd.Word32.k{18}, Cd.Word32.k{32}}, ({==}, ({==}, {==}))))), Unit{}))
    case Nt.Test.num{+t}:
      ((Ex.TestOp{Ex.BaseTest.kind{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{Wo.Num.kind(t)}, Cd.Word32.k{1}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.rel{r}:
      steps.good.rel(r, xr, yr)
    case Nt.Test.ptr{}:
      ((Ex.TestOp{Ex.BaseTest.high{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{32}, Cd.Word32.k{32}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.data{}:
      ((Ex.TestOp{Ex.BaseTest.high{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{16}, Cd.Word32.k{16}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.fwd{}:
      ((Ex.TestOp{Ex.BaseTest.kind{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{13}, Cd.Word32.k{1}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.arr{}:
      ((Ex.TestOp{Ex.BaseTest.high{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{2147483648}, Cd.Word32.k{2147483648}}, ({==}, ({==}, {==}))))), Unit{})
    case Nt.Test.unique{}:
      ((Ex.TestOp{Ex.BaseTest.high{}, False{}}, (RefTag.x{}, (RefTag.k{Cd.Word32.k{64}, Cd.Word32.k{64}}, ({==}, ({==}, {==}))))), Unit{})

# Deliverable 2: Concrete TestVal1 witness from tests.bend (requires Nt.Test.is_valid(o))
def test.val1(+o: Nt.Test, +n: Re.Nums, hinj: Ts.LabelsInj(n), +hv: {Nt.Test.is_valid(o) == True{} : Bool}) -> Ex.TestVal1(o, n):
  +xr => +yr => +xw => +yw => +res => +xl => +xh => +yl => +yh => +m => +fp => +top =>
    +hbool => htok => +nax => +nay => +hcomp => +rbx => +rby => +rmx => +rmy => hx => hy => hrun =>
      +hr = ref.ok.of(xr, yr, n, m, fp, xl, xh, yl, yh, nax, nay, rmx, rmy)
      +hres = Ts.test.sound(o, n, xr, yr, xw, yw, xl, xh, yl, yh, res, hinj, bools.ok(n, hbool), test.ok.of(o, n, htok, hv), hr, hx, hy, hrun)
      steps.result.eval(Cd.Test.steps(o, xr, yr), xr, yr, n, m, fp, top, xl, xh, yl, yh, res, nax, nay, hcomp, rbx, rby, hr, rmx, rmy,
        steps.good.test(o, xr, yr), hres)

# Section 4: ExpWits tree builder and exp.put.real / exp.need.real wrappers
# -------------------------------------------------------------------------

# Validity of all Nt.Test.num{Num.word{m}} widths inside e
def ExpTestsValid(e: Nt.Exp) -> Bool:
  match e:
    case Nt.Exp.loc{_}: True{}
    case Nt.Exp.imm{_}: True{}
    case Nt.Exp.reg{_}: True{}
    case Nt.Exp.load{x, _}: ExpTestsValid(x)
    case Nt.Exp.field{_, x, _}: ExpTestsValid(x)
    case Nt.Exp.byte{x, y}: ExpTestsValid(x) && ExpTestsValid(y)
    case Nt.Exp.op{_, x, y}: ExpTestsValid(x) && ExpTestsValid(y)
    case Nt.Exp.if{o, x, y, a, b}:
      Nt.Test.is_valid(o) && (ExpTestsValid(x) && (ExpTestsValid(y) && (ExpTestsValid(a) && ExpTestsValid(b))))

def exp.tests_valid.of_valid(e: Nt.Exp, +nv: Nat, hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool}) ->
  {ExpTestsValid(e) == True{} : Bool}:
  match e hv:
    case Nt.Exp.loc{_} _: {==}
    case Nt.Exp.imm{_} _: {==}
    case Nt.Exp.reg{_} _: {==}
    case Nt.Exp.load{+x, _} hv0:
      exp.tests_valid.of_valid(x, nv, hv0)
    case Nt.Exp.field{_, +x, _} hv0:
      exp.tests_valid.of_valid(x, nv, hv0)
    case Nt.Exp.byte{+x, +y} +hv0:
      K.and.i(ExpTestsValid(x), ExpTestsValid(y),
        exp.tests_valid.of_valid(x, nv, K.and.l(Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv0)),
        exp.tests_valid.of_valid(y, nv, K.and.r(Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv0)))
    case Nt.Exp.op{+o, +x, +y} +hv0:
      +hv1 = K.and.l(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv0)
      +hvx = K.and.r(Nt.Op.is_valid(o), Nt.Exp.is_valid(x, nv), hv1)
      +hvy = K.and.r(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv0)
      K.and.i(ExpTestsValid(x), ExpTestsValid(y),
        exp.tests_valid.of_valid(x, nv, hvx),
        exp.tests_valid.of_valid(y, nv, hvy))
    case Nt.Exp.if{+o, +x, +y, +a, +b} +hv0:
      +hv1 = K.and.l(((Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv)) && Nt.Exp.is_valid(y, nv)) && Nt.Exp.is_valid(a, nv), Nt.Exp.is_valid(b, nv), hv0)
      +hvb = K.and.r(((Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv)) && Nt.Exp.is_valid(y, nv)) && Nt.Exp.is_valid(a, nv), Nt.Exp.is_valid(b, nv), hv0)
      +hv2 = K.and.l((Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv)) && Nt.Exp.is_valid(y, nv), Nt.Exp.is_valid(a, nv), hv1)
      +hva = K.and.r((Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv)) && Nt.Exp.is_valid(y, nv), Nt.Exp.is_valid(a, nv), hv1)
      +hv3 = K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv2)
      +hvy = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, nv), Nt.Exp.is_valid(y, nv), hv2)
      +hvo = K.and.l(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, nv), hv3)
      +hvx = K.and.r(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, nv), hv3)
      K.and.i(Nt.Test.is_valid(o), ExpTestsValid(x) && (ExpTestsValid(y) && (ExpTestsValid(a) && ExpTestsValid(b))), hvo,
        K.and.i(ExpTestsValid(x), ExpTestsValid(y) && (ExpTestsValid(a) && ExpTestsValid(b)), exp.tests_valid.of_valid(x, nv, hvx),
          K.and.i(ExpTestsValid(y), ExpTestsValid(a) && ExpTestsValid(b), exp.tests_valid.of_valid(y, nv, hvy),
            K.and.i(ExpTestsValid(a), ExpTestsValid(b), exp.tests_valid.of_valid(a, nv, hva), exp.tests_valid.of_valid(b, nv, hvb)))))

# Deliverable 3: Structural witness tree for any valid expression e
def exp.wits(e: Nt.Exp, +n: Re.Nums, +hu: Ln.Inj(Ex.Nums.ls(n)), +hv: {ExpTestsValid(e) == True{} : Bool}) -> Ex.ExpWits(e, n):
  match e hv:
    case Nt.Exp.loc{_} _:
      Unit{}
    case Nt.Exp.imm{_} _:
      Unit{}
    case Nt.Exp.reg{_} _:
      Unit{}
    case Nt.Exp.load{+x, _} hv0:
      exp.wits(x, n, hu, hv0)
    case Nt.Exp.field{_, +x, _} hv0:
      exp.wits(x, n, hu, hv0)
    case Nt.Exp.byte{+x, +y} +hv0:
      Ex.pair_t(Ex.ExpWits(x, n), Ex.ExpWits(y, n),
        exp.wits(x, n, hu, K.and.l(ExpTestsValid(x), ExpTestsValid(y), hv0)),
        exp.wits(y, n, hu, K.and.r(ExpTestsValid(x), ExpTestsValid(y), hv0)))
    case Nt.Exp.op{+o, +x, +y} +hv0:
      Ex.pair_t(Ex.OpTurn1(o, n), Ex.PairT(Ex.ExpWits(x, n), Ex.ExpWits(y, n)),
        op.turn1(o, n),
        Ex.pair_t(Ex.ExpWits(x, n), Ex.ExpWits(y, n),
          exp.wits(x, n, hu, K.and.l(ExpTestsValid(x), ExpTestsValid(y), hv0)),
          exp.wits(y, n, hu, K.and.r(ExpTestsValid(x), ExpTestsValid(y), hv0))))
    case Nt.Exp.if{+o, +x, +y, +a, +b} +hv0:
      +hvo = K.and.l(Nt.Test.is_valid(o), ExpTestsValid(x) && (ExpTestsValid(y) && (ExpTestsValid(a) && ExpTestsValid(b))), hv0)
      +hv1 = K.and.r(Nt.Test.is_valid(o), ExpTestsValid(x) && (ExpTestsValid(y) && (ExpTestsValid(a) && ExpTestsValid(b))), hv0)
      +hvx = K.and.l(ExpTestsValid(x), ExpTestsValid(y) && (ExpTestsValid(a) && ExpTestsValid(b)), hv1)
      +hv2 = K.and.r(ExpTestsValid(x), ExpTestsValid(y) && (ExpTestsValid(a) && ExpTestsValid(b)), hv1)
      +hvy = K.and.l(ExpTestsValid(y), ExpTestsValid(a) && ExpTestsValid(b), hv2)
      +hv3 = K.and.r(ExpTestsValid(y), ExpTestsValid(a) && ExpTestsValid(b), hv2)
      +hva = K.and.l(ExpTestsValid(a), ExpTestsValid(b), hv3)
      +hvb = K.and.r(ExpTestsValid(a), ExpTestsValid(b), hv3)
      Ex.pair_t(Ex.TestVal1(o, n), Ex.PairT(Ex.PairT(Ex.ExpWits(x, n), Ex.ExpWits(y, n)), Ex.PairT(Ex.ExpWits(a, n), Ex.ExpWits(b, n))),
        test.val1(o, n, labels.inj(n, hu), hvo),
        Ex.pair_t(Ex.PairT(Ex.ExpWits(x, n), Ex.ExpWits(y, n)), Ex.PairT(Ex.ExpWits(a, n), Ex.ExpWits(b, n)),
          Ex.pair_t(Ex.ExpWits(x, n), Ex.ExpWits(y, n), exp.wits(x, n, hu, hvx), exp.wits(y, n, hu, hvy)),
          Ex.pair_t(Ex.ExpWits(a, n), Ex.ExpWits(b, n), exp.wits(a, n, hu, hva), exp.wits(b, n, hu, hvb))))

def exp.wits.valid(+e: Nt.Exp, +n: Re.Nums, +nv: Nat, +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool}) -> Ex.ExpWits(e, n):
  exp.wits(e, n, hu, exp.tests_valid.of_valid(e, nv, hv))

# Deliverable 4: Concrete exp.put and exp.need wrappers (no ExpWits needed by callers)
def exp.put.real(+e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +nv: Nat,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.put(e, d, t, r)), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)),
  +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  +hok: Ex.ExpOk(e, n),
  +ev: {Nt.Exp.run(e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.put(e, d, t, r)), n, m, pc, kc),
  +at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  Ex.PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(e, d, t, r), Ex.Exp.budget(e), c, m, pc, acc, mgs, mxs, mqs, most):
  Ex.exp.put(e, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
    hgs, hvs_d, hvs_t, ht_top, htop_o, hsp, hbool, hok, exp.wits.valid(e, n, nv, hu, hv), ev, hi, hb, at)

def exp.need.real(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +nv: Nat,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Ex.Out.top(Cd.Exp.need(e, ok, t, r)), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Ex.Nums.ls(n)),
  +hu: Ln.Inj(Ex.Nums.ls(n)),
  +hv: {Nt.Exp.is_valid(e, nv) == True{} : Bool},
  +hok: Ex.ExpOk(e, n),
  +ev: {Nt.Exp.run(e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Ex.Out.xs(Cd.Exp.need(e, ok, t, r)), n, m, pc, kc),
  +at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  Ex.NeedRes(e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, Ex.Exp.budget(e), c, m, pc, acc, mgs, mxs, mqs, most):
  Ex.exp.need(e, ok, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
    hgs, hvs_t, ht_top, htop_o, hsp, hbool, hok, exp.wits.valid(e, n, nv, hu, hv), ev, hi, hb, at)
