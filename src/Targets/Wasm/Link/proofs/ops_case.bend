# Completing the second step of a Native operation
# ================================================
#
# After the first step, each operation has an operand stack and a continuation.
# A frame records their common state and the witnesses that relate the operands.
# Indexing by the computed result lets a word view discharge every failed case.

import Base
import ../../../shared/proofs/fit.bend as Fit
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Shared/proofs/kit.bend as K
import ../../Emit/impl.bend as Em
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./good.bend as Go
import ./ops_view.bend as Vw
import ./sim_tests.bend as Se
import ../../../../Shared/proofs/nums.bend as Nms

def Bit(x: Nt.Wd) -> Bool:
  Maybe.default(&2, Bool, Nt.Wd.bit(x), False{})

type MidK is Data:
  MidK.low{}
  MidK.wrap{}
  MidK.none{}

def Prim.mid.k(q: Nt.Prim) -> MidK:
  match q:
    case Nt.Prim.nat_mul{}: MidK.low{}
    case Nt.Prim.nat_div{}: MidK.low{}
    case Nt.Prim.nat_mod{}: MidK.low{}
    case Nt.Prim.u32_div{}: MidK.low{}
    case Nt.Prim.u32_mod{}: MidK.low{}
    case Nt.Prim.u32_shln{}: MidK.low{}
    case Nt.Prim.u32_shrn{}: MidK.low{}
    case Nt.Prim.u32_add{}: MidK.wrap{}
    case Nt.Prim.u32_sub{}: MidK.wrap{}
    case Nt.Prim.u32_mul{}: MidK.wrap{}
    case _: MidK.none{}

def MidK.code(k: MidK, ps: Pc.Is()) -> Pc.Is():
  match k:
    case MidK.low{}: Em.Put.low(ps)
    case MidK.wrap{}: Em.Put.wrap(ps)
    case MidK.none{}: ps

def MidK.el(k: MidK, hx: U32, lx: U32) -> Fg.El:
  match k:
    case MidK.low{}: Fg.El.w{0, lx}
    case MidK.wrap{}: Fg.El.u{lx}
    case MidK.none{}: Fg.El.w{hx, lx}

# what mid leaves of the word x
def Prim.Mid(q: Nt.Prim, hx: U32, lx: U32) -> Fg.El:
  MidK.el(Prim.mid.k(q), hx, lx)

def Mid(o: Nt.Op, x: Nt.Wd, hx: U32, lx: U32) -> Fg.El:
  match o:
    case Nt.Op.prim{q}: Prim.Mid(q, hx, lx)
    case Nt.Op.cons{}: Fg.El.w{0, Bool.to_u32(Bit(x))}
    case Nt.Op.snoc{}: Fg.El.w{0, Bool.to_u32(Bit(x))}
    case Nt.Op.build{}: Fg.El.w{U32.shln(lx, 7n), 0}
    case Nt.Op.move{}: Fg.El.w{hx, 0}
    case Nt.Op.size{}: Fg.El.w{0, U32.shrn(hx, 13n)}
    case _: Fg.El.w{hx, lx}

type Frame<-o: Nt.Op, -x: Nt.Wd, -y: Nt.Wd, -z: Maybe<&2, Nt.Wd>> is Data:
  Frame{
    p: Pc.Pl, ps: Pc.Is(), hx: U32, lx: U32, hy: U32, ly: U32,
    st: Pc.Els(), h: U32, l: U32, w: Nt.Wd,
    r: Pc.Ready(p), m: Nu.Made(Pc.Pl.n(p)),
    rx: Re.Is(Pc.Pl.n(p), x, hx, lx), ry: Se.Second(Em.Op.is_two(o), Pc.Pl.n(p), y, hy, ly),
    e: {z == Some{w} : Maybe<&2, Nt.Wd>}, f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}}

def End(-o: Nt.Op, -x: Nt.Wd, -y: Nt.Wd, -z: Maybe<&2, Nt.Wd>, s: Frame<o, x, y, z>) -> Data:
  match s:
    case Frame{+p, +ps, hx, lx, hy, ly, +st, h, l, w, _, _, _, _, _, _}:
      Go.Good(p, Em.Op.fin(o, Pc.Pl.t(p), ps), Se.Opnds(Em.Op.is_two(o), hy, ly, Mid(o, x, hx, lx), st), h, l, ps, w, st)

def For(-o: Nt.Op, -x: Nt.Wd, -y: Nt.Wd, -z: Maybe<&2, Nt.Wd>) -> Type:
  @s: Frame<o, x, y, z> -> End(o, x, y, z, s)

def Step(-o: Nt.Op, -x: Nt.Wd, -y: Nt.Wd) -> Data:
  Frame<o, x, y, Nt.Op.calc(o, x, y)>

def Done(-o: Nt.Op, -x: Nt.Wd, -y: Nt.Wd, s: Step(o, x, y)) -> Data:
  End(o, x, y, Nt.Op.calc(o, x, y), s)

def Proof(-o: Nt.Op, -x: Nt.Wd, -y: Nt.Wd) -> Type:
  For(o, x, y, Nt.Op.calc(o, x, y))

def failed(-o: Nt.Op, -x: Nt.Wd, -y: Nt.Wd, s: Frame<o, x, y, None{}>) -> End(o, x, y, None{}, s):
  match s:
    case Frame{+p, +ps, hx, lx, hy, ly, +st, h, l, +w, _, _, _, _, e, _}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(o, Pc.Pl.t(p), ps), Se.Opnds(Em.Op.is_two(o), hy, ly, Mid(o, x, hx, lx), st), h, l, ps, w, st), w, e)

def left(+i: Nat, -o: Nt.Op, x: Nt.Wd, -y: Nt.Wd,
  mask: {Nv.wd.sees(Maybe<&2, Nt.Wd>, Nv.wd.mask_f(i, Maybe<&2, Nt.Wd>, v => Nt.Op.calc(o, v, y), _ => None{})) == Nv.wd.sees(Maybe<&2, Nt.Wd>, Nv.wd.def_f(Maybe<&2, Nt.Wd>, _ => None{})) : Nt.Wd -> Maybe<&2, Nt.Wd> -> Type},
  hit: Nv.Wd.HitF(i, Maybe<&2, Nt.Wd>, v => Nt.Op.calc(o, v, y), v => z => For(o, v, y, z))) -> Proof(o, x, y):
  Nv.wd.at.f(i, Maybe<&2, Nt.Wd>, x, v => Nt.Op.calc(o, v, y), _ => None{}, v => z => For(o, v, y, z), v => failed(o, v, y), mask, hit)

def right(+i: Nat, -o: Nt.Op, -x: Nt.Wd, y: Nt.Wd,
  mask: {Nv.wd.sees(Maybe<&2, Nt.Wd>, Nv.wd.mask_f(i, Maybe<&2, Nt.Wd>, v => Nt.Op.calc(o, x, v), _ => None{})) == Nv.wd.sees(Maybe<&2, Nt.Wd>, Nv.wd.def_f(Maybe<&2, Nt.Wd>, _ => None{})) : Nt.Wd -> Maybe<&2, Nt.Wd> -> Type},
  hit: Nv.Wd.HitF(i, Maybe<&2, Nt.Wd>, v => Nt.Op.calc(o, x, v), v => z => For(o, x, v, z))) -> Proof(o, x, y):
  Nv.wd.at.f(i, Maybe<&2, Nt.Wd>, y, v => Nt.Op.calc(o, x, v), _ => None{}, v => z => For(o, x, v, z), v => failed(o, x, v), mask, hit)

# Binary primitives inspect the second number before rejecting the first.
# Recover the first operand's category from a successful calculation.
def result(-o: Nt.Op, -x: Nt.Wd, -y: Nt.Wd,
  use: @+w: Nt.Wd -> {Nt.Op.calc(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Proof(o, x, y),
  frame: Step(o, x, y)) -> Done(o, x, y, frame):
  match frame:
    case Frame{p, ps, hx, lx, hy, ly, st, h, l, +w, r, m, rx, ry, +e, f}:
      use(w, e, Frame{p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f})

def first.nat(+p: Nt.Prim, +x: Nt.Wd, +y: Nt.Wd,
  n0: @+v: Word(Nms.n32()) -> @+b: Nt.Number -> {Nt.Prim.run(p, Nt.Number.u32{U32{v}}, b) == None{} : Maybe<&2, Nt.Number>},
  n1: @+n: Nat -> @+v: Word(n) -> @+b: Nt.Number -> {Nt.Prim.run(p, Nt.Number.word{n, v}, b) == None{} : Maybe<&2, Nt.Number>},
  hit: @+n: Nat -> Proof(Nt.Op.prim{p}, Nt.Wd.nat{n}, y)) -> Proof(Nt.Op.prim{p}, x, y):
  result(Nt.Op.prim{p}, x, y, +w => e =>
    Vw.one.nat(x, y, w, p, v => Proof(Nt.Op.prim{p}, v, y), n0, n1, hit, e))

def first.u32(+p: Nt.Prim, +x: Nt.Wd, +y: Nt.Wd,
  n0: @+n: Nat -> @+b: Nt.Number -> {Nt.Prim.run(p, Nt.Number.nat{n}, b) == None{} : Maybe<&2, Nt.Number>},
  n1: @+n: Nat -> @+v: Word(n) -> @+b: Nt.Number -> {Nt.Prim.run(p, Nt.Number.word{n, v}, b) == None{} : Maybe<&2, Nt.Number>},
  hit: @+v: Word(Nms.n32()) -> Proof(Nt.Op.prim{p}, Nt.Wd.u32{v}, y)) -> Proof(Nt.Op.prim{p}, x, y):
  result(Nt.Op.prim{p}, x, y, +w => e =>
    Vw.one.u32(x, y, w, p, v => Proof(Nt.Op.prim{p}, v, y), n0, n1, hit, e))

# Ordinary words have canonical halves. Once the word views have excluded raw
# and flat operands, each case only has to prove the instruction-specific step.
def When(two: Bool, T: Data) -> Data:
  match two:
    case True{}: T
    case False{}: Unit

def Inputs(-o: Nt.Op, -x: Nt.Wd, -y: Nt.Wd) -> @+n: Nu.Nums -> U32 -> U32 -> U32 -> U32 -> Data:
  +n => a => b => c => d =>
    K.P2(Re.Is(n, x, a, b), Se.Second(Em.Op.is_two(o), n, y, c, d))

def Ordinary(-o: Nt.Op, -x: Nt.Wd, -y: Nt.Wd) -> @+n: Nu.Nums -> U32 -> U32 -> U32 -> U32 -> Data:
  +n => a => b => c => d =>
    K.P2(Re.Whole(n, x, a, b), When(Em.Op.is_two(o), Re.Whole(n, y, c, d)))

def second(two: Bool, +n: Nu.Nums, +y: Nt.Wd, +hy: U32, +ly: U32, +a: Fg.El, +st: Pc.Els(),
  -G: Pc.Els() -> Data,
  ry: When(two, Re.Whole(n, y, hy, ly)),
  use: When(two, Re.Ok(n, y)) -> G(Se.Opnds(two, Re.Hi(n, y), Re.Lw(n, y), a, st))) ->
  G(Se.Opnds(two, hy, ly, a, st)):
  match two:
    case False{}: use(Unit{})
    case True{}:
      (oy, qy) = ry
      Go.one(i => j => G(Se.Opnds(True{}, i, j, a, st)), hy, ly, Re.Hi(n, y), Re.Lw(n, y), qy, use(oy))

def Stack(+o: Nt.Op, +n: Nu.Nums, +x: Nt.Wd, +y: Nt.Wd, st: Pc.Els()) -> Pc.Els():
  Se.Opnds(Em.Op.is_two(o), Re.Hi(n, y), Re.Lw(n, y), Mid(o, x, Re.Hi(n, x), Re.Lw(n, x)), st)

def Canonical(-o: Nt.Op, -x: Nt.Wd, -y: Nt.Wd, -b: Bool, -v: Nt.Wd) -> Type:
  @+p: Pc.Pl -> @+ps: Pc.Is() -> @+st: Pc.Els() -> @+h: U32 -> @+l: U32 ->
  @+r: Pc.Ready(p) -> @+m: Nu.Made(Pc.Pl.n(p)) -> @+ox: Re.Ok(Pc.Pl.n(p), x) ->
  @+oy: When(Em.Op.is_two(o), Re.Ok(Pc.Pl.n(p), y)) ->
  {b == True{} : Bool} -> @+fv: {Nt.Wd.fit(v) == Some{v} : Maybe<&2, Nt.Wd>} ->
  Go.Good(p, Em.Op.fin(o, Pc.Pl.t(p), ps), Stack(o, Pc.Pl.n(p), x, y, st), h, l, ps, v, st)

def Calc(-o: Nt.Op, -x: Nt.Wd, -y: Nt.Wd, -b: Bool, -v: Nt.Wd) -> Type:
  @+n: Nu.Nums -> @+ox: Re.Ok(n, x) ->
  {Nt.Op.calc(o, x, y) == Nt.Op.fit(b, v) : Maybe<&2, Nt.Wd>}

def apply(+o: Nt.Op, +x: Nt.Wd, +y: Nt.Wd, +b: Bool, +v: Nt.Wd,
  +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(),
  +h: U32, +l: U32, +w: Nt.Wd, r: Pc.Ready(p), m: Nu.Made(Pc.Pl.n(p)),
  both: Ordinary(o, x, y, Pc.Pl.n(p), hx, lx, hy, ly),
  calc: Calc(o, x, y, b, v), e: {Nt.Op.calc(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>},
  f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, use: Canonical(o, x, y, b, v)) ->
  Go.Good(p, Em.Op.fin(o, Pc.Pl.t(p), ps), Se.Opnds(Em.Op.is_two(o), hy, ly, Mid(o, x, hx, lx), st), h, l, ps, w, st):
  (rx1, ry1) = both
  (+ox, qx) = rx1
  +n = Pc.Pl.n(p)
  +taken = Fit.take(b, v, w, (%calc(n, ox) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e))
  +ev = Go.it(b, v, w, taken)
  +xs = Em.Op.fin(o, Pc.Pl.t(p), ps)
  Go.of(p, xs, Se.Opnds(Em.Op.is_two(o), hy, ly, Mid(o, x, hx, lx), st), h, l, ps, st, v, w, ev,
    Go.one(i => j => Go.Good(p, xs, Se.Opnds(Em.Op.is_two(o), hy, ly, Mid(o, x, i, j), st), h, l, ps, v, st),
      hx, lx, Re.Hi(n, x), Re.Lw(n, x), qx,
      second(Em.Op.is_two(o), n, y, hy, ly, Mid(o, x, Re.Hi(n, x), Re.Lw(n, x)), st,
        su => Go.Good(p, xs, su, h, l, ps, v, st), ry1,
        oy => use(p, ps, st, h, l, r, m, ox, oy, Go.ok(b, v, w, taken), Go.fit(v, w, ev, f)))))

def run(+o: Nt.Op, +x: Nt.Wd, +y: Nt.Wd, +b: Bool, +v: Nt.Wd,
  shape: {Inputs(o, x, y) == Ordinary(o, x, y) : @+n: Nu.Nums -> U32 -> U32 -> U32 -> U32 -> Data},
  calc: Calc(o, x, y, b, v),
  use: Canonical(o, x, y, b, v), frame: Step(o, x, y)) -> Done(o, x, y, frame):
  match frame:
    case Frame{+p, +ps, +hx, +lx, +hy, +ly, +st, +h, +l, +w, r, m, rx, ry, e, f}:
      +n = Pc.Pl.n(p)
      apply(o, x, y, b, v, p, ps, hx, lx, hy, ly, st, h, l, w, r, m,
        (%shape : _(n, hx, lx, hy, ly); (rx, ry)),
        calc, e, f, use)
