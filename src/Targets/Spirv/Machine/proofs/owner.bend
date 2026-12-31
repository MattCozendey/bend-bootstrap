import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./lets.bend as L
import ./slot_view.bend as Sw
import ./banks_text.bend as T
import ./cells.bend as C
import ./cells_run.bend as R
import ./owner_text.bend as Tx

# The end of the first lane is a computation
# ==========================================

def Asks() -> Sh.Code:
  G.Hold(G.K(G.At.short()), G.K(2), Ma.Put(0, G.K(3), G.K(1), Ma.Put(0, G.K(4), Ma.Shift(Sh.Bin.shr{}, G.K(G.Spare.pages()), G.M(G.K(G.At.class()))), Ma.Put(0, G.K(0), G.K(4), Ma.End()))))

def Last() -> Sh.Code:
  G.Seq(G.Each(~(c => G.When(Ma.Ge(G.K(U32.shln(1, U32.to_nat(c))), G.Width()), G.Hold(G.K(U32.add(G.At.away(), c)), Ma.Xor(G.M(G.K(U32.add(G.At.away(), c))), G.K(1)), Ma.End()))), G.Bits(), 0),
    Ma.Put(0, G.K(G.Host.offer()), Ma.Or0(Ma.Eq(Sh.Exp.at{0, G.K(0)}, G.K(0)), Ma.Pick(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.off())), G.K(1), Ma.Pick(Ma.And(Ma.Ne(G.V(G.Aged()), G.K(0)), Ma.Ne(G.V(G.Ent()), G.K(0))), Ma.Shift(Sh.Bin.shr{}, G.K(G.Lanes()), G.M(G.K(G.At.less()))),
        Ma.Pick(G.V(G.Ent()), Sh.Exp.at{0, G.K(G.Host.offer())}, Ma.Ne(Sh.Exp.at{0, G.K(G.Host.offer())}, G.K(0)))))),
      Ma.Put(0, G.K(G.Host.others()), Ma.Add(G.Counts(), G.K(1)), Ma.Put(0, G.K(U32.inc(G.Host.others())), G.K(U32.sub(G.Lanes(), 1)), G.Bump(G.Host.turns(), Ma.Sub(G.V(G.Turns()), G.V(Ma.Left())), Ma.End())))))

# from the question for memory on. x, y: its two halves
def Step(+x: Bool, +y: Bool, +us: L.Sets(), +fs: L.Sets(), +ps: C.Cells()) -> Maybe<&2, C.State>:
  Maybe.bind(&2, C.State, C.State, Maybe.bind(&2, C.State, C.State, Bool.pick(Maybe<&2, C.State>, U32.is_ne(U32.and(Me.Bit(x), Me.Bit(y)), 0), C.Go(Asks(), us, fs, ps), Some{C.State{us, ps}}), +s => Some{C.State{C.State.us(s), C.State.ps(s)}}),
    +s => C.Go(Last(), C.State.us(s), fs, C.State.ps(s)))

def Mid(+two: Nat, +b: Bool, +m: U32, +c: Nat, +tn: U32, +lf: U32, +ag: U32, +en: U32, +st: U32, +a3: U32, +a4: U32, +of: U32, +tu: U32, +a14: U32, +a15: U32, +e: U32, +e0: U32, +e1: U32, +f0: U32, +f1: U32, +w0: U32, +w1: U32, +p0: U32, +p1: U32, +fr: U32, +pg: U32, +k: U32, +ls: U32, +cl: U32, +q: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32, +y4: U32, +y5: U32) -> C.Cells():
  Tx.Words(st, a3, a4, of, tu, a14, a15, e, Tx.Bank0(b, e, e0), Tx.Bank1(b, e, e1), Tx.Bank0(b, fr, f0), Tx.Bank1(b, fr, f1), Tx.Bank0(b, Gr.U(T.Pow(c)), w0), Tx.Bank1(b, Gr.U(T.Pow(c)), w1), Tx.Bank0(b, Tx.Pieces(m, pg, k, cl), p0), Tx.Bank1(b, Tx.Pieces(m, pg, k, cl), p1), fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)

def first(+two: Nat, +b: Bool, +m: U32, +c: Nat, +tn: U32, +lf: U32, +ag: U32, +en: U32, +st: U32, +a3: U32, +a4: U32, +of: U32, +tu: U32, +a14: U32, +a15: U32, +e: U32, +e0: U32, +e1: U32, +f0: U32, +f1: U32, +w0: U32, +w1: U32, +p0: U32, +p1: U32, +fr: U32, +pg: U32, +k: U32, +ls: U32, +cl: U32, +q: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32, +y4: U32, +y5: U32) -> {C.Go(G.Owner.end(), Nil{}, Tx.Facts(two, b, m, c, tn, lf, ag, en), Tx.Words(st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)) == Step(U32.is_eq(q, 1), U32.is_eq(st, 0), Tx.Told(b), Tx.Facts(two, b, m, c, tn, lf, ag, en), Mid(two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)) : Maybe<&2, C.State>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Rest(+x: Bool, +y: Bool, +two: Nat, +b: Bool, +m: U32, +c: Nat, +tn: U32, +lf: U32, +ag: U32, +en: U32, +st: U32, +a3: U32, +a4: U32, +of: U32, +tu: U32, +a14: U32, +a15: U32, +e: U32, +e0: U32, +e1: U32, +f0: U32, +f1: U32, +w0: U32, +w1: U32, +p0: U32, +p1: U32, +fr: U32, +pg: U32, +k: U32, +ls: U32, +cl: U32, +q: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32, +y4: U32, +y5: U32) -> Data:
  {Step(x, y, Tx.Told(b), Tx.Facts(two, b, m, c, tn, lf, ag, en), Mid(two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)) == Some{C.State{Tx.Told(b), Tx.Ended(x && y, two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)}} : Maybe<&2, C.State>}

def rest.yes(+two: Nat, +b: Bool, +m: U32, c: Nat, +tn: U32, +lf: U32, +ag: U32, +en: U32, +st: U32, +a3: U32, +a4: U32, +of: U32, +tu: U32, +a14: U32, +a15: U32, +e: U32, +e0: U32, +e1: U32, +f0: U32, +f1: U32, +w0: U32, +w1: U32, +p0: U32, +p1: U32, +fr: U32, +pg: U32, +k: U32, +ls: U32, +cl: U32, +q: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32, +y4: U32, +y5: U32, +h: Li.Le(c, 6n)) -> Rest(True{}, True{}, two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5):
  match c h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n+(+p) h:
      K.ff(Rest(True{}, True{}, two, b, m, 7n+p, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5), h)

def rest.no(+two: Nat, +b: Bool, +m: U32, c: Nat, +tn: U32, +lf: U32, +ag: U32, +en: U32, +st: U32, +a3: U32, +a4: U32, +of: U32, +tu: U32, +a14: U32, +a15: U32, +e: U32, +e0: U32, +e1: U32, +f0: U32, +f1: U32, +w0: U32, +w1: U32, +p0: U32, +p1: U32, +fr: U32, +pg: U32, +k: U32, +ls: U32, +cl: U32, +q: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32, +y4: U32, +y5: U32, +h: Li.Le(c, 6n)) -> Rest(True{}, False{}, two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5):
  match c h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n+(+p) h:
      K.ff(Rest(True{}, False{}, two, b, m, 7n+p, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5), h)

def rest.not(+two: Nat, +b: Bool, +m: U32, c: Nat, +tn: U32, +lf: U32, +ag: U32, +en: U32, +st: U32, +a3: U32, +a4: U32, +of: U32, +tu: U32, +a14: U32, +a15: U32, +e: U32, +e0: U32, +e1: U32, +f0: U32, +f1: U32, +w0: U32, +w1: U32, +p0: U32, +p1: U32, +fr: U32, +pg: U32, +k: U32, +ls: U32, +cl: U32, +q: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32, +y4: U32, +y5: U32, +h: Li.Le(c, 6n)) -> Rest(False{}, True{}, two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5):
  match c h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n+(+p) h:
      K.ff(Rest(False{}, True{}, two, b, m, 7n+p, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5), h)

def rest(x: Bool, y: Bool, +two: Nat, +b: Bool, +m: U32, +c: Nat, +tn: U32, +lf: U32, +ag: U32, +en: U32, +st: U32, +a3: U32, +a4: U32, +of: U32, +tu: U32, +a14: U32, +a15: U32, +e: U32, +e0: U32, +e1: U32, +f0: U32, +f1: U32, +w0: U32, +w1: U32, +p0: U32, +p1: U32, +fr: U32, +pg: U32, +k: U32, +ls: U32, +cl: U32, +q: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32, +y4: U32, +y5: U32, +h: Li.Le(c, 6n)) -> Rest(x, y, two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5):
  match x y:
    case True{} True{}:
      rest.yes(two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5, h)
    case True{} False{}:
      rest.no(two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5, h)
    case False{} True{}:
      rest.not(two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5, h)
    case False{} False{}:
      rest.not(two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5, h)

def went(+two: Nat, +b: Bool, +m: U32, +c: Nat, +tn: U32, +lf: U32, +ag: U32, +en: U32, +st: U32, +a3: U32, +a4: U32, +of: U32, +tu: U32, +a14: U32, +a15: U32, +e: U32, +e0: U32, +e1: U32, +f0: U32, +f1: U32, +w0: U32, +w1: U32, +p0: U32, +p1: U32, +fr: U32, +pg: U32, +k: U32, +ls: U32, +cl: U32, +q: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32, +y4: U32, +y5: U32, +h: Li.Le(c, 6n)) -> {C.Go(G.Owner.end(), Nil{}, Tx.Facts(two, b, m, c, tn, lf, ag, en), Tx.Words(st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)) == Some{C.State{Tx.Told(b), Tx.Ended(U32.is_eq(q, 1) && U32.is_eq(st, 0), two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)}} : Maybe<&2, C.State>}:
  Equal.trans(Maybe<&2, C.State>, C.Go(G.Owner.end(), Nil{}, Tx.Facts(two, b, m, c, tn, lf, ag, en), Tx.Words(st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)), Step(U32.is_eq(q, 1), U32.is_eq(st, 0), Tx.Told(b), Tx.Facts(two, b, m, c, tn, lf, ag, en), Mid(two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)),
    Some{C.State{Tx.Told(b), Tx.Ended(U32.is_eq(q, 1) && U32.is_eq(st, 0), two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)}}, first(two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5), rest(U32.is_eq(q, 1), U32.is_eq(st, 0), two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5, h))

# where the links start
def fits(+two: Nat, h: Sw.Small(two)) -> C.Fits(Sl.Slice.links(two)):
  match h:
    case (+f, _):
      +k = Sl.Slice.links(two)
      (K.le.add(128n, Nat.mul(32n, two)), (%K.add.comm(128n, k) : {Nu.fits(Nm.n32(), _) == True{} : Bool}; f))

# the place of the start, and of the links, among the variables
def sure(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +m: U32, +c: Nat, +tn: U32, +lf: U32, +ag: U32, +en: U32, +ps: C.Cells(), +h: L.Has.all(Tx.Facts(two, b, m, c, tn, lf, ag, en), vs), al: C.All(ps, 0, Gr.U(Sl.Slice.links(two)), bs)) -> C.Sure(Nil{}, vs, Tx.Facts(two, b, m, c, tn, lf, ag, en), ps, bs, 0, Sl.Slice.links(two)):
  +fs = Tx.Facts(two, b, m, c, tn, lf, ag, en)
  (h, ({==}, (C.fact(fs, vs, G.Rel(), Gr.U(Sl.Slice.links(two)), h, {==}), (C.fact(fs, vs, G.Base(), 0, h, {==}), al))))

def ends() -> Tx.Ends():
  +vs => +bs => +two => +b => +m => +c => +tn => +lf => +ag => +en => +st => +a3 => +a4 => +of => +tu => +a14 => +a15 => +e => +e0 => +e1 => +f0 => +f1 => +w0 => +w1 => +p0 => +p1 => +fr => +pg => +k => +ls => +cl => +q => +y0 => +y1 => +y2 => +y3 => +y4 => +y5 => +u => +i => +hc => +sm => +r => +h => +al => +mi =>
    R.go(G.Owner.end(), 0, Nil{}, vs, Tx.Facts(two, b, m, c, tn, lf, ag, en), Tx.Words(st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5), bs, C.State{Tx.Told(b), Tx.Ended(U32.is_eq(q, 1) && U32.is_eq(st, 0), two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5)}, 0, Sl.Slice.links(two), u, i, r, fits(two, sm),
      sure(vs, bs, two, b, m, c, tn, lf, ag, en, Tx.Words(st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5), h, al), mi, went(two, b, m, c, tn, lf, ag, en, st, a3, a4, of, tu, a14, a15, e, e0, e1, f0, f1, w0, w1, p0, p1, fr, pg, k, ls, cl, q, y0, y1, y2, y3, y4, y5, hc))
