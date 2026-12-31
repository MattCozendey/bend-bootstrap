# Link: tests of two values that are numbers
# ==========================================
#
# Two Nats, two U32s or two Words of one size have the same high half, and their low halves
# are the numbers.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ./nums.bend as Nu
import ./rel.bend as Re
import ./kinds.bend as Kd
import ./compare.bend as Cm
import ./ops_view.bend as Vw
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nms

# Low halves
# ----------

def low.cmp(+c: Nat, +x: Word(c), +j: Nat, +y: Word(j), +h: {Nat.is_le(c, Nms.n32()) == True{} : Bool}, +g: {Nat.is_le(j, Nms.n32()) == True{} : Bool}) -> {U32.cmp(U32{Sd.Word.resize(c, Nms.n32(), x)}, U32{Sd.Word.resize(j, Nms.n32(), y)}) == Nat.cmp(Word.to_nat(c, x), Word.to_nat(j, y)) : Cmp}:
  %Equal.sym(Cmp, Word.cmp(Nms.n32(), Sd.Word.resize(c, Nms.n32(), x), Sd.Word.resize(j, Nms.n32(), y)), Nat.cmp(N.to(Nms.n32(), Sd.Word.resize(c, Nms.n32(), x)), N.to(Nms.n32(), Sd.Word.resize(j, Nms.n32(), y))), Q.cmp.to(Nms.n32(), Sd.Word.resize(c, Nms.n32(), x), Sd.Word.resize(j, Nms.n32(), y))) : {_ == Nat.cmp(Word.to_nat(c, x), Word.to_nat(j, y)) : Cmp}
  %Equal.sym(Nat, N.to(Nms.n32(), Sd.Word.resize(c, Nms.n32(), x)), N.to(c, x), Q.resize(c, Nms.n32(), x, h)) : {Nat.cmp(_, N.to(Nms.n32(), Sd.Word.resize(j, Nms.n32(), y))) == Nat.cmp(Word.to_nat(c, x), Word.to_nat(j, y)) : Cmp}
  %Equal.sym(Nat, N.to(Nms.n32(), Sd.Word.resize(j, Nms.n32(), y)), N.to(j, y), Q.resize(j, Nms.n32(), y, g)) : {Nat.cmp(N.to(c, x), _) == Nat.cmp(Word.to_nat(c, x), Word.to_nat(j, y)) : Cmp}
  {==}

def Hw(c: Nat) -> U32:
  Em.Hi(Em.Kind.word(c), 16)

def high.eq(+c: Nat, +j: Nat, e: {Nat.is_eq(c, j) == True{} : Bool}) -> {U32.is_eq(Hw(c), Hw(j)) == True{} : Bool}:
  %K.eq.nat(c, j, e) : {U32.is_eq(Hw(c), Hw(_)) == True{} : Bool}
  Q.eq.same(Hw(c))

def word.eq(s: Bool, +c: Nat, +x: Word(c), +j: Nat, +y: Word(j), -b: Bool, +h: {Nat.is_le(c, Nms.n32()) == True{} : Bool}, +g: {Nat.is_le(j, Nms.n32()) == True{} : Bool}, +es: {Nat.is_eq(c, j) == s : Bool},
  e: {Nt.Rel.word(s, Nt.Rel.eq{}, Word.to_nat(c, x), Word.to_nat(j, y)) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(Hw(c), Hw(j)), U32.is_eq(U32{Sd.Word.resize(c, Nms.n32(), x)}, U32{Sd.Word.resize(j, Nms.n32(), y)})) == b : Bool}:
  match s:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(Hw(c), Hw(j)), True{}, high.eq(c, j, es)) : {Bool.and(_, U32.is_eq(U32{Sd.Word.resize(c, Nms.n32(), x)}, U32{Sd.Word.resize(j, Nms.n32(), y)})) == b : Bool}
      %Equal.sym(Cmp, U32.cmp(U32{Sd.Word.resize(c, Nms.n32(), x)}, U32{Sd.Word.resize(j, Nms.n32(), y)}), Nat.cmp(Word.to_nat(c, x), Word.to_nat(j, y)), low.cmp(c, x, j, y, h, g)) : {Cmp.is_eq(_) == b : Bool}
      K.some.inj(Bool, Nat.is_eq(Word.to_nat(c, x), Word.to_nat(j, y)), b, e)
    case False{}:
      K.none.some(Bool, {Bool.and(U32.is_eq(Hw(c), Hw(j)), U32.is_eq(U32{Sd.Word.resize(c, Nms.n32(), x)}, U32{Sd.Word.resize(j, Nms.n32(), y)})) == b : Bool}, b, e)

def less.same(h: U32) -> {U32.is_lt(h, h) == False{} : Bool}:
  match h:
    case U32{+x}:
      %Equal.sym(Cmp, Word.cmp(Nms.n32(), x, x), EQ{}, W.cmp.same(Nms.n32(), x)) : {Cmp.is_lt(_) == False{} : Bool}
      {==}

def same.lt(+h: U32, -l: U32, -r: U32) -> {U321.Lt(h, l, h, r) == U32.is_lt(l, r) : Bool}:
  %Equal.sym(Bool, U32.is_eq(h, h), True{}, Q.eq.same(h)) : {Bool.or(U32.is_lt(h, h), Bool.and(_, U32.is_lt(l, r))) == U32.is_lt(l, r) : Bool}
  %Equal.sym(Bool, U32.is_lt(h, h), False{}, less.same(h)) : {Bool.or(_, U32.is_lt(l, r)) == U32.is_lt(l, r) : Bool}
  {==}

def word.lt(s: Bool, +c: Nat, +x: Word(c), +j: Nat, +y: Word(j), -b: Bool, +h: {Nat.is_le(c, Nms.n32()) == True{} : Bool}, +g: {Nat.is_le(j, Nms.n32()) == True{} : Bool}, +es: {Nat.is_eq(c, j) == s : Bool},
  e: {Nt.Rel.word(s, Nt.Rel.lt{}, Word.to_nat(c, x), Word.to_nat(j, y)) == Some{b} : Maybe<&2, Bool>}) -> {U321.Lt(Hw(c), U32{Sd.Word.resize(c, Nms.n32(), x)}, Hw(j), U32{Sd.Word.resize(j, Nms.n32(), y)}) == b : Bool}:
  match s:
    case True{}:
      %K.eq.nat(c, j, es) : {U321.Lt(Hw(c), U32{Sd.Word.resize(c, Nms.n32(), x)}, Hw(_), U32{Sd.Word.resize(j, Nms.n32(), y)}) == b : Bool}
      %Equal.sym(Bool, U321.Lt(Hw(c), U32{Sd.Word.resize(c, Nms.n32(), x)}, Hw(c), U32{Sd.Word.resize(j, Nms.n32(), y)}), U32.is_lt(U32{Sd.Word.resize(c, Nms.n32(), x)}, U32{Sd.Word.resize(j, Nms.n32(), y)}), same.lt(Hw(c), U32{Sd.Word.resize(c, Nms.n32(), x)}, U32{Sd.Word.resize(j, Nms.n32(), y)})) : {_ == b : Bool}
      %Equal.sym(Cmp, U32.cmp(U32{Sd.Word.resize(c, Nms.n32(), x)}, U32{Sd.Word.resize(j, Nms.n32(), y)}), Nat.cmp(Word.to_nat(c, x), Word.to_nat(j, y)), low.cmp(c, x, j, y, h, g)) : {Cmp.is_lt(_) == b : Bool}
      K.some.inj(Bool, Nat.is_lt(Word.to_nat(c, x), Word.to_nat(j, y)), b, e)
    case False{}:
      K.none.some(Bool, {U321.Lt(Hw(c), U32{Sd.Word.resize(c, Nms.n32(), x)}, Hw(j), U32{Sd.Word.resize(j, Nms.n32(), y)}) == b : Bool}, b, e)

# Tests
# -----

def run.if.none(ok: Bool) -> {Nt.Test.run.if(ok, None{}) == None{} : Maybe<&2, Bool>}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def rel.no(-G: Type, +r: Nt.Rel, +u: Nt.Wd, +y: Nt.Wd, -b: Bool, hno: {Nt.Wd.number(u) == None{} : Maybe<&2, Nt.Number>}, e: {Nt.Test.run(Nt.Test.rel{r}, u, y) == Some{b} : Maybe<&2, Bool>}) -> G:
  +e1 : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.rel{r}, Nt.Wd.sort(u)), None{}) == Some{b} : Maybe<&2, Bool>} = (%hno : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.rel{r}, Nt.Wd.sort(u)), Nt.Rel.maybe(r, _, Nt.Wd.number(y))) == Some{b} : Maybe<&2, Bool>}; e)
  K.none.some(Bool, G, b, (%run.if.none(Nt.Test.is_ok(Nt.Test.rel{r}, Nt.Wd.sort(u))) : {_ == Some{b} : Maybe<&2, Bool>}; e1))

def eq(x: Nt.Wd, +y: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, rx: Re.Is(n, x, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}:
  Vw.by(x, u => Re.Is(n, u, hx, lx) -> Re.Is(n, y, hy, ly) -> {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, u, y) == Some{b} : Maybe<&2, Bool>} -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool},
    +c => rx1 => ry1 => e1 => Cm.wd.some(7n, y, v => Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Wd.nat{c}, v), b, v => Re.Is(n, v, hy, ly) -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, e1, {==},
      +c2 => e2 => ry2 => Cm.on.is(n, Nt.Wd.nat{c}, Nt.Wd.nat{c2}, hx, lx, hy, ly, u1 => v1 => u2 => v2 => {Bool.and(U32.is_eq(u1, u2), U32.is_eq(v1, v2)) == b : Bool}, rx1, ry2,
        kx => ky => Equal.trans(Bool, Bool.and(U32.is_eq(Re.Hi(n, Nt.Wd.nat{c}), Re.Hi(n, Nt.Wd.nat{c2})), U32.is_eq(Re.Lw(n, Nt.Wd.nat{c}), Re.Lw(n, Nt.Wd.nat{c2}))), Nat.is_eq(c, c2), b, Equal.cong(Cmp, Bool, q => Cmp.is_eq(q), U32.cmp(U.U(c), U.U(c2)), Nat.cmp(c, c2), U.cmp(c, c2, Cm.nat.fits(c, n, kx), Cm.nat.fits(c2, n, ky))), K.some.inj(Bool, Nat.is_eq(c, c2), b, e2))))(ry1),
    +x0 => rx1 => ry1 => e1 => Cm.wd.some(9n, y, v => Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Wd.u32{x0}, v), b, v => Re.Is(n, v, hy, ly) -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, e1, {==},
      +x1 => e2 => ry2 => Cm.on.is(n, Nt.Wd.u32{x0}, Nt.Wd.u32{x1}, hx, lx, hy, ly, u1 => v1 => u2 => v2 => {Bool.and(U32.is_eq(u1, u2), U32.is_eq(v1, v2)) == b : Bool}, rx1, ry2,
        _ => _ => K.some.inj(Bool, U32.is_eq(U32{x0}, U32{x1}), b, e2)))(ry1),
    +c => +x0 => rx1 => ry1 => e1 => Cm.wd.some(8n, y, v => Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Wd.word{c, x0}, v), b, v => Re.Is(n, v, hy, ly) -> {Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, e1, {==},
      +c2 => +x1 => e2 => ry2 => Cm.on.is(n, Nt.Wd.word{c, x0}, Nt.Wd.word{c2, x1}, hx, lx, hy, ly, u1 => v1 => u2 => v2 => {Bool.and(U32.is_eq(u1, u2), U32.is_eq(v1, v2)) == b : Bool}, rx1, ry2,
        kx => ky => word.eq(Nat.is_eq(c, c2), c, x0, c2, x1, b, Kd.size(n, c, x0, kx), Kd.size(n, c2, x1, ky), {==}, e2)))(ry1),
    +u => hno => _ => _ => e1 => rel.no({Bool.and(U32.is_eq(hx, hy), U32.is_eq(lx, ly)) == b : Bool}, Nt.Rel.eq{}, u, y, b, hno, e1))(rx, ry, e)

def lt(x: Nt.Wd, +y: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, +hy: U32, +ly: U32, -b: Bool, rx: Re.Is(n, x, hx, lx), ry: Re.Is(n, y, hy, ly), e: {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Lt(hx, lx, hy, ly) == b : Bool}:
  Vw.by(x, u => Re.Is(n, u, hx, lx) -> Re.Is(n, y, hy, ly) -> {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, u, y) == Some{b} : Maybe<&2, Bool>} -> {U321.Lt(hx, lx, hy, ly) == b : Bool},
    +c => rx1 => ry1 => e1 => Cm.wd.some(7n, y, v => Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, Nt.Wd.nat{c}, v), b, v => Re.Is(n, v, hy, ly) -> {U321.Lt(hx, lx, hy, ly) == b : Bool}, e1, {==},
      +c2 => e2 => ry2 => Cm.on.is(n, Nt.Wd.nat{c}, Nt.Wd.nat{c2}, hx, lx, hy, ly, u1 => v1 => u2 => v2 => {U321.Lt(u1, v1, u2, v2) == b : Bool}, rx1, ry2,
        kx => ky => Equal.trans(Bool, U321.Lt(Re.Hi(n, Nt.Wd.nat{c}), Re.Lw(n, Nt.Wd.nat{c}), Re.Hi(n, Nt.Wd.nat{c2}), Re.Lw(n, Nt.Wd.nat{c2})), Nat.is_lt(c, c2), b, Equal.cong(Cmp, Bool, q => Cmp.is_lt(q), U32.cmp(U.U(c), U.U(c2)), Nat.cmp(c, c2), U.cmp(c, c2, Cm.nat.fits(c, n, kx), Cm.nat.fits(c2, n, ky))), K.some.inj(Bool, Nat.is_lt(c, c2), b, e2))))(ry1),
    +x0 => rx1 => ry1 => e1 => Cm.wd.some(9n, y, v => Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, Nt.Wd.u32{x0}, v), b, v => Re.Is(n, v, hy, ly) -> {U321.Lt(hx, lx, hy, ly) == b : Bool}, e1, {==},
      +x1 => e2 => ry2 => Cm.on.is(n, Nt.Wd.u32{x0}, Nt.Wd.u32{x1}, hx, lx, hy, ly, u1 => v1 => u2 => v2 => {U321.Lt(u1, v1, u2, v2) == b : Bool}, rx1, ry2,
        _ => _ => K.some.inj(Bool, U32.is_lt(U32{x0}, U32{x1}), b, e2)))(ry1),
    +c => +x0 => rx1 => ry1 => e1 => Cm.wd.some(8n, y, v => Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, Nt.Wd.word{c, x0}, v), b, v => Re.Is(n, v, hy, ly) -> {U321.Lt(hx, lx, hy, ly) == b : Bool}, e1, {==},
      +c2 => +x1 => e2 => ry2 => Cm.on.is(n, Nt.Wd.word{c, x0}, Nt.Wd.word{c2, x1}, hx, lx, hy, ly, u1 => v1 => u2 => v2 => {U321.Lt(u1, v1, u2, v2) == b : Bool}, rx1, ry2,
        kx => ky => word.lt(Nat.is_eq(c, c2), c, x0, c2, x1, b, Kd.size(n, c, x0, kx), Kd.size(n, c2, x1, ky), {==}, e2)))(ry1),
    +u => hno => _ => _ => e1 => rel.no({U321.Lt(hx, lx, hy, ly) == b : Bool}, Nt.Rel.lt{}, u, y, b, hno, e1))(rx, ry, e)

def bit.word(c: Nat, w: Word(c), +n: Nu.Nums, +hx: U32, +lx: U32, -y: Nt.Wd, -b: Bool, rx: Re.Is(n, Nt.Wd.word{c, w}, hx, lx), e: {Nt.Test.run(Nt.Test.rel{Nt.Rel.bit{}}, Nt.Wd.word{c, w}, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}:
  match c w:
    case 0n WNil{}: K.none.some(Bool, {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, b, e)
    case 1n++p WCon{+b0, +x0}:
      (_, (_, l1)) = rx
      %Equal.sym(U32, H.lo(H.W64(hx, lx)), lx, H.lo.of(hx, lx)) : {U321.Bit(_) == b : Bool}
      %Equal.sym(U32, lx, Re.Lw(n, Nt.Wd.word{1n+p, WCon{b0, x0}}), l1) : {U321.Bit(_) == b : Bool}
      K.some.inj(Bool, b0, b, e)

# the first bit of a Word is set
def bit(x: Nt.Wd, +n: Nu.Nums, +hx: U32, +lx: U32, -y: Nt.Wd, -b: Bool, rx: Re.Is(n, x, hx, lx), e: {Nt.Test.run(Nt.Test.rel{Nt.Rel.bit{}}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}:
  Cm.wd.some(8n, x, u => Nt.Test.run(Nt.Test.rel{Nt.Rel.bit{}}, u, y), b, u => Re.Is(n, u, hx, lx) -> {U321.Bit(H.lo(H.W64(hx, lx))) == b : Bool}, e, {==},
    +c => +w => e1 => rx1 => bit.word(c, w, n, hx, lx, y, b, rx1, e1))(rx)
