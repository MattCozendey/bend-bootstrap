# Two states of a lane on one memory have the same registers
# ==========================================================
#
# For ./lanes_limit.bend: the state of Native and the space of a call say both what the registers of a lane are. LEMMA bounds: what the limit says of the one it says of the other.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Code/impl.bend as Cd
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/num.bend as N
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/ops_base.bend as Ob
import ../../Link/proofs/ins_step.bend as Is
import ../../Link/proofs/tests.bend as Tt
import ./lanes_link.bend as Ln
import ./lanes_make_end.bend as Mk

def one(+x: U32, +y: U32, +m: Maybe<&2, U32>, a: {m == Some{x} : Maybe<&2, U32>}, b: {m == Some{y} : Maybe<&2, U32>}) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, m, Some{y}, Equal.sym(Maybe<&2, U32>, m, Some{x}, a), b))

def eq(+a: Nat, +b: Nat, +fa: {N.fits(Nm.n32(), a) == True{} : Bool}, +fb: {N.fits(Nm.n32(), b) == True{} : Bool}, +e: {Cd.Low8(a) == Cd.Low8(b) : U32}, +f: {U32.shrn(U32.from_nat(a), Nm.n29()) == U32.shrn(U32.from_nat(b), Nm.n29()) : U32}) -> {a == b : Nat}:
  +x = Cd.Low8(b)
  +y = U32.shrn(U32.from_nat(b), Nm.n29())
  K.eq.nat(a, b, (%Tt.adr.eq(a, b, fa, fb) : {_ == True{} : Bool};
    %Equal.sym(U32, U32.shrn(U32.from_nat(a), Nm.n29()), y, f) : {Bool.and(U32.is_eq(Cd.Low8(a), x), U32.is_eq(_, y)) == True{} : Bool};
    %Equal.sym(U32, Cd.Low8(a), x, e) : {Bool.and(U32.is_eq(_, x), U32.is_eq(y, y)) == True{} : Bool};
    %Equal.sym(Bool, U32.is_eq(x, x), True{}, Q.eq.same(x)) : {Bool.and(_, U32.is_eq(y, y)) == True{} : Bool};
    Q.eq.same(y)))

# LEMMA: one word of the memory is one address
def adr(+n: Lr.Nums, +a: Nat, +b: Nat, +v: Mm.Buffers, +i: Nat, ha: Ls.Has(n, Nt.Wd.adr{a}, v, 0, i), hb: Ls.Has(n, Nt.Wd.adr{b}, v, 0, i)) -> {a == b : Nat}:
  match ha hb:
    case Tuple{+lo, Tuple{+hi, Tuple{+r, Tuple{x, y}}}} Tuple{+l2, Tuple{+h2, Tuple{+r2, Tuple{x2, y2}}}}:
      +el = {one(lo, l2, Me.Read(v, 0, Ls.At(i)), x, x2) : {lo == l2 : U32}}
      +eh = {one(hi, h2, Me.Read(v, 0, U32.add(Ls.At(i), 1)), y, y2) : {hi == h2 : U32}}
      eq(a, b, Ob.adr.fits.of(n, a, lo, hi, r), Ob.adr.fits.of(n, b, l2, h2, r2),
        Equal.trans(U32, Cd.Low8(a), lo, Cd.Low8(b), Equal.sym(U32, lo, Cd.Low8(a), Is.wd.adr.lo(n, a, lo, hi, r)), Equal.trans(U32, lo, l2, Cd.Low8(b), el, Is.wd.adr.lo(n, b, l2, h2, r2))),
        Equal.trans(U32, U32.shrn(U32.from_nat(a), Nm.n29()), hi, U32.shrn(U32.from_nat(b), Nm.n29()), Equal.sym(U32, hi, U32.shrn(U32.from_nat(a), Nm.n29()), Mk.half(n, a, lo, hi, r)),
          Equal.trans(U32, hi, h2, U32.shrn(U32.from_nat(b), Nm.n29()), eh, Mk.half(n, b, l2, h2, r2))))

def moved(+y: Rt.Layout, +l: Nat, +m: Nat, +li: Nat, +to: Nat, +fu: Nat, +en: Nat, +hp: Nat, +fr: Nt.Wd, +t: Nt.Wd, +nx: Nt.Wd, +hp2: Nat, +fr2: Nt.Wd, +t2: Nt.Wd, +nx2: Nt.Wd, +li2: Nat, +to2: Nat, +fu2: Nat, +en2: Nat, a: {li == li2 : Nat}, b: {to == to2 : Nat}, c: {fu == fu2 : Nat}, d: {en == en2 : Nat},
  h: Gc.Lim.bounds(y, Gc.Lim.most{l, m}, Gc.Regs{hp, li, fr, t, to, fu, en, nx})) -> Gc.Lim.bounds(y, Gc.Lim.most{l, m}, Gc.Regs{hp2, li2, fr2, t2, to2, fu2, en2, nx2}):
  %a : Gc.Lim.bounds(y, Gc.Lim.most{l, m}, Gc.Regs{hp2, _, fr2, t2, to2, fu2, en2, nx2})
  %b : Gc.Lim.bounds(y, Gc.Lim.most{l, m}, Gc.Regs{hp2, li, fr2, t2, _, fu2, en2, nx2})
  %c : Gc.Lim.bounds(y, Gc.Lim.most{l, m}, Gc.Regs{hp2, li, fr2, t2, to, _, en2, nx2})
  %d : Gc.Lim.bounds(y, Gc.Lim.most{l, m}, Gc.Regs{hp2, li, fr2, t2, to, fu, _, nx2})
  h

# LEMMA
def bounds(+y: Rt.Layout, q: Gc.Lim, r: Gc.Regs, +us: List<&2, Nt.Wd>, r2: Gc.Regs, +us2: List<&2, Nt.Wd>, +n: Lr.Nums, +v: Mm.Buffers, a: Ls.Words(Ln.Regs(r, us), n, v, 0, 8n), b: Ls.Words(Ln.Regs(r2, us2), n, v, 0, 8n), h: Gc.Lim.bounds(y, q, r)) -> Gc.Lim.bounds(y, q, r2):
  match q r r2 a b h:
    case Gc.Lim.none{} _ _ _ _ _:
      Unit{}
    case Gc.Lim.most{+l, +m} Gc.Regs{+hp, +li, +fr, +t, +to, +fu, +en, +nx} Gc.Regs{+hp2, +li2, +fr2, +t2, +to2, +fu2, +en2, +nx2} Tuple{_, Tuple{+a1, Tuple{_, Tuple{_, Tuple{+a2, Tuple{+a3, Tuple{+a4, _}}}}}}} Tuple{_, Tuple{+b1, Tuple{_, Tuple{_, Tuple{+b2, Tuple{+b3, Tuple{+b4, _}}}}}}} h:
      moved(y, l, m, li, to, fu, en, hp, fr, t, nx, hp2, fr2, t2, nx2, li2, to2, fu2, en2, adr(n, li, li2, v, 9n, a1, b1), adr(n, to, to2, v, 12n, a2, b2), adr(n, fu, fu2, v, 13n, a3, b3), adr(n, en, en2, v, 14n, a4, b4), h)
