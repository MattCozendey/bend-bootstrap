# flat: what a bound on a plain code says
# =======================================
#
# Fits(r, .., b): the code of r and its blocks have at most b bytes, in a function of the class z.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/sums.bend as U
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Link/impl.bend as Lk
import ../../Link/proofs/locals.bend as Lc
import ../../../../Shared/proofs/lin.bend as L
import ../../Build/proofs/status_code.bend as Sc
import ../../../Flat/impl.bend as Fa
import ./bare.bend as Ba
import ../../../Flat/proofs/bytes.bend as By
import ./bytes_num.bend as Nu
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In
import ../../../../Shared/proofs/split.bend as Sz
import ../../../../Shared/proofs/arith.bend as A1
import ../../../Code/impl.bend as Im


def sub.le(a: Nat, b: Nat) -> K.Yes(Nat.is_le(Nat.sub(a, b), 1n+Nat.sub(a, 1n+b))):
  match a b:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      %Equal.sym(Nat, Nat.sub(p, 0n), p, Sz.nat(p, n => {Nat.sub(n, 0n) == n : Nat}, {==}, _ => {==})) : K.Yes(Nat.is_le(p, _))
      K.le.refl(p)
    case 1n+p 1n+q:
      sub.le(p, q)

def sub.none(a: Nat, b: Nat, h: K.Yes(Nat.is_le(a, b))) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      K.ff({Nat.sub(1n+p, 0n) == 0n : Nat}, h)
    case 1n+p 1n+q:
      sub.none(p, q, h)

def max.or(-P: Nat -> Data, a: Nat, b: Nat, h: P(a), g: P(b)) -> P(Nat.max(a, b)):
  match a b:
    case 0n _:
      g
    case 1n+_ 0n:
      h
    case 1n+(+p) 1n+(+q):
      max.or(x => P(1n+x), p, q, h, g)

# Locals
# ------

# how many locals there are at the end of the longest way of c
def Top(c: Nt.Ins, l: Nat) -> Nat:
  Lc.Last(c, l, 0n)

def end.max(+n: Nat, +x: Nat) -> {Nat.max(n, x) == Nat.max(Nat.max(n, 0n), x) : Nat}:
  %Equal.sym(Nat, Nat.max(n, 0n), n, A1.max.zero(n)) : {Nat.max(n, x) == Nat.max(_, x) : Nat}
  {==}

def last.max(c: Nt.Ins, +n: Nat, +x: Nat) -> {Lc.Last(c, n, x) == Nat.max(Lc.Last(c, n, 0n), x) : Nat}:
  match c:
    case Nt.Ins.let{_, +d}:
      last.max(d, 1n+n, x)
    case Nt.Ins.if{_, _, _, +h, +m}:
      +a = Lc.Last(m, n, 0n)
      +b = Lc.Last(h, n, 0n)
      -t2 = Nat.max(a, Nat.max(b, x))
      -t1 = Nat.max(Lc.Last(m, n, b), x)
      Equal.trans(Nat, Lc.Last(m, n, Lc.Last(h, n, x)), Nat.max(a, Lc.Last(h, n, x)), t1, last.max(m, n, Lc.Last(h, n, x)),
        (%Equal.sym(Nat, Lc.Last(h, n, x), Nat.max(b, x), last.max(h, n, x)) : {Nat.max(a, _) == t1 : Nat};
          (%Equal.sym(Nat, Lc.Last(m, n, b), Nat.max(a, b), last.max(m, n, b)) : {t2 == Nat.max(_, x) : Nat}; Equal.sym(Nat, Nat.max(Nat.max(a, b), x), t2, A1.max.assoc(a, b, x)) : {t2 == t1 : Nat})
          : {Nat.max(a, Lc.Last(h, n, x)) == t1 : Nat}))
    case Nt.Ins.cell{_, _, +d}:
      last.max(d, 1n+n, x)
    case Nt.Ins.call{_, _, +d}:
      last.max(d, 1n+n, x)
    case Nt.Ins.fix{_, _, _, _, _, _, +d}:
      last.max(d, 1n+n, x)
    case Nt.Ins.store{_, _, _, +d}:
      last.max(d, n, x)
    case Nt.Ins.set{_, _, +d}:
      last.max(d, n, x)
    case Nt.Ins.put{_, _, _, +d}:
      last.max(d, n, x)
    case Nt.Ins.grow{_, +d}:
      last.max(d, 1n+n, x)
    case Nt.Ins.jump{_, _}:
      end.max(n, x)
    case Nt.Ins.goto{_, _}:
      end.max(n, x)
    case Nt.Ins.ret{_}:
      end.max(n, x)
    case Nt.Ins.trap{}:
      end.max(n, x)
    case Nt.Ins.flat_grow{_, +d}:
      last.max(d, 1n+n, x)
    case Nt.Ins.flat_set{_, _, +d}:
      last.max(d, n, x)
    case Nt.Ins.flat_get{_, +d}:
      last.max(d, 1n+n, x)

# of two ways it is the longer one; a stuck way is not longer
def top.if(-o: Nt.Test, -a: Nt.Exp, -b: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +l: Nat) -> {Top(Nt.Ins.if{o, a, b, h, m}, l) == Nat.max(Top(m, l), Top(h, l)) : Nat}:
  last.max(m, l, Top(h, l))

def max.more(a: Nat, b: Nat, h: K.Yes(Nat.is_le(b, a))) -> {Nat.max(a, b) == a : Nat}:
  match a b:
    case _ 0n:
      {==}
    case 0n 1n+(+q):
      K.ff({Nat.max(0n, 1n+q) == 0n : Nat}, h)
    case 1n+(+p) 1n+(+q):
      %max.more(p, q, h) : {1n+Nat.max(p, q) == 1n+_ : Nat}
      {==}

def top.ge(+c: Nt.Ins, +l: Nat) -> K.Yes(Nat.is_le(l, Top(c, l))):
  Lc.last.n(c, l, 0n)

def top.first(-o: Nt.Test, -a: Nt.Exp, -b: Nt.Exp, +h: Nt.Ins, +l: Nat) -> {Top(Nt.Ins.if{o, a, b, h, Sl.Ins.stuck()}, l) == Top(h, l) : Nat}:
  A1.max.is(l, Top(h, l), top.ge(h, l))

# The class of a function
# -----------------------
#
# A function is small when its locals, with the two of Emit, are below 128, medium when they are
# below 16,384, and else large. The index of a local has then at most r bytes, and an offset into
# the new cells o.

type Cls is Data:
  Cls.small{}
  Cls.mid{}
  Cls.large{}

def Cls.r(z: Cls) -> Nat:
  match z:
    case Cls.small{}:
      1n
    case Cls.mid{}:
      2n
    case Cls.large{}:
      5n

def add.of2(z: Cls) -> Nat:
  Nat.add(6n, Nat.mul(2n, Cls.r(z)))


def Cls.o(z: Cls) -> Nat:
  match z:
    case Cls.small{}:
      2n
    case Cls.mid{}:
      3n
    case Cls.large{}:
      5n

def add.o2(+z: Cls) -> Nat:
  Nat.add(37n, Nat.add(Nat.mul(6n, Cls.r(z)), Nat.mul(4n, Cls.o(z))))


def Late.o(+z: Cls) -> Nat:
  By.Late(False{}, Cls.r(z), Cls.o(z))


def add.o(+z: Cls) -> Nat:
  Nat.add(27n, Nat.add(Nat.mul(4n, Cls.r(z)), Nat.mul(2n, Cls.o(z))))


def cost.r(d: Im.Code, +z: Cls, kn: List<&2, By.Know>, nk: Nat) -> Nat:
  By.Code.cost(d, Cls.r(z), Cls.o(z), By.Env.with(kn, [By.Know.loc(Cls.r(z))]), nk, True{})


def Late.r(late: Bool, +z: Cls) -> Nat:
  By.Late(late, Cls.r(z), Cls.o(z))

def add.of3(late: Bool, z: Cls, a: Nat, b: Nat) -> Nat:
  Nat.add(Late.r(late, z), Nat.add(a, b))


# what the new locals from l on give back, when there are m in the end: the indices below 127 of
# a medium function have a byte less than r, and those below 1671 of a large one 3 bytes
def Gain(z: Cls, +l: Nat, +m: Nat) -> Nat:
  match z:
    case Cls.small{}:
      0n
    case Cls.mid{}:
      Nat.sub(Nat.min(m, 127n), l)
    case Cls.large{}:
      Nat.mul(3n, Nat.sub(Nat.min(m, 1671n), l))

def Reg.small(w: Pi.Reg, r: Nat) -> Bool:
  match w:
    case Pi.Reg.global{}:
      True{}
    case Pi.Reg.local{h}:
      Nat.is_le(Lk.Uleb.room(h), r)

# the two locals of Emit
def Homes(t: U32, w: Pi.Reg, +r: Nat) -> Bool:
  Nat.is_le(Lk.Uleb.room(t), r) && Reg.small(w, r)

# whether a code is in a function of the class z: m locals in the end, and the two of Emit
def Go(z: Cls, m: Nat, t: U32, w: Pi.Reg) -> Bool:
  match z:
    case Cls.small{}:
      N.fits(7n, 1n+m) && Homes(t, w, 1n)
    case Cls.mid{}:
      N.fits(14n, 1n+m) && Homes(t, w, 2n)
    case Cls.large{}:
      True{}

def go.less(z: Cls, +a: Nat, +m: Nat, +t: U32, +w: Pi.Reg, g: K.Yes(Nat.is_le(a, m)), h: K.Yes(Go(z, m, t, w))) -> K.Yes(Go(z, a, t, w)):
  match z:
    case Cls.large{}:
      {==}
    case Cls.small{}:
      +i = h
      K.and.i(N.fits(7n, 1n+a), Homes(t, w, 1n), N.fits.le(7n, 1n+a, 1n+m, g, K.and.l(N.fits(7n, 1n+m), Homes(t, w, 1n), i)), K.and.r(N.fits(7n, 1n+m), Homes(t, w, 1n), i))
    case Cls.mid{}:
      +i = h
      K.and.i(N.fits(14n, 1n+a), Homes(t, w, 2n), N.fits.le(14n, 1n+a, 1n+m, g, K.and.l(N.fits(14n, 1n+m), Homes(t, w, 2n), i)), K.and.r(N.fits(14n, 1n+m), Homes(t, w, 2n), i))

# the index of a local
def dx.le(z: Cls, +l: Nat, +m: Nat, +t: U32, +w: Pi.Reg, h: K.Yes(Go(z, m, t, w)), g: K.Yes(Nat.is_le(l, m))) -> K.Yes(Nat.is_le(In.Dx(l), Cls.r(z))):
  match z:
    case Cls.small{}:
      Nu.room7(l, N.fits.le(7n, l, 1n+m, K.le.succ(l, m, g), K.and.l(N.fits(7n, 1n+m), Homes(t, w, 1n), h)))
    case Cls.mid{}:
      Nu.room14(l, N.fits.le(14n, l, 1n+m, K.le.succ(l, m, g), K.and.l(N.fits(14n, 1n+m), Homes(t, w, 2n), h)))
    case Cls.large{}:
      In.any(U32.from_nat(l))

def pay(z: Cls, +l: Nat, +m: Nat, +t: U32, +w: Pi.Reg, h: K.Yes(Go(z, m, t, w)), g: K.Yes(Nat.is_le(l, m))) -> K.Yes(Nat.is_le(Nat.add(1n+In.Dx(l), Gain(z, l, m)), Nat.add(1n+Cls.r(z), Gain(z, 1n+l, m)))):
  match z:
    case Cls.small{}:
      L.le([In.Dx(l)], [L.F{L.V{0n}, L.C{1n}}], L.P{L.P{L.C{1n}, L.V{0n}}, L.C{0n}}, L.P{L.C{2n}, L.C{0n}}, (dx.le(z, l, m, t, w, h, g), {==}))
    case Cls.mid{}:
      Sz.bool.of(Nat.is_lt(l, 127n), b => K.Yes(Nat.is_le(Nat.add(1n+In.Dx(l), Gain(Cls.mid{}, l, m)), Nat.add(3n, Gain(Cls.mid{}, 1n+l, m)))), +e => L.le([In.Dx(l), Nat.sub(Nat.min(m, 127n), l), Nat.sub(Nat.min(m, 127n), 1n+l)], [L.F{L.V{0n}, L.C{1n}}, L.F{L.V{1n}, L.P{L.C{1n}, L.V{2n}}}], L.p.P2(), L.P{L.C{3n}, L.V{2n}}, (Nu.room7(l, N.fits.le(7n, l, 127n, K.lt.weak(l, 127n, e), {==})), (sub.le(Nat.min(m, 127n), l), {==}))), e => (%Equal.sym(Nat, Nat.sub(Nat.min(m, 127n), l), 0n, sub.none(Nat.min(m, 127n), l, K.le.trans(Nat.min(m, 127n), 127n, l, A1.min.r(m, 127n), K.lt.not(l, 127n, e)))) : K.Yes(Nat.is_le(Nat.add(1n+In.Dx(l), _), Nat.add(3n, Gain(Cls.mid{}, 1n+l, m)))); L.le([In.Dx(l), Gain(Cls.mid{}, 1n+l, m)], [L.F{L.V{0n}, L.C{2n}}], L.P{L.P{L.C{1n}, L.V{0n}}, L.C{0n}}, L.P{L.C{3n}, L.V{1n}}, (dx.le(z, l, m, t, w, h, g), {==}))))
    case Cls.large{}:
      Sz.bool.of(Nat.is_lt(l, 1671n), b2 => K.Yes(Nat.is_le(Nat.add(1n+In.Dx(l), Gain(Cls.large{}, l, m)), Nat.add(6n, Gain(Cls.large{}, 1n+l, m)))), +e2 => L.le([In.Dx(l), Nat.sub(Nat.min(m, 1671n), l), Nat.sub(Nat.min(m, 1671n), 1n+l)], [L.F{L.V{0n}, L.C{2n}}, L.W{3n, L.V{1n}, L.P{L.C{1n}, L.V{2n}}}], L.P{L.P{L.C{1n}, L.V{0n}}, L.M{3n, L.V{1n}}}, L.P{L.C{6n}, L.M{3n, L.V{2n}}}, (Nu.room14(l, N.fits.le(14n, l, 1671n, K.lt.weak(l, 1671n, e2), {==})), (sub.le(Nat.min(m, 1671n), l), {==}))), e2 => (%Equal.sym(Nat, Nat.sub(Nat.min(m, 1671n), l), 0n, sub.none(Nat.min(m, 1671n), l, K.le.trans(Nat.min(m, 1671n), 1671n, l, A1.min.r(m, 1671n), K.lt.not(l, 1671n, e2)))) : K.Yes(Nat.is_le(Nat.add(1n+In.Dx(l), Nat.mul(3n, _)), Nat.add(6n, Gain(Cls.large{}, 1n+l, m)))); L.le([In.Dx(l), Gain(Cls.large{}, 1n+l, m)], [L.F{L.V{0n}, L.C{5n}}], L.P{L.P{L.C{1n}, L.V{0n}}, L.C{0n}}, L.P{L.C{6n}, L.V{1n}}, (dx.le(z, l, m, t, w, h, g), {==}))))

# what two ways give back, and the end of a code
def gain.split(+z: Cls, +l: Nat, +a: Nat, +b: Nat) -> K.Yes(Nat.is_le(Gain(z, l, Nat.max(a, b)), Nat.add(Gain(z, l, a), Gain(z, l, b)))):
  +x = Gain(z, l, a)
  +y = Gain(z, l, b)
  max.or(m => K.Yes(Nat.is_le(Gain(z, l, m), Nat.add(x, y))), a, b, L.le([x, y], Nil{}, L.V{0n}, L.P{L.V{0n}, L.V{1n}}, {==}), L.le([x, y], Nil{}, L.V{1n}, L.P{L.V{0n}, L.V{1n}}, {==}))

def gain.end(z: Cls, +l: Nat) -> {Gain(z, l, Nat.max(l, 0n)) == 0n : Nat}:
  match z:
    case Cls.small{}:
      {==}
    case Cls.mid{}:
      %Equal.sym(Nat, Nat.max(l, 0n), l, A1.max.zero(l)) : {Nat.sub(Nat.min(_, 127n), l) == 0n : Nat}
      %Equal.sym(Nat, Nat.sub(Nat.min(l, 127n), l), 0n, sub.none(Nat.min(l, 127n), l, A1.min.l(l, 127n))) : {_ == 0n : Nat}
      {==}
    case Cls.large{}:
      %Equal.sym(Nat, Nat.max(l, 0n), l, A1.max.zero(l)) : {Nat.mul(3n, Nat.sub(Nat.min(_, 1671n), l)) == 0n : Nat}
      %Equal.sym(Nat, Nat.sub(Nat.min(l, 1671n), l), 0n, sub.none(Nat.min(l, 1671n), l, A1.min.l(l, 1671n))) : {Nat.mul(3n, _) == 0n : Nat}
      {==}

# New cells
# ---------

# each new cell has a local, and at most 24 bytes; late: there are some
def Cells(late: Bool, l: Nat, +p: Nat) -> Data:
  K.P2(Pi.Some(late, p), K.Yes(Nat.is_le(p, Nat.mul(24n, l))))

# so their bytes have 5 bits more than the locals
def cells.bits(+b: Nat, +l: Nat, +m: Nat, +p: Nat, +g: K.Yes(Nat.is_le(l, m)), +c: K.Yes(Nat.is_le(p, Nat.mul(24n, l))), +f: K.Yes(N.fits(b, 1n+m))) -> K.Yes(N.fits(Nat.add(5n, b), Nat.add(p, 16n))):
  N.fits.le(Nat.add(5n, b), Nat.add(p, 16n), Nat.mul(24n, 1n+m), L.le([p, l, m], [L.F{L.V{0n}, L.M{24n, L.V{1n}}}, L.W{24n, L.V{1n}, L.V{2n}}], L.P{L.V{0n}, L.C{16n}}, L.M{24n, L.P{L.C{1n}, L.V{2n}}}, (c, (g, {==}))), U.fits.mul(5n, b, 24n, 1n+m, {==}, f))

def eights(p: Nat) -> {Nat.add(Nat.add(p, 8n), 8n) == Nat.add(p, 16n) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      %eights(q) : {1n+Nat.add(Nat.add(q, 8n), 8n) == 1n+_ : Nat}
      {==}

def pend.small(+p: Nat, +f: K.Yes(N.fits(12n, Nat.add(p, 16n)))) -> Pi.Pend(2n, p):
  -t3 = Nat.add(Nat.add(p, 8n), 8n)
  -t2 = U32.add(U32.from_nat(p), 8)
  -t1 = U32.from_nat(Nat.add(p, 8n))
  +f0 = {N.fits.le(12n, p, Nat.add(p, 16n), L.le([p], Nil{}, L.V{0n}, L.P{L.V{0n}, L.C{16n}}, {==}), f) : K.Yes(N.fits(12n, p))}
  +f8 = {N.fits.le(12n, Nat.add(p, 8n), Nat.add(p, 16n), L.le([p], Nil{}, L.P{L.V{0n}, L.C{8n}}, L.P{L.V{0n}, L.C{16n}}, {==}), f) : K.Yes(N.fits(12n, Nat.add(p, 8n)))}
  ({==}, (Nu.signed13(p, N.fits.more(12n, 1n, p, f0)), (Nu.room14(p, N.fits.more(12n, 2n, p, f0)),
    ((%Equal.sym(U32, t2, t1, U.add(p, 8n)) : K.Yes(Nat.is_le(Lk.Uleb.room(_), 2n)); Nu.room14(Nat.add(p, 8n), N.fits.more(12n, 2n, Nat.add(p, 8n), f8)) : K.Yes(Nat.is_le(Lk.Uleb.room(t2), 2n))),
      (%Equal.sym(U32, t2, t1, U.add(p, 8n)) : K.Yes(Nat.is_le(Lk.Uleb.room(U32.add(_, 8)), 2n));
        (%Equal.sym(U32, U32.add(t1, 8), U32.from_nat(t3), U.add(Nat.add(p, 8n), 8n)) : K.Yes(Nat.is_le(Lk.Uleb.room(_), 2n));
          (%Equal.sym(Nat, t3, Nat.add(p, 16n), eights(p)) : K.Yes(Nat.is_le(Lk.Uleb.room(U32.from_nat(_)), 2n)); Nu.room14(Nat.add(p, 16n), N.fits.more(12n, 2n, Nat.add(p, 16n), f)) : K.Yes(Nat.is_le(Lk.Uleb.room(U32.from_nat(t3)), 2n)))
          : K.Yes(Nat.is_le(Lk.Uleb.room(U32.add(t1, 8)), 2n)))
        : K.Yes(Nat.is_le(Lk.Uleb.room(U32.add(t2, 8)), 2n)))))))

def pend.mid(+p: Nat, +f: K.Yes(N.fits(19n, Nat.add(p, 16n)))) -> Pi.Pend(3n, p):
  -t3 = Nat.add(Nat.add(p, 8n), 8n)
  -t2 = U32.add(U32.from_nat(p), 8)
  -t1 = U32.from_nat(Nat.add(p, 8n))
  +f0 = {N.fits.le(19n, p, Nat.add(p, 16n), L.le([p], Nil{}, L.V{0n}, L.P{L.V{0n}, L.C{16n}}, {==}), f) : K.Yes(N.fits(19n, p))}
  +f8 = {N.fits.le(19n, Nat.add(p, 8n), Nat.add(p, 16n), L.le([p], Nil{}, L.P{L.V{0n}, L.C{8n}}, L.P{L.V{0n}, L.C{16n}}, {==}), f) : K.Yes(N.fits(19n, Nat.add(p, 8n)))}
  ({==}, (Nu.signed20(p, N.fits.more(19n, 1n, p, f0)), (Nu.room21(p, N.fits.more(19n, 2n, p, f0)),
    ((%Equal.sym(U32, t2, t1, U.add(p, 8n)) : K.Yes(Nat.is_le(Lk.Uleb.room(_), 3n)); Nu.room21(Nat.add(p, 8n), N.fits.more(19n, 2n, Nat.add(p, 8n), f8)) : K.Yes(Nat.is_le(Lk.Uleb.room(t2), 3n))),
      (%Equal.sym(U32, t2, t1, U.add(p, 8n)) : K.Yes(Nat.is_le(Lk.Uleb.room(U32.add(_, 8)), 3n));
        (%Equal.sym(U32, U32.add(t1, 8), U32.from_nat(t3), U.add(Nat.add(p, 8n), 8n)) : K.Yes(Nat.is_le(Lk.Uleb.room(_), 3n));
          (%Equal.sym(Nat, t3, Nat.add(p, 16n), eights(p)) : K.Yes(Nat.is_le(Lk.Uleb.room(U32.from_nat(_)), 3n)); Nu.room21(Nat.add(p, 16n), N.fits.more(19n, 2n, Nat.add(p, 16n), f)) : K.Yes(Nat.is_le(Lk.Uleb.room(U32.from_nat(t3)), 3n)))
          : K.Yes(Nat.is_le(Lk.Uleb.room(U32.add(t1, 8)), 3n)))
        : K.Yes(Nat.is_le(Lk.Uleb.room(U32.add(t2, 8)), 3n)))))))

def pend.large(+p: Nat) -> Pi.Pend(5n, p):
  ({==}, (Nu.low(5n, U32.from_nat(p)), (In.any(U32.from_nat(p)), (In.any(U32.add(U32.from_nat(p), 8)), In.any(U32.add(U32.add(U32.from_nat(p), 8), 8))))))

def reg.ok(w: Pi.Reg, -r: Nat, h: K.Yes(Reg.small(w, r))) -> Pi.Reg.ok(w, r):
  match w:
    case Pi.Reg.global{}:
      Unit{}
    case Pi.Reg.local{_}:
      h

def reg.any(w: Pi.Reg) -> Pi.Reg.ok(w, 5n):
  match w:
    case Pi.Reg.global{}:
      Unit{}
    case Pi.Reg.local{+h}:
      In.any(h)

# so the lemmas on the instructions hold there
def ctx(z: Cls, -late: Bool, +l: Nat, +m: Nat, +t: U32, +w: Pi.Reg, +p: Nat, h: K.Yes(Go(z, m, t, w)), g: K.Yes(Nat.is_le(l, m)), c: Cells(late, l, p)) -> In.Ctx(Cls.r(z), Cls.o(z), late, t, w, p):
  match z:
    case Cls.small{}:
      (some, few) = c
      +i = h
      +j = K.and.r(N.fits(7n, 1n+m), Homes(t, w, 1n), i)
      (K.and.l(Nat.is_le(Lk.Uleb.room(t), 1n), Reg.small(w, 1n), j), (reg.ok(w, 1n, K.and.r(Nat.is_le(Lk.Uleb.room(t), 1n), Reg.small(w, 1n), j)),
        (some, pend.small(p, cells.bits(7n, l, m, p, g, few, K.and.l(N.fits(7n, 1n+m), Homes(t, w, 1n), i))))))
    case Cls.mid{}:
      (some, few) = c
      +i = h
      +j = K.and.r(N.fits(14n, 1n+m), Homes(t, w, 2n), i)
      (K.and.l(Nat.is_le(Lk.Uleb.room(t), 2n), Reg.small(w, 2n), j), (reg.ok(w, 2n, K.and.r(Nat.is_le(Lk.Uleb.room(t), 2n), Reg.small(w, 2n), j)),
        (some, pend.mid(p, cells.bits(14n, l, m, p, g, few, K.and.l(N.fits(14n, 1n+m), Homes(t, w, 2n), i))))))
    case Cls.large{}:
      (some, _) = c
      (In.any(t), (reg.any(w), (some, pend.large(p))))
# Bounds
# ------


def Load(bs: List<&2, Fl.Block>) -> Nat:
  Ba.Load(bs)

def Imp(a: Bool, b: Bool) -> Bool:
  Bool.or(Bool.not(a), b)

def imp.i(a: Bool, -b: Bool, f: @+h: K.Yes(a) -> K.Yes(b)) -> K.Yes(Imp(a, b)):
  match a:
    case True{}:
      f({==})
    case False{}:
      {==}

def imp.e(a: Bool, -b: Bool, h: K.Yes(Imp(a, b)), g: K.Yes(a)) -> K.Yes(b):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(K.Yes(b), g)

# a code of y bytes that asks for m words, whose locals go from l to e: with the blocks of s
# bytes it has at most b. A word of a cell has a local too, 32 of them one at least
def Within(m: Nat, +e: Nat, y: Nat, +z: Cls, +l: Nat, +t: U32, +w: Pi.Reg, +s: Nat, +b: Nat) -> Data:
  K.P2(K.Yes(Nat.is_le(Nat.add(m, Nat.mul(32n, l)), Nat.mul(32n, e))), K.P2(K.Yes(Nat.is_le(s, b)), K.Yes(Imp(Go(z, e, t, w), Nat.is_le(Nat.add(Nat.add(y, Gain(z, l, e)), s), b)))))

def Gen.fits(g: Sl.Gen, +z: Cls, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +b: Nat) -> Data:
  match g:
    case Sl.Gen{+i, m}:
      Within(m, Top(i, l), In.z.put(i, l, t, w, p), z, l, t, w, s, b)

# the code of r in the environment of the n words es, with the frame k and l locals
def Fits(r: Fa.Flat, +z: Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +b: Nat) -> Data:
  match r:
    case Fa.Flat{c, bs, _}:
      Gen.fits(Sl.Code.gen(c, Sl.Env{n, es}, k, l), z, l, t, w, p, Load(bs), b)

# the blocks alone have no more
def load.of(g: Sl.Gen, -z: Cls, -l: Nat, -t: U32, -w: Pi.Reg, -p: Nat, -s: Nat, -b: Nat, h: Gen.fits(g, z, l, t, w, p, s, b)) -> K.Yes(Nat.is_le(s, b)):
  match g:
    case Sl.Gen{_, _}:
      (_, r) = h
      (i, _) = r
      i

# more room
def within.up(-m: Nat, +e: Nat, +y: Nat, +z: Cls, +l: Nat, +t: U32, +w: Pi.Reg, +s: Nat, +b: Nat, +c: Nat, h: Within(m, e, y, z, l, t, w, s, b), +g: K.Yes(Nat.is_le(b, c))) -> Within(m, e, y, z, l, t, w, s, c):
  (h1, h2) = h
  (h3, h4) = h2
  (h1, (K.le.trans(s, b, c, h3, g), imp.i(Go(z, e, t, w), Nat.is_le(Nat.add(Nat.add(y, Gain(z, l, e)), s), c), +i =>
    K.le.trans(Nat.add(Nat.add(y, Gain(z, l, e)), s), b, c, imp.e(Go(z, e, t, w), Nat.is_le(Nat.add(Nat.add(y, Gain(z, l, e)), s), b), h4, i), g))))

def gen.up(g: Sl.Gen, +z: Cls, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +b: Nat, +c: Nat, h: Gen.fits(g, z, l, t, w, p, s, b), e: K.Yes(Nat.is_le(b, c))) -> Gen.fits(g, z, l, t, w, p, s, c):
  match g:
    case Sl.Gen{+i, +m}:
      within.up(m, Top(i, l), In.z.put(i, l, t, w, p), z, l, t, w, s, b, c, h, e)

def up(r: Fa.Flat, +z: Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +b: Nat, +c: Nat, h: Fits(r, z, n, es, k, l, t, w, p, b), g: K.Yes(Nat.is_le(b, c))) -> Fits(r, z, n, es, k, l, t, w, p, c):
  match r:
    case Fa.Flat{+c0, +bs, _}:
      gen.up(Sl.Code.gen(c0, Sl.Env{n, es}, k, l), z, l, t, w, p, Load(bs), b, c, h, g)

# One instruction more
# --------------------

# a claim for a code of l1 locals gives one for an instruction before it: c more bytes, a more
# words. y and x: the bytes of both codes
def Step(+z: Cls, +l: Nat, +l1: Nat, +m: Nat, +t: U32, +w: Pi.Reg, +y: Nat, +x: Nat, +c: Nat) -> Data:
  K.Yes(Imp(Go(z, m, t, w), Nat.is_le(Nat.add(y, Gain(z, l, m)), Nat.add(c, Nat.add(x, Gain(z, l1, m))))))

def within.next(+a: Nat, +m: Nat, +z: Cls, +l: Nat, +l1: Nat, +e: Nat, +t: U32, +w: Pi.Reg, +y: Nat, +x: Nat, +s: Nat, +c: Nat, +b: Nat, h: Within(m, e, x, z, l1, t, w, s, b),
  r: K.Yes(Nat.is_le(Nat.add(a, Nat.mul(32n, l)), Nat.mul(32n, l1))), +st: Step(z, l, l1, e, t, w, y, x, c)) -> Within(Nat.add(a, m), e, y, z, l, t, w, s, Nat.add(c, b)):
  (h1, h2) = h
  (h3, h4) = h2
  +g0 = Gain(z, l, e)
  +g1 = Gain(z, l1, e)
  (L.le([a, m, l, l1, e], [L.F{L.P{L.V{1n}, L.M{32n, L.V{3n}}}, L.M{32n, L.V{4n}}}, L.F{L.P{L.V{0n}, L.M{32n, L.V{2n}}}, L.M{32n, L.V{3n}}}], L.P{L.P{L.V{0n}, L.V{1n}}, L.M{32n, L.V{2n}}}, L.M{32n, L.V{4n}}, (h1, (r, {==}))),
    (L.le([s, b, c], [L.F{L.V{0n}, L.V{1n}}], L.V{0n}, L.P{L.V{2n}, L.V{1n}}, (h3, {==})),
      imp.i(Go(z, e, t, w), Nat.is_le(Nat.add(Nat.add(y, g0), s), Nat.add(c, b)), +g =>
        L.le([y, g0, s, c, b, x, g1], [L.F{L.P{L.P{L.V{5n}, L.V{6n}}, L.V{2n}}, L.V{4n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{3n}, L.P{L.V{5n}, L.V{6n}}}}], L.p.P3(), L.P{L.V{3n}, L.V{4n}}, (imp.e(Go(z, e, t, w), Nat.is_le(Nat.add(Nat.add(x, g1), s), b), h4, g), (imp.e(Go(z, e, t, w), Nat.is_le(Nat.add(y, g0), Nat.add(c, Nat.add(x, g1))), st, g), {==}))))))

# no result: a code can be so wherever its bound has room for it
def stuck.fits(+z: Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +b: Nat, +cs: Cells(late, l, p), +h: K.Yes(Nat.is_le(Nat.add(Nat.add(2n, Late.r(late, z)), s), b))) -> Gen.fits(Sl.Gen{Sl.Ins.stuck(), 0n}, z, l, t, w, p, s, b):
  +m = Nat.max(l, 0n)
  +y = In.Z(Em.Ins.put(Sl.Ins.stuck(), U32.from_nat(l), Pi.Here(t, w, p)))
  -t1 = Nat.is_le(Nat.add(Nat.add(y, Gain(z, l, m)), s), b)
  +q = Late.r(late, z)
  ((%Equal.sym(Nat, m, l, A1.max.zero(l)) : K.Yes(Nat.is_le(Nat.mul(32n, l), Nat.mul(32n, _))); K.le.refl(Nat.mul(32n, l)) : K.Yes(Nat.is_le(Nat.mul(32n, l), Nat.mul(32n, m)))),
    (L.le([q, s, b], [L.F{L.p.P9(), L.V{2n}}], L.V{1n}, L.V{2n}, (h, {==})),
      imp.i(Go(z, m, t, w), t1, +g =>
        (%Equal.sym(Nat, Gain(z, l, m), 0n, gain.end(z, l)) : K.Yes(Nat.is_le(Nat.add(Nat.add(y, _), s), b));
          L.le([y, q, s, b], [L.F{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.F{L.P{L.P{L.C{2n}, L.V{1n}}, L.V{2n}}, L.V{3n}}], L.P{L.P{L.V{0n}, L.C{0n}}, L.V{2n}}, L.V{3n}, (In.stuck(Cls.r(z), Cls.o(z), late, l, t, w, p, Unit{}, ctx(z, late, l, m, t, w, p, g, top.ge(Sl.Ins.stuck(), l), cs)), (h, {==})))
          : K.Yes(t1)))))

# an instruction that ends a code: c bytes at most, when it binds no local
def end.fits(+i: Nt.Ins, +z: Cls, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +c: Nat, +e: {Top(i, l) == Nat.max(l, 0n) : Nat}, h: @+g: K.Yes(Go(z, l, t, w)) -> K.Yes(Nat.is_le(In.z.put(i, l, t, w, p), c))) ->
  Gen.fits(Sl.Gen{i, 0n}, z, l, t, w, p, s, Nat.add(c, s)):
  +m = Nat.max(l, 0n)
  +y = In.z.put(i, l, t, w, p)
  -t1 = Nat.is_le(Nat.add(Nat.add(y, Gain(z, l, m)), s), Nat.add(c, s))
  %Equal.sym(Nat, Top(i, l), m, e) : Within(0n, _, y, z, l, t, w, s, Nat.add(c, s))
  ((%Equal.sym(Nat, m, l, A1.max.zero(l)) : K.Yes(Nat.is_le(Nat.mul(32n, l), Nat.mul(32n, _))); K.le.refl(Nat.mul(32n, l)) : K.Yes(Nat.is_le(Nat.mul(32n, l), Nat.mul(32n, m)))),
    (L.le([c, s], Nil{}, L.V{1n}, L.P{L.V{0n}, L.V{1n}}, {==}),
      imp.i(Go(z, m, t, w), t1, +g =>
        (%Equal.sym(Nat, Gain(z, l, m), 0n, gain.end(z, l)) : K.Yes(Nat.is_le(Nat.add(Nat.add(y, _), s), Nat.add(c, s)));
          L.le([y, c, s], [L.F{L.V{0n}, L.V{1n}}], L.P{L.P{L.V{0n}, L.C{0n}}, L.V{2n}}, L.P{L.V{1n}, L.V{2n}}, (h(go.less(z, l, m, t, w, (%Equal.sym(Nat, m, l, A1.max.zero(l)) : K.Yes(Nat.is_le(l, _)); K.le.refl(l) : K.Yes(Nat.is_le(l, m))), g)), {==}))
          : K.Yes(t1)))))
