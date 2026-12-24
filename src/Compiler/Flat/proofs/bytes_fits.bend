# flat: what a bound on a plain code says
# =======================================
#
# Fits(r, .., b): the code of r and its blocks have at most b bytes, in a function of the class z.

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/sums.bend as U
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Link/impl.bend as Lk
import ../../Link/proofs/locals.bend as Lc
import ../../Naive/proofs/lin.bend as Li
import ../../Build/proofs/status_code.bend as Sc
import ../impl.bend as Fa
import ./bytes.bend as By
import ./bytes_num.bend as Nu
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

# Numbers
# -------

def sub.zero(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sub.le(a: Nat, b: Nat) -> {Nat.is_le(Nat.sub(a, b), 1n+Nat.sub(a, 1n+b)) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      %Equal.sym(Nat, Nat.sub(p, 0n), p, sub.zero(p)) : {Nat.is_le(p, _) == True{} : Bool}
      K.le.refl(p)
    case 1n+p 1n+q:
      sub.le(p, q)

def sub.none(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+(+p) 0n:
      K.ff({Nat.sub(1n+p, 0n) == 0n : Nat}, h)
    case 1n+p 1n+q:
      sub.none(p, q, h)

def min.r(a: Nat, b: Nat) -> {Nat.is_le(Nat.min(a, b), b) == True{} : Bool}:
  match a b:
    case 0n +c:
      K.le.of_zero(c)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      min.r(p, q)

def min.l(a: Nat, b: Nat) -> {Nat.is_le(Nat.min(a, b), a) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      {==}
    case 1n+p 1n+q:
      min.l(p, q)

def max.or(-P: Nat -> Data, a: Nat, b: Nat, h: P(a), g: P(b)) -> P(Nat.max(a, b)):
  match a b:
    case 0n _:
      g
    case 1n+_ 0n:
      h
    case 1n+(+p) 1n+(+q):
      max.or(x => P(1n+x), p, q, h, g)

def max.zero(a: Nat) -> {Nat.max(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def max.assoc(a: Nat, b: Nat, c: Nat) -> {Nat.max(a, Nat.max(b, c)) == Nat.max(Nat.max(a, b), c) : Nat}:
  match a b c:
    case 0n _ _:
      {==}
    case 1n+_ 0n _:
      {==}
    case 1n+_ 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q) 1n+(+r):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.max(p, Nat.max(q, r)), Nat.max(Nat.max(p, q), r), max.assoc(p, q, r))

# Locals
# ------

# how many locals there are at the end of the longest way of c
def Top(c: Nt.Ins, l: Nat) -> Nat:
  Lc.Last(c, l, 0n)

def end.max(+n: Nat, +x: Nat) -> {Nat.max(n, x) == Nat.max(Nat.max(n, 0n), x) : Nat}:
  %Equal.sym(Nat, Nat.max(n, 0n), n, max.zero(n)) : {Nat.max(n, x) == Nat.max(_, x) : Nat}
  {==}

def last.max(c: Nt.Ins, +n: Nat, +x: Nat) -> {Lc.Last(c, n, x) == Nat.max(Lc.Last(c, n, 0n), x) : Nat}:
  match c:
    case Nt.Ins.let{_, +d}:
      last.max(d, 1n+n, x)
    case Nt.Ins.if{_, _, _, +h, +m}:
      +a = Lc.Last(m, n, 0n)
      +b = Lc.Last(h, n, 0n)
      Equal.trans(Nat, Lc.Last(m, n, Lc.Last(h, n, x)), Nat.max(a, Lc.Last(h, n, x)), Nat.max(Lc.Last(m, n, b), x), last.max(m, n, Lc.Last(h, n, x)),
        (%Equal.sym(Nat, Lc.Last(h, n, x), Nat.max(b, x), last.max(h, n, x)) : {Nat.max(a, _) == Nat.max(Lc.Last(m, n, b), x) : Nat};
          (%Equal.sym(Nat, Lc.Last(m, n, b), Nat.max(a, b), last.max(m, n, b)) : {Nat.max(a, Nat.max(b, x)) == Nat.max(_, x) : Nat}; max.assoc(a, b, x) : {Nat.max(a, Nat.max(b, x)) == Nat.max(Lc.Last(m, n, b), x) : Nat})
          : {Nat.max(a, Lc.Last(h, n, x)) == Nat.max(Lc.Last(m, n, b), x) : Nat}))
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

def max.less(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.max(a, b) == b : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      K.ff({Nat.max(1n+p, 0n) == 0n : Nat}, h)
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.max(p, q), q, max.less(p, q, h))

def max.more(a: Nat, b: Nat, h: {Nat.is_le(b, a) == True{} : Bool}) -> {Nat.max(a, b) == a : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      K.ff({Nat.max(0n, 1n+q) == 0n : Nat}, h)
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.max(p, q), p, max.more(p, q, h))

def top.ge(+c: Nt.Ins, +l: Nat) -> {Nat.is_le(l, Top(c, l)) == True{} : Bool}:
  Lc.last.n(c, l, 0n)

def top.first(-o: Nt.Test, -a: Nt.Exp, -b: Nt.Exp, +h: Nt.Ins, +l: Nat) -> {Top(Nt.Ins.if{o, a, b, h, Sl.Ins.stuck()}, l) == Top(h, l) : Nat}:
  max.less(l, Top(h, l), top.ge(h, l))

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

def Cls.o(z: Cls) -> Nat:
  match z:
    case Cls.small{}:
      2n
    case Cls.mid{}:
      3n
    case Cls.large{}:
      5n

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

def go.less(z: Cls, +a: Nat, +m: Nat, +t: U32, +w: Pi.Reg, g: {Nat.is_le(a, m) == True{} : Bool}, h: Ok(Go(z, m, t, w))) -> Ok(Go(z, a, t, w)):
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
def dx.le(z: Cls, +l: Nat, +m: Nat, +t: U32, +w: Pi.Reg, h: Ok(Go(z, m, t, w)), g: {Nat.is_le(l, m) == True{} : Bool}) -> {Nat.is_le(In.Dx(l), Cls.r(z)) == True{} : Bool}:
  match z:
    case Cls.small{}:
      Nu.room7(l, N.fits.le(7n, l, 1n+m, K.le.succ(l, m, g), K.and.l(N.fits(7n, 1n+m), Homes(t, w, 1n), h)))
    case Cls.mid{}:
      Nu.room14(l, N.fits.le(14n, l, 1n+m, K.le.succ(l, m, g), K.and.l(N.fits(14n, 1n+m), Homes(t, w, 2n), h)))
    case Cls.large{}:
      In.any(U32.from_nat(l))

# a new local pays its index
def pay.mid(b: Bool, +l: Nat, +m: Nat, +e: {Nat.is_lt(l, 127n) == b : Bool}, d: {Nat.is_le(In.Dx(l), 2n) == True{} : Bool}) -> {Nat.is_le(Nat.add(1n+In.Dx(l), Gain(Cls.mid{}, l, m)), Nat.add(3n, Gain(Cls.mid{}, 1n+l, m))) == True{} : Bool}:
  match b:
    case True{}:
      Li.lin([In.Dx(l), Nat.sub(Nat.min(m, 127n), l), Nat.sub(Nat.min(m, 127n), 1n+l)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{2n}}, {==}, (Nu.room7(l, N.fits.le(7n, l, 127n, K.lt.weak(l, 127n, e), {==})), (sub.le(Nat.min(m, 127n), l), {==})))
    case False{}:
      %Equal.sym(Nat, Nat.sub(Nat.min(m, 127n), l), 0n, sub.none(Nat.min(m, 127n), l, K.le.trans(Nat.min(m, 127n), 127n, l, min.r(m, 127n), K.lt.not(l, 127n, e)))) : {Nat.is_le(Nat.add(1n+In.Dx(l), _), Nat.add(3n, Gain(Cls.mid{}, 1n+l, m))) == True{} : Bool}
      Li.lin([In.Dx(l), Gain(Cls.mid{}, 1n+l, m)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}, {==}, (d, {==}))

def pay.large(b: Bool, +l: Nat, +m: Nat, +e: {Nat.is_lt(l, 1671n) == b : Bool}, d: {Nat.is_le(In.Dx(l), 5n) == True{} : Bool}) -> {Nat.is_le(Nat.add(1n+In.Dx(l), Gain(Cls.large{}, l, m)), Nat.add(6n, Gain(Cls.large{}, 1n+l, m))) == True{} : Bool}:
  match b:
    case True{}:
      Li.lin([In.Dx(l), Nat.sub(Nat.min(m, 1671n), l), Nat.sub(Nat.min(m, 1671n), 1n+l)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Hy{3n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.mul{3n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{3n, Li.Ex.v{2n}}}, {==}, (Nu.room14(l, N.fits.le(14n, l, 1671n, K.lt.weak(l, 1671n, e), {==})), (sub.le(Nat.min(m, 1671n), l), {==})))
    case False{}:
      %Equal.sym(Nat, Nat.sub(Nat.min(m, 1671n), l), 0n, sub.none(Nat.min(m, 1671n), l, K.le.trans(Nat.min(m, 1671n), 1671n, l, min.r(m, 1671n), K.lt.not(l, 1671n, e)))) : {Nat.is_le(Nat.add(1n+In.Dx(l), Nat.mul(3n, _)), Nat.add(6n, Gain(Cls.large{}, 1n+l, m))) == True{} : Bool}
      Li.lin([In.Dx(l), Gain(Cls.large{}, 1n+l, m)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}, {==}, (d, {==}))

def pay(z: Cls, +l: Nat, +m: Nat, +t: U32, +w: Pi.Reg, h: Ok(Go(z, m, t, w)), g: {Nat.is_le(l, m) == True{} : Bool}) -> {Nat.is_le(Nat.add(1n+In.Dx(l), Gain(z, l, m)), Nat.add(1n+Cls.r(z), Gain(z, 1n+l, m))) == True{} : Bool}:
  match z:
    case Cls.small{}:
      Li.lin([In.Dx(l)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, {==}, (dx.le(Cls.small{}, l, m, t, w, h, g), {==}))
    case Cls.mid{}:
      pay.mid(Nat.is_lt(l, 127n), l, m, {==}, dx.le(Cls.mid{}, l, m, t, w, h, g))
    case Cls.large{}:
      pay.large(Nat.is_lt(l, 1671n), l, m, {==}, dx.le(Cls.large{}, l, m, t, w, h, g))

# what two ways give back, and the end of a code
def gain.split(+z: Cls, +l: Nat, +a: Nat, +b: Nat) -> {Nat.is_le(Gain(z, l, Nat.max(a, b)), Nat.add(Gain(z, l, a), Gain(z, l, b))) == True{} : Bool}:
  +x = Gain(z, l, a)
  +y = Gain(z, l, b)
  max.or(m => {Nat.is_le(Gain(z, l, m), Nat.add(x, y)) == True{} : Bool}, a, b, Li.lin([x, y], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}), Li.lin([x, y], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}))

def gain.end(z: Cls, +l: Nat) -> {Gain(z, l, Nat.max(l, 0n)) == 0n : Nat}:
  match z:
    case Cls.small{}:
      {==}
    case Cls.mid{}:
      %Equal.sym(Nat, Nat.max(l, 0n), l, max.zero(l)) : {Nat.sub(Nat.min(_, 127n), l) == 0n : Nat}
      %Equal.sym(Nat, Nat.sub(Nat.min(l, 127n), l), 0n, sub.none(Nat.min(l, 127n), l, min.l(l, 127n))) : {_ == 0n : Nat}
      {==}
    case Cls.large{}:
      %Equal.sym(Nat, Nat.max(l, 0n), l, max.zero(l)) : {Nat.mul(3n, Nat.sub(Nat.min(_, 1671n), l)) == 0n : Nat}
      %Equal.sym(Nat, Nat.sub(Nat.min(l, 1671n), l), 0n, sub.none(Nat.min(l, 1671n), l, min.l(l, 1671n))) : {Nat.mul(3n, _) == 0n : Nat}
      {==}

# New cells
# ---------

# each new cell has a local, and at most 24 bytes; late: there are some
def Cells(late: Bool, l: Nat, +p: Nat) -> Data:
  K.P2(Pi.Some(late, p), {Nat.is_le(p, Nat.mul(24n, l)) == True{} : Bool})

# so their bytes have 5 bits more than the locals
def cells.bits(+b: Nat, +l: Nat, +m: Nat, +p: Nat, +g: {Nat.is_le(l, m) == True{} : Bool}, +c: {Nat.is_le(p, Nat.mul(24n, l)) == True{} : Bool}, +f: Ok(N.fits(b, 1n+m))) -> Ok(N.fits(Nat.add(5n, b), Nat.add(p, 16n))):
  N.fits.le(Nat.add(5n, b), Nat.add(p, 16n), Nat.mul(24n, 1n+m), Li.lin([p, l, m], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{24n, Li.Ex.v{1n}}}, Li.Hy{24n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{16n}}, Li.Ex.mul{24n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, {==}, (c, (g, {==}))), U.fits.mul(5n, b, 24n, 1n+m, {==}, f))

def eights(p: Nat) -> {Nat.add(Nat.add(p, 8n), 8n) == Nat.add(p, 16n) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(q, 8n), 8n), Nat.add(q, 16n), eights(q))

def pend.small(+p: Nat, +f: Ok(N.fits(12n, Nat.add(p, 16n)))) -> Pi.Pend(2n, p):
  +f0 = {N.fits.le(12n, p, Nat.add(p, 16n), Li.lin([p], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{16n}}, {==}, {==}), f) : Ok(N.fits(12n, p))}
  +f8 = {N.fits.le(12n, Nat.add(p, 8n), Nat.add(p, 16n), Li.lin([p], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{16n}}, {==}, {==}), f) : Ok(N.fits(12n, Nat.add(p, 8n)))}
  ({==}, (Nu.signed13(p, N.fits.more(12n, 1n, p, f0)), (Nu.room14(p, N.fits.more(12n, 2n, p, f0)),
    ((%Equal.sym(U32, U32.add(U32.from_nat(p), 8), U32.from_nat(Nat.add(p, 8n)), U.add(p, 8n)) : {Nat.is_le(Lk.Uleb.room(_), 2n) == True{} : Bool}; Nu.room14(Nat.add(p, 8n), N.fits.more(12n, 2n, Nat.add(p, 8n), f8)) : {Nat.is_le(Lk.Uleb.room(U32.add(U32.from_nat(p), 8)), 2n) == True{} : Bool}),
      (%Equal.sym(U32, U32.add(U32.from_nat(p), 8), U32.from_nat(Nat.add(p, 8n)), U.add(p, 8n)) : {Nat.is_le(Lk.Uleb.room(U32.add(_, 8)), 2n) == True{} : Bool};
        (%Equal.sym(U32, U32.add(U32.from_nat(Nat.add(p, 8n)), 8), U32.from_nat(Nat.add(Nat.add(p, 8n), 8n)), U.add(Nat.add(p, 8n), 8n)) : {Nat.is_le(Lk.Uleb.room(_), 2n) == True{} : Bool};
          (%Equal.sym(Nat, Nat.add(Nat.add(p, 8n), 8n), Nat.add(p, 16n), eights(p)) : {Nat.is_le(Lk.Uleb.room(U32.from_nat(_)), 2n) == True{} : Bool}; Nu.room14(Nat.add(p, 16n), N.fits.more(12n, 2n, Nat.add(p, 16n), f)) : {Nat.is_le(Lk.Uleb.room(U32.from_nat(Nat.add(Nat.add(p, 8n), 8n))), 2n) == True{} : Bool})
          : {Nat.is_le(Lk.Uleb.room(U32.add(U32.from_nat(Nat.add(p, 8n)), 8)), 2n) == True{} : Bool})
        : {Nat.is_le(Lk.Uleb.room(U32.add(U32.add(U32.from_nat(p), 8), 8)), 2n) == True{} : Bool})))))

def pend.mid(+p: Nat, +f: Ok(N.fits(19n, Nat.add(p, 16n)))) -> Pi.Pend(3n, p):
  +f0 = {N.fits.le(19n, p, Nat.add(p, 16n), Li.lin([p], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{16n}}, {==}, {==}), f) : Ok(N.fits(19n, p))}
  +f8 = {N.fits.le(19n, Nat.add(p, 8n), Nat.add(p, 16n), Li.lin([p], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{16n}}, {==}, {==}), f) : Ok(N.fits(19n, Nat.add(p, 8n)))}
  ({==}, (Nu.signed20(p, N.fits.more(19n, 1n, p, f0)), (Nu.room21(p, N.fits.more(19n, 2n, p, f0)),
    ((%Equal.sym(U32, U32.add(U32.from_nat(p), 8), U32.from_nat(Nat.add(p, 8n)), U.add(p, 8n)) : {Nat.is_le(Lk.Uleb.room(_), 3n) == True{} : Bool}; Nu.room21(Nat.add(p, 8n), N.fits.more(19n, 2n, Nat.add(p, 8n), f8)) : {Nat.is_le(Lk.Uleb.room(U32.add(U32.from_nat(p), 8)), 3n) == True{} : Bool}),
      (%Equal.sym(U32, U32.add(U32.from_nat(p), 8), U32.from_nat(Nat.add(p, 8n)), U.add(p, 8n)) : {Nat.is_le(Lk.Uleb.room(U32.add(_, 8)), 3n) == True{} : Bool};
        (%Equal.sym(U32, U32.add(U32.from_nat(Nat.add(p, 8n)), 8), U32.from_nat(Nat.add(Nat.add(p, 8n), 8n)), U.add(Nat.add(p, 8n), 8n)) : {Nat.is_le(Lk.Uleb.room(_), 3n) == True{} : Bool};
          (%Equal.sym(Nat, Nat.add(Nat.add(p, 8n), 8n), Nat.add(p, 16n), eights(p)) : {Nat.is_le(Lk.Uleb.room(U32.from_nat(_)), 3n) == True{} : Bool}; Nu.room21(Nat.add(p, 16n), N.fits.more(19n, 2n, Nat.add(p, 16n), f)) : {Nat.is_le(Lk.Uleb.room(U32.from_nat(Nat.add(Nat.add(p, 8n), 8n))), 3n) == True{} : Bool})
          : {Nat.is_le(Lk.Uleb.room(U32.add(U32.from_nat(Nat.add(p, 8n)), 8)), 3n) == True{} : Bool})
        : {Nat.is_le(Lk.Uleb.room(U32.add(U32.add(U32.from_nat(p), 8), 8)), 3n) == True{} : Bool})))))

def pend.large(+p: Nat) -> Pi.Pend(5n, p):
  ({==}, (Nu.low(5n, U32.from_nat(p)), (In.any(U32.from_nat(p)), (In.any(U32.add(U32.from_nat(p), 8)), In.any(U32.add(U32.add(U32.from_nat(p), 8), 8))))))

def reg.ok(w: Pi.Reg, -r: Nat, h: Ok(Reg.small(w, r))) -> Pi.Reg.ok(w, r):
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
def ctx(z: Cls, -late: Bool, +l: Nat, +m: Nat, +t: U32, +w: Pi.Reg, +p: Nat, h: Ok(Go(z, m, t, w)), g: {Nat.is_le(l, m) == True{} : Bool}, c: Cells(late, l, p)) -> In.Ctx(Cls.r(z), Cls.o(z), late, t, w, p):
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

# what a new function takes: its code, 2 bytes for its size and 5 for the linker (bytes_spec.bend)
def Block.load(b: Fl.Block) -> Nat:
  7n+Sc.Fun.size(Em.Fun.put(Sl.Block.fun(b)))

def Load(bs: List<&2, Fl.Block>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{b, rest}:
      Nat.add(Block.load(b), Load(rest))

def Imp(a: Bool, b: Bool) -> Bool:
  Bool.or(Bool.not(a), b)

def imp.i(a: Bool, -b: Bool, f: @+h: Ok(a) -> Ok(b)) -> Ok(Imp(a, b)):
  match a:
    case True{}:
      f({==})
    case False{}:
      {==}

def imp.e(a: Bool, -b: Bool, h: Ok(Imp(a, b)), g: Ok(a)) -> Ok(b):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(Ok(b), g)

# a code of y bytes that asks for m words, whose locals go from l to e: with the blocks of s
# bytes it has at most b. A word of a cell has a local too, 32 of them one at least
def Within(m: Nat, +e: Nat, y: Nat, +z: Cls, +l: Nat, +t: U32, +w: Pi.Reg, +s: Nat, +b: Nat) -> Data:
  K.P2({Nat.is_le(Nat.add(m, Nat.mul(32n, l)), Nat.mul(32n, e)) == True{} : Bool}, K.P2({Nat.is_le(s, b) == True{} : Bool}, Ok(Imp(Go(z, e, t, w), Nat.is_le(Nat.add(Nat.add(y, Gain(z, l, e)), s), b)))))

def Gen.fits(g: Sl.Gen, +z: Cls, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +b: Nat) -> Data:
  match g:
    case Sl.Gen{+i, m}:
      Within(m, Top(i, l), In.Z(Em.Ins.put(i, U32.from_nat(l), Pi.Here(t, w, p))), z, l, t, w, s, b)

# the code of r in the environment of the n words es, with the frame k and l locals
def Fits(r: Fa.Flat, +z: Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +b: Nat) -> Data:
  match r:
    case Fa.Flat{c, bs, _}:
      Gen.fits(Sl.Code.gen(c, Sl.Env{n, es}, k, l), z, l, t, w, p, Load(bs), b)

# the blocks alone have no more
def load.of(g: Sl.Gen, -z: Cls, -l: Nat, -t: U32, -w: Pi.Reg, -p: Nat, -s: Nat, -b: Nat, h: Gen.fits(g, z, l, t, w, p, s, b)) -> {Nat.is_le(s, b) == True{} : Bool}:
  match g:
    case Sl.Gen{_, _}:
      (_, r) = h
      (i, _) = r
      i

# more room
def within.up(-m: Nat, +e: Nat, +y: Nat, +z: Cls, +l: Nat, +t: U32, +w: Pi.Reg, +s: Nat, +b: Nat, +c: Nat, h: Within(m, e, y, z, l, t, w, s, b), +g: {Nat.is_le(b, c) == True{} : Bool}) -> Within(m, e, y, z, l, t, w, s, c):
  (h1, h2) = h
  (h3, h4) = h2
  (h1, (K.le.trans(s, b, c, h3, g), imp.i(Go(z, e, t, w), Nat.is_le(Nat.add(Nat.add(y, Gain(z, l, e)), s), c), +i =>
    K.le.trans(Nat.add(Nat.add(y, Gain(z, l, e)), s), b, c, imp.e(Go(z, e, t, w), Nat.is_le(Nat.add(Nat.add(y, Gain(z, l, e)), s), b), h4, i), g))))

def gen.up(g: Sl.Gen, +z: Cls, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +b: Nat, +c: Nat, h: Gen.fits(g, z, l, t, w, p, s, b), e: {Nat.is_le(b, c) == True{} : Bool}) -> Gen.fits(g, z, l, t, w, p, s, c):
  match g:
    case Sl.Gen{+i, +m}:
      within.up(m, Top(i, l), In.Z(Em.Ins.put(i, U32.from_nat(l), Pi.Here(t, w, p))), z, l, t, w, s, b, c, h, e)

def up(r: Fa.Flat, +z: Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +b: Nat, +c: Nat, h: Fits(r, z, n, es, k, l, t, w, p, b), g: {Nat.is_le(b, c) == True{} : Bool}) -> Fits(r, z, n, es, k, l, t, w, p, c):
  match r:
    case Fa.Flat{+c0, +bs, _}:
      gen.up(Sl.Code.gen(c0, Sl.Env{n, es}, k, l), z, l, t, w, p, Load(bs), b, c, h, g)

# One instruction more
# --------------------

# a claim for a code of l1 locals gives one for an instruction before it: c more bytes, a more
# words. y and x: the bytes of both codes
def Step(+z: Cls, +l: Nat, +l1: Nat, +m: Nat, +t: U32, +w: Pi.Reg, +y: Nat, +x: Nat, +c: Nat) -> Data:
  Ok(Imp(Go(z, m, t, w), Nat.is_le(Nat.add(y, Gain(z, l, m)), Nat.add(c, Nat.add(x, Gain(z, l1, m))))))

def within.next(+a: Nat, +m: Nat, +z: Cls, +l: Nat, +l1: Nat, +e: Nat, +t: U32, +w: Pi.Reg, +y: Nat, +x: Nat, +s: Nat, +c: Nat, +b: Nat, h: Within(m, e, x, z, l1, t, w, s, b),
  r: {Nat.is_le(Nat.add(a, Nat.mul(32n, l)), Nat.mul(32n, l1)) == True{} : Bool}, +st: Step(z, l, l1, e, t, w, y, x, c)) -> Within(Nat.add(a, m), e, y, z, l, t, w, s, Nat.add(c, b)):
  (h1, h2) = h
  (h3, h4) = h2
  +g0 = Gain(z, l, e)
  +g1 = Gain(z, l1, e)
  (Li.lin([a, m, l, l1, e], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{32n, Li.Ex.v{3n}}}, Li.Ex.mul{32n, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{32n, Li.Ex.v{2n}}}, Li.Ex.mul{32n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.mul{32n, Li.Ex.v{2n}}}, Li.Ex.mul{32n, Li.Ex.v{4n}}, {==}, (h1, (r, {==}))),
    (Li.lin([s, b, c], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, {==}, (h3, {==})),
      imp.i(Go(z, e, t, w), Nat.is_le(Nat.add(Nat.add(y, g0), s), Nat.add(c, b)), +g =>
        Li.lin([y, g0, s, c, b, x, g1], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}, Li.Ex.v{2n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, {==}, (imp.e(Go(z, e, t, w), Nat.is_le(Nat.add(Nat.add(x, g1), s), b), h4, g), (imp.e(Go(z, e, t, w), Nat.is_le(Nat.add(y, g0), Nat.add(c, Nat.add(x, g1))), st, g), {==}))))))

# no result: a code can be so wherever its bound has room for it
def stuck.fits(+z: Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +b: Nat, +cs: Cells(late, l, p), +h: {Nat.is_le(Nat.add(Nat.add(2n, By.Late(late, Cls.r(z), Cls.o(z))), s), b) == True{} : Bool}) -> Gen.fits(Sl.Gen{Sl.Ins.stuck(), 0n}, z, l, t, w, p, s, b):
  +m = Nat.max(l, 0n)
  +y = In.Z(Em.Ins.put(Sl.Ins.stuck(), U32.from_nat(l), Pi.Here(t, w, p)))
  +q = By.Late(late, Cls.r(z), Cls.o(z))
  ((%Equal.sym(Nat, m, l, max.zero(l)) : {Nat.is_le(Nat.mul(32n, l), Nat.mul(32n, _)) == True{} : Bool}; K.le.refl(Nat.mul(32n, l)) : {Nat.is_le(Nat.mul(32n, l), Nat.mul(32n, m)) == True{} : Bool}),
    (Li.lin([q, s, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{1n}, Li.Ex.v{2n}, {==}, (h, {==})),
      imp.i(Go(z, m, t, w), Nat.is_le(Nat.add(Nat.add(y, Gain(z, l, m)), s), b), +g =>
        (%Equal.sym(Nat, Gain(z, l, m), 0n, gain.end(z, l)) : {Nat.is_le(Nat.add(Nat.add(y, _), s), b) == True{} : Bool};
          Li.lin([y, q, s, b], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{2n}}, Li.Ex.v{3n}, {==}, (In.stuck(Cls.r(z), Cls.o(z), late, l, t, w, p, Unit{}, ctx(z, late, l, m, t, w, p, g, top.ge(Sl.Ins.stuck(), l), cs)), (h, {==})))
          : {Nat.is_le(Nat.add(Nat.add(y, Gain(z, l, m)), s), b) == True{} : Bool}))))

# an instruction that ends a code: c bytes at most, when it binds no local
def end.fits(+i: Nt.Ins, +z: Cls, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +c: Nat, +e: {Top(i, l) == Nat.max(l, 0n) : Nat}, h: @+g: Ok(Go(z, l, t, w)) -> {Nat.is_le(In.Z(Em.Ins.put(i, U32.from_nat(l), Pi.Here(t, w, p))), c) == True{} : Bool}) ->
  Gen.fits(Sl.Gen{i, 0n}, z, l, t, w, p, s, Nat.add(c, s)):
  +m = Nat.max(l, 0n)
  +y = In.Z(Em.Ins.put(i, U32.from_nat(l), Pi.Here(t, w, p)))
  %Equal.sym(Nat, Top(i, l), m, e) : Within(0n, _, y, z, l, t, w, s, Nat.add(c, s))
  ((%Equal.sym(Nat, m, l, max.zero(l)) : {Nat.is_le(Nat.mul(32n, l), Nat.mul(32n, _)) == True{} : Bool}; K.le.refl(Nat.mul(32n, l)) : {Nat.is_le(Nat.mul(32n, l), Nat.mul(32n, m)) == True{} : Bool}),
    (Li.lin([c, s], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}),
      imp.i(Go(z, m, t, w), Nat.is_le(Nat.add(Nat.add(y, Gain(z, l, m)), s), Nat.add(c, s)), +g =>
        (%Equal.sym(Nat, Gain(z, l, m), 0n, gain.end(z, l)) : {Nat.is_le(Nat.add(Nat.add(y, _), s), Nat.add(c, s)) == True{} : Bool};
          Li.lin([y, c, s], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, {==}, (h(go.less(z, l, m, t, w, (%Equal.sym(Nat, m, l, max.zero(l)) : {Nat.is_le(l, _) == True{} : Bool}; K.le.refl(l) : {Nat.is_le(l, m) == True{} : Bool}), g)), {==}))
          : {Nat.is_le(Nat.add(Nat.add(y, Gain(z, l, m)), s), Nat.add(c, s)) == True{} : Bool}))))
