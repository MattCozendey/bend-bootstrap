# flat: what a bound on a plain code says
# =======================================
#
# Fits(r, .., b): the code of r and its blocks have at most b bytes, in a function of the class z.

import Base
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Link/impl.bend as Lk
import ../../Link/proofs/codes.bend as Cd
import ../../Link/proofs/locals.bend as Lc
import ../../../../Shared/proofs/lin.bend as Li
import ../../Build/proofs/status_code.bend as Sc
import ../../../../Compiler/Flat/impl.bend as Fa
import ./bare.bend as Ba
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ./bytes_num.bend as Nu
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In
import ../../../../Shared/proofs/nums.bend as Nms

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

# Numbers
# -------

def sub.le(a: Nat, b: Nat) -> {Nat.is_le(Nat.sub(a, b), 1n+Nat.sub(a, 1n+b)) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      %Equal.sym(Nat, Nat.sub(p, 0n), p, K.sub.zero(p)) : {Nat.is_le(p, _) == True{} : Bool}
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

# Locals
# ------

# how many locals there are at the end of the longest way of c
def Top(c: Nt.Ins, l: Nat) -> Nat:
  Lc.Last(c, l, 0n)

def end.max(+n: Nat, +x: Nat) -> {Nat.max(n, x) == Nat.max(Nat.max(n, 0n), x) : Nat}:
  %Equal.sym(Nat, Nat.max(n, 0n), n, Mx.max.zero(n)) : {Nat.max(n, x) == Nat.max(_, x) : Nat}
  {==}

def layout.max(c: Cd.Layout, +n: Nat, +x: Nat) -> {Lc.Layout.last(c, n, x) == Nat.max(Lc.Layout.last(c, n, 0n), x) : Nat}:
  match c:
    case Cd.Layout.bind{+d}:
      layout.max(d, 1n+n, x)
    case Cd.Layout.branch{+h, +m}:
      +a = Lc.Layout.last(m, n, 0n)
      +b = Lc.Layout.last(h, n, 0n)
      Equal.trans(Nat, Lc.Layout.last(m, n, Lc.Layout.last(h, n, x)), Nat.max(a, Lc.Layout.last(h, n, x)), Nat.max(Lc.Layout.last(m, n, b), x), layout.max(m, n, Lc.Layout.last(h, n, x)),
        (%Equal.sym(Nat, Lc.Layout.last(h, n, x), Nat.max(b, x), layout.max(h, n, x)) : {Nat.max(a, _) == Nat.max(Lc.Layout.last(m, n, b), x) : Nat};
          (%Equal.sym(Nat, Lc.Layout.last(m, n, b), Nat.max(a, b), layout.max(m, n, b)) : {Nat.max(a, Nat.max(b, x)) == Nat.max(_, x) : Nat}; Mx.max.assoc(a, b, x) : {Nat.max(a, Nat.max(b, x)) == Nat.max(Lc.Layout.last(m, n, b), x) : Nat})
          : {Nat.max(a, Lc.Layout.last(h, n, x)) == Nat.max(Lc.Layout.last(m, n, b), x) : Nat}))
    case Cd.Layout.cell{+d}:
      layout.max(d, 1n+n, x)
    case Cd.Layout.end{}:
      end.max(n, x)

def last.max(c: Nt.Ins, +n: Nat, +x: Nat) -> {Lc.Last(c, n, x) == Nat.max(Lc.Last(c, n, 0n), x) : Nat}:
  layout.max(Cd.Layout.of(c), n, x)

# of two ways it is the longer one; a stuck way is not longer
def top.if(-o: Nt.Test, -a: Nt.Exp, -b: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +l: Nat) -> {Top(Nt.Ins.if{o, a, b, h, m}, l) == Nat.max(Top(m, l), Top(h, l)) : Nat}:
  last.max(m, l, Top(h, l))

def top.ge(+c: Nt.Ins, +l: Nat) -> {Nat.is_le(l, Top(c, l)) == True{} : Bool}:
  Lc.last.n(c, l, 0n)

def top.first(-o: Nt.Test, -a: Nt.Exp, -b: Nt.Exp, +h: Nt.Ins, +l: Nat) -> {Top(Nt.Ins.if{o, a, b, h, Sl.Ins.stuck()}, l) == Top(h, l) : Nat}:
  Mx.max.less(l, Top(h, l), top.ge(h, l))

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
      Nat.sub(Nat.min(m, Nms.n127()), l)
    case Cls.large{}:
      Nat.mul(3n, Nat.sub(Nat.min(m, Nms.n1671()), l))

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

def go.less.of(+b: Nat, +r: Nat, +a: Nat, +m: Nat, +t: U32, +w: Pi.Reg, g: {Nat.is_le(a, m) == True{} : Bool}, +i: Ok(N.fits(b, 1n+m) && Homes(t, w, r))) -> Ok(N.fits(b, 1n+a) && Homes(t, w, r)):
  K.and.i(N.fits(b, 1n+a), Homes(t, w, r), N.fits.le(b, 1n+a, 1n+m, g, K.and.l(N.fits(b, 1n+m), Homes(t, w, r), i)), K.and.r(N.fits(b, 1n+m), Homes(t, w, r), i))

def go.less(z: Cls, +a: Nat, +m: Nat, +t: U32, +w: Pi.Reg, g: {Nat.is_le(a, m) == True{} : Bool}, h: Ok(Go(z, m, t, w))) -> Ok(Go(z, a, t, w)):
  match z:
    case Cls.large{}:
      {==}
    case Cls.small{}:
      go.less.of(7n, 1n, a, m, t, w, g, h)
    case Cls.mid{}:
      go.less.of(14n, 2n, a, m, t, w, g, h)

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
def pay.mid(b: Bool, +l: Nat, +m: Nat, +e: {Nat.is_lt(l, Nms.n127()) == b : Bool}, d: {Nat.is_le(In.Dx(l), 2n) == True{} : Bool}) -> {Nat.is_le(Nat.add(1n+In.Dx(l), Gain(Cls.mid{}, l, m)), Nat.add(3n, Gain(Cls.mid{}, 1n+l, m))) == True{} : Bool}:
  match b:
    case True{}:
      Li.lin([In.Dx(l), Nat.sub(Nat.min(m, Nms.n127()), l), Nat.sub(Nat.min(m, Nms.n127()), 1n+l)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{2n}}, {==}, (Nu.room7(l, N.fits.le(7n, l, Nms.n127(), K.lt.weak(l, Nms.n127(), e), {==})), (sub.le(Nat.min(m, Nms.n127()), l), {==})))
    case False{}:
      %Equal.sym(Nat, Nat.sub(Nat.min(m, Nms.n127()), l), 0n, sub.none(Nat.min(m, Nms.n127()), l, K.le.trans(Nat.min(m, Nms.n127()), Nms.n127(), l, Mx.min.r(m, Nms.n127()), K.lt.not(l, Nms.n127(), e)))) : {Nat.is_le(Nat.add(1n+In.Dx(l), _), Nat.add(3n, Gain(Cls.mid{}, 1n+l, m))) == True{} : Bool}
      Li.lin([In.Dx(l), Gain(Cls.mid{}, 1n+l, m)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}, {==}, (d, {==}))

def pay.large(b: Bool, +l: Nat, +m: Nat, +e: {Nat.is_lt(l, Nms.n1671()) == b : Bool}, d: {Nat.is_le(In.Dx(l), 5n) == True{} : Bool}) -> {Nat.is_le(Nat.add(1n+In.Dx(l), Gain(Cls.large{}, l, m)), Nat.add(6n, Gain(Cls.large{}, 1n+l, m))) == True{} : Bool}:
  match b:
    case True{}:
      Li.lin([In.Dx(l), Nat.sub(Nat.min(m, Nms.n1671()), l), Nat.sub(Nat.min(m, Nms.n1671()), 1n+l)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Hy{3n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.mul{3n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{3n, Li.Ex.v{2n}}}, {==}, (Nu.room14(l, N.fits.le(14n, l, Nms.n1671(), K.lt.weak(l, Nms.n1671(), e), {==})), (sub.le(Nat.min(m, Nms.n1671()), l), {==})))
    case False{}:
      %Equal.sym(Nat, Nat.sub(Nat.min(m, Nms.n1671()), l), 0n, sub.none(Nat.min(m, Nms.n1671()), l, K.le.trans(Nat.min(m, Nms.n1671()), Nms.n1671(), l, Mx.min.r(m, Nms.n1671()), K.lt.not(l, Nms.n1671(), e)))) : {Nat.is_le(Nat.add(1n+In.Dx(l), Nat.mul(3n, _)), Nat.add(6n, Gain(Cls.large{}, 1n+l, m))) == True{} : Bool}
      Li.lin([In.Dx(l), Gain(Cls.large{}, 1n+l, m)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}, {==}, (d, {==}))

def pay(z: Cls, +l: Nat, +m: Nat, +t: U32, +w: Pi.Reg, h: Ok(Go(z, m, t, w)), g: {Nat.is_le(l, m) == True{} : Bool}) -> {Nat.is_le(Nat.add(1n+In.Dx(l), Gain(z, l, m)), Nat.add(1n+Cls.r(z), Gain(z, 1n+l, m))) == True{} : Bool}:
  match z:
    case Cls.small{}:
      Li.lin([In.Dx(l)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{1n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.k{0n}}, {==}, (dx.le(Cls.small{}, l, m, t, w, h, g), {==}))
    case Cls.mid{}:
      pay.mid(Nat.is_lt(l, Nms.n127()), l, m, {==}, dx.le(Cls.mid{}, l, m, t, w, h, g))
    case Cls.large{}:
      pay.large(Nat.is_lt(l, Nms.n1671()), l, m, {==}, dx.le(Cls.large{}, l, m, t, w, h, g))

# what two ways give back, and the end of a code
def gain.split(+z: Cls, +l: Nat, +a: Nat, +b: Nat) -> {Nat.is_le(Gain(z, l, Nat.max(a, b)), Nat.add(Gain(z, l, a), Gain(z, l, b))) == True{} : Bool}:
  +x = Gain(z, l, a)
  +y = Gain(z, l, b)
  Mx.max.or(m => {Nat.is_le(Gain(z, l, m), Nat.add(x, y)) == True{} : Bool}, a, b, Li.lin([x, y], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}), Li.lin([x, y], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}))

def gain.end(z: Cls, +l: Nat) -> {Gain(z, l, Nat.max(l, 0n)) == 0n : Nat}:
  match z:
    case Cls.small{}:
      {==}
    case Cls.mid{}:
      %Equal.sym(Nat, Nat.max(l, 0n), l, Mx.max.zero(l)) : {Nat.sub(Nat.min(_, Nms.n127()), l) == 0n : Nat}
      sub.none(Nat.min(l, Nms.n127()), l, Mx.min.l(l, Nms.n127()))
    case Cls.large{}:
      %Equal.sym(Nat, Nat.max(l, 0n), l, Mx.max.zero(l)) : {Nat.mul(3n, Nat.sub(Nat.min(_, Nms.n1671()), l)) == 0n : Nat}
      %Equal.sym(Nat, Nat.sub(Nat.min(l, Nms.n1671()), l), 0n, sub.none(Nat.min(l, Nms.n1671()), l, Mx.min.l(l, Nms.n1671()))) : {Nat.mul(3n, _) == 0n : Nat}
      {==}

# New cells
# ---------

# each new cell has a local, and at most 24 bytes; late: there are some
def Cells(late: Bool, l: Nat, +p: Nat) -> Data:
  K.P2(Pi.Some(late, p), {Nat.is_le(p, Nat.mul(Nms.n24(), l)) == True{} : Bool})

# so their bytes have 5 bits more than the locals
def cells.bits(+b: Nat, +l: Nat, +m: Nat, +p: Nat, +g: {Nat.is_le(l, m) == True{} : Bool}, +c: {Nat.is_le(p, Nat.mul(Nms.n24(), l)) == True{} : Bool}, +f: Ok(N.fits(b, 1n+m))) -> Ok(N.fits(Nat.add(5n, b), Nat.add(p, Nms.n16()))):
  N.fits.le(Nat.add(5n, b), Nat.add(p, Nms.n16()), Nat.mul(Nms.n24(), 1n+m), Li.lin([p, l, m], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nms.n24(), Li.Ex.v{1n}}}, Li.Hy{Nms.n24(), Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nms.n16()}}, Li.Ex.mul{Nms.n24(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, {==}, (c, (g, {==}))), U.fits.mul(5n, b, Nms.n24(), 1n+m, {==}, f))

def pend.of(~b: Nat, ~o: Nat,
  ~hr: @+x: Nat -> @+fit: Ok(N.fits(Nat.add(b, 2n), x)) -> {Nat.is_le(Lk.Uleb.room(U32.from_nat(x)), o) == True{} : Bool},
  +p: Nat, +o2: {Nat.is_le(2n, o) == True{} : Bool},
  hs: @+x: Nat -> Ok(N.fits(Nat.add(b, 1n), x)) -> {Nat.is_le(Sc.Sleb.room(10n, 0, U32.from_nat(x)), o) == True{} : Bool},
  +f: Ok(N.fits(b, Nat.add(p, Nms.n16())))) -> Pi.Pend(o, p):
  +f0 = {N.fits.le(b, p, Nat.add(p, Nms.n16()), Li.lin([p], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nms.n16()}}, {==}, {==}), f) : Ok(N.fits(b, p))}
  +f8 = {N.fits.le(b, Nat.add(p, 8n), Nat.add(p, Nms.n16()), Li.lin([p], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{8n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nms.n16()}}, {==}, {==}), f) : Ok(N.fits(b, Nat.add(p, 8n)))}
  (o2, (hs(p, N.fits.more(b, 1n, p, f0)), (hr(p, N.fits.more(b, 2n, p, f0)),
    ((%Equal.sym(U32, U32.add(U32.from_nat(p), 8), U32.from_nat(Nat.add(p, 8n)), U.add(p, 8n)) : {Nat.is_le(Lk.Uleb.room(_), o) == True{} : Bool}; hr(Nat.add(p, 8n), N.fits.more(b, 2n, Nat.add(p, 8n), f8)) : {Nat.is_le(Lk.Uleb.room(U32.add(U32.from_nat(p), 8)), o) == True{} : Bool}),
      (%Equal.sym(U32, U32.add(U32.from_nat(p), 8), U32.from_nat(Nat.add(p, 8n)), U.add(p, 8n)) : {Nat.is_le(Lk.Uleb.room(U32.add(_, 8)), o) == True{} : Bool};
        (%Equal.sym(U32, U32.add(U32.from_nat(Nat.add(p, 8n)), 8), U32.from_nat(Nat.add(Nat.add(p, 8n), 8n)), U.add(Nat.add(p, 8n), 8n)) : {Nat.is_le(Lk.Uleb.room(_), o) == True{} : Bool};
          (%Equal.sym(Nat, Nat.add(Nat.add(p, 8n), 8n), Nat.add(p, Nms.n16()), K.add.assoc(p, 8n, 8n)) : {Nat.is_le(Lk.Uleb.room(U32.from_nat(_)), o) == True{} : Bool}; hr(Nat.add(p, Nms.n16()), N.fits.more(b, 2n, Nat.add(p, Nms.n16()), f)) : {Nat.is_le(Lk.Uleb.room(U32.from_nat(Nat.add(Nat.add(p, 8n), 8n))), o) == True{} : Bool})
          : {Nat.is_le(Lk.Uleb.room(U32.add(U32.from_nat(Nat.add(p, 8n)), 8)), o) == True{} : Bool})
        : {Nat.is_le(Lk.Uleb.room(U32.add(U32.add(U32.from_nat(p), 8), 8)), o) == True{} : Bool})))))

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

def ctx.of(+b: Nat, +r: Nat, +o: Nat, -late: Bool, +l: Nat, +m: Nat, +t: U32, +w: Pi.Reg, +p: Nat,
  +i: Ok(N.fits(b, 1n+m) && Homes(t, w, r)), g: {Nat.is_le(l, m) == True{} : Bool}, c: Cells(late, l, p),
  hp: Ok(N.fits(Nat.add(5n, b), Nat.add(p, Nms.n16()))) -> Pi.Pend(o, p)) -> In.Ctx(r, o, late, t, w, p):
  (some, few) = c
  +j = K.and.r(N.fits(b, 1n+m), Homes(t, w, r), i)
  (K.and.l(Nat.is_le(Lk.Uleb.room(t), r), Reg.small(w, r), j), (reg.ok(w, r, K.and.r(Nat.is_le(Lk.Uleb.room(t), r), Reg.small(w, r), j)),
    (some, hp(cells.bits(b, l, m, p, g, few, K.and.l(N.fits(b, 1n+m), Homes(t, w, r), i))))))

# so the lemmas on the instructions hold there
def ctx(z: Cls, -late: Bool, +l: Nat, +m: Nat, +t: U32, +w: Pi.Reg, +p: Nat, h: Ok(Go(z, m, t, w)), g: {Nat.is_le(l, m) == True{} : Bool}, c: Cells(late, l, p)) -> In.Ctx(Cls.r(z), Cls.o(z), late, t, w, p):
  match z:
    case Cls.small{}:
      ctx.of(7n, 1n, 2n, late, l, m, t, w, p, h, g, c, f => pend.of(~12n, ~2n, ~Nu.room14, p, {==}, +x => q => Nu.signed13(x, q), f))
    case Cls.mid{}:
      ctx.of(14n, 2n, 3n, late, l, m, t, w, p, h, g, c, f => pend.of(~Nms.n19(), ~3n, ~Nu.room21, p, {==}, +x => q => Nu.signed20(x, q), f))
    case Cls.large{}:
      (some, _) = c
      (In.any(t), (reg.any(w), (some, pend.large(p))))

# Bounds
# ------

def Block.load(b: Fl.Block) -> Nat:
  Ba.Block.load(b)

def Load(bs: List<&2, Fl.Block>) -> Nat:
  Ba.Load(bs)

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
  K.P2({Nat.is_le(Nat.add(m, Nat.mul(Nms.n32(), l)), Nat.mul(Nms.n32(), e)) == True{} : Bool}, K.P2({Nat.is_le(s, b) == True{} : Bool}, Ok(Imp(Go(z, e, t, w), Nat.is_le(Nat.add(Nat.add(y, Gain(z, l, e)), s), b)))))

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
  r: {Nat.is_le(Nat.add(a, Nat.mul(Nms.n32(), l)), Nat.mul(Nms.n32(), l1)) == True{} : Bool}, +st: Step(z, l, l1, e, t, w, y, x, c)) -> Within(Nat.add(a, m), e, y, z, l, t, w, s, Nat.add(c, b)):
  (h1, h2) = h
  (h3, h4) = h2
  +g0 = Gain(z, l, e)
  +g1 = Gain(z, l1, e)
  (Li.lin([a, m, l, l1, e], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.mul{Nms.n32(), Li.Ex.v{3n}}}, Li.Ex.mul{Nms.n32(), Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nms.n32(), Li.Ex.v{2n}}}, Li.Ex.mul{Nms.n32(), Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.mul{Nms.n32(), Li.Ex.v{2n}}}, Li.Ex.mul{Nms.n32(), Li.Ex.v{4n}}, {==}, (h1, (r, {==}))),
    (Li.lin([s, b, c], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, {==}, (h3, {==})),
      imp.i(Go(z, e, t, w), Nat.is_le(Nat.add(Nat.add(y, g0), s), Nat.add(c, b)), +g =>
        Li.lin([y, g0, s, c, b, x, g1], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}, Li.Ex.v{2n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, {==}, (imp.e(Go(z, e, t, w), Nat.is_le(Nat.add(Nat.add(x, g1), s), b), h4, g), (imp.e(Go(z, e, t, w), Nat.is_le(Nat.add(y, g0), Nat.add(c, Nat.add(x, g1))), st, g), {==}))))))

# no result: a code can be so wherever its bound has room for it
def stuck.fits(+z: Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +b: Nat, +cs: Cells(late, l, p), +h: {Nat.is_le(Nat.add(Nat.add(2n, By.Late(late, Cls.r(z), Cls.o(z))), s), b) == True{} : Bool}) -> Gen.fits(Sl.Gen{Sl.Ins.stuck(), 0n}, z, l, t, w, p, s, b):
  +m = Nat.max(l, 0n)
  +y = In.Z(Em.Ins.put(Sl.Ins.stuck(), U32.from_nat(l), Pi.Here(t, w, p)))
  +q = By.Late(late, Cls.r(z), Cls.o(z))
  ((%Equal.sym(Nat, m, l, Mx.max.zero(l)) : {Nat.is_le(Nat.mul(Nms.n32(), l), Nat.mul(Nms.n32(), _)) == True{} : Bool}; K.le.refl(Nat.mul(Nms.n32(), l)) : {Nat.is_le(Nat.mul(Nms.n32(), l), Nat.mul(Nms.n32(), m)) == True{} : Bool}),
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
  ((%Equal.sym(Nat, m, l, Mx.max.zero(l)) : {Nat.is_le(Nat.mul(Nms.n32(), l), Nat.mul(Nms.n32(), _)) == True{} : Bool}; K.le.refl(Nat.mul(Nms.n32(), l)) : {Nat.is_le(Nat.mul(Nms.n32(), l), Nat.mul(Nms.n32(), m)) == True{} : Bool}),
    (Li.lin([c, s], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}),
      imp.i(Go(z, m, t, w), Nat.is_le(Nat.add(Nat.add(y, Gain(z, l, m)), s), Nat.add(c, s)), +g =>
        (%Equal.sym(Nat, Gain(z, l, m), 0n, gain.end(z, l)) : {Nat.is_le(Nat.add(Nat.add(y, _), s), Nat.add(c, s)) == True{} : Bool};
          Li.lin([y, c, s], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, {==}, (h(go.less(z, l, m, t, w, (%Equal.sym(Nat, m, l, Mx.max.zero(l)) : {Nat.is_le(l, _) == True{} : Bool}; K.le.refl(l) : {Nat.is_le(l, m) == True{} : Bool}), g)), {==}))
          : {Nat.is_le(Nat.add(Nat.add(y, Gain(z, l, m)), s), Nat.add(c, s)) == True{} : Bool}))))
