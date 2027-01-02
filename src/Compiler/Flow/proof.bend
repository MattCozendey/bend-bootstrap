# Flow: blocks that fit
# =====================

import Base
import ../../Shared/proofs/kit.bend as K
import ../../Shared/proofs/numop.bend as Q
import ../Native/impl.bend as Nt
import ./impl.bend as Fl
import ./spec.bend as Sp
import ../Build/proofs/terms.bend as Te
import ../Select/proofs/terms.bend as Te2

# Numbers
# -------

def Le(a: Nat, b: Nat) -> Data:
  K.Yes(Nat.is_le(a, b))

# a, then r of what is left of m
def le.then(+a: Nat, +r: Nat, +m: Nat, h: Le(a, m), g: Le(r, Nat.sub(m, a))) -> Le(Nat.add(a, r), m):
  %K.le.sub(a, m, h) : K.Yes(Nat.is_le(Nat.add(a, r), _))
  K.le.mono(a, r, Nat.sub(m, a), g)

# what is left of more is more
def left.more(+a: Nat, m: Nat, n: Nat, h: Le(m, n)) -> Le(Nat.sub(m, a), Nat.sub(n, a)):
  match a m n:
    case 0n +m0 +n0:
      %Equal.sym(Nat, Nat.sub(m0, 0n), m0, K.sub.zero(m0)) : Le(_, Nat.sub(n0, 0n))
      %Equal.sym(Nat, Nat.sub(n0, 0n), n0, K.sub.zero(n0)) : Le(m0, _)
      h
    case 1n+_ 0n +n0:
      K.le.of_zero(Nat.sub(n0, a))
    case 1n+_ 1n+_ 0n:
      K.ff(Le(Nat.sub(m, a), 0n), h)
    case 1n+(+b) 1n+m1 1n+n1:
      left.more(b, m1, n1, h)

def max.le(a: Nat, b: Nat, m: Nat, h: Le(a, m), g: Le(b, m)) -> Le(Nat.max(a, b), m):
  match a b m:
    case 0n _ _:
      g
    case 1n+_ 0n _:
      h
    case 1n+_ 1n+_ 0n:
      h
    case 1n+a1 1n+b1 1n+m1:
      max.le(a1, b1, m1, h, g)

# Tests
# -----


# The room
# --------

# an instruction that asks for n words, and then the rest
def room.step(ok: Bool, +n: Nat, +r: Nat, +m: Nat, -rest: Bool, h: K.Yes(Bool.and(Bool.and(ok, Nat.is_le(n, m)), rest)), next: K.Yes(rest) -> Le(r, Nat.sub(m, n))) -> Le(Nat.add(n, r), m):
  +o = {ok : Bool}
  +l = {Nat.is_le(n, m) : Bool}
  +g = h
  le.then(n, r, m, K.and.r(o, l, K.and.l(Bool.and(o, l), rest, g)), next(K.and.r(Bool.and(o, l), rest, g)))

# an instruction that asks for n words, and then one of two ways to go on
def room.two(+ok: Bool, +n: Nat, +r: Nat, +s: Nat, +m: Nat, +one: Bool, +two: Bool, +h: K.Yes(Bool.and(Bool.and(Bool.and(ok, Nat.is_le(n, m)), one), two)), f: K.Yes(one) -> Le(r, Nat.sub(m, n)), g: K.Yes(two) -> Le(s, Nat.sub(m, n))) -> Le(Nat.add(n, Nat.max(r, s)), m):
  +o = Bool.and(ok, Nat.is_le(n, m))
  le.then(n, Nat.max(r, s), m, K.and.r(ok, Nat.is_le(n, m), K.and.l(o, one, K.and.l(Bool.and(o, one), two, h))),
    max.le(r, s, Nat.sub(m, n), f(K.and.r(o, one, K.and.l(Bool.and(o, one), two, h))), g(K.and.r(Bool.and(o, one), two, h))))

def code.room(c: Fl.Code, +m: Nat, +h: K.Yes(Fl.Code.fits(c, m))) -> Le(Fl.Code.room(c), m):
  match c:
    case Fl.Code.op{+o, +d}:
      room.step(Fl.Op.fits(o), Fl.Op.room(o), Fl.Code.room(d), m, Fl.Code.fits(d, Nat.sub(m, Fl.Op.room(o))), h, g => code.room(d, Nat.sub(m, Fl.Op.room(o)), g))
    case Fl.Code.push{_, +as, +d}:
      room.step(Fl.Atoms.hold(as, 2n), Fl.Frame.room(as), Fl.Code.room(d), m, Fl.Code.fits(d, Nat.sub(m, Fl.Frame.room(as))), h,
        g => code.room(d, Nat.sub(m, Fl.Frame.room(as)), g))
    case Fl.Code.open{+a, +d}:
      code.room(d, m, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, m), h))
    case Fl.Code.split{_, +a, +d}:
      room.step(Fl.Atom.fits(a), Fl.Split.room(), Fl.Code.room(d), m, Fl.Code.fits(d, Nat.sub(m, Fl.Split.room())), h, g => code.room(d, Nat.sub(m, Fl.Split.room()), g))
    case Fl.Code.unpair{+a, +d}:
      room.step(Fl.Atom.fits(a), Fl.Split.room(), Fl.Code.room(d), m, Fl.Code.fits(d, Nat.sub(m, Fl.Split.room())), h, g => code.room(d, Nat.sub(m, Fl.Split.room()), g))
    case Fl.Code.pair{_, +a, +d}:
      code.room(d, m, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, m), h))
    case Fl.Code.data{+a, +d}:
      code.room(d, m, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, m), h))
    case Fl.Code.rfl{+a, +d}:
      code.room(d, m, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, m), h))
    case Fl.Code.norm{+a, +d}:
      room.step(Fl.Atom.fits(a), Fl.Norm.room(), Fl.Code.room(d), m, Fl.Code.fits(d, Nat.sub(m, Fl.Norm.room())), h, g => code.room(d, Nat.sub(m, Fl.Norm.room()), g))
    case Fl.Code.mat{+a, _, +x, +y}:
      +t = Bool.and(Fl.Atom.fits(a), Fl.Code.fits(x, m))
      max.le(Fl.Code.room(x), Fl.Code.room(y), m, code.room(x, m, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(x, m), K.and.l(t, Fl.Code.fits(y, m), h))), code.room(y, m, K.and.r(t, Fl.Code.fits(y, m), h)))
    case Fl.Code.more{+a, +x, +y}:
      +t = Bool.and(Fl.Atom.fits(a), Fl.Code.fits(x, m))
      max.le(Fl.Code.room(x), Fl.Code.room(y), m, code.room(x, m, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(x, m), K.and.l(t, Fl.Code.fits(y, m), h))), code.room(y, m, K.and.r(t, Fl.Code.fits(y, m), h)))
    case Fl.Code.num{+u, +a, +x, +y}:
      +o = Bool.and(Nt.Num.is_valid(u), Fl.Atom.fits(a))
      +t = Bool.and(o, Fl.Code.fits(x, m))
      max.le(Fl.Code.room(x), Fl.Code.room(y), m, code.room(x, m, K.and.r(o, Fl.Code.fits(x, m), K.and.l(t, Fl.Code.fits(y, m), h))), code.room(y, m, K.and.r(t, Fl.Code.fits(y, m), h)))
    case Fl.Code.test{_, +a, +b, +x, +y}:
      +o = Te.and.fits2(a, b)
      +t = Bool.and(o, Fl.Code.fits(x, m))
      max.le(Fl.Code.room(x), Fl.Code.room(y), m, code.room(x, m, K.and.r(o, Fl.Code.fits(x, m), K.and.l(t, Fl.Code.fits(y, m), h))), code.room(y, m, K.and.r(t, Fl.Code.fits(y, m), h)))
    case Fl.Code.len{+a, +x, +y}:
      +t = Bool.and(Fl.Atom.fits(a), Fl.Code.fits(x, m))
      max.le(Fl.Code.room(x), Fl.Code.room(y), m, code.room(x, m, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(x, m), K.and.l(t, Fl.Code.fits(y, m), h))), code.room(y, m, K.and.r(t, Fl.Code.fits(y, m), h)))
    case Fl.Code.at{+a, +u, +i, +x, +y}:
      +n = Fl.Row.room()
      room.two(Te.and.fits(a, u, i), n, Fl.Code.room(x), Fl.Code.room(y), m, Fl.Code.fits(x, Nat.sub(m, n)), Fl.Code.fits(y, Nat.sub(m, n)), h, g => code.room(x, Nat.sub(m, n), g), g => code.room(y, Nat.sub(m, n), g))
    case Fl.Code.put{+a, +u, +i, +v, +x, +y}:
      +n = Fl.Put.room()
      room.two(Bool.and(Te.and.fits(a, u, i), Fl.Atom.fits(v)), n, Fl.Code.room(x), Fl.Code.room(y), m, Fl.Code.fits(x, Nat.sub(m, n)), Fl.Code.fits(y, Nat.sub(m, n)), h, g => code.room(x, Nat.sub(m, n), g), g => code.room(y, Nat.sub(m, n), g))
    case Fl.Code.arm{+a, +j, +r, +x, +y, +z}:
      +n = Fl.Arm.room(j, r)
      +t = Bool.and(Bool.and(Fl.Atom.fits(a), Nat.is_le(n, m)), Fl.Code.fits(x, Nat.sub(m, n)))
      +u = Bool.and(t, Fl.Code.fits(y, m))
      max.le(Nat.add(n, Fl.Code.room(x)), Te2.max.room(y, z), m,
        room.step(Fl.Atom.fits(a), n, Fl.Code.room(x), m, Fl.Code.fits(x, Nat.sub(m, n)), K.and.l(t, Fl.Code.fits(y, m), K.and.l(u, Fl.Code.fits(z, m), h)), g => code.room(x, Nat.sub(m, n), g)),
        max.le(Fl.Code.room(y), Fl.Code.room(z), m, code.room(y, m, K.and.r(t, Fl.Code.fits(y, m), K.and.l(u, Fl.Code.fits(z, m), h))), code.room(z, m, K.and.r(u, Fl.Code.fits(z, m), h))))
    case Fl.Code.ret{_}:
      K.le.of_zero(m)
    case Fl.Code.eval{_}:
      K.le.of_zero(m)
    case Fl.Code.app{_, _, _}:
      K.le.of_zero(m)
    case Fl.Code.apply{_, _, _}:
      K.le.of_zero(m)
    case Fl.Code.jump{_, _}:
      K.le.of_zero(m)
    case Fl.Code.min{_, _}:
      K.le.of_zero(m)
    case Fl.Code.stuck{}:
      K.le.of_zero(m)

def Sp.a_block_asks_for_what_it_fits_in(b, m, fits):
  match b:
    case Fl.Block{_, +w, +n, +c}:
      code.room(c, U32.to_nat(m), K.and.r(Fl.Way.fits(w, n), Fl.Code.fits(c, U32.to_nat(m)), fits))

# More room
# ---------

# the same for an instruction that asks for n words
def more.step(+ok: Bool, +n: Nat, +m: Nat, +k: Nat, +rest: Bool, -rest2: Bool, +h: K.Yes(Bool.and(Bool.and(ok, Nat.is_le(n, m)), rest)), l: Le(m, k), next: K.Yes(rest) -> K.Yes(rest2)) -> K.Yes(Bool.and(Bool.and(ok, Nat.is_le(n, k)), rest2)):
  +g = {K.and.l(Bool.and(ok, Nat.is_le(n, m)), rest, h) : K.Yes(Bool.and(ok, Nat.is_le(n, m)))}
  K.and.i(Bool.and(ok, Nat.is_le(n, k)), rest2, K.and.i(ok, Nat.is_le(n, k), K.and.l(ok, Nat.is_le(n, m), g), K.le.trans(n, m, k, K.and.r(ok, Nat.is_le(n, m), g), l)), next(K.and.r(Bool.and(ok, Nat.is_le(n, m)), rest, h)))

def more.one(+ok: Bool, +rest: Bool, -rest2: Bool, +h: K.Yes(Bool.and(ok, rest)), next: K.Yes(rest) -> K.Yes(rest2)) -> K.Yes(Bool.and(ok, rest2)):
  K.and.i(ok, rest2, K.and.l(ok, rest, h), next(K.and.r(ok, rest, h)))

def more.two(+ok: Bool, +a: Bool, +b: Bool, +a2: Bool, -b2: Bool, +h: K.Yes(Bool.and(Bool.and(ok, a), b)), f: K.Yes(a) -> K.Yes(a2), g: K.Yes(b) -> K.Yes(b2)) -> K.Yes(Bool.and(Bool.and(ok, a2), b2)):
  K.and.i(Bool.and(ok, a2), b2, more.one(ok, a, a2, K.and.l(Bool.and(ok, a), b, h), f), g(K.and.r(Bool.and(ok, a), b, h)))

def more.step2(+ok: Bool, +n: Nat, +m: Nat, +k: Nat, +a: Bool, +b: Bool, +a2: Bool, -b2: Bool, +h: K.Yes(Bool.and(Bool.and(Bool.and(ok, Nat.is_le(n, m)), a), b)), l: Le(m, k), f: K.Yes(a) -> K.Yes(a2), g: K.Yes(b) -> K.Yes(b2)) -> K.Yes(Bool.and(Bool.and(Bool.and(ok, Nat.is_le(n, k)), a2), b2)):
  +t = Bool.and(Bool.and(ok, Nat.is_le(n, m)), a)
  K.and.i(Bool.and(Bool.and(ok, Nat.is_le(n, k)), a2), b2, more.step(ok, n, m, k, a, a2, K.and.l(t, b, h), l, f), g(K.and.r(t, b, h)))

def code.more(c: Fl.Code, +m: Nat, +k: Nat, +h: K.Yes(Fl.Code.fits(c, m)), +l: Le(m, k)) -> K.Yes(Fl.Code.fits(c, k)):
  match c:
    case Fl.Code.op{+o, +d}:
      +n = Fl.Op.room(o)
      more.step(Fl.Op.fits(o), n, m, k, Fl.Code.fits(d, Nat.sub(m, n)), Fl.Code.fits(d, Nat.sub(k, n)), h, l, g => code.more(d, Nat.sub(m, n), Nat.sub(k, n), g, left.more(n, m, k, l)))
    case Fl.Code.push{_, +as, +d}:
      +n = Fl.Frame.room(as)
      more.step(Fl.Atoms.hold(as, 2n), n, m, k, Fl.Code.fits(d, Nat.sub(m, n)), Fl.Code.fits(d, Nat.sub(k, n)), h, l,
        g => code.more(d, Nat.sub(m, n), Nat.sub(k, n), g, left.more(n, m, k, l)))
    case Fl.Code.open{+a, +d}:
      more.one(Fl.Atom.fits(a), Fl.Code.fits(d, m), Fl.Code.fits(d, k), h, g => code.more(d, m, k, g, l))
    case Fl.Code.split{_, +a, +d}:
      +n = Fl.Split.room()
      more.step(Fl.Atom.fits(a), n, m, k, Fl.Code.fits(d, Nat.sub(m, n)), Fl.Code.fits(d, Nat.sub(k, n)), h, l, g => code.more(d, Nat.sub(m, n), Nat.sub(k, n), g, left.more(n, m, k, l)))
    case Fl.Code.unpair{+a, +d}:
      +n = Fl.Split.room()
      more.step(Fl.Atom.fits(a), n, m, k, Fl.Code.fits(d, Nat.sub(m, n)), Fl.Code.fits(d, Nat.sub(k, n)), h, l, g => code.more(d, Nat.sub(m, n), Nat.sub(k, n), g, left.more(n, m, k, l)))
    case Fl.Code.pair{_, +a, +d}:
      more.one(Fl.Atom.fits(a), Fl.Code.fits(d, m), Fl.Code.fits(d, k), h, g => code.more(d, m, k, g, l))
    case Fl.Code.data{+a, +d}:
      more.one(Fl.Atom.fits(a), Fl.Code.fits(d, m), Fl.Code.fits(d, k), h, g => code.more(d, m, k, g, l))
    case Fl.Code.rfl{+a, +d}:
      more.one(Fl.Atom.fits(a), Fl.Code.fits(d, m), Fl.Code.fits(d, k), h, g => code.more(d, m, k, g, l))
    case Fl.Code.norm{+a, +d}:
      +n = Fl.Norm.room()
      more.step(Fl.Atom.fits(a), n, m, k, Fl.Code.fits(d, Nat.sub(m, n)), Fl.Code.fits(d, Nat.sub(k, n)), h, l, g => code.more(d, Nat.sub(m, n), Nat.sub(k, n), g, left.more(n, m, k, l)))
    case Fl.Code.mat{+a, _, +x, +y}:
      more.two(Fl.Atom.fits(a), Fl.Code.fits(x, m), Fl.Code.fits(y, m), Fl.Code.fits(x, k), Fl.Code.fits(y, k), h, g => code.more(x, m, k, g, l), g => code.more(y, m, k, g, l))
    case Fl.Code.more{+a, +x, +y}:
      more.two(Fl.Atom.fits(a), Fl.Code.fits(x, m), Fl.Code.fits(y, m), Fl.Code.fits(x, k), Fl.Code.fits(y, k), h, g => code.more(x, m, k, g, l), g => code.more(y, m, k, g, l))
    case Fl.Code.num{+u, +a, +x, +y}:
      more.two(Bool.and(Nt.Num.is_valid(u), Fl.Atom.fits(a)), Fl.Code.fits(x, m), Fl.Code.fits(y, m), Fl.Code.fits(x, k), Fl.Code.fits(y, k), h, g => code.more(x, m, k, g, l), g => code.more(y, m, k, g, l))
    case Fl.Code.test{_, +a, +b, +x, +y}:
      more.two(Te.and.fits2(a, b), Fl.Code.fits(x, m), Fl.Code.fits(y, m), Fl.Code.fits(x, k), Fl.Code.fits(y, k), h, g => code.more(x, m, k, g, l), g => code.more(y, m, k, g, l))
    case Fl.Code.len{+a, +x, +y}:
      more.two(Fl.Atom.fits(a), Fl.Code.fits(x, m), Fl.Code.fits(y, m), Fl.Code.fits(x, k), Fl.Code.fits(y, k), h, g => code.more(x, m, k, g, l), g => code.more(y, m, k, g, l))
    case Fl.Code.at{+a, +u, +i, +x, +y}:
      +n = Fl.Row.room()
      +ok = Te.and.fits(a, u, i)
      more.step2(ok, n, m, k, Fl.Code.fits(x, Nat.sub(m, n)), Fl.Code.fits(y, Nat.sub(m, n)), Fl.Code.fits(x, Nat.sub(k, n)), Fl.Code.fits(y, Nat.sub(k, n)), h, l,
        g => code.more(x, Nat.sub(m, n), Nat.sub(k, n), g, left.more(n, m, k, l)), g => code.more(y, Nat.sub(m, n), Nat.sub(k, n), g, left.more(n, m, k, l)))
    case Fl.Code.put{+a, +u, +i, +v, +x, +y}:
      +n = Fl.Put.room()
      +ok = Bool.and(Te.and.fits(a, u, i), Fl.Atom.fits(v))
      more.step2(ok, n, m, k, Fl.Code.fits(x, Nat.sub(m, n)), Fl.Code.fits(y, Nat.sub(m, n)), Fl.Code.fits(x, Nat.sub(k, n)), Fl.Code.fits(y, Nat.sub(k, n)), h, l,
        g => code.more(x, Nat.sub(m, n), Nat.sub(k, n), g, left.more(n, m, k, l)), g => code.more(y, Nat.sub(m, n), Nat.sub(k, n), g, left.more(n, m, k, l)))
    case Fl.Code.arm{+a, +j, +r, +x, +y, +z}:
      +n = Fl.Arm.room(j, r)
      -t1 = Bool.and(Bool.and(Fl.Atom.fits(a), Nat.is_le(n, k)), Fl.Code.fits(x, Nat.sub(k, n)))
      +s = Bool.and(Bool.and(Fl.Atom.fits(a), Nat.is_le(n, m)), Fl.Code.fits(x, Nat.sub(m, n)))
      +t = Bool.and(s, Fl.Code.fits(y, m))
      +g = K.and.l(t, Fl.Code.fits(z, m), h)
      K.and.i(Bool.and(t1, Fl.Code.fits(y, k)), Fl.Code.fits(z, k), K.and.i(t1, Fl.Code.fits(y, k), more.step(Fl.Atom.fits(a), n, m, k, Fl.Code.fits(x, Nat.sub(m, n)), Fl.Code.fits(x, Nat.sub(k, n)), K.and.l(s, Fl.Code.fits(y, m), g), l, g => code.more(x, Nat.sub(m, n), Nat.sub(k, n), g, left.more(n, m, k, l))), code.more(y, m, k, K.and.r(s, Fl.Code.fits(y, m), g), l)), code.more(z, m, k, K.and.r(t, Fl.Code.fits(z, m), h), l))
    case Fl.Code.ret{_}:
      h
    case Fl.Code.eval{_}:
      h
    case Fl.Code.app{_, _, _}:
      h
    case Fl.Code.apply{_, _, _}:
      h
    case Fl.Code.jump{_, _}:
      h
    case Fl.Code.min{_, _}:
      h
    case Fl.Code.stuck{}:
      h

def u32.le(m: U32, n: U32, h: K.Yes(U32.is_le(m, n))) -> Le(U32.to_nat(m), U32.to_nat(n)):
  match m n:
    case U32{+x} U32{+y}:
      %Q.cmp.to(32n, x, y) : K.Yes(Cmp.is_le(_))
      h

def Sp.a_block_fits_in_more(b, m, n, fits, more):
  match b:
    case Fl.Block{_, +w, +v, +c}:
      +l = {u32.le(m, n, more) : Le(U32.to_nat(m), U32.to_nat(n))}
      more.one(Fl.Way.fits(w, v), Fl.Code.fits(c, U32.to_nat(m)), Fl.Code.fits(c, U32.to_nat(n)), fits, g => code.more(c, U32.to_nat(m), U32.to_nat(n), g, l))
