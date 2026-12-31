# Flow: blocks that fit
# =====================

import Base
import ../../Shared/proofs/kit.bend as K
import ../../Shared/proofs/numop.bend as Q
import ../Native/impl.bend as Nt
import ./impl.bend as Fl
import ./spec.bend as Sp
import ../../Shared/proofs/nums.bend as Nu

# Numbers
# -------

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# a, then r of what is left of m
def le.then(+a: Nat, +r: Nat, +m: Nat, h: Le(a, m), g: Le(r, Nat.sub(m, a))) -> Le(Nat.add(a, r), m):
  %K.le.sub(a, m, h) : {Nat.is_le(Nat.add(a, r), _) == True{} : Bool}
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

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# the parts of the test a && b
def fst(a: Bool, -b: Bool, h: T(Bool.and(a, b))) -> T(a):
  K.and.l(a, b, h)

def snd(a: Bool, -b: Bool, h: T(Bool.and(a, b))) -> T(b):
  K.and.r(a, b, h)

def both(a: Bool, -b: Bool, h: T(a), g: T(b)) -> T(Bool.and(a, b)):
  K.and.i(a, b, h, g)

# The room
# --------

# an instruction that asks for n words, and then the rest
def room.step(ok: Bool, +n: Nat, +r: Nat, +m: Nat, -rest: Bool, h: T(Bool.and(Bool.and(ok, Nat.is_le(n, m)), rest)), next: T(rest) -> Le(r, Nat.sub(m, n))) -> Le(Nat.add(n, r), m):
  +o = {ok : Bool}
  +l = {Nat.is_le(n, m) : Bool}
  +g = h
  le.then(n, r, m, snd(o, l, fst(Bool.and(o, l), rest, g)), next(snd(Bool.and(o, l), rest, g)))

# an instruction that asks for n words, and then one of two ways to go on
def room.two(+ok: Bool, +n: Nat, +r: Nat, +s: Nat, +m: Nat, +one: Bool, +two: Bool, +h: T(Bool.and(Bool.and(Bool.and(ok, Nat.is_le(n, m)), one), two)), f: T(one) -> Le(r, Nat.sub(m, n)), g: T(two) -> Le(s, Nat.sub(m, n))) -> Le(Nat.add(n, Nat.max(r, s)), m):
  +o = Bool.and(ok, Nat.is_le(n, m))
  le.then(n, Nat.max(r, s), m, snd(ok, Nat.is_le(n, m), fst(o, one, fst(Bool.and(o, one), two, h))),
    max.le(r, s, Nat.sub(m, n), f(snd(o, one, fst(Bool.and(o, one), two, h))), g(snd(Bool.and(o, one), two, h))))

def code.room(c: Fl.Code, +m: Nat, +h: T(Fl.Code.fits(c, m))) -> Le(Fl.Code.room(c), m):
  match c:
    case Fl.Code.op{+o, +d}:
      room.step(Fl.Op.fits(o), Fl.Op.room(o), Fl.Code.room(d), m, Fl.Code.fits(d, Nat.sub(m, Fl.Op.room(o))), h, g => code.room(d, Nat.sub(m, Fl.Op.room(o)), g))
    case Fl.Code.push{_, +as, +d}:
      room.step(Fl.Atoms.hold(as, 2n), Fl.Frame.room(as), Fl.Code.room(d), m, Fl.Code.fits(d, Nat.sub(m, Fl.Frame.room(as))), h,
        g => code.room(d, Nat.sub(m, Fl.Frame.room(as)), g))
    case Fl.Code.open{+a, +d}:
      code.room(d, m, snd(Fl.Atom.fits(a), Fl.Code.fits(d, m), h))
    case Fl.Code.split{_, +a, +d}:
      room.step(Fl.Atom.fits(a), Fl.Split.room(), Fl.Code.room(d), m, Fl.Code.fits(d, Nat.sub(m, Fl.Split.room())), h, g => code.room(d, Nat.sub(m, Fl.Split.room()), g))
    case Fl.Code.unpair{+a, +d}:
      room.step(Fl.Atom.fits(a), Fl.Split.room(), Fl.Code.room(d), m, Fl.Code.fits(d, Nat.sub(m, Fl.Split.room())), h, g => code.room(d, Nat.sub(m, Fl.Split.room()), g))
    case Fl.Code.pair{_, +a, +d}:
      code.room(d, m, snd(Fl.Atom.fits(a), Fl.Code.fits(d, m), h))
    case Fl.Code.data{+a, +d}:
      code.room(d, m, snd(Fl.Atom.fits(a), Fl.Code.fits(d, m), h))
    case Fl.Code.rfl{+a, +d}:
      code.room(d, m, snd(Fl.Atom.fits(a), Fl.Code.fits(d, m), h))
    case Fl.Code.norm{+a, +d}:
      room.step(Fl.Atom.fits(a), Fl.Norm.room(), Fl.Code.room(d), m, Fl.Code.fits(d, Nat.sub(m, Fl.Norm.room())), h, g => code.room(d, Nat.sub(m, Fl.Norm.room()), g))
    case Fl.Code.mat{+a, _, +x, +y}:
      +t = Bool.and(Fl.Atom.fits(a), Fl.Code.fits(x, m))
      max.le(Fl.Code.room(x), Fl.Code.room(y), m, code.room(x, m, snd(Fl.Atom.fits(a), Fl.Code.fits(x, m), fst(t, Fl.Code.fits(y, m), h))), code.room(y, m, snd(t, Fl.Code.fits(y, m), h)))
    case Fl.Code.more{+a, +x, +y}:
      +t = Bool.and(Fl.Atom.fits(a), Fl.Code.fits(x, m))
      max.le(Fl.Code.room(x), Fl.Code.room(y), m, code.room(x, m, snd(Fl.Atom.fits(a), Fl.Code.fits(x, m), fst(t, Fl.Code.fits(y, m), h))), code.room(y, m, snd(t, Fl.Code.fits(y, m), h)))
    case Fl.Code.num{+u, +a, +x, +y}:
      +o = Bool.and(Nt.Num.is_valid(u), Fl.Atom.fits(a))
      +t = Bool.and(o, Fl.Code.fits(x, m))
      max.le(Fl.Code.room(x), Fl.Code.room(y), m, code.room(x, m, snd(o, Fl.Code.fits(x, m), fst(t, Fl.Code.fits(y, m), h))), code.room(y, m, snd(t, Fl.Code.fits(y, m), h)))
    case Fl.Code.test{_, +a, +b, +x, +y}:
      +o = Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(b))
      +t = Bool.and(o, Fl.Code.fits(x, m))
      max.le(Fl.Code.room(x), Fl.Code.room(y), m, code.room(x, m, snd(o, Fl.Code.fits(x, m), fst(t, Fl.Code.fits(y, m), h))), code.room(y, m, snd(t, Fl.Code.fits(y, m), h)))
    case Fl.Code.len{+a, +x, +y}:
      +t = Bool.and(Fl.Atom.fits(a), Fl.Code.fits(x, m))
      max.le(Fl.Code.room(x), Fl.Code.room(y), m, code.room(x, m, snd(Fl.Atom.fits(a), Fl.Code.fits(x, m), fst(t, Fl.Code.fits(y, m), h))), code.room(y, m, snd(t, Fl.Code.fits(y, m), h)))
    case Fl.Code.at{+a, +u, +i, +x, +y}:
      +n = Fl.Row.room()
      room.two(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(u)), Fl.Atom.fits(i)), n, Fl.Code.room(x), Fl.Code.room(y), m, Fl.Code.fits(x, Nat.sub(m, n)), Fl.Code.fits(y, Nat.sub(m, n)), h, g => code.room(x, Nat.sub(m, n), g), g => code.room(y, Nat.sub(m, n), g))
    case Fl.Code.put{+a, +u, +i, +v, +x, +y}:
      +n = Fl.Put.room()
      room.two(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(u)), Fl.Atom.fits(i)), Fl.Atom.fits(v)), n, Fl.Code.room(x), Fl.Code.room(y), m, Fl.Code.fits(x, Nat.sub(m, n)), Fl.Code.fits(y, Nat.sub(m, n)), h, g => code.room(x, Nat.sub(m, n), g), g => code.room(y, Nat.sub(m, n), g))
    case Fl.Code.arm{+a, +j, +r, +x, +y, +z}:
      +n = Fl.Arm.room(j, r)
      +t = Bool.and(Bool.and(Fl.Atom.fits(a), Nat.is_le(n, m)), Fl.Code.fits(x, Nat.sub(m, n)))
      +u = Bool.and(t, Fl.Code.fits(y, m))
      max.le(Nat.add(n, Fl.Code.room(x)), Nat.max(Fl.Code.room(y), Fl.Code.room(z)), m,
        room.step(Fl.Atom.fits(a), n, Fl.Code.room(x), m, Fl.Code.fits(x, Nat.sub(m, n)), fst(t, Fl.Code.fits(y, m), fst(u, Fl.Code.fits(z, m), h)), g => code.room(x, Nat.sub(m, n), g)),
        max.le(Fl.Code.room(y), Fl.Code.room(z), m, code.room(y, m, snd(t, Fl.Code.fits(y, m), fst(u, Fl.Code.fits(z, m), h))), code.room(z, m, snd(u, Fl.Code.fits(z, m), h))))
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
      code.room(c, U32.to_nat(m), snd(Fl.Way.fits(w, n), Fl.Code.fits(c, U32.to_nat(m)), fits))

# More room
# ---------

# the same for an instruction that asks for n words
def more.step(+ok: Bool, +n: Nat, +m: Nat, +k: Nat, +rest: Bool, -rest2: Bool, +h: T(Bool.and(Bool.and(ok, Nat.is_le(n, m)), rest)), l: Le(m, k), next: T(rest) -> T(rest2)) -> T(Bool.and(Bool.and(ok, Nat.is_le(n, k)), rest2)):
  +g = {fst(Bool.and(ok, Nat.is_le(n, m)), rest, h) : T(Bool.and(ok, Nat.is_le(n, m)))}
  both(Bool.and(ok, Nat.is_le(n, k)), rest2,
    both(ok, Nat.is_le(n, k), fst(ok, Nat.is_le(n, m), g), K.le.trans(n, m, k, snd(ok, Nat.is_le(n, m), g), l)),
    next(snd(Bool.and(ok, Nat.is_le(n, m)), rest, h)))

def more.one(+ok: Bool, +rest: Bool, -rest2: Bool, +h: T(Bool.and(ok, rest)), next: T(rest) -> T(rest2)) -> T(Bool.and(ok, rest2)):
  both(ok, rest2, fst(ok, rest, h), next(snd(ok, rest, h)))

def more.two(+ok: Bool, +a: Bool, +b: Bool, +a2: Bool, -b2: Bool, +h: T(Bool.and(Bool.and(ok, a), b)), f: T(a) -> T(a2), g: T(b) -> T(b2)) -> T(Bool.and(Bool.and(ok, a2), b2)):
  both(Bool.and(ok, a2), b2, more.one(ok, a, a2, fst(Bool.and(ok, a), b, h), f), g(snd(Bool.and(ok, a), b, h)))

def more.step2(+ok: Bool, +n: Nat, +m: Nat, +k: Nat, +a: Bool, +b: Bool, +a2: Bool, -b2: Bool, +h: T(Bool.and(Bool.and(Bool.and(ok, Nat.is_le(n, m)), a), b)), l: Le(m, k), f: T(a) -> T(a2), g: T(b) -> T(b2)) -> T(Bool.and(Bool.and(Bool.and(ok, Nat.is_le(n, k)), a2), b2)):
  +t = Bool.and(Bool.and(ok, Nat.is_le(n, m)), a)
  both(Bool.and(Bool.and(ok, Nat.is_le(n, k)), a2), b2, more.step(ok, n, m, k, a, a2, fst(t, b, h), l, f), g(snd(t, b, h)))

def code.more(c: Fl.Code, +m: Nat, +k: Nat, +h: T(Fl.Code.fits(c, m)), +l: Le(m, k)) -> T(Fl.Code.fits(c, k)):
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
      more.two(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(b)), Fl.Code.fits(x, m), Fl.Code.fits(y, m), Fl.Code.fits(x, k), Fl.Code.fits(y, k), h, g => code.more(x, m, k, g, l), g => code.more(y, m, k, g, l))
    case Fl.Code.len{+a, +x, +y}:
      more.two(Fl.Atom.fits(a), Fl.Code.fits(x, m), Fl.Code.fits(y, m), Fl.Code.fits(x, k), Fl.Code.fits(y, k), h, g => code.more(x, m, k, g, l), g => code.more(y, m, k, g, l))
    case Fl.Code.at{+a, +u, +i, +x, +y}:
      +n = Fl.Row.room()
      +ok = Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(u)), Fl.Atom.fits(i))
      more.step2(ok, n, m, k, Fl.Code.fits(x, Nat.sub(m, n)), Fl.Code.fits(y, Nat.sub(m, n)), Fl.Code.fits(x, Nat.sub(k, n)), Fl.Code.fits(y, Nat.sub(k, n)), h, l,
        g => code.more(x, Nat.sub(m, n), Nat.sub(k, n), g, left.more(n, m, k, l)), g => code.more(y, Nat.sub(m, n), Nat.sub(k, n), g, left.more(n, m, k, l)))
    case Fl.Code.put{+a, +u, +i, +v, +x, +y}:
      +n = Fl.Put.room()
      +ok = Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(u)), Fl.Atom.fits(i)), Fl.Atom.fits(v))
      more.step2(ok, n, m, k, Fl.Code.fits(x, Nat.sub(m, n)), Fl.Code.fits(y, Nat.sub(m, n)), Fl.Code.fits(x, Nat.sub(k, n)), Fl.Code.fits(y, Nat.sub(k, n)), h, l,
        g => code.more(x, Nat.sub(m, n), Nat.sub(k, n), g, left.more(n, m, k, l)), g => code.more(y, Nat.sub(m, n), Nat.sub(k, n), g, left.more(n, m, k, l)))
    case Fl.Code.arm{+a, +j, +r, +x, +y, +z}:
      +n = Fl.Arm.room(j, r)
      +s = Bool.and(Bool.and(Fl.Atom.fits(a), Nat.is_le(n, m)), Fl.Code.fits(x, Nat.sub(m, n)))
      +t = Bool.and(s, Fl.Code.fits(y, m))
      +g = fst(t, Fl.Code.fits(z, m), h)
      both(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Nat.is_le(n, k)), Fl.Code.fits(x, Nat.sub(k, n))), Fl.Code.fits(y, k)), Fl.Code.fits(z, k),
        both(Bool.and(Bool.and(Fl.Atom.fits(a), Nat.is_le(n, k)), Fl.Code.fits(x, Nat.sub(k, n))), Fl.Code.fits(y, k),
          more.step(Fl.Atom.fits(a), n, m, k, Fl.Code.fits(x, Nat.sub(m, n)), Fl.Code.fits(x, Nat.sub(k, n)), fst(s, Fl.Code.fits(y, m), g), l, g => code.more(x, Nat.sub(m, n), Nat.sub(k, n), g, left.more(n, m, k, l))),
          code.more(y, m, k, snd(s, Fl.Code.fits(y, m), g), l)),
        code.more(z, m, k, snd(t, Fl.Code.fits(z, m), h), l))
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

def u32.le(m: U32, n: U32, h: T(U32.is_le(m, n))) -> Le(U32.to_nat(m), U32.to_nat(n)):
  match m n:
    case U32{+x} U32{+y}:
      %Q.cmp.to(Nu.n32(), x, y) : T(Cmp.is_le(_))
      h

def Sp.a_block_fits_in_more(b, m, n, fits, more):
  match b:
    case Fl.Block{_, +w, +v, +c}:
      +l = {u32.le(m, n, more) : Le(U32.to_nat(m), U32.to_nat(n))}
      more.one(Fl.Way.fits(w, v), Fl.Code.fits(c, U32.to_nat(m)), Fl.Code.fits(c, U32.to_nat(n)), fits, g => code.more(c, U32.to_nat(m), U32.to_nat(n), g, l))
