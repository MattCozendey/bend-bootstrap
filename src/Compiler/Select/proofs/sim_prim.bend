# selection: the operations of numbers
# ====================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../Native/proofs/limits.bend as L
import ../../../Shared/proofs/divide.bend as Dv
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flow/proofs/view.bend as Vf
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_num.bend as Su
import ./sim_good.bend as Sg
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_two.bend as Sw
import ./sim_atoms.bend as Sa
import ./sim_op.bend as So
import ./sim_memory.bend as Sm
import ../../../Shared/f32.bend as F32
import ../../../Shared/proofs/double.bend as Dou

# Numbers that a word holds
# -------------------------

def Number.good(z: Nt.Number) -> Bool:
  match z:
    case Nt.Number.nat{n}:
      Nt.Nat.fits(n)
    case Nt.Number.u32{_}:
      True{}
    case Nt.Number.word{n, _}:
      Nat.is_le(n, 32n)

def sub.none(a: Nat) -> Ss.T(Nat.is_le(Nat.sub(a, 0n), a)):
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      K.le.refl(1n+p)

def sub.le(a: Nat, b: Nat) -> Ss.T(Nat.is_le(Nat.sub(a, b), a)):
  match a b:
    case +a0 0n:
      sub.none(a0)
    case 0n 1n+_:
      {==}
    case 1n+(+p) 1n+(+r):
      K.le.succ(Nat.sub(p, r), p, sub.le(p, r))

# the number of a Word of n <= 32 bits
def fits.word(+n: Nat, +w: Word(n), +h: Ss.T(Nat.is_le(n, 32n))) -> Ss.T(Nt.Nat.fits(Word.to_nat(n, w))):
  L.fits.back(Word.to_nat(n, w), (%K.le.sub(n, 32n, h) : Ss.T(N.fits(_, Word.to_nat(n, w))); N.fits.more(n, Nat.sub(32n, n), Word.to_nat(n, w), Dou.fits.to(n, w))))

def fits.u32(u: U32) -> Ss.T(Nt.Nat.fits(U32.to_nat(u))):
  L.fits.u32(u)

def if.good(b: Bool, +y: Nt.Number, +z: Nt.Number, h: Ss.T(Number.good(y)), e: {Nt.Number.if(b, y) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  match b:
    case True{}:
      %K.some.inj(Nt.Number, y, z, e) : Ss.T(Number.good(_))
      h
    case False{}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)

def fit.good(b: Bool, +m: Nat, +w: Word(32n), +z: Nt.Number, h: {Nat.is_le(m, 32n) == b : Bool}, e: {Nt.Number.if(b, Nt.Number.word{m, Sd.Word.resize(32n, m, w)}) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  match b:
    case True{}:
      %K.some.inj(Nt.Number, Nt.Number.word{m, Sd.Word.resize(32n, m, w)}, z, e) : Ss.T(Number.good(_))
      h
    case False{}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)

def flo.good(two: Bool, +o: F32.Flo, x: Maybe<&2, Word(32n)>, y: Maybe<&2, Word(32n)>, +z: Nt.Number, e: {Nt.Flo.number(two, o, x, y) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  match two x y:
    case True{} Some{+a} Some{+b}:
      %K.some.inj(Nt.Number, Nt.Number.word{32n, F32.Flo.run(o, a, b)}, z, e) : Ss.T(Number.good(_))
      {==}
    case True{} Some{_} None{}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case True{} None{} Some{_}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case True{} None{} None{}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case False{} Some{+a} _:
      %K.some.inj(Nt.Number, Nt.Number.word{32n, F32.Flo.run(o, a, a)}, z, e) : Ss.T(Number.good(_))
      {==}
    case False{} None{} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)

def good.u32.some(+u: U32, +z: Nt.Number, e: {Some{Nt.Number.u32{u}} == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  %K.some.inj(Nt.Number, Nt.Number.u32{u}, z, e) : Ss.T(Number.good(_))
  {==}

def good.nat.bin(x: Nt.Number, y: Nt.Number, +z: Nt.Number, -f: Nt.Number -> Nt.Number -> Maybe<&2, Nt.Number>,
  +good: Ss.T(Number.good(x)),
  h: @+a: Nat -> @+b: Nat -> Ss.T(Nt.Nat.fits(a)) -> {f(Nt.Number.nat{a}, Nt.Number.nat{b}) == Some{z} : Maybe<&2, Nt.Number>} -> Ss.T(Number.good(z)),
  hu1: @+a: U32 -> {f(Nt.Number.u32{a}, y) == None{} : Maybe<&2, Nt.Number>},
  hw1: @+n: Nat -> @+w: Word(n) -> {f(Nt.Number.word{n, w}, y) == None{} : Maybe<&2, Nt.Number>},
  hu2: @+a: Nat -> @+b: U32 -> {f(Nt.Number.nat{a}, Nt.Number.u32{b}) == None{} : Maybe<&2, Nt.Number>},
  hw2: @+a: Nat -> @+n: Nat -> @+w: Word(n) -> {f(Nt.Number.nat{a}, Nt.Number.word{n, w}) == None{} : Maybe<&2, Nt.Number>},
  e: {f(x, y) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  match x y good e:
    case Nt.Number.nat{+a} Nt.Number.nat{+b} g0 e0: h(a, b, g0, e0)
    case Nt.Number.u32{+a} _ _ e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, (%hu1(a) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))
    case Nt.Number.word{+n, +w} _ _ e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, (%hw1(n, w) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))
    case Nt.Number.nat{+a} Nt.Number.u32{+b} _ e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, (%hu2(a, b) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))
    case Nt.Number.nat{+a} Nt.Number.word{+n, +w} _ e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, (%hw2(a, n, w) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))

def good.u32.bin(x: Nt.Number, y: Nt.Number, +z: Nt.Number, -f: Nt.Number -> Nt.Number -> Maybe<&2, Nt.Number>,
  h: @+a: U32 -> @+b: U32 -> {f(Nt.Number.u32{a}, Nt.Number.u32{b}) == Some{z} : Maybe<&2, Nt.Number>} -> Ss.T(Number.good(z)),
  hn1: @+a: Nat -> {f(Nt.Number.nat{a}, y) == None{} : Maybe<&2, Nt.Number>},
  hw1: @+n: Nat -> @+w: Word(n) -> {f(Nt.Number.word{n, w}, y) == None{} : Maybe<&2, Nt.Number>},
  hn2: @+a: U32 -> @+b: Nat -> {f(Nt.Number.u32{a}, Nt.Number.nat{b}) == None{} : Maybe<&2, Nt.Number>},
  hw2: @+a: U32 -> @+n: Nat -> @+w: Word(n) -> {f(Nt.Number.u32{a}, Nt.Number.word{n, w}) == None{} : Maybe<&2, Nt.Number>},
  e: {f(x, y) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  match x y e:
    case Nt.Number.u32{+a} Nt.Number.u32{+b} e0: h(a, b, e0)
    case Nt.Number.nat{+a} _ e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, (%hn1(a) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))
    case Nt.Number.word{+n, +w} _ e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, (%hw1(n, w) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))
    case Nt.Number.u32{+a} Nt.Number.nat{+b} e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, (%hn2(a, b) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))
    case Nt.Number.u32{+a} Nt.Number.word{+n, +w} e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, (%hw2(a, n, w) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))

def good.u32.sh(x: Nt.Number, y: Nt.Number, +z: Nt.Number, -f: Nt.Number -> Nt.Number -> Maybe<&2, Nt.Number>,
  h: @+a: U32 -> @+b: Nat -> {f(Nt.Number.u32{a}, Nt.Number.nat{b}) == Some{z} : Maybe<&2, Nt.Number>} -> Ss.T(Number.good(z)),
  hn1: @+a: Nat -> {f(Nt.Number.nat{a}, y) == None{} : Maybe<&2, Nt.Number>},
  hw1: @+n: Nat -> @+w: Word(n) -> {f(Nt.Number.word{n, w}, y) == None{} : Maybe<&2, Nt.Number>},
  hu2: @+a: U32 -> @+b: U32 -> {f(Nt.Number.u32{a}, Nt.Number.u32{b}) == None{} : Maybe<&2, Nt.Number>},
  hw2: @+a: U32 -> @+n: Nat -> @+w: Word(n) -> {f(Nt.Number.u32{a}, Nt.Number.word{n, w}) == None{} : Maybe<&2, Nt.Number>},
  e: {f(x, y) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  match x y e:
    case Nt.Number.u32{+a} Nt.Number.nat{+b} e0: h(a, b, e0)
    case Nt.Number.nat{+a} _ e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, (%hn1(a) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))
    case Nt.Number.word{+n, +w} _ e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, (%hw1(n, w) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))
    case Nt.Number.u32{+a} Nt.Number.u32{+b} e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, (%hu2(a, b) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))
    case Nt.Number.u32{+a} Nt.Number.word{+n, +w} e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, (%hw2(a, n, w) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))

def good.u32.un(x: Nt.Number, +z: Nt.Number, -f: Nt.Number -> Maybe<&2, Nt.Number>,
  h: @+a: U32 -> {f(Nt.Number.u32{a}) == Some{z} : Maybe<&2, Nt.Number>} -> Ss.T(Number.good(z)),
  hn: @+a: Nat -> {f(Nt.Number.nat{a}) == None{} : Maybe<&2, Nt.Number>},
  hw: @+n: Nat -> @+w: Word(n) -> {f(Nt.Number.word{n, w}) == None{} : Maybe<&2, Nt.Number>},
  e: {f(x) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  match x e:
    case Nt.Number.u32{+a} e0: h(a, e0)
    case Nt.Number.nat{+a} e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, (%hn(a) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))
    case Nt.Number.word{+n, +w} e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, (%hw(n, w) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))

def good.u32.fit(a: U32, +m: Nat, +z: Nt.Number, e: {Nt.Prim.run(Nt.Prim.u32_fit{m}, Nt.Number.u32{a}, Nt.Number.u32{a}) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  match a e:
    case U32{+w} e0: fit.good(Nat.is_le(m, 32n), m, w, z, {==}, e0)

def good.u32.word(a: U32, +z: Nt.Number, e: {Nt.Prim.run(Nt.Prim.u32_word{}, Nt.Number.u32{a}, Nt.Number.u32{a}) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  match a e:
    case U32{+w} e0: (%K.some.inj(Nt.Number, Nt.Number.word{32n, w}, z, e0) : Ss.T(Number.good(_)); {==})

def good.word.un(x: Nt.Number, +z: Nt.Number, -f: Nt.Number -> Maybe<&2, Nt.Number>, +good: Ss.T(Number.good(x)),
  h: @+n: Nat -> @+w: Word(n) -> Ss.T(Nat.is_le(n, 32n)) -> {f(Nt.Number.word{n, w}) == Some{z} : Maybe<&2, Nt.Number>} -> Ss.T(Number.good(z)),
  hn: @+a: Nat -> {f(Nt.Number.nat{a}) == None{} : Maybe<&2, Nt.Number>},
  hu: @+a: U32 -> {f(Nt.Number.u32{a}) == None{} : Maybe<&2, Nt.Number>},
  e: {f(x) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  match x good e:
    case Nt.Number.word{+n, +w} g0 e0: h(n, w, g0, e0)
    case Nt.Number.nat{+a} _ e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, (%hn(a) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))
    case Nt.Number.u32{+a} _ e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, (%hu(a) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))

def good.word.tail(n: Nat, w: Word(n), +m: Nat, +z: Nt.Number, g0: Ss.T(Nat.is_le(n, 32n)), e: {Nt.Prim.run(Nt.Prim.word_tail{m}, Nt.Number.word{n, w}, Nt.Number.nat{0n}) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  match n w g0 e:
    case 0n _ _ e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e0)
    case 1n+(+n1) WCon{_, +w1} g1 e0: if.good(Nat.is_eq(m, n1), Nt.Number.word{n1, w1}, z, Sg.le.pred(n1, 32n, g1), e0)

def good.nat.pred(x: Nt.Number, +y: Nt.Number, +z: Nt.Number, good: Ss.T(Number.good(x)), e: {Nt.Prim.run(Nt.Prim.nat_pred{}, x, y) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  match x good e:
    case Nt.Number.nat{0n} _ e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e0)
    case Nt.Number.nat{1n+(+a1)} g0 e0: (%K.some.inj(Nt.Number, Nt.Number.nat{a1}, z, e0) : Ss.T(Number.good(_)); L.fits.le(a1, 1n+a1, Sg.le.one(a1), g0))
    case Nt.Number.u32{_} _ e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e0)
    case Nt.Number.word{_, _} _ e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e0)

def good.from.nat(x: Nt.Number, +y: Nt.Number, +z: Nt.Number, e: {Nt.Prim.run(Nt.Prim.u32_from_nat{}, x, y) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  match x e:
    case Nt.Number.nat{+a1} e0: good.u32.some(U32.from_nat(a1), z, e0)
    case Nt.Number.u32{_} e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e0)
    case Nt.Number.word{_, _} e0: K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e0)

# an operation that does not grow gives such a number for such a number
def prim.good(p: Nt.Prim, x: Nt.Number, y: Nt.Number, +z: Nt.Number, small: {Sl.Prim.grows(p) == False{} : Bool}, +good: Ss.T(Number.good(x)), e: {Nt.Prim.run(p, x, y) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  match p:
    case Nt.Prim.f32{+o}: flo.good(F32.Flo.is_two(o), o, Nt.Number.float(x), Nt.Number.float(y), z, e)
    case Nt.Prim.nat_add{}: K.ft(Ss.T(Number.good(z)), small)
    case Nt.Prim.nat_mul{}: K.ft(Ss.T(Number.good(z)), small)
    case Nt.Prim.nat_double{}: K.ft(Ss.T(Number.good(z)), small)
    case Nt.Prim.nat_sub{}: good.nat.bin(x, y, z, x0 => y0 => Nt.Prim.run(Nt.Prim.nat_sub{}, x0, y0), good, +a => +b => g0 => e0 => (%K.some.inj(Nt.Number, Nt.Number.nat{Nat.sub(a, b)}, z, e0) : Ss.T(Number.good(_)); L.fits.le(Nat.sub(a, b), a, sub.le(a, b), g0)), +_ => {==}, +_ => +_ => {==}, +_ => +_ => {==}, +_ => +_ => +_ => {==}, e)
    case Nt.Prim.nat_div{}: good.nat.bin(x, y, z, x0 => y0 => Nt.Prim.run(Nt.Prim.nat_div{}, x0, y0), good, +a => +b => g0 => e0 => (%K.some.inj(Nt.Number, Nt.Number.nat{Nat.div(a, b)}, z, e0) : Ss.T(Number.good(_)); L.fits.le(Nat.div(a, b), a, Dv.div.le(a, b), g0)), +_ => {==}, +_ => +_ => {==}, +_ => +_ => {==}, +_ => +_ => +_ => {==}, e)
    case Nt.Prim.nat_mod{}: good.nat.bin(x, y, z, x0 => y0 => Nt.Prim.run(Nt.Prim.nat_mod{}, x0, y0), good, +a => +b => g0 => e0 => (%K.some.inj(Nt.Number, Nt.Number.nat{Nat.mod(a, b)}, z, e0) : Ss.T(Number.good(_)); L.fits.le(Nat.mod(a, b), a, Dv.mod.le(a, b), g0)), +_ => {==}, +_ => +_ => {==}, +_ => +_ => {==}, +_ => +_ => +_ => {==}, e)
    case Nt.Prim.nat_pred{}: good.nat.pred(x, y, z, good, e)
    case Nt.Prim.u32_add{}: good.u32.bin(x, y, z, x0 => y0 => Nt.Prim.run(Nt.Prim.u32_add{}, x0, y0), +a => +b => e0 => good.u32.some(U32.add(a, b), z, e0), +_ => {==}, +_ => +_ => {==}, +_ => +_ => {==}, +_ => +_ => +_ => {==}, e)
    case Nt.Prim.u32_sub{}: good.u32.bin(x, y, z, x0 => y0 => Nt.Prim.run(Nt.Prim.u32_sub{}, x0, y0), +a => +b => e0 => good.u32.some(U32.sub(a, b), z, e0), +_ => {==}, +_ => +_ => {==}, +_ => +_ => {==}, +_ => +_ => +_ => {==}, e)
    case Nt.Prim.u32_mul{}: good.u32.bin(x, y, z, x0 => y0 => Nt.Prim.run(Nt.Prim.u32_mul{}, x0, y0), +a => +b => e0 => good.u32.some(U32.mul(a, b), z, e0), +_ => {==}, +_ => +_ => {==}, +_ => +_ => {==}, +_ => +_ => +_ => {==}, e)
    case Nt.Prim.u32_div{}: good.u32.bin(x, y, z, x0 => y0 => Nt.Prim.run(Nt.Prim.u32_div{}, x0, y0), +a => +b => e0 => good.u32.some(U32.div(a, b), z, e0), +_ => {==}, +_ => +_ => {==}, +_ => +_ => {==}, +_ => +_ => +_ => {==}, e)
    case Nt.Prim.u32_mod{}: good.u32.bin(x, y, z, x0 => y0 => Nt.Prim.run(Nt.Prim.u32_mod{}, x0, y0), +a => +b => e0 => good.u32.some(U32.mod(a, b), z, e0), +_ => {==}, +_ => +_ => {==}, +_ => +_ => {==}, +_ => +_ => +_ => {==}, e)
    case Nt.Prim.u32_and{}: good.u32.bin(x, y, z, x0 => y0 => Nt.Prim.run(Nt.Prim.u32_and{}, x0, y0), +a => +b => e0 => good.u32.some(U32.and(a, b), z, e0), +_ => {==}, +_ => +_ => {==}, +_ => +_ => {==}, +_ => +_ => +_ => {==}, e)
    case Nt.Prim.u32_or{}: good.u32.bin(x, y, z, x0 => y0 => Nt.Prim.run(Nt.Prim.u32_or{}, x0, y0), +a => +b => e0 => good.u32.some(U32.or(a, b), z, e0), +_ => {==}, +_ => +_ => {==}, +_ => +_ => {==}, +_ => +_ => +_ => {==}, e)
    case Nt.Prim.u32_xor{}: good.u32.bin(x, y, z, x0 => y0 => Nt.Prim.run(Nt.Prim.u32_xor{}, x0, y0), +a => +b => e0 => good.u32.some(U32.xor(a, b), z, e0), +_ => {==}, +_ => +_ => {==}, +_ => +_ => {==}, +_ => +_ => +_ => {==}, e)
    case Nt.Prim.u32_not{}: good.u32.un(x, z, x0 => Nt.Prim.run(Nt.Prim.u32_not{}, x0, y), +a => e0 => good.u32.some(U32.not(a), z, e0), +_ => {==}, +_ => +_ => {==}, e)
    case Nt.Prim.u32_inc{}: good.u32.un(x, z, x0 => Nt.Prim.run(Nt.Prim.u32_inc{}, x0, y), +a => e0 => good.u32.some(U32.inc(a), z, e0), +_ => {==}, +_ => +_ => {==}, e)
    case Nt.Prim.u32_shl{}: good.u32.un(x, z, x0 => Nt.Prim.run(Nt.Prim.u32_shl{}, x0, y), +a => e0 => good.u32.some(U32.shl(a), z, e0), +_ => {==}, +_ => +_ => {==}, e)
    case Nt.Prim.u32_shr{}: good.u32.un(x, z, x0 => Nt.Prim.run(Nt.Prim.u32_shr{}, x0, y), +a => e0 => good.u32.some(U32.shr(a), z, e0), +_ => {==}, +_ => +_ => {==}, e)
    case Nt.Prim.u32_shln{}: good.u32.sh(x, y, z, x0 => y0 => Nt.Prim.run(Nt.Prim.u32_shln{}, x0, y0), +a => +b => e0 => good.u32.some(U32.shln(a, b), z, e0), +_ => {==}, +_ => +_ => {==}, +_ => +_ => {==}, +_ => +_ => +_ => {==}, e)
    case Nt.Prim.u32_shrn{}: good.u32.sh(x, y, z, x0 => y0 => Nt.Prim.run(Nt.Prim.u32_shrn{}, x0, y0), +a => +b => e0 => good.u32.some(U32.shrn(a, b), z, e0), +_ => {==}, +_ => +_ => {==}, +_ => +_ => {==}, +_ => +_ => +_ => {==}, e)
    case Nt.Prim.u32_to_nat{}: good.u32.un(x, z, x0 => Nt.Prim.run(Nt.Prim.u32_to_nat{}, x0, y), +a => e0 => (%K.some.inj(Nt.Number, Nt.Number.nat{U32.to_nat(a)}, z, e0) : Ss.T(Number.good(_)); fits.u32(a)), +_ => {==}, +_ => +_ => {==}, e)
    case Nt.Prim.u32_count{+c0}: good.u32.un(x, z, x0 => Nt.Prim.run(Nt.Prim.u32_count{c0}, x0, y), +a => e0 => (%K.some.inj(Nt.Number, Nt.Number.nat{Nt.Count.get(c0, a)}, z, e0) : Ss.T(Number.good(_)); L.count.fits(c0, a)), +_ => {==}, +_ => +_ => {==}, e)
    case Nt.Prim.u32_from_nat{}: good.from.nat(x, y, z, e)
    case Nt.Prim.u32_fit{+m1}: good.u32.un(x, z, x0 => Nt.Prim.run(Nt.Prim.u32_fit{m1}, x0, y), +a => e0 => good.u32.fit(a, m1, z, Su.one.prim(Nt.Prim.u32_fit{m1}, Nt.Number.u32{a}, y, Nt.Number.u32{a}, z, {==}, e0)), +_ => {==}, +_ => +_ => {==}, e)
    case Nt.Prim.word_u32{+m1}: good.word.un(x, z, x0 => Nt.Prim.run(Nt.Prim.word_u32{m1}, x0, y), good, +n1 => +w1 => _ => e0 => if.good(Nat.is_eq(m1, n1), Nt.Number.u32{U32{Sd.Word.resize(n1, 32n, w1)}}, z, {==}, e0), +_ => {==}, +_ => {==}, e)
    case Nt.Prim.word_nat{+m1}: good.word.un(x, z, x0 => Nt.Prim.run(Nt.Prim.word_nat{m1}, x0, y), good, +n1 => +w1 => g0 => e0 => if.good(Nat.is_eq(m1, n1), Nt.Number.nat{Word.to_nat(n1, w1)}, z, fits.word(n1, w1, g0), e0), +_ => {==}, +_ => {==}, e)
    case Nt.Prim.u32_word{}: good.u32.un(x, z, x0 => Nt.Prim.run(Nt.Prim.u32_word{}, x0, y), +a => e0 => good.u32.word(a, z, Su.one.prim(Nt.Prim.u32_word{}, Nt.Number.u32{a}, y, Nt.Number.u32{a}, z, {==}, e0)), +_ => {==}, +_ => +_ => {==}, e)
    case Nt.Prim.word_tail{+m1}: good.word.un(x, z, x0 => Nt.Prim.run(Nt.Prim.word_tail{m1}, x0, y), good, +n1 => +w1 => g0 => e0 => good.word.tail(n1, w1, m1, z, g0, Su.one.prim(Nt.Prim.word_tail{m1}, Nt.Number.word{n1, w1}, y, Nt.Number.nat{0n}, z, {==}, e0)), +_ => {==}, +_ => {==}, e)

def nat.bin.ex(x: Nt.Number, y: Nt.Number, +z: Nt.Number, -f: Nt.Number -> Nt.Number -> Maybe<&2, Nt.Number>,
  h: @+a: Nat -> @+b: Nat -> {f(Nt.Number.nat{a}, Nt.Number.nat{b}) == Some{z} : Maybe<&2, Nt.Number>} -> Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}),
  hu1: @+a: U32 -> {f(Nt.Number.u32{a}, y) == None{} : Maybe<&2, Nt.Number>},
  hw1: @+n: Nat -> @+w: Word(n) -> {f(Nt.Number.word{n, w}, y) == None{} : Maybe<&2, Nt.Number>},
  hu2: @+a: Nat -> @+b: U32 -> {f(Nt.Number.nat{a}, Nt.Number.u32{b}) == None{} : Maybe<&2, Nt.Number>},
  hw2: @+a: Nat -> @+n: Nat -> @+w: Word(n) -> {f(Nt.Number.nat{a}, Nt.Number.word{n, w}) == None{} : Maybe<&2, Nt.Number>},
  e: {f(x, y) == Some{z} : Maybe<&2, Nt.Number>}) -> Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}):
  match x y e:
    case Nt.Number.nat{+a} Nt.Number.nat{+b} e0: h(a, b, e0)
    case Nt.Number.u32{+a} _ e0: K.none.some(Nt.Number, Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), z, (%hu1(a) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))
    case Nt.Number.word{+n, +w} _ e0: K.none.some(Nt.Number, Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), z, (%hw1(n, w) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))
    case Nt.Number.nat{+a} Nt.Number.u32{+b} e0: K.none.some(Nt.Number, Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), z, (%hu2(a, b) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))
    case Nt.Number.nat{+a} Nt.Number.word{+n, +w} e0: K.none.some(Nt.Number, Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), z, (%hw2(a, n, w) : {_ == Some{z} : Maybe<&2, Nt.Number>}; e0))

def nat.double.ex(x: Nt.Number, +y: Nt.Number, +z: Nt.Number, e: {Nt.Prim.run(Nt.Prim.nat_double{}, x, y) == Some{z} : Maybe<&2, Nt.Number>}) -> Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}):
  match x e:
    case Nt.Number.nat{+a} e0: (Nat.double(a), Equal.sym(Nt.Number, Nt.Number.nat{Nat.double(a)}, z, K.some.inj(Nt.Number, Nt.Number.nat{Nat.double(a)}, z, e0)))
    case Nt.Number.u32{_} e0: K.none.some(Nt.Number, Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), z, e0)
    case Nt.Number.word{_, _} e0: K.none.some(Nt.Number, Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), z, e0)

def prim.peel(+idx: Nat, p: Nt.Prim, -pr: Nt.Prim -> Bool, -G: Nt.Prim -> Type,
  +h: {pr(p) == True{} : Bool},
  e: {Nv.prim.mask_f(idx, Bool, pr, Nv.prim.mask_f(idx, Bool, pr, _ => False{})) == Nv.prim.def_f(Bool, Nv.prim.mask_f(idx, Bool, pr, _ => False{})) : Nt.Prim -> Bool},
  hit: Nv.Prim.HitF(idx, Bool, pr, u => b => @+hb: {b == True{} : Bool} -> G(u)),
  rest: @+u: Nt.Prim -> @+hb: {Nv.prim.mask_f(idx, Bool, pr, _ => False{})(u) == True{} : Bool} -> G(u)) -> G(p):
  Nv.prim.at.f(idx, Bool, p, pr, Nv.prim.mask_f(idx, Bool, pr, _ => False{}),
    u => b => @+hb: {b == True{} : Bool} -> G(u), rest, e, hit)(h)

# one that grows gives a Nat
def prim.nat(p: Nt.Prim, +x: Nt.Number, +y: Nt.Number, +z: Nt.Number, large: Ss.T(Sl.Prim.grows(p)), e: {Nt.Prim.run(p, x, y) == Some{z} : Maybe<&2, Nt.Number>}) -> Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}):
  prim.peel(0n, p, u => Sl.Prim.grows(u), u => {Nt.Prim.run(u, x, y) == Some{z} : Maybe<&2, Nt.Number>} -> Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large, {==},
    +_ => e0 => nat.bin.ex(x, y, z, x0 => y0 => Nt.Prim.run(Nt.Prim.nat_add{}, x0, y0), +a => +b => e1 => (Nat.add(a, b), Equal.sym(Nt.Number, Nt.Number.nat{Nat.add(a, b)}, z, K.some.inj(Nt.Number, Nt.Number.nat{Nat.add(a, b)}, z, e1))), +_ => {==}, +_ => +_ => {==}, +_ => +_ => {==}, +_ => +_ => +_ => {==}, e0),
    +u1 => +h1 => prim.peel(2n, u1, Nv.prim.mask_f(0n, Bool, u => Sl.Prim.grows(u), _ => False{}), u => {Nt.Prim.run(u, x, y) == Some{z} : Maybe<&2, Nt.Number>} -> Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), h1, {==},
      +_ => e0 => nat.bin.ex(x, y, z, x0 => y0 => Nt.Prim.run(Nt.Prim.nat_mul{}, x0, y0), +a => +b => e1 => (Nat.mul(a, b), Equal.sym(Nt.Number, Nt.Number.nat{Nat.mul(a, b)}, z, K.some.inj(Nt.Number, Nt.Number.nat{Nat.mul(a, b)}, z, e1))), +_ => {==}, +_ => +_ => {==}, +_ => +_ => {==}, +_ => +_ => +_ => {==}, e0),
      +u2 => +h2 => Nv.prim.at(3n, u2, Nv.prim.mask_f(2n, Bool, Nv.prim.mask_f(0n, Bool, u => Sl.Prim.grows(u), _ => False{}), _ => False{}), u => {Nt.Prim.run(u, x, y) == Some{z} : Maybe<&2, Nt.Number>} -> Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), h2, {==},
        +_ => e0 => nat.double.ex(x, y, z, e0))))(e)

# the number of a value
def number.good(v: Fl.Val, +z: Nt.Number, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), e: {Fl.Val.number(v) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  Vf.val.at.f(6n, Maybe<&2, Nt.Number>, v, u => Fl.Val.number(u), Vf.val.mask_f(6n, Maybe<&2, Nt.Number>, u => Fl.Val.number(u), _ => None{}),
    u => m => Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> {m == Some{z} : Maybe<&2, Nt.Number>} -> Ss.T(Number.good(z)),
    +u => g0 => e1 => Vf.val.at.f2(5n, 7n, Maybe<&2, Nt.Number>, u, Vf.val.mask_f(6n, Maybe<&2, Nt.Number>, x => Fl.Val.number(x), _ => None{}), _ => None{},
      x => m => Ss.T(Re.Val.is_good(x, Re.Place.value{})) -> {m == Some{z} : Maybe<&2, Nt.Number>} -> Ss.T(Number.good(z)),
      +_ => _ => en => K.none.some(Nt.Number, Ss.T(Number.good(z)), z, en), {==},
      +n1 => g1 => e0 => (%K.some.inj(Nt.Number, Nt.Number.nat{n1}, z, e0) : Ss.T(Number.good(_)); g1),
      +n1 => +w1 => g1 => e0 => (%K.some.inj(Nt.Number, Nt.Number.word{n1, w1}, z, e0) : Ss.T(Number.good(_)); g1))(g0, e1),
    {==},
    +u1 => _ => e0 => (%K.some.inj(Nt.Number, Nt.Number.u32{u1}, z, e0) : Ss.T(Number.good(_)); {==}))(good, e)

def number.flat(z: Nt.Number, h: Ss.T(Number.good(z))) -> Ss.T(Fl.Val.is_flat(Fl.Number.val(z))):
  match z:
    case Nt.Number.nat{_}:
      h
    case Nt.Number.u32{_}:
      {==}
    case Nt.Number.word{_, _}:
      h

# its word, and that a word can have it
def number.wd(z: Nt.Number, h: Ss.T(Number.good(z))) -> {Nt.Number.wd(z) == Sl.Wd.of(Fl.Number.val(z)) : Nt.Wd}:
  match z:
    case Nt.Number.nat{+n1}:
      %Equal.sym(Bool, Nt.Nat.fits(n1), True{}, h) : {Nt.Wd.nat.if(_, n1) == Nt.Wd.nat{n1} : Nt.Wd}
      {==}
    case Nt.Number.u32{U32{_}}:
      {==}
    case Nt.Number.word{_, _}:
      {==}

def number.fit(z: Nt.Number, h: Ss.T(Number.good(z))) -> {Nt.Wd.fit(Sl.Wd.of(Fl.Number.val(z))) == Some{Sl.Wd.of(Fl.Number.val(z))} : Maybe<&2, Nt.Wd>}:
  match z:
    case Nt.Number.nat{+n1}:
      %Equal.sym(Bool, Nt.Nat.fits(n1), True{}, h) : {Nt.Op.fit(_, Nt.Wd.nat{n1}) == Some{Nt.Wd.nat{n1}} : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Number.u32{U32{_}}:
      {==}
    case Nt.Number.word{+n1, +w1}:
      %Equal.sym(Bool, Nat.is_le(n1, 32n), True{}, h) : {Nt.Op.fit(_, Nt.Wd.word{n1, w1}) == Some{Nt.Wd.word{n1, w1}} : Maybe<&2, Nt.Wd>}
      {==}

def prim.word(+p: Nt.Prim, +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +y: Nt.Number, +z: Nt.Number, +en: {Fl.Val.number(u) == Some{y} : Maybe<&2, Nt.Number>}, second: Ss.T(Su.Second.ok(Nt.Prim.is_two(p), v)),
  e: {Nt.Prim.run(p, y, Fl.Number.or(Fl.Val.number(v))) == Some{z} : Maybe<&2, Nt.Number>}) -> {Nt.Prim.maybe(p, Nt.Wd.number(Sv.Val.word(u, i)), Nt.Wd.number(Sv.Val.word(v, j))) == Some{Nt.Number.wd(z)} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Number>, Nt.Wd.number(Sv.Val.word(u, i)), Some{y}, Equal.trans(Maybe<&2, Nt.Number>, Nt.Wd.number(Sv.Val.word(u, i)), Fl.Val.number(u), Some{y},
    Su.number.word(u, i, (%Equal.sym(Maybe<&2, Nt.Number>, Fl.Val.number(u), Some{y}, en) : Ss.T(Maybe.is_some(&2, Nt.Number, _)); {==})), en)) : {Nt.Prim.maybe(p, _, Nt.Wd.number(Sv.Val.word(v, j))) == Some{Nt.Number.wd(z)} : Maybe<&2, Nt.Wd>}
  Su.prim.maybe(p, y, Fl.Number.or(Fl.Val.number(v)), Nt.Wd.number(Sv.Val.word(v, j)), z, Su.second.word(Nt.Prim.is_two(p), v, j, second), e)

def prim.calc(+p: Nt.Prim, +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +z: Nt.Number, e: {Nt.Prim.maybe(p, Nt.Wd.number(Sv.Val.word(u, i)), Nt.Wd.number(Sv.Val.word(v, j))) == Some{Nt.Number.wd(z)} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Op.run(Nt.Op.prim{p}, Sv.Val.word(u, i), Sv.Val.word(v, j)) == Nt.Wd.fit(Nt.Number.wd(z)) : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Prim.maybe(p, Nt.Wd.number(Sv.Val.word(u, i)), Nt.Wd.number(Sv.Val.word(v, j))), Some{Nt.Number.wd(z)}, e) : {Maybe.bind(&2, Nt.Wd, Nt.Wd, _, w => Nt.Wd.fit(w)) == Nt.Wd.fit(Nt.Number.wd(z)) : Maybe<&2, Nt.Wd>}
  {==}

# the operation on the words of u and v
def prim.run(+p: Nt.Prim, +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +y: Nt.Number, +z: Nt.Number, en: {Fl.Val.number(u) == Some{y} : Maybe<&2, Nt.Number>}, second: Ss.T(Su.Second.ok(Nt.Prim.is_two(p), v)),
  e: {Nt.Prim.run(p, y, Fl.Number.or(Fl.Val.number(v))) == Some{z} : Maybe<&2, Nt.Number>}) -> {Nt.Op.run(Nt.Op.prim{p}, Sv.Val.word(u, i), Sv.Val.word(v, j)) == Nt.Wd.fit(Nt.Number.wd(z)) : Maybe<&2, Nt.Wd>}:
  prim.calc(p, u, v, i, j, z, prim.word(p, u, v, i, j, y, z, en, second, e))

# The code
# --------

def prim.point(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +z: Nt.Number, +good: Ss.T(Number.good(z)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Number.val(z)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, Sl.Wd.of(Fl.Number.val(z))), Ss.Here.state(h), Ss.Fix.fs(x))):
  Sa.bind.point(x, n, d, 0n, room, env, k, m, ls, h, e, fs, at, Fl.Number.val(z), h, Sa.at.live(x, room, env, k, m, ls, h, e, fs, at), Sh.after.refl(h), Sl.Wd.of(Fl.Number.val(z)), Sp.flat.holds(Fl.Number.val(z), h, number.flat(z, good)), Sp.flat.good(Fl.Number.val(z), number.flat(z, good)), ih)

def flat.some(z: Nt.Number, good: Ss.T(Number.good(z))) -> {Nt.Test.run(Nt.Test.none{}, Sl.Wd.of(Fl.Number.val(z)), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match z:
    case Nt.Number.nat{_}:
      {==}
    case Nt.Number.u32{U32{_}}:
      {==}
    case Nt.Number.word{_, _}:
      {==}

def large.words(+i: Nat, no: {Nt.Nat.fits(i) == False{} : Bool}, +r: Maybe<&2, Fl.Val>, ev: {r == Some{Fl.Val.nat{i}} : Maybe<&2, Fl.Val>}) -> Gc.Le(i, Fs.Maybe.words(r, False{})):
  %Equal.sym(Maybe<&2, Fl.Val>, r, Some{Fl.Val.nat{i}}, ev) : Gc.Le(i, Fs.Maybe.words(_, False{}))
  %Equal.sym(Bool, Nt.Nat.fits(i), False{}, no) : Gc.Le(i, Fs.Nat.words(_, i))
  K.le.refl(i)

# a number that a word holds, in a new local
def prim.fits(grows: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +z: Nt.Number, +good: Ss.T(Number.good(z)), +g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, ls) == Some{Sl.Wd.of(Fl.Number.val(z))} : Maybe<&2, Nt.Wd>}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Number.val(z)), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(grows, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match grows:
    case False{}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Number.val(z)), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(False{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, Sl.Wd.of(Fl.Number.val(z))), Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.let(n, Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, Ss.Here.state(h), Ss.Fix.fs(x), Sl.Wd.of(Fl.Number.val(z)), g),
        prim.point(x, fine, n, p, a, b, d, room, env, k, m, ls, h, e, fs, at, z, good, ih))
    case True{}:
      +w = Sl.Wd.of(Fl.Number.val(z))
      +c2 = {Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))) : Nt.Ins}
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Number.val(z)), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)),
        Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, c2, Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.let(n, Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, c2, ls, Ss.Here.state(h), Ss.Fix.fs(x), w, g),
          St.run.one(n, False{}, Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Ins.memory(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), h, Ss.Fix.fs(x), w, Sa.at.new(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, w, h), flat.some(z, good))),
        prim.point(x, fine, n, p, a, b, d, room, env, k, m, ls, h, e, fs, at, z, good, ih))

# the run is too short for the end, or there is no more memory
def More.or(+x: Ss.Fix, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Sn.Code.steps(x), n, r), Ss.Ends.memory(x, t, r))

# either end, as one of a step
def more.lift(+x: Ss.Fix, +n: Nat, +t: Fl.Step, +u: Fl.Step, +r: Nt.Res, h: More.or(x, n, t, r)) -> Gc.Alt(Ss.Ends(x, Sn.Code.steps(x), 1n, n, u, r), Ss.Ends.memory(x, t, r)):
  match h:
    case Inl{mo}:
      Inl{Inr{Inr{Inl{mo}}}}
    case Inr{me}:
      Inr{me}

# a Nat that no word holds: memory ends, and Flow makes this Nat; the end takes one step
def prim.large(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +i: Nat, +no: {Nt.Nat.fits(i) == False{} : Bool}, +g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, ls) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}, ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, e) == Some{Fl.Val.nat{i}} : Maybe<&2, Fl.Val>}) -> More.or(x, n, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match n:
    case 0n:
      +c2 = {Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))) : Nt.Ins}
      Inl{(Equal.trans(Nt.Res, Nt.Ins.run(0n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(0n, c2, Nt.Wds.snoc(ls, Nt.Wd.none{}), Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.more{}, Sr.run.let(0n, Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, c2, ls, Ss.Here.state(h), Ss.Fix.fs(x), Nt.Wd.none{}, g),
        Equal.trans(Nt.Res, Nt.Ins.run(0n, c2, Nt.Wds.snoc(ls, Nt.Wd.none{}), Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(0n, Sl.Ins.memory(), Nt.Wds.snoc(ls, Nt.Wd.none{}), Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.more{},
          St.run.one(0n, True{}, Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Ins.memory(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, Nt.Wd.none{}), h, Ss.Fix.fs(x), Nt.Wd.none{}, Sa.at.new(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, Nt.Wd.none{}, h), {==}), {==})), {==})}
    case 1n+q:
      (lv, _) = at
      +c2 = {Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))) : Nt.Ins}
      Inr{Sm.memory.of(x, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(1n+q, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(1n+q, Sl.Ins.memory(), Nt.Wds.snoc(ls, Nt.Wd.none{}), Ss.Here.state(h), Ss.Fix.fs(x)),
        Equal.trans(Nt.Res, Nt.Ins.run(1n+q, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(1n+q, c2, Nt.Wds.snoc(ls, Nt.Wd.none{}), Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(1n+q, Sl.Ins.memory(), Nt.Wds.snoc(ls, Nt.Wd.none{}), Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.let(1n+q, Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, c2, ls, Ss.Here.state(h), Ss.Fix.fs(x), Nt.Wd.none{}, g), St.run.one(1n+q, True{}, Nt.Test.none{}, Nt.Exp.loc{m}, Sl.Ins.memory(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, Nt.Wd.none{}), h, Ss.Fix.fs(x), Nt.Wd.none{}, Sa.at.new(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, Nt.Wd.none{}, h), {==})),
        Sm.jump.memory(x, h, fine, lv, q, Nt.Wds.snoc(ls, Nt.Wd.none{})),
        Inr{(0n, (Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}, ({==}, (i, (no, large.words(i, no, Fl.Op.run(Fl.Op.prim{p, a, b}, e), ev))))))})}

def prim.nat.of(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +i: Nat, +no: {Nt.Nat.fits(i) == False{} : Bool}, g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, ls) == Nt.Wd.fit(Nt.Number.wd(Nt.Number.nat{i})) : Maybe<&2, Nt.Wd>}, ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, e) == Some{Fl.Val.nat{i}} : Maybe<&2, Fl.Val>}) -> More.or(x, n, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  prim.large(x, fine, n, p, a, b, d, room, env, k, m, ls, h, e, fs, at, i, no, Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, ls), Nt.Wd.fit(Nt.Wd.nat.if(Nt.Nat.fits(i), i)), Some{Nt.Wd.none{}}, g,
    (%Equal.sym(Bool, Nt.Nat.fits(i), False{}, no) : {Nt.Wd.fit(Nt.Wd.nat.if(_, i)) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}; {==})), ev)

def prim.nat.eq(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +z: Nt.Number, +no: {Number.good(z) == False{} : Bool}, +g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, ls) == Nt.Wd.fit(Nt.Number.wd(z)) : Maybe<&2, Nt.Wd>}, +ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, e) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}, +i: Nat, +q: {z == Nt.Number.nat{i} : Nt.Number}) -> More.or(x, n, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  prim.nat.of(x, fine, n, p, a, b, d, room, env, k, m, ls, h, e, fs, at, i, (%q : {Number.good(_) == False{} : Bool}; no), (%q : {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, ls) == Nt.Wd.fit(Nt.Number.wd(_)) : Maybe<&2, Nt.Wd>}; g), (%q : {Fl.Op.run(Fl.Op.prim{p, a, b}, e) == Some{Fl.Number.val(_)} : Maybe<&2, Fl.Val>}; ev))

def prim.nat.use(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +z: Nt.Number, +no: {Number.good(z) == False{} : Bool}, +g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, ls) == Nt.Wd.fit(Nt.Number.wd(z)) : Maybe<&2, Nt.Wd>}, +ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, e) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}, r: Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number})) -> More.or(x, n, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(True{}, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match r:
    case Tuple{+i, q}:
      prim.nat.eq(x, fine, n, p, a, b, d, room, env, k, m, ls, h, e, fs, at, z, no, g, ev, i, q)

def prim.not(g0: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +z: Nt.Number, +y: Nt.Number, +y2: Nt.Number, +eg: {Sl.Prim.grows(p) == g0 : Bool}, no: {Number.good(z) == False{} : Bool}, gy: Ss.T(Number.good(y)), er: {Nt.Prim.run(p, y, y2) == Some{z} : Maybe<&2, Nt.Number>}, g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, ls) == Nt.Wd.fit(Nt.Number.wd(z)) : Maybe<&2, Nt.Wd>}, ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, e) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}) -> More.or(x, n, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match g0:
    case False{}:
      K.ff(More.or(x, n, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), (%no : {_ == True{} : Bool}; prim.good(p, y, y2, z, eg, gy, er)))
    case True{}:
      %Equal.sym(Bool, Sl.Prim.grows(p), True{}, eg) : More.or(x, n, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(_, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      prim.nat.use(x, fine, n, p, a, b, d, room, env, k, m, ls, h, e, fs, at, z, no, g, ev, prim.nat(p, y, y2, z, eg, er))

def prim.if(b0: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +z: Nt.Number, +y: Nt.Number, +y2: Nt.Number, +eb: {Number.good(z) == b0 : Bool}, gy: Ss.T(Number.good(y)), er: {Nt.Prim.run(p, y, y2) == Some{z} : Maybe<&2, Nt.Number>}, g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, ls) == Nt.Wd.fit(Nt.Number.wd(z)) : Maybe<&2, Nt.Wd>}, ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, e) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Gc.Alt(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Number.val(z)), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), Ss.Ends.memory(x, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))):
  match b0:
    case True{}:
      Inl{prim.fits(Sl.Prim.grows(p), x, fine, n, p, a, b, d, room, env, k, m, ls, h, e, fs, at, z, eb, Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, ls), Nt.Wd.fit(Nt.Number.wd(z)), Some{Sl.Wd.of(Fl.Number.val(z))}, g,
        (%Equal.sym(Nt.Wd, Nt.Number.wd(z), Sl.Wd.of(Fl.Number.val(z)), number.wd(z, eb)) : {Nt.Wd.fit(_) == Some{Sl.Wd.of(Fl.Number.val(z))} : Maybe<&2, Nt.Wd>}; number.fit(z, eb))), ih)}
    case False{}:
      more.lift(x, n, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Number.val(z)), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), prim.not(Sl.Prim.grows(p), x, fine, n, p, a, b, d, room, env, k, m, ls, h, e, fs, at, z, y, y2, {==}, eb, gy, er, g, ev))

def Inv(+p: Nt.Prim, +m1: Maybe<&2, Nt.Number>, +y2: Nt.Number, +t: Fl.Val) -> Data:
  Hp.Ex(Nt.Number, y => Hp.Ex(Nt.Number, z => Gc.And({m1 == Some{y} : Maybe<&2, Nt.Number>}, Gc.And({Nt.Prim.run(p, y, y2) == Some{z} : Maybe<&2, Nt.Number>}, {Fl.Number.val(z) == t : Fl.Val}))))

def inv.run(r: Maybe<&2, Nt.Number>, +p: Nt.Prim, +y: Nt.Number, +y2: Nt.Number, +t: Fl.Val, +er: {Nt.Prim.run(p, y, y2) == r : Maybe<&2, Nt.Number>}, e: {Maybe.map(&2, Nt.Number, Fl.Val, z => Fl.Number.val(z), r) == Some{t} : Maybe<&2, Fl.Val>}) -> Inv(p, Some{y}, y2, t):
  match r:
    case Some{+z}:
      (y, (z, ({==}, (er, K.some.inj(Fl.Val, Fl.Number.val(z), t, e)))))
    case None{}:
      K.none.some(Fl.Val, Inv(p, Some{y}, y2, t), t, e)

# the numbers of an operation that has a result
def inv(m1: Maybe<&2, Nt.Number>, +p: Nt.Prim, +y2: Nt.Number, +t: Fl.Val, e: {Maybe.bind(&2, Nt.Number, Fl.Val, m1, x => Maybe.map(&2, Nt.Number, Fl.Val, z => Fl.Number.val(z), Nt.Prim.run(p, x, y2))) == Some{t} : Maybe<&2, Fl.Val>}) -> Inv(p, m1, y2, t):
  match m1:
    case Some{+y}:
      inv.run(Nt.Prim.run(p, y, y2), p, y, y2, t, {==}, e)
    case None{}:
      K.none.some(Fl.Val, Inv(p, None{}, y2, t), t, e)

def prim.last(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +v: Fl.Val, +t: Fl.Val, +ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, e) == Some{t} : Maybe<&2, Fl.Val>}, second: Ss.T(Su.Second.ok(Nt.Prim.is_two(p), v)), +i: Sv.Ad, +j: Sv.Ad, o1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), g1: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, a), ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, b), ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>},
  +y: Nt.Number, +z: Nt.Number, +en: {Fl.Val.number(u) == Some{y} : Maybe<&2, Nt.Number>}, +er: {Nt.Prim.run(p, y, Fl.Number.or(Fl.Val.number(v))) == Some{z} : Maybe<&2, Nt.Number>}, +q: {Fl.Number.val(z) == t : Fl.Val}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Gc.Alt(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, t), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), Ss.Ends.memory(x, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))):
  %q : Gc.Alt(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, _), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), Ss.Ends.memory(x, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))))
  prim.if(Number.good(z), x, fine, n, p, a, b, d, room, env, k, m, ls, h, e, fs, at, z, y, Fl.Number.or(Fl.Val.number(v)), {==}, number.good(u, y, o1, en), er,
    So.op.two(h, Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ls, Sv.Val.word(u, i), Sv.Val.word(v, j), Nt.Wd.fit(Nt.Number.wd(z)), g1, g2, prim.run(p, u, v, i, j, y, z, en, second, er)),
    (%Equal.sym(Fl.Val, Fl.Number.val(z), t, q) : {Fl.Op.run(Fl.Op.prim{p, a, b}, e) == Some{_} : Maybe<&2, Fl.Val>}; ev), ih)

def prim.go(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +v: Fl.Val, +t: Fl.Val, +ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, e) == Some{t} : Maybe<&2, Fl.Val>}, second: Ss.T(Su.Second.ok(Nt.Prim.is_two(p), v)), i1: Hp.Ex(Sv.Ad, j => St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, a, u, j)), i2: Hp.Ex(Sv.Ad, j => St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, j)),
  r: Inv(p, Fl.Val.number(u), Fl.Number.or(Fl.Val.number(v)), t), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Gc.Alt(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, t), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), Ss.Ends.memory(x, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))):
  match i1 i2 r:
    case Tuple{+i, Tuple{o1, Tuple{g1, _}}} Tuple{+j, Tuple{_, Tuple{g2, _}}} Tuple{+y, Tuple{+z, Tuple{en, Tuple{er, q}}}}:
      prim.last(x, fine, n, p, a, b, d, room, env, k, m, ls, h, e, fs, at, u, v, t, ev, second, i, j, o1, g1, g2, y, z, en, er, q, ih)

def second.is(+p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +e: Fl.Val, +v: Fl.Val, +ev: {Fl.Atom.val(e, b) == Some{v} : Maybe<&2, Fl.Val>}, h: Ss.T(Fl.Second.is_fine(Nt.Prim.is_two(p), e, b))) -> Ss.T(Su.Second.ok(Nt.Prim.is_two(p), v)):
  %ev : Ss.T(Su.Second.ok(Nt.Prim.is_two(p), Sw.Val.or(_)))
  %Sw.second.eq(Nt.Prim.is_two(p), e, b) : Ss.T(_)
  h

def prim.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +fits: Ss.T(Fl.Op.fits(Fl.Op.prim{p, a, b})), +t: Fl.Val, +ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, e) == Some{t} : Maybe<&2, Fl.Val>}, terms: Ss.T(Fl.Op.is_fine(Fl.Op.prim{p, a, b}, e)), i: So.Both(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Fl.Prim.run(p, x, y), t), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Gc.Alt(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, t), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), Ss.Ends.memory(x, Fl.Step.next{Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Prim.ins(Sl.Prim.grows(p), m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))):
  match i:
    case Tuple{+u, Tuple{+v, Tuple{+e1, Tuple{+e2, e3}}}}:
      prim.go(x, fine, n, p, a, b, d, room, env, k, m, ls, h, e, fs, at, u, v, t, ev, second.is(p, a, b, e, v, e2, terms),
        St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, a, u, Sn.atom.word(a, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at, K.and.r(Nt.Op.is_valid(Nt.Op.prim{p}), Fl.Atom.fits(a), K.and.l(Nt.Op.is_valid(Nt.Op.prim{p}) && Fl.Atom.fits(a), Fl.Atom.fits(b), fits)), u, e1)),
        St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, Sn.atom.word(b, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at, K.and.r(Nt.Op.is_valid(Nt.Op.prim{p}) && Fl.Atom.fits(a), Fl.Atom.fits(b), fits), v, e2)), inv(Fl.Val.number(u), p, Fl.Number.or(Fl.Val.number(v)), t, e3), ih)

def large.if(-x: Ss.Fix, -y: Nat, -k: Nat, -n: Nat, -s: Fl.State, -t: Fl.Step, -r: Nt.Res, es: {Fl.State.step(Ss.Fix.bs(x), s) == t : Fl.Step}, i: Gc.Alt(Ss.Ends(x, y, k, n, t, r), Ss.Ends.memory(x, Fl.Step.next{s}, r))) -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r):
  match i:
    case Inl{h}:
      Sn.ends.go(x, y, k, n, s, t, r, r, es, {==}, h)
    case Inr{h}:
      Inr{Inr{Inr{Inl{h}}}}

# s goes to f(v), or memory ends
def with.large(-x: Ss.Fix, -y: Nat, -k: Nat, -n: Nat, +s: Fl.State, -m: Maybe<&2, Fl.Val>, -b: Bool, -f: Fl.Val -> Fl.Step, -r: Nt.Res, o: So.Has(Ss.Fix.bs(x), s, m, b, f),
  go: @+v: Fl.Val -> {m == Some{v} : Maybe<&2, Fl.Val>} -> Ss.T(b) -> Gc.Alt(Ss.Ends(x, y, k, n, f(v), r), Ss.Ends.memory(x, Fl.Step.next{s}, r))) -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn.ends.wrong(x, y, k, n, s, r, e)
    case Inr{Tuple{+v, Tuple{+ev, Tuple{fine, es}}}}:
      large.if(x, y, k, n, s, f(v), r, es, go(v, ev, fine))

def sim.prim(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p0: Sp.Pt, +at: Sp.At(x, p0, room), +fits: Ss.T(Fl.Op.fits(Fl.Op.prim{p, a, b})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.prim{p, a, b}, d}, p0):
  match p0:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m), 0n, i => Sl.Op.ins(Fl.Op.prim{p, a, b}, env, m, i), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        with.large(x, Sn.Code.steps(x), 1n, n, s, Fl.Op.run(Fl.Op.prim{p, a, b}, e), Fl.Op.is_fine(Fl.Op.prim{p, a, b}, e), v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Sl.Op.ins(Fl.Op.prim{p, a, b}, env, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          So.has.step(Fl.Op.run(Fl.Op.prim{p, a, b}, e), Fl.Op.is_fine(Fl.Op.prim{p, a, b}, e), Ss.Fix.bs(x), s, v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, {==}, {==}),
          +t => +ev => +terms => prim.op(x, fine, n, p, a, b, d, room, env, k, m, ls, h, e, fs, at, fits, t, ev, terms, So.both(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Fl.Prim.run(p, x, y), t, ev), ih)))

# The value of one of two atoms
# -----------------------------

def if.exp(c: Bool, h: Ss.Here, +o: Nt.Test, +e1: Nt.Exp, +e2: Nt.Exp, +env: Sl.Env, +y1: Fl.Atom, +y2: Fl.Atom, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, t: {Nt.State.test(Ss.Here.state(h), o, e1, e2, ls) == Some{c} : Maybe<&2, Bool>},
  g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, Fl.Pick.atom(c, y1, y2)), ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Nt.Exp.if{o, e1, e2, Sl.Atom.exp(env, y1), Sl.Atom.exp(env, y2)}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match c h:
    case True{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Hp.State.of(m, r0, g0), o, e1, e2, ls), Some{True{}}, t) : {Nt.Exp.if.run(_, Nt.State.exp(Hp.State.of(m, r0, g0), Sl.Atom.exp(env, y1), ls), Nt.State.exp(Hp.State.of(m, r0, g0), Sl.Atom.exp(env, y2), ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g
    case False{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Hp.State.of(m, r0, g0), o, e1, e2, ls), Some{False{}}, t) : {Nt.Exp.if.run(_, Nt.State.exp(Hp.State.of(m, r0, g0), Sl.Atom.exp(env, y1), ls), Nt.State.exp(Hp.State.of(m, r0, g0), Sl.Atom.exp(env, y2), ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g

def pick.fits(c: Bool, +y1: Fl.Atom, +y2: Fl.Atom, h1: Ss.T(Fl.Atom.fits(y1)), h2: Ss.T(Fl.Atom.fits(y2))) -> Ss.T(Fl.Atom.fits(Fl.Pick.atom(c, y1, y2))):
  match c:
    case True{}:
      h1
    case False{}:
      h2

def Picked(+e: Fl.Val, +r: Nt.Rel, +m1: Maybe<&2, Fl.Val>, +m2: Maybe<&2, Fl.Val>, +y1: Fl.Atom, +y2: Fl.Atom, +v: Fl.Val) -> Data:
  Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, w => Hp.Ex(Bool, c => Gc.And({m1 == Some{u} : Maybe<&2, Fl.Val>}, Gc.And({m2 == Some{w} : Maybe<&2, Fl.Val>}, Gc.And({Fl.Rel.run(r, u, w) == Some{c} : Maybe<&2, Bool>}, {Fl.Atom.val(e, Fl.Pick.atom(c, y1, y2)) == Some{v} : Maybe<&2, Fl.Val>}))))))

def picked.run(o: Maybe<&2, Bool>, +e: Fl.Val, +r: Nt.Rel, +u: Fl.Val, +w: Fl.Val, +y1: Fl.Atom, +y2: Fl.Atom, +v: Fl.Val, eo: {Fl.Rel.run(r, u, w) == o : Maybe<&2, Bool>}, h: {Maybe.bind(&2, Bool, Fl.Val, o, c => Fl.Atom.val(e, Fl.Pick.atom(c, y1, y2))) == Some{v} : Maybe<&2, Fl.Val>}) ->
  Picked(e, r, Some{u}, Some{w}, y1, y2, v):
  match o:
    case Some{+c}:
      (u, (w, (c, ({==}, ({==}, (eo, h))))))
    case None{}:
      K.none.some(Fl.Val, Picked(e, r, Some{u}, Some{w}, y1, y2, v), v, h)

def picked(m1: Maybe<&2, Fl.Val>, m2: Maybe<&2, Fl.Val>, +e: Fl.Val, +r: Nt.Rel, +y1: Fl.Atom, +y2: Fl.Atom, +v: Fl.Val, h: {Maybe.bind(&2, Bool, Fl.Val, Fl.Rel.maybe(r, m1, m2), c => Fl.Atom.val(e, Fl.Pick.atom(c, y1, y2))) == Some{v} : Maybe<&2, Fl.Val>}) -> Picked(e, r, m1, m2, y1, y2, v):
  match m1 m2:
    case Some{+u} Some{+w}:
      picked.run(Fl.Rel.run(r, u, w), e, r, u, w, y1, y2, v, {==}, h)
    case Some{+u} None{}:
      K.none.some(Fl.Val, Picked(e, r, Some{u}, None{}, y1, y2, v), v, h)
    case None{} +m0:
      K.none.some(Fl.Val, Picked(e, r, None{}, m0, y1, y2, v), v, h)

def rel.second(+e: Fl.Val, +r: Nt.Rel, +b: Fl.Atom, +w: Fl.Val, +ew: {Fl.Atom.val(e, b) == Some{w} : Maybe<&2, Fl.Val>}, h: Ss.T(Fl.Second.is_fine(Nt.Rel.is_two(r), e, b))) -> Ss.T(Su.Second.ok(Nt.Rel.is_two(r), w)):
  %ew : Ss.T(Su.Second.ok(Nt.Rel.is_two(r), Sw.Val.or(_)))
  %Sw.second.eq(Nt.Rel.is_two(r), e, b) : Ss.T(_)
  h

def pick.go(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +y1: Fl.Atom, +y2: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +v: Fl.Val, +u: Fl.Val, +w: Fl.Val, +c: Bool, ec: {Fl.Rel.run(r, u, w) == Some{c} : Maybe<&2, Bool>}, second: Ss.T(Su.Second.ok(Nt.Rel.is_two(r), w)), i1: Hp.Ex(Sv.Ad, j => St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, a, u, j)), i2: Hp.Ex(Sv.Ad, j => St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, w, j)),
  i3: Hp.Ex(Sv.Ad, j => St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, Fl.Pick.atom(c, y1, y2), v, j)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.if{Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Sl.Atom.exp(env, y1), Sl.Atom.exp(env, y2)}, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match i1 i2 i3:
    case Tuple{+i, Tuple{_, Tuple{g1, _}}} Tuple{+j, Tuple{_, Tuple{g2, _}}} Tuple{+l, Tuple{good, Tuple{g3, holds}}}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.if{Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Sl.Atom.exp(env, y1), Sl.Atom.exp(env, y2)}, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, Sv.Val.word(v, l)), Ss.Here.state(h), Ss.Fix.fs(x)),
        Sr.run.let(n, Nt.Exp.if{Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Sl.Atom.exp(env, y1), Sl.Atom.exp(env, y2)}, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, Ss.Here.state(h), Ss.Fix.fs(x), Sv.Val.word(v, l), if.exp(c, h, Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), env, y1, y2, ls, Sv.Val.word(v, l),
          Sw.test.two(h, Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ls, Sv.Val.word(u, i), Sv.Val.word(w, j), c, g1, g2, Su.test.rel(u, r, w, i, j, c, second, ec)), g3)),
        Sa.bind.point(x, n, d, 0n, room, env, k, m, ls, h, e, fs, at, v, h, Sa.at.live(x, room, env, k, m, ls, h, e, fs, at), Sh.after.refl(h), Sv.Val.word(v, l), holds, good, ih))

def pick.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +y1: Fl.Atom, +y2: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +fits: Ss.T(Fl.Op.fits(Fl.Op.pick{r, a, b, y1, y2})), +v: Fl.Val, terms: Ss.T(Fl.Op.is_fine(Fl.Op.pick{r, a, b, y1, y2}, e)), i: Picked(e, r, Fl.Atom.val(e, a), Fl.Atom.val(e, b), y1, y2, v), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.if{Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Sl.Atom.exp(env, y1), Sl.Atom.exp(env, y2)}, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match i:
    case Tuple{+u, Tuple{+w, Tuple{+c, Tuple{+e1, Tuple{+e2, Tuple{e3, e4}}}}}}:
      pick.go(x, fine, n, r, a, b, y1, y2, d, room, env, k, m, ls, h, e, fs, at, v, u, w, c, e3, rel.second(e, r, b, w, e2, terms),
        St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, a, u, Sn.atom.word(a, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(y1), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(y1), Fl.Atom.fits(y2), fits))), u, e1)),
        St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, b, w, Sn.atom.word(b, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(y1), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(y1), Fl.Atom.fits(y2), fits))), w, e2)),
        St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, Fl.Pick.atom(c, y1, y2), v, Sn.atom.word(Fl.Pick.atom(c, y1, y2), Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at, pick.fits(c, y1, y2, K.and.r(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(y1), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(y1), Fl.Atom.fits(y2), fits)),
          K.and.r(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(y1), Fl.Atom.fits(y2), fits)), v, e4)), ih)

def sim.pick(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +y1: Fl.Atom, +y2: Fl.Atom, +d: Fl.Code, +room: Nat, p0: Sp.Pt, +at: Sp.At(x, p0, room), +fits: Ss.T(Fl.Op.fits(Fl.Op.pick{r, a, b, y1, y2})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.pick{r, a, b, y1, y2}, d}, p0):
  match p0:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.op{Fl.Op.pick{r, a, b, y1, y2}, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m), 0n, i => Sl.Op.ins(Fl.Op.pick{r, a, b, y1, y2}, env, m, i), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        So.with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Op.run(Fl.Op.pick{r, a, b, y1, y2}, e), Fl.Op.is_fine(Fl.Op.pick{r, a, b, y1, y2}, e), v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Sl.Op.ins(Fl.Op.pick{r, a, b, y1, y2}, env, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          So.has.step(Fl.Op.run(Fl.Op.pick{r, a, b, y1, y2}, e), Fl.Op.is_fine(Fl.Op.pick{r, a, b, y1, y2}, e), Ss.Fix.bs(x), s, v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, {==}, {==}),
          +v => +ev => +terms => pick.op(x, fine, n, r, a, b, y1, y2, d, room, env, k, m, ls, h, e, fs, at, fits, v, terms, picked(Fl.Atom.val(e, a), Fl.Atom.val(e, b), e, r, y1, y2, v, ev), ih)))
