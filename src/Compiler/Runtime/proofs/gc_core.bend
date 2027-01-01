# collector: what the collector needs of a linked program
# =======================================================
#
# Its own functions, without Rt.alloc and Rt.collect: a role of a pair has others in their place. And how many roots a
# collection starts from: where a bound on the memory is known, no more than those of a function.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nums.bend as Nu
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_fits.bend as Ft
import ./gc_num.bend as Nm
import ./gc_funs.bend as Fu

# z: the size of a sweep, in pages (gc_funs.bend, Sized)
def Core.funs(+y: Rt.Layout, +z: Nat) -> List<&2, Nt.Fun>:
  [Rt.Fun.ensure(y), Rt.Fun.copy(), Rt.Fun.move(), Rt.Fun.scan(), Rt.Fun.slide(), Rt.Fun.reserve(y),
    Rt.Fun.reserve.from(y), Rt.Fun.gather(y), Rt.Fun.room(y), Rt.Fun.major(y), Rt.Fun.follow(), Rt.Fun.array.high(),
    Rt.Fun.tidy(y, z), Rt.Fun.tidy.sweep(y, z), Rt.Fun.tidy.clear(), Rt.Fun.tidy.scan(), Rt.Fun.tidy.next(), Rt.Fun.tidy.live(),
    Rt.Fun.tidy.walk(y, z), Rt.Fun.array.copy(), Rt.Fun.array.room(), Rt.Fun.array.find.gap(), Rt.Fun.array.all(), Rt.Fun.array.find(),
    Rt.Fun.array.old(), Rt.Fun.array.move(), Rt.Fun.array.put(), Rt.Fun.array.seal(), Rt.Fun.array.take(), Rt.Fun.tidy.heal()]

def Sized(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +z: Nat) -> Data:
  Sp.And(Sp.Funs.in(Core.funs(y, z), fs), Sp.And(Sp.Le(1n, Ft.Words(z)), {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}))

def Core(+y: Rt.Layout, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Nat, z => Sized(y, fs, z))

# a linked program has them
def core.of(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +z: Nat, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +in: Sp.Funs.in(Rt.Runtime.funs.with(y, z), fs)) -> Sp.Funs.in(Core.funs(y, z), fs):
  (Fu.ensure(y, fs, linked), (Fu.copy(y, fs, linked), (Fu.move(y, fs, linked), (Fu.scan(y, fs, linked), (Fu.slide(y, fs, linked), (Fu.reserve(y, fs, linked), (Fu.reserve.from(y, fs, linked), (Fu.gather(y, fs, linked), (Fu.room(y, fs, linked), (Fu.major(y, fs, linked), (Fu.follow(y, fs, linked), (Fu.high(y, fs, linked), (Fu.tidy.of(y, z, fs, in), (Fu.tidy.sweep.of(y, z, fs, in), (Fu.tidy.clear(y, fs, linked), (Fu.tidy.scan(y, fs, linked), (Fu.tidy.next(y, fs, linked), (Fu.tidy.live(y, fs, linked), (Fu.tidy.walk.of(y, z, fs, in), (Fu.array.copy(y, fs, linked), (Fu.array.room(y, fs, linked), (Fu.array.find.gap(y, fs, linked), (Fu.array.all(y, fs, linked), (Fu.array.find(y, fs, linked), (Fu.array.old(y, fs, linked), (Fu.array.move(y, fs, linked), (Fu.array.put(y, fs, linked), (Fu.array.seal(y, fs, linked), (Fu.array.take(y, fs, linked), (Fu.tidy.heal(y, fs, linked), Unit{}))))))))))))))))))))))))))))))

def core.sized(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), h: Hp.Ex(Nat, z => Fu.Sized(y, fs, z))) -> Core(y, fs):
  (+z, (+in, r)) = h
  (z, (core.of(y, fs, z, linked, in), r))

def core(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> Core(y, fs):
  core.sized(y, fs, linked, Fu.sized(y, fs, linked))

# Each of them
# ------------

def ensure(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 0n, Rt.Fun.ensure(y), fs, in, {==})

def copy(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 1n, Rt.Fun.copy(), fs, in, {==})

def move(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.move()}) == Some{Rt.Fun.move()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 2n, Rt.Fun.move(), fs, in, {==})

def scan(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 3n, Rt.Fun.scan(), fs, in, {==})

def slide(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Rt.Fun.slide()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 4n, Rt.Fun.slide(), fs, in, {==})

def reserve(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Rt.Fun.reserve(y)} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 5n, Rt.Fun.reserve(y), fs, in, {==})

def reserve.from(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve.from()}) == Some{Rt.Fun.reserve.from(y)} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 6n, Rt.Fun.reserve.from(y), fs, in, {==})

def gather(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.gather()}) == Some{Rt.Fun.gather(y)} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 7n, Rt.Fun.gather(y), fs, in, {==})

def room(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Rt.Fun.room(y)} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 8n, Rt.Fun.room(y), fs, in, {==})

def major(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.major()}) == Some{Rt.Fun.major(y)} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 9n, Rt.Fun.major(y), fs, in, {==})

def follow(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 10n, Rt.Fun.follow(), fs, in, {==})

def high(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.high()}) == Some{Rt.Fun.array.high()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 11n, Rt.Fun.array.high(), fs, in, {==})

def tidy.of(+y: Rt.Layout, +z: Nat, +fs: List<&2, Nt.Fun>, in: Sp.Funs.in(Core.funs(y, z), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy()}) == Some{Rt.Fun.tidy(y, z)} : Maybe<&2, Nt.Fun>}:
  Fu.find(Core.funs(y, z), 12n, Rt.Fun.tidy(y, z), fs, in, {==})

def tidy.sweep.of(+y: Rt.Layout, +z: Nat, +fs: List<&2, Nt.Fun>, in: Sp.Funs.in(Core.funs(y, z), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.sweep()}) == Some{Rt.Fun.tidy.sweep(y, z)} : Maybe<&2, Nt.Fun>}:
  Fu.find(Core.funs(y, z), 13n, Rt.Fun.tidy.sweep(y, z), fs, in, {==})

def tidy.clear(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.clear()}) == Some{Rt.Fun.tidy.clear()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 14n, Rt.Fun.tidy.clear(), fs, in, {==})

def tidy.scan(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.scan()}) == Some{Rt.Fun.tidy.scan()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 15n, Rt.Fun.tidy.scan(), fs, in, {==})

def tidy.next(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.next()}) == Some{Rt.Fun.tidy.next()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 16n, Rt.Fun.tidy.next(), fs, in, {==})

def tidy.live(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.live()}) == Some{Rt.Fun.tidy.live()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 17n, Rt.Fun.tidy.live(), fs, in, {==})

def tidy.walk.of(+y: Rt.Layout, +z: Nat, +fs: List<&2, Nt.Fun>, in: Sp.Funs.in(Core.funs(y, z), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.walk()}) == Some{Rt.Fun.tidy.walk(y, z)} : Maybe<&2, Nt.Fun>}:
  Fu.find(Core.funs(y, z), 18n, Rt.Fun.tidy.walk(y, z), fs, in, {==})

def array.copy(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.copy()}) == Some{Rt.Fun.array.copy()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 19n, Rt.Fun.array.copy(), fs, in, {==})

def array.room(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.room()}) == Some{Rt.Fun.array.room()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 20n, Rt.Fun.array.room(), fs, in, {==})

def array.find.gap(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find.gap()}) == Some{Rt.Fun.array.find.gap()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 21n, Rt.Fun.array.find.gap(), fs, in, {==})

def array.all(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.all()}) == Some{Rt.Fun.array.all()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 22n, Rt.Fun.array.all(), fs, in, {==})

def array.find(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find()}) == Some{Rt.Fun.array.find()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 23n, Rt.Fun.array.find(), fs, in, {==})

def array.old(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.old()}) == Some{Rt.Fun.array.old()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 24n, Rt.Fun.array.old(), fs, in, {==})

def array.move(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.move()}) == Some{Rt.Fun.array.move()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 25n, Rt.Fun.array.move(), fs, in, {==})

def array.put(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.put()}) == Some{Rt.Fun.array.put()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 26n, Rt.Fun.array.put(), fs, in, {==})

def array.seal(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.seal()}) == Some{Rt.Fun.array.seal()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 27n, Rt.Fun.array.seal(), fs, in, {==})

def array.take(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.take()}) == Some{Rt.Fun.array.take()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 28n, Rt.Fun.array.take(), fs, in, {==})

def tidy.heal(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, core: Core(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.heal()}) == Some{Rt.Fun.tidy.heal()} : Maybe<&2, Nt.Fun>}:
  (+z, (in, _)) = core
  Fu.find(Core.funs(y, z), 29n, Rt.Fun.tidy.heal(), fs, in, {==})

# Roots
# -----

# the most roots without a bound on the memory: their addresses have 32 bits
def Many() -> U32:
  1048576

def Few(q: Sp.Lim, +n: Nat) -> Data:
  match q:
    case Sp.Lim.none{}:
      Sp.Le(n, U32.to_nat(Many()))
    case Sp.Lim.most{_, _}:
      Sp.Le(n, Nu.n40())

def few.big(q: Sp.Lim, +n: Nat, +l: U32, few: Few(q, n), +a: {U32.is_le(40, l) == True{} : Bool}, +b: {U32.is_le(Many(), l) == True{} : Bool}) -> Sp.Le(n, U32.to_nat(l)):
  match q few:
    case Sp.Lim.none{} h:
      K.le.trans(n, U32.to_nat(Many()), U32.to_nat(l), h, Nm.lit.le(Many(), l, b))
    case Sp.Lim.most{_, _} h:
      K.le.trans(n, U32.to_nat(40), U32.to_nat(l), h, Nm.lit.le(40, l, a))

def few.of(q: Sp.Lim, +n: Nat, +h: Sp.Le(n, Nu.n40())) -> Few(q, n):
  match q:
    case Sp.Lim.none{}:
      K.le.trans(n, U32.to_nat(40), U32.to_nat(Many()), h, Nm.lit.le(40, Many(), {==}))
    case Sp.Lim.most{_, _}:
      h
