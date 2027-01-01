# collector: the functions of the collector in a linked program
# =============================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_does.bend as D
import ./gc_fits.bend as Ft
import ../../../Shared/proofs/lin.bend as L

def Fun.at(ds: List<&2, Nt.Fun>, i: Nat) -> Maybe<&2, Nt.Fun>:
  match ds i:
    case Nil{} _:
      None{}
    case Con{d, _} 0n:
      Some{d}
    case Con{_, rest} 1n+p:
      Fun.at(rest, p)

def find.go(+d: Nt.Fun, +c: Nt.Fun, +fs: List<&2, Nt.Fun>, e: {c == d : Nt.Fun}, h: {Nt.Fun.find(fs, D.Fun.name(c)) == Some{c} : Maybe<&2, Nt.Fun>}) -> {Nt.Fun.find(fs, D.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}:
  %e : {Nt.Fun.find(fs, D.Fun.name(_)) == Some{_} : Maybe<&2, Nt.Fun>}
  h

# the function i of ds is found under its name
def find(ds: List<&2, Nt.Fun>, i: Nat, +d: Nt.Fun, +fs: List<&2, Nt.Fun>, h: Sp.Funs.in(ds, fs), at: {Fun.at(ds, i) == Some{d} : Maybe<&2, Nt.Fun>}) -> {Nt.Fun.find(fs, D.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}:
  match ds i h:
    case Nil{} _ _:
      K.none.some(Nt.Fun, {Nt.Fun.find(fs, D.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}, d, at)
    case Con{Nt.Fun{+f, +n, +c}, _} 0n Tuple{e, _}:
      find.go(d, Nt.Fun{f, n, c}, fs, K.some.inj(Nt.Fun, Nt.Fun{f, n, c}, d, at), e)
    case Con{Nt.Fun{_, _, _}, +rest} 1n+p Tuple{_, t}:
      find(rest, p, d, fs, t, at)

def ensure(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 8n, Rt.Fun.ensure(y), fs, linked, {==})

def copy(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 9n, Rt.Fun.copy(), fs, linked, {==})

def move(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.move()}) == Some{Rt.Fun.move()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 10n, Rt.Fun.move(), fs, linked, {==})

def scan(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 11n, Rt.Fun.scan(), fs, linked, {==})

def follow(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 103n, Rt.Fun.follow(), fs, linked, {==})

def slide(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Rt.Fun.slide()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 12n, Rt.Fun.slide(), fs, linked, {==})

def reserve(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Rt.Fun.reserve(y)} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 13n, Rt.Fun.reserve(y), fs, linked, {==})

def reserve.from(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve.from()}) == Some{Rt.Fun.reserve.from(y)} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 14n, Rt.Fun.reserve.from(y), fs, linked, {==})

def gather(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.gather()}) == Some{Rt.Fun.gather(y)} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 15n, Rt.Fun.gather(y), fs, linked, {==})

def room(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Rt.Fun.room(y)} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 16n, Rt.Fun.room(y), fs, linked, {==})

def major(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.major()}) == Some{Rt.Fun.major(y)} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 17n, Rt.Fun.major(y), fs, linked, {==})

def alloc(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Rt.Fun.alloc(y)} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 23n, Rt.Fun.alloc(y), fs, linked, {==})

# Rt.collect for n words, n up to 40
def at.left(xs: List<&2, Nt.Fun>, i: Nat, +ys: List<&2, Nt.Fun>, +d: Nt.Fun, e: {Fun.at(xs, i) == Some{d} : Maybe<&2, Nt.Fun>}) -> {Fun.at(List.append(&2, Nt.Fun, xs, ys), i) == Some{d} : Maybe<&2, Nt.Fun>}:
  match xs i:
    case Nil{} +i0:
      K.none.some(Nt.Fun, {Fun.at(ys, i0) == Some{d} : Maybe<&2, Nt.Fun>}, d, e)
    case Con{_, _} 0n:
      e
    case Con{_, rest} 1n+p:
      at.left(rest, p, ys, d, e)

def at.collect(k: Nat, +i: Nat, j: Nat, lt: Sp.Le(1n+j, k)) -> {Fun.at(Rt.Funs.collect(k, i), j) == Some{Rt.Fun.collect(Nat.add(j, i))} : Maybe<&2, Nt.Fun>}:
  match k j:
    case 0n +j0:
      K.ff({Fun.at(Nil{}, j0) == Some{Rt.Fun.collect(Nat.add(j0, i))} : Maybe<&2, Nt.Fun>}, lt)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+(+q):
      %K.add.succ(q, i) : {Fun.at(Rt.Funs.collect(p, 1n+i), q) == Some{Rt.Fun.collect(_)} : Maybe<&2, Nt.Fun>}
      at.collect(p, 1n+i, q, lt)

# the functions after Rt.collect
def Funs.last(+y: Rt.Layout, +z: Nat) -> List<&2, Nt.Fun>:
  List.append(&2, Nt.Fun, Sl.Home.funs(Fl.Rt.lists()), Con{Rt.Fun.head(), Con{Rt.Fun.tail(), Con{Rt.Fun.cons(), List.append(&2, Nt.Fun, Rt.Funs.array(y, z), Rt.Funs.collect(16n, 25n))}}})

# n up to 24: the first entries, from Rt.collect(0n)
def collect.lo(+y: Rt.Layout, +z: Nat, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.with(y, z), fs), +n: Nat, few: Sp.Le(n, 24n)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n)}) == Some{Rt.Fun.collect(n)} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.with(y, z), Nat.add(42n, n), Rt.Fun.collect(n), fs, linked, at.left(Rt.Funs.collect(25n, 0n), n, Funs.last(y, z), Rt.Fun.collect(n),
    (%K.add.zero(n) : {Fun.at(Rt.Funs.collect(25n, 0n), n) == Some{Rt.Fun.collect(_)} : Maybe<&2, Nt.Fun>}; at.collect(25n, 0n, n, few) : {Fun.at(Rt.Funs.collect(25n, 0n), n) == Some{Rt.Fun.collect(n)} : Maybe<&2, Nt.Fun>})))

# 25 + m: the last entries, after Rt.Funs.array
def collect.hi(+y: Rt.Layout, +z: Nat, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.with(y, z), fs), +m: Nat, lt: Sp.Le(1n+m, 16n)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(Nat.add(m, 25n))}) == Some{Rt.Fun.collect(Nat.add(m, 25n))} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.with(y, z), Nat.add(111n, m), Rt.Fun.collect(Nat.add(m, 25n)), fs, linked, at.collect(16n, 25n, m, lt))

def collect.at(+b: Bool, +y: Rt.Layout, +z: Nat, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.with(y, z), fs), +n: Nat, e: {Nat.is_lt(n, 25n) == b : Bool}, few: Sp.Le(n, 40n)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n)}) == Some{Rt.Fun.collect(n)} : Maybe<&2, Nt.Fun>}:
  match b:
    case True{}:
      collect.lo(y, z, fs, linked, n, K.lt.le(n, 25n, e))
    case False{}:
      +m = Nat.sub(n, 25n)
      +q = K.le.sub(25n, n, K.lt.not(n, 25n, e))
      %Equal.trans(Nat, Nat.add(m, 25n), Nat.add(25n, m), n, K.add.comm(m, 25n), q) : {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(_)}) == Some{Rt.Fun.collect(_)} : Maybe<&2, Nt.Fun>}
      collect.hi(y, z, fs, linked, m, (%Equal.sym(Nat, Nat.add(25n, m), n, q) : Sp.Le(_, 40n); few))

def collect.of(+y: Rt.Layout, +z: Nat, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.with(y, z), fs), +n: Nat, few: Sp.Le(n, 40n)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n)}) == Some{Rt.Fun.collect(n)} : Maybe<&2, Nt.Fun>}:
  collect.at(Nat.is_lt(n, 25n), y, z, fs, linked, n, {==}, few)

# the functions of a sweep
def high(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.high()}) == Some{Rt.Fun.array.high()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 90n, Rt.Fun.array.high(), fs, linked, {==})

def tidy.of(+y: Rt.Layout, +z: Nat, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.with(y, z), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy()}) == Some{Rt.Fun.tidy(y, z)} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.with(y, z), 92n, Rt.Fun.tidy(y, z), fs, linked, {==})

def tidy.sweep.of(+y: Rt.Layout, +z: Nat, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.with(y, z), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.sweep()}) == Some{Rt.Fun.tidy.sweep(y, z)} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.with(y, z), 93n, Rt.Fun.tidy.sweep(y, z), fs, linked, {==})

def tidy.clear(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.clear()}) == Some{Rt.Fun.tidy.clear()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 94n, Rt.Fun.tidy.clear(), fs, linked, {==})

def tidy.scan(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.scan()}) == Some{Rt.Fun.tidy.scan()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 95n, Rt.Fun.tidy.scan(), fs, linked, {==})

def tidy.next(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.next()}) == Some{Rt.Fun.tidy.next()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 96n, Rt.Fun.tidy.next(), fs, linked, {==})

def tidy.live(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.live()}) == Some{Rt.Fun.tidy.live()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 97n, Rt.Fun.tidy.live(), fs, linked, {==})

def tidy.walk.of(+y: Rt.Layout, +z: Nat, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.with(y, z), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.walk()}) == Some{Rt.Fun.tidy.walk(y, z)} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.with(y, z), 98n, Rt.Fun.tidy.walk(y, z), fs, linked, {==})

def array.copy(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.copy()}) == Some{Rt.Fun.array.copy()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 77n, Rt.Fun.array.copy(), fs, linked, {==})

def array.room(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.room()}) == Some{Rt.Fun.array.room()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 76n, Rt.Fun.array.room(), fs, linked, {==})

def array.find.gap(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find.gap()}) == Some{Rt.Fun.array.find.gap()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 91n, Rt.Fun.array.find.gap(), fs, linked, {==})

def array.all(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.all()}) == Some{Rt.Fun.array.all()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 78n, Rt.Fun.array.all(), fs, linked, {==})

def array.find(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.find()}) == Some{Rt.Fun.array.find()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 84n, Rt.Fun.array.find(), fs, linked, {==})

def array.old(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.old()}) == Some{Rt.Fun.array.old()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 74n, Rt.Fun.array.old(), fs, linked, {==})

def array.move(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.move()}) == Some{Rt.Fun.array.move()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 88n, Rt.Fun.array.move(), fs, linked, {==})

def array.put(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.put()}) == Some{Rt.Fun.array.put()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 87n, Rt.Fun.array.put(), fs, linked, {==})

def array.seal(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.seal()}) == Some{Rt.Fun.array.seal()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 79n, Rt.Fun.array.seal(), fs, linked, {==})

def array.take(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.take()}) == Some{Rt.Fun.array.take()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 99n, Rt.Fun.array.take(), fs, linked, {==})

def tidy.heal(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.heal()}) == Some{Rt.Fun.tidy.heal()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 101n, Rt.Fun.tidy.heal(), fs, linked, {==})

# the size z of a sweep, in pages, stands for a large number, which Bend would count
def Sized(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +z: Nat) -> Data:
  Sp.And(Sp.Funs.in(Rt.Runtime.funs.with(y, z), fs), Sp.And(Sp.Le(1n, Ft.Words(z)), {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}))

def words.some(+z: Nat, +some: Sp.Le(1n, z)) -> Sp.Le(1n, Ft.Words(z)):
  K.le.trans(1n, Nat.mul(1n, Nt.Page.words()), Nat.mul(z, Nt.Page.words()), {==}, L.le.mul(1n, z, Nt.Page.words(), some))

def words.fit(+z: Nat, +most: Sp.Le(z, U32.to_nat(Sp.Pages.most()))) -> {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}:
  Ft.below.cap(Nat.mul(z, Nt.Page.words()), Ft.cap.of(Sp.Pages.most(), z, most))

def sized.of(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +z: Nat, +some: Sp.Le(1n, z), +most: Sp.Le(z, U32.to_nat(Sp.Pages.most())), linked: Sp.Funs.in(Rt.Runtime.funs.with(y, z), fs)) -> Sized(y, fs, z):
  (linked, (words.some(z, some), words.fit(z, most)))

def sized(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)) -> Hp.Ex(Nat, z => Sized(y, fs, z)):
  (Rt.Sweep.pages(), sized.of(y, fs, Rt.Sweep.pages(), {==}, {==}, linked))

def collect.on(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, h: Hp.Ex(Nat, z => Sized(y, fs, z)), +n: Nat, few: Sp.Le(n, 40n)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n)}) == Some{Rt.Fun.collect(n)} : Maybe<&2, Nt.Fun>}:
  (+z, (l, _)) = h
  collect.of(y, z, fs, l, n, few)

def collect(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +n: Nat, few: Sp.Le(n, 40n)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n)}) == Some{Rt.Fun.collect(n)} : Maybe<&2, Nt.Fun>}:
  collect.on(y, fs, sized(y, fs, linked), n, few)
