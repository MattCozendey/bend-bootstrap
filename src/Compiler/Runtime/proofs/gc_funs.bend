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
import ../../../Shared/proofs/split.bend as By

def Fun.at(ds: List<&2, Nt.Fun>, i: Nat) -> Maybe<&2, Nt.Fun>:
  match ds i:
    case Nil{} _:
      None{}
    case Con{d, _} 0n:
      Some{d}
    case Con{_, rest} 1n+p:
      Fun.at(rest, p)

# the function i of ds is found under its name
def find(ds: List<&2, Nt.Fun>, i: Nat, +d: Nt.Fun, +fs: List<&2, Nt.Fun>, h: Sp.Funs.in(ds, fs), at: {Fun.at(ds, i) == Some{d} : Maybe<&2, Nt.Fun>}) -> {Nt.Fun.find(fs, D.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}:
  match ds i h:
    case Nil{} _ _:
      K.none.some(Nt.Fun, {Nt.Fun.find(fs, D.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}, d, at)
    case Con{Nt.Fun{+f, +n, +c}, _} 0n Tuple{e, _}:
      %K.some.inj(Nt.Fun, Nt.Fun{f, n, c}, d, at) : {Nt.Fun.find(fs, D.Fun.name(_)) == Some{_} : Maybe<&2, Nt.Fun>}
      e
    case Con{Nt.Fun{_, _, _}, +rest} 1n+p Tuple{_, t}:
      find(rest, p, d, fs, t, at)

def ensure(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.in.of(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 8n, Rt.Fun.ensure(y), fs, linked, {==})

def copy(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.in.of(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 9n, Rt.Fun.copy(), fs, linked, {==})

def move(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.in.of(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.move()}) == Some{Rt.Fun.move()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 10n, Rt.Fun.move(), fs, linked, {==})

def scan(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.in.of(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 11n, Rt.Fun.scan(), fs, linked, {==})

def follow(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.in.of(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 103n, Rt.Fun.follow(), fs, linked, {==})

def reserve(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.in.of(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Rt.Fun.reserve(y)} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 13n, Rt.Fun.reserve(y), fs, linked, {==})

def reserve.from(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.in.of(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve.from()}) == Some{Rt.Fun.reserve.from(y)} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 14n, Rt.Fun.reserve.from(y), fs, linked, {==})

def room(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.in.of(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Rt.Fun.room(y)} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 16n, Rt.Fun.room(y), fs, linked, {==})

def alloc(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.in.of(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Rt.Fun.alloc(y)} : Maybe<&2, Nt.Fun>}:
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

# the functions of a sweep
def high(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.in.of(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.high()}) == Some{Rt.Fun.array.high()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 90n, Rt.Fun.array.high(), fs, linked, {==})

def tidy.next(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.in.of(y, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy.next()}) == Some{Rt.Fun.tidy.next()} : Maybe<&2, Nt.Fun>}:
  find(Rt.Runtime.funs.of(y), 96n, Rt.Fun.tidy.next(), fs, linked, {==})

# the size z of a sweep, in pages, stands for a large number, which Bend would count
def Sized(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +z: Nat) -> Data:
  Sp.And(Sp.Funs.in(Rt.Runtime.funs.with(y, z), fs), Sp.And(Sp.Le(1n, Ft.Words(z)), K.Yes(Nt.Nat.fits(Ft.Words(z)))))

def sized(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, linked: Sp.in.of(y, fs)) -> Hp.Ex(Nat, z => Sized(y, fs, z)):
  (Rt.Sweep.pages(), (linked, (K.le.trans(1n, Nat.mul(1n, Nt.Page.words()), Nat.mul(Rt.Sweep.pages(), Nt.Page.words()), {==}, L.le.mul(1n, Rt.Sweep.pages(), Nt.Page.words(), {==})), Ft.below.cap(Nat.mul(Rt.Sweep.pages(), Nt.Page.words()), Ft.cap.of(Sp.Pages.most(), Rt.Sweep.pages(), {==})))))
