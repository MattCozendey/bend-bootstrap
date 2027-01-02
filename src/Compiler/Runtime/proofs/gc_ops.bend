# collector: what the machine's operations give
# =============================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./terms.bend as Te

def fit.yes(+w: Nt.Wd, -ok: Bool, h: K.Yes(ok)) -> {Nt.Op.fit(ok, w) == Some{w} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, ok, True{}, h) : {Nt.Op.fit(_, w) == Some{w} : Maybe<&2, Nt.Wd>}
  {==}

# the same, for an operation that asks first whether it has a result
def fit.two(+w: Nt.Wd, +v: Maybe<&2, Nt.Wd>, -ok: Bool, h: K.Yes(ok), g: {Nt.Wd.fit(w) == v : Maybe<&2, Nt.Wd>}) ->
  {Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.fit(ok, w), x => Nt.Wd.fit(x)) == v : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, ok, True{}, h) : {Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.fit(_, w), x => Nt.Wd.fit(x)) == v : Maybe<&2, Nt.Wd>}
  g

# Numbers
# -------

def plus(+a: Nat, +n: Nat, h: K.Yes(Nt.Nat.fits(Nat.add(n, a)))) -> {Te.run.adr(a, n) == Some{Nt.Wd.adr{Nat.add(n, a)}} : Maybe<&2, Nt.Wd>}:
  fit.yes(Nt.Wd.adr{Nat.add(n, a)}, Nt.Nat.fits(Nat.add(n, a)), h)

def add(+a: Nat, +n: Nat, h: K.Yes(Nt.Nat.fits(Nat.add(n, a)))) -> {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{n}) == Some{Nt.Wd.num{Nat.add(n, a)}} : Maybe<&2, Nt.Wd>}:
  fit.yes(Nt.Wd.num{Nat.add(n, a)}, Nt.Nat.fits(Nat.add(n, a)), h)

def minus(+a: Nat, +n: Nat, le: Sp.Le(n, a), h: K.Yes(Nt.Nat.fits(Nat.sub(a, n)))) -> {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{a}, Nt.Wd.num{n}) == Some{Nt.Wd.adr{Nat.sub(a, n)}} : Maybe<&2, Nt.Wd>}:
  fit.two(Nt.Wd.adr{Nat.sub(a, n)}, Some{Nt.Wd.adr{Nat.sub(a, n)}}, Nat.is_le(n, a), le, fit.yes(Nt.Wd.adr{Nat.sub(a, n)}, Nt.Nat.fits(Nat.sub(a, n)), h))

def span(+a: Nat, +b: Nat, le: Sp.Le(b, a), h: K.Yes(Nt.Nat.fits(Nat.sub(a, b)))) -> {Te.run.span(a, b) == Some{Nt.Wd.num{Nat.sub(a, b)}} : Maybe<&2, Nt.Wd>}:
  fit.two(Nt.Wd.num{Nat.sub(a, b)}, Some{Nt.Wd.num{Nat.sub(a, b)}}, Nat.is_le(b, a), le, fit.yes(Nt.Wd.num{Nat.sub(a, b)}, Nt.Nat.fits(Nat.sub(a, b)), h))

def sub(+a: Nat, +n: Nat, le: Sp.Le(n, a), h: K.Yes(Nt.Nat.fits(Nat.sub(a, n)))) -> {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{a}, Nt.Wd.num{n}) == Some{Nt.Wd.num{Nat.sub(a, n)}} : Maybe<&2, Nt.Wd>}:
  fit.two(Nt.Wd.num{Nat.sub(a, n)}, Some{Nt.Wd.num{Nat.sub(a, n)}}, Nat.is_le(n, a), le, fit.yes(Nt.Wd.num{Nat.sub(a, n)}, Nt.Nat.fits(Nat.sub(a, n)), h))

def half(+a: Nat, +y: Nt.Wd, h: K.Yes(Nt.Nat.fits(Nt.Nat.half(a)))) -> {Nt.Op.run(Nt.Op.half{}, Nt.Wd.num{a}, y) == Some{Nt.Wd.num{Nt.Nat.half(a)}} : Maybe<&2, Nt.Wd>}:
  fit.yes(Nt.Wd.num{Nt.Nat.half(a)}, Nt.Nat.fits(Nt.Nat.half(a)), h)

# Pointers
# --------

def adr.ptr(+t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +y: Nt.Wd, h: K.Yes(Nt.Nat.fits(a))) -> {Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{t, d, a, o}, y) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}:
  fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), h)

def move(+t: Nt.Cell, +d: Bool, +x: Nat, +o: Bool, +a: Nat, h: K.Yes(Nt.Nat.fits8(a))) -> {Nt.Op.run(Nt.Op.move{}, Nt.Wd.ptr{t, d, x, o}, Nt.Wd.adr{a}) == Some{Nt.Wd.ptr{t, d, a, o}} : Maybe<&2, Nt.Wd>}:
  fit.yes(Nt.Wd.ptr{t, d, a, o}, Nt.Nat.fits8(a), h)

def size(+t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +w: Nt.Wd, +n: Nat, e: {Nt.Op.size.of(t, w) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, h: K.Yes(Nt.Nat.fits(n))) ->
  {Nt.Op.run(Nt.Op.size{}, w, Nt.Wd.ptr{t, d, a, o}) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.size.of(t, w), Some{Nt.Wd.num{n}}, e) : {Maybe.bind(&2, Nt.Wd, Nt.Wd, _, x => Nt.Wd.fit(x)) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}
  fit.yes(Nt.Wd.num{n}, Nt.Nat.fits(n), h)

# Words of the memory
# -------------------

# the word i from the address a on
def load(+m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +a: Nat, +i: Nat, e: {end == Te.mul.of2(pages) : Nat}, h: Sp.Le(1n+Nat.add(i, a), end)) ->
  {Nt.Mem.load(m, pages, Nt.Wd.adr{a}, i) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nt.Mem.has(Nat.add(i, a), pages), True{}, K.le.lt(Nat.add(i, a), Te.mul.of2(pages), (%e : Sp.Le(1n+Nat.add(i, a), _); h : Sp.Le(1n+Nat.add(i, a), Te.mul.of2(pages))))) :
    {Nt.Mem.load.if(_, m, Nat.add(i, a)) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}
  {==}

def load.ptr(+m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +i: Nat, e: {end == Te.mul.of2(pages) : Nat}, h: Sp.Le(1n+Nat.add(i, a), end)) ->
  {Nt.Mem.load(m, pages, Nt.Wd.ptr{t, d, a, o}, i) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nt.Mem.has(Nat.add(i, a), pages), True{}, K.le.lt(Nat.add(i, a), Te.mul.of2(pages), (%e : Sp.Le(1n+Nat.add(i, a), _); h : Sp.Le(1n+Nat.add(i, a), Te.mul.of2(pages))))) :
    {Nt.Mem.load.if(_, m, Nat.add(i, a)) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}
  {==}

# an address of a cell is not that of the memory of arrays
def not.flat(a: Nat, h: Sp.Le(2n, a)) -> K.No(Nat.is_eq(a, Nt.Flat.at())):
  match a:
    case 0n:
      K.ff(K.No(Nat.is_eq(0n, Nt.Flat.at())), h)
    case 1n:
      K.ff(K.No(Nat.is_eq(1n, Nt.Flat.at())), h)
    case 2n+_:
      {==}

def store(+m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +end: Nat, +a: Nat, +w: Nt.Wd, e: {end == Hp.mul.words(g) : Nat}, h: Sp.Le(1n+a, end), two: Sp.Le(2n, a)) ->
  {Nt.State.store(Hp.State.of(m, r, g), a, w) == Some{Hp.State.of(Nt.Wds.set(m, a, w), r, g)} : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, Nt.Mem.has(a, Hp.Eng.pages(g)), True{}, K.le.lt(a, Hp.mul.words(g), (%e : Sp.Le(1n+a, _); h : Sp.Le(1n+a, Hp.mul.words(g))))) :
    {Nt.State.store.if(_ && Bool.not(Nat.is_eq(a, Nt.Flat.at())), a, w, m, Sp.Regs.words(r), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g)) == Some{Hp.State.of(Nt.Wds.set(m, a, w), r, g)} : Maybe<&2, Nt.State>}
  %Equal.sym(Bool, Nat.is_eq(a, Nt.Flat.at()), False{}, not.flat(a, two)) :
    {Nt.State.store.if(Bool.not(_), a, w, m, Sp.Regs.words(r), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g)) == Some{Hp.State.of(Nt.Wds.set(m, a, w), r, g)} : Maybe<&2, Nt.State>}
  {==}

# Tests
# -----

def lt.yes(+a: Nat, +b: Nat, h: Sp.Le(1n+a, b)) -> {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{a}, Nt.Wd.adr{b}) == Some{True{}} : Maybe<&2, Bool>}:
  K.some.eq(Bool, Nat.is_lt(a, b), True{}, K.le.lt(a, b, h))

def not.lt(a: Nat, b: Nat, h: Sp.Le(b, a)) -> K.No(Nat.is_lt(a, b)):
  match a b:
    case _ 0n:
      {==}
    case 0n 1n+_:
      K.ff(K.No(True{}), h)
    case 1n+p 1n+q:
      not.lt(p, q, h)

def lt.no(+a: Nat, +b: Nat, h: Sp.Le(b, a)) -> {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{a}, Nt.Wd.adr{b}) == Some{False{}} : Maybe<&2, Bool>}:
  K.some.eq(Bool, Nat.is_lt(a, b), False{}, not.lt(a, b, h))

# the same for numbers
def less.yes(+a: Nat, +b: Nat, h: Sp.Le(1n+a, b)) -> {Te.run.lt(a, b) == Some{True{}} : Maybe<&2, Bool>}:
  K.some.eq(Bool, Nat.is_lt(a, b), True{}, K.le.lt(a, b, h))

def less.no(+a: Nat, +b: Nat, h: Sp.Le(b, a)) -> {Te.run.lt(a, b) == Some{False{}} : Maybe<&2, Bool>}:
  K.some.eq(Bool, Nat.is_lt(a, b), False{}, not.lt(a, b, h))

# Tests
# -----

def some(-A: Data, -a: A, -b: A, h: {a == b : A}) -> {Some{a} == Some{b} : Maybe<&2, A>}:
  Equal.cong(A, Maybe<&2, A>, x => Some{x}, a, b, h)
