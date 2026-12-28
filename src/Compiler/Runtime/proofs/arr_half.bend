# arrays: the two halves of a flat array
# ======================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as No
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_num.bend as Gn
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_els.bend as Ae
import ./arr_look.bend as Al
import ./arr_ops.bend as Ao
import ./arr_get.bend as Ag
import ./arr_num.bend as An
import ./arr_state.bend as As
import ./arr_made.bend as Ad2
import ./arr_ver.bend as Av
import ./arr_set.bend as As2
import ./arr_node.bend as Aq

# Multiples
# ---------

def at.double(+k: Nat, +y: Nat, h: {Nt.Flat.is_at(k, y) == True{} : Bool}) -> {Nt.Flat.is_at(1n+k, Nat.double(y)) == True{} : Bool}:
  %Equal.sym(Nat, Nt.Nat.half(Nat.double(y)), y, An.half.double(y)) : {Bool.and(Nat.is_eq(Nat.double(_), Nat.double(y)), Nt.Flat.is_at(k, _)) == True{} : Bool}
  K.and.i(Nat.is_eq(Nat.double(y), Nat.double(y)), Nt.Flat.is_at(k, y), K.eq.refl(Nat.double(y)), h)

# a multiple of 2^(1+k) is one of 2^k
def at.low(k: Nat, +s: Nat, +h: {Nt.Flat.is_at(1n+k, s) == True{} : Bool}) -> {Nt.Flat.is_at(k, s) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      +e = Nat.is_eq(Nat.double(Nt.Nat.half(s)), s)
      +t = Nt.Nat.half(s)
      K.and.i(e, Nt.Flat.is_at(j, t), K.and.l(e, Nt.Flat.is_at(1n+j, t), h), at.low(j, t, K.and.r(e, Nt.Flat.is_at(1n+j, t), h)))

# and the next multiple of 2^k is one too
def at.high(k: Nat, +s: Nat, +h: {Nt.Flat.is_at(1n+k, s) == True{} : Bool}) -> {Nt.Flat.is_at(k, Nat.add(Nt.Flat.size(k), s)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      +e = Nat.is_eq(Nat.double(Nt.Nat.half(s)), s)
      +t = Nt.Nat.half(s)
      +n = Nt.Flat.size(j)
      %K.eq.nat(Nat.double(t), s, K.and.l(e, Nt.Flat.is_at(1n+j, t), h)) : {Nt.Flat.is_at(1n+j, Nat.add(Nat.double(n), _)) == True{} : Bool}
      %Equal.sym(Nat, Nat.add(Nat.double(n), Nat.double(t)), Nat.double(Nat.add(n, t)), Gn.add.double(n, t)) : {Nt.Flat.is_at(1n+j, _) == True{} : Bool}
      at.double(j, Nat.add(n, t), at.high(j, t, K.and.r(e, Nt.Flat.is_at(1n+j, t), h)))

# A word for the array
# --------------------

def size.pos(k: Nat) -> Sp.Le(1n, Nt.Flat.size(k)):
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +n = Nt.Flat.size(p)
      %Equal.sym(Nat, Nat.double(n), Nat.add(n, n), Gn.double.add(n)) : Sp.Le(1n, _)
      +h = size.pos(p)
      L.lin([n], L.C{1n}, L.P{L.V{0n}, L.V{0n}}, [L.F{L.C{1n}, L.V{0n}}], (h, Unit{}), {==})

def code.sum(+k: Nat, +s: Nat, +x: Nat, +h: Sp.Le(Nat.add(Nt.Flat.size(k), s), x)) -> Sp.Le(1n+Nt.Flat.code(s, k), Nat.double(x)):
  +n = Nt.Flat.size(k)
  %Equal.sym(Nat, Nat.double(x), Nat.add(x, x), Gn.double.add(x)) : Sp.Le(1n+Nat.add(n, Nat.double(s)), _)
  %Equal.sym(Nat, Nat.double(s), Nat.add(s, s), Gn.double.add(s)) : Sp.Le(1n+Nat.add(n, _), Nat.add(x, x))
  +g = size.pos(k)
  L.lin([n, s, x], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}}, L.P{L.V{2n}, L.V{2n}}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.C{1n}, L.V{0n}}], (h, (h, (g, Unit{}))), {==})

# a sees array has at most 2^22 elements
def len.block(+f: Nt.Wd, +ds: List<&2, A.Blk>, +a: Nat, +ea: List<&2, A.Row()>, +b: Nat, x: A.Blk, +at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, g: Al.Block.is(x, b, Nt.Flat.ws(f), A.Dir.end(ds))) -> Sp.Le(A.Els.len(ea), Nt.Flat.size(Nt.Flat.depth())):
  match x g:
    case A.Blk{+u, +j, +es, +us} Tuple{Tuple{Tuple{Tuple{_, Tuple{deep, len}}, _}, _}, _}:
      %Equal.sym(Nat, A.Els.len(ea), Nt.Flat.size(j), Equal.trans(Nat, A.Els.len(ea), A.Els.len(es), Nt.Flat.size(j), Ae.vers.len(us, es, 2n+b, a, ea, at), len)) : Sp.Le(_, Nt.Flat.size(Nt.Flat.depth()))
      Ad2.size.mono(j, Nt.Flat.depth(), deep)
    case A.Gap{_} _:
      K.none.some(List<&2, A.Row()>, Sp.Le(A.Els.len(ea), Nt.Flat.size(Nt.Flat.depth())), ea, at)
    case A.Log{_, _} _:
      K.none.some(List<&2, A.Row()>, Sp.Le(A.Els.len(ea), Nt.Flat.size(Nt.Flat.depth())), ea, at)

def len.sees(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, +flat: A.Flat.is(f, ds, max), sees: A.Dir.sees(ds, a, t, ea)) -> Sp.Le(A.Els.len(ea), Nt.Flat.size(Nt.Flat.depth())):
  (+b, (+x, (has, (_, at0)))) = sees
  +at = {at0 : {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}}
  len.block(f, ds, a, ea, b, x, at, Al.dir.block(ds, Nt.Flat.ws(f), b, x, Av.flat.dir(f, ds, max, flat), has))

def lt.cmp(+a: U32, +b: U32, h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) -> {U32.is_lt(a, b) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Gn.lit.cmp(a, b)) : {Cmp.is_lt(_) == True{} : Bool}
  h

def nat.back(+n: Nat, h: {Nt.Nat.fits(n) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  K.eq.nat(U32.to_nat(U32.from_nat(n)), n, h)

# n is below the literal y
def lt.lit(+n: Nat, +y: U32, +h: Sp.Le(1n+n, U32.to_nat(y))) -> Sp.And({U32.is_lt(U32.from_nat(n), y) == True{} : Bool}, {Nt.Nat.fits(n) == True{} : Bool}):
  +fits = {Ft.fits.le(n, y, K.le.trans(n, 1n+n, U32.to_nat(y), L.le.up(1n, n), h)) : {Nt.Nat.fits(n) == True{} : Bool}}
  (lt.cmp(U32.from_nat(n), y, (%Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, nat.back(n, fits)) : {Nat.is_lt(_, U32.to_nat(y)) == True{} : Bool}; K.le.lt(n, U32.to_nat(y), h))), fits)

def twice.lit(+x: U32, +y: U32, +t: {Gn.Twice.fits(1n, x) == True{} : Bool}, +e: {Gn.Twice(1n, x) == y : U32}) -> {U32.to_nat(y) == Nat.double(U32.to_nat(x)) : Nat}:
  %e : {U32.to_nat(_) == Nat.double(U32.to_nat(x)) : Nat}
  Gn.lit.twice(1n, x, t)

def code.of(+k: Nat, +s: Nat, +x: U32, +y: U32, +e: {U32.to_nat(y) == Nat.double(U32.to_nat(x)) : Nat}, +h: Sp.Le(Nat.add(Nt.Flat.size(k), s), U32.to_nat(x))) -> Sp.And({U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), y) == True{} : Bool}, {Nt.Nat.fits(Nt.Flat.code(s, k)) == True{} : Bool}):
  lt.lit(Nt.Flat.code(s, k), y, (%Equal.sym(Nat, U32.to_nat(y), Nat.double(U32.to_nat(x)), e) : Sp.Le(1n+Nt.Flat.code(s, k), _); code.sum(k, s, U32.to_nat(x), h)))

def and.three(+p: Bool, +q: Bool, +r: Bool, +t: Bool, +a: {p == True{} : Bool}, +b: {q == True{} : Bool}, c: Sp.And({r == True{} : Bool}, {t == True{} : Bool})) -> {(p && q && r && t) == True{} : Bool}:
  (c1, c2) = c
  K.and.i(p && q && r, t, K.and.i(p && q, r, K.and.i(p, q, a, b), c1), c2)

def four() -> {An.Pow(Nt.Flat.depth()) == 8388608 : U32}:
  {==}

def len.lit(+n: Nat, +d: Nat, +x: U32, +e: {An.Pow(d) == x : U32}, +deep: Sp.Le(d, Nt.Flat.depth()), h: Sp.Le(n, Nt.Flat.size(d))) -> Sp.Le(n, U32.to_nat(x)):
  %Equal.sym(Nat, U32.to_nat(x), Nt.Flat.size(d), Aq.most.of(d, x, e, deep)) : Sp.Le(n, _)
  h

def fits.go(+k: Nat, +s: Nat, +y: U32, +deep: {Nat.is_le(k, Nt.Flat.depth()) == True{} : Bool}, +at: {Nt.Flat.is_at(k, s) == True{} : Bool}, h: Sp.And({U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), y) == True{} : Bool}, {Nt.Nat.fits(Nt.Flat.code(s, k)) == True{} : Bool})) ->
  {(Nat.is_le(k, Nt.Flat.depth()) && Nt.Flat.is_at(k, s) && U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), y) && Nt.Nat.fits(Nt.Flat.code(s, k))) == True{} : Bool}:
  and.three(Nat.is_le(k, Nt.Flat.depth()), Nt.Flat.is_at(k, s), U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), y), Nt.Nat.fits(Nt.Flat.code(s, k)), deep, at, h)

def two() -> {U32.to_nat(16777216) == Nat.double(U32.to_nat(8388608)) : Nat}:
  twice.lit(8388608, 16777216, {==}, {==})

def most.of(+n: Nat, +m: Nat, +d: Nat, +x: U32, +e: {An.Pow(d) == x : U32}, +deep: Sp.Le(d, Nt.Flat.depth()), +le: Sp.Le(n, m), +top: Sp.Le(m, Nt.Flat.size(d))) -> Sp.Le(n, U32.to_nat(x)):
  len.lit(n, d, x, e, deep, K.le.trans(n, m, Nt.Flat.size(d), le, top))

def len.most(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, +n: Nat, +flat: A.Flat.is(f, ds, max), +sees: A.Dir.sees(ds, a, t, ea), +le: Sp.Le(n, A.Els.len(ea))) -> Sp.Le(n, U32.to_nat(8388608)):
  most.of(n, A.Els.len(ea), Nt.Flat.depth(), 8388608, four(), {==}, le, len.sees(f, ds, max, a, t, ea, flat, sees))

def code.at(+k: Nat, +s: Nat, +h: Sp.Le(Nat.add(Nt.Flat.size(k), s), U32.to_nat(8388608))) -> Sp.And({U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), 16777216) == True{} : Bool}, {Nt.Nat.fits(Nt.Flat.code(s, k)) == True{} : Bool}):
  code.of(k, s, 8388608, 16777216, two(), h)

def fits.of(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, +s: Nat, +k: Nat, +flat: A.Flat.is(f, ds, max), +sees: A.Dir.sees(ds, a, t, ea), +le: Sp.Le(Nat.add(Nt.Flat.size(k), s), A.Els.len(ea)), +at: {Nt.Flat.is_at(k, s) == True{} : Bool}) ->
  {Nt.Flat.fits(s, k) == True{} : Bool}:
  fits.go(k, s, 16777216, Aq.deep.sees(f, ds, max, a, t, ea, k, s, flat, le, sees), at, code.at(k, s, len.most(f, ds, max, a, t, ea, Nat.add(Nt.Flat.size(k), s), flat, sees, le)))

# the address of an array that is there is in the memory
def in.sees(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +flat: A.Flat.is(f, ds, max), +sees: A.Dir.sees(ds, a, t, ea)) -> Ao.In(f, a):
  (+b, (+x, (+has, (+sh, +at)))) = sees
  +ws = Nt.Flat.ws(f)
  +m = {Ag.flat.reads(ds, f, max, c, flat) : Ag.Reads(ds, f)}
  +in = {Av.flat.dir(f, ds, max, flat) : A.Dir.in(ds, Nt.Flat.ws(f))}
  Al.held.in(ds, f, a, 1n, 1n+a, Ag.reads.memory(ds, f, m), L.snd(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Al.Held(ds, a, 1n), Ag.blk.word(x, ds, ws, in, a, t, b, ea, Ag.reads.linked(ds, f, b, x, m, has), has, Al.dir.block(ds, ws, b, x, in, has), sh, at)), K.le.refl(1n+a))

# LAW: a word can be an array that is there
def fit(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s: Nat, +k: Nat, +z: Sp.Tree, +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(f, ds, max), h: A.Arr(ds, a, s, k, z)) ->
  {Nt.Wd.fit(Nt.Wd.arr{a, s, k, False{}}) == Some{Nt.Wd.arr{a, s, k, False{}}} : Maybe<&2, Nt.Wd>}:
  (+t, (+ea, (+sees, (+le, (+at, _))))) = h
  O.fit.yes(Nt.Wd.arr{a, s, k, False{}}, Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), K.and.i(Nt.Nat.fits8(a), Nt.Flat.fits(s, k),
    Ft.eight(a, A.Flat.end(f), As.flat.cap(f, ds, max, hm, flat), in.sees(f, ds, max, a, t, ea, As.flat.cap(f, ds, max, hm, flat), flat, sees)), fits.of(f, ds, max, a, t, ea, s, k, flat, sees, le, at)))

# The halves
# ----------

def Tree.part(z: Sp.Tree, +i: Nat) -> Sp.Tree:
  match z:
    case Sp.Tree.cell{_, _, xs}:
      Maybe.default(&2, Sp.Tree, Hp.Tree.at(xs, i), Sp.Tree.nil{})
    case _:
      Sp.Tree.nil{}

def Half(+k: Nat, +s: Nat, first: Bool) -> Nat:
  match first:
    case True{}:
      s
    case False{}:
      Nat.add(Nt.Flat.size(k), s)

def Half.i(first: Bool) -> Nat:
  match first:
    case True{}:
      0n
    case False{}:
      1n

def low.le(+k: Nat, +s: Nat, +n: Nat, +h: Sp.Le(Nat.add(Nt.Flat.size(1n+k), s), n)) -> Sp.Le(Nat.add(Nt.Flat.size(k), s), n):
  +c = Nt.Flat.size(k)
  +g = {(%Gn.double.add(c) : Sp.Le(Nat.add(_, s), n); h) : Sp.Le(Nat.add(Nat.add(c, c), s), n)}
  L.lin([c, s, n], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (g, Unit{}), {==})

def high.le(+k: Nat, +s: Nat, +n: Nat, +h: Sp.Le(Nat.add(Nt.Flat.size(1n+k), s), n)) -> Sp.Le(Nat.add(Nt.Flat.size(k), Nat.add(Nt.Flat.size(k), s)), n):
  +c = Nt.Flat.size(k)
  +g = {(%Gn.double.add(c) : Sp.Le(Nat.add(_, s), n); h) : Sp.Le(Nat.add(Nat.add(c, c), s), n)}
  L.lin([c, s, n], L.P{L.V{0n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (g, Unit{}), {==})

def half.low(+ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +z: Sp.Tree, h: A.Arr(ds, a, s, 1n+k, z)) -> A.Arr(ds, a, s, k, Tree.part(z, 0n)):
  (+t, (+ea, (+sees, (+le, (+at, e))))) = h
  (t, (ea, (sees, (low.le(k, s, A.Els.len(ea), le), (at.low(k, s, at), Equal.cong(Sp.Tree, Sp.Tree, y => Tree.part(y, 0n), z, A.Els.tree(t, 1n+k, s, ea), e))))))

def half.high(+ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +z: Sp.Tree, h: A.Arr(ds, a, s, 1n+k, z)) -> A.Arr(ds, a, Nat.add(Nt.Flat.size(k), s), k, Tree.part(z, 1n)):
  (+t, (+ea, (+sees, (+le, (+at, e))))) = h
  (t, (ea, (sees, (high.le(k, s, A.Els.len(ea), le), (at.high(k, s, at), Equal.cong(Sp.Tree, Sp.Tree, y => Tree.part(y, 1n), z, A.Els.tree(t, 1n+k, s, ea), e))))))

# LAW: each half of an array is one
def half(first: Bool, +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +z: Sp.Tree, h: A.Arr(ds, a, s, 1n+k, z)) -> A.Arr(ds, a, Half(k, s, first), k, Tree.part(z, Half.i(first))):
  match first:
    case True{}:
      half.low(ds, a, s, k, z, h)
    case False{}:
      half.high(ds, a, s, k, z, h)

# LAW: an operation that takes half of an array gives a word for it
def Half.op(first: Bool) -> Nt.Op:
  match first:
    case True{}:
      Nt.Op.left{}
    case False{}:
      Nt.Op.right{}

def half.op(first: Bool, +a: Nat, +s: Nat, +k: Nat, +u: Bool, h: {Nt.Wd.fit(Nt.Wd.arr{a, Half(k, s, first), k, False{}}) == Some{Nt.Wd.arr{a, Half(k, s, first), k, False{}}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Op.run(Half.op(first), Nt.Wd.arr{a, s, 1n+k, u}, Nt.Wd.none{}) == Some{Nt.Wd.arr{a, Half(k, s, first), k, False{}}} : Maybe<&2, Nt.Wd>}:
  match first:
    case True{}:
      h
    case False{}:
      h
