# arrays: what a function that makes an array gives
# ================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae
import ./arr_ops.bend as Ao
import ./arr_look.bend as Al
import ./arr_get.bend as Ag
import ./arr_push.bend as Au
import ./arr_dir.bend as Ad
import ./arr_num.bend as An
import ./arr_state.bend as As
import ./arr_fill.bend as Af

import ./gc_num.bend as Gn
import ../../../Shared/proofs/half.bend as H
import ./arr_tree.bend as At
import ./arr_room.bend as Ar
import ./arr_seal.bend as Ase

# The results
# -----------

# the run r gives a new array of 2^k elements, which stands for z
def Gives(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +k: Nat, +z: Sp.Tree) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, xs => Sp.And({r == Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, t} : Nt.Res},
    Sp.And(As.Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), xs, max), Sp.And(A.Dir.after(ds, xs), A.Arr(xs, a, 0n, k, z))))))))

# there is no array
def Gives.none(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.State, t => Sp.And({r == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}, Sp.And(As.Moves(s, t), A.Flat.is(Nt.State.flat(t), ds, max))))

def Tries(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +k: Nat, +z: Sp.Tree) -> Data:
  Sp.Alt(Gives.none(ds, max, s, r), Gives(ds, max, s, r, k, z))

# a run that goes on as r from the state t
def tries.of(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +t: Nt.State, +r: Nt.Res, +u: Nt.Res, +k: Nat, +z: Sp.Tree, mv: As.Moves(s, t), h: Tries(ds, max, t, r, k, z), g: @+x: Nt.Res -> {r == x : Nt.Res} -> {u == x : Nt.Res}) -> Tries(ds, max, s, u, k, z):
  match h:
    case Inl{Tuple{+v, Tuple{e, Tuple{m2, is2}}}}:
      Inl{(v, (g(Nt.Res.ret{Nt.Wd.none{}, v}, e), (As.moves.trans(s, t, v, mv, m2), is2)))}
    case Inr{Tuple{+a, Tuple{+v, Tuple{+xs, Tuple{e, Tuple{m2, rest}}}}}}:
      Inr{(a, (v, (xs, (g(Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, v}, e), (As.moves.trans(s, t, v, mv, m2), rest)))))}

def sees.new(+t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +b: Nat, +xs: List<&2, A.Blk>, has: A.Dir.has(xs, b, Ase.New(t, k, es))) -> A.Dir.sees(xs, 2n+b, t, es):
  +p = {2n+b : Nat}
  (b, (Ase.New(t, k, es), (has, ({==}, (%Equal.sym(Bool, Nat.is_eq(p, p), True{}, K.eq.refl(p)) : {A.Pick(_, es, None{}) == Some{es} : Maybe<&2, List<&2, A.Row()>>}; {==})))))

# the most words in the memory of arrays
def Most(+max: Nat) -> Nat:
  Nat.mul(max, Nt.Page.words())

def end.most(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> Sp.Le(A.Flat.end(f), Most(max)):
  L.le.mul(Nt.Flat.pages(f), max, Nt.Page.words(), Ar.flat.max(f, ds, max, h))

# the array at a in the directory xs is the block b, which has only its first version
def Whole(+xs: List<&2, A.Blk>, +a: Nat, +k: Nat, +z: Sp.Tree) -> Data:
  Hp.Ex(Nat, b => Hp.Ex(A.Sh, t => Hp.Ex(List<&2, A.Row()>, es => Sp.And({a == 2n+b : Nat}, Sp.And(A.Dir.has(xs, b, Ase.New(t, k, es)), Sp.And(Ase.Fresh(t, k, es), {z == A.Els.tree(t, k, 0n, es) : Sp.Tree}))))))

# as Gives, for an array that has a block of its own
def Born(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +k: Nat, +z: Sp.Tree) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, xs => Sp.And({r == Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, t} : Nt.Res},
    Sp.And(As.Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), xs, max), Sp.And(Ad.Stay(ds, xs), Whole(xs, a, k, z))))))))

def Bears(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +k: Nat, +z: Sp.Tree) -> Data:
  Sp.Alt(Gives.none(ds, max, s, r), Born(ds, max, s, r, k, z))

def whole.arr(+xs: List<&2, A.Blk>, +a: Nat, +k: Nat, +z: Sp.Tree, h: Whole(xs, a, k, z)) -> A.Arr(xs, a, 0n, k, z):
  (+b, (+t, (+es, (ea, (has, ((_, (_, (+len, _))), ez)))))) = h
  +n = Nt.Flat.size(k)
  %Equal.sym(Nat, a, 2n+b, ea) : A.Arr(xs, _, 0n, k, z)
  (t, (es, (sees.new(t, k, es, b, xs, has), ((%Equal.sym(Nat, A.Els.len(es), n, len) : Sp.Le(Nat.add(n, 0n), _); L.le.eq(Nat.add(n, 0n), n, K.add.zero(n))), (An.at.zero(k), ez)))))

def born.gives(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +k: Nat, +z: Sp.Tree, h: Born(ds, max, s, r, k, z)) -> Gives(ds, max, s, r, k, z):
  (+a, (+t, (+xs, (e, (mv, (is0, (st, w))))))) = h
  (a, (t, (xs, (e, (mv, (is0, (Ad.stay.after(ds, xs, st), whole.arr(xs, a, k, z, w))))))))

def bears.tries(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +k: Nat, +z: Sp.Tree, h: Bears(ds, max, s, r, k, z)) -> Tries(ds, max, s, r, k, z):
  match h:
    case Inl{no}:
      Inl{no}
    case Inr{g}:
      Inr{born.gives(ds, max, s, r, k, z, g)}

def seal.born.of(+t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +b: Nat, fresh: Ase.Fresh(t, k, es), ez: {z == A.Els.tree(t, k, 0n, es) : Sp.Tree},
  h: Ase.Done(ds, max, s, r, k, b, Ase.New(t, k, es))) -> Born(ds, max, s, r, k, z):
  (+u, (e, (mv, (+xs, (is0, (has, af)))))) = h
  (2n+b, (u, (xs, (e, (mv, (is0, (af, (b, (t, (es, ({==}, (has, (fresh, ez)))))))))))))

def seal.born(+q: Nat, +t: A.Sh, +b0: Nat, +o: Bool, +k: Nat, +es: List<&2, A.Row()>, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +b: Nat, +fs: List<&2, Nt.Fun>, +found: Ase.Seal.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +flat: A.Flat.is(f, ds, max), +place: Af.Place(ds, Nt.Flat.ws(f), Ase.Size(t, Nt.Flat.size(k)), b), +fresh: Ase.Fresh(t, k, es), els: A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(f), 3n+b), +hi: Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(k)), b), A.Flat.end(f)), ez: {z == A.Els.tree(t, k, 0n, es) : Sp.Tree}) ->
  Born(ds, max, s, Ase.Seal.run(2n+q, b, Nt.Flat.size(k), t, b0, o, s, fs), k, z):
  seal.born.of(t, k, es, z, ds, max, s, Ase.Seal.run(2n+q, b, Nt.Flat.size(k), t, b0, o, s, fs), b, fresh, ez, Ase.seal.is(q, t, b0, o, k, es, ds, max, s, f, b, fs, found, hf, c, flat, place, fresh, els, hi))

# LAW: Rt.array.seal gives the array of the elements that the loops put in a free place
def seal.run(+q: Nat, +t: A.Sh, +b0: Nat, +o: Bool, +k: Nat, +es: List<&2, A.Row()>, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +b: Nat, +fs: List<&2, Nt.Fun>, +found: Ase.Seal.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +flat: A.Flat.is(f, ds, max), +place: Af.Place(ds, Nt.Flat.ws(f), Ase.Size(t, Nt.Flat.size(k)), b), +fresh: Ase.Fresh(t, k, es), els: A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(f), 3n+b), +hi: Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(k)), b), A.Flat.end(f)), ez: {z == A.Els.tree(t, k, 0n, es) : Sp.Tree}) ->
  Gives(ds, max, s, Ase.Seal.run(2n+q, b, Nt.Flat.size(k), t, b0, o, s, fs), k, z):
  born.gives(ds, max, s, Ase.Seal.run(2n+q, b, Nt.Flat.size(k), t, b0, o, s, fs), k, z, seal.born(q, t, b0, o, k, es, z, ds, max, s, f, b, fs, found, hf, c, flat, place, fresh, els, hi, ez))

# Elements
# --------

def all.fine(+r: Nat, n: Nat, +v: List<&2, Nt.Wd>, +sc: A.Row.is(r, v)) -> A.Els.fine(r, At.Els.all(n, v)):
  match n:
    case 0n:
      Unit{}
    case 1n+q:
      (sc, all.fine(r, q, v, sc))

def app.fine(+r: Nat, xs: List<&2, A.Row()>, +ys: List<&2, A.Row()>, h: A.Els.fine(r, xs), g: A.Els.fine(r, ys)) -> A.Els.fine(r, At.Els.app(xs, ys)):
  match xs h:
    case Nil{} _:
      g
    case Con{_, +rest} Tuple{e, more}:
      (e, app.fine(r, rest, ys, more, g))

def row.fine(+r: Nat, +es: List<&2, A.Row()>, +j: Nat, +f: A.Els.fine(r, es), x: Hp.Ex(A.Row(), w => {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>})) -> A.Row.is(r, A.Row.or(A.Els.get(es, j))):
  (+w, e0) = x
  +e = {e0 : {A.Els.get(es, j) == Some{w} : Maybe<&2, A.Row()>}}
  %Equal.sym(Maybe<&2, A.Row()>, A.Els.get(es, j), Some{w}, e) : A.Row.is(r, A.Row.or(_))
  Ae.fine.get(r, es, j, w, f, e)

def cut.fine(+r: Nat, n: Nat, +s: Nat, +es: List<&2, A.Row()>, +f: A.Els.fine(r, es), +le: Sp.Le(Nat.add(n, s), A.Els.len(es))) -> A.Els.fine(r, At.Els.cut(n, s, es)):
  match n:
    case 0n:
      Unit{}
    case 1n+(+q):
      +len = A.Els.len(es)
      (row.fine(r, es, s, f, Ae.get.some(es, s, L.lin([s, len, q], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (le, Unit{}), {==}))), cut.fine(r, q, 1n+s, es, f, L.lin([q, s, len], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le, Unit{}), {==})))

# Numbers
# -------

def size.mono(k: Nat, j: Nat, h: Sp.Le(k, j)) -> Sp.Le(Nt.Flat.size(k), Nt.Flat.size(j)):
  match k j:
    case 0n +j0:
      At.size.some(j0)
    case 1n+(+k0) 0n:
      K.ff(Sp.Le(Nt.Flat.size(1n+k0), 1n), h)
    case 1n+(+p) 1n+(+q):
      Ft.le.double(Nt.Flat.size(p), Nt.Flat.size(q), size.mono(p, q, h))

def double.two(+x: Nat) -> {Nat.double(x) == Nat.add(x, x) : Nat}:
  At.double.add(x)

# n rows of at most c words
def rows.le(n: Nat, +r: Nat, +c: Nat, +h: Sp.Le(r, c)) -> Sp.Le(Nat.mul(n, r), Nat.mul(n, c)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      L.lin([r, c, Nat.mul(p, r), Nat.mul(p, c)], L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{3n}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{2n}, L.V{3n}}], (h, (rows.le(p, r, c, h), Unit{})), {==})

def four.times(n: Nat) -> {Nat.mul(n, 16n) == Gn.Nat.twice(4n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => Nat.add(16n, x), Nat.mul(p, 16n), Gn.Nat.twice(4n, p), four.times(p))

# rows of at most eight words
def ask.le(+r: Nat, +n: Nat, +x: Nat, +few: Sp.Le(r, 8n), +h: Sp.Le(1n+n, x)) -> Sp.Le(A.Block.size(r, n), Gn.Nat.twice(5n, x)):
  +y = Gn.Nat.twice(4n, x)
  %Equal.sym(Nat, Nat.double(y), Nat.add(y, y), double.two(y)) : Sp.Le(A.Block.size(r, n), _)
  %four.times(x) : Sp.Le(A.Block.size(r, n), Nat.add(_, _))
  +b = {rows.le(n, r, 16n, K.le.trans(r, 8n, 16n, few, {==})) : Sp.Le(Nat.mul(n, r), Nat.mul(n, 16n))}
  +d = {Am.mul.le(1n+n, x, 16n, h) : Sp.Le(Nat.mul(1n+n, 16n), Nat.mul(x, 16n))}
  L.lin([Nat.mul(n, r), Nat.mul(n, 16n), Nat.mul(x, 16n)], L.P{L.C{3n}, L.V{0n}}, L.P{L.V{2n}, L.V{2n}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{16n}, L.V{1n}}, L.V{2n}}], (b, (d, Unit{})), {==})

def small(+k: Nat, +d: Nat, +x: U32, +y: U32, h: Sp.Le(k, d), e: {U32.to_nat(x) == Nt.Flat.size(d) : Nat}, c: {H.carry(1, x) == False{} : Bool}, g: {U32.add(1, x) == y : U32}) -> Sp.Le(1n+Nt.Flat.size(k), U32.to_nat(y)):
  %g : Sp.Le(1n+Nt.Flat.size(k), U32.to_nat(_))
  %Gn.lit.add(1, x, c) : Sp.Le(1n+Nt.Flat.size(k), _)
  %Equal.sym(Nat, U32.to_nat(x), Nt.Flat.size(d), e) : Sp.Le(Nt.Flat.size(k), _)
  size.mono(k, d, h)

# the words of a block of the largest array are not many
def ask.of(+r: Nat, +n: Nat, +a: U32, +b: U32, +few: Sp.Le(r, 8n), +f: {Gn.Twice.fits(5n, a) == True{} : Bool}, +t: {U32.is_le(Gn.Twice(5n, a), b) == True{} : Bool}, +h: Sp.Le(1n+n, U32.to_nat(a))) -> Sp.Le(A.Block.size(r, n), U32.to_nat(b)):
  +x = U32.to_nat(a)
  K.le.trans(A.Block.size(r, n), Gn.Nat.twice(5n, x), U32.to_nat(b), ask.le(r, n, x, few, h), (%Gn.lit.twice(5n, a, f) : Sp.Le(_, U32.to_nat(b)); Gn.lit.le(Gn.Twice(5n, a), b, t)))

def four() -> {An.Pow(23n) == 8388608 : U32}:
  {==}

def four.nat() -> {U32.to_nat(8388608) == Nt.Flat.size(23n) : Nat}:
  %four() : {U32.to_nat(_) == Nt.Flat.size(23n) : Nat}
  An.pow.nat(23n, {==})

def five.carry() -> {H.carry(1, 8388608) == False{} : Bool}:
  {==}

def five() -> {U32.add(1, 8388608) == 8388609 : U32}:
  {==}

def ask.fits() -> {Gn.Twice.fits(5n, 8388609) == True{} : Bool}:
  {==}

def ask.most() -> {U32.is_le(Gn.Twice(5n, 8388609), Sp.Ask.most()) == True{} : Bool}:
  {==}

# a shape has some fields, and not many
def sh.most(+t: A.Sh, h: A.Sh.fine(t)) -> Sp.And(Sp.Le(1n, A.Sh.r(t)), Sp.Le(A.Sh.r(t), 8n)):
  match h:
    case Inl{e}:
      %Equal.sym(A.Sh, t, A.Sh.one(), e) : Sp.And(Sp.Le(1n, A.Sh.r(_)), Sp.Le(A.Sh.r(_), 8n))
      ({==}, {==})
    case Inr{Tuple{_, x}}:
      x

def ask(+t: A.Sh, +k: Nat, +sh: A.Sh.fine(t), +deep: Sp.Le(k, Nt.Flat.depth())) -> Sp.Le(A.Block.size(A.Sh.r(t), Nt.Flat.size(k)), U32.to_nat(Sp.Ask.most())):
  ask.of(A.Sh.r(t), Nt.Flat.size(k), 8388609, Sp.Ask.most(), L.snd(Sp.Le(1n, A.Sh.r(t)), Sp.Le(A.Sh.r(t), 8n), sh.most(t, sh)), ask.fits(), ask.most(), small(k, 23n, 8388608, 8388609, deep, four.nat(), five.carry(), five()))
