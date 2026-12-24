# arrays: what a function that makes an array gives
# ================================================

import Base
import ../../shared/wasm/kit.bend as K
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
import ../../shared/wasm/half.bend as H
import ./arr_tree.bend as At
import ./arr_room.bend as Ar
import ./arr_seal.bend as Ase

# The results
# -----------

# the run r gives a new array of 2^k elements, which stands for z
def Gives(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +k: Nat, +z: Sp.Tree) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, xs => Sp.And({r == Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, t} : Nt.Res},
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
      Inr{(a, (v, (xs, (g(Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, v}, e), (As.moves.trans(s, t, v, mv, m2), rest)))))}

def sees.new(+t: A.Sh, +k: Nat, +es: List<&2, A.El>, +b: Nat, +xs: List<&2, A.Blk>, has: A.Dir.has(xs, b, Ase.New(t, k, es))) -> A.Dir.sees(xs, Ase.First(t, Nt.Flat.size(k), b), t, es):
  +p = Ase.First(t, Nt.Flat.size(k), b)
  (b, (Ase.New(t, k, es), (has, ({==}, (%Equal.sym(Bool, Nat.is_eq(p, p), True{}, K.eq.refl(p)) : {A.Pick(_, es, None{}) == Some{es} : Maybe<&2, List<&2, A.El>>}; {==})))))

# the most words in the memory of arrays
def Most(+max: Nat) -> Nat:
  Nat.mul(max, Nt.Page.words())

def end.most(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> Sp.Le(A.Flat.end(f), Most(max)):
  L.le.mul(Nt.Flat.pages(f), max, Nt.Page.words(), Ar.flat.max(f, ds, max, h))

def seal.gives(+t: A.Sh, +k: Nat, +es: List<&2, A.El>, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +b: Nat, +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, ez: {z == A.Els.tree(t, k, 0n, es) : Sp.Tree},
  h: Ase.Done(ds, max, s, r, Ase.First(t, Nt.Flat.size(k), b), k, b, Ase.New(t, k, es))) -> Gives(ds, max, s, r, k, z):
  (+u, (+xs, (e, (mv, (is0, (has, af)))))) = h
  +n = Nt.Flat.size(k)
  (Ase.First(t, n, b), (u, (xs, (e, (mv, (is0, (af, (t, (es, (sees.new(t, k, es, b, xs, has), ((%Equal.sym(Nat, A.Els.len(es), n, len) : Sp.Le(Nat.add(n, 0n), _); L.le.eq(Nat.add(n, 0n), n, K.add.zero(n))), (An.at.zero(k), ez))))))))))))

# LAW: Rt.array.seal gives the array of the elements that the loops put in a free place
def seal.run(+q: Nat, +t: A.Sh, +b0: Nat, +k: Nat, +es: List<&2, A.El>, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +b: Nat, +fs: List<&2, Nt.Fun>, +found: Ase.Seal.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +flat: A.Flat.is(f, ds, max), +place: Af.Place(ds, Nt.Flat.ws(f), Ase.Size(t, Nt.Flat.size(k)), b), +fresh: Ase.Fresh(t, k, es, b), els: A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(f), 2n+b), +hi: Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(k)), b), A.Flat.end(f)), ez: {z == A.Els.tree(t, k, 0n, es) : Sp.Tree}) ->
  Gives(ds, max, s, Ase.Seal.run(1n+q, b, Nt.Flat.size(k), t, b0, s, fs), k, z):
  (_, (_, (+len, _))) = fresh
  seal.gives(t, k, es, z, ds, max, s, Ase.Seal.run(1n+q, b, Nt.Flat.size(k), t, b0, s, fs), b, len, ez, Ase.seal.is(q, t, b0, k, es, ds, max, s, f, b, fs, found, hf, c, flat, place, fresh, els, hi))

# Elements
# --------

# other fields in one element, whose mark stays
def els.row(+r: Nat, es: List<&2, A.El>, +ws: List<&2, Nt.Wd>, +a: Nat, j: Nat, +v: List<&2, Nt.Wd>, +w: List<&2, Nt.Wd>, +m: Nat, +len: {List.length(&2, Nt.Wd, v) == r : Nat}, +get: Al.Same(es, j, A.El{w, m}), fine: A.Els.fine(r, es), in: A.Els.in(r, es, ws, a)) ->
  A.Els.in(r, A.Els.set(es, j, A.El{v, m}), Am.Puts(Au.Row.puts(v, 1n+Nat.add(Nat.mul(j, 1n+r), a)), ws), a):
  match es j fine in:
    case Nil{} _ _ _:
      Unit{}
    case Con{A.El{+x0, +y}, +rest} 0n Tuple{_, f2} Tuple{k, Tuple{_, more}}:
      +ps = {Au.Row.puts(v, 1n+a) : List<&2, Am.Put>}
      +a2 = {1n+Nat.add(r, a) : Nat}
      +hi = Nat.add(Nat.mul(A.Els.len(rest), 1n+r), a2)
      +ins = {Au.row.inside(r, v, 1n+a, 1n+a, a2, len, K.le.refl(1n+a), L.lin([r, a], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==})) : Au.Inside(ps, 1n+a, a2)}
      (Am.is.out(ps, ws, a, 1n+a, a, Nt.Wd.num{m}, K.le.refl(a), K.le.refl(1n+a), Au.out.below(ps, 1n+a, a2, a, 1n+a, K.le.refl(1n+a), ins), (%Ae.mark.inj(x0, y, w, m, get) : A.Is(ws, a, Nt.Wd.num{_}); k)),
        (Au.row.same(v, ws, 1n+a), Am.els.out(r, rest, ps, ws, a2, hi, a2, K.le.refl(a2), K.le.refl(hi), Au.out.above(ps, 1n+a, a2, a2, hi, K.le.refl(a2), ins), f2, more)))
    case Con{A.El{+x0, +y}, +rest} 1n+(+p) Tuple{Tuple{+lw, _}, f2} Tuple{i, Tuple{k, more}}:
      +a2 = {1n+Nat.add(r, a) : Nat}
      +y0 = Nat.mul(p, 1n+r)
      +x = Nat.add(y0, a2)
      %L.ring([y0, a, r], L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.V{2n}, L.V{1n}}}}, L.P{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, L.V{1n}}, {==}, {==}) : Sp.And(A.Is(Am.Puts(Au.Row.puts(v, 1n+_), ws), a, Nt.Wd.num{y}),
        Sp.And(A.Row.in(x0, Am.Puts(Au.Row.puts(v, 1n+_), ws), 1n+a), A.Els.in(r, A.Els.set(rest, p, A.El{v, m}), Am.Puts(Au.Row.puts(v, 1n+_), ws), a2)))
      +ps = {Au.Row.puts(v, 1n+x) : List<&2, Am.Put>}
      +hi = Nat.add(r, 1n+x)
      +o = {Au.out.below(ps, a2, hi, a, a2, K.le.refl(a2), Au.row.inside(r, v, 1n+x, a2, hi, len, L.lin([a2, y0], L.V{0n}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==}), K.le.refl(hi))) : Am.Out(ps, a, a2)}
      (Am.is.out(ps, ws, a, a2, a, Nt.Wd.num{y}, K.le.refl(a), L.lin([a, r], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==}), o, i),
        (Am.row.stay(r, x0, ps, ws, a, a2, 1n+a, L.lin([a], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([a, r], L.P{L.V{1n}, L.P{L.C{1n}, L.V{0n}}}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==}), o, lw, k), els.row(r, rest, ws, a2, p, v, w, m, len, get, f2, more)))

def cut.marked(n: Nat, +s: Nat, +es: List<&2, A.El>, +p: Nat) -> A.Els.marked(At.Els.cut(n, s, es, p), p):
  match n:
    case 0n:
      Unit{}
    case 1n+q:
      ({==}, cut.marked(q, 1n+s, es, p))

def all.marked(n: Nat, +v: List<&2, Nt.Wd>, +p: Nat) -> A.Els.marked(At.Els.all(n, v, p), p):
  match n:
    case 0n:
      Unit{}
    case 1n+q:
      ({==}, all.marked(q, v, p))

def app.marked(xs: List<&2, A.El>, +ys: List<&2, A.El>, +p: Nat, h: A.Els.marked(xs, p), g: A.Els.marked(ys, p)) -> A.Els.marked(At.Els.app(xs, ys), p):
  match xs h:
    case Nil{} _:
      g
    case Con{A.El{_, _}, +rest} Tuple{e, more}:
      (e, app.marked(rest, ys, p, more, g))

def set.marked(es: List<&2, A.El>, j: Nat, +v: List<&2, Nt.Wd>, +p: Nat, h: A.Els.marked(es, p)) -> A.Els.marked(A.Els.set(es, j, A.El{v, p}), p):
  match es j h:
    case Nil{} _ _:
      Unit{}
    case Con{A.El{_, _}, _} 0n Tuple{_, more}:
      ({==}, more)
    case Con{A.El{_, _}, +rest} 1n+q Tuple{e, more}:
      (e, set.marked(rest, q, v, p, more))

def all.fine(+r: Nat, n: Nat, +v: List<&2, Nt.Wd>, +p: Nat, +sc: A.Row.is(r, v)) -> A.Els.fine(r, At.Els.all(n, v, p)):
  match n:
    case 0n:
      Unit{}
    case 1n+q:
      (sc, all.fine(r, q, v, p, sc))

def app.fine(+r: Nat, xs: List<&2, A.El>, +ys: List<&2, A.El>, h: A.Els.fine(r, xs), g: A.Els.fine(r, ys)) -> A.Els.fine(r, At.Els.app(xs, ys)):
  match xs h:
    case Nil{} _:
      g
    case Con{A.El{_, _}, +rest} Tuple{e, more}:
      (e, app.fine(r, rest, ys, more, g))

def wd.fine(+r: Nat, +es: List<&2, A.El>, +j: Nat, +f: A.Els.fine(r, es), x: Hp.Ex(A.El, e => {A.Els.get(es, j) == Some{e} : Maybe<&2, A.El>})) -> A.Row.is(r, A.El.wd(A.Els.get(es, j))):
  match x:
    case Tuple{A.El{+w, +m}, e0}:
      +e = {e0 : {A.Els.get(es, j) == Some{A.El{w, m}} : Maybe<&2, A.El>}}
      %Equal.sym(Maybe<&2, A.El>, A.Els.get(es, j), Some{A.El{w, m}}, e) : A.Row.is(r, A.El.wd(_))
      Ae.fine.get(r, es, j, w, m, f, e)

def cut.fine(+r: Nat, n: Nat, +s: Nat, +es: List<&2, A.El>, +p: Nat, +f: A.Els.fine(r, es), +le: Sp.Le(Nat.add(n, s), A.Els.len(es))) -> A.Els.fine(r, At.Els.cut(n, s, es, p)):
  match n:
    case 0n:
      Unit{}
    case 1n+(+q):
      +len = A.Els.len(es)
      (wd.fine(r, es, s, f, Ae.get.some(es, s, L.lin([s, len, q], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (le, Unit{}), {==}))), cut.fine(r, q, 1n+s, es, p, f, L.lin([q, s, len], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le, Unit{}), {==})))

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

def rows.eq(n: Nat, +a: Nat, +b: Nat) -> {Nat.mul(n, Nat.add(a, b)) == Nat.add(Nat.mul(n, a), Nat.mul(n, b)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.mul(p, Nat.add(a, b))), Nat.add(Nat.add(a, b), Nat.add(Nat.mul(p, a), Nat.mul(p, b))), Nat.add(Nat.add(a, Nat.mul(p, a)), Nat.add(b, Nat.mul(p, b))),
        Equal.cong(Nat, Nat, x => Nat.add(Nat.add(a, b), x), Nat.mul(p, Nat.add(a, b)), Nat.add(Nat.mul(p, a), Nat.mul(p, b)), rows.eq(p, a, b)),
        L.ring([a, b, Nat.mul(p, a), Nat.mul(p, b)], L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}}, L.P{L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{3n}}}, {==}, {==}))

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
  +a = {rows.le(n, 2n+r, 16n, L.lin([r], L.P{L.C{2n}, L.V{0n}}, L.C{16n}, [L.F{L.V{0n}, L.C{8n}}], (few, Unit{}), {==})) : Sp.Le(Nat.mul(n, 2n+r), Nat.mul(n, 16n))}
  +b = {rows.le(n, 1n+r, 16n, L.lin([r], L.P{L.C{1n}, L.V{0n}}, L.C{16n}, [L.F{L.V{0n}, L.C{8n}}], (few, Unit{}), {==})) : Sp.Le(Nat.mul(n, 1n+r), Nat.mul(n, 16n))}
  +d = {Am.mul.le(1n+n, x, 16n, h) : Sp.Le(Nat.mul(1n+n, 16n), Nat.mul(x, 16n))}
  L.lin([r, Nat.mul(n, 2n+r), Nat.mul(n, 1n+r), Nat.mul(n, 16n), Nat.mul(x, 16n)], L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{4n}, L.V{4n}}, [L.F{L.V{0n}, L.C{8n}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.P{L.C{16n}, L.V{3n}}, L.V{4n}}, L.F{L.P{L.C{16n}, L.V{3n}}, L.V{4n}}], (few, (a, (b, (d, (d, Unit{}))))), {==})

def small(+k: Nat, +d: Nat, +x: U32, +y: U32, h: Sp.Le(k, d), e: {U32.to_nat(x) == Nt.Flat.size(d) : Nat}, c: {H.carry(1, x) == False{} : Bool}, g: {U32.add(1, x) == y : U32}) -> Sp.Le(1n+Nt.Flat.size(k), U32.to_nat(y)):
  %g : Sp.Le(1n+Nt.Flat.size(k), U32.to_nat(_))
  %Gn.lit.add(1, x, c) : Sp.Le(1n+Nt.Flat.size(k), _)
  %Equal.sym(Nat, U32.to_nat(x), Nt.Flat.size(d), e) : Sp.Le(Nt.Flat.size(k), _)
  size.mono(k, d, h)

# the words of a block of the largest array are not many
def ask.of(+r: Nat, +n: Nat, +a: U32, +b: U32, +few: Sp.Le(r, 8n), +f: {Gn.Twice.fits(5n, a) == True{} : Bool}, +t: {U32.is_le(Gn.Twice(5n, a), b) == True{} : Bool}, +h: Sp.Le(1n+n, U32.to_nat(a))) -> Sp.Le(A.Block.size(r, n), U32.to_nat(b)):
  +x = U32.to_nat(a)
  K.le.trans(A.Block.size(r, n), Gn.Nat.twice(5n, x), U32.to_nat(b), ask.le(r, n, x, few, h), (%Gn.lit.twice(5n, a, f) : Sp.Le(_, U32.to_nat(b)); Gn.lit.le(Gn.Twice(5n, a), b, t)))

def four() -> {An.Pow(22n) == 4194304 : U32}:
  {==}

def four.nat() -> {U32.to_nat(4194304) == Nt.Flat.size(22n) : Nat}:
  %four() : {U32.to_nat(_) == Nt.Flat.size(22n) : Nat}
  An.pow.nat(22n, {==})

def five.carry() -> {H.carry(1, 4194304) == False{} : Bool}:
  {==}

def five() -> {U32.add(1, 4194304) == 4194305 : U32}:
  {==}

def ask.fits() -> {Gn.Twice.fits(5n, 4194305) == True{} : Bool}:
  {==}

def ask.most() -> {U32.is_le(Gn.Twice(5n, 4194305), Sp.Ask.most()) == True{} : Bool}:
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
  ask.of(A.Sh.r(t), Nt.Flat.size(k), 4194305, Sp.Ask.most(), L.snd(Sp.Le(1n, A.Sh.r(t)), Sp.Le(A.Sh.r(t), 8n), sh.most(t, sh)), ask.fits(), ask.most(), small(k, 22n, 4194304, 4194305, deep, four.nat(), five.carry(), five()))
