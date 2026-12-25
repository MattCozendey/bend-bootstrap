# arrays: Rt.array.copy
# =====================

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
import ./arr_row.bend as Aw
import ./arr_cell.bend as Ac

import ./gc_num.bend as Gn
import ../../shared/wasm/half.bend as H
import ./arr_tree.bend as At
import ./arr_room.bend as Ar
import ./arr_seal.bend as Ase

import ./arr_made.bend as Ad2
import ./arr_gap.bend as Arg

# The state after the loop, with one more element
# -----------------------------------------------

# what the loop leaves at b, in a free place for m words
def Loop(+r: Nat, +ds: List<&2, A.Blk>, +max: Nat, +m: Nat, +b: Nat, +f: Nt.Wd, +g: Nt.Wd, +es: List<&2, A.Row()>) -> Data:
  Sp.And(A.Flat.is(g, ds, max), Sp.And({A.Flat.end(g) == A.Flat.end(f) : Nat}, Sp.And(Af.Place(ds, Nt.Flat.ws(g), m, b), A.Els.in(r, es, Nt.Flat.ws(g), 2n+b))))

def loop.flat(+r: Nat, +ds: List<&2, A.Blk>, +max: Nat, +m: Nat, +b: Nat, +f: Nt.Wd, +g: Nt.Wd, +es: List<&2, A.Row()>, h: Loop(r, ds, max, m, b, f, g, es)) -> A.Flat.is(g, ds, max):
  (a, _) = h
  a

def loop.end(+r: Nat, +ds: List<&2, A.Blk>, +max: Nat, +m: Nat, +b: Nat, +f: Nt.Wd, +g: Nt.Wd, +es: List<&2, A.Row()>, h: Loop(r, ds, max, m, b, f, g, es)) -> {A.Flat.end(g) == A.Flat.end(f) : Nat}:
  (_, (a, _)) = h
  a

def loop.place(+r: Nat, +ds: List<&2, A.Blk>, +max: Nat, +m: Nat, +b: Nat, +f: Nt.Wd, +g: Nt.Wd, +es: List<&2, A.Row()>, h: Loop(r, ds, max, m, b, f, g, es)) -> Af.Place(ds, Nt.Flat.ws(g), m, b):
  (_, (_, (a, _))) = h
  a

# writes in a free place leave the directory and the place
def loop.puts(+ds: List<&2, A.Blk>, +max: Nat, +m: Nat, +b: Nat, +f: Nt.Wd, +g: Nt.Wd, +g2: Nt.Wd, +ps: List<&2, Am.Put>, +lo: Nat, +hi: Nat, +has: Aw.Has(g, ps, g2), +l: Sp.Le(2n+b, lo), +u: Sp.Le(hi, Nat.add(m, b)), +ins: Au.Inside(ps, lo, hi), +e: {A.Flat.end(g) == A.Flat.end(f) : Nat}, +place: Af.Place(ds, Nt.Flat.ws(g), m, b), flat: A.Flat.is(g, ds, max)) ->
  Sp.And(A.Flat.is(g2, ds, max), Sp.And({A.Flat.end(g2) == A.Flat.end(f) : Nat}, Af.Place(ds, Nt.Flat.ws(g2), m, b))):
  +ws = Nt.Flat.ws(g)
  +l8 = {K.le.trans(8n, b, lo, Af.place.low(ds, ws, m, b, place), K.le.trans(b, 2n+b, lo, L.le.up(2n, b), l)) : Sp.Le(8n, lo)}
  (Af.is.puts(g, ds, max, ps, g2, lo, hi, has, ins, Af.place.free(ds, ws, m, b, lo, hi, l, u, place), flat), (Equal.trans(Nat, A.Flat.end(g2), A.Flat.end(g), A.Flat.end(f), Aw.has.end(g, g2, ps, has), e),
    (%Equal.sym(List<&2, Nt.Wd>, Nt.Flat.ws(g2), Am.Puts(ps, ws), L.fst({Nt.Flat.ws(g2) == Am.Puts(ps, ws) : List<&2, Nt.Wd>}, {Nt.Flat.pages(g2) == Nt.Flat.pages(g) : Nat}, has)) : Af.Place(ds, _, m, b);
      Af.place.stay(ds, ws, m, b, ps, Au.out.below(ps, lo, hi, 0n, 8n, l8, ins), place))))

def loop.is(+r: Nat, +ds: List<&2, A.Blk>, +max: Nat, +m: Nat, +b: Nat, +f: Nt.Wd, +g: Nt.Wd, +es: List<&2, A.Row()>, els: A.Els.in(r, es, Nt.Flat.ws(g), 2n+b), h: Sp.And(A.Flat.is(g, ds, max), Sp.And({A.Flat.end(g) == A.Flat.end(f) : Nat}, Af.Place(ds, Nt.Flat.ws(g), m, b)))) -> Loop(r, ds, max, m, b, f, g, es):
  (a, (e, p)) = h
  (a, (e, (p, els)))

def loop.of(+r: Nat, +ds: List<&2, A.Blk>, +max: Nat, +m: Nat, +b: Nat, +s: Nt.State, +t: Nt.State, +f: Nt.Wd, +es: List<&2, A.Row()>, +fit: Sp.Le(Nat.add(Nat.mul(A.Els.len(es), 1n+r), 2n+b), Nat.add(m, b)), +place: Af.Place(ds, Nt.Flat.ws(f), m, b), flat: A.Flat.is(f, ds, max), h: Af.Filled(r, s, t, f, es, 2n+b)) -> Sp.And(As.Moves(s, t), Loop(r, ds, max, m, b, f, Nt.State.flat(t), es)):
  (mv, (+ps, (has0, (+ins, els)))) = h
  +hi = Nat.add(Nat.mul(A.Els.len(es), 1n+r), 2n+b)
  +g = Nt.State.flat(t)
  +has = {has0 : Aw.Has(f, ps, g)}
  (mv, loop.is(r, ds, max, m, b, f, g, es, els, loop.puts(ds, max, m, b, f, f, g, ps, 2n+b, hi, has, K.le.refl(2n+b), fit, ins, {==}, place, flat)))

# the fields v in place of the element i
def loop.put(+r: Nat, +ds: List<&2, A.Blk>, +max: Nat, +mm: Nat, +b: Nat, +f: Nt.Wd, +g: Nt.Wd, +g2: Nt.Wd, +es: List<&2, A.Row()>, +i: Nat, +v: List<&2, Nt.Wd>, +w: List<&2, Nt.Wd>, +m: Nat, +len: {List.length(&2, Nt.Wd, v) == r : Nat}, +get: Al.Same(es, i, A.El{w, m}), +fine: A.Els.fine(r, es),
  +fit: Sp.Le(1n+Nat.add(r, Ag.Place(r, i, b)), Nat.add(mm, b)), +has: Aw.Has(g, Au.Row.puts(v, 1n+Ag.Place(r, i, b)), g2), h: Loop(r, ds, max, mm, b, f, g, es)) -> Loop(r, ds, max, mm, b, f, g2, A.Els.set(es, i, A.El{v, m})):
  (flat, (e, (place, els))) = h
  +x = Ag.Place(r, i, b)
  +ps = {Au.Row.puts(v, 1n+x) : List<&2, Am.Put>}
  +hi = Nat.add(r, 1n+x)
  loop.is(r, ds, max, mm, b, f, g2, A.Els.set(es, i, A.El{v, m}),
    (%Equal.sym(List<&2, Nt.Wd>, Nt.Flat.ws(g2), Am.Puts(ps, Nt.Flat.ws(g)), L.fst({Nt.Flat.ws(g2) == Am.Puts(ps, Nt.Flat.ws(g)) : List<&2, Nt.Wd>}, {Nt.Flat.pages(g2) == Nt.Flat.pages(g) : Nat}, has)) : A.Els.in(r, A.Els.set(es, i, A.El{v, m}), _, 2n+b);
      Ad2.els.row(r, es, Nt.Flat.ws(g), 2n+b, i, v, w, m, len, get, fine, els)),
    loop.puts(ds, max, mm, b, f, g, g2, ps, 2n+b, hi, has, K.le.refl(2n+b), L.lin([r, x, Nat.add(mm, b)], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (fit, Unit{}), {==}),
      Au.row.inside(r, v, 1n+x, 2n+b, hi, len, L.lin([b, Nat.mul(i, 1n+r)], L.P{L.C{2n}, L.V{0n}}, L.P{L.C{1n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}}, [], Unit{}, {==}), K.le.refl(hi)), e, place, flat))

def loop.seal(+q: Nat, +t: A.Sh, +b0: Nat, +k: Nat, +es: List<&2, A.Row()>, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +s: Nt.State, +f: Nt.Wd, +g: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Ase.Seal.found(fs), +hg: {Nt.State.flat(s) == g : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  fresh: Ase.Fresh(t, k, es, b), +hi: Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(k)), b), A.Flat.end(f)), ez: {z == A.Els.tree(t, k, 0n, es) : Sp.Tree}, h: Loop(A.Sh.r(t), ds, max, Ase.Size(t, Nt.Flat.size(k)), b, f, g, es)) -> Ad2.Gives(ds, max, s, Ase.Seal.run(1n+q, b, Nt.Flat.size(k), t, b0, s, fs), k, z):
  (+flat, (+e, (place, els))) = h
  +e2 = Equal.sym(Nat, A.Flat.end(g), A.Flat.end(f), e)
  Ad2.seal.run(q, t, b0, k, es, z, ds, max, s, g, b, fs, found, hg, (%e2 : Ft.Cap(Sp.Pages.most(), _); c), flat, place, fresh, els, (%e2 : Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(k)), b), _); hi), ez)

# n elements end before the first version
def loop.fit(+r: Nat, +len: Nat, +n: Nat, +b: Nat, +e: {len == n : Nat}) -> Sp.Le(Nat.add(Nat.mul(len, 1n+r), 2n+b), Nat.add(A.Block.size(r, n), b)):
  %Equal.sym(Nat, len, n, e) : Sp.Le(Nat.add(Nat.mul(_, 1n+r), 2n+b), Nat.add(A.Block.size(r, n), b))
  L.lin([b, r, Nat.mul(n, 1n+r), Nat.mul(n, 2n+r)], L.P{L.V{2n}, L.P{L.C{2n}, L.V{0n}}}, L.P{L.P{L.P{L.C{4n}, L.V{1n}}, L.P{L.V{3n}, L.V{2n}}}, L.V{0n}}, [], Unit{}, {==})

# The run
# -------

def Copy.run(+k: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.copy()}, [w, Nt.Wd.num{i}, v, tw], s, fs)

def Copy.code(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.copy()}) == Some{Rt.Fun.array.copy()} : Maybe<&2, Nt.Fun>}

def Copy.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(Copy.code(fs), Sp.And(Arg.Room.found(fs), Sp.And(Af.All.found(fs), Sp.And(Aw.Set.found(fs), Ase.Seal.found(fs)))))

# the block that Rt.array.room gave
def Copy.b() -> Nt.Exp:
  Rt.Adr(0n, Rt.L(6n))

def Copy.at(+j: Nt.Exp) -> Nt.Exp:
  Rt.Block.at(Copy.b(), Rt.L(5n), j)

# the code after Rt.array.room
def Copy.rest() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.array.all(), [Rt.L(0n), Rt.N(0n), Rt.L(4n), Copy.at(Rt.N(0n)), Copy.at(Rt.L(4n)), Rt.L(3n)], Nt.Ins.call{Rt.Rt.array.put(), [Rt.L(2n), Rt.Plus(Copy.at(Rt.L(1n)), Rt.N(1n)), Rt.N(0n), Rt.L(5n)],
    Rt.Go(Rt.Rt.array.seal(), [Copy.b(), Rt.L(4n), Rt.L(3n)])}}

def Copy.ls(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +tw: Nt.Wd, +n: Nat, +r: Nat, rest: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Con{w, Con{Nt.Wd.num{i}, Con{v, Con{tw, Con{Nt.Wd.num{n}, Con{Nt.Wd.num{r}, rest}}}}}}

def size.at(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +tw: Nt.Wd, +n: Nat, +r: Nat, s: Nt.State, +fits: {Nt.Nat.fits(A.Block.size(r, n)) == True{} : Bool}) ->
  {Nt.State.exps(s, [Rt.Block.size(Rt.L(5n), Rt.L(4n))], Copy.ls(w, i, v, tw, n, r, Nil{})) == Some{[Nt.Wd.num{A.Block.size(r, n)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Ao.cons(Ase.Size.exp(Some{Nt.Wd.num{r}}, Some{Nt.Wd.num{n}}), Nt.Wd.num{A.Block.size(r, n)}, Some{Nil{}}, Nil{}, Ase.size.exp(Some{Nt.Wd.num{r}}, Some{Nt.Wd.num{n}}, r, n, {==}, {==}, fits), {==})

def count.at(+a: Nat, +s0: Nat, +k: Nat, +ls: List<&2, Nt.Wd>, s: Nt.State, +deep: Sp.Le(k, Nt.Flat.depth())) -> {Nt.State.exp(s, Rt.Block.count(Rt.L(0n)), Con{Nt.Wd.arr{a, s0, k}, ls}) == Some{Nt.Wd.num{Nt.Flat.size(k)}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      An.count(a, s0, k, Nt.Wd.none{}, Nt.Wd.none{}, deep)

# the fields of the shape in the local j
def width.at(+j: Nat, +t: A.Sh, +b0: Nat, +ls: List<&2, Nt.Wd>, s: Nt.State, +fr: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +has: {Nt.Wds.get(ls, j) == Some{A.Sh.wd(t, b0)} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(s, Rt.Shape.width(Rt.L(j)), ls) == Some{Nt.Wd.num{A.Sh.r(t)}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, j), Some{A.Sh.wd(t, b0)}, has) : {Nt.Exp.op.run(Nt.Op.size{}, Some{Nt.Wd.none{}}, _) == Some{Nt.Wd.num{A.Sh.r(t)}} : Maybe<&2, Nt.Wd>}
      Ag.sh.size(t, b0, fr)

def Copy.if() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(6n), Rt.Ret(Nt.Wd.none{}), Copy.rest())

# the words w and n are any ones: Bend is slow when they are known
def copy.does(+q: Nat, +w: Nt.Wd, +i: Nat, +n: Nat, +r: Nat, +z: Nat, +v: Nt.Wd, +tw: Nt.Wd, +s: Nt.State, +x: Nt.Wd, +t: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, a: {Nt.State.exp(s, Rt.Block.count(Rt.L(0n)), [w, Nt.Wd.num{i}, v, tw]) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>},
  c: {Nt.State.exp(s, Rt.Shape.width(Rt.L(3n)), [w, Nt.Wd.num{i}, v, tw, Nt.Wd.num{n}]) == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>}, b: {Nt.State.exps(s, [Rt.Block.size(Rt.L(5n), Rt.L(4n))], Copy.ls(w, i, v, tw, n, r, Nil{})) == Some{[Nt.Wd.num{z}]} : Maybe<&2, List<&2, Nt.Wd>>},
  room: {Arg.Room.run(q, z, s, fs) == Nt.Res.ret{x, t} : Nt.Res}, g: D.Does(Copy.if(), q, Copy.ls(w, i, v, tw, n, r, [x]), t, fs, o)) -> D.Does(D.Fun.body(Rt.Fun.array.copy()), q, [w, Nt.Wd.num{i}, v, tw], s, fs, o):
  (Nt.Wd.num{n}, (a, (Nt.Wd.num{r}, (c, ([Nt.Wd.num{z}], (x, (t, (b, (room, g)))))))))

def copy.fun(+fs: List<&2, Nt.Fun>, h: Copy.found(fs)) -> Copy.code(fs):
  (a, _) = h
  a

def copy.sealed(+fs: List<&2, Nt.Fun>, h: Copy.found(fs)) -> Ase.Seal.found(fs):
  (_, (_, (_, (_, a)))) = h
  a

def copy.room(+fs: List<&2, Nt.Fun>, h: Copy.found(fs)) -> Arg.Room.found(fs):
  (_, (a, _)) = h
  a

def copy.all(+fs: List<&2, Nt.Fun>, h: Copy.found(fs)) -> Af.All.found(fs):
  (_, (_, (a, _))) = h
  a

def copy.set(+fs: List<&2, Nt.Fun>, h: Copy.found(fs)) -> Aw.Set.found(fs):
  (_, (_, (_, (a, _)))) = h
  a

def copy.head(+q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, found: Copy.found(fs), h: D.Does(D.Fun.body(Rt.Fun.array.copy()), q, [w, Nt.Wd.num{i}, v, tw], s, fs, o)) -> {Copy.run(1n+q, w, i, v, tw, s, fs) == o : Nt.Res}:
  D.fun.run(Rt.Fun.array.copy(), q, [w, Nt.Wd.num{i}, v, tw], s, fs, o, copy.fun(fs, found), {==}, h)

# there is no memory for the copy
def copy.no(+q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +has: {Nt.Wds.get(ls, 6n) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}) -> D.Does(Copy.if(), q, ls, t, fs, Nt.Res.ret{Nt.Wd.none{}, t}):
  Inl{(Ar.none.test(t, 6n, Nt.Wd.none{}, True{}, ls, has, {==}), Ar.ret.does(t, q, Nt.Wd.none{}, ls, fs))}

def copy.yes(+q: Nat, +ls: List<&2, Nt.Wd>, +b: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, +has: {Nt.Wds.get(ls, 6n) == Some{Nt.Wd.num{b}} : Maybe<&2, Nt.Wd>}, h: D.Does(Copy.rest(), q, ls, t, fs, o)) -> D.Does(Copy.if(), q, ls, t, fs, o):
  Inr{(Ar.none.test(t, 6n, Nt.Wd.num{b}, False{}, ls, has, {==}), h)}

# The code after Rt.array.room
# ----------------------------

# w: the array, n: how many elements it has, b: where the new block is, p: its first version, x: the fields of the element i
def rest.does(+q: Nat, +w: Nt.Wd, +i: Nat, +n: Nat, +r: Nat, +b: Nat, +a: Nat, +p: Nat, +x: Nat, +v: Nt.Wd, +tw: Nt.Wd, +t: Nt.State, +u: Nt.State, +u2: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res,
  es: {Nt.State.exps(t, [Rt.L(0n), Rt.N(0n), Rt.L(4n), Copy.at(Rt.N(0n)), Copy.at(Rt.L(4n)), Rt.L(3n)], Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}])) == Some{[w, Nt.Wd.num{0n}, Nt.Wd.num{n}, Nt.Wd.adr{a}, Nt.Wd.adr{p}, tw]} : Maybe<&2, List<&2, Nt.Wd>>},
  all: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.array.all()}, [w, Nt.Wd.num{0n}, Nt.Wd.num{n}, Nt.Wd.adr{a}, Nt.Wd.adr{p}, tw], t, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res},
  e1: {Nt.State.exps(u, [Rt.L(2n), Rt.Plus(Copy.at(Rt.L(1n)), Rt.N(1n)), Rt.N(0n), Rt.L(5n)], Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{[v, Nt.Wd.adr{x}, Nt.Wd.num{0n}, Nt.Wd.num{r}]} : Maybe<&2, List<&2, Nt.Wd>>},
  put: {Aw.Set.run(q, v, x, 0n, r, u, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u2} : Nt.Res},
  e2: {Nt.State.exps(u2, [Copy.b(), Rt.L(4n), Rt.L(3n)], Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}])) == Some{[Nt.Wd.adr{b}, Nt.Wd.num{n}, tw]} : Maybe<&2, List<&2, Nt.Wd>>},
  h: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.array.seal()}, [Nt.Wd.adr{b}, Nt.Wd.num{n}, tw], u2, fs) == o : Nt.Res}) -> D.Does(Copy.rest(), q, Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}]), t, fs, o):
  ([w, Nt.Wd.num{0n}, Nt.Wd.num{n}, Nt.Wd.adr{a}, Nt.Wd.adr{p}, tw], (Nt.Wd.num{0n}, (u, (es, (all, ([v, Nt.Wd.adr{x}, Nt.Wd.num{0n}, Nt.Wd.num{r}], (Nt.Wd.num{0n}, (u2, (e1, (put, ([Nt.Wd.adr{b}, Nt.Wd.num{n}, tw], (e2, h))))))))))))

# the address of the block, and of its element j
def b.exp(+b: Nat, +fb: {Nt.Nat.fits(b) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}:
  Ao.plus(0n, b, b, K.add.zero(b), fb)

def Place.exp(+b: Nat, +r: Nat, +j: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}), Some{Nt.Wd.num{2n}}), Nt.Exp.op.run(Nt.Op.mul{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{r}, Nt.Wd.num{1n}), Some{Nt.Wd.num{j}}))

def at.exp(+b: Nat, +r: Nat, +j: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +in: Sp.Le(Nat.add(r, Ag.Place(r, j, b)), end)) -> {Place.exp(b, r, j) == Some{Nt.Wd.adr{Ag.Place(r, j, b)}} : Maybe<&2, Nt.Wd>}:
  Ag.place.exp(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}), Some{Nt.Wd.num{r}}, Some{Nt.Wd.num{j}}, r, b, j, b.exp(b, Ft.below(b, end, c, L.lin([b, end, r, Nat.mul(j, 1n+r)], L.V{0n}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}}], (in, Unit{}), {==}))), {==}, {==}, end, c, in)

def all.args(t: Nt.State, +w: Nt.Wd, +i: Nat, +n: Nat, +r: Nat, +b: Nat, +v: Nt.Wd, +tw: Nt.Wd, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +hi: Sp.Le(Nat.add(A.Block.size(r, n), b), end)) ->
  {Nt.State.exps(t, [Rt.L(0n), Rt.N(0n), Rt.L(4n), Copy.at(Rt.N(0n)), Copy.at(Rt.L(4n)), Rt.L(3n)], Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}])) ==
    Some{[w, Nt.Wd.num{0n}, Nt.Wd.num{n}, Nt.Wd.adr{2n+b}, Nt.Wd.adr{A.Block.first(r, n, b)}, tw]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      +p = A.Block.first(r, n, b)
      +x = Nat.mul(n, 1n+r)
      +y = Nat.mul(n, 2n+r)
      +hz = {hi : Sp.Le(Nat.add(Nat.add(4n+r, Nat.add(y, x)), b), end)}
      +x1 = Place.exp(b, r, 0n)
      +x2 = Place.exp(b, r, n)
      +l3 = {[tw] : List<&2, Nt.Wd>}
      +l2 = {[Nt.Wd.adr{p}, tw] : List<&2, Nt.Wd>}
      +l1 = {[Nt.Wd.adr{2n+b}, Nt.Wd.adr{p}, tw] : List<&2, Nt.Wd>}
      +m2 = {Nt.Wds.cons(x2, Some{l3}) : Maybe<&2, List<&2, Nt.Wd>>}
      +m1 = {Nt.Wds.cons(x1, m2) : Maybe<&2, List<&2, Nt.Wd>>}
      Ao.cons(Some{w}, w, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, m1)), Con{Nt.Wd.num{0n}, Con{Nt.Wd.num{n}, l1}}, {==},
        Ao.cons(Some{Nt.Wd.num{0n}}, Nt.Wd.num{0n}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, m1), Con{Nt.Wd.num{n}, l1}, {==}, Ao.cons(Some{Nt.Wd.num{n}}, Nt.Wd.num{n}, m1, l1, {==},
          Ao.cons(x1, Nt.Wd.adr{2n+b}, m2, l2, at.exp(b, r, 0n, end, c, L.lin([b, end, r, x, y], L.P{L.V{2n}, L.P{L.C{2n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})),
            Ao.cons(x2, Nt.Wd.adr{p}, Some{l3}, l3, at.exp(b, r, n, end, c, L.lin([b, end, r, x, y], L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})), {==})))))

def put.args(u: Nt.State, +w: Nt.Wd, +i: Nat, +n: Nat, +r: Nat, +b: Nat, +v: Nt.Wd, +tw: Nt.Wd, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +in: Sp.Le(1n+Nat.add(r, Ag.Place(r, i, b)), end)) ->
  {Nt.State.exps(u, [Rt.L(2n), Rt.Plus(Copy.at(Rt.L(1n)), Rt.N(1n)), Rt.N(0n), Rt.L(5n)], Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{[v, Nt.Wd.adr{1n+Ag.Place(r, i, b)}, Nt.Wd.num{0n}, Nt.Wd.num{r}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      +x = Ag.Place(r, i, b)
      +e = Nt.Exp.op.run(Nt.Op.plus{}, Place.exp(b, r, i), Some{Nt.Wd.num{1n}})
      +l = {[Nt.Wd.num{0n}, Nt.Wd.num{r}] : List<&2, Nt.Wd>}
      Ao.cons(Some{v}, v, Nt.Wds.cons(e, Some{l}), Con{Nt.Wd.adr{1n+x}, l}, {==}, Ao.cons(e, Nt.Wd.adr{1n+x}, Some{l}, l,
        Ao.op.at(Nt.Op.plus{}, Place.exp(b, r, i), Some{Nt.Wd.num{1n}}, Nt.Wd.adr{x}, Nt.Wd.num{1n}, Some{Nt.Wd.adr{1n+x}}, at.exp(b, r, i, end, c, L.lin([Nat.add(r, x), end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (in, Unit{}), {==})), {==},
          Ao.plus(x, 1n, 1n+x, {==}, Ft.below(1n+x, end, c, L.lin([r, x, end], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (in, Unit{}), {==})))), {==}))

def seal.args(u: Nt.State, +w: Nt.Wd, +i: Nat, +n: Nat, +r: Nat, +b: Nat, +v: Nt.Wd, +tw: Nt.Wd, +fb: {Nt.Nat.fits(b) == True{} : Bool}) ->
  {Nt.State.exps(u, [Copy.b(), Rt.L(4n), Rt.L(3n)], Copy.ls(w, i, v, tw, n, r, [Nt.Wd.num{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}])) == Some{[Nt.Wd.adr{b}, Nt.Wd.num{n}, tw]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}), Nt.Wd.adr{b}, Some{[Nt.Wd.num{n}, tw]}, [Nt.Wd.num{n}, tw], b.exp(b, fb), {==})

# The whole run
# -------------

def cut.same(n: Nat, +s: Nat, +es: List<&2, A.Row()>, +q: Nat, i: Nat, lt: Sp.Le(1n+i, n)) -> Al.Same(At.Els.cut(n, s, es, q), i, A.El{A.El.wd(A.Els.get(es, Nat.add(i, s))), q}):
  match n i:
    case 0n +i0:
      K.ff(Al.Same(Nil{}, i0, A.El{A.El.wd(A.Els.get(es, Nat.add(i0, s))), q}), lt)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+(+j):
      %K.add.succ(j, s) : Al.Same(At.Els.cut(p, 1n+s, es, q), j, A.El{A.El.wd(A.Els.get(es, _)), q})
      cut.same(p, 1n+s, es, q, j, lt)

def copy.tree(+t: A.Sh, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +v: List<&2, Nt.Wd>, +p: Nat, +lt: Sp.Le(1n+i, Nt.Flat.size(k))) ->
  {At.Tree.put(k, i, A.Row.tree(t, v), A.Els.tree(t, k, s0, ea)) == A.Els.tree(t, k, 0n, A.Els.set(At.Els.cut(Nt.Flat.size(k), s0, ea, p), i, A.El{v, p})) : Sp.Tree}:
  +n = Nt.Flat.size(k)
  +es = At.Els.cut(n, s0, ea, p)
  +z = A.Row.tree(t, v)
  %At.tree.cut(t, k, n, s0, ea, p, 0n, L.le.eq(Nat.add(n, 0n), n, K.add.zero(n))) : {At.Tree.put(k, i, z, _) == A.Els.tree(t, k, 0n, A.Els.set(es, i, A.El{v, p})) : Sp.Tree}
  %K.add.zero(i) : {At.Tree.put(k, i, z, A.Els.tree(t, k, 0n, es)) == A.Els.tree(t, k, 0n, A.Els.set(es, _, A.El{v, p})) : Sp.Tree}
  Equal.sym(Sp.Tree, A.Els.tree(t, k, 0n, A.Els.set(es, Nat.add(i, 0n), A.El{v, p})), At.Tree.put(k, i, z, A.Els.tree(t, k, 0n, es)),
    At.tree.set(t, k, 0n, i, es, v, p, lt, (%Equal.sym(Nat, A.Els.len(es), n, At.cut.len(n, s0, ea, p)) : Sp.Le(1n+Nat.add(i, 0n), _); (%Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : Sp.Le(1n+_, n); lt))))

# the numbers that are known, and the fields w of the new element
def Copy.good(+t: A.Sh, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +w: List<&2, Nt.Wd>) -> Data:
  Sp.And(Sp.Le(k, Nt.Flat.depth()), Sp.And(Sp.Le(1n+i, Nt.Flat.size(k)), Sp.And(Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)), Sp.And(A.Sh.fine(t), Sp.And(A.Row.is(A.Sh.r(t), w), A.Els.fine(A.Sh.r(t), ea))))))

def copy.fresh(+t: A.Sh, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +v: List<&2, Nt.Wd>, +b: Nat, +good: Copy.good(t, k, i, s0, ea, v)) ->
  Ase.Fresh(t, k, A.Els.set(At.Els.cut(Nt.Flat.size(k), s0, ea, Ase.First(t, Nt.Flat.size(k), b)), i, A.El{v, Ase.First(t, Nt.Flat.size(k), b)}), b):
  (deep, (_, (+le, (sh, (+sc, +fine))))) = good
  +r = A.Sh.r(t)
  +n = Nt.Flat.size(k)
  +p = Ase.First(t, n, b)
  +es = At.Els.cut(n, s0, ea, p)
  (sh, (deep, (Equal.trans(Nat, A.Els.len(A.Els.set(es, i, A.El{v, p})), A.Els.len(es), n, Ae.len.set(es, i, A.El{v, p}), At.cut.len(n, s0, ea, p)),
    (Ad2.set.marked(es, i, v, p, Ad2.cut.marked(n, s0, ea, p)), Ae.fine.set(r, es, i, v, p, sc, Ad2.cut.fine(r, n, s0, ea, p, fine, le))))))

def gives.up(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +t: Nt.State, +r: Nt.Res, +u: Nt.Res, +k: Nat, +z: Sp.Tree, mv: As.Moves(s, t), h: Ad2.Gives(ds, max, t, r, k, z), g: @+x: Nt.Res -> {r == x : Nt.Res} -> {u == x : Nt.Res}) -> Ad2.Gives(ds, max, s, u, k, z):
  (+a, (+v, (+xs, (e, (m2, rest))))) = h
  (a, (v, (xs, (g(Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, v}, e), (As.moves.trans(s, t, v, mv, m2), rest)))))

# the tree that a copy stands for
def Copy.tree(+t: A.Sh, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +w: List<&2, Nt.Wd>) -> Sp.Tree:
  At.Tree.put(k, i, A.Row.tree(t, w), A.Els.tree(t, k, s0, ea))

def good.deep(+t: A.Sh, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +w: List<&2, Nt.Wd>, h: Copy.good(t, k, i, s0, ea, w)) -> Sp.Le(k, Nt.Flat.depth()):
  (a, _) = h
  a

def good.lt(+t: A.Sh, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +w: List<&2, Nt.Wd>, h: Copy.good(t, k, i, s0, ea, w)) -> Sp.Le(1n+i, Nt.Flat.size(k)):
  (_, (a, _)) = h
  a

def good.le(+t: A.Sh, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +w: List<&2, Nt.Wd>, h: Copy.good(t, k, i, s0, ea, w)) -> Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)):
  (_, (_, (a, _))) = h
  a

def good.sh(+t: A.Sh, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +w: List<&2, Nt.Wd>, h: Copy.good(t, k, i, s0, ea, w)) -> A.Sh.fine(t):
  (_, (_, (_, (a, _)))) = h
  a

def good.len(+t: A.Sh, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +w: List<&2, Nt.Wd>, h: Copy.good(t, k, i, s0, ea, w)) -> {List.length(&2, Nt.Wd, w) == A.Sh.r(t) : Nat}:
  (_, (_, (_, (_, ((a, _), _))))) = h
  a

def good.fine(+t: A.Sh, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +w: List<&2, Nt.Wd>, h: Copy.good(t, k, i, s0, ea, w)) -> A.Els.fine(A.Sh.r(t), ea):
  (_, (_, (_, (_, (_, a))))) = h
  a

# what is known after Rt.array.room gave the state t: the new block has room
def Copy.room(+t: A.Sh, +k: Nat, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +u: Nt.State) -> Data:
  Sp.And(A.Flat.is(Nt.State.flat(u), ds, max), Sp.And(Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(u))), Sp.And(Af.Place(ds, Nt.Flat.ws(Nt.State.flat(u)), Ase.Size(t, Nt.Flat.size(k)), b), Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(k)), b), A.Flat.end(Nt.State.flat(u))))))

# the element i of a block ends before its first version
def in.place(+r: Nat, +i: Nat, +n: Nat, +b: Nat, +end: Nat, +lt: Sp.Le(1n+i, n), +hi: Sp.Le(Nat.add(A.Block.size(r, n), b), end)) -> Sp.Le(1n+Nat.add(r, Ag.Place(r, i, b)), end):
  +x = Nat.mul(n, 1n+r)
  +y = Nat.mul(n, 2n+r)
  +hz = {hi : Sp.Le(Nat.add(Nat.add(4n+r, Nat.add(y, x)), b), end)}
  K.le.trans(1n+Nat.add(r, Ag.Place(r, i, b)), A.Block.first(r, n, b), end, Au.place.end(r, i, n, b, lt), L.lin([b, end, r, x, y], L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}))

def copy.seal(+q: Nat, +t: A.Sh, +b0: Nat, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +w: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +found: Copy.found(fs), +o: Nt.Res, +rp: Nt.Res, +good: Copy.good(t, k, i, s0, ea, w),
  +b: Nat, +room: Copy.room(t, k, ds, max, b, s), +mv: As.Moves(s, u), +lp: Loop(A.Sh.r(t), ds, max, Ase.Size(t, Nt.Flat.size(k)), b, Nt.State.flat(s), Nt.State.flat(u), At.Els.cut(Nt.Flat.size(k), s0, ea, Ase.First(t, Nt.Flat.size(k), b))),
  +did: Aw.Did(u, Nt.State.flat(u), Au.Row.puts(w, 1n+Ag.Place(A.Sh.r(t), i, b)), rp),
  g: @+u2: Nt.State -> @+x: Nt.Res -> {rp == Nt.Res.ret{Nt.Wd.num{0n}, u2} : Nt.Res} -> {Ase.Seal.run(1n+q, b, Nt.Flat.size(k), t, b0, u2, fs) == x : Nt.Res} -> {o == x : Nt.Res}) -> Ad2.Gives(ds, max, s, o, k, Copy.tree(t, k, i, s0, ea, w)):
  (_, (+c, (_, +hi))) = room
  (+u2, (+e2, (+m2, +has))) = did
  +r = A.Sh.r(t)
  +n = Nt.Flat.size(k)
  +p = Ase.First(t, n, b)
  +es = At.Els.cut(n, s0, ea, p)
  +f = Nt.State.flat(s)
  +g1 = Nt.State.flat(u)
  +f2 = Nt.State.flat(u2)
  +x = {A.El{w, p} : A.El}
  +lt = {good.lt(t, k, i, s0, ea, w, good) : Sp.Le(1n+i, n)}
  +l2 = {loop.put(r, ds, max, Ase.Size(t, n), b, f, g1, f2, es, i, w, A.El.wd(A.Els.get(ea, Nat.add(i, s0))), p, good.len(t, k, i, s0, ea, w, good), cut.same(n, s0, ea, p, i, lt), Ad2.cut.fine(r, n, s0, ea, p, good.fine(t, k, i, s0, ea, w, good), good.le(t, k, i, s0, ea, w, good)), in.place(r, i, n, b, Nat.add(Ase.Size(t, n), b), lt, K.le.refl(Nat.add(Ase.Size(t, n), b))), has, lp) : Loop(r, ds, max, Ase.Size(t, n), b, f, f2, A.Els.set(es, i, x))}
  gives.up(ds, max, s, u2, Ase.Seal.run(1n+q, b, n, t, b0, u2, fs), o, k, Copy.tree(t, k, i, s0, ea, w), As.moves.trans(s, u, u2, mv, m2),
    loop.seal(q, t, b0, k, A.Els.set(es, i, x), Copy.tree(t, k, i, s0, ea, w), ds, max, b, u2, f, f2, fs, copy.sealed(fs, found), {==}, c, copy.fresh(t, k, i, s0, ea, w, b, good), hi, copy.tree(t, k, i, s0, ea, w, p, lt), l2),
    +y => j => g(u2, y, e2, j))

# after the loop
def copy.last(+q: Nat, +t: A.Sh, +b0: Nat, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +v: Nt.Wd, +w: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Copy.found(fs), +o: Nt.Res, +ra: Nt.Res, +good: Copy.good(t, k, i, s0, ea, w),
  +b: Nat, +room: Copy.room(t, k, ds, max, b, s), +val: Aw.Val(s, v, w), +few: Sp.Le(1n+A.Sh.r(t), 1n+q), h: Af.Ended(A.Sh.r(t), s, Nt.State.flat(s), At.Els.cut(Nt.Flat.size(k), s0, ea, Ase.First(t, Nt.Flat.size(k), b)), 2n+b, ra),
  g: @+u: Nt.State -> @+u2: Nt.State -> @+x: Nt.Res -> {ra == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res} -> {Aw.Set.run(1n+q, v, 1n+Ag.Place(A.Sh.r(t), i, b), 0n, A.Sh.r(t), u, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u2} : Nt.Res} ->
    {Ase.Seal.run(1n+q, b, Nt.Flat.size(k), t, b0, u2, fs) == x : Nt.Res} -> {o == x : Nt.Res}) -> Ad2.Gives(ds, max, s, o, k, Copy.tree(t, k, i, s0, ea, w)):
  (+flat, (+c, (+place, +hi))) = room
  (+u, (+e, fd)) = h
  +r = A.Sh.r(t)
  +n = Nt.Flat.size(k)
  +f = Nt.State.flat(s)
  +g1 = Nt.State.flat(u)
  +es = At.Els.cut(n, s0, ea, Ase.First(t, n, b))
  +x = Ag.Place(r, i, b)
  +ml = {loop.of(r, ds, max, Ase.Size(t, n), b, s, u, f, es, loop.fit(r, A.Els.len(es), n, b, At.cut.len(n, s0, ea, Ase.First(t, n, b))), place, flat, fd) : Sp.And(As.Moves(s, u), Loop(r, ds, max, Ase.Size(t, n), b, f, g1, es))}
  +mv = {L.fst(As.Moves(s, u), Loop(r, ds, max, Ase.Size(t, n), b, f, g1, es), ml) : As.Moves(s, u)}
  +lp = {L.snd(As.Moves(s, u), Loop(r, ds, max, Ase.Size(t, n), b, f, g1, es), ml) : Loop(r, ds, max, Ase.Size(t, n), b, f, g1, es)}
  +ee = {Equal.sym(Nat, A.Flat.end(g1), A.Flat.end(f), loop.end(r, ds, max, Ase.Size(t, n), b, f, g1, es, lp)) : {A.Flat.end(f) == A.Flat.end(g1) : Nat}}
  +in = {in.place(r, i, n, b, A.Flat.end(f), good.lt(t, k, i, s0, ea, w, good), hi) : Sp.Le(1n+Nat.add(r, x), A.Flat.end(f))}
  copy.seal(q, t, b0, k, i, s0, ea, w, ds, max, s, u, fs, found, o, Aw.Set.run(1n+q, v, 1n+x, 0n, r, u, fs), good, b, room, mv, lp,
    Aw.set.run(1n+q, v, w, 1n+x, r, u, g1, fs, copy.set(fs, found), {==}, (%ee : Ft.Cap(Sp.Pages.most(), _); c), good.len(t, k, i, s0, ea, w, good), (%ee : Sp.Le(Nat.add(r, 1n+x), _); L.lin([r, x, A.Flat.end(f)], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (in, Unit{}), {==})), few, Aw.val.moves(s, u, v, w, mv, val)),
    +u2 => +y => +ep => j => g(u, u2, y, e, ep, j))

# the steps that a function of arrays needs
def Steps(+max: Nat) -> Nat:
  Nat.add(Ad2.Most(max), Nat.add(Ad2.Most(max), 8n))

def max.most(max: Nat) -> Sp.Le(max, Ad2.Most(max)):
  match max:
    case 0n:
      {==}
    case 1n+(+m):
      K.le.trans(1n+m, Nat.add(1n, Ad2.Most(m)), Nat.add(Nt.Page.words(), Ad2.Most(m)), max.most(m), L.le.right(1n, Nt.Page.words(), Ad2.Most(m), {==}))

def room.steps(+p: Nat, +ds: List<&2, A.Blk>, +max: Nat, +f: Nt.Wd, +flat: A.Flat.is(f, ds, max), +steps: Sp.Le(Steps(max), 2n+p)) -> Sp.Le(Nat.add(max, A.Dir.end(ds)), 1n+p):
  L.lin([max, p, A.Dir.end(ds), Ad2.Most(max), A.Flat.end(f)], L.P{L.V{0n}, L.V{2n}}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.P{L.V{3n}, L.P{L.V{3n}, L.C{8n}}}, L.P{L.C{2n}, L.V{1n}}}, L.F{L.V{0n}, L.V{3n}}, L.F{L.V{2n}, L.V{4n}}, L.F{L.V{4n}, L.V{3n}}], (steps, (max.most(max), (Ar.flat.end(f, ds, max, flat), (Ad2.end.most(f, ds, max, flat), Unit{})))), {==})

# the array of a copy: the version a of the block x at b0
def copy.some(+q: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +w: List<&2, Nt.Wd>, +t: A.Sh, +b0: Nat, +x: A.Blk, +ds: List<&2, A.Blk>, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +found: Copy.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +good: Copy.good(t, k, i, s0, ea, w), +flat: A.Flat.is(Nt.State.flat(u), ds, max), +b: Nat, +place: Af.Place(ds, Nt.Flat.ws(Nt.State.flat(u)), Ase.Size(t, Nt.Flat.size(k)), b), +from: Af.Source(ds, t, b0, x, a, ea), +hi: Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(k)), b), A.Flat.end(Nt.State.flat(u))), +steps: Sp.Le(Steps(max), 2n+q),
  +room: {Arg.Room.run(1n+q, Ase.Size(t, Nt.Flat.size(k)), s, fs) == Nt.Res.ret{Nt.Wd.num{b}, u} : Nt.Res}, +mv: As.Moves(s, u), +val: Aw.Val(s, v, w)) -> Ad2.Gives(ds, max, s, Copy.run(2n+q, Nt.Wd.arr{a, s0, k}, i, v, A.Sh.wd(t, b0), s, fs), k, Copy.tree(t, k, i, s0, ea, w)):
  +n = Nt.Flat.size(k)
  +r = A.Sh.r(t)
  +f = Nt.State.flat(u)
  +end = A.Flat.end(f)
  +wa = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
  +top = Nat.add(Ase.Size(t, n), b)
  +tw = A.Sh.wd(t, b0)
  +p = Ase.First(t, n, b)
  +xx = Nat.mul(n, 1n+r)
  +yy = Nat.mul(n, 2n+r)
  +c = As.flat.cap(f, ds, max, hm, flat)
  +hz = {hi : Sp.Le(Nat.add(Nat.add(4n+r, Nat.add(yy, xx)), b), end)}
  +mo = {Ad2.end.most(f, ds, max, flat) : Sp.Le(end, Ad2.Most(max))}
  +deep = {good.deep(t, k, i, s0, ea, w, good) : Sp.Le(k, Nt.Flat.depth())}
  +nn = {K.add.zero(n) : {Nat.add(n, 0n) == n : Nat}}
  +nx = {Ac.mul.up(n, r) : Sp.Le(n, xx)}
  +sz = {Ft.below(Ase.Size(t, n), end, c, K.le.trans(Ase.Size(t, n), Nat.add(Ase.Size(t, n), b), end, K.le.add(Ase.Size(t, n), b), hi)) : {Nt.Nat.fits(A.Block.size(r, n)) == True{} : Bool}}
  +fr = {Ft.below(r, end, c, L.lin([b, end, r, xx, yy], L.V{2n}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})) : {Nt.Nat.fits(r) == True{} : Bool}}
  +fb = {Ft.below(b, end, c, L.lin([b, end, r, xx, yy], L.V{0n}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})) : {Nt.Nat.fits(b) == True{} : Bool}}
  +run = Copy.run(2n+q, wa, i, v, tw, s, fs)
  +ls = Copy.ls(wa, i, v, tw, n, r, [Nt.Wd.num{b}])
  gives.up(ds, max, s, u, run, run, k, Copy.tree(t, k, i, s0, ea, w), mv,
    copy.last(q, t, b0, k, i, s0, ea, v, w, ds, max, u, fs, found, run, Af.All.run(1n+q, wa, 0n, n, 2n+b, p, t, b0, u, fs), good, b, (flat, (c, (place, hi))), Aw.val.moves(s, u, v, w, mv, val),
      L.lin([r, end, q, Ad2.Most(max), b, yy, xx], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.V{3n}, L.P{L.V{3n}, L.C{8n}}}, L.P{L.C{2n}, L.V{2n}}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.P{L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.V{5n}, L.V{6n}}}, L.V{4n}}, L.V{1n}}, L.F{L.C{0n}, L.V{3n}}], (steps, (mo, (hz, (K.le.of_zero(Ad2.Most(max)), Unit{})))), {==}),
      Af.all.run(1n+q, n, top, a, s0, k, 0n, n, 2n+b, p, t, b0, x, ds, ea, max, u, f, fs, copy.all(fs, found), {==}, c, flat, from, Af.place.free(ds, Nt.Flat.ws(f), Ase.Size(t, n), b, 2n+b, top, K.le.refl(2n+b), K.le.refl(top), place), Arg.place.apart(ds, Nt.Flat.ws(f), Ase.Size(t, n), b, t, b0, x, a, ea, from, place), nn, loop.fit(r, n, n, b, {==}), hi,
        good.le(t, k, i, s0, ea, w, good), Ft.below(p, end, c, L.lin([b, end, r, xx, yy], L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})),
        L.lin([n, end, q, Ad2.Most(max), b, r, xx, yy], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.V{3n}, L.P{L.V{3n}, L.C{8n}}}, L.P{L.C{2n}, L.V{2n}}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.P{L.P{L.P{L.C{4n}, L.V{5n}}, L.P{L.V{7n}, L.V{6n}}}, L.V{4n}}, L.V{1n}}, L.F{L.V{0n}, L.V{6n}}], (steps, (mo, (mo, (hz, (nx, Unit{}))))), {==})),
      +u1 => +u2 => +y => ra => rp => h => copy.head(1n+q, wa, i, v, tw, s, fs, y, found, copy.does(1n+q, wa, i, n, r, A.Block.size(r, n), v, tw, s, Nt.Wd.num{b}, u, fs, y, count.at(a, s0, k, [Nt.Wd.num{i}, v, tw], s, deep), width.at(3n, t, b0, [wa, Nt.Wd.num{i}, v, tw, Nt.Wd.num{n}], s, fr, {==}),
        size.at(wa, i, v, tw, n, r, s, sz), room, copy.yes(1n+q, ls, b, u, fs, y, {==}, rest.does(1n+q, wa, i, n, r, b, 2n+b, p, 1n+Ag.Place(r, i, b), v, tw, u, u1, u2, fs, y, all.args(u, wa, i, n, r, b, v, tw, end, c, hi), ra,
          put.args(u1, wa, i, n, r, b, v, tw, end, c, in.place(r, i, n, b, end, good.lt(t, k, i, s0, ea, w, good), hi)), rp, seal.args(u2, wa, i, n, r, b, v, tw, fb), h))))),
    +x => h => h)

def copy.end(+q: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +w: List<&2, Nt.Wd>, +t: A.Sh, +b0: Nat, +y: A.Blk, +ds: List<&2, A.Blk>, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Copy.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +good: Copy.good(t, k, i, s0, ea, w), +from: Af.Source(ds, t, b0, y, a, ea), +steps: Sp.Le(Steps(max), 2n+q), +val: Aw.Val(s, v, w), +fits: {Nt.Nat.fits(Ase.Size(t, Nt.Flat.size(k))) == True{} : Bool}, +fr: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, h: Arg.Roomed(ds, max, Ase.Size(t, Nt.Flat.size(k)), s, Arg.Room.run(1n+q, Ase.Size(t, Nt.Flat.size(k)), s, fs))) ->
  Ad2.Tries(ds, max, s, Copy.run(2n+q, Nt.Wd.arr{a, s0, k}, i, v, A.Sh.wd(t, b0), s, fs), k, Copy.tree(t, k, i, s0, ea, w)):
  match h:
    case Tuple{+x, Tuple{+u, Tuple{ra, Tuple{mv, Tuple{is0, Inl{e}}}}}}:
      +n = Nt.Flat.size(k)
      +r = A.Sh.r(t)
      +wa = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
      +tw = A.Sh.wd(t, b0)
      +z = Ase.Size(t, n)
      +r1 = {(%e : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{_, u} : Nt.Res}; ra) : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.none{}, u} : Nt.Res}}
      Inl{(u, (copy.head(1n+q, wa, i, v, tw, s, fs, Nt.Res.ret{Nt.Wd.none{}, u}, found, copy.does(1n+q, wa, i, n, r, A.Block.size(r, n), v, tw, s, Nt.Wd.none{}, u, fs, Nt.Res.ret{Nt.Wd.none{}, u}, count.at(a, s0, k, [Nt.Wd.num{i}, v, tw], s, good.deep(t, k, i, s0, ea, w, good)),
        width.at(3n, t, b0, [wa, Nt.Wd.num{i}, v, tw, Nt.Wd.num{n}], s, fr, {==}), size.at(wa, i, v, tw, n, r, s, fits), r1, copy.no(1n+q, Copy.ls(wa, i, v, tw, n, r, [Nt.Wd.none{}]), u, fs, {==}))), (mv, is0)))}
    case Tuple{+x, Tuple{+u, Tuple{ra, Tuple{+mv, Tuple{is0, Inr{Tuple{+b, Tuple{e, Tuple{place, le}}}}}}}}}:
      +z = Ase.Size(t, Nt.Flat.size(k))
      +r1 = {(%e : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{_, u} : Nt.Res}; ra) : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.num{b}, u} : Nt.Res}}
      Inr{copy.some(q, a, s0, k, i, v, w, t, b0, y, ds, ea, max, s, u, fs, found, hm, good, is0, b, place, from, le, steps, r1, mv, val)}

# a shape has few fields
def sh.fits(+t: A.Sh, +sh: A.Sh.fine(t)) -> {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}:
  Ft.fits.le(A.Sh.r(t), 8, L.snd(Sp.Le(1n, A.Sh.r(t)), Sp.Le(A.Sh.r(t), 8n), Ad2.sh.most(t, sh)))

# LAW: a copy of an array with the fields w of v in place of the element i, or there is no memory for it
def copy.run(q: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +w: List<&2, Nt.Wd>, +t: A.Sh, +b0: Nat, +y: A.Blk, +ds: List<&2, A.Blk>, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Copy.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +good: Copy.good(t, k, i, s0, ea, w), +from: Af.Source(ds, t, b0, y, a, ea), +steps: Sp.Le(Steps(max), q), +val: Aw.Val(s, v, w)) ->
  Ad2.Tries(ds, max, s, Copy.run(q, Nt.Wd.arr{a, s0, k}, i, v, A.Sh.wd(t, b0), s, fs), k, Copy.tree(t, k, i, s0, ea, w)):
  match q:
    case 0n:
      K.ff(Ad2.Tries(ds, max, s, Copy.run(0n, Nt.Wd.arr{a, s0, k}, i, v, A.Sh.wd(t, b0), s, fs), k, Copy.tree(t, k, i, s0, ea, w)), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{0n}}], (steps, Unit{}), {==}))
    case 1n:
      K.ff(Ad2.Tries(ds, max, s, Copy.run(1n, Nt.Wd.arr{a, s0, k}, i, v, A.Sh.wd(t, b0), s, fs), k, Copy.tree(t, k, i, s0, ea, w)), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{1n}}], (steps, Unit{}), {==}))
    case 2n+(+p):
      +z = A.Block.size(A.Sh.r(t), Nt.Flat.size(k))
      +sh = good.sh(t, k, i, s0, ea, w, good)
      +ask = Ad2.ask(t, k, sh, good.deep(t, k, i, s0, ea, w, good))
      copy.end(p, a, s0, k, i, v, w, t, b0, y, ds, ea, max, s, fs, found, hm, good, from, steps, val, Ft.asked(z, A.Flat.end(f), As.flat.cap(f, ds, max, hm, flat), ask), sh.fits(t, sh),
        Arg.room.run(1n+p, z, ds, max, fs, copy.room(fs, found), hm, ask, s, f, hf, hx, flat,
          room.steps(p, ds, max, f, flat, steps)))
