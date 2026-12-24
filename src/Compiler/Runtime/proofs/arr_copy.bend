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

import ./gc_num.bend as Gn
import ../../shared/wasm/half.bend as H
import ./arr_tree.bend as At
import ./arr_room.bend as Ar
import ./arr_seal.bend as Ase

import ./arr_made.bend as Ad2

# The state after the loop, with one more element
# -----------------------------------------------

def Put1(+f: Nt.Wd, +b: Nat, +i: Nat, +v: Nt.Wd) -> Nt.Wd:
  Ao.Wrote(f, Ag.Place(i, b), v)

# what the loop leaves at b
def Loop(+ds: List<&2, A.Blk>, +max: Nat, +f: Nt.Wd, +g: Nt.Wd, +es: List<&2, A.El>) -> Data:
  Sp.And(A.Flat.is(g, ds, max), Sp.And({A.Flat.end(g) == A.Flat.end(f) : Nat}, A.Els.in(es, Nt.Flat.ws(g), 2n+A.Dir.end(ds))))

def loop.of(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +t: Nt.State, +f: Nt.Wd, +es: List<&2, A.El>, flat: A.Flat.is(f, ds, max), h: Af.Filled(s, t, f, es, 2n+A.Dir.end(ds))) -> Sp.And(As.Moves(s, t), Loop(ds, max, f, Nt.State.flat(t), es)):
  (mv, (+ps, (has0, (ins, els)))) = h
  +b = A.Dir.end(ds)
  +hi = Nat.add(Nat.mul(2n, A.Els.len(es)), 2n+b)
  +has = {has0 : Sp.And({Nt.Flat.ws(Nt.State.flat(t)) == Am.Puts(ps, Nt.Flat.ws(f)) : List<&2, Nt.Wd>}, {Nt.Flat.pages(Nt.State.flat(t)) == Nt.Flat.pages(f) : Nat})}
  (mv, (Af.is.puts(f, ds, max, ps, Nt.State.flat(t), hi, has, Af.inside.less(ps, 2n+b, hi, b, hi, L.lin([b], L.V{0n}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), K.le.refl(hi), ins), flat), (Af.end.has(f, Nt.State.flat(t), ps, has), els)))

# w in place of the element i
def loop.put(+ds: List<&2, A.Blk>, +max: Nat, +f: Nt.Wd, +g: Nt.Wd, +es: List<&2, A.El>, +i: Nat, +v: Nt.Wd, +w: Nt.Wd, +m: Nat, +get: Al.Same(es, i, A.El{w, m}), h: Loop(ds, max, f, g, es)) -> Loop(ds, max, f, Put1(g, A.Dir.end(ds), i, v), A.Els.set(es, i, A.El{v, m})):
  (flat, (e, els)) = h
  +b = A.Dir.end(ds)
  +x = Ag.Place(i, b)
  (Af.is.puts(g, ds, max, [Am.Put{x, v}], Put1(g, b, i, v), 1n+x, ({==}, {==}), ((L.lin([b, i], L.V{0n}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.P{L.C{2n}, L.V{0n}}}, [], Unit{}, {==}), K.le.refl(1n+x)), Unit{}), flat),
    (Equal.trans(Nat, A.Flat.end(Put1(g, b, i, v)), A.Flat.end(g), A.Flat.end(f), Af.end.pages(Put1(g, b, i, v), g, {==}), e), Ad2.els.one(es, Nt.Flat.ws(g), 2n+b, i, v, w, m, get, els)))

def loop.seal(+q: Nat, +k: Nat, +es: List<&2, A.El>, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +g: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Ase.Seal.found(fs), +hg: {Nt.State.flat(s) == g : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  fresh: Ase.Fresh(k, es, A.Dir.end(ds)), +hi: Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(k)), A.Dir.end(ds)), A.Flat.end(f)), ez: {z == A.Els.tree(k, 0n, es) : Sp.Tree}, h: Loop(ds, max, f, g, es)) -> Ad2.Gives(ds, max, s, Ase.Seal.run(1n+q, A.Dir.end(ds), Nt.Flat.size(k), s, fs), k, z):
  (+flat, (+e, els)) = h
  +e2 = Equal.sym(Nat, A.Flat.end(g), A.Flat.end(f), e)
  Ad2.seal.run(q, k, es, z, ds, max, s, g, fs, found, hg, (%e2 : Ft.Cap(Sp.Pages.most(), _); c), flat, fresh, els, (%e2 : Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(k)), A.Dir.end(ds)), _); hi), ez)

# The run
# -------

def Copy.run(+k: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.copy()}, [w, Nt.Wd.num{i}, v], s, fs)

def Copy.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.copy()}) == Some{Rt.Fun.array.copy()} : Maybe<&2, Nt.Fun>}, Sp.And(Ar.Room.found(fs), Sp.And(Af.All.found(fs), Ase.Seal.found(fs))))

# the code after Rt.array.room
def Copy.rest() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.array.all(), [Rt.L(0n), Rt.N(0n), Rt.L(3n), Rt.Block.at(Rt.L(4n), Rt.N(0n)), Rt.Block.at(Rt.L(4n), Rt.L(3n))], Rt.Put(Rt.Block.at(Rt.L(4n), Rt.L(1n)), Rt.L(2n), Rt.Go(Rt.Rt.array.seal(), [Rt.L(4n), Rt.L(3n)]))}

def size.at(+a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, s: Nt.State, +fits: {Nt.Nat.fits(A.Block.size(Nt.Flat.size(k))) == True{} : Bool}) ->
  {Nt.State.exps(s, [Rt.Block.size(Rt.L(3n))], [Nt.Wd.arr{a, s0, k}, Nt.Wd.num{i}, v, Nt.Wd.num{Nt.Flat.size(k)}]) == Some{[Nt.Wd.num{A.Block.size(Nt.Flat.size(k))}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      +n = Nt.Flat.size(k)
      Ao.cons(Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{n}, Nt.Wd.num{5n}), Some{Nt.Wd.num{5n}}), Nt.Wd.num{A.Block.size(n)}, Some{Nil{}}, Nil{}, Ase.size.exp(n, Ad2.fits.less(Nat.mul(5n, n), A.Block.size(n), L.le.up(5n, Nat.mul(5n, n)), fits), fits), {==})

def count.at(+a: Nat, +s0: Nat, +k: Nat, +ls: List<&2, Nt.Wd>, s: Nt.State, +deep: Sp.Le(k, Nt.Flat.depth())) -> {Nt.State.exp(s, Rt.Block.count(Rt.L(0n)), Con{Nt.Wd.arr{a, s0, k}, ls}) == Some{Nt.Wd.num{Nt.Flat.size(k)}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      An.count(a, s0, k, Nt.Wd.none{}, Nt.Wd.none{}, deep)

def Copy.if() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(4n), Rt.Ret(Nt.Wd.none{}), Copy.rest())

# the words w and n are any ones: Bend is slow when they are known
def copy.does(+q: Nat, +w: Nt.Wd, +i: Nat, +n: Nat, +z: Nat, +v: Nt.Wd, +s: Nt.State, +x: Nt.Wd, +t: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, a: {Nt.State.exp(s, Rt.Block.count(Rt.L(0n)), [w, Nt.Wd.num{i}, v]) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>},
  b: {Nt.State.exps(s, [Rt.Block.size(Rt.L(3n))], [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}]) == Some{[Nt.Wd.num{z}]} : Maybe<&2, List<&2, Nt.Wd>>}, room: {Ar.Room.run(q, z, s, fs) == Nt.Res.ret{x, t} : Nt.Res},
  g: D.Does(Copy.if(), q, [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, x], t, fs, r)) -> D.Does(D.Fun.body(Rt.Fun.array.copy()), q, [w, Nt.Wd.num{i}, v], s, fs, r):
  (Nt.Wd.num{n}, (a, ([Nt.Wd.num{z}], (x, (t, (b, (room, g)))))))

def copy.fun(+fs: List<&2, Nt.Fun>, h: Copy.found(fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.copy()}) == Some{Rt.Fun.array.copy()} : Maybe<&2, Nt.Fun>}:
  (a, _) = h
  a

def copy.sealed(+fs: List<&2, Nt.Fun>, h: Copy.found(fs)) -> Ase.Seal.found(fs):
  (_, (_, (_, a))) = h
  a

def copy.room(+fs: List<&2, Nt.Fun>, h: Copy.found(fs)) -> Ar.Room.found(fs):
  (_, (a, _)) = h
  a

def copy.all(+fs: List<&2, Nt.Fun>, h: Copy.found(fs)) -> Af.All.found(fs):
  (_, (_, (a, _))) = h
  a

def copy.head(+q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, found: Copy.found(fs), h: D.Does(D.Fun.body(Rt.Fun.array.copy()), q, [w, Nt.Wd.num{i}, v], s, fs, r)) -> {Copy.run(1n+q, w, i, v, s, fs) == r : Nt.Res}:
  D.fun.run(Rt.Fun.array.copy(), q, [w, Nt.Wd.num{i}, v], s, fs, r, copy.fun(fs, found), {==}, h)

# there is no memory for the copy
def copy.no(+q: Nat, +w: Nt.Wd, +i: Nat, +n: Nat, +v: Nt.Wd, +t: Nt.State, +fs: List<&2, Nt.Fun>) -> D.Does(Copy.if(), q, [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, Nt.Wd.none{}], t, fs, Nt.Res.ret{Nt.Wd.none{}, t}):
  Inl{(Ar.none.test(t, 4n, Nt.Wd.none{}, True{}, [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, Nt.Wd.none{}], {==}, {==}), Ar.ret.does(t, q, Nt.Wd.none{}, [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, Nt.Wd.none{}], fs))}

def copy.yes(+q: Nat, +w: Nt.Wd, +i: Nat, +n: Nat, +b: Nat, +v: Nt.Wd, +t: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, h: D.Does(Copy.rest(), q, [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, Nt.Wd.num{b}], t, fs, r)) ->
  D.Does(Copy.if(), q, [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, Nt.Wd.num{b}], t, fs, r):
  Inr{(Ar.none.test(t, 4n, Nt.Wd.num{b}, False{}, [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, Nt.Wd.num{b}], {==}, {==}), h)}

# The code after Rt.array.room
# ----------------------------

# w: the array, n: how many elements it has, b: where the new block is, p: its first version
def rest.does(+q: Nat, +w: Nt.Wd, +i: Nat, +n: Nat, +b: Nat, +a: Nat, +p: Nat, +x: Nat, +v: Nt.Wd, +t: Nt.State, +u: Nt.State, +u2: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res,
  es: {Nt.State.exps(t, [Rt.L(0n), Rt.N(0n), Rt.L(3n), Rt.Block.at(Rt.L(4n), Rt.N(0n)), Rt.Block.at(Rt.L(4n), Rt.L(3n))], [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, Nt.Wd.num{b}]) == Some{[w, Nt.Wd.num{0n}, Nt.Wd.num{n}, Nt.Wd.adr{a}, Nt.Wd.adr{p}]} : Maybe<&2, List<&2, Nt.Wd>>},
  all: {Af.All.run(q, w, 0n, n, a, p, t, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res}, ev: {Nt.State.exp(u, Rt.L(2n), [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, Nt.Wd.num{b}, Nt.Wd.num{0n}]) == Some{v} : Maybe<&2, Nt.Wd>},
  put: {Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(u), Nt.State.exp(u, Rt.Block.at(Rt.L(4n), Rt.L(1n)), [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, Nt.Wd.num{b}, Nt.Wd.num{0n}]), v), u) == Some{u2} : Maybe<&2, Nt.State>},
  e2: {Nt.State.exps(u2, [Rt.L(4n), Rt.L(3n)], [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, Nt.Wd.num{b}, Nt.Wd.num{0n}]) == Some{[Nt.Wd.num{b}, Nt.Wd.num{n}]} : Maybe<&2, List<&2, Nt.Wd>>}, h: {Ase.Seal.run(q, b, n, u2, fs) == r : Nt.Res}) ->
  D.Does(Copy.rest(), q, [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, Nt.Wd.num{b}], t, fs, r):
  ([w, Nt.Wd.num{0n}, Nt.Wd.num{n}, Nt.Wd.adr{a}, Nt.Wd.adr{p}], (Nt.Wd.num{0n}, (u, (es, (all, (v, (u2, (ev, (put, ([Nt.Wd.num{b}, Nt.Wd.num{n}], (e2, h)))))))))))

# the address of the element j
def at.exp(+b: Nat, +j: Nat, +x: Nat, +e: {Ag.Place(j, b) == x : Nat}, +f: Nt.Wd, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +in: Ao.In(f, 1n+Ag.Place(j, b))) ->
  {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, Nt.Wd.num{b}), Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{j}, Nt.Wd.num{2n})) == Some{Nt.Wd.adr{x}} : Maybe<&2, Nt.Wd>}:
  %e : {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, Nt.Wd.num{b}), Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{j}, Nt.Wd.num{2n})) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>}
  Ag.place.exp(b, j, Some{Nt.Wd.num{j}}, {==}, f, c, in)

def all.args(t: Nt.State, +w: Nt.Wd, +i: Nat, +n: Nat, +b: Nat, +v: Nt.Wd, +f: Nt.Wd, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(Nat.add(A.Block.size(n), b), A.Flat.end(f))) ->
  {Nt.State.exps(t, [Rt.L(0n), Rt.N(0n), Rt.L(3n), Rt.Block.at(Rt.L(4n), Rt.N(0n)), Rt.Block.at(Rt.L(4n), Rt.L(3n))], [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, Nt.Wd.num{b}]) ==
    Some{[w, Nt.Wd.num{0n}, Nt.Wd.num{n}, Nt.Wd.adr{2n+b}, Nt.Wd.adr{A.Block.first(n, b)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      +p = A.Block.first(n, b)
      +end = A.Flat.end(f)
      +hz = {hi : Sp.Le(Nat.add(5n+Nat.mul(5n, n), b), end)}
      +x1 = {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, Nt.Wd.num{b}), Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{0n}, Nt.Wd.num{2n})) : Maybe<&2, Nt.Wd>}
      +x2 = {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, Nt.Wd.num{b}), Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{n}, Nt.Wd.num{2n})) : Maybe<&2, Nt.Wd>}
      +l2 = {[Nt.Wd.adr{p}] : List<&2, Nt.Wd>}
      +l1 = {[Nt.Wd.adr{2n+b}, Nt.Wd.adr{p}] : List<&2, Nt.Wd>}
      +m2 = {Nt.Wds.cons(x2, Some{Nil{}}) : Maybe<&2, List<&2, Nt.Wd>>}
      +m1 = {Nt.Wds.cons(x1, m2) : Maybe<&2, List<&2, Nt.Wd>>}
      Ao.cons(Some{w}, w, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, m1)), Con{Nt.Wd.num{0n}, Con{Nt.Wd.num{n}, l1}}, {==},
        Ao.cons(Some{Nt.Wd.num{0n}}, Nt.Wd.num{0n}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, m1), Con{Nt.Wd.num{n}, l1}, {==}, Ao.cons(Some{Nt.Wd.num{n}}, Nt.Wd.num{n}, m1, l1, {==},
          Ao.cons(x1, Nt.Wd.adr{2n+b}, m2, l2, at.exp(b, 0n, 2n+b, {==}, f, c, L.lin([b, end, n], L.P{L.C{1n}, L.P{L.C{1n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})),
            Ao.cons(x2, Nt.Wd.adr{p}, Some{Nil{}}, Nil{}, at.exp(b, n, p, Ase.first.eq(n, b), f, c, L.lin([n, b, end], L.P{L.C{1n}, L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}], (hz, Unit{}), {==})), {==})))))

def put.exp(u: Nt.State, +w: Nt.Wd, +i: Nat, +n: Nat, +b: Nat, +v: Nt.Wd, +f: Nt.Wd, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +in: Ao.In(f, 1n+Ag.Place(i, b))) ->
  {Nt.State.exp(u, Rt.Block.at(Rt.L(4n), Rt.L(1n)), [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, Nt.Wd.num{b}, Nt.Wd.num{0n}]) == Some{Nt.Wd.adr{Ag.Place(i, b)}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      at.exp(b, i, Ag.Place(i, b), {==}, f, c, in)

def seal.args(u: Nt.State, +w: Nt.Wd, +i: Nat, +n: Nat, +b: Nat, +v: Nt.Wd) -> {Nt.State.exps(u, [Rt.L(4n), Rt.L(3n)], [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, Nt.Wd.num{b}, Nt.Wd.num{0n}]) == Some{[Nt.Wd.num{b}, Nt.Wd.num{n}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      {==}

# The whole run
# -------------

def cut.same(n: Nat, +s: Nat, +es: List<&2, A.El>, +q: Nat, i: Nat, lt: Sp.Le(1n+i, n)) -> Al.Same(At.Els.cut(n, s, es, q), i, A.El{A.El.wd(A.Els.get(es, Nat.add(i, s))), q}):
  match n i:
    case 0n +i0:
      K.ff(Al.Same(Nil{}, i0, A.El{A.El.wd(A.Els.get(es, Nat.add(i0, s))), q}), lt)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+(+j):
      %K.add.succ(j, s) : Al.Same(At.Els.cut(p, 1n+s, es, q), j, A.El{A.El.wd(A.Els.get(es, _)), q})
      cut.same(p, 1n+s, es, q, j, lt)

def copy.tree(+k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.El>, +v: Nt.Wd, +p: Nat, +lt: Sp.Le(1n+i, Nt.Flat.size(k))) ->
  {At.Tree.put(k, i, v, A.Els.tree(k, s0, ea)) == A.Els.tree(k, 0n, A.Els.set(At.Els.cut(Nt.Flat.size(k), s0, ea, p), i, A.El{v, p})) : Sp.Tree}:
  +n = Nt.Flat.size(k)
  +es = At.Els.cut(n, s0, ea, p)
  %At.tree.cut(k, n, s0, ea, p, 0n, L.le.eq(Nat.add(n, 0n), n, K.add.zero(n))) : {At.Tree.put(k, i, v, _) == A.Els.tree(k, 0n, A.Els.set(es, i, A.El{v, p})) : Sp.Tree}
  %K.add.zero(i) : {At.Tree.put(k, i, v, A.Els.tree(k, 0n, es)) == A.Els.tree(k, 0n, A.Els.set(es, _, A.El{v, p})) : Sp.Tree}
  Equal.sym(Sp.Tree, A.Els.tree(k, 0n, A.Els.set(es, Nat.add(i, 0n), A.El{v, p})), At.Tree.put(k, i, v, A.Els.tree(k, 0n, es)),
    At.tree.set(k, 0n, i, es, v, p, lt, (%Equal.sym(Nat, A.Els.len(es), n, At.cut.len(n, s0, ea, p)) : Sp.Le(1n+Nat.add(i, 0n), _); (%Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : Sp.Le(1n+_, n); lt))))

def copy.fresh(+k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.El>, +v: Nt.Wd, +b: Nat, +deep: Sp.Le(k, Nt.Flat.depth()), +sc: {A.Wd.is_scalar(v) == True{} : Bool}, +fine: A.Els.fine(ea), +le: Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea))) ->
  Ase.Fresh(k, A.Els.set(At.Els.cut(Nt.Flat.size(k), s0, ea, A.Block.first(Nt.Flat.size(k), b)), i, A.El{v, A.Block.first(Nt.Flat.size(k), b)}), b):
  +n = Nt.Flat.size(k)
  +p = A.Block.first(n, b)
  +es = At.Els.cut(n, s0, ea, p)
  (deep, (Equal.trans(Nat, A.Els.len(A.Els.set(es, i, A.El{v, p})), A.Els.len(es), n, Ae.len.set(es, i, A.El{v, p}), At.cut.len(n, s0, ea, p)),
    (Ad2.set.marked(es, i, v, p, Ad2.cut.marked(n, s0, ea, p)), Ae.fine.set(es, i, v, p, sc, Ad2.cut.fine(n, s0, ea, p, fine, le)))))

# the numbers that are known
def Copy.good(+k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.El>, +v: Nt.Wd) -> Data:
  Sp.And(Sp.Le(k, Nt.Flat.depth()), Sp.And(Sp.Le(1n+i, Nt.Flat.size(k)), Sp.And(Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)), Sp.And({A.Wd.is_scalar(v) == True{} : Bool}, A.Els.fine(ea)))))

def gives.up(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +t: Nt.State, +r: Nt.Res, +u: Nt.Res, +k: Nat, +z: Sp.Tree, mv: As.Moves(s, t), h: Ad2.Gives(ds, max, t, r, k, z), g: @+x: Nt.Res -> {r == x : Nt.Res} -> {u == x : Nt.Res}) -> Ad2.Gives(ds, max, s, u, k, z):
  (+a, (+v, (+xs, (e, (m2, rest))))) = h
  (a, (v, (xs, (g(Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, v}, e), (As.moves.trans(s, t, v, mv, m2), rest)))))

def copy.seal(+q: Nat, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.El>, +v: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +t: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +found: Copy.found(fs), +r: Nt.Res,
  +deep: Sp.Le(k, Nt.Flat.depth()), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +le: Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)), +sc: {A.Wd.is_scalar(v) == True{} : Bool}, +fine: A.Els.fine(ea),
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(t))), +hi: Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(k)), A.Dir.end(ds)), A.Flat.end(Nt.State.flat(t))),
  h: Sp.And(As.Moves(t, u), Loop(ds, max, Nt.State.flat(t), Nt.State.flat(u), At.Els.cut(Nt.Flat.size(k), s0, ea, A.Block.first(Nt.Flat.size(k), A.Dir.end(ds))))),
  g: @+x: Nt.Res -> {A.Flat.end(Nt.State.flat(u)) == A.Flat.end(Nt.State.flat(t)) : Nat} -> {Ase.Seal.run(1n+q, A.Dir.end(ds), Nt.Flat.size(k), Ao.With(u, Put1(Nt.State.flat(u), A.Dir.end(ds), i, v)), fs) == x : Nt.Res} -> {r == x : Nt.Res}) ->
  Ad2.Gives(ds, max, t, r, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))):
  (mv, lp0) = h
  +n = Nt.Flat.size(k)
  +b = A.Dir.end(ds)
  +p = A.Block.first(n, b)
  +es = At.Els.cut(n, s0, ea, p)
  +f = Nt.State.flat(t)
  +g1 = Nt.State.flat(u)
  +f2 = Put1(g1, b, i, v)
  +u2 = Ao.With(u, f2)
  +lp = {lp0 : Loop(ds, max, f, g1, es)}
  +e1 = {L.fst({A.Flat.end(g1) == A.Flat.end(f) : Nat}, A.Els.in(es, Nt.Flat.ws(g1), 2n+b), L.snd(A.Flat.is(g1, ds, max), Sp.And({A.Flat.end(g1) == A.Flat.end(f) : Nat}, A.Els.in(es, Nt.Flat.ws(g1), 2n+b)), lp)) : {A.Flat.end(g1) == A.Flat.end(f) : Nat}}
  +l2 = {loop.put(ds, max, f, g1, es, i, v, A.El.wd(A.Els.get(ea, Nat.add(i, s0))), p, cut.same(n, s0, ea, p, i, lt), lp) : Loop(ds, max, f, f2, A.Els.set(es, i, A.El{v, p}))}
  gives.up(ds, max, t, u2, Ase.Seal.run(1n+q, b, n, u2, fs), r, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea)), As.moves.trans(t, u, u2, mv, As.moves.with(u, f2)),
    loop.seal(q, k, A.Els.set(es, i, A.El{v, p}), At.Tree.put(k, i, v, A.Els.tree(k, s0, ea)), ds, max, u2, f, f2, fs, copy.sealed(fs, found), Ao.flat.with(u, f2), c, copy.fresh(k, i, s0, ea, v, b, deep, sc, fine, le), hi, copy.tree(k, i, s0, ea, v, p, lt), l2),
    +x => j => g(x, e1, j))

# after the loop
def copy.last(+q: Nat, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.El>, +v: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>, +found: Copy.found(fs), +r: Nt.Res, +ra: Nt.Res, good: Copy.good(k, i, s0, ea, v), +flat: A.Flat.is(Nt.State.flat(t), ds, max),
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(t))), +hi: Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(k)), A.Dir.end(ds)), A.Flat.end(Nt.State.flat(t))),
  h: Af.Ended(t, Nt.State.flat(t), At.Els.cut(Nt.Flat.size(k), s0, ea, A.Block.first(Nt.Flat.size(k), A.Dir.end(ds))), 2n+A.Dir.end(ds), ra),
  g: @+u: Nt.State -> @+x: Nt.Res -> {ra == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res} -> {A.Flat.end(Nt.State.flat(u)) == A.Flat.end(Nt.State.flat(t)) : Nat} ->
    {Ase.Seal.run(1n+q, A.Dir.end(ds), Nt.Flat.size(k), Ao.With(u, Put1(Nt.State.flat(u), A.Dir.end(ds), i, v)), fs) == x : Nt.Res} -> {r == x : Nt.Res}) -> Ad2.Gives(ds, max, t, r, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))):
  (+deep, (+lt, (+le, (sc0, fine0)))) = good
  (+u, (+e, fd)) = h
  +sc = {sc0 : {A.Wd.is_scalar(v) == True{} : Bool}}
  +fine = {fine0 : A.Els.fine(ea)}
  copy.seal(q, k, i, s0, ea, v, ds, max, t, u, fs, found, r, deep, lt, le, sc, fine, c, hi, loop.of(ds, max, t, u, Nt.State.flat(t), At.Els.cut(Nt.Flat.size(k), s0, ea, A.Block.first(Nt.Flat.size(k), A.Dir.end(ds))), flat, fd), +x => en => j => g(u, x, e, en, j))

# the steps that a function of arrays needs
def Steps(+max: Nat) -> Nat:
  Nat.add(Ad2.Most(max), Nat.add(Ad2.Most(max), 8n))

def max.most(max: Nat) -> Sp.Le(max, Ad2.Most(max)):
  match max:
    case 0n:
      {==}
    case 1n+(+m):
      K.le.trans(1n+m, Nat.add(1n, Ad2.Most(m)), Nat.add(Nt.Page.words(), Ad2.Most(m)), max.most(m), L.le.right(1n, Nt.Page.words(), Ad2.Most(m), {==}))

def good.deep(+k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.El>, +v: Nt.Wd, h: Copy.good(k, i, s0, ea, v)) -> Sp.Le(k, Nt.Flat.depth()):
  (a, _) = h
  a

def good.lt(+k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.El>, +v: Nt.Wd, h: Copy.good(k, i, s0, ea, v)) -> Sp.Le(1n+i, Nt.Flat.size(k)):
  (_, (a, _)) = h
  a

def good.le(+k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.El>, +v: Nt.Wd, h: Copy.good(k, i, s0, ea, v)) -> Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)):
  (_, (_, (a, _))) = h
  a

def copy.store(+u: Nt.State, +w: Nt.Wd, +i: Nat, +n: Nat, +b: Nat, +v: Nt.Wd, +f: Nt.Wd, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +e: {A.Flat.end(Nt.State.flat(u)) == A.Flat.end(f) : Nat}, +in: Sp.Le(2n+Ag.Place(i, b), A.Flat.end(f))) ->
  {Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(u), Nt.State.exp(u, Rt.Block.at(Rt.L(4n), Rt.L(1n)), [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, Nt.Wd.num{b}, Nt.Wd.num{0n}]), v), u) == Some{Ao.With(u, Put1(Nt.State.flat(u), b, i, v))} : Maybe<&2, Nt.State>}:
  +x = Ag.Place(i, b)
  Ao.store(u, Nt.State.flat(u), Nt.State.exp(u, Rt.Block.at(Rt.L(4n), Rt.L(1n)), [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, Nt.Wd.num{b}, Nt.Wd.num{0n}]), x, v, {==}, put.exp(u, w, i, n, b, v, f, c, in),
    (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(u)), A.Flat.end(f), e) : Sp.Le(1n+x, _); K.le.trans(1n+x, 2n+x, A.Flat.end(f), L.lin([x], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), in)))

# there is memory for the copy
def copy.some(+q: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +ea: List<&2, A.El>, +max: Nat, +s: Nt.State, +t: Nt.State, +fs: List<&2, Nt.Fun>, +found: Copy.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +good: Copy.good(k, i, s0, ea, v), +flat: A.Flat.is(Nt.State.flat(t), ds, max), +sees: A.Dir.sees(ds, a, ea), +hi: Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(k)), A.Dir.end(ds)), A.Flat.end(Nt.State.flat(t))), +steps: Sp.Le(Steps(max), 2n+q),
  +room: {Ar.Room.run(1n+q, A.Block.size(Nt.Flat.size(k)), s, fs) == Nt.Res.ret{Nt.Wd.num{A.Dir.end(ds)}, t} : Nt.Res}, mv: As.Moves(s, t)) -> Ad2.Gives(ds, max, s, Copy.run(2n+q, Nt.Wd.arr{a, s0, k}, i, v, s, fs), k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))):
  +n = Nt.Flat.size(k)
  +b = A.Dir.end(ds)
  +f = Nt.State.flat(t)
  +end = A.Flat.end(f)
  +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
  +p = A.Block.first(n, b)
  +c = As.flat.cap(f, ds, max, hm, flat)
  +hz = {hi : Sp.Le(Nat.add(5n+Nat.mul(5n, n), b), end)}
  +mo = {Ad2.end.most(f, ds, max, flat) : Sp.Le(end, Ad2.Most(max))}
  +deep = {good.deep(k, i, s0, ea, v, good) : Sp.Le(k, Nt.Flat.depth())}
  +lt = {good.lt(k, i, s0, ea, v, good) : Sp.Le(1n+i, n)}
  +nn = {K.add.zero(n) : {Nat.add(n, 0n) == n : Nat}}
  gives.up(ds, max, s, t, Copy.run(2n+q, w, i, v, s, fs), Copy.run(2n+q, w, i, v, s, fs), k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea)), mv,
    copy.last(q, k, i, s0, ea, v, ds, max, t, fs, found, Copy.run(2n+q, w, i, v, s, fs), Af.All.run(1n+q, w, 0n, n, 2n+b, p, t, fs), good, flat, c, hi,
      Af.all.run(1n+q, n, a, s0, k, 0n, n, 2n+b, p, ds, ea, max, t, f, fs, copy.all(fs, found), {==}, c, flat, sees, L.lin([b], L.V{0n}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), nn, L.lin([n, b, end], L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}], (hz, Unit{}), {==}), L.lin([n, end, b], L.V{0n}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{2n}}, L.V{1n}}], (hz, Unit{}), {==}),
        good.le(k, i, s0, ea, v, good), Ft.below(p, end, c, L.lin([n, b, end], L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}], (hz, Unit{}), {==})),
        L.lin([n, end, q, Ad2.Most(max), b], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.V{3n}, L.P{L.V{3n}, L.C{8n}}}, L.P{L.C{2n}, L.V{2n}}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{4n}}, L.V{1n}}], (steps, (mo, (mo, (hz, Unit{})))), {==})),
      +u => +x => ra => +eu => h => copy.head(1n+q, w, i, v, s, fs, x, found, copy.does(1n+q, w, i, n, A.Block.size(n), v, s, Nt.Wd.num{b}, t, fs, x, count.at(a, s0, k, [Nt.Wd.num{i}, v], s, deep),
        size.at(a, s0, k, i, v, s, Ft.below(A.Block.size(n), end, c, K.le.trans(A.Block.size(n), Nat.add(A.Block.size(n), b), end, K.le.add(A.Block.size(n), b), hi))), room,
        copy.yes(1n+q, w, i, n, b, v, t, fs, x, rest.does(1n+q, w, i, n, b, 2n+b, p, Ag.Place(i, b), v, t, u, Ao.With(u, Put1(Nt.State.flat(u), b, i, v)), fs, x, all.args(t, w, i, n, b, v, f, c, hi), ra,
          Ar.loc(u, 2n, [w, Nt.Wd.num{i}, v, Nt.Wd.num{n}, Nt.Wd.num{b}, Nt.Wd.num{0n}], v, {==}), copy.store(u, w, i, n, b, v, f, c, eu, L.lin([i, b, end, n], L.P{L.C{1n}, L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{3n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{3n}}], (hz, (lt, (lt, Unit{}))), {==})),
          seal.args(Ao.With(u, Put1(Nt.State.flat(u), b, i, v)), w, i, n, b, v), h))))),
    +x => h => h)

def copy.end(+q: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +ea: List<&2, A.El>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Copy.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +good: Copy.good(k, i, s0, ea, v), +sees: A.Dir.sees(ds, a, ea), +steps: Sp.Le(Steps(max), 2n+q), +fits: {Nt.Nat.fits(A.Block.size(Nt.Flat.size(k))) == True{} : Bool}, h: Ar.Roomed(ds, max, A.Block.size(Nt.Flat.size(k)), s, Ar.Room.run(1n+q, A.Block.size(Nt.Flat.size(k)), s, fs))) ->
  Ad2.Tries(ds, max, s, Copy.run(2n+q, Nt.Wd.arr{a, s0, k}, i, v, s, fs), k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))):
  match h:
    case Tuple{+x, Tuple{+t, Tuple{ra, Tuple{mv, Tuple{is0, Inl{e}}}}}}:
      +n = Nt.Flat.size(k)
      +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
      +z = A.Block.size(n)
      +r1 = {(%e : {Ar.Room.run(1n+q, z, s, fs) == Nt.Res.ret{_, t} : Nt.Res}; ra) : {Ar.Room.run(1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}}
      Inl{(t, (copy.head(1n+q, w, i, v, s, fs, Nt.Res.ret{Nt.Wd.none{}, t}, found, copy.does(1n+q, w, i, n, z, v, s, Nt.Wd.none{}, t, fs, Nt.Res.ret{Nt.Wd.none{}, t}, count.at(a, s0, k, [Nt.Wd.num{i}, v], s, good.deep(k, i, s0, ea, v, good)),
        size.at(a, s0, k, i, v, s, fits), r1, copy.no(1n+q, w, i, n, v, t, fs))), (mv, is0)))}
    case Tuple{+x, Tuple{+t, Tuple{ra, Tuple{mv, Tuple{is0, Inr{Tuple{e, le}}}}}}}:
      +n = Nt.Flat.size(k)
      +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
      +z = A.Block.size(n)
      +r1 = {(%e : {Ar.Room.run(1n+q, z, s, fs) == Nt.Res.ret{_, t} : Nt.Res}; ra) : {Ar.Room.run(1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.num{A.Dir.end(ds)}, t} : Nt.Res}}
      Inr{copy.some(q, a, s0, k, i, v, ds, ea, max, s, t, fs, found, hm, good, is0, sees, le, steps, r1, mv)}

# LAW: a copy of an array with v in place of the element i, or there is no memory for it
def copy.run(q: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +ea: List<&2, A.El>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Copy.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +good: Copy.good(k, i, s0, ea, v), +sees: A.Dir.sees(ds, a, ea), +steps: Sp.Le(Steps(max), q)) ->
  Ad2.Tries(ds, max, s, Copy.run(q, Nt.Wd.arr{a, s0, k}, i, v, s, fs), k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))):
  match q:
    case 0n:
      K.ff(Ad2.Tries(ds, max, s, Copy.run(0n, Nt.Wd.arr{a, s0, k}, i, v, s, fs), k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{0n}}], (steps, Unit{}), {==}))
    case 1n:
      K.ff(Ad2.Tries(ds, max, s, Copy.run(1n, Nt.Wd.arr{a, s0, k}, i, v, s, fs), k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{1n}}], (steps, Unit{}), {==}))
    case 2n+(+p):
      +z = A.Block.size(Nt.Flat.size(k))
      +ask = Ad2.ask(k, good.deep(k, i, s0, ea, v, good))
      copy.end(p, a, s0, k, i, v, ds, ea, max, s, fs, found, hm, good, sees, steps, Ft.asked(z, A.Flat.end(f), As.flat.cap(f, ds, max, hm, flat), ask),
        Ar.room.run(1n+p, z, ds, max, fs, copy.room(fs, found), hm, ask, s, f, hf, hx, flat,
          L.lin([max, p, Nt.Flat.pages(f), Ad2.Most(max)], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}, [L.F{L.P{L.V{3n}, L.P{L.V{3n}, L.C{8n}}}, L.P{L.C{2n}, L.V{1n}}}, L.F{L.V{0n}, L.V{3n}}], (steps, (max.most(max), Unit{})), {==})))
