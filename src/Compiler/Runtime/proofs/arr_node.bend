# arrays: Rt.node and Rt.leaf
# =====================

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

import ./arr_made.bend as Ad2

import ./arr_copy.bend as Ac
import ./arr_new.bend as An2
import ./arr_cell.bend as Ace

import ./arr_ver.bend as Av
import ./arr_set.bend as As2

import ./arr_join.bend as Aj
import ../../Flow/impl.bend as Fl
import ../../../Shared/proofs/numop.bend as No

# Which arrays are small
# ----------------------

def le.go(+k: Nat, +j: Nat, +h: Sp.Le(Nt.Flat.size(k), Nt.Flat.size(j)), d: Sp.Alt(Sp.Le(k, j), Sp.Le(1n+j, k))) -> Sp.Le(k, j):
  match d:
    case Inl{l}:
      l
    case Inr{+l}:
      +n = Nt.Flat.size(j)
      +m = {K.le.trans(Nt.Flat.size(1n+j), Nt.Flat.size(k), n, Ad2.size.mono(1n+j, k, l), h) : Sp.Le(Nt.Flat.size(1n+j), n)}
      +e = {L.le.eq(Nat.add(n, n), Nt.Flat.size(1n+j), Equal.sym(Nat, Nt.Flat.size(1n+j), Nat.add(n, n), At.double.add(n))) : Sp.Le(Nat.add(n, n), Nt.Flat.size(1n+j))}
      +two = Nt.Flat.size(1n+j)
      K.ff(Sp.Le(k, j), L.lin([n, two], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}, L.F{L.C{1n}, L.V{0n}}], (e, (m, (At.size.some(j), Unit{}))), {==}))

def le.of(+k: Nat, +j: Nat, +h: Sp.Le(Nt.Flat.size(k), Nt.Flat.size(j))) -> Sp.Le(k, j):
  le.go(k, j, h, M.le.or(k, j))

def lt.go(+k: Nat, +d: Nat, +h: Sp.Le(1n+Nt.Flat.size(k), Nt.Flat.size(d)), o: Sp.Alt(Sp.Le(d, k), Sp.Le(1n+k, d))) -> Sp.Le(1n+k, d):
  match o:
    case Inl{+l}:
      K.ff(Sp.Le(1n+k, d), L.lin([Nt.Flat.size(k), Nt.Flat.size(d)], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], (h, (Ad2.size.mono(d, k, l), Unit{})), {==}))
    case Inr{l}:
      l

def lt.of(+k: Nat, +d: Nat, +x: U32, +e: {U32.to_nat(x) == Nt.Flat.size(d) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), h: {U32.is_lt(U32.from_nat(Nt.Flat.size(k)), x) == True{} : Bool}) -> Sp.Le(1n+k, d):
  +n = Nt.Flat.size(k)
  lt.go(k, d, (%e : Sp.Le(1n+n, _); K.lt.le(n, U32.to_nat(x), (%An.size.back(k, deep) : {Nat.is_lt(_, U32.to_nat(x)) == True{} : Bool}; No.lt.nat(U32.from_nat(n), x, h)))), M.le.or(d, k))

def same.of(+k: Nat, +j: Nat, +dk: Sp.Le(k, Nt.Flat.depth()), +dj: Sp.Le(j, Nt.Flat.depth()), h: {U32.is_eq(U32.from_nat(Nt.Flat.size(k)), U32.from_nat(Nt.Flat.size(j))) == True{} : Bool}) -> {k == j : Nat}:
  +n = Nt.Flat.size(k)
  +m = Nt.Flat.size(j)
  As2.size.inj(k, j, dk, dj, Equal.trans(Nat, n, U32.to_nat(U32.from_nat(n)), m, Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, An.size.back(k, dk)),
    (%Equal.sym(U32, U32.from_nat(n), U32.from_nat(m), No.eq.of(U32.from_nat(n), U32.from_nat(m), h)) : {U32.to_nat(_) == m : Nat}; An.size.back(j, dj))))

def deep.block(+f: Nt.Wd, +ds: List<&2, A.Blk>, +a: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, +k: Nat, +s: Nat, +le: Sp.Le(Nat.add(Nt.Flat.size(k), s), A.Els.len(ea)), +b: Nat, x: A.Blk, +at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, g: Al.Block.is(x, b, Nt.Flat.ws(f), A.Dir.end(ds))) -> Sp.Le(k, Nt.Flat.depth()):
  match x g:
    case A.Blk{+u, +j, +es, +us} Tuple{Tuple{Tuple{Tuple{_, Tuple{deep, len}}, _}, _}, _}:
      +n = Nt.Flat.size(k)
      +e = {Equal.trans(Nat, A.Els.len(ea), A.Els.len(es), Nt.Flat.size(j), Ae.vers.len(us, es, 2n+b, a, ea, at), len) : {A.Els.len(ea) == Nt.Flat.size(j) : Nat}}
      K.le.trans(k, j, Nt.Flat.depth(), le.of(k, j, (%e : Sp.Le(n, _); K.le.trans(n, Nat.add(n, s), A.Els.len(ea), K.le.add(n, s), le))), deep)
    case A.Gap{_} _:
      K.none.some(List<&2, A.Row()>, Sp.Le(k, Nt.Flat.depth()), ea, at)
    case A.Log{_, _} _:
      K.none.some(List<&2, A.Row()>, Sp.Le(k, Nt.Flat.depth()), ea, at)

def deep.sees(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, +k: Nat, +s: Nat, +flat: A.Flat.is(f, ds, max), +le: Sp.Le(Nat.add(Nt.Flat.size(k), s), A.Els.len(ea)), sees: A.Dir.sees(ds, a, t, ea)) -> Sp.Le(k, Nt.Flat.depth()):
  (+b, (+x, (has, (_, at0)))) = sees
  +at = {at0 : {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}}
  deep.block(f, ds, a, t, ea, k, s, le, b, x, at, Al.dir.block(ds, Nt.Flat.ws(f), b, x, Av.flat.dir(f, ds, max, flat), has))

# The test of the function
# ------------------------

# the word x: no array, or an array that is the tree z
def Shape(+ds: List<&2, A.Blk>, +x: Nt.Wd, +z: Sp.Tree) -> Data:
  Sp.Alt({Nt.Exp.test.run(Nt.Test.arr{}, Some{x}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, Hp.Ex(Nat, a => Hp.Ex(Nat, s => Hp.Ex(Nat, k => Hp.Ex(Bool, u => Sp.And({x == Nt.Wd.arr{a, s, k, u} : Nt.Wd}, A.Arr(ds, a, s, k, z)))))))

def C(+x: U32) -> Maybe<&2, Nt.Wd>:
  Maybe.bind(&2, Nt.Wd, Nt.Wd, Some{Nt.Number.wd(Nt.Number.u32{x})}, w => Nt.Wd.fit(w))

def rel.eq(x: U32, y: U32) -> {Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, C(x), C(y)) == Some{U32.is_eq(x, y)} : Maybe<&2, Bool>}:
  match x y:
    case U32{_} U32{_}:
      {==}

def rel.lt(x: U32) -> {Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, C(x), Some{Sl.Wd.of(Fl.Val.u32{8388608})}) == Some{U32.is_lt(x, 8388608)} : Maybe<&2, Bool>}:
  match x:
    case U32{_}:
      {==}

def Low(+x: Nt.Exp) -> Nt.Exp:
  Sl.Exp.when(Sl.Test.less(), Sl.Exp.count(x), Sl.Exp.u32(8388608), x)

def Eqs(+x: Nt.Exp, +y: Nt.Exp) -> Nt.Exp:
  Sl.Exp.when(Nt.Test.rel{Nt.Rel.eq{}}, Sl.Exp.count(x), Sl.Exp.count(y), Low(x))

def Pick() -> Nt.Exp:
  Sl.Exp.when(Nt.Test.arr{}, Rt.L(0n), Sl.Exp.any(), Sl.Exp.when(Nt.Test.arr{}, Rt.L(1n), Sl.Exp.any(), Eqs(Rt.L(0n), Rt.L(1n))))

def T(+s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +b: Bool) -> Data:
  {Nt.State.test(s, Nt.Test.arr{}, Pick(), Sl.Exp.any(), [x, y]) == Some{b} : Maybe<&2, Bool>}

def test.first(s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, h: {Nt.Exp.test.run(Nt.Test.arr{}, Some{x}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}) -> T(s, x, y, False{}):
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      +i = {Nt.Exp.run(Sl.Exp.when(Nt.Test.arr{}, Rt.L(1n), Sl.Exp.any(), Eqs(Rt.L(0n), Rt.L(1n))), [x, y], m, gs, pages) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(Nt.Test.arr{}, Some{x}, Some{Nt.Wd.none{}}), Some{False{}}, h) : {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(_, i, Some{Nt.Wd.nil{}}), Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}
      {==}

def test.second(s: Nt.State, +a: Nat, +o: Nat, +k: Nat, +ux: Bool, +y: Nt.Wd, h: {Nt.Exp.test.run(Nt.Test.arr{}, Some{y}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}) -> T(s, Nt.Wd.arr{a, o, k, ux}, y, False{}):
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      +i = {Nt.Exp.run(Eqs(Rt.L(0n), Rt.L(1n)), [Nt.Wd.arr{a, o, k, ux}, y], m, gs, pages) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(Nt.Test.arr{}, Some{y}, Some{Nt.Wd.none{}}), Some{False{}}, h) : {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(_, i, Some{Nt.Wd.nil{}}), Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}
      {==}

def last(b: Bool, c: Bool, +a: Nat, +o: Nat, +k: Nat, +ux: Bool) -> {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(Some{b}, Nt.Exp.if.run(Some{c}, Some{Nt.Wd.arr{a, o, k, ux}}, Some{Nt.Wd.nil{}}), Some{Nt.Wd.nil{}}), Some{Nt.Wd.none{}}) == Some{b && c} : Maybe<&2, Bool>}:
  match b c:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def test.both(s: Nt.State, +a: Nat, +o: Nat, +k: Nat, +ux: Bool, +a2: Nat, +o2: Nat, +k2: Nat, +uy: Bool, +b: Bool, +c: Bool, +e: {U32.is_eq(U32.from_nat(Nt.Flat.size(k)), U32.from_nat(Nt.Flat.size(k2))) == b : Bool}, +g: {U32.is_lt(U32.from_nat(Nt.Flat.size(k)), 8388608) == c : Bool}) ->
  T(s, Nt.Wd.arr{a, o, k, ux}, Nt.Wd.arr{a2, o2, k2, uy}, b && c):
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      +x = U32.from_nat(Nt.Flat.size(k))
      +y = U32.from_nat(Nt.Flat.size(k2))
      +w = {Nt.Wd.arr{a, o, k, ux} : Nt.Wd}
      +n = {Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}
      +l = {Some{Nt.Wd.nil{}} : Maybe<&2, Nt.Wd>}
      %e : {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, C(x), C(y)), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, C(x), Some{Sl.Wd.of(Fl.Val.u32{8388608})}), Some{w}, l), l), n) == Some{_ && c} : Maybe<&2, Bool>}
      %g : {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, C(x), C(y)), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, C(x), Some{Sl.Wd.of(Fl.Val.u32{8388608})}), Some{w}, l), l), n) == Some{U32.is_eq(x, y) && _} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, C(x), C(y)), Some{U32.is_eq(x, y)}, rel.eq(x, y)) :
        {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, C(x), Some{Sl.Wd.of(Fl.Val.u32{8388608})}), Some{w}, l), l), n) == Some{U32.is_eq(x, y) && U32.is_lt(x, 8388608)} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, C(x), Some{Sl.Wd.of(Fl.Val.u32{8388608})}), Some{U32.is_lt(x, 8388608)}, rel.lt(x)) :
        {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(Some{U32.is_eq(x, y)}, Nt.Exp.if.run(_, Some{w}, l), l), n) == Some{U32.is_eq(x, y) && U32.is_lt(x, 8388608)} : Maybe<&2, Bool>}
      last(U32.is_eq(x, y), U32.is_lt(x, 8388608), a, o, k, ux)

# LAW: Rt.node
# ------------

def Node.run(+k: Nat, +x: Nt.Wd, +y: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Sl.Rt.node()}, [x, y], s, fs)

def Node.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.node()}) == Some{Rt.Fun.node()} : Maybe<&2, Nt.Fun>}, Aj.Join.found(fs))

# a cell of both words, or a flat array that is the tree z
def Nodes(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +x: Nt.Wd, +y: Nt.Wd, +z: Sp.Tree) -> Data:
  Hp.Ex(Nat, k => Aj.Joins(ds, max, s, r, x, y, k, z))

def nodes.up(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +u: Nt.Res, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree, e: {u == r : Nt.Res}, h: Aj.Joins(ds, max, s, r, x, y, k, z)) -> Nodes(ds, max, s, u, x, y, z):
  %Equal.sym(Nt.Res, u, r, e) : Nodes(ds, max, s, _, x, y, z)
  (k, h)

def node.head(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, found: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.node()}) == Some{Rt.Fun.node()} : Maybe<&2, Nt.Fun>}, h: D.Does(D.Fun.body(Rt.Fun.node()), q, [x, y], s, fs, r)) -> {Node.run(1n+q, x, y, s, fs) == r : Nt.Res}:
  D.fun.run(Rt.Fun.node(), q, [x, y], s, fs, r, found, {==}, h)

def node.no(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, t: T(s, x, y, False{}), h: D.Does(Rt.Ins.node(2n), q, [x, y], s, fs, r)) -> D.Does(D.Fun.body(Rt.Fun.node()), q, [x, y], s, fs, r):
  Inr{(t, h)}

def node.yes(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, t: T(s, x, y, True{}), h: {Aj.Join.run(q, x, y, s, fs) == r : Nt.Res}) -> D.Does(D.Fun.body(Rt.Fun.node()), q, [x, y], s, fs, r):
  Inl{(t, ([x, y], (Aj.two.args(s, x, y, Nil{}), h)))}

# the case of a cell
def cell.of(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.node()}) == Some{Rt.Fun.node()} : Maybe<&2, Nt.Fun>}, t: T(s, x, y, False{}),
  h: Aj.J(Rt.Ins.node(2n), q, [x, y], s, fs, ds, max, s, x, y, 0n, z)) -> Nodes(ds, max, s, Node.run(1n+q, x, y, s, fs), x, y, z):
  (+r, (d, j)) = h
  nodes.up(ds, max, s, r, Node.run(1n+q, x, y, s, fs), x, y, 0n, z, node.head(q, x, y, s, fs, r, found, node.no(q, x, y, s, fs, r, t, d)), j)

def cell.j(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +flat: A.Flat.is(Nt.State.flat(s), ds, max), +sp: Aj.Space(s, Aj.Node(), [x, y])) -> Aj.J(Rt.Ins.node(2n), q, [x, y], s, fs, ds, max, s, x, y, 0n, z):
  Aj.node.j(2n, q, Nil{}, s, fs, ds, max, s, x, y, 0n, z, As.moves.refl(s), flat, +v => {==}, sp)

def Env(+q: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(Node.found(fs), Sp.And(Sp.Le(max, U32.to_nat(Sp.Pages.most())), Sp.And({Sp.State.max(s) == max : Nat}, Sp.And(A.Flat.is(Nt.State.flat(s), ds, max), Sp.Le(Ac.Steps(max), 2n+q)))))

def env.flat(+q: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Env(q, ds, max, s, fs)) -> A.Flat.is(Nt.State.flat(s), ds, max):
  (_, (_, (_, (a, _)))) = h
  a

def env.node(+q: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Env(q, ds, max, s, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.node()}) == Some{Rt.Fun.node()} : Maybe<&2, Nt.Fun>}:
  ((a, _), _) = h
  a

def cell.run(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +env: Env(q, ds, max, s, fs), +sp: Aj.Space(s, Aj.Node(), [x, y]), t: T(s, x, y, False{})) -> Nodes(ds, max, s, Node.run(3n+q, x, y, s, fs), x, y, z):
  cell.of(2n+q, x, y, z, ds, max, s, fs, env.node(q, ds, max, s, fs, env), t, cell.j(2n+q, x, y, z, ds, max, s, fs, env.flat(q, ds, max, s, fs, env), sp))

def env.join(+q: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Env(q, ds, max, s, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.join()}) == Some{Rt.Fun.array.join()} : Maybe<&2, Nt.Fun>}:
  ((_, (a, _)), _) = h
  a

def env.start(+q: Nat, +k: Nat, +x: Nt.Wd, +y: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +deep: Sp.Le(1n+k, Nt.Flat.depth()), +sp: Aj.Space(s, Aj.Node(), [x, y]), h: Env(q, ds, max, s, fs)) -> Aj.Start(q, k, x, y, ds, max, s, fs):
  ((_, (_, rest)), (hm, (hx, (flat, steps)))) = h
  (rest, (hm, (hx, (flat, (deep, (steps, sp))))))

# two arrays of as many elements
def same.go(+q: Nat, +a1: Nat, +s1: Nat, +ux: Bool, +k: Nat, +t1: A.Sh, +ea1: List<&2, A.Row()>, +a2: Nat, +s2: Nat, +uy: Bool, +t2: A.Sh, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +env: Env(q, ds, max, s, fs), +sp: Aj.Space(s, Aj.Node(), [Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}]),
  +deep: Sp.Le(1n+k, Nt.Flat.depth()), +sees1: A.Dir.sees(ds, a1, t1, ea1), +l1: Sp.Le(Nat.add(Nt.Flat.size(k), s1), A.Els.len(ea1)), +sees2: A.Dir.sees(ds, a2, t2, ea2), +l2: Sp.Le(Nat.add(Nt.Flat.size(k), s2), A.Els.len(ea2)), t: T(s, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, True{})) ->
  Nodes(ds, max, s, Node.run(3n+q, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, s, fs), Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, k, s2, ea2))):
  +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, k, uy} : Nt.Wd}
  +r = Aj.Join.run(2n+q, x, y, s, fs)
  nodes.up(ds, max, s, r, Node.run(3n+q, x, y, s, fs), x, y, 1n+k, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, k, s2, ea2)), node.head(2n+q, x, y, s, fs, r, env.node(q, ds, max, s, fs, env), node.yes(2n+q, x, y, s, fs, r, t, {==})),
    Aj.join.run(q, a1, a2, k, s1, ux, t1, ea1, s2, uy, t2, ea2, ds, max, s, fs, env.join(q, ds, max, s, fs, env), env.start(q, k, x, y, ds, max, s, fs, deep, sp, env), ((sees1, l1), (sees2, l2))))

def same.run(+q: Nat, +a1: Nat, +s1: Nat, +ux: Bool, +k: Nat, +t1: A.Sh, +ea1: List<&2, A.Row()>, +a2: Nat, +s2: Nat, +uy: Bool, +j: Nat, +t2: A.Sh, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +env: Env(q, ds, max, s, fs), +sp: Aj.Space(s, Aj.Node(), [Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}]),
  +deep: Sp.Le(1n+k, Nt.Flat.depth()), +sees1: A.Dir.sees(ds, a1, t1, ea1), +l1: Sp.Le(Nat.add(Nt.Flat.size(k), s1), A.Els.len(ea1)), +sees2: A.Dir.sees(ds, a2, t2, ea2), +l2: Sp.Le(Nat.add(Nt.Flat.size(j), s2), A.Els.len(ea2)), +e: {k == j : Nat}, t: T(s, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}, True{})) ->
  Nodes(ds, max, s, Node.run(3n+q, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}, s, fs), Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, j, s2, ea2))):
  +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
  +g = {Equal.sym(Nat, k, j, e) : {j == k : Nat}}
  %e : Nodes(ds, max, s, Node.run(3n+q, x, Nt.Wd.arr{a2, s2, _, uy}, s, fs), x, Nt.Wd.arr{a2, s2, _, uy}, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, _, s2, ea2)))
  same.go(q, a1, s1, ux, k, t1, ea1, a2, s2, uy, t2, ea2, ds, max, s, fs, env, (%g : Aj.Space(s, Aj.Node(), [x, Nt.Wd.arr{a2, s2, _, uy}]); sp), deep, sees1, l1, sees2, (%g : Sp.Le(Nat.add(Nt.Flat.size(_), s2), A.Els.len(ea2)); l2), (%g : T(s, x, Nt.Wd.arr{a2, s2, _, uy}, True{}); t))

def four() -> {An.Pow(23n) == 8388608 : U32}:
  {==}

def most.of(+d: Nat, +x: U32, e: {An.Pow(d) == x : U32}, le: Sp.Le(d, Nt.Flat.depth())) -> {U32.to_nat(x) == Nt.Flat.size(d) : Nat}:
  %e : {U32.to_nat(_) == Nt.Flat.size(d) : Nat}
  An.pow.nat(d, le)

def lt.most(+k: Nat, +dk: Sp.Le(k, Nt.Flat.depth()), g: {U32.is_lt(U32.from_nat(Nt.Flat.size(k)), 8388608) == True{} : Bool}) -> Sp.Le(1n+k, 23n):
  lt.of(k, 23n, 8388608, most.of(23n, 8388608, four(), {==}), dk, g)

# two arrays
def both.run(+q: Nat, +a1: Nat, +s1: Nat, +ux: Bool, +k: Nat, +t1: A.Sh, +ea1: List<&2, A.Row()>, +a2: Nat, +s2: Nat, +uy: Bool, +j: Nat, +t2: A.Sh, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +env: Env(q, ds, max, s, fs), +sp: Aj.Space(s, Aj.Node(), [Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}]),
  +dk: Sp.Le(k, Nt.Flat.depth()), +dj: Sp.Le(j, Nt.Flat.depth()), +sees1: A.Dir.sees(ds, a1, t1, ea1), +l1: Sp.Le(Nat.add(Nt.Flat.size(k), s1), A.Els.len(ea1)), +sees2: A.Dir.sees(ds, a2, t2, ea2), +l2: Sp.Le(Nat.add(Nt.Flat.size(j), s2), A.Els.len(ea2)),
  b: Ae.Known(U32.is_eq(U32.from_nat(Nt.Flat.size(k)), U32.from_nat(Nt.Flat.size(j)))), c: Ae.Known(U32.is_lt(U32.from_nat(Nt.Flat.size(k)), 8388608))) ->
  Nodes(ds, max, s, Node.run(3n+q, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}, s, fs), Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, j, s2, ea2))):
  match b c:
    case Inr{+e} Inl{+g}:
      +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
      +y = {Nt.Wd.arr{a2, s2, j, uy} : Nt.Wd}
      cell.run(q, x, y, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, j, s2, ea2)), ds, max, s, fs, env, sp, test.both(s, a1, s1, k, ux, a2, s2, j, uy, False{}, True{}, e, g))
    case Inr{+e} Inr{+g}:
      +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
      +y = {Nt.Wd.arr{a2, s2, j, uy} : Nt.Wd}
      cell.run(q, x, y, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, j, s2, ea2)), ds, max, s, fs, env, sp, test.both(s, a1, s1, k, ux, a2, s2, j, uy, False{}, False{}, e, g))
    case Inl{+e} Inr{+g}:
      +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
      +y = {Nt.Wd.arr{a2, s2, j, uy} : Nt.Wd}
      cell.run(q, x, y, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, j, s2, ea2)), ds, max, s, fs, env, sp, test.both(s, a1, s1, k, ux, a2, s2, j, uy, True{}, False{}, e, g))
    case Inl{+e} Inl{+g}:
      +deep = lt.most(k, dk, g)
      same.run(q, a1, s1, ux, k, t1, ea1, a2, s2, uy, j, t2, ea2, ds, max, s, fs, env, sp, deep, sees1, l1, sees2, l2, same.of(k, j, dk, dj, e), test.both(s, a1, s1, k, ux, a2, s2, j, uy, True{}, True{}, e, g))

def both.ea(+q: Nat, +a1: Nat, +s1: Nat, +ux: Bool, +k: Nat, +z1: Sp.Tree, +a2: Nat, +s2: Nat, +uy: Bool, +j: Nat, +z2: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +env: Env(q, ds, max, s, fs), +sp: Aj.Space(s, Aj.Node(), [Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}]),
  h: A.Arr(ds, a1, s1, k, z1), g: A.Arr(ds, a2, s2, j, z2)) -> Nodes(ds, max, s, Node.run(3n+q, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}, s, fs), Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}, A.Node.tree(z1, z2)):
  (+t1, (+ea1, (sees1, (l1, (_, e1))))) = h
  (+t2, (+ea2, (sees2, (l2, (_, e2))))) = g
  +c1 = {sees1 : A.Dir.sees(ds, a1, t1, ea1)}
  +c2 = {sees2 : A.Dir.sees(ds, a2, t2, ea2)}
  +m1 = {l1 : Sp.Le(Nat.add(Nt.Flat.size(k), s1), A.Els.len(ea1))}
  +m2 = {l2 : Sp.Le(Nat.add(Nt.Flat.size(j), s2), A.Els.len(ea2))}
  +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, j, uy} : Nt.Wd}
  +fl = env.flat(q, ds, max, s, fs, env)
  %Equal.sym(Sp.Tree, z1, A.Els.tree(t1, k, s1, ea1), e1) : Nodes(ds, max, s, Node.run(3n+q, x, y, s, fs), x, y, A.Node.tree(_, z2))
  %Equal.sym(Sp.Tree, z2, A.Els.tree(t2, j, s2, ea2), e2) : Nodes(ds, max, s, Node.run(3n+q, x, y, s, fs), x, y, A.Node.tree(A.Els.tree(t1, k, s1, ea1), _))
  both.run(q, a1, s1, ux, k, t1, ea1, a2, s2, uy, j, t2, ea2, ds, max, s, fs, env, sp, deep.sees(Nt.State.flat(s), ds, max, a1, t1, ea1, k, s1, fl, m1, c1), deep.sees(Nt.State.flat(s), ds, max, a2, t2, ea2, j, s2, fl, m2, c2), c1, m1, c2, m2,
    Ae.known(U32.is_eq(U32.from_nat(Nt.Flat.size(k)), U32.from_nat(Nt.Flat.size(j)))), Ae.known(U32.is_lt(U32.from_nat(Nt.Flat.size(k)), 8388608)))

# LAW: the array of two halves is a cell of both, or a flat array
def node.run(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +z1: Sp.Tree, +z2: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +env: Env(q, ds, max, s, fs), +sp: Aj.Space(s, Aj.Node(), [x, y]), h: Shape(ds, x, z1), g: Shape(ds, y, z2)) ->
  Nodes(ds, max, s, Node.run(3n+q, x, y, s, fs), x, y, A.Node.tree(z1, z2)):
  match h g:
    case Inl{e} _:
      cell.run(q, x, y, A.Node.tree(z1, z2), ds, max, s, fs, env, sp, test.first(s, x, y, e))
    case Inr{Tuple{+a, Tuple{+o, Tuple{+k, Tuple{+ux, Tuple{+ex, _}}}}}} Inl{e}:
      +w = {Nt.Wd.arr{a, o, k, ux} : Nt.Wd}
      cell.run(q, x, y, A.Node.tree(z1, z2), ds, max, s, fs, env, sp, (%Equal.sym(Nt.Wd, x, w, ex) : T(s, _, y, False{}); test.second(s, a, o, k, ux, y, e)))
    case Inr{Tuple{+a, Tuple{+o, Tuple{+k, Tuple{+ux, Tuple{+ex, ha}}}}}} Inr{Tuple{+a2, Tuple{+o2, Tuple{+k2, Tuple{+uy, Tuple{+ey, hb}}}}}}:
      +w = {Nt.Wd.arr{a, o, k, ux} : Nt.Wd}
      +v = {Nt.Wd.arr{a2, o2, k2, uy} : Nt.Wd}
      +z = A.Node.tree(z1, z2)
      %Equal.sym(Nt.Wd, x, w, ex) : Nodes(ds, max, s, Node.run(3n+q, _, y, s, fs), _, y, z)
      %Equal.sym(Nt.Wd, y, v, ey) : Nodes(ds, max, s, Node.run(3n+q, w, _, s, fs), w, _, z)
      both.ea(q, a, o, ux, k, z1, a2, o2, uy, k2, z2, ds, max, s, fs, env, (%ey : Aj.Space(s, Aj.Node(), [w, _]); %ex : Aj.Space(s, Aj.Node(), [_, y]); sp), ha, hb)

# LAW: Rt.leaf
# ------------

def Leaf.run(+k: Nat, +w: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Sl.Rt.leaf()}, [w], s, fs)

def Leaf.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.leaf()}) == Some{Rt.Fun.leaf()} : Maybe<&2, Nt.Fun>}, Ace.Get.found(fs))

def leaf.args(s: Nt.State, +w: Nt.Wd) -> {Nt.State.exps(s, [Rt.L(0n), Rt.N(0n)], [w]) == Some{[w, Nt.Wd.num{0n}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

# the array z is a leaf of the element v of the shape t, which the run r reads
def Leafs(+s: Nt.State, +r: Nt.Res, +z: Sp.Tree) -> Data:
  Hp.Ex(A.Sh, t => Hp.Ex(List<&2, Nt.Wd>, v => Sp.And(Ace.Reads(t, v, s, r), Sp.And({z == A.Leaf.tree(A.Row.tree(t, v)) : Sp.Tree}, Sp.And(A.Sh.fine(t), A.Row.is(A.Sh.r(t), v))))))

def leaf.of(+t: A.Sh, +ea: List<&2, A.Row()>, +o: Nat, +s: Nt.State, +r: Nt.Res, +u: Nt.Res, fine: Sp.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea)), e: {u == r : Nt.Res}, h: Ace.Got(t, ea, o, s, r)) -> Leafs(s, u, A.Els.tree(t, 0n, o, ea)):
  (sh, +fe) = fine
  (+v, (+get, g)) = h
  (t, (v, ((%Equal.sym(Nt.Res, u, r, e) : Ace.Reads(t, v, s, _); g), ((%Equal.sym(Maybe<&2, A.Row()>, A.Els.get(ea, o), Some{v}, get) : {A.Leaf.tree(A.Row.tree(t, A.Row.or(_))) == A.Leaf.tree(A.Row.tree(t, v)) : Sp.Tree}; {==}), (sh, Ae.fine.get(A.Sh.r(t), ea, o, v, fe, get))))))

def leaf.run(+q: Nat, +a: Nat, +o: Nat, +ou: Bool, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: Leaf.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(Nt.State.flat(s), ds, max), +room: Ace.Roomy(s), +steps: Sp.Le(10n+Ad2.Most(max), q), h: A.Arr(ds, a, o, 0n, z)) ->
  Leafs(s, Leaf.run(1n+q, Nt.Wd.arr{a, o, 0n, ou}, s, fs), z):
  (ff, fg) = found
  (+t, (+ea, (+sees, (le, (_, e))))) = h
  +w = {Nt.Wd.arr{a, o, 0n, ou} : Nt.Wd}
  +f = Nt.State.flat(s)
  +r = Ace.Get.run(q, w, 0n, s, fs)
  %Equal.sym(Sp.Tree, z, A.Els.tree(t, 0n, o, ea), e) : Leafs(s, Leaf.run(1n+q, w, s, fs), _)
  leaf.of(t, ea, o, s, r, Leaf.run(1n+q, w, s, fs), Ace.dir.fine(ds, Nt.Flat.ws(f), a, t, ea, Av.flat.dir(f, ds, max, flat), sees),
    D.fun.run(Rt.Fun.leaf(), q, [w], s, fs, r, ff, {==}, ([w, Nt.Wd.num{0n}], (leaf.args(s, w), {==}))),
    Ace.get.run(q, a, o, 0n, ou, 0n, ds, t, ea, max, s, fs, fg, As.flat.cap(f, ds, max, hm, flat), flat, sees, le, room, L.lin([A.Flat.end(f), q, Ad2.Most(max)], L.P{L.C{10n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{10n}, L.V{2n}}, L.V{1n}}, L.F{L.V{0n}, L.V{2n}}], (steps, (Ad2.end.most(f, ds, max, flat), Unit{})), {==})))
