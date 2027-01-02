# arrays: Rt.node and Rt.leaf
# =====================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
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

def deep.sees(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, +k: Nat, +s: Nat, +flat: A.Flat.is(f, ds, max), +le: Sp.Le(Nat.add(Nt.Flat.size(k), s), A.Els.len(ea)), sees: A.Dir.sees(ds, a, t, ea)) -> Sp.Le(k, Nt.Flat.depth()):
  (+b, (+x, (has, (_, at0)))) = sees
  +at = {at0 : {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}}
  {\{A.Blk: _ => +j => +es => +us => +at2 => \{Tuple: \{Tuple: \{Tuple: \{Tuple: _ => \{Tuple: deep => len => _ => _ => _ => (+n = Nt.Flat.size(k); +e = {Equal.trans(Nat, A.Els.len(ea), A.Els.len(es), Nt.Flat.size(j), Ae.vers.len(us, es, 2n+b, a, ea, at2), len) : {A.Els.len(ea) == Nt.Flat.size(j) : Nat}}; K.le.trans(k, j, Nt.Flat.depth(), {\{Inl: l => l; \{Inr: +l => (+n2 = Nt.Flat.size(j); +m = {K.le.trans(Nt.Flat.size(1n+j), Nt.Flat.size(k), n2, Ad2.size.mono(1n+j, k, l), (%e : Sp.Le(n, _); K.le.trans(n, Nat.add(n, s), A.Els.len(ea), K.le.add(n, s), le))) : Sp.Le(Nt.Flat.size(1n+j), n2)}; +e2 = {L.eq.le(Nat.add(n2, n2), Nt.Flat.size(1n+j), Equal.sym(Nat, Nt.Flat.size(1n+j), Nat.add(n2, n2), At.double.add(n2))) : Sp.Le(Nat.add(n2, n2), Nt.Flat.size(1n+j))}; +two = Nt.Flat.size(1n+j); K.ff(Sp.Le(k, j), L.le([n2, two], [L.F{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}, L.F{L.C{1n}, L.V{0n}}], L.C{1n}, L.C{0n}, (e2, (m, (At.size.some(j), {==})))))); \{}}} : @d2: Sp.Alt(Sp.Le(k, j), Sp.Le(1n+j, k)) -> Sp.Le(k, j)}(M.le.or(k, j)), deep)); \{}}; \{}}; \{}}; \{}}; \{}}; \{A.Gap: _ => +at2 => _ => K.none.some(List<&2, A.Row()>, Sp.Le(k, Nt.Flat.depth()), ea, at2); \{A.Log: _ => _ => +at2 => _ => K.none.some(List<&2, A.Row()>, Sp.Le(k, Nt.Flat.depth()), ea, at2); \{}}}} : @x2: A.Blk -> @+at2: {A.Blk.at(x2, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>} -> @g2: Al.Block.is(x2, b, Nt.Flat.ws(f), A.Dir.end(ds)) -> Sp.Le(k, Nt.Flat.depth())}(x, at, Al.dir.block(ds, Nt.Flat.ws(f), b, x, Av.flat.dir(f, ds, max, flat), has))

# The test of the function
# ------------------------

# the word x: no array, or an array that is the tree z
def Shape(+ds: List<&2, A.Blk>, +x: Nt.Wd, +z: Sp.Tree) -> Data:
  Sp.Alt({Nt.Exp.test.run(Nt.Test.arr{}, Some{x}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}, Hp.Ex(Nat, a => Hp.Ex(Nat, s => Hp.Ex(Nat, k => Hp.Ex(Bool, u => Sp.And({x == Nt.Wd.arr{a, s, k, u} : Nt.Wd}, A.Arr(ds, a, s, k, z)))))))

def C(+x: U32) -> Maybe<&2, Nt.Wd>:
  Maybe.bind(&2, Nt.Wd, Nt.Wd, Some{Nt.Number.wd(Nt.Number.u32{x})}, w => Nt.Wd.fit(w))

def Eqs(+x: Nt.Exp, +y: Nt.Exp) -> Nt.Exp:
  Sl.Exp.when(Nt.Test.rel{Nt.Rel.eq{}}, Sl.Exp.count(x), Sl.Exp.count(y), Sl.Exp.when(Sl.Test.less(), Sl.Exp.count(x), Sl.Exp.u32(8388608), x))

def T(+s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +b: Bool) -> Data:
  {Nt.State.test(s, Nt.Test.arr{}, Sl.Exp.when(Nt.Test.arr{}, Rt.L(0n), Sl.Exp.any(), Sl.Exp.when(Nt.Test.arr{}, Rt.L(1n), Sl.Exp.any(), Eqs(Rt.L(0n), Rt.L(1n)))), Sl.Exp.any(), [x, y]) == Some{b} : Maybe<&2, Bool>}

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

def test.both(s: Nt.State, +a: Nat, +o: Nat, +k: Nat, +ux: Bool, +a2: Nat, +o2: Nat, +k2: Nat, +uy: Bool, +b: Bool, +c: Bool, +e: {U32.is_eq(U32.from_nat(Nt.Flat.size(k)), U32.from_nat(Nt.Flat.size(k2))) == b : Bool}, +g: {U32.is_lt(U32.from_nat(Nt.Flat.size(k)), 8388608) == c : Bool}) ->
  T(s, Nt.Wd.arr{a, o, k, ux}, Nt.Wd.arr{a2, o2, k2, uy}, b && c):
  match s:
    case Nt.State{_, _, _, _, _}:
      +x = U32.from_nat(Nt.Flat.size(k))
      +y = U32.from_nat(Nt.Flat.size(k2))
      +w = {Nt.Wd.arr{a, o, k, ux} : Nt.Wd}
      +n = {Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}
      +l = {Some{Nt.Wd.nil{}} : Maybe<&2, Nt.Wd>}
      %e : {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, C(x), C(y)), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, C(x), Some{Sl.Wd.of(Fl.Val.u32{8388608})}), Some{w}, l), l), n) == Some{_ && c} : Maybe<&2, Bool>}
      %g : {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, C(x), C(y)), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, C(x), Some{Sl.Wd.of(Fl.Val.u32{8388608})}), Some{w}, l), l), n) == Some{U32.is_eq(x, y) && _} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, C(x), C(y)), Some{U32.is_eq(x, y)}, {\{U32: _ => \{U32: _ => {==}; \{}}; \{}} : @x2: U32 -> @y2: U32 -> {Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, C(x2), C(y2)) == Some{U32.is_eq(x2, y2)} : Maybe<&2, Bool>}}(x, y)) :
        {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, C(x), Some{Sl.Wd.of(Fl.Val.u32{8388608})}), Some{w}, l), l), n) == Some{U32.is_eq(x, y) && U32.is_lt(x, 8388608)} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, C(x), Some{Sl.Wd.of(Fl.Val.u32{8388608})}), Some{U32.is_lt(x, 8388608)}, {\{U32: _ => {==}; \{}} : @x3: U32 -> {Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, C(x3), Some{Sl.Wd.of(Fl.Val.u32{8388608})}) == Some{U32.is_lt(x3, 8388608)} : Maybe<&2, Bool>}}(x)) :
        {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(Some{U32.is_eq(x, y)}, Nt.Exp.if.run(_, Some{w}, l), l), n) == Some{U32.is_eq(x, y) && U32.is_lt(x, 8388608)} : Maybe<&2, Bool>}
      {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @b2: Bool -> @c2: Bool -> {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(Some{b2}, Nt.Exp.if.run(Some{c2}, Some{Nt.Wd.arr{a, o, k, ux}}, Some{Nt.Wd.nil{}}), Some{Nt.Wd.nil{}}), Some{Nt.Wd.none{}}) == Some{b2 && c2} : Maybe<&2, Bool>}}(U32.is_eq(x, y), U32.is_lt(x, 8388608))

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

def Env(+q: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(Node.found(fs), Sp.And(Sp.Le(max, U32.to_nat(Sp.Pages.most())), Sp.And({Sp.State.max(s) == max : Nat}, Sp.And(A.Flat.is(Nt.State.flat(s), ds, max), Sp.Le(Ac.Steps(max), 2n+q)))))

def env.flat(+q: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Env(q, ds, max, s, fs)) -> A.Flat.is(Nt.State.flat(s), ds, max):
  (_, (_, (_, (a, _)))) = h
  a

def env.node(+q: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Env(q, ds, max, s, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.node()}) == Some{Rt.Fun.node()} : Maybe<&2, Nt.Fun>}:
  ((a, _), _) = h
  a

def cell.run(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +env: Env(q, ds, max, s, fs), +sp: Aj.Space(s, Aj.Node(), [x, y]), t: T(s, x, y, False{})) -> Nodes(ds, max, s, Node.run(3n+q, x, y, s, fs), x, y, z):
  {\{Tuple: +r => \{Tuple: d => j => nodes.up(ds, max, s, r, Node.run(1n+(2n+q), x, y, s, fs), x, y, 0n, z, node.head(2n+q, x, y, s, fs, r, env.node(q, ds, max, s, fs, env), Inr{(t, d)}), j); \{}}; \{}} : @h2: Aj.J(Rt.Ins.node(2n), 2n+q, [x, y], s, fs, ds, max, s, x, y, 0n, z) -> Nodes(ds, max, s, Node.run(1n+(2n+q), x, y, s, fs), x, y, z)}(Aj.node.j(2n, 2n+q, Nil{}, s, fs, ds, max, s, x, y, 0n, z, As.moves.refl(s), env.flat(q, ds, max, s, fs, env), +v => {==}, sp))

def same.run(+q: Nat, +a1: Nat, +s1: Nat, +ux: Bool, +k: Nat, +t1: A.Sh, +ea1: List<&2, A.Row()>, +a2: Nat, +s2: Nat, +uy: Bool, +j: Nat, +t2: A.Sh, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +env: Env(q, ds, max, s, fs), +sp: Aj.Space(s, Aj.Node(), [Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}]),
  +deep: Sp.Le(1n+k, Nt.Flat.depth()), +sees1: A.Dir.sees(ds, a1, t1, ea1), +l1: Sp.Le(Nat.add(Nt.Flat.size(k), s1), A.Els.len(ea1)), +sees2: A.Dir.sees(ds, a2, t2, ea2), +l2: Sp.Le(Nat.add(Nt.Flat.size(j), s2), A.Els.len(ea2)), +e: {k == j : Nat}, t: T(s, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}, True{})) ->
  Nodes(ds, max, s, Node.run(3n+q, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}, s, fs), Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, j, s2, ea2))):
  +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
  +g = {Equal.sym(Nat, k, j, e) : {j == k : Nat}}
  %e : Nodes(ds, max, s, Node.run(3n+q, x, Nt.Wd.arr{a2, s2, _, uy}, s, fs), x, Nt.Wd.arr{a2, s2, _, uy}, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, _, s2, ea2)))
  +x2 = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, k, uy} : Nt.Wd}
  +r = Aj.Join.run(2n+q, x2, y, s, fs)
  nodes.up(ds, max, s, r, Node.run(3n+q, x2, y, s, fs), x2, y, 1n+k, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, k, s2, ea2)), node.head(2n+q, x2, y, s, fs, r, env.node(q, ds, max, s, fs, env), Inl{((%g : T(s, x, Nt.Wd.arr{a2, s2, _, uy}, True{}); t), ([x2, y], (Aj.two.args(s, x2, y, Nil{}), {==})))}), Aj.join.run(q, a1, a2, k, s1, ux, t1, ea1, s2, uy, t2, ea2, ds, max, s, fs, {\{Tuple: \{Tuple: _ => \{Tuple: a => _ => _ => a; \{}}; \{}}; \{}} : @h2: Env(q, ds, max, s, fs) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.join()}) == Some{Rt.Fun.array.join()} : Maybe<&2, Nt.Fun>}}(env), {\{Tuple: \{Tuple: _ => \{Tuple: _ => rest => \{Tuple: hm => \{Tuple: hx => \{Tuple: flat => steps => (rest, (hm, (hx, (flat, (deep, (steps, (%g : Aj.Space(s, Aj.Node(), [x, Nt.Wd.arr{a2, s2, _, uy}]); sp))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h3: Env(q, ds, max, s, fs) -> Aj.Start(q, k, x2, y, ds, max, s, fs)}(env), ((sees1, l1), (sees2, (%g : Sp.Le(Nat.add(Nt.Flat.size(_), s2), A.Els.len(ea2)); l2)))))

def most.of(+d: Nat, +x: U32, e: {An.Pow(d) == x : U32}, le: Sp.Le(d, Nt.Flat.depth())) -> {U32.to_nat(x) == Nt.Flat.size(d) : Nat}:
  %e : {U32.to_nat(_) == Nt.Flat.size(d) : Nat}
  An.pow.nat(d, le)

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
      {\{Tuple: +t1 => \{Tuple: +ea1 => \{Tuple: sees1 => \{Tuple: l1 => \{Tuple: _ => e1 => \{Tuple: +t2 => \{Tuple: +ea2 => \{Tuple: sees2 => \{Tuple: l2 => \{Tuple: _ => e2 => (+c1 = {sees1 : A.Dir.sees(ds, a, t1, ea1)}; +c2 = {sees2 : A.Dir.sees(ds, a2, t2, ea2)}; +m1 = {l1 : Sp.Le(Nat.add(Nt.Flat.size(k), o), A.Els.len(ea1))}; +m2 = {l2 : Sp.Le(Nat.add(Nt.Flat.size(k2), o2), A.Els.len(ea2))}; +x3 = {Nt.Wd.arr{a, o, k, ux} : Nt.Wd}; +y3 = {Nt.Wd.arr{a2, o2, k2, uy} : Nt.Wd}; +fl = env.flat(q, ds, max, s, fs, env); %Equal.sym(Sp.Tree, z1, A.Els.tree(t1, k, o, ea1), e1) : Nodes(ds, max, s, Node.run(3n+q, x3, y3, s, fs), x3, y3, A.Node.tree(_, z2)); %Equal.sym(Sp.Tree, z2, A.Els.tree(t2, k2, o2, ea2), e2) : Nodes(ds, max, s, Node.run(3n+q, x3, y3, s, fs), x3, y3, A.Node.tree(A.Els.tree(t1, k, o, ea1), _)); {\{Inr: +e3 => \{Inl: +g2 => (+x2 = {Nt.Wd.arr{a, o, k, ux} : Nt.Wd}; +y2 = {Nt.Wd.arr{a2, o2, k2, uy} : Nt.Wd}; cell.run(q, x2, y2, A.Node.tree(A.Els.tree(t1, k, o, ea1), A.Els.tree(t2, k2, o2, ea2)), ds, max, s, fs, env, (%ey : Aj.Space(s, Aj.Node(), [w, _]); %ex : Aj.Space(s, Aj.Node(), [_, y]); sp), test.both(s, a, o, k, ux, a2, o2, k2, uy, False{}, True{}, e3, g2))); \{Inr: +g2 => (+x2 = {Nt.Wd.arr{a, o, k, ux} : Nt.Wd}; +y2 = {Nt.Wd.arr{a2, o2, k2, uy} : Nt.Wd}; cell.run(q, x2, y2, A.Node.tree(A.Els.tree(t1, k, o, ea1), A.Els.tree(t2, k2, o2, ea2)), ds, max, s, fs, env, (%ey : Aj.Space(s, Aj.Node(), [w, _]); %ex : Aj.Space(s, Aj.Node(), [_, y]); sp), test.both(s, a, o, k, ux, a2, o2, k2, uy, False{}, False{}, e3, g2))); \{}}}; \{Inl: +e3 => \{Inr: +g2 => (+x2 = {Nt.Wd.arr{a, o, k, ux} : Nt.Wd}; +y2 = {Nt.Wd.arr{a2, o2, k2, uy} : Nt.Wd}; cell.run(q, x2, y2, A.Node.tree(A.Els.tree(t1, k, o, ea1), A.Els.tree(t2, k2, o2, ea2)), ds, max, s, fs, env, (%ey : Aj.Space(s, Aj.Node(), [w, _]); %ex : Aj.Space(s, Aj.Node(), [_, y]); sp), test.both(s, a, o, k, ux, a2, o2, k2, uy, True{}, False{}, e3, g2))); \{Inl: +g2 => (+deep = {(+n2 = Nt.Flat.size(k); {\{Inl: +l => K.ff(Sp.Le(1n+k, 23n), L.le([Nt.Flat.size(k), Nt.Flat.size(23n)], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], L.C{1n}, L.C{0n}, ((%most.of(23n, 8388608, {==}, {==}) : Sp.Le(1n+n2, _); K.lt.le(n2, U32.to_nat(8388608), (%An.size.back(k, deep.sees(Nt.State.flat(s), ds, max, a, t1, ea1, k, o, fl, m1, c1)) : {Nat.is_lt(_, U32.to_nat(8388608)) == True{} : Bool}; No.lt.nat(U32.from_nat(n2), 8388608, g2)))), (Ad2.size.mono(23n, k, l), {==})))); \{Inr: l => l; \{}}} : @o22: Sp.Alt(Sp.Le(23n, k), Sp.Le(1n+k, 23n)) -> Sp.Le(1n+k, 23n)}(M.le.or(23n, k))) : Sp.Le(1n+k, 23n)}; same.run(q, a, o, ux, k, t1, ea1, a2, o2, uy, k2, t2, ea2, ds, max, s, fs, env, (%ey : Aj.Space(s, Aj.Node(), [w, _]); %ex : Aj.Space(s, Aj.Node(), [_, y]); sp), deep, c1, m1, c2, m2, (+n = Nt.Flat.size(k); +m = Nt.Flat.size(k2); As2.size.inj(k, k2, deep.sees(Nt.State.flat(s), ds, max, a, t1, ea1, k, o, fl, m1, c1), deep.sees(Nt.State.flat(s), ds, max, a2, t2, ea2, k2, o2, fl, m2, c2), Equal.trans(Nat, n, U32.to_nat(U32.from_nat(n)), m, Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, An.size.back(k, deep.sees(Nt.State.flat(s), ds, max, a, t1, ea1, k, o, fl, m1, c1))), (%Equal.sym(U32, U32.from_nat(n), U32.from_nat(m), No.eq.of(U32.from_nat(n), U32.from_nat(m), e3)) : {U32.to_nat(_) == m : Nat}; An.size.back(k2, deep.sees(Nt.State.flat(s), ds, max, a2, t2, ea2, k2, o2, fl, m2, c2)))))), test.both(s, a, o, k, ux, a2, o2, k2, uy, True{}, True{}, e3, g2))); \{}}}; \{}}} : @b2: Ae.Known(U32.is_eq(U32.from_nat(Nt.Flat.size(k)), U32.from_nat(Nt.Flat.size(k2)))) -> @c3: Ae.Known(U32.is_lt(U32.from_nat(Nt.Flat.size(k)), 8388608)) -> Nodes(ds, max, s, Node.run(3n+q, Nt.Wd.arr{a, o, k, ux}, Nt.Wd.arr{a2, o2, k2, uy}, s, fs), Nt.Wd.arr{a, o, k, ux}, Nt.Wd.arr{a2, o2, k2, uy}, A.Node.tree(A.Els.tree(t1, k, o, ea1), A.Els.tree(t2, k2, o2, ea2)))}(Ae.known(U32.is_eq(U32.from_nat(Nt.Flat.size(k)), U32.from_nat(Nt.Flat.size(k2)))), Ae.known(U32.is_lt(U32.from_nat(Nt.Flat.size(k)), 8388608)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h2: A.Arr(ds, a, o, k, z1) -> @g3: A.Arr(ds, a2, o2, k2, z2) -> Nodes(ds, max, s, Node.run(3n+q, Nt.Wd.arr{a, o, k, ux}, Nt.Wd.arr{a2, o2, k2, uy}, s, fs), Nt.Wd.arr{a, o, k, ux}, Nt.Wd.arr{a2, o2, k2, uy}, A.Node.tree(z1, z2))}(ha, hb)

# LAW: Rt.leaf
# ------------

def Leaf.run(+k: Nat, +w: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Sl.Rt.leaf()}, [w], s, fs)

def Leaf.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.leaf()}) == Some{Rt.Fun.leaf()} : Maybe<&2, Nt.Fun>}, Ace.Get.found(fs))

# the array z is a leaf of the element v of the shape t, which the run r reads
def Leafs(+s: Nt.State, +r: Nt.Res, +z: Sp.Tree) -> Data:
  Hp.Ex(A.Sh, t => Hp.Ex(List<&2, Nt.Wd>, v => Sp.And(Ace.Reads(t, v, s, r), Sp.And({z == A.Leaf.tree(A.Row.tree(t, v)) : Sp.Tree}, Sp.And(A.Sh.fine(t), A.Row.is(A.Sh.r(t), v))))))

def leaf.run(+q: Nat, +a: Nat, +o: Nat, +ou: Bool, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: Leaf.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(Nt.State.flat(s), ds, max), +room: Ace.Roomy(s), +steps: Sp.Le(10n+Ad2.Most(max), q), h: A.Arr(ds, a, o, 0n, z)) ->
  Leafs(s, Leaf.run(1n+q, Nt.Wd.arr{a, o, 0n, ou}, s, fs), z):
  (ff, fg) = found
  (+t, (+ea, (+sees, (le, (_, e))))) = h
  +w = {Nt.Wd.arr{a, o, 0n, ou} : Nt.Wd}
  +f = Nt.State.flat(s)
  +r = Ace.Get.run(q, w, 0n, s, fs)
  %Equal.sym(Sp.Tree, z, A.Els.tree(t, 0n, o, ea), e) : Leafs(s, Leaf.run(1n+q, w, s, fs), _)
  {\{Tuple: sh => +fe => \{Tuple: +v => \{Tuple: +get => g => (t, (v, ((%Equal.sym(Nt.Res, Leaf.run(1n+q, w, s, fs), r, D.fun.run(Rt.Fun.leaf(), q, [w], s, fs, r, ff, {==}, ([w, Nt.Wd.num{0n}], ({\{Nt.State: _ => _ => _ => _ => _ => {==}; \{}} : @s2: Nt.State -> {Nt.State.exps(s2, [Rt.L(0n), Rt.N(0n)], [w]) == Some{[w, Nt.Wd.num{0n}]} : Maybe<&2, List<&2, Nt.Wd>>}}(s), {==})))) : Ace.Reads(t, v, s, _); g), ((%Equal.sym(Maybe<&2, A.Row()>, A.Els.get(ea, o), Some{v}, get) : {A.Leaf.tree(A.Row.tree(t, A.Row.or(_))) == A.Leaf.tree(A.Row.tree(t, v)) : Sp.Tree}; {==}), (sh, Ae.fine.get(A.Sh.r(t), ea, o, v, fe, get)))))); \{}}; \{}}; \{}} : @fine2: Sp.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea)) -> @h2: Ace.Got(t, ea, o, s, r) -> Leafs(s, Leaf.run(1n+q, w, s, fs), A.Els.tree(t, 0n, o, ea))}(Ace.dir.fine(ds, Nt.Flat.ws(f), a, t, ea, Av.flat.dir(f, ds, max, flat), sees), Ace.get.run(q, a, o, 0n, ou, 0n, ds, t, ea, max, s, fs, fg, As.flat.cap(f, ds, max, hm, flat), flat, sees, le, room, L.le([A.Flat.end(f), q, Ad2.Most(max)], [L.F{L.P{L.C{10n}, L.V{2n}}, L.V{1n}}, L.F{L.V{0n}, L.V{2n}}], L.P{L.C{10n}, L.V{0n}}, L.V{1n}, (steps, (Ad2.end.most(f, ds, max, flat), {==})))))
