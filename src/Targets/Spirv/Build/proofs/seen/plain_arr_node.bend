# arr_node.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_node.bend as Me0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ./plain_gc_spec.bend as Sp0
import ./plain_arr_join.bend as Aj0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../../Compiler/Runtime/proofs/arr_join.bend as Aj
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Runtime/proofs/arr_els.bend as Ae
import ./plain_arr_cell.bend as Ace0
import ../../../../../Compiler/Runtime/proofs/arr_cell.bend as Ace
import ../../../../../Compiler/Runtime/proofs/arr_made.bend as Ad2
import ../../../../../Compiler/Runtime/proofs/arr_ver.bend as Av
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L

def T(+own9: Ow.Own, +s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +b: Bool) -> Data:
  {Gv9.State.test(own9, s, Nt.Test.arr{}, Me0.Pick(), Sl.Exp.any(), [x, y]) == Some{b} : Maybe<&2, Bool>}

def test.first(+own9: Ow.Own, s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, h: {Nt.Exp.test.run(Nt.Test.arr{}, Some{x}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}) -> T(own9, s, x, y, False{}):
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      +i = {Gv9.Exp.run(own9, Sl.Exp.when(Nt.Test.arr{}, Rt.L(1n), Sl.Exp.any(), Me0.Eqs(Rt.L(0n), Rt.L(1n))), [x, y], m, gs, pages) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(Nt.Test.arr{}, Some{x}, Some{Nt.Wd.none{}}), Some{False{}}, h) : {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(_, i, Some{Nt.Wd.nil{}}), Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}
      {==}

def test.second(+own9: Ow.Own, s: Nt.State, +a: Nat, +o: Nat, +k: Nat, +ux: Bool, +y: Nt.Wd, h: {Nt.Exp.test.run(Nt.Test.arr{}, Some{y}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}) -> T(own9, s, Nt.Wd.arr{a, o, k, ux}, y, False{}):
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      +i = {Gv9.Exp.run(own9, Me0.Eqs(Rt.L(0n), Rt.L(1n)), [Nt.Wd.arr{a, o, k, ux}, y], m, gs, pages) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(Nt.Test.arr{}, Some{y}, Some{Nt.Wd.none{}}), Some{False{}}, h) : {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(_, i, Some{Nt.Wd.nil{}}), Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}
      {==}

def test.both(+own9: Ow.Own, s: Nt.State, +a: Nat, +o: Nat, +k: Nat, +ux: Bool, +a2: Nat, +o2: Nat, +k2: Nat, +uy: Bool, +b: Bool, +c: Bool, +e: {U32.is_eq(U32.from_nat(Nt.Flat.size(k)), U32.from_nat(Nt.Flat.size(k2))) == b : Bool}, +g: {U32.is_lt(U32.from_nat(Nt.Flat.size(k)), 8388608) == c : Bool}) ->
  T(own9, s, Nt.Wd.arr{a, o, k, ux}, Nt.Wd.arr{a2, o2, k2, uy}, b && c):
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      +x = U32.from_nat(Nt.Flat.size(k))
      +y = U32.from_nat(Nt.Flat.size(k2))
      +w = {Nt.Wd.arr{a, o, k, ux} : Nt.Wd}
      +n = {Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}
      +l = {Some{Nt.Wd.nil{}} : Maybe<&2, Nt.Wd>}
      %e : {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Me0.C(x), Me0.C(y)), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, Me0.C(x), Some{Sl.Wd.of(Fl.Val.u32{8388608})}), Some{w}, l), l), n) == Some{_ && c} : Maybe<&2, Bool>}
      %g : {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Me0.C(x), Me0.C(y)), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, Me0.C(x), Some{Sl.Wd.of(Fl.Val.u32{8388608})}), Some{w}, l), l), n) == Some{U32.is_eq(x, y) && _} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, Me0.C(x), Me0.C(y)), Some{U32.is_eq(x, y)}, Me0.rel.eq(x, y)) :
        {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(_, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, Me0.C(x), Some{Sl.Wd.of(Fl.Val.u32{8388608})}), Some{w}, l), l), n) == Some{U32.is_eq(x, y) && U32.is_lt(x, 8388608)} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Bool>, Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, Me0.C(x), Some{Sl.Wd.of(Fl.Val.u32{8388608})}), Some{U32.is_lt(x, 8388608)}, Me0.rel.lt(x)) :
        {Nt.Exp.test.run(Nt.Test.arr{}, Nt.Exp.if.run(Some{U32.is_eq(x, y)}, Nt.Exp.if.run(_, Some{w}, l), l), n) == Some{U32.is_eq(x, y) && U32.is_lt(x, 8388608)} : Maybe<&2, Bool>}
      Me0.last(U32.is_eq(x, y), U32.is_lt(x, 8388608), a, o, k, ux)

def Node.run(+own9: Ow.Own, +k: Nat, +x: Nt.Wd, +y: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Sl.Rt.node()}, [x, y], s, fs)

def Nodes(+own9: Ow.Own, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +x: Nt.Wd, +y: Nt.Wd, +z: Sp.Tree) -> Data:
  Hp.Ex(Nat, k => Aj0.Joins(own9, ds, max, s, r, x, y, k, z))

def nodes.up(+own9: Ow.Own, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +u: Nt.Res, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree, e: {u == r : Nt.Res}, h: Aj0.Joins(own9, ds, max, s, r, x, y, k, z)) -> Nodes(own9, ds, max, s, u, x, y, z):
  %Equal.sym(Nt.Res, u, r, e) : Nodes(own9, ds, max, s, _, x, y, z)
  (k, h)

def node.head(+own9: Ow.Own, +q: Nat, +x: Nt.Wd, +y: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, found: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.node()}) == Some{Rt.Fun.node()} : Maybe<&2, Nt.Fun>}, h: D0.Does(own9, D.Fun.body(Rt.Fun.node()), q, [x, y], s, fs, r)) -> {Node.run(own9, 1n+q, x, y, s, fs) == r : Nt.Res}:
  D0.fun.run(own9, Rt.Fun.node(), q, [x, y], s, fs, r, found, {==}, h, {==})

def node.no(+own9: Ow.Own, +q: Nat, +x: Nt.Wd, +y: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, t: T(own9, s, x, y, False{}), h: D0.Does(own9, Rt.Ins.node(2n), q, [x, y], s, fs, r)) -> D0.Does(own9, D.Fun.body(Rt.Fun.node()), q, [x, y], s, fs, r):
  Inr{(t, h)}

def node.yes(+own9: Ow.Own, +q: Nat, +x: Nt.Wd, +y: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, t: T(own9, s, x, y, True{}), h: {Aj0.Join.run(own9, q, x, y, s, fs) == r : Nt.Res}) -> D0.Does(own9, D.Fun.body(Rt.Fun.node()), q, [x, y], s, fs, r):
  Inl{(t, ([x, y], (Aj0.two.args(own9, s, x, y, Nil{}), h)))}

def cell.of(+own9: Ow.Own, +q: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.node()}) == Some{Rt.Fun.node()} : Maybe<&2, Nt.Fun>}, t: T(own9, s, x, y, False{}),
  h: Aj0.J(own9, Rt.Ins.node(2n), q, [x, y], s, fs, ds, max, s, x, y, 0n, z)) -> Nodes(own9, ds, max, s, Node.run(own9, 1n+q, x, y, s, fs), x, y, z):
  (+r, (d, j)) = h
  nodes.up(own9, ds, max, s, r, Node.run(own9, 1n+q, x, y, s, fs), x, y, 0n, z, node.head(own9, q, x, y, s, fs, r, found, node.no(own9, q, x, y, s, fs, r, t, d)), j)

def cell.j(+own9: Ow.Own, +q: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +flat: A.Flat.is(Nt.State.flat(s), ds, max), +sp: Aj0.Space(own9, s, Aj.Node(), [x, y])) -> Aj0.J(own9, Rt.Ins.node(2n), q, [x, y], s, fs, ds, max, s, x, y, 0n, z):
  Aj0.node.j(own9, 2n, q, Nil{}, s, fs, ds, max, s, x, y, 0n, z, As.moves.refl(s), flat, +v => {==}, sp)

def cell.run(+own9: Ow.Own, +q: Nat, +x: Nt.Wd, +y: Nt.Wd, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +env: Me0.Env(q, ds, max, s, fs), +sp: Aj0.Space(own9, s, Aj.Node(), [x, y]), t: T(own9, s, x, y, False{})) -> Nodes(own9, ds, max, s, Node.run(own9, 3n+q, x, y, s, fs), x, y, z):
  cell.of(own9, 2n+q, x, y, z, ds, max, s, fs, Me0.env.node(q, ds, max, s, fs, env), t, cell.j(own9, 2n+q, x, y, z, ds, max, s, fs, Me0.env.flat(q, ds, max, s, fs, env), sp))

def env.start(+own9: Ow.Own, +q: Nat, +k: Nat, +x: Nt.Wd, +y: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +deep: Sp.Le(1n+k, Nt.Flat.depth()), +sp: Aj0.Space(own9, s, Aj.Node(), [x, y]), h: Me0.Env(q, ds, max, s, fs)) -> Aj0.Start(own9, q, k, x, y, ds, max, s, fs):
  ((_, (_, rest)), (hm, (hx, (flat, steps)))) = h
  (rest, (hm, (hx, (flat, (deep, (steps, sp))))))

def same.go(+own9: Ow.Own, +q: Nat, +a1: Nat, +s1: Nat, +ux: Bool, +k: Nat, +t1: A.Sh, +ea1: List<&2, A.Row()>, +a2: Nat, +s2: Nat, +uy: Bool, +t2: A.Sh, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +env: Me0.Env(q, ds, max, s, fs), +sp: Aj0.Space(own9, s, Aj.Node(), [Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}]),
  +deep: Sp.Le(1n+k, Nt.Flat.depth()), +sees1: A.Dir.sees(ds, a1, t1, ea1), +l1: Sp.Le(Nat.add(Nt.Flat.size(k), s1), A.Els.len(ea1)), +sees2: A.Dir.sees(ds, a2, t2, ea2), +l2: Sp.Le(Nat.add(Nt.Flat.size(k), s2), A.Els.len(ea2)), t: T(own9, s, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, True{})) ->
  Nodes(own9, ds, max, s, Node.run(own9, 3n+q, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, s, fs), Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, k, s2, ea2))):
  +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, k, uy} : Nt.Wd}
  +r = Aj0.Join.run(own9, 2n+q, x, y, s, fs)
  nodes.up(own9, ds, max, s, r, Node.run(own9, 3n+q, x, y, s, fs), x, y, 1n+k, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, k, s2, ea2)), node.head(own9, 2n+q, x, y, s, fs, r, Me0.env.node(q, ds, max, s, fs, env), node.yes(own9, 2n+q, x, y, s, fs, r, t, {==})),
    Aj0.join.run(own9, q, a1, a2, k, s1, ux, t1, ea1, s2, uy, t2, ea2, ds, max, s, fs, Me0.env.join(q, ds, max, s, fs, env), env.start(own9, q, k, x, y, ds, max, s, fs, deep, sp, env), ((sees1, l1), (sees2, l2))))

def same.run(+own9: Ow.Own, +q: Nat, +a1: Nat, +s1: Nat, +ux: Bool, +k: Nat, +t1: A.Sh, +ea1: List<&2, A.Row()>, +a2: Nat, +s2: Nat, +uy: Bool, +j: Nat, +t2: A.Sh, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +env: Me0.Env(q, ds, max, s, fs), +sp: Aj0.Space(own9, s, Aj.Node(), [Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}]),
  +deep: Sp.Le(1n+k, Nt.Flat.depth()), +sees1: A.Dir.sees(ds, a1, t1, ea1), +l1: Sp.Le(Nat.add(Nt.Flat.size(k), s1), A.Els.len(ea1)), +sees2: A.Dir.sees(ds, a2, t2, ea2), +l2: Sp.Le(Nat.add(Nt.Flat.size(j), s2), A.Els.len(ea2)), +e: {k == j : Nat}, t: T(own9, s, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}, True{})) ->
  Nodes(own9, ds, max, s, Node.run(own9, 3n+q, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}, s, fs), Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, j, s2, ea2))):
  +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
  +g = {Equal.sym(Nat, k, j, e) : {j == k : Nat}}
  %e : Nodes(own9, ds, max, s, Node.run(own9, 3n+q, x, Nt.Wd.arr{a2, s2, _, uy}, s, fs), x, Nt.Wd.arr{a2, s2, _, uy}, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, _, s2, ea2)))
  same.go(own9, q, a1, s1, ux, k, t1, ea1, a2, s2, uy, t2, ea2, ds, max, s, fs, env, (%g : Aj0.Space(own9, s, Aj.Node(), [x, Nt.Wd.arr{a2, s2, _, uy}]); sp), deep, sees1, l1, sees2, (%g : Sp.Le(Nat.add(Nt.Flat.size(_), s2), A.Els.len(ea2)); l2), (%g : T(own9, s, x, Nt.Wd.arr{a2, s2, _, uy}, True{}); t))

def both.run(+own9: Ow.Own, +q: Nat, +a1: Nat, +s1: Nat, +ux: Bool, +k: Nat, +t1: A.Sh, +ea1: List<&2, A.Row()>, +a2: Nat, +s2: Nat, +uy: Bool, +j: Nat, +t2: A.Sh, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +env: Me0.Env(q, ds, max, s, fs), +sp: Aj0.Space(own9, s, Aj.Node(), [Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}]),
  +dk: Sp.Le(k, Nt.Flat.depth()), +dj: Sp.Le(j, Nt.Flat.depth()), +sees1: A.Dir.sees(ds, a1, t1, ea1), +l1: Sp.Le(Nat.add(Nt.Flat.size(k), s1), A.Els.len(ea1)), +sees2: A.Dir.sees(ds, a2, t2, ea2), +l2: Sp.Le(Nat.add(Nt.Flat.size(j), s2), A.Els.len(ea2)),
  b: Ae.Known(U32.is_eq(U32.from_nat(Nt.Flat.size(k)), U32.from_nat(Nt.Flat.size(j)))), c: Ae.Known(U32.is_lt(U32.from_nat(Nt.Flat.size(k)), 8388608))) ->
  Nodes(own9, ds, max, s, Node.run(own9, 3n+q, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}, s, fs), Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, j, s2, ea2))):
  match b c:
    case Inr{+e} Inl{+g}:
      +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
      +y = {Nt.Wd.arr{a2, s2, j, uy} : Nt.Wd}
      cell.run(own9, q, x, y, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, j, s2, ea2)), ds, max, s, fs, env, sp, test.both(own9, s, a1, s1, k, ux, a2, s2, j, uy, False{}, True{}, e, g))
    case Inr{+e} Inr{+g}:
      +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
      +y = {Nt.Wd.arr{a2, s2, j, uy} : Nt.Wd}
      cell.run(own9, q, x, y, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, j, s2, ea2)), ds, max, s, fs, env, sp, test.both(own9, s, a1, s1, k, ux, a2, s2, j, uy, False{}, False{}, e, g))
    case Inl{+e} Inr{+g}:
      +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
      +y = {Nt.Wd.arr{a2, s2, j, uy} : Nt.Wd}
      cell.run(own9, q, x, y, A.Node.tree(A.Els.tree(t1, k, s1, ea1), A.Els.tree(t2, j, s2, ea2)), ds, max, s, fs, env, sp, test.both(own9, s, a1, s1, k, ux, a2, s2, j, uy, True{}, False{}, e, g))
    case Inl{+e} Inl{+g}:
      +deep = Me0.lt.most(k, dk, g)
      same.run(own9, q, a1, s1, ux, k, t1, ea1, a2, s2, uy, j, t2, ea2, ds, max, s, fs, env, sp, deep, sees1, l1, sees2, l2, Me0.same.of(k, j, dk, dj, e), test.both(own9, s, a1, s1, k, ux, a2, s2, j, uy, True{}, True{}, e, g))

def both.ea(+own9: Ow.Own, +q: Nat, +a1: Nat, +s1: Nat, +ux: Bool, +k: Nat, +z1: Sp.Tree, +a2: Nat, +s2: Nat, +uy: Bool, +j: Nat, +z2: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +env: Me0.Env(q, ds, max, s, fs), +sp: Aj0.Space(own9, s, Aj.Node(), [Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}]),
  h: A.Arr(ds, a1, s1, k, z1), g: A.Arr(ds, a2, s2, j, z2)) -> Nodes(own9, ds, max, s, Node.run(own9, 3n+q, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}, s, fs), Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, j, uy}, A.Node.tree(z1, z2)):
  (+t1, (+ea1, (sees1, (l1, (_, e1))))) = h
  (+t2, (+ea2, (sees2, (l2, (_, e2))))) = g
  +c1 = {sees1 : A.Dir.sees(ds, a1, t1, ea1)}
  +c2 = {sees2 : A.Dir.sees(ds, a2, t2, ea2)}
  +m1 = {l1 : Sp.Le(Nat.add(Nt.Flat.size(k), s1), A.Els.len(ea1))}
  +m2 = {l2 : Sp.Le(Nat.add(Nt.Flat.size(j), s2), A.Els.len(ea2))}
  +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, j, uy} : Nt.Wd}
  +fl = Me0.env.flat(q, ds, max, s, fs, env)
  %Equal.sym(Sp.Tree, z1, A.Els.tree(t1, k, s1, ea1), e1) : Nodes(own9, ds, max, s, Node.run(own9, 3n+q, x, y, s, fs), x, y, A.Node.tree(_, z2))
  %Equal.sym(Sp.Tree, z2, A.Els.tree(t2, j, s2, ea2), e2) : Nodes(own9, ds, max, s, Node.run(own9, 3n+q, x, y, s, fs), x, y, A.Node.tree(A.Els.tree(t1, k, s1, ea1), _))
  both.run(own9, q, a1, s1, ux, k, t1, ea1, a2, s2, uy, j, t2, ea2, ds, max, s, fs, env, sp, Me0.deep.sees(Nt.State.flat(s), ds, max, a1, t1, ea1, k, s1, fl, m1, c1), Me0.deep.sees(Nt.State.flat(s), ds, max, a2, t2, ea2, j, s2, fl, m2, c2), c1, m1, c2, m2,
    Ae.known(U32.is_eq(U32.from_nat(Nt.Flat.size(k)), U32.from_nat(Nt.Flat.size(j)))), Ae.known(U32.is_lt(U32.from_nat(Nt.Flat.size(k)), 8388608)))

def node.run(+own9: Ow.Own, +q: Nat, +x: Nt.Wd, +y: Nt.Wd, +z1: Sp.Tree, +z2: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +env: Me0.Env(q, ds, max, s, fs), +sp: Aj0.Space(own9, s, Aj.Node(), [x, y]), h: Me0.Shape(ds, x, z1), g: Me0.Shape(ds, y, z2)) ->
  Nodes(own9, ds, max, s, Node.run(own9, 3n+q, x, y, s, fs), x, y, A.Node.tree(z1, z2)):
  match h g:
    case Inl{e} _:
      cell.run(own9, q, x, y, A.Node.tree(z1, z2), ds, max, s, fs, env, sp, test.first(own9, s, x, y, e))
    case Inr{Tuple{+a, Tuple{+o, Tuple{+k, Tuple{+ux, Tuple{+ex, _}}}}}} Inl{e}:
      +w = {Nt.Wd.arr{a, o, k, ux} : Nt.Wd}
      cell.run(own9, q, x, y, A.Node.tree(z1, z2), ds, max, s, fs, env, sp, (%Equal.sym(Nt.Wd, x, w, ex) : T(own9, s, _, y, False{}); test.second(own9, s, a, o, k, ux, y, e)))
    case Inr{Tuple{+a, Tuple{+o, Tuple{+k, Tuple{+ux, Tuple{+ex, ha}}}}}} Inr{Tuple{+a2, Tuple{+o2, Tuple{+k2, Tuple{+uy, Tuple{+ey, hb}}}}}}:
      +w = {Nt.Wd.arr{a, o, k, ux} : Nt.Wd}
      +v = {Nt.Wd.arr{a2, o2, k2, uy} : Nt.Wd}
      +z = A.Node.tree(z1, z2)
      %Equal.sym(Nt.Wd, x, w, ex) : Nodes(own9, ds, max, s, Node.run(own9, 3n+q, _, y, s, fs), _, y, z)
      %Equal.sym(Nt.Wd, y, v, ey) : Nodes(own9, ds, max, s, Node.run(own9, 3n+q, w, _, s, fs), w, _, z)
      both.ea(own9, q, a, o, ux, k, z1, a2, o2, uy, k2, z2, ds, max, s, fs, env, (%ey : Aj0.Space(own9, s, Aj.Node(), [w, _]); %ex : Aj0.Space(own9, s, Aj.Node(), [_, y]); sp), ha, hb)

def Leaf.run(+own9: Ow.Own, +k: Nat, +w: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Sl.Rt.leaf()}, [w], s, fs)

def leaf.args(+own9: Ow.Own, s: Nt.State, +w: Nt.Wd) -> {Gv9.State.exps(own9, s, [Rt.L(0n), Rt.N(0n)], [w]) == Some{[w, Nt.Wd.num{0n}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def Leafs(+own9: Ow.Own, +s: Nt.State, +r: Nt.Res, +z: Sp.Tree) -> Data:
  Hp.Ex(A.Sh, t => Hp.Ex(List<&2, Nt.Wd>, v => Sp.And(Ace0.Reads(own9, t, v, s, r), Sp.And({z == A.Leaf.tree(A.Row.tree(t, v)) : Sp.Tree}, Sp.And(A.Sh.fine(t), A.Row.is(A.Sh.r(t), v))))))

def leaf.of(+own9: Ow.Own, +t: A.Sh, +ea: List<&2, A.Row()>, +o: Nat, +s: Nt.State, +r: Nt.Res, +u: Nt.Res, fine: Sp.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea)), e: {u == r : Nt.Res}, h: Ace0.Got(own9, t, ea, o, s, r)) -> Leafs(own9, s, u, A.Els.tree(t, 0n, o, ea)):
  (sh, +fe) = fine
  (+v, (+get, g)) = h
  (t, (v, ((%Equal.sym(Nt.Res, u, r, e) : Ace0.Reads(own9, t, v, s, _); g), ((%Equal.sym(Maybe<&2, A.Row()>, A.Els.get(ea, o), Some{v}, get) : {A.Leaf.tree(A.Row.tree(t, A.Row.or(_))) == A.Leaf.tree(A.Row.tree(t, v)) : Sp.Tree}; {==}), (sh, Ae.fine.get(A.Sh.r(t), ea, o, v, fe, get))))))

def leaf.run(+own9: Ow.Own, +q: Nat, +a: Nat, +o: Nat, +ou: Bool, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: Me0.Leaf.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(Nt.State.flat(s), ds, max), +room: Ace0.Roomy(own9, s), +steps: Sp.Le(10n+Ad2.Most(max), q), h: A.Arr(ds, a, o, 0n, z)) ->
  Leafs(own9, s, Leaf.run(own9, 1n+q, Nt.Wd.arr{a, o, 0n, ou}, s, fs), z):
  (ff, fg) = found
  (+t, (+ea, (+sees, (le, (_, e))))) = h
  +w = {Nt.Wd.arr{a, o, 0n, ou} : Nt.Wd}
  +f = Nt.State.flat(s)
  +r = Ace0.Get.run(own9, q, w, 0n, s, fs)
  %Equal.sym(Sp.Tree, z, A.Els.tree(t, 0n, o, ea), e) : Leafs(own9, s, Leaf.run(own9, 1n+q, w, s, fs), _)
  leaf.of(own9, t, ea, o, s, r, Leaf.run(own9, 1n+q, w, s, fs), Ace.dir.fine(ds, Nt.Flat.ws(f), a, t, ea, Av.flat.dir(f, ds, max, flat), sees),
    D0.fun.run(own9, Rt.Fun.leaf(), q, [w], s, fs, r, ff, {==}, ([w, Nt.Wd.num{0n}], (leaf.args(own9, s, w), {==})), {==}),
    Ace0.get.run(own9, q, a, o, 0n, ou, 0n, ds, t, ea, max, s, fs, fg, As.flat.cap(f, ds, max, hm, flat), flat, sees, le, room, L.lin([A.Flat.end(f), q, Ad2.Most(max)], L.P{L.C{10n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{10n}, L.V{2n}}, L.V{1n}}, L.F{L.V{0n}, L.V{2n}}], (steps, (Ad2.end.most(f, ds, max, flat), Unit{})), {==})))
