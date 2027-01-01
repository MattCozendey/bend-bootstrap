# arr_join.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/arr_join.bend as Me0
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_made.bend as Ad2
import ./plain_gc_does.bend as D0
import ./plain_arr_room.bend as Ar0
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/arr_num.bend as An
import ../../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/arr_els.bend as Ae
import ../../../../../Compiler/Runtime/proofs/arr_set.bend as As2
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/arr_get.bend as Ag
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/arr_copy.bend as Ac
import ../../../../../Compiler/Runtime/proofs/arr_cell.bend as Ace
import ../../../../../Compiler/Runtime/proofs/arr_take.bend as Ak
import ../../../../../Compiler/Runtime/proofs/arr_seal.bend as Ase
import ./plain_gc_spec.bend as Sp0
import ./plain_arr_seal.bend as Ase0
import ./plain_arr_gap.bend as Arg0
import ./plain_arr_copy.bend as Ac0
import ../../../../../Compiler/Runtime/proofs/arr_fill.bend as Af
import ../../../../../Compiler/Runtime/proofs/arr_tree.bend as At
import ./plain_arr_fill.bend as Af0
import ../../../../../Compiler/Runtime/proofs/arr_gap.bend as Arg
import ./plain_arr_alike.bend as Ali0

def cell.ex(+own9: Ow.Own, +s: Nt.State, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, k: {Gv9.Puts.ok(own9, Gv9.State.next(s), Nv.Wds.length(ws)) == True{} : Bool}, h: Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => {Nt.State.cell(s, t, ws) == Nt.Made{w, u} : Nt.Made}))) -> Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => {Gv9.State.cell(own9, s, t, ws) == Nt.Made{w, u} : Nt.Made})):
  (+w, (+u, e)) = h
  (w, (u, Gv9.cell.of(own9, s, t, ws, Nt.Made{w, u}, k, e)))

def Space(+own9: Ow.Own, s: Nt.State, +t: Nt.Cell, +ws: List<&2, Nt.Wd>) -> Data:
  match s:
    case Nt.State{_, +gs, +pages, _, _}:
      +n = List.length(&2, Nt.Wd, ws)
      Hp.Ex(Nat, h => Hp.Ex(List<&2, Nt.Wd>, rest => Sp.And({gs == Con{Nt.Wd.adr{h}, rest} : List<&2, Nt.Wd>},
        Sp.And({Nat.is_lt(Nt.Flat.at(), h) && Nat.is_le(Nat.add(n, h), Nat.mul(pages, Nt.Page.words())) && Nt.Cell.fits(t, n, ws) == True{} : Bool}, {Gv9.Puts.ok(own9, h, n) == True{} : Bool}))))

def cell.made(+own9: Ow.Own, s: Nt.State, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, h: Space(own9, s, t, ws)) -> Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => {Gv9.State.cell(own9, s, t, ws) == Nt.Made{w, u} : Nt.Made})):
  match s h:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{+a, Tuple{+rest, Tuple{+e, Tuple{ok, +ko}}}}:
      +n = List.length(&2, Nt.Wd, ws)
      %Equal.sym(List<&2, Nt.Wd>, gs, Con{Nt.Wd.adr{a}, rest}, e) : Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => {Gv9.State.cell(own9, Nt.State{m, _, pages, max, oks}, t, ws) == Nt.Made{w, u} : Nt.Made}))
      cell.ex(own9, Nt.State{m, Con{Nt.Wd.adr{a}, rest}, pages, max, oks}, t, ws, ko, Me0.cell.go(Nat.is_lt(Nt.Flat.at(), a) && Nat.is_le(Nat.add(n, a), Nat.mul(pages, Nt.Page.words())) && Nt.Cell.fits(t, n, ws), t, ws, a, m, rest, pages, max, oks, ok))

def moves.space(+own9: Ow.Own, s: Nt.State, u: Nt.State, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, mv: As.Moves(s, u), h: Space(own9, s, t, ws)) -> Space(own9, u, t, ws):
  match s u mv:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+n, +hs, +pages2, +max2, +ans} Tuple{_, Tuple{+eg, Tuple{+ep, _}}}:
      %Equal.sym(List<&2, Nt.Wd>, hs, gs, eg) : Space(own9, Nt.State{n, _, pages2, max2, ans}, t, ws)
      %Equal.sym(Nat, pages2, pages, ep) : Space(own9, Nt.State{n, gs, _, max2, ans}, t, ws)
      h

def Noded(+own9: Ow.Own, +t: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => Sp.And({Gv9.State.cell(own9, t, Me0.Node(), [x, y]) == Nt.Made{w, u} : Nt.Made}, {r == Nt.Res.ret{w, u} : Nt.Res})))

def Joins(+own9: Ow.Own, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree) -> Data:
  Sp.Alt(Hp.Ex(Nt.State, t => Sp.And(As.Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), ds, max), Noded(own9, t, x, y, r)))), Ad2.Gives(ds, max, s, r, k, z))

def J(+own9: Ow.Own, +c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree) -> Data:
  Hp.Ex(Nt.Res, r => Sp.And(D0.Does(own9, c, q, ls, t, fs, r), Joins(own9, ds, max, s, r, x, y, k, z)))

def j.map(+own9: Ow.Own, +c: Nt.Ins, +d: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +l2: List<&2, Nt.Wd>, +t: Nt.State, +t2: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree, h: J(own9, c, q, ls, t, fs, ds, max, s, x, y, k, z),
  g: @+r: Nt.Res -> D0.Does(own9, c, q, ls, t, fs, r) -> D0.Does(own9, d, q, l2, t2, fs, r)) -> J(own9, d, q, l2, t2, fs, ds, max, s, x, y, k, z):
  (+r, (e, rest)) = h
  (r, (g(r, e), rest))

def node.go(+own9: Ow.Own, +i: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree, mv: As.Moves(s, t), flat: A.Flat.is(Nt.State.flat(t), ds, max),
  es: {Gv9.State.exps(own9, t, [Rt.L(0n), Rt.L(1n)], ls) == Some{[x, y]} : Maybe<&2, List<&2, Nt.Wd>>}, at: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), i) == Some{w} : Maybe<&2, Nt.Wd>},
  h: Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => {Gv9.State.cell(own9, t, Me0.Node(), [x, y]) == Nt.Made{w, u} : Nt.Made}))) -> J(own9, Rt.Ins.node(i), q, ls, t, fs, ds, max, s, x, y, k, z):
  (+w, (+u, e0)) = h
  +e = {e0 : {Gv9.State.cell(own9, t, Me0.Node(), [x, y]) == Nt.Made{w, u} : Nt.Made}}
  (Nt.Res.ret{w, u}, (([x, y], (w, (u, (es, (e, (w, (Ar0.loc(own9, u, i, Nt.Wds.snoc(ls, w), w, at(w)), {==}))))))), Inl{(t, (mv, (flat, (w, (u, (e, {==}))))))}))

def two.args(+own9: Ow.Own, t: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Gv9.State.exps(own9, t, [Rt.L(0n), Rt.L(1n)], Con{x, Con{y, ls}}) == Some{[x, y]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      {==}

def node.j(+own9: Ow.Own, +i: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree, +mv: As.Moves(s, t), flat: A.Flat.is(Nt.State.flat(t), ds, max), at: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(Con{x, Con{y, ls}}, w), i) == Some{w} : Maybe<&2, Nt.Wd>},
  sp: Space(own9, s, Me0.Node(), [x, y])) -> J(own9, Rt.Ins.node(i), q, Con{x, Con{y, ls}}, t, fs, ds, max, s, x, y, k, z):
  node.go(own9, i, q, Con{x, Con{y, ls}}, t, fs, ds, max, s, x, y, k, z, mv, flat, two.args(own9, t, x, y, ls), at, cell.made(own9, t, Me0.Node(), [x, y], moves.space(own9, s, t, Me0.Node(), [x, y], mv, sp)))

def same.test(+own9: Ow.Own, u: Nt.State, +j: Nat, +i: Nat, +ls: List<&2, Nt.Wd>, +n: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +deep: Sp.Le(k, Nt.Flat.depth()), +hw: Me0.At(ls, j, Nt.Wd.arr{a, s0, k, ou}), +hn: Me0.At(ls, 3n+i, Nt.Wd.num{n})) ->
  {Gv9.State.test(own9, u, Nt.Test.eq{}, Rt.L(3n+i), Rt.Block.count(Rt.L(j)), ls) == Some{Nat.is_eq(n, Nt.Flat.size(k))} : Maybe<&2, Bool>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      +o = {Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, j), Some{Nt.Wd.arr{a, s0, k, ou}}, hw) : {Nt.Exp.test.run(Nt.Test.eq{}, Nt.Wds.get(ls, 3n+i), Nt.Exp.op.run(Nt.Op.num{}, Nt.Exp.op.run(Nt.Op.count{}, _, o), o)) == Some{Nat.is_eq(n, Nt.Flat.size(k))} : Maybe<&2, Bool>}
      Ao.test.at(Nt.Test.eq{}, Nt.Wds.get(ls, 3n+i), Nt.Exp.op.run(Nt.Op.num{}, Nt.Op.run(Nt.Op.count{}, Nt.Wd.arr{a, s0, k, ou}, Nt.Wd.none{}), o), Nt.Wd.num{n}, Nt.Wd.num{Nt.Flat.size(k)}, Some{Nat.is_eq(n, Nt.Flat.size(k))}, hn, An.count(a, s0, k, False{}, Nt.Wd.none{}, Nt.Wd.none{}, deep), {==})

def new.test(+own9: Ow.Own, u: Nt.State, +i: Nat, +ls: List<&2, Nt.Wd>, +m: Nat, +a: Nat, +fits: {Nt.Nat.fits(m) == True{} : Bool}, +ha: Me0.At(ls, i, Nt.Wd.adr{a}), +hm: Me0.At(ls, 2n+i, Nt.Wd.num{m})) -> {Gv9.State.test(own9, u, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(2n+i)), Rt.L(i), ls) == Some{Nat.is_eq(m, a)} : Maybe<&2, Bool>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      +e = Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, Nt.Wds.get(ls, 2n+i))
      Ao.test.at(Nt.Test.eq{}, e, Nt.Wds.get(ls, i), Nt.Wd.adr{m}, Nt.Wd.adr{a}, Some{Nat.is_eq(m, a)}, Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, Nt.Wds.get(ls, 2n+i), Nt.Wd.adr{0n}, Nt.Wd.num{m}, Some{Nt.Wd.adr{m}}, {==}, hm, Ao.plus(0n, m, m, K.add.zero(m), fits)), ha, {==})

def same.j(+own9: Ow.Own, +j: Nat, +i: Nat, +h: Nt.Ins, +e: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +n: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +x: Nt.Wd, +y: Nt.Wd, +kz: Nat, +z: Sp.Tree, +deep: Sp.Le(k, Nt.Flat.depth()), +hw: Me0.At(ls, j, Nt.Wd.arr{a, s0, k, ou}), +hn: Me0.At(ls, 3n+i, Nt.Wd.num{n}),
  yes: {n == Nt.Flat.size(k) : Nat} -> J(own9, h, q, ls, s, fs, ds, max, s, x, y, kz, z), no: J(own9, e, q, ls, s, fs, ds, max, s, x, y, kz, z), d: Ae.Known(Nat.is_eq(n, Nt.Flat.size(k)))) -> J(own9, Me0.Same(j, i, h, e), q, ls, s, fs, ds, max, s, x, y, kz, z):
  match d:
    case Inl{+w}:
      j.map(own9, h, Me0.Same(j, i, h, e), q, ls, ls, s, s, fs, ds, max, s, x, y, kz, z, yes(K.eq.nat(n, Nt.Flat.size(k), w)),
        +r => g => Inl{(As2.yes(Gv9.State.test(own9, s, Nt.Test.eq{}, Rt.L(3n+i), Rt.Block.count(Rt.L(j)), ls), Nat.is_eq(n, Nt.Flat.size(k)), True{}, same.test(own9, s, j, i, ls, n, a, s0, k, ou, deep, hw, hn), w), g)})
    case Inr{+w}:
      j.map(own9, e, Me0.Same(j, i, h, e), q, ls, ls, s, s, fs, ds, max, s, x, y, kz, z, no,
        +r => g => Inr{(As2.yes(Gv9.State.test(own9, s, Nt.Test.eq{}, Rt.L(3n+i), Rt.Block.count(Rt.L(j)), ls), Nat.is_eq(n, Nt.Flat.size(k)), False{}, same.test(own9, s, j, i, ls, n, a, s0, k, ou, deep, hw, hn), w), g)})

def tests.j(+own9: Ow.Own, +j: Nat, +i: Nat, +h: Nt.Ins, +e: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +m: Nat, +n: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +x: Nt.Wd, +y: Nt.Wd, +kz: Nat, +z: Sp.Tree, +deep: Sp.Le(k, Nt.Flat.depth()), +hw: Me0.At(ls, j, Nt.Wd.arr{a, s0, k, ou}), +ha: Me0.At(ls, i, Nt.Wd.adr{a}), +hm: Me0.At(ls, 2n+i, Nt.Wd.num{m}), +hn: Me0.At(ls, 3n+i, Nt.Wd.num{n}),
  +fits: {Nt.Nat.fits(m) == True{} : Bool}, yes: {n == Nt.Flat.size(k) : Nat} -> J(own9, h, q, ls, s, fs, ds, max, s, x, y, kz, z), +no: J(own9, e, q, ls, s, fs, ds, max, s, x, y, kz, z), d: Ae.Known(Nat.is_eq(m, a))) -> J(own9, Me0.Tests(j, i, h, e), q, ls, s, fs, ds, max, s, x, y, kz, z):
  match d:
    case Inl{+w}:
      j.map(own9, Me0.Same(j, i, h, e), Me0.Tests(j, i, h, e), q, ls, ls, s, s, fs, ds, max, s, x, y, kz, z, same.j(own9, j, i, h, e, q, ls, n, a, s0, k, ou, s, fs, ds, max, x, y, kz, z, deep, hw, hn, yes, no, Ae.known(Nat.is_eq(n, Nt.Flat.size(k)))),
        +r => g => Inl{(As2.yes(Gv9.State.test(own9, s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(2n+i)), Rt.L(i), ls), Nat.is_eq(m, a), True{}, new.test(own9, s, i, ls, m, a, fits, ha, hm), w), g)})
    case Inr{+w}:
      j.map(own9, e, Me0.Tests(j, i, h, e), q, ls, ls, s, s, fs, ds, max, s, x, y, kz, z, no,
        +r => g => Inr{(As2.yes(Gv9.State.test(own9, s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(2n+i)), Rt.L(i), ls), Nat.is_eq(m, a), False{}, new.test(own9, s, i, ls, m, a, fits, ha, hm), w), g)})

def adr.of(+own9: Ow.Own, s: Nt.State, +j: Nat, +ls: List<&2, Nt.Wd>, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +fa: {Nt.Nat.fits(a) == True{} : Bool}, +hw: Me0.At(ls, j, Nt.Wd.arr{a, s0, k, ou})) -> {Gv9.State.exp(own9, s, Rt.Op1(Nt.Op.adr{}, Rt.L(j)), ls) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.adr{}, Nt.Wds.get(ls, j), Some{Nt.Wd.none{}}, Nt.Wd.arr{a, s0, k, ou}, Nt.Wd.none{}, Some{Nt.Wd.adr{a}}, hw, {==}, O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), fa))

def blk.of(+own9: Ow.Own, s: Nt.State, +i: Nat, +ls: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +fb: {Nt.Nat.fits(b) == True{} : Bool}, +ht: Me0.At(ls, i, A.Sh.wd(t, b))) -> {Gv9.State.exp(own9, s, Rt.Shape.block(Rt.L(i)), ls) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.adr{}, Nt.Wds.get(ls, i), Some{Nt.Wd.none{}}, A.Sh.wd(t, b), Nt.Wd.none{}, Some{Nt.Wd.adr{b}}, ht, {==}, Ag.sh.adr(t, b, fb))

def size.of(+own9: Ow.Own, s: Nt.State, +i: Nat, +ls: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +fb: {Nt.Nat.fits(b) == True{} : Bool}, +f1: {Nt.Nat.fits(1n+b) == True{} : Bool}, +ht: Me0.At(ls, i, A.Sh.wd(t, b))) -> {Gv9.State.exp(own9, s, Rt.Plus(Rt.Shape.block(Rt.L(i)), Rt.N(1n)), ls) == Some{Nt.Wd.adr{1n+b}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      +e = Nt.Exp.op.run(Nt.Op.adr{}, Nt.Wds.get(ls, i), Some{Nt.Wd.none{}})
      Ao.op.at(Nt.Op.plus{}, e, Some{Nt.Wd.num{1n}}, Nt.Wd.adr{b}, Nt.Wd.num{1n}, Some{Nt.Wd.adr{1n+b}}, Ao.op.at(Nt.Op.adr{}, Nt.Wds.get(ls, i), Some{Nt.Wd.none{}}, A.Sh.wd(t, b), Nt.Wd.none{}, Some{Nt.Wd.adr{b}}, ht, {==}, Ag.sh.adr(t, b, fb)), {==}, Ao.plus(b, 1n, 1n+b, {==}, f1))

def gets(+own9: Ow.Own, +s: Nt.State, +f: Nt.Wd, +j: Nat, +i: Nat, +h: Nt.Ins, +e: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +m: Nat, +n: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +fs: List<&2, Nt.Fun>, +r: Nt.Res, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  sp: Me0.Spot(f, a, t, b, m, n), +h0: Me0.At(ls, j, Nt.Wd.arr{a, s0, k, ou}), +h1: Me0.At(Me0.W1(ls, a), i, Nt.Wd.adr{a}), +h2: Me0.At(Me0.W2(ls, a, t, b), 1n+i, A.Sh.wd(t, b)), +h3: Me0.At(Me0.W3(ls, a, t, b, m), 1n+i, A.Sh.wd(t, b)), g: D0.Does(own9, Me0.Tests(j, i, h, e), q, Me0.W4(ls, a, t, b, m, n), s, fs, r)) ->
  D0.Does(own9, Rt.If.whole(Rt.L(j), i, h, e), q, ls, s, fs, r):
  (+ia, (+ha, (+ib, (+hb, (+hn, _))))) = sp
  +end = A.Flat.end(f)
  +fb = {Ft.below(b, end, c, L.le.trim(0n, 2n, b, end, {==}, ib)) : {Nt.Nat.fits(b) == True{} : Bool}}
  +f1 = {Ft.below(1n+b, end, c, L.le.trim(1n, 2n, b, end, {==}, ib)) : {Nt.Nat.fits(1n+b) == True{} : Bool}}
  +l1 = Me0.W1(ls, a)
  +l2 = Me0.W2(ls, a, t, b)
  +l3 = Me0.W3(ls, a, t, b, m)
  (Nt.Wd.adr{a}, (adr.of(own9, s, j, ls, a, s0, k, ou, Ft.below(a, end, c, L.le.trim(0n, 1n, a, end, {==}, ia)), h0),
    (A.Sh.wd(t, b), (Ao.fetch(s, f, Gv9.State.exp(own9, s, Rt.L(i), l1), a, A.Sh.wd(t, b), hf, Ar0.loc(own9, s, i, l1, Nt.Wd.adr{a}, h1), ia, ha),
      (Nt.Wd.num{m}, (Ao.fetch(s, f, Gv9.State.exp(own9, s, Rt.Shape.block(Rt.L(1n+i)), l2), b, Nt.Wd.num{m}, hf, blk.of(own9, s, 1n+i, l2, t, b, fb, h2), L.le.trim(1n, 2n, b, end, {==}, ib), hb),
        (Nt.Wd.num{n}, (Ao.fetch(s, f, Gv9.State.exp(own9, s, Rt.Plus(Rt.Shape.block(Rt.L(1n+i)), Rt.N(1n)), l3), 1n+b, Nt.Wd.num{n}, hf, size.of(own9, s, 1n+i, l3, t, b, fb, f1, h3), ib, hn), g))))))))

def whole.j(+own9: Ow.Own, +j: Nat, +i: Nat, +h: Nt.Ins, +e: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +m: Nat, +n: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +x: Nt.Wd, +y: Nt.Wd, +kz: Nat, +z: Sp.Tree,
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +deep: Sp.Le(k, Nt.Flat.depth()), +spt: Me0.Spot(f, a, t, b, m, n), +h0: Me0.At(ls, j, Nt.Wd.arr{a, s0, k, ou}), +h1: Me0.At(Me0.W1(ls, a), i, Nt.Wd.adr{a}), +h2: Me0.At(Me0.W2(ls, a, t, b), 1n+i, A.Sh.wd(t, b)), +h3: Me0.At(Me0.W3(ls, a, t, b, m), 1n+i, A.Sh.wd(t, b)),
  +g0: Me0.At(Me0.W4(ls, a, t, b, m, n), j, Nt.Wd.arr{a, s0, k, ou}), +g1: Me0.At(Me0.W4(ls, a, t, b, m, n), i, Nt.Wd.adr{a}), +g2: Me0.At(Me0.W4(ls, a, t, b, m, n), 2n+i, Nt.Wd.num{m}), +g3: Me0.At(Me0.W4(ls, a, t, b, m, n), 3n+i, Nt.Wd.num{n}),
  yes: {n == Nt.Flat.size(k) : Nat} -> J(own9, h, q, Me0.W4(ls, a, t, b, m, n), s, fs, ds, max, s, x, y, kz, z), +no: J(own9, e, q, Me0.W4(ls, a, t, b, m, n), s, fs, ds, max, s, x, y, kz, z)) -> J(own9, Rt.If.whole(Rt.L(j), i, h, e), q, ls, s, fs, ds, max, s, x, y, kz, z):
  j.map(own9, Me0.Tests(j, i, h, e), Rt.If.whole(Rt.L(j), i, h, e), q, Me0.W4(ls, a, t, b, m, n), ls, s, s, fs, ds, max, s, x, y, kz, z,
    tests.j(own9, j, i, h, e, q, Me0.W4(ls, a, t, b, m, n), m, n, a, s0, k, ou, s, fs, ds, max, x, y, kz, z, deep, g0, g1, g2, g3, Me0.spot.fits(f, a, t, b, m, n, spt), yes, no, Ae.known(Nat.is_eq(m, a))),
    +r => g => gets(own9, s, f, j, i, h, e, q, ls, t, b, m, n, a, s0, k, ou, fs, r, hf, c, spt, h0, h1, h2, h3, g))

def one.args(+own9: Ow.Own, s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +t: A.Sh, +b1: Nat, +m1: Nat, +n: Nat, +a2: Nat, +u: A.Sh, +b2: Nat, +m2: Nat, +n2: Nat, +b: Nat, +two: Nat, +end: Nat, +fit: Me0.Fits(t, n, two, b, end), +ij: Sp.Le(Ag.Place(A.Sh.r(t), 0n, b), end)) ->
  {Gv9.State.exps(own9, s, Me0.Body.one(), Me0.Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.num{b}])) == Some{Me0.Half(x, n, 3n+b, A.Sh.wd(t, b1))} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Me0.half.args(x, A.Sh.wd(t, b1), n, two, b, t, b1, 0n, end, fit, ij)

def other.args(+own9: Ow.Own, s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +t: A.Sh, +b1: Nat, +m1: Nat, +n: Nat, +a2: Nat, +u: A.Sh, +b2: Nat, +m2: Nat, +n2: Nat, +b: Nat, +two: Nat, +end: Nat, +fit: Me0.Fits(t, n, two, b, end), +ij: Sp.Le(Ag.Place(A.Sh.r(t), n, b), end)) ->
  {Gv9.State.exps(own9, s, Me0.Body.other(), Me0.Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{Me0.Half(y, n, Ag.Place(A.Sh.r(t), n, b), A.Sh.wd(u, b2))} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Me0.half.args(y, A.Sh.wd(u, b2), n, two, b, t, b1, n, end, fit, ij)

def last.args(+own9: Ow.Own, s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +t: A.Sh, +b1: Nat, +m1: Nat, +n: Nat, +a2: Nat, +u: A.Sh, +b2: Nat, +m2: Nat, +n2: Nat, +b: Nat, +two: Nat, +et: {Nat.add(n, n) == two : Nat}, +fits: {Nt.Nat.fits(two) == True{} : Bool}, +fb: {Nt.Nat.fits(b) == True{} : Bool}) ->
  {Gv9.State.exps(own9, s, Me0.Body.last(), Me0.Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.num{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}])) == Some{[Nt.Wd.adr{b}, Nt.Wd.num{two}, A.Sh.wd(t, b1)]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      +x1 = {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{n}) : Maybe<&2, Nt.Wd>}
      +l = {[A.Sh.wd(t, b1)] : List<&2, Nt.Wd>}
      Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}), Nt.Wd.adr{b}, Nt.Wds.cons(x1, Some{l}), Con{Nt.Wd.num{two}, l}, Ac.b.exp(b, fb), Ao.cons(x1, Nt.Wd.num{two}, Some{l}, l, Ao.add(n, n, two, et, fits), {==}))

def room.args(+own9: Ow.Own, s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +t: A.Sh, +b1: Nat, +m1: Nat, +n: Nat, +a2: Nat, +u: A.Sh, +b2: Nat, +m2: Nat, +n2: Nat, +two: Nat, +et: {Nat.add(n, n) == two : Nat}, +one: Sp.Le(1n, A.Sh.r(t)), +fr: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +fits: {Nt.Nat.fits(A.Block.size(A.Sh.r(t), two)) == True{} : Bool}) ->
  {Gv9.State.exps(own9, s, Me0.Body.size(), Me0.Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, Nil{})) == Some{[Nt.Wd.num{A.Block.size(A.Sh.r(t), two)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      +r = A.Sh.r(t)
      +z = A.Block.size(r, two)
      +en = {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{n}) : Maybe<&2, Nt.Wd>}
      Ao.cons(Ase.Size.exp(Me0.Er(t, b1), en), Nt.Wd.num{z}, Some{Nil{}}, Nil{}, Ase.size.exp(Me0.Er(t, b1), en, r, two, Ag.sh.size(t, b1, fr), Ao.add(n, n, two, et, Ak.fits.less(two, z, L.tr(two, Nat.mul(two, r), 3n+Nat.mul(two, r), Ace.mul.up(two, r, one), L.le.up(3n, Nat.mul(two, r))), fits)), fits), {==})

def body.no(+own9: Ow.Own, +q: Nat, +x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +t: A.Sh, +b1: Nat, +m1: Nat, +n: Nat, +a2: Nat, +u: A.Sh, +b2: Nat, +m2: Nat, +n2: Nat, +t0: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, h: D0.Does(own9, Rt.Ins.node(11n), q, Me0.Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.none{}]), t0, fs, r)) ->
  D0.Does(own9, Me0.Body.if(), q, Me0.Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.none{}]), t0, fs, r):
  Inl{(Ar0.none.test(own9, t0, 10n, Nt.Wd.none{}, True{}, Me0.Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.none{}]), {==}, {==}), h)}

def body.yes(+own9: Ow.Own, +q: Nat, +x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +t: A.Sh, +b1: Nat, +m1: Nat, +n: Nat, +a2: Nat, +u: A.Sh, +b2: Nat, +m2: Nat, +n2: Nat, +b: Nat, +two: Nat, +c1: Nat, +c2: Nat, +s1: Nt.State, +s2: Nt.State, +s3: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res,
  e1: {Gv9.State.exps(own9, s1, Me0.Body.one(), Me0.Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.num{b}])) == Some{Me0.Half(x, n, c1, A.Sh.wd(t, b1))} : Maybe<&2, List<&2, Nt.Wd>>}, r1: {Sp0.Fn.run(own9, q, Nt.Fn.rt{Rt.Rt.array.all()}, Me0.Half(x, n, c1, A.Sh.wd(t, b1)), s1, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s2} : Nt.Res},
  e2: {Gv9.State.exps(own9, s2, Me0.Body.other(), Me0.Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{Me0.Half(y, n, c2, A.Sh.wd(u, b2))} : Maybe<&2, List<&2, Nt.Wd>>}, r2: {Sp0.Fn.run(own9, q, Nt.Fn.rt{Rt.Rt.array.all()}, Me0.Half(y, n, c2, A.Sh.wd(u, b2)), s2, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s3} : Nt.Res},
  e3: {Gv9.State.exps(own9, s3, Me0.Body.last(), Me0.Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.num{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}])) == Some{[Nt.Wd.adr{b}, Nt.Wd.num{two}, A.Sh.wd(t, b1)]} : Maybe<&2, List<&2, Nt.Wd>>}, h: {Ase0.Seal.run(own9, q, b, two, t, b1, False{}, s3, fs) == r : Nt.Res}) -> D0.Does(own9, Me0.Body.if(), q, Me0.Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.num{b}]), s1, fs, r):
  Inr{(Ar0.none.test(own9, s1, 10n, Nt.Wd.num{b}, False{}, Me0.Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.num{b}]), {==}, {==}), (Me0.Half(x, n, c1, A.Sh.wd(t, b1)), (Nt.Wd.num{0n}, (s2, (e1, (r1, (Me0.Half(y, n, c2, A.Sh.wd(u, b2)), (Nt.Wd.num{0n}, (s3, (e2, (r2, ([Nt.Wd.adr{b}, Nt.Wd.num{two}, A.Sh.wd(t, b1)], (e3, h)))))))))))))}

def body.does(+own9: Ow.Own, +q: Nat, +x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +t: A.Sh, +b1: Nat, +m1: Nat, +n: Nat, +a2: Nat, +u: A.Sh, +b2: Nat, +m2: Nat, +n2: Nat, +z: Nat, +w: Nt.Wd, +s: Nt.State, +t0: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, e: {Gv9.State.exps(own9, s, Me0.Body.size(), Me0.Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, Nil{})) == Some{[Nt.Wd.num{z}]} : Maybe<&2, List<&2, Nt.Wd>>}, room: {Arg0.Room.run(own9, q, z, s, fs) == Nt.Res.ret{w, t0} : Nt.Res},
  h: D0.Does(own9, Me0.Body.if(), q, Me0.Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [w]), t0, fs, r)) -> D0.Does(own9, Me0.Body(), q, Me0.Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, Nil{}), s, fs, r):
  ([Nt.Wd.num{z}], (w, (t0, (e, (room, h)))))

def j.gp(+own9: Ow.Own, +c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree, mv: As.Moves(s, t), h: Me0.GP(r => D0.Does(own9, c, q, ls, t, fs, r), ds, max, t, k, z)) -> J(own9, c, q, ls, t, fs, ds, max, s, x, y, k, z):
  (+a, (+v, (+xs, (e, (m2, rest))))) = h
  (Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, v}, (e, Inr{(a, (v, (xs, ({==}, (As.moves.trans(s, t, v, mv, m2), rest)))))}))

def join.last(+own9: Ow.Own, +q: Nat, +tt: A.Sh, +b1: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.Row()>, +s2: Nat, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +t: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +found: Ase.Seal.found(fs), -P: @+r: Nt.Res -> Data, +ra: Nt.Res, +a: Nat, +f: Nt.Wd,
  +b: Nat, +fit: Sp.Le(Nat.add(Nat.mul(Nt.Flat.size(k), A.Sh.r(tt)), a), Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b)), fresh: Ase.Fresh(tt, 1n+k, Me0.Both(k, s1, ea1, s2, ea2)), +fx: A.Els.fine(A.Sh.r(tt), At.Els.cut(Nt.Flat.size(k), s1, ea1)) , +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b), A.Flat.end(f)),
  mv: As.Moves(t, u), lp: Ac.Loop(A.Sh.r(tt), ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, Nt.State.flat(u), At.Els.cut(Nt.Flat.size(k), s1, ea1)) ,
  +ea: {Nat.add(Nat.mul(A.Els.len(At.Els.cut(Nt.Flat.size(k), s1, ea1)) , A.Sh.r(tt)), 3n+b) == a : Nat},
  h: Af.Ended(A.Sh.r(tt), u, Nt.State.flat(u), At.Els.cut(Nt.Flat.size(k), s2, ea2), a, ra),
  g: @+u2: Nt.State -> @+x: Nt.Res -> {ra == Nt.Res.ret{Nt.Wd.num{0n}, u2} : Nt.Res} -> {Ase0.Seal.run(own9, 2n+q, b, Nt.Flat.size(1n+k), tt, b1, False{}, u2, fs) == x : Nt.Res} -> P(x)) -> Me0.GP(P, ds, max, t, 1n+k, Me0.Z(k, tt, s1, ea1, tt, s2, ea2)):
  (+u2, (+e, fd)) = h
  +n = Nt.Flat.size(k)
  +r = A.Sh.r(tt)
  +xs = At.Els.cut(n, s1, ea1)
  +ys = At.Els.cut(n, s2, ea2)
  +es = Me0.Both(k, s1, ea1, s2, ea2)
  +z = Me0.Z(k, tt, s1, ea1, tt, s2, ea2)
  +l2 = {Me0.loop.two(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, u, u2, f, Nt.State.flat(u), xs, ys, a, fx, ea, (%Equal.sym(Nat, A.Els.len(ys), n, At.cut.len(n, s2, ea2)) : Sp.Le(Nat.add(Nat.mul(_, r), a), Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b)); fit), lp, fd) : Sp.And(As.Moves(u, u2), Ac.Loop(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, Nt.State.flat(u2), es))}
  Me0.gp.of(P, ds, max, t, u2, Ase0.Seal.run(own9, 2n+q, b, Nt.Flat.size(1n+k), tt, b1, False{}, u2, fs), 1n+k, z, As.moves.trans(t, u, u2, mv, L.fst(As.Moves(u, u2), Ac.Loop(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, Nt.State.flat(u2), es), l2)),
    Ad2.born.gives(ds, max, u2, Ase0.Seal.run(own9, 2n+q, b, Nt.Flat.size(1n+k), tt, b1, False{}, u2, fs), 1n+k, z, Ac0.loop.seal(own9, q, tt, b1, False{}, 1n+k, es, z, ds, max, b, u2, f, Nt.State.flat(u2), fs, found, {==}, c, fresh, hi, Me0.join.tree(tt, k, s1, ea1, s2, ea2), L.snd(As.Moves(u, u2), Ac.Loop(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, Nt.State.flat(u2), es), l2))),
    +x => i => g(u2, x, e, i))

def join.next(+own9: Ow.Own, +q: Nat, +tt: A.Sh, +b1: Nat, +b2: Nat, +x2: A.Blk, +k: Nat, +a2: Nat, +s1: Nat, +ea1: List<&2, A.Row()>, +s2: Nat, +uy: Bool, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>, +fa: Af.All.found(fs), +found: Ase.Seal.found(fs), -P: @+r: Nt.Res -> Data, +ra: Nt.Res, +f: Nt.Wd, +flat: A.Flat.is(f, ds, max), +b: Nat, +place: Af.Place(ds, Nt.Flat.ws(f), Ase.Size(tt, Nt.Flat.size(1n+k)), b), +one: Sp.Le(Nat.add(Nat.mul(Nt.Flat.size(k), A.Sh.r(tt)), 3n+b), Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b)), +fit: Sp.Le(Nat.add(Nat.mul(Nt.Flat.size(k), A.Sh.r(tt)), Ag.Place(A.Sh.r(tt), Nt.Flat.size(k), b)), Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b)), +fresh: Ase.Fresh(tt, 1n+k, Me0.Both(k, s1, ea1, s2, ea2)), +fx: A.Els.fine(A.Sh.r(tt), At.Els.cut(Nt.Flat.size(k), s1, ea1)) , +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +hi: Sp.Le(Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b), A.Flat.end(f)), +from: Af.Source(ds, tt, b2, x2, a2, ea2), +l2: Sp.Le(Nat.add(Nt.Flat.size(k), s2), A.Els.len(ea2)), +sps: Me0.Spans(tt, k, b, A.Flat.end(f), q),
  h: Af.Ended(A.Sh.r(tt), t, f, At.Els.cut(Nt.Flat.size(k), s1, ea1), 3n+b, ra),
  g: @+u: Nt.State -> @+u2: Nt.State -> @+z: Nt.Res -> {ra == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res} -> {Af0.All.run(own9, 2n+q, Nt.Wd.arr{a2, s2, k, uy}, 0n, Nt.Flat.size(k), Ag.Place(A.Sh.r(tt), Nt.Flat.size(k), b), tt, b2, u, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u2} : Nt.Res} ->
    {Ase0.Seal.run(own9, 2n+q, b, Nt.Flat.size(1n+k), tt, b1, False{}, u2, fs) == z : Nt.Res} -> P(z)) -> Me0.GP(P, ds, max, t, 1n+k, Me0.Z(k, tt, s1, ea1, tt, s2, ea2)):
  (_, +steps) = sps
  (+u, (+e, fd)) = h
  +n = Nt.Flat.size(k)
  +r = A.Sh.r(tt)
  +a = Ag.Place(r, n, b)
  +xs = At.Els.cut(n, s1, ea1)
  +m = Ase.Size(tt, Nt.Flat.size(1n+k))
  +g1 = Nt.State.flat(u)
  +lp = {Ac.loop.of(r, ds, max, m, b, t, u, f, xs, (%Equal.sym(Nat, A.Els.len(xs), n, At.cut.len(n, s1, ea1)) : Sp.Le(Nat.add(Nat.mul(_, r), 3n+b), Nat.add(m, b)); one), place, flat, fd) : Sp.And(As.Moves(t, u), Ac.Loop(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, g1, xs))}
  +l1 = {L.snd(As.Moves(t, u), Ac.Loop(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, g1, xs), lp) : Ac.Loop(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, g1, xs)}
  +fl = {Ac.loop.flat(r, ds, max, m, b, f, g1, xs, l1) : A.Flat.is(g1, ds, max)}
  +pl = {Ac.loop.place(r, ds, max, m, b, f, g1, xs, l1) : Af.Place(ds, Nt.Flat.ws(g1), m, b)}
  +top = Nat.add(m, b)
  +low = {L.lin([b, Nat.mul(n, r)], L.P{L.C{2n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{3n}, L.V{0n}}}, [], Unit{}, {==}) : Sp.Le(2n+b, a)}
  +eg = {Equal.sym(Nat, A.Flat.end(g1), A.Flat.end(f), Ac.loop.end(r, ds, max, m, b, f, g1, xs, l1)) : {A.Flat.end(f) == A.Flat.end(g1) : Nat}}
  +w = {Nt.Wd.arr{a2, s2, k, uy} : Nt.Wd}
  join.last(own9, q, tt, b1, k, s1, ea1, s2, ea2, ds, max, t, u, fs, found, P, Af0.All.run(own9, 2n+q, w, 0n, n, a, tt, b2, u, fs), a, f, b, fit, fresh, fx, c, hi, L.fst(As.Moves(t, u), Ac.Loop(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, g1, xs), lp), l1,
    (%Equal.sym(Nat, A.Els.len(xs), n, At.cut.len(n, s1, ea1)) : {Nat.add(Nat.mul(_, r), 3n+b) == a : Nat}; {==}),
    Af0.all.run(own9, 2n+q, n, top, a2, s2, k, uy, 0n, n, a, tt, b2, x2, ds, ea2, max, u, g1, fs, fa, {==}, (%eg : Ft.Cap(Sp.Pages.most(), _); c), fl, from, Af.place.free(ds, Nt.Flat.ws(g1), m, b, a, top, low, K.le.refl(top), pl), K.add.zero(n), fit, (%eg : Sp.Le(top, _); hi), l2, (%eg : Sp.Le(2n+Nat.add(n, _), 2n+q); steps)),
    +u2 => +z => e2 => i => g(u, u2, z, e, e2, i))

def join.some(+own9: Ow.Own, +q: Nat, +tt: A.Sh, +b1: Nat, +b2: Nat, +x1: A.Blk, +x2: A.Blk, +a1: Nat, +m1: Nat, +a2: Nat, +m2: Nat, +n2: Nat, +k: Nat, +s1: Nat, +ux: Bool, +ea1: List<&2, A.Row()>, +s2: Nat, +uy: Bool, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +t: Nt.State, +fs: List<&2, Nt.Fun>, +fa: Af.All.found(fs), +found: Ase.Seal.found(fs), +f: Nt.Wd,
  +hf: {Nt.State.flat(t) == f : Nt.Wd}, +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(f, ds, max), +b: Nat, +place: Af.Place(ds, Nt.Flat.ws(f), Ase.Size(tt, Nt.Flat.size(1n+k)), b), +deep: Sp.Le(1n+k, Nt.Flat.depth()), +hi: Sp.Le(Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b), A.Flat.end(f)), +steps: Sp.Le(Ac.Steps(max), 3n+q),
  +o1: Me0.Side(ds, k, tt, b1, x1, a1, s1, ea1), +o2: Me0.Side(ds, k, tt, b2, x2, a2, s2, ea2), mv: As.Moves(s, t)) ->
  J(own9, Me0.Body.if(), 2n+q, Me0.Lb(Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, a1, tt, b1, m1, Nt.Flat.size(k), a2, tt, b2, m2, n2, [Nt.Wd.num{b}]), t, fs, ds, max, s, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, 1n+k, Me0.Z(k, tt, s1, ea1, tt, s2, ea2)):
  (+from1, (+l1, (+sh, +f1))) = o1
  (+from2, (+l2, (_, +f2))) = o2
  +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, k, uy} : Nt.Wd}
  +n = Nt.Flat.size(k)
  +r = A.Sh.r(tt)
  +two = Nt.Flat.size(1n+k)
  +end = A.Flat.end(f)
  +a = Ag.Place(r, n, b)
  +xx = Nat.mul(two, r)
  +x0 = Nat.mul(n, r)
  +et = {Equal.sym(Nat, two, Nat.add(n, n), At.double.add(n)) : {Nat.add(n, n) == two : Nat}}
  +nt = {L.le.eq(Nat.add(x0, x0), xx, Equal.trans(Nat, Nat.add(x0, x0), Nat.mul(Nat.add(n, n), r), xx, Equal.sym(Nat, Nat.mul(Nat.add(n, n), r), Nat.add(x0, x0), L.mul.add(n, n, r)), (%et : {Nat.mul(Nat.add(n, n), r) == Nat.mul(_, r) : Nat}; {==}))) : Sp.Le(Nat.add(x0, x0), xx)}
  +one1 = {L.fst(Sp.Le(1n, r), Sp.Le(r, 8n), Ad2.sh.most(tt, sh)) : Sp.Le(1n, r)}
  +nx = {Ace.mul.up(n, r, one1) : Sp.Le(n, x0)}
  +tx = {Ace.mul.up(two, r, one1) : Sp.Le(two, xx)}
  +c = As.flat.cap(f, ds, max, hm, flat)
  +hz = {hi : Sp.Le(Nat.add(3n+xx, b), end)}
  +mo = {Ad2.end.most(f, ds, max, flat) : Sp.Le(end, Ad2.Most(max))}
  +ij = {L.lin([x0, b, end, xx], L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{3n}}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{0n}, L.V{0n}}, L.V{3n}}], (hz, (nt, Unit{})), {==}) : Sp.Le(Ag.Place(r, n, b), end)}
  +i0 = {L.le.skip(3n, xx, b, end, hz) : Sp.Le(3n+b, end)}
  +fb = {Ft.below(b, end, c, L.le.skip(0n, 3n+xx, b, end, hz)) : {Nt.Nat.fits(b) == True{} : Bool}}
  +f3 = {Ft.below(two, end, c, L.lin([two, b, end, xx], L.V{0n}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{3n}}, L.V{1n}}, L.V{2n}}, L.F{L.V{0n}, L.V{3n}}], (hz, (tx, Unit{})), {==})) : {Nt.Nat.fits(two) == True{} : Bool}}
  +fit = {(c, (Ac.sh.fits(tt, sh), (et, (f3, i0)))) : Me0.Fits(tt, n, two, b, end)}
  +st = {L.lin([n, end, q, b, xx, x0, Ad2.Most(max)], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.C{2n}, L.V{2n}}, [L.F{L.P{L.V{6n}, L.P{L.V{6n}, L.C{8n}}}, L.P{L.C{3n}, L.V{2n}}}, L.F{L.V{1n}, L.V{6n}}, L.F{L.V{1n}, L.V{6n}}, L.F{L.P{L.P{L.C{3n}, L.V{4n}}, L.V{3n}}, L.V{1n}}, L.F{L.P{L.V{5n}, L.V{5n}}, L.V{4n}}, L.F{L.V{0n}, L.V{5n}}], (steps, (mo, (mo, (hz, (nt, (nx, Unit{})))))), {==}) : Sp.Le(2n+Nat.add(n, end), 2n+q)}
  +ha = {L.lin([x0, b, end, xx], L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{3n}}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{0n}, L.V{0n}}, L.V{3n}}], (hz, (nt, Unit{})), {==}) : Sp.Le(Nat.add(x0, a), end)}
  +m = Ase.Size(tt, two)
  +top = Nat.add(m, b)
  +one = {L.lin([x0, b, xx], L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.P{L.P{L.C{3n}, L.V{2n}}, L.V{1n}}, [L.F{L.P{L.V{0n}, L.V{0n}}, L.V{2n}}], (nt, Unit{}), {==}) : Sp.Le(Nat.add(x0, 3n+b), top)}
  +both = {L.lin([x0, b, xx], L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}}, L.P{L.P{L.C{3n}, L.V{2n}}, L.V{1n}}, [L.F{L.P{L.V{0n}, L.V{0n}}, L.V{2n}}], (nt, Unit{}), {==}) : Sp.Le(Nat.add(x0, a), top)}
  +l = Me0.Lb(x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, [Nt.Wd.num{b}])
  +z = Me0.Z(k, tt, s1, ea1, tt, s2, ea2)
  j.gp(own9, Me0.Body.if(), 2n+q, l, t, fs, ds, max, s, x, y, 1n+k, z, mv,
    join.next(own9, q, tt, b1, b2, x2, k, a2, s1, ea1, s2, uy, ea2, ds, max, t, fs, fa, found, r => D0.Does(own9, Me0.Body.if(), 2n+q, l, t, fs, r), Af0.All.run(own9, 2n+q, x, 0n, n, 3n+b, tt, b1, t, fs), f, flat, b, place, one, both, Me0.join.fresh(tt, k, s1, ea1, s2, ea2, sh, deep, l1, f1, l2, f2), Ad2.cut.fine(r, n, s1, ea1, f1, l1), c, hi, from2, l2, (ha, st),
      Af0.all.run(own9, 2n+q, n, top, a1, s1, k, ux, 0n, n, 3n+b, tt, b1, x1, ds, ea1, max, t, f, fs, fa, hf, c, flat, from1, Af.place.free(ds, Nt.Flat.ws(f), m, b, 3n+b, top, L.le.up(1n, 2n+b), K.le.refl(top), place), K.add.zero(n), one, hi, l1, st),
      +u => +u2 => +w => e1 => e2 => i => body.yes(own9, 2n+q, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, b, two, 3n+b, a, t, u, u2, fs, w,
        one.args(own9, t, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, b, two, end, fit, i0), e1, other.args(own9, u, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, b, two, end, fit, ij), e2, last.args(own9, u2, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, b, two, et, f3, fb), i)))

def join.case(+own9: Ow.Own, q: Nat, +tt: A.Sh, +b1: Nat, +b2: Nat, +x1: A.Blk, +x2: A.Blk, +a1: Nat, +m1: Nat, +a2: Nat, +m2: Nat, +n2: Nat, +k: Nat, +s1: Nat, +ux: Bool, +ea1: List<&2, A.Row()>, +s2: Nat, +uy: Bool, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +t: Nt.State, +fs: List<&2, Nt.Fun>, +fa: Af.All.found(fs), +found: Ase.Seal.found(fs), +f: Nt.Wd,
  +hf: {Nt.State.flat(t) == f : Nt.Wd}, +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(f, ds, max), +b: Nat, +place: Af.Place(ds, Nt.Flat.ws(f), Ase.Size(tt, Nt.Flat.size(1n+k)), b), +deep: Sp.Le(1n+k, Nt.Flat.depth()), +hi: Sp.Le(Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b), A.Flat.end(f)), +steps: Sp.Le(Ac.Steps(max), 2n+q),
  +o1: Me0.Side(ds, k, tt, b1, x1, a1, s1, ea1), +o2: Me0.Side(ds, k, tt, b2, x2, a2, s2, ea2), +mv: As.Moves(s, t)) ->
  J(own9, Me0.Body.if(), 1n+q, Me0.Lb(Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, a1, tt, b1, m1, Nt.Flat.size(k), a2, tt, b2, m2, n2, [Nt.Wd.num{b}]), t, fs, ds, max, s, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, 1n+k, Me0.Z(k, tt, s1, ea1, tt, s2, ea2)):
  match q:
    case 0n:
      K.ff(J(own9, Me0.Body.if(), 1n, Me0.Lb(Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, a1, tt, b1, m1, Nt.Flat.size(k), a2, tt, b2, m2, n2, [Nt.Wd.num{b}]), t, fs, ds, max, s, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, 1n+k, Me0.Z(k, tt, s1, ea1, tt, s2, ea2)), L.lin([Ad2.Most(max)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}, L.C{2n}}], (steps, Unit{}), {==}))
    case 1n+p:
      join.some(own9, p, tt, b1, b2, x1, x2, a1, m1, a2, m2, n2, k, s1, ux, ea1, s2, uy, ea2, ds, max, s, t, fs, fa, found, f, hf, hm, flat, b, place, deep, hi, steps, o1, o2, mv)

def body.j(+own9: Ow.Own, +q: Nat, +tt: A.Sh, +b1: Nat, +b2: Nat, +x1: A.Blk, +x2: A.Blk, +a1: Nat, +m1: Nat, +a2: Nat, +m2: Nat, +n2: Nat, +k: Nat, +s1: Nat, +ux: Bool, +ea1: List<&2, A.Row()>, +s2: Nat, +uy: Bool, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +fa: Af.All.found(fs), +found: Ase.Seal.found(fs),
  +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +deep: Sp.Le(1n+k, Nt.Flat.depth()), +steps: Sp.Le(Ac.Steps(max), 2n+q), +one: Sp.Le(1n, A.Sh.r(tt)), +fr: {Nt.Nat.fits(A.Sh.r(tt)) == True{} : Bool}, +fits: {Nt.Nat.fits(A.Block.size(A.Sh.r(tt), Nt.Flat.size(1n+k))) == True{} : Bool}, +o1: Me0.Side(ds, k, tt, b1, x1, a1, s1, ea1), +o2: Me0.Side(ds, k, tt, b2, x2, a2, s2, ea2),
  +sp: Space(own9, s, Me0.Node(), [Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}]), h: Arg.Roomed(ds, max, A.Block.size(A.Sh.r(tt), Nt.Flat.size(1n+k)), s, Arg0.Room.run(own9, 1n+q, A.Block.size(A.Sh.r(tt), Nt.Flat.size(1n+k)), s, fs))) ->
  J(own9, Me0.Body(), 1n+q, Me0.Lb(Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, a1, tt, b1, m1, Nt.Flat.size(k), a2, tt, b2, m2, n2, Nil{}), s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, 1n+k, Me0.Z(k, tt, s1, ea1, tt, s2, ea2)):
  match h:
    case Tuple{+w, Tuple{+t, Tuple{ra, Tuple{+mv, Tuple{is0, Inl{+e}}}}}}:
      +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
      +y = {Nt.Wd.arr{a2, s2, k, uy} : Nt.Wd}
      +n = Nt.Flat.size(k)
      +two = Nt.Flat.size(1n+k)
      +z = A.Block.size(A.Sh.r(tt), two)
      +zt = Me0.Z(k, tt, s1, ea1, tt, s2, ea2)
      +et = {Equal.sym(Nat, two, Nat.add(n, n), At.double.add(n)) : {Nat.add(n, n) == two : Nat}}
      +r1 = {(%e : {Arg0.Room.run(own9, 1n+q, z, s, fs) == Nt.Res.ret{_, t} : Nt.Res}; ra) : {Arg0.Room.run(own9, 1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}}
      +o = {[Nt.Wd.adr{a1}, A.Sh.wd(tt, b1), Nt.Wd.num{m1}, Nt.Wd.num{n}, Nt.Wd.adr{a2}, A.Sh.wd(tt, b2), Nt.Wd.num{m2}, Nt.Wd.num{n2}, Nt.Wd.none{}] : List<&2, Nt.Wd>}
      j.map(own9, Rt.Ins.node(11n), Me0.Body(), 1n+q, Con{x, Con{y, o}}, Me0.Lb(x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, Nil{}), t, s, fs, ds, max, s, x, y, 1n+k, zt, node.j(own9, 11n, 1n+q, o, t, fs, ds, max, s, x, y, 1n+k, zt, mv, is0, +v => {==}, sp),
        +r => g => body.does(own9, 1n+q, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, z, Nt.Wd.none{}, s, t, fs, r, room.args(own9, s, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, two, et, one, fr, fits), r1, body.no(own9, 1n+q, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, t, fs, r, g)))
    case Tuple{+w, Tuple{+t, Tuple{ra, Tuple{+mv, Tuple{is0, Inr{Tuple{+b, Tuple{+e, Tuple{place, le0}}}}}}}}}:
      +le = {le0 : Sp.Le(Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b), A.Flat.end(Nt.State.flat(t)))}
      +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
      +y = {Nt.Wd.arr{a2, s2, k, uy} : Nt.Wd}
      +n = Nt.Flat.size(k)
      +two = Nt.Flat.size(1n+k)
      +z = A.Block.size(A.Sh.r(tt), two)
      +et = {Equal.sym(Nat, two, Nat.add(n, n), At.double.add(n)) : {Nat.add(n, n) == two : Nat}}
      +r1 = {(%e : {Arg0.Room.run(own9, 1n+q, z, s, fs) == Nt.Res.ret{_, t} : Nt.Res}; ra) : {Arg0.Room.run(own9, 1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.num{b}, t} : Nt.Res}}
      j.map(own9, Me0.Body.if(), Me0.Body(), 1n+q, Me0.Lb(x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, [Nt.Wd.num{b}]), Me0.Lb(x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, Nil{}), t, s, fs, ds, max, s, x, y, 1n+k, Me0.Z(k, tt, s1, ea1, tt, s2, ea2),
        join.case(own9, q, tt, b1, b2, x1, x2, a1, m1, a2, m2, n2, k, s1, ux, ea1, s2, uy, ea2, ds, max, s, t, fs, fa, found, Nt.State.flat(t), {==}, hm, is0, b, place, deep, le, steps, o1, o2, mv),
        +r => g => body.does(own9, 1n+q, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, z, Nt.Wd.num{b}, s, t, fs, r, room.args(own9, s, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, two, et, one, fr, fits), r1, g))

def Join.run(+own9: Ow.Own, +k: Nat, +x: Nt.Wd, +y: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.array.join()}, [x, y], s, fs)

def join.head(+own9: Ow.Own, +q: Nat, +x: Nt.Wd, +y: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.join()}) == Some{Rt.Fun.array.join()} : Maybe<&2, Nt.Fun>}, h: D0.Does(own9, Me0.Join.first(), q, [x, y], s, fs, r)) -> {Join.run(own9, 1n+q, x, y, s, fs) == r : Nt.Res}:
  D0.fun.run(own9, Rt.Fun.array.join(), q, [x, y], s, fs, r, found, {==}, h, {==})

def Start(+own9: Ow.Own, +q: Nat, +k: Nat, +x: Nt.Wd, +y: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(Sp.And(Arg.Room.found(fs), Sp.And(Af.All.found(fs), Ase.Seal.found(fs))), Sp.And(Sp.Le(max, U32.to_nat(Sp.Pages.most())), Sp.And({Sp.State.max(s) == max : Nat}, Sp.And(A.Flat.is(Nt.State.flat(s), ds, max),
    Sp.And(Sp.Le(1n+k, Nt.Flat.depth()), Sp.And(Sp.Le(Ac.Steps(max), 2n+q), Space(own9, s, Me0.Node(), [x, y])))))))

def body.start(+own9: Ow.Own, +q: Nat, +tt: A.Sh, +b1: Nat, +b2: Nat, +x1: A.Blk, +x2: A.Blk, +a1: Nat, +m1: Nat, +a2: Nat, +m2: Nat, +n2: Nat, +k: Nat, +s1: Nat, +ux: Bool, +ea1: List<&2, A.Row()>, +s2: Nat, +uy: Bool, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o1: Me0.Side(ds, k, tt, b1, x1, a1, s1, ea1), +o2: Me0.Side(ds, k, tt, b2, x2, a2, s2, ea2), +sh: A.Sh.fine(tt), h: Start(own9, q, k, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, ds, max, s, fs)) ->
  J(own9, Me0.Body(), 1n+q, Me0.Lb(Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, a1, tt, b1, m1, Nt.Flat.size(k), a2, tt, b2, m2, n2, Nil{}), s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, 1n+k, Me0.Z(k, tt, s1, ea1, tt, s2, ea2)):
  ((fr, (fa, fe)), (+hm, (hx, (+flat, (+deep, (+steps, sp)))))) = h
  +f = Nt.State.flat(s)
  +z = A.Block.size(A.Sh.r(tt), Nt.Flat.size(1n+k))
  +ask = Ad2.ask(tt, 1n+k, sh, deep)
  body.j(own9, q, tt, b1, b2, x1, x2, a1, m1, a2, m2, n2, k, s1, ux, ea1, s2, uy, ea2, ds, max, s, fs, fa, fe, hm, deep, steps, L.fst(Sp.Le(1n, A.Sh.r(tt)), Sp.Le(A.Sh.r(tt), 8n), Ad2.sh.most(tt, sh)), Ac.sh.fits(tt, sh), Ft.asked(z, A.Flat.end(f), As.flat.cap(f, ds, max, hm, flat), ask), o1, o2, sp,
    Arg0.room.run(own9, 1n+q, z, ds, max, fs, fr, hm, ask, s, f, {==}, hx, flat, Ac.room.steps(q, ds, max, f, flat, steps)))

def third.j(+own9: Ow.Own, +q: Nat, +t: A.Sh, +u: A.Sh, +b1: Nat, +b2: Nat, +x1: A.Blk, +x2: A.Blk, +a1: Nat, +m1: Nat, +a2: Nat, +m2: Nat, +n2: Nat, +k: Nat, +s1: Nat, +ux: Bool, +ea1: List<&2, A.Row()>, +s2: Nat, +uy: Bool, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o1: Me0.Side(ds, k, t, b1, x1, a1, s1, ea1), +o2: Me0.Side(ds, k, u, b2, x2, a2, s2, ea2),
  +flat: A.Flat.is(Nt.State.flat(s), ds, max), +sp: Space(own9, s, Me0.Node(), [Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}]), +h: Start(own9, q, k, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, ds, max, s, fs)) ->
  J(own9, Me0.Join.third(), 1n+q, Me0.Lb(Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, a1, t, b1, m1, Nt.Flat.size(k), a2, u, b2, m2, n2, Nil{}), s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, 1n+k, Me0.Z(k, t, s1, ea1, u, s2, ea2)):
  +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, k, uy} : Nt.Wd}
  +n = Nt.Flat.size(k)
  +l = Me0.Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, Nil{})
  +z = Me0.Z(k, t, s1, ea1, u, s2, ea2)
  +sh = {Me0.side.fine(ds, k, t, b1, x1, a1, s1, ea1, o1) : A.Sh.fine(t)}
  Ali0.alike.run(own9, J(own9, Me0.Join.third(), 1n+q, l, s, fs, ds, max, s, x, y, 1n+k, z), 3n, 7n, t, b1, False{}, u, b2, False{}, Me0.Body(), Rt.Ins.node(10n), 1n+q, l, s, fs, {==}, {==}, Ac.sh.fits(t, sh), Ac.sh.fits(u, Me0.side.fine(ds, k, u, b2, x2, a2, s2, ea2, o2)),
    +e => goes => j.map(own9, Me0.Body(), Me0.Join.third(), 1n+q, l, l, s, s, fs, ds, max, s, x, y, 1n+k, z,
      (%e : J(own9, Me0.Body(), 1n+q, Me0.Lb(x, y, a1, t, b1, m1, n, a2, _, b2, m2, n2, Nil{}), s, fs, ds, max, s, x, y, 1n+k, Me0.Z(k, t, s1, ea1, _, s2, ea2)); body.start(own9, q, t, b1, b2, x1, x2, a1, m1, a2, m2, n2, k, s1, ux, ea1, s2, uy, ea2, ds, max, s, fs, o1, Me0.side.sh(ds, k, t, u, b2, x2, a2, s2, ea2, e, o2), sh, h)), goes),
    goes => j.map(own9, Rt.Ins.node(10n), Me0.Join.third(), 1n+q, l, l, s, s, fs, ds, max, s, x, y, 1n+k, z,
      node.j(own9, 10n, 1n+q, [Nt.Wd.adr{a1}, A.Sh.wd(t, b1), Nt.Wd.num{m1}, Nt.Wd.num{n}, Nt.Wd.adr{a2}, A.Sh.wd(u, b2), Nt.Wd.num{m2}, Nt.Wd.num{n2}], s, fs, ds, max, s, x, y, 1n+k, z, As.moves.refl(s), flat, +v => {==}, sp), goes))

def second.j(+own9: Ow.Own, +q: Nat, +t: A.Sh, +u: A.Sh, +b1: Nat, +b2: Nat, +x1: A.Blk, +x2: A.Blk, +a1: Nat, +m1: Nat, +a2: Nat, +k: Nat, +s1: Nat, +ux: Bool, +ea1: List<&2, A.Row()>, +s2: Nat, +uy: Bool, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o1: Me0.Side(ds, k, t, b1, x1, a1, s1, ea1), +o2: Me0.Side(ds, k, u, b2, x2, a2, s2, ea2),
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +dk: Sp.Le(k, Nt.Flat.depth()), +flat: A.Flat.is(Nt.State.flat(s), ds, max), +sp: Space(own9, s, Me0.Node(), [Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}]), +kn: Start(own9, q, k, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, ds, max, s, fs), +h: Hp.Ex(Nat, m => Hp.Ex(Nat, n => Me0.Spot(Nt.State.flat(s), a2, u, b2, m, n)))) ->
  J(own9, Me0.Join.second(), 1n+q, [Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, Nt.Wd.adr{a1}, A.Sh.wd(t, b1), Nt.Wd.num{m1}, Nt.Wd.num{Nt.Flat.size(k)}], s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, 1n+k, Me0.Z(k, t, s1, ea1, u, s2, ea2)):
  (+m, (+n2, +spt)) = h
  +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, k, uy} : Nt.Wd}
  +n = Nt.Flat.size(k)
  +z = Me0.Z(k, t, s1, ea1, u, s2, ea2)
  +l6 = {[x, y, Nt.Wd.adr{a1}, A.Sh.wd(t, b1), Nt.Wd.num{m1}, Nt.Wd.num{n}] : List<&2, Nt.Wd>}
  whole.j(own9, 1n, 6n, Me0.Join.third(), Rt.Ins.node(10n), 1n+q, l6, u, b2, m, n2, a2, s2, k, uy, s, Nt.State.flat(s), fs, ds, max, x, y, 1n+k, z, {==}, c, dk, spt, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
    e => third.j(own9, q, t, u, b1, b2, x1, x2, a1, m1, a2, m, n2, k, s1, ux, ea1, s2, uy, ea2, ds, max, s, fs, o1, o2, flat, sp, kn),
    node.j(own9, 10n, 1n+q, [Nt.Wd.adr{a1}, A.Sh.wd(t, b1), Nt.Wd.num{m1}, Nt.Wd.num{n}, Nt.Wd.adr{a2}, A.Sh.wd(u, b2), Nt.Wd.num{m}, Nt.Wd.num{n2}], s, fs, ds, max, s, x, y, 1n+k, z, As.moves.refl(s), flat, +v => {==}, sp))

def first.j(+own9: Ow.Own, +q: Nat, +t: A.Sh, +u: A.Sh, +b1: Nat, +b2: Nat, +x1: A.Blk, +x2: A.Blk, +a1: Nat, +a2: Nat, +k: Nat, +s1: Nat, +ux: Bool, +ea1: List<&2, A.Row()>, +s2: Nat, +uy: Bool, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o1: Me0.Side(ds, k, t, b1, x1, a1, s1, ea1), +o2: Me0.Side(ds, k, u, b2, x2, a2, s2, ea2),
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +dk: Sp.Le(k, Nt.Flat.depth()), +flat: A.Flat.is(Nt.State.flat(s), ds, max), +sp: Space(own9, s, Me0.Node(), [Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}]), +kn: Start(own9, q, k, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, ds, max, s, fs), +h: Hp.Ex(Nat, m => Hp.Ex(Nat, n => Me0.Spot(Nt.State.flat(s), a1, t, b1, m, n)))) ->
  J(own9, Me0.Join.first(), 1n+q, [Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}], s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, 1n+k, Me0.Z(k, t, s1, ea1, u, s2, ea2)):
  (+m, (+n1, +spt)) = h
  +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, k, uy} : Nt.Wd}
  +z = Me0.Z(k, t, s1, ea1, u, s2, ea2)
  whole.j(own9, 0n, 2n, Me0.Join.second(), Rt.Ins.node(6n), 1n+q, [x, y], t, b1, m, n1, a1, s1, k, ux, s, Nt.State.flat(s), fs, ds, max, x, y, 1n+k, z, {==}, c, dk, spt, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
    e => %Equal.sym(Nat, n1, Nt.Flat.size(k), e) : J(own9, Me0.Join.second(), 1n+q, [x, y, Nt.Wd.adr{a1}, A.Sh.wd(t, b1), Nt.Wd.num{m}, Nt.Wd.num{_}], s, fs, ds, max, s, x, y, 1n+k, z);
      second.j(own9, q, t, u, b1, b2, x1, x2, a1, m, a2, k, s1, ux, ea1, s2, uy, ea2, ds, max, s, fs, o1, o2, c, dk, flat, sp, kn, Me0.spot(Nt.State.flat(s), ds, max, a2, u, ea2, b2, x2, c, flat, Me0.side.from(ds, k, u, b2, x2, a2, s2, ea2, o2))),
    node.j(own9, 6n, 1n+q, [Nt.Wd.adr{a1}, A.Sh.wd(t, b1), Nt.Wd.num{m}, Nt.Wd.num{n1}], s, fs, ds, max, s, x, y, 1n+k, z, As.moves.refl(s), flat, +v => {==}, sp))

def join.of(+own9: Ow.Own, +q: Nat, +x: Nt.Wd, +y: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree, found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.join()}) == Some{Rt.Fun.array.join()} : Maybe<&2, Nt.Fun>}, h: J(own9, Me0.Join.first(), 1n+q, [x, y], s, fs, ds, max, s, x, y, k, z)) -> Joins(own9, ds, max, s, Join.run(own9, 2n+q, x, y, s, fs), x, y, k, z):
  (+r, (d, j)) = h
  %Equal.sym(Nt.Res, Join.run(own9, 2n+q, x, y, s, fs), r, join.head(own9, 1n+q, x, y, s, fs, r, found, d)) : Joins(own9, ds, max, s, _, x, y, k, z)
  j

def join.go(+own9: Ow.Own, +q: Nat, +a1: Nat, +a2: Nat, +k: Nat, +s1: Nat, +ux: Bool, +t: A.Sh, +ea1: List<&2, A.Row()>, +s2: Nat, +uy: Bool, +u: A.Sh, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +kn: Start(own9, q, k, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, ds, max, s, fs), +h: Start(own9, q, k, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, ds, max, s, fs),
  +d1: Hp.Ex(Nat, b => Hp.Ex(A.Blk, x => Me0.Side(ds, k, t, b, x, a1, s1, ea1))), +d2: Hp.Ex(Nat, b => Hp.Ex(A.Blk, x => Me0.Side(ds, k, u, b, x, a2, s2, ea2)))) ->
  J(own9, Me0.Join.first(), 1n+q, [Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}], s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, 1n+k, Me0.Z(k, t, s1, ea1, u, s2, ea2)):
  (_, (+hm, (_, (+flat, (+deep, (_, +sp)))))) = h
  (+b1, (+x1, +o1)) = d1
  (+b2, (+x2, +o2)) = d2
  +f = Nt.State.flat(s)
  +c = As.flat.cap(f, ds, max, hm, flat)
  first.j(own9, q, t, u, b1, b2, x1, x2, a1, a2, k, s1, ux, ea1, s2, uy, ea2, ds, max, s, fs, o1, o2, c, K.le.trans(k, 1n+k, Nt.Flat.depth(), L.le.up(1n, k), deep), flat, sp, kn, Me0.spot(f, ds, max, a1, t, ea1, b1, x1, c, flat, Me0.side.from(ds, k, t, b1, x1, a1, s1, ea1, o1)))

def start.flat(+own9: Ow.Own, +q: Nat, +k: Nat, +x: Nt.Wd, +y: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Start(own9, q, k, x, y, ds, max, s, fs)) -> A.Flat.is(Nt.State.flat(s), ds, max):
  (_, (_, (_, (a, _)))) = h
  a

def join.run(+own9: Ow.Own, +q: Nat, +a1: Nat, +a2: Nat, +k: Nat, +s1: Nat, +ux: Bool, +t: A.Sh, +ea1: List<&2, A.Row()>, +s2: Nat, +uy: Bool, +u: A.Sh, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.join()}) == Some{Rt.Fun.array.join()} : Maybe<&2, Nt.Fun>},
  +kn: Start(own9, q, k, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, ds, max, s, fs), +hv: Me0.Halves(ds, k, a1, s1, t, ea1, a2, s2, u, ea2)) -> Joins(own9, ds, max, s, Join.run(own9, 2n+q, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, s, fs), Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, 1n+k, Me0.Z(k, t, s1, ea1, u, s2, ea2)):
  ((+sees1, +l1), (+sees2, +l2)) = hv
  +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, k, uy} : Nt.Wd}
  +f = Nt.State.flat(s)
  +flat = {start.flat(own9, q, k, x, y, ds, max, s, fs, kn) : A.Flat.is(f, ds, max)}
  join.of(own9, q, x, y, s, fs, ds, max, 1n+k, Me0.Z(k, t, s1, ea1, u, s2, ea2), found, join.go(own9, q, a1, a2, k, s1, ux, t, ea1, s2, uy, u, ea2, ds, max, s, fs, kn, kn, Me0.side.of(f, ds, max, k, t, a1, s1, ea1, flat, sees1, l1), Me0.side.of(f, ds, max, k, u, a2, s2, ea2, flat, sees2, l2)))
