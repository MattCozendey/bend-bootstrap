# arrays: Rt.array.join and Rt.node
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

import ./arr_copy.bend as Ac
import ./arr_new.bend as Aw

import ./arr_set.bend as As2

# A new node
# ----------

# the state has room for the cell t of the words ws
def Space(s: Nt.State, +t: Nt.Cell, +ws: List<&2, Nt.Wd>) -> Data:
  match s:
    case Nt.State{_, +gs, +pages, _, _}:
      +n = List.length(&2, Nt.Wd, ws)
      Hp.Ex(Nat, h => Hp.Ex(List<&2, Nt.Wd>, rest => Sp.And({gs == Con{Nt.Wd.adr{h}, rest} : List<&2, Nt.Wd>},
        {Nat.is_lt(Nt.Flat.at(), h) && Nat.is_le(Nat.add(n, h), Nat.mul(pages, Nt.Page.words())) && Nt.Cell.fits(t, n, ws) == True{} : Bool})))

def cell.go(-b: Bool, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +h: Nat, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, e: {b == True{} : Bool}) ->
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => {Nt.State.cell.if(b, t, ws, h, m, gs, pages, max, oks) == Nt.Made{w, u} : Nt.Made})):
  (Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), h}, (Nt.State{Nt.Mem.put(ws, m, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, ws), h)}, gs}, pages, max, oks},
    (%Equal.sym(Bool, b, True{}, e) : {Nt.State.cell.if(_, t, ws, h, m, gs, pages, max, oks) == Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), h}, Nt.State{Nt.Mem.put(ws, m, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, ws), h)}, gs}, pages, max, oks}} : Nt.Made}; {==})))

def cell.made(s: Nt.State, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, h: Space(s, t, ws)) -> Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => {Nt.State.cell(s, t, ws) == Nt.Made{w, u} : Nt.Made})):
  match s h:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{+a, Tuple{+rest, Tuple{+e, ok}}}:
      +n = List.length(&2, Nt.Wd, ws)
      %Equal.sym(List<&2, Nt.Wd>, gs, Con{Nt.Wd.adr{a}, rest}, e) : Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => {Nt.State.cell(Nt.State{m, _, pages, max, oks}, t, ws) == Nt.Made{w, u} : Nt.Made}))
      cell.go(Nat.is_lt(Nt.Flat.at(), a) && Nat.is_le(Nat.add(n, a), Nat.mul(pages, Nt.Page.words())) && Nt.Cell.fits(t, n, ws), t, ws, a, m, rest, pages, max, oks, ok)

def moves.space(s: Nt.State, u: Nt.State, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, mv: As.Moves(s, u), h: Space(s, t, ws)) -> Space(u, t, ws):
  match s u mv:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+n, +hs, +pages2, +max2, +ans} Tuple{_, Tuple{+eg, Tuple{+ep, _}}}:
      %Equal.sym(List<&2, Nt.Wd>, hs, gs, eg) : Space(Nt.State{n, _, pages2, max2, ans}, t, ws)
      %Equal.sym(Nat, pages2, pages, ep) : Space(Nt.State{n, gs, _, max2, ans}, t, ws)
      h

def Node() -> Nt.Cell:
  Nt.Cell.ctor{Sl.Name.node(), 2n}

# r is a new cell of x and y in the state t
def Noded(+t: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => Sp.And({Nt.State.cell(t, Node(), [x, y]) == Nt.Made{w, u} : Nt.Made}, {r == Nt.Res.ret{w, u} : Nt.Res})))

# Results of a code
# -----------------

# LAW: what a join gives: a cell of both halves, or a flat array
def Joins(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree) -> Data:
  Sp.Alt(Hp.Ex(Nt.State, t => Sp.And(As.Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), ds, max), Noded(t, x, y, r)))), Ad2.Gives(ds, max, s, r, k, z))

# the code c gives such a result from the state t, which came from s
def J(+c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree) -> Data:
  Hp.Ex(Nt.Res, r => Sp.And(D.Does(c, q, ls, t, fs, r), Joins(ds, max, s, r, x, y, k, z)))

def j.map(+c: Nt.Ins, +d: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +l2: List<&2, Nt.Wd>, +t: Nt.State, +t2: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree, h: J(c, q, ls, t, fs, ds, max, s, x, y, k, z),
  g: @+r: Nt.Res -> D.Does(c, q, ls, t, fs, r) -> D.Does(d, q, l2, t2, fs, r)) -> J(d, q, l2, t2, fs, ds, max, s, x, y, k, z):
  (+r, (e, rest)) = h
  (r, (g(r, e), rest))

# a new node
def node.go(+i: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree, mv: As.Moves(s, t), flat: A.Flat.is(Nt.State.flat(t), ds, max),
  es: {Nt.State.exps(t, [Rt.L(0n), Rt.L(1n)], ls) == Some{[x, y]} : Maybe<&2, List<&2, Nt.Wd>>}, at: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), i) == Some{w} : Maybe<&2, Nt.Wd>},
  h: Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => {Nt.State.cell(t, Node(), [x, y]) == Nt.Made{w, u} : Nt.Made}))) -> J(Rt.Ins.node(i), q, ls, t, fs, ds, max, s, x, y, k, z):
  (+w, (+u, e0)) = h
  +e = {e0 : {Nt.State.cell(t, Node(), [x, y]) == Nt.Made{w, u} : Nt.Made}}
  (Nt.Res.ret{w, u}, (([x, y], (w, (u, (es, (e, (w, (Ar.loc(u, i, Nt.Wds.snoc(ls, w), w, at(w)), {==}))))))), Inl{(t, (mv, (flat, (w, (u, (e, {==}))))))}))

def two.args(t: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Nt.State.exps(t, [Rt.L(0n), Rt.L(1n)], Con{x, Con{y, ls}}) == Some{[x, y]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      {==}

def node.j(+i: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree, +mv: As.Moves(s, t), flat: A.Flat.is(Nt.State.flat(t), ds, max), at: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(Con{x, Con{y, ls}}, w), i) == Some{w} : Maybe<&2, Nt.Wd>},
  sp: Space(s, Node(), [x, y])) -> J(Rt.Ins.node(i), q, Con{x, Con{y, ls}}, t, fs, ds, max, s, x, y, k, z):
  node.go(i, q, Con{x, Con{y, ls}}, t, fs, ds, max, s, x, y, k, z, mv, flat, two.args(t, x, y, ls), at, cell.made(t, Node(), [x, y], moves.space(s, t, Node(), [x, y], mv, sp)))

# What the block of an array says
# -------------------------------

def Spot(+f: Nt.Wd, +a: Nat, +b: Nat, +t: Nat, +n: Nat) -> Data:
  Sp.And(Ao.In(f, a), Sp.And(A.Is(Nt.Flat.ws(f), a, Nt.Wd.num{b}), Sp.And(Ao.In(f, 1n+b), Sp.And(A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{t}), Sp.And(A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{n}), {Nt.Nat.fits(t) == True{} : Bool})))))

def spot.block(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +ea: List<&2, A.El>, +b: Nat, x: A.Blk, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +flat: A.Flat.is(f, ds, max), +at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, +in: Ao.In(f, a), g: Ag.Block.is(x, b, Nt.Flat.ws(f), A.Dir.end(ds))) ->
  Hp.Ex(Nat, t => Hp.Ex(Nat, n => Spot(f, a, b, t, n))):
  match x g:
    case A.Blk{+j, +es, +us} Tuple{Tuple{Tuple{Tuple{_, Tuple{_, few}}, _}, Tuple{top, Tuple{size, Tuple{_, olds}}}}, Tuple{_, hi0}}:
      +n = Nt.Flat.size(j)
      +p = A.Block.first(n, b)
      +u = As2.Ver(j, b, us)
      +end = A.Flat.end(f)
      +hi = {K.le.trans(Nat.add(A.Block.size(n), b), A.Dir.end(ds), end, hi0, As2.flat.end(f, ds, max, flat)) : Sp.Le(Nat.add(A.Block.size(n), b), end)}
      +hz = {hi : Sp.Le(Nat.add(5n+Nat.mul(5n, n), b), end)}
      +hu = {K.le.trans(3n+u, Nat.add(A.Block.size(n), b), end, Am.olds.end(us, n, b, few), hi) : Sp.Le(3n+u, end)}
      (u, (n, (in, (Ag.olds.at(us, es, p, b, a, ea, Nt.Flat.ws(f), olds, at), (L.lin([b, end, n], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}), (top, (size, Ft.below(u, end, c, L.lin([u, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hu, Unit{}), {==})))))))))

def spot.fits(+f: Nt.Wd, +a: Nat, +b: Nat, +t: Nat, +n: Nat, h: Spot(f, a, b, t, n)) -> {Nt.Nat.fits(t) == True{} : Bool}:
  (_, (_, (_, (_, (_, e))))) = h
  e

def spot.go(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +ea: List<&2, A.El>, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +flat: A.Flat.is(f, ds, max), +in: Ao.In(f, a), sees: A.Dir.sees(ds, a, ea)) -> Hp.Ex(Nat, b => Hp.Ex(Nat, t => Hp.Ex(Nat, n => Spot(f, a, b, t, n)))):
  (+b, (+x, (has, at0))) = sees
  +at = {at0 : {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}}
  (b, spot.block(f, ds, max, a, ea, b, x, c, flat, at, in, Ag.dir.block(ds, Nt.Flat.ws(f), b, x, As2.flat.in(f, ds, max, flat), has)))

def spot(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +ea: List<&2, A.El>, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +flat: A.Flat.is(f, ds, max), +sees: A.Dir.sees(ds, a, ea)) -> Hp.Ex(Nat, b => Hp.Ex(Nat, t => Hp.Ex(Nat, n => Spot(f, a, b, t, n)))):
  spot.go(f, ds, max, a, ea, c, flat, As2.in.sees(f, ds, max, a, ea, flat, sees), sees)

# The two tests of an array
# -------------------------

def Same1(+h: Nt.Ins, +m: Nt.Ins) -> Nt.Ins:
  Rt.Eq(Rt.L(5n), Rt.Block.count(Rt.L(0n)), h, m)

def Tests1(+h: Nt.Ins, +m: Nt.Ins) -> Nt.Ins:
  Rt.Eq(Rt.Adr(0n, Rt.L(4n)), Rt.L(2n), Same1(h, m), m)

def same1.test(u: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +k: Nat, +a0: Nat, +s0: Nat, +deep: Sp.Le(k, Nt.Flat.depth()), +e: {x == Nt.Wd.arr{a0, s0, k} : Nt.Wd}) ->
  {Nt.State.test(u, Nt.Test.eq{}, Rt.L(5n), Rt.Block.count(Rt.L(0n)), [x, y, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}]) == Some{Nat.is_eq(n, Nt.Flat.size(k))} : Maybe<&2, Bool>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      +g = {Nt.Wd.arr{a0, s0, k} : Nt.Wd}
      %Equal.sym(Nt.Wd, x, g, e) : {Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.num{n}}, Nt.Exp.op.run(Nt.Op.num{}, Nt.Op.run(Nt.Op.count{}, _, Nt.Wd.none{}), Some{Nt.Wd.none{}})) == Some{Nat.is_eq(n, Nt.Flat.size(k))} : Maybe<&2, Bool>}
      Ao.test.at(Nt.Test.eq{}, Some{Nt.Wd.num{n}}, Nt.Exp.op.run(Nt.Op.num{}, Nt.Op.run(Nt.Op.count{}, g, Nt.Wd.none{}), Some{Nt.Wd.none{}}), Nt.Wd.num{n}, Nt.Wd.num{Nt.Flat.size(k)}, Some{Nat.is_eq(n, Nt.Flat.size(k))}, {==}, An.count(a0, s0, k, Nt.Wd.none{}, Nt.Wd.none{}, deep), {==})

def new1.test(u: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +fits: {Nt.Nat.fits(t) == True{} : Bool}) -> {Nt.State.test(u, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(4n)), Rt.L(2n), [x, y, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}]) == Some{Nat.is_eq(t, a)} : Maybe<&2, Bool>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.test.at(Nt.Test.eq{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{t}), Some{Nt.Wd.adr{a}}, Nt.Wd.adr{t}, Nt.Wd.adr{a}, Some{Nat.is_eq(t, a)}, Ao.plus(0n, t, t, K.add.zero(t), fits), {==}, {==})

def same1.j(+h: Nt.Ins, +m: Nt.Ins, +q: Nat, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +kz: Nat, +z: Sp.Tree, +a0: Nat, +s0: Nat, +deep: Sp.Le(k, Nt.Flat.depth()),
  +e: {x == Nt.Wd.arr{a0, s0, k} : Nt.Wd}, yes: {n == Nt.Flat.size(k) : Nat} -> J(h, q, [x, y, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}], s, fs, ds, max, s, x, y, kz, z), no: J(m, q, [x, y, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}], s, fs, ds, max, s, x, y, kz, z), d: Ae.Known(Nat.is_eq(n, Nt.Flat.size(k)))) ->
  J(Same1(h, m), q, [x, y, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}], s, fs, ds, max, s, x, y, kz, z):
  match d:
    case Inl{+w}:
      +l = {[x, y, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}] : List<&2, Nt.Wd>}
      j.map(h, Same1(h, m), q, l, l, s, s, fs, ds, max, s, x, y, kz, z, yes(K.eq.nat(n, Nt.Flat.size(k), w)),
        +r => g => Inl{(As2.yes(Nt.State.test(s, Nt.Test.eq{}, Rt.L(5n), Rt.Block.count(Rt.L(0n)), l), Nat.is_eq(n, Nt.Flat.size(k)), True{}, same1.test(s, x, y, a, b, t, n, k, a0, s0, deep, e), w), g)})
    case Inr{+w}:
      +l = {[x, y, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}] : List<&2, Nt.Wd>}
      j.map(m, Same1(h, m), q, l, l, s, s, fs, ds, max, s, x, y, kz, z, no,
        +r => g => Inr{(As2.yes(Nt.State.test(s, Nt.Test.eq{}, Rt.L(5n), Rt.Block.count(Rt.L(0n)), l), Nat.is_eq(n, Nt.Flat.size(k)), False{}, same1.test(s, x, y, a, b, t, n, k, a0, s0, deep, e), w), g)})

def tests1.j(+h: Nt.Ins, +m: Nt.Ins, +q: Nat, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +kz: Nat, +z: Sp.Tree, +a0: Nat, +s0: Nat, +deep: Sp.Le(k, Nt.Flat.depth()),
  +e: {x == Nt.Wd.arr{a0, s0, k} : Nt.Wd}, +fits: {Nt.Nat.fits(t) == True{} : Bool}, yes: {n == Nt.Flat.size(k) : Nat} -> J(h, q, [x, y, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}], s, fs, ds, max, s, x, y, kz, z), +no: J(m, q, [x, y, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}], s, fs, ds, max, s, x, y, kz, z), d: Ae.Known(Nat.is_eq(t, a))) ->
  J(Tests1(h, m), q, [x, y, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}], s, fs, ds, max, s, x, y, kz, z):
  match d:
    case Inl{+w}:
      +l = {[x, y, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}] : List<&2, Nt.Wd>}
      j.map(Same1(h, m), Tests1(h, m), q, l, l, s, s, fs, ds, max, s, x, y, kz, z, same1.j(h, m, q, a, b, t, n, s, fs, ds, max, x, y, k, kz, z, a0, s0, deep, e, yes, no, Ae.known(Nat.is_eq(n, Nt.Flat.size(k)))),
        +r => g => Inl{(As2.yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(4n)), Rt.L(2n), l), Nat.is_eq(t, a), True{}, new1.test(s, x, y, a, b, t, n, fits), w), g)})
    case Inr{+w}:
      +l = {[x, y, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}] : List<&2, Nt.Wd>}
      j.map(m, Tests1(h, m), q, l, l, s, s, fs, ds, max, s, x, y, kz, z, no,
        +r => g => Inr{(As2.yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(4n)), Rt.L(2n), l), Nat.is_eq(t, a), False{}, new1.test(s, x, y, a, b, t, n, fits), w), g)})

def gets1.go(+mm: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +h: Nt.Ins, +m: Nt.Ins, +q: Nat, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +s0: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +r: Nt.Res, +hf: {Nt.State.flat(Nt.State{mm, gs, pages, max, oks}) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +e: {x == Nt.Wd.arr{a, s0, k} : Nt.Wd}, sp: Spot(f, a, b, t, n), g: D.Does(Tests1(h, m), q, [x, y, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}], Nt.State{mm, gs, pages, max, oks}, fs, r)) -> D.Does(Rt.If.whole(Rt.L(0n), 2n, h, m), q, [x, y], Nt.State{mm, gs, pages, max, oks}, fs, r):
  (ia0, (ha, (ib0, (hb, (hn, ft))))) = sp
  +ia = {ia0 : Ao.In(f, a)}
  +ib = {ib0 : Ao.In(f, 1n+b)}
  +s1 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
  +end = A.Flat.end(f)
  (Nt.Wd.adr{a}, ((%Equal.sym(Nt.Wd, x, Nt.Wd.arr{a, s0, k}, e) : {Nt.Exp.op.run(Nt.Op.adr{}, Some{_}, Some{Nt.Wd.none{}}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}; O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), Ft.below(a, end, c, L.lin([a, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (ia, Unit{}), {==})))),
    (Nt.Wd.num{b}, (Ao.fetch(s1, f, Some{Nt.Wd.adr{a}}, a, Nt.Wd.num{b}, hf, {==}, ia, ha),
      (Nt.Wd.num{t}, (Ao.fetch(s1, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}), b, Nt.Wd.num{t}, hf, Ase.adr.exp(b, 0n, b, K.add.zero(b), Ft.below(b, end, c, L.lin([b, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (ib, Unit{}), {==}))), L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (ib, Unit{}), {==}), hb),
        (Nt.Wd.num{n}, (Ao.fetch(s1, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{1n}, Nt.Wd.num{b}), 1n+b, Nt.Wd.num{n}, hf, Ase.adr.exp(b, 1n, 1n+b, L.ring([b], L.P{L.V{0n}, L.C{1n}}, L.P{L.C{1n}, L.V{0n}}, {==}, {==}), Ft.below(1n+b, end, c, L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (ib, Unit{}), {==}))), ib, hn), g))))))))

def gets1.does(s: Nt.State, +h: Nt.Ins, +m: Nt.Ins, +q: Nat, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +s0: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +r: Nt.Res, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +sp: Spot(f, a, b, t, n),
  +e: {x == Nt.Wd.arr{a, s0, k} : Nt.Wd}, g: D.Does(Tests1(h, m), q, [x, y, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}], s, fs, r)) -> D.Does(Rt.If.whole(Rt.L(0n), 2n, h, m), q, [x, y], s, fs, r):
  match s:
    case Nt.State{+mm, +gs, +pages, +max, +oks}:
      gets1.go(mm, gs, pages, max, oks, h, m, q, a, b, t, n, x, y, k, s0, f, fs, r, hf, c, e, sp, g)

def Same2(+h: Nt.Ins, +m: Nt.Ins) -> Nt.Ins:
  Rt.Eq(Rt.L(9n), Rt.Block.count(Rt.L(1n)), h, m)

def Tests2(+h: Nt.Ins, +m: Nt.Ins) -> Nt.Ins:
  Rt.Eq(Rt.Adr(0n, Rt.L(8n)), Rt.L(6n), Same2(h, m), m)

def same2.test(u: Nt.State, +a1: Nat, +b1: Nat, +t1: Nat, +n1: Nat, +x: Nt.Wd, +y: Nt.Wd, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +k: Nat, +a0: Nat, +s0: Nat, +deep: Sp.Le(k, Nt.Flat.depth()), +e: {y == Nt.Wd.arr{a0, s0, k} : Nt.Wd}) ->
  {Nt.State.test(u, Nt.Test.eq{}, Rt.L(9n), Rt.Block.count(Rt.L(1n)), [x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n1}, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}]) == Some{Nat.is_eq(n, Nt.Flat.size(k))} : Maybe<&2, Bool>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      +g = {Nt.Wd.arr{a0, s0, k} : Nt.Wd}
      %Equal.sym(Nt.Wd, y, g, e) : {Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.num{n}}, Nt.Exp.op.run(Nt.Op.num{}, Nt.Op.run(Nt.Op.count{}, _, Nt.Wd.none{}), Some{Nt.Wd.none{}})) == Some{Nat.is_eq(n, Nt.Flat.size(k))} : Maybe<&2, Bool>}
      Ao.test.at(Nt.Test.eq{}, Some{Nt.Wd.num{n}}, Nt.Exp.op.run(Nt.Op.num{}, Nt.Op.run(Nt.Op.count{}, g, Nt.Wd.none{}), Some{Nt.Wd.none{}}), Nt.Wd.num{n}, Nt.Wd.num{Nt.Flat.size(k)}, Some{Nat.is_eq(n, Nt.Flat.size(k))}, {==}, An.count(a0, s0, k, Nt.Wd.none{}, Nt.Wd.none{}, deep), {==})

def new2.test(u: Nt.State, +a1: Nat, +b1: Nat, +t1: Nat, +n1: Nat, +x: Nt.Wd, +y: Nt.Wd, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +fits: {Nt.Nat.fits(t) == True{} : Bool}) -> {Nt.State.test(u, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(8n)), Rt.L(6n), [x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n1}, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}]) == Some{Nat.is_eq(t, a)} : Maybe<&2, Bool>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.test.at(Nt.Test.eq{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{t}), Some{Nt.Wd.adr{a}}, Nt.Wd.adr{t}, Nt.Wd.adr{a}, Some{Nat.is_eq(t, a)}, Ao.plus(0n, t, t, K.add.zero(t), fits), {==}, {==})

def same2.j(+h: Nt.Ins, +m: Nt.Ins, +q: Nat, +a1: Nat, +b1: Nat, +t1: Nat, +n1: Nat, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +kz: Nat, +z: Sp.Tree, +a0: Nat, +s0: Nat, +deep: Sp.Le(k, Nt.Flat.depth()),
  +e: {y == Nt.Wd.arr{a0, s0, k} : Nt.Wd}, yes: {n == Nt.Flat.size(k) : Nat} -> J(h, q, [x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n1}, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}], s, fs, ds, max, s, x, y, kz, z), no: J(m, q, [x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n1}, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}], s, fs, ds, max, s, x, y, kz, z), d: Ae.Known(Nat.is_eq(n, Nt.Flat.size(k)))) ->
  J(Same2(h, m), q, [x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n1}, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}], s, fs, ds, max, s, x, y, kz, z):
  match d:
    case Inl{+w}:
      +l = {[x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n1}, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}] : List<&2, Nt.Wd>}
      j.map(h, Same2(h, m), q, l, l, s, s, fs, ds, max, s, x, y, kz, z, yes(K.eq.nat(n, Nt.Flat.size(k), w)),
        +r => g => Inl{(As2.yes(Nt.State.test(s, Nt.Test.eq{}, Rt.L(9n), Rt.Block.count(Rt.L(1n)), l), Nat.is_eq(n, Nt.Flat.size(k)), True{}, same2.test(s, a1, b1, t1, n1, x, y, a, b, t, n, k, a0, s0, deep, e), w), g)})
    case Inr{+w}:
      +l = {[x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n1}, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}] : List<&2, Nt.Wd>}
      j.map(m, Same2(h, m), q, l, l, s, s, fs, ds, max, s, x, y, kz, z, no,
        +r => g => Inr{(As2.yes(Nt.State.test(s, Nt.Test.eq{}, Rt.L(9n), Rt.Block.count(Rt.L(1n)), l), Nat.is_eq(n, Nt.Flat.size(k)), False{}, same2.test(s, a1, b1, t1, n1, x, y, a, b, t, n, k, a0, s0, deep, e), w), g)})

def tests2.j(+h: Nt.Ins, +m: Nt.Ins, +q: Nat, +a1: Nat, +b1: Nat, +t1: Nat, +n1: Nat, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +kz: Nat, +z: Sp.Tree, +a0: Nat, +s0: Nat, +deep: Sp.Le(k, Nt.Flat.depth()),
  +e: {y == Nt.Wd.arr{a0, s0, k} : Nt.Wd}, +fits: {Nt.Nat.fits(t) == True{} : Bool}, yes: {n == Nt.Flat.size(k) : Nat} -> J(h, q, [x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n1}, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}], s, fs, ds, max, s, x, y, kz, z), +no: J(m, q, [x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n1}, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}], s, fs, ds, max, s, x, y, kz, z), d: Ae.Known(Nat.is_eq(t, a))) ->
  J(Tests2(h, m), q, [x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n1}, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}], s, fs, ds, max, s, x, y, kz, z):
  match d:
    case Inl{+w}:
      +l = {[x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n1}, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}] : List<&2, Nt.Wd>}
      j.map(Same2(h, m), Tests2(h, m), q, l, l, s, s, fs, ds, max, s, x, y, kz, z, same2.j(h, m, q, a1, b1, t1, n1, a, b, t, n, s, fs, ds, max, x, y, k, kz, z, a0, s0, deep, e, yes, no, Ae.known(Nat.is_eq(n, Nt.Flat.size(k)))),
        +r => g => Inl{(As2.yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(8n)), Rt.L(6n), l), Nat.is_eq(t, a), True{}, new2.test(s, a1, b1, t1, n1, x, y, a, b, t, n, fits), w), g)})
    case Inr{+w}:
      +l = {[x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n1}, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}] : List<&2, Nt.Wd>}
      j.map(m, Tests2(h, m), q, l, l, s, s, fs, ds, max, s, x, y, kz, z, no,
        +r => g => Inr{(As2.yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(8n)), Rt.L(6n), l), Nat.is_eq(t, a), False{}, new2.test(s, a1, b1, t1, n1, x, y, a, b, t, n, fits), w), g)})

def gets2.go(+mm: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +h: Nt.Ins, +m: Nt.Ins, +q: Nat, +a1: Nat, +b1: Nat, +t1: Nat, +n1: Nat, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +s0: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +r: Nt.Res, +hf: {Nt.State.flat(Nt.State{mm, gs, pages, max, oks}) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +e: {y == Nt.Wd.arr{a, s0, k} : Nt.Wd}, sp: Spot(f, a, b, t, n), g: D.Does(Tests2(h, m), q, [x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n1}, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}], Nt.State{mm, gs, pages, max, oks}, fs, r)) -> D.Does(Rt.If.whole(Rt.L(1n), 6n, h, m), q, [x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n1}], Nt.State{mm, gs, pages, max, oks}, fs, r):
  (ia0, (ha, (ib0, (hb, (hn, ft))))) = sp
  +ia = {ia0 : Ao.In(f, a)}
  +ib = {ib0 : Ao.In(f, 1n+b)}
  +s1 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
  +end = A.Flat.end(f)
  (Nt.Wd.adr{a}, ((%Equal.sym(Nt.Wd, y, Nt.Wd.arr{a, s0, k}, e) : {Nt.Exp.op.run(Nt.Op.adr{}, Some{_}, Some{Nt.Wd.none{}}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}; O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), Ft.below(a, end, c, L.lin([a, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (ia, Unit{}), {==})))),
    (Nt.Wd.num{b}, (Ao.fetch(s1, f, Some{Nt.Wd.adr{a}}, a, Nt.Wd.num{b}, hf, {==}, ia, ha),
      (Nt.Wd.num{t}, (Ao.fetch(s1, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}), b, Nt.Wd.num{t}, hf, Ase.adr.exp(b, 0n, b, K.add.zero(b), Ft.below(b, end, c, L.lin([b, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (ib, Unit{}), {==}))), L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (ib, Unit{}), {==}), hb),
        (Nt.Wd.num{n}, (Ao.fetch(s1, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{1n}, Nt.Wd.num{b}), 1n+b, Nt.Wd.num{n}, hf, Ase.adr.exp(b, 1n, 1n+b, L.ring([b], L.P{L.V{0n}, L.C{1n}}, L.P{L.C{1n}, L.V{0n}}, {==}, {==}), Ft.below(1n+b, end, c, L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (ib, Unit{}), {==}))), ib, hn), g))))))))

def gets2.does(s: Nt.State, +h: Nt.Ins, +m: Nt.Ins, +q: Nat, +a1: Nat, +b1: Nat, +t1: Nat, +n1: Nat, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +s0: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +r: Nt.Res, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +sp: Spot(f, a, b, t, n),
  +e: {y == Nt.Wd.arr{a, s0, k} : Nt.Wd}, g: D.Does(Tests2(h, m), q, [x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n1}, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}], s, fs, r)) -> D.Does(Rt.If.whole(Rt.L(1n), 6n, h, m), q, [x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n1}], s, fs, r):
  match s:
    case Nt.State{+mm, +gs, +pages, +max, +oks}:
      gets2.go(mm, gs, pages, max, oks, h, m, q, a1, b1, t1, n1, a, b, t, n, x, y, k, s0, f, fs, r, hf, c, e, sp, g)

# Both halves in one block
# ------------------------

def Body.rest() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.array.all(), [Rt.L(0n), Rt.N(0n), Rt.L(5n), Rt.Block.at(Rt.L(10n), Rt.N(0n)), Rt.Block.at(Rt.L(10n), Rt.Add(Rt.L(5n), Rt.L(5n)))],
    Nt.Ins.call{Rt.Rt.array.all(), [Rt.L(1n), Rt.N(0n), Rt.L(5n), Rt.Block.at(Rt.L(10n), Rt.L(5n)), Rt.Block.at(Rt.L(10n), Rt.Add(Rt.L(5n), Rt.L(5n)))], Rt.Go(Rt.Rt.array.seal(), [Rt.L(10n), Rt.Add(Rt.L(5n), Rt.L(5n))])}}

def Body.if() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(10n), Rt.Ins.node(11n), Body.rest())

def Body() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.array.room(), [Rt.Block.size(Rt.Add(Rt.L(5n), Rt.L(5n)))], Body.if()}

def at.sum(+b: Nat, +n: Nat, +two: Nat, +x: Nat, +et: {Nat.add(n, n) == two : Nat}, +e: {Ag.Place(two, b) == x : Nat}, +f: Nt.Wd, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +in: Ao.In(f, 1n+Ag.Place(two, b))) ->
  {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, Nt.Wd.num{b}), Nt.Exp.op.run(Nt.Op.mul{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{n}), Some{Nt.Wd.num{2n}})) == Some{Nt.Wd.adr{x}} : Maybe<&2, Nt.Wd>}:
  +end = A.Flat.end(f)
  %e : {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, Nt.Wd.num{b}), Nt.Exp.op.run(Nt.Op.mul{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{n}), Some{Nt.Wd.num{2n}})) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>}
  Ag.place.exp(b, two, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{n}), Ao.add(n, n, two, et, Ft.below(two, end, c, L.lin([two, end, b], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{2n}}}}}, L.V{1n}}], (in, Unit{}), {==}))), f, c, in)

def Half(+w: Nt.Wd, +n: Nat, +a: Nat, +p: Nat) -> List<&2, Nt.Wd>:
  [w, Nt.Wd.num{0n}, Nt.Wd.num{n}, Nt.Wd.adr{a}, Nt.Wd.adr{p}]

# the words of the two calls and of the last one
def half.args(+w: Nt.Wd, +n: Nat, +b: Nat, +j: Nat, +two: Nat, +p: Nat, +et: {Nat.add(n, n) == two : Nat}, +ep: {Ag.Place(two, b) == p : Nat}, +f: Nt.Wd, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +in: Ao.In(f, 1n+Ag.Place(two, b)), +ij: Ao.In(f, 1n+Ag.Place(j, b))) ->
  {Nt.Wds.cons(Some{w}, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, Nt.Wd.num{b}), Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{j}, Nt.Wd.num{2n})),
    Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, Nt.Wd.num{b}), Nt.Exp.op.run(Nt.Op.mul{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{n}), Some{Nt.Wd.num{2n}})), Some{Nil{}}))))) == Some{Half(w, n, Ag.Place(j, b), p)} : Maybe<&2, List<&2, Nt.Wd>>}:
  +x1 = {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, Nt.Wd.num{b}), Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{j}, Nt.Wd.num{2n})) : Maybe<&2, Nt.Wd>}
  +x2 = {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, Nt.Wd.num{b}), Nt.Exp.op.run(Nt.Op.mul{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{n}), Some{Nt.Wd.num{2n}})) : Maybe<&2, Nt.Wd>}
  +a = Ag.Place(j, b)
  +l2 = {[Nt.Wd.adr{p}] : List<&2, Nt.Wd>}
  +l1 = {[Nt.Wd.adr{a}, Nt.Wd.adr{p}] : List<&2, Nt.Wd>}
  +m2 = {Nt.Wds.cons(x2, Some{Nil{}}) : Maybe<&2, List<&2, Nt.Wd>>}
  +m1 = {Nt.Wds.cons(x1, m2) : Maybe<&2, List<&2, Nt.Wd>>}
  Ao.cons(Some{w}, w, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, m1)), Con{Nt.Wd.num{0n}, Con{Nt.Wd.num{n}, l1}}, {==},
    Ao.cons(Some{Nt.Wd.num{0n}}, Nt.Wd.num{0n}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, m1), Con{Nt.Wd.num{n}, l1}, {==}, Ao.cons(Some{Nt.Wd.num{n}}, Nt.Wd.num{n}, m1, l1, {==},
      Ao.cons(x1, Nt.Wd.adr{a}, m2, l2, Ac.at.exp(b, j, a, {==}, f, c, ij), Ao.cons(x2, Nt.Wd.adr{p}, Some{Nil{}}, Nil{}, at.sum(b, n, two, p, et, ep, f, c, in), {==})))))

def L10(+x: Nt.Wd, +y: Nt.Wd, +p1: Nt.Wd, +p2: Nt.Wd, +p3: Nt.Wd, +n: Nat, +o1: Nt.Wd, +o2: Nt.Wd, +o3: Nt.Wd, +o4: Nt.Wd, +more: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Con{x, Con{y, Con{p1, Con{p2, Con{p3, Con{Nt.Wd.num{n}, Con{o1, Con{o2, Con{o3, Con{o4, more}}}}}}}}}}

def one.args(t: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +p1: Nt.Wd, +p2: Nt.Wd, +p3: Nt.Wd, +n: Nat, +o1: Nt.Wd, +o2: Nt.Wd, +o3: Nt.Wd, +o4: Nt.Wd, +b: Nat, +two: Nat, +p: Nat, +et: {Nat.add(n, n) == two : Nat}, +ep: {Ag.Place(two, b) == p : Nat}, +f: Nt.Wd, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +in: Ao.In(f, 1n+Ag.Place(two, b)), +ij: Ao.In(f, 1n+Ag.Place(0n, b))) ->
  {Nt.State.exps(t, [Rt.L(0n), Rt.N(0n), Rt.L(5n), Rt.Block.at(Rt.L(10n), Rt.N(0n)), Rt.Block.at(Rt.L(10n), Rt.Add(Rt.L(5n), Rt.L(5n)))], L10(x, y, p1, p2, p3, n, o1, o2, o3, o4, [Nt.Wd.num{b}])) == Some{Half(x, n, 2n+b, p)} : Maybe<&2, List<&2, Nt.Wd>>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      half.args(x, n, b, 0n, two, p, et, ep, f, c, in, ij)

def other.args(t: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +p1: Nt.Wd, +p2: Nt.Wd, +p3: Nt.Wd, +n: Nat, +o1: Nt.Wd, +o2: Nt.Wd, +o3: Nt.Wd, +o4: Nt.Wd, +b: Nat, +two: Nat, +p: Nat, +et: {Nat.add(n, n) == two : Nat}, +ep: {Ag.Place(two, b) == p : Nat}, +f: Nt.Wd, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +in: Ao.In(f, 1n+Ag.Place(two, b)), +ij: Ao.In(f, 1n+Ag.Place(n, b))) ->
  {Nt.State.exps(t, [Rt.L(1n), Rt.N(0n), Rt.L(5n), Rt.Block.at(Rt.L(10n), Rt.L(5n)), Rt.Block.at(Rt.L(10n), Rt.Add(Rt.L(5n), Rt.L(5n)))], L10(x, y, p1, p2, p3, n, o1, o2, o3, o4, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{Half(y, n, Ag.Place(n, b), p)} : Maybe<&2, List<&2, Nt.Wd>>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      half.args(y, n, b, n, two, p, et, ep, f, c, in, ij)

def last.args(t: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +p1: Nt.Wd, +p2: Nt.Wd, +p3: Nt.Wd, +n: Nat, +o1: Nt.Wd, +o2: Nt.Wd, +o3: Nt.Wd, +o4: Nt.Wd, +b: Nat, +two: Nat, +et: {Nat.add(n, n) == two : Nat}, +fits: {Nt.Nat.fits(two) == True{} : Bool}) ->
  {Nt.State.exps(t, [Rt.L(10n), Rt.Add(Rt.L(5n), Rt.L(5n))], L10(x, y, p1, p2, p3, n, o1, o2, o3, o4, [Nt.Wd.num{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}])) == Some{[Nt.Wd.num{b}, Nt.Wd.num{two}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      +x1 = {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{n}) : Maybe<&2, Nt.Wd>}
      Ao.cons(Some{Nt.Wd.num{b}}, Nt.Wd.num{b}, Nt.Wds.cons(x1, Some{Nil{}}), [Nt.Wd.num{two}], {==}, Ao.cons(x1, Nt.Wd.num{two}, Some{Nil{}}, Nil{}, Ao.add(n, n, two, et, fits), {==}))

def room.args(t: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +p1: Nt.Wd, +p2: Nt.Wd, +p3: Nt.Wd, +n: Nat, +o1: Nt.Wd, +o2: Nt.Wd, +o3: Nt.Wd, +o4: Nt.Wd, +two: Nat, +et: {Nat.add(n, n) == two : Nat}, +fits: {Nt.Nat.fits(A.Block.size(two)) == True{} : Bool}) ->
  {Nt.State.exps(t, [Rt.Block.size(Rt.Add(Rt.L(5n), Rt.L(5n)))], L10(x, y, p1, p2, p3, n, o1, o2, o3, o4, Nil{})) == Some{[Nt.Wd.num{A.Block.size(two)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      +x1 = {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{n}) : Maybe<&2, Nt.Wd>}
      +z = {Nat.mul(5n, two) : Nat}
      +fz = {Ad2.fits.less(z, A.Block.size(two), L.le.up(5n, z), fits) : {Nt.Nat.fits(z) == True{} : Bool}}
      +x2 = {Nt.Exp.op.run(Nt.Op.mul{}, x1, Some{Nt.Wd.num{5n}}) : Maybe<&2, Nt.Wd>}
      +x3 = {Nt.Exp.op.run(Nt.Op.add{}, x2, Some{Nt.Wd.num{5n}}) : Maybe<&2, Nt.Wd>}
      +e1 = {Ao.add(n, n, two, et, Ad2.fits.less(two, z, L.lin([two], L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}, [], Unit{}, {==}), fz)) : {x1 == Some{Nt.Wd.num{two}} : Maybe<&2, Nt.Wd>}}
      Ao.cons(x3, Nt.Wd.num{A.Block.size(two)}, Some{Nil{}}, Nil{}, (%Equal.sym(Maybe<&2, Nt.Wd>, x1, Some{Nt.Wd.num{two}}, e1) : {Nt.Exp.op.run(Nt.Op.add{}, Nt.Exp.op.run(Nt.Op.mul{}, _, Some{Nt.Wd.num{5n}}), Some{Nt.Wd.num{5n}}) == Some{Nt.Wd.num{A.Block.size(two)}} : Maybe<&2, Nt.Wd>};
        Ase.size.exp(two, fz, fits)), {==})

def body.no(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +p1: Nt.Wd, +p2: Nt.Wd, +p3: Nt.Wd, +n: Nat, +o1: Nt.Wd, +o2: Nt.Wd, +o3: Nt.Wd, +o4: Nt.Wd, +t: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, h: D.Does(Rt.Ins.node(11n), q, L10(x, y, p1, p2, p3, n, o1, o2, o3, o4, [Nt.Wd.none{}]), t, fs, r)) ->
  D.Does(Body.if(), q, L10(x, y, p1, p2, p3, n, o1, o2, o3, o4, [Nt.Wd.none{}]), t, fs, r):
  Inl{(Ar.none.test(t, 10n, Nt.Wd.none{}, True{}, L10(x, y, p1, p2, p3, n, o1, o2, o3, o4, [Nt.Wd.none{}]), {==}, {==}), h)}

def body.yes(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +p1: Nt.Wd, +p2: Nt.Wd, +p3: Nt.Wd, +n: Nat, +o1: Nt.Wd, +o2: Nt.Wd, +o3: Nt.Wd, +o4: Nt.Wd, +b: Nat, +two: Nat, +a1: Nat, +a2: Nat, +p: Nat, +t: Nt.State, +u: Nt.State, +u2: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res,
  e1: {Nt.State.exps(t, [Rt.L(0n), Rt.N(0n), Rt.L(5n), Rt.Block.at(Rt.L(10n), Rt.N(0n)), Rt.Block.at(Rt.L(10n), Rt.Add(Rt.L(5n), Rt.L(5n)))], L10(x, y, p1, p2, p3, n, o1, o2, o3, o4, [Nt.Wd.num{b}])) == Some{Half(x, n, a1, p)} : Maybe<&2, List<&2, Nt.Wd>>},
  r1: {Af.All.run(q, x, 0n, n, a1, p, t, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res},
  e2: {Nt.State.exps(u, [Rt.L(1n), Rt.N(0n), Rt.L(5n), Rt.Block.at(Rt.L(10n), Rt.L(5n)), Rt.Block.at(Rt.L(10n), Rt.Add(Rt.L(5n), Rt.L(5n)))], L10(x, y, p1, p2, p3, n, o1, o2, o3, o4, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{Half(y, n, a2, p)} : Maybe<&2, List<&2, Nt.Wd>>},
  r2: {Af.All.run(q, y, 0n, n, a2, p, u, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u2} : Nt.Res},
  e3: {Nt.State.exps(u2, [Rt.L(10n), Rt.Add(Rt.L(5n), Rt.L(5n))], L10(x, y, p1, p2, p3, n, o1, o2, o3, o4, [Nt.Wd.num{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}])) == Some{[Nt.Wd.num{b}, Nt.Wd.num{two}]} : Maybe<&2, List<&2, Nt.Wd>>},
  h: {Ase.Seal.run(q, b, two, u2, fs) == r : Nt.Res}) -> D.Does(Body.if(), q, L10(x, y, p1, p2, p3, n, o1, o2, o3, o4, [Nt.Wd.num{b}]), t, fs, r):
  Inr{(Ar.none.test(t, 10n, Nt.Wd.num{b}, False{}, L10(x, y, p1, p2, p3, n, o1, o2, o3, o4, [Nt.Wd.num{b}]), {==}, {==}), (Half(x, n, a1, p), (Nt.Wd.num{0n}, (u, (e1, (r1, (Half(y, n, a2, p), (Nt.Wd.num{0n}, (u2, (e2, (r2, ([Nt.Wd.num{b}, Nt.Wd.num{two}], (e3, h)))))))))))))}

def body.does(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +p1: Nt.Wd, +p2: Nt.Wd, +p3: Nt.Wd, +n: Nat, +o1: Nt.Wd, +o2: Nt.Wd, +o3: Nt.Wd, +o4: Nt.Wd, +z: Nat, +w: Nt.Wd, +s: Nt.State, +t: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res,
  e: {Nt.State.exps(s, [Rt.Block.size(Rt.Add(Rt.L(5n), Rt.L(5n)))], L10(x, y, p1, p2, p3, n, o1, o2, o3, o4, Nil{})) == Some{[Nt.Wd.num{z}]} : Maybe<&2, List<&2, Nt.Wd>>}, room: {Ar.Room.run(q, z, s, fs) == Nt.Res.ret{w, t} : Nt.Res},
  h: D.Does(Body.if(), q, L10(x, y, p1, p2, p3, n, o1, o2, o3, o4, [w]), t, fs, r)) -> D.Does(Body(), q, L10(x, y, p1, p2, p3, n, o1, o2, o3, o4, Nil{}), s, fs, r):
  ([Nt.Wd.num{z}], (w, (t, (e, (room, h)))))

# The elements
# ------------

def in.app(xs: List<&2, A.El>, +ys: List<&2, A.El>, +ws: List<&2, Nt.Wd>, +a: Nat, h: A.Els.in(xs, ws, a), g: A.Els.in(ys, ws, Nat.add(Nat.mul(2n, A.Els.len(xs)), a))) -> A.Els.in(At.Els.app(xs, ys), ws, a):
  match xs h:
    case Nil{} _:
      g
    case Con{A.El{+w, +m}, +rest} Tuple{i, Tuple{j, more}}:
      +n = A.Els.len(rest)
      (i, (j, in.app(rest, ys, ws, 2n+a, more, (%L.ring([n, a], L.P{L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.C{0n}}}, L.V{1n}}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}, {==}, {==}) : A.Els.in(ys, ws, _); g))))

# the loop over the second half leaves the first one
def loop.two(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +t: Nt.State, +f: Nt.Wd, +g: Nt.Wd, +es: List<&2, A.El>, +fs: List<&2, A.El>, +a: Nat, +ea: {Nat.add(Nat.mul(2n, A.Els.len(es)), 2n+A.Dir.end(ds)) == a : Nat}, h: Ac.Loop(ds, max, f, g, es), l: Af.Filled(s, t, g, fs, a)) ->
  Sp.And(As.Moves(s, t), Ac.Loop(ds, max, f, Nt.State.flat(t), At.Els.app(es, fs))):
  (flat, (e, els)) = h
  (mv, (+ps, (has0, (+ins, els2)))) = l
  +b = A.Dir.end(ds)
  +hi = Nat.add(Nat.mul(2n, A.Els.len(fs)), a)
  +g2 = Nt.State.flat(t)
  +has = {has0 : Af.Has(g, ps, g2)}
  +ew = {L.fst({Nt.Flat.ws(g2) == Am.Puts(ps, Nt.Flat.ws(g)) : List<&2, Nt.Wd>}, {Nt.Flat.pages(g2) == Nt.Flat.pages(g) : Nat}, has) : {Nt.Flat.ws(g2) == Am.Puts(ps, Nt.Flat.ws(g)) : List<&2, Nt.Wd>}}
  +ba = {(%ea : Sp.Le(b, _); L.lin([b, A.Els.len(es)], L.V{0n}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.P{L.C{2n}, L.V{0n}}}, [], Unit{}, {==})) : Sp.Le(b, a)}
  +old = {(%Equal.sym(List<&2, Nt.Wd>, Nt.Flat.ws(g2), Am.Puts(ps, Nt.Flat.ws(g)), ew) : A.Els.in(es, _, 2n+b);
    Am.els.out(es, ps, Nt.Flat.ws(g), 2n+b, a, 2n+b, K.le.refl(2n+b), L.le.eq(Nat.add(Nat.mul(2n, A.Els.len(es)), 2n+b), a, ea), Au.out.below(ps, a, hi, 2n+b, a, K.le.refl(a), ins), els)) : A.Els.in(es, Nt.Flat.ws(g2), 2n+b)}
  (mv, (Af.is.puts(g, ds, max, ps, g2, hi, has, Af.inside.less(ps, a, hi, b, hi, ba, K.le.refl(hi), ins), flat), (Equal.trans(Nat, A.Flat.end(g2), A.Flat.end(g), A.Flat.end(f), Af.end.has(g, g2, ps, has), e),
    in.app(es, fs, Nt.Flat.ws(g2), 2n+b, old, (%Equal.sym(Nat, Nat.add(Nat.mul(2n, A.Els.len(es)), 2n+b), a, ea) : A.Els.in(fs, Nt.Flat.ws(g2), _); els2)))))

def join.tree(+k: Nat, +s1: Nat, +ea1: List<&2, A.El>, +s2: Nat, +ea2: List<&2, A.El>, +p: Nat) ->
  {A.Node.tree(A.Els.tree(k, s1, ea1), A.Els.tree(k, s2, ea2)) == A.Els.tree(1n+k, 0n, At.Els.app(At.Els.cut(Nt.Flat.size(k), s1, ea1, p), At.Els.cut(Nt.Flat.size(k), s2, ea2, p))) : Sp.Tree}:
  +n = Nt.Flat.size(k)
  +xs = At.Els.cut(n, s1, ea1, p)
  +ys = At.Els.cut(n, s2, ea2, p)
  +le = L.le.eq(Nat.add(n, 0n), n, K.add.zero(n))
  +lx = {At.cut.len(n, s1, ea1, p) : {A.Els.len(xs) == n : Nat}}
  At.node.eq(A.Els.tree(k, s1, ea1), A.Els.tree(k, s2, ea2), A.Els.tree(k, 0n, At.Els.app(xs, ys)), A.Els.tree(k, Nat.add(n, 0n), At.Els.app(xs, ys)),
    Equal.trans(Sp.Tree, A.Els.tree(k, s1, ea1), A.Els.tree(k, 0n, xs), A.Els.tree(k, 0n, At.Els.app(xs, ys)), Equal.sym(Sp.Tree, A.Els.tree(k, 0n, xs), A.Els.tree(k, s1, ea1), At.tree.cut(k, n, s1, ea1, p, 0n, le)),
      Equal.sym(Sp.Tree, A.Els.tree(k, 0n, At.Els.app(xs, ys)), A.Els.tree(k, 0n, xs), At.tree.low(k, xs, ys, 0n, (%Equal.sym(Nat, A.Els.len(xs), n, lx) : Sp.Le(Nat.add(n, 0n), _); le)))),
    Equal.trans(Sp.Tree, A.Els.tree(k, s2, ea2), A.Els.tree(k, 0n, ys), A.Els.tree(k, Nat.add(n, 0n), At.Els.app(xs, ys)), Equal.sym(Sp.Tree, A.Els.tree(k, 0n, ys), A.Els.tree(k, s2, ea2), At.tree.cut(k, n, s2, ea2, p, 0n, le)),
      Equal.sym(Sp.Tree, A.Els.tree(k, Nat.add(n, 0n), At.Els.app(xs, ys)), A.Els.tree(k, 0n, ys), (%lx : {A.Els.tree(k, Nat.add(_, 0n), At.Els.app(xs, ys)) == A.Els.tree(k, 0n, ys) : Sp.Tree}; At.tree.high(k, xs, ys, 0n)))))

# The body with memory
# --------------------

def Halves(+ds: List<&2, A.Blk>, +k: Nat, +a1: Nat, +s1: Nat, +ea1: List<&2, A.El>, +a2: Nat, +s2: Nat, +ea2: List<&2, A.El>) -> Data:
  Sp.And(Sp.And(A.Dir.sees(ds, a1, ea1), Sp.And(Sp.Le(Nat.add(Nt.Flat.size(k), s1), A.Els.len(ea1)), A.Els.fine(ea1))), Sp.And(A.Dir.sees(ds, a2, ea2), Sp.And(Sp.Le(Nat.add(Nt.Flat.size(k), s2), A.Els.len(ea2)), A.Els.fine(ea2))))

def Z(+k: Nat, +s1: Nat, +ea1: List<&2, A.El>, +s2: Nat, +ea2: List<&2, A.El>) -> Sp.Tree:
  A.Node.tree(A.Els.tree(k, s1, ea1), A.Els.tree(k, s2, ea2))

def Both(+k: Nat, +s1: Nat, +ea1: List<&2, A.El>, +s2: Nat, +ea2: List<&2, A.El>, +p: Nat) -> List<&2, A.El>:
  At.Els.app(At.Els.cut(Nt.Flat.size(k), s1, ea1, p), At.Els.cut(Nt.Flat.size(k), s2, ea2, p))

def join.fresh(+k: Nat, +s1: Nat, +ea1: List<&2, A.El>, +s2: Nat, +ea2: List<&2, A.El>, +b: Nat, +deep: Sp.Le(1n+k, Nt.Flat.depth()), +l1: Sp.Le(Nat.add(Nt.Flat.size(k), s1), A.Els.len(ea1)), +f1: A.Els.fine(ea1), +l2: Sp.Le(Nat.add(Nt.Flat.size(k), s2), A.Els.len(ea2)), +f2: A.Els.fine(ea2)) ->
  Ase.Fresh(1n+k, Both(k, s1, ea1, s2, ea2, A.Block.first(Nt.Flat.size(1n+k), b)), b):
  +n = Nt.Flat.size(k)
  +p = A.Block.first(Nt.Flat.size(1n+k), b)
  +xs = At.Els.cut(n, s1, ea1, p)
  +ys = At.Els.cut(n, s2, ea2, p)
  (deep, (Equal.trans(Nat, A.Els.len(At.Els.app(xs, ys)), Nat.add(A.Els.len(xs), A.Els.len(ys)), Nt.Flat.size(1n+k), At.app.len(xs, ys),
      (%Equal.sym(Nat, A.Els.len(xs), n, At.cut.len(n, s1, ea1, p)) : {Nat.add(_, A.Els.len(ys)) == Nt.Flat.size(1n+k) : Nat}; %Equal.sym(Nat, A.Els.len(ys), n, At.cut.len(n, s2, ea2, p)) : {Nat.add(n, _) == Nt.Flat.size(1n+k) : Nat};
        Equal.sym(Nat, Nt.Flat.size(1n+k), Nat.add(n, n), At.double.add(n)))),
    (Ad2.app.marked(xs, ys, p, Ad2.cut.marked(n, s1, ea1, p), Ad2.cut.marked(n, s2, ea2, p)), Ad2.app.fine(xs, ys, Ad2.cut.fine(n, s1, ea1, p, f1, l1), Ad2.cut.fine(n, s2, ea2, p, f2, l2)))))

# Ad2.Gives with P in place of the equation on the result
def GP(-P: @+r: Nt.Res -> Data, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +k: Nat, +z: Sp.Tree) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, xs => Sp.And(P(Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, t}),
    Sp.And(As.Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), xs, max), Sp.And(A.Dir.after(ds, xs), A.Arr(xs, a, 0n, k, z))))))))

def gp.of(-P: @+r: Nt.Res -> Data, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +t: Nt.State, +r: Nt.Res, +k: Nat, +z: Sp.Tree, mv: As.Moves(s, t), h: Ad2.Gives(ds, max, t, r, k, z), g: @+x: Nt.Res -> {r == x : Nt.Res} -> P(x)) -> GP(P, ds, max, s, k, z):
  (+a, (+v, (+xs, (e, (m2, rest))))) = h
  (a, (v, (xs, (g(Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, v}, e), (As.moves.trans(s, t, v, mv, m2), rest)))))

# after the second loop
def join.last(+q: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.El>, +s2: Nat, +ea2: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +t: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +found: Ase.Seal.found(fs), -P: @+r: Nt.Res -> Data, +ra: Nt.Res, +a: Nat, +f: Nt.Wd,
  fresh: Ase.Fresh(1n+k, Both(k, s1, ea1, s2, ea2, A.Block.first(Nt.Flat.size(1n+k), A.Dir.end(ds))), A.Dir.end(ds)), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(1n+k)), A.Dir.end(ds)), A.Flat.end(f)),
  mv: As.Moves(t, u), lp: Ac.Loop(ds, max, f, Nt.State.flat(u), At.Els.cut(Nt.Flat.size(k), s1, ea1, A.Block.first(Nt.Flat.size(1n+k), A.Dir.end(ds)))),
  +ea: {Nat.add(Nat.mul(2n, A.Els.len(At.Els.cut(Nt.Flat.size(k), s1, ea1, A.Block.first(Nt.Flat.size(1n+k), A.Dir.end(ds))))), 2n+A.Dir.end(ds)) == a : Nat},
  h: Af.Ended(u, Nt.State.flat(u), At.Els.cut(Nt.Flat.size(k), s2, ea2, A.Block.first(Nt.Flat.size(1n+k), A.Dir.end(ds))), a, ra),
  g: @+u2: Nt.State -> @+x: Nt.Res -> {ra == Nt.Res.ret{Nt.Wd.num{0n}, u2} : Nt.Res} -> {Ase.Seal.run(1n+q, A.Dir.end(ds), Nt.Flat.size(1n+k), u2, fs) == x : Nt.Res} -> P(x)) -> GP(P, ds, max, t, 1n+k, Z(k, s1, ea1, s2, ea2)):
  (+u2, (+e, fd)) = h
  +n = Nt.Flat.size(k)
  +b = A.Dir.end(ds)
  +p = A.Block.first(Nt.Flat.size(1n+k), b)
  +xs = At.Els.cut(n, s1, ea1, p)
  +ys = At.Els.cut(n, s2, ea2, p)
  +es = Both(k, s1, ea1, s2, ea2, p)
  +l2 = {loop.two(ds, max, u, u2, f, Nt.State.flat(u), xs, ys, a, ea, lp, fd) : Sp.And(As.Moves(u, u2), Ac.Loop(ds, max, f, Nt.State.flat(u2), es))}
  gp.of(P, ds, max, t, u2, Ase.Seal.run(1n+q, b, Nt.Flat.size(1n+k), u2, fs), 1n+k, Z(k, s1, ea1, s2, ea2), As.moves.trans(t, u, u2, mv, L.fst(As.Moves(u, u2), Ac.Loop(ds, max, f, Nt.State.flat(u2), es), l2)),
    Ac.loop.seal(q, 1n+k, es, Z(k, s1, ea1, s2, ea2), ds, max, u2, f, Nt.State.flat(u2), fs, found, {==}, c, fresh, hi, join.tree(k, s1, ea1, s2, ea2, p), L.snd(As.Moves(u, u2), Ac.Loop(ds, max, f, Nt.State.flat(u2), es), l2)),
    +x => i => g(u2, x, e, i))

# the second loop
def join.next(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +k2: Nat, +a2: Nat, +s1: Nat, +ea1: List<&2, A.El>, +s2: Nat, +ea2: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>, +fa: Af.All.found(fs), +found: Ase.Seal.found(fs), -P: @+r: Nt.Res -> Data, +ra: Nt.Res, +a: Nat, +f: Nt.Wd,
  +ey: {y == Nt.Wd.arr{a2, s2, k2} : Nt.Wd}, +hf: {Nt.State.flat(t) == f : Nt.Wd}, +flat: A.Flat.is(f, ds, max), +fresh: Ase.Fresh(1n+k, Both(k, s1, ea1, s2, ea2, A.Block.first(Nt.Flat.size(1n+k), A.Dir.end(ds))), A.Dir.end(ds)), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +hi: Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(1n+k)), A.Dir.end(ds)), A.Flat.end(f)), +sees: A.Dir.sees(ds, a2, ea2), +l2: Sp.Le(Nat.add(Nt.Flat.size(k), s2), A.Els.len(ea2)), +ea: {Nat.add(Nat.mul(2n, Nt.Flat.size(k)), 2n+A.Dir.end(ds)) == a : Nat},
  +low: Sp.Le(A.Dir.end(ds), a), +ha: Sp.Le(Nat.add(Nat.mul(2n, Nt.Flat.size(k)), a), A.Flat.end(f)), +nf: Sp.Le(Nt.Flat.size(k), A.Flat.end(f)), +pf: {Nt.Nat.fits(A.Block.first(Nt.Flat.size(1n+k), A.Dir.end(ds))) == True{} : Bool}, +steps: Sp.Le(2n+Nat.add(Nt.Flat.size(k), A.Flat.end(f)), 1n+q),
  h: Af.Ended(t, f, At.Els.cut(Nt.Flat.size(k), s1, ea1, A.Block.first(Nt.Flat.size(1n+k), A.Dir.end(ds))), 2n+A.Dir.end(ds), ra),
  g: @+u: Nt.State -> @+u2: Nt.State -> @+z: Nt.Res -> {ra == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res} -> {Af.All.run(1n+q, y, 0n, Nt.Flat.size(k), a, A.Block.first(Nt.Flat.size(1n+k), A.Dir.end(ds)), u, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u2} : Nt.Res} ->
    {Ase.Seal.run(1n+q, A.Dir.end(ds), Nt.Flat.size(1n+k), u2, fs) == z : Nt.Res} -> P(z)) -> GP(P, ds, max, t, 1n+k, Z(k, s1, ea1, s2, ea2)):
  (+u, (+e, fd)) = h
  +n = Nt.Flat.size(k)
  +b = A.Dir.end(ds)
  +p = A.Block.first(Nt.Flat.size(1n+k), b)
  +xs = At.Els.cut(n, s1, ea1, p)
  +g1 = Nt.State.flat(u)
  +lp = {Ac.loop.of(ds, max, t, u, f, xs, flat, fd) : Sp.And(As.Moves(t, u), Ac.Loop(ds, max, f, g1, xs))}
  +l1 = {L.snd(As.Moves(t, u), Ac.Loop(ds, max, f, g1, xs), lp) : Ac.Loop(ds, max, f, g1, xs)}
  +fl = {L.fst(A.Flat.is(g1, ds, max), Sp.And({A.Flat.end(g1) == A.Flat.end(f) : Nat}, A.Els.in(xs, Nt.Flat.ws(g1), 2n+b)), l1) : A.Flat.is(g1, ds, max)}
  +eg = {Equal.sym(Nat, A.Flat.end(g1), A.Flat.end(f), L.fst({A.Flat.end(g1) == A.Flat.end(f) : Nat}, A.Els.in(xs, Nt.Flat.ws(g1), 2n+b), L.snd(A.Flat.is(g1, ds, max), Sp.And({A.Flat.end(g1) == A.Flat.end(f) : Nat}, A.Els.in(xs, Nt.Flat.ws(g1), 2n+b)), l1))) : {A.Flat.end(f) == A.Flat.end(g1) : Nat}}
  +w = {Nt.Wd.arr{a2, s2, k2} : Nt.Wd}
  join.last(q, k, s1, ea1, s2, ea2, ds, max, t, u, fs, found, P, Af.All.run(1n+q, y, 0n, n, a, p, u, fs), a, f, fresh, c, hi, L.fst(As.Moves(t, u), Ac.Loop(ds, max, f, g1, xs), lp), l1,
    (%Equal.sym(Nat, A.Els.len(xs), n, At.cut.len(n, s1, ea1, p)) : {Nat.add(Nat.mul(2n, _), 2n+b) == a : Nat}; ea),
    (%Equal.sym(Nt.Wd, y, w, ey) : Af.Ended(u, g1, At.Els.cut(n, s2, ea2, p), a, Af.All.run(1n+q, _, 0n, n, a, p, u, fs));
      Af.all.run(1n+q, n, a2, s2, k2, 0n, n, a, p, ds, ea2, max, u, g1, fs, fa, {==}, (%eg : Ft.Cap(Sp.Pages.most(), _); c), fl, sees, low, K.add.zero(n), (%eg : Sp.Le(Nat.add(Nat.mul(2n, n), a), _); ha), (%eg : Sp.Le(n, _); nf), l2, pf, (%eg : Sp.Le(2n+Nat.add(n, _), 1n+q); steps))),
    +u2 => +z => e2 => i => g(u, u2, z, e, e2, i))

# the locals of the body
def Lb(+x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +b1: Nat, +t1: Nat, +n: Nat, +a2: Nat, +b2: Nat, +t2: Nat, +n2: Nat, +more: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  L10(x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, n, Nt.Wd.adr{a2}, Nt.Wd.num{b2}, Nt.Wd.num{t2}, Nt.Wd.num{n2}, more)


def j.gp(+c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree, mv: As.Moves(s, t), h: GP(r => D.Does(c, q, ls, t, fs, r), ds, max, t, k, z)) -> J(c, q, ls, t, fs, ds, max, s, x, y, k, z):
  (+a, (+v, (+xs, (e, (m2, rest))))) = h
  (Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, v}, (e, Inr{(a, (v, (xs, ({==}, (As.moves.trans(s, t, v, mv, m2), rest)))))}))

# there is memory
def join.some(+q: Nat, +a1: Nat, +b1: Nat, +t1: Nat, +a2: Nat, +b2: Nat, +t2: Nat, +n2: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.El>, +s2: Nat, +ea2: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +t: Nt.State, +fs: List<&2, Nt.Fun>, +fa: Af.All.found(fs), +found: Ase.Seal.found(fs), +f: Nt.Wd,
  +hf: {Nt.State.flat(t) == f : Nt.Wd}, +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(f, ds, max), +deep: Sp.Le(1n+k, Nt.Flat.depth()), +hi: Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(1n+k)), A.Dir.end(ds)), A.Flat.end(f)), +steps: Sp.Le(Ac.Steps(max), 2n+q),
  h: Halves(ds, k, a1, s1, ea1, a2, s2, ea2), mv: As.Moves(s, t)) ->
  J(Body.if(), 1n+q, Lb(Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, a1, b1, t1, Nt.Flat.size(k), a2, b2, t2, n2, [Nt.Wd.num{A.Dir.end(ds)}]), t, fs, ds, max, s, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, 1n+k, Z(k, s1, ea1, s2, ea2)):
  ((+sees1, (+l1, f1)), (+sees2, (+l2, f2))) = h
  +x = {Nt.Wd.arr{a1, s1, k} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, k} : Nt.Wd}
  +n = Nt.Flat.size(k)
  +two = Nt.Flat.size(1n+k)
  +b = A.Dir.end(ds)
  +end = A.Flat.end(f)
  +p = A.Block.first(two, b)
  +a = Ag.Place(n, b)
  +et = {Equal.sym(Nat, two, Nat.add(n, n), At.double.add(n)) : {Nat.add(n, n) == two : Nat}}
  +nt = {L.le.eq(Nat.add(n, n), two, et) : Sp.Le(Nat.add(n, n), two)}
  +c = As.flat.cap(f, ds, max, hm, flat)
  +hz = {hi : Sp.Le(Nat.add(5n+Nat.mul(5n, two), b), end)}
  +mo = {Ad2.end.most(f, ds, max, flat) : Sp.Le(end, Ad2.Most(max))}
  +in = {L.lin([two, b, end], L.P{L.C{1n}, L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}], (hz, Unit{}), {==}) : Ao.In(f, 1n+Ag.Place(two, b))}
  +ij = {L.lin([n, b, end, two], L.P{L.C{1n}, L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{0n}, L.V{0n}}, L.V{3n}}], (hz, (nt, Unit{})), {==}) : Ao.In(f, 1n+Ag.Place(n, b))}
  +i0 = {L.lin([b, end, two], L.P{L.C{1n}, L.P{L.C{1n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}) : Ao.In(f, 1n+Ag.Place(0n, b))}
  +pf = Ft.below(p, end, c, L.lin([two, b, end], L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}], (hz, Unit{}), {==}))
  +st = {L.lin([n, end, q, Ad2.Most(max), two, b], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.V{3n}, L.P{L.V{3n}, L.C{8n}}}, L.P{L.C{2n}, L.V{2n}}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.P{L.P{L.C{5n}, L.P{L.V{4n}, L.P{L.V{4n}, L.P{L.V{4n}, L.P{L.V{4n}, L.P{L.V{4n}, L.C{0n}}}}}}}, L.V{5n}}, L.V{1n}}, L.F{L.P{L.V{0n}, L.V{0n}}, L.V{4n}}], (steps, (mo, (mo, (hz, (nt, Unit{}))))), {==}) : Sp.Le(2n+Nat.add(n, end), 1n+q)}
  +l = Lb(x, y, a1, b1, t1, n, a2, b2, t2, n2, [Nt.Wd.num{b}])
  j.gp(Body.if(), 1n+q, l, t, fs, ds, max, s, x, y, 1n+k, Z(k, s1, ea1, s2, ea2), mv,
    join.next(q, x, y, k, k, a2, s1, ea1, s2, ea2, ds, max, t, fs, fa, found, r => D.Does(Body.if(), 1n+q, l, t, fs, r), Af.All.run(1n+q, x, 0n, n, 2n+b, p, t, fs), a, f, {==}, hf, flat, join.fresh(k, s1, ea1, s2, ea2, b, deep, l1, f1, l2, f2), c, hi, sees2, l2, {==},
      L.lin([b, n], L.V{0n}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.P{L.C{2n}, L.V{0n}}}, [], Unit{}, {==}), L.lin([n, b, end, two], L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{0n}, L.V{0n}}, L.V{3n}}, L.F{L.P{L.V{0n}, L.V{0n}}, L.V{3n}}], (hz, (nt, (nt, Unit{}))), {==}), L.lin([n, end, two, b], L.V{0n}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.V{3n}}, L.V{1n}}, L.F{L.P{L.V{0n}, L.V{0n}}, L.V{2n}}], (hz, (nt, Unit{})), {==}), pf, st,
      Af.all.run(1n+q, n, a1, s1, k, 0n, n, 2n+b, p, ds, ea1, max, t, f, fs, fa, hf, c, flat, sees1, L.lin([b], L.V{0n}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), K.add.zero(n), L.lin([n, b, end, two], L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{0n}, L.V{0n}}, L.V{3n}}], (hz, (nt, Unit{})), {==}), L.lin([n, end, two, b], L.V{0n}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.V{3n}}, L.V{1n}}, L.F{L.P{L.V{0n}, L.V{0n}}, L.V{2n}}], (hz, (nt, Unit{})), {==}), l1, pf, st),
      +u => +u2 => +z => e1 => e2 => i => body.yes(1n+q, x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, n, Nt.Wd.adr{a2}, Nt.Wd.num{b2}, Nt.Wd.num{t2}, Nt.Wd.num{n2}, b, two, 2n+b, a, p, t, u, u2, fs, z,
        one.args(t, x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, n, Nt.Wd.adr{a2}, Nt.Wd.num{b2}, Nt.Wd.num{t2}, Nt.Wd.num{n2}, b, two, p, et, Ase.first.eq(two, b), f, c, in, i0), e1,
        other.args(u, x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, n, Nt.Wd.adr{a2}, Nt.Wd.num{b2}, Nt.Wd.num{t2}, Nt.Wd.num{n2}, b, two, p, et, Ase.first.eq(two, b), f, c, in, ij), e2,
        last.args(u2, x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, n, Nt.Wd.adr{a2}, Nt.Wd.num{b2}, Nt.Wd.num{t2}, Nt.Wd.num{n2}, b, two, et, Ft.below(two, end, c, L.lin([two, end, b], L.V{0n}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{2n}}, L.V{1n}}], (hz, Unit{}), {==}))), i)))

def body.j(+q: Nat, +a1: Nat, +b1: Nat, +t1: Nat, +a2: Nat, +b2: Nat, +t2: Nat, +n2: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.El>, +s2: Nat, +ea2: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +fa: Af.All.found(fs), +found: Ase.Seal.found(fs),
  +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +deep: Sp.Le(1n+k, Nt.Flat.depth()), +steps: Sp.Le(Ac.Steps(max), 2n+q), +fits: {Nt.Nat.fits(A.Block.size(Nt.Flat.size(1n+k))) == True{} : Bool}, +hv: Halves(ds, k, a1, s1, ea1, a2, s2, ea2), +sp: Space(s, Node(), [Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}]),
  h: Ar.Roomed(ds, max, A.Block.size(Nt.Flat.size(1n+k)), s, Ar.Room.run(1n+q, A.Block.size(Nt.Flat.size(1n+k)), s, fs))) ->
  J(Body(), 1n+q, Lb(Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, a1, b1, t1, Nt.Flat.size(k), a2, b2, t2, n2, Nil{}), s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, 1n+k, Z(k, s1, ea1, s2, ea2)):
  match h:
    case Tuple{+w, Tuple{+t, Tuple{ra, Tuple{+mv, Tuple{is0, Inl{+e}}}}}}:
      +x = {Nt.Wd.arr{a1, s1, k} : Nt.Wd}
      +y = {Nt.Wd.arr{a2, s2, k} : Nt.Wd}
      +n = Nt.Flat.size(k)
      +two = Nt.Flat.size(1n+k)
      +z = A.Block.size(two)
      +et = {Equal.sym(Nat, two, Nat.add(n, n), At.double.add(n)) : {Nat.add(n, n) == two : Nat}}
      +r1 = {(%e : {Ar.Room.run(1n+q, z, s, fs) == Nt.Res.ret{_, t} : Nt.Res}; ra) : {Ar.Room.run(1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}}
      +o = {[Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n}, Nt.Wd.adr{a2}, Nt.Wd.num{b2}, Nt.Wd.num{t2}, Nt.Wd.num{n2}, Nt.Wd.none{}] : List<&2, Nt.Wd>}
      j.map(Rt.Ins.node(11n), Body(), 1n+q, Con{x, Con{y, o}}, Lb(x, y, a1, b1, t1, n, a2, b2, t2, n2, Nil{}), t, s, fs, ds, max, s, x, y, 1n+k, Z(k, s1, ea1, s2, ea2),
        node.j(11n, 1n+q, o, t, fs, ds, max, s, x, y, 1n+k, Z(k, s1, ea1, s2, ea2), mv, is0, +v => {==}, sp),
        +r => g => body.does(1n+q, x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, n, Nt.Wd.adr{a2}, Nt.Wd.num{b2}, Nt.Wd.num{t2}, Nt.Wd.num{n2}, z, Nt.Wd.none{}, s, t, fs, r,
          room.args(s, x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, n, Nt.Wd.adr{a2}, Nt.Wd.num{b2}, Nt.Wd.num{t2}, Nt.Wd.num{n2}, two, et, fits), r1,
          body.no(1n+q, x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, n, Nt.Wd.adr{a2}, Nt.Wd.num{b2}, Nt.Wd.num{t2}, Nt.Wd.num{n2}, t, fs, r, g)))
    case Tuple{+w, Tuple{+t, Tuple{ra, Tuple{+mv, Tuple{is0, Inr{Tuple{+e, le0}}}}}}}:
      +le = {le0 : Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(1n+k)), A.Dir.end(ds)), A.Flat.end(Nt.State.flat(t)))}
      +x = {Nt.Wd.arr{a1, s1, k} : Nt.Wd}
      +y = {Nt.Wd.arr{a2, s2, k} : Nt.Wd}
      +n = Nt.Flat.size(k)
      +two = Nt.Flat.size(1n+k)
      +z = A.Block.size(two)
      +b = A.Dir.end(ds)
      +et = {Equal.sym(Nat, two, Nat.add(n, n), At.double.add(n)) : {Nat.add(n, n) == two : Nat}}
      +r1 = {(%e : {Ar.Room.run(1n+q, z, s, fs) == Nt.Res.ret{_, t} : Nt.Res}; ra) : {Ar.Room.run(1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.num{b}, t} : Nt.Res}}
      j.map(Body.if(), Body(), 1n+q, Lb(x, y, a1, b1, t1, n, a2, b2, t2, n2, [Nt.Wd.num{b}]), Lb(x, y, a1, b1, t1, n, a2, b2, t2, n2, Nil{}), t, s, fs, ds, max, s, x, y, 1n+k, Z(k, s1, ea1, s2, ea2),
        join.some(q, a1, b1, t1, a2, b2, t2, n2, k, s1, ea1, s2, ea2, ds, max, s, t, fs, fa, found, Nt.State.flat(t), {==}, hm, is0, deep, le, steps, hv, mv),
        +r => g => body.does(1n+q, x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, n, Nt.Wd.adr{a2}, Nt.Wd.num{b2}, Nt.Wd.num{t2}, Nt.Wd.num{n2}, z, Nt.Wd.num{b}, s, t, fs, r,
          room.args(s, x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, n, Nt.Wd.adr{a2}, Nt.Wd.num{b2}, Nt.Wd.num{t2}, Nt.Wd.num{n2}, two, et, fits), r1, g))

# The function Rt.array.join
# --------------------------

def Join.run(+k: Nat, +x: Nt.Wd, +y: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.join()}, [x, y], s, fs)

def Join.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.join()}) == Some{Rt.Fun.array.join()} : Maybe<&2, Nt.Fun>}, Sp.And(Ar.Room.found(fs), Sp.And(Af.All.found(fs), Ase.Seal.found(fs))))

def Join.second() -> Nt.Ins:
  Rt.If.whole(Rt.L(1n), 6n, Body(), Rt.Ins.node(10n))

def join.head(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.join()}) == Some{Rt.Fun.array.join()} : Maybe<&2, Nt.Fun>}, h: D.Does(Rt.If.whole(Rt.L(0n), 2n, Join.second(), Rt.Ins.node(6n)), q, [x, y], s, fs, r)) ->
  {Join.run(1n+q, x, y, s, fs) == r : Nt.Res}:
  D.fun.run(Rt.Fun.array.join(), q, [x, y], s, fs, r, found, {==}, h)

# what is known at the start
def Known2(+q: Nat, +a1: Nat, +a2: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.El>, +s2: Nat, +ea2: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(Sp.And(Ar.Room.found(fs), Sp.And(Af.All.found(fs), Ase.Seal.found(fs))), Sp.And(Sp.Le(max, U32.to_nat(Sp.Pages.most())), Sp.And({Sp.State.max(s) == max : Nat}, Sp.And(A.Flat.is(Nt.State.flat(s), ds, max),
    Sp.And(Sp.Le(1n+k, Nt.Flat.depth()), Sp.And(Sp.Le(Ac.Steps(max), 2n+q), Sp.And(Halves(ds, k, a1, s1, ea1, a2, s2, ea2), Space(s, Node(), [Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}]))))))))

def body.start(+q: Nat, +a1: Nat, +b1: Nat, +t1: Nat, +a2: Nat, +b2: Nat, +t2: Nat, +n2: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.El>, +s2: Nat, +ea2: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Known2(q, a1, a2, k, s1, ea1, s2, ea2, ds, max, s, fs)) ->
  J(Body(), 1n+q, Lb(Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, a1, b1, t1, Nt.Flat.size(k), a2, b2, t2, n2, Nil{}), s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, 1n+k, Z(k, s1, ea1, s2, ea2)):
  ((fr, (fa, fe)), (+hm, (hx, (+flat, (+deep, (+steps, (hv, sp))))))) = h
  +f = Nt.State.flat(s)
  +z = A.Block.size(Nt.Flat.size(1n+k))
  +ask = Ad2.ask(1n+k, deep)
  body.j(q, a1, b1, t1, a2, b2, t2, n2, k, s1, ea1, s2, ea2, ds, max, s, fs, fa, fe, hm, deep, steps, Ft.asked(z, A.Flat.end(f), As.flat.cap(f, ds, max, hm, flat), ask), hv, sp,
    Ar.room.run(1n+q, z, ds, max, fs, fr, hm, ask, s, f, {==}, hx, flat, L.lin([max, q, Nt.Flat.pages(f), Ad2.Most(max)], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}, [L.F{L.P{L.V{3n}, L.P{L.V{3n}, L.C{8n}}}, L.P{L.C{2n}, L.V{1n}}}, L.F{L.V{0n}, L.V{3n}}], (steps, (Ac.max.most(max), Unit{})), {==})))

def second.j(+q: Nat, +a1: Nat, +b1: Nat, +t1: Nat, +a2: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.El>, +s2: Nat, +ea2: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +kn: Known2(q, a1, a2, k, s1, ea1, s2, ea2, ds, max, s, fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +dk: Sp.Le(k, Nt.Flat.depth()),
  +flat: A.Flat.is(Nt.State.flat(s), ds, max), +sp: Space(s, Node(), [Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}]), h: Hp.Ex(Nat, b => Hp.Ex(Nat, t => Hp.Ex(Nat, n => Spot(Nt.State.flat(s), a2, b, t, n))))) ->
  J(Join.second(), 1n+q, [Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{Nt.Flat.size(k)}], s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, 1n+k, Z(k, s1, ea1, s2, ea2)):
  (+b, (+t, (+m, sp0))) = h
  +spt = {sp0 : Spot(Nt.State.flat(s), a2, b, t, m)}
  +x = {Nt.Wd.arr{a1, s1, k} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, k} : Nt.Wd}
  +n = Nt.Flat.size(k)
  +l6 = {[x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n}] : List<&2, Nt.Wd>}
  +l10 = {[x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n}, Nt.Wd.adr{a2}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{m}] : List<&2, Nt.Wd>}
  j.map(Tests2(Body(), Rt.Ins.node(10n)), Join.second(), 1n+q, l10, l6, s, s, fs, ds, max, s, x, y, 1n+k, Z(k, s1, ea1, s2, ea2),
    tests2.j(Body(), Rt.Ins.node(10n), 1n+q, a1, b1, t1, n, a2, b, t, m, s, fs, ds, max, x, y, k, 1n+k, Z(k, s1, ea1, s2, ea2), a2, s2, dk, {==}, spot.fits(Nt.State.flat(s), a2, b, t, m, spt),
      e => body.start(q, a1, b1, t1, a2, b, t, m, k, s1, ea1, s2, ea2, ds, max, s, fs, kn),
      node.j(10n, 1n+q, [Nt.Wd.adr{a1}, Nt.Wd.num{b1}, Nt.Wd.num{t1}, Nt.Wd.num{n}, Nt.Wd.adr{a2}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{m}], s, fs, ds, max, s, x, y, 1n+k, Z(k, s1, ea1, s2, ea2), As.moves.refl(s), flat, +v => {==}, sp), Ae.known(Nat.is_eq(t, a2))),
    +r => g => gets2.does(s, Body(), Rt.Ins.node(10n), 1n+q, a1, b1, t1, n, a2, b, t, m, x, y, k, s2, Nt.State.flat(s), fs, r, {==}, c, spt, {==}, g))

def first.j(+q: Nat, +a1: Nat, +a2: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.El>, +s2: Nat, +ea2: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +kn: Known2(q, a1, a2, k, s1, ea1, s2, ea2, ds, max, s, fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +dk: Sp.Le(k, Nt.Flat.depth()),
  +flat: A.Flat.is(Nt.State.flat(s), ds, max), +sp: Space(s, Node(), [Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}]), +sees2: A.Dir.sees(ds, a2, ea2), h: Hp.Ex(Nat, b => Hp.Ex(Nat, t => Hp.Ex(Nat, n => Spot(Nt.State.flat(s), a1, b, t, n))))) ->
  J(Rt.If.whole(Rt.L(0n), 2n, Join.second(), Rt.Ins.node(6n)), 1n+q, [Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}], s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, 1n+k, Z(k, s1, ea1, s2, ea2)):
  (+b, (+t, (+m, sp0))) = h
  +spt = {sp0 : Spot(Nt.State.flat(s), a1, b, t, m)}
  +x = {Nt.Wd.arr{a1, s1, k} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, k} : Nt.Wd}
  +l6 = {[x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{m}] : List<&2, Nt.Wd>}
  j.map(Tests1(Join.second(), Rt.Ins.node(6n)), Rt.If.whole(Rt.L(0n), 2n, Join.second(), Rt.Ins.node(6n)), 1n+q, l6, [x, y], s, s, fs, ds, max, s, x, y, 1n+k, Z(k, s1, ea1, s2, ea2),
    tests1.j(Join.second(), Rt.Ins.node(6n), 1n+q, a1, b, t, m, s, fs, ds, max, x, y, k, 1n+k, Z(k, s1, ea1, s2, ea2), a1, s1, dk, {==}, spot.fits(Nt.State.flat(s), a1, b, t, m, spt),
      e => %Equal.sym(Nat, m, Nt.Flat.size(k), e) : J(Join.second(), 1n+q, [x, y, Nt.Wd.adr{a1}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{_}], s, fs, ds, max, s, x, y, 1n+k, Z(k, s1, ea1, s2, ea2));
        second.j(q, a1, b, t, a2, k, s1, ea1, s2, ea2, ds, max, s, fs, kn, c, dk, flat, sp, spot(Nt.State.flat(s), ds, max, a2, ea2, c, flat, sees2)),
      node.j(6n, 1n+q, [Nt.Wd.adr{a1}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{m}], s, fs, ds, max, s, x, y, 1n+k, Z(k, s1, ea1, s2, ea2), As.moves.refl(s), flat, +v => {==}, sp), Ae.known(Nat.is_eq(t, a1))),
    +r => g => gets1.does(s, Join.second(), Rt.Ins.node(6n), 1n+q, a1, b, t, m, x, y, k, s1, Nt.State.flat(s), fs, r, {==}, c, spt, {==}, g))

def join.of(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree, found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.join()}) == Some{Rt.Fun.array.join()} : Maybe<&2, Nt.Fun>},
  h: J(Rt.If.whole(Rt.L(0n), 2n, Join.second(), Rt.Ins.node(6n)), 1n+q, [x, y], s, fs, ds, max, s, x, y, k, z)) -> Joins(ds, max, s, Join.run(2n+q, x, y, s, fs), x, y, k, z):
  (+r, (d, j)) = h
  %Equal.sym(Nt.Res, Join.run(2n+q, x, y, s, fs), r, join.head(1n+q, x, y, s, fs, r, found, d)) : Joins(ds, max, s, _, x, y, k, z)
  j

def join.go(+q: Nat, +a1: Nat, +a2: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.El>, +s2: Nat, +ea2: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +kn: Known2(q, a1, a2, k, s1, ea1, s2, ea2, ds, max, s, fs),
  h: Known2(q, a1, a2, k, s1, ea1, s2, ea2, ds, max, s, fs)) ->
  J(Rt.If.whole(Rt.L(0n), 2n, Join.second(), Rt.Ins.node(6n)), 1n+q, [Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}], s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, 1n+k, Z(k, s1, ea1, s2, ea2)):
  (_, (+hm, (_, (flat0, (deep0, (_, (((sees1, _), (sees0, _)), sp0))))))) = h
  +flat = {flat0 : A.Flat.is(Nt.State.flat(s), ds, max)}
  +deep = {deep0 : Sp.Le(1n+k, Nt.Flat.depth())}
  +sees2 = {sees0 : A.Dir.sees(ds, a2, ea2)}
  +sp = {sp0 : Space(s, Node(), [Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}])}
  +f = Nt.State.flat(s)
  +c = As.flat.cap(f, ds, max, hm, flat)
  first.j(q, a1, a2, k, s1, ea1, s2, ea2, ds, max, s, fs, kn, c, K.le.trans(k, 1n+k, Nt.Flat.depth(), L.le.up(1n, k), deep), flat, sp, sees2, spot(f, ds, max, a1, ea1, c, flat, sees1))

# LAW: two arrays of 2^k elements make one of 2^(1+k), or a cell of both
def join.run(+q: Nat, +a1: Nat, +a2: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.El>, +s2: Nat, +ea2: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.join()}) == Some{Rt.Fun.array.join()} : Maybe<&2, Nt.Fun>},
  +kn: Known2(q, a1, a2, k, s1, ea1, s2, ea2, ds, max, s, fs)) -> Joins(ds, max, s, Join.run(2n+q, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, s, fs), Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, 1n+k, Z(k, s1, ea1, s2, ea2)):
  +x = {Nt.Wd.arr{a1, s1, k} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, k} : Nt.Wd}
  join.of(q, x, y, s, fs, ds, max, 1n+k, Z(k, s1, ea1, s2, ea2), found, join.go(q, a1, a2, k, s1, ea1, s2, ea2, ds, max, s, fs, kn, kn))
