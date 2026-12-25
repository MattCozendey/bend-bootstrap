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
import ./arr_row.bend as Aw
import ./arr_cell.bend as Ace
import ./arr_alike.bend as Ali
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
import ./arr_gap.bend as Arg
import ./arr_new.bend as An2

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

# the word at a is the shape t of the block at b, which has n elements and the newest version m
def Spot(+f: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +m: Nat, +n: Nat) -> Data:
  Sp.And(Ao.In(f, a), Sp.And(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Sp.And(Ao.In(f, 1n+b), Sp.And(A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{m}), Sp.And(A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{n}), {Nt.Nat.fits(m) == True{} : Bool})))))

def spot.block(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, +b: Nat, x: A.Blk, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +flat: A.Flat.is(f, ds, max), +in: Ao.In(f, a), +wd: A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), g: Al.Block.is(x, b, Nt.Flat.ws(f), A.Dir.end(ds)), at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) ->
  Hp.Ex(Nat, m => Hp.Ex(Nat, n => Spot(f, a, t, b, m, n))):
  match x g at:
    case A.Gap{+n} _ e:
      Ad.gap.sees(Hp.Ex(Nat, m => Hp.Ex(Nat, n => Spot(f, a, t, b, m, n))), A.Gap{n}, b, a, ea, {==}, e)
    case A.Blk{+t0, +j, +es, +us} Tuple{Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, few}}}, _}, Tuple{top, Tuple{size, _}}}, Tuple{_, hi0}} _:
      +n = Nt.Flat.size(j)
      +u = As2.Ver(t0, j, b, us)
      +end = A.Flat.end(f)
      +r = A.Sh.r(t0)
      +xx = Nat.mul(n, 1n+r)
      +yy = Nat.mul(n, 2n+r)
      +hi = {K.le.trans(Nat.add(A.Block.size(r, n), b), A.Dir.end(ds), end, hi0, As2.flat.end(f, ds, max, flat)) : Sp.Le(Nat.add(A.Block.size(r, n), b), end)}
      +hz = {hi : Sp.Le(Nat.add(Nat.add(4n+r, Nat.add(yy, xx)), b), end)}
      +hu = {K.le.trans(2n+Nat.add(r, u), Nat.add(A.Block.size(r, n), b), end, Am.olds.end(r, us, n, b, few), hi) : Sp.Le(2n+Nat.add(r, u), end)}
      (u, (n, (in, (wd, (L.lin([b, end, r, xx, yy], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}), (top, (size, Ft.below(u, end, c, L.lin([u, end, r], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (hu, Unit{}), {==})))))))))

def spot(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, +b: Nat, +x: A.Blk, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +flat: A.Flat.is(f, ds, max), +from: Af.Source(ds, t, b, x, a, ea)) -> Hp.Ex(Nat, m => Hp.Ex(Nat, n => Spot(f, a, t, b, m, n))):
  (+has, (+sh, +at)) = from
  +r = A.Sh.r(t)
  +end = A.Flat.end(f)
  +w = {Ag.blk.word(x, a, t, b, ea, Nt.Flat.ws(f), end, Ag.dir.is(ds, f, max, b, x, flat, has), sh, at) : Sp.And(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Sp.Le(2n+Nat.add(r, a), end))}
  spot.block(f, ds, max, a, t, ea, b, x, c, flat, L.lin([a, r, end], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (L.snd(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Sp.Le(2n+Nat.add(r, a), end), w), Unit{}), {==}),
    L.fst(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Sp.Le(2n+Nat.add(r, a), end), w), Al.dir.block(ds, Nt.Flat.ws(f), b, x, As2.flat.in(f, ds, max, flat), has), at)

def spot.fits(+f: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +m: Nat, +n: Nat, h: Spot(f, a, t, b, m, n)) -> {Nt.Nat.fits(m) == True{} : Bool}:
  (_, (_, (_, (_, (_, e))))) = h
  e

# The tests of an array: Rt.If.whole
# ----------------------------------

# the locals ls, and then those of the test
def W1(+ls: List<&2, Nt.Wd>, +a: Nat) -> List<&2, Nt.Wd>:
  Nt.Wds.snoc(ls, Nt.Wd.adr{a})

def W2(+ls: List<&2, Nt.Wd>, +a: Nat, +t: A.Sh, +b: Nat) -> List<&2, Nt.Wd>:
  Nt.Wds.snoc(W1(ls, a), A.Sh.wd(t, b))

def W3(+ls: List<&2, Nt.Wd>, +a: Nat, +t: A.Sh, +b: Nat, +m: Nat) -> List<&2, Nt.Wd>:
  Nt.Wds.snoc(W2(ls, a, t, b), Nt.Wd.num{m})

def W4(+ls: List<&2, Nt.Wd>, +a: Nat, +t: A.Sh, +b: Nat, +m: Nat, +n: Nat) -> List<&2, Nt.Wd>:
  Nt.Wds.snoc(W3(ls, a, t, b, m), Nt.Wd.num{n})

def At(+ls: List<&2, Nt.Wd>, +i: Nat, +w: Nt.Wd) -> Data:
  {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}

def Same(+j: Nat, +i: Nat, +h: Nt.Ins, +m: Nt.Ins) -> Nt.Ins:
  Rt.Eq(Rt.L(3n+i), Rt.Block.count(Rt.L(j)), h, m)

def Tests(+j: Nat, +i: Nat, +h: Nt.Ins, +m: Nt.Ins) -> Nt.Ins:
  Rt.Eq(Rt.Adr(0n, Rt.L(2n+i)), Rt.L(i), Same(j, i, h, m), m)

def same.test(u: Nt.State, +j: Nat, +i: Nat, +ls: List<&2, Nt.Wd>, +n: Nat, +a: Nat, +s0: Nat, +k: Nat, +deep: Sp.Le(k, Nt.Flat.depth()), +hw: At(ls, j, Nt.Wd.arr{a, s0, k}), +hn: At(ls, 3n+i, Nt.Wd.num{n})) ->
  {Nt.State.test(u, Nt.Test.eq{}, Rt.L(3n+i), Rt.Block.count(Rt.L(j)), ls) == Some{Nat.is_eq(n, Nt.Flat.size(k))} : Maybe<&2, Bool>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      +o = {Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, j), Some{Nt.Wd.arr{a, s0, k}}, hw) : {Nt.Exp.test.run(Nt.Test.eq{}, Nt.Wds.get(ls, 3n+i), Nt.Exp.op.run(Nt.Op.num{}, Nt.Exp.op.run(Nt.Op.count{}, _, o), o)) == Some{Nat.is_eq(n, Nt.Flat.size(k))} : Maybe<&2, Bool>}
      Ao.test.at(Nt.Test.eq{}, Nt.Wds.get(ls, 3n+i), Nt.Exp.op.run(Nt.Op.num{}, Nt.Op.run(Nt.Op.count{}, Nt.Wd.arr{a, s0, k}, Nt.Wd.none{}), o), Nt.Wd.num{n}, Nt.Wd.num{Nt.Flat.size(k)}, Some{Nat.is_eq(n, Nt.Flat.size(k))}, hn, An.count(a, s0, k, Nt.Wd.none{}, Nt.Wd.none{}, deep), {==})

def new.test(u: Nt.State, +i: Nat, +ls: List<&2, Nt.Wd>, +m: Nat, +a: Nat, +fits: {Nt.Nat.fits(m) == True{} : Bool}, +ha: At(ls, i, Nt.Wd.adr{a}), +hm: At(ls, 2n+i, Nt.Wd.num{m})) -> {Nt.State.test(u, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(2n+i)), Rt.L(i), ls) == Some{Nat.is_eq(m, a)} : Maybe<&2, Bool>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      +e = Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, Nt.Wds.get(ls, 2n+i))
      Ao.test.at(Nt.Test.eq{}, e, Nt.Wds.get(ls, i), Nt.Wd.adr{m}, Nt.Wd.adr{a}, Some{Nat.is_eq(m, a)}, Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, Nt.Wds.get(ls, 2n+i), Nt.Wd.adr{0n}, Nt.Wd.num{m}, Some{Nt.Wd.adr{m}}, {==}, hm, Ao.plus(0n, m, m, K.add.zero(m), fits)), ha, {==})

def same.j(+j: Nat, +i: Nat, +h: Nt.Ins, +e: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +n: Nat, +a: Nat, +s0: Nat, +k: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +x: Nt.Wd, +y: Nt.Wd, +kz: Nat, +z: Sp.Tree, +deep: Sp.Le(k, Nt.Flat.depth()), +hw: At(ls, j, Nt.Wd.arr{a, s0, k}), +hn: At(ls, 3n+i, Nt.Wd.num{n}),
  yes: {n == Nt.Flat.size(k) : Nat} -> J(h, q, ls, s, fs, ds, max, s, x, y, kz, z), no: J(e, q, ls, s, fs, ds, max, s, x, y, kz, z), d: Ae.Known(Nat.is_eq(n, Nt.Flat.size(k)))) -> J(Same(j, i, h, e), q, ls, s, fs, ds, max, s, x, y, kz, z):
  match d:
    case Inl{+w}:
      j.map(h, Same(j, i, h, e), q, ls, ls, s, s, fs, ds, max, s, x, y, kz, z, yes(K.eq.nat(n, Nt.Flat.size(k), w)),
        +r => g => Inl{(As2.yes(Nt.State.test(s, Nt.Test.eq{}, Rt.L(3n+i), Rt.Block.count(Rt.L(j)), ls), Nat.is_eq(n, Nt.Flat.size(k)), True{}, same.test(s, j, i, ls, n, a, s0, k, deep, hw, hn), w), g)})
    case Inr{+w}:
      j.map(e, Same(j, i, h, e), q, ls, ls, s, s, fs, ds, max, s, x, y, kz, z, no,
        +r => g => Inr{(As2.yes(Nt.State.test(s, Nt.Test.eq{}, Rt.L(3n+i), Rt.Block.count(Rt.L(j)), ls), Nat.is_eq(n, Nt.Flat.size(k)), False{}, same.test(s, j, i, ls, n, a, s0, k, deep, hw, hn), w), g)})

def tests.j(+j: Nat, +i: Nat, +h: Nt.Ins, +e: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +m: Nat, +n: Nat, +a: Nat, +s0: Nat, +k: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +x: Nt.Wd, +y: Nt.Wd, +kz: Nat, +z: Sp.Tree, +deep: Sp.Le(k, Nt.Flat.depth()), +hw: At(ls, j, Nt.Wd.arr{a, s0, k}), +ha: At(ls, i, Nt.Wd.adr{a}), +hm: At(ls, 2n+i, Nt.Wd.num{m}), +hn: At(ls, 3n+i, Nt.Wd.num{n}),
  +fits: {Nt.Nat.fits(m) == True{} : Bool}, yes: {n == Nt.Flat.size(k) : Nat} -> J(h, q, ls, s, fs, ds, max, s, x, y, kz, z), +no: J(e, q, ls, s, fs, ds, max, s, x, y, kz, z), d: Ae.Known(Nat.is_eq(m, a))) -> J(Tests(j, i, h, e), q, ls, s, fs, ds, max, s, x, y, kz, z):
  match d:
    case Inl{+w}:
      j.map(Same(j, i, h, e), Tests(j, i, h, e), q, ls, ls, s, s, fs, ds, max, s, x, y, kz, z, same.j(j, i, h, e, q, ls, n, a, s0, k, s, fs, ds, max, x, y, kz, z, deep, hw, hn, yes, no, Ae.known(Nat.is_eq(n, Nt.Flat.size(k)))),
        +r => g => Inl{(As2.yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(2n+i)), Rt.L(i), ls), Nat.is_eq(m, a), True{}, new.test(s, i, ls, m, a, fits, ha, hm), w), g)})
    case Inr{+w}:
      j.map(e, Tests(j, i, h, e), q, ls, ls, s, s, fs, ds, max, s, x, y, kz, z, no,
        +r => g => Inr{(As2.yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(2n+i)), Rt.L(i), ls), Nat.is_eq(m, a), False{}, new.test(s, i, ls, m, a, fits, ha, hm), w), g)})

# the four words that the test reads
def adr.of(s: Nt.State, +j: Nat, +ls: List<&2, Nt.Wd>, +a: Nat, +s0: Nat, +k: Nat, +fa: {Nt.Nat.fits(a) == True{} : Bool}, +hw: At(ls, j, Nt.Wd.arr{a, s0, k})) -> {Nt.State.exp(s, Rt.Op1(Nt.Op.adr{}, Rt.L(j)), ls) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.adr{}, Nt.Wds.get(ls, j), Some{Nt.Wd.none{}}, Nt.Wd.arr{a, s0, k}, Nt.Wd.none{}, Some{Nt.Wd.adr{a}}, hw, {==}, O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), fa))

def blk.of(s: Nt.State, +i: Nat, +ls: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +fb: {Nt.Nat.fits(b) == True{} : Bool}, +ht: At(ls, i, A.Sh.wd(t, b))) -> {Nt.State.exp(s, Rt.Shape.block(Rt.L(i)), ls) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.adr{}, Nt.Wds.get(ls, i), Some{Nt.Wd.none{}}, A.Sh.wd(t, b), Nt.Wd.none{}, Some{Nt.Wd.adr{b}}, ht, {==}, Ag.sh.adr(t, b, fb))

def size.of(s: Nt.State, +i: Nat, +ls: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +fb: {Nt.Nat.fits(b) == True{} : Bool}, +f1: {Nt.Nat.fits(1n+b) == True{} : Bool}, +ht: At(ls, i, A.Sh.wd(t, b))) -> {Nt.State.exp(s, Rt.Plus(Rt.Shape.block(Rt.L(i)), Rt.N(1n)), ls) == Some{Nt.Wd.adr{1n+b}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      +e = Nt.Exp.op.run(Nt.Op.adr{}, Nt.Wds.get(ls, i), Some{Nt.Wd.none{}})
      Ao.op.at(Nt.Op.plus{}, e, Some{Nt.Wd.num{1n}}, Nt.Wd.adr{b}, Nt.Wd.num{1n}, Some{Nt.Wd.adr{1n+b}}, Ao.op.at(Nt.Op.adr{}, Nt.Wds.get(ls, i), Some{Nt.Wd.none{}}, A.Sh.wd(t, b), Nt.Wd.none{}, Some{Nt.Wd.adr{b}}, ht, {==}, Ag.sh.adr(t, b, fb)), {==}, Ao.plus(b, 1n, 1n+b, {==}, f1))

def gets(+s: Nt.State, +f: Nt.Wd, +j: Nat, +i: Nat, +h: Nt.Ins, +e: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +m: Nat, +n: Nat, +a: Nat, +s0: Nat, +k: Nat, +fs: List<&2, Nt.Fun>, +r: Nt.Res, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  sp: Spot(f, a, t, b, m, n), +h0: At(ls, j, Nt.Wd.arr{a, s0, k}), +h1: At(W1(ls, a), i, Nt.Wd.adr{a}), +h2: At(W2(ls, a, t, b), 1n+i, A.Sh.wd(t, b)), +h3: At(W3(ls, a, t, b, m), 1n+i, A.Sh.wd(t, b)), g: D.Does(Tests(j, i, h, e), q, W4(ls, a, t, b, m, n), s, fs, r)) ->
  D.Does(Rt.If.whole(Rt.L(j), i, h, e), q, ls, s, fs, r):
  (+ia, (+ha, (+ib, (+hb, (+hn, _))))) = sp
  +end = A.Flat.end(f)
  +fb = {Ft.below(b, end, c, L.lin([b, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (ib, Unit{}), {==})) : {Nt.Nat.fits(b) == True{} : Bool}}
  +f1 = {Ft.below(1n+b, end, c, L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (ib, Unit{}), {==})) : {Nt.Nat.fits(1n+b) == True{} : Bool}}
  +l1 = W1(ls, a)
  +l2 = W2(ls, a, t, b)
  +l3 = W3(ls, a, t, b, m)
  (Nt.Wd.adr{a}, (adr.of(s, j, ls, a, s0, k, Ft.below(a, end, c, L.lin([a, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (ia, Unit{}), {==})), h0),
    (A.Sh.wd(t, b), (Ao.fetch(s, f, Nt.State.exp(s, Rt.L(i), l1), a, A.Sh.wd(t, b), hf, Ar.loc(s, i, l1, Nt.Wd.adr{a}, h1), ia, ha),
      (Nt.Wd.num{m}, (Ao.fetch(s, f, Nt.State.exp(s, Rt.Shape.block(Rt.L(1n+i)), l2), b, Nt.Wd.num{m}, hf, blk.of(s, 1n+i, l2, t, b, fb, h2), L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (ib, Unit{}), {==}), hb),
        (Nt.Wd.num{n}, (Ao.fetch(s, f, Nt.State.exp(s, Rt.Plus(Rt.Shape.block(Rt.L(1n+i)), Rt.N(1n)), l3), 1n+b, Nt.Wd.num{n}, hf, size.of(s, 1n+i, l3, t, b, fb, f1, h3), ib, hn), g))))))))

# LAW: the test goes on as h when n is the size of the array, or as e
def whole.j(+j: Nat, +i: Nat, +h: Nt.Ins, +e: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +m: Nat, +n: Nat, +a: Nat, +s0: Nat, +k: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +x: Nt.Wd, +y: Nt.Wd, +kz: Nat, +z: Sp.Tree,
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +deep: Sp.Le(k, Nt.Flat.depth()), +spt: Spot(f, a, t, b, m, n), +h0: At(ls, j, Nt.Wd.arr{a, s0, k}), +h1: At(W1(ls, a), i, Nt.Wd.adr{a}), +h2: At(W2(ls, a, t, b), 1n+i, A.Sh.wd(t, b)), +h3: At(W3(ls, a, t, b, m), 1n+i, A.Sh.wd(t, b)),
  +g0: At(W4(ls, a, t, b, m, n), j, Nt.Wd.arr{a, s0, k}), +g1: At(W4(ls, a, t, b, m, n), i, Nt.Wd.adr{a}), +g2: At(W4(ls, a, t, b, m, n), 2n+i, Nt.Wd.num{m}), +g3: At(W4(ls, a, t, b, m, n), 3n+i, Nt.Wd.num{n}),
  yes: {n == Nt.Flat.size(k) : Nat} -> J(h, q, W4(ls, a, t, b, m, n), s, fs, ds, max, s, x, y, kz, z), +no: J(e, q, W4(ls, a, t, b, m, n), s, fs, ds, max, s, x, y, kz, z)) -> J(Rt.If.whole(Rt.L(j), i, h, e), q, ls, s, fs, ds, max, s, x, y, kz, z):
  j.map(Tests(j, i, h, e), Rt.If.whole(Rt.L(j), i, h, e), q, W4(ls, a, t, b, m, n), ls, s, s, fs, ds, max, s, x, y, kz, z,
    tests.j(j, i, h, e, q, W4(ls, a, t, b, m, n), m, n, a, s0, k, s, fs, ds, max, x, y, kz, z, deep, g0, g1, g2, g3, spot.fits(f, a, t, b, m, n, spt), yes, no, Ae.known(Nat.is_eq(m, a))),
    +r => g => gets(s, f, j, i, h, e, q, ls, t, b, m, n, a, s0, k, fs, r, hf, c, spt, h0, h1, h2, h3, g))

# Both halves in one block
# ------------------------

def Body.at(+j: Nt.Exp) -> Nt.Exp:
  Rt.Block.at(Rt.Adr(0n, Rt.L(10n)), Rt.Shape.width(Rt.L(3n)), j)

def Body.two() -> Nt.Exp:
  Rt.Add(Rt.L(5n), Rt.L(5n))

def Body.one() -> List<&2, Nt.Exp>:
  [Rt.L(0n), Rt.N(0n), Rt.L(5n), Body.at(Rt.N(0n)), Body.at(Body.two()), Rt.L(3n)]

def Body.other() -> List<&2, Nt.Exp>:
  [Rt.L(1n), Rt.N(0n), Rt.L(5n), Body.at(Rt.L(5n)), Body.at(Body.two()), Rt.L(7n)]

def Body.last() -> List<&2, Nt.Exp>:
  [Rt.Adr(0n, Rt.L(10n)), Body.two(), Rt.L(3n)]

def Body.size() -> List<&2, Nt.Exp>:
  [Rt.Block.size(Rt.Shape.width(Rt.L(3n)), Body.two())]

def Body.if() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(10n), Rt.Ins.node(11n), Nt.Ins.call{Rt.Rt.array.all(), Body.one(), Nt.Ins.call{Rt.Rt.array.all(), Body.other(), Rt.Go(Rt.Rt.array.seal(), Body.last())}})

def Body() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.array.room(), Body.size(), Body.if()}

# the locals of the body
def Lb(+x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +t: A.Sh, +b1: Nat, +m1: Nat, +n: Nat, +a2: Nat, +u: A.Sh, +b2: Nat, +m2: Nat, +n2: Nat, more: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Con{x, Con{y, Con{Nt.Wd.adr{a1}, Con{A.Sh.wd(t, b1), Con{Nt.Wd.num{m1}, Con{Nt.Wd.num{n}, Con{Nt.Wd.adr{a2}, Con{A.Sh.wd(u, b2), Con{Nt.Wd.num{m2}, Con{Nt.Wd.num{n2}, more}}}}}}}}}}

def Half(+w: Nt.Wd, +n: Nat, +a: Nat, +p: Nat, +tw: Nt.Wd) -> List<&2, Nt.Wd>:
  [w, Nt.Wd.num{0n}, Nt.Wd.num{n}, Nt.Wd.adr{a}, Nt.Wd.adr{p}, tw]

def Er(+t: A.Sh, +b1: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.size{}, Some{Nt.Wd.none{}}, Some{A.Sh.wd(t, b1)})

def Pe(+b: Nat, +t: A.Sh, +b1: Nat, +ej: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}), Some{Nt.Wd.num{2n}}), Nt.Exp.op.run(Nt.Op.mul{}, Nt.Exp.op.run(Nt.Op.add{}, Er(t, b1), Some{Nt.Wd.num{1n}}), ej))

# n: the elements of a half, b: the new block
def Fits(+t: A.Sh, +n: Nat, +two: Nat, +b: Nat, +end: Nat) -> Data:
  Sp.And(Ft.Cap(Sp.Pages.most(), end), Sp.And({Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, Sp.And({Nat.add(n, n) == two : Nat}, Sp.And({Nt.Nat.fits(two) == True{} : Bool}, Sp.And(Sp.Le(Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), n, b)), end), Sp.Le(Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), two, b)), end))))))

def pe.at(+b: Nat, +t: A.Sh, +b1: Nat, +j: Nat, +ej: Maybe<&2, Nt.Wd>, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +fr: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +hj: {ej == Some{Nt.Wd.num{j}} : Maybe<&2, Nt.Wd>}, +in: Sp.Le(Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), j, b)), end)) -> {Pe(b, t, b1, ej) == Some{Nt.Wd.adr{Ag.Place(A.Sh.r(t), j, b)}} : Maybe<&2, Nt.Wd>}:
  +r = A.Sh.r(t)
  Ag.place.exp(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}), Er(t, b1), ej, r, b, j, Ac.b.exp(b, Ft.below(b, end, c, L.lin([b, end, r, Nat.mul(j, 1n+r)], L.V{0n}, L.V{1n}, [L.F{L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}}], (in, Unit{}), {==}))), Ag.sh.size(t, b1, fr), hj, end, c, in)

def half.args(+w: Nt.Wd, +tw: Nt.Wd, +n: Nat, +two: Nat, +b: Nat, +t: A.Sh, +b1: Nat, +j: Nat, +end: Nat, +fit: Fits(t, n, two, b, end), +ij: Sp.Le(Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), j, b)), end)) ->
  {Nt.Wds.cons(Some{w}, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, Nt.Wds.cons(Pe(b, t, b1, Some{Nt.Wd.num{j}}), Nt.Wds.cons(Pe(b, t, b1, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{n})), Some{[tw]}))))) == Some{Half(w, n, Ag.Place(A.Sh.r(t), j, b), Ag.Place(A.Sh.r(t), two, b), tw)} : Maybe<&2, List<&2, Nt.Wd>>}:
  (+c, (+fr, (+et, (+ft, (_, +in))))) = fit
  +r = A.Sh.r(t)
  +x1 = Pe(b, t, b1, Some{Nt.Wd.num{j}})
  +x2 = Pe(b, t, b1, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{n}))
  +a = Ag.Place(r, j, b)
  +p = Ag.Place(r, two, b)
  +l3 = {[tw] : List<&2, Nt.Wd>}
  +l2 = {[Nt.Wd.adr{p}, tw] : List<&2, Nt.Wd>}
  +l1 = {[Nt.Wd.adr{a}, Nt.Wd.adr{p}, tw] : List<&2, Nt.Wd>}
  +m2 = {Nt.Wds.cons(x2, Some{l3}) : Maybe<&2, List<&2, Nt.Wd>>}
  +m1 = {Nt.Wds.cons(x1, m2) : Maybe<&2, List<&2, Nt.Wd>>}
  Ao.cons(Some{w}, w, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, m1)), Con{Nt.Wd.num{0n}, Con{Nt.Wd.num{n}, l1}}, {==},
    Ao.cons(Some{Nt.Wd.num{0n}}, Nt.Wd.num{0n}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, m1), Con{Nt.Wd.num{n}, l1}, {==}, Ao.cons(Some{Nt.Wd.num{n}}, Nt.Wd.num{n}, m1, l1, {==},
      Ao.cons(x1, Nt.Wd.adr{a}, m2, l2, pe.at(b, t, b1, j, Some{Nt.Wd.num{j}}, end, c, fr, {==}, ij), Ao.cons(x2, Nt.Wd.adr{p}, Some{l3}, l3, pe.at(b, t, b1, two, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{n}), end, c, fr, Ao.add(n, n, two, et, ft), in), {==})))))

def one.args(s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +t: A.Sh, +b1: Nat, +m1: Nat, +n: Nat, +a2: Nat, +u: A.Sh, +b2: Nat, +m2: Nat, +n2: Nat, +b: Nat, +two: Nat, +end: Nat, +fit: Fits(t, n, two, b, end), +ij: Sp.Le(Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), 0n, b)), end)) ->
  {Nt.State.exps(s, Body.one(), Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.num{b}])) == Some{Half(x, n, 2n+b, Ag.Place(A.Sh.r(t), two, b), A.Sh.wd(t, b1))} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      half.args(x, A.Sh.wd(t, b1), n, two, b, t, b1, 0n, end, fit, ij)

def other.args(s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +t: A.Sh, +b1: Nat, +m1: Nat, +n: Nat, +a2: Nat, +u: A.Sh, +b2: Nat, +m2: Nat, +n2: Nat, +b: Nat, +two: Nat, +end: Nat, +fit: Fits(t, n, two, b, end), +ij: Sp.Le(Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), n, b)), end)) ->
  {Nt.State.exps(s, Body.other(), Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{Half(y, n, Ag.Place(A.Sh.r(t), n, b), Ag.Place(A.Sh.r(t), two, b), A.Sh.wd(u, b2))} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      half.args(y, A.Sh.wd(u, b2), n, two, b, t, b1, n, end, fit, ij)

def last.args(s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +t: A.Sh, +b1: Nat, +m1: Nat, +n: Nat, +a2: Nat, +u: A.Sh, +b2: Nat, +m2: Nat, +n2: Nat, +b: Nat, +two: Nat, +et: {Nat.add(n, n) == two : Nat}, +fits: {Nt.Nat.fits(two) == True{} : Bool}, +fb: {Nt.Nat.fits(b) == True{} : Bool}) ->
  {Nt.State.exps(s, Body.last(), Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.num{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}])) == Some{[Nt.Wd.adr{b}, Nt.Wd.num{two}, A.Sh.wd(t, b1)]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      +x1 = {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{n}) : Maybe<&2, Nt.Wd>}
      +l = {[A.Sh.wd(t, b1)] : List<&2, Nt.Wd>}
      Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}), Nt.Wd.adr{b}, Nt.Wds.cons(x1, Some{l}), Con{Nt.Wd.num{two}, l}, Ac.b.exp(b, fb), Ao.cons(x1, Nt.Wd.num{two}, Some{l}, l, Ao.add(n, n, two, et, fits), {==}))

def room.args(s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +t: A.Sh, +b1: Nat, +m1: Nat, +n: Nat, +a2: Nat, +u: A.Sh, +b2: Nat, +m2: Nat, +n2: Nat, +two: Nat, +et: {Nat.add(n, n) == two : Nat}, +fr: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +fits: {Nt.Nat.fits(A.Block.size(A.Sh.r(t), two)) == True{} : Bool}) ->
  {Nt.State.exps(s, Body.size(), Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, Nil{})) == Some{[Nt.Wd.num{A.Block.size(A.Sh.r(t), two)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      +r = A.Sh.r(t)
      +z = A.Block.size(r, two)
      +en = {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{n}) : Maybe<&2, Nt.Wd>}
      Ao.cons(Ase.Size.exp(Er(t, b1), en), Nt.Wd.num{z}, Some{Nil{}}, Nil{}, Ase.size.exp(Er(t, b1), en, r, two, Ag.sh.size(t, b1, fr), Ao.add(n, n, two, et, Ase.fits.less(two, z, K.le.trans(two, Nat.mul(two, 1n+r), z, Ace.mul.up(two, r), L.lin([r, Nat.mul(two, 1n+r), Nat.mul(two, 2n+r)], L.V{1n}, L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.V{2n}, L.V{1n}}}, [], Unit{}, {==})), fits)), fits), {==})

def body.no(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +t: A.Sh, +b1: Nat, +m1: Nat, +n: Nat, +a2: Nat, +u: A.Sh, +b2: Nat, +m2: Nat, +n2: Nat, +t0: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, h: D.Does(Rt.Ins.node(11n), q, Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.none{}]), t0, fs, r)) ->
  D.Does(Body.if(), q, Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.none{}]), t0, fs, r):
  Inl{(Ar.none.test(t0, 10n, Nt.Wd.none{}, True{}, Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.none{}]), {==}, {==}), h)}

def body.yes(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +t: A.Sh, +b1: Nat, +m1: Nat, +n: Nat, +a2: Nat, +u: A.Sh, +b2: Nat, +m2: Nat, +n2: Nat, +b: Nat, +two: Nat, +c1: Nat, +c2: Nat, +p: Nat, +s1: Nt.State, +s2: Nt.State, +s3: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res,
  e1: {Nt.State.exps(s1, Body.one(), Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.num{b}])) == Some{Half(x, n, c1, p, A.Sh.wd(t, b1))} : Maybe<&2, List<&2, Nt.Wd>>}, r1: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.array.all()}, Half(x, n, c1, p, A.Sh.wd(t, b1)), s1, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s2} : Nt.Res},
  e2: {Nt.State.exps(s2, Body.other(), Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{Half(y, n, c2, p, A.Sh.wd(u, b2))} : Maybe<&2, List<&2, Nt.Wd>>}, r2: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.array.all()}, Half(y, n, c2, p, A.Sh.wd(u, b2)), s2, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s3} : Nt.Res},
  e3: {Nt.State.exps(s3, Body.last(), Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.num{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}])) == Some{[Nt.Wd.adr{b}, Nt.Wd.num{two}, A.Sh.wd(t, b1)]} : Maybe<&2, List<&2, Nt.Wd>>}, h: {Ase.Seal.run(q, b, two, t, b1, s3, fs) == r : Nt.Res}) -> D.Does(Body.if(), q, Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.num{b}]), s1, fs, r):
  Inr{(Ar.none.test(s1, 10n, Nt.Wd.num{b}, False{}, Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [Nt.Wd.num{b}]), {==}, {==}), (Half(x, n, c1, p, A.Sh.wd(t, b1)), (Nt.Wd.num{0n}, (s2, (e1, (r1, (Half(y, n, c2, p, A.Sh.wd(u, b2)), (Nt.Wd.num{0n}, (s3, (e2, (r2, ([Nt.Wd.adr{b}, Nt.Wd.num{two}, A.Sh.wd(t, b1)], (e3, h)))))))))))))}

def body.does(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +t: A.Sh, +b1: Nat, +m1: Nat, +n: Nat, +a2: Nat, +u: A.Sh, +b2: Nat, +m2: Nat, +n2: Nat, +z: Nat, +w: Nt.Wd, +s: Nt.State, +t0: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, e: {Nt.State.exps(s, Body.size(), Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, Nil{})) == Some{[Nt.Wd.num{z}]} : Maybe<&2, List<&2, Nt.Wd>>}, room: {Arg.Room.run(q, z, s, fs) == Nt.Res.ret{w, t0} : Nt.Res},
  h: D.Does(Body.if(), q, Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [w]), t0, fs, r)) -> D.Does(Body(), q, Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, Nil{}), s, fs, r):
  ([Nt.Wd.num{z}], (w, (t0, (e, (room, h)))))

# The elements
# ------------

def in.app(+r: Nat, xs: List<&2, A.Row()>, +ys: List<&2, A.Row()>, +ws: List<&2, Nt.Wd>, +a: Nat, h: A.Els.in(r, xs, ws, a), g: A.Els.in(r, ys, ws, Nat.add(Nat.mul(A.Els.len(xs), 1n+r), a))) -> A.Els.in(r, At.Els.app(xs, ys), ws, a):
  match xs h:
    case Nil{} _:
      g
    case Con{A.El{+w, +m}, +rest} Tuple{i, Tuple{j, more}}:
      +n = Nat.mul(A.Els.len(rest), 1n+r)
      (i, (j, in.app(r, rest, ys, ws, 1n+Nat.add(r, a), more, (%L.ring([n, a, r], L.P{L.C{1n}, L.P{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}}, L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.V{2n}, L.V{1n}}}}, {==}, {==}) : A.Els.in(r, ys, ws, _); g))))

# the loop over the second half leaves the first one
def loop.two(+r: Nat, +ds: List<&2, A.Blk>, +max: Nat, +m: Nat, +b: Nat, +s: Nt.State, +t: Nt.State, +f: Nt.Wd, +g: Nt.Wd, +es: List<&2, A.Row()>, +fs: List<&2, A.Row()>, +a: Nat, +fine: A.Els.fine(r, es), +ea: {Nat.add(Nat.mul(A.Els.len(es), 1n+r), 2n+b) == a : Nat}, +fit: Sp.Le(Nat.add(Nat.mul(A.Els.len(fs), 1n+r), a), Nat.add(m, b)), h: Ac.Loop(r, ds, max, m, b, f, g, es), l: Af.Filled(r, s, t, g, fs, a)) ->
  Sp.And(As.Moves(s, t), Ac.Loop(r, ds, max, m, b, f, Nt.State.flat(t), At.Els.app(es, fs))):
  (flat, (e, (place, els))) = h
  (mv, (+ps, (has0, (+ins, els2)))) = l
  +x = Nat.mul(A.Els.len(es), 1n+r)
  +hi = Nat.add(Nat.mul(A.Els.len(fs), 1n+r), a)
  +g2 = Nt.State.flat(t)
  +has = {has0 : Aw.Has(g, ps, g2)}
  +ew = {L.fst({Nt.Flat.ws(g2) == Am.Puts(ps, Nt.Flat.ws(g)) : List<&2, Nt.Wd>}, {Nt.Flat.pages(g2) == Nt.Flat.pages(g) : Nat}, has) : {Nt.Flat.ws(g2) == Am.Puts(ps, Nt.Flat.ws(g)) : List<&2, Nt.Wd>}}
  +ba = {(%ea : Sp.Le(2n+b, _); L.lin([b, x], L.P{L.C{2n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}, [], Unit{}, {==})) : Sp.Le(2n+b, a)}
  +old = {(%Equal.sym(List<&2, Nt.Wd>, Nt.Flat.ws(g2), Am.Puts(ps, Nt.Flat.ws(g)), ew) : A.Els.in(r, es, _, 2n+b);
    Am.els.out(r, es, ps, Nt.Flat.ws(g), 2n+b, a, 2n+b, K.le.refl(2n+b), L.le.eq(Nat.add(x, 2n+b), a, ea), Au.out.below(ps, a, hi, 2n+b, a, K.le.refl(a), ins), fine, els)) : A.Els.in(r, es, Nt.Flat.ws(g2), 2n+b)}
  (mv, Ac.loop.is(r, ds, max, m, b, f, g2, At.Els.app(es, fs), in.app(r, es, fs, Nt.Flat.ws(g2), 2n+b, old, (%Equal.sym(Nat, Nat.add(x, 2n+b), a, ea) : A.Els.in(r, fs, Nt.Flat.ws(g2), _); els2)),
    Ac.loop.puts(ds, max, m, b, f, g, g2, ps, a, hi, has, ba, fit, ins, e, place, flat)))

def join.tree(+t: A.Sh, +k: Nat, +s1: Nat, +ea1: List<&2, A.Row()>, +s2: Nat, +ea2: List<&2, A.Row()>, +p: Nat) ->
  {A.Node.tree(A.Els.tree(t, k, s1, ea1), A.Els.tree(t, k, s2, ea2)) == A.Els.tree(t, 1n+k, 0n, At.Els.app(At.Els.cut(Nt.Flat.size(k), s1, ea1, p), At.Els.cut(Nt.Flat.size(k), s2, ea2, p))) : Sp.Tree}:
  +n = Nt.Flat.size(k)
  +xs = At.Els.cut(n, s1, ea1, p)
  +ys = At.Els.cut(n, s2, ea2, p)
  +le = L.le.eq(Nat.add(n, 0n), n, K.add.zero(n))
  +lx = {At.cut.len(n, s1, ea1, p) : {A.Els.len(xs) == n : Nat}}
  At.node.eq(A.Els.tree(t, k, s1, ea1), A.Els.tree(t, k, s2, ea2), A.Els.tree(t, k, 0n, At.Els.app(xs, ys)), A.Els.tree(t, k, Nat.add(n, 0n), At.Els.app(xs, ys)),
    Equal.trans(Sp.Tree, A.Els.tree(t, k, s1, ea1), A.Els.tree(t, k, 0n, xs), A.Els.tree(t, k, 0n, At.Els.app(xs, ys)), Equal.sym(Sp.Tree, A.Els.tree(t, k, 0n, xs), A.Els.tree(t, k, s1, ea1), At.tree.cut(t, k, n, s1, ea1, p, 0n, le)),
      Equal.sym(Sp.Tree, A.Els.tree(t, k, 0n, At.Els.app(xs, ys)), A.Els.tree(t, k, 0n, xs), At.tree.low(t, k, xs, ys, 0n, (%Equal.sym(Nat, A.Els.len(xs), n, lx) : Sp.Le(Nat.add(n, 0n), _); le)))),
    Equal.trans(Sp.Tree, A.Els.tree(t, k, s2, ea2), A.Els.tree(t, k, 0n, ys), A.Els.tree(t, k, Nat.add(n, 0n), At.Els.app(xs, ys)), Equal.sym(Sp.Tree, A.Els.tree(t, k, 0n, ys), A.Els.tree(t, k, s2, ea2), At.tree.cut(t, k, n, s2, ea2, p, 0n, le)),
      Equal.sym(Sp.Tree, A.Els.tree(t, k, Nat.add(n, 0n), At.Els.app(xs, ys)), A.Els.tree(t, k, 0n, ys), (%lx : {A.Els.tree(t, k, Nat.add(_, 0n), At.Els.app(xs, ys)) == A.Els.tree(t, k, 0n, ys) : Sp.Tree}; At.tree.high(t, k, xs, ys, 0n)))))

# The body with memory
# --------------------

# the 2^k elements from s on of the version a, which has the elements ea of the shape t: it is in the block x at b
def Side(+ds: List<&2, A.Blk>, +k: Nat, +t: A.Sh, +b: Nat, +x: A.Blk, +a: Nat, +s: Nat, +ea: List<&2, A.Row()>) -> Data:
  Sp.And(Af.Source(ds, t, b, x, a, ea), Sp.And(Sp.Le(Nat.add(Nt.Flat.size(k), s), A.Els.len(ea)), Sp.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea))))

def Z(+k: Nat, +t: A.Sh, +s1: Nat, +ea1: List<&2, A.Row()>, +u: A.Sh, +s2: Nat, +ea2: List<&2, A.Row()>) -> Sp.Tree:
  A.Node.tree(A.Els.tree(t, k, s1, ea1), A.Els.tree(u, k, s2, ea2))

def Both(+k: Nat, +s1: Nat, +ea1: List<&2, A.Row()>, +s2: Nat, +ea2: List<&2, A.Row()>, +p: Nat) -> List<&2, A.Row()>:
  At.Els.app(At.Els.cut(Nt.Flat.size(k), s1, ea1, p), At.Els.cut(Nt.Flat.size(k), s2, ea2, p))

def Pt(+t: A.Sh, +k: Nat, +b: Nat) -> Nat:
  Ase.First(t, Nt.Flat.size(1n+k), b)

def join.fresh(+t: A.Sh, +k: Nat, +s1: Nat, +ea1: List<&2, A.Row()>, +s2: Nat, +ea2: List<&2, A.Row()>, +b: Nat, +sh: A.Sh.fine(t), +deep: Sp.Le(1n+k, Nt.Flat.depth()), +l1: Sp.Le(Nat.add(Nt.Flat.size(k), s1), A.Els.len(ea1)), +f1: A.Els.fine(A.Sh.r(t), ea1), +l2: Sp.Le(Nat.add(Nt.Flat.size(k), s2), A.Els.len(ea2)), +f2: A.Els.fine(A.Sh.r(t), ea2)) ->
  Ase.Fresh(t, 1n+k, Both(k, s1, ea1, s2, ea2, Pt(t, k, b)), b):
  +n = Nt.Flat.size(k)
  +r = A.Sh.r(t)
  +p = Pt(t, k, b)
  +xs = At.Els.cut(n, s1, ea1, p)
  +ys = At.Els.cut(n, s2, ea2, p)
  (sh, (deep, (Equal.trans(Nat, A.Els.len(At.Els.app(xs, ys)), Nat.add(A.Els.len(xs), A.Els.len(ys)), Nt.Flat.size(1n+k), At.app.len(xs, ys),
      (%Equal.sym(Nat, A.Els.len(xs), n, At.cut.len(n, s1, ea1, p)) : {Nat.add(_, A.Els.len(ys)) == Nt.Flat.size(1n+k) : Nat}; %Equal.sym(Nat, A.Els.len(ys), n, At.cut.len(n, s2, ea2, p)) : {Nat.add(n, _) == Nt.Flat.size(1n+k) : Nat};
        Equal.sym(Nat, Nt.Flat.size(1n+k), Nat.add(n, n), At.double.add(n)))),
    (Ad2.app.marked(xs, ys, p, Ad2.cut.marked(n, s1, ea1, p), Ad2.cut.marked(n, s2, ea2, p)), Ad2.app.fine(r, xs, ys, Ad2.cut.fine(r, n, s1, ea1, p, f1, l1), Ad2.cut.fine(r, n, s2, ea2, p, f2, l2))))))

# Ad2.Gives with P in place of the equation on the result
def GP(-P: @+r: Nt.Res -> Data, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +k: Nat, +z: Sp.Tree) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, xs => Sp.And(P(Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, t}),
    Sp.And(As.Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), xs, max), Sp.And(A.Dir.after(ds, xs), A.Arr(xs, a, 0n, k, z))))))))

def gp.of(-P: @+r: Nt.Res -> Data, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +t: Nt.State, +r: Nt.Res, +k: Nat, +z: Sp.Tree, mv: As.Moves(s, t), h: Ad2.Gives(ds, max, t, r, k, z), g: @+x: Nt.Res -> {r == x : Nt.Res} -> P(x)) -> GP(P, ds, max, s, k, z):
  (+a, (+v, (+xs, (e, (m2, rest))))) = h
  (a, (v, (xs, (g(Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, v}, e), (As.moves.trans(s, t, v, mv, m2), rest)))))

def j.gp(+c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree, mv: As.Moves(s, t), h: GP(r => D.Does(c, q, ls, t, fs, r), ds, max, t, k, z)) -> J(c, q, ls, t, fs, ds, max, s, x, y, k, z):
  (+a, (+v, (+xs, (e, (m2, rest))))) = h
  (Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, v}, (e, Inr{(a, (v, (xs, ({==}, (As.moves.trans(s, t, v, mv, m2), rest)))))}))

# after the second loop
def join.last(+q: Nat, +tt: A.Sh, +b1: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.Row()>, +s2: Nat, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +t: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +found: Ase.Seal.found(fs), -P: @+r: Nt.Res -> Data, +ra: Nt.Res, +a: Nat, +f: Nt.Wd,
  +b: Nat, +fit: Sp.Le(Nat.add(Nat.mul(Nt.Flat.size(k), 1n+A.Sh.r(tt)), a), Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b)), fresh: Ase.Fresh(tt, 1n+k, Both(k, s1, ea1, s2, ea2, Pt(tt, k, b)), b), +fx: A.Els.fine(A.Sh.r(tt), At.Els.cut(Nt.Flat.size(k), s1, ea1, Pt(tt, k, b))), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b), A.Flat.end(f)),
  mv: As.Moves(t, u), lp: Ac.Loop(A.Sh.r(tt), ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, Nt.State.flat(u), At.Els.cut(Nt.Flat.size(k), s1, ea1, Pt(tt, k, b))),
  +ea: {Nat.add(Nat.mul(A.Els.len(At.Els.cut(Nt.Flat.size(k), s1, ea1, Pt(tt, k, b))), 1n+A.Sh.r(tt)), 2n+b) == a : Nat},
  h: Af.Ended(A.Sh.r(tt), u, Nt.State.flat(u), At.Els.cut(Nt.Flat.size(k), s2, ea2, Pt(tt, k, b)), a, ra),
  g: @+u2: Nt.State -> @+x: Nt.Res -> {ra == Nt.Res.ret{Nt.Wd.num{0n}, u2} : Nt.Res} -> {Ase.Seal.run(1n+q, b, Nt.Flat.size(1n+k), tt, b1, u2, fs) == x : Nt.Res} -> P(x)) -> GP(P, ds, max, t, 1n+k, Z(k, tt, s1, ea1, tt, s2, ea2)):
  (+u2, (+e, fd)) = h
  +n = Nt.Flat.size(k)
  +r = A.Sh.r(tt)
  +p = Pt(tt, k, b)
  +xs = At.Els.cut(n, s1, ea1, p)
  +ys = At.Els.cut(n, s2, ea2, p)
  +es = Both(k, s1, ea1, s2, ea2, p)
  +z = Z(k, tt, s1, ea1, tt, s2, ea2)
  +l2 = {loop.two(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, u, u2, f, Nt.State.flat(u), xs, ys, a, fx, ea, (%Equal.sym(Nat, A.Els.len(ys), n, At.cut.len(n, s2, ea2, p)) : Sp.Le(Nat.add(Nat.mul(_, 1n+r), a), Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b)); fit), lp, fd) : Sp.And(As.Moves(u, u2), Ac.Loop(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, Nt.State.flat(u2), es))}
  gp.of(P, ds, max, t, u2, Ase.Seal.run(1n+q, b, Nt.Flat.size(1n+k), tt, b1, u2, fs), 1n+k, z, As.moves.trans(t, u, u2, mv, L.fst(As.Moves(u, u2), Ac.Loop(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, Nt.State.flat(u2), es), l2)),
    Ac.loop.seal(q, tt, b1, 1n+k, es, z, ds, max, b, u2, f, Nt.State.flat(u2), fs, found, {==}, c, fresh, hi, join.tree(tt, k, s1, ea1, s2, ea2, p), L.snd(As.Moves(u, u2), Ac.Loop(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, Nt.State.flat(u2), es), l2)),
    +x => i => g(u2, x, e, i))

# where the second half starts, and that it fits
def Spans(+t: A.Sh, +k: Nat, +b: Nat, +end: Nat, +q: Nat) -> Data:
  +n = Nt.Flat.size(k)
  +r = A.Sh.r(t)
  Sp.And(Sp.Le(Nat.add(Nat.mul(n, 1n+r), Ag.Place(r, n, b)), end), Sp.And({Nt.Nat.fits(Pt(t, k, b)) == True{} : Bool}, Sp.Le(2n+Nat.add(n, end), 1n+q)))

# the second loop
def join.next(+q: Nat, +tt: A.Sh, +b1: Nat, +b2: Nat, +x2: A.Blk, +k: Nat, +a2: Nat, +s1: Nat, +ea1: List<&2, A.Row()>, +s2: Nat, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>, +fa: Af.All.found(fs), +found: Ase.Seal.found(fs), -P: @+r: Nt.Res -> Data, +ra: Nt.Res, +f: Nt.Wd,
  +hf: {Nt.State.flat(t) == f : Nt.Wd}, +flat: A.Flat.is(f, ds, max), +b: Nat, +place: Af.Place(ds, Nt.Flat.ws(f), Ase.Size(tt, Nt.Flat.size(1n+k)), b), +one: Sp.Le(Nat.add(Nat.mul(Nt.Flat.size(k), 1n+A.Sh.r(tt)), 2n+b), Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b)), +fit: Sp.Le(Nat.add(Nat.mul(Nt.Flat.size(k), 1n+A.Sh.r(tt)), Ag.Place(A.Sh.r(tt), Nt.Flat.size(k), b)), Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b)), +fresh: Ase.Fresh(tt, 1n+k, Both(k, s1, ea1, s2, ea2, Pt(tt, k, b)), b), +fx: A.Els.fine(A.Sh.r(tt), At.Els.cut(Nt.Flat.size(k), s1, ea1, Pt(tt, k, b))), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +hi: Sp.Le(Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b), A.Flat.end(f)), +from: Af.Source(ds, tt, b2, x2, a2, ea2), +l2: Sp.Le(Nat.add(Nt.Flat.size(k), s2), A.Els.len(ea2)), +sps: Spans(tt, k, b, A.Flat.end(f), q),
  h: Af.Ended(A.Sh.r(tt), t, f, At.Els.cut(Nt.Flat.size(k), s1, ea1, Pt(tt, k, b)), 2n+b, ra),
  g: @+u: Nt.State -> @+u2: Nt.State -> @+z: Nt.Res -> {ra == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res} -> {Af.All.run(1n+q, Nt.Wd.arr{a2, s2, k}, 0n, Nt.Flat.size(k), Ag.Place(A.Sh.r(tt), Nt.Flat.size(k), b), Pt(tt, k, b), tt, b2, u, fs) == Nt.Res.ret{Nt.Wd.num{0n}, u2} : Nt.Res} ->
    {Ase.Seal.run(1n+q, b, Nt.Flat.size(1n+k), tt, b1, u2, fs) == z : Nt.Res} -> P(z)) -> GP(P, ds, max, t, 1n+k, Z(k, tt, s1, ea1, tt, s2, ea2)):
  (_, (+pf, +steps)) = sps
  (+u, (+e, fd)) = h
  +n = Nt.Flat.size(k)
  +r = A.Sh.r(tt)
  +p = Pt(tt, k, b)
  +a = Ag.Place(r, n, b)
  +xs = At.Els.cut(n, s1, ea1, p)
  +m = Ase.Size(tt, Nt.Flat.size(1n+k))
  +g1 = Nt.State.flat(u)
  +lp = {Ac.loop.of(r, ds, max, m, b, t, u, f, xs, (%Equal.sym(Nat, A.Els.len(xs), n, At.cut.len(n, s1, ea1, p)) : Sp.Le(Nat.add(Nat.mul(_, 1n+r), 2n+b), Nat.add(m, b)); one), place, flat, fd) : Sp.And(As.Moves(t, u), Ac.Loop(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, g1, xs))}
  +l1 = {L.snd(As.Moves(t, u), Ac.Loop(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, g1, xs), lp) : Ac.Loop(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, g1, xs)}
  +fl = {Ac.loop.flat(r, ds, max, m, b, f, g1, xs, l1) : A.Flat.is(g1, ds, max)}
  +pl = {Ac.loop.place(r, ds, max, m, b, f, g1, xs, l1) : Af.Place(ds, Nt.Flat.ws(g1), m, b)}
  +top = Nat.add(m, b)
  +low = {L.lin([b, Nat.mul(n, 1n+r)], L.P{L.C{2n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}, [], Unit{}, {==}) : Sp.Le(2n+b, a)}
  +eg = {Equal.sym(Nat, A.Flat.end(g1), A.Flat.end(f), Ac.loop.end(r, ds, max, m, b, f, g1, xs, l1)) : {A.Flat.end(f) == A.Flat.end(g1) : Nat}}
  +w = {Nt.Wd.arr{a2, s2, k} : Nt.Wd}
  join.last(q, tt, b1, k, s1, ea1, s2, ea2, ds, max, t, u, fs, found, P, Af.All.run(1n+q, w, 0n, n, a, p, tt, b2, u, fs), a, f, b, fit, fresh, fx, c, hi, L.fst(As.Moves(t, u), Ac.Loop(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, g1, xs), lp), l1,
    (%Equal.sym(Nat, A.Els.len(xs), n, At.cut.len(n, s1, ea1, p)) : {Nat.add(Nat.mul(_, 1n+r), 2n+b) == a : Nat}; {==}),
    Af.all.run(1n+q, n, top, a2, s2, k, 0n, n, a, p, tt, b2, x2, ds, ea2, max, u, g1, fs, fa, {==}, (%eg : Ft.Cap(Sp.Pages.most(), _); c), fl, from, Af.place.free(ds, Nt.Flat.ws(g1), m, b, a, top, low, K.le.refl(top), pl),
      Af.apart.up(Nat.add(A.Blk.size(x2), b2), b2, 2n+b, a, top, low, Arg.place.apart(ds, Nt.Flat.ws(g1), m, b, tt, b2, x2, a2, ea2, from, pl)), K.add.zero(n), fit, (%eg : Sp.Le(top, _); hi), l2, pf, (%eg : Sp.Le(2n+Nat.add(n, _), 1n+q); steps)),
    +u2 => +z => e2 => i => g(u, u2, z, e, e2, i))

# there is memory
def join.some(+q: Nat, +tt: A.Sh, +b1: Nat, +b2: Nat, +x1: A.Blk, +x2: A.Blk, +a1: Nat, +m1: Nat, +a2: Nat, +m2: Nat, +n2: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.Row()>, +s2: Nat, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +t: Nt.State, +fs: List<&2, Nt.Fun>, +fa: Af.All.found(fs), +found: Ase.Seal.found(fs), +f: Nt.Wd,
  +hf: {Nt.State.flat(t) == f : Nt.Wd}, +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(f, ds, max), +b: Nat, +place: Af.Place(ds, Nt.Flat.ws(f), Ase.Size(tt, Nt.Flat.size(1n+k)), b), +deep: Sp.Le(1n+k, Nt.Flat.depth()), +hi: Sp.Le(Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b), A.Flat.end(f)), +steps: Sp.Le(Ac.Steps(max), 2n+q),
  +o1: Side(ds, k, tt, b1, x1, a1, s1, ea1), +o2: Side(ds, k, tt, b2, x2, a2, s2, ea2), mv: As.Moves(s, t)) ->
  J(Body.if(), 1n+q, Lb(Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, a1, tt, b1, m1, Nt.Flat.size(k), a2, tt, b2, m2, n2, [Nt.Wd.num{b}]), t, fs, ds, max, s, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, 1n+k, Z(k, tt, s1, ea1, tt, s2, ea2)):
  (+from1, (+l1, (+sh, +f1))) = o1
  (+from2, (+l2, (_, +f2))) = o2
  +x = {Nt.Wd.arr{a1, s1, k} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, k} : Nt.Wd}
  +n = Nt.Flat.size(k)
  +r = A.Sh.r(tt)
  +two = Nt.Flat.size(1n+k)
  +end = A.Flat.end(f)
  +p = Pt(tt, k, b)
  +a = Ag.Place(r, n, b)
  +xx = Nat.mul(two, 1n+r)
  +yy = Nat.mul(two, 2n+r)
  +x0 = Nat.mul(n, 1n+r)
  +et = {Equal.sym(Nat, two, Nat.add(n, n), At.double.add(n)) : {Nat.add(n, n) == two : Nat}}
  +nt = {L.le.eq(Nat.add(x0, x0), xx, Equal.trans(Nat, Nat.add(x0, x0), Nat.mul(Nat.add(n, n), 1n+r), xx, Equal.sym(Nat, Nat.mul(Nat.add(n, n), 1n+r), Nat.add(x0, x0), L.mul.add(n, n, 1n+r)), (%et : {Nat.mul(Nat.add(n, n), 1n+r) == Nat.mul(_, 1n+r) : Nat}; {==}))) : Sp.Le(Nat.add(x0, x0), xx)}
  +nx = {Ace.mul.up(n, r) : Sp.Le(n, x0)}
  +tx = {Ace.mul.up(two, r) : Sp.Le(two, xx)}
  +c = As.flat.cap(f, ds, max, hm, flat)
  +hz = {hi : Sp.Le(Nat.add(Nat.add(4n+r, Nat.add(yy, xx)), b), end)}
  +mo = {Ad2.end.most(f, ds, max, flat) : Sp.Le(end, Ad2.Most(max))}
  +i2 = {L.lin([b, end, r, xx, yy], L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}) : Sp.Le(Nat.add(r, Ag.Place(r, two, b)), end)}
  +ij = {L.lin([b, end, r, xx, yy, x0], L.P{L.V{2n}, L.P{L.V{5n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{5n}, L.V{5n}}, L.V{3n}}], (hz, (nt, Unit{})), {==}) : Sp.Le(Nat.add(r, Ag.Place(r, n, b)), end)}
  +i0 = {L.lin([b, end, r, xx, yy], L.P{L.V{2n}, L.P{L.C{2n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}) : Sp.Le(Nat.add(r, Ag.Place(r, 0n, b)), end)}
  +fb = {Ft.below(b, end, c, L.lin([b, end, r, xx, yy], L.V{0n}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})) : {Nt.Nat.fits(b) == True{} : Bool}}
  +f3 = {Ft.below(two, end, c, L.lin([b, end, r, xx, yy, two], L.V{5n}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}, L.F{L.V{5n}, L.V{3n}}], (hz, (tx, Unit{})), {==})) : {Nt.Nat.fits(two) == True{} : Bool}}
  +pf = {Ft.below(p, end, c, L.lin([b, end, r, xx, yy], L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})) : {Nt.Nat.fits(p) == True{} : Bool}}
  +fit = {(c, (Ac.sh.fits(tt, sh), (et, (f3, (ij, i2))))) : Fits(tt, n, two, b, end)}
  +st = {L.lin([b, end, r, xx, yy, x0, n, q, Ad2.Most(max)], L.P{L.C{2n}, L.P{L.V{6n}, L.V{1n}}}, L.P{L.C{1n}, L.V{7n}}, [L.F{L.P{L.V{8n}, L.P{L.V{8n}, L.C{8n}}}, L.P{L.C{2n}, L.V{7n}}}, L.F{L.V{1n}, L.V{8n}}, L.F{L.V{1n}, L.V{8n}}, L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{5n}, L.V{5n}}, L.V{3n}}, L.F{L.V{6n}, L.V{5n}}], (steps, (mo, (mo, (hz, (nt, (nx, Unit{})))))), {==}) : Sp.Le(2n+Nat.add(n, end), 1n+q)}
  +ha = {L.lin([b, end, r, xx, yy, x0], L.P{L.V{5n}, L.P{L.V{5n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{5n}, L.V{5n}}, L.V{3n}}], (hz, (nt, Unit{})), {==}) : Sp.Le(Nat.add(x0, a), end)}
  +m = Ase.Size(tt, two)
  +top = Nat.add(m, b)
  +one = {L.lin([b, r, xx, yy, x0], L.P{L.V{4n}, L.P{L.C{2n}, L.V{0n}}}, L.P{L.P{L.P{L.C{4n}, L.V{1n}}, L.P{L.V{3n}, L.V{2n}}}, L.V{0n}}, [L.F{L.P{L.V{4n}, L.V{4n}}, L.V{2n}}], (nt, Unit{}), {==}) : Sp.Le(Nat.add(x0, 2n+b), top)}
  +both = {L.lin([b, r, xx, yy, x0], L.P{L.V{4n}, L.P{L.V{4n}, L.P{L.C{2n}, L.V{0n}}}}, L.P{L.P{L.P{L.C{4n}, L.V{1n}}, L.P{L.V{3n}, L.V{2n}}}, L.V{0n}}, [L.F{L.P{L.V{4n}, L.V{4n}}, L.V{2n}}], (nt, Unit{}), {==}) : Sp.Le(Nat.add(x0, a), top)}
  +l = Lb(x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, [Nt.Wd.num{b}])
  +z = Z(k, tt, s1, ea1, tt, s2, ea2)
  j.gp(Body.if(), 1n+q, l, t, fs, ds, max, s, x, y, 1n+k, z, mv,
    join.next(q, tt, b1, b2, x2, k, a2, s1, ea1, s2, ea2, ds, max, t, fs, fa, found, r => D.Does(Body.if(), 1n+q, l, t, fs, r), Af.All.run(1n+q, x, 0n, n, 2n+b, p, tt, b1, t, fs), f, hf, flat, b, place, one, both, join.fresh(tt, k, s1, ea1, s2, ea2, b, sh, deep, l1, f1, l2, f2), Ad2.cut.fine(r, n, s1, ea1, p, f1, l1), c, hi, from2, l2, (ha, (pf, st)),
      Af.all.run(1n+q, n, top, a1, s1, k, 0n, n, 2n+b, p, tt, b1, x1, ds, ea1, max, t, f, fs, fa, hf, c, flat, from1, Af.place.free(ds, Nt.Flat.ws(f), m, b, 2n+b, top, K.le.refl(2n+b), K.le.refl(top), place), Arg.place.apart(ds, Nt.Flat.ws(f), m, b, tt, b1, x1, a1, ea1, from1, place), K.add.zero(n), one, hi, l1, pf, st),
      +u => +u2 => +w => e1 => e2 => i => body.yes(1n+q, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, b, two, 2n+b, a, p, t, u, u2, fs, w,
        one.args(t, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, b, two, end, fit, i0), e1, other.args(u, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, b, two, end, fit, ij), e2, last.args(u2, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, b, two, et, f3, fb), i)))

def body.j(+q: Nat, +tt: A.Sh, +b1: Nat, +b2: Nat, +x1: A.Blk, +x2: A.Blk, +a1: Nat, +m1: Nat, +a2: Nat, +m2: Nat, +n2: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.Row()>, +s2: Nat, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +fa: Af.All.found(fs), +found: Ase.Seal.found(fs),
  +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +deep: Sp.Le(1n+k, Nt.Flat.depth()), +steps: Sp.Le(Ac.Steps(max), 2n+q), +fr: {Nt.Nat.fits(A.Sh.r(tt)) == True{} : Bool}, +fits: {Nt.Nat.fits(A.Block.size(A.Sh.r(tt), Nt.Flat.size(1n+k))) == True{} : Bool}, +o1: Side(ds, k, tt, b1, x1, a1, s1, ea1), +o2: Side(ds, k, tt, b2, x2, a2, s2, ea2),
  +sp: Space(s, Node(), [Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}]), h: Arg.Roomed(ds, max, A.Block.size(A.Sh.r(tt), Nt.Flat.size(1n+k)), s, Arg.Room.run(1n+q, A.Block.size(A.Sh.r(tt), Nt.Flat.size(1n+k)), s, fs))) ->
  J(Body(), 1n+q, Lb(Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, a1, tt, b1, m1, Nt.Flat.size(k), a2, tt, b2, m2, n2, Nil{}), s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, 1n+k, Z(k, tt, s1, ea1, tt, s2, ea2)):
  match h:
    case Tuple{+w, Tuple{+t, Tuple{ra, Tuple{+mv, Tuple{is0, Inl{+e}}}}}}:
      +x = {Nt.Wd.arr{a1, s1, k} : Nt.Wd}
      +y = {Nt.Wd.arr{a2, s2, k} : Nt.Wd}
      +n = Nt.Flat.size(k)
      +two = Nt.Flat.size(1n+k)
      +z = A.Block.size(A.Sh.r(tt), two)
      +zt = Z(k, tt, s1, ea1, tt, s2, ea2)
      +et = {Equal.sym(Nat, two, Nat.add(n, n), At.double.add(n)) : {Nat.add(n, n) == two : Nat}}
      +r1 = {(%e : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{_, t} : Nt.Res}; ra) : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}}
      +o = {[Nt.Wd.adr{a1}, A.Sh.wd(tt, b1), Nt.Wd.num{m1}, Nt.Wd.num{n}, Nt.Wd.adr{a2}, A.Sh.wd(tt, b2), Nt.Wd.num{m2}, Nt.Wd.num{n2}, Nt.Wd.none{}] : List<&2, Nt.Wd>}
      j.map(Rt.Ins.node(11n), Body(), 1n+q, Con{x, Con{y, o}}, Lb(x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, Nil{}), t, s, fs, ds, max, s, x, y, 1n+k, zt, node.j(11n, 1n+q, o, t, fs, ds, max, s, x, y, 1n+k, zt, mv, is0, +v => {==}, sp),
        +r => g => body.does(1n+q, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, z, Nt.Wd.none{}, s, t, fs, r, room.args(s, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, two, et, fr, fits), r1, body.no(1n+q, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, t, fs, r, g)))
    case Tuple{+w, Tuple{+t, Tuple{ra, Tuple{+mv, Tuple{is0, Inr{Tuple{+b, Tuple{+e, Tuple{place, le0}}}}}}}}}:
      +le = {le0 : Sp.Le(Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b), A.Flat.end(Nt.State.flat(t)))}
      +x = {Nt.Wd.arr{a1, s1, k} : Nt.Wd}
      +y = {Nt.Wd.arr{a2, s2, k} : Nt.Wd}
      +n = Nt.Flat.size(k)
      +two = Nt.Flat.size(1n+k)
      +z = A.Block.size(A.Sh.r(tt), two)
      +et = {Equal.sym(Nat, two, Nat.add(n, n), At.double.add(n)) : {Nat.add(n, n) == two : Nat}}
      +r1 = {(%e : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{_, t} : Nt.Res}; ra) : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.num{b}, t} : Nt.Res}}
      j.map(Body.if(), Body(), 1n+q, Lb(x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, [Nt.Wd.num{b}]), Lb(x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, Nil{}), t, s, fs, ds, max, s, x, y, 1n+k, Z(k, tt, s1, ea1, tt, s2, ea2),
        join.some(q, tt, b1, b2, x1, x2, a1, m1, a2, m2, n2, k, s1, ea1, s2, ea2, ds, max, s, t, fs, fa, found, Nt.State.flat(t), {==}, hm, is0, b, place, deep, le, steps, o1, o2, mv),
        +r => g => body.does(1n+q, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, z, Nt.Wd.num{b}, s, t, fs, r, room.args(s, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, two, et, fr, fits), r1, g))

# The function Rt.array.join
# --------------------------

def Join.run(+k: Nat, +x: Nt.Wd, +y: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.join()}, [x, y], s, fs)

def Join.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.join()}) == Some{Rt.Fun.array.join()} : Maybe<&2, Nt.Fun>}, Sp.And(Arg.Room.found(fs), Sp.And(Af.All.found(fs), Ase.Seal.found(fs))))

def Join.third() -> Nt.Ins:
  Rt.If.alike(Rt.L(3n), Rt.L(7n), Body(), Rt.Ins.node(10n))

def Join.second() -> Nt.Ins:
  Rt.If.whole(Rt.L(1n), 6n, Join.third(), Rt.Ins.node(10n))

def Join.first() -> Nt.Ins:
  Rt.If.whole(Rt.L(0n), 2n, Join.second(), Rt.Ins.node(6n))

def join.head(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.join()}) == Some{Rt.Fun.array.join()} : Maybe<&2, Nt.Fun>}, h: D.Does(Join.first(), q, [x, y], s, fs, r)) -> {Join.run(1n+q, x, y, s, fs) == r : Nt.Res}:
  D.fun.run(Rt.Fun.array.join(), q, [x, y], s, fs, r, found, {==}, h)

def Halves(+ds: List<&2, A.Blk>, +k: Nat, +a1: Nat, +s1: Nat, +t: A.Sh, +ea1: List<&2, A.Row()>, +a2: Nat, +s2: Nat, +u: A.Sh, +ea2: List<&2, A.Row()>) -> Data:
  Sp.And(Sp.And(A.Dir.sees(ds, a1, t, ea1), Sp.Le(Nat.add(Nt.Flat.size(k), s1), A.Els.len(ea1))), Sp.And(A.Dir.sees(ds, a2, u, ea2), Sp.Le(Nat.add(Nt.Flat.size(k), s2), A.Els.len(ea2))))

# what is known at the start, but for the halves
def Start(+q: Nat, +k: Nat, +x: Nt.Wd, +y: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(Sp.And(Arg.Room.found(fs), Sp.And(Af.All.found(fs), Ase.Seal.found(fs))), Sp.And(Sp.Le(max, U32.to_nat(Sp.Pages.most())), Sp.And({Sp.State.max(s) == max : Nat}, Sp.And(A.Flat.is(Nt.State.flat(s), ds, max),
    Sp.And(Sp.Le(1n+k, Nt.Flat.depth()), Sp.And(Sp.Le(Ac.Steps(max), 2n+q), Space(s, Node(), [x, y])))))))

def body.start(+q: Nat, +tt: A.Sh, +b1: Nat, +b2: Nat, +x1: A.Blk, +x2: A.Blk, +a1: Nat, +m1: Nat, +a2: Nat, +m2: Nat, +n2: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.Row()>, +s2: Nat, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o1: Side(ds, k, tt, b1, x1, a1, s1, ea1), +o2: Side(ds, k, tt, b2, x2, a2, s2, ea2), +sh: A.Sh.fine(tt), h: Start(q, k, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, ds, max, s, fs)) ->
  J(Body(), 1n+q, Lb(Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, a1, tt, b1, m1, Nt.Flat.size(k), a2, tt, b2, m2, n2, Nil{}), s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, 1n+k, Z(k, tt, s1, ea1, tt, s2, ea2)):
  ((fr, (fa, fe)), (+hm, (hx, (+flat, (+deep, (+steps, sp)))))) = h
  +f = Nt.State.flat(s)
  +z = A.Block.size(A.Sh.r(tt), Nt.Flat.size(1n+k))
  +ask = Ad2.ask(tt, 1n+k, sh, deep)
  body.j(q, tt, b1, b2, x1, x2, a1, m1, a2, m2, n2, k, s1, ea1, s2, ea2, ds, max, s, fs, fa, fe, hm, deep, steps, Ac.sh.fits(tt, sh), Ft.asked(z, A.Flat.end(f), As.flat.cap(f, ds, max, hm, flat), ask), o1, o2, sp,
    Arg.room.run(1n+q, z, ds, max, fs, fr, hm, ask, s, f, {==}, hx, flat, Ac.room.steps(q, ds, max, f, flat, steps)))

def side.sh(+ds: List<&2, A.Blk>, +k: Nat, +t: A.Sh, +u: A.Sh, +b: Nat, +x: A.Blk, +a: Nat, +s: Nat, +ea: List<&2, A.Row()>, e: {t == u : A.Sh}, h: Side(ds, k, u, b, x, a, s, ea)) -> Side(ds, k, t, b, x, a, s, ea):
  %Equal.sym(A.Sh, t, u, e) : Side(ds, k, _, b, x, a, s, ea)
  h

def side.fine(+ds: List<&2, A.Blk>, +k: Nat, +t: A.Sh, +b: Nat, +x: A.Blk, +a: Nat, +s: Nat, +ea: List<&2, A.Row()>, h: Side(ds, k, t, b, x, a, s, ea)) -> A.Sh.fine(t):
  (_, (_, (e, _))) = h
  e

def side.from(+ds: List<&2, A.Blk>, +k: Nat, +t: A.Sh, +b: Nat, +x: A.Blk, +a: Nat, +s: Nat, +ea: List<&2, A.Row()>, h: Side(ds, k, t, b, x, a, s, ea)) -> Af.Source(ds, t, b, x, a, ea):
  (e, _) = h
  e

# the test of the shapes
def third.j(+q: Nat, +t: A.Sh, +u: A.Sh, +b1: Nat, +b2: Nat, +x1: A.Blk, +x2: A.Blk, +a1: Nat, +m1: Nat, +a2: Nat, +m2: Nat, +n2: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.Row()>, +s2: Nat, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o1: Side(ds, k, t, b1, x1, a1, s1, ea1), +o2: Side(ds, k, u, b2, x2, a2, s2, ea2),
  +flat: A.Flat.is(Nt.State.flat(s), ds, max), +sp: Space(s, Node(), [Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}]), +h: Start(q, k, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, ds, max, s, fs)) ->
  J(Join.third(), 1n+q, Lb(Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, a1, t, b1, m1, Nt.Flat.size(k), a2, u, b2, m2, n2, Nil{}), s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, 1n+k, Z(k, t, s1, ea1, u, s2, ea2)):
  +x = {Nt.Wd.arr{a1, s1, k} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, k} : Nt.Wd}
  +n = Nt.Flat.size(k)
  +l = Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, Nil{})
  +z = Z(k, t, s1, ea1, u, s2, ea2)
  +sh = {side.fine(ds, k, t, b1, x1, a1, s1, ea1, o1) : A.Sh.fine(t)}
  Ali.alike.run(J(Join.third(), 1n+q, l, s, fs, ds, max, s, x, y, 1n+k, z), 3n, 7n, t, b1, u, b2, Body(), Rt.Ins.node(10n), 1n+q, l, s, fs, {==}, {==}, Ac.sh.fits(t, sh), Ac.sh.fits(u, side.fine(ds, k, u, b2, x2, a2, s2, ea2, o2)),
    +e => goes => j.map(Body(), Join.third(), 1n+q, l, l, s, s, fs, ds, max, s, x, y, 1n+k, z,
      (%e : J(Body(), 1n+q, Lb(x, y, a1, t, b1, m1, n, a2, _, b2, m2, n2, Nil{}), s, fs, ds, max, s, x, y, 1n+k, Z(k, t, s1, ea1, _, s2, ea2)); body.start(q, t, b1, b2, x1, x2, a1, m1, a2, m2, n2, k, s1, ea1, s2, ea2, ds, max, s, fs, o1, side.sh(ds, k, t, u, b2, x2, a2, s2, ea2, e, o2), sh, h)), goes),
    goes => j.map(Rt.Ins.node(10n), Join.third(), 1n+q, l, l, s, s, fs, ds, max, s, x, y, 1n+k, z,
      node.j(10n, 1n+q, [Nt.Wd.adr{a1}, A.Sh.wd(t, b1), Nt.Wd.num{m1}, Nt.Wd.num{n}, Nt.Wd.adr{a2}, A.Sh.wd(u, b2), Nt.Wd.num{m2}, Nt.Wd.num{n2}], s, fs, ds, max, s, x, y, 1n+k, z, As.moves.refl(s), flat, +v => {==}, sp), goes))

def second.j(+q: Nat, +t: A.Sh, +u: A.Sh, +b1: Nat, +b2: Nat, +x1: A.Blk, +x2: A.Blk, +a1: Nat, +m1: Nat, +a2: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.Row()>, +s2: Nat, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o1: Side(ds, k, t, b1, x1, a1, s1, ea1), +o2: Side(ds, k, u, b2, x2, a2, s2, ea2),
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +dk: Sp.Le(k, Nt.Flat.depth()), +flat: A.Flat.is(Nt.State.flat(s), ds, max), +sp: Space(s, Node(), [Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}]), +kn: Start(q, k, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, ds, max, s, fs), +h: Hp.Ex(Nat, m => Hp.Ex(Nat, n => Spot(Nt.State.flat(s), a2, u, b2, m, n)))) ->
  J(Join.second(), 1n+q, [Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, Nt.Wd.adr{a1}, A.Sh.wd(t, b1), Nt.Wd.num{m1}, Nt.Wd.num{Nt.Flat.size(k)}], s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, 1n+k, Z(k, t, s1, ea1, u, s2, ea2)):
  (+m, (+n2, +spt)) = h
  +x = {Nt.Wd.arr{a1, s1, k} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, k} : Nt.Wd}
  +n = Nt.Flat.size(k)
  +z = Z(k, t, s1, ea1, u, s2, ea2)
  +l6 = {[x, y, Nt.Wd.adr{a1}, A.Sh.wd(t, b1), Nt.Wd.num{m1}, Nt.Wd.num{n}] : List<&2, Nt.Wd>}
  whole.j(1n, 6n, Join.third(), Rt.Ins.node(10n), 1n+q, l6, u, b2, m, n2, a2, s2, k, s, Nt.State.flat(s), fs, ds, max, x, y, 1n+k, z, {==}, c, dk, spt, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
    e => third.j(q, t, u, b1, b2, x1, x2, a1, m1, a2, m, n2, k, s1, ea1, s2, ea2, ds, max, s, fs, o1, o2, flat, sp, kn),
    node.j(10n, 1n+q, [Nt.Wd.adr{a1}, A.Sh.wd(t, b1), Nt.Wd.num{m1}, Nt.Wd.num{n}, Nt.Wd.adr{a2}, A.Sh.wd(u, b2), Nt.Wd.num{m}, Nt.Wd.num{n2}], s, fs, ds, max, s, x, y, 1n+k, z, As.moves.refl(s), flat, +v => {==}, sp))

def first.j(+q: Nat, +t: A.Sh, +u: A.Sh, +b1: Nat, +b2: Nat, +x1: A.Blk, +x2: A.Blk, +a1: Nat, +a2: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.Row()>, +s2: Nat, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o1: Side(ds, k, t, b1, x1, a1, s1, ea1), +o2: Side(ds, k, u, b2, x2, a2, s2, ea2),
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +dk: Sp.Le(k, Nt.Flat.depth()), +flat: A.Flat.is(Nt.State.flat(s), ds, max), +sp: Space(s, Node(), [Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}]), +kn: Start(q, k, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, ds, max, s, fs), +h: Hp.Ex(Nat, m => Hp.Ex(Nat, n => Spot(Nt.State.flat(s), a1, t, b1, m, n)))) ->
  J(Join.first(), 1n+q, [Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}], s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, 1n+k, Z(k, t, s1, ea1, u, s2, ea2)):
  (+m, (+n1, +spt)) = h
  +x = {Nt.Wd.arr{a1, s1, k} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, k} : Nt.Wd}
  +z = Z(k, t, s1, ea1, u, s2, ea2)
  whole.j(0n, 2n, Join.second(), Rt.Ins.node(6n), 1n+q, [x, y], t, b1, m, n1, a1, s1, k, s, Nt.State.flat(s), fs, ds, max, x, y, 1n+k, z, {==}, c, dk, spt, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
    e => %Equal.sym(Nat, n1, Nt.Flat.size(k), e) : J(Join.second(), 1n+q, [x, y, Nt.Wd.adr{a1}, A.Sh.wd(t, b1), Nt.Wd.num{m}, Nt.Wd.num{_}], s, fs, ds, max, s, x, y, 1n+k, z);
      second.j(q, t, u, b1, b2, x1, x2, a1, m, a2, k, s1, ea1, s2, ea2, ds, max, s, fs, o1, o2, c, dk, flat, sp, kn, spot(Nt.State.flat(s), ds, max, a2, u, ea2, b2, x2, c, flat, side.from(ds, k, u, b2, x2, a2, s2, ea2, o2))),
    node.j(6n, 1n+q, [Nt.Wd.adr{a1}, A.Sh.wd(t, b1), Nt.Wd.num{m}, Nt.Wd.num{n1}], s, fs, ds, max, s, x, y, 1n+k, z, As.moves.refl(s), flat, +v => {==}, sp))

def join.of(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree, found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.join()}) == Some{Rt.Fun.array.join()} : Maybe<&2, Nt.Fun>}, h: J(Join.first(), 1n+q, [x, y], s, fs, ds, max, s, x, y, k, z)) -> Joins(ds, max, s, Join.run(2n+q, x, y, s, fs), x, y, k, z):
  (+r, (d, j)) = h
  %Equal.sym(Nt.Res, Join.run(2n+q, x, y, s, fs), r, join.head(1n+q, x, y, s, fs, r, found, d)) : Joins(ds, max, s, _, x, y, k, z)
  j

def side.of(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +t: A.Sh, +a: Nat, +s: Nat, +ea: List<&2, A.Row()>, +flat: A.Flat.is(f, ds, max), +sees: A.Dir.sees(ds, a, t, ea), +le: Sp.Le(Nat.add(Nt.Flat.size(k), s), A.Els.len(ea))) -> Hp.Ex(Nat, b => Hp.Ex(A.Blk, x => Side(ds, k, t, b, x, a, s, ea))):
  (+b, (+x, +from)) = sees
  (b, (x, (from, (le, Ace.dir.fine(ds, Nt.Flat.ws(f), a, t, ea, As2.flat.in(f, ds, max, flat), (b, (x, from)))))))

def join.go(+q: Nat, +a1: Nat, +a2: Nat, +k: Nat, +s1: Nat, +t: A.Sh, +ea1: List<&2, A.Row()>, +s2: Nat, +u: A.Sh, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +kn: Start(q, k, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, ds, max, s, fs), +h: Start(q, k, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, ds, max, s, fs),
  +d1: Hp.Ex(Nat, b => Hp.Ex(A.Blk, x => Side(ds, k, t, b, x, a1, s1, ea1))), +d2: Hp.Ex(Nat, b => Hp.Ex(A.Blk, x => Side(ds, k, u, b, x, a2, s2, ea2)))) ->
  J(Join.first(), 1n+q, [Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}], s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, 1n+k, Z(k, t, s1, ea1, u, s2, ea2)):
  (_, (+hm, (_, (+flat, (+deep, (_, +sp)))))) = h
  (+b1, (+x1, +o1)) = d1
  (+b2, (+x2, +o2)) = d2
  +f = Nt.State.flat(s)
  +c = As.flat.cap(f, ds, max, hm, flat)
  first.j(q, t, u, b1, b2, x1, x2, a1, a2, k, s1, ea1, s2, ea2, ds, max, s, fs, o1, o2, c, K.le.trans(k, 1n+k, Nt.Flat.depth(), L.le.up(1n, k), deep), flat, sp, kn, spot(f, ds, max, a1, t, ea1, b1, x1, c, flat, side.from(ds, k, t, b1, x1, a1, s1, ea1, o1)))

def start.flat(+q: Nat, +k: Nat, +x: Nt.Wd, +y: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Start(q, k, x, y, ds, max, s, fs)) -> A.Flat.is(Nt.State.flat(s), ds, max):
  (_, (_, (_, (a, _)))) = h
  a

# LAW: two arrays of 2^k elements make one of 2^(1+k), or a cell of both
def join.run(+q: Nat, +a1: Nat, +a2: Nat, +k: Nat, +s1: Nat, +t: A.Sh, +ea1: List<&2, A.Row()>, +s2: Nat, +u: A.Sh, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.join()}) == Some{Rt.Fun.array.join()} : Maybe<&2, Nt.Fun>},
  +kn: Start(q, k, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, ds, max, s, fs), +hv: Halves(ds, k, a1, s1, t, ea1, a2, s2, u, ea2)) -> Joins(ds, max, s, Join.run(2n+q, Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, s, fs), Nt.Wd.arr{a1, s1, k}, Nt.Wd.arr{a2, s2, k}, 1n+k, Z(k, t, s1, ea1, u, s2, ea2)):
  ((+sees1, +l1), (+sees2, +l2)) = hv
  +x = {Nt.Wd.arr{a1, s1, k} : Nt.Wd}
  +y = {Nt.Wd.arr{a2, s2, k} : Nt.Wd}
  +f = Nt.State.flat(s)
  +flat = {start.flat(q, k, x, y, ds, max, s, fs, kn) : A.Flat.is(f, ds, max)}
  join.of(q, x, y, s, fs, ds, max, 1n+k, Z(k, t, s1, ea1, u, s2, ea2), found, join.go(q, a1, a2, k, s1, t, ea1, s2, u, ea2, ds, max, s, fs, kn, kn, side.of(f, ds, max, k, t, a1, s1, ea1, flat, sees1, l1), side.of(f, ds, max, k, u, a2, s2, ea2, flat, sees2, l2)))
