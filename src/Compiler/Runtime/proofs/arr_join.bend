# arrays: Rt.array.join and Rt.node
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
import ./arr_row.bend as Aw
import ./arr_cell.bend as Ace
import ./arr_alike.bend as Ali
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
import ./arr_gap.bend as Arg
import ./arr_new.bend as An2

import ./arr_take.bend as Ak
import ./arr_ver.bend as Av
import ./arr_set.bend as As2
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/numop.bend as Q
import ./arr_log.bend as Sarr_lo
import ./gc_room.bend as Sgc_roo
import ../../Spirv/Link/proofs/terms.bend as Te
import ./terms.bend as Te2

# A new node
# ----------

# the state has room for the cell t of the words ws
def Space(s: Nt.State, +t: Nt.Cell, +ws: List<&2, Nt.Wd>) -> Data:
  match s:
    case Nt.State{_, +gs, +pages, _, _}:
      +n = List.length(&2, Nt.Wd, ws)
      Hp.Ex(Nat, h => Hp.Ex(List<&2, Nt.Wd>, rest => Sp.And({gs == Con{Nt.Wd.adr{h}, rest} : List<&2, Nt.Wd>},
        K.Yes(Nat.is_lt(Nt.Flat.at(), h) && Nat.is_le(Nat.add(n, h), Te2.mul.of2(pages)) && Nt.Cell.fits(t, n, ws)))))

def cell.made(s: Nt.State, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, h: Space(s, t, ws)) -> Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => {Nt.State.cell(s, t, ws) == Nt.Made{w, u} : Nt.Made})):
  match s h:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{+a, Tuple{+rest, Tuple{+e, ok}}}:
      +t1: Nt.State = Nt.State{Nt.Mem.put(ws, m, a), Con{Nt.Wd.adr{Te.add.of2(ws, a)}, rest}, pages, max, oks}
      +n = List.length(&2, Nt.Wd, ws)
      %Equal.sym(List<&2, Nt.Wd>, gs, Con{Nt.Wd.adr{a}, rest}, e) : Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => {Nt.State.cell(Nt.State{m, _, pages, max, oks}, t, ws) == Nt.Made{w, u} : Nt.Made}))
      (Te.ptr.is_data(t, ws, a), (t1, (%Equal.sym(Bool, Nat.is_lt(Nt.Flat.at(), a) && Nat.is_le(Nat.add(n, a), Te2.mul.of2(pages)) && Nt.Cell.fits(t, n, ws), True{}, ok) : {Nt.State.cell.if(_, t, ws, a, m, rest, pages, max, oks) == Nt.Made{Te.ptr.is_data(t, ws, a), t1} : Nt.Made}; {==})))

def moves.space(s: Nt.State, u: Nt.State, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, mv: As.Moves(s, u), h: Space(s, t, ws)) -> Space(u, t, ws):
  match s u mv:
    case Nt.State{_, +gs, +pages, _, _} Nt.State{+n, +hs, +pages2, +max2, +ans} Tuple{_, Tuple{+eg, Tuple{+ep, _}}}:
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
  Sp.Alt(Hp.Ex(Nt.State, t => Sp.And(As.Moves(s, t), Sp.And(A.is.flat(t, ds, max), Noded(t, x, y, r)))), Ad2.Gives(ds, max, s, r, k, z))

# the code c gives such a result from the state t, which came from s
def J(+c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree) -> Data:
  Hp.Ex(Nt.Res, r => Sp.And(D.Does(c, q, ls, t, fs, r), Joins(ds, max, s, r, x, y, k, z)))

def j.map(+c: Nt.Ins, +d: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +l2: List<&2, Nt.Wd>, +t: Nt.State, +t2: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree, h: J(c, q, ls, t, fs, ds, max, s, x, y, k, z),
  g: @+r: Nt.Res -> D.Does(c, q, ls, t, fs, r) -> D.Does(d, q, l2, t2, fs, r)) -> J(d, q, l2, t2, fs, ds, max, s, x, y, k, z):
  (+r, (e, rest)) = h
  (r, (g(r, e), rest))

def two.args(t: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Nt.State.exps(t, [Rt.L(0n), Rt.L(1n)], Con{x, Con{y, ls}}) == Some{[x, y]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      {==}

def node.j(+i: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +k: Nat, +z: Sp.Tree, +mv: As.Moves(s, t), flat: A.is.flat(t, ds, max), at: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(Con{x, Con{y, ls}}, w), i) == Some{w} : Maybe<&2, Nt.Wd>},
  sp: Space(s, Node(), [x, y])) -> J(Rt.Ins.node(i), q, Con{x, Con{y, ls}}, t, fs, ds, max, s, x, y, k, z):
  {\{Tuple: +w2 => \{Tuple: +u => e0 => (+e = {e0 : {Nt.State.cell(t, Node(), [x, y]) == Nt.Made{w2, u} : Nt.Made}}; (Nt.Res.ret{w2, u}, (([x, y], (w2, (u, (two.args(t, x, y, ls), (e, (w2, (Ar.loc(u, i, Nt.Wds.snoc(Con{x, Con{y, ls}}, w2), w2, at(w2)), {==}))))))), Inl{(t, (mv, (flat, (w2, (u, (e, {==}))))))}))); \{}}; \{}} : @h2: Hp.Ex(Nt.Wd, w3 => Hp.Ex(Nt.State, u2 => {Nt.State.cell(t, Node(), [x, y]) == Nt.Made{w3, u2} : Nt.Made})) -> J(Rt.Ins.node(i), q, Con{x, Con{y, ls}}, t, fs, ds, max, s, x, y, k, z)}(cell.made(t, Node(), [x, y], moves.space(s, t, Node(), [x, y], mv, sp)))

# What the block of an array says
# -------------------------------

# the word at a is the shape t of the block at b, which has n elements and the newest version m
def Spot(+f: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +m: Nat, +n: Nat) -> Data:
  Sp.And(Ao.In(f, a), Sp.And(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Sp.And(Ao.In(f, 1n+b), Sp.And(A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{m}), Sp.And(A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{n}), K.Yes(Nt.Nat.fits(m)))))))

def spot.block(+f: Nt.Wd, +ds: List<&2, A.Blk>, +a: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, +b: Nat, x: A.Blk, +m: Ag.Reads(ds, f), +in: A.Dir.in(ds, Nt.Flat.ws(f)), +has: A.Dir.has(ds, b, x), ia: Ao.In(f, a), wd: A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), +g: Al.Block.is(x, b, Nt.Flat.ws(f), A.Flat.end(f)), at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) ->
  Hp.Ex(Nat, m => Hp.Ex(Nat, n => Spot(f, a, t, b, m, n))):
  match x has g at:
    case A.Gap{+n} _ _ e:
      K.none.some(List<&2, A.Row()>, Hp.Ex(Nat, m => Hp.Ex(Nat, n => Spot(f, a, t, b, m, n))), ea, e)
    case A.Log{+n, _} _ _ e:
      K.none.some(List<&2, A.Row()>, Hp.Ex(Nat, m => Hp.Ex(Nat, n => Spot(f, a, t, b, m, n))), ea, e)
    case A.Blk{+t0, +j, +es, +us} +has1 Tuple{Tuple{_, Tuple{top, Tuple{size, _}}}, Tuple{_, +hi}} _:
      +u = A.Olds.top(us, 2n+b)
      +y = {x : A.Blk}
      +ws = Nt.Flat.ws(f)
      (u, (Nt.Flat.size(j), (ia, (wd, (L.le([A.mul.r(j, t0), b, A.Flat.end(f)], [L.F{L.p.P5(), L.V{2n}}], L.P{L.C{2n}, L.V{1n}}, L.V{2n}, (hi, {==})), (top, (size, Ag.top.fits(ds, f, u, A.Sh.wd(t0, b), Ag.reads.memory(ds, f, m),
        Ag.blk.word(y, ds, ws, in, u, t0, b, es, Ag.reads.linked(ds, f, b, y, m, has1), has1, Al.dir.block(ds, ws, b, y, in, has1), {==}, Ag.at.top(us, es, 2n+b))))))))))

def spot(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, +b: Nat, +x: A.Blk, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +flat: A.Flat.is(f, ds, max), +from: Af.Source(ds, t, b, x, a, ea)) -> Hp.Ex(Nat, m => Hp.Ex(Nat, n => Spot(f, a, t, b, m, n))):
  (+has, (+sh, +at)) = from
  +ws = Nt.Flat.ws(f)
  +m = {Ag.flat.reads(ds, f, max, c, flat) : Ag.Reads(ds, f)}
  +in = {Ace.flat.in(f, ds, max, flat) : A.Dir.in(ds, Nt.Flat.ws(f))}
  +w = {Ag.blk.word(x, ds, ws, in, a, t, b, ea, Ag.reads.linked(ds, f, b, x, m, has), has, Al.dir.block(ds, ws, b, x, in, has), sh, at) : Ag.Word.at(ds, Nt.Flat.ws(f), a, A.Sh.wd(t, b))}
  spot.block(f, ds, a, t, ea, b, x, m, in, has, Al.held.in(ds, f, a, 1n, 1n+a, Ag.reads.memory(ds, f, m), K.p2.snd(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Al.Held(ds, a, 1n), w), K.le.refl(1n+a)), K.p2.fst(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Al.Held(ds, a, 1n), w), Ag.dir.is(ds, f, max, b, x, flat, has), at)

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

def same.test(u: Nt.State, +j: Nat, +i: Nat, +ls: List<&2, Nt.Wd>, +n: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +deep: Sp.Le(k, Nt.Flat.depth()), +hw: At(ls, j, Nt.Wd.arr{a, s0, k, ou}), +hn: At(ls, 3n+i, Nt.Wd.num{n})) ->
  {Nt.State.test(u, Nt.Test.eq{}, Rt.L(3n+i), Rt.Block.count(Rt.L(j)), ls) == Some{Nat.is_eq(n, Nt.Flat.size(k))} : Maybe<&2, Bool>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      +o = {Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, j), Some{Nt.Wd.arr{a, s0, k, ou}}, hw) : {Nt.Exp.test.run(Nt.Test.eq{}, Nt.Wds.get(ls, 3n+i), Nt.Exp.op.run(Nt.Op.num{}, Nt.Exp.op.run(Nt.Op.count{}, _, o), o)) == Some{Nat.is_eq(n, Nt.Flat.size(k))} : Maybe<&2, Bool>}
      Ao.test.at(Nt.Test.eq{}, Nt.Wds.get(ls, 3n+i), Nt.Exp.op.run(Nt.Op.num{}, Nt.Op.run(Nt.Op.count{}, Nt.Wd.arr{a, s0, k, ou}, Nt.Wd.none{}), o), Nt.Wd.num{n}, Nt.Wd.num{Nt.Flat.size(k)}, Some{Nat.is_eq(n, Nt.Flat.size(k))}, hn, An.count(a, s0, k, False{}, Nt.Wd.none{}, Nt.Wd.none{}, deep), {==})

def new.test(u: Nt.State, +i: Nat, +ls: List<&2, Nt.Wd>, +m: Nat, +a: Nat, +fits: K.Yes(Nt.Nat.fits(m)), +ha: At(ls, i, Nt.Wd.adr{a}), +hm: At(ls, 2n+i, Nt.Wd.num{m})) -> {Nt.State.test(u, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(2n+i)), Rt.L(i), ls) == Some{Nat.is_eq(m, a)} : Maybe<&2, Bool>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      +e = Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, Nt.Wds.get(ls, 2n+i))
      Ao.test.at(Nt.Test.eq{}, e, Nt.Wds.get(ls, i), Nt.Wd.adr{m}, Nt.Wd.adr{a}, Some{Nat.is_eq(m, a)}, Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, Nt.Wds.get(ls, 2n+i), Nt.Wd.adr{0n}, Nt.Wd.num{m}, Some{Nt.Wd.adr{m}}, {==}, hm, Ao.plus(0n, m, m, K.add.zero(m), fits)), ha, {==})

# LAW: the test goes on as h when n is the size of the array, or as e
def whole.j(+j: Nat, +i: Nat, +h: Nt.Ins, +e: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +m: Nat, +n: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +x: Nt.Wd, +y: Nt.Wd, +kz: Nat, +z: Sp.Tree,
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +deep: Sp.Le(k, Nt.Flat.depth()), +spt: Spot(f, a, t, b, m, n), +h0: At(ls, j, Nt.Wd.arr{a, s0, k, ou}), +h1: At(W1(ls, a), i, Nt.Wd.adr{a}), +h2: At(W2(ls, a, t, b), 1n+i, A.Sh.wd(t, b)), +h3: At(W3(ls, a, t, b, m), 1n+i, A.Sh.wd(t, b)),
  +g0: At(W4(ls, a, t, b, m, n), j, Nt.Wd.arr{a, s0, k, ou}), +g1: At(W4(ls, a, t, b, m, n), i, Nt.Wd.adr{a}), +g2: At(W4(ls, a, t, b, m, n), 2n+i, Nt.Wd.num{m}), +g3: At(W4(ls, a, t, b, m, n), 3n+i, Nt.Wd.num{n}),
  yes: {n == Nt.Flat.size(k) : Nat} -> J(h, q, W4(ls, a, t, b, m, n), s, fs, ds, max, s, x, y, kz, z), +no: J(e, q, W4(ls, a, t, b, m, n), s, fs, ds, max, s, x, y, kz, z)) -> J(Rt.If.whole(Rt.L(j), i, h, e), q, ls, s, fs, ds, max, s, x, y, kz, z):
  -t9 = Spot(f, a, t, b, m, n)
  +t8 = Same(j, i, h, e)
  +t7 = Rt.Eq(Rt.Adr(0n, Rt.L(2n+i)), Rt.L(i), Same(j, i, h, e), e)
  -t2 = Rt.Shape.block(Rt.L(1n+i))
  +t1 = W4(ls, a, t, b, m, n)
  +t6 = same.test(s, j, i, t1, n, a, s0, k, ou, deep, g0, g3)
  -t5 = Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(2n+i)), Rt.L(i), t1)
  -t3 = Nt.State.test(s, Nt.Test.eq{}, Rt.L(3n+i), Rt.Block.count(Rt.L(j)), t1)
  j.map(t7, Rt.If.whole(Rt.L(j), i, h, e), q, t1, ls, s, s, fs, ds, max, s, x, y, kz, z,
    {\{Inl: w => j.map(t8, t7, q, t1, t1, s, s, fs, ds, max, s, x, y, kz, z, {\{Inl: +w2 => j.map(h, t8, q, t1, t1, s, s, fs, ds, max, s, x, y, kz, z, yes(K.eq.nat(n, Nt.Flat.size(k), w2)), r2 => g22 => Inl{(As2.yes(t3, Nat.is_eq(n, Nt.Flat.size(k)), True{}, t6, w2), g22)}); \{Inr: w2 => j.map(e, t8, q, t1, t1, s, s, fs, ds, max, s, x, y, kz, z, no, r2 => g22 => Inr{(As2.yes(t3, Nat.is_eq(n, Nt.Flat.size(k)), False{}, t6, w2), g22)}); \{}}} : @d2: Ae.Known(Nat.is_eq(n, Nt.Flat.size(k))) -> J(t8, q, t1, s, fs, ds, max, s, x, y, kz, z)}(Ae.known(Nat.is_eq(n, Nt.Flat.size(k)))), r3 => g4 => Inl{(As2.yes(t5, Nat.is_eq(m, a), True{}, new.test(s, i, t1, m, a, {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => e2 => e2; \{}}; \{}}; \{}}; \{}}; \{}} : @h4: t9 -> K.Yes(Nt.Nat.fits(m))}(spt), g1, g2), w), g4)}); \{Inr: w => j.map(e, t7, q, t1, t1, s, s, fs, ds, max, s, x, y, kz, z, no, r3 => g4 => Inr{(As2.yes(t5, Nat.is_eq(m, a), False{}, new.test(s, i, t1, m, a, {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => e2 => e2; \{}}; \{}}; \{}}; \{}}; \{}} : @h4: t9 -> K.Yes(Nt.Nat.fits(m))}(spt), g1, g2), w), g4)}); \{}}} : @d3: Ae.Known(Nat.is_eq(m, a)) -> J(t7, q, t1, s, fs, ds, max, s, x, y, kz, z)}(Ae.known(Nat.is_eq(m, a))),
    r => g => {\{Tuple: +ia => \{Tuple: ha => \{Tuple: +ib => \{Tuple: hb => \{Tuple: hn => _ => (+end = A.Flat.end(f); +t4 = L.le([b, end], [L.f.C()], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (ib, {==})); +fb = {Ft.below(b, end, c, L.le([b, end], [L.f.C()], L.V{0n}, L.V{1n}, (ib, {==}))) : K.Yes(Nt.Nat.fits(b))}; +f1 = {Ft.below(1n+b, end, c, t4) : K.Yes(Nt.Nat.fits(1n+b))}; +l1 = W1(ls, a); +l2 = W2(ls, a, t, b); +l3 = W3(ls, a, t, b, m); (Nt.Wd.adr{a}, ({\{Nt.State: _ => _ => _ => _ => _ => Ao.op.at(Nt.Op.adr{}, Nt.Wds.get(ls, j), Some{Nt.Wd.none{}}, Nt.Wd.arr{a, s0, k, ou}, Nt.Wd.none{}, Some{Nt.Wd.adr{a}}, h0, {==}, O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), Ft.below(a, end, c, L.le([a, end], [L.f.P()], L.V{0n}, L.V{1n}, (ia, {==}))))); \{}} : @s2: Nt.State -> {Nt.State.exp(s2, Rt.Op1(Nt.Op.adr{}, Rt.L(j)), ls) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}}(s), (A.Sh.wd(t, b), (Ao.fetch(s, f, Nt.State.exp(s, Rt.L(i), l1), a, A.Sh.wd(t, b), hf, Ar.loc(s, i, l1, Nt.Wd.adr{a}, h1), ia, ha), (Nt.Wd.num{m}, (Ao.fetch(s, f, Nt.State.exp(s, t2, l2), b, Nt.Wd.num{m}, hf, {\{Nt.State: _ => _ => _ => _ => _ => Ao.op.at(Nt.Op.adr{}, Nt.Wds.get(l2, 1n+i), Some{Nt.Wd.none{}}, A.Sh.wd(t, b), Nt.Wd.none{}, Some{Nt.Wd.adr{b}}, h2, {==}, Ag.sh.adr(t, b, fb)); \{}} : @s3: Nt.State -> {Nt.State.exp(s3, t2, l2) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}}(s), t4, hb), (Nt.Wd.num{n}, (Ao.fetch(s, f, Nt.State.exp(s, Rt.Plus(t2, Rt.N(1n)), l3), 1n+b, Nt.Wd.num{n}, hf, {\{Nt.State: _ => _ => _ => _ => _ => (+e22 = Nt.Exp.op.run(Nt.Op.adr{}, Nt.Wds.get(l3, 1n+i), Some{Nt.Wd.none{}}); Ao.op.at(Nt.Op.plus{}, e22, Some{Nt.Wd.num{1n}}, Nt.Wd.adr{b}, Nt.Wd.num{1n}, Some{Nt.Wd.adr{1n+b}}, Ao.op.at(Nt.Op.adr{}, Nt.Wds.get(l3, 1n+i), Some{Nt.Wd.none{}}, A.Sh.wd(t, b), Nt.Wd.none{}, Some{Nt.Wd.adr{b}}, h3, {==}, Ag.sh.adr(t, b, fb)), {==}, Ao.plus(b, 1n, 1n+b, {==}, f1))); \{}} : @s4: Nt.State -> {Nt.State.exp(s4, Rt.Plus(t2, Rt.N(1n)), l3) == Some{Nt.Wd.adr{1n+b}} : Maybe<&2, Nt.Wd>}}(s), ib, hn), g))))))))); \{}}; \{}}; \{}}; \{}}; \{}} : @sp2: t9 -> D.Does(Rt.If.whole(Rt.L(j), i, h, e), q, ls, s, fs, r)}(spt))

# Both halves in one block
# ------------------------

def Body.at(+j: Nt.Exp) -> Nt.Exp:
  Rt.Block.at(Rt.Adr(0n, Rt.L(10n)), Rt.Shape.width(Rt.L(3n)), j)

def Body.two() -> Nt.Exp:
  Rt.Add(Rt.L(5n), Rt.L(5n))

def Body.one() -> List<&2, Nt.Exp>:
  [Rt.L(0n), Rt.N(0n), Rt.L(5n), Body.at(Rt.N(0n)), Rt.L(3n)]

def Body.other() -> List<&2, Nt.Exp>:
  [Rt.L(1n), Rt.N(0n), Rt.L(5n), Body.at(Rt.L(5n)), Rt.L(7n)]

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

def Half(+w: Nt.Wd, +n: Nat, +a: Nat, +tw: Nt.Wd) -> List<&2, Nt.Wd>:
  [w, Nt.Wd.num{0n}, Nt.Wd.num{n}, Nt.Wd.adr{a}, tw]

def Er(+t: A.Sh, +b1: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.size{}, Some{Nt.Wd.none{}}, Some{A.Sh.wd(t, b1)})

def Pe(+b: Nat, +t: A.Sh, +b1: Nat, +ej: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Te2.run.plus(b), Some{Nt.Wd.num{3n}}), Nt.Exp.op.run(Nt.Op.mul{}, Er(t, b1), ej))

# n: the elements of a half, b: the new block
def Fits(+t: A.Sh, +n: Nat, +two: Nat, +b: Nat, +end: Nat) -> Data:
  Sp.And(Ft.Cap(Sp.Pages.most(), end), Sp.And(K.Yes(Nt.Nat.fits(A.Sh.r(t))), Sp.And({Nat.add(n, n) == two : Nat}, Sp.And(K.Yes(Nt.Nat.fits(two)), Sp.Le(3n+b, end)))))

def half.args(+w: Nt.Wd, +tw: Nt.Wd, +n: Nat, +two: Nat, +b: Nat, +t: A.Sh, +b1: Nat, +j: Nat, +end: Nat, +fit: Fits(t, n, two, b, end), +ij: Sp.Le(Ag.Place(A.Sh.r(t), j, b), end)) ->
  {Nt.Wds.cons(Some{w}, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, Nt.Wds.cons(Pe(b, t, b1, Some{Nt.Wd.num{j}}), Some{[tw]})))) == Some{Half(w, n, Ag.Place(A.Sh.r(t), j, b), tw)} : Maybe<&2, List<&2, Nt.Wd>>}:
  (+c, (+fr, _)) = fit
  +r = A.Sh.r(t)
  +x1 = Pe(b, t, b1, Some{Nt.Wd.num{j}})
  +a = Ag.Place(r, j, b)
  +l2 = {[tw] : List<&2, Nt.Wd>}
  +l1 = {[Nt.Wd.adr{a}, tw] : List<&2, Nt.Wd>}
  +m1 = {Nt.Wds.cons(x1, Some{l2}) : Maybe<&2, List<&2, Nt.Wd>>}
  Ao.cons(Some{w}, w, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, m1)), Con{Nt.Wd.num{0n}, Con{Nt.Wd.num{n}, l1}}, {==},
    Ao.cons(Some{Nt.Wd.num{0n}}, Nt.Wd.num{0n}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, m1), Con{Nt.Wd.num{n}, l1}, {==}, Ao.cons(Some{Nt.Wd.num{n}}, Nt.Wd.num{n}, m1, l1, {==},
      Ao.cons(x1, Nt.Wd.adr{a}, Some{l2}, l2, (+r2 = A.Sh.r(t); Ag.place.exp(Te2.run.plus(b), Er(t, b1), Some{Nt.Wd.num{j}}, r2, b, j, Sarr_lo.adr.exp(b, Ft.below(b, end, c, L.le([b, end, Nat.mul(j, r2)], [L.f.P14()], L.V{0n}, L.V{1n}, (ij, {==})))), Ag.sh.size(t, b1, fr), {==}, end, c, ij)), {==}))))

def room.args(s: Nt.State, +x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +t: A.Sh, +b1: Nat, +m1: Nat, +n: Nat, +a2: Nat, +u: A.Sh, +b2: Nat, +m2: Nat, +n2: Nat, +two: Nat, +et: {Nat.add(n, n) == two : Nat}, +one: Sp.Le(1n, A.Sh.r(t)), +fr: K.Yes(Nt.Nat.fits(A.Sh.r(t))), +fits: K.Yes(Nt.Nat.fits(A.Block.size(A.Sh.r(t), two)))) ->
  {Nt.State.exps(s, Body.size(), Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, Nil{})) == Some{[Nt.Wd.num{A.Block.size(A.Sh.r(t), two)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      +r = A.Sh.r(t)
      +z = A.Block.size(r, two)
      +en = {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n}, Nt.Wd.num{n}) : Maybe<&2, Nt.Wd>}
      Ao.cons(Ase.Size.exp(Er(t, b1), en), Nt.Wd.num{z}, Some{Nil{}}, Nil{}, Ase.size.exp(Er(t, b1), en, r, two, Ag.sh.size(t, b1, fr), Ao.add(n, n, two, et, Ak.fits.less(two, z, L.le([two, Nat.mul(two, r)], [L.F{L.V{0n}, L.V{1n}}], L.V{0n}, L.P{L.C{3n}, L.V{1n}}, (Sgc_roo.le.times(two, r, one), {==})), fits)), fits), {==})

def body.does(+q: Nat, +x: Nt.Wd, +y: Nt.Wd, +a1: Nat, +t: A.Sh, +b1: Nat, +m1: Nat, +n: Nat, +a2: Nat, +u: A.Sh, +b2: Nat, +m2: Nat, +n2: Nat, +z: Nat, +w: Nt.Wd, +s: Nt.State, +t0: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, e: {Nt.State.exps(s, Body.size(), Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, Nil{})) == Some{[Nt.Wd.num{z}]} : Maybe<&2, List<&2, Nt.Wd>>}, room: {Arg.Room.run(q, z, s, fs) == Nt.Res.ret{w, t0} : Nt.Res},
  h: D.Does(Body.if(), q, Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, [w]), t0, fs, r)) -> D.Does(Body(), q, Lb(x, y, a1, t, b1, m1, n, a2, u, b2, m2, n2, Nil{}), s, fs, r):
  ([Nt.Wd.num{z}], (w, (t0, (e, (room, h)))))

# The elements
# ------------

def in.app(+r: Nat, xs: List<&2, A.Row()>, +ys: List<&2, A.Row()>, +ws: List<&2, Nt.Wd>, +a: Nat, h: A.Els.in(r, xs, ws, a), g: A.Els.in(r, ys, ws, Nat.add(Nat.mul(A.Els.len(xs), r), a))) -> A.Els.in(r, At.Els.app(xs, ys), ws, a):
  match xs h:
    case Nil{} _:
      g
    case Con{_, +rest} Tuple{i, more}:
      (i, in.app(r, rest, ys, ws, Nat.add(r, a), more, (%L.eq([Nat.mul(A.Els.len(rest), r), a, r], [], L.P{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}, L.P{L.V{0n}, L.P{L.V{2n}, L.V{1n}}}, {==}) : A.Els.in(r, ys, ws, _); g)))

# The body with memory
# --------------------

# the 2^k elements from s on of the version a, which has the elements ea of the shape t: it is in the block x at b
def Side(+ds: List<&2, A.Blk>, +k: Nat, +t: A.Sh, +b: Nat, +x: A.Blk, +a: Nat, +s: Nat, +ea: List<&2, A.Row()>) -> Data:
  Sp.And(Af.Source(ds, t, b, x, a, ea), Sp.And(A.le.size(k, s, ea), A.And.fine(t, ea)))

def Z(+k: Nat, +t: A.Sh, +s1: Nat, +ea1: List<&2, A.Row()>, +u: A.Sh, +s2: Nat, +ea2: List<&2, A.Row()>) -> Sp.Tree:
  A.Node.tree(A.Els.tree(t, k, s1, ea1), A.Els.tree(u, k, s2, ea2))

def Both(+k: Nat, +s1: Nat, +ea1: List<&2, A.Row()>, +s2: Nat, +ea2: List<&2, A.Row()>) -> List<&2, A.Row()>:
  At.Els.app(At.Els.cut(Nt.Flat.size(k), s1, ea1), At.Els.cut(Nt.Flat.size(k), s2, ea2))

# Ad2.Gives with P in place of the equation on the result
def GP(-P: @+r: Nt.Res -> Data, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +k: Nat, +z: Sp.Tree) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, xs => Sp.And(P(Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, t}),
    Sp.And(As.Moves(s, t), Sp.And(A.is.flat(t, xs, max), Sp.And(A.Dir.after(ds, xs), A.Arr(xs, a, 0n, k, z))))))))

# after the second loop
def join.last(+q: Nat, +tt: A.Sh, +b1: Nat, +k: Nat, +s1: Nat, +ea1: List<&2, A.Row()>, +s2: Nat, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +t: Nt.State, +u: Nt.State, +fs: List<&2, Nt.Fun>, +found: Ase.Seal.found(fs), -P: @+r: Nt.Res -> Data, +ra: Nt.Res, +a: Nat, +f: Nt.Wd,
  +b: Nat, +fit: Sp.Le(Nat.add(A.mul.r(k, tt), a), Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b)), fresh: Ase.Fresh(tt, 1n+k, Both(k, s1, ea1, s2, ea2)), +fx: A.Els.fine(A.Sh.r(tt), At.Els.cut(Nt.Flat.size(k), s1, ea1)) , +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b), A.Flat.end(f)),
  mv: As.Moves(t, u), lp: Ac.Loop(A.Sh.r(tt), ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, Nt.State.flat(u), At.Els.cut(Nt.Flat.size(k), s1, ea1)) ,
  +ea: {Nat.add(Nat.mul(A.Els.len(At.Els.cut(Nt.Flat.size(k), s1, ea1)) , A.Sh.r(tt)), 3n+b) == a : Nat},
  h: Af.Ended(A.Sh.r(tt), u, Nt.State.flat(u), At.Els.cut(Nt.Flat.size(k), s2, ea2), a, ra),
  g: @+u2: Nt.State -> @+x: Nt.Res -> {ra == Nt.Res.ret{Nt.Wd.num{0n}, u2} : Nt.Res} -> {Ase.Seal.run(2n+q, b, Nt.Flat.size(1n+k), tt, b1, False{}, u2, fs) == x : Nt.Res} -> P(x)) -> GP(P, ds, max, t, 1n+k, Z(k, tt, s1, ea1, tt, s2, ea2)):
  (+u2, (+e, fd)) = h
  -t10 = As.Moves(u, u2)
  +t9 = Nt.State.flat(u2)
  +t5 = Ase.Seal.run(2n+q, b, Nt.Flat.size(1n+k), tt, b1, False{}, u2, fs)
  +t2 = Nt.State.flat(u)
  +n = Nt.Flat.size(k)
  +r = A.Sh.r(tt)
  +xs = At.Els.cut(n, s1, ea1)
  +ys = At.Els.cut(n, s2, ea2)
  +es = Both(k, s1, ea1, s2, ea2)
  -t1 = Ac.Loop(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, t9, es)
  +z = Z(k, tt, s1, ea1, tt, s2, ea2)
  +l2 = {{\{Tuple: flat => \{Tuple: e2 => \{Tuple: place => els => \{Tuple: mv2 => \{Tuple: +ps => (-t7 = Am.Puts(ps, Nt.Flat.ws(t2)); \{Tuple: has0 => \{Tuple: +ins => els2 => (+x2 = Nat.mul(A.Els.len(xs), r); +hi2 = Nat.add(Nat.mul(A.Els.len(ys), r), a); +g2 = t9; +t6 = Nt.Flat.ws(g2); +has = {has0 : Aw.Has(t2, ps, g2)}; +ew = {K.p2.fst({t6 == t7 : List<&2, Nt.Wd>}, {Nt.Flat.pages(g2) == Nt.Flat.pages(t2) : Nat}, has) : {t6 == t7 : List<&2, Nt.Wd>}}; +ba = {(%ea : Sp.Le(2n+b, _); L.le([x2, b], [], L.P{L.C{2n}, L.V{1n}}, L.p.V4(), {==})) : Sp.Le(2n+b, a)}; +old = {(%Equal.sym(List<&2, Nt.Wd>, t6, t7, ew) : A.Els.in(r, xs, _, 3n+b); Am.els.out(r, xs, ps, Nt.Flat.ws(t2), 3n+b, a, 3n+b, K.le.refl(3n+b), L.eq.le(Nat.add(x2, 3n+b), a, ea), Au.out.below(ps, a, hi2, 3n+b, a, K.le.refl(a), ins), fx, els)) : A.Els.in(r, xs, t6, 3n+b)}; (mv2, Ac.loop.is(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, g2, At.Els.app(xs, ys), in.app(r, xs, ys, t6, 3n+b, old, (%Equal.sym(Nat, Nat.add(x2, 3n+b), a, ea) : A.Els.in(r, ys, t6, _); els2)), Ac.loop.puts(ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, t2, g2, ps, a, hi2, has, ba, (%Equal.sym(Nat, A.Els.len(ys), n, At.cut.len(n, s2, ea2)) : Sp.Le(Nat.add(Nat.mul(_, r), a), Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b)); fit), ins, e2, place, flat)))); \{}}; \{}}); \{}}; \{}}; \{}}; \{}}; \{}} : @h2: Ac.Loop(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, t2, xs) -> @l3: Af.Filled(r, u, u2, t2, ys, a) -> Sp.And(t10, Ac.Loop(r, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, f, t9, At.Els.app(xs, ys)))}(lp, fd) : Sp.And(t10, t1)}
  {\{Tuple: +a2 => \{Tuple: +v => \{Tuple: xs3 => \{Tuple: e3 => \{Tuple: m2 => rest => (a2, (v, (xs3, (g(u2, Nt.Res.ret{Nt.Wd.arr{a2, 0n, 1n+k, True{}}, v}, e, e3), (As.moves.trans(t, u2, v, As.moves.trans(t, u, u2, mv, K.p2.fst(t10, t1, l2)), m2), rest))))); \{}}; \{}}; \{}}; \{}}; \{}} : @h3: Ad2.Gives(ds, max, u2, t5, 1n+k, z) -> GP(P, ds, max, t, 1n+k, z)}(Ad2.born.gives(ds, max, u2, t5, 1n+k, z, Ac.loop.seal(q, tt, b1, False{}, 1n+k, es, z, ds, max, b, u2, f, t9, fs, found, {==}, c, fresh, hi, (+n2 = Nt.Flat.size(k); +xs2 = At.Els.cut(n2, s1, ea1); +ys2 = At.Els.cut(n2, s2, ea2); -t3 = At.Els.app(xs2, ys2); -t8 = A.Els.tree(tt, k, 0n, t3); -t4 = A.Els.tree(tt, k, Nat.add(n2, 0n), t3); +le = L.le.zero(n2); +lx = {At.cut.len(n2, s1, ea1) : {A.Els.len(xs2) == n2 : Nat}}; At.node.eq(A.Els.tree(tt, k, s1, ea1), A.Els.tree(tt, k, s2, ea2), t8, t4, (%At.tree.cut(tt, k, n2, s1, ea1, 0n, le) : {_ == t8 : Sp.Tree}; Equal.sym(Sp.Tree, t8, A.Els.tree(tt, k, 0n, xs2), At.tree.low(tt, k, xs2, ys2, 0n, (%Equal.sym(Nat, A.Els.len(xs2), n2, lx) : Sp.Le(Nat.add(n2, 0n), _); le)))), (%At.tree.cut(tt, k, n2, s2, ea2, 0n, le) : {_ == t4 : Sp.Tree}; Equal.sym(Sp.Tree, t4, A.Els.tree(tt, k, 0n, ys2), (%lx : {A.Els.tree(tt, k, Nat.add(_, 0n), t3) == A.Els.tree(tt, k, 0n, ys2) : Sp.Tree}; At.tree.high(tt, k, xs2, ys2, 0n)))))), K.p2.snd(t10, t1, l2))))

# where the second half starts, and that it fits
def Spans(+t: A.Sh, +k: Nat, +b: Nat, +end: Nat, +q: Nat) -> Data:
  +n = Nt.Flat.size(k)
  +r = A.Sh.r(t)
  Sp.And(Sp.Le(Nat.add(Nat.mul(n, r), Ag.Place(r, n, b)), end), Sp.Le(2n+Nat.add(n, end), 2n+q))

def body.j(+q: Nat, +tt: A.Sh, +b1: Nat, +b2: Nat, +x1: A.Blk, +x2: A.Blk, +a1: Nat, +m1: Nat, +a2: Nat, +m2: Nat, +n2: Nat, +k: Nat, +s1: Nat, +ux: Bool, +ea1: List<&2, A.Row()>, +s2: Nat, +uy: Bool, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +fa: Af.All.found(fs), +found: Ase.Seal.found(fs),
  +hm: Sp.le.most(max), +deep: Sp.Le(1n+k, Nt.Flat.depth()), +steps: Sp.Le(Ac.Steps(max), 2n+q), +one: Sp.Le(1n, A.Sh.r(tt)), +fr: K.Yes(Nt.Nat.fits(A.Sh.r(tt))), +fits: K.Yes(Nt.Nat.fits(A.Block.size(A.Sh.r(tt), Nt.Flat.size(1n+k)))), +o1: Side(ds, k, tt, b1, x1, a1, s1, ea1), +o2: Side(ds, k, tt, b2, x2, a2, s2, ea2),
  +sp: Space(s, Node(), [Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}]), h: Arg.Roomed(ds, max, A.Block.size(A.Sh.r(tt), Nt.Flat.size(1n+k)), s, Arg.Room.run(1n+q, A.Block.size(A.Sh.r(tt), Nt.Flat.size(1n+k)), s, fs))) ->
  J(Body(), 1n+q, Lb(Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, a1, tt, b1, m1, Nt.Flat.size(k), a2, tt, b2, m2, n2, Nil{}), s, fs, ds, max, s, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, 1n+k, Z(k, tt, s1, ea1, tt, s2, ea2)):
  match h:
    case Tuple{_, Tuple{+t, Tuple{ra, Tuple{+mv, Tuple{is0, Inl{+e}}}}}}:
      +x = {Nt.Wd.arr{a1, s1, k, ux} : Nt.Wd}
      +y = {Nt.Wd.arr{a2, s2, k, uy} : Nt.Wd}
      +n = Nt.Flat.size(k)
      +two = Nt.Flat.size(1n+k)
      +z = A.Block.size(A.Sh.r(tt), two)
      +zt = Z(k, tt, s1, ea1, tt, s2, ea2)
      +et = {Equal.sym(Nat, two, Nat.add(n, n), Q.twice(n)) : {Nat.add(n, n) == two : Nat}}
      +r1 = {(%e : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{_, t} : Nt.Res}; ra) : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}}
      +o = {[Nt.Wd.adr{a1}, A.Sh.wd(tt, b1), Nt.Wd.num{m1}, Nt.Wd.num{n}, Nt.Wd.adr{a2}, A.Sh.wd(tt, b2), Nt.Wd.num{m2}, Nt.Wd.num{n2}, Nt.Wd.none{}] : List<&2, Nt.Wd>}
      j.map(Rt.Ins.node(11n), Body(), 1n+q, Con{x, Con{y, o}}, Lb(x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, Nil{}), t, s, fs, ds, max, s, x, y, 1n+k, zt, node.j(11n, 1n+q, o, t, fs, ds, max, s, x, y, 1n+k, zt, mv, is0, v => {==}, sp),
        r => g => body.does(1n+q, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, z, Nt.Wd.none{}, s, t, fs, r, room.args(s, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, two, et, one, fr, fits), r1, Inl{(Ar.none.test(t, 10n, Nt.Wd.none{}, True{}, Lb(x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, [Nt.Wd.none{}]), {==}, {==}), g)}))
    case Tuple{_, Tuple{+t, Tuple{ra, Tuple{+mv, Tuple{+is0, Inr{Tuple{+b, Tuple{+e, Tuple{+place, le0}}}}}}}}}:
      +t10: L.E = L.P{L.V{0n}, L.V{0n}}
      +t9 = A.Sh.wd(tt, b1)
      +t8: L.Hy = L.F{L.P{L.P{L.C{3n}, L.V{3n}}, L.V{1n}}, L.V{2n}}
      +t7: Nt.Wd = Nt.Wd.arr{a1, s1, k, ux}
      +t6: Nt.Wd = Nt.Wd.arr{a2, s2, k, uy}
      +t4 = Z(k, tt, s1, ea1, tt, s2, ea2)
      -t2 = Lb(t7, t6, a1, tt, b1, m1, Nt.Flat.size(k), a2, tt, b2, m2, n2, [Nt.Wd.num{b}])
      +t1 = Nt.State.flat(t)
      +le = {le0 : Sp.Le(Nat.add(Ase.Size(tt, Nt.Flat.size(1n+k)), b), A.Flat.end(t1))}
      +x = {t7 : Nt.Wd}
      +y = {t6 : Nt.Wd}
      +n = Nt.Flat.size(k)
      +two = Nt.Flat.size(1n+k)
      +z = A.Block.size(A.Sh.r(tt), two)
      +et = {Equal.sym(Nat, two, Nat.add(n, n), Q.twice(n)) : {Nat.add(n, n) == two : Nat}}
      +r1 = {(%e : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{_, t} : Nt.Res}; ra) : {Arg.Room.run(1n+q, z, s, fs) == Nt.Res.ret{Nt.Wd.num{b}, t} : Nt.Res}}
      j.map(Body.if(), Body(), 1n+q, Lb(x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, [Nt.Wd.num{b}]), Lb(x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, Nil{}), t, s, fs, ds, max, s, x, y, 1n+k, t4,
        By.nat(q, q2 => @+steps2: Sp.Le(Ac.Steps(max), 2n+q2) -> J(Body.if(), 1n+q2, t2, t, fs, ds, max, s, t7, t6, 1n+k, t4), +steps2 => K.ff(J(Body.if(), 1n, t2, t, fs, ds, max, s, t7, t6, 1n+k, t4), L.le([Ad2.Most(max)], [L.F{L.p.V10(), L.C{2n}}], L.C{1n}, L.C{0n}, (steps2, {==}))), +p => steps2 => {\{Tuple: from1 => \{Tuple: +l1 => \{Tuple: +sh => +f1 => \{Tuple: from2 => \{Tuple: +l2 => \{Tuple: _ => f2 => (+x3 = {t7 : Nt.Wd}; +y2 = {t6 : Nt.Wd}; +n5 = Nt.Flat.size(k); +t5 = Lb(x3, y2, a1, tt, b1, m1, n5, a2, tt, b2, m2, n2, [Nt.Wd.num{b}]); +r5 = A.Sh.r(tt); +two2 = Nt.Flat.size(1n+k); +end = A.Flat.end(t1); +a = Ag.Place(r5, n5, b); +xx = Nat.mul(two2, r5); +x0 = Nat.mul(n5, r5); +et2 = {Equal.sym(Nat, two2, Nat.add(n5, n5), Q.twice(n5)) : {Nat.add(n5, n5) == two2 : Nat}}; +nt = {L.eq.le(Nat.add(x0, x0), xx, (%L.mul.add(n5, n5, r5) : {_ == xx : Nat}; (%et2 : {Nat.mul(Nat.add(n5, n5), r5) == Nat.mul(_, r5) : Nat}; {==}))) : Sp.Le(Nat.add(x0, x0), xx)}; +one1 = {K.p2.fst(Sp.Le(1n, r5), Sp.Le(r5, 8n), Ad2.sh.most(tt, sh)) : Sp.Le(1n, r5)}; +nx = {Sgc_roo.le.times(n5, r5, one1) : Sp.Le(n5, x0)}; +tx = {Sgc_roo.le.times(two2, r5, one1) : Sp.Le(two2, xx)}; +c = As.flat.cap(t1, ds, max, hm, is0); +hz = {le : Sp.Le(Nat.add(3n+xx, b), end)}; +mo = {Ad2.end.most(t1, ds, max, is0) : Sp.Le(end, Ad2.Most(max))}; +ij = {L.le([x0, b, end, xx], [t8, L.F{t10, L.V{3n}}], L.p.V4(), L.V{2n}, (hz, (nt, {==}))) : Sp.Le(Ag.Place(r5, n5, b), end)}; +i0 = {L.le([b, end, xx], [L.f.P11()], L.P{L.C{3n}, L.V{0n}}, L.V{1n}, (hz, {==})) : Sp.Le(3n+b, end)}; +fb = {Ft.below(b, end, c, L.le([b, end, xx], [L.f.P11()], L.V{0n}, L.V{1n}, (hz, {==}))) : K.Yes(Nt.Nat.fits(b))}; +f3 = {Ft.below(two2, end, c, L.le([two2, b, end, xx], [t8, L.F{L.V{0n}, L.V{3n}}], L.V{0n}, L.V{2n}, (hz, (tx, {==})))) : K.Yes(Nt.Nat.fits(two2))}; +fit = {(c, (Ac.sh.fits(tt, sh), (et2, (f3, i0)))) : Fits(tt, n5, two2, b, end)}; +st = {L.le([n5, end, p, b, xx, x0, Ad2.Most(max)], [L.F{L.P{L.V{6n}, L.P{L.V{6n}, L.C{8n}}}, L.P{L.C{3n}, L.V{2n}}}, L.F{L.V{1n}, L.V{6n}}, L.F{L.V{1n}, L.V{6n}}, L.F{L.P{L.P{L.C{3n}, L.V{4n}}, L.V{3n}}, L.V{1n}}, L.F{L.P{L.V{5n}, L.V{5n}}, L.V{4n}}, L.F{L.V{0n}, L.V{5n}}], L.p.C2(), L.P{L.C{2n}, L.V{2n}}, (steps2, (mo, (mo, (hz, (nt, (nx, {==}))))))) : Sp.Le(2n+Nat.add(n5, end), 2n+p)}; +ha = {L.le([x0, b, end, xx], [t8, L.F{t10, L.V{3n}}], L.P{L.V{0n}, L.p.V4()}, L.V{2n}, (hz, (nt, {==}))) : Sp.Le(Nat.add(x0, a), end)}; +m = Ase.Size(tt, two2); +top = Nat.add(m, b); +one2 = {L.le([x0, b, xx], [L.F{t10, L.V{2n}}], L.p.V4(), L.P{L.P{L.C{3n}, L.V{2n}}, L.V{1n}}, (nt, {==})) : Sp.Le(Nat.add(x0, 3n+b), top)}; +both = {L.le([x0, b, xx], [L.F{t10, L.V{2n}}], L.P{L.V{0n}, L.p.V4()}, L.P{L.P{L.C{3n}, L.V{2n}}, L.V{1n}}, (nt, {==})) : Sp.Le(Nat.add(x0, a), top)}; +l = t5; +z3 = t4; {\{Tuple: +a3 => \{Tuple: +v2 => \{Tuple: xs2 => \{Tuple: e2 => \{Tuple: m22 => rest => (Nt.Res.ret{Nt.Wd.arr{a3, 0n, 1n+k, True{}}, v2}, (e2, Inr{(a3, (v2, (xs2, ({==}, (As.moves.trans(s, t, v2, mv, m22), rest)))))})); \{}}; \{}}; \{}}; \{}}; \{}} : @h2: GP(r3 => D.Does(Body.if(), 2n+p, l, t, fs, r3), ds, max, t, 1n+k, z3) -> J(Body.if(), 2n+p, l, t, fs, ds, max, s, x3, y2, 1n+k, z3)}({\{Tuple: _ => steps22 => \{Tuple: +u3 => \{Tuple: e3 => fd => (+n4 = Nt.Flat.size(k); +r4 = A.Sh.r(tt); +a4 = Ag.Place(r4, n4, b); +xs3 = At.Els.cut(n4, s1, ea1); +m3 = Ase.Size(tt, Nt.Flat.size(1n+k)); +g1 = Nt.State.flat(u3); -t3 = Ac.Loop(r4, ds, max, Ase.Size(tt, Nt.Flat.size(1n+k)), b, t1, g1, xs3); +lp = {Ac.loop.of(r4, ds, max, m3, b, t, u3, t1, xs3, (%Equal.sym(Nat, A.Els.len(xs3), n4, At.cut.len(n4, s1, ea1)) : Sp.Le(Nat.add(Nat.mul(_, r4), 3n+b), Nat.add(m3, b)); one2), place, is0, fd) : Sp.And(As.Moves(t, u3), t3)}; +l12 = {K.p2.snd(As.Moves(t, u3), t3, lp) : t3}; +fl = {Ac.loop.flat(r4, ds, max, m3, b, t1, g1, xs3, l12) : A.Flat.is(g1, ds, max)}; +pl = {Ac.loop.place(r4, ds, max, m3, b, t1, g1, xs3, l12) : Af.Place(ds, Nt.Flat.ws(g1), m3, b)}; +top2 = Nat.add(m3, b); +low = {L.le([b, Nat.mul(n4, r4)], [], L.P{L.C{2n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{3n}, L.V{0n}}}, {==}) : Sp.Le(2n+b, a4)}; +eg = {Equal.sym(Nat, A.Flat.end(g1), A.Flat.end(t1), Ac.loop.end(r4, ds, max, m3, b, t1, g1, xs3, l12)) : {A.Flat.end(t1) == A.Flat.end(g1) : Nat}}; +w2 = {t6 : Nt.Wd}; join.last(p, tt, b1, k, s1, ea1, s2, ea2, ds, max, t, u3, fs, found, r5 => D.Does(Body.if(), 2n+p, l, t, fs, r5), Af.All.run(2n+p, w2, 0n, n4, a4, tt, b2, u3, fs), a4, t1, b, both, (+n3 = Nt.Flat.size(k); +r2 = A.Sh.r(tt); +xs = At.Els.cut(n3, s1, ea1); +ys = At.Els.cut(n3, s2, ea2); (sh, (deep, (Equal.trans(Nat, A.Els.len(At.Els.app(xs, ys)), Nat.add(A.Els.len(xs), A.Els.len(ys)), Nt.Flat.size(1n+k), At.app.len(xs, ys), (%Equal.sym(Nat, A.Els.len(xs), n3, At.cut.len(n3, s1, ea1)) : {Nat.add(_, A.Els.len(ys)) == Nt.Flat.size(1n+k) : Nat}; %Equal.sym(Nat, A.Els.len(ys), n3, At.cut.len(n3, s2, ea2)) : {Nat.add(n3, _) == Nt.Flat.size(1n+k) : Nat}; Equal.sym(Nat, Nt.Flat.size(1n+k), Nat.add(n3, n3), Q.twice(n3)))), Ad2.app.fine(r2, xs, ys, Ad2.cut.fine(r2, n3, s1, ea1, f1, l1), Ad2.cut.fine(r2, n3, s2, ea2, f2, l2)))))), Ad2.cut.fine(r5, n5, s1, ea1, f1, l1), c, le, K.p2.fst(As.Moves(t, u3), t3, lp), l12, (%Equal.sym(Nat, A.Els.len(xs3), n4, At.cut.len(n4, s1, ea1)) : {Nat.add(Nat.mul(_, r4), 3n+b) == a4 : Nat}; {==}), Af.all.run(2n+p, n4, top2, a2, s2, k, uy, 0n, n4, a4, tt, b2, x2, ds, ea2, max, u3, g1, fs, fa, {==}, (%eg : Ft.Cap(Sp.Pages.most(), _); c), fl, from2, Af.place.free(ds, Nt.Flat.ws(g1), m3, b, a4, top2, low, K.le.refl(top2), pl), K.add.zero(n4), both, (%eg : Sp.Le(top2, _); le), l2, (%eg : Sp.Le(2n+Nat.add(n4, _), 2n+p); steps22)), +u22 => z2 => e22 => i2 => Inr{(Ar.none.test(t, 10n, Nt.Wd.num{b}, False{}, t5, {==}, {==}), (Half(x3, n5, 3n+b, t9), (Nt.Wd.num{0n}, (u3, ({\{Nt.State: _ => _ => _ => _ => _ => half.args(x3, t9, n5, two2, b, tt, b1, 0n, end, fit, i0); \{}} : @s3: Nt.State -> {Nt.State.exps(s3, Body.one(), t5) == Some{Half(x3, n5, 3n+b, t9)} : Maybe<&2, List<&2, Nt.Wd>>}}(t), (e3, (Half(y2, n5, a, A.Sh.wd(tt, b2)), (Nt.Wd.num{0n}, (u22, ({\{Nt.State: _ => _ => _ => _ => _ => half.args(y2, A.Sh.wd(tt, b2), n5, two2, b, tt, b1, n5, end, fit, ij); \{}} : @s4: Nt.State -> {Nt.State.exps(s4, Body.other(), Lb(x3, y2, a1, tt, b1, m1, n5, a2, tt, b2, m2, n2, [Nt.Wd.num{b}, Nt.Wd.num{0n}])) == Some{Half(y2, n5, Ag.Place(A.Sh.r(tt), n5, b), A.Sh.wd(tt, b2))} : Maybe<&2, List<&2, Nt.Wd>>}}(u3), (e22, ([Nt.Wd.adr{b}, Nt.Wd.num{two2}, t9], ({\{Nt.State: _ => _ => _ => _ => _ => (+x12 = {Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{n5}, Nt.Wd.num{n5}) : Maybe<&2, Nt.Wd>}; +l3 = {[t9] : List<&2, Nt.Wd>}; Ao.cons(Te2.run.plus(b), Nt.Wd.adr{b}, Nt.Wds.cons(x12, Some{l3}), Con{Nt.Wd.num{two2}, l3}, Sarr_lo.adr.exp(b, fb), Ao.cons(x12, Nt.Wd.num{two2}, Some{l3}, l3, Ao.add(n5, n5, two2, et2, f3), {==}))); \{}} : @s5: Nt.State -> {Nt.State.exps(s5, Body.last(), Lb(x3, y2, a1, tt, b1, m1, n5, a2, tt, b2, m2, n2, [Nt.Wd.num{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}])) == Some{[Nt.Wd.adr{b}, Nt.Wd.num{two2}, t9]} : Maybe<&2, List<&2, Nt.Wd>>}}(u22), i2)))))))))))))})); \{}}; \{}}; \{}} : @+sps2: Spans(tt, k, b, A.Flat.end(t1), p) -> @h3: Af.Ended(A.Sh.r(tt), t, t1, At.Els.cut(Nt.Flat.size(k), s1, ea1), 3n+b, Af.All.run(2n+p, x3, 0n, n5, 3n+b, tt, b1, t, fs)) -> GP(r5 => D.Does(Body.if(), 2n+p, l, t, fs, r5), ds, max, t, 1n+k, t4)}((ha, st), Af.all.run(2n+p, n5, top, a1, s1, k, ux, 0n, n5, 3n+b, tt, b1, x1, ds, ea1, max, t, t1, fs, fa, {==}, c, is0, from1, Af.place.free(ds, Nt.Flat.ws(t1), m, b, 3n+b, top, L.le.up(1n, 2n+b), K.le.refl(top), place), K.add.zero(n5), one2, le, l1, st)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+o12: Side(ds, k, tt, b1, x1, a1, s1, ea1) -> @+o22: Side(ds, k, tt, b2, x2, a2, s2, ea2) -> J(Body.if(), 2n+p, t2, t, fs, ds, max, s, t7, t6, 1n+k, t4)}(o1, o2))(steps),
        r => g => body.does(1n+q, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, z, Nt.Wd.num{b}, s, t, fs, r, room.args(s, x, y, a1, tt, b1, m1, n, a2, tt, b2, m2, n2, two, et, one, fr, fits), r1, g))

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

def Halves(+ds: List<&2, A.Blk>, +k: Nat, +a1: Nat, +s1: Nat, +t: A.Sh, +ea1: List<&2, A.Row()>, +a2: Nat, +s2: Nat, +u: A.Sh, +ea2: List<&2, A.Row()>) -> Data:
  Sp.And(Sp.And(A.Dir.sees(ds, a1, t, ea1), A.le.size(k, s1, ea1)), Sp.And(A.Dir.sees(ds, a2, u, ea2), A.le.size(k, s2, ea2)))

# what is known at the start, but for the halves
def Start(+q: Nat, +k: Nat, +x: Nt.Wd, +y: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(Sp.And(Arg.Room.found(fs), Sp.And(Af.All.found(fs), Ase.Seal.found(fs))), Sp.And(Sp.le.most(max), Sp.And({Sp.State.max(s) == max : Nat}, Sp.And(A.is.flat(s, ds, max),
    Sp.And(Sp.Le(1n+k, Nt.Flat.depth()), Sp.And(Sp.Le(Ac.Steps(max), 2n+q), Space(s, Node(), [x, y])))))))

def side.fine(+ds: List<&2, A.Blk>, +k: Nat, +t: A.Sh, +b: Nat, +x: A.Blk, +a: Nat, +s: Nat, +ea: List<&2, A.Row()>, h: Side(ds, k, t, b, x, a, s, ea)) -> A.Sh.fine(t):
  (_, (_, (e, _))) = h
  e

def side.from(+ds: List<&2, A.Blk>, +k: Nat, +t: A.Sh, +b: Nat, +x: A.Blk, +a: Nat, +s: Nat, +ea: List<&2, A.Row()>, h: Side(ds, k, t, b, x, a, s, ea)) -> Af.Source(ds, t, b, x, a, ea):
  (e, _) = h
  e

def side.of(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +t: A.Sh, +a: Nat, +s: Nat, +ea: List<&2, A.Row()>, +flat: A.Flat.is(f, ds, max), +sees: A.Dir.sees(ds, a, t, ea), +le: A.le.size(k, s, ea)) -> Hp.Ex(Nat, b => Hp.Ex(A.Blk, x => Side(ds, k, t, b, x, a, s, ea))):
  (+b, (+x, +from)) = sees
  (b, (x, (from, (le, Ace.dir.fine(ds, Nt.Flat.ws(f), a, t, ea, Ace.flat.in(f, ds, max, flat), (b, (x, from)))))))

# LAW: two arrays of 2^k elements make one of 2^(1+k), or a cell of both
def join.run(+q: Nat, +a1: Nat, +a2: Nat, +k: Nat, +s1: Nat, +ux: Bool, +t: A.Sh, +ea1: List<&2, A.Row()>, +s2: Nat, +uy: Bool, +u: A.Sh, +ea2: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.join()}) == Some{Rt.Fun.array.join()} : Maybe<&2, Nt.Fun>},
  +kn: Start(q, k, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, ds, max, s, fs), +hv: Halves(ds, k, a1, s1, t, ea1, a2, s2, u, ea2)) -> Joins(ds, max, s, Join.run(2n+q, Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, s, fs), Nt.Wd.arr{a1, s1, k, ux}, Nt.Wd.arr{a2, s2, k, uy}, 1n+k, Z(k, t, s1, ea1, u, s2, ea2)):
  ((+sees1, +l1), (+sees2, +l2)) = hv
  +t4 = Nt.State.flat(s)
  +t3 = Z(k, t, s1, ea1, u, s2, ea2)
  +t2: Nt.Wd = Nt.Wd.arr{a2, s2, k, uy}
  +t1: Nt.Wd = Nt.Wd.arr{a1, s1, k, ux}
  -t5 = J(Join.first(), 1n+q, [t1, t2], s, fs, ds, max, s, t1, t2, 1n+k, t3)
  +x = {t1 : Nt.Wd}
  +y = {t2 : Nt.Wd}
  +f = t4
  +flat = {{\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: a => _ => a; \{}}; \{}}; \{}}; \{}} : @h6: Start(q, k, x, y, ds, max, s, fs) -> A.is.flat(s, ds, max)}(kn) : A.Flat.is(f, ds, max)}
  {\{Tuple: +r => \{Tuple: d => j => (%Equal.sym(Nt.Res, Join.run(2n+q, x, y, s, fs), r, D.fun.run(Rt.Fun.array.join(), 1n+q, [x, y], s, fs, r, found, {==}, d)) : Joins(ds, max, s, _, x, y, 1n+k, t3); j); \{}}; \{}} : @h2: J(Join.first(), 1n+q, [x, y], s, fs, ds, max, s, x, y, 1n+k, t3) -> Joins(ds, max, s, Join.run(2n+q, x, y, s, fs), x, y, 1n+k, t3)}({\{Tuple: _ => \{Tuple: hm => \{Tuple: _ => \{Tuple: +flat3 => \{Tuple: +deep => (+t7 = K.le.trans(k, 1n+k, Nt.Flat.depth(), L.le.up(1n, k), deep); \{Tuple: _ => +sp => \{Tuple: +b1 => (+t6 = A.Sh.wd(t, b1); \{Tuple: +x1 => +o1 => \{Tuple: +b2 => \{Tuple: +x2 => +o2 => (+f3 = t4; +c = As.flat.cap(f3, ds, max, hm, flat3); {\{Tuple: +m => \{Tuple: +n1 => spt => (+x5 = {t1 : Nt.Wd}; +y4 = {t2 : Nt.Wd}; +z = t3; whole.j(0n, 2n, Join.second(), Rt.Ins.node(6n), 1n+q, [x5, y4], t, b1, m, n1, a1, s1, k, ux, s, t4, fs, ds, max, x5, y4, 1n+k, z, {==}, c, t7, spt, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, e => %Equal.sym(Nat, n1, Nt.Flat.size(k), e) : J(Join.second(), 1n+q, [x5, y4, Nt.Wd.adr{a1}, t6, Nt.Wd.num{m}, Nt.Wd.num{_}], s, fs, ds, max, s, x5, y4, 1n+k, z); {\{Tuple: +m2 => \{Tuple: +n2 => spt2 => (+x4 = {t1 : Nt.Wd}; +y3 = {t2 : Nt.Wd}; +n4 = Nt.Flat.size(k); +z4 = t3; +l6 = {[x4, y3, Nt.Wd.adr{a1}, t6, Nt.Wd.num{m}, Nt.Wd.num{n4}] : List<&2, Nt.Wd>}; whole.j(1n, 6n, Join.third(), Rt.Ins.node(10n), 1n+q, l6, u, b2, m2, n2, a2, s2, k, uy, s, t4, fs, ds, max, x4, y3, 1n+k, z4, {==}, c, t7, spt2, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, e3 => (+x3 = {t1 : Nt.Wd}; +y2 = {t2 : Nt.Wd}; +n3 = Nt.Flat.size(k); +l = Lb(x3, y2, a1, t, b1, m, n3, a2, u, b2, m2, n2, Nil{}); +z3 = t3; +sh = {side.fine(ds, k, t, b1, x1, a1, s1, ea1, o1) : A.Sh.fine(t)}; Ali.alike.run(J(Join.third(), 1n+q, l, s, fs, ds, max, s, x3, y2, 1n+k, z3), 3n, 7n, t, b1, False{}, u, b2, False{}, Body(), Rt.Ins.node(10n), 1n+q, l, s, fs, {==}, {==}, Ac.sh.fits(t, sh), Ac.sh.fits(u, side.fine(ds, k, u, b2, x2, a2, s2, ea2, o2)), +e2 => goes => j.map(Body(), Join.third(), 1n+q, l, l, s, s, fs, ds, max, s, x3, y2, 1n+k, z3, (%e2 : J(Body(), 1n+q, Lb(x3, y2, a1, t, b1, m, n3, a2, _, b2, m2, n2, Nil{}), s, fs, ds, max, s, x3, y2, 1n+k, Z(k, t, s1, ea1, _, s2, ea2)); {\{Tuple: \{Tuple: fr => \{Tuple: fa => fe => \{Tuple: +hm2 => \{Tuple: hx => \{Tuple: +flat2 => \{Tuple: +deep2 => \{Tuple: +steps => sp2 => (+f2 = t4; +z2 = A.Block.size(A.Sh.r(t), Nt.Flat.size(1n+k)); +ask = Ad2.ask(t, 1n+k, sh, deep2); body.j(q, t, b1, b2, x1, x2, a1, m, a2, m2, n2, k, s1, ux, ea1, s2, uy, ea2, ds, max, s, fs, fa, fe, hm2, deep2, steps, K.p2.fst(Sp.Le(1n, A.Sh.r(t)), Sp.Le(A.Sh.r(t), 8n), Ad2.sh.most(t, sh)), Ac.sh.fits(t, sh), Ft.asked(z2, A.Flat.end(f2), As.flat.cap(f2, ds, max, hm2, flat2), ask), o1, (%Equal.sym(A.Sh, t, u, e2) : Side(ds, k, _, b2, x2, a2, s2, ea2); o2), sp2, Arg.room.run(1n+q, z2, ds, max, fs, fr, hm2, ask, s, f2, {==}, hx, flat2, Ac.room.steps(q, ds, max, f2, flat2, steps)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h22: Start(q, k, t1, t2, ds, max, s, fs) -> J(Body(), 1n+q, Lb(t1, t2, a1, t, b1, m, Nt.Flat.size(k), a2, t, b2, m2, n2, Nil{}), s, fs, ds, max, s, t1, t2, 1n+k, Z(k, t, s1, ea1, t, s2, ea2))}(kn)), goes), goes => j.map(Rt.Ins.node(10n), Join.third(), 1n+q, l, l, s, s, fs, ds, max, s, x3, y2, 1n+k, z3, node.j(10n, 1n+q, [Nt.Wd.adr{a1}, t6, Nt.Wd.num{m}, Nt.Wd.num{n3}, Nt.Wd.adr{a2}, A.Sh.wd(u, b2), Nt.Wd.num{m2}, Nt.Wd.num{n2}], s, fs, ds, max, s, x3, y2, 1n+k, z3, As.moves.refl(s), flat3, v2 => {==}, sp), goes))), node.j(10n, 1n+q, [Nt.Wd.adr{a1}, t6, Nt.Wd.num{m}, Nt.Wd.num{n4}, Nt.Wd.adr{a2}, A.Sh.wd(u, b2), Nt.Wd.num{m2}, Nt.Wd.num{n2}], s, fs, ds, max, s, x4, y3, 1n+k, z4, As.moves.refl(s), flat3, v3 => {==}, sp))); \{}}; \{}} : @+h3: Hp.Ex(Nat, m3 => Hp.Ex(Nat, n5 => Spot(t4, a2, u, b2, m3, n5))) -> J(Join.second(), 1n+q, [t1, t2, Nt.Wd.adr{a1}, t6, Nt.Wd.num{m}, Nt.Wd.num{Nt.Flat.size(k)}], s, fs, ds, max, s, t1, t2, 1n+k, t3)}(spot(t4, ds, max, a2, u, ea2, b2, x2, c, flat3, side.from(ds, k, u, b2, x2, a2, s2, ea2, o2))), node.j(6n, 1n+q, [Nt.Wd.adr{a1}, t6, Nt.Wd.num{m}, Nt.Wd.num{n1}], s, fs, ds, max, s, x5, y4, 1n+k, z, As.moves.refl(s), flat3, v => {==}, sp))); \{}}; \{}} : @+h4: Hp.Ex(Nat, m4 => Hp.Ex(Nat, n => Spot(t4, a1, t, b1, m4, n))) -> t5}(spot(f3, ds, max, a1, t, ea1, b1, x1, c, flat3, side.from(ds, k, t, b1, x1, a1, s1, ea1, o1)))); \{}}; \{}}; \{}}); \{}}; \{}}); \{}}; \{}}; \{}}; \{}}; \{}} : @+h5: Start(q, k, t1, t2, ds, max, s, fs) -> @+d12: Hp.Ex(Nat, b => Hp.Ex(A.Blk, x6 => Side(ds, k, t, b, x6, a1, s1, ea1))) -> @+d22: Hp.Ex(Nat, b => Hp.Ex(A.Blk, x6 => Side(ds, k, u, b, x6, a2, s2, ea2))) -> t5}(kn, side.of(f, ds, max, k, t, a1, s1, ea1, flat, sees1, l1), side.of(f, ds, max, k, u, a2, s2, ea2, flat, sees2, l2)))
