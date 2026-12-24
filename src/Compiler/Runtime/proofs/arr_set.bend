# arrays: Rt.array.set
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

# Results of a code
# -----------------

# Ad2.Tries for a code c with the locals ls
def T(+c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree) -> Data:
  Sp.Alt(Hp.Ex(Nt.State, t => Sp.And(D.Does(c, q, ls, s, fs, Nt.Res.ret{Nt.Wd.none{}, t}), Sp.And(As.Moves(s, t), A.Flat.is(Nt.State.flat(t), ds, max)))),
    Hp.Ex(Nat, a => Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, xs => Sp.And(D.Does(c, q, ls, s, fs, Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, t}),
      Sp.And(As.Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), xs, max), Sp.And(A.Dir.after(ds, xs), A.Arr(xs, a, 0n, k, z)))))))))

def t.map(+c: Nt.Ins, +d: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +l2: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree, h: T(c, q, ls, s, fs, ds, max, k, z),
  g: @+r: Nt.Res -> D.Does(c, q, ls, s, fs, r) -> D.Does(d, q, l2, s, fs, r)) -> T(d, q, l2, s, fs, ds, max, k, z):
  match h:
    case Inl{Tuple{+t, Tuple{e, rest}}}:
      Inl{(t, (g(Nt.Res.ret{Nt.Wd.none{}, t}, e), rest))}
    case Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{e, rest}}}}}:
      Inr{(a, (t, (xs, (g(Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, t}, e), rest))))}

def t.of(+c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree, +r: Nt.Res, h: Ad2.Tries(ds, max, s, r, k, z), g: @+x: Nt.Res -> {r == x : Nt.Res} -> D.Does(c, q, ls, s, fs, x)) -> T(c, q, ls, s, fs, ds, max, k, z):
  match h:
    case Inl{Tuple{+t, Tuple{e, rest}}}:
      Inl{(t, (g(Nt.Res.ret{Nt.Wd.none{}, t}, e), rest))}
    case Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{e, rest}}}}}:
      Inr{(a, (t, (xs, (g(Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, t}, e), rest))))}

def t.to(+c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree, +r: Nt.Res, h: T(c, q, ls, s, fs, ds, max, k, z), g: @+x: Nt.Res -> D.Does(c, q, ls, s, fs, x) -> {r == x : Nt.Res}) -> Ad2.Tries(ds, max, s, r, k, z):
  match h:
    case Inl{Tuple{+t, Tuple{e, rest}}}:
      Inl{(t, (g(Nt.Res.ret{Nt.Wd.none{}, t}, e), rest))}
    case Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{e, rest}}}}}:
      Inr{(a, (t, (xs, (g(Nt.Res.ret{Nt.Wd.arr{a, 0n, k}, t}, e), rest))))}

# The parts of the code
# ---------------------

def Set.copy() -> Nt.Ins:
  Rt.Go(Rt.Rt.array.copy(), [Rt.L(0n), Rt.L(1n), Rt.L(2n)])

def Set.some() -> Nt.Ins:
  Rt.Lt(Rt.N(64n), Rt.Block.count(Rt.L(0n)), Rt.Ret(Nt.Wd.none{}), Set.copy())

def Set.back() -> Nt.Ins:
  Rt.Put(Rt.L(7n), Rt.L(2n), Rt.Put(Rt.Plus(Rt.L(7n), Rt.N(1n)), Rt.Num(Rt.L(8n)), Rt.Put(Rt.Adr(0n, Rt.L(4n)), Rt.Num(Rt.L(8n)), Nt.Ins.ret{Nt.Exp.op{Nt.Op.arr{}, Rt.L(8n), Rt.Block.count(Rt.L(0n))}})))

def Set.news() -> Nt.Ins:
  Rt.Put(Rt.L(8n), Rt.L(4n), Rt.Put(Rt.Plus(Rt.L(8n), Rt.N(1n)), Rt.L(9n), Rt.Put(Rt.Plus(Rt.L(8n), Rt.N(2n)), Rt.L(10n), Set.back())))

def Set.push() -> Nt.Ins:
  Nt.Ins.let{Rt.Block.at(Rt.L(4n), Rt.L(1n)), Nt.Ins.let{Rt.Plus(Rt.L(3n), Rt.N(3n)), Rt.Get(Rt.Plus(Rt.L(7n), Rt.N(1n)), Rt.Get(Rt.L(7n), Set.news()))}}

def Set.two() -> Nt.Ins:
  Rt.Get(Rt.Adr(1n, Rt.L(4n)), Rt.Eq(Rt.Block.count(Rt.L(0n)), Rt.L(6n), Rt.Lt(Rt.L(3n), Rt.Block.last(Rt.L(4n), Rt.L(6n)), Set.push(), Set.copy()), Set.some()))

def Set.one() -> Nt.Ins:
  Rt.Get(Rt.L(3n), Rt.Get(Rt.Adr(0n, Rt.L(4n)), Rt.Eq(Rt.Adr(0n, Rt.L(5n)), Rt.L(3n), Set.two(), Set.some())))

def Set.run(+k: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Sl.Rt.array.set()}, [w, Nt.Wd.num{i}, v], s, fs)

def Set.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.array.set()}) == Some{Rt.Fun.array.set()} : Maybe<&2, Nt.Fun>}, Ac.Copy.found(fs))

def set.fun(+fs: List<&2, Nt.Fun>, h: Set.found(fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.array.set()}) == Some{Rt.Fun.array.set()} : Maybe<&2, Nt.Fun>}:
  (a, _) = h
  a

def set.copies(+fs: List<&2, Nt.Fun>, h: Set.found(fs)) -> Ac.Copy.found(fs):
  (_, a) = h
  a

def set.head(+q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, found: Set.found(fs), h: D.Does(D.Fun.body(Rt.Fun.array.set()), q, [w, Nt.Wd.num{i}, v], s, fs, r)) -> {Set.run(1n+q, w, i, v, s, fs) == r : Nt.Res}:
  D.fun.run(Rt.Fun.array.set(), q, [w, Nt.Wd.num{i}, v], s, fs, r, set.fun(fs, found), {==}, h)

def set.body(+q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, p: {Nt.State.test(s, Nt.Test.ptr{}, Rt.L(2n), Sl.Exp.any(), [w, Nt.Wd.num{i}, v]) == Some{False{}} : Maybe<&2, Bool>},
  e: {Nt.State.exp(s, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), [w, Nt.Wd.num{i}, v]) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, h: D.Does(Set.one(), q, [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}], s, fs, r)) -> D.Does(D.Fun.body(Rt.Fun.array.set()), q, [w, Nt.Wd.num{i}, v], s, fs, r):
  Inr{(p, (Nt.Wd.adr{a}, (e, h)))}

def set.ptr.body(+q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, p: {Nt.State.test(s, Nt.Test.ptr{}, Rt.L(2n), Sl.Exp.any(), [w, Nt.Wd.num{i}, v]) == Some{True{}} : Maybe<&2, Bool>}) ->
  D.Does(D.Fun.body(Rt.Fun.array.set()), q, [w, Nt.Wd.num{i}, v], s, fs, Nt.Res.ret{Nt.Wd.none{}, s}):
  Inl{(p, Ar.ret.does(s, q, Nt.Wd.none{}, [w, Nt.Wd.num{i}, v], fs))}

# A new version in its block
# --------------------------

def P1(+f: Nt.Wd, +q: Nat, +b: Nat) -> Nt.Wd:
  Ao.Wrote(f, q, Nt.Wd.num{b})

def P2(+f: Nt.Wd, +q: Nat, +b: Nat, +m: Nat) -> Nt.Wd:
  Ao.Wrote(P1(f, q, b), 1n+q, Nt.Wd.num{m})

def P3(+f: Nt.Wd, +q: Nat, +b: Nat, +m: Nat, +e: Nt.Wd) -> Nt.Wd:
  Ao.Wrote(P2(f, q, b, m), 2n+q, e)

def P4(+f: Nt.Wd, +q: Nat, +b: Nat, +m: Nat, +e: Nt.Wd, +x: Nat, +v: Nt.Wd) -> Nt.Wd:
  Ao.Wrote(P3(f, q, b, m, e), x, v)

def P5(+f: Nt.Wd, +q: Nat, +b: Nat, +m: Nat, +e: Nt.Wd, +x: Nat, +v: Nt.Wd) -> Nt.Wd:
  Ao.Wrote(P4(f, q, b, m, e, x, v), 1n+x, Nt.Wd.num{q})

def P6(+f: Nt.Wd, +q: Nat, +b: Nat, +m: Nat, +e: Nt.Wd, +x: Nat, +v: Nt.Wd) -> Nt.Wd:
  Ao.Wrote(P5(f, q, b, m, e, x, v), b, Nt.Wd.num{q})

def S3(+s: Nt.State, +f: Nt.Wd, +q: Nat, +b: Nat, +m: Nat, +e: Nt.Wd) -> Nt.State:
  Ao.With(Ao.With(Ao.With(s, P1(f, q, b)), P2(f, q, b, m)), P3(f, q, b, m, e))

def S5(+s: Nt.State, +f: Nt.Wd, +q: Nat, +b: Nat, +m: Nat, +e: Nt.Wd, +x: Nat, +v: Nt.Wd) -> Nt.State:
  Ao.With(Ao.With(S3(s, f, q, b, m, e), P4(f, q, b, m, e, x, v)), P5(f, q, b, m, e, x, v))

def S6(+s: Nt.State, +f: Nt.Wd, +q: Nat, +b: Nat, +m: Nat, +e: Nt.Wd, +x: Nat, +v: Nt.Wd) -> Nt.State:
  Ao.With(S5(s, f, q, b, m, e, x, v), P6(f, q, b, m, e, x, v))

def push.moves(+s: Nt.State, +f: Nt.Wd, +q: Nat, +b: Nat, +m: Nat, +e: Nt.Wd, +x: Nat, +v: Nt.Wd) -> As.Moves(s, S6(s, f, q, b, m, e, x, v)):
  +s1 = Ao.With(s, P1(f, q, b))
  +s2 = Ao.With(s1, P2(f, q, b, m))
  +s3 = S3(s, f, q, b, m, e)
  +s4 = Ao.With(s3, P4(f, q, b, m, e, x, v))
  +s5 = S5(s, f, q, b, m, e, x, v)
  +s6 = S6(s, f, q, b, m, e, x, v)
  As.moves.trans(s, s1, s6, As.moves.with(s, P1(f, q, b)), As.moves.trans(s1, s2, s6, As.moves.with(s1, P2(f, q, b, m)), As.moves.trans(s2, s3, s6, As.moves.with(s2, P3(f, q, b, m, e)),
    As.moves.trans(s3, s4, s6, As.moves.with(s3, P4(f, q, b, m, e, x, v)), As.moves.trans(s4, s5, s6, As.moves.with(s4, P5(f, q, b, m, e, x, v)), As.moves.with(s5, P6(f, q, b, m, e, x, v)))))))

def Ls8(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +x: Nat, +q: Nat, +m: Nat, +e: Nt.Wd) -> List<&2, Nt.Wd>:
  [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}, Nt.Wd.adr{x}, Nt.Wd.adr{q}, Nt.Wd.num{m}, e]

def back.does(s: Nt.State, +q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +x: Nat, +q: Nat, +m: Nat, +e: Nt.Wd, +k: Nat, +f: Nt.Wd, +g: Nt.Wd, +fs: List<&2, Nt.Fun>, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +hg: {Nt.State.flat(s) == g : Nt.Wd}, +pg: {Nt.Flat.pages(g) == Nt.Flat.pages(f) : Nat}, +ix: Sp.Le(2n+x, A.Flat.end(f)), +iq: Sp.Le(1n+q, A.Flat.end(f)), +ib: Sp.Le(1n+b, A.Flat.end(f)), +deep: Sp.Le(k, Nt.Flat.depth()), +en: {Nt.Flat.size(k) == n : Nat},
  +cw: {Nt.State.exp(s, Rt.Block.count(Rt.L(0n)), Ls8(w, i, v, a, b, t, n, x, q, m, e)) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}) ->
  D.Does(Set.back(), q1, Ls8(w, i, v, a, b, t, n, x, q, m, e), s, fs, Nt.Res.ret{Nt.Wd.arr{q, 0n, k}, Ao.With(Ao.With(Ao.With(s, Ao.Wrote(g, x, v)), Ao.Wrote(Ao.Wrote(g, x, v), 1n+x, Nt.Wd.num{q})), Ao.Wrote(Ao.Wrote(Ao.Wrote(g, x, v), 1n+x, Nt.Wd.num{q}), b, Nt.Wd.num{q}))}):
  match s:
    case Nt.State{+mm, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      +g1 = Ao.Wrote(g, x, v)
      +g2 = Ao.Wrote(g1, 1n+x, Nt.Wd.num{q})
      +g3 = Ao.Wrote(g2, b, Nt.Wd.num{q})
      +e0 = {Equal.sym(Nat, A.Flat.end(g), end, Af.end.pages(g, f, pg)) : {end == A.Flat.end(g) : Nat}}
      +e1 = {Equal.trans(Nat, end, A.Flat.end(g), A.Flat.end(g1), e0, Af.end.pages(g, g1, {==})) : {end == A.Flat.end(g1) : Nat}}
      +e2 = {Equal.trans(Nat, end, A.Flat.end(g1), A.Flat.end(g2), e1, Af.end.pages(g1, g2, {==})) : {end == A.Flat.end(g2) : Nat}}
      +s1 = Ao.With(s0, g1)
      +s2 = Ao.With(s1, g2)
      +fq = Ft.below(q, end, c, L.lin([q, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (iq, Unit{}), {==}))
      +nq = {Ao.num.adr(q, fq) : {Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{q}, Nt.Wd.adr{0n}) == Some{Nt.Wd.num{q}} : Maybe<&2, Nt.Wd>}}
      (v, (s1, ({==}, (Ao.store(s0, g, Some{Nt.Wd.adr{x}}, x, v, hg, {==}, (%e0 : Sp.Le(1n+x, _); L.lin([x, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (ix, Unit{}), {==}))),
        (Nt.Wd.num{q}, (s2, (nq, (Ao.store(s1, g1, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}), 1n+x, Nt.Wd.num{q}, Ao.flat.with(s0, g1), Ao.plus(x, 1n, 1n+x, {==}, Ft.below(1n+x, end, c, L.lin([x, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (ix, Unit{}), {==}))), (%e1 : Sp.Le(2n+x, _); ix)),
          (Nt.Wd.num{q}, (Ao.With(s2, g3), (nq, (Ao.store(s2, g2, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}), b, Nt.Wd.num{q}, Ao.flat.with(s1, g2), Ase.adr.exp(b, 0n, b, K.add.zero(b), Ft.below(b, end, c, L.lin([b, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (ib, Unit{}), {==}))), (%e2 : Sp.Le(1n+b, _); ib)),
            (Nt.Wd.arr{q, 0n, k}, (Ao.op.at(Nt.Op.arr{}, Some{Nt.Wd.adr{q}}, Nt.State.exp(s0, Rt.Block.count(Rt.L(0n)), Ls8(w, i, v, a, b, t, n, x, q, m, e)), Nt.Wd.adr{q}, Nt.Wd.num{n}, Some{Nt.Wd.arr{q, 0n, k}}, {==}, cw,
              (%en : {Nt.Op.run(Nt.Op.arr{}, Nt.Wd.adr{q}, Nt.Wd.num{_}) == Some{Nt.Wd.arr{q, 0n, k}} : Maybe<&2, Nt.Wd>}; An.whole(q, k, deep, Ft.eight(q, end, c, iq)))), {==}))))))))))))))

def Cw(+s: Nt.State, +w: Nt.Wd, +n: Nat) -> Data:
  {Nt.State.exp(s, Rt.Block.count(Rt.L(0n)), [w]) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}

def cw.of(s: Nt.State, u: Nt.State, +w: Nt.Wd, +n: Nat, +ls: List<&2, Nt.Wd>, h: Cw(s, w, n)) -> {Nt.State.exp(u, Rt.Block.count(Rt.L(0n)), Con{w, ls}) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}:
  match s u:
    case Nt.State{_, _, _, _, _} Nt.State{_, _, _, _, _}:
      h

def news.does(s: Nt.State, +q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +x: Nat, +q: Nat, +m: Nat, +e: Nt.Wd, +k: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +ix: Sp.Le(2n+x, A.Flat.end(f)), +iq: Sp.Le(3n+q, A.Flat.end(f)), +ib: Sp.Le(1n+b, A.Flat.end(f)), +deep: Sp.Le(k, Nt.Flat.depth()), +en: {Nt.Flat.size(k) == n : Nat}, +cw: Cw(s, w, n)) ->
  D.Does(Set.news(), q1, Ls8(w, i, v, a, b, t, n, x, q, m, e), s, fs, Nt.Res.ret{Nt.Wd.arr{q, 0n, k}, S6(s, f, q, b, m, e, x, v)}):
  match s:
    case Nt.State{+mm, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      +g1 = P1(f, q, b)
      +g2 = P2(f, q, b, m)
      +g3 = P3(f, q, b, m, e)
      +e1 = {Af.end.pages(f, g1, {==}) : {end == A.Flat.end(g1) : Nat}}
      +e2 = {Af.end.pages(f, g2, {==}) : {end == A.Flat.end(g2) : Nat}}
      +s1 = Ao.With(s0, g1)
      +s2 = Ao.With(s1, g2)
      +s3 = Ao.With(s2, g3)
      (Nt.Wd.num{b}, (s1, ({==}, (Ao.store(s0, f, Some{Nt.Wd.adr{q}}, q, Nt.Wd.num{b}, hf, {==}, L.lin([q, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (iq, Unit{}), {==})),
        (Nt.Wd.num{m}, (s2, ({==}, (Ao.store(s1, g1, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{q}, Nt.Wd.num{1n}), 1n+q, Nt.Wd.num{m}, Ao.flat.with(s0, g1), Ao.plus(q, 1n, 1n+q, {==}, Ft.below(1n+q, end, c, L.lin([q, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (iq, Unit{}), {==}))), (%e1 : Sp.Le(2n+q, _); L.lin([q, end], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (iq, Unit{}), {==}))),
          (e, (s3, ({==}, (Ao.store(s2, g2, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{q}, Nt.Wd.num{2n}), 2n+q, e, Ao.flat.with(s1, g2), Ao.plus(q, 2n, 2n+q, {==}, Ft.below(2n+q, end, c, L.lin([q, end], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (iq, Unit{}), {==}))), (%e2 : Sp.Le(3n+q, _); iq)),
            back.does(s3, q1, w, i, v, a, b, t, n, x, q, m, e, k, f, g3, fs, c, Ao.flat.with(s2, g3), {==}, ix, L.lin([q, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (iq, Unit{}), {==}), ib, deep, en, cw.of(s0, s3, w, n, [Nt.Wd.num{i}, v, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}, Nt.Wd.adr{x}, Nt.Wd.adr{q}, Nt.Wd.num{m}, e], cw))))))))))))))

def push.does(s: Nt.State, +q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +m: Nat, +e: Nt.Wd, +k: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +ix: Sp.Le(2n+Ag.Place(i, b), A.Flat.end(f)), +iq: Sp.Le(6n+a, A.Flat.end(f)), +ib: Sp.Le(1n+b, A.Flat.end(f)), +deep: Sp.Le(k, Nt.Flat.depth()), +en: {Nt.Flat.size(k) == n : Nat}, +cw: Cw(s, w, n),
  +ie: A.Is(Nt.Flat.ws(f), Ag.Place(i, b), e), +im: A.Is(Nt.Flat.ws(f), 1n+Ag.Place(i, b), Nt.Wd.num{m})) ->
  D.Does(Set.push(), q1, [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}], s, fs, Nt.Res.ret{Nt.Wd.arr{3n+a, 0n, k}, S6(s, f, 3n+a, b, m, e, Ag.Place(i, b), v)}):
  match s:
    case Nt.State{+mm, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      +x = Ag.Place(i, b)
      (Nt.Wd.adr{x}, (Ac.at.exp(b, i, x, {==}, f, c, ix), (Nt.Wd.adr{3n+a}, (Ao.plus(a, 3n, 3n+a, {==}, Ft.below(3n+a, end, c, L.lin([a, end], L.P{L.C{3n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{6n}, L.V{0n}}, L.V{1n}}], (iq, Unit{}), {==}))),
        (Nt.Wd.num{m}, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}), 1n+x, Nt.Wd.num{m}, hf, Ao.plus(x, 1n, 1n+x, {==}, Ft.below(1n+x, end, c, K.le.trans(1n+x, 2n+x, end, L.le.up(1n, 1n+x), ix))), ix, im),
          (e, (Ao.fetch(s0, f, Some{Nt.Wd.adr{x}}, x, e, hf, {==}, K.le.trans(1n+x, 2n+x, end, L.le.up(1n, 1n+x), ix), ie),
            news.does(s0, q1, w, i, v, a, b, t, n, x, 3n+a, m, e, k, f, fs, c, hf, ix, iq, ib, deep, en, cw)))))))))

# where the version is
def Ver(+k: Nat, +b: Nat, +us: List<&2, A.Old>) -> Nat:
  A.Olds.top(us, A.Block.first(Nt.Flat.size(k), b))

def ver.top(+k: Nat, +b: Nat, +us: List<&2, A.Old>, +few: Sp.Le(1n+A.Olds.len(us), Nt.Flat.size(k))) -> Sp.Le(6n+Ver(k, b, us), Nat.add(A.Block.size(Nt.Flat.size(k)), b)):
  +n = Nt.Flat.size(k)
  +p = A.Block.first(n, b)
  +a = Ver(k, b, us)
  +u = A.Olds.len(us)
  +h1 = {L.le.eq(a, Nat.add(Nat.mul(3n, u), p), Am.top.len(us, p)) : Sp.Le(a, Nat.add(Nat.mul(3n, u), Nat.add(n, Nat.add(n, 2n+b))))}
  L.lin([a, n, b, u], L.P{L.C{6n}, L.V{0n}}, L.P{L.P{L.C{5n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}}, L.V{2n}}, [L.F{L.V{0n}, L.P{L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.C{0n}}}}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{2n}}}}}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{1n}}], (h1, (few, (few, (few, Unit{})))), {==})

def inside(+k: Nat, +b: Nat, +us: List<&2, A.Old>, +m: Nat, +e: Nt.Wd, +i: Nat, +v: Nt.Wd, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +few: Sp.Le(1n+A.Olds.len(us), Nt.Flat.size(k))) ->
  Au.Inside(Au.Push(3n+Ver(k, b, us), b, m, e, i, v), b, Nat.add(A.Block.size(Nt.Flat.size(k)), b)):
  +n = Nt.Flat.size(k)
  +p = A.Block.first(n, b)
  +a = Ver(k, b, us)
  +u = A.Olds.len(us)
  +eq = {Am.top.len(us, p) : {a == Nat.add(Nat.mul(3n, u), p) : Nat}}
  +h1 = {L.le.eq(a, Nat.add(Nat.mul(3n, u), p), eq) : Sp.Le(a, Nat.add(Nat.mul(3n, u), Nat.add(n, Nat.add(n, 2n+b))))}
  +h0 = {L.le.eq(Nat.add(Nat.mul(3n, u), p), a, Equal.sym(Nat, a, Nat.add(Nat.mul(3n, u), p), eq)) : Sp.Le(Nat.add(Nat.mul(3n, u), Nat.add(n, Nat.add(n, 2n+b))), a)}
  +top = {L.lin([a, n, b, u], L.P{L.C{6n}, L.V{0n}}, L.P{L.P{L.C{5n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}}, L.V{2n}}, [L.F{L.V{0n}, L.P{L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.C{0n}}}}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{2n}}}}}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{1n}}], (h1, (few, (few, (few, Unit{})))), {==}) : Sp.Le(6n+a, Nat.add(5n+Nat.mul(5n, n), b))}
  +z = Nat.add(5n+Nat.mul(5n, n), b)
  +x = Ag.Place(i, b)
  +bx = {L.lin([b, i], L.V{0n}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.P{L.C{2n}, L.V{0n}}}, [], Unit{}, {==}) : Sp.Le(b, x)}
  +xz = {L.lin([i, b, n], L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}}, L.P{L.P{L.C{5n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.V{1n}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}], (lt, (lt, Unit{})), {==}) : Sp.Le(2n+x, z)}
  +ba = {L.lin([b, a, u, n], L.V{0n}, L.V{1n}, [L.F{L.P{L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}}, L.V{1n}}], (h0, Unit{}), {==}) : Sp.Le(b, a)}
  ((L.lin([b, a], L.V{0n}, L.P{L.C{3n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (ba, Unit{}), {==}), L.lin([a, z], L.P{L.C{1n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.C{6n}, L.V{0n}}, L.V{1n}}], (top, Unit{}), {==})), ((L.lin([b, a], L.V{0n}, L.P{L.C{1n}, L.P{L.C{3n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (ba, Unit{}), {==}), L.lin([a, z], L.P{L.C{1n}, L.P{L.C{1n}, L.P{L.C{3n}, L.V{0n}}}}, L.V{1n}, [L.F{L.P{L.C{6n}, L.V{0n}}, L.V{1n}}], (top, Unit{}), {==})), ((L.lin([b, a], L.V{0n}, L.P{L.C{2n}, L.P{L.C{3n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (ba, Unit{}), {==}), top),
    ((bx, K.le.trans(1n+x, 2n+x, z, L.le.up(1n, 1n+x), xz)), ((K.le.trans(b, x, 1n+x, bx, L.le.up(1n, x)), xz), ((K.le.refl(b), L.lin([b, n], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{5n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}}, L.V{0n}}, [], Unit{}, {==})), Unit{}))))))

def no.nil(ds: List<&2, A.Blk>, +b: Nat, +x: A.Blk, -T: Data, has: A.Dir.has(ds, b, x), e: {ds == Nil{} : List<&2, A.Blk>}) -> T:
  match ds has:
    case Nil{} h:
      Empty.absurd(T, h)
    case Con{+y, +rest} _:
      K.ff(T, Equal.cong(List<&2, A.Blk>, Bool, l => List.is_empty(&2, A.Blk, l), Con{y, rest}, Nil{}, e))

def word.zero(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +ps: List<&2, Am.Put>, +b: Nat, +x: A.Blk, +end: Nat, +o: Am.Out(ps, 0n, 1n), +has: A.Dir.has(ds, b, x), +e: {A.Dir.end(ds) == end : Nat},
  h: Sp.Alt(Sp.And(A.Is(ws, 0n, Nt.Wd.num{0n}), {ds == Nil{} : List<&2, A.Blk>}), A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)}))) -> A.Is(Am.Puts(ps, ws), 0n, Nt.Wd.num{end}):
  match h:
    case Inl{Tuple{_, g}}:
      no.nil(ds, b, x, A.Is(Am.Puts(ps, ws), 0n, Nt.Wd.num{end}), has, g)
    case Inr{i}:
      %e : A.Is(Am.Puts(ps, ws), 0n, Nt.Wd.num{_})
      Am.is.out(ps, ws, 0n, 1n, 0n, Nt.Wd.num{A.Dir.end(ds)}, {==}, {==}, o, i)

def holds.push(+f: Nt.Wd, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +max: Nat, +ps: List<&2, Am.Put>, +b: Nat, +x: A.Blk, +hi: Nat, +low: Sp.Le(8n, b), +ins: Au.Inside(ps, b, hi), +has: A.Dir.has(ds, b, x), in: A.Dir.in(xs, Am.Puts(ps, Nt.Flat.ws(f))),
  +e: {A.Dir.end(ds) == A.Dir.end(xs) : Nat}, h: A.Flat.is(f, ds, max)) -> Af.Holds(Am.Puts(ps, Nt.Flat.ws(f)), Nt.Flat.pages(f), xs, max):
  (_, (w0, (w1, (end, (one, le))))) = h
  +ws = Nt.Flat.ws(f)
  +o0 = {Au.out.below(ps, b, hi, 0n, 1n, K.le.trans(1n, 8n, b, {==}, low), ins) : Am.Out(ps, 0n, 1n)}
  +o1 = {Au.out.below(ps, b, hi, 1n, 2n, K.le.trans(2n, 8n, b, {==}, low), ins) : Am.Out(ps, 1n, 2n)}
  (in, (Inr{word.zero(ds, ws, ps, b, x, A.Dir.end(xs), o0, has, e, w0)}, (Af.w.one(Nt.Flat.pages(f), A.Flat.end(f), ws, ps, o1, w1), ((%e : Sp.Le(_, A.Flat.end(f)); end), (one, le)))))

def flat.in(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> A.Dir.in(ds, Nt.Flat.ws(f)):
  (a, _) = h
  a

def push.dir(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +x: A.Blk, +y: A.Blk, +ps: List<&2, Am.Put>, +g: Nt.Wd, +hi: Nat, +ew: {Nt.Flat.ws(g) == Am.Puts(ps, Nt.Flat.ws(f)) : List<&2, Nt.Wd>}, +ep: {Nt.Flat.pages(g) == Nt.Flat.pages(f) : Nat},
  +low: Sp.Le(8n, b), +ins: Au.Inside(ps, b, hi), +has: A.Dir.has(ds, b, x), +h: A.Flat.is(f, ds, max), c: Ad.Changed(ds, Am.Puts(ps, Nt.Flat.ws(f)), b, y)) ->
  Hp.Ex(List<&2, A.Blk>, xs => Sp.And(A.Flat.is(g, xs, max), Sp.And(A.Dir.after(ds, xs), A.Dir.has(xs, b, y)))):
  (+xs, (in, (has2, af0))) = c
  +af = {af0 : A.Blks.after(ds, xs)}
  (xs, (Af.is.of(g, xs, max, Am.Puts(ps, Nt.Flat.ws(f)), Nt.Flat.pages(f), ew, ep, holds.push(f, ds, xs, max, ps, b, x, hi, low, ins, has, in, Ad.blks.end(ds, xs, af), h)), (Ad.after.blks(ds, xs, af), has2)))

# the memory after the push: the old arrays are there, and the new version at the head of its block
def push.flat(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +k: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +m: Nat, +e: Nt.Wd, +i: Nat, +v: Nt.Wd, +sc: {A.Wd.is_scalar(v) == True{} : Bool}, +get: Al.Same(es, i, A.El{e, m}),
  +few: Sp.Le(1n+A.Olds.len(us), Nt.Flat.size(k)), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +has: A.Dir.has(ds, b, A.Blk{k, es, us}), +low: Sp.Le(8n, b), +fine: A.Blk.fine(A.Blk{k, es, us}, b), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat},
  +size: A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{Nt.Flat.size(k)}), +els: A.Els.in(es, Nt.Flat.ws(f), 2n+b), +olds: A.Olds.in(us, Nt.Flat.ws(f), b, A.Block.first(Nt.Flat.size(k), b)), +h: A.Flat.is(f, ds, max)) ->
  Hp.Ex(List<&2, A.Blk>, xs => Sp.And(A.Flat.is(P6(f, 3n+Ver(k, b, us), b, m, e, Ag.Place(i, b), v), xs, max), Sp.And(A.Dir.after(ds, xs), A.Dir.has(xs, b, Au.Pushed(k, es, us, 3n+Ver(k, b, us), m, e, i, v))))):
  +n = Nt.Flat.size(k)
  +q = {3n+Ver(k, b, us) : Nat}
  +ps = Au.Push(q, b, m, e, i, v)
  +ws = Nt.Flat.ws(f)
  +y = Au.Pushed(k, es, us, q, m, e, i, v)
  +ins = {inside(k, b, us, m, e, i, v, lt, few) : Au.Inside(ps, b, Nat.add(A.Block.size(n), b))}
  push.dir(f, ds, max, b, A.Blk{k, es, us}, y, ps, P6(f, q, b, m, e, Ag.Place(i, b), v), Nat.add(A.Block.size(n), b), {==}, {==}, low, ins, has, h,
    Ad.dir.push(ds, ws, ps, b, A.Blk{k, es, us}, y, Ad.after.push(k, es, us, q, m, e, i, v, get), ins, Ad.fine.push(k, es, us, b, q, {==}, m, e, i, v, sc, get, few, fine),
      Au.push.in(b, n, es, us, m, e, i, v, q, {==}, ws, len, lt, size, els, olds), flat.in(f, ds, max, h), has))

def tree.push(+k: Nat, +i: Nat, +es: List<&2, A.El>, +v: Nt.Wd, +q: Nat, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}) -> {At.Tree.put(k, i, v, A.Els.tree(k, 0n, es)) == A.Els.tree(k, 0n, A.Els.set(es, i, A.El{v, q})) : Sp.Tree}:
  %K.add.zero(i) : {At.Tree.put(k, i, v, A.Els.tree(k, 0n, es)) == A.Els.tree(k, 0n, A.Els.set(es, _, A.El{v, q})) : Sp.Tree}
  Equal.sym(Sp.Tree, A.Els.tree(k, 0n, A.Els.set(es, Nat.add(i, 0n), A.El{v, q})), At.Tree.put(k, i, v, A.Els.tree(k, 0n, es)),
    At.tree.set(k, 0n, i, es, v, q, lt, (%Equal.sym(Nat, A.Els.len(es), Nt.Flat.size(k), len) : Sp.Le(1n+Nat.add(i, 0n), _); (%Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : Sp.Le(1n+_, Nt.Flat.size(k)); lt))))

def arr.push(+xs: List<&2, A.Blk>, +b: Nat, +k: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +m: Nat, +e: Nt.Wd, +i: Nat, +v: Nt.Wd, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat},
  has: A.Dir.has(xs, b, Au.Pushed(k, es, us, 3n+Ver(k, b, us), m, e, i, v))) -> A.Arr(xs, 3n+Ver(k, b, us), 0n, k, At.Tree.put(k, i, v, A.Els.tree(k, 0n, es))):
  +q = {3n+Ver(k, b, us) : Nat}
  +n = Nt.Flat.size(k)
  +y = {A.Els.set(es, i, A.El{v, q}) : List<&2, A.El>}
  +ly = {Equal.trans(Nat, A.Els.len(y), A.Els.len(es), n, Ae.len.set(es, i, A.El{v, q}), len) : {A.Els.len(y) == n : Nat}}
  (y, ((b, (Au.Pushed(k, es, us, q, m, e, i, v), (has, (%Equal.sym(Bool, Nat.is_eq(q, q), True{}, K.eq.refl(q)) : {A.Pick(_, y, A.Vers.at(us, A.Els.undo(y, A.Old{i, m, e}), A.Block.first(n, b), q)) == Some{y} : Maybe<&2, List<&2, A.El>>}; {==})))),
    ((%Equal.sym(Nat, A.Els.len(y), n, ly) : Sp.Le(Nat.add(n, 0n), _); L.le.eq(Nat.add(n, 0n), n, K.add.zero(n))), (An.at.zero(k), tree.push(k, i, es, v, q, lt, len)))))

# The push from the code
# ----------------------

def Home2(+ds: List<&2, A.Blk>, +a: Nat, +b: Nat, +k: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +ea: List<&2, A.El>) -> Data:
  Sp.And(A.Dir.has(ds, b, A.Blk{k, es, us}), {A.Vers.at(us, es, A.Block.first(Nt.Flat.size(k), b), a) == Some{ea} : Maybe<&2, List<&2, A.El>>})

# what is known of the block at b with the version at a
def Home(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +b: Nat, +k: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +ea: List<&2, A.El>) -> Data:
  Sp.And(Ag.Block.is(A.Blk{k, es, us}, b, Nt.Flat.ws(f), A.Dir.end(ds)), Home2(ds, a, b, k, es, us, ea))

def t.push(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +b: Nat, +k: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +m: Nat, +e: Nt.Wd, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +cw: Cw(s, w, Nt.Flat.size(k)), +sc: {A.Wd.is_scalar(v) == True{} : Bool}, +get: Al.Same(es, i, A.El{e, m}), +few: Sp.Le(1n+A.Olds.len(us), Nt.Flat.size(k)), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()),
  +hi: Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(k)), b), A.Flat.end(f)), +els: A.Els.in(es, Nt.Flat.ws(f), 2n+b),
  h: Hp.Ex(List<&2, A.Blk>, xs => Sp.And(A.Flat.is(P6(f, 3n+Ver(k, b, us), b, m, e, Ag.Place(i, b), v), xs, max), Sp.And(A.Dir.after(ds, xs), A.Dir.has(xs, b, Au.Pushed(k, es, us, 3n+Ver(k, b, us), m, e, i, v)))))) ->
  T(Set.push(), q1, [w, Nt.Wd.num{i}, v, Nt.Wd.adr{Ver(k, b, us)}, Nt.Wd.num{b}, Nt.Wd.num{Ver(k, b, us)}, Nt.Wd.num{Nt.Flat.size(k)}], s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, 0n, es))):
  (+xs, (flat, (af, has))) = h
  +n = Nt.Flat.size(k)
  +a = Ver(k, b, us)
  +q = {3n+a : Nat}
  +x = Ag.Place(i, b)
  +end = A.Flat.end(f)
  +hz = {hi : Sp.Le(Nat.add(5n+Nat.mul(5n, n), b), end)}
  +at = {Ae.els.at(es, Nt.Flat.ws(f), 2n+b, i, e, m, els, get) : Sp.And(A.Is(Nt.Flat.ws(f), x, e), A.Is(Nt.Flat.ws(f), 1n+x, Nt.Wd.num{m}))}
  +t = S6(s, f, q, b, m, e, x, v)
  Inr{(q, (t, (xs, (push.does(s, q1, w, i, v, a, b, a, n, m, e, k, f, fs, c, hf, L.lin([i, b, end, n], L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{3n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{3n}}, L.F{L.P{L.P{L.C{5n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}], (lt, (lt, (hz, Unit{}))), {==}),
      K.le.trans(6n+a, Nat.add(A.Block.size(n), b), end, ver.top(k, b, us, few), hi), L.lin([b, end, n], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}), deep, {==}, cw, L.fst(A.Is(Nt.Flat.ws(f), x, e), A.Is(Nt.Flat.ws(f), 1n+x, Nt.Wd.num{m}), at), L.snd(A.Is(Nt.Flat.ws(f), x, e), A.Is(Nt.Flat.ws(f), 1n+x, Nt.Wd.num{m}), at)),
    (push.moves(s, f, q, b, m, e, x, v), ((%Equal.sym(Nt.Wd, Nt.State.flat(t), P6(f, q, b, m, e, x, v), Ao.flat.with(S5(s, f, q, b, m, e, x, v), P6(f, q, b, m, e, x, v))) : A.Flat.is(_, xs, max); flat), (af, arr.push(xs, b, k, es, us, m, e, i, v, lt, len, has))))))))}

# The copy from the code
# ----------------------

def Facts(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ea: List<&2, A.El>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +q: Nat) -> Data:
  Sp.And(Ac.Copy.found(fs), Sp.And(Sp.Le(max, U32.to_nat(Sp.Pages.most())), Sp.And({Nt.State.flat(s) == f : Nt.Wd}, Sp.And({Sp.State.max(s) == max : Nat}, Sp.And(A.Flat.is(f, ds, max), Sp.And(Ac.Copy.good(k, i, s0, ea, v), Sp.And(A.Dir.sees(ds, a, ea), Sp.Le(Ac.Steps(max), q))))))))

def copy.args(s: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Nt.State.exps(s, [Rt.L(0n), Rt.L(1n), Rt.L(2n)], Con{w, Con{Nt.Wd.num{i}, Con{v, ls}}}) == Some{[w, Nt.Wd.num{i}, v]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def t.copy(+q: Nat, +ls: List<&2, Nt.Wd>, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ea: List<&2, A.El>, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Facts(f, ds, max, a, s0, k, i, v, ea, s, fs, q)) ->
  T(Set.copy(), q, Con{Nt.Wd.arr{a, s0, k}, Con{Nt.Wd.num{i}, Con{v, ls}}}, s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))):
  (found, (hm, (hf, (hx, (flat, (good, (sees, steps))))))) = h
  +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
  t.of(Set.copy(), q, Con{w, Con{Nt.Wd.num{i}, Con{v, ls}}}, s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea)), Ac.Copy.run(q, w, i, v, s, fs),
    Ac.copy.run(q, a, s0, k, i, v, ds, ea, max, s, f, fs, found, hm, hf, hx, flat, good, sees, steps), +x => e => ([w, Nt.Wd.num{i}, v], (copy.args(s, w, i, v, ls), e)))

def facts.flat(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ea: List<&2, A.El>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +q: Nat, h: Facts(f, ds, max, a, s0, k, i, v, ea, s, fs, q)) -> A.Flat.is(Nt.State.flat(s), ds, max):
  (_, (_, (hf, (_, (flat, _))))) = h
  %Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : A.Flat.is(_, ds, max)
  flat

# the test of a small array
def small.test(s: Nt.State, u: Nt.State, +w: Nt.Wd, +n: Nat, +ls: List<&2, Nt.Wd>, h: Cw(s, w, n)) -> {Nt.State.test(u, Nt.Test.lt{}, Rt.N(64n), Rt.Block.count(Rt.L(0n)), Con{w, ls}) == Some{Nat.is_lt(64n, n)} : Maybe<&2, Bool>}:
  match s u:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} Nt.State{_, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Nt.State{m1, g1, p1, x1, o1}, Rt.Block.count(Rt.L(0n)), [w]), Some{Nt.Wd.num{n}}, h) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{64n}}, _) == Some{Nat.is_lt(64n, n)} : Maybe<&2, Bool>}
      {==}

def t.some.go(+b: Bool, +q: Nat, +ls: List<&2, Nt.Wd>, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ea: List<&2, A.El>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +h: Facts(f, ds, max, a, s0, k, i, v, ea, s, fs, q),
  +e: {Nt.State.test(s, Nt.Test.lt{}, Rt.N(64n), Rt.Block.count(Rt.L(0n)), Con{Nt.Wd.arr{a, s0, k}, Con{Nt.Wd.num{i}, Con{v, ls}}}) == Some{b} : Maybe<&2, Bool>}, d: Ae.Known(b)) ->
  T(Set.some(), q, Con{Nt.Wd.arr{a, s0, k}, Con{Nt.Wd.num{i}, Con{v, ls}}}, s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))):
  match d:
    case Inl{+t}:
      +l = {Con{Nt.Wd.arr{a, s0, k}, Con{Nt.Wd.num{i}, Con{v, ls}}} : List<&2, Nt.Wd>}
      +e1 = {(%t : {Nt.State.test(s, Nt.Test.lt{}, Rt.N(64n), Rt.Block.count(Rt.L(0n)), l) == Some{_} : Maybe<&2, Bool>}; e) : {Nt.State.test(s, Nt.Test.lt{}, Rt.N(64n), Rt.Block.count(Rt.L(0n)), l) == Some{True{}} : Maybe<&2, Bool>}}
      Inl{(s, (Inl{(e1, Ar.ret.does(s, q, Nt.Wd.none{}, l, fs))}, (As.moves.refl(s), facts.flat(f, ds, max, a, s0, k, i, v, ea, s, fs, q, h))))}
    case Inr{+t}:
      +l = {Con{Nt.Wd.arr{a, s0, k}, Con{Nt.Wd.num{i}, Con{v, ls}}} : List<&2, Nt.Wd>}
      +e1 = {(%t : {Nt.State.test(s, Nt.Test.lt{}, Rt.N(64n), Rt.Block.count(Rt.L(0n)), l) == Some{_} : Maybe<&2, Bool>}; e) : {Nt.State.test(s, Nt.Test.lt{}, Rt.N(64n), Rt.Block.count(Rt.L(0n)), l) == Some{False{}} : Maybe<&2, Bool>}}
      t.map(Set.copy(), Set.some(), q, l, l, s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea)), t.copy(q, ls, f, ds, max, a, s0, k, i, v, ea, s, fs, h), +r => g => Inr{(e1, g)})

def t.some(+q: Nat, +ls: List<&2, Nt.Wd>, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ea: List<&2, A.El>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +cw: Cw(s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k)), +h: Facts(f, ds, max, a, s0, k, i, v, ea, s, fs, q)) ->
  T(Set.some(), q, Con{Nt.Wd.arr{a, s0, k}, Con{Nt.Wd.num{i}, Con{v, ls}}}, s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))):
  t.some.go(Nat.is_lt(64n, Nt.Flat.size(k)), q, ls, f, ds, max, a, s0, k, i, v, ea, s, fs, h, small.test(s, s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k), Con{Nt.Wd.num{i}, Con{v, ls}}, cw), Ae.known(Nat.is_lt(64n, Nt.Flat.size(k))))

# The tests before the push
# -------------------------

def Ls7(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +b: Nat, +t: Nat, +n: Nat) -> List<&2, Nt.Wd>:
  [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}, Nt.Wd.num{n}]

def vers.top(us: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +a: Nat, +ea: List<&2, A.El>, +e: {A.Olds.top(us, p) == a : Nat}, +h: {A.Vers.at(us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}) -> {es == ea : List<&2, A.El>}:
  match us e:
    case Nil{} +e1:
      Ae.pick.yes(Nat.is_eq(p, a), es, None{}, ea, (%e1 : {Nat.is_eq(p, _) == True{} : Bool}; K.eq.refl(p)), h)
    case Con{+u, +rest} +e1:
      Ae.pick.yes(Nat.is_eq(3n+A.Olds.top(rest, p), a), es, A.Vers.at(rest, A.Els.undo(es, u), p, a), ea, (%e1 : {Nat.is_eq(3n+A.Olds.top(rest, p), _) == True{} : Bool}; K.eq.refl(3n+A.Olds.top(rest, p))), h)

def size.inj(+k: Nat, +j: Nat, +lk: Sp.Le(k, Nt.Flat.depth()), +lj: Sp.Le(j, Nt.Flat.depth()), e: {Nt.Flat.size(k) == Nt.Flat.size(j) : Nat}) -> {k == j : Nat}:
  K.some.inj(Nat, k, j, Equal.trans(Maybe<&2, Nat>, Some{k}, Nt.Flat.log(23n, Nt.Flat.size(k)), Some{j}, Equal.sym(Maybe<&2, Nat>, Nt.Flat.log(23n, Nt.Flat.size(k)), Some{k}, An.log.size(23n, k, lk)),
    (%Equal.sym(Nat, Nt.Flat.size(k), Nt.Flat.size(j), e) : {Nt.Flat.log(23n, _) == Some{j} : Maybe<&2, Nat>}; An.log.size(23n, j, lj))))

def flat.end(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> Sp.Le(A.Dir.end(ds), A.Flat.end(f)):
  (_, (_, (_, (a, _)))) = h
  a

def third.go(+n: Nat, +u: Nat, +b: Nat, +h: Sp.Le(1n+Nat.add(Nat.mul(3n, u), Nat.add(n, Nat.add(n, 2n+b))), Nat.add(Nat.mul(5n, n), 2n+b)), k: Sp.Alt(Sp.Le(n, u), Sp.Le(1n+u, n))) -> Sp.Le(1n+u, n):
  match k:
    case Inl{+l}:
      K.ff(Sp.Le(1n+u, n), L.lin([u, n, b], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{2n}}}}}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}, L.P{L.C{2n}, L.V{2n}}}}, L.F{L.V{1n}, L.V{0n}}, L.F{L.V{1n}, L.V{0n}}, L.F{L.V{1n}, L.V{0n}}], (h, (l, (l, (l, Unit{})))), {==}))
    case Inr{l}:
      l

def third(+n: Nat, +u: Nat, +b: Nat, +h: Sp.Le(1n+Nat.add(Nat.mul(3n, u), Nat.add(n, Nat.add(n, 2n+b))), Nat.add(Nat.mul(5n, n), 2n+b))) -> Sp.Le(1n+u, n):
  third.go(n, u, b, h, M.le.or(n, u))

def zero.of(+n: Nat, s: Nat, h: Sp.Le(Nat.add(n, s), n)) -> {0n == s : Nat}:
  match s:
    case 0n:
      {==}
    case 1n+(+p):
      K.ff({0n == 1n+p : Nat}, L.lin([n, p], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{0n}}], (h, Unit{}), {==}))

# a version before the last one has room for one more
def few.of(+k: Nat, +b: Nat, +us: List<&2, A.Old>, h: Sp.Le(1n+Ver(k, b, us), Nat.add(Nat.mul(5n, Nt.Flat.size(k)), 2n+b))) -> Sp.Le(1n+A.Olds.len(us), Nt.Flat.size(k)):
  +n = Nt.Flat.size(k)
  +p = A.Block.first(n, b)
  +a = Ver(k, b, us)
  +u = A.Olds.len(us)
  +h0 = {L.le.eq(Nat.add(Nat.mul(3n, u), p), a, Equal.sym(Nat, a, Nat.add(Nat.mul(3n, u), p), Am.top.len(us, p))) : Sp.Le(Nat.add(Nat.mul(3n, u), Nat.add(n, Nat.add(n, 2n+b))), a)}
  third(n, u, b, L.lin([u, n, b, a], L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{2n}}}}}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}, L.P{L.C{2n}, L.V{2n}}}, [L.F{L.P{L.C{1n}, L.V{3n}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}, L.P{L.C{2n}, L.V{2n}}}}, L.F{L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{2n}}}}}, L.V{3n}}], (h, (h0, Unit{})), {==}))

def t.near2(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +b: Nat, +k: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +cw: Cw(s, w, Nt.Flat.size(k)), +sc: {A.Wd.is_scalar(v) == True{} : Bool}, +few: Sp.Le(1n+A.Olds.len(us), Nt.Flat.size(k)), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()),
  +flat: A.Flat.is(f, ds, max), +has: A.Dir.has(ds, b, A.Blk{k, es, us}), hb: Ag.Block.is(A.Blk{k, es, us}, b, Nt.Flat.ws(f), A.Dir.end(ds)), g: Hp.Ex(A.El, x => {A.Els.get(es, i) == Some{x} : Maybe<&2, A.El>})) ->
  T(Set.push(), q1, Ls7(w, i, v, Ver(k, b, us), b, Ver(k, b, us), Nt.Flat.size(k)), s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, 0n, es))):
  match hb g:
    case Tuple{Tuple{fine0, Tuple{_, Tuple{size, Tuple{els0, olds}}}}, Tuple{low, hi}} Tuple{A.El{+e, +m}, get0}:
      +get = {get0 : Al.Same(es, i, A.El{e, m})}
      +fine = {fine0 : A.Blk.fine(A.Blk{k, es, us}, b)}
      +els = {els0 : A.Els.in(es, Nt.Flat.ws(f), 2n+b)}
      t.push(q1, w, i, v, b, k, es, us, m, e, s, f, fs, ds, max, c, hf, cw, sc, get, few, lt, len, deep, K.le.trans(Nat.add(A.Block.size(Nt.Flat.size(k)), b), A.Dir.end(ds), A.Flat.end(f), hi, flat.end(f, ds, max, flat)), els,
        push.flat(f, ds, max, b, k, es, us, m, e, i, v, sc, get, few, lt, has, low, fine, len, size, els, olds, flat))

# the push when the version is the newest one of its block and the array is the whole block
def t.near(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ea: List<&2, A.El>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +b: Nat, +j: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>,
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(f, ds, max), +good: Ac.Copy.good(k, i, s0, ea, v), +cw: Cw(s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k)), +home: Home(f, ds, max, a, b, j, es, us, ea),
  +ev: {Ver(j, b, us) == a : Nat}, +ek: {j == k : Nat}, +ls: Sp.Le(1n+a, Nat.add(Nat.mul(5n, Nt.Flat.size(j)), 2n+b)), +fits: Sp.And(Sp.Le(j, Nt.Flat.depth()), Sp.And({A.Els.len(es) == Nt.Flat.size(j) : Nat}, Sp.Le(A.Olds.len(us), Nt.Flat.size(j)))),
  +sc: {A.Wd.is_scalar(v) == True{} : Bool}) ->
  T(Set.push(), q1, Ls7(Nt.Wd.arr{a, s0, k}, i, v, a, b, Ver(j, b, us), Nt.Flat.size(j)), s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))):
  +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
  +n = Nt.Flat.size(j)
  +p = A.Block.first(n, b)
  +c = As.flat.cap(f, ds, max, hm, flat)
  +hb = {L.fst(Ag.Block.is(A.Blk{j, es, us}, b, Nt.Flat.ws(f), A.Dir.end(ds)), Home2(ds, a, b, j, es, us, ea), home) : Ag.Block.is(A.Blk{j, es, us}, b, Nt.Flat.ws(f), A.Dir.end(ds))}
  +ha = {L.snd(Ag.Block.is(A.Blk{j, es, us}, b, Nt.Flat.ws(f), A.Dir.end(ds)), Home2(ds, a, b, j, es, us, ea), home) : Home2(ds, a, b, j, es, us, ea)}
  +has = {L.fst(A.Dir.has(ds, b, A.Blk{j, es, us}), {A.Vers.at(us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, ha) : A.Dir.has(ds, b, A.Blk{j, es, us})}
  +at = {L.snd(A.Dir.has(ds, b, A.Blk{j, es, us}), {A.Vers.at(us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, ha) : {A.Vers.at(us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}}
  +ee = {vers.top(us, es, p, a, ea, ev, at) : {es == ea : List<&2, A.El>}}
  +len = {L.fst({A.Els.len(es) == n : Nat}, Sp.Le(A.Olds.len(us), n), L.snd(Sp.Le(j, Nt.Flat.depth()), Sp.And({A.Els.len(es) == n : Nat}, Sp.Le(A.Olds.len(us), n)), fits)) : {A.Els.len(es) == n : Nat}}
  +deep = {L.fst(Sp.Le(j, Nt.Flat.depth()), Sp.And({A.Els.len(es) == n : Nat}, Sp.Le(A.Olds.len(us), n)), fits) : Sp.Le(j, Nt.Flat.depth())}
  +kj = {Equal.sym(Nat, j, k, ek) : {k == j : Nat}}
  +lt = {(%kj : Sp.Le(1n+i, Nt.Flat.size(_)); Ac.good.lt(k, i, s0, ea, v, good)) : Sp.Le(1n+i, n)}
  +le = {(%kj : Sp.Le(Nat.add(Nt.Flat.size(_), s0), A.Els.len(ea)); Ac.good.le(k, i, s0, ea, v, good)) : Sp.Le(Nat.add(n, s0), A.Els.len(ea))}
  +e0 = {zero.of(n, s0, (%len : Sp.Le(Nat.add(n, s0), _); %Equal.sym(List<&2, A.El>, es, ea, ee) : Sp.Le(Nat.add(n, s0), A.Els.len(_)); le)) : {0n == s0 : Nat}}
  +cj = {(%kj : Cw(s, w, Nt.Flat.size(_)); cw) : Cw(s, w, n)}
  %ek : T(Set.push(), q1, Ls7(w, i, v, a, b, Ver(j, b, us), n), s, fs, ds, max, _, At.Tree.put(_, i, v, A.Els.tree(_, s0, ea)))
  %e0 : T(Set.push(), q1, Ls7(w, i, v, a, b, Ver(j, b, us), n), s, fs, ds, max, j, At.Tree.put(j, i, v, A.Els.tree(j, _, ea)))
  %ee : T(Set.push(), q1, Ls7(w, i, v, a, b, Ver(j, b, us), n), s, fs, ds, max, j, At.Tree.put(j, i, v, A.Els.tree(j, 0n, _)))
  %ev : T(Set.push(), q1, Ls7(w, i, v, _, b, Ver(j, b, us), n), s, fs, ds, max, j, At.Tree.put(j, i, v, A.Els.tree(j, 0n, es)))
  t.near2(q1, w, i, v, b, j, es, us, s, f, fs, ds, max, c, hf, cj, sc, few.of(j, b, us, (%Equal.sym(Nat, Ver(j, b, us), a, ev) : Sp.Le(1n+_, Nat.add(Nat.mul(5n, n), 2n+b)); ls)), lt, len, deep, flat, has, hb, Ae.get.some(es, i, (%Equal.sym(Nat, A.Els.len(es), n, len) : Sp.Le(1n+i, _); lt)))

def last.test(s: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +f: Nt.Wd, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(Nat.add(A.Block.size(n), b), A.Flat.end(f))) ->
  {Nt.State.test(s, Nt.Test.lt{}, Rt.L(3n), Rt.Block.last(Rt.L(4n), Rt.L(6n)), Ls7(w, i, v, a, b, t, n)) == Some{Nat.is_lt(a, Nat.add(Nat.mul(5n, n), 2n+b))} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      +end = A.Flat.end(f)
      +hz = {hi : Sp.Le(Nat.add(5n+Nat.mul(5n, n), b), end)}
      +y = {Nat.add(Nat.mul(5n, n), 2n+b) : Nat}
      Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.adr{a}}, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, Nt.Wd.num{b}), Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{n}, Nt.Wd.num{5n})), Nt.Wd.adr{a}, Nt.Wd.adr{y}, Some{Nat.is_lt(a, y)}, {==},
        Ao.op.at(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, Nt.Wd.num{b}), Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{n}, Nt.Wd.num{5n}), Nt.Wd.adr{2n+b}, Nt.Wd.num{Nat.mul(5n, n)}, Some{Nt.Wd.adr{y}},
          Ao.plus(2n, b, 2n+b, L.ring([b], L.P{L.V{0n}, L.C{2n}}, L.P{L.C{2n}, L.V{0n}}, {==}, {==}), Ft.below(2n+b, end, c, L.lin([b, end, n], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}))), Ao.mul(n, 5n, Ft.below(Nat.mul(5n, n), end, c, L.lin([n, end, b], L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{2n}}, L.V{1n}}], (hz, Unit{}), {==}))),
          Ao.plus(2n+b, Nat.mul(5n, n), y, {==}, Ft.below(y, end, c, L.lin([n, b, end], L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}], (hz, Unit{}), {==})))), {==})

def Set.near() -> Nt.Ins:
  Rt.Lt(Rt.L(3n), Rt.Block.last(Rt.L(4n), Rt.L(6n)), Set.push(), Set.copy())

def yes(-e: Maybe<&2, Bool>, +b: Bool, +c: Bool, h: {e == Some{b} : Maybe<&2, Bool>}, +t: {b == c : Bool}) -> {e == Some{c} : Maybe<&2, Bool>}:
  %t : {e == Some{_} : Maybe<&2, Bool>}
  h

def t.last(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ea: List<&2, A.El>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +b: Nat, +j: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, ea, s, fs, q1), near: Sp.Le(1n+a, Nat.add(Nat.mul(5n, Nt.Flat.size(j)), 2n+b)) -> T(Set.push(), q1, Ls7(Nt.Wd.arr{a, s0, k}, i, v, a, b, Ver(j, b, us), Nt.Flat.size(j)), s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))),
  +e: {Nt.State.test(s, Nt.Test.lt{}, Rt.L(3n), Rt.Block.last(Rt.L(4n), Rt.L(6n)), Ls7(Nt.Wd.arr{a, s0, k}, i, v, a, b, Ver(j, b, us), Nt.Flat.size(j))) == Some{Nat.is_lt(a, Nat.add(Nat.mul(5n, Nt.Flat.size(j)), 2n+b))} : Maybe<&2, Bool>},
  d: Ae.Known(Nat.is_lt(a, Nat.add(Nat.mul(5n, Nt.Flat.size(j)), 2n+b)))) ->
  T(Set.near(), q1, Ls7(Nt.Wd.arr{a, s0, k}, i, v, a, b, Ver(j, b, us), Nt.Flat.size(j)), s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))):
  match d:
    case Inl{+t}:
      +l = Ls7(Nt.Wd.arr{a, s0, k}, i, v, a, b, Ver(j, b, us), Nt.Flat.size(j))
      +y = {Nat.add(Nat.mul(5n, Nt.Flat.size(j)), 2n+b) : Nat}
      t.map(Set.push(), Set.near(), q1, l, l, s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea)), near(K.lt.le(a, y, t)), +r => g => Inl{(yes(Nt.State.test(s, Nt.Test.lt{}, Rt.L(3n), Rt.Block.last(Rt.L(4n), Rt.L(6n)), l), Nat.is_lt(a, y), True{}, e, t), g)})
    case Inr{+t}:
      +l = Ls7(Nt.Wd.arr{a, s0, k}, i, v, a, b, Ver(j, b, us), Nt.Flat.size(j))
      +y = {Nat.add(Nat.mul(5n, Nt.Flat.size(j)), 2n+b) : Nat}
      t.map(Set.copy(), Set.near(), q1, l, l, s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea)), t.copy(q1, [Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{Ver(j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}], f, ds, max, a, s0, k, i, v, ea, s, fs, h),
        +r => g => Inr{(yes(Nt.State.test(s, Nt.Test.lt{}, Rt.L(3n), Rt.Block.last(Rt.L(4n), Rt.L(6n)), l), Nat.is_lt(a, y), False{}, e, t), g)})

def Set.whole() -> Nt.Ins:
  Rt.Eq(Rt.Block.count(Rt.L(0n)), Rt.L(6n), Set.near(), Set.some())

def whole.test(s: Nt.State, u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +z: Nat, h: Cw(s, w, z)) -> {Nt.State.test(u, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(6n), Ls7(w, i, v, a, b, t, n)) == Some{Nat.is_eq(z, n)} : Maybe<&2, Bool>}:
  match s u:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} Nt.State{_, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Nt.State{m1, g1, p1, x1, o1}, Rt.Block.count(Rt.L(0n)), [w]), Some{Nt.Wd.num{z}}, h) : {Nt.Exp.test.run(Nt.Test.eq{}, _, Some{Nt.Wd.num{n}}) == Some{Nat.is_eq(z, n)} : Maybe<&2, Bool>}
      {==}

def t.whole(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ea: List<&2, A.El>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +b: Nat, +j: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, ea, s, fs, q1), +cw: Cw(s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k)), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(j)), b), A.Flat.end(f)),
  near: {Nt.Flat.size(k) == Nt.Flat.size(j) : Nat} -> Sp.Le(1n+a, Nat.add(Nat.mul(5n, Nt.Flat.size(j)), 2n+b)) -> T(Set.push(), q1, Ls7(Nt.Wd.arr{a, s0, k}, i, v, a, b, Ver(j, b, us), Nt.Flat.size(j)), s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))),
  d: Ae.Known(Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)))) ->
  T(Set.whole(), q1, Ls7(Nt.Wd.arr{a, s0, k}, i, v, a, b, Ver(j, b, us), Nt.Flat.size(j)), s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))):
  match d:
    case Inl{+t}:
      +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
      +l = Ls7(w, i, v, a, b, Ver(j, b, us), Nt.Flat.size(j))
      +y = {Nat.add(Nat.mul(5n, Nt.Flat.size(j)), 2n+b) : Nat}
      t.map(Set.near(), Set.whole(), q1, l, l, s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea)),
        t.last(q1, f, ds, max, a, s0, k, i, v, ea, s, fs, b, j, es, us, h, near(K.eq.nat(Nt.Flat.size(k), Nt.Flat.size(j), t)), last.test(s, w, i, v, a, b, Ver(j, b, us), Nt.Flat.size(j), f, c, hi), Ae.known(Nat.is_lt(a, y))),
        +r => g => Inl{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(6n), l), Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), True{}, whole.test(s, s, w, i, v, a, b, Ver(j, b, us), Nt.Flat.size(j), Nt.Flat.size(k), cw), t), g)})
    case Inr{+t}:
      +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
      +l = Ls7(w, i, v, a, b, Ver(j, b, us), Nt.Flat.size(j))
      t.map(Set.some(), Set.whole(), q1, l, l, s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea)), t.some(q1, [Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{Ver(j, b, us)}, Nt.Wd.num{Nt.Flat.size(j)}], f, ds, max, a, s0, k, i, v, ea, s, fs, cw, h),
        +r => g => Inr{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(6n), l), Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), False{}, whole.test(s, s, w, i, v, a, b, Ver(j, b, us), Nt.Flat.size(j), Nt.Flat.size(k), cw), t), g)})

def Ls6(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +b: Nat, +t: Nat) -> List<&2, Nt.Wd>:
  [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{t}]

def Set.newest() -> Nt.Ins:
  Rt.Eq(Rt.Adr(0n, Rt.L(5n)), Rt.L(3n), Set.two(), Set.some())

def newest.test(s: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +b: Nat, +t: Nat, +fits: {Nt.Nat.fits(t) == True{} : Bool}) -> {Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(5n)), Rt.L(3n), Ls6(w, i, v, a, b, t)) == Some{Nat.is_eq(t, a)} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Ao.test.at(Nt.Test.eq{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{t}), Some{Nt.Wd.adr{a}}, Nt.Wd.adr{t}, Nt.Wd.adr{a}, Some{Nat.is_eq(t, a)}, Ao.plus(0n, t, t, K.add.zero(t), fits), {==}, {==})

def get.size(s: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +b: Nat, +t: Nat, +n: Nat, +f: Nt.Wd, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +in: Ao.In(f, 1n+b), +h: A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{n})) ->
  {Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Rt.Adr(1n, Rt.L(4n)), Ls6(w, i, v, a, b, t))) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      Ao.fetch(Nt.State{m, gs, pages, max, oks}, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{1n}, Nt.Wd.num{b}), 1n+b, Nt.Wd.num{n}, hf, Ase.adr.exp(b, 1n, 1n+b, L.ring([b], L.P{L.V{0n}, L.C{1n}}, L.P{L.C{1n}, L.V{0n}}, {==}, {==}), Ft.below(1n+b, A.Flat.end(f), c, L.lin([b, A.Flat.end(f)], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (in, Unit{}), {==}))), in, h)

def t.newest(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ea: List<&2, A.El>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +b: Nat, +j: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, ea, s, fs, q1), +cw: Cw(s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k)), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hi: Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(j)), b), A.Flat.end(f)), +size: A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{Nt.Flat.size(j)}),
  +ft: {Nt.Nat.fits(Ver(j, b, us)) == True{} : Bool},
  near: {Ver(j, b, us) == a : Nat} -> {Nt.Flat.size(k) == Nt.Flat.size(j) : Nat} -> Sp.Le(1n+a, Nat.add(Nat.mul(5n, Nt.Flat.size(j)), 2n+b)) -> T(Set.push(), q1, Ls7(Nt.Wd.arr{a, s0, k}, i, v, a, b, Ver(j, b, us), Nt.Flat.size(j)), s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))),
  d: Ae.Known(Nat.is_eq(Ver(j, b, us), a))) ->
  T(Set.newest(), q1, Ls6(Nt.Wd.arr{a, s0, k}, i, v, a, b, Ver(j, b, us)), s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))):
  match d:
    case Inl{+t}:
      +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
      +u = Ver(j, b, us)
      +l = Ls6(w, i, v, a, b, u)
      +n = Nt.Flat.size(j)
      +end = A.Flat.end(f)
      +hz = {hi : Sp.Le(Nat.add(5n+Nat.mul(5n, n), b), end)}
      t.map(Set.whole(), Set.newest(), q1, Ls7(w, i, v, a, b, u, n), l, s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea)),
        t.whole(q1, f, ds, max, a, s0, k, i, v, ea, s, fs, b, j, es, us, h, cw, c, hi, near(K.eq.nat(u, a, t)), Ae.known(Nat.is_eq(Nt.Flat.size(k), n))),
        +r => g => Inl{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(5n)), Rt.L(3n), l), Nat.is_eq(u, a), True{}, newest.test(s, w, i, v, a, b, u, ft), t),
          (Nt.Wd.num{n}, (get.size(s, w, i, v, a, b, u, n, f, c, hf, L.lin([b, end, n], L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}), size), g)))})
    case Inr{+t}:
      +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
      +u = Ver(j, b, us)
      +l = Ls6(w, i, v, a, b, u)
      t.map(Set.some(), Set.newest(), q1, l, l, s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea)), t.some(q1, [Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.num{u}], f, ds, max, a, s0, k, i, v, ea, s, fs, cw, h),
        +r => g => Inr{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(5n)), Rt.L(3n), l), Nat.is_eq(u, a), False{}, newest.test(s, w, i, v, a, b, u, ft), t), g)})

def one.does(s: Nt.State, +q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +b: Nat, +t: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +r: Nt.Res, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +ia: Ao.In(f, a), +ib: Ao.In(f, b), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +ha: A.Is(Nt.Flat.ws(f), a, Nt.Wd.num{b}), +hb: A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{t}), g: D.Does(Set.newest(), q1, Ls6(w, i, v, a, b, t), s, fs, r)) -> D.Does(Set.one(), q1, [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}], s, fs, r):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      (Nt.Wd.num{b}, (Ao.fetch(s0, f, Some{Nt.Wd.adr{a}}, a, Nt.Wd.num{b}, hf, {==}, ia, ha),
        (Nt.Wd.num{t}, (Ao.fetch(s0, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{b}), b, Nt.Wd.num{t}, hf, Ase.adr.exp(b, 0n, b, K.add.zero(b), Ft.below(b, A.Flat.end(f), c, L.lin([b, A.Flat.end(f)], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (ib, Unit{}), {==}))), ib, hb), g))))

def scalar.test(s: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +b: Bool, h: {Nt.Exp.test.run(Nt.Test.ptr{}, Some{v}, Some{Nt.Wd.none{}}) == Some{b} : Maybe<&2, Bool>}) -> {Nt.State.test(s, Nt.Test.ptr{}, Rt.L(2n), Sl.Exp.any(), [w, Nt.Wd.num{i}, v]) == Some{b} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      h

# LAW: an array of cells is no flat array
def set.ptr(q: Nat, +w: Nt.Wd, +i: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), some: Sp.Le(1n, q)) -> {Set.run(q, w, i, Nt.Wd.ptr{t, d, a}, s, fs) == Nt.Res.ret{Nt.Wd.none{}, s} : Nt.Res}:
  match q:
    case 0n:
      K.ff({Set.run(0n, w, i, Nt.Wd.ptr{t, d, a}, s, fs) == Nt.Res.ret{Nt.Wd.none{}, s} : Nt.Res}, some)
    case 1n+(+p):
      set.head(p, w, i, Nt.Wd.ptr{t, d, a}, s, fs, Nt.Res.ret{Nt.Wd.none{}, s}, found, set.ptr.body(p, w, i, Nt.Wd.ptr{t, d, a}, s, fs, scalar.test(s, w, i, Nt.Wd.ptr{t, d, a}, True{}, Aw.ptr.yes(t, d, a))))

def count.w(s: Nt.State, +a: Nat, +s0: Nat, +k: Nat, +deep: Sp.Le(k, Nt.Flat.depth())) -> Cw(s, Nt.Wd.arr{a, s0, k}, Nt.Flat.size(k)):
  match s:
    case Nt.State{_, _, _, _, _}:
      An.count(a, s0, k, Nt.Wd.none{}, Nt.Wd.none{}, deep)

def Set.goal(+q1: Nat, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ea: List<&2, A.El>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  T(Set.one(), q1, [Nt.Wd.arr{a, s0, k}, Nt.Wd.num{i}, v, Nt.Wd.adr{a}], s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea)))

def set.block(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ea: List<&2, A.El>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +b: Nat, x: A.Blk,
  +h: Facts(f, ds, max, a, s0, k, i, v, ea, s, fs, q1), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +flat: A.Flat.is(f, ds, max), +good: Ac.Copy.good(k, i, s0, ea, v), +sc: {A.Wd.is_scalar(v) == True{} : Bool},
  +has: A.Dir.has(ds, b, x), +hb: Ag.Block.is(x, b, Nt.Flat.ws(f), A.Dir.end(ds)), +at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, g: Ag.Block.is(x, b, Nt.Flat.ws(f), A.Dir.end(ds))) -> Set.goal(q1, ds, max, a, s0, k, i, v, ea, s, fs):
  match x g:
    case A.Blk{+j, +es, +us} Tuple{Tuple{Tuple{fits0, _}, Tuple{+top, Tuple{+size, Tuple{_, olds}}}}, Tuple{_, hi0}}:
      +n = Nt.Flat.size(j)
      +p = A.Block.first(n, b)
      +u = Ver(j, b, us)
      +end = A.Flat.end(f)
      +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
      +l4 = {[w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}] : List<&2, Nt.Wd>}
      +l6 = Ls6(w, i, v, a, b, u)
      +fits = {fits0 : Sp.And(Sp.Le(j, Nt.Flat.depth()), Sp.And({A.Els.len(es) == n : Nat}, Sp.Le(A.Olds.len(us), n)))}
      +few = {L.snd({A.Els.len(es) == n : Nat}, Sp.Le(A.Olds.len(us), n), L.snd(Sp.Le(j, Nt.Flat.depth()), Sp.And({A.Els.len(es) == n : Nat}, Sp.Le(A.Olds.len(us), n)), fits)) : Sp.Le(A.Olds.len(us), n)}
      +dj = {L.fst(Sp.Le(j, Nt.Flat.depth()), Sp.And({A.Els.len(es) == n : Nat}, Sp.Le(A.Olds.len(us), n)), fits) : Sp.Le(j, Nt.Flat.depth())}
      +c = As.flat.cap(f, ds, max, hm, flat)
      +hi = {K.le.trans(Nat.add(A.Block.size(n), b), A.Dir.end(ds), end, hi0, flat.end(f, ds, max, flat)) : Sp.Le(Nat.add(A.Block.size(n), b), end)}
      +hz = {hi : Sp.Le(Nat.add(5n+Nat.mul(5n, n), b), end)}
      +hu = {K.le.trans(3n+u, Nat.add(A.Block.size(n), b), end, Am.olds.end(us, n, b, few), hi) : Sp.Le(3n+u, end)}
      +au = {L.snd(Sp.Le(p, a), Sp.Le(a, u), Ae.vers.le(us, es, p, a, ea, at)) : Sp.Le(a, u)}
      +dk = Ac.good.deep(k, i, s0, ea, v, good)
      +cw = {count.w(s, a, s0, k, dk) : Cw(s, w, Nt.Flat.size(k))}
      +ft = Ft.below(u, end, c, L.lin([u, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (hu, Unit{}), {==}))
      +ia = {L.lin([a, end, u], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.C{3n}, L.V{2n}}, L.V{1n}}], (au, (hu, Unit{})), {==}) : Ao.In(f, a)}
      +ib = {L.lin([b, end, n], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}) : Ao.In(f, b)}
      +ha = {Ag.olds.at(us, es, p, b, a, ea, Nt.Flat.ws(f), olds, at) : A.Is(Nt.Flat.ws(f), a, Nt.Wd.num{b})}
      t.map(Set.newest(), Set.one(), q1, l6, l4, s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea)),
        t.newest(q1, f, ds, max, a, s0, k, i, v, ea, s, fs, b, j, es, us, h, cw, c, hf, hi, size, ft,
          ev => en => ls => t.near(q1, f, ds, max, a, s0, k, i, v, ea, s, fs, b, j, es, us, hf, hm, flat, good, cw, (hb, (has, at)), ev, size.inj(j, k, dj, dk, Equal.sym(Nat, Nt.Flat.size(k), n, en)), ls, fits, sc), Ae.known(Nat.is_eq(u, a))),
        +r => d => one.does(s, q1, w, i, v, a, b, u, f, fs, r, hf, ia, ib, c, ha, top, d))

def good.sc(+k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.El>, +v: Nt.Wd, h: Ac.Copy.good(k, i, s0, ea, v)) -> {A.Wd.is_scalar(v) == True{} : Bool}:
  (_, (_, (_, (a, _)))) = h
  a

def set.sees(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ea: List<&2, A.El>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +h: Facts(f, ds, max, a, s0, k, i, v, ea, s, fs, q1), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +flat: A.Flat.is(f, ds, max), +good: Ac.Copy.good(k, i, s0, ea, v), sees: A.Dir.sees(ds, a, ea)) -> Set.goal(q1, ds, max, a, s0, k, i, v, ea, s, fs):
  (+b, (+x, (has0, at0))) = sees
  +has = {has0 : A.Dir.has(ds, b, x)}
  +at = {at0 : {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}}
  +hb = {Ag.dir.block(ds, Nt.Flat.ws(f), b, x, flat.in(f, ds, max, flat), has) : Ag.Block.is(x, b, Nt.Flat.ws(f), A.Dir.end(ds))}
  set.block(q1, f, ds, max, a, s0, k, i, v, ea, s, fs, b, x, h, hm, hf, flat, good, good.sc(k, i, s0, ea, v, good), has, hb, at, hb)

def adr.w(s: Nt.State, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, h: {Nt.Nat.fits(a) == True{} : Bool}) -> {Nt.State.exp(s, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), [Nt.Wd.arr{a, s0, k}, Nt.Wd.num{i}, v]) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), h)

# the address of an array is one of the memory
def in.block(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +ea: List<&2, A.El>, +b: Nat, x: A.Blk, +flat: A.Flat.is(f, ds, max), +at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, g: Ag.Block.is(x, b, Nt.Flat.ws(f), A.Dir.end(ds))) -> Ao.In(f, a):
  match x g:
    case A.Blk{+j, +es, +us} Tuple{Tuple{Tuple{Tuple{_, Tuple{_, few}}, _}, _}, Tuple{_, hi0}}:
      +n = Nt.Flat.size(j)
      +p = A.Block.first(n, b)
      +u = Ver(j, b, us)
      +end = A.Flat.end(f)
      +hu = {K.le.trans(3n+u, Nat.add(A.Block.size(n), b), end, Am.olds.end(us, n, b, few), K.le.trans(Nat.add(A.Block.size(n), b), A.Dir.end(ds), end, hi0, flat.end(f, ds, max, flat))) : Sp.Le(3n+u, end)}
      +au = {L.snd(Sp.Le(p, a), Sp.Le(a, u), Ae.vers.le(us, es, p, a, ea, at)) : Sp.Le(a, u)}
      L.lin([a, end, u], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.C{3n}, L.V{2n}}, L.V{1n}}], (au, (hu, Unit{})), {==})

def in.sees(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +ea: List<&2, A.El>, +flat: A.Flat.is(f, ds, max), sees: A.Dir.sees(ds, a, ea)) -> Ao.In(f, a):
  (+b, (+x, (has, at0))) = sees
  +at = {at0 : {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}}
  in.block(f, ds, max, a, ea, b, x, flat, at, Ag.dir.block(ds, Nt.Flat.ws(f), b, x, flat.in(f, ds, max, flat), has))

def fits.sees(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +ea: List<&2, A.El>, +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(f, ds, max), sees: A.Dir.sees(ds, a, ea)) -> {Nt.Nat.fits(a) == True{} : Bool}:
  Ft.below(a, A.Flat.end(f), As.flat.cap(f, ds, max, hm, flat), K.le.trans(a, 1n+a, A.Flat.end(f), L.le.up(1n, a), in.sees(f, ds, max, a, ea, flat, sees)))

# LAW: an array with v in place of the element i, or there is no memory for it. Arrays that were there stay
def set.run(q: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +ea: List<&2, A.El>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +good: Ac.Copy.good(k, i, s0, ea, v), +sees: A.Dir.sees(ds, a, ea), +steps: Sp.Le(1n+Ac.Steps(max), q)) ->
  Ad2.Tries(ds, max, s, Set.run(q, Nt.Wd.arr{a, s0, k}, i, v, s, fs), k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))):
  match q:
    case 0n:
      K.ff(Ad2.Tries(ds, max, s, Set.run(0n, Nt.Wd.arr{a, s0, k}, i, v, s, fs), k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea))), steps)
    case 1n+(+p):
      +w = {Nt.Wd.arr{a, s0, k} : Nt.Wd}
      t.to(Set.one(), p, [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}], s, fs, ds, max, k, At.Tree.put(k, i, v, A.Els.tree(k, s0, ea)), Set.run(1n+p, w, i, v, s, fs),
        set.sees(p, f, ds, max, a, s0, k, i, v, ea, s, fs, (set.copies(fs, found), (hm, (hf, (hx, (flat, (good, (sees, steps))))))), hm, hf, flat, good, sees),
        +x => d => set.head(p, w, i, v, s, fs, x, found, set.body(p, w, i, v, a, s, fs, x, scalar.test(s, w, i, v, False{}, Aw.ptr.no(v, good.sc(k, i, s0, ea, v, good))), adr.w(s, a, s0, k, i, v, fits.sees(f, ds, max, a, ea, hm, flat, sees)), d)))
