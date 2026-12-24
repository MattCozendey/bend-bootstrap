# arrays: the loops that put elements in new memory
# =================================================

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
import ./arr_tree.bend as At
import ./arr_state.bend as As

# Writes in one place
# -------------------

# the memory of arrays g is f after the writes ps
def Has(+f: Nt.Wd, +ps: List<&2, Am.Put>, +g: Nt.Wd) -> Data:
  Sp.And({Nt.Flat.ws(g) == Am.Puts(ps, Nt.Flat.ws(f)) : List<&2, Nt.Wd>}, {Nt.Flat.pages(g) == Nt.Flat.pages(f) : Nat})

# from s on, the elements es were put at a, and all other words of the memory of arrays f stayed
def Filled(+s: Nt.State, +t: Nt.State, +f: Nt.Wd, +es: List<&2, A.El>, +a: Nat) -> Data:
  Sp.And(As.Moves(s, t), Hp.Ex(List<&2, Am.Put>, ps => Sp.And(Has(f, ps, Nt.State.flat(t)), Sp.And(Au.Inside(ps, a, Nat.add(Nat.mul(2n, A.Els.len(es)), a)), A.Els.in(es, Nt.Flat.ws(Nt.State.flat(t)), a)))))

# f with the element v at a, and its mark p
def One(+f: Nt.Wd, +a: Nat, +v: Nt.Wd, +p: Nat) -> Nt.Wd:
  Ao.Wrote(Ao.Wrote(f, a, v), 1n+a, Nt.Wd.num{p})

def Ones(+s: Nt.State, +f: Nt.Wd, +a: Nat, +v: Nt.Wd, +p: Nat) -> Nt.State:
  Ao.With(Ao.With(s, Ao.Wrote(f, a, v)), One(f, a, v, p))

def inside.less(ps: List<&2, Am.Put>, +lo: Nat, +hi: Nat, +lo2: Nat, +hi2: Nat, +a: Sp.Le(lo2, lo), +b: Sp.Le(hi, hi2), h: Au.Inside(ps, lo, hi)) -> Au.Inside(ps, lo2, hi2):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Am.Put{+x, _}, +rest} Tuple{Tuple{l, r}, more}:
      ((K.le.trans(lo2, lo, x, a, l), K.le.trans(1n+x, hi, hi2, r, b)), inside.less(rest, lo, hi, lo2, hi2, a, b, more))

def w.zero(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +ps: List<&2, Am.Put>, +o: Am.Out(ps, 0n, 1n), h: Sp.Alt(Sp.And(A.Is(ws, 0n, Nt.Wd.num{0n}), {ds == Nil{} : List<&2, A.Blk>}), A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)}))) ->
  Sp.Alt(Sp.And(A.Is(Am.Puts(ps, ws), 0n, Nt.Wd.num{0n}), {ds == Nil{} : List<&2, A.Blk>}), A.Is(Am.Puts(ps, ws), 0n, Nt.Wd.num{A.Dir.end(ds)})):
  match h:
    case Inl{Tuple{i, e}}:
      Inl{(Am.is.out(ps, ws, 0n, 1n, 0n, Nt.Wd.num{0n}, {==}, {==}, o, i), e)}
    case Inr{i}:
      Inr{Am.is.out(ps, ws, 0n, 1n, 0n, Nt.Wd.num{A.Dir.end(ds)}, {==}, {==}, o, i)}

def w.one(+pages: Nat, +end: Nat, +ws: List<&2, Nt.Wd>, +ps: List<&2, Am.Put>, +o: Am.Out(ps, 1n, 2n), h: Sp.Alt(Sp.And(A.Is(ws, 1n, Nt.Wd.num{0n}), {pages == 1n : Nat}), A.Is(ws, 1n, Nt.Wd.num{end}))) ->
  Sp.Alt(Sp.And(A.Is(Am.Puts(ps, ws), 1n, Nt.Wd.num{0n}), {pages == 1n : Nat}), A.Is(Am.Puts(ps, ws), 1n, Nt.Wd.num{end})):
  match h:
    case Inl{Tuple{i, e}}:
      Inl{(Am.is.out(ps, ws, 1n, 2n, 1n, Nt.Wd.num{0n}, {==}, {==}, o, i), e)}
    case Inr{i}:
      Inr{Am.is.out(ps, ws, 1n, 2n, 1n, Nt.Wd.num{end}, {==}, {==}, o, i)}

# the memory of arrays with other words and the same pages
def Holds(+ws: List<&2, Nt.Wd>, +pages: Nat, +ds: List<&2, A.Blk>, +max: Nat) -> Data:
  +end = Nat.mul(pages, Nt.Page.words())
  Sp.And(A.Dir.in(ds, ws), Sp.And(Sp.Alt(Sp.And(A.Is(ws, 0n, Nt.Wd.num{0n}), {ds == Nil{} : List<&2, A.Blk>}), A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)})),
    Sp.And(Sp.Alt(Sp.And(A.Is(ws, 1n, Nt.Wd.num{0n}), {pages == 1n : Nat}), A.Is(ws, 1n, Nt.Wd.num{end})),
      Sp.And(Sp.Le(A.Dir.end(ds), end), Sp.And(Sp.Le(1n, pages), Sp.Le(pages, max))))))

def is.of(+g: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +ws: List<&2, Nt.Wd>, +pages: Nat, ew: {Nt.Flat.ws(g) == ws : List<&2, Nt.Wd>}, ep: {Nt.Flat.pages(g) == pages : Nat}, h: Holds(ws, pages, ds, max)) -> A.Flat.is(g, ds, max):
  +a = {(%Equal.sym(List<&2, Nt.Wd>, Nt.Flat.ws(g), ws, ew) : Holds(_, Nt.Flat.pages(g), ds, max); %Equal.sym(Nat, Nt.Flat.pages(g), pages, ep) : Holds(ws, _, ds, max); h) : Holds(Nt.Flat.ws(g), Nt.Flat.pages(g), ds, max)}
  a

# the memory of arrays after writes behind the directory
def is.puts(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +ps: List<&2, Am.Put>, +g: Nt.Wd, +hi: Nat, has: Has(f, ps, g), +ins: Au.Inside(ps, A.Dir.end(ds), hi), h: A.Flat.is(f, ds, max)) -> A.Flat.is(g, ds, max):
  (ew, ep) = has
  (in, (w0, (w1, (end, (one, le))))) = h
  +ws = Nt.Flat.ws(f)
  +d = A.Dir.end(ds)
  +low = Am.end.low(ds)
  +o0 = {Au.out.below(ps, d, hi, 0n, 1n, K.le.trans(1n, 8n, d, {==}, low), ins) : Am.Out(ps, 0n, 1n)}
  +o1 = {Au.out.below(ps, d, hi, 1n, 2n, K.le.trans(2n, 8n, d, {==}, low), ins) : Am.Out(ps, 1n, 2n)}
  is.of(g, ds, max, Am.Puts(ps, ws), Nt.Flat.pages(f), ew, ep, (Am.dir.out(ds, ps, ws, Au.out.below(ps, d, hi, 8n, d, K.le.refl(d), ins), in), (w.zero(ds, ws, ps, o0, w0), (w.one(Nt.Flat.pages(f), A.Flat.end(f), ws, ps, o1, w1), (end, (one, le))))))

def end.has(+f: Nt.Wd, +g: Nt.Wd, +ps: List<&2, Am.Put>, h: Has(f, ps, g)) -> {A.Flat.end(g) == A.Flat.end(f) : Nat}:
  (_, e) = h
  Equal.cong(Nat, Nat, x => Nat.mul(x, Nt.Page.words()), Nt.Flat.pages(g), Nt.Flat.pages(f), e)

# One element
# -----------

def ones.flat(+s: Nt.State, +f: Nt.Wd, +a: Nat, +v: Nt.Wd, +p: Nat) -> {Nt.State.flat(Ones(s, f, a, v, p)) == One(f, a, v, p) : Nt.Wd}:
  Ao.flat.with(Ao.With(s, Ao.Wrote(f, a, v)), One(f, a, v, p))

def ones.moves(+s: Nt.State, +f: Nt.Wd, +a: Nat, +v: Nt.Wd, +p: Nat) -> As.Moves(s, Ones(s, f, a, v, p)):
  As.moves.trans(s, Ao.With(s, Ao.Wrote(f, a, v)), Ones(s, f, a, v, p), As.moves.with(s, Ao.Wrote(f, a, v)), As.moves.with(Ao.With(s, Ao.Wrote(f, a, v)), One(f, a, v, p)))

def Pair2(+a: Nat, +v: Nt.Wd, +p: Nat) -> List<&2, Am.Put>:
  [Am.Put{a, v}, Am.Put{1n+a, Nt.Wd.num{p}}]

# the first element, then the other ones
def filled.step(+s: Nt.State, +t: Nt.State, +f: Nt.Wd, +v: Nt.Wd, +p: Nat, +es: List<&2, A.El>, +a: Nat, h: Filled(Ones(s, f, a, v, p), t, One(f, a, v, p), es, 2n+a)) -> Filled(s, t, f, Con{A.El{v, p}, es}, a):
  (mv, (+ps, ((e0, g0), (ins0, els)))) = h
  +ws = Nt.Flat.ws(f)
  +ws2 = Am.Puts(Pair2(a, v, p), ws)
  +wt = Nt.Flat.ws(Nt.State.flat(t))
  +m = Nat.mul(2n, A.Els.len(es))
  +hi = Nat.add(m, 2n+a)
  +n = A.Els.len(es)
  +ins = {ins0 : Au.Inside(ps, 2n+a, hi)}
  +e = {e0 : {wt == Am.Puts(ps, ws2) : List<&2, Nt.Wd>}}
  +g = {g0 : {Nt.Flat.pages(Nt.State.flat(t)) == Nt.Flat.pages(f) : Nat}}
  +o = {Au.out.below(ps, 2n+a, hi, a, 2n+a, K.le.refl(2n+a), ins) : Am.Out(ps, a, 2n+a)}
  +all = {Con{Am.Put{a, v}, Con{Am.Put{1n+a, Nt.Wd.num{p}}, ps}} : List<&2, Am.Put>}
  (As.moves.trans(s, Ones(s, f, a, v, p), t, ones.moves(s, f, a, v, p), mv), (all, ((e, g),
    (((K.le.refl(a), L.lin([a, n], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.P{L.C{1n}, L.V{1n}}, L.P{L.P{L.C{1n}, L.V{1n}}, L.C{0n}}}, L.V{0n}}, [], Unit{}, {==})), ((L.lin([a], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([a, n], L.P{L.C{2n}, L.V{0n}}, L.P{L.P{L.P{L.C{1n}, L.V{1n}}, L.P{L.P{L.C{1n}, L.V{1n}}, L.C{0n}}}, L.V{0n}}, [], Unit{}, {==})), inside.less(ps, 2n+a, hi, a, Nat.add(Nat.mul(2n, 1n+n), a), L.lin([a], L.V{0n}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), L.lin([n, a], L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}, L.P{L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.C{0n}}}, L.V{1n}}, [], Unit{}, {==}), ins))),
      ((%Equal.sym(List<&2, Nt.Wd>, wt, Am.Puts(ps, ws2), e) : A.Is(_, a, v); Am.is.out(ps, ws2, a, 2n+a, a, v, K.le.refl(a), L.lin([a], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), o,
          Equal.trans(Nt.Wd, A.At(ws2, a), A.At(Nt.Flat.sets(ws, a, v), a), v, Am.sets.other(Nt.Flat.sets(ws, a, v), 1n+a, a, Nt.Wd.num{p}, M.ne.gt(1n+a, a, K.le.refl(1n+a))), Am.sets.same(ws, a, v)))),
        ((%Equal.sym(List<&2, Nt.Wd>, wt, Am.Puts(ps, ws2), e) : A.Is(_, 1n+a, Nt.Wd.num{p}); Am.is.out(ps, ws2, a, 2n+a, 1n+a, Nt.Wd.num{p}, L.lin([a], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), K.le.refl(2n+a), o, Am.sets.same(Nt.Flat.sets(ws, a, v), 1n+a, Nt.Wd.num{p}))), els))))))

def filled.none(+s: Nt.State, +f: Nt.Wd, +a: Nat, hf: {Nt.State.flat(s) == f : Nt.Wd}) -> Filled(s, s, f, Nil{}, a):
  %hf : Filled(s, s, _, Nil{}, a)
  (As.moves.refl(s), (Nil{}, (({==}, {==}), (Unit{}, Unit{}))))

# Rt.array.fill
# -------------

def Fill.run(+k: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +p: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.fill()}, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{p}], s, fs)

def Fill.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}

# a loop that ends in t: it gives 0
def Ended(+s: Nt.State, +f: Nt.Wd, +es: List<&2, A.El>, +a: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.State, t => Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, Filled(s, t, f, es, a)))

def fill.end(s: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +p: Nat, +fs: List<&2, Nt.Fun>, +found: Fill.found(fs)) -> {Fill.run(1n+q, v, a, a, p, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D.fun.run(Rt.Fun.array.fill(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{a}, Nt.Wd.num{p}], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.num{0n}, Nt.State{m, gs, pages, max, oks}}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(a, a), True{}, K.eq.refl(a)), (Nt.Wd.num{0n}, ({==}, {==})))})

def fill.goes(s: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +p: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +r: Nt.Res, +found: Fill.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +in: Sp.Le(2n+a, A.Flat.end(f)),
  +ne: {Nat.is_eq(a, e) == False{} : Bool}, h: {Fill.run(q, v, 2n+a, e, p, Ones(s, f, a, v, p), fs) == r : Nt.Res}) -> {Fill.run(1n+q, v, a, e, p, s, fs) == r : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s1 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +g = Ao.Wrote(f, a, v)
      +end = A.Flat.end(f)
      +one = {Ao.plus(a, 1n, 1n+a, {==}, Al.fit(f, c, 1n+a, in)) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}) == Some{Nt.Wd.adr{1n+a}} : Maybe<&2, Nt.Wd>}}
      D.fun.run(Rt.Fun.array.fill(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{p}], s1, fs, r, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(a, e), False{}, ne), (v, (Ao.With(s1, g), ({==}, (Ao.store(s1, f, Some{Nt.Wd.adr{a}}, a, v, hf, {==}, L.lin([a, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (in, Unit{}), {==})),
          (Nt.Wd.num{p}, (Ones(s1, f, a, v, p), ({==}, (Ao.store(Ao.With(s1, g), g, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}), 1n+a, Nt.Wd.num{p}, Ao.flat.with(s1, g), one, in),
            ([v, Nt.Wd.adr{2n+a}, Nt.Wd.adr{e}, Nt.Wd.num{p}], (Ao.cons(Some{v}, v, Nt.Wds.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{2n}), Some{[Nt.Wd.adr{e}, Nt.Wd.num{p}]}), [Nt.Wd.adr{2n+a}, Nt.Wd.adr{e}, Nt.Wd.num{p}], {==},
                Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{2n}), Nt.Wd.adr{2n+a}, Some{[Nt.Wd.adr{e}, Nt.Wd.num{p}]}, [Nt.Wd.adr{e}, Nt.Wd.num{p}], Ao.plus(a, 2n, 2n+a, {==}, Ft.below(2n+a, end, c, in)), {==})), h)))))))))))})

# a memory of arrays with the same pages
def end.pages(+f: Nt.Wd, +g: Nt.Wd, e: {Nt.Flat.pages(f) == Nt.Flat.pages(g) : Nat}) -> {A.Flat.end(f) == A.Flat.end(g) : Nat}:
  Equal.cong(Nat, Nat, x => Nat.mul(x, Nt.Page.words()), Nt.Flat.pages(f), Nt.Flat.pages(g), e)

def one.end(+f: Nt.Wd, +a: Nat, +v: Nt.Wd, +p: Nat) -> {A.Flat.end(f) == A.Flat.end(One(f, a, v, p)) : Nat}:
  end.pages(f, One(f, a, v, p), {==})

def ended.step(+s: Nt.State, +f: Nt.Wd, +v: Nt.Wd, +p: Nat, +es: List<&2, A.El>, +a: Nat, +r: Nt.Res, h: Ended(Ones(s, f, a, v, p), One(f, a, v, p), es, 2n+a, r)) -> Ended(s, f, Con{A.El{v, p}, es}, a, r):
  (+t, (e, fd)) = h
  (t, (e, filled.step(s, t, f, v, p, es, a, fd)))

def ended.of(+s: Nt.State, +f: Nt.Wd, +es: List<&2, A.El>, +a: Nat, +r: Nt.Res, +z: Nt.Res, h: Ended(s, f, es, a, r), g: @+x: Nt.Res -> {r == x : Nt.Res} -> {z == x : Nt.Res}) -> Ended(s, f, es, a, z):
  (+t, (e, fd)) = h
  (t, (g(Nt.Res.ret{Nt.Wd.num{0n}, t}, e), fd))

def sum.next(+j: Nat, +a: Nat, +e: Nat, h: {Nat.add(Nat.mul(2n, 1n+j), a) == e : Nat}) -> {Nat.add(Nat.mul(2n, j), 2n+a) == e : Nat}:
  Equal.trans(Nat, Nat.add(Nat.mul(2n, j), 2n+a), Nat.add(Nat.mul(2n, 1n+j), a), e, L.ring([j, a], L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}, L.P{L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.C{0n}}}, L.V{1n}}, {==}, {==}), h)

def sum.lt(+j: Nat, +a: Nat, +e: Nat, +h: {Nat.add(Nat.mul(2n, 1n+j), a) == e : Nat}) -> Sp.Le(2n+a, e):
  L.lin([a, e, j], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{1n}, L.V{2n}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.C{0n}}}, L.V{0n}}, L.V{1n}}], (L.le.eq(Nat.add(Nat.mul(2n, 1n+j), a), e, h), Unit{}), {==})

# LAW: the loop puts m times v from a to e
def fill.run(k: Nat, m: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +p: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Fill.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +sum: {Nat.add(Nat.mul(2n, m), a) == e : Nat}, +hi: Sp.Le(e, A.Flat.end(f)), +steps: Sp.Le(1n+m, k)) -> Ended(s, f, At.Els.all(m, v, p), a, Fill.run(k, v, a, e, p, s, fs)):
  match k m:
    case 0n +m0:
      K.ff(Ended(s, f, At.Els.all(m0, v, p), a, Fill.run(0n, v, a, e, p, s, fs)), steps)
    case 1n+(+q) 0n:
      %sum : Ended(s, f, Nil{}, a, Fill.run(1n+q, v, a, _, p, s, fs))
      (s, (fill.end(s, q, v, a, p, fs, found), filled.none(s, f, a, hf)))
    case 1n+(+q) 1n+(+j):
      +lt = sum.lt(j, a, e, sum)
      +in = {K.le.trans(2n+a, e, A.Flat.end(f), lt, hi) : Sp.Le(2n+a, A.Flat.end(f))}
      ended.of(s, f, At.Els.all(1n+j, v, p), a, Fill.run(q, v, 2n+a, e, p, Ones(s, f, a, v, p), fs), Fill.run(1n+q, v, a, e, p, s, fs),
        ended.step(s, f, v, p, At.Els.all(j, v, p), a, Fill.run(q, v, 2n+a, e, p, Ones(s, f, a, v, p), fs),
          fill.run(q, j, v, 2n+a, e, p, Ones(s, f, a, v, p), One(f, a, v, p), fs, found, ones.flat(s, f, a, v, p), (%one.end(f, a, v, p) : Ft.Cap(Sp.Pages.most(), _); c), sum.next(j, a, e, sum), (%one.end(f, a, v, p) : Sp.Le(e, _); hi), steps)),
        +x => h => fill.goes(s, q, v, a, e, p, f, fs, x, found, hf, c, in, M.ne.lt(a, e, L.lin([a, e], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (lt, Unit{}), {==})), h))

# Rt.array.all
# ------------

def All.run(+k: Nat, +w: Nt.Wd, +i: Nat, +n: Nat, +a: Nat, +p: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.all()}, [w, Nt.Wd.num{i}, Nt.Wd.num{n}, Nt.Wd.adr{a}, Nt.Wd.adr{p}], s, fs)

def All.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.all()}) == Some{Rt.Fun.array.all()} : Maybe<&2, Nt.Fun>}, Ag.Get.found(fs))

def all.end(s: Nt.State, +q: Nat, +w: Nt.Wd, +n: Nat, +a: Nat, +p: Nat, +fs: List<&2, Nt.Fun>, found: All.found(fs)) -> {All.run(1n+q, w, n, n, a, p, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s found:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{+fa, _}:
      D.fun.run(Rt.Fun.array.all(), q, [w, Nt.Wd.num{n}, Nt.Wd.num{n}, Nt.Wd.adr{a}, Nt.Wd.adr{p}], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.num{0n}, Nt.State{m, gs, pages, max, oks}}, fa, {==},
        Inl{(O.some(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n)), (Nt.Wd.num{0n}, ({==}, {==})))})

def all.goes(s: Nt.State, +q: Nat, +w: Nt.Wd, +i: Nat, +n: Nat, +a: Nat, +p: Nat, +v: Nt.Wd, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +r: Nt.Res, found: All.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +in: Sp.Le(2n+a, A.Flat.end(f)),
  +pf: {Nt.Nat.fits(p) == True{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +ne: {Nat.is_eq(i, n) == False{} : Bool}, get: {Ag.Get.run(q, w, i, s, fs) == Nt.Res.ret{v, s} : Nt.Res}, h: {All.run(q, w, 1n+i, n, 2n+a, p, Ones(s, f, a, v, p), fs) == r : Nt.Res}) ->
  {All.run(1n+q, w, i, n, a, p, s, fs) == r : Nt.Res}:
  match s found:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{+fa, _}:
      +s1 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +g = Ao.Wrote(f, a, v)
      +end = A.Flat.end(f)
      +one = {Ao.plus(a, 1n, 1n+a, {==}, Al.fit(f, c, 1n+a, in)) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}) == Some{Nt.Wd.adr{1n+a}} : Maybe<&2, Nt.Wd>}}
      +rest = {[Nt.Wd.num{n}, Nt.Wd.adr{2n+a}, Nt.Wd.adr{p}] : List<&2, Nt.Wd>}
      D.fun.run(Rt.Fun.array.all(), q, [w, Nt.Wd.num{i}, Nt.Wd.num{n}, Nt.Wd.adr{a}, Nt.Wd.adr{p}], s1, fs, r, fa, {==},
        Inr{(O.some(Bool, Nat.is_eq(i, n), False{}, ne), ([w, Nt.Wd.num{i}], (v, (s1, ({==}, (get, (v, (Ao.With(s1, g), ({==}, (Ao.store(s1, f, Some{Nt.Wd.adr{a}}, a, v, hf, {==}, L.lin([a, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (in, Unit{}), {==})),
          (Nt.Wd.num{p}, (Ones(s1, f, a, v, p), (Ao.num.adr(p, pf), (Ao.store(Ao.With(s1, g), g, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}), 1n+a, Nt.Wd.num{p}, Ao.flat.with(s1, g), one, in),
            (Con{w, Con{Nt.Wd.num{1n+i}, rest}}, (Ao.cons(Some{w}, w, Nt.Wds.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Nt.Wds.cons(Some{Nt.Wd.num{n}}, Nt.Wds.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{2n}), Some{[Nt.Wd.adr{p}]}))), Con{Nt.Wd.num{1n+i}, rest}, {==},
                Ao.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Nt.Wd.num{1n+i}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, Nt.Wds.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{2n}), Some{[Nt.Wd.adr{p}]})), rest, Ao.add(i, 1n, 1n+i, {==}, fi),
                  Ao.cons(Some{Nt.Wd.num{n}}, Nt.Wd.num{n}, Nt.Wds.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{2n}), Some{[Nt.Wd.adr{p}]}), [Nt.Wd.adr{2n+a}, Nt.Wd.adr{p}], {==},
                    Ao.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{2n}), Nt.Wd.adr{2n+a}, Some{[Nt.Wd.adr{p}]}, [Nt.Wd.adr{p}], Ao.plus(a, 2n, 2n+a, {==}, Ft.below(2n+a, end, c, in)), {==})))), h))))))))))))))))})

def all.step(+j: Nat, +q: Nat, +w: Nt.Wd, +i: Nat, +s0: Nat, +n: Nat, +a: Nat, +p: Nat, +ea: List<&2, A.El>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: All.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +in: Sp.Le(2n+a, A.Flat.end(f)), +pf: {Nt.Nat.fits(p) == True{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +ne: {Nat.is_eq(i, n) == False{} : Bool}, got: Ag.Got(ea, Nat.add(i, s0), s, Ag.Get.run(q, w, i, s, fs)),
  ih: @+v: Nt.Wd -> Ended(Ones(s, f, a, v, p), One(f, a, v, p), At.Els.cut(j, 1n+Nat.add(i, s0), ea, p), 2n+a, All.run(q, w, 1n+i, n, 2n+a, p, Ones(s, f, a, v, p), fs))) ->
  Ended(s, f, At.Els.cut(1n+j, Nat.add(i, s0), ea, p), a, All.run(1n+q, w, i, n, a, p, s, fs)):
  (+v, (+x, (+e, +get))) = got
  %Equal.sym(Nt.Wd, A.El.wd(A.Els.get(ea, Nat.add(i, s0))), v, Equal.cong(Maybe<&2, A.El>, Nt.Wd, z => A.El.wd(z), A.Els.get(ea, Nat.add(i, s0)), Some{A.El{v, x}}, e)) :
    Ended(s, f, Con{A.El{_, p}, At.Els.cut(j, 1n+Nat.add(i, s0), ea, p)}, a, All.run(1n+q, w, i, n, a, p, s, fs))
  ended.of(s, f, Con{A.El{v, p}, At.Els.cut(j, 1n+Nat.add(i, s0), ea, p)}, a, All.run(q, w, 1n+i, n, 2n+a, p, Ones(s, f, a, v, p), fs), All.run(1n+q, w, i, n, a, p, s, fs),
    ended.step(s, f, v, p, At.Els.cut(j, 1n+Nat.add(i, s0), ea, p), a, All.run(q, w, 1n+i, n, 2n+a, p, Ones(s, f, a, v, p), fs), ih(v)),
    +y => h => all.goes(s, q, w, i, n, a, p, v, f, fs, y, found, hf, c, in, pf, fi, ne, get, h))

def one.is(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +v: Nt.Wd, +p: Nat, +low: Sp.Le(A.Dir.end(ds), a), h: A.Flat.is(f, ds, max)) -> A.Flat.is(One(f, a, v, p), ds, max):
  +d = A.Dir.end(ds)
  is.puts(f, ds, max, [Am.Put{a, v}, Am.Put{1n+a, Nt.Wd.num{p}}], One(f, a, v, p), 2n+a, ({==}, {==}), ((low, L.lin([a], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==})), ((L.lin([d, a], L.V{0n}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (low, Unit{}), {==}), K.le.refl(2n+a)), Unit{})), h)

# LAW: the loop puts the elements from i to n of an array at a
def all.run(k: Nat, m: Nat, +b: Nat, +s0: Nat, +k0: Nat, +i: Nat, +n: Nat, +a: Nat, +p: Nat, +ds: List<&2, A.Blk>, +ea: List<&2, A.El>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: All.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd},
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +flat: A.Flat.is(f, ds, max), +sees: A.Dir.sees(ds, b, ea), +low: Sp.Le(A.Dir.end(ds), a), +sum: {Nat.add(m, i) == n : Nat}, +hi: Sp.Le(Nat.add(Nat.mul(2n, m), a), A.Flat.end(f)), +nf: Sp.Le(n, A.Flat.end(f)),
  +le: Sp.Le(Nat.add(n, s0), A.Els.len(ea)), +pf: {Nt.Nat.fits(p) == True{} : Bool}, +steps: Sp.Le(2n+Nat.add(m, A.Flat.end(f)), k)) -> Ended(s, f, At.Els.cut(m, Nat.add(i, s0), ea, p), a, All.run(k, Nt.Wd.arr{b, s0, k0}, i, n, a, p, s, fs)):
  match k m:
    case 0n +m0:
      K.ff(Ended(s, f, At.Els.cut(m0, Nat.add(i, s0), ea, p), a, All.run(0n, Nt.Wd.arr{b, s0, k0}, i, n, a, p, s, fs)), steps)
    case 1n+(+q) 0n:
      %sum : Ended(s, f, Nil{}, a, All.run(1n+q, Nt.Wd.arr{b, s0, k0}, i, _, a, p, s, fs))
      (s, (all.end(s, q, Nt.Wd.arr{b, s0, k0}, i, a, p, fs, found), filled.none(s, f, a, hf)))
    case 1n+(+q) 1n+(+j):
      +end = A.Flat.end(f)
      +lt = {L.lin([i, n, j], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (L.le.eq(Nat.add(1n+j, i), n, sum), Unit{}), {==}) : Sp.Le(1n+i, n)}
      +in = {L.lin([a, end, j], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{1n}, L.V{2n}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.C{0n}}}, L.V{0n}}, L.V{1n}}], (hi, Unit{}), {==}) : Sp.Le(2n+a, end)}
      all.step(j, q, Nt.Wd.arr{b, s0, k0}, i, s0, n, a, p, ea, s, f, fs, found, hf, c, in, pf, Ft.below(1n+i, end, c, K.le.trans(1n+i, n, end, lt, nf)), M.ne.lt(i, n, lt),
        Ag.get.run(q, b, s0, k0, i, ds, ea, s, f, max, fs, L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.all()}) == Some{Rt.Fun.array.all()} : Maybe<&2, Nt.Fun>}, Ag.Get.found(fs), found), hf, c, flat, sees,
          L.lin([i, s0, A.Els.len(ea), n], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.V{3n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{3n}}], (le, (lt, Unit{})), {==}), L.lin([end, q, j], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}}, L.P{L.C{1n}, L.V{1n}}}], (steps, Unit{}), {==})),
        +v => all.run(q, j, b, s0, k0, 1n+i, n, 2n+a, p, ds, ea, max, Ones(s, f, a, v, p), One(f, a, v, p), fs, found, ones.flat(s, f, a, v, p), (%one.end(f, a, v, p) : Ft.Cap(Sp.Pages.most(), _); c),
          one.is(f, ds, max, a, v, p, low, flat), sees, L.lin([A.Dir.end(ds), a], L.V{0n}, L.P{L.C{2n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (low, Unit{}), {==}), Equal.trans(Nat, Nat.add(j, 1n+i), Nat.add(1n+j, i), n, K.add.succ(j, i), sum),
          (%one.end(f, a, v, p) : Sp.Le(Nat.add(Nat.mul(2n, j), 2n+a), _); L.lin([j, a, end], L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.C{0n}}}, L.V{1n}}, L.V{2n}}], (hi, Unit{}), {==})), (%one.end(f, a, v, p) : Sp.Le(n, _); nf), le, pf,
          (%one.end(f, a, v, p) : Sp.Le(2n+Nat.add(j, _), q); steps)))
