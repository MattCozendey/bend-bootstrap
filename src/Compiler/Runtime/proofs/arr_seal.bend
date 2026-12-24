# arrays: Rt.array.seal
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

# The new block
# -------------

def Head(+n: Nat, +b: Nat) -> List<&2, Am.Put>:
  [Am.Put{b, Nt.Wd.num{A.Block.first(n, b)}}, Am.Put{1n+b, Nt.Wd.num{n}}, Am.Put{A.Block.first(n, b), Nt.Wd.num{b}}, Am.Put{0n, Nt.Wd.num{Nat.add(A.Block.size(n), b)}}]

# the memory of arrays after the writes
def Sealed(+f: Nt.Wd, +n: Nat, +b: Nat) -> Nt.Wd:
  Nt.Wd.flat{Am.Puts(Head(n, b), Nt.Flat.ws(f)), Nt.Flat.pages(f)}

def end.app(+n: Nat, +b: Nat) -> Sp.Le(8n, b) -> Sp.Le(1n, Nat.add(A.Block.size(n), b)):
  le => L.lin([n, b], L.C{1n}, L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{1n}}, [], Unit{}, {==})

def head.out(+n: Nat, +b: Nat, +lo: Nat, +hi: Nat, +one: Sp.Le(1n, lo), h: Sp.Alt(Sp.Le(hi, b), Sp.And(Sp.Le(2n+b, lo), Sp.Le(hi, A.Block.first(n, b))))) -> Am.Out(Head(n, b), lo, hi):
  match h:
    case Inl{+l}:
      (Inr{l}, (Inr{L.lin([hi, b], L.V{0n}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (l, Unit{}), {==})}, (Inr{L.lin([hi, n, b], L.V{0n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{2n}}}}, [L.F{L.V{0n}, L.V{2n}}], (l, Unit{}), {==})}, (Inl{one}, Unit{}))))
    case Inr{Tuple{+l, r}}:
      (Inl{L.lin([b, lo], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (l, Unit{}), {==})}, (Inl{l}, (Inr{r}, (Inl{one}, Unit{}))))

# the head of the block, its first version and the end of the directory
def head.in(+n: Nat, +b: Nat, +ws: List<&2, Nt.Wd>, +low: Sp.Le(8n, b)) ->
  Sp.And(A.Is(Am.Puts(Head(n, b), ws), b, Nt.Wd.num{A.Block.first(n, b)}), Sp.And(A.Is(Am.Puts(Head(n, b), ws), 1n+b, Nt.Wd.num{n}),
    Sp.And(A.Is(Am.Puts(Head(n, b), ws), A.Block.first(n, b), Nt.Wd.num{b}), A.Is(Am.Puts(Head(n, b), ws), 0n, Nt.Wd.num{Nat.add(A.Block.size(n), b)})))):
  +p = A.Block.first(n, b)
  +e = {Nt.Wd.num{Nat.add(A.Block.size(n), b)} : Nt.Wd}
  +ws1 = Nt.Flat.sets(ws, b, Nt.Wd.num{p})
  +ws2 = Nt.Flat.sets(ws1, 1n+b, Nt.Wd.num{n})
  +ws3 = Nt.Flat.sets(ws2, p, Nt.Wd.num{b})
  +one = {K.le.trans(1n, 8n, b, {==}, low) : Sp.Le(1n, b)}
  (Am.is.out([Am.Put{1n+b, Nt.Wd.num{n}}, Am.Put{p, Nt.Wd.num{b}}, Am.Put{0n, e}], ws1, b, 1n+b, b, Nt.Wd.num{p}, K.le.refl(b), K.le.refl(1n+b), (Inr{K.le.refl(1n+b)}, (Inr{L.lin([b, n], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}}, [], Unit{}, {==})}, (Inl{one}, Unit{}))), Am.sets.same(ws, b, Nt.Wd.num{p})),
    (Am.is.out([Am.Put{p, Nt.Wd.num{b}}, Am.Put{0n, e}], ws2, 1n+b, 2n+b, 1n+b, Nt.Wd.num{n}, K.le.refl(1n+b), K.le.refl(2n+b), (Inr{L.lin([b, n], L.P{L.C{2n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}}, [], Unit{}, {==})}, (Inl{K.le.of_zero(b)}, Unit{})), Am.sets.same(ws1, 1n+b, Nt.Wd.num{n})),
      (Am.is.out([Am.Put{0n, e}], ws3, p, 1n+p, p, Nt.Wd.num{b}, K.le.refl(p), K.le.refl(1n+p), (Inl{L.lin([n, b], L.C{1n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}, [], Unit{}, {==})}, Unit{}), Am.sets.same(ws2, p, Nt.Wd.num{b})),
        Am.sets.same(ws3, 0n, e))))

def Fresh(+k: Nat, +es: List<&2, A.El>, +b: Nat) -> Data:
  Sp.And(Sp.Le(k, Nt.Flat.depth()), Sp.And({A.Els.len(es) == Nt.Flat.size(k) : Nat}, Sp.And(A.Els.marked(es, A.Block.first(Nt.Flat.size(k), b)), A.Els.fine(es))))

def sealed.of(+k: Nat, +es: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +f: Nt.Wd, deep: Sp.Le(k, Nt.Flat.depth()), len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, marked: A.Els.marked(es, A.Block.first(Nt.Flat.size(k), A.Dir.end(ds))), fine: A.Els.fine(es),
  hd: Sp.And(A.Is(Am.Puts(Head(Nt.Flat.size(k), A.Dir.end(ds)), Nt.Flat.ws(f)), A.Dir.end(ds), Nt.Wd.num{A.Block.first(Nt.Flat.size(k), A.Dir.end(ds))}), Sp.And(A.Is(Am.Puts(Head(Nt.Flat.size(k), A.Dir.end(ds)), Nt.Flat.ws(f)), 1n+A.Dir.end(ds), Nt.Wd.num{Nt.Flat.size(k)}),
    Sp.And(A.Is(Am.Puts(Head(Nt.Flat.size(k), A.Dir.end(ds)), Nt.Flat.ws(f)), A.Block.first(Nt.Flat.size(k), A.Dir.end(ds)), Nt.Wd.num{A.Dir.end(ds)}), A.Is(Am.Puts(Head(Nt.Flat.size(k), A.Dir.end(ds)), Nt.Flat.ws(f)), 0n, Nt.Wd.num{Nat.add(A.Block.size(Nt.Flat.size(k)), A.Dir.end(ds))})))),
  els: A.Els.in(es, Am.Puts(Head(Nt.Flat.size(k), A.Dir.end(ds)), Nt.Flat.ws(f)), 2n+A.Dir.end(ds)), in: A.Dir.in(ds, Am.Puts(Head(Nt.Flat.size(k), A.Dir.end(ds)), Nt.Flat.ws(f))),
  w1: Sp.Alt(Sp.And(A.Is(Am.Puts(Head(Nt.Flat.size(k), A.Dir.end(ds)), Nt.Flat.ws(f)), 1n, Nt.Wd.num{0n}), {Nt.Flat.pages(f) == 1n : Nat}), A.Is(Am.Puts(Head(Nt.Flat.size(k), A.Dir.end(ds)), Nt.Flat.ws(f)), 1n, Nt.Wd.num{A.Flat.end(f)})),
  hi: Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(k)), A.Dir.end(ds)), A.Flat.end(f)), one: Sp.Le(1n, Nt.Flat.pages(f)), le: Sp.Le(Nt.Flat.pages(f), max)) -> A.Flat.is(Sealed(f, Nt.Flat.size(k), A.Dir.end(ds)), Con{A.Blk{k, es, Nil{}}, ds}, max):
  (hb, (hn, (hp, h0))) = hd
  ((((((deep, (len, K.le.of_zero(Nt.Flat.size(k)))), (marked, (fine, Unit{})))), (hb, (hn, (els, hp)))), in), (Inr{h0}, (w1, (hi, (one, le)))))

# LAW: the elements that the loops put behind the directory are a block of it
def sealed.is(+k: Nat, +es: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +f: Nt.Wd, fresh: Fresh(k, es, A.Dir.end(ds)), +els: A.Els.in(es, Nt.Flat.ws(f), 2n+A.Dir.end(ds)), +hi: Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(k)), A.Dir.end(ds)), A.Flat.end(f)), h: A.Flat.is(f, ds, max)) ->
  A.Flat.is(Sealed(f, Nt.Flat.size(k), A.Dir.end(ds)), Con{A.Blk{k, es, Nil{}}, ds}, max):
  (deep, (+len, (marked, fine))) = fresh
  (in, (_, (w1, (_, (one, le))))) = h
  +n = Nt.Flat.size(k)
  +b = A.Dir.end(ds)
  +p = A.Block.first(n, b)
  +ws = Nt.Flat.ws(f)
  +low = Am.end.low(ds)
  +two = {K.le.trans(1n, 2n, 2n+b, {==}, K.le.of_zero(b)) : Sp.Le(1n, 2n+b)}
  +hd = head.in(n, b, ws, low)
  sealed.of(k, es, ds, max, f, deep, len, marked, fine, hd, Am.els.out(es, Head(n, b), ws, 2n+b, p, 2n+b, K.le.refl(2n+b), (%Equal.sym(Nat, A.Els.len(es), n, len) : Sp.Le(Nat.add(Nat.mul(2n, _), 2n+b), p); L.lin([n, b], L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}, [], Unit{}, {==})), head.out(n, b, 2n+b, p, two, Inr{(K.le.refl(2n+b), K.le.refl(p))}), els),
    Am.dir.out(ds, Head(n, b), ws, head.out(n, b, 8n, b, {==}, Inl{K.le.refl(b)}), in), Af.w.one(Nt.Flat.pages(f), A.Flat.end(f), ws, Head(n, b), head.out(n, b, 1n, 2n, {==}, Inl{K.le.trans(2n, 8n, b, {==}, low)}), w1), hi, one, le)

# The run
# -------

def Seal.run(+k: Nat, +b: Nat, +n: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.seal()}, [Nt.Wd.num{b}, Nt.Wd.num{n}], s, fs)

def Seal.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.seal()}) == Some{Rt.Fun.array.seal()} : Maybe<&2, Nt.Fun>}

def Seal.f1(+f: Nt.Wd, +n: Nat, +b: Nat) -> Nt.Wd:
  Ao.Wrote(f, b, Nt.Wd.num{A.Block.first(n, b)})

def Seal.f2(+f: Nt.Wd, +n: Nat, +b: Nat) -> Nt.Wd:
  Ao.Wrote(Seal.f1(f, n, b), 1n+b, Nt.Wd.num{n})

def Seal.f3(+f: Nt.Wd, +n: Nat, +b: Nat) -> Nt.Wd:
  Ao.Wrote(Seal.f2(f, n, b), A.Block.first(n, b), Nt.Wd.num{b})

def Seal.s3(+s: Nt.State, +f: Nt.Wd, +n: Nat, +b: Nat) -> Nt.State:
  Ao.With(Ao.With(Ao.With(s, Seal.f1(f, n, b)), Seal.f2(f, n, b)), Seal.f3(f, n, b))

def Seal.end(+s: Nt.State, +f: Nt.Wd, +n: Nat, +b: Nat) -> Nt.State:
  Ao.With(Seal.s3(s, f, n, b), Sealed(f, n, b))

def seal.moves(+s: Nt.State, +f: Nt.Wd, +n: Nat, +b: Nat) -> As.Moves(s, Seal.end(s, f, n, b)):
  +s1 = Ao.With(s, Seal.f1(f, n, b))
  +s2 = Ao.With(s1, Seal.f2(f, n, b))
  +s3 = Ao.With(s2, Seal.f3(f, n, b))
  As.moves.trans(s, s1, Seal.end(s, f, n, b), As.moves.with(s, Seal.f1(f, n, b)), As.moves.trans(s1, s2, Seal.end(s, f, n, b), As.moves.with(s1, Seal.f2(f, n, b)),
    As.moves.trans(s2, s3, Seal.end(s, f, n, b), As.moves.with(s2, Seal.f3(f, n, b)), As.moves.with(s3, Sealed(f, n, b)))))

# the address of a number
def adr.exp(+b: Nat, +i: Nat, +x: Nat, +e: {Nat.add(b, i) == x : Nat}, h: {Nt.Nat.fits(x) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{i}, Nt.Wd.num{b}) == Some{Nt.Wd.adr{x}} : Maybe<&2, Nt.Wd>}:
  Ao.plus(i, b, x, e, h)

# the words of a block of n elements
def size.exp(+n: Nat, h: {Nt.Nat.fits(Nat.mul(5n, n)) == True{} : Bool}, g: {Nt.Nat.fits(A.Block.size(n)) == True{} : Bool}) ->
  {Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{n}, Nt.Wd.num{5n}), Some{Nt.Wd.num{5n}}) == Some{Nt.Wd.num{A.Block.size(n)}} : Maybe<&2, Nt.Wd>}:
  Ao.op.at(Nt.Op.add{}, Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{n}, Nt.Wd.num{5n}), Some{Nt.Wd.num{5n}}, Nt.Wd.num{Nat.mul(5n, n)}, Nt.Wd.num{5n}, Some{Nt.Wd.num{A.Block.size(n)}}, Ao.mul(n, 5n, h), {==}, Ao.add(Nat.mul(5n, n), 5n, A.Block.size(n), {==}, g))

def first.eq(+n: Nat, +b: Nat) -> {Ag.Place(n, b) == A.Block.first(n, b) : Nat}:
  L.ring([n, b], L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}, {==}, {==})

def seal.goes(s: Nt.State, +q: Nat, +k: Nat, +b: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Seal.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +deep: Sp.Le(k, Nt.Flat.depth()), +hi: Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(k)), b), A.Flat.end(f))) ->
  {Seal.run(1n+q, b, Nt.Flat.size(k), s, fs) == Nt.Res.ret{Nt.Wd.arr{A.Block.first(Nt.Flat.size(k), b), 0n, k}, Seal.end(s, f, Nt.Flat.size(k), b)} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +n = Nt.Flat.size(k)
      +p = A.Block.first(n, b)
      +end = A.Flat.end(f)
      +f1 = Seal.f1(f, n, b)
      +f2 = Seal.f2(f, n, b)
      +f3 = Seal.f3(f, n, b)
      +s1 = Ao.With(s0, f1)
      +s2 = Ao.With(s1, f2)
      +s3 = Ao.With(s2, f3)
      +z = Nat.add(A.Block.size(n), b)
      +hz = {hi : Sp.Le(Nat.add(5n+Nat.mul(5n, n), b), end)}
      +wb = {Nt.Wd.num{b} : Nt.Wd}
      +wn = {Nt.Wd.num{n} : Nt.Wd}
      D.fun.run(Rt.Fun.array.seal(), q, [wb, wn], s0, fs, Nt.Res.ret{Nt.Wd.arr{p, 0n, k}, Seal.end(s0, f, n, b)}, found, {==},
        (Nt.Wd.adr{p}, ((%first.eq(n, b) : {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, wb), Nt.Exp.op.run(Nt.Op.mul{}, Some{wn}, Some{Nt.Wd.num{2n}})) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>};
            Ag.place.exp(b, n, Some{wn}, {==}, f, c, L.lin([n, b, end], L.P{L.C{1n}, L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}], (hz, Unit{}), {==}))),
          (Nt.Wd.num{p}, (s1, (Ao.num.adr(p, Ft.below(p, end, c, L.lin([n, b, end], L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}], (hz, Unit{}), {==}))), (Ao.store(s0, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, wb), b, Nt.Wd.num{p}, hf, adr.exp(b, 0n, b, K.add.zero(b), Ft.below(b, end, c, L.lin([b, end, n], L.V{0n}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}))), L.lin([b, end, n], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})),
            (wn, (s2, ({==}, (Ao.store(s1, f1, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{1n}, wb), 1n+b, wn, Ao.flat.with(s0, f1), adr.exp(b, 1n, 1n+b, L.ring([b], L.P{L.V{0n}, L.C{1n}}, L.P{L.C{1n}, L.V{0n}}, {==}, {==}), Ft.below(1n+b, end, c, L.lin([b, end, n], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}))), L.lin([b, end, n], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})),
              (wb, (s3, ({==}, (Ao.store(s2, f2, Some{Nt.Wd.adr{p}}, p, wb, Ao.flat.with(s1, f2), {==}, L.lin([n, b, end], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}], (hz, Unit{}), {==})),
                (Nt.Wd.num{z}, (Seal.end(s0, f, n, b), (Ao.op.at(Nt.Op.add{}, Some{wb}, Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.mul{}, wn, Nt.Wd.num{5n}), Some{Nt.Wd.num{5n}}), wb, Nt.Wd.num{A.Block.size(n)}, Some{Nt.Wd.num{z}}, {==},
                      size.exp(n, Ft.below(Nat.mul(5n, n), end, c, L.lin([n, end, b], L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}, L.V{1n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{2n}}, L.V{1n}}], (hz, Unit{}), {==})), Ft.below(A.Block.size(n), end, c, K.le.trans(A.Block.size(n), z, end, K.le.add(A.Block.size(n), b), hi))), Ao.add(b, A.Block.size(n), z, {==}, Ft.below(z, end, c, hi))),
                    (Ao.store(s3, f3, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{z}, Ao.flat.with(s2, f3), {==}, L.lin([end, n, b], L.C{1n}, L.V{0n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}}, L.V{2n}}, L.V{0n}}], (hz, Unit{}), {==})),
                      (Nt.Wd.arr{p, 0n, k}, (An.whole(p, k, deep, Ft.eight(p, end, c, L.lin([n, b, end], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}], (hz, Unit{}), {==}))), {==})))))))))))))))))))))
