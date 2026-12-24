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

def Size(+t: A.Sh, +n: Nat) -> Nat:
  A.Block.size(A.Sh.r(t), n)

def First(+t: A.Sh, +n: Nat, +b: Nat) -> Nat:
  A.Block.first(A.Sh.r(t), n, b)

def Head(+t: A.Sh, +n: Nat, +b: Nat) -> List<&2, Am.Put>:
  [Am.Put{b, Nt.Wd.num{First(t, n, b)}}, Am.Put{1n+b, Nt.Wd.num{n}}, Am.Put{First(t, n, b), A.Sh.wd(t, b)}, Am.Put{0n, Nt.Wd.num{Nat.add(Size(t, n), b)}}]

# the memory of arrays after the writes
def Sealed(+f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat) -> Nt.Wd:
  Nt.Wd.flat{Am.Puts(Head(t, n, b), Nt.Flat.ws(f)), Nt.Flat.pages(f)}

def head.out(+t: A.Sh, +n: Nat, +b: Nat, +lo: Nat, +hi: Nat, +one: Sp.Le(1n, lo), h: Sp.Alt(Sp.Le(hi, b), Sp.And(Sp.Le(2n+b, lo), Sp.Le(hi, First(t, n, b))))) -> Am.Out(Head(t, n, b), lo, hi):
  match h:
    case Inl{+l}:
      (Inr{l}, (Inr{L.lin([hi, b], L.V{0n}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (l, Unit{}), {==})}, (Inr{L.lin([hi, Nat.mul(n, 1n+A.Sh.r(t)), b], L.V{0n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{2n}}}, [L.F{L.V{0n}, L.V{2n}}], (l, Unit{}), {==})}, (Inl{one}, Unit{}))))
    case Inr{Tuple{+l, r}}:
      (Inl{L.lin([b, lo], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (l, Unit{}), {==})}, (Inl{l}, (Inr{r}, (Inl{one}, Unit{}))))

# the head of the block, its first version and the end of the directory
def Headed(+t: A.Sh, +n: Nat, +b: Nat, +ws: List<&2, Nt.Wd>) -> Data:
  Sp.And(A.Is(ws, b, Nt.Wd.num{First(t, n, b)}), Sp.And(A.Is(ws, 1n+b, Nt.Wd.num{n}), Sp.And(A.Is(ws, First(t, n, b), A.Sh.wd(t, b)), A.Is(ws, 0n, Nt.Wd.num{Nat.add(Size(t, n), b)}))))

def head.in(+t: A.Sh, +n: Nat, +b: Nat, +ws: List<&2, Nt.Wd>, +low: Sp.Le(8n, b)) -> Headed(t, n, b, Am.Puts(Head(t, n, b), ws)):
  +p = First(t, n, b)
  +x = Nat.mul(n, 1n+A.Sh.r(t))
  +tw = A.Sh.wd(t, b)
  +e = {Nt.Wd.num{Nat.add(Size(t, n), b)} : Nt.Wd}
  +ws1 = Nt.Flat.sets(ws, b, Nt.Wd.num{p})
  +ws2 = Nt.Flat.sets(ws1, 1n+b, Nt.Wd.num{n})
  +ws3 = Nt.Flat.sets(ws2, p, tw)
  +one = {K.le.trans(1n, 8n, b, {==}, low) : Sp.Le(1n, b)}
  (Am.is.out([Am.Put{1n+b, Nt.Wd.num{n}}, Am.Put{p, tw}, Am.Put{0n, e}], ws1, b, 1n+b, b, Nt.Wd.num{p}, K.le.refl(b), K.le.refl(1n+b), (Inr{K.le.refl(1n+b)}, (Inr{L.lin([b, x], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}, [], Unit{}, {==})}, (Inl{one}, Unit{}))), Am.sets.same(ws, b, Nt.Wd.num{p})),
    (Am.is.out([Am.Put{p, tw}, Am.Put{0n, e}], ws2, 1n+b, 2n+b, 1n+b, Nt.Wd.num{n}, K.le.refl(1n+b), K.le.refl(2n+b), (Inr{L.lin([b, x], L.P{L.C{2n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}, [], Unit{}, {==})}, (Inl{K.le.of_zero(b)}, Unit{})), Am.sets.same(ws1, 1n+b, Nt.Wd.num{n})),
      (Am.is.out([Am.Put{0n, e}], ws3, p, 1n+p, p, tw, K.le.refl(p), K.le.refl(1n+p), (Inl{L.lin([x, b], L.C{1n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, [], Unit{}, {==})}, Unit{}), Am.sets.same(ws2, p, tw)),
        Am.sets.same(ws3, 0n, e))))

def Fresh(+t: A.Sh, +k: Nat, +es: List<&2, A.El>, +b: Nat) -> Data:
  Sp.And(A.Sh.fine(t), Sp.And(Sp.Le(k, Nt.Flat.depth()), Sp.And({A.Els.len(es) == Nt.Flat.size(k) : Nat}, Sp.And(A.Els.marked(es, First(t, Nt.Flat.size(k), b)), A.Els.fine(A.Sh.r(t), es)))))

def sealed.of(+t: A.Sh, +k: Nat, +es: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +ws: List<&2, Nt.Wd>, +pages: Nat, fresh: Fresh(t, k, es, A.Dir.end(ds)), hd: Headed(t, Nt.Flat.size(k), A.Dir.end(ds), ws),
  els: A.Els.in(A.Sh.r(t), es, ws, 2n+A.Dir.end(ds)), in: A.Dir.in(ds, ws), w1: Sp.Alt(Sp.And(A.Is(ws, 1n, Nt.Wd.num{0n}), {pages == 1n : Nat}), A.Is(ws, 1n, Nt.Wd.num{Nat.mul(pages, Nt.Page.words())})),
  hi: Sp.Le(Nat.add(Size(t, Nt.Flat.size(k)), A.Dir.end(ds)), Nat.mul(pages, Nt.Page.words())), one: Sp.Le(1n, pages), le: Sp.Le(pages, max)) -> A.Flat.is(Nt.Wd.flat{ws, pages}, Con{A.Blk{t, k, es, Nil{}}, ds}, max):
  (shf, (deep, (len, (marked, fine)))) = fresh
  (hb, (hn, (hp, h0))) = hd
  ((((((shf, (deep, (len, K.le.of_zero(Nt.Flat.size(k))))), (marked, (fine, Unit{})))), (hb, (hn, (els, hp)))), in), (Inr{h0}, (w1, (hi, (one, le)))))

# LAW: the elements that the loops put behind the directory are a block of it
def sealed.is(+t: A.Sh, +k: Nat, +es: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +f: Nt.Wd, +fresh: Fresh(t, k, es, A.Dir.end(ds)), +els: A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(f), 2n+A.Dir.end(ds)), +hi: Sp.Le(Nat.add(Size(t, Nt.Flat.size(k)), A.Dir.end(ds)), A.Flat.end(f)), h: A.Flat.is(f, ds, max)) ->
  A.Flat.is(Sealed(f, t, Nt.Flat.size(k), A.Dir.end(ds)), Con{A.Blk{t, k, es, Nil{}}, ds}, max):
  (_, (_, (+len, (_, +fine)))) = fresh
  (in, (_, (w1, (_, (one, le))))) = h
  +r = A.Sh.r(t)
  +n = Nt.Flat.size(k)
  +b = A.Dir.end(ds)
  +p = First(t, n, b)
  +ws = Nt.Flat.ws(f)
  +low = Am.end.low(ds)
  +two = {K.le.trans(1n, 2n, 2n+b, {==}, K.le.of_zero(b)) : Sp.Le(1n, 2n+b)}
  sealed.of(t, k, es, ds, max, Am.Puts(Head(t, n, b), ws), Nt.Flat.pages(f), fresh, head.in(t, n, b, ws, low), Am.els.out(r, es, Head(t, n, b), ws, 2n+b, p, 2n+b, K.le.refl(2n+b), (%Equal.sym(Nat, A.Els.len(es), n, len) : Sp.Le(Nat.add(Nat.mul(_, 1n+r), 2n+b), p); K.le.refl(p)), head.out(t, n, b, 2n+b, p, two, Inr{(K.le.refl(2n+b), K.le.refl(p))}), fine, els),
    Am.dir.out(ds, Head(t, n, b), ws, head.out(t, n, b, 8n, b, {==}, Inl{K.le.refl(b)}), in), Af.w.one(Nt.Flat.pages(f), A.Flat.end(f), ws, Head(t, n, b), head.out(t, n, b, 1n, 2n, {==}, Inl{K.le.trans(2n, 8n, b, {==}, low)}), w1), hi, one, le)

# The run
# -------

# b0: the block that the word of the shape names
def Seal.run(+k: Nat, +b: Nat, +n: Nat, +t: A.Sh, +b0: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.seal()}, [Nt.Wd.adr{b}, Nt.Wd.num{n}, A.Sh.wd(t, b0)], s, fs)

def Seal.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.seal()}) == Some{Rt.Fun.array.seal()} : Maybe<&2, Nt.Fun>}

def Seal.f1(+f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat) -> Nt.Wd:
  Ao.Wrote(f, b, Nt.Wd.num{First(t, n, b)})

def Seal.f2(+f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat) -> Nt.Wd:
  Ao.Wrote(Seal.f1(f, t, n, b), 1n+b, Nt.Wd.num{n})

def Seal.f3(+f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat) -> Nt.Wd:
  Ao.Wrote(Seal.f2(f, t, n, b), First(t, n, b), A.Sh.wd(t, b))

def Seal.s3(+s: Nt.State, +f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat) -> Nt.State:
  Ao.With(Ao.With(Ao.With(s, Seal.f1(f, t, n, b)), Seal.f2(f, t, n, b)), Seal.f3(f, t, n, b))

def Seal.end(+s: Nt.State, +f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat) -> Nt.State:
  Ao.With(Seal.s3(s, f, t, n, b), Sealed(f, t, n, b))

def seal.moves(+s: Nt.State, +f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat) -> As.Moves(s, Seal.end(s, f, t, n, b)):
  +s1 = Ao.With(s, Seal.f1(f, t, n, b))
  +s2 = Ao.With(s1, Seal.f2(f, t, n, b))
  +s3 = Ao.With(s2, Seal.f3(f, t, n, b))
  As.moves.trans(s, s1, Seal.end(s, f, t, n, b), As.moves.with(s, Seal.f1(f, t, n, b)), As.moves.trans(s1, s2, Seal.end(s, f, t, n, b), As.moves.with(s1, Seal.f2(f, t, n, b)),
    As.moves.trans(s2, s3, Seal.end(s, f, t, n, b), As.moves.with(s2, Seal.f3(f, t, n, b)), As.moves.with(s3, Sealed(f, t, n, b)))))

def fits.less(+a: Nat, +b: Nat, h: Sp.Le(a, b), f: {Nt.Nat.fits(b) == True{} : Bool}) -> {Nt.Nat.fits(a) == True{} : Bool}:
  Ft.fits.le(a, U32.from_nat(b), (%Equal.sym(Nat, U32.to_nat(U32.from_nat(b)), b, K.eq.nat(U32.to_nat(U32.from_nat(b)), b, f)) : Sp.Le(a, _); h))

# n times r fields and i words more
def times.exp(+er: Maybe<&2, Nt.Wd>, +en: Maybe<&2, Nt.Wd>, +r: Nat, +n: Nat, +i: Nat, hr: {er == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>}, hn: {en == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, fr: {Nt.Nat.fits(Nat.add(i, r)) == True{} : Bool}, fm: {Nt.Nat.fits(Nat.mul(n, Nat.add(i, r))) == True{} : Bool}) ->
  {Nt.Exp.op.run(Nt.Op.mul{}, Nt.Exp.op.run(Nt.Op.add{}, er, Some{Nt.Wd.num{i}}), en) == Some{Nt.Wd.num{Nat.mul(n, Nat.add(i, r))}} : Maybe<&2, Nt.Wd>}:
  Ao.op.at(Nt.Op.mul{}, Nt.Exp.op.run(Nt.Op.add{}, er, Some{Nt.Wd.num{i}}), en, Nt.Wd.num{Nat.add(i, r)}, Nt.Wd.num{n}, Some{Nt.Wd.num{Nat.mul(n, Nat.add(i, r))}}, Ao.op.at(Nt.Op.add{}, er, Some{Nt.Wd.num{i}}, Nt.Wd.num{r}, Nt.Wd.num{i}, Some{Nt.Wd.num{Nat.add(i, r)}}, hr, {==}, Ao.add(r, i, Nat.add(i, r), {==}, fr)), hn, Ao.mul(Nat.add(i, r), n, fm))

# the words of a block of n elements: Rt.Block.size
def Size.exp(+er: Maybe<&2, Nt.Wd>, +en: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.add{}, Nt.Exp.op.run(Nt.Op.mul{}, Nt.Exp.op.run(Nt.Op.add{}, er, Some{Nt.Wd.num{1n}}), en),
    Nt.Exp.op.run(Nt.Op.add{}, Nt.Exp.op.run(Nt.Op.mul{}, Nt.Exp.op.run(Nt.Op.add{}, er, Some{Nt.Wd.num{2n}}), en), Nt.Exp.op.run(Nt.Op.add{}, er, Some{Nt.Wd.num{4n}})))

def size.exp(+er: Maybe<&2, Nt.Wd>, +en: Maybe<&2, Nt.Wd>, +r: Nat, +n: Nat, +hr: {er == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>}, +hn: {en == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, +fits: {Nt.Nat.fits(A.Block.size(r, n)) == True{} : Bool}) ->
  {Size.exp(er, en) == Some{Nt.Wd.num{A.Block.size(r, n)}} : Maybe<&2, Nt.Wd>}:
  +x = Nat.mul(n, 1n+r)
  +y = Nat.mul(n, 2n+r)
  +e = A.Block.size(r, n)
  +a = {fits.less(4n+r, e, L.lin([r, y, x], L.P{L.C{4n}, L.V{0n}}, L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, [], Unit{}, {==}), fits) : {Nt.Nat.fits(4n+r) == True{} : Bool}}
  +f1 = {fits.less(1n+r, e, L.lin([r, y, x], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, [], Unit{}, {==}), fits) : {Nt.Nat.fits(1n+r) == True{} : Bool}}
  +f2 = {fits.less(2n+r, e, L.lin([r, y, x], L.P{L.C{2n}, L.V{0n}}, L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, [], Unit{}, {==}), fits) : {Nt.Nat.fits(2n+r) == True{} : Bool}}
  +fx = {fits.less(x, e, L.lin([r, y, x], L.V{2n}, L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, [], Unit{}, {==}), fits) : {Nt.Nat.fits(x) == True{} : Bool}}
  +fy = {fits.less(y, e, L.lin([r, y, x], L.V{1n}, L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, [], Unit{}, {==}), fits) : {Nt.Nat.fits(y) == True{} : Bool}}
  +z = {Nat.add(4n+r, y) : Nat}
  +fz = {fits.less(z, e, L.lin([r, y, x], L.P{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}, L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, [], Unit{}, {==}), fits) : {Nt.Nat.fits(z) == True{} : Bool}}
  +e1 = Nt.Exp.op.run(Nt.Op.mul{}, Nt.Exp.op.run(Nt.Op.add{}, er, Some{Nt.Wd.num{1n}}), en)
  +e2 = Nt.Exp.op.run(Nt.Op.mul{}, Nt.Exp.op.run(Nt.Op.add{}, er, Some{Nt.Wd.num{2n}}), en)
  +e4 = Nt.Exp.op.run(Nt.Op.add{}, er, Some{Nt.Wd.num{4n}})
  Ao.op.at(Nt.Op.add{}, e1, Nt.Exp.op.run(Nt.Op.add{}, e2, e4), Nt.Wd.num{x}, Nt.Wd.num{z}, Some{Nt.Wd.num{A.Block.size(r, n)}}, times.exp(er, en, r, n, 1n, hr, hn, f1, fx),
    Ao.op.at(Nt.Op.add{}, e2, e4, Nt.Wd.num{y}, Nt.Wd.num{4n+r}, Some{Nt.Wd.num{z}}, times.exp(er, en, r, n, 2n, hr, hn, f2, fy), Ao.op.at(Nt.Op.add{}, er, Some{Nt.Wd.num{4n}}, Nt.Wd.num{r}, Nt.Wd.num{4n}, Some{Nt.Wd.num{4n+r}}, hr, {==}, Ao.add(r, 4n, 4n+r, {==}, a)), Ao.add(y, 4n+r, z, {==}, fz)),
    Ao.add(x, z, A.Block.size(r, n), L.ring([r, y, x], L.P{L.P{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}, L.V{2n}}, L.P{L.P{L.C{4n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, {==}, {==}), fits))

def move.exp(t: A.Sh, +b0: Nat, +b: Nat, h: {Nt.Nat.fits8(b) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.move{}, A.Sh.wd(t, b0), Nt.Wd.adr{b}) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}:
  match t:
    case A.Sh{+k, +r, +d}:
      O.fit.yes(Nt.Wd.ptr{Nt.Cell.ctor{k, r}, d, b}, Nt.Nat.fits8(b), h)

def seal.goes(s: Nt.State, +q: Nat, +t: A.Sh, +b0: Nat, +k: Nat, +b: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Seal.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +deep: Sp.Le(k, Nt.Flat.depth()), +hi: Sp.Le(Nat.add(Size(t, Nt.Flat.size(k)), b), A.Flat.end(f))) ->
  {Seal.run(1n+q, b, Nt.Flat.size(k), t, b0, s, fs) == Nt.Res.ret{Nt.Wd.arr{First(t, Nt.Flat.size(k), b), 0n, k}, Seal.end(s, f, t, Nt.Flat.size(k), b)} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +n = Nt.Flat.size(k)
      +r = A.Sh.r(t)
      +x = Nat.mul(n, 1n+r)
      +y = Nat.mul(n, 2n+r)
      +p = First(t, n, b)
      +end = A.Flat.end(f)
      +f1 = Seal.f1(f, t, n, b)
      +f2 = Seal.f2(f, t, n, b)
      +f3 = Seal.f3(f, t, n, b)
      +s1 = Ao.With(s0, f1)
      +s2 = Ao.With(s1, f2)
      +s3 = Ao.With(s2, f3)
      +z = Nat.add(Size(t, n), b)
      +hz = {hi : Sp.Le(Nat.add(Nat.add(4n+r, Nat.add(y, x)), b), end)}
      +wb = {Nt.Wd.adr{b} : Nt.Wd}
      +wn = {Nt.Wd.num{n} : Nt.Wd}
      +t0 = A.Sh.wd(t, b0)
      +inb = {L.lin([b, end, r, x, y], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}) : Sp.Le(2n+b, end)}
      +ltb = {L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (inb, Unit{}), {==}) : Sp.Le(1n+b, end)}
      +inp = {L.lin([b, end, r, x, y], L.P{L.C{1n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}) : Sp.Le(1n+p, end)}
      +fp = {Ft.below(p, end, c, K.le.trans(p, 1n+p, end, L.le.up(1n, p), inp)) : {Nt.Nat.fits(p) == True{} : Bool}}
      +fb = {Ft.below(b, end, c, K.le.trans(b, 1n+b, end, L.le.up(1n, b), ltb)) : {Nt.Nat.fits(b) == True{} : Bool}}
      +fr = {Ft.below(r, end, c, L.lin([b, end, r, x, y], L.V{2n}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})) : {Nt.Nat.fits(r) == True{} : Bool}}
      +er = Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, t0)
      +hr = {Ag.sh.size(t, b0, fr) : {er == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>}}
      +sz = {K.le.trans(Size(t, n), z, end, K.le.add(Size(t, n), b), hi) : Sp.Le(Size(t, n), end)}
      D.fun.run(Rt.Fun.array.seal(), q, [wb, wn, t0], s0, fs, Nt.Res.ret{Nt.Wd.arr{p, 0n, k}, Seal.end(s0, f, t, n, b)}, found, {==},
        (Nt.Wd.adr{p}, (Ag.place.exp(Some{wb}, er, Some{wn}, r, b, n, {==}, hr, {==}, end, c, L.lin([b, end, r, x, y], L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})),
          (Nt.Wd.num{p}, (s1, (Ao.num.adr(p, fp), (Ao.store(s0, f, Some{wb}, b, Nt.Wd.num{p}, hf, {==}, ltb),
            (wn, (s2, ({==}, (Ao.store(s1, f1, Nt.Op.run(Nt.Op.plus{}, wb, Nt.Wd.num{1n}), 1n+b, wn, Ao.flat.with(s0, f1), Ao.plus(b, 1n, 1n+b, {==}, Ft.below(1n+b, end, c, ltb)), inb),
              (A.Sh.wd(t, b), (s3, (move.exp(t, b0, b, Ft.eight(b, end, c, ltb)), (Ao.store(s2, f2, Some{Nt.Wd.adr{p}}, p, A.Sh.wd(t, b), Ao.flat.with(s1, f2), {==}, inp),
                (Nt.Wd.num{z}, (Seal.end(s0, f, t, n, b), (Ao.op.at(Nt.Op.add{}, Nt.Op.run(Nt.Op.span{}, wb, Nt.Wd.adr{0n}), Size.exp(er, Some{wn}), Nt.Wd.num{b}, Nt.Wd.num{Size(t, n)}, Some{Nt.Wd.num{z}}, Ao.num.adr(b, fb), size.exp(er, Some{wn}, r, n, hr, {==}, Ft.below(Size(t, n), end, c, sz)), Ao.add(b, Size(t, n), z, {==}, Ft.below(z, end, c, hi))),
                    (Ao.store(s3, f3, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{z}, Ao.flat.with(s2, f3), {==}, L.lin([end, b], L.C{1n}, L.V{0n}, [L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}], (ltb, Unit{}), {==})),
                      (Nt.Wd.arr{p, 0n, k}, (An.whole(p, k, deep, Ft.eight(p, end, c, inp)), {==})))))))))))))))))))))
