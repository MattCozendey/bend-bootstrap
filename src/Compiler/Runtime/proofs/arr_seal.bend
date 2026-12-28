# arrays: Rt.array.seal
# =====================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_ops.bend as Ao
import ./arr_get.bend as Ag
import ./arr_push.bend as Au
import ./arr_num.bend as An
import ./arr_tree.bend as At
import ./arr_state.bend as As
import ./arr_fill.bend as Af
import ./arr_take.bend as Ak

# The new block
# -------------

def Size(+t: A.Sh, +n: Nat) -> Nat:
  A.Block.size(A.Sh.r(t), n)

def Head(+t: A.Sh, +n: Nat, +b: Nat) -> List<&2, Am.Put>:
  [Am.Put{b, Nt.Wd.num{2n+b}}, Am.Put{1n+b, Nt.Wd.num{n}}, Am.Put{2n+b, A.Sh.wd(t, b)}]

def head.inside(+t: A.Sh, +n: Nat, +b: Nat, +hi: Nat, +le: Sp.Le(3n+b, hi)) -> Au.Inside(Head(t, n, b), b, hi):
  ((K.le.refl(b), L.lin([b, hi], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (le, Unit{}), {==})), ((L.le.up(1n, b), L.lin([b, hi], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (le, Unit{}), {==})), ((L.le.up(2n, b), le), Unit{})))

def Fresh(+t: A.Sh, +k: Nat, +es: List<&2, A.Row()>) -> Data:
  Sp.And(A.Sh.fine(t), Sp.And(Sp.Le(k, Nt.Flat.depth()), Sp.And({A.Els.len(es) == Nt.Flat.size(k) : Nat}, A.Els.fine(A.Sh.r(t), es))))

def New(+t: A.Sh, +k: Nat, +es: List<&2, A.Row()>) -> A.Blk:
  A.Blk{t, k, es, Nil{}}

def size.head(+t: A.Sh, +n: Nat, +b: Nat) -> Sp.Le(3n+b, Nat.add(Size(t, n), b)):
  L.lin([b, Nat.mul(n, A.Sh.r(t))], L.P{L.C{3n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==})

def new.ready(+t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +b: Nat, +ws: List<&2, Nt.Wd>, fresh: Fresh(t, k, es), els: A.Els.in(A.Sh.r(t), es, ws, 3n+b)) -> Ak.Ready(New(t, k, es), b, Size(t, Nt.Flat.size(k)), Am.Puts(Head(t, Nt.Flat.size(k), b), ws)):
  (shf, (deep, (len, fine0))) = fresh
  +fine = {fine0 : A.Els.fine(A.Sh.r(t), es)}
  +n = Nt.Flat.size(k)
  +r = A.Sh.r(t)
  +tw = A.Sh.wd(t, b)
  +ws1 = Nt.Flat.sets(ws, b, Nt.Wd.num{2n+b})
  +ws2 = Nt.Flat.sets(ws1, 1n+b, Nt.Wd.num{n})
  +hi = Nat.add(Nat.mul(A.Els.len(es), r), 3n+b)
  (((shf, (deep, len)), (fine, Unit{})), ((Am.is.out([Am.Put{1n+b, Nt.Wd.num{n}}, Am.Put{2n+b, tw}], ws1, b, 1n+b, b, Nt.Wd.num{2n+b}, K.le.refl(b), K.le.refl(1n+b), (Inr{K.le.refl(1n+b)}, (Inr{L.le.up(1n, 1n+b)}, Unit{})), Am.sets.same(ws, b, Nt.Wd.num{2n+b})),
    (Am.is.out([Am.Put{2n+b, tw}], ws2, 1n+b, 2n+b, 1n+b, Nt.Wd.num{n}, K.le.refl(1n+b), K.le.refl(2n+b), (Inr{K.le.refl(2n+b)}, Unit{}), Am.sets.same(ws1, 1n+b, Nt.Wd.num{n})),
      (Am.sets.same(ws2, 2n+b, tw), Am.els.out(r, es, Head(t, n, b), ws, 3n+b, hi, 3n+b, K.le.refl(3n+b), K.le.refl(hi), Au.out.above(Head(t, n, b), b, 3n+b, 3n+b, hi, K.le.refl(3n+b), head.inside(t, n, b, 3n+b, K.le.refl(3n+b))), fine, els)))), ({==}, {==})))

# The run
# -------

# b0: the block that the word of the shape names
def Seal.run(+k: Nat, +b: Nat, +n: Nat, +t: A.Sh, +b0: Nat, +o: Bool, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.seal()}, [Nt.Wd.adr{b}, Nt.Wd.num{n}, A.Sh.word(t, b0, o)], s, fs)

def Seal.code(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.seal()}) == Some{Rt.Fun.array.seal()} : Maybe<&2, Nt.Fun>}

def Seal.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(Seal.code(fs), Ak.Take.found(fs))

# the words of a block of n elements: Rt.Block.size
def Size.exp(+er: Maybe<&2, Nt.Wd>, +en: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.add{}, Nt.Exp.op.run(Nt.Op.mul{}, er, en), Some{Nt.Wd.num{3n}})

def size.exp(+er: Maybe<&2, Nt.Wd>, +en: Maybe<&2, Nt.Wd>, +r: Nat, +n: Nat, +hr: {er == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>}, +hn: {en == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, +fits: {Nt.Nat.fits(A.Block.size(r, n)) == True{} : Bool}) ->
  {Size.exp(er, en) == Some{Nt.Wd.num{A.Block.size(r, n)}} : Maybe<&2, Nt.Wd>}:
  +x = Nat.mul(n, r)
  Ao.op.at(Nt.Op.add{}, Nt.Exp.op.run(Nt.Op.mul{}, er, en), Some{Nt.Wd.num{3n}}, Nt.Wd.num{x}, Nt.Wd.num{3n}, Some{Nt.Wd.num{A.Block.size(r, n)}},
    Ao.op.at(Nt.Op.mul{}, er, en, Nt.Wd.num{r}, Nt.Wd.num{n}, Some{Nt.Wd.num{x}}, hr, hn, Ao.mul(r, n, Ak.fits.less(x, A.Block.size(r, n), L.le.up(3n, x), fits))), {==}, Ao.add(x, 3n, A.Block.size(r, n), {==}, fits))

def move.exp(t: A.Sh, +b0: Nat, +o: Bool, +b: Nat, h: {Nt.Nat.fits8(b) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.move{}, A.Sh.word(t, b0, o), Nt.Wd.adr{b}) == Some{A.Sh.word(t, b, o)} : Maybe<&2, Nt.Wd>}:
  match t o:
    case A.Sh{+k, +r, +d} True{}:
      O.fit.yes(Nt.Wd.ptr{Nt.Cell.ctor{k, r}, d, b, True{}}, Nt.Nat.fits8(b), h)
    case A.Sh{+k, +r, +d} False{}:
      O.fit.yes(Nt.Wd.ptr{Nt.Cell.ctor{k, r}, d, b, False{}}, Nt.Nat.fits8(b), h)

def sh.size(t: A.Sh, +b: Nat, +o: Bool, h: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, A.Sh.word(t, b, o)) == Some{Nt.Wd.num{A.Sh.r(t)}} : Maybe<&2, Nt.Wd>}:
  match t o:
    case A.Sh{_, +r, _} True{}:
      O.fit.yes(Nt.Wd.num{r}, Nt.Nat.fits(r), h)
    case A.Sh{_, +r, _} False{}:
      O.fit.yes(Nt.Wd.num{r}, Nt.Nat.fits(r), h)

# the block keeps its shape without the bit u
def share.exp(t: A.Sh, +b: Nat, +o: Bool, +y: Nt.Wd, h: {Nt.Nat.fits8(b) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.share{}, A.Sh.word(t, b, o), y) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}:
  match t o:
    case A.Sh{+k, +r, +d} True{}:
      O.fit.yes(Nt.Wd.ptr{Nt.Cell.ctor{k, r}, d, b, False{}}, Nt.Nat.fits8(b), h)
    case A.Sh{+k, +r, +d} False{}:
      O.fit.yes(Nt.Wd.ptr{Nt.Cell.ctor{k, r}, d, b, False{}}, Nt.Nat.fits8(b), h)

def Seal.f1(+f: Nt.Wd, +b: Nat) -> Nt.Wd:
  Ao.Wrote(f, b, Nt.Wd.num{2n+b})

def Seal.f2(+f: Nt.Wd, +n: Nat, +b: Nat) -> Nt.Wd:
  Ao.Wrote(Seal.f1(f, b), 1n+b, Nt.Wd.num{n})

def Seal.f3(+f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat) -> Nt.Wd:
  Ao.Wrote(Seal.f2(f, n, b), 2n+b, A.Sh.wd(t, b))

def Seal.s3(+s: Nt.State, +f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat) -> Nt.State:
  Ao.With(Ao.With(Ao.With(s, Seal.f1(f, b)), Seal.f2(f, n, b)), Seal.f3(f, t, n, b))

# a block has one element at least
def row.le(+k: Nat, +r: Nat) -> Sp.Le(r, Nat.mul(Nt.Flat.size(k), r)):
  L.lin([r, Nat.mul(1n, r), Nat.mul(Nt.Flat.size(k), r)], L.V{0n}, L.V{2n}, [L.F{L.V{1n}, L.V{2n}}, L.F{L.V{0n}, L.V{1n}}], (Am.mul.le(1n, Nt.Flat.size(k), r, At.size.some(k)), (K.le.add(r, 0n), Unit{})), {==})

def seal.goes(s: Nt.State, u: Nt.State, +q: Nat, +t: A.Sh, +b0: Nat, +o: Bool, +k: Nat, +b: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Seal.code(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +deep: Sp.Le(k, Nt.Flat.depth()), +hi: Sp.Le(Nat.add(Size(t, Nt.Flat.size(k)), b), A.Flat.end(f)),
  take: {Ak.Take.run(q, b, Size(t, Nt.Flat.size(k)), Seal.s3(s, f, t, Nt.Flat.size(k), b), fs) == Nt.Res.ret{Nt.Wd.num{0n}, u} : Nt.Res}) -> {Seal.run(1n+q, b, Nt.Flat.size(k), t, b0, o, s, fs) == Nt.Res.ret{Nt.Wd.arr{2n+b, 0n, k, True{}}, u} : Nt.Res}:
  match s u:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +u0 = {Nt.State{m1, gs1, pages1, max1, oks1} : Nt.State}
      +n = Nt.Flat.size(k)
      +r = A.Sh.r(t)
      +end = A.Flat.end(f)
      +z = Size(t, n)
      +f1 = Seal.f1(f, b)
      +f2 = Seal.f2(f, n, b)
      +f3 = Seal.f3(f, t, n, b)
      +s1 = Ao.With(s0, f1)
      +s2 = Ao.With(s1, f2)
      +wb = {Nt.Wd.adr{b} : Nt.Wd}
      +wn = {Nt.Wd.num{n} : Nt.Wd}
      +t0 = A.Sh.word(t, b0, o)
      +hz = {hi : Sp.Le(Nat.add(3n+Nat.mul(n, r), b), end)}
      +in2 = {L.lin([b, end, Nat.mul(n, r)], L.P{L.C{3n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{3n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}) : Sp.Le(3n+b, end)}
      +in1 = {K.le.trans(2n+b, 3n+b, end, L.le.up(1n, 2n+b), in2) : Sp.Le(2n+b, end)}
      +in0 = {K.le.trans(1n+b, 2n+b, end, L.le.up(1n, 1n+b), in1) : Sp.Le(1n+b, end)}
      +fp = {Ft.below(2n+b, end, c, in1) : {Nt.Nat.fits(2n+b) == True{} : Bool}}
      +ep = Nt.Op.run(Nt.Op.plus{}, wb, Nt.Wd.num{2n})
      +hp = {Ao.plus(b, 2n, 2n+b, {==}, fp) : {ep == Some{Nt.Wd.adr{2n+b}} : Maybe<&2, Nt.Wd>}}
      +er = Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, t0)
      +fr = {Ft.below(r, end, c, K.le.trans(r, z, end, L.lin([r, Nat.mul(n, r)], L.V{0n}, L.P{L.C{3n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (row.le(k, r), Unit{}), {==}), K.le.trans(z, Nat.add(z, b), end, K.le.add(z, b), hi))) : {Nt.Nat.fits(r) == True{} : Bool}}
      +hr = {sh.size(t, b0, o, fr) : {er == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>}}
      +es = {size.exp(er, Some{wn}, r, n, hr, {==}, Ft.below(z, end, c, K.le.trans(z, Nat.add(z, b), end, K.le.add(z, b), hi))) : {Size.exp(er, Some{wn}) == Some{Nt.Wd.num{z}} : Maybe<&2, Nt.Wd>}}
      D.fun.run(Rt.Fun.array.seal(), q, [wb, wn, t0], s0, fs, Nt.Res.ret{Nt.Wd.arr{2n+b, 0n, k, True{}}, u0}, found, {==},
        (Nt.Wd.num{2n+b}, (s1, (Ao.op.at(Nt.Op.span{}, ep, Some{Nt.Wd.adr{0n}}, Nt.Wd.adr{2n+b}, Nt.Wd.adr{0n}, Some{Nt.Wd.num{2n+b}}, hp, {==}, Ao.num.adr(2n+b, fp)), (Ao.store(s0, f, Some{wb}, b, Nt.Wd.num{2n+b}, hf, {==}, in0),
          (wn, (s2, ({==}, (Ao.store(s1, f1, Nt.Op.run(Nt.Op.plus{}, wb, Nt.Wd.num{1n}), 1n+b, wn, Ao.flat.with(s0, f1), Ao.plus(b, 1n, 1n+b, {==}, Ft.below(1n+b, end, c, in0)), in1),
            (A.Sh.wd(t, b), (Ao.With(s2, f3), (Ao.op.at(Nt.Op.share{}, Nt.Exp.op.run(Nt.Op.move{}, Some{t0}, Some{wb}), Some{Nt.Wd.none{}}, A.Sh.word(t, b, o), Nt.Wd.none{}, Some{A.Sh.wd(t, b)}, Ao.op.at(Nt.Op.move{}, Some{t0}, Some{wb}, t0, wb, Some{A.Sh.word(t, b, o)}, {==}, {==}, move.exp(t, b0, o, b, Ft.eight(b, end, c, in0))), {==}, share.exp(t, b, o, Nt.Wd.none{}, Ft.eight(b, end, c, in0))), (Ao.store(s2, f2, ep, 2n+b, A.Sh.wd(t, b), Ao.flat.with(s1, f2), hp, in2),
              ([wb, Nt.Wd.num{z}], (Nt.Wd.num{0n}, (u0, (Ao.cons(Some{wb}, wb, Nt.Wds.cons(Size.exp(er, Some{wn}), Some{Nil{}}), [Nt.Wd.num{z}], {==}, Ao.cons(Size.exp(er, Some{wn}), Nt.Wd.num{z}, Some{Nil{}}, Nil{}, es, {==})), (take,
                (Nt.Wd.arr{2n+b, 0n, k, True{}}, (Ao.op.at(Nt.Op.arr{}, ep, Some{wn}, Nt.Wd.adr{2n+b}, wn, Some{Nt.Wd.arr{2n+b, 0n, k, True{}}}, hp, {==}, An.whole(2n+b, k, deep, Ft.eight(2n+b, end, c, in2))), {==}))))))))))))))))))))

def s3.moves(+s: Nt.State, +f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat) -> As.Moves(s, Seal.s3(s, f, t, n, b)):
  +s1 = Ao.With(s, Seal.f1(f, b))
  Ak.step.moves(s, Ao.With(s1, Seal.f2(f, n, b)), Seal.f3(f, t, n, b), Ak.step.moves(s, s1, Seal.f2(f, n, b), As.moves.with(s, Seal.f1(f, b))))

def s3.flat(+s: Nt.State, +f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat) -> {Nt.State.flat(Seal.s3(s, f, t, n, b)) == Ak.Wrote(f, Head(t, n, b)) : Nt.Wd}:
  Ao.flat.with(Ao.With(Ao.With(s, Seal.f1(f, b)), Seal.f2(f, n, b)), Seal.f3(f, t, n, b))

# the run r gives the block x at b
def Done(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +k: Nat, +b: Nat, +x: A.Blk) -> Data:
  Hp.Ex(Nt.State, u => Sp.And({r == Nt.Res.ret{Nt.Wd.arr{2n+b, 0n, k, True{}}, u} : Nt.Res}, Sp.And(As.Moves(s, u), Ak.Put.in(ds, max, Nt.State.flat(u), b, x))))

def seal.of(+q: Nat, +t: A.Sh, +b0: Nat, +o: Bool, +k: Nat, +es: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +b: Nat, +fs: List<&2, Nt.Fun>, +found: Seal.code(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +deep: Sp.Le(k, Nt.Flat.depth()), +hi: Sp.Le(Nat.add(Size(t, Nt.Flat.size(k)), b), A.Flat.end(f)),
  h: Ak.Taken(ds, max, Seal.s3(s, f, t, Nt.Flat.size(k), b), Ak.Take.run(q, b, Size(t, Nt.Flat.size(k)), Seal.s3(s, f, t, Nt.Flat.size(k), b), fs), b, New(t, k, es))) -> Done(ds, max, s, Seal.run(1n+q, b, Nt.Flat.size(k), t, b0, o, s, fs), k, b, New(t, k, es)):
  (+u, (e, (mv, more))) = h
  (u, (seal.goes(s, u, q, t, b0, o, k, b, f, fs, found, hf, c, deep, hi, e), (As.moves.trans(s, Seal.s3(s, f, t, Nt.Flat.size(k), b), u, s3.moves(s, f, t, Nt.Flat.size(k), b), mv), more)))

# LAW: Rt.array.seal makes a block of the elements that the loops put in a free place
def seal.is(+q: Nat, +t: A.Sh, +b0: Nat, +o: Bool, +k: Nat, +es: List<&2, A.Row()>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +b: Nat, +fs: List<&2, Nt.Fun>, found: Seal.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +flat: A.Flat.is(f, ds, max), +place: Af.Place(ds, Nt.Flat.ws(f), Size(t, Nt.Flat.size(k)), b), +fresh: Fresh(t, k, es), +els: A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(f), 3n+b), +hi: Sp.Le(Nat.add(Size(t, Nt.Flat.size(k)), b), A.Flat.end(f))) ->
  Done(ds, max, s, Seal.run(2n+q, b, Nt.Flat.size(k), t, b0, o, s, fs), k, b, New(t, k, es)):
  (code, take) = found
  (_, (+deep, _)) = fresh
  +n = Nt.Flat.size(k)
  +z = Size(t, n)
  +s3 = Seal.s3(s, f, t, n, b)
  seal.of(1n+q, t, b0, o, k, es, ds, max, s, f, b, fs, code, hf, c, deep, hi, Ak.take.run(q, New(t, k, es), b, z, Head(t, n, b), ds, max, s3, f, fs, take, s3.flat(s, f, t, n, b), c, +a => +zs => Unit{}, flat, place,
    head.inside(t, n, b, Nat.add(z, b), size.head(t, n, b)), new.ready(t, k, es, b, Nt.Flat.ws(f), fresh, els), hi))
