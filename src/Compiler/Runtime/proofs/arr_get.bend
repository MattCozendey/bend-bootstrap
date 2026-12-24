# arrays: Rt.array.get and Rt.leaf
# ================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_does.bend as D
import ./gc_held.bend as Hd
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae
import ./arr_ops.bend as Ao
import ./arr_look.bend as Al

# A block of a directory
# ----------------------

def Block.is(+x: A.Blk, +b: Nat, +ws: List<&2, Nt.Wd>, +end: Nat) -> Data:
  Sp.And(Sp.And(A.Blk.fine(x, b), A.Blk.in(x, ws, b)), Sp.And(Sp.Le(8n, b), Sp.Le(Nat.add(A.Blk.size(x), b), end)))

def block.up(+x: A.Blk, +b: Nat, +ws: List<&2, Nt.Wd>, +end: Nat, +more: Nat, +le: Sp.Le(end, more), h: Block.is(x, b, ws, end)) -> Block.is(x, b, ws, more):
  (i, (low, hi)) = h
  (i, (low, K.le.trans(Nat.add(A.Blk.size(x), b), end, more, hi, le)))

def dir.block(ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +b: Nat, +x: A.Blk, in: A.Dir.in(ds, ws), has: A.Dir.has(ds, b, x)) -> Block.is(x, b, ws, A.Dir.end(ds)):
  match ds in has:
    case Nil{} _ h:
      Empty.absurd(Block.is(x, b, ws, 8n), h)
    case Con{+y, +rest} Tuple{h, _} Inl{Tuple{e, g}}:
      %e : Block.is(x, _, ws, Nat.add(A.Blk.size(y), A.Dir.end(rest)))
      %g : Block.is(_, A.Dir.end(rest), ws, Nat.add(A.Blk.size(y), A.Dir.end(rest)))
      (h, (Am.end.low(rest), K.le.refl(Nat.add(A.Blk.size(y), A.Dir.end(rest)))))
    case Con{+y, +rest} Tuple{_, more} Inr{h}:
      block.up(x, b, ws, A.Dir.end(rest), Nat.add(A.Blk.size(y), A.Dir.end(rest)), L.le.up(A.Blk.size(y), A.Dir.end(rest)), dir.block(rest, ws, b, x, more, h))

# the version a of a block is one of its words
def olds.at.go(u: A.Old, +rest: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +b: Nat, +a: Nat, +ea: List<&2, A.El>, +ws: List<&2, Nt.Wd>, in: A.Olds.in(Con{u, rest}, ws, b, p), n: Ae.Vers.next(u, rest, es, p, a, ea),
  ih: A.Olds.in(rest, ws, b, p) -> {A.Vers.at(rest, A.Els.undo(es, u), p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>} -> A.Is(ws, a, Nt.Wd.num{b})) -> A.Is(ws, a, Nt.Wd.num{b}):
  match u in n:
    case A.Old{_, _, _} Tuple{h, _} Inl{Tuple{e, _}}:
      %e : A.Is(ws, _, Nt.Wd.num{b})
      h
    case A.Old{_, _, _} Tuple{_, Tuple{_, Tuple{_, more}}} Inr{h}:
      ih(more, h)

def olds.at(us: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +b: Nat, +a: Nat, +ea: List<&2, A.El>, +ws: List<&2, Nt.Wd>, in: A.Olds.in(us, ws, b, p), +at: {A.Vers.at(us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.El>>}) -> A.Is(ws, a, Nt.Wd.num{b}):
  match us in:
    case Nil{} h:
      +e = L.fst({p == a : Nat}, {es == ea : List<&2, A.El>}, Ae.vers.first(p, a, es, ea, at, Ae.known(Nat.is_eq(p, a))))
      %e : A.Is(ws, _, Nt.Wd.num{b})
      h
    case Con{+u, +rest} h:
      olds.at.go(u, rest, es, p, b, a, ea, ws, h, Ae.vers.next(u, rest, es, p, a, ea, at, Ae.known(Nat.is_eq(3n+A.Olds.top(rest, p), a))), i => g => olds.at(rest, A.Els.undo(es, u), p, b, a, ea, ws, i, g))

# Rt.array.get
# ------------

# the element j of the block at b
def Place(+j: Nat, +b: Nat) -> Nat:
  Nat.add(Nat.mul(2n, j), 2n+b)

def Get.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.array.get()}) == Some{Rt.Fun.array.get()} : Maybe<&2, Nt.Fun>}, Al.Old.found(fs))

# the address of an element: Rt.Block.at of a number
def place.exp(+b: Nat, +j: Nat, +n: Maybe<&2, Nt.Wd>, e: {n == Some{Nt.Wd.num{j}} : Maybe<&2, Nt.Wd>}, +f: Nt.Wd, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +in: Ao.In(f, 1n+Place(j, b))) ->
  {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, Nt.Wd.num{b}), Nt.Exp.op.run(Nt.Op.mul{}, n, Some{Nt.Wd.num{2n}})) == Some{Nt.Wd.adr{Place(j, b)}} : Maybe<&2, Nt.Wd>}:
  +end = A.Flat.end(f)
  Ao.op.at(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{2n}, Nt.Wd.num{b}), Nt.Exp.op.run(Nt.Op.mul{}, n, Some{Nt.Wd.num{2n}}), Nt.Wd.adr{2n+b}, Nt.Wd.num{Nat.mul(2n, j)}, Some{Nt.Wd.adr{Place(j, b)}},
    Ao.plus(2n, b, 2n+b, L.ring([b], L.P{L.V{0n}, L.C{2n}}, L.P{L.C{2n}, L.V{0n}}, {==}, {==}), Al.fit(f, c, 2n+b, L.lin([b, end, j], L.P{L.C{3n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}}], (in, Unit{}), {==}))),
    Ao.op.at(Nt.Op.mul{}, n, Some{Nt.Wd.num{2n}}, Nt.Wd.num{j}, Nt.Wd.num{2n}, Some{Nt.Wd.num{Nat.mul(2n, j)}}, e, {==}, Ao.mul(j, 2n, Al.fit(f, c, Nat.mul(2n, j), L.lin([j, end, b], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{2n}}}}, L.V{1n}}], (in, Unit{}), {==})))),
    Ao.plus(2n+b, Nat.mul(2n, j), Place(j, b), {==}, Al.fit(f, c, Place(j, b), L.lin([j, b, end], L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}}, L.V{2n}}], (in, Unit{}), {==}))))

def Get.run(+k: Nat, +w: Nt.Wd, +i: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Sl.Rt.array.get()}, [w, Nt.Wd.num{i}], s, fs)

# the element that the word starts at, and i more
def from.exp(+a: Nat, +s0: Nat, +k0: Nat, +i: Nat, +hs: {Nt.Nat.fits(s0) == True{} : Bool}, +h: {Nt.Nat.fits(Nat.add(i, s0)) == True{} : Bool}) ->
  {Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.from{}, Nt.Wd.arr{a, s0, k0}, Hd.any()), Some{Nt.Wd.num{i}}) == Some{Nt.Wd.num{Nat.add(i, s0)}} : Maybe<&2, Nt.Wd>}:
  Ao.op.at(Nt.Op.add{}, Nt.Op.run(Nt.Op.from{}, Nt.Wd.arr{a, s0, k0}, Hd.any()), Some{Nt.Wd.num{i}}, Nt.Wd.num{s0}, Nt.Wd.num{i}, Some{Nt.Wd.num{Nat.add(i, s0)}}, O.fit.yes(Nt.Wd.num{s0}, Nt.Nat.fits(s0), hs), {==},
    O.add(s0, i, h))

# what is known of the state, of the place of the element and of its version
def Get.known(+f: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +a: Nat, +b: Nat, +j: Nat, +w: Nt.Wd, +m: Nat) -> Data:
  +ws = Nt.Flat.ws(f)
  +x = Place(j, b)
  Sp.And({Nt.State.flat(s) == f : Nt.Wd}, Sp.And(Sp.And(Ao.In(f, a), A.Is(ws, a, Nt.Wd.num{b})), Sp.And(Sp.And(Ao.In(f, 1n+x), Sp.Le(m, A.Flat.end(f))), Sp.And(A.Is(ws, x, w), A.Is(ws, 1n+x, Nt.Wd.num{m})))))

# after the mark is read
def get.goes(+q: Nat, +w0: Nt.Wd, +i: Nat, +a: Nat, +b: Nat, +x: Nat, +m: Nat, +w: Nt.Wd, +v: Nt.Wd, +mm: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +f: Nt.Wd, +fs: List<&2, Nt.Fun>,
  +hf: {Nt.State.flat(Nt.State{mm, gs, pages, max, oks}) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +in: Ao.In(f, x), +isw: A.Is(Nt.Flat.ws(f), x, w), +inm: Sp.Le(m, A.Flat.end(f)),
  seen: Al.Seen(q, a, m, w, v, Nt.State{mm, gs, pages, max, oks}, fs)) ->
  D.Does(Rt.Lt(Rt.L(2n), Rt.Adr(0n, Rt.L(5n)), Rt.Go(Rt.Rt.array.old(), [Rt.L(2n), Rt.L(5n)]), Rt.Get(Rt.L(4n), Nt.Ins.ret{Rt.L(6n)})), q, [w0, Nt.Wd.num{i}, Nt.Wd.adr{a}, Nt.Wd.num{b}, Nt.Wd.adr{x}, Nt.Wd.num{m}],
    Nt.State{mm, gs, pages, max, oks}, fs, Nt.Res.ret{v, Nt.State{mm, gs, pages, max, oks}}):
  match seen:
    case Inl{Tuple{lt, r}}:
      Inl{(Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.adr{a}}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{m}), Nt.Wd.adr{a}, Nt.Wd.adr{m}, Some{True{}}, {==}, Ao.plus(0n, m, m, K.add.zero(m), Ft.below(m, A.Flat.end(f), c, inm)), O.lt.yes(a, m, lt)),
        ([Nt.Wd.adr{a}, Nt.Wd.num{m}], ({==}, r)))}
    case Inr{Tuple{le, e}}:
      Inr{(Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.adr{a}}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{0n}, Nt.Wd.num{m}), Nt.Wd.adr{a}, Nt.Wd.adr{m}, Some{False{}}, {==}, Ao.plus(0n, m, m, K.add.zero(m), Ft.below(m, A.Flat.end(f), c, inm)), O.lt.no(a, m, le)),
        (v, (Ao.fetch(Nt.State{mm, gs, pages, max, oks}, f, Some{Nt.Wd.adr{x}}, x, v, hf, {==}, in, (%e : A.Is(Nt.Flat.ws(f), x, _); isw)),
          (v, ({==}, {==})))))}

def get.step(+q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +i: Nat, +b: Nat, +w: Nt.Wd, +m: Nat, +v: Nt.Wd, s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.array.get()}) == Some{Rt.Fun.array.get()} : Maybe<&2, Nt.Fun>},
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), known: Get.known(f, s, fs, a, b, Nat.add(i, s0), w, m), seen: Al.Seen(q, a, m, w, v, s, fs)) -> {Get.run(1n+q, Nt.Wd.arr{a, s0, k0}, i, s, fs) == Nt.Res.ret{v, s} : Nt.Res}:
  match s known:
    case Nt.State{+mm, +gs, +pages, +max, +oks} Tuple{+hf, Tuple{Tuple{+ina, isa}, Tuple{Tuple{+in1, inm}, Tuple{isw, ism}}}}:
      +s1 = {Nt.State{mm, gs, pages, max, oks} : Nt.State}
      +w0 = {Nt.Wd.arr{a, s0, k0} : Nt.Wd}
      +end = A.Flat.end(f)
      +j = Nat.add(i, s0)
      +x = Place(j, b)
      +inx = {L.lin([x, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}, L.V{1n}}], (in1, Unit{}), {==}) : Ao.In(f, x)}
      D.fun.run(Rt.Fun.array.get(), q, [w0, Nt.Wd.num{i}], s1, fs, Nt.Res.ret{v, s1}, found, {==},
        (Nt.Wd.adr{a}, (O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), Al.fit(f, c, a, ina)),
          (Nt.Wd.num{b}, (Ao.fetch(s1, f, Some{Nt.Wd.adr{a}}, a, Nt.Wd.num{b}, hf, {==}, ina, isa),
            (Nt.Wd.adr{x}, (place.exp(b, j, Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.from{}, w0, Hd.any()), Some{Nt.Wd.num{i}}),
                from.exp(a, s0, k0, i, Al.fit(f, c, s0, L.lin([s0, end, i, b], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.C{1n}, L.P{L.P{L.P{L.V{2n}, L.V{0n}}, L.P{L.P{L.V{2n}, L.V{0n}}, L.C{0n}}}, L.P{L.C{2n}, L.V{3n}}}}}, L.V{1n}}], (in1, Unit{}), {==})), Al.fit(f, c, j, L.lin([i, s0, end, b], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.C{1n}, L.P{L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.V{0n}, L.V{1n}}, L.C{0n}}}, L.P{L.C{2n}, L.V{3n}}}}}, L.V{2n}}], (in1, Unit{}), {==}))), f, c, in1),
              (Nt.Wd.num{m}, (Ao.fetch(s1, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{x}, Nt.Wd.num{1n}), 1n+x, Nt.Wd.num{m}, hf, Ao.plus(x, 1n, 1n+x, {==}, Al.fit(f, c, 1n+x, in1)), in1, ism),
                get.goes(q, w0, i, a, b, x, m, w, v, mm, gs, pages, max, oks, f, fs, hf, c, inx, isw, inm, seen))))))))))

# the element j of the version a: how a run finds it
def Got(+ea: List<&2, A.El>, +j: Nat, +s: Nt.State, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, v => Hp.Ex(Nat, q => Sp.And({A.Els.get(ea, j) == Some{A.El{v, q}} : Maybe<&2, A.El>}, {r == Nt.Res.ret{v, s} : Nt.Res})))

def got.of(+q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +i: Nat, +b: Nat, +w: Nt.Wd, +m: Nat, +ea: List<&2, A.El>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Get.found(fs), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  known: Get.known(f, s, fs, a, b, Nat.add(i, s0), w, m), h: Al.Found(ea, Nat.add(i, s0), q, a, m, w, s, fs)) -> Got(ea, Nat.add(i, s0), s, Get.run(1n+q, Nt.Wd.arr{a, s0, k0}, i, s, fs)):
  (+v, (+n, (g, seen))) = h
  (v, (n, (g, get.step(q, a, s0, k0, i, b, w, m, v, s, f, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.array.get()}) == Some{Rt.Fun.array.get()} : Maybe<&2, Nt.Fun>}, Al.Old.found(fs), found), c, known, seen))))

# the block of the version is known
def get.block(+q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +i: Nat, +b: Nat, +kb: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +ea: List<&2, A.El>, +w: Nt.Wd, +m: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Get.found(fs),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +len: {A.Els.len(es) == Nt.Flat.size(kb) : Nat}, +few: Sp.Le(A.Olds.len(us), Nt.Flat.size(kb)), +marks: A.Marks(us, es, A.Block.first(Nt.Flat.size(kb), b)),
  +els: A.Els.in(es, Nt.Flat.ws(f), 2n+b), +olds: A.Olds.in(us, Nt.Flat.ws(f), b, A.Block.first(Nt.Flat.size(kb), b)), +hi: Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(kb)), b), A.Flat.end(f)),
  +at: {A.Vers.at(us, es, A.Block.first(Nt.Flat.size(kb), b), a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, +get: Al.Same(es, Nat.add(i, s0), A.El{w, m}), +steps: Sp.Le(A.Flat.end(f), q)) -> Got(ea, Nat.add(i, s0), s, Get.run(1n+q, Nt.Wd.arr{a, s0, k0}, i, s, fs)):
  +n = Nt.Flat.size(kb)
  +p = A.Block.first(n, b)
  +end = A.Flat.end(f)
  +top = A.Olds.top(us, p)
  +j = Nat.add(i, s0)
  +u = A.Olds.len(us)
  +sz = {hi : Sp.Le(Nat.add(5n+Nat.mul(5n, n), b), end)}
  +t3 = {K.le.trans(3n+top, Nat.add(A.Block.size(n), b), end, Am.olds.end(us, n, b, few), hi) : Sp.Le(3n+top, end)}
  +am = {Ae.vers.le(us, es, p, a, ea, at) : Ae.Vers.le(p, a, top)}
  +jn = {(%len : Sp.Le(1n+j, _); Ae.get.lt(es, j, A.El{w, m}, get)) : Sp.Le(1n+j, n)}
  +place = Ae.els.at(es, Nt.Flat.ws(f), 2n+b, j, w, m, els, get)
  +x = Place(j, b)
  got.of(q, a, s0, k0, i, b, w, m, ea, s, f, fs, found, c,
    (hf, ((L.lin([a, end, top], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.C{3n}, L.V{2n}}, L.V{1n}}], (L.snd(Sp.Le(p, a), Sp.Le(a, top), am), (t3, Unit{})), {==}), olds.at(us, es, p, b, a, ea, Nt.Flat.ws(f), olds, at)),
      ((L.lin([j, b, end, n], L.P{L.C{1n}, L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.C{0n}}}}}}}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{3n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{3n}}], (sz, (jn, (jn, Unit{}))), {==}), L.lin([m, end, top], L.V{0n}, L.V{1n}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.C{3n}, L.V{2n}}, L.V{1n}}], (Al.mark.le(us, es, p, j, w, m, marks, get), (t3, Unit{})), {==})), place))),
    Al.look(us, es, p, b, a, ea, j, w, m, q, s, f, fs, L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.array.get()}) == Some{Rt.Fun.array.get()} : Maybe<&2, Nt.Fun>}, Al.Old.found(fs), found), hf, c, t3,
      L.lin([u, q, end, n, b], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.V{2n}, L.V{1n}}, L.F{L.P{L.P{L.C{5n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.P{L.V{3n}, L.C{0n}}}}}}}, L.V{4n}}, L.V{2n}}, L.F{L.V{0n}, L.V{3n}}], (steps, (sz, (few, Unit{}))), {==}), marks, olds, at, get))


def get.el(+q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +i: Nat, +b: Nat, +kb: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +ea: List<&2, A.El>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Get.found(fs),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +len: {A.Els.len(es) == Nt.Flat.size(kb) : Nat}, +few: Sp.Le(A.Olds.len(us), Nt.Flat.size(kb)), +marks: A.Marks(us, es, A.Block.first(Nt.Flat.size(kb), b)),
  +els: A.Els.in(es, Nt.Flat.ws(f), 2n+b), +olds: A.Olds.in(us, Nt.Flat.ws(f), b, A.Block.first(Nt.Flat.size(kb), b)), +hi: Sp.Le(Nat.add(A.Block.size(Nt.Flat.size(kb)), b), A.Flat.end(f)),
  +at: {A.Vers.at(us, es, A.Block.first(Nt.Flat.size(kb), b), a) == Some{ea} : Maybe<&2, List<&2, A.El>>}, +steps: Sp.Le(A.Flat.end(f), q), x: Hp.Ex(A.El, e => {A.Els.get(es, Nat.add(i, s0)) == Some{e} : Maybe<&2, A.El>})) ->
  Got(ea, Nat.add(i, s0), s, Get.run(1n+q, Nt.Wd.arr{a, s0, k0}, i, s, fs)):
  match x:
    case Tuple{A.El{+w, +m}, get}:
      get.block(q, a, s0, k0, i, b, kb, es, us, ea, w, m, s, f, fs, found, hf, c, len, few, marks, els, olds, hi, at, get, steps)

def get.blk(+q: Nat, +a: Nat, +s0: Nat, +k0: Nat, +i: Nat, +b: Nat, x: A.Blk, +ea: List<&2, A.El>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Get.found(fs),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +steps: Sp.Le(A.Flat.end(f), q), +end: Nat, +le: Sp.Le(end, A.Flat.end(f)), h: Block.is(x, b, Nt.Flat.ws(f), end), +at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.El>>},
  +lt: Sp.Le(1n+Nat.add(i, s0), A.Els.len(ea))) -> Got(ea, Nat.add(i, s0), s, Get.run(1n+q, Nt.Wd.arr{a, s0, k0}, i, s, fs)):
  match x h:
    case A.Blk{+kb, +es, +us} Tuple{Tuple{Tuple{Tuple{_, Tuple{len, few}}, Tuple{marks, _}}, Tuple{_, Tuple{_, Tuple{els, olds}}}}, Tuple{_, hi}}:
      +j = Nat.add(i, s0)
      get.el(q, a, s0, k0, i, b, kb, es, us, ea, s, f, fs, found, hf, c, len, few, marks, els, olds, K.le.trans(Nat.add(A.Block.size(Nt.Flat.size(kb)), b), end, A.Flat.end(f), hi, le), at, steps,
        Ae.get.some(es, j, (%Ae.vers.len(us, es, A.Block.first(Nt.Flat.size(kb), b), a, ea, at) : Sp.Le(1n+j, _); lt)))

# LAW: reading an element of a flat array gives it, and changes nothing
def get.run(k: Nat, +a: Nat, +s0: Nat, +k0: Nat, +i: Nat, +ds: List<&2, A.Blk>, +ea: List<&2, A.El>, +s: Nt.State, +f: Nt.Wd, +max: Nat, +fs: List<&2, Nt.Fun>, +found: Get.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  flat: A.Flat.is(f, ds, max), sees: A.Dir.sees(ds, a, ea), +lt: Sp.Le(1n+Nat.add(i, s0), A.Els.len(ea)), +steps: Sp.Le(1n+A.Flat.end(f), k)) -> Got(ea, Nat.add(i, s0), s, Get.run(k, Nt.Wd.arr{a, s0, k0}, i, s, fs)):
  match k flat sees:
    case 0n _ _:
      K.ff(Got(ea, Nat.add(i, s0), s, Get.run(0n, Nt.Wd.arr{a, s0, k0}, i, s, fs)), steps)
    case 1n+(+q) Tuple{in, Tuple{_, Tuple{_, Tuple{le, _}}}} Tuple{+b, Tuple{+x, Tuple{has, at}}}:
      get.blk(q, a, s0, k0, i, b, x, ea, s, f, fs, found, hf, c, steps, A.Dir.end(ds), le, dir.block(ds, Nt.Flat.ws(f), b, x, in, has), at, lt)
