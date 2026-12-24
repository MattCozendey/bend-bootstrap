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
import ./gc_copy.bend as Gc
import ./gc_start.bend as St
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
  [Am.Put{b, Nt.Wd.num{First(t, n, b)}}, Am.Put{1n+b, Nt.Wd.num{n}}, Am.Put{First(t, n, b), A.Sh.wd(t, b)}]

def Top(+t: A.Sh, +n: Nat, +b: Nat) -> Nat:
  Nat.add(Size(t, n), b)

def head.out(+t: A.Sh, +n: Nat, +b: Nat, +lo: Nat, +hi: Nat, h: Sp.Alt(Sp.Le(hi, b), Sp.And(Sp.Le(2n+b, lo), Sp.Le(hi, First(t, n, b))))) -> Am.Out(Head(t, n, b), lo, hi):
  match h:
    case Inl{+l}:
      (Inr{l}, (Inr{L.lin([hi, b], L.V{0n}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (l, Unit{}), {==})}, (Inr{L.lin([hi, Nat.mul(n, 1n+A.Sh.r(t)), b], L.V{0n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{2n}}}, [L.F{L.V{0n}, L.V{2n}}], (l, Unit{}), {==})}, Unit{})))
    case Inr{Tuple{+l, r}}:
      (Inl{L.lin([b, lo], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (l, Unit{}), {==})}, (Inl{l}, (Inr{r}, Unit{})))

# the head of the block and its first version
def Headed(+t: A.Sh, +n: Nat, +b: Nat, +ws: List<&2, Nt.Wd>) -> Data:
  Sp.And(A.Is(ws, b, Nt.Wd.num{First(t, n, b)}), Sp.And(A.Is(ws, 1n+b, Nt.Wd.num{n}), A.Is(ws, First(t, n, b), A.Sh.wd(t, b))))

def head.in(+t: A.Sh, +n: Nat, +b: Nat, +ws: List<&2, Nt.Wd>) -> Headed(t, n, b, Am.Puts(Head(t, n, b), ws)):
  +p = First(t, n, b)
  +x = Nat.mul(n, 1n+A.Sh.r(t))
  +tw = A.Sh.wd(t, b)
  +ws1 = Nt.Flat.sets(ws, b, Nt.Wd.num{p})
  +ws2 = Nt.Flat.sets(ws1, 1n+b, Nt.Wd.num{n})
  (Am.is.out([Am.Put{1n+b, Nt.Wd.num{n}}, Am.Put{p, tw}], ws1, b, 1n+b, b, Nt.Wd.num{p}, K.le.refl(b), K.le.refl(1n+b), (Inr{K.le.refl(1n+b)}, (Inr{L.lin([b, x], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}, [], Unit{}, {==})}, Unit{})), Am.sets.same(ws, b, Nt.Wd.num{p})),
    (Am.is.out([Am.Put{p, tw}], ws2, 1n+b, 2n+b, 1n+b, Nt.Wd.num{n}, K.le.refl(1n+b), K.le.refl(2n+b), (Inr{L.lin([b, x], L.P{L.C{2n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}, [], Unit{}, {==})}, Unit{}), Am.sets.same(ws1, 1n+b, Nt.Wd.num{n})), Am.sets.same(ws2, p, tw)))

def Fresh(+t: A.Sh, +k: Nat, +es: List<&2, A.El>, +b: Nat) -> Data:
  Sp.And(A.Sh.fine(t), Sp.And(Sp.Le(k, Nt.Flat.depth()), Sp.And({A.Els.len(es) == Nt.Flat.size(k) : Nat}, Sp.And(A.Els.marked(es, First(t, Nt.Flat.size(k), b)), A.Els.fine(A.Sh.r(t), es)))))

# the new block, after the writes qs in other words
def New(+t: A.Sh, +k: Nat, +es: List<&2, A.El>) -> A.Blk:
  A.Blk{t, k, es, Nil{}}

def new.fine(+t: A.Sh, +k: Nat, +es: List<&2, A.El>, +b: Nat, fresh: Fresh(t, k, es, b)) -> A.Blk.fine(New(t, k, es), b):
  (shf, (deep, (len, (marked, fine)))) = fresh
  ((shf, (deep, (len, K.le.of_zero(Nt.Flat.size(k))))), (marked, (fine, Unit{})))

def head.els(+t: A.Sh, +k: Nat, +es: List<&2, A.El>, +b: Nat, +ws: List<&2, Nt.Wd>, els: A.Els.in(A.Sh.r(t), es, ws, 2n+b), h: Headed(t, Nt.Flat.size(k), b, ws)) -> A.Blk.in(New(t, k, es), ws, b):
  (hb, (hn, hp)) = h
  (hb, (hn, (els, hp)))

def new.in(+t: A.Sh, +k: Nat, +es: List<&2, A.El>, +b: Nat, +ws: List<&2, Nt.Wd>, +qs: List<&2, Am.Put>, +fresh: Fresh(t, k, es, b), +els: A.Els.in(A.Sh.r(t), es, ws, 2n+b), +out: Am.Out(qs, b, Top(t, Nt.Flat.size(k), b))) ->
  A.Blk.in(New(t, k, es), Am.Puts(qs, Am.Puts(Head(t, Nt.Flat.size(k), b), ws)), b):
  (_, (_, (+len, (_, +fine)))) = fresh
  +n = Nt.Flat.size(k)
  +r = A.Sh.r(t)
  +p = First(t, n, b)
  Am.blk.out(New(t, k, es), qs, Am.Puts(Head(t, n, b), ws), b, new.fine(t, k, es, b, fresh), out,
    head.els(t, k, es, b, Am.Puts(Head(t, n, b), ws), Am.els.out(r, es, Head(t, n, b), ws, 2n+b, p, 2n+b, K.le.refl(2n+b), (%Equal.sym(Nat, A.Els.len(es), n, len) : Sp.Le(Nat.add(Nat.mul(_, 1n+r), 2n+b), p); K.le.refl(p)), head.out(t, n, b, 2n+b, p, Inr{(K.le.refl(2n+b), K.le.refl(p))}), fine, els), head.in(t, n, b, ws)))

# Its place in the directory
# --------------------------

# the block x is new in xs, at b
def Added(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +b: Nat, +x: A.Blk, +c: Nat, +xs: List<&2, A.Blk>) -> Data:
  Sp.And(A.Dir.in(xs, ws), Sp.And({A.Dir.end(xs) == A.Dir.end(ds) : Nat}, Sp.And(A.Dir.has(xs, b, x), Sp.And(A.Dir.has(xs, Nat.add(A.Blk.size(x), b), A.Gap{c}), A.Dir.after(ds, xs)))))

def added.up(+y: A.Blk, +rest: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +b: Nat, +x: A.Blk, +c: Nat, fine: A.Blk.fine(y, A.Dir.end(rest)), in: A.Blk.in(y, ws, A.Dir.end(rest)), h: Hp.Ex(List<&2, A.Blk>, xs => Added(rest, ws, b, x, c, xs))) -> Hp.Ex(List<&2, A.Blk>, xs => Added(Con{y, rest}, ws, b, x, c, xs)):
  (+xs, (d, (+e, (has, (gap, af))))) = h
  +e2 = Equal.sym(Nat, A.Dir.end(xs), A.Dir.end(rest), e)
  (Con{y, xs}, (((((%e2 : A.Blk.fine(y, _); fine), (%e2 : A.Blk.in(y, ws, _); in)), d), (Equal.cong(Nat, Nat, z => Nat.add(A.Blk.size(y), z), A.Dir.end(xs), A.Dir.end(rest), e), (Inr{has}, (Inr{gap},
    (Inr{(y, (Inl{(e, {==})}, Ad.blk.refl(y)))}, Ad.after.new(rest, y, xs, af))))))))

# LAW: a new block at the start of a gap leaves a smaller gap, and all other blocks stay
def gap.split(ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +ps: List<&2, Am.Put>, +top: Nat, +b: Nat, +x: A.Blk, +c: Nat, +n: Nat, +size: {2n+Nat.add(c, A.Blk.size(x)) == 2n+n : Nat}, +hi: Sp.Le(A.Dir.end(ds), top), +low: Am.Out(ps, 8n, b), +up: Am.Out(ps, 2n+Nat.add(n, b), top),
  fine: A.Blk.fine(x, b), new: A.Blk.in(x, Am.Puts(ps, ws), b), gap: A.Blk.in(A.Gap{c}, Am.Puts(ps, ws), Nat.add(A.Blk.size(x), b)), in: A.Dir.in(ds, ws), has: A.Dir.has(ds, b, A.Gap{n})) -> Hp.Ex(List<&2, A.Blk>, xs => Added(ds, Am.Puts(ps, ws), b, x, c, xs)):
  match ds in has:
    case Nil{} _ h:
      Empty.absurd(Hp.Ex(List<&2, A.Blk>, xs => Added(Nil{}, Am.Puts(ps, ws), b, x, c, xs)), h)
    case Con{+y, +rest} Tuple{_, more} Inl{Tuple{+e, g0}}:
      +g = {g0 : {y == A.Gap{n} : A.Blk}}
      +d = A.Dir.end(rest)
      +e2 = Equal.sym(Nat, d, b, e)
      +z = A.Blk.size(x)
      +ws2 = Am.Puts(ps, ws)
      (Con{A.Gap{c}, Con{x, rest}}, (((Unit{}, (%e2 : A.Blk.in(A.Gap{c}, ws2, Nat.add(z, _)); gap)), (((%e2 : A.Blk.fine(x, _); fine), (%e2 : A.Blk.in(x, ws2, _); new)), Am.dir.out(rest, ps, ws, (%e2 : Am.Out(ps, 8n, _); low), more))),
        ((%Equal.sym(A.Blk, y, A.Gap{n}, g) : {Nat.add(2n+c, Nat.add(z, d)) == Nat.add(A.Blk.size(_), d) : Nat}; %size : {Nat.add(2n+c, Nat.add(z, d)) == Nat.add(_, d) : Nat}; L.ring([c, z, d], L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, {==}, {==})),
          (Inr{Inl{(e, {==})}}, (Inl{(Equal.cong(Nat, Nat, q => Nat.add(z, q), d, b, e), {==})},
            (Inl{(%Equal.sym(A.Blk, y, A.Gap{n}, g) : {A.Blk.is_gap(_) == True{} : Bool}; {==})}, Ad.after.new(rest, A.Gap{c}, Con{x, rest}, Ad.after.new(rest, x, rest, Ad.after.refl(rest)))))))))
    case Con{+y, +rest} Tuple{Tuple{+f, i}, more} Inr{+h}:
      +d = A.Dir.end(rest)
      +far = {Ad.has.low(rest, b, A.Gap{n}, h) : Sp.Le(2n+Nat.add(n, b), d)}
      added.up(y, rest, Am.Puts(ps, ws), b, x, c, f, Am.blk.out(y, ps, ws, d, f, Am.out.less(ps, 2n+Nat.add(n, b), top, d, Nat.add(A.Blk.size(y), d), far, hi, up), i),
        gap.split(rest, ws, ps, top, b, x, c, n, size, K.le.trans(d, Nat.add(A.Blk.size(y), d), top, L.le.up(A.Blk.size(y), d), hi), low, up, fine, new, gap, more, h))

# The memory of arrays after the run
# ----------------------------------

# v: the words that arrays may still take
def High(+t: A.Sh, +n: Nat, +b: Nat, +v: Nat) -> List<&2, Am.Put>:
  [Am.Put{4n, Nt.Wd.num{v}}, Am.Put{0n, Nt.Wd.num{Top(t, n, b)}}]

def Low(+t: A.Sh, +n: Nat, +b: Nat, +v: Nat, +c: Nat) -> List<&2, Am.Put>:
  +e = Top(t, n, b)
  [Am.Put{4n, Nt.Wd.num{v}}, Am.Put{e, Nt.Wd.num{0n}}, Am.Put{1n+e, Nt.Wd.num{2n+c}}, Am.Put{2n, Nt.Wd.num{e}}]

def Sealed(+f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat, +qs: List<&2, Am.Put>) -> Nt.Wd:
  Nt.Wd.flat{Am.Puts(qs, Am.Puts(Head(t, n, b), Nt.Flat.ws(f))), Nt.Flat.pages(f)}

def out.app(+t: A.Sh, +n: Nat, +b: Nat, +qs: List<&2, Am.Put>, +lo: Nat, +hi: Nat, o: Am.Out(qs, lo, hi), h: Am.Out(Head(t, n, b), lo, hi)) -> Am.Out(Con{Am.Put{b, Nt.Wd.num{First(t, n, b)}}, Con{Am.Put{1n+b, Nt.Wd.num{n}}, Con{Am.Put{First(t, n, b), A.Sh.wd(t, b)}, qs}}}, lo, hi):
  (a, (c, (d, _))) = h
  (a, (c, (d, o)))

# all writes leave the words from lo to hi, which are below the block
def all.out(+t: A.Sh, +n: Nat, +b: Nat, +qs: List<&2, Am.Put>, +lo: Nat, +hi: Nat, +le: Sp.Le(hi, b), o: Am.Out(qs, lo, hi)) -> Am.Out(Con{Am.Put{b, Nt.Wd.num{First(t, n, b)}}, Con{Am.Put{1n+b, Nt.Wd.num{n}}, Con{Am.Put{First(t, n, b), A.Sh.wd(t, b)}, qs}}}, lo, hi):
  out.app(t, n, b, qs, lo, hi, o, head.out(t, n, b, lo, hi, Inl{le}))

def low.out(+t: A.Sh, +n: Nat, +b: Nat, +v: Nat, +c: Nat, +lo: Nat, +hi: Nat, +le: Sp.Le(hi, b), o4: Sp.Alt(Sp.Le(5n, lo), Sp.Le(hi, 4n)), o2: Sp.Alt(Sp.Le(3n, lo), Sp.Le(hi, 2n))) ->
  Am.Out(Con{Am.Put{b, Nt.Wd.num{First(t, n, b)}}, Con{Am.Put{1n+b, Nt.Wd.num{n}}, Con{Am.Put{First(t, n, b), A.Sh.wd(t, b)}, Low(t, n, b, v, c)}}}, lo, hi):
  +e = Top(t, n, b)
  +he = {K.le.trans(hi, b, e, le, L.le.up(Size(t, n), b)) : Sp.Le(hi, e)}
  all.out(t, n, b, Low(t, n, b, v, c), lo, hi, le, (o4, (Inr{he}, (Inr{K.le.trans(hi, e, 1n+e, he, L.le.up(1n, e))}, (o2, Unit{})))))

# no write is past the gap
def past.out(+t: A.Sh, +n: Nat, +b: Nat, +v: Nat, +c: Nat, +top: Nat, +low: Sp.Le(8n, b)) ->
  Am.Out(Con{Am.Put{b, Nt.Wd.num{First(t, n, b)}}, Con{Am.Put{1n+b, Nt.Wd.num{n}}, Con{Am.Put{First(t, n, b), A.Sh.wd(t, b)}, Low(t, n, b, v, c)}}}, 2n+Nat.add(Nat.add(c, Size(t, n)), b), top):
  +r = A.Sh.r(t)
  +x = Nat.mul(n, 1n+r)
  +y = Nat.mul(n, 2n+r)
  +g = {L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.P{L.P{L.C{4n}, L.V{3n}}, L.P{L.V{4n}, L.V{2n}}}}, L.V{1n}}} : L.E}
  +env = {[c, b, x, r, y] : List<&2, Nat>}
  (Inl{L.lin(env, L.P{L.C{1n}, L.V{1n}}, g, [], Unit{}, {==})}, (Inl{L.lin(env, L.P{L.C{2n}, L.V{1n}}, g, [], Unit{}, {==})}, (Inl{L.lin(env, L.P{L.C{1n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{1n}}}}, g, [], Unit{}, {==})},
    (Inl{L.lin(env, L.C{5n}, g, [L.F{L.C{8n}, L.V{1n}}], (low, Unit{}), {==})}, (Inl{L.lin(env, L.P{L.C{1n}, L.P{L.P{L.P{L.C{4n}, L.V{3n}}, L.P{L.V{4n}, L.V{2n}}}, L.V{1n}}}, g, [], Unit{}, {==})},
      (Inl{L.lin(env, L.P{L.C{2n}, L.P{L.P{L.P{L.C{4n}, L.V{3n}}, L.P{L.V{4n}, L.V{2n}}}, L.V{1n}}}, g, [], Unit{}, {==})}, (Inl{L.lin(env, L.C{3n}, g, [L.F{L.C{8n}, L.V{1n}}], (low, Unit{}), {==})}, Unit{})))))))

def is_nil(ds: List<&2, A.Blk>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# a directory with a block has its end in the word 0
def zero.word(ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +b: Nat, +x: A.Blk, has: A.Dir.has(ds, b, x), h: A.Ends.at(ds, ws)) -> A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)}):
  match ds has h:
    case +ds0 _ Inr{i}:
      i
    case Nil{} e Inl{_}:
      Empty.absurd(A.Is(ws, 0n, Nt.Wd.num{8n}), e)
    case Con{+y, +rest} _ Inl{Tuple{_, e}}:
      K.ft(A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(Con{y, rest})}), Equal.sym(Bool, False{}, True{}, Equal.cong(List<&2, A.Blk>, Bool, z => is_nil(z), Con{y, rest}, Nil{}, e)))

# LAW: the elements behind the directory are a block of it
def high.is(+t: A.Sh, +k: Nat, +es: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +f: Nt.Wd, +b: Nat, +v: Nat, +fv: {Nt.Nat.fits(v) == True{} : Bool}, +eb: {A.Dir.end(ds) == b : Nat}, +fresh: Fresh(t, k, es, b), +els: A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(f), 2n+b), +hi: Sp.Le(Top(t, Nt.Flat.size(k), b), A.Flat.end(f)), h: A.Flat.is(f, ds, max)) ->
  A.Flat.is(Sealed(f, t, Nt.Flat.size(k), b, High(t, Nt.Flat.size(k), b, v)), Con{New(t, k, es), ds}, max):
  (in, ((_, (g, (_, (n5, n6)))), (w1, (_, (one, le))))) = h
  +n = Nt.Flat.size(k)
  +ws = Nt.Flat.ws(f)
  +hs = Head(t, n, b)
  +ws1 = Am.Puts(hs, ws)
  +qs = High(t, n, b, v)
  +ps = {[Am.Put{b, Nt.Wd.num{First(t, n, b)}}, Am.Put{1n+b, Nt.Wd.num{n}}, Am.Put{First(t, n, b), A.Sh.wd(t, b)}, Am.Put{4n, Nt.Wd.num{v}}, Am.Put{0n, Nt.Wd.num{Top(t, n, b)}}] : List<&2, Am.Put>}
  +low = {(%eb : Sp.Le(8n, _); Am.end.low(ds)) : Sp.Le(8n, b)}
  +e2 = Equal.sym(Nat, A.Dir.end(ds), b, eb)
  +o1 = {all.out(t, n, b, qs, 1n, 2n, K.le.trans(2n, 8n, b, {==}, low), (Inr{{==}}, (Inl{{==}}, Unit{}))) : Am.Out(ps, 1n, 2n)}
  +o2 = {all.out(t, n, b, qs, 2n, 4n, K.le.trans(4n, 8n, b, {==}, low), (Inr{{==}}, (Inl{{==}}, Unit{}))) : Am.Out(ps, 2n, 4n)}
  +o5 = {all.out(t, n, b, qs, 5n, 8n, low, (Inl{{==}}, (Inl{{==}}, Unit{}))) : Am.Out(ps, 5n, 8n)}
  +o8 = {all.out(t, n, b, qs, 8n, b, K.le.refl(b), (Inl{{==}}, (Inl{{==}}, Unit{}))) : Am.Out(ps, 8n, b)}
  +x = New(t, k, es)
  ((((%e2 : A.Blk.fine(x, _); new.fine(t, k, es, b, fresh)), (%e2 : A.Blk.in(x, Am.Puts(qs, ws1), _); new.in(t, k, es, b, ws, qs, fresh, els, (Inl{K.le.trans(5n, 8n, b, {==}, low)}, (Inl{K.le.trans(1n, 8n, b, {==}, low)}, Unit{}))))), Am.dir.out(ds, ps, ws, (%e2 : Am.Out(ps, 8n, _); o8), in)),
    ((Inr{(%e2 : A.Is(Am.Puts(ps, ws), 0n, Nt.Wd.num{Nat.add(Size(t, n), _)}); Am.sets.same(Nt.Flat.sets(ws1, 4n, Nt.Wd.num{v}), 0n, Nt.Wd.num{Top(t, n, b)}))}, (Af.gap.stay(ds, Con{x, ds}, ws, ps, o2, +y => +m => z => Inr{z}, g),
      ((v, (Am.is.out([Am.Put{0n, Nt.Wd.num{Top(t, n, b)}}], Nt.Flat.sets(ws1, 4n, Nt.Wd.num{v}), 4n, 5n, 4n, Nt.Wd.num{v}, {==}, {==}, (Inl{{==}}, Unit{}), Am.sets.same(ws1, 4n, Nt.Wd.num{v})), fv)), (Af.num.stay(ws, ps, 5n, 8n, 5n, {==}, {==}, o5, n5), Af.num.stay(ws, ps, 5n, 8n, 6n, {==}, {==}, o5, n6))))),
    (Af.w.one(Nt.Flat.pages(f), A.Flat.end(f), ws, ps, o1, w1), ((%e2 : Sp.Le(Nat.add(Size(t, n), _), A.Flat.end(f)); hi), (one, le)))))

def low.of(+ds: List<&2, A.Blk>, +max: Nat, +ws2: List<&2, Nt.Wd>, +pages: Nat, +x: A.Blk, +b: Nat, +c: Nat, +e: Nat, +ez: {Nat.add(A.Blk.size(x), b) == e : Nat}, w0: A.Is(ws2, 0n, Nt.Wd.num{A.Dir.end(ds)}), w2: A.Is(ws2, 2n, Nt.Wd.num{e}), w3: A.Is(ws2, 3n, Nt.Wd.num{2n+Nat.add(c, e)}), nums: Sp.And(A.Num.at(ws2, 4n), Sp.And(A.Num.at(ws2, 5n), A.Num.at(ws2, 6n))),
  w1: Sp.Alt(Sp.And(A.Is(ws2, 1n, Nt.Wd.num{0n}), {pages == 1n : Nat}), A.Is(ws2, 1n, Nt.Wd.num{Nat.mul(pages, Nt.Page.words())})), top: Sp.Le(A.Dir.end(ds), Nat.mul(pages, Nt.Page.words())), one: Sp.Le(1n, pages), le: Sp.Le(pages, max), h: Hp.Ex(List<&2, A.Blk>, xs => Added(ds, ws2, b, x, c, xs))) ->
  Hp.Ex(List<&2, A.Blk>, xs => Sp.And(A.Flat.is(Nt.Wd.flat{ws2, pages}, xs, max), Sp.And(A.Dir.has(xs, b, x), A.Dir.after(ds, xs)))):
  (+xs, (d, (+ee, (hx, (hg, af))))) = h
  (xs, ((d, ((Inr{(%Equal.sym(Nat, A.Dir.end(xs), A.Dir.end(ds), ee) : A.Is(ws2, 0n, Nt.Wd.num{_}); w0)}, (Inr{(e, (c, ((%ez : A.Dir.has(xs, _, A.Gap{c}); hg), (w2, w3))))}, nums)),
      (w1, ((%Equal.sym(Nat, A.Dir.end(xs), A.Dir.end(ds), ee) : Sp.Le(_, Nat.mul(pages, Nt.Page.words())); top), (one, le))))), (hx, af)))

# LAW: the elements in a gap are a block of the directory, and the rest of the gap is a gap
def low.is(+t: A.Sh, +k: Nat, +es: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +f: Nt.Wd, +b: Nat, +v: Nat, +c: Nat, +fv: {Nt.Nat.fits(v) == True{} : Bool}, +has: A.Dir.has(ds, b, A.Gap{Nat.add(c, Size(t, Nt.Flat.size(k)))}), +i3: A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{2n+Nat.add(Nat.add(c, Size(t, Nt.Flat.size(k))), b)}),
  +fresh: Fresh(t, k, es, b), +els: A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(f), 2n+b), h: A.Flat.is(f, ds, max)) ->
  Hp.Ex(List<&2, A.Blk>, xs => Sp.And(A.Flat.is(Sealed(f, t, Nt.Flat.size(k), b, Low(t, Nt.Flat.size(k), b, v, c)), xs, max), Sp.And(A.Dir.has(xs, b, New(t, k, es)), A.Dir.after(ds, xs)))):
  (in, ((w0, (_, (_, (n5, n6)))), (w1, (+top, (one, le))))) = h
  +n = Nt.Flat.size(k)
  +m = Size(t, n)
  +e = Top(t, n, b)
  +ws = Nt.Flat.ws(f)
  +ws1 = Am.Puts(Head(t, n, b), ws)
  +qs = Low(t, n, b, v, c)
  +ps = {[Am.Put{b, Nt.Wd.num{First(t, n, b)}}, Am.Put{1n+b, Nt.Wd.num{n}}, Am.Put{First(t, n, b), A.Sh.wd(t, b)}, Am.Put{4n, Nt.Wd.num{v}}, Am.Put{e, Nt.Wd.num{0n}}, Am.Put{1n+e, Nt.Wd.num{2n+c}}, Am.Put{2n, Nt.Wd.num{e}}] : List<&2, Am.Put>}
  +low = {Af.has.from(ds, b, A.Gap{Nat.add(c, m)}, has) : Sp.Le(8n, b)}
  +be = {L.le.up(m, b) : Sp.Le(b, e)}
  +lowe = {K.le.trans(8n, b, e, low, be) : Sp.Le(8n, e)}
  +bs = {K.le.trans(b, e, 1n+e, be, L.le.up(1n, e)) : Sp.Le(b, 1n+e)}
  +o0 = {low.out(t, n, b, v, c, 0n, 1n, K.le.trans(1n, 8n, b, {==}, low), Inr{{==}}, Inr{{==}}) : Am.Out(ps, 0n, 1n)}
  +o1 = {low.out(t, n, b, v, c, 1n, 2n, K.le.trans(2n, 8n, b, {==}, low), Inr{{==}}, Inr{{==}}) : Am.Out(ps, 1n, 2n)}
  +o3 = {low.out(t, n, b, v, c, 3n, 4n, K.le.trans(4n, 8n, b, {==}, low), Inr{{==}}, Inl{{==}}) : Am.Out(ps, 3n, 4n)}
  +o5 = {low.out(t, n, b, v, c, 5n, 8n, low, Inl{{==}}, Inl{{==}}) : Am.Out(ps, 5n, 8n)}
  +o8 = {low.out(t, n, b, v, c, 8n, b, K.le.refl(b), Inl{{==}}, Inl{{==}}) : Am.Out(ps, 8n, b)}
  +x = New(t, k, es)
  +sum = {L.ring([c, m, b], L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, L.P{L.C{2n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}}, {==}, {==}) : {2n+Nat.add(Nat.add(c, m), b) == 2n+Nat.add(c, e) : Nat}}
  +up = {past.out(t, n, b, v, c, A.Flat.end(f), low) : Am.Out(ps, 2n+Nat.add(Nat.add(c, m), b), A.Flat.end(f))}
  +wa = Nt.Flat.sets(ws1, 4n, Nt.Wd.num{v})
  +wb = Nt.Flat.sets(wa, e, Nt.Wd.num{0n})
  +wc = Nt.Flat.sets(wb, 1n+e, Nt.Wd.num{2n+c})
  +e4 = {K.le.trans(5n, 8n, e, {==}, lowe) : Sp.Le(5n, e)}
  +nx = {new.in(t, k, es, b, ws, qs, fresh, els, (Inl{K.le.trans(5n, 8n, b, {==}, low)}, (Inr{K.le.refl(e)}, (Inr{L.le.up(1n, e)}, (Inl{K.le.trans(3n, 8n, b, {==}, low)}, Unit{}))))) : A.Blk.in(x, Am.Puts(ps, ws), b)}
  +ng = {(Am.is.out([Am.Put{1n+e, Nt.Wd.num{2n+c}}, Am.Put{2n, Nt.Wd.num{e}}], wb, e, 1n+e, e, Nt.Wd.num{0n}, K.le.refl(e), K.le.refl(1n+e), (Inr{K.le.refl(1n+e)}, (Inl{K.le.trans(3n, 8n, e, {==}, lowe)}, Unit{})), Am.sets.same(wa, e, Nt.Wd.num{0n})),
    Am.is.out([Am.Put{2n, Nt.Wd.num{e}}], wc, 1n+e, 2n+e, 1n+e, Nt.Wd.num{2n+c}, K.le.refl(1n+e), K.le.refl(2n+e), (Inl{K.le.trans(3n, 8n, 1n+e, {==}, K.le.trans(8n, e, 1n+e, lowe, L.le.up(1n, e)))}, Unit{}), Am.sets.same(wb, 1n+e, Nt.Wd.num{2n+c}))) : A.Blk.in(A.Gap{c}, Am.Puts(ps, ws), e)}
  low.of(ds, max, Am.Puts(ps, ws), Nt.Flat.pages(f), x, b, c, e, {==}, Am.is.out(ps, ws, 0n, 1n, 0n, Nt.Wd.num{A.Dir.end(ds)}, {==}, {==}, o0, zero.word(ds, ws, b, A.Gap{Nat.add(c, m)}, has, w0)), Am.sets.same(wc, 2n, Nt.Wd.num{e}),
    (%sum : A.Is(Am.Puts(ps, ws), 3n, Nt.Wd.num{_}); Am.is.out(ps, ws, 3n, 4n, 3n, Nt.Wd.num{2n+Nat.add(Nat.add(c, m), b)}, {==}, {==}, o3, i3)),
    ((v, (Am.is.out([Am.Put{e, Nt.Wd.num{0n}}, Am.Put{1n+e, Nt.Wd.num{2n+c}}, Am.Put{2n, Nt.Wd.num{e}}], wa, 4n, 5n, 4n, Nt.Wd.num{v}, {==}, {==}, (Inr{e4}, (Inr{K.le.trans(5n, e, 1n+e, e4, L.le.up(1n, e))}, (Inl{{==}}, Unit{}))), Am.sets.same(ws1, 4n, Nt.Wd.num{v})), fv)),
      (Af.num.stay(ws, ps, 5n, 8n, 5n, {==}, {==}, o5, n5), Af.num.stay(ws, ps, 5n, 8n, 6n, {==}, {==}, o5, n6))),
    Af.w.one(Nt.Flat.pages(f), A.Flat.end(f), ws, ps, o1, w1), top, one, le,
    gap.split(ds, ws, ps, A.Flat.end(f), b, x, c, Nat.add(c, m), {==}, top, o8, up, new.fine(t, k, es, b, fresh), nx, ng, in, has))

# The run
# -------

# b0: the block that the word of the shape names
def Seal.run(+k: Nat, +b: Nat, +n: Nat, +t: A.Sh, +b0: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.seal()}, [Nt.Wd.adr{b}, Nt.Wd.num{n}, A.Sh.wd(t, b0)], s, fs)

def Seal.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.seal()}) == Some{Rt.Fun.array.seal()} : Maybe<&2, Nt.Fun>}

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


# the code after the count of the words that arrays may still take
def Seal.top() -> Nt.Exp:
  Rt.Add(Rt.Num(Rt.L(0n)), Rt.Block.size(Rt.Shape.width(Rt.L(2n)), Rt.L(1n)))

def Seal.ret() -> Nt.Ins:
  Nt.Ins.ret{Nt.Exp.op{Nt.Op.arr{}, Rt.L(3n), Rt.L(1n)}}

def Seal.tail() -> Nt.Ins:
  Rt.Get(Rt.A(0n), Rt.Lt(Rt.L(0n), Rt.Adr(0n, Rt.L(5n)),
    Rt.Get(Rt.A(3n), Rt.Put(Rt.Adr(0n, Seal.top()), Rt.N(0n), Rt.Put(Rt.Adr(1n, Seal.top()), Nt.Exp.op{Nt.Op.sub{}, Rt.L(6n), Seal.top()}, Rt.Put(Rt.A(2n), Seal.top(), Seal.ret())))), Rt.Put(Rt.A(0n), Seal.top(), Seal.ret())))

def Seal.ls(+t: A.Sh, +k: Nat, +b: Nat, +b0: Nat, +a: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{b}, Nt.Wd.num{Nt.Flat.size(k)}, A.Sh.wd(t, b0), Nt.Wd.adr{First(t, Nt.Flat.size(k), b)}, Nt.Wd.num{a}]

def Seal.f1(+f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat) -> Nt.Wd:
  Ao.Wrote(f, b, Nt.Wd.num{First(t, n, b)})

def Seal.f2(+f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat) -> Nt.Wd:
  Ao.Wrote(Seal.f1(f, t, n, b), 1n+b, Nt.Wd.num{n})

def Seal.f3(+f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat) -> Nt.Wd:
  Ao.Wrote(Seal.f2(f, t, n, b), First(t, n, b), A.Sh.wd(t, b))

def Seal.f4(+f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat, +v: Nat) -> Nt.Wd:
  Ao.Wrote(Seal.f3(f, t, n, b), 4n, Nt.Wd.num{v})

def Seal.s4(+s: Nt.State, +f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat, +v: Nat) -> Nt.State:
  Ao.With(Ao.With(Ao.With(Ao.With(s, Seal.f1(f, t, n, b)), Seal.f2(f, t, n, b)), Seal.f3(f, t, n, b)), Seal.f4(f, t, n, b, v))

# the words of the block and its end, when r is the width of the shape
def Top.exp(+r: Maybe<&2, Nt.Wd>, +k: Nat, +b: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{b}, Nt.Wd.adr{0n}), Size.exp(r, Some{Nt.Wd.num{Nt.Flat.size(k)}}))

# a less the words of the block, or 0
def Left.exp(+e: Maybe<&2, Nt.Wd>, +a: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, e, Some{Nt.Wd.num{a}}), Nt.Exp.op.run(Nt.Op.sub{}, Some{Nt.Wd.num{a}}, e), Some{Nt.Wd.num{0n}})

def left.of(+z: Nat, +a: Nat, +fa: {Nt.Nat.fits(a) == True{} : Bool}, h: Sp.Alt(Sp.Le(a, z), Sp.Le(1n+z, a))) -> Hp.Ex(Nat, v => Sp.And({Nt.Nat.fits(v) == True{} : Bool}, {Left.exp(Some{Nt.Wd.num{z}}, a) == Some{Nt.Wd.num{v}} : Maybe<&2, Nt.Wd>})):
  match h:
    case Inl{+l}:
      (0n, ({==}, (%Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{z}, Nt.Wd.num{a}), Some{False{}}, O.less.no(z, a, l)) : {Nt.Exp.if.run(_, Nt.Exp.op.run(Nt.Op.sub{}, Some{Nt.Wd.num{a}}, Some{Nt.Wd.num{z}}), Some{Nt.Wd.num{0n}}) == Some{Nt.Wd.num{0n}} : Maybe<&2, Nt.Wd>}; {==})))
    case Inr{+l}:
      +v = Nat.sub(a, z)
      +fv = {fits.less(v, a, St.sub.le(a, z), fa) : {Nt.Nat.fits(v) == True{} : Bool}}
      (v, (fv, (%Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{z}, Nt.Wd.num{a}), Some{True{}}, O.less.yes(z, a, l)) : {Nt.Exp.if.run(_, Nt.Exp.op.run(Nt.Op.sub{}, Some{Nt.Wd.num{a}}, Some{Nt.Wd.num{z}}), Some{Nt.Wd.num{0n}}) == Some{Nt.Wd.num{v}} : Maybe<&2, Nt.Wd>};
        O.sub(a, z, K.le.trans(z, 1n+z, a, L.le.up(1n, z), l), fv))))

def seal.start(s: Nt.State, +q: Nat, +t: A.Sh, +b0: Nat, +k: Nat, +b: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Seal.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +hi: Sp.Le(Top(t, Nt.Flat.size(k), b), A.Flat.end(f)), +low: Sp.Le(8n, b),
  +a: Nat, +v: Nat, +i4: A.Is(Nt.Flat.ws(f), 4n, Nt.Wd.num{a}), +ev: {Left.exp(Some{Nt.Wd.num{Size(t, Nt.Flat.size(k))}}, a) == Some{Nt.Wd.num{v}} : Maybe<&2, Nt.Wd>}, +o: Nt.Res,
  h: @+r: Maybe<&2, Nt.Wd> -> {Top.exp(r, k, b) == Some{Nt.Wd.num{Top(t, Nt.Flat.size(k), b)}} : Maybe<&2, Nt.Wd>} -> {r == Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, A.Sh.wd(t, b0)) : Maybe<&2, Nt.Wd>} -> D.Does(Seal.tail(), q, Seal.ls(t, k, b, b0, a), Seal.s4(s, f, t, Nt.Flat.size(k), b, v), fs, o)) -> {Seal.run(1n+q, b, Nt.Flat.size(k), t, b0, s, fs) == o : Nt.Res}:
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
      +f4 = Seal.f4(f, t, n, b, v)
      +s1 = Ao.With(s0, f1)
      +s2 = Ao.With(s1, f2)
      +s3 = Ao.With(s2, f3)
      +s4 = Ao.With(s3, f4)
      +z = Top(t, n, b)
      +hz = {hi : Sp.Le(Nat.add(Nat.add(4n+r, Nat.add(y, x)), b), end)}
      +wb = {Nt.Wd.adr{b} : Nt.Wd}
      +wn = {Nt.Wd.num{n} : Nt.Wd}
      +t0 = A.Sh.wd(t, b0)
      +inb = {L.lin([b, end, r, x, y], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}) : Sp.Le(2n+b, end)}
      +ltb = {L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (inb, Unit{}), {==}) : Sp.Le(1n+b, end)}
      +inp = {L.lin([b, end, r, x, y], L.P{L.C{1n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==}) : Sp.Le(1n+p, end)}
      +in4 = {K.le.trans(5n, 8n, end, {==}, K.le.trans(8n, b, end, low, K.le.trans(b, 1n+b, end, L.le.up(1n, b), ltb))) : Sp.Le(5n, end)}
      +fp = {Ft.below(p, end, c, K.le.trans(p, 1n+p, end, L.le.up(1n, p), inp)) : {Nt.Nat.fits(p) == True{} : Bool}}
      +fb = {Ft.below(b, end, c, K.le.trans(b, 1n+b, end, L.le.up(1n, b), ltb)) : {Nt.Nat.fits(b) == True{} : Bool}}
      +fr = {Ft.below(r, end, c, L.lin([b, end, r, x, y], L.V{2n}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})) : {Nt.Nat.fits(r) == True{} : Bool}}
      +er = Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, t0)
      +hr = {Ag.sh.size(t, b0, fr) : {er == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>}}
      +sz = {K.le.trans(Size(t, n), z, end, K.le.add(Size(t, n), b), hi) : Sp.Le(Size(t, n), end)}
      +es = {size.exp(er, Some{wn}, r, n, hr, {==}, Ft.below(Size(t, n), end, c, sz)) : {Size.exp(er, Some{wn}) == Some{Nt.Wd.num{Size(t, n)}} : Maybe<&2, Nt.Wd>}}
      D.fun.run(Rt.Fun.array.seal(), q, [wb, wn, t0], s0, fs, o, found, {==},
        (Nt.Wd.adr{p}, (Ag.place.exp(Some{wb}, er, Some{wn}, r, b, n, {==}, hr, {==}, end, c, L.lin([b, end, r, x, y], L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})),
          (Nt.Wd.num{p}, (s1, (Ao.num.adr(p, fp), (Ao.store(s0, f, Some{wb}, b, Nt.Wd.num{p}, hf, {==}, ltb),
            (wn, (s2, ({==}, (Ao.store(s1, f1, Nt.Op.run(Nt.Op.plus{}, wb, Nt.Wd.num{1n}), 1n+b, wn, Ao.flat.with(s0, f1), Ao.plus(b, 1n, 1n+b, {==}, Ft.below(1n+b, end, c, ltb)), inb),
              (A.Sh.wd(t, b), (s3, (move.exp(t, b0, b, Ft.eight(b, end, c, ltb)), (Ao.store(s2, f2, Some{Nt.Wd.adr{p}}, p, A.Sh.wd(t, b), Ao.flat.with(s1, f2), {==}, inp),
                (Nt.Wd.num{a}, (Ao.fetch(s3, f3, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{a}, Ao.flat.with(s2, f3), {==}, in4, Am.is.out(Head(t, n, b), Nt.Flat.ws(f), 4n, 5n, 4n, Nt.Wd.num{a}, {==}, {==}, head.out(t, n, b, 4n, 5n, Inl{K.le.trans(5n, 8n, b, {==}, low)}), i4)),
                  (Nt.Wd.num{v}, (s4, ((%Equal.sym(Maybe<&2, Nt.Wd>, Size.exp(er, Some{wn}), Some{Nt.Wd.num{Size(t, n)}}, es) : {Left.exp(_, a) == Some{Nt.Wd.num{v}} : Maybe<&2, Nt.Wd>}; ev), (Ao.store(s3, f3, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{v}, Ao.flat.with(s2, f3), {==}, in4),
                    h(er, Ao.op.at(Nt.Op.add{}, Nt.Op.run(Nt.Op.span{}, wb, Nt.Wd.adr{0n}), Size.exp(er, Some{wn}), Nt.Wd.num{b}, Nt.Wd.num{Size(t, n)}, Some{Nt.Wd.num{z}}, Ao.num.adr(b, fb), es, Ao.add(b, Size(t, n), z, {==}, Ft.below(z, end, c, hi))), {==}))))))))))))))))))))))

def step.moves(+s: Nt.State, +t: Nt.State, +f: Nt.Wd, mv: As.Moves(s, t)) -> As.Moves(s, Ao.With(t, f)):
  As.moves.trans(s, t, Ao.With(t, f), mv, As.moves.with(t, f))

def s4.moves(+s: Nt.State, +f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat, +v: Nat) -> As.Moves(s, Seal.s4(s, f, t, n, b, v)):
  +s1 = Ao.With(s, Seal.f1(f, t, n, b))
  +s2 = Ao.With(s1, Seal.f2(f, t, n, b))
  +s3 = Ao.With(s2, Seal.f3(f, t, n, b))
  step.moves(s, s3, Seal.f4(f, t, n, b, v), step.moves(s, s2, Seal.f3(f, t, n, b), step.moves(s, s1, Seal.f2(f, t, n, b), As.moves.with(s, Seal.f1(f, t, n, b)))))

def High.end(+s: Nt.State, +f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat, +v: Nat) -> Nt.State:
  Ao.With(Seal.s4(s, f, t, n, b, v), Ao.Wrote(Seal.f4(f, t, n, b, v), 0n, Nt.Wd.num{Top(t, n, b)}))

# the block is behind the directory
def tail.high(s4: Nt.State, +f4: Nt.Wd, +q: Nat, +t: A.Sh, +k: Nat, +b: Nat, +b0: Nat, +a: Nat, +fs: List<&2, Nt.Fun>, +w: Nat, +r: Maybe<&2, Nt.Wd>, +hf: {Nt.State.flat(s4) == f4 : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f4)), +deep: Sp.Le(k, Nt.Flat.depth()), +some: Sp.Le(1n, A.Flat.end(f4)),
  +inw: Sp.Le(w, A.Flat.end(f4)), +wb: Sp.Le(w, b), +inp: Sp.Le(1n+First(t, Nt.Flat.size(k), b), A.Flat.end(f4)), +i0: A.Is(Nt.Flat.ws(f4), 0n, Nt.Wd.num{w}), +et: {Top.exp(r, k, b) == Some{Nt.Wd.num{Top(t, Nt.Flat.size(k), b)}} : Maybe<&2, Nt.Wd>}, +er: {r == Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, A.Sh.wd(t, b0)) : Maybe<&2, Nt.Wd>}) ->
  D.Does(Seal.tail(), q, Seal.ls(t, k, b, b0, a), s4, fs, Nt.Res.ret{Nt.Wd.arr{First(t, Nt.Flat.size(k), b), 0n, k}, Ao.With(s4, Ao.Wrote(f4, 0n, Nt.Wd.num{Top(t, Nt.Flat.size(k), b)}))}):
  match s4:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +p = First(t, Nt.Flat.size(k), b)
      +z = {Nt.Wd.num{Top(t, Nt.Flat.size(k), b)} : Nt.Wd}
      +et2 = {(%er : {Top.exp(_, k, b) == Some{z} : Maybe<&2, Nt.Wd>}; et) : {Top.exp(Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, A.Sh.wd(t, b0)), k, b) == Some{z} : Maybe<&2, Nt.Wd>}}
      (Nt.Wd.num{w}, (Ao.fetch(s0, f4, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{w}, hf, {==}, some, i0),
        Inr{(Al.before(b, w, False{}, f4, c, inw, O.lt.no(b, w, wb)), (z, (Ao.With(s0, Ao.Wrote(f4, 0n, z)), (et2, (Ao.store(s0, f4, Some{Nt.Wd.adr{0n}}, 0n, z, hf, {==}, some),
          (Nt.Wd.arr{p, 0n, k}, (An.whole(p, k, deep, Ft.eight(p, A.Flat.end(f4), c, inp)), {==})))))))}))

def Low.f0(+f4: Nt.Wd, +e: Nat) -> Nt.Wd:
  Ao.Wrote(f4, e, Nt.Wd.num{0n})

def Low.f1(+f4: Nt.Wd, +e: Nat, +c: Nat) -> Nt.Wd:
  Ao.Wrote(Low.f0(f4, e), 1n+e, Nt.Wd.num{2n+c})

def Low.f2(+f4: Nt.Wd, +e: Nat, +c: Nat) -> Nt.Wd:
  Ao.Wrote(Low.f1(f4, e, c), 2n, Nt.Wd.num{e})

def Low.s(+s4: Nt.State, +f4: Nt.Wd, +e: Nat, +c: Nat) -> Nt.State:
  Ao.With(Ao.With(Ao.With(s4, Low.f0(f4, e)), Low.f1(f4, e, c)), Low.f2(f4, e, c))

# the block is in a gap, and c words more stay free
def tail.low(s4: Nt.State, +f4: Nt.Wd, +q: Nat, +t: A.Sh, +k: Nat, +b: Nat, +b0: Nat, +a: Nat, +fs: List<&2, Nt.Fun>, +w: Nat, +g: Nat, +c: Nat, +r: Maybe<&2, Nt.Wd>, +hf: {Nt.State.flat(s4) == f4 : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f4)), +deep: Sp.Le(k, Nt.Flat.depth()), +some: Sp.Le(8n, A.Flat.end(f4)),
  +inw: Sp.Le(w, A.Flat.end(f4)), +wb: Sp.Le(1n+b, w), +inp: Sp.Le(1n+First(t, Nt.Flat.size(k), b), A.Flat.end(f4)), +ge: {Nat.add(Top(t, Nt.Flat.size(k), b), 2n+c) == g : Nat}, +ing: Sp.Le(g, A.Flat.end(f4)), +i0: A.Is(Nt.Flat.ws(f4), 0n, Nt.Wd.num{w}), +i3: A.Is(Nt.Flat.ws(f4), 3n, Nt.Wd.num{g}),
  +et: {Top.exp(r, k, b) == Some{Nt.Wd.num{Top(t, Nt.Flat.size(k), b)}} : Maybe<&2, Nt.Wd>}, +er: {r == Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, A.Sh.wd(t, b0)) : Maybe<&2, Nt.Wd>}) ->
  D.Does(Seal.tail(), q, Seal.ls(t, k, b, b0, a), s4, fs, Nt.Res.ret{Nt.Wd.arr{First(t, Nt.Flat.size(k), b), 0n, k}, Low.s(s4, f4, Top(t, Nt.Flat.size(k), b), c)}):
  match s4:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +p = First(t, Nt.Flat.size(k), b)
      +e = Top(t, Nt.Flat.size(k), b)
      +end = A.Flat.end(f4)
      +z = {Nt.Wd.num{e} : Nt.Wd}
      +x = {Top.exp(Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, A.Sh.wd(t, b0)), k, b) : Maybe<&2, Nt.Wd>}
      +et2 = {(%er : {Top.exp(_, k, b) == Some{z} : Maybe<&2, Nt.Wd>}; et) : {x == Some{z} : Maybe<&2, Nt.Wd>}}
      +le = {L.le.eq(Nat.add(e, 2n+c), g, ge) : Sp.Le(Nat.add(e, 2n+c), g)}
      +in1 = {L.lin([e, c, g, end], L.P{L.C{2n}, L.V{0n}}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (le, (ing, Unit{})), {==}) : Sp.Le(2n+e, end)}
      +in0 = {K.le.trans(1n+e, 2n+e, end, L.le.up(1n, 1n+e), in1) : Sp.Le(1n+e, end)}
      +fc = {Ft.below(2n+c, end, cap, L.lin([e, c, g, end], L.P{L.C{2n}, L.V{1n}}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (le, (ing, Unit{})), {==})) : {Nt.Nat.fits(2n+c) == True{} : Bool}}
      +f0 = Low.f0(f4, e)
      +f1 = Low.f1(f4, e, c)
      +f2 = Low.f2(f4, e, c)
      +s1 = Ao.With(s0, f0)
      +s2 = Ao.With(s1, f1)
      (Nt.Wd.num{w}, (Ao.fetch(s0, f4, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{w}, hf, {==}, K.le.trans(1n, 8n, end, {==}, some), i0),
        Inl{(Al.before(b, w, True{}, f4, cap, inw, O.lt.yes(b, w, wb)), (Nt.Wd.num{g}, (Ao.fetch(s0, f4, Some{Nt.Wd.adr{3n}}, 3n, Nt.Wd.num{g}, hf, {==}, K.le.trans(4n, 8n, end, {==}, some), i3),
          (Nt.Wd.num{0n}, (s1, ({==}, (Ao.store(s0, f4, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, x), e, Nt.Wd.num{0n}, hf, Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, x, Nt.Wd.adr{0n}, z, Some{Nt.Wd.adr{e}}, {==}, et2, Ao.plus(0n, e, e, K.add.zero(e), Ft.below(e, end, cap, K.le.trans(e, 1n+e, end, L.le.up(1n, e), in0)))), in0),
            (Nt.Wd.num{2n+c}, (s2, (Ao.op.at(Nt.Op.sub{}, Some{Nt.Wd.num{g}}, x, Nt.Wd.num{g}, z, Some{Nt.Wd.num{2n+c}}, {==}, et2, (%ge : {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{_}, z) == Some{Nt.Wd.num{2n+c}} : Maybe<&2, Nt.Wd>}; Gc.less(e, 2n+c, fc))),
              (Ao.store(s1, f0, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{1n}}, x), 1n+e, Nt.Wd.num{2n+c}, Ao.flat.with(s0, f0), Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{1n}}, x, Nt.Wd.adr{1n}, z, Some{Nt.Wd.adr{1n+e}}, {==}, et2, Ao.plus(1n, e, 1n+e, L.ring([e], L.P{L.V{0n}, L.C{1n}}, L.P{L.C{1n}, L.V{0n}}, {==}, {==}), Ft.below(1n+e, end, cap, in0))), in1),
                (z, (Ao.With(s2, f2), (et2, (Ao.store(s2, f1, Some{Nt.Wd.adr{2n}}, 2n, z, Ao.flat.with(s1, f1), {==}, K.le.trans(3n, 8n, end, {==}, some)),
                  (Nt.Wd.arr{p, 0n, k}, (An.whole(p, k, deep, Ft.eight(p, end, cap, inp)), {==})))))))))))))))))}))

# The new array
# -------------

# the run r gives the block x at b, whose first version is at p
def Done(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +p: Nat, +k: Nat, +b: Nat, +x: A.Blk) -> Data:
  Hp.Ex(Nt.State, u => Hp.Ex(List<&2, A.Blk>, xs => Sp.And({r == Nt.Res.ret{Nt.Wd.arr{p, 0n, k}, u} : Nt.Res}, Sp.And(As.Moves(s, u), Sp.And(A.Flat.is(Nt.State.flat(u), xs, max), Sp.And(A.Dir.has(xs, b, x), A.Dir.after(ds, xs)))))))

def done.of(+ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +r: Nt.Res, +p: Nat, +k: Nat, +b: Nat, +x: A.Blk, +u: Nt.State, +f: Nt.Wd, e: {r == Nt.Res.ret{Nt.Wd.arr{p, 0n, k}, u} : Nt.Res}, mv: As.Moves(s, u), hu: {Nt.State.flat(u) == f : Nt.Wd},
  h: Hp.Ex(List<&2, A.Blk>, xs => Sp.And(A.Flat.is(f, xs, max), Sp.And(A.Dir.has(xs, b, x), A.Dir.after(ds, xs))))) -> Done(ds, max, s, r, p, k, b, x):
  (+xs, (is0, more)) = h
  (u, (xs, (e, (mv, ((%Equal.sym(Nt.Wd, Nt.State.flat(u), f, hu) : A.Flat.is(_, xs, max); is0), more)))))

# the number in the word 0
def ends.num(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, h: A.Ends.at(ds, ws)) -> Hp.Ex(Nat, w => Sp.And(A.Is(ws, 0n, Nt.Wd.num{w}), Sp.Le(w, A.Dir.end(ds)))):
  match h:
    case Inl{Tuple{i, _}}:
      (0n, (i, K.le.of_zero(A.Dir.end(ds))))
    case Inr{i}:
      (A.Dir.end(ds), (i, K.le.refl(A.Dir.end(ds))))

def first.in(+t: A.Sh, +n: Nat, +b: Nat, +end: Nat, +hi: Sp.Le(Top(t, n, b), end)) -> Sp.Le(1n+First(t, n, b), end):
  +r = A.Sh.r(t)
  +x = Nat.mul(n, 1n+r)
  +y = Nat.mul(n, 2n+r)
  +hz = {hi : Sp.Le(Nat.add(Nat.add(4n+r, Nat.add(y, x)), b), end)}
  L.lin([b, end, r, x, y], L.P{L.C{1n}, L.P{L.V{3n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}}, L.V{0n}}, L.V{1n}}], (hz, Unit{}), {==})

def f4.end(+f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat, +v: Nat) -> {A.Flat.end(f) == A.Flat.end(Seal.f4(f, t, n, b, v)) : Nat}:
  {==}

def f4.cap(+f: Nt.Wd, +t: A.Sh, +n: Nat, +b: Nat, +v: Nat, h: Ft.Cap(Sp.Pages.most(), A.Flat.end(f))) -> Ft.Cap(Sp.Pages.most(), A.Flat.end(Seal.f4(f, t, n, b, v))):
  %f4.end(f, t, n, b, v) : Ft.Cap(Sp.Pages.most(), _)
  h

def seal.high(+q: Nat, +t: A.Sh, +b0: Nat, +k: Nat, +es: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +b: Nat, +fs: List<&2, Nt.Fun>, +found: Seal.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +flat: A.Flat.is(f, ds, max), +fresh: Fresh(t, k, es, b), +deep: Sp.Le(k, Nt.Flat.depth()), +els: A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(f), 2n+b), +hi: Sp.Le(Top(t, Nt.Flat.size(k), b), A.Flat.end(f)), +low: Sp.Le(8n, b), +eb: {A.Dir.end(ds) == b : Nat},
  +a: Nat, +i4: A.Is(Nt.Flat.ws(f), 4n, Nt.Wd.num{a}), w0: Hp.Ex(Nat, w => Sp.And(A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{w}), Sp.Le(w, A.Dir.end(ds)))),
  l: Hp.Ex(Nat, v => Sp.And({Nt.Nat.fits(v) == True{} : Bool}, {Left.exp(Some{Nt.Wd.num{Size(t, Nt.Flat.size(k))}}, a) == Some{Nt.Wd.num{v}} : Maybe<&2, Nt.Wd>}))) ->
  Done(ds, max, s, Seal.run(1n+q, b, Nt.Flat.size(k), t, b0, s, fs), First(t, Nt.Flat.size(k), b), k, b, New(t, k, es)):
  (+w, (+i0, +wl)) = w0
  (+v, (+fv, +ev)) = l
  +n = Nt.Flat.size(k)
  +ws = Nt.Flat.ws(f)
  +end = A.Flat.end(f)
  +p = First(t, n, b)
  +s4 = Seal.s4(s, f, t, n, b, v)
  +f4 = Seal.f4(f, t, n, b, v)
  +s3 = {Ao.With(Ao.With(Ao.With(s, Seal.f1(f, t, n, b)), Seal.f2(f, t, n, b)), Seal.f3(f, t, n, b)) : Nt.State}
  +f5 = Ao.Wrote(f4, 0n, Nt.Wd.num{Top(t, n, b)})
  +u = {Ao.With(s4, f5) : Nt.State}
  +bt = {K.le.trans(b, Top(t, n, b), end, L.le.up(Size(t, n), b), hi) : Sp.Le(b, end)}
  +wb = {K.le.trans(w, A.Dir.end(ds), b, wl, L.le.eq(A.Dir.end(ds), b, eb)) : Sp.Le(w, b)}
  done.of(ds, max, s, Seal.run(1n+q, b, n, t, b0, s, fs), p, k, b, New(t, k, es), u, f5,
    seal.start(s, q, t, b0, k, b, f, fs, found, hf, c, hi, low, a, v, i4, ev, Nt.Res.ret{Nt.Wd.arr{p, 0n, k}, u}, +r => +et => +er =>
      tail.high(s4, f4, q, t, k, b, b0, a, fs, w, r, Ao.flat.with(s3, f4), f4.cap(f, t, n, b, v, c), deep, K.le.trans(1n, 8n, end, {==}, K.le.trans(8n, b, end, low, bt)), K.le.trans(w, b, end, wb, bt), wb, first.in(t, n, b, end, hi),
        Am.is.out(Con{Am.Put{b, Nt.Wd.num{First(t, n, b)}}, Con{Am.Put{1n+b, Nt.Wd.num{n}}, Con{Am.Put{First(t, n, b), A.Sh.wd(t, b)}, [Am.Put{4n, Nt.Wd.num{v}}]}}}, ws, 0n, 1n, 0n, Nt.Wd.num{w}, {==}, {==}, all.out(t, n, b, [Am.Put{4n, Nt.Wd.num{v}}], 0n, 1n, K.le.trans(1n, 8n, b, {==}, low), (Inr{{==}}, Unit{})), i0), et, er)),
    step.moves(s, s4, f5, s4.moves(s, f, t, n, b, v)), Ao.flat.with(s4, f5),
    (Con{New(t, k, es), ds}, (high.is(t, k, es, ds, max, f, b, v, fv, eb, fresh, els, hi, flat), (Inl{(eb, {==})}, Ad.after.new(ds, New(t, k, es), ds, Ad.after.refl(ds))))))

def seal.low(+q: Nat, +t: A.Sh, +b0: Nat, +k: Nat, +es: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +b: Nat, +c: Nat, +fs: List<&2, Nt.Fun>, +found: Seal.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +flat: A.Flat.is(f, ds, max), +fresh: Fresh(t, k, es, b), +deep: Sp.Le(k, Nt.Flat.depth()), +els: A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(f), 2n+b), +low: Sp.Le(8n, b), +has: A.Dir.has(ds, b, A.Gap{Nat.add(c, Size(t, Nt.Flat.size(k)))}),
  +i3: A.Is(Nt.Flat.ws(f), 3n, Nt.Wd.num{2n+Nat.add(Nat.add(c, Size(t, Nt.Flat.size(k))), b)}), +top: Sp.Le(A.Dir.end(ds), A.Flat.end(f)), +i0: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{A.Dir.end(ds)}),
  +a: Nat, +i4: A.Is(Nt.Flat.ws(f), 4n, Nt.Wd.num{a}), l: Hp.Ex(Nat, v => Sp.And({Nt.Nat.fits(v) == True{} : Bool}, {Left.exp(Some{Nt.Wd.num{Size(t, Nt.Flat.size(k))}}, a) == Some{Nt.Wd.num{v}} : Maybe<&2, Nt.Wd>}))) ->
  Done(ds, max, s, Seal.run(1n+q, b, Nt.Flat.size(k), t, b0, s, fs), First(t, Nt.Flat.size(k), b), k, b, New(t, k, es)):
  (+v, (+fv, +ev)) = l
  +n = Nt.Flat.size(k)
  +m = Size(t, n)
  +w = A.Dir.end(ds)
  +ws = Nt.Flat.ws(f)
  +end = A.Flat.end(f)
  +p = First(t, n, b)
  +e = Top(t, n, b)
  +g = {2n+Nat.add(Nat.add(c, m), b) : Nat}
  +s4 = Seal.s4(s, f, t, n, b, v)
  +f4 = Seal.f4(f, t, n, b, v)
  +s3 = {Ao.With(Ao.With(Ao.With(s, Seal.f1(f, t, n, b)), Seal.f2(f, t, n, b)), Seal.f3(f, t, n, b)) : Nt.State}
  +u = Low.s(s4, f4, e, c)
  +g0 = Low.f0(f4, e)
  +g1 = Low.f1(f4, e, c)
  +g2 = Low.f2(f4, e, c)
  +gw = {Ad.has.low(ds, b, A.Gap{Nat.add(c, m)}, has) : Sp.Le(g, w)}
  +gn = {K.le.trans(g, w, end, gw, top) : Sp.Le(g, end)}
  +eg = {L.lin([c, m, b], L.P{L.V{1n}, L.V{2n}}, L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, [], Unit{}, {==}) : Sp.Le(e, g)}
  +hi = {K.le.trans(e, g, end, eg, gn) : Sp.Le(e, end)}
  +bw = {K.le.trans(1n+b, g, w, L.lin([c, m, b], L.P{L.C{1n}, L.V{2n}}, L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, [], Unit{}, {==}), gw) : Sp.Le(1n+b, w)}
  +ps = {Con{Am.Put{b, Nt.Wd.num{First(t, n, b)}}, Con{Am.Put{1n+b, Nt.Wd.num{n}}, Con{Am.Put{First(t, n, b), A.Sh.wd(t, b)}, [Am.Put{4n, Nt.Wd.num{v}}]}}} : List<&2, Am.Put>}
  done.of(ds, max, s, Seal.run(1n+q, b, n, t, b0, s, fs), p, k, b, New(t, k, es), u, g2,
    seal.start(s, q, t, b0, k, b, f, fs, found, hf, cap, hi, low, a, v, i4, ev, Nt.Res.ret{Nt.Wd.arr{p, 0n, k}, u}, +r => +et => +er =>
      tail.low(s4, f4, q, t, k, b, b0, a, fs, w, g, c, r, Ao.flat.with(s3, f4), f4.cap(f, t, n, b, v, cap), deep, K.le.trans(8n, w, end, Am.end.low(ds), top), top, bw, first.in(t, n, b, end, hi), L.ring([c, m, b], L.P{L.P{L.V{1n}, L.V{2n}}, L.P{L.C{2n}, L.V{0n}}}, L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, {==}, {==}), gn,
        Am.is.out(ps, ws, 0n, 1n, 0n, Nt.Wd.num{w}, {==}, {==}, all.out(t, n, b, [Am.Put{4n, Nt.Wd.num{v}}], 0n, 1n, K.le.trans(1n, 8n, b, {==}, low), (Inr{{==}}, Unit{})), i0),
        Am.is.out(ps, ws, 3n, 4n, 3n, Nt.Wd.num{g}, {==}, {==}, all.out(t, n, b, [Am.Put{4n, Nt.Wd.num{v}}], 3n, 4n, K.le.trans(4n, 8n, b, {==}, low), (Inr{{==}}, Unit{})), i3), et, er)),
    step.moves(s, Ao.With(Ao.With(s4, g0), g1), g2, step.moves(s, Ao.With(s4, g0), g1, step.moves(s, s4, g0, s4.moves(s, f, t, n, b, v)))), Ao.flat.with(Ao.With(Ao.With(s4, g0), g1), g2),
    low.is(t, k, es, ds, max, f, b, v, c, fv, has, i3, fresh, els, flat))

def seal.at(+q: Nat, +t: A.Sh, +b0: Nat, +k: Nat, +es: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +b: Nat, +fs: List<&2, Nt.Fun>, +found: Seal.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +flat: A.Flat.is(f, ds, max), +fresh: Fresh(t, k, es, b), +deep: Sp.Le(k, Nt.Flat.depth()), +els: A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(f), 2n+b), +hi: Sp.Le(Top(t, Nt.Flat.size(k), b), A.Flat.end(f)), +low: Sp.Le(8n, b),
  +w0: A.Ends.at(ds, Nt.Flat.ws(f)), +top: Sp.Le(A.Dir.end(ds), A.Flat.end(f)), +a: Nat, +i4: A.Is(Nt.Flat.ws(f), 4n, Nt.Wd.num{a}),
  +l: Hp.Ex(Nat, v => Sp.And({Nt.Nat.fits(v) == True{} : Bool}, {Left.exp(Some{Nt.Wd.num{Size(t, Nt.Flat.size(k))}}, a) == Some{Nt.Wd.num{v}} : Maybe<&2, Nt.Wd>})), place: Af.Place(ds, Nt.Flat.ws(f), Size(t, Nt.Flat.size(k)), b)) ->
  Done(ds, max, s, Seal.run(1n+q, b, Nt.Flat.size(k), t, b0, s, fs), First(t, Nt.Flat.size(k), b), k, b, New(t, k, es)):
  match place:
    case Inl{+eb}:
      seal.high(q, t, b0, k, es, ds, max, s, f, b, fs, found, hf, c, flat, fresh, deep, els, hi, low, eb, a, i4, ends.num(ds, Nt.Flat.ws(f), w0), l)
    case Inr{Tuple{+d, Tuple{+has, Tuple{_, i3}}}}:
      seal.low(q, t, b0, k, es, ds, max, s, f, b, d, fs, found, hf, c, flat, fresh, deep, els, low, has, i3, top, zero.word(ds, Nt.Flat.ws(f), b, A.Gap{Nat.add(d, Size(t, Nt.Flat.size(k)))}, has, w0), a, i4, l)

# LAW: Rt.array.seal makes a block of the elements that the loops put in a free place
def seal.is(+q: Nat, +t: A.Sh, +b0: Nat, +k: Nat, +es: List<&2, A.El>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +b: Nat, +fs: List<&2, Nt.Fun>, +found: Seal.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +flat: A.Flat.is(f, ds, max), +place: Af.Place(ds, Nt.Flat.ws(f), Size(t, Nt.Flat.size(k)), b), +fresh: Fresh(t, k, es, b), +els: A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(f), 2n+b), +hi: Sp.Le(Top(t, Nt.Flat.size(k), b), A.Flat.end(f))) ->
  Done(ds, max, s, Seal.run(1n+q, b, Nt.Flat.size(k), t, b0, s, fs), First(t, Nt.Flat.size(k), b), k, b, New(t, k, es)):
  (_, ((+w0, (_, ((+a, (+i4, +fa)), _))), (_, (+top, _)))) = flat
  (_, (+deep, _)) = fresh
  +z = Size(t, Nt.Flat.size(k))
  seal.at(q, t, b0, k, es, ds, max, s, f, b, fs, found, hf, c, flat, fresh, deep, els, hi, Af.place.low(ds, Nt.Flat.ws(f), z, b, place), w0, top, a, i4, left.of(z, a, fa, M.le.or(a, z)), place)
