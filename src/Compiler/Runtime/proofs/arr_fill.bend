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
import ./arr_row.bend as Aw
import ./arr_cell.bend as Ac
import ./arr_dir.bend as Ad

# Writes in one place
# -------------------

# from s on, the elements es of r fields were put at a, and all other words of the memory of arrays f stayed
def Filled(+r: Nat, +s: Nt.State, +t: Nt.State, +f: Nt.Wd, +es: List<&2, A.El>, +a: Nat) -> Data:
  Sp.And(As.Moves(s, t), Hp.Ex(List<&2, Am.Put>, ps => Sp.And(Aw.Has(f, ps, Nt.State.flat(t)), Sp.And(Au.Inside(ps, a, Nat.add(Nat.mul(A.Els.len(es), 1n+r), a)), A.Els.in(r, es, Nt.Flat.ws(Nt.State.flat(t)), a)))))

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

# the words 2 to 6 stay when no write is there, and the gap that they name is still there
def num.stay(+ws: List<&2, Nt.Wd>, +ps: List<&2, Am.Put>, +lo: Nat, +hi: Nat, +i: Nat, +from: Sp.Le(lo, i), +lt: Sp.Le(1n+i, hi), +o: Am.Out(ps, lo, hi), h: A.Num.at(ws, i)) -> A.Num.at(Am.Puts(ps, ws), i):
  (+n, (i0, f)) = h
  (n, (Am.is.out(ps, ws, lo, hi, i, Nt.Wd.num{n}, from, lt, o, i0), f))

def gap.stay(+ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +ps: List<&2, Am.Put>, +o: Am.Out(ps, 2n, 4n), keep: @+b: Nat -> @+n: Nat -> A.Dir.has(ds, b, A.Gap{n}) -> A.Dir.has(xs, b, A.Gap{n}), h: A.Gap.at(ds, ws)) -> A.Gap.at(xs, Am.Puts(ps, ws)):
  match h:
    case Inl{Tuple{i, j}}:
      Inl{(Am.is.out(ps, ws, 2n, 4n, 2n, Nt.Wd.num{0n}, {==}, {==}, o, i), Am.is.out(ps, ws, 2n, 4n, 3n, Nt.Wd.num{0n}, {==}, {==}, o, j))}
    case Inr{Tuple{+b, Tuple{+n, Tuple{has, Tuple{i, j}}}}}:
      Inr{(b, (n, (keep(b, n, has), (Am.is.out(ps, ws, 2n, 4n, 2n, Nt.Wd.num{b}, {==}, {==}, o, i), Am.is.out(ps, ws, 2n, 4n, 3n, Nt.Wd.num{2n+Nat.add(n, b)}, {==}, {==}, o, j)))))}

def rest.stay(+ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +ps: List<&2, Am.Put>, +o: Am.Out(ps, 0n, 8n), keep: @+b: Nat -> @+n: Nat -> A.Dir.has(ds, b, A.Gap{n}) -> A.Dir.has(xs, b, A.Gap{n}), h: A.Rest.at(ds, ws)) -> A.Rest.at(xs, Am.Puts(ps, ws)):
  (g, (a, (b, c))) = h
  (gap.stay(ds, xs, ws, ps, Am.out.less(ps, 0n, 8n, 2n, 4n, {==}, {==}, o), keep, g), (num.stay(ws, ps, 0n, 8n, 4n, {==}, {==}, o, a), (num.stay(ws, ps, 0n, 8n, 5n, {==}, {==}, o, b), num.stay(ws, ps, 0n, 8n, 6n, {==}, {==}, o, c))))

# the memory of arrays with other words and the same pages
def Holds(+ws: List<&2, Nt.Wd>, +pages: Nat, +ds: List<&2, A.Blk>, +max: Nat) -> Data:
  +end = Nat.mul(pages, Nt.Page.words())
  Sp.And(A.Dir.in(ds, ws), Sp.And(A.Marks.at(ds, ws),
    Sp.And(Sp.Alt(Sp.And(A.Is(ws, 1n, Nt.Wd.num{0n}), {pages == 1n : Nat}), A.Is(ws, 1n, Nt.Wd.num{end})),
      Sp.And(Sp.Le(A.Dir.end(ds), end), Sp.And(Sp.Le(1n, pages), Sp.Le(pages, max))))))

def is.of(+g: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +ws: List<&2, Nt.Wd>, +pages: Nat, ew: {Nt.Flat.ws(g) == ws : List<&2, Nt.Wd>}, ep: {Nt.Flat.pages(g) == pages : Nat}, h: Holds(ws, pages, ds, max)) -> A.Flat.is(g, ds, max):
  +a = {(%Equal.sym(List<&2, Nt.Wd>, Nt.Flat.ws(g), ws, ew) : Holds(_, Nt.Flat.pages(g), ds, max); %Equal.sym(Nat, Nt.Flat.pages(g), pages, ep) : Holds(ws, _, ds, max); h) : Holds(Nt.Flat.ws(g), Nt.Flat.pages(g), ds, max)}
  a

# the words from lo to hi are in no block: they are behind the directory or in a gap
def Free(+ds: List<&2, A.Blk>, +lo: Nat, +hi: Nat) -> Data:
  Sp.Alt(Sp.Le(A.Dir.end(ds), lo), Hp.Ex(Nat, b => Hp.Ex(Nat, n => Sp.And(A.Dir.has(ds, b, A.Gap{n}), Sp.And(Sp.Le(2n+b, lo), Sp.Le(hi, 2n+Nat.add(n, b)))))))

# a new block of m words can be at b: behind the directory, or at the start of the gap that new blocks use, which keeps two words at least
def Place(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +m: Nat, +b: Nat) -> Data:
  Sp.Alt({A.Dir.end(ds) == b : Nat}, Hp.Ex(Nat, c => Sp.And(A.Dir.has(ds, b, A.Gap{Nat.add(c, m)}), Sp.And(A.Is(ws, 2n, Nt.Wd.num{b}), A.Is(ws, 3n, Nt.Wd.num{2n+Nat.add(Nat.add(c, m), b)})))))

def place.free(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +m: Nat, +b: Nat, +lo: Nat, +hi: Nat, +l: Sp.Le(2n+b, lo), +u: Sp.Le(hi, Nat.add(m, b)), h: Place(ds, ws, m, b)) -> Free(ds, lo, hi):
  match h:
    case Inl{e}:
      Inl{K.le.trans(A.Dir.end(ds), b, lo, L.le.eq(A.Dir.end(ds), b, e), K.le.trans(b, 2n+b, lo, L.le.up(2n, b), l))}
    case Inr{Tuple{+c, Tuple{has, _}}}:
      Inr{(b, (Nat.add(c, m), (has, (l, L.lin([hi, m, b, c], L.V{0n}, L.P{L.C{2n}, L.P{L.P{L.V{3n}, L.V{1n}}, L.V{2n}}}, [L.F{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}], (u, Unit{}), {==})))))}

# the place stays when no write is below 8
def place.stay(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +m: Nat, +b: Nat, +ps: List<&2, Am.Put>, +o: Am.Out(ps, 0n, 8n), h: Place(ds, ws, m, b)) -> Place(ds, Am.Puts(ps, ws), m, b):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{+c, Tuple{has, Tuple{i, j}}}}:
      Inr{(c, (has, (Am.is.out(ps, ws, 0n, 8n, 2n, Nt.Wd.num{b}, {==}, {==}, o, i), Am.is.out(ps, ws, 0n, 8n, 3n, Nt.Wd.num{2n+Nat.add(Nat.add(c, m), b)}, {==}, {==}, o, j))))}

def has.from(ds: List<&2, A.Blk>, +b: Nat, +x: A.Blk, has: A.Dir.has(ds, b, x)) -> Sp.Le(8n, b):
  match ds has:
    case Nil{} e:
      Empty.absurd(Sp.Le(8n, b), e)
    case Con{_, +rest} Inl{Tuple{e, _}}:
      %e : Sp.Le(8n, _)
      Am.end.low(rest)
    case Con{_, +rest} Inr{h}:
      has.from(rest, b, x, h)

def place.low(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +m: Nat, +b: Nat, h: Place(ds, ws, m, b)) -> Sp.Le(8n, b):
  match h:
    case Inl{e}:
      %e : Sp.Le(8n, _)
      Am.end.low(ds)
    case Inr{Tuple{+c, Tuple{has, _}}}:
      has.from(ds, b, A.Gap{Nat.add(c, m)}, has)

def free.low(+ds: List<&2, A.Blk>, +lo: Nat, +hi: Nat, h: Free(ds, lo, hi)) -> Sp.Le(8n, lo):
  match h:
    case Inl{l}:
      K.le.trans(8n, A.Dir.end(ds), lo, Am.end.low(ds), l)
    case Inr{Tuple{+b, Tuple{+n, Tuple{has, Tuple{l, _}}}}}:
      K.le.trans(8n, b, lo, has.from(ds, b, A.Gap{n}, has), K.le.trans(b, 2n+b, lo, L.le.up(2n, b), l))

# writes in a gap change no word of its head
def gap.in(+n: Nat, +ps: List<&2, Am.Put>, +ws: List<&2, Nt.Wd>, +b: Nat, +o: Am.Out(ps, b, 2n+b), h: A.Blk.in(A.Gap{n}, ws, b)) -> A.Blk.in(A.Gap{n}, Am.Puts(ps, ws), b):
  (i, j) = h
  (Am.is.out(ps, ws, b, 2n+b, b, Nt.Wd.num{0n}, K.le.refl(b), L.le.up(1n, 1n+b), o, i), Am.is.out(ps, ws, b, 2n+b, 1n+b, Nt.Wd.num{2n+n}, L.le.up(1n, b), K.le.refl(2n+b), o, j))

def free.gap(ds: List<&2, A.Blk>, +ps: List<&2, Am.Put>, +ws: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +b: Nat, +n: Nat, +l: Sp.Le(2n+b, lo), +u: Sp.Le(hi, 2n+Nat.add(n, b)), +ins: Au.Inside(ps, lo, hi), in: A.Dir.in(ds, ws), has: A.Dir.has(ds, b, A.Gap{n})) -> A.Dir.in(ds, Am.Puts(ps, ws)):
  match ds in has:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} Tuple{Tuple{f, i}, more} Inl{Tuple{+e, g0}}:
      +g = {g0 : {x == A.Gap{n} : A.Blk}}
      +d = A.Dir.end(rest)
      ((f, (%Equal.sym(A.Blk, x, A.Gap{n}, g) : A.Blk.in(_, Am.Puts(ps, ws), d); %Equal.sym(Nat, d, b, e) : A.Blk.in(A.Gap{n}, Am.Puts(ps, ws), _);
          gap.in(n, ps, ws, b, Au.out.below(ps, lo, hi, b, 2n+b, l, ins), (%e : A.Blk.in(A.Gap{n}, ws, _); %g : A.Blk.in(_, ws, d); i)))),
        Am.dir.out(rest, ps, ws, Au.out.below(ps, lo, hi, 8n, d, K.le.trans(d, 2n+b, lo, K.le.trans(d, b, 2n+b, L.le.eq(d, b, e), L.le.up(2n, b)), l), ins), more))
    case Con{+x, +rest} Tuple{Tuple{+f, i}, more} Inr{+h}:
      +d = A.Dir.end(rest)
      ((f, Am.blk.out(x, ps, ws, d, f, Au.out.above(ps, lo, hi, d, Nat.add(A.Blk.size(x), d), K.le.trans(hi, 2n+Nat.add(n, b), d, u, Ad.has.low(rest, b, A.Gap{n}, h)), ins), i)),
        free.gap(rest, ps, ws, lo, hi, b, n, l, u, ins, more, h))

def free.in(+ds: List<&2, A.Blk>, +ps: List<&2, Am.Put>, +ws: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +ins: Au.Inside(ps, lo, hi), in: A.Dir.in(ds, ws), h: Free(ds, lo, hi)) -> A.Dir.in(ds, Am.Puts(ps, ws)):
  match h:
    case Inl{l}:
      Am.dir.out(ds, ps, ws, Au.out.below(ps, lo, hi, 8n, A.Dir.end(ds), l, ins), in)
    case Inr{Tuple{+b, Tuple{+n, Tuple{has, Tuple{+l, u}}}}}:
      free.gap(ds, ps, ws, lo, hi, b, n, l, u, ins, in, has)

# the memory of arrays after writes in free words
def is.puts(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +ps: List<&2, Am.Put>, +g: Nt.Wd, +lo: Nat, +hi: Nat, has: Aw.Has(f, ps, g), +ins: Au.Inside(ps, lo, hi), +free: Free(ds, lo, hi), h: A.Flat.is(f, ds, max)) -> A.Flat.is(g, ds, max):
  (ew, ep) = has
  (in, ((w0, rest), (w1, (end, (one, le))))) = h
  +ws = Nt.Flat.ws(f)
  +low = {free.low(ds, lo, hi, free) : Sp.Le(8n, lo)}
  is.of(g, ds, max, Am.Puts(ps, ws), Nt.Flat.pages(f), ew, ep, (free.in(ds, ps, ws, lo, hi, ins, in, free), ((w.zero(ds, ws, ps, Au.out.below(ps, lo, hi, 0n, 1n, K.le.trans(1n, 8n, lo, {==}, low), ins), w0), rest.stay(ds, ds, ws, ps, Au.out.below(ps, lo, hi, 0n, 8n, low, ins), +b => +n => x => x, rest)),
    (w.one(Nt.Flat.pages(f), A.Flat.end(f), ws, ps, Au.out.below(ps, lo, hi, 1n, 2n, K.le.trans(2n, 8n, lo, {==}, low), ins), w1), (end, (one, le))))))

# Two lists of writes
# -------------------

def Then(ps: List<&2, Am.Put>, qs: List<&2, Am.Put>) -> List<&2, Am.Put>:
  match ps:
    case Nil{}:
      qs
    case Con{p, rest}:
      Con{p, Then(rest, qs)}

def then.puts(ps: List<&2, Am.Put>, +qs: List<&2, Am.Put>, +ws: List<&2, Nt.Wd>) -> {Am.Puts(Then(ps, qs), ws) == Am.Puts(qs, Am.Puts(ps, ws)) : List<&2, Nt.Wd>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Am.Put{+x, +w}, +rest}:
      then.puts(rest, qs, Nt.Flat.sets(ws, x, w))

def then.inside(ps: List<&2, Am.Put>, +qs: List<&2, Am.Put>, +lo: Nat, +hi: Nat, a: Au.Inside(ps, lo, hi), +b: Au.Inside(qs, lo, hi)) -> Au.Inside(Then(ps, qs), lo, hi):
  match ps a:
    case Nil{} _:
      b
    case Con{Am.Put{_, _}, +rest} Tuple{x, more}:
      (x, then.inside(rest, qs, lo, hi, more, b))

def has.then(+f: Nt.Wd, +g: Nt.Wd, +h: Nt.Wd, +ps: List<&2, Am.Put>, +qs: List<&2, Am.Put>, a: Aw.Has(f, ps, g), b: Aw.Has(g, qs, h)) -> Aw.Has(f, Then(ps, qs), h):
  (e0, p0) = a
  (e1, p1) = b
  +w = Nt.Flat.ws(f)
  +e2 = {e0 : {Nt.Flat.ws(g) == Am.Puts(ps, w) : List<&2, Nt.Wd>}}
  (Equal.trans(List<&2, Nt.Wd>, Nt.Flat.ws(h), Am.Puts(qs, Nt.Flat.ws(g)), Am.Puts(Then(ps, qs), w), e1,
      (%Equal.sym(List<&2, Nt.Wd>, Nt.Flat.ws(g), Am.Puts(ps, w), e2) : {Am.Puts(qs, _) == Am.Puts(Then(ps, qs), w) : List<&2, Nt.Wd>}; Equal.sym(List<&2, Nt.Wd>, Am.Puts(Then(ps, qs), w), Am.Puts(qs, Am.Puts(ps, w)), then.puts(ps, qs, w)))),
    Equal.trans(Nat, Nt.Flat.pages(h), Nt.Flat.pages(g), Nt.Flat.pages(f), p1, p0))

# One element
# -----------

# the element v at a, with its mark p
def One(+a: Nat, +v: List<&2, Nt.Wd>, +p: Nat) -> List<&2, Am.Put>:
  Con{Am.Put{a, Nt.Wd.num{p}}, Au.Row.puts(v, 1n+a)}

def one.inside(+r: Nat, +a: Nat, +v: List<&2, Nt.Wd>, +p: Nat, +len: {List.length(&2, Nt.Wd, v) == r : Nat}) -> Au.Inside(One(a, v, p), a, 1n+Nat.add(r, a)):
  Au.both.in(r, a, v, p, a, 1n+Nat.add(r, a), len, K.le.refl(a), K.le.refl(1n+Nat.add(r, a)))

# the element stays when the words behind it change
def one.stay(+r: Nat, +a: Nat, +v: List<&2, Nt.Wd>, +p: Nat, +ps: List<&2, Am.Put>, +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, v) == r : Nat}, +o: Am.Out(ps, a, 1n+Nat.add(r, a)), h: Sp.And(A.Is(ws, a, Nt.Wd.num{p}), Sp.And(A.Row.in(v, ws, 1n+a), Unit))) ->
  Sp.And(A.Is(Am.Puts(ps, ws), a, Nt.Wd.num{p}), A.Row.in(v, Am.Puts(ps, ws), 1n+a)):
  (i, (j, _)) = h
  +hi = {1n+Nat.add(r, a) : Nat}
  (Am.is.out(ps, ws, a, hi, a, Nt.Wd.num{p}, K.le.refl(a), L.lin([a, r], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==}), o, i),
    Am.row.stay(r, v, ps, ws, a, hi, 1n+a, L.lin([a], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([a, r], L.P{L.V{1n}, L.P{L.C{1n}, L.V{0n}}}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==}), o, len, j))

# the first element, then the other ones
def filled.step(+r: Nat, +s: Nt.State, +t1: Nt.State, +t: Nt.State, +f: Nt.Wd, +v: List<&2, Nt.Wd>, +p: Nat, +es: List<&2, A.El>, +a: Nat, +len: {List.length(&2, Nt.Wd, v) == r : Nat}, m1: As.Moves(s, t1), h1: Aw.Has(f, One(a, v, p), Nt.State.flat(t1)),
  h: Filled(r, t1, t, Nt.State.flat(t1), es, 1n+Nat.add(r, a))) -> Filled(r, s, t, f, Con{A.El{v, p}, es}, a):
  (mv, (+ps, (h2, (ins0, els)))) = h
  +ws = Nt.Flat.ws(f)
  +os = One(a, v, p)
  +wt = Nt.Flat.ws(Nt.State.flat(t))
  +n = Nat.mul(A.Els.len(es), 1n+r)
  +a2 = {1n+Nat.add(r, a) : Nat}
  +hi = Nat.add(n, a2)
  +end = Nat.add(Nat.add(1n+r, n), a)
  +ins = {ins0 : Au.Inside(ps, a2, hi)}
  +has = {has.then(f, Nt.State.flat(t1), Nt.State.flat(t), os, ps, h1, h2) : Aw.Has(f, Then(os, ps), Nt.State.flat(t))}
  +e = {Equal.trans(List<&2, Nt.Wd>, wt, Am.Puts(Then(os, ps), ws), Am.Puts(ps, Am.Puts(os, ws)), L.fst({wt == Am.Puts(Then(os, ps), ws) : List<&2, Nt.Wd>}, {Nt.Flat.pages(Nt.State.flat(t)) == Nt.Flat.pages(f) : Nat}, has), then.puts(os, ps, ws)) : {wt == Am.Puts(ps, Am.Puts(os, ws)) : List<&2, Nt.Wd>}}
  +o = {Au.out.below(ps, a2, hi, a, a2, K.le.refl(a2), ins) : Am.Out(ps, a, a2)}
  +le = {L.lin([n, r, a], L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.P{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, L.V{2n}}, [], Unit{}, {==}) : Sp.Le(hi, end)}
  +x = {(%Equal.sym(List<&2, Nt.Wd>, wt, Am.Puts(ps, Am.Puts(os, ws)), e) : Sp.And(A.Is(_, a, Nt.Wd.num{p}), A.Row.in(v, _, 1n+a)); one.stay(r, a, v, p, ps, Am.Puts(os, ws), len, o, Au.both.same(a, v, p, ws, Unit, Unit{}))) : Sp.And(A.Is(wt, a, Nt.Wd.num{p}), A.Row.in(v, wt, 1n+a))}
  (As.moves.trans(s, t1, t, m1, mv), (Then(os, ps), (has, (then.inside(os, ps, a, end, Au.inside.up(os, a, a2, a, end, K.le.refl(a), L.lin([n, r, a], L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, L.V{2n}}, [], Unit{}, {==}), one.inside(r, a, v, p, len)),
      Au.inside.up(ps, a2, hi, a, end, L.lin([a, r], L.V{0n}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==}), le, ins)),
    (L.fst(A.Is(wt, a, Nt.Wd.num{p}), A.Row.in(v, wt, 1n+a), x), (L.snd(A.Is(wt, a, Nt.Wd.num{p}), A.Row.in(v, wt, 1n+a), x), els))))))

def filled.none(+r: Nat, +s: Nt.State, +f: Nt.Wd, +a: Nat, hf: {Nt.State.flat(s) == f : Nt.Wd}) -> Filled(r, s, s, f, Nil{}, a):
  %hf : Filled(r, s, s, _, Nil{}, a)
  (As.moves.refl(s), (Nil{}, (({==}, {==}), (Unit{}, Unit{}))))

# Rt.array.fill
# -------------

def Fill.run(+k: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +p: Nat, +r: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.fill()}, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{p}, Nt.Wd.num{r}], s, fs)

def Fill.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs))

# a loop that ends in t: it gives 0
def Ended(+r: Nat, +s: Nt.State, +f: Nt.Wd, +es: List<&2, A.El>, +a: Nat, +u: Nt.Res) -> Data:
  Hp.Ex(Nt.State, t => Sp.And({u == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, Filled(r, s, t, f, es, a)))

def fill.end(s: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +p: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}) -> {Fill.run(1n+q, v, a, a, p, r, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D.fun.run(Rt.Fun.array.fill(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{a}, Nt.Wd.num{p}, Nt.Wd.num{r}], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.num{0n}, Nt.State{m, gs, pages, max, oks}}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(a, a), True{}, K.eq.refl(a)), (Nt.Wd.num{0n}, ({==}, {==})))})

# the address behind an element of r fields at a
def next.exp(+a: Nat, +r: Nat, fr: {Nt.Nat.fits(1n+r) == True{} : Bool}, fa: {Nt.Nat.fits(1n+Nat.add(r, a)) == True{} : Bool}) -> {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{a}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{r}, Nt.Wd.num{1n})) == Some{Nt.Wd.adr{1n+Nat.add(r, a)}} : Maybe<&2, Nt.Wd>}:
  Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{a}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{r}, Nt.Wd.num{1n}), Nt.Wd.adr{a}, Nt.Wd.num{1n+r}, Some{Nt.Wd.adr{1n+Nat.add(r, a)}}, {==}, Ao.add(r, 1n, 1n+r, {==}, fr), Ao.plus(a, 1n+r, 1n+Nat.add(r, a), {==}, fa))

def fill.goes(s: Nt.State, t1: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +p: Nat, +r: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +in: Sp.Le(1n+Nat.add(r, a), A.Flat.end(f)), +ne: {Nat.is_eq(a, e) == False{} : Bool}, +put: {Aw.Set.run(q, v, 1n+a, 0n, r, Ao.With(s, Ao.Wrote(f, a, Nt.Wd.num{p})), fs) == Nt.Res.ret{Nt.Wd.num{0n}, t1} : Nt.Res}, h: {Fill.run(q, v, 1n+Nat.add(r, a), e, p, r, t1, fs) == u : Nt.Res}) -> {Fill.run(1n+q, v, a, e, p, r, s, fs) == u : Nt.Res}:
  match s t1:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      +s1 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +end = A.Flat.end(f)
      +ina = {L.lin([a, end, r], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (in, Unit{}), {==}) : Ao.In(f, a)}
      +inr = {L.lin([a, end, r], L.P{L.C{1n}, L.V{2n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (in, Unit{}), {==}) : Sp.Le(1n+r, end)}
      +a1 = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n})
      +an = Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{a}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{r}, Nt.Wd.num{1n}))
      D.fun.run(Rt.Fun.array.fill(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{p}, Nt.Wd.num{r}], s1, fs, u, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(a, e), False{}, ne), (Nt.Wd.num{p}, (Ao.With(s1, Ao.Wrote(f, a, Nt.Wd.num{p})), ({==}, (Ao.store(s1, f, Some{Nt.Wd.adr{a}}, a, Nt.Wd.num{p}, hf, {==}, ina),
          ([v, Nt.Wd.adr{1n+a}, Nt.Wd.num{0n}, Nt.Wd.num{r}], (Nt.Wd.num{0n}, (Nt.State{m1, gs1, pages1, max1, oks1}, (Ao.cons(Some{v}, v, Nt.Wds.cons(a1, Some{[Nt.Wd.num{0n}, Nt.Wd.num{r}]}), [Nt.Wd.adr{1n+a}, Nt.Wd.num{0n}, Nt.Wd.num{r}], {==},
              Ao.cons(a1, Nt.Wd.adr{1n+a}, Some{[Nt.Wd.num{0n}, Nt.Wd.num{r}]}, [Nt.Wd.num{0n}, Nt.Wd.num{r}], Ao.plus(a, 1n, 1n+a, {==}, Ft.below(1n+a, end, c, ina)), {==})), (put,
            ([v, Nt.Wd.adr{1n+Nat.add(r, a)}, Nt.Wd.adr{e}, Nt.Wd.num{p}, Nt.Wd.num{r}], (Ao.cons(Some{v}, v, Nt.Wds.cons(an, Some{[Nt.Wd.adr{e}, Nt.Wd.num{p}, Nt.Wd.num{r}]}), [Nt.Wd.adr{1n+Nat.add(r, a)}, Nt.Wd.adr{e}, Nt.Wd.num{p}, Nt.Wd.num{r}], {==},
                Ao.cons(an, Nt.Wd.adr{1n+Nat.add(r, a)}, Some{[Nt.Wd.adr{e}, Nt.Wd.num{p}, Nt.Wd.num{r}]}, [Nt.Wd.adr{e}, Nt.Wd.num{p}, Nt.Wd.num{r}], next.exp(a, r, Ft.below(1n+r, end, c, inr), Ft.below(1n+Nat.add(r, a), end, c, in)), {==})), h))))))))))))})

# the loop goes on after one element
def ended.step(+r: Nat, +s: Nt.State, +t1: Nt.State, +f: Nt.Wd, +v: List<&2, Nt.Wd>, +p: Nat, +es: List<&2, A.El>, +a: Nat, +u: Nt.Res, +z: Nt.Res, +len: {List.length(&2, Nt.Wd, v) == r : Nat}, m1: As.Moves(s, t1), h1: Aw.Has(f, One(a, v, p), Nt.State.flat(t1)),
  h: Ended(r, t1, Nt.State.flat(t1), es, 1n+Nat.add(r, a), u), g: @+x: Nt.Res -> {u == x : Nt.Res} -> {z == x : Nt.Res}) -> Ended(r, s, f, Con{A.El{v, p}, es}, a, z):
  (+t, (e, fd)) = h
  (t, (g(Nt.Res.ret{Nt.Wd.num{0n}, t}, e), filled.step(r, s, t1, t, f, v, p, es, a, len, m1, h1, fd)))

def one.did(+s: Nt.State, +f: Nt.Wd, +a: Nat, +v: List<&2, Nt.Wd>, +p: Nat, +u: Nt.Res, h: Aw.Did(Ao.With(s, Ao.Wrote(f, a, Nt.Wd.num{p})), Ao.Wrote(f, a, Nt.Wd.num{p}), Au.Row.puts(v, 1n+a), u)) -> Aw.Did(s, f, One(a, v, p), u):
  Aw.did.step(s, f, a, Nt.Wd.num{p}, Au.Row.puts(v, 1n+a), u, u, h, +y => e => e)

def sum.next(+j: Nat, +r: Nat, +a: Nat, +e: Nat, h: {Nat.add(Nat.mul(1n+j, 1n+r), a) == e : Nat}) -> {Nat.add(Nat.mul(j, 1n+r), 1n+Nat.add(r, a)) == e : Nat}:
  Equal.trans(Nat, Nat.add(Nat.mul(j, 1n+r), 1n+Nat.add(r, a)), Nat.add(Nat.mul(1n+j, 1n+r), a), e, L.ring([Nat.mul(j, 1n+r), r, a], L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.P{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, L.V{2n}}, {==}, {==}), h)

def sum.lt(+j: Nat, +r: Nat, +a: Nat, +e: Nat, +h: {Nat.add(Nat.mul(1n+j, 1n+r), a) == e : Nat}) -> Sp.Le(1n+Nat.add(r, a), e):
  L.lin([a, e, Nat.mul(j, 1n+r), r], L.P{L.C{1n}, L.P{L.V{3n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (L.le.eq(Nat.add(Nat.mul(1n+j, 1n+r), a), e, h), Unit{}), {==})

def fill.next(+j: Nat, +q: Nat, +v: Nt.Wd, +w: List<&2, Nt.Wd>, +a: Nat, +e: Nat, +p: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +in: Sp.Le(1n+Nat.add(r, a), A.Flat.end(f)), +ne: {Nat.is_eq(a, e) == False{} : Bool}, +len: {List.length(&2, Nt.Wd, w) == r : Nat}, +one: Aw.Did(s, f, One(a, w, p), Aw.Set.run(q, v, 1n+a, 0n, r, Ao.With(s, Ao.Wrote(f, a, Nt.Wd.num{p})), fs)),
  ih: @+t: Nt.State -> As.Moves(s, t) -> {A.Flat.end(Nt.State.flat(t)) == A.Flat.end(f) : Nat} -> Ended(r, t, Nt.State.flat(t), At.Els.all(j, w, p), 1n+Nat.add(r, a), Fill.run(q, v, 1n+Nat.add(r, a), e, p, r, t, fs))) ->
  Ended(r, s, f, At.Els.all(1n+j, w, p), a, Fill.run(1n+q, v, a, e, p, r, s, fs)):
  (+t1, (+eq, (+m1, +h1))) = one
  ended.step(r, s, t1, f, w, p, At.Els.all(j, w, p), a, Fill.run(q, v, 1n+Nat.add(r, a), e, p, r, t1, fs), Fill.run(1n+q, v, a, e, p, r, s, fs), len, m1, h1, ih(t1, m1, Aw.has.end(f, Nt.State.flat(t1), One(a, w, p), h1)),
    +x => h => fill.goes(s, t1, q, v, a, e, p, r, f, fs, x, found, hf, c, in, ne, eq, h))

# LAW: the loop puts m times the fields w of v from a to e
def fill.run(k: Nat, m: Nat, +v: Nt.Wd, +w: List<&2, Nt.Wd>, +a: Nat, +e: Nat, +p: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Fill.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +len: {List.length(&2, Nt.Wd, w) == r : Nat}, +sum: {Nat.add(Nat.mul(m, 1n+r), a) == e : Nat}, +hi: Sp.Le(e, A.Flat.end(f)), +steps: Sp.Le(2n+Nat.add(m, r), k), +val: Aw.Val(s, v, w)) -> Ended(r, s, f, At.Els.all(m, w, p), a, Fill.run(k, v, a, e, p, r, s, fs)):
  match k m:
    case 0n +m0:
      K.ff(Ended(r, s, f, At.Els.all(m0, w, p), a, Fill.run(0n, v, a, e, p, r, s, fs)), steps)
    case 1n+(+q) 0n:
      %sum : Ended(r, s, f, Nil{}, a, Fill.run(1n+q, v, a, _, p, r, s, fs))
      (s, (fill.end(s, q, v, a, p, r, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found)), filled.none(r, s, f, a, hf)))
    case 1n+(+q) 1n+(+j):
      +end = A.Flat.end(f)
      +lt = sum.lt(j, r, a, e, sum)
      +in = {K.le.trans(1n+Nat.add(r, a), e, end, lt, hi) : Sp.Le(1n+Nat.add(r, a), end)}
      +g = Ao.Wrote(f, a, Nt.Wd.num{p})
      +sg = Ao.With(s, g)
      fill.next(j, q, v, w, a, e, p, r, s, f, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), hf, c, in, M.ne.lt(a, e, L.lin([a, e, r], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (lt, Unit{}), {==})), len,
        one.did(s, f, a, w, p, Aw.Set.run(q, v, 1n+a, 0n, r, sg, fs), Aw.set.run(q, v, w, 1n+a, r, sg, g, fs, L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), Ao.flat.with(s, g), (%Aw.wrote.end(f, a, Nt.Wd.num{p}) : Ft.Cap(Sp.Pages.most(), _); c), len,
          (%Aw.wrote.end(f, a, Nt.Wd.num{p}) : Sp.Le(Nat.add(r, 1n+a), _); L.lin([r, a, end], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (in, Unit{}), {==})),
          L.lin([r, q, j], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (steps, Unit{}), {==}), Aw.val.moves(s, sg, v, w, As.moves.with(s, g), val))),
        +t => mv => +ee => fill.run(q, j, v, w, 1n+Nat.add(r, a), e, p, r, t, Nt.State.flat(t), fs, found, {==}, (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), end, ee) : Ft.Cap(Sp.Pages.most(), _); c), len, sum.next(j, r, a, e, sum), (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), end, ee) : Sp.Le(e, _); hi), steps, Aw.val.moves(s, t, v, w, mv, val)))

# Rt.array.all
# ------------

def All.run(+k: Nat, +w: Nt.Wd, +i: Nat, +n: Nat, +a: Nat, +p: Nat, +t: A.Sh, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.all()}, [w, Nt.Wd.num{i}, Nt.Wd.num{n}, Nt.Wd.adr{a}, Nt.Wd.adr{p}, A.Sh.wd(t, b)], s, fs)

def All.code(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.all()}) == Some{Rt.Fun.array.all()} : Maybe<&2, Nt.Fun>}

def All.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(All.code(fs), Sp.And(Ag.Find.found(fs), Aw.Move.found(fs)))

def all.end(s: Nt.State, +q: Nat, +w: Nt.Wd, +n: Nat, +a: Nat, +p: Nat, +t: A.Sh, +b: Nat, +fs: List<&2, Nt.Fun>, +found: All.code(fs)) -> {All.run(1n+q, w, n, n, a, p, t, b, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D.fun.run(Rt.Fun.array.all(), q, [w, Nt.Wd.num{n}, Nt.Wd.num{n}, Nt.Wd.adr{a}, Nt.Wd.adr{p}, A.Sh.wd(t, b)], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.num{0n}, Nt.State{m, gs, pages, max, oks}}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n)), (Nt.Wd.num{0n}, ({==}, {==})))})

def step.exp(+a: Nat, +t: A.Sh, +b: Nat, fr: {Nt.Nat.fits(1n+A.Sh.r(t)) == True{} : Bool}, f0: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, fa: {Nt.Nat.fits(1n+Nat.add(A.Sh.r(t), a)) == True{} : Bool}) ->
  {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{a}}, Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, A.Sh.wd(t, b)), Some{Nt.Wd.num{1n}})) == Some{Nt.Wd.adr{1n+Nat.add(A.Sh.r(t), a)}} : Maybe<&2, Nt.Wd>}:
  +r = A.Sh.r(t)
  Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{a}}, Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, A.Sh.wd(t, b)), Some{Nt.Wd.num{1n}}), Nt.Wd.adr{a}, Nt.Wd.num{1n+r}, Some{Nt.Wd.adr{1n+Nat.add(r, a)}}, {==},
    Ao.op.at(Nt.Op.add{}, Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, A.Sh.wd(t, b)), Some{Nt.Wd.num{1n}}, Nt.Wd.num{r}, Nt.Wd.num{1n}, Some{Nt.Wd.num{1n+r}}, Ag.sh.size(t, b, f0), {==}, Ao.add(r, 1n, 1n+r, {==}, fr)), Ao.plus(a, 1n+r, 1n+Nat.add(r, a), {==}, fa))

def all.goes(s: Nt.State, t1: Nt.State, +q: Nat, +y: Nat, +s0: Nat, +k0: Nat, +i: Nat, +n: Nat, +a: Nat, +p: Nat, +t: A.Sh, +b: Nat, +z: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: All.code(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +in: Sp.Le(1n+Nat.add(A.Sh.r(t), a), A.Flat.end(f)), +pf: {Nt.Nat.fits(p) == True{} : Bool}, +fy: {Nt.Nat.fits(y) == True{} : Bool}, +f0: {Nt.Nat.fits(s0) == True{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +fs0: {Nt.Nat.fits(Nat.add(i, s0)) == True{} : Bool}, +ne: {Nat.is_eq(i, n) == False{} : Bool},
  +find: {Ag.Find.run(q, y, t, b, Nat.add(i, s0), s, fs) == Nt.Res.ret{Nt.Wd.adr{z}, s} : Nt.Res}, +put: {Aw.Move.run(q, z, 1n+a, 0n, A.Sh.r(t), Ao.With(s, Ao.Wrote(f, a, Nt.Wd.num{p})), fs) == Nt.Res.ret{Nt.Wd.num{0n}, t1} : Nt.Res},
  h: {All.run(q, Nt.Wd.arr{y, s0, k0}, 1n+i, n, 1n+Nat.add(A.Sh.r(t), a), p, t, b, t1, fs) == u : Nt.Res}) -> {All.run(1n+q, Nt.Wd.arr{y, s0, k0}, i, n, a, p, t, b, s, fs) == u : Nt.Res}:
  match s t1:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      +s1 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +w = {Nt.Wd.arr{y, s0, k0} : Nt.Wd}
      +tw = A.Sh.wd(t, b)
      +r = A.Sh.r(t)
      +end = A.Flat.end(f)
      +ina = {L.lin([a, end, r], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (in, Unit{}), {==}) : Ao.In(f, a)}
      +inr = {L.lin([a, end, r], L.P{L.C{1n}, L.V{2n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (in, Unit{}), {==}) : Sp.Le(1n+r, end)}
      +fr = {Ft.below(r, end, c, K.le.trans(r, 1n+r, end, L.le.up(1n, r), inr)) : {Nt.Nat.fits(r) == True{} : Bool}}
      +ey = Nt.Op.run(Nt.Op.adr{}, w, Nt.Wd.none{})
      +ej = Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.from{}, w, Nt.Wd.none{}), Some{Nt.Wd.num{i}})
      +a1 = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n})
      +er = Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, tw)
      +i1 = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n})
      +an = Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{a}}, Nt.Exp.op.run(Nt.Op.add{}, er, Some{Nt.Wd.num{1n}}))
      +a2 = {1n+Nat.add(r, a) : Nat}
      D.fun.run(Rt.Fun.array.all(), q, [w, Nt.Wd.num{i}, Nt.Wd.num{n}, Nt.Wd.adr{a}, Nt.Wd.adr{p}, tw], s1, fs, u, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(i, n), False{}, ne),
          ([Nt.Wd.adr{y}, tw, Nt.Wd.num{Nat.add(i, s0)}], (Nt.Wd.adr{z}, (s1, (Ao.cons(ey, Nt.Wd.adr{y}, Nt.Wds.cons(Some{tw}, Nt.Wds.cons(ej, Some{Nil{}})), [tw, Nt.Wd.num{Nat.add(i, s0)}], O.fit.yes(Nt.Wd.adr{y}, Nt.Nat.fits(y), fy),
              Ao.cons(Some{tw}, tw, Nt.Wds.cons(ej, Some{Nil{}}), [Nt.Wd.num{Nat.add(i, s0)}], {==}, Ao.cons(ej, Nt.Wd.num{Nat.add(i, s0)}, Some{Nil{}}, Nil{},
                Ao.op.at(Nt.Op.add{}, Nt.Op.run(Nt.Op.from{}, w, Nt.Wd.none{}), Some{Nt.Wd.num{i}}, Nt.Wd.num{s0}, Nt.Wd.num{i}, Some{Nt.Wd.num{Nat.add(i, s0)}}, O.fit.yes(Nt.Wd.num{s0}, Nt.Nat.fits(s0), f0), {==}, Ao.add(s0, i, Nat.add(i, s0), {==}, fs0)), {==}))), (find,
          (Nt.Wd.num{p}, (Ao.With(s1, Ao.Wrote(f, a, Nt.Wd.num{p})), (Ao.num.adr(p, pf), (Ao.store(s1, f, Some{Nt.Wd.adr{a}}, a, Nt.Wd.num{p}, hf, {==}, ina),
          ([Nt.Wd.adr{z}, Nt.Wd.adr{1n+a}, Nt.Wd.num{0n}, Nt.Wd.num{r}], (Nt.Wd.num{0n}, (Nt.State{m1, gs1, pages1, max1, oks1}, (Ao.cons(Some{Nt.Wd.adr{z}}, Nt.Wd.adr{z}, Nt.Wds.cons(a1, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(er, Some{Nil{}}))), [Nt.Wd.adr{1n+a}, Nt.Wd.num{0n}, Nt.Wd.num{r}], {==},
              Ao.cons(a1, Nt.Wd.adr{1n+a}, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(er, Some{Nil{}})), [Nt.Wd.num{0n}, Nt.Wd.num{r}], Ao.plus(a, 1n, 1n+a, {==}, Ft.below(1n+a, end, c, ina)),
                Ao.cons(Some{Nt.Wd.num{0n}}, Nt.Wd.num{0n}, Nt.Wds.cons(er, Some{Nil{}}), [Nt.Wd.num{r}], {==}, Ao.cons(er, Nt.Wd.num{r}, Some{Nil{}}, Nil{}, Ag.sh.size(t, b, fr), {==})))), (put,
            ([w, Nt.Wd.num{1n+i}, Nt.Wd.num{n}, Nt.Wd.adr{a2}, Nt.Wd.adr{p}, tw], (Ao.cons(Some{w}, w, Nt.Wds.cons(i1, Nt.Wds.cons(Some{Nt.Wd.num{n}}, Nt.Wds.cons(an, Some{[Nt.Wd.adr{p}, tw]}))), [Nt.Wd.num{1n+i}, Nt.Wd.num{n}, Nt.Wd.adr{a2}, Nt.Wd.adr{p}, tw], {==},
                Ao.cons(i1, Nt.Wd.num{1n+i}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, Nt.Wds.cons(an, Some{[Nt.Wd.adr{p}, tw]})), [Nt.Wd.num{n}, Nt.Wd.adr{a2}, Nt.Wd.adr{p}, tw], Ao.add(i, 1n, 1n+i, {==}, fi),
                  Ao.cons(Some{Nt.Wd.num{n}}, Nt.Wd.num{n}, Nt.Wds.cons(an, Some{[Nt.Wd.adr{p}, tw]}), [Nt.Wd.adr{a2}, Nt.Wd.adr{p}, tw], {==},
                    Ao.cons(an, Nt.Wd.adr{a2}, Some{[Nt.Wd.adr{p}, tw]}, [Nt.Wd.adr{p}, tw], step.exp(a, t, b, Ft.below(1n+r, end, c, inr), fr, Ft.below(a2, end, c, in)), {==})))), h)))))))))))))))))})

def one.low(+r: Nat, +d: Nat, +a: Nat, +v: List<&2, Nt.Wd>, +p: Nat, +low: Sp.Le(d, a), +len: {List.length(&2, Nt.Wd, v) == r : Nat}) -> Au.Inside(One(a, v, p), d, 1n+Nat.add(r, a)):
  Au.inside.up(One(a, v, p), a, 1n+Nat.add(r, a), d, 1n+Nat.add(r, a), low, K.le.refl(1n+Nat.add(r, a)), one.inside(r, a, v, p, len))

# the element of the array goes to a
# the element at a is apart from the fields at z
def one.apart(+r: Nat, +z: Nat, +a: Nat, +lo: Nat, +lim: Nat, +from: Sp.Le(lo, z), +hi: Sp.Le(Nat.add(r, z), lim), off: Sp.Alt(Sp.Le(lim, a), Sp.Le(1n+Nat.add(r, a), lo))) -> Sp.Alt(Sp.Le(Nat.add(r, z), 1n+a), Sp.Le(Nat.add(r, 1n+a), z)):
  match off:
    case Inl{+l}:
      Inl{K.le.trans(Nat.add(r, z), lim, 1n+a, hi, K.le.trans(lim, a, 1n+a, l, L.le.up(1n, a)))}
    case Inr{+l}:
      Inr{L.lin([r, a, lo, z], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (l, (from, Unit{})), {==})}

def one.head(+r: Nat, +z: Nat, +a: Nat, +lo: Nat, +lim: Nat, +from: Sp.Le(lo, z), +hi: Sp.Le(Nat.add(r, z), lim), off: Sp.Alt(Sp.Le(lim, a), Sp.Le(1n+Nat.add(r, a), lo))) -> Sp.Alt(Sp.Le(1n+a, z), Sp.Le(Nat.add(r, z), a)):
  match off:
    case Inl{+l}:
      Inr{K.le.trans(Nat.add(r, z), lim, a, hi, l)}
    case Inr{+l}:
      Inl{L.lin([r, a, lo, z], L.P{L.C{1n}, L.V{1n}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (l, (from, Unit{})), {==})}

def all.one(+q: Nat, +z: Nat, +a: Nat, +p: Nat, +r: Nat, +v: List<&2, Nt.Wd>, +lo: Nat, +lim: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Aw.Move.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +in: Sp.Le(1n+Nat.add(r, a), A.Flat.end(f)),
  +up: Sp.Le(lim, A.Flat.end(f)), +off: Sp.Alt(Sp.Le(lim, a), Sp.Le(1n+Nat.add(r, a), lo)), +len: {List.length(&2, Nt.Wd, v) == r : Nat}, +steps: Sp.Le(1n+r, q), at: Al.Row.at(lo, lim, r, v, f, z)) -> Aw.Did(s, f, One(a, v, p), Aw.Move.run(q, z, 1n+a, 0n, r, Ao.With(s, Ao.Wrote(f, a, Nt.Wd.num{p})), fs)):
  (row, (+from, hi0)) = at
  +hi = {hi0 : Sp.Le(Nat.add(r, z), lim)}
  +g = Ao.Wrote(f, a, Nt.Wd.num{p})
  +sg = Ao.With(s, g)
  one.did(s, f, a, v, p, Aw.Move.run(q, z, 1n+a, 0n, r, sg, fs), Aw.move.run(q, v, z, 1n+a, 0n, r, sg, g, fs, found, Ao.flat.with(s, g), (%Aw.wrote.end(f, a, Nt.Wd.num{p}) : Ft.Cap(Sp.Pages.most(), _); c),
    Equal.trans(Nat, Nat.add(List.length(&2, Nt.Wd, v), 0n), List.length(&2, Nt.Wd, v), r, K.add.zero(List.length(&2, Nt.Wd, v)), len), one.apart(r, z, a, lo, lim, from, hi, off), (%Aw.wrote.end(f, a, Nt.Wd.num{p}) : Sp.Le(Nat.add(r, z), _); K.le.trans(Nat.add(r, z), lim, A.Flat.end(f), hi, up)),
    (%Aw.wrote.end(f, a, Nt.Wd.num{p}) : Sp.Le(Nat.add(r, 1n+a), _); L.lin([r, a, A.Flat.end(f)], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (in, Unit{}), {==})),
    Am.row.stay(r, v, [Am.Put{a, Nt.Wd.num{p}}], Nt.Flat.ws(f), z, Nat.add(r, z), z, K.le.refl(z), K.le.refl(Nat.add(r, z)), (one.head(r, z, a, lo, lim, from, hi, off), Unit{}), len, row), (%Equal.sym(Nat, List.length(&2, Nt.Wd, v), r, len) : Sp.Le(1n+_, q); steps)))

def all.next(+j: Nat, +q: Nat, +y: Nat, +s0: Nat, +k0: Nat, +i: Nat, +n: Nat, +a: Nat, +p: Nat, +t: A.Sh, +b: Nat, +z: Nat, +v: List<&2, Nt.Wd>, +x: Nat, +ea: List<&2, A.El>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: All.code(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +in: Sp.Le(1n+Nat.add(A.Sh.r(t), a), A.Flat.end(f)), +pf: {Nt.Nat.fits(p) == True{} : Bool}, +fy: {Nt.Nat.fits(y) == True{} : Bool}, +f0: {Nt.Nat.fits(s0) == True{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +fs0: {Nt.Nat.fits(Nat.add(i, s0)) == True{} : Bool}, +ne: {Nat.is_eq(i, n) == False{} : Bool},
  +get: {A.Els.get(ea, Nat.add(i, s0)) == Some{A.El{v, x}} : Maybe<&2, A.El>}, +find: {Ag.Find.run(q, y, t, b, Nat.add(i, s0), s, fs) == Nt.Res.ret{Nt.Wd.adr{z}, s} : Nt.Res}, +len: {List.length(&2, Nt.Wd, v) == A.Sh.r(t) : Nat},
  +one: Aw.Did(s, f, One(a, v, p), Aw.Move.run(q, z, 1n+a, 0n, A.Sh.r(t), Ao.With(s, Ao.Wrote(f, a, Nt.Wd.num{p})), fs)),
  ih: @+t1: Nt.State -> Aw.Has(f, One(a, v, p), Nt.State.flat(t1)) -> Ended(A.Sh.r(t), t1, Nt.State.flat(t1), At.Els.cut(j, 1n+Nat.add(i, s0), ea, p), 1n+Nat.add(A.Sh.r(t), a), All.run(q, Nt.Wd.arr{y, s0, k0}, 1n+i, n, 1n+Nat.add(A.Sh.r(t), a), p, t, b, t1, fs))) ->
  Ended(A.Sh.r(t), s, f, At.Els.cut(1n+j, Nat.add(i, s0), ea, p), a, All.run(1n+q, Nt.Wd.arr{y, s0, k0}, i, n, a, p, t, b, s, fs)):
  (+t1, (+eq, (+m1, +h1))) = one
  +r = A.Sh.r(t)
  +w = {Nt.Wd.arr{y, s0, k0} : Nt.Wd}
  %Equal.sym(List<&2, Nt.Wd>, A.El.wd(A.Els.get(ea, Nat.add(i, s0))), v, Equal.cong(Maybe<&2, A.El>, List<&2, Nt.Wd>, z => A.El.wd(z), A.Els.get(ea, Nat.add(i, s0)), Some{A.El{v, x}}, get)) :
    Ended(r, s, f, Con{A.El{_, p}, At.Els.cut(j, 1n+Nat.add(i, s0), ea, p)}, a, All.run(1n+q, w, i, n, a, p, t, b, s, fs))
  ended.step(r, s, t1, f, v, p, At.Els.cut(j, 1n+Nat.add(i, s0), ea, p), a, All.run(q, w, 1n+i, n, 1n+Nat.add(r, a), p, t, b, t1, fs), All.run(1n+q, w, i, n, a, p, t, b, s, fs), len, m1, h1, ih(t1, h1),
    +o => h => all.goes(s, t1, q, y, s0, k0, i, n, a, p, t, b, z, f, fs, o, found, hf, c, in, pf, fy, f0, fi, fs0, ne, find, eq, h))

# a version that a run reads: the array y is in the block x at b, whose elements have the shape t
def Source(+ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +x: A.Blk, +y: Nat, +ea: List<&2, A.El>) -> Data:
  Sp.And(A.Dir.has(ds, b, x), Sp.And({A.Blk.sh(x) == t : A.Sh}, {A.Blk.at(x, b, y) == Some{ea} : Maybe<&2, List<&2, A.El>>}))

def all.found(+q: Nat, +j: Nat, +y: Nat, +s0: Nat, +k0: Nat, +i: Nat, +n: Nat, +a: Nat, +p: Nat, +t: A.Sh, +b: Nat, +d: Nat, +ea: List<&2, A.El>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: All.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +fine: A.Els.fine(A.Sh.r(t), ea), +in: Sp.Le(1n+Nat.add(A.Sh.r(t), a), A.Flat.end(f)), +up: Sp.Le(d, A.Flat.end(f)), +off: Sp.Alt(Sp.Le(d, a), Sp.Le(1n+Nat.add(A.Sh.r(t), a), b)), +pf: {Nt.Nat.fits(p) == True{} : Bool}, +fy: {Nt.Nat.fits(y) == True{} : Bool}, +f0: {Nt.Nat.fits(s0) == True{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +fs0: {Nt.Nat.fits(Nat.add(i, s0)) == True{} : Bool}, +ne: {Nat.is_eq(i, n) == False{} : Bool},
  +steps: Sp.Le(1n+A.Sh.r(t), q), h: Ag.Finds(b, d, t, b, ea, Nat.add(i, s0), s, Ag.Find.run(q, y, t, b, Nat.add(i, s0), s, fs)),
  ih: @+v: List<&2, Nt.Wd> -> {List.length(&2, Nt.Wd, v) == A.Sh.r(t) : Nat} -> @+t1: Nt.State -> Aw.Has(f, One(a, v, p), Nt.State.flat(t1)) -> Ended(A.Sh.r(t), t1, Nt.State.flat(t1), At.Els.cut(j, 1n+Nat.add(i, s0), ea, p), 1n+Nat.add(A.Sh.r(t), a), All.run(q, Nt.Wd.arr{y, s0, k0}, 1n+i, n, 1n+Nat.add(A.Sh.r(t), a), p, t, b, t1, fs))) ->
  Ended(A.Sh.r(t), s, f, At.Els.cut(1n+j, Nat.add(i, s0), ea, p), a, All.run(1n+q, Nt.Wd.arr{y, s0, k0}, i, n, a, p, t, b, s, fs)):
  (fa, (_, fm)) = found
  (+v, (+x, (+get, (+z, (at, +find))))) = h
  +r = A.Sh.r(t)
  +len = {L.fst({List.length(&2, Nt.Wd, v) == r : Nat}, A.Row.fine(v), Ae.fine.get(r, ea, Nat.add(i, s0), v, x, fine, get)) : {List.length(&2, Nt.Wd, v) == r : Nat}}
  all.next(j, q, y, s0, k0, i, n, a, p, t, b, z, v, x, ea, s, f, fs, fa, hf, c, in, pf, fy, f0, fi, fs0, ne, get, find, len, all.one(q, z, a, p, r, v, b, d, s, f, fs, fm, hf, c, in, up, off, len, steps, (%hf : Al.Row.at(b, d, r, v, _, z); at)), ih(v, len))

def all.find(+fs: List<&2, Nt.Fun>, h: All.found(fs)) -> Ag.Find.found(fs):
  (_, (a, _)) = h
  a

# the block x at b is apart from the words from a to top
def Apart(+x: A.Blk, +b: Nat, +a: Nat, +top: Nat) -> Data:
  Sp.Alt(Sp.Le(Nat.add(A.Blk.size(x), b), a), Sp.Le(top, b))

def apart.one(+d: Nat, +b: Nat, +a: Nat, +a2: Nat, +top: Nat, +le: Sp.Le(a2, top), h: Sp.Alt(Sp.Le(d, a), Sp.Le(top, b))) -> Sp.Alt(Sp.Le(d, a), Sp.Le(a2, b)):
  match h:
    case Inl{l}:
      Inl{l}
    case Inr{l}:
      Inr{K.le.trans(a2, top, b, le, l)}

def apart.up(+d: Nat, +b: Nat, +a: Nat, +a2: Nat, +top: Nat, +le: Sp.Le(a, a2), h: Sp.Alt(Sp.Le(d, a), Sp.Le(top, b))) -> Sp.Alt(Sp.Le(d, a2), Sp.Le(top, b)):
  match h:
    case Inl{l}:
      Inl{K.le.trans(d, a, a2, l, le)}
    case Inr{l}:
      Inr{l}

def free.up(+ds: List<&2, A.Blk>, +a: Nat, +a2: Nat, +top: Nat, +hi: Nat, +le: Sp.Le(a, a2), +lt: Sp.Le(hi, top), h: Free(ds, a, top)) -> Free(ds, a2, hi):
  match h:
    case Inl{l}:
      Inl{K.le.trans(A.Dir.end(ds), a, a2, l, le)}
    case Inr{Tuple{+b, Tuple{+n, Tuple{has, Tuple{l, u}}}}}:
      Inr{(b, (n, (has, (K.le.trans(2n+b, a, a2, l, le), K.le.trans(hi, top, 2n+Nat.add(n, b), lt, u)))))}

def block.own(+x: A.Blk, +b: Nat, +ws: List<&2, Nt.Wd>, +end: Nat, h: Ag.Block.is(x, b, ws, end)) -> Ag.Block.is(x, b, ws, Nat.add(A.Blk.size(x), b)):
  (i, (low, _)) = h
  (i, (low, K.le.refl(Nat.add(A.Blk.size(x), b))))

def block.end(+x: A.Blk, +b: Nat, +ws: List<&2, Nt.Wd>, +end: Nat, h: Ag.Block.is(x, b, ws, end)) -> Sp.Le(Nat.add(A.Blk.size(x), b), end):
  (_, (_, hi)) = h
  hi

# LAW: the loop puts the elements from i to n of an array at a
def all.run(k: Nat, m: Nat, +top: Nat, +y: Nat, +s0: Nat, +k0: Nat, +i: Nat, +n: Nat, +a: Nat, +p: Nat, +t: A.Sh, +b: Nat, +x: A.Blk, +ds: List<&2, A.Blk>, +ea: List<&2, A.El>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: All.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd},
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +flat: A.Flat.is(f, ds, max), +from: Source(ds, t, b, x, y, ea), +free: Free(ds, a, top), +off: Apart(x, b, a, top), +sum: {Nat.add(m, i) == n : Nat}, +fit: Sp.Le(Nat.add(Nat.mul(m, 1n+A.Sh.r(t)), a), top), +te: Sp.Le(top, A.Flat.end(f)),
  +le: Sp.Le(Nat.add(n, s0), A.Els.len(ea)), +pf: {Nt.Nat.fits(p) == True{} : Bool}, +steps: Sp.Le(2n+Nat.add(m, A.Flat.end(f)), k)) -> Ended(A.Sh.r(t), s, f, At.Els.cut(m, Nat.add(i, s0), ea, p), a, All.run(k, Nt.Wd.arr{y, s0, k0}, i, n, a, p, t, b, s, fs)):
  match k m from:
    case 0n +m0 _:
      K.ff(Ended(A.Sh.r(t), s, f, At.Els.cut(m0, Nat.add(i, s0), ea, p), a, All.run(0n, Nt.Wd.arr{y, s0, k0}, i, n, a, p, t, b, s, fs)), steps)
    case 1n+(+q) 0n _:
      %sum : Ended(A.Sh.r(t), s, f, Nil{}, a, All.run(1n+q, Nt.Wd.arr{y, s0, k0}, i, _, a, p, t, b, s, fs))
      (s, (all.end(s, q, Nt.Wd.arr{y, s0, k0}, i, a, p, t, b, fs, L.fst(All.code(fs), Sp.And(Ag.Find.found(fs), Aw.Move.found(fs)), found)), filled.none(A.Sh.r(t), s, f, a, hf)))
    case 1n+(+q) 1n+(+j) Tuple{+has, Tuple{+sh, +at}}:
      +end = A.Flat.end(f)
      +d = Nat.add(A.Blk.size(x), b)
      +r = A.Sh.r(t)
      +a2 = {1n+Nat.add(r, a) : Nat}
      +mm = Nat.mul(j, 1n+r)
      +ei = A.Els.len(ea)
      +lt = {L.lin([i, n, j], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (L.le.eq(Nat.add(1n+j, i), n, sum), Unit{}), {==}) : Sp.Le(1n+i, n)}
      +hi = {K.le.trans(Nat.add(Nat.mul(1n+j, 1n+r), a), top, end, fit, te) : Sp.Le(Nat.add(Nat.mul(1n+j, 1n+r), a), end)}
      +it = {L.lin([a, top, mm, r], L.P{L.C{1n}, L.P{L.V{3n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (fit, Unit{}), {==}) : Sp.Le(a2, top)}
      +in = {L.lin([a, end, mm, r], L.P{L.C{1n}, L.P{L.V{3n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (hi, Unit{}), {==}) : Sp.Le(a2, end)}
      +ws = Nt.Flat.ws(f)
      +iss = {Ag.dir.is(ds, f, max, b, x, flat, has) : Ag.Block.is(x, b, ws, end)}
      +isb = {block.own(x, b, ws, end, iss) : Ag.Block.is(x, b, ws, d)}
      +up = {block.end(x, b, ws, end, iss) : Sp.Le(d, end)}
      +au = {L.lin([a, r], L.V{0n}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==}) : Sp.Le(a, a2)}
      +small = {K.le.trans(ei, d, end, Ac.blk.small(x, b, ws, y, ea, d, isb, at), up) : Sp.Le(ei, end)}
      +word = {L.snd(A.Is(ws, y, A.Sh.wd(t, b)), Sp.Le(2n+Nat.add(r, y), d), Ag.blk.word(x, y, t, b, ea, ws, d, isb, sh, at)) : Sp.Le(2n+Nat.add(r, y), d)}
      all.found(q, j, y, s0, k0, i, n, a, p, t, b, d, ea, s, f, fs, found, hf, c, L.snd(A.Sh.fine(t), A.Els.fine(r, ea), Ac.blk.fine(x, t, b, ws, y, ea, d, isb, sh, at)), in, up, apart.one(d, b, a, a2, top, it, off), pf,
        Ft.below(y, end, c, L.lin([y, d, end, r], L.V{0n}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{3n}, L.V{0n}}}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}], (word, (up, Unit{})), {==})),
        Ft.below(s0, end, c, L.lin([s0, n, ei, end], L.V{0n}, L.V{3n}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (le, (small, Unit{})), {==})),
        Ft.below(1n+i, end, c, L.lin([i, n, s0, ei, end], L.P{L.C{1n}, L.V{0n}}, L.V{4n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (lt, (le, (small, Unit{}))), {==})),
        Ft.below(Nat.add(i, s0), end, c, L.lin([i, n, s0, ei, end], L.P{L.V{0n}, L.V{2n}}, L.V{4n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (lt, (le, (small, Unit{}))), {==})), M.ne.lt(i, n, lt),
        L.lin([r, a, end, j, q], L.P{L.C{1n}, L.V{0n}}, L.V{4n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}, L.F{L.P{L.C{2n}, L.P{L.V{3n}, L.V{2n}}}, L.V{4n}}], (in, (steps, Unit{})), {==}),
        Ag.find.run(q, d, y, t, Nat.add(i, s0), b, x, ea, s, fs, all.find(fs, found), (%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : Ft.Cap(Sp.Pages.most(), A.Flat.end(_)); c), (%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : Sp.Le(d, A.Flat.end(_)); up), (%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : Sp.Le(1n+A.Flat.end(_), q); L.lin([end, j, q], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (steps, Unit{}), {==})),
          (%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : Ag.Block.is(x, b, Nt.Flat.ws(_), d); isb), sh, at, L.lin([i, n, s0, ei], L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (lt, (le, Unit{})), {==})),
        +v => +len => +t1 => +h1 =>
          +ee = {Equal.sym(Nat, A.Flat.end(Nt.State.flat(t1)), end, Aw.has.end(f, Nt.State.flat(t1), One(a, v, p), h1)) : {end == A.Flat.end(Nt.State.flat(t1)) : Nat}}
          all.run(q, j, top, y, s0, k0, 1n+i, n, a2, p, t, b, x, ds, ea, max, t1, Nt.State.flat(t1), fs, found, {==}, (%ee : Ft.Cap(Sp.Pages.most(), _); c), is.puts(f, ds, max, One(a, v, p), Nt.State.flat(t1), a, a2, h1, one.low(r, a, a, v, p, K.le.refl(a), len), free.up(ds, a, a, top, a2, K.le.refl(a), it, free), flat), (has, (sh, at)),
            free.up(ds, a, a2, top, top, au, K.le.refl(top), free), apart.up(d, b, a, a2, top, au, off), Equal.trans(Nat, Nat.add(j, 1n+i), Nat.add(1n+j, i), n, K.add.succ(j, i), sum),
            L.lin([mm, r, a, top], L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}}, L.V{3n}, [L.F{L.P{L.P{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, L.V{2n}}, L.V{3n}}], (fit, Unit{}), {==}), (%ee : Sp.Le(top, _); te), le, pf, (%ee : Sp.Le(2n+Nat.add(j, _), q); steps)))
