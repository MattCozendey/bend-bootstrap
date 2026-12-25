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
def Filled(+r: Nat, +s: Nt.State, +t: Nt.State, +f: Nt.Wd, +es: List<&2, A.Row()>, +a: Nat) -> Data:
  Sp.And(As.Moves(s, t), Hp.Ex(List<&2, Am.Put>, ps => Sp.And(Aw.Has(f, ps, Nt.State.flat(t)), Sp.And(Au.Inside(ps, a, Nat.add(Nat.mul(A.Els.len(es), r), a)), A.Els.in(r, es, Nt.Flat.ws(Nt.State.flat(t)), a)))))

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

def chunk.stay(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +ps: List<&2, Am.Put>, +o: Am.Out(ps, 5n, 6n), h: A.Chunk.at(ds, ws)) -> A.Chunk.at(ds, Am.Puts(ps, ws)):
  match h:
    case Inl{i}:
      Inl{Am.is.out(ps, ws, 5n, 6n, 5n, Nt.Wd.num{0n}, {==}, {==}, o, i)}
    case Inr{Tuple{+c, Tuple{+n, Tuple{+vs, Tuple{has, i}}}}}:
      Inr{(c, (n, (vs, (has, Am.is.out(ps, ws, 5n, 6n, 5n, Nt.Wd.num{c}, {==}, {==}, o, i)))))}

def log.stay(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +ps: List<&2, Am.Put>, +o: Am.Out(ps, 5n, 6n), h: A.Log.is(ds, ws)) -> A.Log.is(ds, Am.Puts(ps, ws)):
  (c, more) = h
  (chunk.stay(ds, ws, ps, o, c), more)

def rest.stay(+ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +ps: List<&2, Am.Put>, +o: Am.Out(ps, 0n, 8n), keep: @+b: Nat -> @+n: Nat -> A.Dir.has(ds, b, A.Gap{n}) -> A.Dir.has(xs, b, A.Gap{n}), log: A.Log.is(ds, Am.Puts(ps, ws)) -> A.Log.is(xs, Am.Puts(ps, ws)), h: A.Rest.at(ds, ws)) -> A.Rest.at(xs, Am.Puts(ps, ws)):
  (g, (a, (b, c))) = h
  (gap.stay(ds, xs, ws, ps, Am.out.less(ps, 0n, 8n, 2n, 4n, {==}, {==}, o), keep, g), (num.stay(ws, ps, 0n, 8n, 4n, {==}, {==}, o, a), (log(log.stay(ds, ws, ps, Am.out.less(ps, 0n, 8n, 5n, 6n, {==}, {==}, o), b)), num.stay(ws, ps, 0n, 8n, 6n, {==}, {==}, o, c))))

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

def place.low(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +m: Nat, +b: Nat, h: Place(ds, ws, m, b)) -> Sp.Le(8n, b):
  match h:
    case Inl{e}:
      %e : Sp.Le(8n, _)
      Am.end.low(ds)
    case Inr{Tuple{+c, Tuple{has, _}}}:
      Al.has.from(ds, b, A.Gap{Nat.add(c, m)}, has)

def free.low(+ds: List<&2, A.Blk>, +lo: Nat, +hi: Nat, h: Free(ds, lo, hi)) -> Sp.Le(8n, lo):
  match h:
    case Inl{l}:
      K.le.trans(8n, A.Dir.end(ds), lo, Am.end.low(ds), l)
    case Inr{Tuple{+b, Tuple{+n, Tuple{has, Tuple{l, _}}}}}:
      K.le.trans(8n, b, lo, Al.has.from(ds, b, A.Gap{n}, has), K.le.trans(b, 2n+b, lo, L.le.up(2n, b), l))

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
      ((f, Am.blk.out(x, ps, ws, d, f, Au.out.above(ps, lo, hi, d, Nat.add(A.Blk.size(x), d), K.le.trans(hi, 2n+Nat.add(n, b), d, u, Al.has.low(rest, b, A.Gap{n}, h)), ins), i)),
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
  is.of(g, ds, max, Am.Puts(ps, ws), Nt.Flat.pages(f), ew, ep, (free.in(ds, ps, ws, lo, hi, ins, in, free), ((w.zero(ds, ws, ps, Au.out.below(ps, lo, hi, 0n, 1n, K.le.trans(1n, 8n, lo, {==}, low), ins), w0), rest.stay(ds, ds, ws, ps, Au.out.below(ps, lo, hi, 0n, 8n, low, ins), +b => +n => x => x, x => x, rest)),
    (w.one(Nt.Flat.pages(f), A.Flat.end(f), ws, ps, Au.out.below(ps, lo, hi, 1n, 2n, K.le.trans(2n, 8n, lo, {==}, low), ins), w1), (end, (one, le))))))

# Two lists of writes
# -------------------

def has.then(+f: Nt.Wd, +g: Nt.Wd, +h: Nt.Wd, +ps: List<&2, Am.Put>, +qs: List<&2, Am.Put>, a: Aw.Has(f, ps, g), b: Aw.Has(g, qs, h)) -> Aw.Has(f, Au.Then(ps, qs), h):
  (e0, p0) = a
  (e1, p1) = b
  +w = Nt.Flat.ws(f)
  +e2 = {e0 : {Nt.Flat.ws(g) == Am.Puts(ps, w) : List<&2, Nt.Wd>}}
  (Equal.trans(List<&2, Nt.Wd>, Nt.Flat.ws(h), Am.Puts(qs, Nt.Flat.ws(g)), Am.Puts(Au.Then(ps, qs), w), e1,
      (%Equal.sym(List<&2, Nt.Wd>, Nt.Flat.ws(g), Am.Puts(ps, w), e2) : {Am.Puts(qs, _) == Am.Puts(Au.Then(ps, qs), w) : List<&2, Nt.Wd>}; Equal.sym(List<&2, Nt.Wd>, Am.Puts(Au.Then(ps, qs), w), Am.Puts(qs, Am.Puts(ps, w)), Au.then.puts(ps, qs, w)))),
    Equal.trans(Nat, Nt.Flat.pages(h), Nt.Flat.pages(g), Nt.Flat.pages(f), p1, p0))

# Free words
# ----------

def held.gap(+z: Nat, +r: Nat, +lo: Nat, +hi: Nat, +c: Nat, +y: A.Blk, +b: Nat, +n: Nat, +l: Sp.Le(c, z), +u: Sp.Le(Nat.add(r, z), Nat.add(A.Blk.size(y), c)), +g: {A.Blk.is_gap(y) == False{} : Bool}, +from: Sp.Le(2n+b, lo), +to: Sp.Le(hi, 2n+Nat.add(n, b)),
  h: Sp.Alt(Sp.And({c == b : Nat}, {y == A.Gap{n} : A.Blk}), Sp.Alt(Sp.Le(Nat.add(A.Blk.size(y), c), b), Sp.Le(2n+Nat.add(n, b), c)))) -> Sp.Alt(Sp.Le(Nat.add(r, z), lo), Sp.Le(hi, z)):
  match h:
    case Inl{Tuple{_, e}}:
      K.ft(Sp.Alt(Sp.Le(Nat.add(r, z), lo), Sp.Le(hi, z)), (%e : {A.Blk.is_gap(_) == False{} : Bool}; g))
    case Inr{Inl{+k}}:
      Inl{L.lin([Nat.add(r, z), Nat.add(A.Blk.size(y), c), b, lo], L.V{0n}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}], (u, (k, (from, Unit{}))), {==})}
    case Inr{Inr{+k}}:
      Inr{L.lin([hi, n, b, c, z], L.V{0n}, L.V{4n}, [L.F{L.V{0n}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{2n}}}}, L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (to, (k, (l, Unit{}))), {==})}

def held.off.gap(+ds: List<&2, A.Blk>, +z: Nat, +r: Nat, +lo: Nat, +hi: Nat, +b: Nat, +n: Nat, +has: A.Dir.has(ds, b, A.Gap{n}), +from: Sp.Le(2n+b, lo), +to: Sp.Le(hi, 2n+Nat.add(n, b)), held: Al.Held(ds, z, r)) -> Sp.Alt(Sp.Le(Nat.add(r, z), lo), Sp.Le(hi, z)):
  (+c, (+y, (h, (g, (l, u))))) = held
  held.gap(z, r, lo, hi, c, y, b, n, l, u, g, from, to, Ad.apart(ds, c, y, b, A.Gap{n}, h, has))

# LAW: the words of a block are apart from free ones
def held.off(+ds: List<&2, A.Blk>, +z: Nat, +r: Nat, +lo: Nat, +hi: Nat, +held: Al.Held(ds, z, r), h: Free(ds, lo, hi)) -> Sp.Alt(Sp.Le(Nat.add(r, z), lo), Sp.Le(hi, z)):
  match h:
    case Inl{l}:
      Inl{K.le.trans(Nat.add(r, z), A.Dir.end(ds), lo, Al.held.high(ds, z, r, held), l)}
    case Inr{Tuple{+b, Tuple{+n, Tuple{has, Tuple{l, u}}}}}:
      held.off.gap(ds, z, r, lo, hi, b, n, has, l, u, held)

# Elements
# --------

# the first element, then the other ones
def filled.step(+r: Nat, +s: Nt.State, +t1: Nt.State, +t: Nt.State, +f: Nt.Wd, +v: A.Row(), +es: List<&2, A.Row()>, +a: Nat, +len: {List.length(&2, Nt.Wd, v) == r : Nat}, m1: As.Moves(s, t1), h1: Aw.Has(f, Au.Row.puts(v, a), Nt.State.flat(t1)),
  h: Filled(r, t1, t, Nt.State.flat(t1), es, Nat.add(r, a))) -> Filled(r, s, t, f, Con{v, es}, a):
  (mv, (+ps, (h2, (ins0, els)))) = h
  +ws = Nt.Flat.ws(f)
  +os = Au.Row.puts(v, a)
  +wt = Nt.Flat.ws(Nt.State.flat(t))
  +n = Nat.mul(A.Els.len(es), r)
  +a2 = {Nat.add(r, a) : Nat}
  +hi = Nat.add(n, a2)
  +end = Nat.add(Nat.add(r, n), a)
  +ins = {ins0 : Au.Inside(ps, a2, hi)}
  +has = {has.then(f, Nt.State.flat(t1), Nt.State.flat(t), os, ps, h1, h2) : Aw.Has(f, Au.Then(os, ps), Nt.State.flat(t))}
  +e = {Equal.trans(List<&2, Nt.Wd>, wt, Am.Puts(Au.Then(os, ps), ws), Am.Puts(ps, Am.Puts(os, ws)), L.fst({wt == Am.Puts(Au.Then(os, ps), ws) : List<&2, Nt.Wd>}, {Nt.Flat.pages(Nt.State.flat(t)) == Nt.Flat.pages(f) : Nat}, has), Au.then.puts(os, ps, ws)) : {wt == Am.Puts(ps, Am.Puts(os, ws)) : List<&2, Nt.Wd>}}
  +o = {Au.out.below(ps, a2, hi, a, a2, K.le.refl(a2), ins) : Am.Out(ps, a, a2)}
  +x = {(%Equal.sym(List<&2, Nt.Wd>, wt, Am.Puts(ps, Am.Puts(os, ws)), e) : A.Row.in(v, _, a); Am.row.stay(r, v, ps, Am.Puts(os, ws), a, a2, a, K.le.refl(a), K.le.refl(a2), o, len, Au.row.same(v, ws, a))) : A.Row.in(v, wt, a)}
  (As.moves.trans(s, t1, t, m1, mv), (Au.Then(os, ps), (has, (Au.then.inside(os, ps, a, end, Au.row.inside(r, v, a, a, end, len, K.le.refl(a), L.lin([n, r, a], L.P{L.V{1n}, L.V{2n}}, L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, [], Unit{}, {==})),
      Au.inside.up(ps, a2, hi, a, end, L.le.up(r, a), L.lin([n, r, a], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, [], Unit{}, {==}), ins)), (x, els)))))

def filled.none(+r: Nat, +s: Nt.State, +f: Nt.Wd, +a: Nat, hf: {Nt.State.flat(s) == f : Nt.Wd}) -> Filled(r, s, s, f, Nil{}, a):
  %hf : Filled(r, s, s, _, Nil{}, a)
  (As.moves.refl(s), (Nil{}, (({==}, {==}), (Unit{}, Unit{}))))

# Rt.array.fill
# -------------

def Fill.run(+k: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.fill()}, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs)

def Fill.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs))

# a loop that ends in t: it gives 0
def Ended(+r: Nat, +s: Nt.State, +f: Nt.Wd, +es: List<&2, A.Row()>, +a: Nat, +u: Nt.Res) -> Data:
  Hp.Ex(Nt.State, t => Sp.And({u == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, Filled(r, s, t, f, es, a)))

def fill.end(s: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}) -> {Fill.run(1n+q, v, a, a, r, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D.fun.run(Rt.Fun.array.fill(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{a}, Nt.Wd.num{r}], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.num{0n}, Nt.State{m, gs, pages, max, oks}}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(a, a), True{}, K.eq.refl(a)), (Nt.Wd.num{0n}, ({==}, {==})))})

def fill.goes(s: Nt.State, t1: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, +fa: {Nt.Nat.fits(Nat.add(r, a)) == True{} : Bool},
  +ne: {Nat.is_eq(a, e) == False{} : Bool}, +put: {Aw.Set.run(q, v, a, 0n, r, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, t1} : Nt.Res}, h: {Fill.run(q, v, Nat.add(r, a), e, r, t1, fs) == u : Nt.Res}) -> {Fill.run(1n+q, v, a, e, r, s, fs) == u : Nt.Res}:
  match s t1:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      +an = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{r})
      D.fun.run(Rt.Fun.array.fill(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], Nt.State{m, gs, pages, max, oks}, fs, u, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(a, e), False{}, ne), ([v, Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.num{r}], (Nt.Wd.num{0n}, (Nt.State{m1, gs1, pages1, max1, oks1}, ({==}, (put,
          ([v, Nt.Wd.adr{Nat.add(r, a)}, Nt.Wd.adr{e}, Nt.Wd.num{r}], (Ao.cons(Some{v}, v, Nt.Wds.cons(an, Some{[Nt.Wd.adr{e}, Nt.Wd.num{r}]}), [Nt.Wd.adr{Nat.add(r, a)}, Nt.Wd.adr{e}, Nt.Wd.num{r}], {==},
            Ao.cons(an, Nt.Wd.adr{Nat.add(r, a)}, Some{[Nt.Wd.adr{e}, Nt.Wd.num{r}]}, [Nt.Wd.adr{e}, Nt.Wd.num{r}], Ao.plus(a, r, Nat.add(r, a), {==}, fa), {==})), h))))))))})

# the loop goes on after one element
def ended.step(+r: Nat, +s: Nt.State, +t1: Nt.State, +f: Nt.Wd, +v: A.Row(), +es: List<&2, A.Row()>, +a: Nat, +u: Nt.Res, +z: Nt.Res, +len: {List.length(&2, Nt.Wd, v) == r : Nat}, m1: As.Moves(s, t1), h1: Aw.Has(f, Au.Row.puts(v, a), Nt.State.flat(t1)),
  h: Ended(r, t1, Nt.State.flat(t1), es, Nat.add(r, a), u), g: @+x: Nt.Res -> {u == x : Nt.Res} -> {z == x : Nt.Res}) -> Ended(r, s, f, Con{v, es}, a, z):
  (+t, (e, fd)) = h
  (t, (g(Nt.Res.ret{Nt.Wd.num{0n}, t}, e), filled.step(r, s, t1, t, f, v, es, a, len, m1, h1, fd)))

def sum.next(+j: Nat, +r: Nat, +a: Nat, +e: Nat, h: {Nat.add(Nat.mul(1n+j, r), a) == e : Nat}) -> {Nat.add(Nat.mul(j, r), Nat.add(r, a)) == e : Nat}:
  Equal.trans(Nat, Nat.add(Nat.mul(j, r), Nat.add(r, a)), Nat.add(Nat.mul(1n+j, r), a), e, L.ring([Nat.mul(j, r), r, a], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, {==}, {==}), h)

def fill.next(+j: Nat, +q: Nat, +v: Nt.Wd, +w: A.Row(), +a: Nat, +e: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, +fa: {Nt.Nat.fits(Nat.add(r, a)) == True{} : Bool},
  +ne: {Nat.is_eq(a, e) == False{} : Bool}, +len: {List.length(&2, Nt.Wd, w) == r : Nat}, +one: Aw.Did(s, f, Au.Row.puts(w, a), Aw.Set.run(q, v, a, 0n, r, s, fs)),
  ih: @+t: Nt.State -> As.Moves(s, t) -> {A.Flat.end(Nt.State.flat(t)) == A.Flat.end(f) : Nat} -> Ended(r, t, Nt.State.flat(t), At.Els.all(j, w), Nat.add(r, a), Fill.run(q, v, Nat.add(r, a), e, r, t, fs))) ->
  Ended(r, s, f, At.Els.all(1n+j, w), a, Fill.run(1n+q, v, a, e, r, s, fs)):
  (+t1, (+eq, (+m1, +h1))) = one
  ended.step(r, s, t1, f, w, At.Els.all(j, w), a, Fill.run(q, v, Nat.add(r, a), e, r, t1, fs), Fill.run(1n+q, v, a, e, r, s, fs), len, m1, h1, ih(t1, m1, Aw.has.end(f, Nt.State.flat(t1), Au.Row.puts(w, a), h1)),
    +x => h => fill.goes(s, t1, q, v, a, e, r, fs, x, found, fa, ne, eq, h))

# LAW: the loop puts m times the fields w of v from a to e
def fill.run(k: Nat, m: Nat, +v: Nt.Wd, +w: A.Row(), +a: Nat, +e: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Fill.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +len: {List.length(&2, Nt.Wd, w) == r : Nat}, +one: Sp.Le(1n, r), +sum: {Nat.add(Nat.mul(m, r), a) == e : Nat}, +hi: Sp.Le(e, A.Flat.end(f)), +steps: Sp.Le(2n+Nat.add(m, r), k), +val: Aw.Val(s, v, w)) -> Ended(r, s, f, At.Els.all(m, w), a, Fill.run(k, v, a, e, r, s, fs)):
  match k m:
    case 0n +m0:
      K.ff(Ended(r, s, f, At.Els.all(m0, w), a, Fill.run(0n, v, a, e, r, s, fs)), steps)
    case 1n+(+q) 0n:
      %sum : Ended(r, s, f, Nil{}, a, Fill.run(1n+q, v, a, _, r, s, fs))
      (s, (fill.end(s, q, v, a, r, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found)), filled.none(r, s, f, a, hf)))
    case 1n+(+q) 1n+(+j):
      +end = A.Flat.end(f)
      +se = {L.le.eq(Nat.add(Nat.mul(1n+j, r), a), e, sum) : Sp.Le(Nat.add(Nat.mul(1n+j, r), a), e)}
      +in = {L.lin([Nat.mul(j, r), r, a, e, end], L.P{L.V{1n}, L.V{2n}}, L.V{4n}, [L.F{L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (se, (hi, Unit{})), {==}) : Sp.Le(Nat.add(r, a), end)}
      fill.next(j, q, v, w, a, e, r, s, f, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), Ft.below(Nat.add(r, a), end, c, in),
        M.ne.lt(a, e, L.lin([Nat.mul(j, r), r, a, e], L.P{L.C{1n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}, L.F{L.C{1n}, L.V{1n}}], (se, (one, Unit{})), {==})), len,
        Aw.set.run(q, v, w, a, r, s, f, fs, L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), hf, c, len, in, L.lin([r, q, j], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (steps, Unit{}), {==}), val),
        +t => mv => +ee => fill.run(q, j, v, w, Nat.add(r, a), e, r, t, Nt.State.flat(t), fs, found, {==}, (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), end, ee) : Ft.Cap(Sp.Pages.most(), _); c), len, one, sum.next(j, r, a, e, sum), (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), end, ee) : Sp.Le(e, _); hi), steps, Aw.val.moves(s, t, v, w, mv, val)))

# Rt.array.all
# ------------

def All.run(+k: Nat, +w: Nt.Wd, +i: Nat, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.all()}, [w, Nt.Wd.num{i}, Nt.Wd.num{n}, Nt.Wd.adr{a}, A.Sh.wd(t, b)], s, fs)

def All.code(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.all()}) == Some{Rt.Fun.array.all()} : Maybe<&2, Nt.Fun>}

def All.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(All.code(fs), Sp.And(Ag.Find.found(fs), Aw.Move.found(fs)))

def all.end(s: Nt.State, +q: Nat, +w: Nt.Wd, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +fs: List<&2, Nt.Fun>, +found: All.code(fs)) -> {All.run(1n+q, w, n, n, a, t, b, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D.fun.run(Rt.Fun.array.all(), q, [w, Nt.Wd.num{n}, Nt.Wd.num{n}, Nt.Wd.adr{a}, A.Sh.wd(t, b)], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.num{0n}, Nt.State{m, gs, pages, max, oks}}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n)), (Nt.Wd.num{0n}, ({==}, {==})))})

def step.exp(+a: Nat, +t: A.Sh, +b: Nat, f0: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, fa: {Nt.Nat.fits(Nat.add(A.Sh.r(t), a)) == True{} : Bool}) ->
  {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{a}}, Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, A.Sh.wd(t, b))) == Some{Nt.Wd.adr{Nat.add(A.Sh.r(t), a)}} : Maybe<&2, Nt.Wd>}:
  +r = A.Sh.r(t)
  Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{a}}, Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, A.Sh.wd(t, b)), Nt.Wd.adr{a}, Nt.Wd.num{r}, Some{Nt.Wd.adr{Nat.add(r, a)}}, {==}, Ag.sh.size(t, b, f0), Ao.plus(a, r, Nat.add(r, a), {==}, fa))

def all.goes(s: Nt.State, t1: Nt.State, +q: Nat, +y: Nat, +s0: Nat, +k0: Nat, +i: Nat, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +z: Nat, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: All.code(fs),
  +fa: {Nt.Nat.fits(Nat.add(A.Sh.r(t), a)) == True{} : Bool}, +fr: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +fy: {Nt.Nat.fits(y) == True{} : Bool}, +f0: {Nt.Nat.fits(s0) == True{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +fs0: {Nt.Nat.fits(Nat.add(i, s0)) == True{} : Bool}, +ne: {Nat.is_eq(i, n) == False{} : Bool},
  +find: {Ag.Find.run(q, y, t, b, Nat.add(i, s0), s, fs) == Nt.Res.ret{Nt.Wd.adr{z}, s} : Nt.Res}, +put: {Aw.Move.run(q, z, a, 0n, A.Sh.r(t), s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, t1} : Nt.Res},
  h: {All.run(q, Nt.Wd.arr{y, s0, k0}, 1n+i, n, Nat.add(A.Sh.r(t), a), t, b, t1, fs) == u : Nt.Res}) -> {All.run(1n+q, Nt.Wd.arr{y, s0, k0}, i, n, a, t, b, s, fs) == u : Nt.Res}:
  match s t1:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      +s1 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +w = {Nt.Wd.arr{y, s0, k0} : Nt.Wd}
      +tw = A.Sh.wd(t, b)
      +r = A.Sh.r(t)
      +ey = Nt.Op.run(Nt.Op.adr{}, w, Nt.Wd.none{})
      +ej = Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.from{}, w, Nt.Wd.none{}), Some{Nt.Wd.num{i}})
      +er = Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, tw)
      +i1 = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n})
      +an = Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{a}}, er)
      +a2 = {Nat.add(r, a) : Nat}
      D.fun.run(Rt.Fun.array.all(), q, [w, Nt.Wd.num{i}, Nt.Wd.num{n}, Nt.Wd.adr{a}, tw], s1, fs, u, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(i, n), False{}, ne),
          ([Nt.Wd.adr{y}, tw, Nt.Wd.num{Nat.add(i, s0)}], (Nt.Wd.adr{z}, (s1, (Ao.cons(ey, Nt.Wd.adr{y}, Nt.Wds.cons(Some{tw}, Nt.Wds.cons(ej, Some{Nil{}})), [tw, Nt.Wd.num{Nat.add(i, s0)}], O.fit.yes(Nt.Wd.adr{y}, Nt.Nat.fits(y), fy),
              Ao.cons(Some{tw}, tw, Nt.Wds.cons(ej, Some{Nil{}}), [Nt.Wd.num{Nat.add(i, s0)}], {==}, Ao.cons(ej, Nt.Wd.num{Nat.add(i, s0)}, Some{Nil{}}, Nil{},
                Ao.op.at(Nt.Op.add{}, Nt.Op.run(Nt.Op.from{}, w, Nt.Wd.none{}), Some{Nt.Wd.num{i}}, Nt.Wd.num{s0}, Nt.Wd.num{i}, Some{Nt.Wd.num{Nat.add(i, s0)}}, O.fit.yes(Nt.Wd.num{s0}, Nt.Nat.fits(s0), f0), {==}, Ao.add(s0, i, Nat.add(i, s0), {==}, fs0)), {==}))), (find,
          ([Nt.Wd.adr{z}, Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.num{r}], (Nt.Wd.num{0n}, (Nt.State{m1, gs1, pages1, max1, oks1}, (Ao.cons(Some{Nt.Wd.adr{z}}, Nt.Wd.adr{z}, Nt.Wds.cons(Some{Nt.Wd.adr{a}}, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(er, Some{Nil{}}))), [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.num{r}], {==},
              Ao.cons(Some{Nt.Wd.adr{a}}, Nt.Wd.adr{a}, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(er, Some{Nil{}})), [Nt.Wd.num{0n}, Nt.Wd.num{r}], {==},
                Ao.cons(Some{Nt.Wd.num{0n}}, Nt.Wd.num{0n}, Nt.Wds.cons(er, Some{Nil{}}), [Nt.Wd.num{r}], {==}, Ao.cons(er, Nt.Wd.num{r}, Some{Nil{}}, Nil{}, Ag.sh.size(t, b, fr), {==})))), (put,
            ([w, Nt.Wd.num{1n+i}, Nt.Wd.num{n}, Nt.Wd.adr{a2}, tw], (Ao.cons(Some{w}, w, Nt.Wds.cons(i1, Nt.Wds.cons(Some{Nt.Wd.num{n}}, Nt.Wds.cons(an, Some{[tw]}))), [Nt.Wd.num{1n+i}, Nt.Wd.num{n}, Nt.Wd.adr{a2}, tw], {==},
                Ao.cons(i1, Nt.Wd.num{1n+i}, Nt.Wds.cons(Some{Nt.Wd.num{n}}, Nt.Wds.cons(an, Some{[tw]})), [Nt.Wd.num{n}, Nt.Wd.adr{a2}, tw], Ao.add(i, 1n, 1n+i, {==}, fi),
                  Ao.cons(Some{Nt.Wd.num{n}}, Nt.Wd.num{n}, Nt.Wds.cons(an, Some{[tw]}), [Nt.Wd.adr{a2}, tw], {==},
                    Ao.cons(an, Nt.Wd.adr{a2}, Some{[tw]}, [tw], step.exp(a, t, b, fr, fa), {==})))), h)))))))))))))})

# a version that a run reads: the array y is in the block x at b, whose elements have the shape t
def Source(+ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +x: A.Blk, +y: Nat, +ea: List<&2, A.Row()>) -> Data:
  Sp.And(A.Dir.has(ds, b, x), Sp.And({A.Blk.sh(x) == t : A.Sh}, {A.Blk.at(x, b, y) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}))

def all.next(+j: Nat, +q: Nat, +y: Nat, +s0: Nat, +k0: Nat, +i: Nat, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +z: Nat, +v: A.Row(), +ea: List<&2, A.Row()>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: All.code(fs),
  +fa: {Nt.Nat.fits(Nat.add(A.Sh.r(t), a)) == True{} : Bool}, +fr: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +fy: {Nt.Nat.fits(y) == True{} : Bool}, +f0: {Nt.Nat.fits(s0) == True{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +fs0: {Nt.Nat.fits(Nat.add(i, s0)) == True{} : Bool}, +ne: {Nat.is_eq(i, n) == False{} : Bool},
  +get: {A.Els.get(ea, Nat.add(i, s0)) == Some{v} : Maybe<&2, A.Row()>}, +find: {Ag.Find.run(q, y, t, b, Nat.add(i, s0), s, fs) == Nt.Res.ret{Nt.Wd.adr{z}, s} : Nt.Res}, +len: {List.length(&2, Nt.Wd, v) == A.Sh.r(t) : Nat},
  +one: Aw.Did(s, f, Au.Row.puts(v, a), Aw.Move.run(q, z, a, 0n, A.Sh.r(t), s, fs)),
  ih: @+t1: Nt.State -> Aw.Has(f, Au.Row.puts(v, a), Nt.State.flat(t1)) -> Ended(A.Sh.r(t), t1, Nt.State.flat(t1), At.Els.cut(j, 1n+Nat.add(i, s0), ea), Nat.add(A.Sh.r(t), a), All.run(q, Nt.Wd.arr{y, s0, k0}, 1n+i, n, Nat.add(A.Sh.r(t), a), t, b, t1, fs))) ->
  Ended(A.Sh.r(t), s, f, At.Els.cut(1n+j, Nat.add(i, s0), ea), a, All.run(1n+q, Nt.Wd.arr{y, s0, k0}, i, n, a, t, b, s, fs)):
  (+t1, (+eq, (+m1, +h1))) = one
  +r = A.Sh.r(t)
  +w = {Nt.Wd.arr{y, s0, k0} : Nt.Wd}
  %Equal.sym(A.Row(), A.Row.or(A.Els.get(ea, Nat.add(i, s0))), v, Equal.cong(Maybe<&2, A.Row()>, A.Row(), z => A.Row.or(z), A.Els.get(ea, Nat.add(i, s0)), Some{v}, get)) :
    Ended(r, s, f, Con{_, At.Els.cut(j, 1n+Nat.add(i, s0), ea)}, a, All.run(1n+q, w, i, n, a, t, b, s, fs))
  ended.step(r, s, t1, f, v, At.Els.cut(j, 1n+Nat.add(i, s0), ea), a, All.run(q, w, 1n+i, n, Nat.add(r, a), t, b, t1, fs), All.run(1n+q, w, i, n, a, t, b, s, fs), len, m1, h1, ih(t1, h1),
    +o => h => all.goes(s, t1, q, y, s0, k0, i, n, a, t, b, z, fs, o, found, fa, fr, fy, f0, fi, fs0, ne, find, eq, h))

def free.up(+ds: List<&2, A.Blk>, +a: Nat, +a2: Nat, +top: Nat, +hi: Nat, +le: Sp.Le(a, a2), +lt: Sp.Le(hi, top), h: Free(ds, a, top)) -> Free(ds, a2, hi):
  match h:
    case Inl{l}:
      Inl{K.le.trans(A.Dir.end(ds), a, a2, l, le)}
    case Inr{Tuple{+b, Tuple{+n, Tuple{has, Tuple{l, u}}}}}:
      Inr{(b, (n, (has, (K.le.trans(2n+b, a, a2, l, le), K.le.trans(hi, top, 2n+Nat.add(n, b), lt, u)))))}

def all.found(+q: Nat, +j: Nat, +top: Nat, +y: Nat, +s0: Nat, +k0: Nat, +i: Nat, +n: Nat, +a: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +ea: List<&2, A.Row()>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: All.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +mem: Al.Memory(ds, f),
  +fine: A.Els.fine(A.Sh.r(t), ea), +in: Sp.Le(Nat.add(A.Sh.r(t), a), A.Flat.end(f)), +it: Sp.Le(Nat.add(A.Sh.r(t), a), top), +free: Free(ds, a, top), +fy: {Nt.Nat.fits(y) == True{} : Bool}, +f0: {Nt.Nat.fits(s0) == True{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +fs0: {Nt.Nat.fits(Nat.add(i, s0)) == True{} : Bool}, +ne: {Nat.is_eq(i, n) == False{} : Bool},
  +steps: Sp.Le(1n+A.Sh.r(t), q), h: Al.Found(ds, A.Sh.r(t), ea, Nat.add(i, s0), s, Ag.Find.run(q, y, t, b, Nat.add(i, s0), s, fs)),
  ih: @+v: A.Row() -> {List.length(&2, Nt.Wd, v) == A.Sh.r(t) : Nat} -> @+t1: Nt.State -> Aw.Has(f, Au.Row.puts(v, a), Nt.State.flat(t1)) -> Ended(A.Sh.r(t), t1, Nt.State.flat(t1), At.Els.cut(j, 1n+Nat.add(i, s0), ea), Nat.add(A.Sh.r(t), a), All.run(q, Nt.Wd.arr{y, s0, k0}, 1n+i, n, Nat.add(A.Sh.r(t), a), t, b, t1, fs))) ->
  Ended(A.Sh.r(t), s, f, At.Els.cut(1n+j, Nat.add(i, s0), ea), a, All.run(1n+q, Nt.Wd.arr{y, s0, k0}, i, n, a, t, b, s, fs)):
  (fa, (_, fm)) = found
  (+v, (+get, (+z, (at, +find)))) = h
  (row, held0) = at
  +r = A.Sh.r(t)
  +c = {Ag.memory.cap(ds, f, mem) : Ft.Cap(Sp.Pages.most(), A.Flat.end(f))}
  +held = {held0 : Al.Held(ds, z, r)}
  +len = {L.fst({List.length(&2, Nt.Wd, v) == r : Nat}, A.Row.fine(v), Ae.fine.get(r, ea, Nat.add(i, s0), v, fine, get)) : {List.length(&2, Nt.Wd, v) == r : Nat}}
  all.next(j, q, y, s0, k0, i, n, a, t, b, z, v, ea, s, f, fs, fa, Ft.below(Nat.add(r, a), A.Flat.end(f), c, in), Ft.below(r, A.Flat.end(f), c, K.le.trans(r, Nat.add(r, a), A.Flat.end(f), K.le.add(r, a), in)), fy, f0, fi, fs0, ne, get, find, len,
    Aw.move.run(q, v, z, a, 0n, r, s, f, fs, fm, hf, c, Equal.trans(Nat, Nat.add(List.length(&2, Nt.Wd, v), 0n), List.length(&2, Nt.Wd, v), r, K.add.zero(List.length(&2, Nt.Wd, v)), len), held.off(ds, z, r, a, Nat.add(r, a), held, free.up(ds, a, a, top, Nat.add(r, a), K.le.refl(a), it, free)),
      Al.held.in(ds, f, z, r, Nat.add(r, z), mem, held, K.le.refl(Nat.add(r, z))), in, (%hf : A.Row.in(v, Nt.Flat.ws(_), z); row), (%Equal.sym(Nat, List.length(&2, Nt.Wd, v), r, len) : Sp.Le(1n+_, q); steps)), ih(v, len))

def all.find(+fs: List<&2, Nt.Fun>, h: All.found(fs)) -> Ag.Find.found(fs):
  (_, (a, _)) = h
  a

# LAW: the loop puts the elements from i to n of an array at a
def all.run(k: Nat, m: Nat, +top: Nat, +y: Nat, +s0: Nat, +k0: Nat, +i: Nat, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +x: A.Blk, +ds: List<&2, A.Blk>, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: All.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd},
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +flat: A.Flat.is(f, ds, max), +from: Source(ds, t, b, x, y, ea), +free: Free(ds, a, top), +sum: {Nat.add(m, i) == n : Nat}, +fit: Sp.Le(Nat.add(Nat.mul(m, A.Sh.r(t)), a), top), +te: Sp.Le(top, A.Flat.end(f)),
  +le: Sp.Le(Nat.add(n, s0), A.Els.len(ea)), +steps: Sp.Le(2n+Nat.add(m, A.Flat.end(f)), k)) -> Ended(A.Sh.r(t), s, f, At.Els.cut(m, Nat.add(i, s0), ea), a, All.run(k, Nt.Wd.arr{y, s0, k0}, i, n, a, t, b, s, fs)):
  match k m from:
    case 0n +m0 _:
      K.ff(Ended(A.Sh.r(t), s, f, At.Els.cut(m0, Nat.add(i, s0), ea), a, All.run(0n, Nt.Wd.arr{y, s0, k0}, i, n, a, t, b, s, fs)), steps)
    case 1n+(+q) 0n _:
      %sum : Ended(A.Sh.r(t), s, f, Nil{}, a, All.run(1n+q, Nt.Wd.arr{y, s0, k0}, i, _, a, t, b, s, fs))
      (s, (all.end(s, q, Nt.Wd.arr{y, s0, k0}, i, a, t, b, fs, L.fst(All.code(fs), Sp.And(Ag.Find.found(fs), Aw.Move.found(fs)), found)), filled.none(A.Sh.r(t), s, f, a, hf)))
    case 1n+(+q) 1n+(+j) Tuple{+has, Tuple{+sh, +at}}:
      +end = A.Flat.end(f)
      +r = A.Sh.r(t)
      +a2 = {Nat.add(r, a) : Nat}
      +ei = A.Els.len(ea)
      +se = {L.le.eq(Nat.add(1n+j, i), n, sum) : Sp.Le(Nat.add(1n+j, i), n)}
      +lt = {L.lin([i, n, j], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (se, Unit{}), {==}) : Sp.Le(1n+i, n)}
      +it = {L.lin([a, top, Nat.mul(j, r), r], L.P{L.V{3n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.V{3n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (fit, Unit{}), {==}) : Sp.Le(a2, top)}
      +in = {K.le.trans(a2, top, end, it, te) : Sp.Le(a2, end)}
      +ws = Nt.Flat.ws(f)
      +iss = {Ag.dir.is(ds, f, max, b, x, flat, has) : Al.Block.is(x, b, ws, end)}
      +rd = {Ag.flat.reads(ds, f, max, c, flat) : Ag.Reads(ds, f)}
      +mem = {Ag.reads.memory(ds, f, rd) : Al.Memory(ds, f)}
      +inn = {Al.memory.in(ds, f, mem) : A.Dir.in(ds, ws)}
      +small = {Ac.blk.small(x, b, ws, y, ea, end, iss, at) : Sp.Le(ei, end)}
      all.found(q, j, top, y, s0, k0, i, n, a, ds, t, b, ea, s, f, fs, found, hf, mem, L.snd(A.Sh.fine(t), A.Els.fine(r, ea), Ac.blk.fine(x, t, b, ws, y, ea, end, iss, sh, at)), in, it, free,
        Ag.top.fits(ds, f, y, A.Sh.wd(t, b), mem, Ag.blk.word(x, ds, ws, inn, y, t, b, ea, Ag.reads.linked(ds, f, b, x, rd, has), has, Al.dir.block(ds, ws, b, x, inn, has), sh, at)),
        Ft.below(s0, end, c, L.lin([s0, n, ei, end], L.V{0n}, L.V{3n}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (le, (small, Unit{})), {==})),
        Ft.below(1n+i, end, c, L.lin([i, n, s0, ei, end], L.P{L.C{1n}, L.V{0n}}, L.V{4n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (lt, (le, (small, Unit{}))), {==})),
        Ft.below(Nat.add(i, s0), end, c, L.lin([i, n, s0, ei, end], L.P{L.V{0n}, L.V{2n}}, L.V{4n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (lt, (le, (small, Unit{}))), {==})), M.ne.lt(i, n, lt),
        L.lin([r, a, end, j, q], L.P{L.C{1n}, L.V{0n}}, L.V{4n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.C{2n}, L.P{L.V{3n}, L.V{2n}}}, L.V{4n}}], (in, (steps, Unit{})), {==}),
        Ag.find.run(q, ds, y, t, Nat.add(i, s0), b, x, ea, s, fs, all.find(fs, found), (%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : Ag.Reads(ds, _); rd), (%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : Sp.Le(1n+A.Flat.end(_), q); L.lin([end, j, q], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (steps, Unit{}), {==})), has, sh, at, L.lin([i, n, s0, ei], L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (lt, (le, Unit{})), {==})),
        +v => +len => +t1 => +h1 =>
          +ee = {Equal.sym(Nat, A.Flat.end(Nt.State.flat(t1)), end, Aw.has.end(f, Nt.State.flat(t1), Au.Row.puts(v, a), h1)) : {end == A.Flat.end(Nt.State.flat(t1)) : Nat}}
          all.run(q, j, top, y, s0, k0, 1n+i, n, a2, t, b, x, ds, ea, max, t1, Nt.State.flat(t1), fs, found, {==}, (%ee : Ft.Cap(Sp.Pages.most(), _); c), is.puts(f, ds, max, Au.Row.puts(v, a), Nt.State.flat(t1), a, a2, h1, Au.row.inside(r, v, a, a, a2, len, K.le.refl(a), K.le.refl(a2)), free.up(ds, a, a, top, a2, K.le.refl(a), it, free), flat), (has, (sh, at)),
            free.up(ds, a, a2, top, top, L.le.up(r, a), K.le.refl(top), free), Equal.trans(Nat, Nat.add(j, 1n+i), Nat.add(1n+j, i), n, K.add.succ(j, i), sum),
            L.lin([Nat.mul(j, r), r, a, top], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}], (fit, Unit{}), {==}), (%ee : Sp.Le(top, _); te), le, (%ee : Sp.Le(2n+Nat.add(j, _), q); steps)))
