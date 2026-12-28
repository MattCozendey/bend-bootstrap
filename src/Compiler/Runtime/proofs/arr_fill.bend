# arrays: the loops that put elements in new memory
# =================================================

import Base
import ../../../Shared/proofs/kit.bend as K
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
import ./gc_num.bend as Gn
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

# the loop goes on after one element
def ended.step(+r: Nat, +s: Nt.State, +t1: Nt.State, +f: Nt.Wd, +v: A.Row(), +es: List<&2, A.Row()>, +a: Nat, +u: Nt.Res, +z: Nt.Res, +len: {List.length(&2, Nt.Wd, v) == r : Nat}, m1: As.Moves(s, t1), h1: Aw.Has(f, Au.Row.puts(v, a), Nt.State.flat(t1)),
  h: Ended(r, t1, Nt.State.flat(t1), es, Nat.add(r, a), u), g: @+x: Nt.Res -> {u == x : Nt.Res} -> {z == x : Nt.Res}) -> Ended(r, s, f, Con{v, es}, a, z):
  (+t, (e, fd)) = h
  (t, (g(Nt.Res.ret{Nt.Wd.num{0n}, t}, e), filled.step(r, s, t1, t, f, v, es, a, len, m1, h1, fd)))

def sum.next(+j: Nat, +r: Nat, +a: Nat, +e: Nat, h: {Nat.add(Nat.mul(1n+j, r), a) == e : Nat}) -> {Nat.add(Nat.mul(j, r), Nat.add(r, a)) == e : Nat}:
  Equal.trans(Nat, Nat.add(Nat.mul(j, r), Nat.add(r, a)), Nat.add(Nat.mul(1n+j, r), a), e, L.ring([Nat.mul(j, r), r, a], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, {==}, {==}), h)

def Fill.slow() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.array.put(), [Rt.L(0n), Rt.L(1n), Rt.N(0n), Rt.L(3n)], Rt.Go(Rt.Rt.array.fill(), [Rt.L(0n), Rt.Plus(Rt.L(1n), Rt.L(3n)), Rt.L(2n), Rt.L(3n)])}

def Fill.go(+k: Nat) -> Nt.Ins:
  Rt.Go(Rt.Rt.array.fill(), [Rt.L(0n), Rt.Plus(Rt.L(1n), Rt.N(k)), Rt.L(2n), Rt.L(3n)])

def Fill.rows() -> Nt.Ins:
  Rt.Fill.widths([5n, 2n, 4n, 3n, 1n, 6n, 7n, 8n], Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Fill.slow())

def Fill.scalar() -> Nt.Ins:
  Rt.Eq(Rt.L(3n), Rt.N(1n), Rt.Lt(Rt.L(2n), Rt.Plus(Rt.L(1n), Rt.N(4n)), Rt.Fill.words(1n, 0n, Rt.L(0n), Rt.L(1n), Fill.go(1n)), Rt.Fill.words(4n, 0n, Rt.L(0n), Rt.L(1n), Fill.go(4n))), Fill.slow())

# the code of the loop after the test of its end
def Fill.after() -> Nt.Ins:
  Rt.If1(Nt.Test.ptr{}, Rt.L(0n), Fill.rows(), Fill.scalar())

# a turn of the loop that does not end it
def fill.does(s: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>},
  +ne: {Nat.is_eq(a, e) == False{} : Bool}, h: D.Does(Fill.after(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u)) -> {Fill.run(1n+q, v, a, e, r, s, fs) == u : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D.fun.run(Rt.Fun.array.fill(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], Nt.State{m, gs, pages, max, oks}, fs, u, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(a, e), False{}, ne), h)})

# the loop goes on from k words on
def go.does(s: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat, +k: Nat, +fs: List<&2, Nt.Fun>, +fa: {Nt.Nat.fits(Nat.add(k, a)) == True{} : Bool}) ->
  D.Does(Fill.go(k), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, Fill.run(q, v, Nat.add(k, a), e, r, s, fs)):
  match s:
    case Nt.State{_, _, _, _, _}:
      +an = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{k})
      ([v, Nt.Wd.adr{Nat.add(k, a)}, Nt.Wd.adr{e}, Nt.Wd.num{r}], (Ao.cons(Some{v}, v, Nt.Wds.cons(an, Some{[Nt.Wd.adr{e}, Nt.Wd.num{r}]}), [Nt.Wd.adr{Nat.add(k, a)}, Nt.Wd.adr{e}, Nt.Wd.num{r}], {==},
        Ao.cons(an, Nt.Wd.adr{Nat.add(k, a)}, Some{[Nt.Wd.adr{e}, Nt.Wd.num{r}]}, [Nt.Wd.adr{e}, Nt.Wd.num{r}], Ao.plus(a, k, Nat.add(k, a), {==}, fa), {==})), {==}))

# Rt.array.put, then the loop
def slow.does(s: Nt.State, t1: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +fa: {Nt.Nat.fits(Nat.add(r, a)) == True{} : Bool},
  +put: {Aw.Set.run(q, v, a, 0n, r, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, t1} : Nt.Res}) -> D.Does(Fill.slow(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, Fill.run(q, v, Nat.add(r, a), e, r, t1, fs)):
  match s t1:
    case Nt.State{_, _, _, _, _} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      +an = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{r})
      ([v, Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.num{r}], (Nt.Wd.num{0n}, (Nt.State{m1, gs1, pages1, max1, oks1}, ({==}, (put,
        ([v, Nt.Wd.adr{Nat.add(r, a)}, Nt.Wd.adr{e}, Nt.Wd.num{r}], (Ao.cons(Some{v}, v, Nt.Wds.cons(an, Some{[Nt.Wd.adr{e}, Nt.Wd.num{r}]}), [Nt.Wd.adr{Nat.add(r, a)}, Nt.Wd.adr{e}, Nt.Wd.num{r}], {==},
          Ao.cons(an, Nt.Wd.adr{Nat.add(r, a)}, Some{[Nt.Wd.adr{e}, Nt.Wd.num{r}]}, [Nt.Wd.adr{e}, Nt.Wd.num{r}], Ao.plus(a, r, Nat.add(r, a), {==}, fa), {==})), {==})))))))

# v is a row
def after.ptr(s: Nt.State, +q: Nat, +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +a: Nat, +e: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +u: Nt.Res,
  h: D.Does(Fill.rows(), q, [Nt.Wd.ptr{t, d, b, ou}, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u)) -> D.Does(Fill.after(), q, [Nt.Wd.ptr{t, d, b, ou}, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u):
  match s:
    case Nt.State{_, _, _, _, _}:
      Inl{({==}, h)}

# v is a scalar
def after.one(s: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +np: {Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  h: D.Does(Fill.scalar(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u)) -> D.Does(Fill.after(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u):
  match s:
    case Nt.State{_, _, _, _, _}:
      Inr{(np, h)}

# a row of k fields, k from 1 to 8, is written with no call
def rows.hit(s: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +k: Nat, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +lo: Sp.Le(1n, k), +hi: Sp.Le(k, 8n),
  h: D.Does(Rt.Fill.row(k, 0n, Rt.L(0n), Rt.L(1n), Fill.go(k)), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{k}], s, fs, u)) -> D.Does(Fill.rows(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{k}], s, fs, u):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      match k:
        case 0n:
          K.ff(D.Does(Fill.rows(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{0n}], Nt.State{m, gs, pages, max, oks}, fs, u), lo)
        case 1n:
          Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, h)})})})})}
        case 2n:
          Inr{({==}, Inl{({==}, h)})}
        case 3n:
          Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, h)})})})}
        case 4n:
          Inr{({==}, Inr{({==}, Inl{({==}, h)})})}
        case 5n:
          Inl{({==}, h)}
        case 6n:
          Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, h)})})})})})}
        case 7n:
          Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, h)})})})})})})}
        case 8n:
          Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, h)})})})})})})})}
        case 9n+(+p):
          K.ff(D.Does(Fill.rows(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{9n+p}], Nt.State{m, gs, pages, max, oks}, fs, u), hi)

def ne.big(+r: Nat, +k: Nat, +ge: Sp.Le(9n, r), +le: Sp.Le(k, 8n)) -> {Some{Nat.is_eq(r, k)} == Some{False{}} : Maybe<&2, Bool>}:
  O.some(Bool, Nat.is_eq(r, k), False{}, Equal.trans(Bool, Nat.is_eq(r, k), Nat.is_eq(k, r), False{}, M.eq.flip(r, k),
    M.ne.lt(k, r, L.lin([r, k], L.P{L.C{1n}, L.V{1n}}, L.V{0n}, [L.F{L.C{9n}, L.V{0n}}, L.F{L.V{1n}, L.C{8n}}], (ge, (le, Unit{})), {==}))))

# a row of more fields: Rt.array.put
def rows.miss(s: Nt.State, +q: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +ge: Sp.Le(9n, r),
  h: D.Does(Fill.slow(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u)) -> D.Does(Fill.rows(), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u):
  match s:
    case Nt.State{_, _, _, _, _}:
      Inr{(ne.big(r, 5n, ge, {==}), Inr{(ne.big(r, 2n, ge, {==}), Inr{(ne.big(r, 4n, ge, {==}), Inr{(ne.big(r, 3n, ge, {==}), Inr{(ne.big(r, 1n, ge, {==}), Inr{(ne.big(r, 6n, ge, {==}), Inr{(ne.big(r, 7n, ge, {==}), Inr{(ne.big(r, 8n, ge, {==}), h)})})})})})})})}

# the word x of the locals at a + j, then d0
def put.does(s: Nt.State, +x: Nt.Exp, +j: Nat, +y: Nt.Wd, +d0: Nt.Ins, +q: Nat, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, -u: Nt.Res, +hf: {Nt.State.flat(s) == f : Nt.Wd},
  +fz: {Nt.Nat.fits(Nat.add(j, a)) == True{} : Bool}, +in: Ao.In(f, Nat.add(j, a)), +hx: {Nt.State.exp(s, x, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}]) == Some{y} : Maybe<&2, Nt.Wd>},
  h: D.Does(d0, q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], Ao.With(s, Ao.Wrote(f, Nat.add(j, a), y)), fs, u)) -> D.Does(Rt.Put(Rt.Plus(Rt.L(1n), Rt.N(j)), x, d0), q, [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +s0 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +z = Nat.add(j, a)
      (y, (Ao.With(s0, Ao.Wrote(f, z, y)), (hx, (Ao.store(s0, f, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{j}), z, y, hf, Ao.plus(a, j, z, {==}, fz), in), h))))

def exp.v(s: Nt.State, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat) -> {Nt.State.exp(s, Rt.L(0n), [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}]) == Some{v} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

# the field j of the row at b
def field.row(s: Nt.State, +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +a: Nat, +e: Nat, +r: Nat, +j: Nat, +y: Nt.Wd, +fb: {Nt.Nat.fits(b) == True{} : Bool}, +fy: {Nt.Nat.fits(Nat.add(j, b)) == True{} : Bool},
  h: {Aw.State.at(s, Nat.add(j, b)) == Some{y} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(s, Nt.Exp.load{Rt.Plus(Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Rt.N(j)), 0n}, [Nt.Wd.ptr{t, d, b, ou}, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}]) == Some{y} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{+m, _, +pages, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{t, d, b, ou}, Nt.Wd.none{}), Some{Nt.Wd.num{j}}), Some{Nt.Wd.adr{Nat.add(j, b)}},
        Ao.op.at(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{t, d, b, ou}, Nt.Wd.none{}), Some{Nt.Wd.num{j}}, Nt.Wd.adr{b}, Nt.Wd.num{j}, Some{Nt.Wd.adr{Nat.add(j, b)}}, O.fit.yes(Nt.Wd.adr{b}, Nt.Nat.fits(b), fb), {==}, Ao.plus(b, j, Nat.add(j, b), {==}, fy))) :
        {Nt.Exp.load.run(m, pages, _, 0n) == Some{y} : Maybe<&2, Nt.Wd>}
      h

def has.none(+s: Nt.State, +f: Nt.Wd, hf: {Nt.State.flat(s) == f : Nt.Wd}) -> Aw.Has(f, Nil{}, Nt.State.flat(s)):
  %hf : Aw.Has(_, Nil{}, Nt.State.flat(s))
  ({==}, {==})

# the run of c0 after the fields w of the row at b, the field j on, are written at a, the word j on
def Row.did(w: List<&2, Nt.Wd>, +j: Nat, +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +a: Nat, +e: Nat, +r: Nat, +c0: Nt.Ins, +q: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, -g: Nt.State -> Nt.Res) -> Data:
  Hp.Ex(Nt.State, t1 => Sp.And(As.Moves(s, t1), Sp.And(Aw.Has(f, Au.Row.puts(w, Nat.add(j, a)), Nt.State.flat(t1)),
    D.Does(Rt.Fill.row(List.length(&2, Nt.Wd, w), j, Rt.L(0n), Rt.L(1n), c0), q, [Nt.Wd.ptr{t, d, b, ou}, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, g(t1)))))

def row.cons(+y: Nt.Wd, +rest: List<&2, Nt.Wd>, +j: Nat, +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +a: Nat, +e: Nat, +r: Nat, +c0: Nt.Ins, +q: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, -g: Nt.State -> Nt.Res,
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +fb: {Nt.Nat.fits(b) == True{} : Bool}, +fy: {Nt.Nat.fits(Nat.add(j, b)) == True{} : Bool}, +at: {Aw.State.at(s, Nat.add(j, b)) == Some{y} : Maybe<&2, Nt.Wd>},
  +fz: {Nt.Nat.fits(Nat.add(j, a)) == True{} : Bool}, +inz: Ao.In(f, Nat.add(j, a)), +ih: Row.did(rest, 1n+j, t, d, ou, b, a, e, r, c0, q, Ao.With(s, Ao.Wrote(f, Nat.add(j, a), y)), Ao.Wrote(f, Nat.add(j, a), y), fs, g)) ->
  Row.did(Con{y, rest}, j, t, d, ou, b, a, e, r, c0, q, s, f, fs, g):
  (+t1, (+mv, (+has, +does))) = ih
  +g1 = Ao.Wrote(f, Nat.add(j, a), y)
  (t1, (As.moves.trans(s, Ao.With(s, g1), t1, As.moves.with(s, g1), mv), (has, put.does(s, Nt.Exp.load{Rt.Plus(Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Rt.N(j)), 0n}, j, y, Rt.Fill.row(List.length(&2, Nt.Wd, rest), 1n+j, Rt.L(0n), Rt.L(1n), c0), q, Nt.Wd.ptr{t, d, b, ou}, a, e, r, f, fs, g(t1),
    hf, fz, inz, field.row(s, t, d, ou, b, a, e, r, j, y, fb, fy, at), does))))

# the fields w of the row at b, the field j on, are written at a, the word j on; then c0
def row.does(w: List<&2, Nt.Wd>, +j: Nat, +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +a: Nat, +e: Nat, +r: Nat, +c0: Nt.Ins, +q: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, -g: Nt.State -> Nt.Res,
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +lo: Sp.Le(2n, b), +fb: {Nt.Nat.fits(b) == True{} : Bool},
  +hi: Sp.Le(Nat.add(List.length(&2, Nt.Wd, w), Nat.add(j, a)), A.Flat.end(f)), +in: Aw.Cells(s, w, Nat.add(j, b)), h: @+x: Nt.State -> D.Does(c0, q, [Nt.Wd.ptr{t, d, b, ou}, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], x, fs, g(x))) ->
  Row.did(w, j, t, d, ou, b, a, e, r, c0, q, s, f, fs, g):
  match w in:
    case Nil{} _:
      (s, (As.moves.refl(s), (has.none(s, f, hf), h(s))))
    case Con{+y, +rest} Tuple{Tuple{+fy, +at}, +more}:
      +n = List.length(&2, Nt.Wd, rest)
      +end = A.Flat.end(f)
      +z = Nat.add(j, a)
      +g1 = Ao.Wrote(f, z, y)
      +s1 = Ao.With(s, g1)
      +inz = {L.lin([n, z, end], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (hi, Unit{}), {==}) : Ao.In(f, z)}
      +fz = {Ft.below(z, end, c, L.lin([n, z, end], L.V{1n}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (hi, Unit{}), {==})) : {Nt.Nat.fits(z) == True{} : Bool}}
      +hi1 = {(%Aw.wrote.end(f, z, y) : Sp.Le(Nat.add(n, Nat.add(1n+j, a)), _); L.lin([n, z, end], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (hi, Unit{}), {==})) : Sp.Le(Nat.add(n, Nat.add(1n+j, a)), A.Flat.end(g1))}
      +lo1 = {L.lin([b, j], L.C{2n}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, [L.F{L.C{2n}, L.V{0n}}], (lo, Unit{}), {==}) : Sp.Le(2n, 1n+Nat.add(j, b))}
      row.cons(y, rest, j, t, d, ou, b, a, e, r, c0, q, s, f, fs, g, hf, fb, fy, at, fz, inz,
        row.does(rest, 1n+j, t, d, ou, b, a, e, r, c0, q, s1, g1, fs, g, Ao.flat.with(s, g1), (%Aw.wrote.end(f, z, y) : Ft.Cap(Sp.Pages.most(), _); c), lo, fb, hi1,
          Aw.cells.moves(s, s1, rest, 1n+Nat.add(j, b), lo1, As.moves.with(s, g1), more), h))

# a turn of the loop writes ps, and the loop goes on from b in t1
def Stepped(+q: Nat, +v: Nt.Wd, +a: Nat, +b: Nat, +e: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +ps: List<&2, Am.Put>, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Nt.State, t1 => Sp.And(As.Moves(s, t1), Sp.And(Aw.Has(f, ps, Nt.State.flat(t1)), {Fill.run(1n+q, v, a, e, r, s, fs) == Fill.run(q, v, b, e, r, t1, fs) : Nt.Res})))

# a row of 8 fields or less: no call
def ptr.rows(+q: Nat, +w: A.Row(), +a: Nat, +e: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +fd: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>},
  +len: {List.length(&2, Nt.Wd, w) == r : Nat}, +one: Sp.Le(1n, r), +ne: {Nat.is_eq(a, e) == False{} : Bool}, +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +le8: Sp.Le(r, 8n),
  +x: Row.did(w, 0n, t, d, ou, b, a, e, r, Fill.go(r), q, s, f, fs, y => Fill.run(q, Nt.Wd.ptr{t, d, b, ou}, Nat.add(r, a), e, r, y, fs))) -> Stepped(q, Nt.Wd.ptr{t, d, b, ou}, a, Nat.add(r, a), e, r, s, f, Au.Row.puts(w, a), fs):
  (+t1, (+mv, (+has, +does))) = x
  +p = {Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}
  +u = Fill.run(q, p, Nat.add(r, a), e, r, t1, fs)
  +row = {(%len : D.Does(Rt.Fill.row(_, 0n, Rt.L(0n), Rt.L(1n), Fill.go(r)), q, [p, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u); does) : D.Does(Rt.Fill.row(r, 0n, Rt.L(0n), Rt.L(1n), Fill.go(r)), q, [p, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}], s, fs, u)}
  (t1, (mv, (has, fill.does(s, q, p, a, e, r, fs, u, fd, ne, after.ptr(s, q, t, d, ou, b, a, e, r, fs, u, rows.hit(s, q, p, a, e, r, fs, u, one, le8, row))))))

# a row of more fields: Rt.array.put
def ptr.slow(+q: Nat, +w: A.Row(), +a: Nat, +e: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +fd: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>},
  +ne: {Nat.is_eq(a, e) == False{} : Bool}, +fa: {Nt.Nat.fits(Nat.add(r, a)) == True{} : Bool}, +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +ge9: Sp.Le(1n+8n, r),
  +x: Aw.Did(s, f, Au.Row.puts(w, a), Aw.Set.run(q, Nt.Wd.ptr{t, d, b, ou}, a, 0n, r, s, fs))) -> Stepped(q, Nt.Wd.ptr{t, d, b, ou}, a, Nat.add(r, a), e, r, s, f, Au.Row.puts(w, a), fs):
  (+t1, (+e0, (+m1, +h1))) = x
  +p = {Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}
  +u = Fill.run(q, p, Nat.add(r, a), e, r, t1, fs)
  (t1, (m1, (h1, fill.does(s, q, p, a, e, r, fs, u, fd, ne, after.ptr(s, q, t, d, ou, b, a, e, r, fs, u, rows.miss(s, q, p, a, e, r, fs, u, ge9, slow.does(s, t1, q, p, a, e, r, fs, fa, e0)))))))

# a turn of the loop over rows
def ptr.or(+q: Nat, +w: A.Row(), +a: Nat, +e: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Fill.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +len: {List.length(&2, Nt.Wd, w) == r : Nat}, +one: Sp.Le(1n, r), +ne: {Nat.is_eq(a, e) == False{} : Bool}, +in: Sp.Le(Nat.add(r, a), A.Flat.end(f)), +fa: {Nt.Nat.fits(Nat.add(r, a)) == True{} : Bool}, +steps: Sp.Le(1n+r, q),
  +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +lo: Sp.Le(2n, b), +fb: {Nt.Nat.fits(b) == True{} : Bool}, +cs: Aw.Cells(s, w, b), o: Sp.Alt(Sp.Le(r, 8n), Sp.Le(1n+8n, r))) -> Stepped(q, Nt.Wd.ptr{t, d, b, ou}, a, Nat.add(r, a), e, r, s, f, Au.Row.puts(w, a), fs):
  match o:
    case Inl{+le8}:
      ptr.rows(q, w, a, e, r, s, f, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), len, one, ne, t, d, ou, b, le8,
        row.does(w, 0n, t, d, ou, b, a, e, r, Fill.go(r), q, s, f, fs, y => Fill.run(q, Nt.Wd.ptr{t, d, b, ou}, Nat.add(r, a), e, r, y, fs), hf, c, lo, fb,
          (%Equal.sym(Nat, List.length(&2, Nt.Wd, w), r, len) : Sp.Le(Nat.add(_, a), A.Flat.end(f)); in), cs, +x => go.does(x, q, Nt.Wd.ptr{t, d, b, ou}, a, e, r, r, fs, fa)))
    case Inr{+ge9}:
      ptr.slow(q, w, a, e, r, s, f, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), ne, fa, t, d, ou, b, ge9,
        Aw.set.run(q, Nt.Wd.ptr{t, d, b, ou}, w, a, r, s, f, fs, L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), hf, c, len, in, steps, Inr{(t, (d, (b, (ou, ({==}, ((lo, fb), cs))))))}))

def ptr.step(+q: Nat, +v: Nt.Wd, +w: A.Row(), +a: Nat, +e: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Fill.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +len: {List.length(&2, Nt.Wd, w) == r : Nat}, +one: Sp.Le(1n, r), +ne: {Nat.is_eq(a, e) == False{} : Bool}, +in: Sp.Le(Nat.add(r, a), A.Flat.end(f)), +fa: {Nt.Nat.fits(Nat.add(r, a)) == True{} : Bool}, +steps: Sp.Le(1n+r, q),
  +t: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +ev: {v == Nt.Wd.ptr{t, d, b, ou} : Nt.Wd}, +lo: Sp.Le(2n, b), +fb: {Nt.Nat.fits(b) == True{} : Bool}, +cs: Aw.Cells(s, w, b)) -> Stepped(q, v, a, Nat.add(r, a), e, r, s, f, Au.Row.puts(w, a), fs):
  %Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, d, b, ou}, ev) : Stepped(q, _, a, Nat.add(r, a), e, r, s, f, Au.Row.puts(w, a), fs)
  ptr.or(q, w, a, e, r, s, f, fs, found, hf, c, len, one, ne, in, fa, steps, t, d, ou, b, lo, fb, cs, M.le.or(r, 8n))

def test.one(s: Nt.State, +v: Nt.Wd, +a: Nat, +e: Nat) -> {Nt.State.test(s, Nt.Test.eq{}, Rt.L(3n), Rt.N(1n), [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{1n}]) == Some{True{}} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def test.lt(s: Nt.State, +v: Nt.Wd, +a: Nat, +e: Nat, +r: Nat, +f4: {Nt.Nat.fits(4n+a) == True{} : Bool}, +o: Bool, h: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{e}, Nt.Wd.adr{4n+a}) == Some{o} : Maybe<&2, Bool>}) ->
  {Nt.State.test(s, Nt.Test.lt{}, Rt.L(2n), Rt.Plus(Rt.L(1n), Rt.N(4n)), [v, Nt.Wd.adr{a}, Nt.Wd.adr{e}, Nt.Wd.num{r}]) == Some{o} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.adr{e}}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{4n}), Nt.Wd.adr{e}, Nt.Wd.adr{4n+a}, Some{o}, {==}, Ao.plus(a, 4n, 4n+a, {==}, f4), h)

# the memory g after the write of y at x is in the state s with it
def has.wrote(s: Nt.State, +g: Nt.Wd, +x: Nat, +y: Nt.Wd) -> Aw.Has(g, [Am.Put{x, y}], Nt.State.flat(Ao.With(s, Ao.Wrote(g, x, y)))):
  %Equal.sym(Nt.Wd, Nt.State.flat(Ao.With(s, Ao.Wrote(g, x, y))), Ao.Wrote(g, x, y), Ao.flat.with(s, Ao.Wrote(g, x, y))) : Aw.Has(g, [Am.Put{x, y}], _)
  ({==}, {==})

def three.nat() -> {U32.to_nat(3) == 3n : Nat}:
  {==}

def few.three() -> Sp.Le(3n, U32.to_nat(Sp.Ask.most())):
  %Equal.sym(Nat, U32.to_nat(3), 3n, three.nat()) : Sp.Le(_, U32.to_nat(Sp.Ask.most()))
  Gn.lit.le(3, Sp.Ask.most(), {==})

def one.ask(+a: Nat, +e: Nat, +end: Nat, +ask: Nat, +lo1: Sp.Le(1n+a, e), +hi: Sp.Le(e, end), +k: Sp.Le(3n, ask)) -> Sp.Le(4n+a, Nat.add(ask, Nat.add(end, end))):
  L.lin([a, e, end, ask], L.P{L.C{4n}, L.V{0n}}, L.P{L.V{3n}, L.P{L.V{2n}, L.V{2n}}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.C{3n}, L.V{3n}}], (lo1, (hi, (k, Unit{}))), {==})

# a scalar, when the end is less than four words away: one write
def scalar.one(+s: Nt.State, +q: Nat, +v: Nt.Wd, +w: A.Row(), +a: Nat, +e: Nat, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +ew: {w == [v] : List<&2, Nt.Wd>}, +np: {Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +ne: {Nat.is_eq(a, e) == False{} : Bool}, +lo1: Sp.Le(1n+a, e), +lt: Sp.Le(1n+e, 4n+a), +hi: Sp.Le(e, A.Flat.end(f))) ->
  Stepped(q, v, a, Nat.add(1n, a), e, 1n, s, f, Au.Row.puts(w, a), fs):
  +end = A.Flat.end(f)
  +g1 = Ao.Wrote(f, a, v)
  +s1 = Ao.With(s, g1)
  +u = Fill.run(q, v, Nat.add(1n, a), e, 1n, s1, fs)
  +f4 = Ft.near(4n+a, end, c, one.ask(a, e, end, U32.to_nat(Sp.Ask.most()), lo1, hi, few.three()))
  +in1 = {K.le.trans(1n+a, e, end, lo1, hi) : Sp.Le(1n+a, end)}
  +d1 = go.does(s1, q, v, a, e, 1n, 1n, fs, Ft.below(1n+a, end, c, in1))
  +d0 = put.does(s, Rt.L(0n), 0n, v, Fill.go(1n), q, v, a, e, 1n, f, fs, u, hf, Ft.below(a, end, c, L.lin([a, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (in1, Unit{}), {==})), in1, exp.v(s, v, a, e, 1n), d1)
  +eq = fill.does(s, q, v, a, e, 1n, fs, u, found, ne, after.one(s, q, v, a, e, 1n, fs, u, np, Inl{(test.one(s, v, a, e), Inl{(test.lt(s, v, a, e, 1n, f4, True{}, O.lt.yes(e, 4n+a, lt)), d0)})}))
  (s1, (As.moves.with(s, g1), ((%Equal.sym(List<&2, Nt.Wd>, w, [v], ew) : Aw.Has(f, Au.Row.puts(_, a), Nt.State.flat(s1)); has.wrote(s, f, a, v)), eq)))

# a scalar, when the end is four words away or more: four writes
def fill.four(+i: Nat, +q: Nat, +v: Nt.Wd, +w: A.Row(), +a: Nat, +e: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +len: {List.length(&2, Nt.Wd, w) == 1n : Nat}, +ew: {w == [v] : List<&2, Nt.Wd>}, +np: {Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +ne: {Nat.is_eq(a, e) == False{} : Bool}, +le4: Sp.Le(4n+a, e), +hi: Sp.Le(e, A.Flat.end(f)),
  ih: @+t: Nt.State -> As.Moves(s, t) -> {A.Flat.end(Nt.State.flat(t)) == A.Flat.end(f) : Nat} -> Ended(1n, t, Nt.State.flat(t), At.Els.all(i, w), 4n+a, Fill.run(q, v, 4n+a, e, 1n, t, fs))) ->
  Ended(1n, s, f, At.Els.all(4n+i, w), a, Fill.run(1n+q, v, a, e, 1n, s, fs)):
  +end = A.Flat.end(f)
  +g1 = Ao.Wrote(f, a, v)
  +s1 = Ao.With(s, g1)
  +g2 = Ao.Wrote(g1, 1n+a, v)
  +s2 = Ao.With(s1, g2)
  +g3 = Ao.Wrote(g2, 2n+a, v)
  +s3 = Ao.With(s2, g3)
  +g4 = Ao.Wrote(g3, 3n+a, v)
  +s4 = Ao.With(s3, g4)
  +u = Fill.run(q, v, 4n+a, e, 1n, s4, fs)
  +z = Fill.run(1n+q, v, a, e, 1n, s, fs)
  +in0 = {L.lin([a, e, end], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}], (le4, (hi, Unit{})), {==}) : Ao.In(f, a)}
  +in1 = {L.lin([a, e, end], L.P{L.C{2n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}], (le4, (hi, Unit{})), {==}) : Sp.Le(2n+a, end)}
  +in2 = {L.lin([a, e, end], L.P{L.C{3n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}], (le4, (hi, Unit{})), {==}) : Sp.Le(3n+a, end)}
  +in3 = {K.le.trans(4n+a, e, end, le4, hi) : Sp.Le(4n+a, end)}
  +f0 = Ft.below(a, end, c, L.lin([a, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (in0, Unit{}), {==}))
  +f1 = Ft.below(1n+a, end, c, in0)
  +f2 = Ft.below(2n+a, end, c, in1)
  +f3 = Ft.below(3n+a, end, c, in2)
  +f4 = Ft.below(4n+a, end, c, in3)
  +h1 = Ao.flat.with(s, g1)
  +h2 = Ao.flat.with(s1, g2)
  +h3 = Ao.flat.with(s2, g3)
  +h4 = Ao.flat.with(s3, g4)
  +d4 = go.does(s4, q, v, a, e, 1n, 4n, fs, f4)
  +d3 = put.does(s3, Rt.L(0n), 3n, v, Fill.go(4n), q, v, a, e, 1n, g3, fs, u, h3, f3, (in3 : Ao.In(g3, 3n+a)), exp.v(s3, v, a, e, 1n), d4)
  +d2 = put.does(s2, Rt.L(0n), 2n, v, Rt.Fill.words(1n, 3n, Rt.L(0n), Rt.L(1n), Fill.go(4n)), q, v, a, e, 1n, g2, fs, u, h2, f2, (in2 : Ao.In(g2, 2n+a)), exp.v(s2, v, a, e, 1n), d3)
  +d1 = put.does(s1, Rt.L(0n), 1n, v, Rt.Fill.words(2n, 2n, Rt.L(0n), Rt.L(1n), Fill.go(4n)), q, v, a, e, 1n, g1, fs, u, h1, f1, (in1 : Ao.In(g1, 1n+a)), exp.v(s1, v, a, e, 1n), d2)
  +d0 = put.does(s, Rt.L(0n), 0n, v, Rt.Fill.words(3n, 1n, Rt.L(0n), Rt.L(1n), Fill.go(4n)), q, v, a, e, 1n, f, fs, u, hf, f0, in0, exp.v(s, v, a, e, 1n), d1)
  +eq = fill.does(s, q, v, a, e, 1n, fs, u, found, ne, after.one(s, q, v, a, e, 1n, fs, u, np, Inl{(test.one(s, v, a, e), Inr{(test.lt(s, v, a, e, 1n, f4, False{}, O.lt.no(e, 4n+a, le4)), d0)})}))
  +ew1 = Equal.sym(List<&2, Nt.Wd>, w, [v], ew)
  +w0 = {(%ew1 : Aw.Has(f, Au.Row.puts(_, a), Nt.State.flat(s1)); has.wrote(s, f, a, v)) : Aw.Has(f, Au.Row.puts(w, a), Nt.State.flat(s1))}
  +w1 = {(%ew1 : Aw.Has(Nt.State.flat(s1), Au.Row.puts(_, 1n+a), Nt.State.flat(s2)); (%Equal.sym(Nt.Wd, Nt.State.flat(s1), g1, h1) : Aw.Has(_, [Am.Put{1n+a, v}], Nt.State.flat(s2)); has.wrote(s1, g1, 1n+a, v))) : Aw.Has(Nt.State.flat(s1), Au.Row.puts(w, 1n+a), Nt.State.flat(s2))}
  +w2 = {(%ew1 : Aw.Has(Nt.State.flat(s2), Au.Row.puts(_, 2n+a), Nt.State.flat(s3)); (%Equal.sym(Nt.Wd, Nt.State.flat(s2), g2, h2) : Aw.Has(_, [Am.Put{2n+a, v}], Nt.State.flat(s3)); has.wrote(s2, g2, 2n+a, v))) : Aw.Has(Nt.State.flat(s2), Au.Row.puts(w, 2n+a), Nt.State.flat(s3))}
  +w3 = {(%ew1 : Aw.Has(Nt.State.flat(s3), Au.Row.puts(_, 3n+a), Nt.State.flat(s4)); (%Equal.sym(Nt.Wd, Nt.State.flat(s3), g3, h3) : Aw.Has(_, [Am.Put{3n+a, v}], Nt.State.flat(s4)); has.wrote(s3, g3, 3n+a, v))) : Aw.Has(Nt.State.flat(s3), Au.Row.puts(w, 3n+a), Nt.State.flat(s4))}
  +m4 = As.moves.trans(s, s1, s4, As.moves.with(s, g1), As.moves.trans(s1, s2, s4, As.moves.with(s1, g2), As.moves.trans(s2, s3, s4, As.moves.with(s2, g3), As.moves.with(s3, g4))))
  +e4 = {Equal.cong(Nt.Wd, Nat, x => A.Flat.end(x), Nt.State.flat(s4), g4, h4) : {A.Flat.end(Nt.State.flat(s4)) == A.Flat.end(f) : Nat}}
  +x4 = ih(s4, m4, e4)
  +x3 = ended.step(1n, s3, s4, Nt.State.flat(s3), w, At.Els.all(i, w), 3n+a, u, u, len, As.moves.with(s3, g4), w3, x4, +x => h => h)
  +x2 = ended.step(1n, s2, s3, Nt.State.flat(s2), w, At.Els.all(1n+i, w), 2n+a, u, u, len, As.moves.with(s2, g3), w2, x3, +x => h => h)
  +x1 = ended.step(1n, s1, s2, Nt.State.flat(s1), w, At.Els.all(2n+i, w), 1n+a, u, u, len, As.moves.with(s1, g2), w1, x2, +x => h => h)
  ended.step(1n, s, s1, f, w, At.Els.all(3n+i, w), a, u, z, len, As.moves.with(s, g1), w0, x1, +x => h => Equal.trans(Nt.Res, z, u, x, eq, h))

def fill.next(+j: Nat, +q: Nat, +v: Nt.Wd, +w: A.Row(), +a: Nat, +e: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +len: {List.length(&2, Nt.Wd, w) == r : Nat},
  +one: Stepped(q, v, a, Nat.add(r, a), e, r, s, f, Au.Row.puts(w, a), fs),
  ih: @+t: Nt.State -> As.Moves(s, t) -> {A.Flat.end(Nt.State.flat(t)) == A.Flat.end(f) : Nat} -> Ended(r, t, Nt.State.flat(t), At.Els.all(j, w), Nat.add(r, a), Fill.run(q, v, Nat.add(r, a), e, r, t, fs))) ->
  Ended(r, s, f, At.Els.all(1n+j, w), a, Fill.run(1n+q, v, a, e, r, s, fs)):
  (+t1, (+m1, (+h1, +eq))) = one
  ended.step(r, s, t1, f, w, At.Els.all(j, w), a, Fill.run(q, v, Nat.add(r, a), e, r, t1, fs), Fill.run(1n+q, v, a, e, r, s, fs), len, m1, h1, ih(t1, m1, Aw.has.end(f, Nt.State.flat(t1), Au.Row.puts(w, a), h1)),
    +x => h => Equal.trans(Nt.Res, Fill.run(1n+q, v, a, e, r, s, fs), Fill.run(q, v, Nat.add(r, a), e, r, t1, fs), x, eq, h))

# a turn of the loop over rows
def fill.ptr(+j: Nat, +q: Nat, +v: Nt.Wd, +w: A.Row(), +a: Nat, +e: Nat, +r: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Fill.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +len: {List.length(&2, Nt.Wd, w) == r : Nat}, +one: Sp.Le(1n, r), +sum: {Nat.add(Nat.mul(1n+j, r), a) == e : Nat}, +hi: Sp.Le(e, A.Flat.end(f)), +steps: Sp.Le(2n+Nat.add(1n+j, r), 1n+q),
  +tc: Nt.Cell, +d: Bool, +ou: Bool, +b: Nat, +ev: {v == Nt.Wd.ptr{tc, d, b, ou} : Nt.Wd}, +lo: Sp.Le(2n, b), +fb: {Nt.Nat.fits(b) == True{} : Bool}, +cs: Aw.Cells(s, w, b),
  ih: @+t: Nt.State -> As.Moves(s, t) -> {A.Flat.end(Nt.State.flat(t)) == A.Flat.end(f) : Nat} -> Ended(r, t, Nt.State.flat(t), At.Els.all(j, w), Nat.add(r, a), Fill.run(q, v, Nat.add(r, a), e, r, t, fs))) -> Ended(r, s, f, At.Els.all(1n+j, w), a, Fill.run(1n+q, v, a, e, r, s, fs)):
  +end = A.Flat.end(f)
  +se = {L.le.eq(Nat.add(Nat.mul(1n+j, r), a), e, sum) : Sp.Le(Nat.add(Nat.mul(1n+j, r), a), e)}
  +in = {L.lin([Nat.mul(j, r), r, a, e, end], L.P{L.V{1n}, L.V{2n}}, L.V{4n}, [L.F{L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (se, (hi, Unit{})), {==}) : Sp.Le(Nat.add(r, a), end)}
  +ne = M.ne.lt(a, e, L.lin([Nat.mul(j, r), r, a, e], L.P{L.C{1n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}, L.F{L.C{1n}, L.V{1n}}], (se, (one, Unit{})), {==}))
  fill.next(j, q, v, w, a, e, r, s, f, fs, len,
    ptr.step(q, v, w, a, e, r, s, f, fs, found, hf, c, len, one, ne, in, Ft.below(Nat.add(r, a), end, c, in), L.lin([r, q, j], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (steps, Unit{}), {==}), tc, d, ou, b, ev, lo, fb, cs), ih)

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
      match j r val:
        case +j0 0n +v0:
          K.ff(Ended(0n, s, f, At.Els.all(1n+j0, w), a, Fill.run(1n+q, v, a, e, 0n, s, fs)), one)
        case +j 1n Inr{Tuple{+tc, Tuple{+d, Tuple{+b, Tuple{+ou, Tuple{+ev, Tuple{Tuple{+lo, +fb}, +cs}}}}}}}:
          fill.ptr(j, q, v, w, a, e, 1n, s, f, fs, found, hf, c, len, one, sum, hi, steps, tc, d, ou, b, ev, lo, fb, cs,
            +t => mv => +ee => fill.run(q, j, v, w, Nat.add(1n, a), e, 1n, t, Nt.State.flat(t), fs, found, {==}, (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Ft.Cap(Sp.Pages.most(), _); c), len, one, sum.next(j, 1n, a, e, sum), (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Sp.Le(e, _); hi), steps, Aw.val.moves(s, t, v, w, mv, Inr{(tc, (d, (b, (ou, (ev, ((lo, fb), cs))))))})))
        case +j 2n+(+p) Inr{Tuple{+tc, Tuple{+d, Tuple{+b, Tuple{+ou, Tuple{+ev, Tuple{Tuple{+lo, +fb}, +cs}}}}}}}:
          fill.ptr(j, q, v, w, a, e, 2n+p, s, f, fs, found, hf, c, len, one, sum, hi, steps, tc, d, ou, b, ev, lo, fb, cs,
            +t => mv => +ee => fill.run(q, j, v, w, Nat.add(2n+p, a), e, 2n+p, t, Nt.State.flat(t), fs, found, {==}, (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Ft.Cap(Sp.Pages.most(), _); c), len, one, sum.next(j, 2n+p, a, e, sum), (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Sp.Le(e, _); hi), steps, Aw.val.moves(s, t, v, w, mv, Inr{(tc, (d, (b, (ou, (ev, ((lo, fb), cs))))))})))
        case 0n 1n Inl{Tuple{+np, +ew}}:
          +le = {L.le.eq(Nat.add(Nat.mul(1n, 1n), a), e, sum) : Sp.Le(1n+a, e)}
          +ge = {L.le.eq(e, Nat.add(Nat.mul(1n, 1n), a), Equal.sym(Nat, Nat.add(Nat.mul(1n, 1n), a), e, sum)) : Sp.Le(e, 1n+a)}
          +lo1 = {L.lin([a, e], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (le, Unit{}), {==}) : Sp.Le(1n+a, e)}
          +lt = {L.lin([a, e], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{4n}, L.V{0n}}, [L.F{L.V{1n}, L.P{L.C{1n}, L.V{0n}}}], (ge, Unit{}), {==}) : Sp.Le(1n+e, 4n+a)}
          fill.next(0n, q, v, w, a, e, 1n, s, f, fs, len, scalar.one(s, q, v, w, a, e, f, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), hf, c, ew, np, M.ne.lt(a, e, lo1), lo1, lt, hi),
            +t => mv => +ee => fill.run(q, 0n, v, w, Nat.add(1n, a), e, 1n, t, Nt.State.flat(t), fs, found, {==}, (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Ft.Cap(Sp.Pages.most(), _); c), len, one, sum.next(0n, 1n, a, e, sum), (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Sp.Le(e, _); hi), steps, Aw.val.moves(s, t, v, w, mv, Inl{(np, ew)})))
        case 1n 1n Inl{Tuple{+np, +ew}}:
          +le = {L.le.eq(Nat.add(Nat.mul(2n, 1n), a), e, sum) : Sp.Le(2n+a, e)}
          +ge = {L.le.eq(e, Nat.add(Nat.mul(2n, 1n), a), Equal.sym(Nat, Nat.add(Nat.mul(2n, 1n), a), e, sum)) : Sp.Le(e, 2n+a)}
          +lo1 = {L.lin([a, e], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (le, Unit{}), {==}) : Sp.Le(1n+a, e)}
          +lt = {L.lin([a, e], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{4n}, L.V{0n}}, [L.F{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}], (ge, Unit{}), {==}) : Sp.Le(1n+e, 4n+a)}
          fill.next(1n, q, v, w, a, e, 1n, s, f, fs, len, scalar.one(s, q, v, w, a, e, f, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), hf, c, ew, np, M.ne.lt(a, e, lo1), lo1, lt, hi),
            +t => mv => +ee => fill.run(q, 1n, v, w, Nat.add(1n, a), e, 1n, t, Nt.State.flat(t), fs, found, {==}, (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Ft.Cap(Sp.Pages.most(), _); c), len, one, sum.next(1n, 1n, a, e, sum), (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Sp.Le(e, _); hi), steps, Aw.val.moves(s, t, v, w, mv, Inl{(np, ew)})))
        case 2n 1n Inl{Tuple{+np, +ew}}:
          +le = {L.le.eq(Nat.add(Nat.mul(3n, 1n), a), e, sum) : Sp.Le(3n+a, e)}
          +ge = {L.le.eq(e, Nat.add(Nat.mul(3n, 1n), a), Equal.sym(Nat, Nat.add(Nat.mul(3n, 1n), a), e, sum)) : Sp.Le(e, 3n+a)}
          +lo1 = {L.lin([a, e], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (le, Unit{}), {==}) : Sp.Le(1n+a, e)}
          +lt = {L.lin([a, e], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{4n}, L.V{0n}}, [L.F{L.V{1n}, L.P{L.C{3n}, L.V{0n}}}], (ge, Unit{}), {==}) : Sp.Le(1n+e, 4n+a)}
          fill.next(2n, q, v, w, a, e, 1n, s, f, fs, len, scalar.one(s, q, v, w, a, e, f, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), hf, c, ew, np, M.ne.lt(a, e, lo1), lo1, lt, hi),
            +t => mv => +ee => fill.run(q, 2n, v, w, Nat.add(1n, a), e, 1n, t, Nt.State.flat(t), fs, found, {==}, (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Ft.Cap(Sp.Pages.most(), _); c), len, one, sum.next(2n, 1n, a, e, sum), (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Sp.Le(e, _); hi), steps, Aw.val.moves(s, t, v, w, mv, Inl{(np, ew)})))
        case 3n+(+i) 1n Inl{Tuple{+np, +ew}}:
          +x = Nat.mul(i, 1n)
          +le4 = {L.lin([x, a, e], L.P{L.C{4n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.C{4n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (L.le.eq(Nat.add(Nat.mul(4n+i, 1n), a), e, sum), Unit{}), {==}) : Sp.Le(4n+a, e)}
          +lo1 = {L.lin([a, e], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}], (le4, Unit{}), {==}) : Sp.Le(1n+a, e)}
          +sum4 = {Equal.trans(Nat, Nat.add(x, 4n+a), Nat.add(Nat.mul(4n+i, 1n), a), e, L.ring([x, a], L.P{L.V{0n}, L.P{L.C{4n}, L.V{1n}}}, L.P{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}, {==}, {==}), sum) : {Nat.add(Nat.mul(i, 1n), 4n+a) == e : Nat}}
          +steps4 = {L.lin([i, q], L.P{L.C{2n}, L.P{L.V{0n}, L.C{1n}}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.P{L.C{4n}, L.V{0n}}, L.C{1n}}}, L.P{L.C{1n}, L.V{1n}}}], (steps, Unit{}), {==}) : Sp.Le(2n+Nat.add(i, 1n), q)}
          fill.four(i, q, v, w, a, e, s, f, fs, L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}, Aw.Set.found(fs), found), hf, c, len, ew, np, M.ne.lt(a, e, lo1), le4, hi,
            +t => mv => +ee => fill.run(q, i, v, w, 4n+a, e, 1n, t, Nt.State.flat(t), fs, found, {==}, (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Ft.Cap(Sp.Pages.most(), _); c), len, one, sum4, (%Equal.sym(Nat, A.Flat.end(Nt.State.flat(t)), A.Flat.end(f), ee) : Sp.Le(e, _); hi), steps4, Aw.val.moves(s, t, v, w, mv, Inl{(np, ew)})))
        case +j0 2n+(+p) Inl{Tuple{+np, +ew}}:
          K.ff(Ended(2n+p, s, f, At.Els.all(1n+j0, w), a, Fill.run(1n+q, v, a, e, 2n+p, s, fs)),
            Equal.sym(Bool, True{}, False{}, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 1n), 1n, 2n+p, (%ew : {List.length(&2, Nt.Wd, _) == 2n+p : Nat}; len))))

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

def all.goes(s: Nt.State, t1: Nt.State, +q: Nat, +y: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +i: Nat, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +z: Nat, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: All.code(fs),
  +fa: {Nt.Nat.fits(Nat.add(A.Sh.r(t), a)) == True{} : Bool}, +fr: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +fy: {Nt.Nat.fits(y) == True{} : Bool}, +f0: {Nt.Nat.fits(s0) == True{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +fs0: {Nt.Nat.fits(Nat.add(i, s0)) == True{} : Bool}, +ne: {Nat.is_eq(i, n) == False{} : Bool},
  +find: {Ag.Find.run(q, y, t, b, Nat.add(i, s0), s, fs) == Nt.Res.ret{Nt.Wd.adr{z}, s} : Nt.Res}, +put: {Aw.Move.run(q, z, a, 0n, A.Sh.r(t), s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, t1} : Nt.Res},
  h: {All.run(q, Nt.Wd.arr{y, s0, k0, ou}, 1n+i, n, Nat.add(A.Sh.r(t), a), t, b, t1, fs) == u : Nt.Res}) -> {All.run(1n+q, Nt.Wd.arr{y, s0, k0, ou}, i, n, a, t, b, s, fs) == u : Nt.Res}:
  match s t1:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+m1, +gs1, +pages1, +max1, +oks1}:
      +s1 = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +w = {Nt.Wd.arr{y, s0, k0, ou} : Nt.Wd}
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

def all.next(+j: Nat, +q: Nat, +y: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +i: Nat, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +z: Nat, +v: A.Row(), +ea: List<&2, A.Row()>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: All.code(fs),
  +fa: {Nt.Nat.fits(Nat.add(A.Sh.r(t), a)) == True{} : Bool}, +fr: {Nt.Nat.fits(A.Sh.r(t)) == True{} : Bool}, +fy: {Nt.Nat.fits(y) == True{} : Bool}, +f0: {Nt.Nat.fits(s0) == True{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +fs0: {Nt.Nat.fits(Nat.add(i, s0)) == True{} : Bool}, +ne: {Nat.is_eq(i, n) == False{} : Bool},
  +get: {A.Els.get(ea, Nat.add(i, s0)) == Some{v} : Maybe<&2, A.Row()>}, +find: {Ag.Find.run(q, y, t, b, Nat.add(i, s0), s, fs) == Nt.Res.ret{Nt.Wd.adr{z}, s} : Nt.Res}, +len: {List.length(&2, Nt.Wd, v) == A.Sh.r(t) : Nat},
  +one: Aw.Did(s, f, Au.Row.puts(v, a), Aw.Move.run(q, z, a, 0n, A.Sh.r(t), s, fs)),
  ih: @+t1: Nt.State -> Aw.Has(f, Au.Row.puts(v, a), Nt.State.flat(t1)) -> Ended(A.Sh.r(t), t1, Nt.State.flat(t1), At.Els.cut(j, 1n+Nat.add(i, s0), ea), Nat.add(A.Sh.r(t), a), All.run(q, Nt.Wd.arr{y, s0, k0, ou}, 1n+i, n, Nat.add(A.Sh.r(t), a), t, b, t1, fs))) ->
  Ended(A.Sh.r(t), s, f, At.Els.cut(1n+j, Nat.add(i, s0), ea), a, All.run(1n+q, Nt.Wd.arr{y, s0, k0, ou}, i, n, a, t, b, s, fs)):
  (+t1, (+eq, (+m1, +h1))) = one
  +r = A.Sh.r(t)
  +w = {Nt.Wd.arr{y, s0, k0, ou} : Nt.Wd}
  %Equal.sym(A.Row(), A.Row.or(A.Els.get(ea, Nat.add(i, s0))), v, Equal.cong(Maybe<&2, A.Row()>, A.Row(), z => A.Row.or(z), A.Els.get(ea, Nat.add(i, s0)), Some{v}, get)) :
    Ended(r, s, f, Con{_, At.Els.cut(j, 1n+Nat.add(i, s0), ea)}, a, All.run(1n+q, w, i, n, a, t, b, s, fs))
  ended.step(r, s, t1, f, v, At.Els.cut(j, 1n+Nat.add(i, s0), ea), a, All.run(q, w, 1n+i, n, Nat.add(r, a), t, b, t1, fs), All.run(1n+q, w, i, n, a, t, b, s, fs), len, m1, h1, ih(t1, h1),
    +o => h => all.goes(s, t1, q, y, s0, k0, ou, i, n, a, t, b, z, fs, o, found, fa, fr, fy, f0, fi, fs0, ne, find, eq, h))

def free.up(+ds: List<&2, A.Blk>, +a: Nat, +a2: Nat, +top: Nat, +hi: Nat, +le: Sp.Le(a, a2), +lt: Sp.Le(hi, top), h: Free(ds, a, top)) -> Free(ds, a2, hi):
  match h:
    case Inl{l}:
      Inl{K.le.trans(A.Dir.end(ds), a, a2, l, le)}
    case Inr{Tuple{+b, Tuple{+n, Tuple{has, Tuple{l, u}}}}}:
      Inr{(b, (n, (has, (K.le.trans(2n+b, a, a2, l, le), K.le.trans(hi, top, 2n+Nat.add(n, b), lt, u)))))}

def all.found(+q: Nat, +j: Nat, +top: Nat, +y: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +i: Nat, +n: Nat, +a: Nat, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +ea: List<&2, A.Row()>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: All.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +mem: Al.Memory(ds, f),
  +fine: A.Els.fine(A.Sh.r(t), ea), +in: Sp.Le(Nat.add(A.Sh.r(t), a), A.Flat.end(f)), +it: Sp.Le(Nat.add(A.Sh.r(t), a), top), +free: Free(ds, a, top), +fy: {Nt.Nat.fits(y) == True{} : Bool}, +f0: {Nt.Nat.fits(s0) == True{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +fs0: {Nt.Nat.fits(Nat.add(i, s0)) == True{} : Bool}, +ne: {Nat.is_eq(i, n) == False{} : Bool},
  +steps: Sp.Le(1n+A.Sh.r(t), q), h: Al.Found(ds, A.Sh.r(t), ea, Nat.add(i, s0), s, Ag.Find.run(q, y, t, b, Nat.add(i, s0), s, fs)),
  ih: @+v: A.Row() -> {List.length(&2, Nt.Wd, v) == A.Sh.r(t) : Nat} -> @+t1: Nt.State -> Aw.Has(f, Au.Row.puts(v, a), Nt.State.flat(t1)) -> Ended(A.Sh.r(t), t1, Nt.State.flat(t1), At.Els.cut(j, 1n+Nat.add(i, s0), ea), Nat.add(A.Sh.r(t), a), All.run(q, Nt.Wd.arr{y, s0, k0, ou}, 1n+i, n, Nat.add(A.Sh.r(t), a), t, b, t1, fs))) ->
  Ended(A.Sh.r(t), s, f, At.Els.cut(1n+j, Nat.add(i, s0), ea), a, All.run(1n+q, Nt.Wd.arr{y, s0, k0, ou}, i, n, a, t, b, s, fs)):
  (fa, (_, fm)) = found
  (+v, (+get, (+z, (at, +find)))) = h
  (row, held0) = at
  +r = A.Sh.r(t)
  +c = {Ag.memory.cap(ds, f, mem) : Ft.Cap(Sp.Pages.most(), A.Flat.end(f))}
  +held = {held0 : Al.Held(ds, z, r)}
  +len = {L.fst({List.length(&2, Nt.Wd, v) == r : Nat}, A.Row.fine(v), Ae.fine.get(r, ea, Nat.add(i, s0), v, fine, get)) : {List.length(&2, Nt.Wd, v) == r : Nat}}
  all.next(j, q, y, s0, k0, ou, i, n, a, t, b, z, v, ea, s, f, fs, fa, Ft.below(Nat.add(r, a), A.Flat.end(f), c, in), Ft.below(r, A.Flat.end(f), c, K.le.trans(r, Nat.add(r, a), A.Flat.end(f), K.le.add(r, a), in)), fy, f0, fi, fs0, ne, get, find, len,
    Aw.move.run(q, v, z, a, 0n, r, s, f, fs, fm, hf, c, Equal.trans(Nat, Nat.add(List.length(&2, Nt.Wd, v), 0n), List.length(&2, Nt.Wd, v), r, K.add.zero(List.length(&2, Nt.Wd, v)), len), held.off(ds, z, r, a, Nat.add(r, a), held, free.up(ds, a, a, top, Nat.add(r, a), K.le.refl(a), it, free)),
      Al.held.in(ds, f, z, r, Nat.add(r, z), mem, held, K.le.refl(Nat.add(r, z))), in, (%hf : A.Row.in(v, Nt.Flat.ws(_), z); row), (%Equal.sym(Nat, List.length(&2, Nt.Wd, v), r, len) : Sp.Le(1n+_, q); steps)), ih(v, len))

def all.find(+fs: List<&2, Nt.Fun>, h: All.found(fs)) -> Ag.Find.found(fs):
  (_, (a, _)) = h
  a

# LAW: the loop puts the elements from i to n of an array at a
def all.run(k: Nat, m: Nat, +top: Nat, +y: Nat, +s0: Nat, +k0: Nat, +ou: Bool, +i: Nat, +n: Nat, +a: Nat, +t: A.Sh, +b: Nat, +x: A.Blk, +ds: List<&2, A.Blk>, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: All.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd},
  +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +flat: A.Flat.is(f, ds, max), +from: Source(ds, t, b, x, y, ea), +free: Free(ds, a, top), +sum: {Nat.add(m, i) == n : Nat}, +fit: Sp.Le(Nat.add(Nat.mul(m, A.Sh.r(t)), a), top), +te: Sp.Le(top, A.Flat.end(f)),
  +le: Sp.Le(Nat.add(n, s0), A.Els.len(ea)), +steps: Sp.Le(2n+Nat.add(m, A.Flat.end(f)), k)) -> Ended(A.Sh.r(t), s, f, At.Els.cut(m, Nat.add(i, s0), ea), a, All.run(k, Nt.Wd.arr{y, s0, k0, ou}, i, n, a, t, b, s, fs)):
  match k m from:
    case 0n +m0 _:
      K.ff(Ended(A.Sh.r(t), s, f, At.Els.cut(m0, Nat.add(i, s0), ea), a, All.run(0n, Nt.Wd.arr{y, s0, k0, ou}, i, n, a, t, b, s, fs)), steps)
    case 1n+(+q) 0n _:
      %sum : Ended(A.Sh.r(t), s, f, Nil{}, a, All.run(1n+q, Nt.Wd.arr{y, s0, k0, ou}, i, _, a, t, b, s, fs))
      (s, (all.end(s, q, Nt.Wd.arr{y, s0, k0, ou}, i, a, t, b, fs, L.fst(All.code(fs), Sp.And(Ag.Find.found(fs), Aw.Move.found(fs)), found)), filled.none(A.Sh.r(t), s, f, a, hf)))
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
      all.found(q, j, top, y, s0, k0, ou, i, n, a, ds, t, b, ea, s, f, fs, found, hf, mem, L.snd(A.Sh.fine(t), A.Els.fine(r, ea), Ac.blk.fine(x, t, b, ws, y, ea, end, iss, sh, at)), in, it, free,
        Ag.top.fits(ds, f, y, A.Sh.wd(t, b), mem, Ag.blk.word(x, ds, ws, inn, y, t, b, ea, Ag.reads.linked(ds, f, b, x, rd, has), has, Al.dir.block(ds, ws, b, x, inn, has), sh, at)),
        Ft.below(s0, end, c, L.lin([s0, n, ei, end], L.V{0n}, L.V{3n}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], (le, (small, Unit{})), {==})),
        Ft.below(1n+i, end, c, L.lin([i, n, s0, ei, end], L.P{L.C{1n}, L.V{0n}}, L.V{4n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (lt, (le, (small, Unit{}))), {==})),
        Ft.below(Nat.add(i, s0), end, c, L.lin([i, n, s0, ei, end], L.P{L.V{0n}, L.V{2n}}, L.V{4n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (lt, (le, (small, Unit{}))), {==})), M.ne.lt(i, n, lt),
        L.lin([r, a, end, j, q], L.P{L.C{1n}, L.V{0n}}, L.V{4n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.C{2n}, L.P{L.V{3n}, L.V{2n}}}, L.V{4n}}], (in, (steps, Unit{})), {==}),
        Ag.find.run(q, ds, y, t, Nat.add(i, s0), b, x, ea, s, fs, all.find(fs, found), (%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : Ag.Reads(ds, _); rd), (%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf) : Sp.Le(1n+A.Flat.end(_), q); L.lin([end, j, q], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (steps, Unit{}), {==})), has, sh, at, L.lin([i, n, s0, ei], L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (lt, (le, Unit{})), {==})),
        +v => +len => +t1 => +h1 =>
          +ee = {Equal.sym(Nat, A.Flat.end(Nt.State.flat(t1)), end, Aw.has.end(f, Nt.State.flat(t1), Au.Row.puts(v, a), h1)) : {end == A.Flat.end(Nt.State.flat(t1)) : Nat}}
          all.run(q, j, top, y, s0, k0, ou, 1n+i, n, a2, t, b, x, ds, ea, max, t1, Nt.State.flat(t1), fs, found, {==}, (%ee : Ft.Cap(Sp.Pages.most(), _); c), is.puts(f, ds, max, Au.Row.puts(v, a), Nt.State.flat(t1), a, a2, h1, Au.row.inside(r, v, a, a, a2, len, K.le.refl(a), K.le.refl(a2)), free.up(ds, a, a, top, a2, K.le.refl(a), it, free), flat), (has, (sh, at)),
            free.up(ds, a, a2, top, top, L.le.up(r, a), K.le.refl(top), free), Equal.trans(Nat, Nat.add(j, 1n+i), Nat.add(1n+j, i), n, K.add.succ(j, i), sum),
            L.lin([Nat.mul(j, r), r, a, top], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}], (fit, Unit{}), {==}), (%ee : Sp.Le(top, _); te), le, (%ee : Sp.Le(2n+Nat.add(j, _), q); steps)))
