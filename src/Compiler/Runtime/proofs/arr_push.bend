# arrays: a new version of a block
# ================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae

# Writes in a block
# -----------------

# all words of ps are from lo to hi
def Inside(ps: List<&2, Am.Put>, +lo: Nat, +hi: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Am.Put{+x, _}, rest}:
      Sp.And(Sp.And(Sp.Le(lo, x), Sp.Le(1n+x, hi)), Inside(rest, lo, hi))

def out.below(ps: List<&2, Am.Put>, +lo: Nat, +hi: Nat, +a: Nat, +b: Nat, +le: Sp.Le(b, lo), h: Inside(ps, lo, hi)) -> Am.Out(ps, a, b):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Am.Put{+x, _}, rest} Tuple{Tuple{l, _}, more}:
      (Inr{K.le.trans(b, lo, x, le, l)}, out.below(rest, lo, hi, a, b, le, more))

def out.above(ps: List<&2, Am.Put>, +lo: Nat, +hi: Nat, +a: Nat, +b: Nat, +le: Sp.Le(hi, a), h: Inside(ps, lo, hi)) -> Am.Out(ps, a, b):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Am.Put{+x, _}, rest} Tuple{Tuple{_, l}, more}:
      (Inl{K.le.trans(1n+x, hi, a, l, le)}, out.above(rest, lo, hi, a, b, le, more))

# the words v from x on
def Row.puts(v: List<&2, Nt.Wd>, +x: Nat) -> List<&2, Am.Put>:
  match v:
    case Nil{}:
      Nil{}
    case Con{w, rest}:
      Con{Am.Put{x, w}, Row.puts(rest, 1n+x)}

def inside.up(ps: List<&2, Am.Put>, +lo: Nat, +hi: Nat, +lo2: Nat, +hi2: Nat, +a: Sp.Le(lo2, lo), +b: Sp.Le(hi, hi2), h: Inside(ps, lo, hi)) -> Inside(ps, lo2, hi2):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Am.Put{+x, _}, rest} Tuple{Tuple{l, u}, more}:
      ((K.le.trans(lo2, lo, x, a, l), K.le.trans(1n+x, hi, hi2, u, b)), inside.up(rest, lo, hi, lo2, hi2, a, b, more))

def row.inside.len(v: List<&2, Nt.Wd>, +x: Nat) -> Inside(Row.puts(v, x), x, Nat.add(List.length(&2, Nt.Wd, v), x)):
  match v:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      +n = List.length(&2, Nt.Wd, rest)
      ((K.le.refl(x), L.lin([x, n], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==})),
        inside.up(Row.puts(rest, 1n+x), 1n+x, Nat.add(n, 1n+x), x, 1n+Nat.add(n, x), L.lin([x], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([n, x], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), row.inside.len(rest, 1n+x)))

def row.inside(+r: Nat, +v: List<&2, Nt.Wd>, +x: Nat, +lo: Nat, +hi: Nat, +len: {List.length(&2, Nt.Wd, v) == r : Nat}, +a: Sp.Le(lo, x), +b: Sp.Le(Nat.add(r, x), hi)) -> Inside(Row.puts(v, x), lo, hi):
  inside.up(Row.puts(v, x), x, Nat.add(List.length(&2, Nt.Wd, v), x), lo, hi, a, (%Equal.sym(Nat, List.length(&2, Nt.Wd, v), r, len) : Sp.Le(Nat.add(_, x), hi); b), row.inside.len(v, x))

# the words are there
def row.same(v: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +x: Nat) -> A.Row.in(v, Am.Puts(Row.puts(v, x), ws), x):
  match v:
    case Nil{}:
      Unit{}
    case Con{+w, +rest}:
      +w1 = Nt.Flat.sets(ws, x, w)
      +hi = Nat.add(List.length(&2, Nt.Wd, rest), 1n+x)
      (Am.is.out(Row.puts(rest, 1n+x), w1, x, 1n+x, x, w, K.le.refl(x), K.le.refl(1n+x), out.below(Row.puts(rest, 1n+x), 1n+x, hi, x, 1n+x, K.le.refl(1n+x), row.inside.len(rest, 1n+x)), Am.sets.same(ws, x, w)), row.same(rest, w1, 1n+x))

# The element
# -----------

# the element j and its mark, from the address a on
def Both(+r: Nat, +j: Nat, +a: Nat, v: List<&2, Nt.Wd>, q: Nat) -> List<&2, Am.Put>:
  +x = {Nat.add(Nat.mul(j, 1n+r), a) : Nat}
  Con{Am.Put{x, Nt.Wd.num{q}}, Row.puts(v, 1n+x)}

# both lie from x on
def both.in(+r: Nat, +x: Nat, +v: List<&2, Nt.Wd>, +q: Nat, +lo: Nat, +hi: Nat, +len: {List.length(&2, Nt.Wd, v) == r : Nat}, +a: Sp.Le(lo, x), +b: Sp.Le(1n+Nat.add(r, x), hi)) -> Inside(Con{Am.Put{x, Nt.Wd.num{q}}, Row.puts(v, 1n+x)}, lo, hi):
  ((a, L.lin([x, hi, r], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (b, Unit{}), {==})),
    row.inside(r, v, 1n+x, lo, hi, len, L.lin([lo, x], L.V{0n}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (a, Unit{}), {==}), L.lin([x, hi, r], L.P{L.V{2n}, L.P{L.C{1n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (b, Unit{}), {==})))

def both.same(+x: Nat, +v: List<&2, Nt.Wd>, +q: Nat, +ws: List<&2, Nt.Wd>, -G: Data, g: G) -> Sp.And(A.Is(Am.Puts(Con{Am.Put{x, Nt.Wd.num{q}}, Row.puts(v, 1n+x)}, ws), x, Nt.Wd.num{q}), Sp.And(A.Row.in(v, Am.Puts(Con{Am.Put{x, Nt.Wd.num{q}}, Row.puts(v, 1n+x)}, ws), 1n+x), G)):
  +w1 = Nt.Flat.sets(ws, x, Nt.Wd.num{q})
  (Am.is.out(Row.puts(v, 1n+x), w1, x, 1n+x, x, Nt.Wd.num{q}, K.le.refl(x), K.le.refl(1n+x), out.below(Row.puts(v, 1n+x), 1n+x, Nat.add(List.length(&2, Nt.Wd, v), 1n+x), x, 1n+x, K.le.refl(1n+x), row.inside.len(v, 1n+x)), Am.sets.same(ws, x, Nt.Wd.num{q})), (row.same(v, w1, 1n+x), g))

def els.put(+r: Nat, es: List<&2, A.El>, +ws: List<&2, Nt.Wd>, +a: Nat, j: Nat, +v: List<&2, Nt.Wd>, +q: Nat, +len: {List.length(&2, Nt.Wd, v) == r : Nat}, fine: A.Els.fine(r, es), in: A.Els.in(r, es, ws, a)) -> A.Els.in(r, A.Els.set(es, j, A.El{v, q}), Am.Puts(Both(r, j, a, v, q), ws), a):
  match es j fine in:
    case Nil{} _ _ _:
      Unit{}
    case Con{A.El{_, _}, +rest} 0n Tuple{_, f2} Tuple{_, Tuple{_, more}}:
      +ps = {Both(r, 0n, a, v, q) : List<&2, Am.Put>}
      +a2 = {1n+Nat.add(r, a) : Nat}
      +hi = Nat.add(Nat.mul(A.Els.len(rest), 1n+r), a2)
      both.same(a, v, q, ws, A.Els.in(r, rest, Am.Puts(ps, ws), a2), Am.els.out(r, rest, ps, ws, a2, hi, a2, K.le.refl(a2), K.le.refl(hi), out.above(ps, a, a2, a2, hi, K.le.refl(a2), both.in(r, a, v, q, a, a2, len, K.le.refl(a), K.le.refl(a2))), f2, more))
    case Con{A.El{+w, +m}, +rest} 1n+(+p) Tuple{Tuple{+lw, _}, f2} Tuple{i, Tuple{k, more}}:
      +a2 = {1n+Nat.add(r, a) : Nat}
      +y = Nat.mul(p, 1n+r)
      +x = Nat.add(y, a2)
      %L.ring([y, a, r], L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.V{2n}, L.V{1n}}}}, L.P{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, L.V{1n}}, {==}, {==}) : Sp.And(A.Is(Am.Puts(Con{Am.Put{_, Nt.Wd.num{q}}, Row.puts(v, 1n+_)}, ws), a, Nt.Wd.num{m}),
        Sp.And(A.Row.in(w, Am.Puts(Con{Am.Put{_, Nt.Wd.num{q}}, Row.puts(v, 1n+_)}, ws), 1n+a), A.Els.in(r, A.Els.set(rest, p, A.El{v, q}), Am.Puts(Con{Am.Put{_, Nt.Wd.num{q}}, Row.puts(v, 1n+_)}, ws), a2)))
      +ps = {Both(r, p, a2, v, q) : List<&2, Am.Put>}
      +o = {out.below(ps, a2, 1n+Nat.add(r, x), a, a2, K.le.refl(a2), both.in(r, x, v, q, a2, 1n+Nat.add(r, x), len, L.le.up(y, a2), K.le.refl(1n+Nat.add(r, x)))) : Am.Out(ps, a, a2)}
      (Am.is.out(ps, ws, a, a2, a, Nt.Wd.num{m}, K.le.refl(a), L.lin([a, r], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==}), o, i),
        (Am.row.stay(r, w, ps, ws, a, a2, 1n+a, L.lin([a], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([a, r], L.P{L.V{1n}, L.P{L.C{1n}, L.V{0n}}}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==}), o, lw, k), els.put(r, rest, ws, a2, p, v, q, len, f2, more)))

# The block
# ---------

# the version q after the last one of the block at b puts v in place of the element j, which was w with the mark m
def News(+q: Nat, +t: A.Sh, +b: Nat, +m: Nat, +w: List<&2, Nt.Wd>) -> List<&2, Am.Put>:
  Con{Am.Put{q, A.Sh.wd(t, b)}, Con{Am.Put{1n+q, Nt.Wd.num{m}}, Row.puts(w, 2n+q)}}

# the memory with the new version
def Push(+q: Nat, +t: A.Sh, +b: Nat, +m: Nat, +w: List<&2, Nt.Wd>, +j: Nat, +v: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Am.Puts([Am.Put{b, Nt.Wd.num{q}}], Am.Puts(Both(A.Sh.r(t), j, 2n+b, v, q), Am.Puts(News(q, t, b, m, w), ws)))

# the words of the version
def news.in(+q: Nat, +t: A.Sh, +b: Nat, +m: Nat, +w: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, -G: Data, g: G) ->
  Sp.And(A.Is(Am.Puts(News(q, t, b, m, w), ws), q, A.Sh.wd(t, b)), Sp.And(A.Is(Am.Puts(News(q, t, b, m, w), ws), 1n+q, Nt.Wd.num{m}), Sp.And(A.Row.in(w, Am.Puts(News(q, t, b, m, w), ws), 2n+q), G))):
  +w1 = Nt.Flat.sets(ws, q, A.Sh.wd(t, b))
  +ps = {Con{Am.Put{1n+q, Nt.Wd.num{m}}, Row.puts(w, 2n+q)} : List<&2, Am.Put>}
  +hi = {1n+Nat.add(List.length(&2, Nt.Wd, w), 1n+q) : Nat}
  (Am.is.out(ps, w1, q, 1n+q, q, A.Sh.wd(t, b), K.le.refl(q), K.le.refl(1n+q), out.below(ps, 1n+q, hi, q, 1n+q, K.le.refl(1n+q), both.in(List.length(&2, Nt.Wd, w), 1n+q, w, m, 1n+q, hi, {==}, K.le.refl(1n+q), K.le.refl(hi))), Am.sets.same(ws, q, A.Sh.wd(t, b))), both.same(1n+q, w, m, w1, G, g))

def news.inside(+r: Nat, +q: Nat, +t: A.Sh, +b: Nat, +m: Nat, +w: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, w) == r : Nat}) -> Inside(News(q, t, b, m, w), q, 2n+Nat.add(r, q)):
  ((K.le.refl(q), L.lin([q, r], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==})),
    both.in(r, 1n+q, w, m, q, 2n+Nat.add(r, q), len, L.lin([q], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([q, r], L.P{L.C{1n}, L.P{L.V{1n}, L.P{L.C{1n}, L.V{0n}}}}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==})))

def Pushed(+t: A.Sh, +k: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +q: Nat, +m: Nat, +w: List<&2, Nt.Wd>, +j: Nat, +v: List<&2, Nt.Wd>) -> A.Blk:
  A.Blk{t, k, A.Els.set(es, j, A.El{v, q}), Con{A.Old{j, m, w}, us}}

# the end of an element of a block
def place.end(+r: Nat, +j: Nat, +n: Nat, +b: Nat, +lt: Sp.Le(1n+j, n)) -> Sp.Le(1n+Nat.add(r, Nat.add(Nat.mul(j, 1n+r), 2n+b)), A.Block.first(r, n, b)):
  L.lin([Nat.mul(j, 1n+r), Nat.mul(n, 1n+r), b, r], L.P{L.C{1n}, L.P{L.V{3n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{2n}}}}}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{2n}}}, [L.F{L.P{L.P{L.C{1n}, L.V{3n}}, L.V{0n}}, L.V{1n}}], (Am.mul.le(1n+j, n, 1n+r, lt), Unit{}), {==})

def push.in(+t: A.Sh, +b: Nat, +n: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +m: Nat, +w: List<&2, Nt.Wd>, +j: Nat, +v: List<&2, Nt.Wd>, +q: Nat, +eq: {2n+Nat.add(A.Sh.r(t), A.Olds.top(A.Sh.r(t), us, A.Block.first(A.Sh.r(t), n, b))) == q : Nat}, +ws: List<&2, Nt.Wd>, +len: {A.Els.len(es) == n : Nat},
  +lt: Sp.Le(1n+j, n), +rv: A.Row.is(A.Sh.r(t), v), +rw: A.Row.is(A.Sh.r(t), w), +fe: A.Els.fine(A.Sh.r(t), es), +fo: A.Olds.fine(A.Sh.r(t), us), +size: A.Is(ws, 1n+b, Nt.Wd.num{n}), +els: A.Els.in(A.Sh.r(t), es, ws, 2n+b), +olds: A.Olds.in(t, us, ws, b, A.Block.first(A.Sh.r(t), n, b))) ->
  Sp.And(A.Is(Push(q, t, b, m, w, j, v, ws), b, Nt.Wd.num{q}), Sp.And(A.Is(Push(q, t, b, m, w, j, v, ws), 1n+b, Nt.Wd.num{n}),
    Sp.And(A.Els.in(A.Sh.r(t), A.Els.set(es, j, A.El{v, q}), Push(q, t, b, m, w, j, v, ws), 2n+b), A.Olds.in(t, Con{A.Old{j, m, w}, us}, Push(q, t, b, m, w, j, v, ws), b, A.Block.first(A.Sh.r(t), n, b))))):
  +r = A.Sh.r(t)
  +lv = L.fst({List.length(&2, Nt.Wd, v) == r : Nat}, A.Row.fine(v), rv)
  +lw = L.fst({List.length(&2, Nt.Wd, w) == r : Nat}, A.Row.fine(w), rw)
  +p = A.Block.first(r, n, b)
  +nr = Nat.mul(n, 1n+r)
  +t0 = A.Olds.top(r, us, p)
  +x = Nat.add(Nat.mul(j, 1n+r), 2n+b)
  +q2 = {2n+Nat.add(r, q) : Nat}
  +pq = {(%eq : Sp.Le(2n+Nat.add(r, p), _); L.lin([p, t0, r], L.P{L.C{2n}, L.P{L.V{2n}, L.V{0n}}}, L.P{L.C{2n}, L.P{L.V{2n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (Am.top.le(r, us, p), Unit{}), {==})) : Sp.Le(2n+Nat.add(r, p), q)}
  +le = {L.lin([p, q, r], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (pq, Unit{}), {==}) : Sp.Le(p, q)}
  +ps1 = News(q, t, b, m, w)
  +ps2 = Both(r, j, 2n+b, v, q)
  +ps3 = {[Am.Put{b, Nt.Wd.num{q}}] : List<&2, Am.Put>}
  +ws1 = Am.Puts(ps1, ws)
  +ws2 = Am.Puts(ps2, ws1)
  +i1 = {news.inside(r, q, t, b, m, w, lw) : Inside(ps1, q, q2)}
  +i2 = {both.in(r, x, v, q, 2n+b, p, lv, L.le.up(Nat.mul(j, 1n+r), 2n+b), place.end(r, j, n, b, lt)) : Inside(ps2, 2n+b, p)}
  +i3 = {((K.le.refl(b), K.le.refl(1n+b)), Unit{}) : Inside(ps3, b, 1n+b)}
  +lp = {(%Equal.sym(Nat, A.Els.len(es), n, len) : Sp.Le(Nat.add(Nat.mul(_, 1n+r), 2n+b), p); K.le.refl(p)) : Sp.Le(Nat.add(Nat.mul(A.Els.len(es), 1n+r), 2n+b), p)}
  +es2 = A.Els.set(es, j, A.El{v, q})
  +lp2 = {(%Equal.sym(Nat, A.Els.len(es2), A.Els.len(es), Ae.len.set(es, j, A.El{v, q})) : Sp.Le(Nat.add(Nat.mul(_, 1n+r), 2n+b), p); lp) : Sp.Le(Nat.add(Nat.mul(A.Els.len(es2), 1n+r), 2n+b), p)}
  +us2 = {Con{A.Old{j, m, w}, us} : List<&2, A.Old>}
  +t2 = {(%eq : Sp.Le(2n+Nat.add(r, 2n+Nat.add(r, t0)), 2n+Nat.add(r, _)); K.le.refl(2n+Nat.add(r, 2n+Nat.add(r, t0)))) : Sp.Le(2n+Nat.add(r, A.Olds.top(r, us2, p)), q2)}
  +bp = {L.lin([b, nr], L.P{L.C{2n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}, [], Unit{}, {==}) : Sp.Le(2n+b, p)}
  +fo2 = {(rw, fo) : A.Olds.fine(r, us2)}
  (Am.sets.same(ws2, b, Nt.Wd.num{q}),
    (Am.is.out(ps3, ws2, 1n+b, p, 1n+b, Nt.Wd.num{n}, K.le.refl(1n+b), bp, out.above(ps3, b, 1n+b, 1n+b, p, K.le.refl(1n+b), i3),
        Am.is.out(ps2, ws1, b, 2n+b, 1n+b, Nt.Wd.num{n}, L.lin([b], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), K.le.refl(2n+b), out.below(ps2, 2n+b, p, b, 2n+b, K.le.refl(2n+b), i2),
          Am.is.out(ps1, ws, b, q, 1n+b, Nt.Wd.num{n}, L.lin([b], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), K.le.trans(2n+b, p, q, bp, le), out.below(ps1, q, q2, b, q, K.le.refl(q), i1), size))),
      (Am.els.out(r, es2, ps3, ws2, 2n+b, p, 2n+b, K.le.refl(2n+b), lp2, out.above(ps3, b, 1n+b, 2n+b, p, L.lin([b], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), i3), Ae.fine.set(r, es, j, v, q, rv, fe),
          els.put(r, es, ws1, 2n+b, j, v, q, lv, fe, Am.els.out(r, es, ps1, ws, 2n+b, p, 2n+b, K.le.refl(2n+b), lp, out.below(ps1, q, q2, 2n+b, p, le, i1), fe, els))),
        Am.olds.out(t, us2, ps3, ws2, p, q2, b, p, K.le.refl(p), t2, out.above(ps3, b, 1n+b, p, q2, L.lin([b, p], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.V{0n}}, L.V{1n}}], (bp, Unit{}), {==}), i3), fo2,
          Am.olds.out(t, us2, ps2, ws1, p, q2, b, p, K.le.refl(p), t2, out.above(ps2, 2n+b, p, p, q2, K.le.refl(p), i2), fo2,
            (%Equal.sym(Nat, 2n+Nat.add(r, t0), q, eq) : Sp.And(A.Is(ws1, _, A.Sh.wd(t, b)), Sp.And(A.Is(ws1, 1n+_, Nt.Wd.num{m}), Sp.And(A.Row.in(w, ws1, 2n+_), A.Olds.in(t, us, ws1, b, p))));
              news.in(q, t, b, m, w, ws, A.Olds.in(t, us, ws1, b, p), Am.olds.out(t, us, ps1, ws, p, q, b, p, K.le.refl(p), L.le.eq(2n+Nat.add(r, t0), q, eq), out.below(ps1, q, q2, p, q, K.le.refl(q), i1), fo, olds))))))))
