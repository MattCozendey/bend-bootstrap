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
import ./arr_get.bend as Ag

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

# The element
# -----------

# the element j and its mark, from the address a on
def Both(+j: Nat, +a: Nat, v: Nt.Wd, q: Nat) -> List<&2, Am.Put>:
  +x = {Nat.add(Nat.mul(2n, j), a) : Nat}
  [Am.Put{x, v}, Am.Put{1n+x, Nt.Wd.num{q}}]

def pair.out(+j: Nat, +a: Nat, +v: Nt.Wd, +q: Nat, +lo: Nat, +hi: Nat, +le: Sp.Le(hi, a)) -> Am.Out(Both(j, a, v, q), lo, hi):
  (Inr{L.lin([hi, j, a], L.V{0n}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.V{2n}}, [L.F{L.V{0n}, L.V{2n}}], (le, Unit{}), {==})}, (Inr{L.lin([hi, j, a], L.V{0n}, L.P{L.C{1n}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.V{2n}}}, [L.F{L.V{0n}, L.V{2n}}], (le, Unit{}), {==})}, Unit{}))

def els.put(es: List<&2, A.El>, +ws: List<&2, Nt.Wd>, +a: Nat, j: Nat, +v: Nt.Wd, +q: Nat, in: A.Els.in(es, ws, a)) -> A.Els.in(A.Els.set(es, j, A.El{v, q}), Am.Puts(Both(j, a, v, q), ws), a):
  match es j in:
    case Nil{} _ _:
      Unit{}
    case Con{A.El{_, _}, +rest} 0n Tuple{_, Tuple{_, more}}:
      +ps = {Both(0n, a, v, q) : List<&2, Am.Put>}
      +w1 = Nt.Flat.sets(ws, a, v)
      (Equal.trans(Nt.Wd, A.At(Nt.Flat.sets(w1, 1n+a, Nt.Wd.num{q}), a), A.At(w1, a), v, Am.sets.other(w1, 1n+a, a, Nt.Wd.num{q}, M.ne.gt(1n+a, a, K.le.refl(1n+a))), Am.sets.same(ws, a, v)),
        (Am.sets.same(w1, 1n+a, Nt.Wd.num{q}),
          Am.els.out(rest, ps, ws, 2n+a, Nat.add(Nat.mul(2n, A.Els.len(rest)), 2n+a), 2n+a, K.le.refl(2n+a), K.le.refl(Nat.add(Nat.mul(2n, A.Els.len(rest)), 2n+a)),
            (Inl{L.lin([a], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==})}, (Inl{K.le.refl(2n+a)}, Unit{})), more)))
    case Con{A.El{+w, +m}, +rest} 1n+(+p) Tuple{i, Tuple{k, more}}:
      %L.ring([p, a], L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}, L.P{L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.C{0n}}}, L.V{1n}}, {==}, {==}) : Sp.And(A.Is(Am.Puts([Am.Put{_, v}, Am.Put{1n+_, Nt.Wd.num{q}}], ws), a, w),
        Sp.And(A.Is(Am.Puts([Am.Put{_, v}, Am.Put{1n+_, Nt.Wd.num{q}}], ws), 1n+a, Nt.Wd.num{m}), A.Els.in(A.Els.set(rest, p, A.El{v, q}), Am.Puts([Am.Put{_, v}, Am.Put{1n+_, Nt.Wd.num{q}}], ws), 2n+a)))
      +ps = {Both(p, 2n+a, v, q) : List<&2, Am.Put>}
      +o = {pair.out(p, 2n+a, v, q, a, 2n+a, K.le.refl(2n+a)) : Am.Out(ps, a, 2n+a)}
      (Am.is.out(ps, ws, a, 2n+a, a, w, K.le.refl(a), L.lin([a], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), o, i),
        (Am.is.out(ps, ws, a, 2n+a, 1n+a, Nt.Wd.num{m}, L.lin([a], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), K.le.refl(2n+a), o, k), els.put(rest, ws, 2n+a, p, v, q, more)))

# The block
# ---------

# the version q = 3 + top of the block at b puts v in place of the element j, which was w with the mark m
def News(+q: Nat, +b: Nat, +m: Nat, +w: Nt.Wd) -> List<&2, Am.Put>:
  [Am.Put{q, Nt.Wd.num{b}}, Am.Put{1n+q, Nt.Wd.num{m}}, Am.Put{2n+q, w}]

def Push(+q: Nat, +b: Nat, +m: Nat, +w: Nt.Wd, +j: Nat, +v: Nt.Wd) -> List<&2, Am.Put>:
  Con{Am.Put{q, Nt.Wd.num{b}}, Con{Am.Put{1n+q, Nt.Wd.num{m}}, Con{Am.Put{2n+q, w}, Con{Am.Put{Ag.Place(j, b), v}, Con{Am.Put{1n+Ag.Place(j, b), Nt.Wd.num{q}}, Con{Am.Put{b, Nt.Wd.num{q}}, Nil{}}}}}}}

def push.parts(+q: Nat, +b: Nat, +m: Nat, +w: Nt.Wd, +j: Nat, +v: Nt.Wd, +ws: List<&2, Nt.Wd>) ->
  {Am.Puts(Push(q, b, m, w, j, v), ws) == Am.Puts([Am.Put{b, Nt.Wd.num{q}}], Am.Puts(Both(j, 2n+b, v, q), Am.Puts(News(q, b, m, w), ws))) : List<&2, Nt.Wd>}:
  {==}

# the three words of the version
def news.in(+q: Nat, +b: Nat, +m: Nat, +w: Nt.Wd, +ws: List<&2, Nt.Wd>) ->
  Sp.And(A.Is(Am.Puts(News(q, b, m, w), ws), q, Nt.Wd.num{b}), Sp.And(A.Is(Am.Puts(News(q, b, m, w), ws), 1n+q, Nt.Wd.num{m}), A.Is(Am.Puts(News(q, b, m, w), ws), 2n+q, w))):
  +w1 = Nt.Flat.sets(ws, q, Nt.Wd.num{b})
  +w2 = Nt.Flat.sets(w1, 1n+q, Nt.Wd.num{m})
  (Am.is.out([Am.Put{1n+q, Nt.Wd.num{m}}, Am.Put{2n+q, w}], w1, q, 1n+q, q, Nt.Wd.num{b}, K.le.refl(q), K.le.refl(1n+q), (Inr{K.le.refl(1n+q)}, (Inr{L.lin([q], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==})}, Unit{})), Am.sets.same(ws, q, Nt.Wd.num{b})),
    (Am.is.out([Am.Put{2n+q, w}], w2, 1n+q, 2n+q, 1n+q, Nt.Wd.num{m}, K.le.refl(1n+q), K.le.refl(2n+q), (Inr{K.le.refl(2n+q)}, Unit{}), Am.sets.same(w1, 1n+q, Nt.Wd.num{m})), Am.sets.same(w2, 2n+q, w)))

def four(-X: Data, -Y: Data, -Z: Data, -G: Data, h: Sp.And(X, Sp.And(Y, Z)), g: G) -> Sp.And(X, Sp.And(Y, Sp.And(Z, G))):
  (x, (y, z)) = h
  (x, (y, (z, g)))

def news.more(+q: Nat, +b: Nat, +m: Nat, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, -G: Data, g: G) ->
  Sp.And(A.Is(Am.Puts(News(q, b, m, w), ws), q, Nt.Wd.num{b}), Sp.And(A.Is(Am.Puts(News(q, b, m, w), ws), 1n+q, Nt.Wd.num{m}), Sp.And(A.Is(Am.Puts(News(q, b, m, w), ws), 2n+q, w), G))):
  four(A.Is(Am.Puts(News(q, b, m, w), ws), q, Nt.Wd.num{b}), A.Is(Am.Puts(News(q, b, m, w), ws), 1n+q, Nt.Wd.num{m}), A.Is(Am.Puts(News(q, b, m, w), ws), 2n+q, w), G, news.in(q, b, m, w, ws), g)

def Pushed(+k: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +q: Nat, +m: Nat, +w: Nt.Wd, +j: Nat, +v: Nt.Wd) -> A.Blk:
  A.Blk{k, A.Els.set(es, j, A.El{v, q}), Con{A.Old{j, m, w}, us}}

# the memory with the new version
def push.in(+b: Nat, +n: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +m: Nat, +w: Nt.Wd, +j: Nat, +v: Nt.Wd, +q: Nat, +eq: {3n+A.Olds.top(us, A.Block.first(n, b)) == q : Nat}, +ws: List<&2, Nt.Wd>, +len: {A.Els.len(es) == n : Nat},
  +lt: Sp.Le(1n+j, n), +size: A.Is(ws, 1n+b, Nt.Wd.num{n}), +els: A.Els.in(es, ws, 2n+b), +olds: A.Olds.in(us, ws, b, A.Block.first(n, b))) ->
  Sp.And(A.Is(Am.Puts(Push(q, b, m, w, j, v), ws), b, Nt.Wd.num{q}), Sp.And(A.Is(Am.Puts(Push(q, b, m, w, j, v), ws), 1n+b, Nt.Wd.num{n}),
    Sp.And(A.Els.in(A.Els.set(es, j, A.El{v, q}), Am.Puts(Push(q, b, m, w, j, v), ws), 2n+b), A.Olds.in(Con{A.Old{j, m, w}, us}, Am.Puts(Push(q, b, m, w, j, v), ws), b, A.Block.first(n, b))))):
  +p = A.Block.first(n, b)
  +t = A.Olds.top(us, p)
  +x = Ag.Place(j, b)
  +pq = {(%eq : Sp.Le(3n+p, _); L.lin([p, t], L.P{L.C{3n}, L.V{0n}}, L.P{L.C{3n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (Am.top.le(us, p), Unit{}), {==})) : Sp.Le(3n+p, q)}
  +ps1 = News(q, b, m, w)
  +ps2 = Both(j, 2n+b, v, q)
  +ps3 = {[Am.Put{b, Nt.Wd.num{q}}] : List<&2, Am.Put>}
  +ws1 = Am.Puts(ps1, ws)
  +ws2 = Am.Puts(ps2, ws1)
  +i1 = {((K.le.refl(q), L.lin([q], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{3n}, L.V{0n}}, [], Unit{}, {==})), ((L.lin([q], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([q], L.P{L.C{2n}, L.V{0n}}, L.P{L.C{3n}, L.V{0n}}, [], Unit{}, {==})), ((L.lin([q], L.V{0n}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), K.le.refl(3n+q)), Unit{}))) : Inside(ps1, q, 3n+q)}
  +i2 = {((L.lin([b, j], L.P{L.C{2n}, L.V{0n}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.P{L.C{2n}, L.V{0n}}}, [], Unit{}, {==}), L.lin([j, b, n], L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{1n}}}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}], (lt, (lt, Unit{})), {==})),
      ((L.lin([b, j], L.P{L.C{2n}, L.V{0n}}, L.P{L.C{1n}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.P{L.C{2n}, L.V{0n}}}}, [], Unit{}, {==}), L.lin([j, b, n], L.P{L.C{1n}, L.P{L.C{1n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}}}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{1n}}}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}], (lt, (lt, Unit{})), {==})), Unit{})) : Inside(ps2, 2n+b, p)}
  +i3 = {((K.le.refl(b), K.le.refl(1n+b)), Unit{}) : Inside(ps3, b, 1n+b)}
  +lp = {(%Equal.sym(Nat, A.Els.len(es), n, len) : Sp.Le(Nat.add(Nat.mul(2n, _), 2n+b), p); L.lin([n, b], L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}, [], Unit{}, {==})) : Sp.Le(Nat.add(Nat.mul(2n, A.Els.len(es)), 2n+b), p)}
  +es2 = A.Els.set(es, j, A.El{v, q})
  +lp2 = {(%Equal.sym(Nat, A.Els.len(es2), A.Els.len(es), Ae.len.set(es, j, A.El{v, q})) : Sp.Le(Nat.add(Nat.mul(2n, _), 2n+b), p); lp) : Sp.Le(Nat.add(Nat.mul(2n, A.Els.len(es2)), 2n+b), p)}
  +us2 = {Con{A.Old{j, m, w}, us} : List<&2, A.Old>}
  +t2 = {(%eq : Sp.Le(3n+(3n+t), 3n+_); K.le.refl(3n+(3n+t))) : Sp.Le(3n+A.Olds.top(us2, p), 3n+q)}
  (Am.sets.same(ws2, b, Nt.Wd.num{q}),
    (Am.is.out(ps3, ws2, 1n+b, p, 1n+b, Nt.Wd.num{n}, K.le.refl(1n+b), L.lin([b, n], L.P{L.C{2n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}}, [], Unit{}, {==}), out.above(ps3, b, 1n+b, 1n+b, p, K.le.refl(1n+b), i3),
        Am.is.out(ps2, ws1, b, 2n+b, 1n+b, Nt.Wd.num{n}, L.lin([b], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), K.le.refl(2n+b), out.below(ps2, 2n+b, p, b, 2n+b, K.le.refl(2n+b), i2),
          Am.is.out(ps1, ws, b, q, 1n+b, Nt.Wd.num{n}, L.lin([b], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([b, q, n], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{0n}}}}}, L.V{1n}}], (pq, Unit{}), {==}), out.below(ps1, q, 3n+q, b, q, K.le.refl(q), i1), size))),
      (Am.els.out(es2, ps3, ws2, 2n+b, p, 2n+b, K.le.refl(2n+b), lp2, out.above(ps3, b, 1n+b, 2n+b, p, L.lin([b], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), i3),
          els.put(es, ws1, 2n+b, j, v, q, Am.els.out(es, ps1, ws, 2n+b, p, 2n+b, K.le.refl(2n+b), lp, out.below(ps1, q, 3n+q, 2n+b, p, L.lin([p, q], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (pq, Unit{}), {==}), i1), els))),
        Am.olds.out(us2, ps3, ws2, p, 3n+q, b, p, K.le.refl(p), t2, out.above(ps3, b, 1n+b, p, 3n+q, L.lin([b, n], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}}, [], Unit{}, {==}), i3),
          Am.olds.out(us2, ps2, ws1, p, 3n+q, b, p, K.le.refl(p), t2, out.above(ps2, 2n+b, p, p, 3n+q, K.le.refl(p), i2),
            (%Equal.sym(Nat, 3n+t, q, eq) : Sp.And(A.Is(ws1, _, Nt.Wd.num{b}), Sp.And(A.Is(ws1, 1n+_, Nt.Wd.num{m}), Sp.And(A.Is(ws1, 2n+_, w), A.Olds.in(us, ws1, b, p))));
              news.more(q, b, m, w, ws, A.Olds.in(us, ws1, b, p), Am.olds.out(us, ps1, ws, p, q, b, p, K.le.refl(p), L.le.eq(3n+t, q, eq), out.below(ps1, q, 3n+q, p, q, K.le.refl(q), i1), olds))))))))
