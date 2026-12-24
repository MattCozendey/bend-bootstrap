# arrays: words that stay when others change
# ==========================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./arr_spec.bend as A

# One word
# --------

def sets.same(ws: List<&2, Nt.Wd>, x: Nat, +w: Nt.Wd) -> A.Is(Nt.Flat.sets(ws, x, w), x, w):
  match ws x:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+p:
      sets.same(Nil{}, p, w)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      sets.same(rest, p, w)

def sets.other(ws: List<&2, Nt.Wd>, x: Nat, y: Nat, +w: Nt.Wd, h: {Nat.is_eq(x, y) == False{} : Bool}) -> {A.At(Nt.Flat.sets(ws, x, w), y) == A.At(ws, y) : Nt.Wd}:
  match ws x y:
    case Nil{} 0n 0n:
      K.ft({A.At(Nt.Flat.sets(Nil{}, 0n, w), 0n) == A.At(Nil{}, 0n) : Nt.Wd}, h)
    case Nil{} 0n 1n+_:
      {==}
    case Nil{} 1n+_ 0n:
      {==}
    case Nil{} 1n+p 1n+q:
      sets.other(Nil{}, p, q, w, h)
    case Con{+v, +rest} 0n 0n:
      K.ft({A.At(Nt.Flat.sets(Con{v, rest}, 0n, w), 0n) == A.At(Con{v, rest}, 0n) : Nt.Wd}, h)
    case Con{_, _} 0n 1n+_:
      {==}
    case Con{_, _} 1n+_ 0n:
      {==}
    case Con{_, rest} 1n+p 1n+q:
      sets.other(rest, p, q, w, h)

# Some words
# ----------

type Put is Data:
  Put{x: Nat, w: Nt.Wd}

def Puts(ps: List<&2, Put>, ws: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match ps:
    case Nil{}:
      ws
    case Con{Put{x, w}, rest}:
      Puts(rest, Nt.Flat.sets(ws, x, w))

# no word of ps is one from lo to hi
def Out(ps: List<&2, Put>, +lo: Nat, +hi: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Put{+x, _}, rest}:
      Sp.And(Sp.Alt(Sp.Le(1n+x, lo), Sp.Le(hi, x)), Out(rest, lo, hi))

def ne.out(+x: Nat, +lo: Nat, +hi: Nat, +y: Nat, +a: Sp.Le(lo, y), +b: Sp.Le(1n+y, hi), h: Sp.Alt(Sp.Le(1n+x, lo), Sp.Le(hi, x))) -> {Nat.is_eq(x, y) == False{} : Bool}:
  match h:
    case Inl{+l}:
      M.ne.lt(x, y, L.lin([x, y, lo], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.V{2n}, L.V{1n}}], (l, (a, Unit{})), {==}))
    case Inr{+l}:
      M.ne.gt(x, y, L.lin([y, x, hi], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.V{2n}, L.V{1n}}], (b, (l, Unit{})), {==}))

def puts.out(ps: List<&2, Put>, +ws: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +y: Nat, +a: Sp.Le(lo, y), +b: Sp.Le(1n+y, hi), out: Out(ps, lo, hi)) -> {A.At(Puts(ps, ws), y) == A.At(ws, y) : Nt.Wd}:
  match ps:
    case Nil{}:
      {==}
    case Con{Put{+x, +w}, +rest}:
      (o, more) = out
      Equal.trans(Nt.Wd, A.At(Puts(rest, Nt.Flat.sets(ws, x, w)), y), A.At(Nt.Flat.sets(ws, x, w), y), A.At(ws, y),
        puts.out(rest, Nt.Flat.sets(ws, x, w), lo, hi, y, a, b, more), sets.other(ws, x, y, w, ne.out(x, lo, hi, y, a, b, o)))

# a word that stays
def is.out(+ps: List<&2, Put>, +ws: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +y: Nat, +w: Nt.Wd, +a: Sp.Le(lo, y), +b: Sp.Le(1n+y, hi), out: Out(ps, lo, hi), h: A.Is(ws, y, w)) -> A.Is(Puts(ps, ws), y, w):
  Equal.trans(Nt.Wd, A.At(Puts(ps, ws), y), A.At(ws, y), w, puts.out(ps, ws, lo, hi, y, a, b, out), h)

# Blocks that stay
# ----------------

def top.le(us: List<&2, A.Old>, +p: Nat) -> Sp.Le(p, A.Olds.top(us, p)):
  match us:
    case Nil{}:
      K.le.refl(p)
    case Con{_, +rest}:
      L.lin([p, A.Olds.top(rest, p)], L.V{0n}, L.P{L.C{3n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (top.le(rest, p), Unit{}), {==})

def top.len(us: List<&2, A.Old>, +p: Nat) -> {A.Olds.top(us, p) == Nat.add(Nat.mul(3n, A.Olds.len(us)), p) : Nat}:
  match us:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +n = A.Olds.len(rest)
      Equal.trans(Nat, 3n+A.Olds.top(rest, p), 3n+Nat.add(Nat.mul(3n, n), p), Nat.add(Nat.mul(3n, 1n+n), p), Equal.cong(Nat, Nat, x => 3n+x, A.Olds.top(rest, p), Nat.add(Nat.mul(3n, n), p), top.len(rest, p)),
        L.ring([n, p], L.P{L.C{3n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.V{1n}}}, L.P{L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.C{0n}}}}, L.V{1n}}, {==}, {==}))

def els.out(es: List<&2, A.El>, +ps: List<&2, Put>, +ws: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +a: Nat, +l: Sp.Le(lo, a), +h: Sp.Le(Nat.add(Nat.mul(2n, A.Els.len(es)), a), hi), +out: Out(ps, lo, hi),
  in: A.Els.in(es, ws, a)) -> A.Els.in(es, Puts(ps, ws), a):
  match es:
    case Nil{}:
      Unit{}
    case Con{A.El{+w, +m}, +rest}:
      (i, (j, more)) = in
      +n = A.Els.len(rest)
      (is.out(ps, ws, lo, hi, a, w, l, L.lin([a, hi, n], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{1n}, L.V{2n}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.C{0n}}}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==}), out, i),
        (is.out(ps, ws, lo, hi, 1n+a, Nt.Wd.num{m}, L.lin([lo, a], L.V{0n}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (l, Unit{}), {==}), L.lin([a, hi, n], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{1n}, L.V{2n}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.C{0n}}}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==}), out, j),
          els.out(rest, ps, ws, lo, hi, 2n+a, L.lin([lo, a], L.V{0n}, L.P{L.C{2n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (l, Unit{}), {==}), L.lin([n, a, hi], L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.C{0n}}}, L.V{1n}}, L.V{2n}}], (h, Unit{}), {==}), out, more)))

def olds.out(us: List<&2, A.Old>, +ps: List<&2, Put>, +ws: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +b: Nat, +p: Nat, +l: Sp.Le(lo, p), +h: Sp.Le(3n+A.Olds.top(us, p), hi), +out: Out(ps, lo, hi),
  in: A.Olds.in(us, ws, b, p)) -> A.Olds.in(us, Puts(ps, ws), b, p):
  match us:
    case Nil{}:
      is.out(ps, ws, lo, hi, p, Nt.Wd.num{b}, l, L.lin([p, hi], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==}), out, in)
    case Con{A.Old{_, +m, +w}, +rest}:
      (i, (j, (k, more))) = in
      +t = A.Olds.top(rest, p)
      +lt = {L.lin([lo, t, p], L.V{0n}, L.V{1n}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{2n}, L.V{1n}}], (l, (top.le(rest, p), Unit{})), {==}) : Sp.Le(lo, t)}
      (is.out(ps, ws, lo, hi, 3n+t, Nt.Wd.num{b}, L.lin([lo, t], L.V{0n}, L.P{L.C{3n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (lt, Unit{}), {==}), L.lin([t, hi], L.P{L.C{1n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}}], (h, Unit{}), {==}), out, i),
        (is.out(ps, ws, lo, hi, 4n+t, Nt.Wd.num{m}, L.lin([lo, t], L.V{0n}, L.P{L.C{4n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (lt, Unit{}), {==}), L.lin([t, hi], L.P{L.C{1n}, L.P{L.C{4n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}}], (h, Unit{}), {==}), out, j),
          (is.out(ps, ws, lo, hi, 5n+t, w, L.lin([lo, t], L.V{0n}, L.P{L.C{5n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (lt, Unit{}), {==}), L.lin([t, hi], L.P{L.C{1n}, L.P{L.C{5n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}}], (h, Unit{}), {==}), out, k),
            olds.out(rest, ps, ws, lo, hi, b, p, l, L.lin([t, hi], L.P{L.C{3n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}}], (h, Unit{}), {==}), out, more))))

# the end of the newest version
def olds.end(+us: List<&2, A.Old>, +n: Nat, +b: Nat, +le: Sp.Le(A.Olds.len(us), n)) -> Sp.Le(3n+A.Olds.top(us, A.Block.first(n, b)), Nat.add(A.Block.size(n), b)):
  +u = A.Olds.len(us)
  %Equal.sym(Nat, A.Olds.top(us, A.Block.first(n, b)), Nat.add(Nat.mul(3n, u), A.Block.first(n, b)), top.len(us, A.Block.first(n, b))) : Sp.Le(3n+_, Nat.add(A.Block.size(n), b))
  L.lin([u, n, b], L.P{L.C{3n}, L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{2n}}}}}}, L.P{L.P{L.C{5n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}}, L.V{2n}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}], (le, (le, (le, Unit{}))), {==})

def els.end(+e: Nat, +n: Nat, +b: Nat, +eq: {e == n : Nat}) -> Sp.Le(Nat.add(Nat.mul(2n, e), 2n+b), Nat.add(A.Block.size(n), b)):
  %Equal.sym(Nat, e, n, eq) : Sp.Le(Nat.add(Nat.mul(2n, _), 2n+b), Nat.add(A.Block.size(n), b))
  L.lin([n, b], L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.C{2n}, L.V{1n}}}, L.P{L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}, L.V{1n}}, [], Unit{}, {==})

def blk.out(x: A.Blk, +ps: List<&2, Put>, +ws: List<&2, Nt.Wd>, +b: Nat, +fits: A.Blk.fits(x), +out: Out(ps, b, Nat.add(A.Blk.size(x), b)), in: A.Blk.in(x, ws, b)) -> A.Blk.in(x, Puts(ps, ws), b):
  match x:
    case A.Blk{+k, +es, +us}:
      (_, (len, few)) = fits
      (i, (j, (l, o))) = in
      +n = Nt.Flat.size(k)
      +p = A.Block.first(n, b)
      +hi = Nat.add(A.Block.size(n), b)
      (is.out(ps, ws, b, hi, b, Nt.Wd.num{A.Olds.top(us, p)}, K.le.refl(b), L.lin([b, n], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{5n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}}, L.V{0n}}, [], Unit{}, {==}), out, i),
        (is.out(ps, ws, b, hi, 1n+b, Nt.Wd.num{n}, L.lin([b], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([b, n], L.P{L.C{2n}, L.V{0n}}, L.P{L.P{L.C{5n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}}, L.V{0n}}, [], Unit{}, {==}), out, j),
          (els.out(es, ps, ws, b, hi, 2n+b, L.lin([b], L.V{0n}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), els.end(A.Els.len(es), n, b, len), out, l),
            olds.out(us, ps, ws, b, hi, b, p, L.lin([b, n], L.V{0n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}}, [], Unit{}, {==}), olds.end(us, n, b, few), out, o))))

# Directories that stay
# ---------------------

def end.low(ds: List<&2, A.Blk>) -> Sp.Le(8n, A.Dir.end(ds)):
  match ds:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      L.lin([A.Blk.size(x), A.Dir.end(rest)], L.C{8n}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{8n}, L.V{1n}}], (end.low(rest), Unit{}), {==})

# fewer words to stay
def out.less(ps: List<&2, Put>, +lo: Nat, +hi: Nat, +lo2: Nat, +hi2: Nat, +a: Sp.Le(lo, lo2), +b: Sp.Le(hi2, hi), out: Out(ps, lo, hi)) -> Out(ps, lo2, hi2):
  match ps out:
    case Nil{} _:
      Unit{}
    case Con{Put{+x, _}, +rest} Tuple{Inl{+l}, more}:
      (Inl{K.le.trans(1n+x, lo, lo2, l, a)}, out.less(rest, lo, hi, lo2, hi2, a, b, more))
    case Con{Put{+x, _}, +rest} Tuple{Inr{+l}, more}:
      (Inr{K.le.trans(hi2, hi, x, b, l)}, out.less(rest, lo, hi, lo2, hi2, a, b, more))

def blk.fits(x: A.Blk, -b: Nat, fine: A.Blk.fine(x, b)) -> A.Blk.fits(x):
  match x:
    case A.Blk{_, _, _}:
      (h, _) = fine
      h

def dir.out(ds: List<&2, A.Blk>, +ps: List<&2, Put>, +ws: List<&2, Nt.Wd>, +out: Out(ps, 8n, A.Dir.end(ds)), in: A.Dir.in(ds, ws)) -> A.Dir.in(ds, Puts(ps, ws)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      ((+fine, i), more) = in
      +b = A.Dir.end(rest)
      +hi = Nat.add(A.Blk.size(x), b)
      ((fine, blk.out(x, ps, ws, b, blk.fits(x, b, fine), out.less(ps, 8n, hi, b, hi, end.low(rest), K.le.refl(hi), out), i)),
        dir.out(rest, ps, ws, out.less(ps, 8n, hi, 8n, b, {==}, L.le.up(A.Blk.size(x), b), out), more))
