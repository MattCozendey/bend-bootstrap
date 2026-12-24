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

def top.le(+r: Nat, us: List<&2, A.Old>, +p: Nat) -> Sp.Le(p, A.Olds.top(r, us, p)):
  match us:
    case Nil{}:
      K.le.refl(p)
    case Con{_, +rest}:
      L.lin([p, A.Olds.top(r, rest, p), r], L.V{0n}, L.P{L.C{2n}, L.P{L.V{2n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (top.le(r, rest, p), Unit{}), {==})

def top.len(+r: Nat, us: List<&2, A.Old>, +p: Nat) -> {A.Olds.top(r, us, p) == Nat.add(Nat.mul(A.Olds.len(us), 2n+r), p) : Nat}:
  match us:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +x = Nat.mul(A.Olds.len(rest), 2n+r)
      Equal.trans(Nat, 2n+Nat.add(r, A.Olds.top(r, rest, p)), 2n+Nat.add(r, Nat.add(x, p)), Nat.add(Nat.add(2n+r, x), p), Equal.cong(Nat, Nat, y => 2n+Nat.add(r, y), A.Olds.top(r, rest, p), Nat.add(x, p), top.len(r, rest, p)),
        L.ring([x, p, r], L.P{L.C{2n}, L.P{L.V{2n}, L.P{L.V{0n}, L.V{1n}}}}, L.P{L.P{L.P{L.C{2n}, L.V{2n}}, L.V{0n}}, L.V{1n}}, {==}, {==}))

# a * c is at most b * c
def mul.le(a: Nat, b: Nat, +c: Nat, h: Sp.Le(a, b)) -> Sp.Le(Nat.mul(a, c), Nat.mul(b, c)):
  match a b:
    case 0n +b0:
      K.le.of_zero(Nat.mul(b0, c))
    case 1n+(+p) 0n:
      K.ff(Sp.Le(Nat.mul(1n+p, c), 0n), h)
    case 1n+(+p) 1n+(+q):
      L.lin([c, Nat.mul(p, c), Nat.mul(q, c)], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}, [L.F{L.V{1n}, L.V{2n}}], (mul.le(p, q, c, h), Unit{}), {==})

def row.out(w: List<&2, Nt.Wd>, +ps: List<&2, Put>, +ws: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +x: Nat, +l: Sp.Le(lo, x), +h: Sp.Le(Nat.add(List.length(&2, Nt.Wd, w), x), hi), +out: Out(ps, lo, hi), in: A.Row.in(w, ws, x)) -> A.Row.in(w, Puts(ps, ws), x):
  match w:
    case Nil{}:
      Unit{}
    case Con{+v, +rest}:
      (i, more) = in
      +n = List.length(&2, Nt.Wd, rest)
      (is.out(ps, ws, lo, hi, x, v, l, L.lin([x, hi, n], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==}), out, i),
        row.out(rest, ps, ws, lo, hi, 1n+x, L.lin([lo, x], L.V{0n}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (l, Unit{}), {==}), L.lin([x, hi, n], L.P{L.V{2n}, L.P{L.C{1n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==}), out, more))

# the same for a row of r fields
def row.stay(+r: Nat, +w: List<&2, Nt.Wd>, +ps: List<&2, Put>, +ws: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +x: Nat, +l: Sp.Le(lo, x), +h: Sp.Le(Nat.add(r, x), hi), +out: Out(ps, lo, hi), +len: {List.length(&2, Nt.Wd, w) == r : Nat}, in: A.Row.in(w, ws, x)) -> A.Row.in(w, Puts(ps, ws), x):
  row.out(w, ps, ws, lo, hi, x, l, (%Equal.sym(Nat, List.length(&2, Nt.Wd, w), r, len) : Sp.Le(Nat.add(_, x), hi); h), out, in)

def els.out(+r: Nat, es: List<&2, A.El>, +ps: List<&2, Put>, +ws: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +a: Nat, +l: Sp.Le(lo, a), +h: Sp.Le(Nat.add(Nat.mul(A.Els.len(es), 1n+r), a), hi), +out: Out(ps, lo, hi),
  fine: A.Els.fine(r, es), in: A.Els.in(r, es, ws, a)) -> A.Els.in(r, es, Puts(ps, ws), a):
  match es:
    case Nil{}:
      Unit{}
    case Con{A.El{+w, +m}, +rest}:
      ((+len, _), fine2) = fine
      (i, (j, more)) = in
      +n = Nat.mul(A.Els.len(rest), 1n+r)
      (is.out(ps, ws, lo, hi, a, Nt.Wd.num{m}, l, L.lin([a, hi, n, r], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==}), out, i),
        (row.stay(r, w, ps, ws, lo, hi, 1n+a, L.lin([lo, a], L.V{0n}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (l, Unit{}), {==}), L.lin([a, hi, n, r], L.P{L.V{3n}, L.P{L.C{1n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.P{L.P{L.C{1n}, L.V{3n}}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==}), out, len, j),
          els.out(r, rest, ps, ws, lo, hi, 1n+Nat.add(r, a), L.lin([lo, a, r], L.V{0n}, L.P{L.C{1n}, L.P{L.V{2n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (l, Unit{}), {==}), L.lin([n, a, hi, r], L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.V{3n}, L.V{1n}}}}, L.V{2n}, [L.F{L.P{L.P{L.P{L.C{1n}, L.V{3n}}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (h, Unit{}), {==}), out, fine2, more)))

def olds.out(+t: A.Sh, us: List<&2, A.Old>, +ps: List<&2, Put>, +ws: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +b: Nat, +p: Nat, +l: Sp.Le(lo, p), +h: Sp.Le(2n+Nat.add(A.Sh.r(t), A.Olds.top(A.Sh.r(t), us, p)), hi), +out: Out(ps, lo, hi),
  fine: A.Olds.fine(A.Sh.r(t), us), in: A.Olds.in(t, us, ws, b, p)) -> A.Olds.in(t, us, Puts(ps, ws), b, p):
  match us:
    case Nil{}:
      is.out(ps, ws, lo, hi, p, A.Sh.wd(t, b), l, L.lin([p, hi, A.Sh.r(t)], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], (h, Unit{}), {==}), out, in)
    case Con{A.Old{_, +m, +w}, +rest}:
      ((+len, _), fine2) = fine
      (i, (j, (k, more))) = in
      +r = A.Sh.r(t)
      +t0 = A.Olds.top(r, rest, p)
      +q = Nat.add(r, t0)
      +lt = {L.lin([lo, t0, p, r], L.V{0n}, L.P{L.V{3n}, L.V{1n}}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{2n}, L.V{1n}}], (l, (top.le(r, rest, p), Unit{})), {==}) : Sp.Le(lo, q)}
      (is.out(ps, ws, lo, hi, 2n+q, A.Sh.wd(t, b), L.lin([lo, q], L.V{0n}, L.P{L.C{2n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (lt, Unit{}), {==}), L.lin([q, hi, r], L.P{L.C{3n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}}], (h, Unit{}), {==}), out, i),
        (is.out(ps, ws, lo, hi, 3n+q, Nt.Wd.num{m}, L.lin([lo, q], L.V{0n}, L.P{L.C{3n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (lt, Unit{}), {==}), L.lin([q, hi, r], L.P{L.C{4n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}}], (h, Unit{}), {==}), out, j),
          (row.stay(r, w, ps, ws, lo, hi, 4n+q, L.lin([lo, q], L.V{0n}, L.P{L.C{4n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (lt, Unit{}), {==}), L.lin([q, hi, r], L.P{L.V{2n}, L.P{L.C{4n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}}], (h, Unit{}), {==}), out, len, k),
            olds.out(t, rest, ps, ws, lo, hi, b, p, l, L.lin([q, hi, r], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{0n}}}}, L.V{1n}}], (h, Unit{}), {==}), out, fine2, more))))

# the end of the newest version
def olds.end(+r: Nat, +us: List<&2, A.Old>, +n: Nat, +b: Nat, +le: Sp.Le(A.Olds.len(us), n)) -> Sp.Le(2n+Nat.add(r, A.Olds.top(r, us, A.Block.first(r, n, b))), Nat.add(A.Block.size(r, n), b)):
  +u = Nat.mul(A.Olds.len(us), 2n+r)
  +p = A.Block.first(r, n, b)
  %Equal.sym(Nat, A.Olds.top(r, us, p), Nat.add(u, p), top.len(r, us, p)) : Sp.Le(2n+Nat.add(r, _), Nat.add(A.Block.size(r, n), b))
  L.lin([u, Nat.mul(n, 2n+r), Nat.mul(n, 1n+r), b, r], L.P{L.C{2n}, L.P{L.V{4n}, L.P{L.V{0n}, L.P{L.V{2n}, L.P{L.C{2n}, L.V{3n}}}}}}, L.P{L.P{L.P{L.C{4n}, L.V{4n}}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}, [L.F{L.V{0n}, L.V{1n}}], (mul.le(A.Olds.len(us), n, 2n+r, le), Unit{}), {==})

def els.end(+r: Nat, +e: Nat, +n: Nat, +b: Nat, +eq: {e == n : Nat}) -> Sp.Le(Nat.add(Nat.mul(e, 1n+r), 2n+b), Nat.add(A.Block.size(r, n), b)):
  %Equal.sym(Nat, e, n, eq) : Sp.Le(Nat.add(Nat.mul(_, 1n+r), 2n+b), Nat.add(A.Block.size(r, n), b))
  L.lin([Nat.mul(n, 1n+r), Nat.mul(n, 2n+r), b, r], L.P{L.V{0n}, L.P{L.C{2n}, L.V{2n}}}, L.P{L.P{L.P{L.C{4n}, L.V{3n}}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}, [], Unit{}, {==})

def blk.out(x: A.Blk, +ps: List<&2, Put>, +ws: List<&2, Nt.Wd>, +b: Nat, fine: A.Blk.fine(x, b), +out: Out(ps, b, Nat.add(A.Blk.size(x), b)), in: A.Blk.in(x, ws, b)) -> A.Blk.in(x, Puts(ps, ws), b):
  match x:
    case A.Blk{+t, +k, +es, +us}:
      ((_, (_, (len, few))), (_, (fe, fo))) = fine
      (i, (j, (l, o))) = in
      +n = Nt.Flat.size(k)
      +r = A.Sh.r(t)
      +p = A.Block.first(r, n, b)
      +hi = Nat.add(A.Block.size(r, n), b)
      +y = Nat.add(Nat.mul(n, 2n+r), Nat.mul(n, 1n+r))
      (is.out(ps, ws, b, hi, b, Nt.Wd.num{A.Olds.top(r, us, p)}, K.le.refl(b), L.lin([b, y, r], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==}), out, i),
        (is.out(ps, ws, b, hi, 1n+b, Nt.Wd.num{n}, L.lin([b], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([b, y, r], L.P{L.C{2n}, L.V{0n}}, L.P{L.P{L.P{L.C{4n}, L.V{2n}}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==}), out, j),
          (els.out(r, es, ps, ws, b, hi, 2n+b, L.lin([b], L.V{0n}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), els.end(r, A.Els.len(es), n, b, len), out, fe, l),
            olds.out(t, us, ps, ws, b, hi, b, p, L.lin([b, Nat.mul(n, 1n+r)], L.V{0n}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{0n}}}, [], Unit{}, {==}), olds.end(r, us, n, b, few), out, fo, o))))
    case A.Gap{+n}:
      (i, j) = in
      +hi = Nat.add(2n+n, b)
      (is.out(ps, ws, b, hi, b, Nt.Wd.num{0n}, K.le.refl(b), L.lin([b, n], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==}), out, i),
        is.out(ps, ws, b, hi, 1n+b, Nt.Wd.num{2n+n}, L.lin([b], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([b, n], L.P{L.C{2n}, L.V{0n}}, L.P{L.C{2n}, L.P{L.V{1n}, L.V{0n}}}, [], Unit{}, {==}), out, j))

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
    case A.Gap{_}:
      Unit{}
    case A.Blk{_, _, _, _}:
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
      ((fine, blk.out(x, ps, ws, b, fine, out.less(ps, 8n, hi, b, hi, end.low(rest), K.le.refl(hi), out), i)),
        dir.out(rest, ps, ws, out.less(ps, 8n, hi, 8n, b, {==}, L.le.up(A.Blk.size(x), b), out), more))
