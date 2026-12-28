# arrays: words that stay when others change
# ==========================================

import Base
import ../../../Shared/proofs/kit.bend as K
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

def els.out(+r: Nat, es: List<&2, A.Row()>, +ps: List<&2, Put>, +ws: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +a: Nat, +l: Sp.Le(lo, a), +h: Sp.Le(Nat.add(Nat.mul(A.Els.len(es), r), a), hi), +out: Out(ps, lo, hi),
  fine: A.Els.fine(r, es), in: A.Els.in(r, es, ws, a)) -> A.Els.in(r, es, Puts(ps, ws), a):
  match es:
    case Nil{}:
      Unit{}
    case Con{+w, +rest}:
      ((+len, _), fine2) = fine
      (i, more) = in
      +n = Nat.mul(A.Els.len(rest), r)
      (row.stay(r, w, ps, ws, lo, hi, a, l, L.lin([a, hi, n, r], L.P{L.V{3n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.V{3n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==}), out, len, i),
        els.out(r, rest, ps, ws, lo, hi, Nat.add(r, a), L.lin([lo, a, r], L.V{0n}, L.P{L.V{2n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (l, Unit{}), {==}), L.lin([a, hi, n, r], L.P{L.V{2n}, L.P{L.V{3n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.P{L.V{3n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==}), out, fine2, more))

def ent.out(e: A.Ent, +ps: List<&2, Put>, +ws: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +q: Nat, +l: Sp.Le(lo, q), +h: Sp.Le(Nat.add(A.Ent.size(e), q), hi), +out: Out(ps, lo, hi), in: A.Ent.in(e, ws, q)) -> A.Ent.in(e, Puts(ps, ws), q):
  match e:
    case A.Ent{+t, +b, +p, +j, +w}:
      (i, (k, (m, o))) = in
      +n = List.length(&2, Nt.Wd, w)
      (is.out(ps, ws, lo, hi, q, A.Sh.wd(t, b), l, L.lin([q, hi, n], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{3n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==}), out, i),
        (is.out(ps, ws, lo, hi, 1n+q, Nt.Wd.num{p}, L.lin([lo, q], L.V{0n}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (l, Unit{}), {==}), L.lin([q, hi, n], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{3n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==}), out, k),
          (is.out(ps, ws, lo, hi, 2n+q, Nt.Wd.num{j}, L.lin([lo, q], L.V{0n}, L.P{L.C{2n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (l, Unit{}), {==}), L.lin([q, hi, n], L.P{L.C{3n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.P{L.C{3n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==}), out, m),
            row.out(w, ps, ws, lo, hi, 3n+q, L.lin([lo, q], L.V{0n}, L.P{L.C{3n}, L.V{1n}}, [L.F{L.V{0n}, L.V{1n}}], (l, Unit{}), {==}), L.lin([q, hi, n], L.P{L.V{2n}, L.P{L.C{3n}, L.V{0n}}}, L.V{1n}, [L.F{L.P{L.P{L.C{3n}, L.V{2n}}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==}), out, o))))

def ents.low(vs: List<&2, A.Ent>, +b: Nat) -> Sp.Le(3n+b, A.Ents.end(vs, b)):
  match vs:
    case Nil{}:
      K.le.refl(3n+b)
    case Con{+e, +rest}:
      K.le.trans(3n+b, A.Ents.end(rest, b), Nat.add(A.Ent.size(e), A.Ents.end(rest, b)), ents.low(rest, b), L.le.up(A.Ent.size(e), A.Ents.end(rest, b)))

def ents.out(vs: List<&2, A.Ent>, +ps: List<&2, Put>, +ws: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +b: Nat, +l: Sp.Le(lo, 3n+b), +h: Sp.Le(A.Ents.end(vs, b), hi), +out: Out(ps, lo, hi), in: A.Ents.in(vs, ws, b)) -> A.Ents.in(vs, Puts(ps, ws), b):
  match vs:
    case Nil{}:
      Unit{}
    case Con{+e, +rest}:
      (i, more) = in
      +q = A.Ents.end(rest, b)
      (ent.out(e, ps, ws, lo, hi, q, K.le.trans(lo, 3n+b, q, l, ents.low(rest, b)), h, out, i),
        ents.out(rest, ps, ws, lo, hi, b, l, K.le.trans(q, Nat.add(A.Ent.size(e), q), hi, L.le.up(A.Ent.size(e), q), h), out, more))

def els.end(+r: Nat, +e: Nat, +n: Nat, +b: Nat, +eq: {e == n : Nat}) -> Sp.Le(Nat.add(Nat.mul(e, r), 3n+b), Nat.add(A.Block.size(r, n), b)):
  %Equal.sym(Nat, e, n, eq) : Sp.Le(Nat.add(Nat.mul(_, r), 3n+b), Nat.add(A.Block.size(r, n), b))
  L.lin([Nat.mul(n, r), b], L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, [], Unit{}, {==})

def blk.out(x: A.Blk, +ps: List<&2, Put>, +ws: List<&2, Nt.Wd>, +b: Nat, fine: A.Blk.fine(x, b), +out: Out(ps, b, Nat.add(A.Blk.size(x), b)), in: A.Blk.in(x, ws, b)) -> A.Blk.in(x, Puts(ps, ws), b):
  match x:
    case A.Blk{+t, +k, +es, +us}:
      ((_, (_, len)), (fe, _)) = fine
      (i, (j, (s, l))) = in
      +n = Nt.Flat.size(k)
      +r = A.Sh.r(t)
      +hi = Nat.add(A.Block.size(r, n), b)
      (is.out(ps, ws, b, hi, b, Nt.Wd.num{A.Olds.top(us, 2n+b)}, K.le.refl(b), L.lin([Nat.mul(n, r), b], L.P{L.C{1n}, L.V{1n}}, L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, [], Unit{}, {==}), out, i),
        (is.out(ps, ws, b, hi, 1n+b, Nt.Wd.num{n}, L.lin([b], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([Nat.mul(n, r), b], L.P{L.C{2n}, L.V{1n}}, L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, [], Unit{}, {==}), out, j),
          (is.out(ps, ws, b, hi, 2n+b, A.Sh.wd(t, b), L.lin([b], L.V{0n}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), L.lin([Nat.mul(n, r), b], L.P{L.C{3n}, L.V{1n}}, L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, [], Unit{}, {==}), out, s),
            els.out(r, es, ps, ws, b, hi, 3n+b, L.lin([b], L.V{0n}, L.P{L.C{3n}, L.V{0n}}, [], Unit{}, {==}), els.end(r, A.Els.len(es), n, b, len), out, fe, l))))
    case A.Gap{+n}:
      (i, j) = in
      +hi = Nat.add(2n+n, b)
      (is.out(ps, ws, b, hi, b, Nt.Wd.num{0n}, K.le.refl(b), L.lin([b, n], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{2n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==}), out, i),
        is.out(ps, ws, b, hi, 1n+b, Nt.Wd.num{2n+n}, L.lin([b], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([b, n], L.P{L.C{2n}, L.V{0n}}, L.P{L.P{L.C{2n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==}), out, j))
    case A.Log{+n, +vs}:
      (i, (j, (s, l))) = in
      +hi = Nat.add(3n+n, b)
      (is.out(ps, ws, b, hi, b, Nt.Wd.num{1n}, K.le.refl(b), L.lin([b, n], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==}), out, i),
        (is.out(ps, ws, b, hi, 1n+b, Nt.Wd.num{3n+n}, L.lin([b], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([b, n], L.P{L.C{2n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==}), out, j),
          (is.out(ps, ws, b, hi, 2n+b, Nt.Wd.num{A.Ents.end(vs, b)}, L.lin([b], L.V{0n}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), L.lin([b, n], L.P{L.C{3n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==}), out, s),
            ents.out(vs, ps, ws, b, hi, b, L.lin([b], L.V{0n}, L.P{L.C{3n}, L.V{0n}}, [], Unit{}, {==}), L.fst(Sp.Le(A.Ents.end(vs, b), 3n+Nat.add(n, b)), A.Ents.fine(vs), fine), out, l))))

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
    case A.Log{_, _}:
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
