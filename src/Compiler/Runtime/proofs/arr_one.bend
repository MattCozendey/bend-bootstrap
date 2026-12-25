# arrays: the words of the memory name one directory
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
import ./arr_dir.bend as Ad
import ./arr_num.bend as An
import ./arr_state.bend as As
import ./arr_fill.bend as Af

import ./gc_num.bend as Gn
import ../../shared/wasm/half.bend as H
import ./arr_tree.bend as At
import ./arr_set.bend as As2

# Words
# -----

def Num.of(+w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.num{n}:
      n
    case _:
      0n

def num.inj(+a: Nat, +b: Nat, e: {Nt.Wd.num{a} == Nt.Wd.num{b} : Nt.Wd}) -> {a == b : Nat}:
  Equal.cong(Nt.Wd, Nat, w => Num.of(w), Nt.Wd.num{a}, Nt.Wd.num{b}, e)

def is.same(+ws: List<&2, Nt.Wd>, +x: Nat, +y: Nat, +v: Nt.Wd, +w: Nt.Wd, e: {x == y : Nat}, h: A.Is(ws, x, v), g: A.Is(ws, y, w)) -> {v == w : Nt.Wd}:
  Equal.trans(Nt.Wd, v, A.At(ws, x), w, Equal.sym(Nt.Wd, A.At(ws, x), v, h), (%Equal.sym(Nat, x, y, e) : {A.At(ws, _) == w : Nt.Wd}; g))

def num.same(+ws: List<&2, Nt.Wd>, +x: Nat, +y: Nat, +a: Nat, +b: Nat, e: {x == y : Nat}, h: A.Is(ws, x, Nt.Wd.num{a}), g: A.Is(ws, y, Nt.Wd.num{b})) -> {a == b : Nat}:
  num.inj(a, b, is.same(ws, x, y, Nt.Wd.num{a}, Nt.Wd.num{b}, e, h, g))

# Elements
# --------

def els.con(+w: List<&2, Nt.Wd>, +m: Nat, +v: List<&2, Nt.Wd>, +l: Nat, +xs: List<&2, A.Row()>, +ys: List<&2, A.Row()>, a: {w == v : List<&2, Nt.Wd>}, b: {m == l : Nat}, c: {xs == ys : List<&2, A.Row()>}) -> {Con{A.El{w, m}, xs} == Con{A.El{v, l}, ys} : List<&2, A.Row()>}:
  %a : {Con{A.El{w, m}, xs} == Con{A.El{_, l}, ys} : List<&2, A.Row()>}
  %b : {Con{A.El{w, m}, xs} == Con{A.El{w, _}, ys} : List<&2, A.Row()>}
  %c : {Con{A.El{w, m}, xs} == Con{A.El{w, m}, _} : List<&2, A.Row()>}
  {==}

def row.con(+w: Nt.Wd, +v: Nt.Wd, +xs: List<&2, Nt.Wd>, +ys: List<&2, Nt.Wd>, a: {w == v : Nt.Wd}, b: {xs == ys : List<&2, Nt.Wd>}) -> {Con{w, xs} == Con{v, ys} : List<&2, Nt.Wd>}:
  %a : {Con{w, xs} == Con{_, ys} : List<&2, Nt.Wd>}
  %b : {Con{w, xs} == Con{w, _} : List<&2, Nt.Wd>}
  {==}

def row.same(w: List<&2, Nt.Wd>, v: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +a: Nat, e: {List.length(&2, Nt.Wd, w) == List.length(&2, Nt.Wd, v) : Nat}, h: A.Row.in(w, ws, a), g: A.Row.in(v, ws, a)) -> {w == v : List<&2, Nt.Wd>}:
  match w v h g:
    case Nil{} Nil{} _ _:
      {==}
    case Nil{} Con{+x, +r} _ _:
      K.zero.succ({Nil{} == Con{x, r} : List<&2, Nt.Wd>}, List.length(&2, Nt.Wd, r), e)
    case Con{+x, +r} Nil{} _ _:
      K.zero.succ({Con{x, r} == Nil{} : List<&2, Nt.Wd>}, List.length(&2, Nt.Wd, r), Equal.sym(Nat, 1n+List.length(&2, Nt.Wd, r), 0n, e))
    case Con{+x, +xs} Con{+y, +ys} Tuple{h1, h2} Tuple{g1, g2}:
      row.con(x, y, xs, ys, is.same(ws, a, a, x, y, {==}, h1, g1), row.same(xs, ys, ws, 1n+a, K.succ.inj(List.length(&2, Nt.Wd, xs), List.length(&2, Nt.Wd, ys), e), h2, g2))

def row.is(+r: Nat, +w: List<&2, Nt.Wd>, +v: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +a: Nat, +b: Nat, e: {a == b : Nat}, fw: A.Row.is(r, w), fv: A.Row.is(r, v), h: A.Row.in(w, ws, a), g: A.Row.in(v, ws, b)) -> {w == v : List<&2, Nt.Wd>}:
  (lw, _) = fw
  (lv, _) = fv
  row.same(w, v, ws, a, Equal.trans(Nat, List.length(&2, Nt.Wd, w), r, List.length(&2, Nt.Wd, v), lw, Equal.sym(Nat, List.length(&2, Nt.Wd, v), r, lv)), h, (%Equal.sym(Nat, a, b, e) : A.Row.in(v, ws, _); g))

def els.same(+r: Nat, es: List<&2, A.Row()>, fs: List<&2, A.Row()>, +ws: List<&2, Nt.Wd>, +a: Nat, e: {A.Els.len(es) == A.Els.len(fs) : Nat}, fe: A.Els.fine(r, es), ff: A.Els.fine(r, fs), h: A.Els.in(r, es, ws, a), g: A.Els.in(r, fs, ws, a)) -> {es == fs : List<&2, A.Row()>}:
  match es fs fe ff h g:
    case Nil{} Nil{} _ _ _ _:
      {==}
    case Nil{} Con{+x, +r0} _ _ _ _:
      K.zero.succ({Nil{} == Con{x, r0} : List<&2, A.Row()>}, A.Els.len(r0), e)
    case Con{+x, +r0} Nil{} _ _ _ _:
      K.zero.succ({Con{x, r0} == Nil{} : List<&2, A.Row()>}, A.Els.len(r0), Equal.sym(Nat, 1n+A.Els.len(r0), 0n, e))
    case Con{A.El{+w, +m}, +xs} Con{A.El{+v, +l}, +ys} Tuple{e1, e2} Tuple{f1, f2} Tuple{h1, Tuple{h2, h3}} Tuple{g1, Tuple{g2, g3}}:
      els.con(w, m, v, l, xs, ys, row.is(r, w, v, ws, 1n+a, 1n+a, {==}, e1, f1, h2, g2), num.same(ws, a, a, m, l, {==}, h1, g1), els.same(r, xs, ys, ws, 1n+Nat.add(r, a), K.succ.inj(A.Els.len(xs), A.Els.len(ys), e), e2, f2, h3, g3))

# Versions
# --------

def set.other(es: List<&2, A.Row()>, j: Nat, i: Nat, +e: A.El, +x: A.El, ne: {Nat.is_eq(j, i) == False{} : Bool}, h: {A.Els.get(es, i) == Some{x} : Maybe<&2, A.Row()>}) -> {A.Els.get(A.Els.set(es, j, e), i) == Some{x} : Maybe<&2, A.Row()>}:
  match es j i:
    case Nil{} _ _:
      h
    case Con{_, _} 0n 0n:
      K.ff({Some{e} == Some{x} : Maybe<&2, A.Row()>}, Equal.sym(Bool, True{}, False{}, ne))
    case Con{_, _} 0n 1n+_:
      h
    case Con{_, _} 1n+_ 0n:
      h
    case Con{_, rest} 1n+p 1n+q:
      set.other(rest, p, q, e, x, ne, h)

# the element that has the mark of the newest version is the one that it replaced
def one.go(+r: Nat, +j: Nat, +i: Nat, +rest: List<&2, A.Old>, +es: List<&2, A.Row()>, +p: Nat, +w: List<&2, Nt.Wd>, +m: Nat, +y: List<&2, Nt.Wd>, +t: Nat, +top: {t == A.Olds.top(r, rest, p) : Nat}, h: A.Marks(r, rest, A.Els.set(es, j, A.El{w, m}), p),
  g: {A.Els.get(es, i) == Some{A.El{y, 2n+Nat.add(r, t)}} : Maybe<&2, A.Row()>}, k: Ae.Known(Nat.is_eq(j, i))) -> {j == i : Nat}:
  match k:
    case Inl{e}:
      K.eq.nat(j, i, e)
    case Inr{ne}:
      +l = {Al.mark.le(r, rest, A.Els.set(es, j, A.El{w, m}), p, i, y, 2n+Nat.add(r, t), h, set.other(es, j, i, A.El{w, m}, A.El{y, 2n+Nat.add(r, t)}, ne, g)) : Sp.Le(2n+Nat.add(r, t), A.Olds.top(r, rest, p))}
      K.ff({j == i : Nat}, L.lin([t, A.Olds.top(r, rest, p), r], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], (l, (L.le.eq(A.Olds.top(r, rest, p), t, Equal.sym(Nat, t, A.Olds.top(r, rest, p), top)), Unit{})), {==}))

def olds.con(+j: Nat, +m: Nat, +w: List<&2, Nt.Wd>, +i: Nat, +l: Nat, +v: List<&2, Nt.Wd>, +xs: List<&2, A.Old>, +ys: List<&2, A.Old>, a: {j == i : Nat}, b: {m == l : Nat}, c: {w == v : List<&2, Nt.Wd>}, d: {xs == ys : List<&2, A.Old>}) ->
  {Con{A.Old{j, m, w}, xs} == Con{A.Old{i, l, v}, ys} : List<&2, A.Old>}:
  %a : {Con{A.Old{j, m, w}, xs} == Con{A.Old{_, l, v}, ys} : List<&2, A.Old>}
  %b : {Con{A.Old{j, m, w}, xs} == Con{A.Old{j, _, v}, ys} : List<&2, A.Old>}
  %c : {Con{A.Old{j, m, w}, xs} == Con{A.Old{j, m, _}, ys} : List<&2, A.Old>}
  %d : {Con{A.Old{j, m, w}, xs} == Con{A.Old{j, m, w}, _} : List<&2, A.Old>}
  {==}

def set.same(+r: Nat, +es: List<&2, A.Row()>, +j: Nat, +m: Nat, +w: List<&2, Nt.Wd>, +i: Nat, +l: Nat, +v: List<&2, Nt.Wd>, +ys: List<&2, A.Old>, +p: Nat, a: {j == i : Nat}, b: {m == l : Nat}, c: {w == v : List<&2, Nt.Wd>}, h: A.Marks(r, ys, A.Els.set(es, i, A.El{v, l}), p)) -> A.Marks(r, ys, A.Els.set(es, j, A.El{w, m}), p):
  %Equal.sym(Nat, j, i, a) : A.Marks(r, ys, A.Els.set(es, _, A.El{w, m}), p)
  %Equal.sym(Nat, m, l, b) : A.Marks(r, ys, A.Els.set(es, i, A.El{w, _}), p)
  %Equal.sym(List<&2, Nt.Wd>, w, v, c) : A.Marks(r, ys, A.Els.set(es, i, A.El{_, l}), p)
  h

def no.top(-A: Data, +r: Nat, +us: List<&2, A.Old>, +p: Nat, e: {p == 2n+Nat.add(r, A.Olds.top(r, us, p)) : Nat}) -> A:
  +t = A.Olds.top(r, us, p)
  K.ff(A, L.lin([t, p, r], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{2n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], (L.le.eq(2n+Nat.add(r, t), p, Equal.sym(Nat, p, 2n+Nat.add(r, t), e)), (Am.top.le(r, us, p), Unit{})), {==}))

def add.inj(r: Nat, +a: Nat, +b: Nat, e: {Nat.add(r, a) == Nat.add(r, b) : Nat}) -> {a == b : Nat}:
  match r:
    case 0n:
      e
    case 1n+(+q):
      add.inj(q, a, b, K.succ.inj(Nat.add(q, a), Nat.add(q, b), e))

def olds.same(+u: A.Sh, us: List<&2, A.Old>, vs: List<&2, A.Old>, +es: List<&2, A.Row()>, +ws: List<&2, Nt.Wd>, +b: Nat, +p: Nat, +e: {A.Olds.top(A.Sh.r(u), us, p) == A.Olds.top(A.Sh.r(u), vs, p) : Nat}, h: A.Marks(A.Sh.r(u), us, es, p), g: A.Marks(A.Sh.r(u), vs, es, p),
  fu: A.Olds.fine(A.Sh.r(u), us), fv: A.Olds.fine(A.Sh.r(u), vs), c: A.Olds.in(u, us, ws, b, p), d: A.Olds.in(u, vs, ws, b, p)) -> {us == vs : List<&2, A.Old>}:
  match us vs h g fu fv c d:
    case Nil{} Nil{} _ _ _ _ _ _:
      {==}
    case Nil{} Con{+o, +rest} _ _ _ _ _ _:
      no.top({Nil{} == Con{o, rest} : List<&2, A.Old>}, A.Sh.r(u), rest, p, e)
    case Con{+o, +rest} Nil{} _ _ _ _ _ _:
      no.top({Con{o, rest} == Nil{} : List<&2, A.Old>}, A.Sh.r(u), rest, p, Equal.sym(Nat, 2n+Nat.add(A.Sh.r(u), A.Olds.top(A.Sh.r(u), rest, p)), p, e))
    case Con{A.Old{+j, +m, +w}, +xs} Con{A.Old{+i, +l, +v}, +ys} Tuple{_, +hs} Tuple{Tuple{+y, gy}, gs} Tuple{u1, u2} Tuple{v1, v2} Tuple{_, Tuple{c2, Tuple{c3, c4}}} Tuple{_, Tuple{d2, Tuple{d3, d4}}}:
      +r = A.Sh.r(u)
      +s = A.Olds.top(r, xs, p)
      +t = A.Olds.top(r, ys, p)
      +st = {add.inj(r, s, t, K.succ.inj(Nat.add(r, s), Nat.add(r, t), K.succ.inj(1n+Nat.add(r, s), 1n+Nat.add(r, t), e))) : {s == t : Nat}}
      +ml = {num.same(ws, 3n+Nat.add(r, s), 3n+Nat.add(r, t), m, l, Equal.cong(Nat, Nat, x => 3n+Nat.add(r, x), s, t, st), c2, d2) : {m == l : Nat}}
      +wv = {row.is(r, w, v, ws, 4n+Nat.add(r, s), 4n+Nat.add(r, t), Equal.cong(Nat, Nat, x => 4n+Nat.add(r, x), s, t, st), u1, v1, c3, d3) : {w == v : List<&2, Nt.Wd>}}
      +ji = {one.go(r, j, i, xs, es, p, w, m, y, t, Equal.sym(Nat, s, t, st), hs, gy, Ae.known(Nat.is_eq(j, i))) : {j == i : Nat}}
      olds.con(j, m, w, i, l, v, xs, ys, ji, ml, wv, olds.same(u, xs, ys, A.Els.set(es, j, A.El{w, m}), ws, b, p, st, hs, set.same(r, es, j, m, w, i, l, v, ys, p, ji, ml, wv, gs), u2, v2, c4, d4))

# Blocks
# ------

def Fine(+x: A.Blk, +ws: List<&2, Nt.Wd>, +b: Nat) -> Data:
  Sp.And(A.Blk.fine(x, b), A.Blk.in(x, ws, b))

def blk.con(+t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +fs: List<&2, A.Row()>, +vs: List<&2, A.Old>, b: {es == fs : List<&2, A.Row()>}, c: {us == vs : List<&2, A.Old>}) -> {A.Blk{t, k, es, us} == A.Blk{t, k, fs, vs} : A.Blk}:
  %b : {A.Blk{t, k, es, us} == A.Blk{t, k, _, vs} : A.Blk}
  %c : {A.Blk{t, k, es, us} == A.Blk{t, k, es, _} : A.Blk}
  {==}

def blk.els(+u: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +fs: List<&2, A.Row()>, +vs: List<&2, A.Old>, +ws: List<&2, Nt.Wd>, +b: Nat, h: Fine(A.Blk{u, k, es, us}, ws, b), g: Fine(A.Blk{u, k, fs, vs}, ws, b)) -> {A.Blk{u, k, es, us} == A.Blk{u, k, fs, vs} : A.Blk}:
  (((_, (_, (le, _))), (hm, (+he, hu))), (h1, (_, (hi, ho)))) = h
  (((_, (_, (lf, _))), (gm, (+ge, gu))), (g1, (_, (gi, go)))) = g
  +r = A.Sh.r(u)
  +n = Nt.Flat.size(k)
  +p = A.Block.first(r, n, b)
  +ee = {els.same(r, es, fs, ws, 2n+b, Equal.trans(Nat, A.Els.len(es), n, A.Els.len(fs), le, Equal.sym(Nat, A.Els.len(fs), n, lf)), he, ge, hi, gi) : {es == fs : List<&2, A.Row()>}}
  blk.con(u, k, es, us, fs, vs, ee, olds.same(u, us, vs, es, ws, b, p, num.same(ws, b, b, A.Olds.top(r, us, p), A.Olds.top(r, vs, p), {==}, h1, g1), hm, (%Equal.sym(List<&2, A.Row()>, es, fs, ee) : A.Marks(r, vs, _, p); gm), hu, gu, ho, go))

# the word of the newest version of a block has its shape
def top.word(+t: A.Sh, us: List<&2, A.Old>, +ws: List<&2, Nt.Wd>, +b: Nat, +p: Nat, h: A.Olds.in(t, us, ws, b, p)) -> A.Is(ws, A.Olds.top(A.Sh.r(t), us, p), A.Sh.wd(t, b)):
  match us h:
    case Nil{} a:
      a
    case Con{A.Old{_, _, _}, _} Tuple{a, _}:
      a

def Wd.sh(w: Nt.Wd) -> A.Sh:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{k, r}, d, _}:
      A.Sh{k, r, d}
    case _:
      A.Sh.one()

def sh.back(t: A.Sh, +b: Nat) -> {Wd.sh(A.Sh.wd(t, b)) == t : A.Sh}:
  match t:
    case A.Sh{_, _, _}:
      {==}

def sh.inj(+t: A.Sh, +u: A.Sh, +b: Nat, e: {A.Sh.wd(t, b) == A.Sh.wd(u, b) : Nt.Wd}) -> {t == u : A.Sh}:
  Equal.trans(A.Sh, t, Wd.sh(A.Sh.wd(t, b)), u, Equal.sym(A.Sh, Wd.sh(A.Sh.wd(t, b)), t, sh.back(t, b)), Equal.trans(A.Sh, Wd.sh(A.Sh.wd(t, b)), Wd.sh(A.Sh.wd(u, b)), u, Equal.cong(Nt.Wd, A.Sh, w => Wd.sh(w), A.Sh.wd(t, b), A.Sh.wd(u, b), e), sh.back(u, b)))

def blk.shape(+t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +u: A.Sh, +j: Nat, +fs: List<&2, A.Row()>, +vs: List<&2, A.Old>, +ws: List<&2, Nt.Wd>, +b: Nat, h: Fine(A.Blk{t, k, es, us}, ws, b), g: Fine(A.Blk{u, j, fs, vs}, ws, b)) -> {t == u : A.Sh}:
  (_, (h1, (_, (_, ho)))) = h
  (_, (g1, (_, (_, go)))) = g
  +p = A.Block.first(A.Sh.r(t), Nt.Flat.size(k), b)
  +q = A.Block.first(A.Sh.r(u), Nt.Flat.size(j), b)
  +x = A.Olds.top(A.Sh.r(t), us, p)
  +y = A.Olds.top(A.Sh.r(u), vs, q)
  sh.inj(t, u, b, is.same(ws, x, y, A.Sh.wd(t, b), A.Sh.wd(u, b), num.same(ws, b, b, x, y, {==}, h1, g1), top.word(t, us, ws, b, p, ho), top.word(u, vs, ws, b, q, go)))

def blk.deep(+t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +ws: List<&2, Nt.Wd>, +b: Nat, h: Fine(A.Blk{t, k, es, us}, ws, b)) -> Sp.And(Sp.Le(k, Nt.Flat.depth()), A.Is(ws, 1n+b, Nt.Wd.num{Nt.Flat.size(k)})):
  (((_, (d, _)), _), (_, (n, _))) = h
  (d, n)

def blk.know(+k: Nat, +j: Nat, +ws: List<&2, Nt.Wd>, +b: Nat, h: Sp.And(Sp.Le(k, Nt.Flat.depth()), A.Is(ws, 1n+b, Nt.Wd.num{Nt.Flat.size(k)})), g: Sp.And(Sp.Le(j, Nt.Flat.depth()), A.Is(ws, 1n+b, Nt.Wd.num{Nt.Flat.size(j)}))) -> {k == j : Nat}:
  (dk, nk) = h
  (dj, nj) = g
  As2.size.inj(k, j, dk, dj, num.same(ws, 1n+b, 1n+b, Nt.Flat.size(k), Nt.Flat.size(j), {==}, nk, nj))

def Nat.less(n: Nat) -> Nat:
  match n:
    case 1n+(1n+p):
      p
    case _:
      0n

def two.inj(+n: Nat, +m: Nat, e: {2n+n == 2n+m : Nat}) -> {n == m : Nat}:
  Equal.cong(Nat, Nat, x => Nat.less(x), 2n+n, 2n+m, e)

def gap.gap(+n: Nat, +m: Nat, +ws: List<&2, Nt.Wd>, +b: Nat, h: Fine(A.Gap{n}, ws, b), g: Fine(A.Gap{m}, ws, b)) -> {A.Gap{n} == A.Gap{m} : A.Blk}:
  (_, (_, i)) = h
  (_, (_, j)) = g
  Equal.cong(Nat, A.Blk, x => A.Gap{x}, n, m, two.inj(n, m, num.same(ws, 1n+b, 1n+b, 2n+n, 2n+m, {==}, i, j)))

# the first word of a block is not 0, but that of a gap is
def gap.blk(-G: Data, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +n: Nat, +ws: List<&2, Nt.Wd>, +b: Nat, h: Fine(A.Blk{t, k, es, us}, ws, b), g: Fine(A.Gap{n}, ws, b)) -> G:
  (_, (i, _)) = h
  (_, (j, _)) = g
  +r = A.Sh.r(t)
  +p = A.Block.first(r, Nt.Flat.size(k), b)
  +top = A.Olds.top(r, us, p)
  +e = {num.same(ws, b, b, top, 0n, {==}, i, j) : {top == 0n : Nat}}
  K.ff(G, L.lin([top, Nat.mul(Nt.Flat.size(k), 1n+r), b], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{1n}, L.P{L.C{2n}, L.V{2n}}}, L.V{0n}}, L.F{L.V{0n}, L.C{0n}}], (Ae.top.low(r, us, p), (L.le.eq(top, 0n, e), Unit{})), {==}))

# LAW: the words at b name one block
def blk.same(x: A.Blk, y: A.Blk, +ws: List<&2, Nt.Wd>, +b: Nat, +h: Sp.And(A.Blk.fine(x, b), A.Blk.in(x, ws, b)), +g: Sp.And(A.Blk.fine(y, b), A.Blk.in(y, ws, b))) -> {x == y : A.Blk}:
  match x y:
    case A.Blk{+t, +k, +es, +us} A.Blk{+u, +j, +fs, +vs}:
      +e = {blk.know(k, j, ws, b, blk.deep(t, k, es, us, ws, b, h), blk.deep(u, j, fs, vs, ws, b, g)) : {k == j : Nat}}
      +o = {blk.shape(t, k, es, us, u, j, fs, vs, ws, b, h, g) : {t == u : A.Sh}}
      %o : {A.Blk{t, k, es, us} == A.Blk{_, j, fs, vs} : A.Blk}
      %e : {A.Blk{t, k, es, us} == A.Blk{t, _, fs, vs} : A.Blk}
      blk.els(t, k, es, us, fs, vs, ws, b, h, (%Equal.sym(Nat, k, j, e) : Fine(A.Blk{t, _, fs, vs}, ws, b); %Equal.sym(A.Sh, t, u, o) : Fine(A.Blk{_, j, fs, vs}, ws, b); g))
    case A.Gap{+n} A.Gap{+m}:
      gap.gap(n, m, ws, b, h, g)
    case A.Blk{+t, +k, +es, +us} A.Gap{+n}:
      gap.blk({A.Blk{t, k, es, us} == A.Gap{n} : A.Blk}, t, k, es, us, n, ws, b, h, g)
    case A.Gap{+n} A.Blk{+t, +k, +es, +us}:
      gap.blk({A.Gap{n} == A.Blk{t, k, es, us} : A.Blk}, t, k, es, us, n, ws, b, g, h)

# Directories
# -----------

# es ends with ds, and has some blocks before it
def Ends(+ds: List<&2, A.Blk>, es: List<&2, A.Blk>) -> Data:
  match es:
    case Nil{}:
      {ds == Nil{} : List<&2, A.Blk>}
    case Con{+x, +rest}:
      Sp.Alt({ds == Con{x, rest} : List<&2, A.Blk>}, Ends(ds, rest))

def ends.nil(es: List<&2, A.Blk>) -> Ends(Nil{}, es):
  match es:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Inr{ends.nil(rest)}

def ends.refl(es: List<&2, A.Blk>) -> Ends(es, es):
  match es:
    case Nil{}:
      {==}
    case Con{_, _}:
      Inl{{==}}

def blk.some(x: A.Blk) -> Sp.Le(1n, A.Blk.size(x)):
  match x:
    case A.Blk{_, _, _, _}:
      {==}
    case A.Gap{_}:
      {==}

def ends.lt.go(+ds: List<&2, A.Blk>, +x: A.Blk, +rest: List<&2, A.Blk>, h: Sp.Alt({ds == rest : List<&2, A.Blk>}, Sp.Le(1n+A.Dir.end(ds), A.Dir.end(rest)))) -> Sp.Le(1n+A.Dir.end(ds), A.Dir.end(Con{x, rest})):
  match h:
    case Inl{+e}:
      %Equal.sym(List<&2, A.Blk>, ds, rest, e) : Sp.Le(1n+A.Dir.end(_), A.Dir.end(Con{x, rest}))
      L.lin([A.Dir.end(rest), A.Blk.size(x)], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.V{0n}}, [L.F{L.C{1n}, L.V{1n}}], (blk.some(x), Unit{}), {==})
    case Inr{+l}:
      L.lin([A.Dir.end(ds), A.Blk.size(x), A.Dir.end(rest)], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}], (l, Unit{}), {==})

def ends.lt(+ds: List<&2, A.Blk>, es: List<&2, A.Blk>, h: Ends(ds, es)) -> Sp.Alt({ds == es : List<&2, A.Blk>}, Sp.Le(1n+A.Dir.end(ds), A.Dir.end(es))):
  match es h:
    case Nil{} e:
      Inl{e}
    case Con{_, _} Inl{e}:
      Inl{e}
    case Con{+x, +rest} Inr{r}:
      Inr{ends.lt.go(ds, x, rest, ends.lt(ds, rest, r))}

def ends.anti(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, a: Sp.Alt({ds == es : List<&2, A.Blk>}, Sp.Le(1n+A.Dir.end(ds), A.Dir.end(es))), b: Sp.Alt({es == ds : List<&2, A.Blk>}, Sp.Le(1n+A.Dir.end(es), A.Dir.end(ds)))) -> {ds == es : List<&2, A.Blk>}:
  match a b:
    case Inl{e} _:
      e
    case Inr{_} Inl{e}:
      Equal.sym(List<&2, A.Blk>, es, ds, e)
    case Inr{+l} Inr{+m}:
      K.ff({ds == es : List<&2, A.Blk>}, L.lin([A.Dir.end(ds), A.Dir.end(es)], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}], (l, (m, Unit{})), {==}))

def At(+ds: List<&2, A.Blk>, +x: A.Blk, +ws: List<&2, Nt.Wd>) -> Data:
  Sp.And(A.Blk.fine(x, A.Dir.end(ds)), A.Blk.in(x, ws, A.Dir.end(ds)))

def ends.here(+x: A.Blk, +y: A.Blk, +ds: List<&2, A.Blk>, +rest: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, h: At(ds, x, ws), g: At(rest, y, ws), +e: {ds == rest : List<&2, A.Blk>}) -> Sp.Alt(Ends(Con{x, ds}, Con{y, rest}), Ends(Con{y, rest}, Con{x, ds})):
  +xy = {blk.same(x, y, ws, A.Dir.end(ds), h, (%Equal.sym(List<&2, A.Blk>, ds, rest, e) : At(_, y, ws); g)) : {x == y : A.Blk}}
  %e : Sp.Alt(Ends(Con{x, ds}, Con{y, _}), Ends(Con{y, _}, Con{x, ds}))
  %xy : Sp.Alt(Ends(Con{x, ds}, Con{_, ds}), Ends(Con{_, ds}, Con{x, ds}))
  Inl{ends.refl(Con{x, ds})}

def ends.up2(+x: A.Blk, +y: A.Blk, +ds: List<&2, A.Blk>, +rest: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, h: At(ds, x, ws), g: At(rest, y, ws), +r: Ends(ds, rest), a: Sp.Alt(Ends(Con{x, ds}, rest), Ends(rest, Con{x, ds}))) ->
  Sp.Alt(Ends(Con{x, ds}, Con{y, rest}), Ends(Con{y, rest}, Con{x, ds})):
  match a:
    case Inl{l}:
      Inl{Inr{l}}
    case Inr{Inl{+e}}:
      Inl{Inr{(%Equal.sym(List<&2, A.Blk>, rest, Con{x, ds}, e) : Ends(Con{x, ds}, _); ends.refl(Con{x, ds}))}}
    case Inr{Inr{+l}}:
      ends.here(x, y, ds, rest, ws, h, g, ends.anti(ds, rest, ends.lt(ds, rest, r), ends.lt(rest, ds, l)))

# the list that is longer has blocks after the shorter one
def ends.up(+x: A.Blk, +ds: List<&2, A.Blk>, es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +h: At(ds, x, ws), g: A.Dir.in(es, ws), a: Ends(ds, es)) -> Sp.Alt(Ends(Con{x, ds}, es), Ends(es, Con{x, ds})):
  match es g a:
    case Nil{} _ _:
      Inr{ends.nil(Con{x, ds})}
    case Con{+y, +rest} Tuple{gy, more} Inr{+r}:
      ends.up2(x, y, ds, rest, ws, h, gy, r, ends.up(x, ds, rest, ws, h, more, r))
    case Con{+y, +rest} Tuple{gy, more} Inl{+e}:
      Inr{Inr{(%e : Ends(_, ds); ends.refl(ds))}}

def ends.of.go(+x: A.Blk, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, h: At(ds, x, ws), g: A.Dir.in(es, ws), a: Sp.Alt(Ends(ds, es), Ends(es, ds))) -> Sp.Alt(Ends(Con{x, ds}, es), Ends(es, Con{x, ds})):
  match a:
    case Inl{l}:
      ends.up(x, ds, es, ws, h, g, l)
    case Inr{l}:
      Inr{Inr{l}}

def ends.of(ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, h: A.Dir.in(ds, ws), +g: A.Dir.in(es, ws)) -> Sp.Alt(Ends(ds, es), Ends(es, ds)):
  match ds h:
    case Nil{} _:
      Inl{ends.nil(es)}
    case Con{+x, +rest} Tuple{hx, more}:
      ends.of.go(x, rest, es, ws, hx, g, ends.of(rest, es, ws, more, g))

def ends.last(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +e: {A.Dir.end(ds) == A.Dir.end(es) : Nat}, a: Sp.Alt({ds == es : List<&2, A.Blk>}, Sp.Le(1n+A.Dir.end(ds), A.Dir.end(es)))) -> {ds == es : List<&2, A.Blk>}:
  match a:
    case Inl{q}:
      q
    case Inr{+l}:
      K.ff({ds == es : List<&2, A.Blk>}, L.lin([A.Dir.end(ds), A.Dir.end(es)], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], (l, (L.le.eq(A.Dir.end(es), A.Dir.end(ds), Equal.sym(Nat, A.Dir.end(ds), A.Dir.end(es), e)), Unit{})), {==}))

def ends.end(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +e: {A.Dir.end(ds) == A.Dir.end(es) : Nat}, a: Sp.Alt(Ends(ds, es), Ends(es, ds))) -> {ds == es : List<&2, A.Blk>}:
  match a:
    case Inl{l}:
      ends.last(ds, es, e, ends.lt(ds, es, l))
    case Inr{l}:
      Equal.sym(List<&2, A.Blk>, es, ds, ends.last(es, ds, Equal.sym(Nat, A.Dir.end(ds), A.Dir.end(es), e), ends.lt(es, ds, l)))

def zero.end(-A: Data, +ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, h: A.Is(ws, 0n, Nt.Wd.num{0n}), g: A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)})) -> A:
  +z = {num.same(ws, 0n, 0n, A.Dir.end(ds), 0n, {==}, g, h) : {A.Dir.end(ds) == 0n : Nat}}
  K.ff(A, L.lin([A.Dir.end(ds)], L.C{1n}, L.C{0n}, [L.F{L.C{8n}, L.V{0n}}, L.F{L.V{0n}, L.C{0n}}], (Am.end.low(ds), (L.le.eq(A.Dir.end(ds), 0n, z), Unit{})), {==}))

def cursor.same(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, h: A.Ends.at(ds, ws), g: A.Ends.at(es, ws)) -> {A.Dir.end(ds) == A.Dir.end(es) : Nat}:
  match h g:
    case Inl{Tuple{_, a}} Inl{Tuple{_, b}}:
      Equal.cong(List<&2, A.Blk>, Nat, x => A.Dir.end(x), ds, es, Equal.trans(List<&2, A.Blk>, ds, Nil{}, es, a, Equal.sym(List<&2, A.Blk>, es, Nil{}, b)))
    case Inl{Tuple{z, _}} Inr{b}:
      zero.end({A.Dir.end(ds) == A.Dir.end(es) : Nat}, es, ws, z, b)
    case Inr{a} Inl{Tuple{z, _}}:
      zero.end({A.Dir.end(ds) == A.Dir.end(es) : Nat}, ds, ws, z, a)
    case Inr{a} Inr{b}:
      num.same(ws, 0n, 0n, A.Dir.end(ds), A.Dir.end(es), {==}, a, b)

# LAW: the word f names one directory
def dir.same(+f: Nt.Wd, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +max: Nat, +top: Nat, h: A.Flat.is(f, ds, max), g: A.Flat.is(f, es, top)) -> {ds == es : List<&2, A.Blk>}:
  (+hi, ((hc, _), _)) = h
  (+gi, ((gc, _), _)) = g
  +ws = Nt.Flat.ws(f)
  ends.end(ds, es, cursor.same(ds, es, ws, hc, gc), ends.of(ds, es, ws, hi, gi))
