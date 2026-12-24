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

def els.con(+w: Nt.Wd, +m: Nat, +v: Nt.Wd, +l: Nat, +xs: List<&2, A.El>, +ys: List<&2, A.El>, a: {w == v : Nt.Wd}, b: {m == l : Nat}, c: {xs == ys : List<&2, A.El>}) -> {Con{A.El{w, m}, xs} == Con{A.El{v, l}, ys} : List<&2, A.El>}:
  %a : {Con{A.El{w, m}, xs} == Con{A.El{_, l}, ys} : List<&2, A.El>}
  %b : {Con{A.El{w, m}, xs} == Con{A.El{w, _}, ys} : List<&2, A.El>}
  %c : {Con{A.El{w, m}, xs} == Con{A.El{w, m}, _} : List<&2, A.El>}
  {==}

def els.same(es: List<&2, A.El>, fs: List<&2, A.El>, +ws: List<&2, Nt.Wd>, +a: Nat, e: {A.Els.len(es) == A.Els.len(fs) : Nat}, h: A.Els.in(es, ws, a), g: A.Els.in(fs, ws, a)) -> {es == fs : List<&2, A.El>}:
  match es fs h g:
    case Nil{} Nil{} _ _:
      {==}
    case Nil{} Con{+x, +r} _ _:
      K.zero.succ({Nil{} == Con{x, r} : List<&2, A.El>}, A.Els.len(r), e)
    case Con{+x, +r} Nil{} _ _:
      K.zero.succ({Con{x, r} == Nil{} : List<&2, A.El>}, A.Els.len(r), Equal.sym(Nat, 1n+A.Els.len(r), 0n, e))
    case Con{A.El{+w, +m}, +xs} Con{A.El{+v, +l}, +ys} Tuple{h1, Tuple{h2, h3}} Tuple{g1, Tuple{g2, g3}}:
      els.con(w, m, v, l, xs, ys, is.same(ws, a, a, w, v, {==}, h1, g1), num.same(ws, 1n+a, 1n+a, m, l, {==}, h2, g2), els.same(xs, ys, ws, 2n+a, K.succ.inj(A.Els.len(xs), A.Els.len(ys), e), h3, g3))

# Versions
# --------

def set.other(es: List<&2, A.El>, j: Nat, i: Nat, +e: A.El, +x: A.El, ne: {Nat.is_eq(j, i) == False{} : Bool}, h: {A.Els.get(es, i) == Some{x} : Maybe<&2, A.El>}) -> {A.Els.get(A.Els.set(es, j, e), i) == Some{x} : Maybe<&2, A.El>}:
  match es j i:
    case Nil{} _ _:
      h
    case Con{_, _} 0n 0n:
      K.ff({Some{e} == Some{x} : Maybe<&2, A.El>}, Equal.sym(Bool, True{}, False{}, ne))
    case Con{_, _} 0n 1n+_:
      h
    case Con{_, _} 1n+_ 0n:
      h
    case Con{_, rest} 1n+p 1n+q:
      set.other(rest, p, q, e, x, ne, h)

# the element that has the mark of the newest version is the one that it replaced
def one.go(+j: Nat, +i: Nat, +rest: List<&2, A.Old>, +es: List<&2, A.El>, +p: Nat, +w: Nt.Wd, +m: Nat, +y: Nt.Wd, +t: Nat, +top: {t == A.Olds.top(rest, p) : Nat}, h: A.Marks(rest, A.Els.set(es, j, A.El{w, m}), p),
  g: {A.Els.get(es, i) == Some{A.El{y, 3n+t}} : Maybe<&2, A.El>}, k: Ae.Known(Nat.is_eq(j, i))) -> {j == i : Nat}:
  match k:
    case Inl{e}:
      K.eq.nat(j, i, e)
    case Inr{ne}:
      +l = {Al.mark.le(rest, A.Els.set(es, j, A.El{w, m}), p, i, y, 3n+t, h, set.other(es, j, i, A.El{w, m}, A.El{y, 3n+t}, ne, g)) : Sp.Le(3n+t, A.Olds.top(rest, p))}
      K.ff({j == i : Nat}, L.lin([t, A.Olds.top(rest, p)], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], (l, (L.le.eq(A.Olds.top(rest, p), t, Equal.sym(Nat, t, A.Olds.top(rest, p), top)), Unit{})), {==}))

def olds.con(+j: Nat, +m: Nat, +w: Nt.Wd, +i: Nat, +l: Nat, +v: Nt.Wd, +xs: List<&2, A.Old>, +ys: List<&2, A.Old>, a: {j == i : Nat}, b: {m == l : Nat}, c: {w == v : Nt.Wd}, d: {xs == ys : List<&2, A.Old>}) ->
  {Con{A.Old{j, m, w}, xs} == Con{A.Old{i, l, v}, ys} : List<&2, A.Old>}:
  %a : {Con{A.Old{j, m, w}, xs} == Con{A.Old{_, l, v}, ys} : List<&2, A.Old>}
  %b : {Con{A.Old{j, m, w}, xs} == Con{A.Old{j, _, v}, ys} : List<&2, A.Old>}
  %c : {Con{A.Old{j, m, w}, xs} == Con{A.Old{j, m, _}, ys} : List<&2, A.Old>}
  %d : {Con{A.Old{j, m, w}, xs} == Con{A.Old{j, m, w}, _} : List<&2, A.Old>}
  {==}

def set.same(+es: List<&2, A.El>, +j: Nat, +m: Nat, +w: Nt.Wd, +i: Nat, +l: Nat, +v: Nt.Wd, +ys: List<&2, A.Old>, +p: Nat, a: {j == i : Nat}, b: {m == l : Nat}, c: {w == v : Nt.Wd}, h: A.Marks(ys, A.Els.set(es, i, A.El{v, l}), p)) -> A.Marks(ys, A.Els.set(es, j, A.El{w, m}), p):
  %Equal.sym(Nat, j, i, a) : A.Marks(ys, A.Els.set(es, _, A.El{w, m}), p)
  %Equal.sym(Nat, m, l, b) : A.Marks(ys, A.Els.set(es, i, A.El{w, _}), p)
  %Equal.sym(Nt.Wd, w, v, c) : A.Marks(ys, A.Els.set(es, i, A.El{_, l}), p)
  h

def no.top(-A: Data, +us: List<&2, A.Old>, +p: Nat, e: {p == 3n+A.Olds.top(us, p) : Nat}) -> A:
  K.ff(A, L.lin([A.Olds.top(us, p), p], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], (L.le.eq(3n+A.Olds.top(us, p), p, Equal.sym(Nat, p, 3n+A.Olds.top(us, p), e)), (Am.top.le(us, p), Unit{})), {==}))

def olds.same(us: List<&2, A.Old>, vs: List<&2, A.Old>, +es: List<&2, A.El>, +ws: List<&2, Nt.Wd>, +b: Nat, +p: Nat, +e: {A.Olds.top(us, p) == A.Olds.top(vs, p) : Nat}, h: A.Marks(us, es, p), g: A.Marks(vs, es, p), c: A.Olds.in(us, ws, b, p), d: A.Olds.in(vs, ws, b, p)) -> {us == vs : List<&2, A.Old>}:
  match us vs h g c d:
    case Nil{} Nil{} _ _ _ _:
      {==}
    case Nil{} Con{+o, +r} _ _ _ _:
      no.top({Nil{} == Con{o, r} : List<&2, A.Old>}, r, p, e)
    case Con{+o, +r} Nil{} _ _ _ _:
      no.top({Con{o, r} == Nil{} : List<&2, A.Old>}, r, p, Equal.sym(Nat, 3n+A.Olds.top(r, p), p, e))
    case Con{A.Old{+j, +m, +w}, +xs} Con{A.Old{+i, +l, +v}, +ys} Tuple{_, +hs} Tuple{Tuple{+y, gy}, gs} Tuple{_, Tuple{c2, Tuple{c3, c4}}} Tuple{_, Tuple{d2, Tuple{d3, d4}}}:
      +s = A.Olds.top(xs, p)
      +t = A.Olds.top(ys, p)
      +st = {K.succ.inj(s, t, K.succ.inj(1n+s, 1n+t, K.succ.inj(2n+s, 2n+t, e))) : {s == t : Nat}}
      +ml = {num.same(ws, 4n+s, 4n+t, m, l, Equal.cong(Nat, Nat, x => 4n+x, s, t, st), c2, d2) : {m == l : Nat}}
      +wv = {is.same(ws, 5n+s, 5n+t, w, v, Equal.cong(Nat, Nat, x => 5n+x, s, t, st), c3, d3) : {w == v : Nt.Wd}}
      +ji = {one.go(j, i, xs, es, p, w, m, y, t, Equal.sym(Nat, s, t, st), hs, gy, Ae.known(Nat.is_eq(j, i))) : {j == i : Nat}}
      olds.con(j, m, w, i, l, v, xs, ys, ji, ml, wv, olds.same(xs, ys, A.Els.set(es, j, A.El{w, m}), ws, b, p, st, hs, set.same(es, j, m, w, i, l, v, ys, p, ji, ml, wv, gs), c4, d4))

# Blocks
# ------

def blk.con(+k: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +j: Nat, +fs: List<&2, A.El>, +vs: List<&2, A.Old>, a: {k == j : Nat}, b: {es == fs : List<&2, A.El>}, c: {us == vs : List<&2, A.Old>}) -> {A.Blk{k, es, us} == A.Blk{j, fs, vs} : A.Blk}:
  %a : {A.Blk{k, es, us} == A.Blk{_, fs, vs} : A.Blk}
  %b : {A.Blk{k, es, us} == A.Blk{k, _, vs} : A.Blk}
  %c : {A.Blk{k, es, us} == A.Blk{k, es, _} : A.Blk}
  {==}

def blk.els(+k: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +fs: List<&2, A.El>, +vs: List<&2, A.Old>, +ws: List<&2, Nt.Wd>, +b: Nat, +p: Nat, +ee: {es == fs : List<&2, A.El>}, t: {A.Olds.top(us, p) == A.Olds.top(vs, p) : Nat},
  h: A.Marks(us, es, p), g: A.Marks(vs, fs, p), c: A.Olds.in(us, ws, b, p), d: A.Olds.in(vs, ws, b, p)) -> {A.Blk{k, es, us} == A.Blk{k, fs, vs} : A.Blk}:
  blk.con(k, es, us, k, fs, vs, {==}, ee, olds.same(us, vs, es, ws, b, p, t, h, (%Equal.sym(List<&2, A.El>, es, fs, ee) : A.Marks(vs, _, p); g), c, d))

def blk.size(+k: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +j: Nat, +fs: List<&2, A.El>, +vs: List<&2, A.Old>, +ws: List<&2, Nt.Wd>, +b: Nat, +e: {k == j : Nat}, h: Sp.And(A.Blk.fine(A.Blk{k, es, us}, b), A.Blk.in(A.Blk{k, es, us}, ws, b)),
  g: Sp.And(A.Blk.fine(A.Blk{k, fs, vs}, b), A.Blk.in(A.Blk{k, fs, vs}, ws, b))) -> {A.Blk{k, es, us} == A.Blk{j, fs, vs} : A.Blk}:
  (((_, (le, _)), (hm, _)), (h1, (_, (hi, ho)))) = h
  (((_, (lf, _)), (gm, _)), (g1, (_, (gi, go)))) = g
  +n = Nt.Flat.size(k)
  +p = A.Block.first(n, b)
  +ee = {els.same(es, fs, ws, 2n+b, Equal.trans(Nat, A.Els.len(es), n, A.Els.len(fs), le, Equal.sym(Nat, A.Els.len(fs), n, lf)), hi, gi) : {es == fs : List<&2, A.El>}}
  %e : {A.Blk{k, es, us} == A.Blk{_, fs, vs} : A.Blk}
  blk.els(k, es, us, fs, vs, ws, b, p, ee, num.same(ws, b, b, A.Olds.top(us, p), A.Olds.top(vs, p), {==}, h1, g1), hm, gm, ho, go)

def blk.deep(+k: Nat, +es: List<&2, A.El>, +us: List<&2, A.Old>, +ws: List<&2, Nt.Wd>, +b: Nat, h: Sp.And(A.Blk.fine(A.Blk{k, es, us}, b), A.Blk.in(A.Blk{k, es, us}, ws, b))) -> Sp.And(Sp.Le(k, Nt.Flat.depth()), A.Is(ws, 1n+b, Nt.Wd.num{Nt.Flat.size(k)})):
  (((d, _), _), (_, (n, _))) = h
  (d, n)

def blk.know(+k: Nat, +j: Nat, +ws: List<&2, Nt.Wd>, +b: Nat, h: Sp.And(Sp.Le(k, Nt.Flat.depth()), A.Is(ws, 1n+b, Nt.Wd.num{Nt.Flat.size(k)})), g: Sp.And(Sp.Le(j, Nt.Flat.depth()), A.Is(ws, 1n+b, Nt.Wd.num{Nt.Flat.size(j)}))) -> {k == j : Nat}:
  (dk, nk) = h
  (dj, nj) = g
  As2.size.inj(k, j, dk, dj, num.same(ws, 1n+b, 1n+b, Nt.Flat.size(k), Nt.Flat.size(j), {==}, nk, nj))

# LAW: the words at b name one block
def blk.same(x: A.Blk, y: A.Blk, +ws: List<&2, Nt.Wd>, +b: Nat, +h: Sp.And(A.Blk.fine(x, b), A.Blk.in(x, ws, b)), +g: Sp.And(A.Blk.fine(y, b), A.Blk.in(y, ws, b))) -> {x == y : A.Blk}:
  match x y:
    case A.Blk{+k, +es, +us} A.Blk{+j, +fs, +vs}:
      +e = {blk.know(k, j, ws, b, blk.deep(k, es, us, ws, b, h), blk.deep(j, fs, vs, ws, b, g)) : {k == j : Nat}}
      blk.size(k, es, us, j, fs, vs, ws, b, e, h, (%Equal.sym(Nat, k, j, e) : Sp.And(A.Blk.fine(A.Blk{_, fs, vs}, b), A.Blk.in(A.Blk{_, fs, vs}, ws, b)); g))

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
    case A.Blk{_, _, _}:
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

def Cursor(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>) -> Data:
  Sp.Alt(Sp.And(A.Is(ws, 0n, Nt.Wd.num{0n}), {ds == Nil{} : List<&2, A.Blk>}), A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)}))

def zero.end(-A: Data, +ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, h: A.Is(ws, 0n, Nt.Wd.num{0n}), g: A.Is(ws, 0n, Nt.Wd.num{A.Dir.end(ds)})) -> A:
  +z = {num.same(ws, 0n, 0n, A.Dir.end(ds), 0n, {==}, g, h) : {A.Dir.end(ds) == 0n : Nat}}
  K.ff(A, L.lin([A.Dir.end(ds)], L.C{1n}, L.C{0n}, [L.F{L.C{8n}, L.V{0n}}, L.F{L.V{0n}, L.C{0n}}], (Am.end.low(ds), (L.le.eq(A.Dir.end(ds), 0n, z), Unit{})), {==}))

def cursor.same(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, h: Cursor(ds, ws), g: Cursor(es, ws)) -> {A.Dir.end(ds) == A.Dir.end(es) : Nat}:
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
  (+hi, (hc, _)) = h
  (+gi, (gc, _)) = g
  +ws = Nt.Flat.ws(f)
  ends.end(ds, es, cursor.same(ds, es, ws, hc, gc), ends.of(ds, es, ws, hi, gi))
