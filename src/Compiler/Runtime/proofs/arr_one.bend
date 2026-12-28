# arrays: the words of the memory name one directory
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
import ../../../Shared/proofs/half.bend as H
import ./arr_tree.bend as At
import ./arr_ver.bend as Av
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

def els.con(+w: List<&2, Nt.Wd>, +v: List<&2, Nt.Wd>, +xs: List<&2, A.Row()>, +ys: List<&2, A.Row()>, a: {w == v : List<&2, Nt.Wd>}, c: {xs == ys : List<&2, A.Row()>}) -> {Con{w, xs} == Con{v, ys} : List<&2, A.Row()>}:
  %a : {Con{w, xs} == Con{_, ys} : List<&2, A.Row()>}
  %c : {Con{w, xs} == Con{w, _} : List<&2, A.Row()>}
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
    case Con{+w, +xs} Con{+v, +ys} Tuple{e1, e2} Tuple{f1, f2} Tuple{h1, h2} Tuple{g1, g2}:
      els.con(w, v, xs, ys, row.is(r, w, v, ws, a, a, {==}, e1, f1, h1, g1), els.same(r, xs, ys, ws, Nat.add(r, a), K.succ.inj(A.Els.len(xs), A.Els.len(ys), e), e2, f2, h2, g2))

# Shapes
# ------

def Wd.sh(w: Nt.Wd) -> A.Sh:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{k, r}, d, _, uw1715}:
      A.Sh{k, r, d}
    case _:
      A.Sh.one()

def sh.back(t: A.Sh, +b: Nat) -> {Wd.sh(A.Sh.wd(t, b)) == t : A.Sh}:
  match t:
    case A.Sh{_, _, _}:
      {==}

def Wd.at(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{k, r}, d, a, uw1716}:
      a
    case _:
      0n

def at.back(t: A.Sh, +b: Nat) -> {Wd.at(A.Sh.wd(t, b)) == b : Nat}:
  match t:
    case A.Sh{_, _, _}:
      {==}

def sh.inj(+t: A.Sh, +u: A.Sh, +b: Nat, +c: Nat, e: {A.Sh.wd(t, b) == A.Sh.wd(u, c) : Nt.Wd}) -> {t == u : A.Sh}:
  Equal.trans(A.Sh, t, Wd.sh(A.Sh.wd(t, b)), u, Equal.sym(A.Sh, Wd.sh(A.Sh.wd(t, b)), t, sh.back(t, b)), Equal.trans(A.Sh, Wd.sh(A.Sh.wd(t, b)), Wd.sh(A.Sh.wd(u, c)), u, Equal.cong(Nt.Wd, A.Sh, w => Wd.sh(w), A.Sh.wd(t, b), A.Sh.wd(u, c), e), sh.back(u, c)))

def at.inj(+t: A.Sh, +u: A.Sh, +b: Nat, +c: Nat, e: {A.Sh.wd(t, b) == A.Sh.wd(u, c) : Nt.Wd}) -> {b == c : Nat}:
  Equal.trans(Nat, b, Wd.at(A.Sh.wd(t, b)), c, Equal.sym(Nat, Wd.at(A.Sh.wd(t, b)), b, at.back(t, b)), Equal.trans(Nat, Wd.at(A.Sh.wd(t, b)), Wd.at(A.Sh.wd(u, c)), c, Equal.cong(Nt.Wd, Nat, w => Wd.at(w), A.Sh.wd(t, b), A.Sh.wd(u, c), e), at.back(u, c)))

# Entries of the log
# ------------------

def ent.con(+t: A.Sh, +b: Nat, +p: Nat, +j: Nat, +w: A.Row(), +u: A.Sh, +c: Nat, +q: Nat, +i: Nat, +v: A.Row(), a: {t == u : A.Sh}, a1: {b == c : Nat}, a2: {p == q : Nat}, a3: {j == i : Nat}, a4: {w == v : A.Row()}) -> {A.Ent{t, b, p, j, w} == A.Ent{u, c, q, i, v} : A.Ent}:
  %a : {A.Ent{t, b, p, j, w} == A.Ent{_, c, q, i, v} : A.Ent}
  %a1 : {A.Ent{t, b, p, j, w} == A.Ent{t, _, q, i, v} : A.Ent}
  %a2 : {A.Ent{t, b, p, j, w} == A.Ent{t, b, _, i, v} : A.Ent}
  %a3 : {A.Ent{t, b, p, j, w} == A.Ent{t, b, p, _, v} : A.Ent}
  %a4 : {A.Ent{t, b, p, j, w} == A.Ent{t, b, p, j, _} : A.Ent}
  {==}

# the version e is at q
def Ent.at(+e: A.Ent, +ws: List<&2, Nt.Wd>, +q: Nat) -> Data:
  Sp.And(A.Ents.fine([e]), A.Ent.in(e, ws, q))

def ent.same(e: A.Ent, f: A.Ent, +ws: List<&2, Nt.Wd>, +q: Nat, h: Ent.at(e, ws, q), g: Ent.at(f, ws, q)) -> {e == f : A.Ent}:
  match e f h g:
    case A.Ent{+t, +b, +p, +j, +w} A.Ent{+u, +c, +o, +i, +v} Tuple{Tuple{lw, _}, Tuple{+h1, Tuple{h2, Tuple{h3, h4}}}} Tuple{Tuple{lv, _}, Tuple{+g1, Tuple{g2, Tuple{g3, g4}}}}:
      +s = {is.same(ws, q, q, A.Sh.wd(t, b), A.Sh.wd(u, c), {==}, h1, g1) : {A.Sh.wd(t, b) == A.Sh.wd(u, c) : Nt.Wd}}
      +tu = {sh.inj(t, u, b, c, s) : {t == u : A.Sh}}
      ent.con(t, b, p, j, w, u, c, o, i, v, tu, at.inj(t, u, b, c, s), num.same(ws, 1n+q, 1n+q, p, o, {==}, h2, g2), num.same(ws, 2n+q, 2n+q, j, i, {==}, h3, g3),
        row.same(w, v, ws, 3n+q, Equal.trans(Nat, List.length(&2, Nt.Wd, w), A.Sh.r(t), List.length(&2, Nt.Wd, v), lw, Equal.sym(Nat, List.length(&2, Nt.Wd, v), A.Sh.r(t), (%Equal.sym(A.Sh, t, u, tu) : {List.length(&2, Nt.Wd, v) == A.Sh.r(_) : Nat}; lv))), h4, g4))

def ent.some(e: A.Ent) -> Sp.Le(1n, A.Ent.size(e)):
  match e:
    case A.Ent{_, _, _, _, _}:
      {==}

# each version is at its place in the chunk at c
def Runs.at(ds: List<&2, A.Ent>, +ws: List<&2, Nt.Wd>, +c: Nat) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      Sp.And(Ent.at(x, ws, A.Ents.end(rest, c)), Runs.at(rest, ws, c))

def runs.at(vs: List<&2, A.Ent>, +ws: List<&2, Nt.Wd>, +c: Nat, f: A.Ents.fine(vs), h: A.Ents.in(vs, ws, c)) -> Runs.at(vs, ws, c):
  match vs f h:
    case Nil{} _ _:
      Unit{}
    case Con{A.Ent{+t, +b, +p, +j, +w}, +rest} Tuple{l, f1} Tuple{i, h1}:
      (((l, Unit{}), i), runs.at(rest, ws, c, f1, h1))

# es ends with ds, and has some blocks before it
def Runs(+ds: List<&2, A.Ent>, es: List<&2, A.Ent>) -> Data:
  match es:
    case Nil{}:
      {ds == Nil{} : List<&2, A.Ent>}
    case Con{+x, +rest}:
      Sp.Alt({ds == Con{x, rest} : List<&2, A.Ent>}, Runs(ds, rest))

def runs.nil(es: List<&2, A.Ent>) -> Runs(Nil{}, es):
  match es:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Inr{runs.nil(rest)}

def runs.refl(es: List<&2, A.Ent>) -> Runs(es, es):
  match es:
    case Nil{}:
      {==}
    case Con{_, _}:
      Inl{{==}}

def runs.lt.go(+c: Nat, +ds: List<&2, A.Ent>, +x: A.Ent, +rest: List<&2, A.Ent>, h: Sp.Alt({ds == rest : List<&2, A.Ent>}, Sp.Le(1n+A.Ents.end(ds, c), A.Ents.end(rest, c)))) -> Sp.Le(1n+A.Ents.end(ds, c), A.Ents.end(Con{x, rest}, c)):
  match h:
    case Inl{+e}:
      %Equal.sym(List<&2, A.Ent>, ds, rest, e) : Sp.Le(1n+A.Ents.end(_, c), A.Ents.end(Con{x, rest}, c))
      L.lin([A.Ents.end(rest, c), A.Ent.size(x)], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.V{0n}}, [L.F{L.C{1n}, L.V{1n}}], (ent.some(x), Unit{}), {==})
    case Inr{+l}:
      L.lin([A.Ents.end(ds, c), A.Ent.size(x), A.Ents.end(rest, c)], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}], (l, Unit{}), {==})

def runs.lt(+c: Nat, +ds: List<&2, A.Ent>, es: List<&2, A.Ent>, h: Runs(ds, es)) -> Sp.Alt({ds == es : List<&2, A.Ent>}, Sp.Le(1n+A.Ents.end(ds, c), A.Ents.end(es, c))):
  match es h:
    case Nil{} e:
      Inl{e}
    case Con{_, _} Inl{e}:
      Inl{e}
    case Con{+x, +rest} Inr{r}:
      Inr{runs.lt.go(c, ds, x, rest, runs.lt(c, ds, rest, r))}

def runs.anti(+c: Nat, +ds: List<&2, A.Ent>, +es: List<&2, A.Ent>, a: Sp.Alt({ds == es : List<&2, A.Ent>}, Sp.Le(1n+A.Ents.end(ds, c), A.Ents.end(es, c))), b: Sp.Alt({es == ds : List<&2, A.Ent>}, Sp.Le(1n+A.Ents.end(es, c), A.Ents.end(ds, c)))) -> {ds == es : List<&2, A.Ent>}:
  match a b:
    case Inl{e} _:
      e
    case Inr{_} Inl{e}:
      Equal.sym(List<&2, A.Ent>, es, ds, e)
    case Inr{+l} Inr{+m}:
      K.ff({ds == es : List<&2, A.Ent>}, L.lin([A.Ents.end(ds, c), A.Ents.end(es, c)], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}], (l, (m, Unit{})), {==}))

def runs.here(+c: Nat, +x: A.Ent, +y: A.Ent, +ds: List<&2, A.Ent>, +rest: List<&2, A.Ent>, +ws: List<&2, Nt.Wd>, h: Ent.at(x, ws, A.Ents.end(ds, c)), g: Ent.at(y, ws, A.Ents.end(rest, c)), +e: {ds == rest : List<&2, A.Ent>}) -> Sp.Alt(Runs(Con{x, ds}, Con{y, rest}), Runs(Con{y, rest}, Con{x, ds})):
  +xy = {ent.same(x, y, ws, A.Ents.end(ds, c), h, (%Equal.sym(List<&2, A.Ent>, ds, rest, e) : Ent.at(y, ws, A.Ents.end(_, c)); g)) : {x == y : A.Ent}}
  %e : Sp.Alt(Runs(Con{x, ds}, Con{y, _}), Runs(Con{y, _}, Con{x, ds}))
  %xy : Sp.Alt(Runs(Con{x, ds}, Con{_, ds}), Runs(Con{_, ds}, Con{x, ds}))
  Inl{runs.refl(Con{x, ds})}

def runs.up2(+c: Nat, +x: A.Ent, +y: A.Ent, +ds: List<&2, A.Ent>, +rest: List<&2, A.Ent>, +ws: List<&2, Nt.Wd>, h: Ent.at(x, ws, A.Ents.end(ds, c)), g: Ent.at(y, ws, A.Ents.end(rest, c)), +r: Runs(ds, rest), a: Sp.Alt(Runs(Con{x, ds}, rest), Runs(rest, Con{x, ds}))) ->
  Sp.Alt(Runs(Con{x, ds}, Con{y, rest}), Runs(Con{y, rest}, Con{x, ds})):
  match a:
    case Inl{l}:
      Inl{Inr{l}}
    case Inr{Inl{+e}}:
      Inl{Inr{(%Equal.sym(List<&2, A.Ent>, rest, Con{x, ds}, e) : Runs(Con{x, ds}, _); runs.refl(Con{x, ds}))}}
    case Inr{Inr{+l}}:
      runs.here(c, x, y, ds, rest, ws, h, g, runs.anti(c, ds, rest, runs.lt(c, ds, rest, r), runs.lt(c, rest, ds, l)))

# the list that is longer has blocks after the shorter one
def runs.up(+c: Nat, +x: A.Ent, +ds: List<&2, A.Ent>, es: List<&2, A.Ent>, +ws: List<&2, Nt.Wd>, +h: Ent.at(x, ws, A.Ents.end(ds, c)), g: Runs.at(es, ws, c), a: Runs(ds, es)) -> Sp.Alt(Runs(Con{x, ds}, es), Runs(es, Con{x, ds})):
  match es g a:
    case Nil{} _ _:
      Inr{runs.nil(Con{x, ds})}
    case Con{+y, +rest} Tuple{gy, more} Inr{+r}:
      runs.up2(c, x, y, ds, rest, ws, h, gy, r, runs.up(c, x, ds, rest, ws, h, more, r))
    case Con{+y, +rest} Tuple{gy, more} Inl{+e}:
      Inr{Inr{(%e : Runs(_, ds); runs.refl(ds))}}

def runs.of.go(+c: Nat, +x: A.Ent, +ds: List<&2, A.Ent>, +es: List<&2, A.Ent>, +ws: List<&2, Nt.Wd>, h: Ent.at(x, ws, A.Ents.end(ds, c)), g: Runs.at(es, ws, c), a: Sp.Alt(Runs(ds, es), Runs(es, ds))) -> Sp.Alt(Runs(Con{x, ds}, es), Runs(es, Con{x, ds})):
  match a:
    case Inl{l}:
      runs.up(c, x, ds, es, ws, h, g, l)
    case Inr{l}:
      Inr{Inr{l}}

def runs.of(+c: Nat, ds: List<&2, A.Ent>, +es: List<&2, A.Ent>, +ws: List<&2, Nt.Wd>, h: Runs.at(ds, ws, c), +g: Runs.at(es, ws, c)) -> Sp.Alt(Runs(ds, es), Runs(es, ds)):
  match ds h:
    case Nil{} _:
      Inl{runs.nil(es)}
    case Con{+x, +rest} Tuple{hx, more}:
      runs.of.go(c, x, rest, es, ws, hx, g, runs.of(c, rest, es, ws, more, g))

def runs.last(+c: Nat, +ds: List<&2, A.Ent>, +es: List<&2, A.Ent>, +e: {A.Ents.end(ds, c) == A.Ents.end(es, c) : Nat}, a: Sp.Alt({ds == es : List<&2, A.Ent>}, Sp.Le(1n+A.Ents.end(ds, c), A.Ents.end(es, c)))) -> {ds == es : List<&2, A.Ent>}:
  match a:
    case Inl{q}:
      q
    case Inr{+l}:
      K.ff({ds == es : List<&2, A.Ent>}, L.lin([A.Ents.end(ds, c), A.Ents.end(es, c)], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], (l, (L.le.eq(A.Ents.end(es, c), A.Ents.end(ds, c), Equal.sym(Nat, A.Ents.end(ds, c), A.Ents.end(es, c), e)), Unit{})), {==}))

def runs.end(+c: Nat, +ds: List<&2, A.Ent>, +es: List<&2, A.Ent>, +e: {A.Ents.end(ds, c) == A.Ents.end(es, c) : Nat}, a: Sp.Alt(Runs(ds, es), Runs(es, ds))) -> {ds == es : List<&2, A.Ent>}:
  match a:
    case Inl{l}:
      runs.last(c, ds, es, e, runs.lt(c, ds, es, l))
    case Inr{l}:
      Equal.sym(List<&2, A.Ent>, es, ds, runs.last(c, es, ds, Equal.sym(Nat, A.Ents.end(ds, c), A.Ents.end(es, c), e), runs.lt(c, es, ds, l)))

# LAW: the words of a chunk name its versions
def ents.same(+vs: List<&2, A.Ent>, +us: List<&2, A.Ent>, +ws: List<&2, Nt.Wd>, +c: Nat, e: {A.Ents.end(vs, c) == A.Ents.end(us, c) : Nat}, f: A.Ents.fine(vs), g: A.Ents.fine(us), h: A.Ents.in(vs, ws, c), k: A.Ents.in(us, ws, c)) -> {vs == us : List<&2, A.Ent>}:
  runs.end(c, vs, us, e, runs.of(c, vs, us, ws, runs.at(vs, ws, c, f, h), runs.at(us, ws, c, g, k)))

# Versions
# --------

# the blocks ys are all of the memory
def Whole(+ys: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>) -> Data:
  Sp.And(A.Dir.in(ys, ws), A.Dir.linked(ys, ys))

def olds.con(+a: Nat, +j: Nat, +w: List<&2, Nt.Wd>, +c: Nat, +i: Nat, +v: List<&2, Nt.Wd>, +xs: List<&2, A.Old>, +ys: List<&2, A.Old>, a0: {a == c : Nat}, a1: {j == i : Nat}, a2: {w == v : List<&2, Nt.Wd>}, a3: {xs == ys : List<&2, A.Old>}) -> {Con{A.Old{a, j, w}, xs} == Con{A.Old{c, i, v}, ys} : List<&2, A.Old>}:
  %a0 : {Con{A.Old{a, j, w}, xs} == Con{A.Old{_, i, v}, ys} : List<&2, A.Old>}
  %a1 : {Con{A.Old{a, j, w}, xs} == Con{A.Old{a, _, v}, ys} : List<&2, A.Old>}
  %a2 : {Con{A.Old{a, j, w}, xs} == Con{A.Old{a, j, _}, ys} : List<&2, A.Old>}
  %a3 : {Con{A.Old{a, j, w}, xs} == Con{A.Old{a, j, w}, _} : List<&2, A.Old>}
  {==}

def no.first.go(-G: Data, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +b: Nat, +c: Nat, +n: Nat, +vs: List<&2, A.Ent>, +l: Sp.Le(3n+c, 2n+b), +e: A.Ent, +u: Sp.Le(Nat.add(A.Ent.size(e), 2n+b), 3n+Nat.add(n, c)), h: Sp.Alt(Sp.And({c == b : Nat}, {A.Log{n, vs} == A.Blk{t, k, es, us} : A.Blk}), Sp.Alt(Sp.Le(Nat.add(3n+n, c), b), Sp.Le(Nat.add(A.Block.size(A.Sh.r(t), Nt.Flat.size(k)), b), c)))) -> G:
  match h:
    case Inl{Tuple{_, e0}}:
      Empty.absurd(G, Av.not.blk(n, vs, t, k, es, us, e0))
    case Inr{Inl{+g}}:
      K.ff(G, L.lin([n, c, b, A.Ent.size(e)], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{3n}, L.P{L.C{2n}, L.V{2n}}}, L.P{L.C{3n}, L.P{L.V{0n}, L.V{1n}}}}, L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (u, (g, Unit{})), {==}))
    case Inr{Inr{+g}}:
      K.ff(G, L.lin([Nat.mul(Nt.Flat.size(k), A.Sh.r(t)), c, b], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{3n}, L.V{1n}}, L.P{L.C{2n}, L.V{2n}}}, L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{2n}}, L.V{1n}}], (l, (g, Unit{})), {==}))

def no.first.at(-G: Data, +ys: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +b: Nat, +has: A.Dir.has(ys, b, A.Blk{t, k, es, us}), +c: Nat, +n: Nat, +vs: List<&2, A.Ent>, +e: A.Ent, +hc: A.Dir.has(ys, c, A.Log{n, vs}), +fine: Sp.Le(A.Ents.end(vs, c), 3n+Nat.add(n, c)), h: Sp.And(A.Ent.in(e, ws, 2n+b), Sp.And(Sp.Le(3n+c, 2n+b), Sp.Le(Nat.add(A.Ent.size(e), 2n+b), A.Ents.end(vs, c))))) -> G:
  (_, (l, u)) = h
  no.first.go(G, t, k, es, us, b, c, n, vs, l, e, K.le.trans(Nat.add(A.Ent.size(e), 2n+b), A.Ents.end(vs, c), 3n+Nat.add(n, c), u, fine), Ad.apart(ys, c, A.Log{n, vs}, b, A.Blk{t, k, es, us}, hc, has))

def no.first.in(-G: Data, +ys: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +b: Nat, +has: A.Dir.has(ys, b, A.Blk{t, k, es, us}), +c: Nat, +n: Nat, +vs: List<&2, A.Ent>, +e: A.Ent, +hc: A.Dir.has(ys, c, A.Log{n, vs}), h: A.Ents.has(vs, c, 2n+b, e), i: Al.Block.is(A.Log{n, vs}, c, ws, A.Dir.end(ys))) -> G:
  (((+fine, _), (_, (_, (_, in)))), _) = i
  no.first.at(G, ys, ws, t, k, es, us, b, has, c, n, vs, e, hc, fine, Al.ents.word(vs, ws, c, 2n+b, e, in, h))

# no version of the log is at the first one of a block
def no.first(-G: Data, +ys: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +in: A.Dir.in(ys, ws), +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +b: Nat, +has: A.Dir.has(ys, b, A.Blk{t, k, es, us}), +e: A.Ent, h: A.Dir.logs(ys, 2n+b, e)) -> G:
  (+c, (+n, (+vs, (+hc, g)))) = h
  no.first.in(G, ys, ws, t, k, es, us, b, has, c, n, vs, e, hc, g, Al.dir.block(ys, ws, c, A.Log{n, vs}, in, hc))

def old.word(+ys: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +in: A.Dir.in(ys, ws), +t: A.Sh, +b: Nat, +p: Nat, +a: Nat, +j: Nat, +w: A.Row(), fw: A.Row.is(A.Sh.r(t), w), h: A.Dir.logs(ys, a, A.Ent{t, b, p, j, w})) -> Ent.at(A.Ent{t, b, p, j, w}, ws, a):
  ((As2.set.len(A.Sh.r(t), w, fw), Unit{}), L.fst(A.Ent.in(A.Ent{t, b, p, j, w}, ws, a), Al.Held(ys, a, 3n+List.length(&2, Nt.Wd, w)), Al.logs.word(ys, ws, a, A.Ent{t, b, p, j, w}, in, h)))

def Ent.p(e: A.Ent) -> Nat:
  match e:
    case A.Ent{_, _, p, _, _}:
      p

def Ent.j(e: A.Ent) -> Nat:
  match e:
    case A.Ent{_, _, _, j, _}:
      j

def Ent.w(e: A.Ent) -> A.Row():
  match e:
    case A.Ent{_, _, _, _, w}:
      w

# x: a block at b of the memory xs with all the versions; y: the same of ys
def olds.same(+t: A.Sh, +b: Nat, us: List<&2, A.Old>, vs: List<&2, A.Old>, +ws: List<&2, Nt.Wd>, +xs: List<&2, A.Blk>, +ys: List<&2, A.Blk>, +ix: A.Dir.in(xs, ws), +iy: A.Dir.in(ys, ws), +k: Nat, +es: List<&2, A.Row()>, +u0: List<&2, A.Old>, +v0: List<&2, A.Old>, +hx: A.Dir.has(xs, b, A.Blk{t, k, es, u0}), +hy: A.Dir.has(ys, b, A.Blk{t, k, es, v0}),
  +e: {A.Olds.top(us, 2n+b) == A.Olds.top(vs, 2n+b) : Nat}, fu: A.Olds.fine(A.Sh.r(t), us), fv: A.Olds.fine(A.Sh.r(t), vs), lu: A.Olds.linked(t, us, b, xs), lv: A.Olds.linked(t, vs, b, ys)) -> {us == vs : List<&2, A.Old>}:
  match us vs fu fv lu lv:
    case Nil{} Nil{} _ _ _ _:
      {==}
    case Nil{} Con{A.Old{+a, +j, +w}, +rest} _ _ _ Tuple{l, _}:
      no.first({Nil{} == Con{A.Old{a, j, w}, rest} : List<&2, A.Old>}, ys, ws, iy, t, k, es, v0, b, hy, A.Ent{t, b, A.Olds.top(rest, 2n+b), j, w}, (%Equal.sym(Nat, 2n+b, a, e) : A.Dir.logs(ys, _, A.Ent{t, b, A.Olds.top(rest, 2n+b), j, w}); l))
    case Con{A.Old{+a, +j, +w}, +rest} Nil{} _ _ Tuple{l, _} _:
      no.first({Con{A.Old{a, j, w}, rest} == Nil{} : List<&2, A.Old>}, xs, ws, ix, t, k, es, u0, b, hx, A.Ent{t, b, A.Olds.top(rest, 2n+b), j, w}, (%e : A.Dir.logs(xs, _, A.Ent{t, b, A.Olds.top(rest, 2n+b), j, w}); l))
    case Con{A.Old{+a, +j, +w}, +us1} Con{A.Old{+c, +i, +v}, +vs1} Tuple{f1, f2} Tuple{g1, g2} Tuple{l1, l2} Tuple{m1, m2}:
      +x = {A.Ent{t, b, A.Olds.top(us1, 2n+b), j, w} : A.Ent}
      +y = {A.Ent{t, b, A.Olds.top(vs1, 2n+b), i, v} : A.Ent}
      +s = {ent.same(x, y, ws, a, old.word(xs, ws, ix, t, b, A.Olds.top(us1, 2n+b), a, j, w, f1, l1), (%Equal.sym(Nat, a, c, e) : Ent.at(y, ws, _); old.word(ys, ws, iy, t, b, A.Olds.top(vs1, 2n+b), c, i, v, g1, m1))) : {x == y : A.Ent}}
      olds.con(a, j, w, c, i, v, us1, vs1, e, Equal.cong(A.Ent, Nat, z => Ent.j(z), x, y, s), Equal.cong(A.Ent, A.Row(), z => Ent.w(z), x, y, s),
        olds.same(t, b, us1, vs1, ws, xs, ys, ix, iy, k, es, u0, v0, hx, hy, Equal.cong(A.Ent, Nat, z => Ent.p(z), x, y, s), f2, g2, l2, m2))

# Blocks
# ------

def Fine(+x: A.Blk, +ws: List<&2, Nt.Wd>, +b: Nat) -> Data:
  Sp.And(A.Blk.fine(x, b), A.Blk.in(x, ws, b))

def blk.con(+t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +fs: List<&2, A.Row()>, +vs: List<&2, A.Old>, b: {es == fs : List<&2, A.Row()>}, c: {us == vs : List<&2, A.Old>}) -> {A.Blk{t, k, es, us} == A.Blk{t, k, fs, vs} : A.Blk}:
  %b : {A.Blk{t, k, es, us} == A.Blk{t, k, _, vs} : A.Blk}
  %c : {A.Blk{t, k, es, us} == A.Blk{t, k, es, _} : A.Blk}
  {==}

# the block x is at b, and is one of the memory ys
def Known(+ys: List<&2, A.Blk>, +x: A.Blk, +ws: List<&2, Nt.Wd>, +b: Nat) -> Data:
  Sp.And(Fine(x, ws, b), Sp.And(A.Dir.has(ys, b, x), Whole(ys, ws)))

def blk.els(+t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +fs: List<&2, A.Row()>, +vs: List<&2, A.Old>, +ws: List<&2, Nt.Wd>, +b: Nat, +xs: List<&2, A.Blk>, +ys: List<&2, A.Blk>, h: Known(xs, A.Blk{t, k, es, us}, ws, b), g: Known(ys, A.Blk{t, k, fs, vs}, ws, b)) -> {A.Blk{t, k, es, us} == A.Blk{t, k, fs, vs} : A.Blk}:
  ((((_, (_, le)), (he, hu)), (h1, (_, (_, hi)))), (+hx, (+ix, lx))) = h
  ((((_, (_, lf)), (ge, gu)), (g1, (_, (_, gi)))), (+hy, (+iy, ly))) = g
  +ee = {els.same(A.Sh.r(t), es, fs, ws, 3n+b, Equal.trans(Nat, A.Els.len(es), Nt.Flat.size(k), A.Els.len(fs), le, Equal.sym(Nat, A.Els.len(fs), Nt.Flat.size(k), lf)), he, ge, hi, gi) : {es == fs : List<&2, A.Row()>}}
  blk.con(t, k, es, us, fs, vs, ee, olds.same(t, b, us, vs, ws, xs, ys, ix, iy, k, es, us, vs, hx, (%Equal.sym(List<&2, A.Row()>, es, fs, ee) : A.Dir.has(ys, b, A.Blk{t, k, _, vs}); hy), num.same(ws, b, b, A.Olds.top(us, 2n+b), A.Olds.top(vs, 2n+b), {==}, h1, g1), hu, gu,
    Av.linked.at(xs, xs, b, A.Blk{t, k, es, us}, lx, hx), Av.linked.at(ys, ys, b, A.Blk{t, k, fs, vs}, ly, hy)))

def blk.shape(+t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +u: A.Sh, +j: Nat, +fs: List<&2, A.Row()>, +vs: List<&2, A.Old>, +ws: List<&2, Nt.Wd>, +b: Nat, h: Fine(A.Blk{t, k, es, us}, ws, b), g: Fine(A.Blk{u, j, fs, vs}, ws, b)) -> {t == u : A.Sh}:
  (_, (_, (_, (h1, _)))) = h
  (_, (_, (_, (g1, _)))) = g
  sh.inj(t, u, b, b, is.same(ws, 2n+b, 2n+b, A.Sh.wd(t, b), A.Sh.wd(u, b), {==}, h1, g1))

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

def Nat.less3(n: Nat) -> Nat:
  match n:
    case 3n+p:
      p
    case _:
      0n

def log.con(+n: Nat, +vs: List<&2, A.Ent>, +m: Nat, +us: List<&2, A.Ent>, a: {n == m : Nat}, b: {vs == us : List<&2, A.Ent>}) -> {A.Log{n, vs} == A.Log{m, us} : A.Blk}:
  %a : {A.Log{n, vs} == A.Log{_, us} : A.Blk}
  %b : {A.Log{n, vs} == A.Log{n, _} : A.Blk}
  {==}

def log.log(+n: Nat, +vs: List<&2, A.Ent>, +m: Nat, +us: List<&2, A.Ent>, +ws: List<&2, Nt.Wd>, +b: Nat, h: Fine(A.Log{n, vs}, ws, b), g: Fine(A.Log{m, us}, ws, b)) -> {A.Log{n, vs} == A.Log{m, us} : A.Blk}:
  ((_, h1), (_, (h2, (h3, h4)))) = h
  ((_, g1), (_, (g2, (g3, g4)))) = g
  log.con(n, vs, m, us, Equal.cong(Nat, Nat, x => Nat.less3(x), 3n+n, 3n+m, num.same(ws, 1n+b, 1n+b, 3n+n, 3n+m, {==}, h2, g2)), ents.same(vs, us, ws, b, num.same(ws, 2n+b, 2n+b, A.Ents.end(vs, b), A.Ents.end(us, b), {==}, h3, g3), h1, g1, h4, g4))

# the first word of a block of elements is an address, but that of a gap or a chunk is less than 2
def blk.no(-G: Data, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +m: Nat, +ws: List<&2, Nt.Wd>, +b: Nat, +xs: List<&2, A.Blk>, +low: Sp.Le(m, 1n), h: Known(xs, A.Blk{t, k, es, us}, ws, b), g: A.Is(ws, b, Nt.Wd.num{m})) -> G:
  ((_, (i, _)), (+hx, (+ix, lx))) = h
  +x = {A.Blk{t, k, es, us} : A.Blk}
  +top = A.Olds.top(us, 2n+b)
  +e = {num.same(ws, b, b, top, m, {==}, i, g) : {top == m : Nat}}
  +wd = {Ag.blk.word(x, xs, ws, ix, top, t, b, es, Av.linked.at(xs, xs, b, x, lx, hx), hx, Al.dir.block(xs, ws, b, x, ix, hx), {==}, Ag.at.top(us, es, 2n+b)) : Ag.Word.at(xs, ws, top, A.Sh.wd(t, b))}
  K.ff(G, L.lin([top, m], L.C{1n}, L.C{0n}, [L.F{L.C{8n}, L.V{0n}}, L.F{L.V{0n}, L.V{1n}}, L.F{L.V{1n}, L.C{1n}}], (Al.held.low(xs, top, 1n, L.snd(A.Is(ws, top, A.Sh.wd(t, b)), Al.Held(xs, top, 1n), wd)), (L.le.eq(top, m, e), (low, Unit{}))), {==}))

def gap.log(-G: Data, +n: Nat, +m: Nat, +vs: List<&2, A.Ent>, +ws: List<&2, Nt.Wd>, +b: Nat, h: Fine(A.Gap{n}, ws, b), g: Fine(A.Log{m, vs}, ws, b)) -> G:
  (_, (i, _)) = h
  (_, (j, _)) = g
  K.zero.succ(G, 0n, num.same(ws, b, b, 0n, 1n, {==}, i, j))

def known.fine(+ys: List<&2, A.Blk>, +x: A.Blk, +ws: List<&2, Nt.Wd>, +b: Nat, h: Known(ys, x, ws, b)) -> Fine(x, ws, b):
  (a, _) = h
  a

def gap.word(+n: Nat, +ws: List<&2, Nt.Wd>, +b: Nat, h: Fine(A.Gap{n}, ws, b)) -> A.Is(ws, b, Nt.Wd.num{0n}):
  (_, (i, _)) = h
  i

def log.word(+n: Nat, +vs: List<&2, A.Ent>, +ws: List<&2, Nt.Wd>, +b: Nat, h: Fine(A.Log{n, vs}, ws, b)) -> A.Is(ws, b, Nt.Wd.num{1n}):
  (_, (i, _)) = h
  i

# LAW: the words at b name one block
def blk.same(x: A.Blk, y: A.Blk, +ws: List<&2, Nt.Wd>, +b: Nat, +xs: List<&2, A.Blk>, +ys: List<&2, A.Blk>, +h: Known(xs, x, ws, b), +g: Known(ys, y, ws, b)) -> {x == y : A.Blk}:
  match x y:
    case A.Blk{+t, +k, +es, +us} A.Blk{+u, +j, +fs, +vs}:
      +h1 = {known.fine(xs, A.Blk{t, k, es, us}, ws, b, h) : Fine(A.Blk{t, k, es, us}, ws, b)}
      +g1 = {known.fine(ys, A.Blk{u, j, fs, vs}, ws, b, g) : Fine(A.Blk{u, j, fs, vs}, ws, b)}
      +e = {blk.know(k, j, ws, b, blk.deep(t, k, es, us, ws, b, h1), blk.deep(u, j, fs, vs, ws, b, g1)) : {k == j : Nat}}
      +o = {blk.shape(t, k, es, us, u, j, fs, vs, ws, b, h1, g1) : {t == u : A.Sh}}
      %o : {A.Blk{t, k, es, us} == A.Blk{_, j, fs, vs} : A.Blk}
      %e : {A.Blk{t, k, es, us} == A.Blk{t, _, fs, vs} : A.Blk}
      blk.els(t, k, es, us, fs, vs, ws, b, xs, ys, h, (%Equal.sym(Nat, k, j, e) : Known(ys, A.Blk{t, _, fs, vs}, ws, b); %Equal.sym(A.Sh, t, u, o) : Known(ys, A.Blk{_, j, fs, vs}, ws, b); g))
    case A.Gap{+n} A.Gap{+m}:
      gap.gap(n, m, ws, b, known.fine(xs, A.Gap{n}, ws, b, h), known.fine(ys, A.Gap{m}, ws, b, g))
    case A.Log{+n, +vs} A.Log{+m, +us}:
      log.log(n, vs, m, us, ws, b, known.fine(xs, A.Log{n, vs}, ws, b, h), known.fine(ys, A.Log{m, us}, ws, b, g))
    case A.Blk{+t, +k, +es, +us} A.Gap{+n}:
      blk.no({A.Blk{t, k, es, us} == A.Gap{n} : A.Blk}, t, k, es, us, 0n, ws, b, xs, {==}, h, gap.word(n, ws, b, known.fine(ys, A.Gap{n}, ws, b, g)))
    case A.Gap{+n} A.Blk{+t, +k, +es, +us}:
      blk.no({A.Gap{n} == A.Blk{t, k, es, us} : A.Blk}, t, k, es, us, 0n, ws, b, ys, {==}, g, gap.word(n, ws, b, known.fine(xs, A.Gap{n}, ws, b, h)))
    case A.Blk{+t, +k, +es, +us} A.Log{+n, +vs}:
      blk.no({A.Blk{t, k, es, us} == A.Log{n, vs} : A.Blk}, t, k, es, us, 1n, ws, b, xs, {==}, h, log.word(n, vs, ws, b, known.fine(ys, A.Log{n, vs}, ws, b, g)))
    case A.Log{+n, +vs} A.Blk{+t, +k, +es, +us}:
      blk.no({A.Log{n, vs} == A.Blk{t, k, es, us} : A.Blk}, t, k, es, us, 1n, ws, b, ys, {==}, g, log.word(n, vs, ws, b, known.fine(xs, A.Log{n, vs}, ws, b, h)))
    case A.Gap{+n} A.Log{+m, +vs}:
      gap.log({A.Gap{n} == A.Log{m, vs} : A.Blk}, n, m, vs, ws, b, known.fine(xs, A.Gap{n}, ws, b, h), known.fine(ys, A.Log{m, vs}, ws, b, g))
    case A.Log{+m, +vs} A.Gap{+n}:
      gap.log({A.Log{m, vs} == A.Gap{n} : A.Blk}, n, m, vs, ws, b, known.fine(ys, A.Gap{n}, ws, b, g), known.fine(xs, A.Log{m, vs}, ws, b, h))

# Directories
# -----------

def blk.some(x: A.Blk) -> Sp.Le(1n, A.Blk.size(x)):
  match x:
    case A.Blk{_, _, _, _}:
      {==}
    case A.Gap{_}:
      {==}
    case A.Log{_, _}:
      {==}

# the blocks ds, which are the first ones of ys, are in the memory
def Dir.at(ds: List<&2, A.Blk>, +ys: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      Sp.And(Known(ys, x, ws, A.Dir.end(rest)), Dir.at(rest, ys, ws))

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

def ends.here(+xs: List<&2, A.Blk>, +ys: List<&2, A.Blk>, +x: A.Blk, +y: A.Blk, +ds: List<&2, A.Blk>, +rest: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, h: Known(xs, x, ws, A.Dir.end(ds)), g: Known(ys, y, ws, A.Dir.end(rest)), +e: {ds == rest : List<&2, A.Blk>}) -> Sp.Alt(Ends(Con{x, ds}, Con{y, rest}), Ends(Con{y, rest}, Con{x, ds})):
  +xy = {blk.same(x, y, ws, A.Dir.end(ds), xs, ys, h, (%Equal.sym(List<&2, A.Blk>, ds, rest, e) : Known(ys, y, ws, A.Dir.end(_)); g)) : {x == y : A.Blk}}
  %e : Sp.Alt(Ends(Con{x, ds}, Con{y, _}), Ends(Con{y, _}, Con{x, ds}))
  %xy : Sp.Alt(Ends(Con{x, ds}, Con{_, ds}), Ends(Con{_, ds}, Con{x, ds}))
  Inl{ends.refl(Con{x, ds})}

def ends.up2(+xs: List<&2, A.Blk>, +ys: List<&2, A.Blk>, +x: A.Blk, +y: A.Blk, +ds: List<&2, A.Blk>, +rest: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, h: Known(xs, x, ws, A.Dir.end(ds)), g: Known(ys, y, ws, A.Dir.end(rest)), +r: Ends(ds, rest), a: Sp.Alt(Ends(Con{x, ds}, rest), Ends(rest, Con{x, ds}))) ->
  Sp.Alt(Ends(Con{x, ds}, Con{y, rest}), Ends(Con{y, rest}, Con{x, ds})):
  match a:
    case Inl{l}:
      Inl{Inr{l}}
    case Inr{Inl{+e}}:
      Inl{Inr{(%Equal.sym(List<&2, A.Blk>, rest, Con{x, ds}, e) : Ends(Con{x, ds}, _); ends.refl(Con{x, ds}))}}
    case Inr{Inr{+l}}:
      ends.here(xs, ys, x, y, ds, rest, ws, h, g, ends.anti(ds, rest, ends.lt(ds, rest, r), ends.lt(rest, ds, l)))

# the list that is longer has blocks after the shorter one
def ends.up(+xs: List<&2, A.Blk>, +ys: List<&2, A.Blk>, +x: A.Blk, +ds: List<&2, A.Blk>, es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +h: Known(xs, x, ws, A.Dir.end(ds)), g: Dir.at(es, ys, ws), a: Ends(ds, es)) -> Sp.Alt(Ends(Con{x, ds}, es), Ends(es, Con{x, ds})):
  match es g a:
    case Nil{} _ _:
      Inr{ends.nil(Con{x, ds})}
    case Con{+y, +rest} Tuple{gy, more} Inr{+r}:
      ends.up2(xs, ys, x, y, ds, rest, ws, h, gy, r, ends.up(xs, ys, x, ds, rest, ws, h, more, r))
    case Con{+y, +rest} Tuple{gy, more} Inl{+e}:
      Inr{Inr{(%e : Ends(_, ds); ends.refl(ds))}}

def ends.of.go(+xs: List<&2, A.Blk>, +ys: List<&2, A.Blk>, +x: A.Blk, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, h: Known(xs, x, ws, A.Dir.end(ds)), g: Dir.at(es, ys, ws), a: Sp.Alt(Ends(ds, es), Ends(es, ds))) -> Sp.Alt(Ends(Con{x, ds}, es), Ends(es, Con{x, ds})):
  match a:
    case Inl{l}:
      ends.up(xs, ys, x, ds, es, ws, h, g, l)
    case Inr{l}:
      Inr{Inr{l}}

def ends.of(+xs: List<&2, A.Blk>, +ys: List<&2, A.Blk>, ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, h: Dir.at(ds, xs, ws), +g: Dir.at(es, ys, ws)) -> Sp.Alt(Ends(ds, es), Ends(es, ds)):
  match ds h:
    case Nil{} _:
      Inl{ends.nil(es)}
    case Con{+x, +rest} Tuple{hx, more}:
      ends.of.go(xs, ys, x, rest, es, ws, hx, g, ends.of(xs, ys, rest, es, ws, more, g))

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

# the first blocks of ys are blocks of it
def ends.tail(+x: A.Blk, +rest: List<&2, A.Blk>, ys: List<&2, A.Blk>, h: Ends(Con{x, rest}, ys)) -> Ends(rest, ys):
  match ys h:
    case Nil{} +e:
      %e : Ends(rest, _)
      Inr{ends.refl(rest)}
    case Con{+y, +more} Inl{+e}:
      %e : Ends(rest, _)
      Inr{ends.refl(rest)}
    case Con{+y, +more} Inr{h1}:
      Inr{ends.tail(x, rest, more, h1)}

def ends.has(+x: A.Blk, +rest: List<&2, A.Blk>, ys: List<&2, A.Blk>, h: Ends(Con{x, rest}, ys)) -> A.Dir.has(ys, A.Dir.end(rest), x):
  match ys h:
    case Nil{} +e:
      %e : A.Dir.has(_, A.Dir.end(rest), x)
      Inl{({==}, {==})}
    case Con{+y, +more} Inl{+e}:
      %e : A.Dir.has(_, A.Dir.end(rest), x)
      Inl{({==}, {==})}
    case Con{+y, +more} Inr{h1}:
      Inr{ends.has(x, rest, more, h1)}

def dir.at(ds: List<&2, A.Blk>, +ys: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, h: A.Dir.in(ds, ws), +e: Ends(ds, ys), +w: Whole(ys, ws)) -> Dir.at(ds, ys, ws):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, more}:
      ((a, (ends.has(x, rest, ys, e), w)), dir.at(rest, ys, ws, more, ends.tail(x, rest, ys, e), w))

def flat.whole(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> Whole(ds, Nt.Flat.ws(f)):
  (hi, ((_, (_, (_, ((_, (l, _)), _)))), _)) = h
  (hi, l)

def whole.at(+ds: List<&2, A.Blk>, +ws: List<&2, Nt.Wd>, +w: Whole(ds, ws)) -> Dir.at(ds, ds, ws):
  dir.at(ds, ds, ws, L.fst(A.Dir.in(ds, ws), A.Dir.linked(ds, ds), w), ends.refl(ds), w)

def flat.cursor(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> A.Ends.at(ds, Nt.Flat.ws(f)):
  (_, ((a, _), _)) = h
  a

# LAW: the word f names one directory
def dir.same(+f: Nt.Wd, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +max: Nat, +top: Nat, +h: A.Flat.is(f, ds, max), +g: A.Flat.is(f, es, top)) -> {ds == es : List<&2, A.Blk>}:
  +ws = Nt.Flat.ws(f)
  ends.end(ds, es, cursor.same(ds, es, ws, flat.cursor(f, ds, max, h), flat.cursor(f, es, top, g)), ends.of(ds, es, ds, es, ws, whole.at(ds, ws, flat.whole(f, ds, max, h)), whole.at(es, ws, flat.whole(f, es, top, g))))
