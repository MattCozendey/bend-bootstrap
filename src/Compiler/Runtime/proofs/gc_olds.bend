# collector: the trees of the old space after a sweep
# ===================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./arr_spec.bend as A
import ./arr_marks.bend as Mk
import ./arr_walk.bend as Wa
import ./arr_sweep.bend as Sw
import ./gc_kept.bend as Ke
import ./arr_heal.bend as He
import ./arr_half.bend as Afh
import ./arr_state.bend as As
import ./gc_inv.bend as In
import ./gc_fits.bend as Ft
import ./arr_ops.bend as Ao

# Words
# -----

def no.of(w: Nt.Wd, +p: {Sp.Wd.is_plain(w) == True{} : Bool}, h: {Sp.Wd.is_arr(w) == False{} : Bool}) -> Mk.No.arr(w):
  match w p h:
    case Nt.Wd.ptr{_, _, _, _} _ _:
      {==}
    case Nt.Wd.ctor{_} _ _:
      {==}
    case Nt.Wd.odd{_} _ _:
      {==}
    case Nt.Wd.lab{_} _ _:
      {==}
    case Nt.Wd.rfl{} _ _:
      {==}
    case Nt.Wd.opq{} _ _:
      {==}
    case Nt.Wd.nil{} _ _:
      {==}
    case Nt.Wd.nat{_} _ _:
      {==}
    case Nt.Wd.word{_, _} _ _:
      {==}
    case Nt.Wd.u32{_} _ _:
      {==}
    case Nt.Wd.fun{_} _ _:
      {==}
    case Nt.Wd.exp{_} _ _:
      {==}
    case Nt.Wd.none{} p0 _:
      K.ff(Mk.No.arr(Nt.Wd.none{}), p0)
    case Nt.Wd.hdr{_, _} _ _:
      {==}
    case Nt.Wd.fwd{+a} p0 _:
      K.ff(Mk.No.arr(Nt.Wd.fwd{a}), p0)
    case Nt.Wd.adr{+a} p0 _:
      K.ff(Mk.No.arr(Nt.Wd.adr{a}), p0)
    case Nt.Wd.num{+a} p0 _:
      K.ff(Mk.No.arr(Nt.Wd.num{a}), p0)
    case Nt.Wd.slot{+a, +b} p0 _:
      K.ff(Mk.No.arr(Nt.Wd.slot{a, b}), p0)
    case Nt.Wd.raw{+a} p0 _:
      K.ff(Mk.No.arr(Nt.Wd.raw{a}), p0)
    case Nt.Wd.flat{+a, +b} p0 _:
      K.ff(Mk.No.arr(Nt.Wd.flat{a, b}), p0)
    case Nt.Wd.arr{+a, +i, +k, +uw1741} _ h0:
      K.ft(Mk.No.arr(Nt.Wd.arr{a, i, k, uw1741}), h0)

def Got.arr(x: Maybe<&2, Bool>) -> Bool:
  match x:
    case Some{b}:
      b
    case None{}:
      False{}

def arr.not(w: Nt.Wd, h: Mk.No.arr(w)) -> {Sp.Wd.is_arr(w) == False{} : Bool}:
  match w h:
    case Nt.Wd.ptr{_, _, _, _} h0:
      {==}
    case Nt.Wd.ctor{_} h0:
      {==}
    case Nt.Wd.odd{_} h0:
      {==}
    case Nt.Wd.lab{_} h0:
      {==}
    case Nt.Wd.rfl{} h0:
      {==}
    case Nt.Wd.opq{} h0:
      {==}
    case Nt.Wd.nil{} h0:
      {==}
    case Nt.Wd.nat{_} h0:
      {==}
    case Nt.Wd.word{_, _} h0:
      {==}
    case Nt.Wd.u32{_} h0:
      {==}
    case Nt.Wd.fun{_} h0:
      {==}
    case Nt.Wd.exp{_} h0:
      {==}
    case Nt.Wd.none{} h0:
      {==}
    case Nt.Wd.hdr{_, _} h0:
      {==}
    case Nt.Wd.fwd{_} h0:
      {==}
    case Nt.Wd.adr{_} h0:
      {==}
    case Nt.Wd.num{_} h0:
      {==}
    case Nt.Wd.arr{_, _, _, _} h0:
      Equal.cong(Maybe<&2, Bool>, Bool, x => Got.arr(x), Some{True{}}, Some{False{}}, h0)
    case Nt.Wd.slot{_, _} h0:
      {==}
    case Nt.Wd.raw{_} h0:
      {==}
    case Nt.Wd.flat{_, _} h0:
      {==}

def fine.to(+ds: List<&2, A.Blk>, +w: Nt.Wd, +p: {Sp.Wd.is_plain(w) == True{} : Bool}, h: Ke.Fine(ds, w)) -> He.Fine(ds, w):
  match h:
    case Inl{no}:
      Inl{no.of(w, p, no)}
    case Inr{more}:
      Inr{more}

def same.to(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, h: He.Same(ds, es, v, w)) -> Ke.Same(ds, es, v, w):
  match h:
    case Inl{Tuple{no, e}}:
      Inl{(arr.not(v, no), e)}
    case Inr{more}:
      Inr{more}

# no array becomes one
def same.keep(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +no: {Sp.Wd.is_arr(v) == False{} : Bool}, h: He.Same(ds, es, v, w)) -> {w == v : Nt.Wd}:
  match h:
    case Inl{Tuple{_, e}}:
      e
    case Inr{Tuple{+a, Tuple{+s, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e, _}}}}}}}}}}:
      K.ft({w == v : Nt.Wd}, (%e : {Sp.Wd.is_arr(_) == False{} : Bool}; no))

# the addresses of arrays have few bits
def arr.plain(+es: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(f, es, max), +c: Nat, +j: Nat, +k: Nat, +u: Bool, +z: Sp.Tree, h: A.Arr(es, c, j, k, z)) -> {Sp.Wd.is_plain(Nt.Wd.arr{c, j, k, u}) == True{} : Bool}:
  (+t, (+ea, (+sees, _))) = h
  Ft.eight(c, A.Flat.end(f), As.flat.cap(f, es, max, hm, flat), Afh.in.sees(f, es, max, c, t, ea, As.flat.cap(f, es, max, hm, flat), flat, sees))

def same.plain(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, +hm: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(f, es, max), +v: Nt.Wd, +w: Nt.Wd, +p: {Sp.Wd.is_plain(v) == True{} : Bool}, h: He.Same(ds, es, v, w)) -> {Sp.Wd.is_plain(w) == True{} : Bool}:
  match h:
    case Inl{Tuple{_, e}}:
      %Equal.sym(Nt.Wd, w, v, e) : {Sp.Wd.is_plain(_) == True{} : Bool}
      p
    case Inr{Tuple{_, Tuple{_, Tuple{+k, Tuple{+c, Tuple{+j, Tuple{_, Tuple{+u, Tuple{+z, Tuple{_, Tuple{e, Tuple{_, g}}}}}}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{c, j, k, u}, e) : {Sp.Wd.is_plain(_) == True{} : Bool}
      arr.plain(es, f, max, hm, flat, c, j, k, u, z, g)

# neither word has the size of a cell, or both have the same
def size.arr(t: Nt.Cell, +a: Nat, +s: Nat, +c: Nat, +j: Nat, +k: Nat, +u: Bool, +u2: Bool) -> {Nt.Op.size.of(t, Nt.Wd.arr{c, j, k, u2}) == Nt.Op.size.of(t, Nt.Wd.arr{a, s, k, u}) : Maybe<&2, Nt.Wd>}:
  match t:
    case Nt.Cell.ctor{_, _}:
      {==}
    case Nt.Cell.pair{_}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

def same.size(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +t: Nt.Cell, +v: Nt.Wd, +w: Nt.Wd, h: He.Same(ds, es, v, w)) -> {Nt.Op.size.of(t, w) == Nt.Op.size.of(t, v) : Maybe<&2, Nt.Wd>}:
  match h:
    case Inl{Tuple{_, e}}:
      Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, x => Nt.Op.size.of(t, x), w, v, e)
    case Inr{Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+c, Tuple{+j, Tuple{+u, Tuple{+u2, Tuple{_, Tuple{+e1, Tuple{+e2, _}}}}}}}}}}}:
      %Equal.sym(Nt.Wd, v, Nt.Wd.arr{a, s, k, u}, e1) : {Nt.Op.size.of(t, w) == Nt.Op.size.of(t, _) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{c, j, k, u2}, e2) : {Nt.Op.size.of(t, _) == Nt.Op.size.of(t, Nt.Wd.arr{a, s, k, u}) : Maybe<&2, Nt.Wd>}
      size.arr(t, a, s, c, j, k, u, u2)

def words.or(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +lo: Nat, +i: Nat, o: Sp.Alt(Sp.Le(i, lo), Sp.Le(1n+lo, i)), one: He.Same(ds, es, Nt.Mem.get(m, lo), Nt.Mem.get(n, lo)), more: Sp.Le(1n+lo, i) -> He.Same(ds, es, Nt.Mem.get(m, i), Nt.Mem.get(n, i)), +le: Sp.Le(lo, i)) -> He.Same(ds, es, Nt.Mem.get(m, i), Nt.Mem.get(n, i)):
  match o:
    case Inl{g}:
      %L.le.anti(lo, i, le, g) : He.Same(ds, es, Nt.Mem.get(m, _), Nt.Mem.get(n, _))
      one
    case Inr{g}:
      more(g)

def words.at(k: Nat, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +lo: Nat, +i: Nat, h: He.Sames(ds, es, Hp.Mem.words(k, m, lo), Hp.Mem.words(k, n, lo)), +le: Sp.Le(lo, i), +lt: Sp.Le(1n+i, Nat.add(k, lo))) -> He.Same(ds, es, Nt.Mem.get(m, i), Nt.Mem.get(n, i)):
  match k h:
    case 0n _:
      K.ff(He.Same(ds, es, Nt.Mem.get(m, i), Nt.Mem.get(n, i)), L.lin([i, lo], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], (lt, (le, Unit{})), {==}))
    case 1n+(+p) Tuple{one, more}:
      words.or(ds, es, m, n, lo, i, M.le.or(i, lo), one, +g => words.at(p, ds, es, m, n, 1n+lo, i, more, g, (%Equal.sym(Nat, Nat.add(p, 1n+lo), 1n+Nat.add(p, lo), L.ring([p, lo], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==})) : Sp.Le(1n+i, _); lt)), le)

# Roots
# -----

def occurs.fine(xs: Sp.Tree, +ds: List<&2, A.Blk>, +w: Nt.Wd, v: Ke.Valid(xs, ds), h: In.Occurs(xs, w)) -> Ke.Fine(ds, w):
  match xs v h:
    case Sp.Tree.leaf{+u} g e:
      %e : Ke.Fine(ds, _)
      g
    case Sp.Tree.cell{_, _, +ks} g o:
      occurs.fine(ks, ds, w, g, o)
    case Sp.Tree.nil{} _ o:
      match o:
    case Sp.Tree.con{+x, _} Tuple{a, _} Inl{o}:
      occurs.fine(x, ds, w, a, o)
    case Sp.Tree.con{_, +rest} Tuple{_, b} Inr{o}:
      occurs.fine(rest, ds, w, b, o)

def ptr.fine(+ds: List<&2, A.Blk>, +t: Nt.Cell, +d: Bool, +w: Nt.Wd, +ks: Sp.Tree, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, h: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, ks, m, Nil{}, cs, a))))) -> He.Fine(ds, w):
  (+a, (+o, (e, _))) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : He.Fine(ds, _)
  Inl{{==}}

def one.fine(z: Sp.Tree, +xs: Sp.Tree, +ds: List<&2, A.Blk>, +v: Ke.Valid(xs, ds), +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +w: Nt.Wd, p: In.Parts(z, xs), h: Sp.Holds(z, m, Nil{}, cs, w)) -> He.Fine(ds, w):
  match z p h:
    case Sp.Tree.leaf{+u} o Tuple{+e, +pl}:
      fine.to(ds, w, pl, (%e : Ke.Fine(ds, _); occurs.fine(xs, ds, u, v, o)))
    case Sp.Tree.cell{+t, +d, +ks} _ g:
      ptr.fine(ds, t, d, w, ks, m, cs, Kp.cell.inv(t, d, ks, m, Nil{}, cs, w, g))
    case Sp.Tree.nil{} _ h0:
      match h0:
    case Sp.Tree.con{_, _} _ h0:
      match h0:

# all words of the old space are fine, as they come from the roots xs
def old.fine(zs: Sp.Tree, +xs: Sp.Tree, +ds: List<&2, A.Blk>, +v: Ke.Valid(xs, ds), +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +a: Nat, p: In.Parts(zs, xs), h: Sp.Holds.list(zs, m, Nil{}, cs, a)) -> He.Fines(ds, Hp.Mem.words(Sp.Tree.count(zs), m, a)):
  match zs p h:
    case Sp.Tree.nil{} _ _:
      Unit{}
    case Sp.Tree.con{+z, +rest} Tuple{p1, p2} Tuple{one, more}:
      (one.fine(z, xs, ds, v, m, cs, Nt.Mem.get(m, a), p1, one), old.fine(rest, xs, ds, v, m, cs, 1n+a, p2, more))
    case Sp.Tree.leaf{_} _ h0:
      match h0:
    case Sp.Tree.cell{_, _, _} _ h0:
      match h0:

# Spots
# -----

def Within(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, +n}, rest}:
      Sp.And(Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(n, a), hi)), Within(rest, lo, hi))

def within.fit(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +top: Nat, +ht: Sp.Le(hi, top), h: Sp.Spots.fit(ps, lo, hi)) -> Within(ps, lo, top):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +n}, +rest} Tuple{_, Tuple{+e, f0}}:
      +f = {f0 : Sp.Spots.fit(rest, lo, a)}
      +g = {(Wr.fit.le(rest, lo, a, f), K.le.trans(Nat.add(n, a), hi, top, e, ht)) : Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(n, a), top))}
      (g, within.fit(rest, lo, a, top, K.le.trans(a, Nat.add(n, a), top, L.le.up(n, a), K.le.trans(Nat.add(n, a), hi, top, e, ht)), f))

def within.aged(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +b: Nat, +top: Nat, +ht: Sp.Le(hi, top), h: Sp.Spots.aged(ps, lo, hi, b)) -> Within(ps, lo, top):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, 0n}, +rest} Tuple{_, Tuple{+e, f0}}:
      +f = {f0 : Sp.Spots.fit(rest, lo, a)}
      ((Wr.fit.le(rest, lo, a, f), K.le.trans(a, hi, top, e, ht)), within.fit(rest, lo, a, top, K.le.trans(a, hi, top, e, ht), f))
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest} Tuple{+e, f0}:
      +f = {f0 : Sp.Spots.aged(rest, lo, a, b)}
      +g = K.le.trans(Nat.add(1n+n, a), hi, top, e, ht)
      ((Wr.aged.le(rest, lo, a, b, f), g), within.aged(rest, lo, a, b, top, K.le.trans(a, Nat.add(1n+n, a), top, L.le.up(1n+n, a), g), f))

def within.past(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, h: Within(ps, lo, hi)) -> Within(Sp.Spots.past(ps), lo, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{_, 0n}, _} Tuple{_, f}:
      f
    case Con{Sp.Spot{_, 1n+_}, +rest} Tuple{_, f}:
      within.past(rest, lo, hi, f)

def within.pick(b: Bool, +ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, h: Within(ps, lo, hi)) -> Within(Bool.pick(List<&2, Sp.Spot>, b, Sp.Spots.past(ps), ps), lo, hi):
  match b:
    case True{}:
      within.past(ps, lo, hi, h)
    case False{}:
      h

def within.has(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +a: Nat, +n: Nat, w: Within(ps, lo, hi), h: Sp.Spots.has(ps, a, n)) -> Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(n, a), hi)):
  match ps w h:
    case Nil{} _ h0:
      match h0:
    case Con{Sp.Spot{+c, +k}, _} Tuple{g, _} Inl{Tuple{e, e2}}:
      %e : Sp.And(Sp.Le(lo, _), Sp.Le(Nat.add(n, _), hi))
      %e2 : Sp.And(Sp.Le(lo, c), Sp.Le(Nat.add(_, c), hi))
      g
    case Con{Sp.Spot{_, _}, +rest} Tuple{_, f} Inr{t}:
      within.has(rest, lo, hi, a, n, f, t)

# Trees
# -----

def sum.eq(+a: Nat, +b: Nat, +c: Nat, +e: Nat, +p: {a == b : Nat}, +q: {c == e : Nat}) -> {Nat.add(a, c) == Nat.add(b, e) : Nat}:
  %Equal.sym(Nat, a, b, p) : {Nat.add(_, c) == Nat.add(b, e) : Nat}
  Equal.cong(Nat, Nat, x => Nat.add(b, x), c, e, q)

def sims.count(xs: Sp.Tree, ys: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, h: Ke.Sims(xs, ys, ds, es)) -> {Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}:
  match xs ys h:
    case Sp.Tree.con{+x, +rest} Sp.Tree.con{+y, +more} Tuple{_, g}:
      Equal.cong(Nat, Nat, n => 1n+n, Sp.Tree.count(more), Sp.Tree.count(rest), sims.count(rest, more, ds, es, g))
    case Sp.Tree.leaf{_} Sp.Tree.leaf{_} _:
      {==}
    case Sp.Tree.nil{} Sp.Tree.nil{} _:
      {==}
    case Sp.Tree.cell{_, _, _} Sp.Tree.cell{_, _, _} _:
      {==}
    case Sp.Tree.leaf{+v} Sp.Tree.cell{+u, +e, +js} h0:
      Empty.absurd({Sp.Tree.count(Sp.Tree.cell{u, e, js}) == Sp.Tree.count(Sp.Tree.leaf{v}) : Nat}, h0)
    case Sp.Tree.leaf{+v} Sp.Tree.nil{} h0:
      Empty.absurd({Sp.Tree.count(Sp.Tree.nil{}) == Sp.Tree.count(Sp.Tree.leaf{v}) : Nat}, h0)
    case Sp.Tree.leaf{+v} Sp.Tree.con{+y, +more} h0:
      Empty.absurd({Sp.Tree.count(Sp.Tree.con{y, more}) == Sp.Tree.count(Sp.Tree.leaf{v}) : Nat}, h0)
    case Sp.Tree.cell{+t, +d, +ks} Sp.Tree.leaf{+w} h0:
      Empty.absurd({Sp.Tree.count(Sp.Tree.leaf{w}) == Sp.Tree.count(Sp.Tree.cell{t, d, ks}) : Nat}, h0)
    case Sp.Tree.cell{+t, +d, +ks} Sp.Tree.nil{} h0:
      Empty.absurd({Sp.Tree.count(Sp.Tree.nil{}) == Sp.Tree.count(Sp.Tree.cell{t, d, ks}) : Nat}, h0)
    case Sp.Tree.cell{+t, +d, +ks} Sp.Tree.con{+y, +more} h0:
      Empty.absurd({Sp.Tree.count(Sp.Tree.con{y, more}) == Sp.Tree.count(Sp.Tree.cell{t, d, ks}) : Nat}, h0)
    case Sp.Tree.nil{} Sp.Tree.leaf{+w} h0:
      Empty.absurd({Sp.Tree.count(Sp.Tree.leaf{w}) == Sp.Tree.count(Sp.Tree.nil{}) : Nat}, h0)
    case Sp.Tree.nil{} Sp.Tree.cell{+u, +e, +js} h0:
      Empty.absurd({Sp.Tree.count(Sp.Tree.cell{u, e, js}) == Sp.Tree.count(Sp.Tree.nil{}) : Nat}, h0)
    case Sp.Tree.nil{} Sp.Tree.con{+y, +more} h0:
      Empty.absurd({Sp.Tree.count(Sp.Tree.con{y, more}) == Sp.Tree.count(Sp.Tree.nil{}) : Nat}, h0)
    case Sp.Tree.con{+x, +rest} Sp.Tree.leaf{+w} h0:
      Empty.absurd({Sp.Tree.count(Sp.Tree.leaf{w}) == Sp.Tree.count(Sp.Tree.con{x, rest}) : Nat}, h0)
    case Sp.Tree.con{+x, +rest} Sp.Tree.cell{+u, +e, +js} h0:
      Empty.absurd({Sp.Tree.count(Sp.Tree.cell{u, e, js}) == Sp.Tree.count(Sp.Tree.con{x, rest}) : Nat}, h0)
    case Sp.Tree.con{+x, +rest} Sp.Tree.nil{} h0:
      Empty.absurd({Sp.Tree.count(Sp.Tree.nil{}) == Sp.Tree.count(Sp.Tree.con{x, rest}) : Nat}, h0)

def sims.words(xs: Sp.Tree, ys: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, h: Ke.Sims(xs, ys, ds, es)) -> {Sp.Tree.words(ys) == Sp.Tree.words(xs) : Nat}:
  match xs ys h:
    case Sp.Tree.leaf{_} Sp.Tree.leaf{_} _:
      {==}
    case Sp.Tree.nil{} Sp.Tree.nil{} _:
      {==}
    case Sp.Tree.con{+x, +rest} Sp.Tree.con{+y, +more} Tuple{a, b}:
      sum.eq(Sp.Tree.words(y), Sp.Tree.words(x), Sp.Tree.words(more), Sp.Tree.words(rest), sims.words(x, y, ds, es, a), sims.words(rest, more, ds, es, b))
    case Sp.Tree.cell{_, _, +ks} Sp.Tree.cell{_, _, +js} Tuple{_, Tuple{_, g0}}:
      +g = {g0 : Ke.Sims(ks, js, ds, es)}
      sum.eq(Sp.Tree.count(js), Sp.Tree.count(ks), Sp.Tree.words(js), Sp.Tree.words(ks), sims.count(ks, js, ds, es, g), sims.words(ks, js, ds, es, g))
    case Sp.Tree.leaf{+v} Sp.Tree.cell{+u, +e, +js} h0:
      Empty.absurd({Sp.Tree.words(Sp.Tree.cell{u, e, js}) == Sp.Tree.words(Sp.Tree.leaf{v}) : Nat}, h0)
    case Sp.Tree.leaf{+v} Sp.Tree.nil{} h0:
      Empty.absurd({Sp.Tree.words(Sp.Tree.nil{}) == Sp.Tree.words(Sp.Tree.leaf{v}) : Nat}, h0)
    case Sp.Tree.leaf{+v} Sp.Tree.con{+y, +more} h0:
      Empty.absurd({Sp.Tree.words(Sp.Tree.con{y, more}) == Sp.Tree.words(Sp.Tree.leaf{v}) : Nat}, h0)
    case Sp.Tree.cell{+t, +d, +ks} Sp.Tree.leaf{+w} h0:
      Empty.absurd({Sp.Tree.words(Sp.Tree.leaf{w}) == Sp.Tree.words(Sp.Tree.cell{t, d, ks}) : Nat}, h0)
    case Sp.Tree.cell{+t, +d, +ks} Sp.Tree.nil{} h0:
      Empty.absurd({Sp.Tree.words(Sp.Tree.nil{}) == Sp.Tree.words(Sp.Tree.cell{t, d, ks}) : Nat}, h0)
    case Sp.Tree.cell{+t, +d, +ks} Sp.Tree.con{+y, +more} h0:
      Empty.absurd({Sp.Tree.words(Sp.Tree.con{y, more}) == Sp.Tree.words(Sp.Tree.cell{t, d, ks}) : Nat}, h0)
    case Sp.Tree.nil{} Sp.Tree.leaf{+w} h0:
      Empty.absurd({Sp.Tree.words(Sp.Tree.leaf{w}) == Sp.Tree.words(Sp.Tree.nil{}) : Nat}, h0)
    case Sp.Tree.nil{} Sp.Tree.cell{+u, +e, +js} h0:
      Empty.absurd({Sp.Tree.words(Sp.Tree.cell{u, e, js}) == Sp.Tree.words(Sp.Tree.nil{}) : Nat}, h0)
    case Sp.Tree.nil{} Sp.Tree.con{+y, +more} h0:
      Empty.absurd({Sp.Tree.words(Sp.Tree.con{y, more}) == Sp.Tree.words(Sp.Tree.nil{}) : Nat}, h0)
    case Sp.Tree.con{+x, +rest} Sp.Tree.leaf{+w} h0:
      Empty.absurd({Sp.Tree.words(Sp.Tree.leaf{w}) == Sp.Tree.words(Sp.Tree.con{x, rest}) : Nat}, h0)
    case Sp.Tree.con{+x, +rest} Sp.Tree.cell{+u, +e, +js} h0:
      Empty.absurd({Sp.Tree.words(Sp.Tree.cell{u, e, js}) == Sp.Tree.words(Sp.Tree.con{x, rest}) : Nat}, h0)
    case Sp.Tree.con{+x, +rest} Sp.Tree.nil{} h0:
      Empty.absurd({Sp.Tree.words(Sp.Tree.nil{}) == Sp.Tree.words(Sp.Tree.con{x, rest}) : Nat}, h0)

# the bottom frame has no arrays
def leaves.same(xs: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +m: List<&2, Nt.Wd>, +a: Nat, h: Sp.Holds.leaves(xs, m, a)) -> Ke.Sims(xs, xs, ds, es):
  match xs h:
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{Sp.Tree.leaf{+w}, +rest} Tuple{_, Tuple{no, more}}:
      (Inl{(no, {==})}, leaves.same(rest, ds, es, m, 1n+a, more))
    case Sp.Tree.con{Sp.Tree.nil{}, _} h0:
      match h0:
    case Sp.Tree.con{Sp.Tree.con{_, _}, _} h0:
      match h0:
    case Sp.Tree.con{Sp.Tree.cell{_, _, _}, _} h0:
      match h0:
    case Sp.Tree.leaf{_} h0:
      match h0:
    case Sp.Tree.cell{_, _, _} h0:
      match h0:

# the k words at a are in n what they were in m
def Stay(k: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +a: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+(+p):
      Sp.And({Nt.Mem.get(n, a) == Nt.Mem.get(m, a) : Nt.Wd}, Stay(p, m, n, 1n+a))

def leaves.move(xs: Sp.Tree, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +a: Nat, h: Sp.Holds.leaves(xs, m, a), s: Stay(Sp.Tree.count(xs), m, n, a)) -> Sp.Holds.leaves(xs, n, a):
  match xs h s:
    case Sp.Tree.nil{} _ _:
      Unit{}
    case Sp.Tree.con{Sp.Tree.leaf{+w}, +rest} Tuple{e, Tuple{no, more}} Tuple{f, g}:
      (Equal.trans(Nt.Wd, w, Nt.Mem.get(m, a), Nt.Mem.get(n, a), e, Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Nt.Mem.get(m, a), f)), (no, leaves.move(rest, m, n, 1n+a, more, g)))
    case Sp.Tree.con{Sp.Tree.nil{}, _} h0 _:
      match h0:
    case Sp.Tree.con{Sp.Tree.con{_, _}, _} h0 _:
      match h0:
    case Sp.Tree.con{Sp.Tree.cell{_, _, _}, _} h0 _:
      match h0:
    case Sp.Tree.leaf{_} h0 _:
      match h0:
    case Sp.Tree.cell{_, _, _} h0 _:
      match h0:

# n is the memory m after a sweep: the k words from lo to hi stand for the same, in the arrays es of f
def Swept(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +k: Nat, +lo: Nat, +hi: Nat) -> Data:
  Sp.And(Sp.And({Nat.add(k, lo) == hi : Nat}, He.Sames(ds, es, Hp.Mem.words(k, m, lo), Hp.Mem.words(k, n, lo))), Sp.And(Stay(2n, m, n, Rt.Bottom.frame()), Sp.And(Sp.Le(max, U32.to_nat(Sp.Pages.most())), A.Flat.is(f, es, max))))

def swept.at(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, -f: Nt.Wd, -max: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +k: Nat, +lo: Nat, +hi: Nat, +i: Nat, s: Swept(ds, es, f, max, m, n, k, lo, hi), +le: Sp.Le(lo, i), +lt: Sp.Le(1n+i, hi)) -> He.Same(ds, es, Nt.Mem.get(m, i), Nt.Mem.get(n, i)):
  ((eh, ss), _) = s
  words.at(k, ds, es, m, n, lo, i, ss, le, (%Equal.sym(Nat, Nat.add(k, lo), hi, eh) : Sp.Le(1n+i, _); lt))

def swept.stay(-ds: List<&2, A.Blk>, -es: List<&2, A.Blk>, -f: Nt.Wd, -max: Nat, -m: List<&2, Nt.Wd>, -n: List<&2, Nt.Wd>, -k: Nat, -lo: Nat, -hi: Nat, s: Swept(ds, es, f, max, m, n, k, lo, hi)) -> Stay(2n, m, n, Rt.Bottom.frame()):
  (_, (st, _)) = s
  st

def swept.plain(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, -m: List<&2, Nt.Wd>, -n: List<&2, Nt.Wd>, -k: Nat, -lo: Nat, -hi: Nat, +v: Nt.Wd, +w: Nt.Wd, s: Swept(ds, es, f, max, m, n, k, lo, hi), +p: {Sp.Wd.is_plain(v) == True{} : Bool}, h: He.Same(ds, es, v, w)) -> {Sp.Wd.is_plain(w) == True{} : Bool}:
  (_, (_, (hm, flat))) = s
  same.plain(ds, es, f, max, hm, flat, v, w, p, h)

# the word at p is w now
def Now(p: Sp.At, w: Nt.Wd) -> Sp.At:
  match p:
    case Sp.At.word{_}:
      Sp.At.word{w}
    case Sp.At.list{a}:
      Sp.At.list{a}

# the word at p became w, or the words of x from p on lie from lo to hi
def Inside(x: Sp.Tree, +lo: Nat, +hi: Nat, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, p: Sp.At, +w: Nt.Wd) -> Data:
  match p:
    case Sp.At.word{+v}:
      He.Same(ds, es, v, w)
    case Sp.At.list{+a}:
      Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(Sp.Tree.count(x), a), hi))

# at p there is a tree in n for which x stood
def Became(+x: Sp.Tree, +n: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +p: Sp.At) -> Data:
  Hp.Ex(Sp.Tree, y => Sp.And(Sp.Holds.at(y, n, Nil{}, cs, p), Ke.Sims(x, y, ds, es)))

def cell.inner(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +n: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +a: Nat, +o: Bool, +size: {Nt.Op.size.of(t, Nt.Mem.get(n, a)) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)), +has: Sp.Spots.has(cs, a, Sp.Tree.count(xs)),
  h: Became(xs, n, Sp.Spots.gen(cs, a), ds, es, Sp.At.list{a})) -> Became(Sp.Tree.cell{t, d, xs}, n, cs, ds, es, Sp.At.word{Nt.Wd.ptr{t, d, a, o}}):
  (+ys, (hy, +sm)) = h
  +e = {Equal.sym(Nat, Sp.Tree.count(ys), Sp.Tree.count(xs), sims.count(xs, ys, ds, es, sm)) : {Sp.Tree.count(xs) == Sp.Tree.count(ys) : Nat}}
  (Sp.Tree.cell{t, d, ys}, (({==}, ({==}, ((%e : {Nt.Op.size.of(t, Nt.Mem.get(n, a)) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; size), ((%e : Sp.Le(1n, _); some), Inr{Inl{((%e : Sp.Spots.has(cs, a, _); has), hy)}})))), ({==}, ({==}, sm))))

def frame.same(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +a: Nat, +o: Bool, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)),
  +e1: {t == Nt.Cell.frame{} : Nt.Cell}, +e2: {a == Rt.Bottom.frame() : Nat}, +e3: {Sp.Tree.count(xs) == 2n : Nat}, +ls: Sp.Holds.leaves(xs, m, a), +st: Stay(2n, m, n, Rt.Bottom.frame())) -> Became(Sp.Tree.cell{t, d, xs}, n, cs, ds, es, Sp.At.word{Nt.Wd.ptr{t, d, a, o}}):
  +s2 = {(%Equal.sym(Nat, a, Rt.Bottom.frame(), e2) : Stay(2n, m, n, _); st) : Stay(2n, m, n, a)}
  +s3 = {(%Equal.sym(Nat, Sp.Tree.count(xs), 2n, e3) : Stay(_, m, n, a); s2) : Stay(Sp.Tree.count(xs), m, n, a)}
  +g = {L.fst({Nt.Mem.get(n, a) == Nt.Mem.get(m, a) : Nt.Wd}, Stay(1n, m, n, 1n+a), s2) : {Nt.Mem.get(n, a) == Nt.Mem.get(m, a) : Nt.Wd}}
  (Sp.Tree.cell{t, d, xs}, (({==}, ({==}, ((%Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Nt.Mem.get(m, a), g) : {Nt.Op.size.of(t, _) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}; size), (some, Inr{Inr{(e1, (e2, (e3, leaves.move(xs, m, n, a, ls, s3))))}})))),
    ({==}, ({==}, leaves.same(xs, ds, es, m, a, ls)))))

def cell.same(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, +k: Nat, +lo: Nat, +hi: Nat, +sw: Swept(ds, es, f, max, m, n, k, lo, hi), +wi: Within(cs, lo, hi), +a: Nat, +o: Bool,
  +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)), h: Kp.Where(t, xs, m, Nil{}, cs, a),
  ih: @+ps: List<&2, Sp.Spot> -> Within(ps, lo, hi) -> Sp.Holds.list(xs, m, Nil{}, ps, a) -> Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(Sp.Tree.count(xs), a), hi)) -> Became(xs, n, ps, ds, es, Sp.At.list{a})) -> Became(Sp.Tree.cell{t, d, xs}, n, cs, ds, es, Sp.At.word{Nt.Wd.ptr{t, d, a, o}}):
  match h:
    case Inl{Tuple{h0, _}}:
      match h0:
    case Inr{Inl{Tuple{+has, kids}}}:
      +c = Sp.Tree.count(xs)
      +w = {within.has(cs, lo, hi, a, c, wi, has) : Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(c, a), hi))}
      +w1 = L.fst(Sp.Le(lo, a), Sp.Le(Nat.add(c, a), hi), w)
      +w2 = L.snd(Sp.Le(lo, a), Sp.Le(Nat.add(c, a), hi), w)
      +one = {swept.at(ds, es, f, max, m, n, k, lo, hi, a, sw, w1, K.le.trans(1n+a, Nat.add(c, a), hi, L.le.right(1n, c, a, some), w2)) : He.Same(ds, es, Nt.Mem.get(m, a), Nt.Mem.get(n, a))}
      cell.inner(t, d, xs, n, cs, ds, es, a, o, Equal.trans(Maybe<&2, Nt.Wd>, Nt.Op.size.of(t, Nt.Mem.get(n, a)), Nt.Op.size.of(t, Nt.Mem.get(m, a)), Some{Nt.Wd.num{c}}, same.size(ds, es, t, Nt.Mem.get(m, a), Nt.Mem.get(n, a), one), size), some, has,
        ih(Sp.Spots.gen(cs, a), within.pick(Sp.Spots.below(cs, a), cs, lo, hi, wi), kids, w))
    case Inr{Inr{Tuple{e1, Tuple{e2, Tuple{e3, ls}}}}}:
      frame.same(t, d, xs, m, n, cs, ds, es, a, o, size, some, e1, e2, e3, ls, swept.stay(ds, es, f, max, m, n, k, lo, hi, sw))

def ptr.same(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +v: Nt.Wd, +w: Nt.Wd, +e: {v == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, h: He.Same(ds, es, v, w)) -> {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}:
  Equal.trans(Nt.Wd, w, v, Nt.Wd.ptr{t, d, a, o}, same.keep(ds, es, v, w, (%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, d, a, o}, e) : {Sp.Wd.is_arr(_) == False{} : Bool}; {==}), h), e)

def cell.at(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, +k: Nat, +lo: Nat, +hi: Nat, +sw: Swept(ds, es, f, max, m, n, k, lo, hi), +wi: Within(cs, lo, hi), +v: Nt.Wd, +w: Nt.Wd, +sa: He.Same(ds, es, v, w),
  h: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({v == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, xs, m, Nil{}, cs, a)))),
  ih: @+a: Nat -> @+ps: List<&2, Sp.Spot> -> Within(ps, lo, hi) -> Sp.Holds.list(xs, m, Nil{}, ps, a) -> Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(Sp.Tree.count(xs), a), hi)) -> Became(xs, n, ps, ds, es, Sp.At.list{a})) -> Became(Sp.Tree.cell{t, d, xs}, n, cs, ds, es, Sp.At.word{w}):
  (+a, (+o, (e, (size, (some, wh))))) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, ptr.same(ds, es, t, d, a, o, v, w, e, sa)) : Became(Sp.Tree.cell{t, d, xs}, n, cs, ds, es, Sp.At.word{_})
  cell.same(t, d, xs, m, n, cs, ds, es, f, max, k, lo, hi, sw, wi, a, o, size, some, wh, ih(a))

def con.same(+z: Sp.Tree, +xs: Sp.Tree, +n: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +a: Nat, h: Became(z, n, cs, ds, es, Sp.At.word{Nt.Mem.get(n, a)}), g: Became(xs, n, cs, ds, es, Sp.At.list{1n+a})) -> Became(Sp.Tree.con{z, xs}, n, cs, ds, es, Sp.At.list{a}):
  (+y, (h1, s1)) = h
  (+ys, (h2, s2)) = g
  (Sp.Tree.con{y, ys}, ((h1, h2), (s1, s2)))

# LAW: each tree of the old space is there after a sweep, with words that stand for the same
def tree.same(x: Sp.Tree, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, +k: Nat, +lo: Nat, +hi: Nat, +sw: Swept(ds, es, f, max, m, n, k, lo, hi), +wi: Within(cs, lo, hi), +w: Nt.Wd, p: Sp.At, h: Sp.Holds.at(x, m, Nil{}, cs, p), i: Inside(x, lo, hi, ds, es, p, w)) ->
  Became(x, n, cs, ds, es, Now(p, w)):
  match x p h i:
    case Sp.Tree.leaf{+v} Sp.At.word{+u} Tuple{+e, +pl} +o:
      (Sp.Tree.leaf{w}, (({==}, swept.plain(ds, es, f, max, m, n, k, lo, hi, u, w, sw, pl, o)), (%Equal.sym(Nt.Wd, v, u, e) : Ke.Same(ds, es, _, w); same.to(ds, es, u, w, o))))
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+v} g o:
      cell.at(t, d, xs, m, n, cs, ds, es, f, max, k, lo, hi, sw, wi, v, w, o, Kp.cell.inv(t, d, xs, m, Nil{}, cs, v, g), +a => +ps => wj => c => j => tree.same(xs, m, n, ps, ds, es, f, max, k, lo, hi, sw, wj, w, Sp.At.list{a}, c, j))
    case Sp.Tree.nil{} Sp.At.list{_} _ _:
      (Sp.Tree.nil{}, (Unit{}, Unit{}))
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Tuple{one, more} Tuple{+la, +ah}:
      +c = Sp.Tree.count(xs)
      con.same(z, xs, n, cs, ds, es, a, tree.same(z, m, n, cs, ds, es, f, max, k, lo, hi, sw, wi, Nt.Mem.get(n, a), Sp.At.word{Nt.Mem.get(m, a)}, one, swept.at(ds, es, f, max, m, n, k, lo, hi, a, sw, la, K.le.trans(1n+a, 1n+Nat.add(c, a), hi, L.le.up(c, a), ah))),
        tree.same(xs, m, n, cs, ds, es, f, max, k, lo, hi, sw, wi, w, Sp.At.list{1n+a}, more, (K.le.trans(lo, a, 1n+a, la, L.le.up(1n, a)), (%Equal.sym(Nat, Nat.add(c, 1n+a), 1n+Nat.add(c, a), L.ring([c, a], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==})) : Sp.Le(_, hi); ah))))
    case Sp.Tree.leaf{_} Sp.At.list{_} h0 _:
      match h0:
    case Sp.Tree.nil{} Sp.At.word{_} h0 _:
      match h0:
    case Sp.Tree.con{_, _} Sp.At.word{_} h0 _:
      match h0:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} h0 _:
      match h0:

# without a sweep all stays
def fine.same(+ds: List<&2, A.Blk>, +w: Nt.Wd, h: Ke.Fine(ds, w)) -> Ke.Same(ds, ds, w, w):
  match h:
    case Inl{no}:
      Inl{(no, {==})}
    case Inr{Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{+z, Tuple{+e, +g}}}}}}}:
      Inr{(a, (s, (k, (a, (s, (u, (u, (z, (e, (e, (g, g)))))))))))}

def sims.refl(xs: Sp.Tree, +ds: List<&2, A.Blk>, v: Ke.Valid(xs, ds)) -> Ke.Sims(xs, xs, ds, ds):
  match xs v:
    case Sp.Tree.leaf{+w} h:
      fine.same(ds, w, h)
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Tuple{a, b}:
      (sims.refl(x, ds, a), sims.refl(rest, ds, b))
    case Sp.Tree.cell{_, _, +ks} h:
      ({==}, ({==}, sims.refl(ks, ds, h)))
