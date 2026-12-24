# collector: what the words of the old space have
# ===============================================

import Base
import ../../shared/wasm/kit.bend as K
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

# Words
# -----

def no.arr(w: Nt.Wd, +b: Nat, +c: Nat, h: {Sp.Wd.is_arr(w) == False{} : Bool}) -> Ke.Wd.off(w, b, c):
  match w h:
    case Nt.Wd.ptr{_, _, _} h0:
      Unit{}
    case Nt.Wd.ctor{_} h0:
      Unit{}
    case Nt.Wd.odd{_} h0:
      Unit{}
    case Nt.Wd.lab{_} h0:
      Unit{}
    case Nt.Wd.rfl{} h0:
      Unit{}
    case Nt.Wd.opq{} h0:
      Unit{}
    case Nt.Wd.nil{} h0:
      Unit{}
    case Nt.Wd.nat{_} h0:
      Unit{}
    case Nt.Wd.word{_, _} h0:
      Unit{}
    case Nt.Wd.u32{_} h0:
      Unit{}
    case Nt.Wd.fun{_} h0:
      Unit{}
    case Nt.Wd.exp{_} h0:
      Unit{}
    case Nt.Wd.none{} h0:
      Unit{}
    case Nt.Wd.hdr{_, _} h0:
      Unit{}
    case Nt.Wd.fwd{_} h0:
      Unit{}
    case Nt.Wd.adr{_} h0:
      Unit{}
    case Nt.Wd.num{_} h0:
      Unit{}
    case Nt.Wd.arr{+a, +i, +k} h0:
      K.ft(Ke.Wd.off(Nt.Wd.arr{a, i, k}, b, c), h0)
    case Nt.Wd.slot{_, _} h0:
      Unit{}
    case Nt.Wd.raw{_} h0:
      Unit{}
    case Nt.Wd.flat{_, _} h0:
      Unit{}

def Got.arr(x: Maybe<&2, Bool>) -> Bool:
  match x:
    case Some{b}:
      b
    case None{}:
      False{}

def arr.not(w: Nt.Wd, h: Mk.No.arr(w)) -> {Sp.Wd.is_arr(w) == False{} : Bool}:
  match w h:
    case Nt.Wd.ptr{_, _, _} h0:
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
    case Nt.Wd.arr{+a, +i, +k} h0:
      Equal.cong(Maybe<&2, Bool>, Bool, x => Got.arr(x), Some{True{}}, Some{False{}}, h0)
    case Nt.Wd.slot{_, _} h0:
      {==}
    case Nt.Wd.raw{_} h0:
      {==}
    case Nt.Wd.flat{_, _} h0:
      {==}

# the test of the scan says the same
def off.of(+w: Nt.Wd, +b: Nat, +c: Nat, h: Sw.Word.off(w, b, c)) -> Ke.Wd.off(w, b, c):
  match h:
    case Inl{no}:
      no.arr(w, b, c, arr.not(w, no))
    case Inr{Tuple{+a, Tuple{+i, Tuple{+k, Tuple{e, o}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, i, k}, e) : Ke.Wd.off(_, b, c)
      o

def plain.ok(w: Nt.Wd, h: {Sp.Wd.is_plain(w) == True{} : Bool}) -> Mk.Word.ok(w):
  match w h:
    case Nt.Wd.ptr{+t, +d, +a} h0:
      K.ff(Mk.Word.ok(Nt.Wd.ptr{t, d, a}), h0)
    case Nt.Wd.ctor{_} h0:
      Inl{{==}}
    case Nt.Wd.odd{_} h0:
      Inl{{==}}
    case Nt.Wd.lab{_} h0:
      Inl{{==}}
    case Nt.Wd.rfl{} h0:
      Inl{{==}}
    case Nt.Wd.opq{} h0:
      Inl{{==}}
    case Nt.Wd.nil{} h0:
      Inl{{==}}
    case Nt.Wd.nat{_} h0:
      Inl{{==}}
    case Nt.Wd.word{_, _} h0:
      Inl{{==}}
    case Nt.Wd.u32{_} h0:
      Inl{{==}}
    case Nt.Wd.fun{_} h0:
      Inl{{==}}
    case Nt.Wd.exp{_} h0:
      Inl{{==}}
    case Nt.Wd.none{} h0:
      K.ff(Mk.Word.ok(Nt.Wd.none{}), h0)
    case Nt.Wd.hdr{_, _} h0:
      Inl{{==}}
    case Nt.Wd.fwd{+a} h0:
      K.ff(Mk.Word.ok(Nt.Wd.fwd{a}), h0)
    case Nt.Wd.adr{+a} h0:
      K.ff(Mk.Word.ok(Nt.Wd.adr{a}), h0)
    case Nt.Wd.num{+a} h0:
      K.ff(Mk.Word.ok(Nt.Wd.num{a}), h0)
    case Nt.Wd.arr{+a, +i, +k} h0:
      Inr{(a, (i, (k, ({==}, h0))))}
    case Nt.Wd.slot{+a, +i} h0:
      K.ff(Mk.Word.ok(Nt.Wd.slot{a, i}), h0)
    case Nt.Wd.raw{+a} h0:
      K.ff(Mk.Word.ok(Nt.Wd.raw{a}), h0)
    case Nt.Wd.flat{+a, +i} h0:
      K.ff(Mk.Word.ok(Nt.Wd.flat{a, i}), h0)

def words.or(+m: List<&2, Nt.Wd>, +lo: Nat, +i: Nat, o: Sp.Alt(Sp.Le(i, lo), Sp.Le(1n+lo, i)), +b: Nat, +c: Nat, one: Sw.Word.off(Nt.Mem.get(m, lo), b, c), more: Sp.Le(1n+lo, i) -> Sw.Word.off(Nt.Mem.get(m, i), b, c), +le: Sp.Le(lo, i)) -> Sw.Word.off(Nt.Mem.get(m, i), b, c):
  match o:
    case Inl{g}:
      %L.le.anti(lo, i, le, g) : Sw.Word.off(Nt.Mem.get(m, _), b, c)
      one
    case Inr{g}:
      more(g)

# the words from lo on are off, so each one of them is
def words.at(n: Nat, +m: List<&2, Nt.Wd>, +lo: Nat, +i: Nat, +b: Nat, +c: Nat, h: Sw.Words.off(Hp.Mem.words(n, m, lo), b, c), +le: Sp.Le(lo, i), +lt: Sp.Le(1n+i, Nat.add(n, lo))) -> Sw.Word.off(Nt.Mem.get(m, i), b, c):
  match n h:
    case 0n _:
      K.ff(Sw.Word.off(Nt.Mem.get(m, i), b, c), L.lin([i, lo], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], (lt, (le, Unit{})), {==}))
    case 1n+(+p) Tuple{one, more}:
      words.or(m, lo, i, M.le.or(i, lo), b, c, one, +g => words.at(p, m, 1n+lo, i, b, c, more, g, (%Equal.sym(Nat, Nat.add(p, 1n+lo), 1n+Nat.add(p, lo), L.ring([p, lo], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==})) : Sp.Le(1n+i, _); lt)), le)

def ptr.ok(+t: Nt.Cell, +d: Bool, +w: Nt.Wd, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, h: Hp.Ex(Nat, a => Sp.And({w == Nt.Wd.ptr{t, d, a} : Nt.Wd}, Kp.Cell.in(t, xs, m, Nil{}, cs, a)))) -> Mk.Word.ok(w):
  (+a, (e, _)) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a}, e) : Mk.Word.ok(_)
  Inl{{==}}

def one.ok(z: Sp.Tree, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +w: Nt.Wd, h: Sp.Holds(z, m, Nil{}, cs, w)) -> Mk.Word.ok(w):
  match z h:
    case Sp.Tree.leaf{_} Tuple{_, p}:
      plain.ok(w, p)
    case Sp.Tree.cell{+t, +d, +xs} g:
      ptr.ok(t, d, w, xs, m, cs, Kp.cell.inv(t, d, xs, m, Nil{}, cs, w, g))
    case Sp.Tree.nil{} h0:
      match h0:
    case Sp.Tree.con{_, _} h0:
      match h0:

# all words of the old space hold trees
def old.ok(zs: Sp.Tree, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +a: Nat, h: Sp.Holds.list(zs, m, Nil{}, cs, a)) -> Mk.Words.ok(Hp.Mem.words(Sp.Tree.count(zs), m, a)):
  match zs h:
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{+z, +rest} Tuple{one, more}:
      (one.ok(z, m, cs, Nt.Mem.get(m, a), one), old.ok(rest, m, cs, 1n+a, more))
    case Sp.Tree.leaf{_} h0:
      match h0:
    case Sp.Tree.cell{_, _, _} h0:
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

def leaves.off(xs: Sp.Tree, +m: List<&2, Nt.Wd>, +a: Nat, +b: Nat, +c: Nat, h: Sp.Holds.leaves(xs, m, a)) -> Ke.Tree.off(xs, b, c):
  match xs h:
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{Sp.Tree.leaf{+w}, +rest} Tuple{_, Tuple{no, more}}:
      (no.arr(w, b, c, no), leaves.off(rest, m, 1n+a, b, c, more))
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

# the word at p is off, or the words from p on lie from lo to hi
def Inside(x: Sp.Tree, +lo: Nat, +hi: Nat, +b: Nat, +c: Nat, p: Sp.At) -> Data:
  match p:
    case Sp.At.word{w}:
      Ke.Wd.off(w, b, c)
    case Sp.At.list{+a}:
      Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(Sp.Tree.count(x), a), hi))

def cell.off(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +b: Nat, +c: Nat, +wi: Within(cs, lo, hi), +a: Nat, h: Kp.Where(t, xs, m, Nil{}, cs, a),
  ih: @+ps: List<&2, Sp.Spot> -> Within(ps, lo, hi) -> Sp.Holds.list(xs, m, Nil{}, ps, a) -> Inside(xs, lo, hi, b, c, Sp.At.list{a}) -> Ke.Tree.off(xs, b, c)) -> Ke.Tree.off(xs, b, c):
  match h:
    case Inl{Tuple{h0, _}}:
      match h0:
    case Inr{Inl{Tuple{has, kids}}}:
      ih(Sp.Spots.gen(cs, a), within.pick(Sp.Spots.below(cs, a), cs, lo, hi, wi), kids, within.has(cs, lo, hi, a, Sp.Tree.count(xs), wi, has))
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{_, ls}}}}}:
      leaves.off(xs, m, a, b, c, ls)

def cell.where(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +a: Nat, h: Kp.Cell.in(t, xs, m, Nil{}, cs, a)) -> Kp.Where(t, xs, m, Nil{}, cs, a):
  (_, (_, w)) = h
  w

def cell.at(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +b: Nat, +c: Nat, +wi: Within(cs, lo, hi), +w: Nt.Wd, h: Hp.Ex(Nat, a => Sp.And({w == Nt.Wd.ptr{t, d, a} : Nt.Wd}, Kp.Cell.in(t, xs, m, Nil{}, cs, a))),
  ih: @+a: Nat -> @+ps: List<&2, Sp.Spot> -> Within(ps, lo, hi) -> Sp.Holds.list(xs, m, Nil{}, ps, a) -> Inside(xs, lo, hi, b, c, Sp.At.list{a}) -> Ke.Tree.off(xs, b, c)) -> Ke.Tree.off(xs, b, c):
  (+a, (_, i)) = h
  cell.off(t, xs, m, cs, lo, hi, b, c, wi, a, cell.where(t, xs, m, cs, a, i), ih(a))

# when no word from lo to hi has an array between b and c, no tree that is there has one
def tree.off(x: Sp.Tree, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +n: Nat, +lo: Nat, +hi: Nat, +b: Nat, +c: Nat, +eh: {Nat.add(n, lo) == hi : Nat}, +vs: Sw.Words.off(Hp.Mem.words(n, m, lo), b, c), +wi: Within(cs, lo, hi), p: Sp.At, h: Sp.Holds.at(x, m, Nil{}, cs, p), i: Inside(x, lo, hi, b, c, p)) -> Ke.Tree.off(x, b, c):
  match x p h i:
    case Sp.Tree.leaf{+v} Sp.At.word{+u} Tuple{e, _} o:
      %Equal.sym(Nt.Wd, v, u, e) : Ke.Wd.off(_, b, c)
      o
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} g _:
      cell.at(t, d, xs, m, cs, lo, hi, b, c, wi, w, Kp.cell.inv(t, d, xs, m, Nil{}, cs, w, g), +a => +ps => wj => k => j => tree.off(xs, m, ps, n, lo, hi, b, c, eh, vs, wj, Sp.At.list{a}, k, j))
    case Sp.Tree.nil{} Sp.At.list{_} _ _:
      Unit{}
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Tuple{one, more} Tuple{+la, +ah}:
      +k = Sp.Tree.count(xs)
      (tree.off(z, m, cs, n, lo, hi, b, c, eh, vs, wi, Sp.At.word{Nt.Mem.get(m, a)}, one, off.of(Nt.Mem.get(m, a), b, c, words.at(n, m, lo, a, b, c, vs, la, (%Equal.sym(Nat, Nat.add(n, lo), hi, eh) : Sp.Le(1n+a, _); K.le.trans(1n+a, 1n+Nat.add(k, a), hi, L.le.up(k, a), ah))))),
        tree.off(xs, m, cs, n, lo, hi, b, c, eh, vs, wi, Sp.At.list{1n+a}, more, (K.le.trans(lo, a, 1n+a, la, L.le.up(1n, a)), (%Equal.sym(Nat, Nat.add(k, 1n+a), 1n+Nat.add(k, a), L.ring([k, a], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==})) : Sp.Le(_, hi); ah))))
    case Sp.Tree.leaf{_} Sp.At.list{_} h0 _:
      match h0:
    case Sp.Tree.nil{} Sp.At.word{_} h0 _:
      match h0:
    case Sp.Tree.con{_, _} Sp.At.word{_} h0 _:
      match h0:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} h0 _:
      match h0:

# Blocks
# ------

# LAW: a sweep that saves the blocks of the words from lo to hi keeps those of a tree there
def saved.kept(ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +n: Nat, +lo: Nat, +hi: Nat, +eh: {Nat.add(n, lo) == hi : Nat}, +wi: Within(cs, lo, hi), +a: Nat, +h: Sp.Holds.list(xs, m, Nil{}, cs, a), +i: Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(Sp.Tree.count(xs), a), hi)), s: Sw.Saved(ds, es, Hp.Mem.words(n, m, lo))) -> Ke.Kept(ds, es, xs):
  match ds s:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Inl{+off}, more}:
      +b = A.Dir.end(rest)
      (Inl{tree.off(xs, m, cs, n, lo, hi, b, Nat.add(A.Blk.size(x), b), eh, off, wi, Sp.At.list{a}, h, i)}, saved.kept(rest, es, xs, m, cs, n, lo, hi, eh, wi, a, h, i, more))
    case Con{_, +rest} Tuple{Inr{has}, more}:
      (Inr{has}, saved.kept(rest, es, xs, m, cs, n, lo, hi, eh, wi, a, h, i, more))

def kept.all(ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +xs: Sp.Tree, +sub: Wa.Sub(ds, es)) -> Ke.Kept(ds, es, xs):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (Inr{Wa.sub.has(es, Con{x, rest}, A.Dir.end(rest), x, sub, Inl{({==}, {==})})}, kept.all(rest, es, xs, Wa.sub.down(es, x, rest, sub)))

def kept.refl(+ds: List<&2, A.Blk>, +xs: Sp.Tree) -> Ke.Kept(ds, ds, xs):
  kept.all(ds, ds, xs, Wa.sub.refl(ds))
