# collector: the trees of the old space after a sweep
# ===================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./arr_spec.bend as A
import ./arr_marks.bend as Mk
import ./gc_kept.bend as Ke
import ./arr_heal.bend as He
import ./arr_half.bend as Afh
import ./arr_state.bend as As
import ./gc_inv.bend as In
import ./gc_fits.bend as Ft
import ./arr_walk.bend as Wa
import ./arr_sweep.bend as Sw
import ./arr_ops.bend as Ao
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# Words
# -----

def no.of(w: Nt.Wd, +p: K.Yes(Sp.Wd.is_plain(w)), h: K.No(Sp.Wd.is_arr(w))) -> Mk.No.arr(w):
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
      K.ff(Mk.No.arr(w), p0)
    case Nt.Wd.hdr{_, _} _ _:
      {==}
    case Nt.Wd.fwd{_} p0 _:
      K.ff(Mk.No.arr(w), p0)
    case Nt.Wd.adr{_} p0 _:
      K.ff(Mk.No.arr(w), p0)
    case Nt.Wd.num{_} p0 _:
      K.ff(Mk.No.arr(w), p0)
    case Nt.Wd.slot{_, _} p0 _:
      K.ff(Mk.No.arr(w), p0)
    case Nt.Wd.raw{_} p0 _:
      K.ff(Mk.No.arr(w), p0)
    case Nt.Wd.flat{_, _} p0 _:
      K.ff(Mk.No.arr(w), p0)
    case Nt.Wd.arr{_, _, _, _} _ h0:
      K.ft(Mk.No.arr(w), h0)

def same.size(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +t: Nt.Cell, +v: Nt.Wd, +w: Nt.Wd, h: He.Same(ds, es, v, w)) -> {Nt.Op.size.of(t, w) == Nt.Op.size.of(t, v) : Maybe<&2, Nt.Wd>}:
  match h:
    case Inl{Tuple{_, e}}:
      Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, x => Nt.Op.size.of(t, x), w, v, e)
    case Inr{Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+c, Tuple{+j, Tuple{+u, Tuple{+u2, Tuple{_, Tuple{+e1, Tuple{+e2, _}}}}}}}}}}}:
      %Equal.sym(Nt.Wd, v, Nt.Wd.arr{a, s, k, u}, e1) : {Nt.Op.size.of(t, w) == Nt.Op.size.of(t, _) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{c, j, k, u2}, e2) : {Nt.Op.size.of(t, _) == Nt.Op.size.of(t, Nt.Wd.arr{a, s, k, u}) : Maybe<&2, Nt.Wd>}
      {\{Nt.Cell.ctor: _ => _ => {==}; \{Nt.Cell.pair: _ => {==}; \{Nt.Cell.con: {==}; \{Nt.Cell.fun: {==}; \{Nt.Cell.exp: {==}; \{Nt.Cell.frame: {==}; \{}}}}}}} : @t2: Nt.Cell -> {Nt.Op.size.of(t2, Nt.Wd.arr{c, j, k, u2}) == Nt.Op.size.of(t2, Nt.Wd.arr{a, s, k, u}) : Maybe<&2, Nt.Wd>}}(t)

def words.at(k: Nat, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +lo: Nat, +i: Nat, h: He.Sames(ds, es, Hp.Mem.words(k, m, lo), Hp.Mem.words(k, n, lo)), +le: Sp.Le(lo, i), +lt: Sp.Le(1n+i, Nat.add(k, lo))) -> He.Same(ds, es, Nt.Mem.get(m, i), Nt.Mem.get(n, i)):
  match k h:
    case 0n _:
      K.ff(He.Same(ds, es, Nt.Mem.get(m, i), Nt.Mem.get(n, i)), L.le([i, lo], [L.f.P(), L.F{L.V{1n}, L.V{0n}}], L.C{1n}, L.C{0n}, (lt, (le, {==}))))
    case 1n+(+p) Tuple{one, more}:
      {\{Inl: g2 => (%L.le.eq(lo, i, le, g2) : He.Same(ds, es, Nt.Mem.get(m, _), Nt.Mem.get(n, _)); one); \{Inr: g2 => words.at(p, ds, es, m, n, 1n+lo, i, more, g2, (%Equal.sym(Nat, Nat.add(p, 1n+lo), 1n+Nat.add(p, lo), L.eq([p, lo], [], L.p.P(), L.p.C(), {==})) : Sp.Le(1n+i, _); lt)); \{}}} : @o2: Sp.Alt(Sp.Le(i, lo), Sp.Le(1n+lo, i)) -> He.Same(ds, es, Nt.Mem.get(m, i), Nt.Mem.get(n, i))}(M.le.or(i, lo))

# Roots
# -----

def occurs.fine(xs: Sp.Tree, +ds: List<&2, A.Blk>, +w: Nt.Wd, v: Ke.Valid(xs, ds), h: In.Occurs(xs, w)) -> Ke.Fine(ds, w):
  match xs v h:
    case Sp.Tree.leaf{_} g e:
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

def one.fine(z: Sp.Tree, +xs: Sp.Tree, +ds: List<&2, A.Blk>, +v: Ke.Valid(xs, ds), +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +w: Nt.Wd, p: In.Parts(z, xs), h: Sp.Holds(z, m, Nil{}, cs, w)) -> He.Fine(ds, w):
  match z p h:
    case Sp.Tree.leaf{+u} o Tuple{+e, +pl}:
      {\{Inl: no => Inl{no.of(w, pl, no)}; \{Inr: w1728 => Inr{w1728}; \{}}} : @h2: Ke.Fine(ds, w) -> He.Fine(ds, w)}((%e : Ke.Fine(ds, _); occurs.fine(xs, ds, u, v, o)))
    case Sp.Tree.cell{+t, +d, +ks} _ g:
      {\{Tuple: a => \{Tuple: o2 => \{Tuple: e2 => _ => (%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o2}, e2) : He.Fine(ds, _); Inl{{==}}); \{}}; \{}}; \{}} : @h3: Hp.Ex(Nat, a2 => Hp.Ex(Bool, o3 => Sp.And({w == Nt.Wd.ptr{t, d, a2, o3} : Nt.Wd}, Kp.Cell.in(t, ks, m, Nil{}, cs, a2)))) -> He.Fine(ds, w)}(Kp.cell.inv(t, d, ks, m, Nil{}, cs, w, g))
    case Sp.Tree.nil{} _ h0:
      match h0:
    case Sp.Tree.con{_, _} _ h0:
      match h0:

# all words of the old space are fine, as they come from the roots xs
def old.fine(zs: Sp.Tree, +xs: Sp.Tree, +ds: List<&2, A.Blk>, +v: Ke.Valid(xs, ds), +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +a: Nat, p: In.Parts(zs, xs), h: Sp.Holds.list(zs, m, Nil{}, cs, a)) -> He.Fines(ds, Hp.words.count(zs, m, a)):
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

def within.has(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +a: Nat, +n: Nat, w: Within(ps, lo, hi), h: Sp.Spots.has(ps, a, n)) -> Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(n, a), hi)):
  match ps w h:
    case Nil{} _ h0:
      match h0:
    case Con{Sp.Spot{+c, _}, _} Tuple{g, _} Inl{Tuple{e, e2}}:
      %e : Sp.And(Sp.Le(lo, _), Sp.Le(Nat.add(n, _), hi))
      %e2 : Sp.And(Sp.Le(lo, c), Sp.Le(Nat.add(_, c), hi))
      g
    case Con{Sp.Spot{_, _}, +rest} Tuple{_, f} Inr{t}:
      within.has(rest, lo, hi, a, n, f, t)

# Trees
# -----

def sims.count(xs: Sp.Tree, ys: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, h: Ke.Sims(xs, ys, ds, es)) -> {Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}:
  match xs ys h:
    case Sp.Tree.con{_, +rest} Sp.Tree.con{_, +more} Tuple{_, g}:
      %sims.count(rest, more, ds, es, g) : {1n+Sp.Tree.count(more) == 1n+_ : Nat}
      {==}
    case Sp.Tree.leaf{_} Sp.Tree.leaf{_} _:
      {==}
    case Sp.Tree.nil{} Sp.Tree.nil{} _:
      {==}
    case Sp.Tree.cell{_, _, _} Sp.Tree.cell{_, _, _} _:
      {==}
    case Sp.Tree.leaf{_} Sp.Tree.cell{_, _, _} h0:
      Empty.absurd({Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}, h0)
    case Sp.Tree.leaf{_} Sp.Tree.nil{} h0:
      Empty.absurd({Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}, h0)
    case Sp.Tree.leaf{_} Sp.Tree.con{_, _} h0:
      Empty.absurd({Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}, h0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{_} h0:
      Empty.absurd({Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}, h0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.nil{} h0:
      Empty.absurd({Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}, h0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.con{_, _} h0:
      Empty.absurd({Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}, h0)
    case Sp.Tree.nil{} Sp.Tree.leaf{_} h0:
      Empty.absurd({Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}, h0)
    case Sp.Tree.nil{} Sp.Tree.cell{_, _, _} h0:
      Empty.absurd({Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}, h0)
    case Sp.Tree.nil{} Sp.Tree.con{_, _} h0:
      Empty.absurd({Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}, h0)
    case Sp.Tree.con{_, _} Sp.Tree.leaf{_} h0:
      Empty.absurd({Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}, h0)
    case Sp.Tree.con{_, _} Sp.Tree.cell{_, _, _} h0:
      Empty.absurd({Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}, h0)
    case Sp.Tree.con{_, _} Sp.Tree.nil{} h0:
      Empty.absurd({Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}, h0)

# the bottom frame has no arrays
def leaves.same(xs: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +m: List<&2, Nt.Wd>, +a: Nat, h: Sp.Holds.leaves(xs, m, a)) -> Ke.Sims(xs, xs, ds, es):
  match xs h:
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{Sp.Tree.leaf{_}, +rest} Tuple{_, Tuple{no, more}}:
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
  Sp.And(Sp.And({Nat.add(k, lo) == hi : Nat}, He.Sames(ds, es, Hp.Mem.words(k, m, lo), Hp.Mem.words(k, n, lo))), Sp.And(Stay(2n, m, n, Rt.Bottom.frame()), Sp.And(Sp.le.most(max), A.Flat.is(f, es, max))))

def swept.at(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, -f: Nt.Wd, -max: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +k: Nat, +lo: Nat, +hi: Nat, +i: Nat, s: Swept(ds, es, f, max, m, n, k, lo, hi), +le: Sp.Le(lo, i), +lt: Sp.Le(1n+i, hi)) -> He.Same(ds, es, Nt.Mem.get(m, i), Nt.Mem.get(n, i)):
  ((eh, ss), _) = s
  words.at(k, ds, es, m, n, lo, i, ss, le, (%Equal.sym(Nat, Nat.add(k, lo), hi, eh) : Sp.Le(1n+i, _); lt))

# the word at p is w now
def Now(p: Sp.At, w: Nt.Wd) -> Sp.At:
  match p:
    case Sp.At.word{_}:
      Sp.At.word{w}
    case Sp.At.list{_}:
      p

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

def cell.same(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, +k: Nat, +lo: Nat, +hi: Nat, +sw: Swept(ds, es, f, max, m, n, k, lo, hi), +wi: Within(cs, lo, hi), +a: Nat, +o: Bool,
  +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)), h: Kp.Where(t, xs, m, Nil{}, cs, a),
  ih: @+ps: List<&2, Sp.Spot> -> Within(ps, lo, hi) -> Sp.Holds.list(xs, m, Nil{}, ps, a) -> Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(Sp.Tree.count(xs), a), hi)) -> Became(xs, n, ps, ds, es, Sp.At.list{a})) -> Became(Sp.Tree.cell{t, d, xs}, n, cs, ds, es, Sp.At.word{Nt.Wd.ptr{t, d, a, o}}):
  match h:
    case Inl{Tuple{h0, _}}:
      match h0:
    case Inr{Inl{Tuple{+has, kids}}}:
      +t2 = Nt.Mem.get(n, a)
      +c = Sp.Tree.count(xs)
      -t1 = Sp.Le(Nat.add(c, a), hi)
      +w = {within.has(cs, lo, hi, a, c, wi, has) : Sp.And(Sp.Le(lo, a), t1)}
      +w1 = K.p2.fst(Sp.Le(lo, a), t1, w)
      +w2 = K.p2.snd(Sp.Le(lo, a), t1, w)
      +one = {swept.at(ds, es, f, max, m, n, k, lo, hi, a, sw, w1, K.le.trans(1n+a, Nat.add(c, a), hi, L.le.right(1n, c, a, some), w2)) : He.Same(ds, es, Nt.Mem.get(m, a), t2)}
      {\{Tuple: +ys => \{Tuple: hy => +sm => (+e = {Equal.sym(Nat, Sp.Tree.count(ys), Sp.Tree.count(xs), sims.count(xs, ys, ds, es, sm)) : {Sp.Tree.count(xs) == Sp.Tree.count(ys) : Nat}}; (Sp.Tree.cell{t, d, ys}, (({==}, ({==}, ((%e : {Nt.Op.size.of(t, t2) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; (%size : {Nt.Op.size.of(t, t2) == _ : Maybe<&2, Nt.Wd>}; same.size(ds, es, t, Nt.Mem.get(m, a), t2, one))), ((%e : Sp.Le(1n, _); some), Inr{Inl{((%e : Sp.Spots.has(cs, a, _); has), hy)}})))), ({==}, ({==}, sm))))); \{}}; \{}} : @h2: Became(xs, n, Sp.Spots.gen(cs, a), ds, es, Sp.At.list{a}) -> Became(Sp.Tree.cell{t, d, xs}, n, cs, ds, es, Sp.At.word{Nt.Wd.ptr{t, d, a, o}})}(ih(Sp.Spots.gen(cs, a), By.bool(Sp.Spots.below(cs, a), b => Within(Bool.pick(List<&2, Sp.Spot>, b, Sp.Spots.past(cs), cs), lo, hi), within.past(cs, lo, hi, wi), wi), kids, w))
    case Inr{Inr{Tuple{e1, Tuple{+e2, Tuple{+e3, ls_c}}}}}:
      +ls = {ls_c : Sp.Holds.leaves(xs, m, a)}
      +s22 = {(%Equal.sym(Nat, a, Rt.Bottom.frame(), e2) : Stay(2n, m, n, _); {\{Tuple: _ => \{Tuple: st => _ => st; \{}}; \{}} : @s2: Swept(ds, es, f, max, m, n, k, lo, hi) -> Stay(2n, m, n, Rt.Bottom.frame())}(sw)) : Stay(2n, m, n, a)}
      +s3 = {(%Equal.sym(Nat, Sp.Tree.count(xs), 2n, e3) : Stay(_, m, n, a); s22) : Stay(Sp.Tree.count(xs), m, n, a)}
      +g = {K.p2.fst({Nt.Mem.get(n, a) == Nt.Mem.get(m, a) : Nt.Wd}, Stay(1n, m, n, 1n+a), s22) : {Nt.Mem.get(n, a) == Nt.Mem.get(m, a) : Nt.Wd}}
      (Sp.Tree.cell{t, d, xs}, (({==}, ({==}, ((%Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Nt.Mem.get(m, a), g) : {Nt.Op.size.of(t, _) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}; size), (some, Inr{Inr{(e1, (e2, (e3, leaves.move(xs, m, n, a, ls, s3))))}})))), ({==}, ({==}, leaves.same(xs, ds, es, m, a, ls)))))

# LAW: each tree of the old space is there after a sweep, with words that stand for the same
def tree.same(x: Sp.Tree, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, +k: Nat, +lo: Nat, +hi: Nat, +sw: Swept(ds, es, f, max, m, n, k, lo, hi), +wi: Within(cs, lo, hi), +w: Nt.Wd, p: Sp.At, h: Sp.Holds.at(x, m, Nil{}, cs, p), i: Inside(x, lo, hi, ds, es, p, w)) ->
  Became(x, n, cs, ds, es, Now(p, w)):
  match x p h i:
    case Sp.Tree.leaf{+v} Sp.At.word{+u} Tuple{+e, +pl} +o:
      -t6 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(f), 1n), Nt.Wd.num{0n})
      -t5 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(f), 5n), Nt.Wd.num{0n})
      -t4 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(f), 3n), Nt.Wd.num{0n})
      -t3 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(f), 2n), Nt.Wd.num{0n})
      -t1 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(f), 0n), Nt.Wd.num{0n})
      (Sp.Tree.leaf{w}, (({==}, {\{Tuple: _ => \{Tuple: _ => \{Tuple: +hm => flat_c => (+flat = {flat_c : Sigma<&2, &2, A.Dir.in(es, Nt.Flat.ws(f)), _ => Sigma<&2, &2, Sigma<&2, &2, Either<&2, &2, Sigma<&2, &2, {t1 == Nt.Wd.num{0n} : Nt.Wd}, _ => {es == [] : List<&2, A.Blk>}>, {t1 == Nt.Wd.num{A.Dir.end(es)} : Nt.Wd}>, _ => Sigma<&2, &2, Either<&2, &2, Sigma<&2, &2, {t3 == Nt.Wd.num{0n} : Nt.Wd}, _ => {t4 == Nt.Wd.num{0n} : Nt.Wd}>, Sigma<&2, &2, Nat, b => Sigma<&2, &2, Nat, n => Sigma<&2, &2, A.Dir.has(es, b, A.Gap{n}), _ => Sigma<&2, &2, {t3 == Nt.Wd.num{b} : Nt.Wd}, _ => {t4 == Nt.Wd.num{2n+Nat.add(n, b)} : Nt.Wd}>>>>>, _ => Sigma<&2, &2, Sigma<&2, &2, Nat, n => Sigma<&2, &2, {Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(f), 4n), Nt.Wd.num{0n}) == Nt.Wd.num{n} : Nt.Wd}, _ => {Te.is_eq.of2(n) == True{} : Bool}>>, _ => Sigma<&2, &2, Sigma<&2, &2, Either<&2, &2, {t5 == Nt.Wd.num{0n} : Nt.Wd}, Sigma<&2, &2, Nat, c => Sigma<&2, &2, Nat, n => Sigma<&2, &2, List<&2, A.Ent>, vs => Sigma<&2, &2, A.Dir.has(es, c, A.Log{n, vs}), _ => {t5 == Nt.Wd.num{c} : Nt.Wd}>>>>>, _ => Sigma<&2, &2, A.Dir.linked(es, es), _ => {Cmp.is_le(Nat.cmp(A.Dir.vers(es), A.Dir.ents(es))) == True{} : Bool}>>, _ => Sigma<&2, &2, Nat, n => Sigma<&2, &2, {Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(f), 6n), Nt.Wd.num{0n}) == Nt.Wd.num{n} : Nt.Wd}, _ => {Te.is_eq.of2(n) == True{} : Bool}>>>>>>, _ => Sigma<&2, &2, Either<&2, &2, Sigma<&2, &2, {t6 == Nt.Wd.num{0n} : Nt.Wd}, _ => {Nt.Flat.pages(f) == 1n : Nat}>, {t6 == Nt.Wd.num{Nat.mul(Nt.Flat.pages(f), 8192n)} : Nt.Wd}>, _ => Sigma<&2, &2, {Cmp.is_le(Nat.cmp(A.Dir.end(es), Nat.mul(Nt.Flat.pages(f), 8192n))) == True{} : Bool}, _ => Sigma<&2, &2, {Cmp.is_le(Nat.cmp(1n, Nt.Flat.pages(f))) == True{} : Bool}, _ => {Cmp.is_le(Nat.cmp(Nt.Flat.pages(f), max)) == True{} : Bool}>>>>>}; \{Inl: \{Tuple: _ => e3 => (%Equal.sym(Nt.Wd, w, u, e3) : K.Yes(Sp.Wd.is_plain(_)); pl); \{}}; \{Inr: \{Tuple: _ => \{Tuple: _ => \{Tuple: +k2 => \{Tuple: +c2 => \{Tuple: +j2 => \{Tuple: _ => \{Tuple: +u2 => \{Tuple: z2 => \{Tuple: _ => \{Tuple: e3 => \{Tuple: _ => g2 => (%Equal.sym(Nt.Wd, w, Nt.Wd.arr{c2, j2, k2, u2}, e3) : K.Yes(Sp.Wd.is_plain(_)); {\{Tuple: t2 => \{Tuple: ea => \{Tuple: sees => _ => Ft.eight(c2, A.Flat.end(f), As.flat.cap(f, es, max, hm, flat), Afh.in.sees(f, es, max, c2, t2, ea, As.flat.cap(f, es, max, hm, flat), flat, sees)); \{}}; \{}}; \{}} : @h22: A.Arr(es, c2, j2, k2, z2) -> K.Yes(Sp.Wd.is_plain(Nt.Wd.arr{c2, j2, k2, u2}))}(g2)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}}); \{}}; \{}}; \{}} : @s2: Swept(ds, es, f, max, m, n, k, lo, hi) -> @h4: He.Same(ds, es, u, w) -> K.Yes(Sp.Wd.is_plain(w))}(sw, o)), (%Equal.sym(Nt.Wd, v, u, e) : Ke.Same(ds, es, _, w); {\{Inl: \{Tuple: no => e2 => Inl{({\{Nt.Wd.ptr: _ => _ => _ => _ => h02 => {==}; \{Nt.Wd.ctor: _ => h02 => {==}; \{Nt.Wd.odd: _ => h02 => {==}; \{Nt.Wd.lab: _ => h02 => {==}; \{Nt.Wd.rfl: h02 => {==}; \{Nt.Wd.opq: h02 => {==}; \{Nt.Wd.nil: h02 => {==}; \{Nt.Wd.nat: _ => h02 => {==}; \{Nt.Wd.word: _ => _ => h02 => {==}; \{Nt.Wd.u32: _ => h02 => {==}; \{Nt.Wd.fun: _ => h02 => {==}; \{Nt.Wd.exp: _ => h02 => {==}; \{Nt.Wd.none: h02 => {==}; \{Nt.Wd.hdr: _ => _ => h02 => {==}; \{Nt.Wd.fwd: _ => h02 => {==}; \{Nt.Wd.adr: _ => h02 => {==}; \{Nt.Wd.num: _ => h02 => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => h02 => Equal.cong(Maybe<&2, Bool>, Bool, x3 => By.maybe(Bool, x3, x2 => Bool, False{}, b => b), Some{True{}}, Some{False{}}, h02); \{Nt.Wd.slot: _ => _ => h02 => {==}; \{Nt.Wd.raw: _ => h02 => {==}; \{Nt.Wd.flat: _ => _ => h02 => {==}; \{}}}}}}}}}}}}}}}}}}}}}} : @w2: Nt.Wd -> @h2: Mk.No.arr(w2) -> K.No(Sp.Wd.is_arr(w2))}(u, no), e2)}; \{}}; \{Inr: w1729 => Inr{w1729}; \{}}} : @h3: He.Same(ds, es, u, w) -> Ke.Same(ds, es, u, w)}(o))))
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+v} g o:
      {\{Tuple: +a2 => \{Tuple: +o2 => \{Tuple: +e4 => \{Tuple: size => \{Tuple: some => wh => (%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a2, o2}, (%e4 : {w == _ : Nt.Wd}; {\{Inl: \{Tuple: _ => e22 => e22; \{}}; \{Inr: \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: e22 => _ => K.ft({w == v : Nt.Wd}, (%e22 : K.No(Sp.Wd.is_arr(_)); (%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, d, a2, o2}, e4) : K.No(Sp.Wd.is_arr(_)); {==}))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @h23: He.Same(ds, es, v, w) -> {w == v : Nt.Wd}}(o))) : Became(Sp.Tree.cell{t, d, xs}, n, cs, ds, es, Sp.At.word{_}); cell.same(t, d, xs, m, n, cs, ds, es, f, max, k, lo, hi, sw, wi, a2, o2, size, some, wh, (ps => wj => c => j => tree.same(xs, m, n, ps, ds, es, f, max, k, lo, hi, sw, wj, w, Sp.At.list{a2}, c, j)))); \{}}; \{}}; \{}}; \{}}; \{}} : @h5: Hp.Ex(Nat, a3 => Hp.Ex(Bool, o3 => Sp.And({v == Nt.Wd.ptr{t, d, a3, o3} : Nt.Wd}, Kp.Cell.in(t, xs, m, Nil{}, cs, a3)))) -> Became(Sp.Tree.cell{t, d, xs}, n, cs, ds, es, Sp.At.word{w})}(Kp.cell.inv(t, d, xs, m, Nil{}, cs, v, g))
    case Sp.Tree.nil{} Sp.At.list{_} _ _:
      (x, (Unit{}, Unit{}))
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Tuple{one, more} Tuple{+la, +ah}:
      +c = Sp.Tree.count(xs)
      {\{Tuple: y => \{Tuple: h1 => s1 => \{Tuple: ys => \{Tuple: h24 => s22 => (Sp.Tree.con{y, ys}, ((h1, h24), (s1, s22))); \{}}; \{}}; \{}}; \{}} : @h6: Became(z, n, cs, ds, es, Sp.At.word{Nt.Mem.get(n, a)}) -> @g3: Became(xs, n, cs, ds, es, Sp.At.list{1n+a}) -> Became(Sp.Tree.con{z, xs}, n, cs, ds, es, Sp.At.list{a})}(tree.same(z, m, n, cs, ds, es, f, max, k, lo, hi, sw, wi, Nt.Mem.get(n, a), Sp.At.word{Nt.Mem.get(m, a)}, one, swept.at(ds, es, f, max, m, n, k, lo, hi, a, sw, la, K.le.trans(1n+a, 1n+Nat.add(c, a), hi, L.le.up(c, a), ah))), tree.same(xs, m, n, cs, ds, es, f, max, k, lo, hi, sw, wi, w, Sp.At.list{1n+a}, more, (K.le.trans(lo, a, 1n+a, la, L.le.up(1n, a)), (%Equal.sym(Nat, Nat.add(c, 1n+a), 1n+Nat.add(c, a), L.eq([c, a], [], L.p.P(), L.p.C(), {==})) : Sp.Le(_, hi); ah))))
    case Sp.Tree.leaf{_} Sp.At.list{_} h0 _:
      match h0:
    case Sp.Tree.nil{} Sp.At.word{_} h0 _:
      match h0:
    case Sp.Tree.con{_, _} Sp.At.word{_} h0 _:
      match h0:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} h0 _:
      match h0:

def sims.refl(xs: Sp.Tree, +ds: List<&2, A.Blk>, v: Ke.Valid(xs, ds)) -> Ke.Sims(xs, xs, ds, ds):
  match xs v:
    case Sp.Tree.leaf{+w} h:
      match h:
        case Inl{no}:
          Inl{(no, {==})}
        case Inr{Tuple{+a2, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{+z, Tuple{+e, +g}}}}}}}:
          Inr{(a2, (s, (k, (a2, (s, (u, (u, (z, (e, (e, (g, g)))))))))))}
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Tuple{a, b}:
      (sims.refl(x, ds, a), sims.refl(rest, ds, b))
    case Sp.Tree.cell{_, _, +ks} h:
      ({==}, ({==}, sims.refl(ks, ds, h)))
