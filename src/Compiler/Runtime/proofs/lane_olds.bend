# collector of a lane: the trees of the old space after a sweep of the arrays
# ===========================================================================
#
# As gc_olds.bend, with shown cells ks that stay: no word of them is one of an array. And no pointer changes, so each cell is where it was.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_keep.bend as Kp
import ./gc_words.bend as Gs
import ./gc_sim.bend as Sm
import ./gc_went.bend as Gw
import ./gc_kept.bend as Ke
import ./gc_olds.bend as Go
import ./arr_spec.bend as A
import ./arr_heal.bend as He
import ./lane_shown.bend as Sh

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Blks() -> Data:
  List<&2, A.Blk>

# Trees of one shape
# ------------------

type Turn is Data:
  Turn{ds: Blks(), es: Blks(), ss: Gw.Steps(), m: Words(), n: Words()}

def Turn.ds(c: Turn) -> Blks():
  match c:
    case Turn{ds, _, _, _, _}:
      ds

def Turn.es(c: Turn) -> Blks():
  match c:
    case Turn{_, es, _, _, _}:
      es

def Turn.went(c: Turn, x: Sp.Tree, p: Sp.At, q: Sp.At) -> Data:
  match c:
    case Turn{_, _, +ss, +m, +n}:
      Gw.Went.at(x, ss, m, p, n, q)

def Turns(c: Turn, x: Sp.Tree, y: Sp.Tree) -> Type:
  @p: Sp.At -> @q: Sp.At -> Turn.went(c, x, p, q) -> Turn.went(c, y, p, q)

def turn.nil(c: Turn, p: Sp.At, q: Sp.At, h: Turn.went(c, Sp.Tree.nil{}, p, q)) -> Turn.went(c, Sp.Tree.nil{}, p, q):
  h

def turn.leaf(c: Turn, +v: Nt.Wd, +w: Nt.Wd, p: Sp.At, q: Sp.At, h: Turn.went(c, Sp.Tree.leaf{v}, p, q)) -> Turn.went(c, Sp.Tree.leaf{w}, p, q):
  match c p q h:
    case Turn{_, _, _, _, _} Sp.At.word{_} Sp.At.word{_} _:
      Unit{}
    case Turn{_, _, _, _, _} Sp.At.word{_} Sp.At.list{_} h0:
      match h0:
    case Turn{_, _, _, _, _} Sp.At.list{_} _ h0:
      match h0:

def turn.con(c: Turn, +x: Sp.Tree, +rest: Sp.Tree, +y: Sp.Tree, +more: Sp.Tree, p: Sp.At, q: Sp.At, h: Turn.went(c, Sp.Tree.con{x, rest}, p, q), a: Turns(c, x, y), b: Turns(c, rest, more)) -> Turn.went(c, Sp.Tree.con{y, more}, p, q):
  match c p q h a b:
    case Turn{_, _, _, +m, +n} Sp.At.list{+i} Sp.At.list{+j} Tuple{g, t} a0 b0:
      (a0(Sp.At.word{Nt.Mem.get(m, i)}, Sp.At.word{Nt.Mem.get(n, j)}, g), b0(Sp.At.list{1n+i}, Sp.At.list{1n+j}, t))
    case Turn{_, _, _, _, _} Sp.At.list{_} Sp.At.word{_} h0 _ _:
      match h0:
    case Turn{_, _, _, _, _} Sp.At.word{_} _ h0 _ _:
      match h0:

def turn.cell(c: Turn, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +u: Nt.Cell, +e: Bool, +ys: Sp.Tree, p: Sp.At, q: Sp.At, h: Turn.went(c, Sp.Tree.cell{t, d, xs}, p, q), a: Turns(c, xs, ys)) -> Turn.went(c, Sp.Tree.cell{u, e, ys}, p, q):
  match c p q h a:
    case Turn{_, _, _, _, _} Sp.At.word{+w} Sp.At.word{+v} Tuple{g, t0} a0:
      (g, a0(Sp.At.list{Sm.ptr.adr(w)}, Sp.At.list{Sm.ptr.adr(v)}, t0))
    case Turn{_, _, _, _, _} Sp.At.word{_} Sp.At.list{_} h0 _:
      match h0:
    case Turn{_, _, _, _, _} Sp.At.list{_} _ h0 _:
      match h0:

# where the pointers went does not hang on the words of arrays
def went.sims(+xs: Sp.Tree, +ys: Sp.Tree, +ds: Blks(), +es: Blks(), +m: Words(), +a: Nat, +n: Words(), +b: Nat, sims: Ke.Sims(xs, ys, ds, es), h: Gw.Went(xs, m, a, n, b)) -> Gw.Went(ys, m, a, n, b):
  (+ss, g) = h
  (ss, Go.sims.rec(Turn, c => Turn.ds(c), c => Turn.es(c), c => x => y => Turns(c, x, y),
    +c => p => q => h0 => turn.nil(c, p, q, h0),
    +c => +v => +w => _ => p => q => h0 => turn.leaf(c, v, w, p, q, h0),
    +c => +x => +rest => +y => +more => a0 => b0 => p => q => h0 => turn.con(c, x, rest, y, more, p, q, h0, a0, b0),
    +c => +t => +d => +ks => +u => +e => +js => _ => _ => a0 => p => q => h0 => turn.cell(c, t, d, ks, u, e, js, p, q, h0, a0),
    Turn{ds, es, ss, m, n}, xs, ys, sims)(Sp.At.list{a}, Sp.At.list{b}, g))

# A shown cell
# ------------

# a tree with no array stands for itself
def bare.sims(x: Sp.Tree, +ds: Blks(), +es: Blks(), +h: Sh.Yes(Sh.Tree.is_bare(x))) -> Ke.Sims(x, x, ds, es):
  match x:
    case Sp.Tree.leaf{+w}:
      Inl{(K.not.t(Sp.Wd.is_arr(w), h), {==})}
    case Sp.Tree.nil{}:
      Unit{}
    case Sp.Tree.con{+z, +xs}:
      (bare.sims(z, ds, es, K.and.l(Sh.Tree.is_bare(z), Sh.Tree.is_bare(xs), h)), bare.sims(xs, ds, es, K.and.r(Sh.Tree.is_bare(z), Sh.Tree.is_bare(xs), h)))
    case Sp.Tree.cell{_, _, +xs}:
      ({==}, ({==}, bare.sims(xs, ds, es, h)))

# After the sweep
# ---------------

# at p there is a tree y in n for which x stood in m, and its cells are where they were; w is the word at p now
def After(+x: Sp.Tree, +m: Words(), +n: Words(), +cs: Spots(), +ks: Spots(), +ds: Blks(), +es: Blks(), +p: Sp.At, +w: Nt.Wd) -> Data:
  Hp.Ex(Sp.Tree, y => Sp.And(Sh.Sees.at(y, n, Nil{}, cs, ks, Go.Now(p, w)), Sp.And(Ke.Sims(x, y, ds, es), Gw.Went.at(y, Nil{}, m, p, n, Go.Now(p, w)))))

def cell.old(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +n: Words(), +cs: Spots(), +ks: Spots(), +ds: Blks(), +es: Blks(), +a: Nat, +o: Bool, +w: Nt.Wd, +size: {Nt.Op.size.of(t, Nt.Mem.get(n, a)) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)),
  +has: Sp.Spots.has(cs, a, Sp.Tree.count(xs)), h: After(xs, m, n, Sp.Spots.gen(cs, a), ks, ds, es, Sp.At.list{a}, w)) -> After(Sp.Tree.cell{t, d, xs}, m, n, cs, ks, ds, es, Sp.At.word{Nt.Wd.ptr{t, d, a, o}}, Nt.Wd.ptr{t, d, a, o}):
  (+ys, (hy, (+sm, wt))) = h
  +e = {Equal.sym(Nat, Sp.Tree.count(ys), Sp.Tree.count(xs), Go.sims.count(xs, ys, ds, es, sm)) : {Sp.Tree.count(xs) == Sp.Tree.count(ys) : Nat}}
  (Sp.Tree.cell{t, d, ys}, (({==}, ({==}, ((%e : {Nt.Op.size.of(t, Nt.Mem.get(n, a)) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; size), ((%e : Sp.Le(1n, _); some), Inr{Inl{((%e : Sp.Spots.has(cs, a, _); has), hy)}})))),
    (({==}, ({==}, sm)), ({==}, wt))))

# the first of some words
def first(k: Nat, +m: Words(), +n: Words(), +a: Nat, some: Sp.Le(1n, k), e: {Hp.Mem.words(k, n, a) == Hp.Mem.words(k, m, a) : Words()}) -> {Nt.Mem.get(n, a) == Nt.Mem.get(m, a) : Nt.Wd}:
  match k some e:
    case 0n s _:
      K.ff({Nt.Mem.get(n, a) == Nt.Mem.get(m, a) : Nt.Wd}, s)
    case 1n+(+p) _ e0:
      Gs.same.first(p, m, a, n, a, e0)

def cell.shown(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +n: Words(), +cs: Spots(), +ks: Spots(), +ds: Blks(), +es: Blks(), +a: Nat, +o: Bool, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)),
  +ck: Sh.Cells(ks), +st: Sh.Stays(ks, m, n), +has: Sp.Spots.has(ks, a, Sp.Tree.count(xs)), +bare: Sh.Yes(Sh.Tree.is_bare(xs)), +kids: Sh.Sees.list(xs, m, Nil{}, Nil{}, ks, a)) -> After(Sp.Tree.cell{t, d, xs}, m, n, cs, ks, ds, es, Sp.At.word{Nt.Wd.ptr{t, d, a, o}}, Nt.Wd.ptr{t, d, a, o}):
  (+sa, +bot) = st
  +k = Sp.Tree.count(xs)
  +e = {Kp.same.at(ks, m, n, a, k, sa, has) : {Hp.Mem.words(k, n, a) == Hp.Mem.words(k, m, a) : Words()}}
  (Sp.Tree.cell{t, d, xs}, (({==}, ({==}, ((%Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Nt.Mem.get(m, a), first(k, m, n, a, some, e)) : {Nt.Op.size.of(t, _) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}; size), (some,
      Inr{Inr{Inl{(has, (bare, Sh.stay(xs, m, n, ks, (sa, bot), Sp.At.list{a}, e, kids)))}}})))),
    (({==}, ({==}, bare.sims(xs, ds, es, bare))),
      ({==}, Gw.stay.at(xs, Nil{}, m, n, Nil{}, ks, Unit{}, Unit{}, (Unit{}, bot), (sa, bot), Sp.At.list{a}, Sp.At.list{a}, e, Sh.sees.gc(xs, m, Nil{}, Nil{}, ks, ck, Sp.At.list{a}, kids))))))

def cell.frame(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +n: Words(), +cs: Spots(), +ks: Spots(), +ds: Blks(), +es: Blks(), +a: Nat, +o: Bool, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)),
  +e1: {t == Nt.Cell.frame{} : Nt.Cell}, +e2: {a == Rt.Bottom.frame() : Nat}, +e3: {Sp.Tree.count(xs) == 2n : Nat}, +ls: Sp.Holds.leaves(xs, m, a), +st: Go.Stay(2n, m, n, Rt.Bottom.frame())) -> After(Sp.Tree.cell{t, d, xs}, m, n, cs, ks, ds, es, Sp.At.word{Nt.Wd.ptr{t, d, a, o}}, Nt.Wd.ptr{t, d, a, o}):
  +s2 = {(%Equal.sym(Nat, a, Rt.Bottom.frame(), e2) : Go.Stay(2n, m, n, _); st) : Go.Stay(2n, m, n, a)}
  +s3 = {(%Equal.sym(Nat, Sp.Tree.count(xs), 2n, e3) : Go.Stay(_, m, n, a); s2) : Go.Stay(Sp.Tree.count(xs), m, n, a)}
  +g = {L.fst({Nt.Mem.get(n, a) == Nt.Mem.get(m, a) : Nt.Wd}, Go.Stay(1n, m, n, 1n+a), s2) : {Nt.Mem.get(n, a) == Nt.Mem.get(m, a) : Nt.Wd}}
  (Sp.Tree.cell{t, d, xs}, (({==}, ({==}, ((%Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Nt.Mem.get(m, a), g) : {Nt.Op.size.of(t, _) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}; size), (some,
      Inr{Inr{Inr{(e1, (e2, (e3, Go.leaves.move(xs, m, n, a, ls, s3))))}}})))),
    (({==}, ({==}, Go.leaves.same(xs, ds, es, m, a, ls))), ({==}, Gw.leaves.went(xs, Nil{}, m, a, n, a, ls)))))

def Kids(+xs: Sp.Tree, +m: Words(), +n: Words(), +ks: Spots(), +ds: Blks(), +es: Blks(), +lo: Nat, +hi: Nat, +w: Nt.Wd) -> Type:
  @+ps: Spots() -> @+a: Nat -> Go.Within(ps, lo, hi) -> Sh.Sees.list(xs, m, Nil{}, ps, ks, a) -> Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(Sp.Tree.count(xs), a), hi)) -> After(xs, m, n, ps, ks, ds, es, Sp.At.list{a}, w)

def cell.where(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +n: Words(), +cs: Spots(), +ks: Spots(), +ds: Blks(), +es: Blks(), +f: Nt.Wd, +max: Nat, +k: Nat, +lo: Nat, +hi: Nat, +sw: Go.Swept(ds, es, f, max, m, n, k, lo, hi), +ck: Sh.Cells(ks), +st: Sh.Stays(ks, m, n), +wi: Go.Within(cs, lo, hi), +a: Nat, +o: Bool, +w: Nt.Wd,
  +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)), wh: Sh.Where(t, xs, m, Nil{}, cs, ks, a), ih: Kids(xs, m, n, ks, ds, es, lo, hi, w)) ->
  After(Sp.Tree.cell{t, d, xs}, m, n, cs, ks, ds, es, Sp.At.word{Nt.Wd.ptr{t, d, a, o}}, Nt.Wd.ptr{t, d, a, o}):
  match wh:
    case Inl{Tuple{h0, _}}:
      match h0:
    case Inr{Inl{Tuple{+has, kids}}}:
      +c = Sp.Tree.count(xs)
      +in = {Go.within.has(cs, lo, hi, a, c, wi, has) : Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(c, a), hi))}
      +w1 = L.fst(Sp.Le(lo, a), Sp.Le(Nat.add(c, a), hi), in)
      +w2 = L.snd(Sp.Le(lo, a), Sp.Le(Nat.add(c, a), hi), in)
      +one = {Go.swept.at(ds, es, f, max, m, n, k, lo, hi, a, sw, w1, K.le.trans(1n+a, Nat.add(c, a), hi, L.le.right(1n, c, a, some), w2)) : He.Same(ds, es, Nt.Mem.get(m, a), Nt.Mem.get(n, a))}
      cell.old(t, d, xs, m, n, cs, ks, ds, es, a, o, w, Equal.trans(Maybe<&2, Nt.Wd>, Nt.Op.size.of(t, Nt.Mem.get(n, a)), Nt.Op.size.of(t, Nt.Mem.get(m, a)), Some{Nt.Wd.num{c}}, Go.same.size(ds, es, t, Nt.Mem.get(m, a), Nt.Mem.get(n, a), one), size), some, has,
        ih(Sp.Spots.gen(cs, a), a, Go.within.pick(Sp.Spots.below(cs, a), cs, lo, hi, wi), kids, in))
    case Inr{Inr{Inl{Tuple{has, Tuple{bare, kids}}}}}:
      cell.shown(t, d, xs, m, n, cs, ks, ds, es, a, o, size, some, ck, st, has, bare, kids)
    case Inr{Inr{Inr{Tuple{e1, Tuple{e2, Tuple{e3, ls}}}}}}:
      cell.frame(t, d, xs, m, n, cs, ks, ds, es, a, o, size, some, e1, e2, e3, ls, Go.swept.stay(ds, es, f, max, m, n, k, lo, hi, sw))

def cell.after(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +n: Words(), +cs: Spots(), +ks: Spots(), +ds: Blks(), +es: Blks(), +f: Nt.Wd, +max: Nat, +k: Nat, +lo: Nat, +hi: Nat, +sw: Go.Swept(ds, es, f, max, m, n, k, lo, hi), +ck: Sh.Cells(ks), +st: Sh.Stays(ks, m, n), +wi: Go.Within(cs, lo, hi), +v: Nt.Wd, +w: Nt.Wd, +sa: He.Same(ds, es, v, w),
  h: Sh.Cell.of(t, d, xs, m, Nil{}, cs, ks, v), ih: Kids(xs, m, n, ks, ds, es, lo, hi, w)) -> After(Sp.Tree.cell{t, d, xs}, m, n, cs, ks, ds, es, Sp.At.word{v}, w):
  (+a, (+o, (+e, (size, (some, wh))))) = h
  +p = {Nt.Wd.ptr{t, d, a, o} : Nt.Wd}
  %Equal.sym(Nt.Wd, v, p, e) : After(Sp.Tree.cell{t, d, xs}, m, n, cs, ks, ds, es, Sp.At.word{_}, w)
  %Equal.sym(Nt.Wd, w, p, Go.ptr.same(ds, es, t, d, a, o, v, w, e, sa)) : After(Sp.Tree.cell{t, d, xs}, m, n, cs, ks, ds, es, Sp.At.word{p}, _)
  cell.where(t, d, xs, m, n, cs, ks, ds, es, f, max, k, lo, hi, sw, ck, st, wi, a, o, w, size, some, wh, ih)

def con.after(+z: Sp.Tree, +xs: Sp.Tree, +m: Words(), +n: Words(), +cs: Spots(), +ks: Spots(), +ds: Blks(), +es: Blks(), +a: Nat, +w: Nt.Wd, h: After(z, m, n, cs, ks, ds, es, Sp.At.word{Nt.Mem.get(m, a)}, Nt.Mem.get(n, a)), g: After(xs, m, n, cs, ks, ds, es, Sp.At.list{1n+a}, w)) -> After(Sp.Tree.con{z, xs}, m, n, cs, ks, ds, es, Sp.At.list{a}, w):
  (+y, (h1, (s1, w1))) = h
  (+ys, (h2, (s2, w2))) = g
  (Sp.Tree.con{y, ys}, ((h1, h2), ((s1, s2), (w1, w2))))

# LEMMA: each tree that the lane sees is there after a sweep, with words that stand for the same, and its cells are where they were
def after(x: Sp.Tree, +m: Words(), +n: Words(), +cs: Spots(), +ks: Spots(), +ds: Blks(), +es: Blks(), +f: Nt.Wd, +max: Nat, +k: Nat, +lo: Nat, +hi: Nat, +sw: Go.Swept(ds, es, f, max, m, n, k, lo, hi), +ck: Sh.Cells(ks), +st: Sh.Stays(ks, m, n), +wi: Go.Within(cs, lo, hi), +w: Nt.Wd, p: Sp.At, h: Sh.Sees.at(x, m, Nil{}, cs, ks, p), i: Go.Inside(x, lo, hi, ds, es, p, w)) ->
  After(x, m, n, cs, ks, ds, es, p, w):
  match x p h i:
    case Sp.Tree.leaf{+v} Sp.At.word{+u} Tuple{+e, +pl} +o:
      (Sp.Tree.leaf{w}, (({==}, Go.swept.plain(ds, es, f, max, m, n, k, lo, hi, u, w, sw, pl, o)), ((%Equal.sym(Nt.Wd, v, u, e) : Ke.Same(ds, es, _, w); Go.same.to(ds, es, u, w, o)), Unit{})))
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+v} g o:
      cell.after(t, d, xs, m, n, cs, ks, ds, es, f, max, k, lo, hi, sw, ck, st, wi, v, w, o, Sh.cell.inv(t, d, xs, m, Nil{}, cs, ks, v, g), +ps => +a => wj => c => j => after(xs, m, n, ps, ks, ds, es, f, max, k, lo, hi, sw, ck, st, wj, w, Sp.At.list{a}, c, j))
    case Sp.Tree.nil{} Sp.At.list{_} _ _:
      (Sp.Tree.nil{}, (Unit{}, (Unit{}, Unit{})))
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Tuple{one, more} Tuple{+la, +ah}:
      +c = Sp.Tree.count(xs)
      con.after(z, xs, m, n, cs, ks, ds, es, a, w,
        after(z, m, n, cs, ks, ds, es, f, max, k, lo, hi, sw, ck, st, wi, Nt.Mem.get(n, a), Sp.At.word{Nt.Mem.get(m, a)}, one, Go.swept.at(ds, es, f, max, m, n, k, lo, hi, a, sw, la, K.le.trans(1n+a, 1n+Nat.add(c, a), hi, L.le.up(c, a), ah))),
        after(xs, m, n, cs, ks, ds, es, f, max, k, lo, hi, sw, ck, st, wi, w, Sp.At.list{1n+a}, more, (K.le.trans(lo, a, 1n+a, la, L.le.up(1n, a)), (%Equal.sym(Nat, Nat.add(c, 1n+a), 1n+Nat.add(c, a), L.ring([c, a], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, {==}, {==})) : Sp.Le(_, hi); ah))))
    case Sp.Tree.leaf{_} Sp.At.list{_} h0 _:
      match h0:
    case Sp.Tree.nil{} Sp.At.word{_} h0 _:
      match h0:
    case Sp.Tree.con{_, _} Sp.At.word{_} h0 _:
      match h0:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} h0 _:
      match h0:
