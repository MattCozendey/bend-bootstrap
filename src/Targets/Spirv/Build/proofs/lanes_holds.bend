# lanes: what a word holds, with cells that are shown
# ===================================================
#
# The laws of gc_keep.bend and arr_hold.bend for S.Holds: it has a third list of cells, which nobody moves or changes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/arr_mem.bend as Am
import ./lanes_state.bend as S

def Mem() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# Keeping
# -------

# all that a word holds in m with the cells of y and shown, it holds in n with those of y2 and shown2
def Keeps(+m: Mem(), y: S.Lay, +shown: Spots(), +n: Mem(), y2: S.Lay, +shown2: Spots()) -> Data:
  match y y2:
    case S.Lay{+new, +old} S.Lay{+new2, +old2}:
      Gc.And(Hp.Keeps(m, new, old, n, new2, old2), Gc.And(Hp.Spots.same(shown, m, n), Hp.Spots.more(shown, shown2)))

# where a cell of the words xs is that a pointer of the kind t to the address a holds
def Where(+t: Nt.Cell, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +a: Nat) -> Data:
  +n = Gc.Tree.count(xs)
  Gc.Alt(Gc.And(Gc.Spots.has(new, a, n), S.Holds.at(xs, m, new, old, shown, Gc.At.list{a})),
    Gc.Alt(Gc.And(Gc.Spots.has(old, a, n), S.Holds.at(xs, m, Nil{}, Gc.Spots.gen(old, a), shown, Gc.At.list{a})),
      Gc.Alt(Gc.And(Gc.Spots.has(shown, a, n), Gc.And(S.Yes(S.Tree.is_bare(xs)), S.Holds.at(xs, m, Nil{}, Nil{}, shown, Gc.At.list{a}))),
        Gc.And({t == Nt.Cell.frame{} : Nt.Cell}, Gc.And({a == Rt.Bottom.frame() : Nat}, Gc.And({n == 2n : Nat}, Gc.Holds.leaves(xs, m, a)))))))

def Cell.in(+t: Nt.Cell, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +a: Nat) -> Data:
  Gc.And({Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Gc.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, Gc.And(Gc.Le(1n, Gc.Tree.count(xs)), Where(t, xs, m, new, old, shown, a)))

# the word w is a pointer to its cell
def Points(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Bool, o => Gc.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Cell.in(t, xs, m, new, old, shown, a))))

def points.go(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +u: Nt.Cell, +e: Bool, +a: Nat, +o: Bool,
  +h: {t == u : Nt.Cell}, g: {d == e : Bool}, c: Cell.in(u, xs, m, new, old, shown, a)) -> Points(t, d, xs, m, new, old, shown, Nt.Wd.ptr{u, e, a, o}):
  (a, (o, ((%Equal.sym(Nt.Cell, t, u, h) : {Nt.Wd.ptr{u, e, a, o} == Nt.Wd.ptr{_, d, a, o} : Nt.Wd}; %Equal.sym(Bool, d, e, g) : {Nt.Wd.ptr{u, e, a, o} == Nt.Wd.ptr{u, _, a, o} : Nt.Wd}; {==}
      : {Nt.Wd.ptr{u, e, a, o} == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}),
    (%Equal.sym(Nt.Cell, t, u, h) : Cell.in(_, xs, m, new, old, shown, a); c : Cell.in(t, xs, m, new, old, shown, a)))))

# LAW: a word that holds a cell points to one of new, old or shown, or is the bottom frame
def points(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), w: Nt.Wd,
  h: S.Holds.at(Gc.Tree.cell{t, d, xs}, m, new, old, shown, Gc.At.word{w})) -> Points(t, d, xs, m, new, old, shown, w):
  Nv.wd.at.f(0n, Data, w,
    u => S.Holds.at(Gc.Tree.cell{t, d, xs}, m, new, old, shown, Gc.At.word{u}), _ => Empty,
    u => R => R -> Points(t, d, xs, m, new, old, shown, u),
    +u => e0 => Empty.absurd(Points(t, d, xs, m, new, old, shown, u), e0),
    {==},
    +u => +e => +a => +o => \{Tuple: p => \{Tuple: q => c => points.go(t, d, xs, m, new, old, shown, u, e, a, o, p, q, c); \{}}; \{}})(h)

def cell.out(-t: Nt.Cell, -d: Bool, -xs: Gc.Tree, -m: Mem(), -new: Spots(), -old: Spots(), -shown: Spots(), -a: Nat, -o: Bool, c: Cell.in(t, xs, m, new, old, shown, a)) ->
  S.Holds.at(Gc.Tree.cell{t, d, xs}, m, new, old, shown, Gc.At.word{Nt.Wd.ptr{t, d, a, o}}):
  ({==}, ({==}, c))

# the words of a cell are kept when its list is
def Kept(+xs: Gc.Tree, +m: Mem(), +n: Mem(), +shown: Spots(), +shown2: Spots()) -> Type:
  @+new: Spots() -> @+old: Spots() -> @+new2: Spots() -> @+old2: Spots() -> Hp.Keeps(m, new, old, n, new2, old2) ->
    @+a: Nat -> Kp.Same(xs, m, n, Gc.At.list{a}) -> S.Holds.at(xs, m, new, old, shown, Gc.At.list{a}) -> S.Holds.at(xs, n, new2, old2, shown2, Gc.At.list{a})

def cell.keep(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +n: Mem(), +new2: Spots(), +old2: Spots(), +shown2: Spots(),
  keeps: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(shown, m, n), +ms: Hp.Spots.more(shown, shown2), +w: Nt.Wd, c: Points(t, d, xs, m, new, old, shown, w), ih: Kept(xs, m, n, shown, shown2)) ->
  S.Holds.at(Gc.Tree.cell{t, d, xs}, n, new2, old2, shown2, Gc.At.word{w}):
  (+sn, (+so, (+mn, (+mo, sb)))) = keeps
  (+a, (+o, (e, (+size, (+some, wh))))) = c
  match wh:
    case Inl{(+has, kids)}:
      +k = Gc.Tree.count(xs)
      +same = Kp.same.at(new, m, n, a, k, sn, has)
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : S.Holds.at(Gc.Tree.cell{t, d, xs}, n, new2, old2, shown2, Gc.At.word{_})
      cell.out(t, d, xs, n, new2, old2, shown2, a, o, (Kp.size.keep(t, k, m, n, a, some, same, size), (some,
        Inl{(Kp.has.more(new, new2, mn, a, k, has), ih(new, old, new2, old2, (sn, (so, (mn, (mo, sb)))), a, same, kids))})))
    case Inr{Inl{(+has, kids)}}:
      +k = Gc.Tree.count(xs)
      +same = Kp.same.at(old, m, n, a, k, so, has)
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : S.Holds.at(Gc.Tree.cell{t, d, xs}, n, new2, old2, shown2, Gc.At.word{_})
      cell.out(t, d, xs, n, new2, old2, shown2, a, o, (Kp.size.keep(t, k, m, n, a, some, same, size), (some,
        Inr{Inl{(Kp.has.more(old, old2, mo, a, k, has), ih(Nil{}, Gc.Spots.gen(old, a), Nil{}, Gc.Spots.gen(old2, a), (Unit{}, (Kp.same.gen(old, a, m, n, so), (Kp.more.refl(Nil{}), (Kp.more.gen(old, old2, mo, a), sb)))), a, same, kids))}})))
    case Inr{Inr{Inl{(+has, (bare, kids))}}}:
      +k = Gc.Tree.count(xs)
      +same = Kp.same.at(shown, m, n, a, k, ss, has)
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : S.Holds.at(Gc.Tree.cell{t, d, xs}, n, new2, old2, shown2, Gc.At.word{_})
      cell.out(t, d, xs, n, new2, old2, shown2, a, o, (Kp.size.keep(t, k, m, n, a, some, same, size), (some,
        Inr{Inr{Inl{(Kp.has.more(shown, shown2, ms, a, k, has), (bare, ih(Nil{}, Nil{}, Nil{}, Nil{}, (Unit{}, (Unit{}, (Kp.more.refl(Nil{}), (Kp.more.refl(Nil{}), sb)))), a, same, kids)))}}})))
    case Inr{Inr{Inr{(+f, (+g, (+c2, lv)))}}}:
      +k = Gc.Tree.count(xs)
      +same = Kp.bottom.same(k, a, m, n, c2, g, sb)
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : S.Holds.at(Gc.Tree.cell{t, d, xs}, n, new2, old2, shown2, Gc.At.word{_})
      cell.out(t, d, xs, n, new2, old2, shown2, a, o, (Kp.size.keep(t, k, m, n, a, some, same, size), (some, Inr{Inr{Inr{(f, (g, (c2, Kp.leaves.keep(xs, m, n, a, same, lv))))}}})))

def keep.at(x: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +n: Mem(), +new2: Spots(), +old2: Spots(), +shown2: Spots(),
  +keeps: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(shown, m, n), +ms: Hp.Spots.more(shown, shown2), p: Gc.At, same: Kp.Same(x, m, n, p), h: S.Holds.at(x, m, new, old, shown, p)) ->
  S.Holds.at(x, n, new2, old2, shown2, p):
  match x p:
    case Gc.Tree.leaf{_} Gc.At.word{_}:
      h
    case Gc.Tree.leaf{_} Gc.At.list{_}:
      match h:
    case Gc.Tree.cell{+t, +d, +xs} Gc.At.word{+w}:
      cell.keep(t, d, xs, m, new, old, shown, n, new2, old2, shown2, keeps, ss, ms, w, points(t, d, xs, m, new, old, shown, w, h),
        +new0 => +old0 => +new3 => +old3 => k0 => +a => s0 => h0 => keep.at(xs, m, new0, old0, shown, n, new3, old3, shown2, k0, ss, ms, Gc.At.list{a}, s0, h0))
    case Gc.Tree.cell{_, _, _} Gc.At.list{_}:
      match h:
    case Gc.Tree.nil{} Gc.At.word{_}:
      match h:
    case Gc.Tree.nil{} Gc.At.list{_}:
      Unit{}
    case Gc.Tree.con{_, _} Gc.At.word{_}:
      match h:
    case Gc.Tree.con{+z, +xs} Gc.At.list{+a}:
      (hz, ht) = h
      +k = Gc.Tree.count(xs)
      +s = same
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Nt.Mem.get(m, a), Kp.words.first(1n+k, m, n, a, K.le.of_zero(k), s)) : S.Holds.at(z, n, new2, old2, shown2, Gc.At.word{_});
        keep.at(z, m, new, old, shown, n, new2, old2, shown2, keeps, ss, ms, Gc.At.word{Nt.Mem.get(m, a)}, Unit{}, hz) : S.Holds.at(z, n, new2, old2, shown2, Gc.At.word{Nt.Mem.get(n, a)})),
        keep.at(xs, m, new, old, shown, n, new2, old2, shown2, keeps, ss, ms, Gc.At.list{1n+a}, Kp.words.rest(k, m, n, a, s), ht))

# the word w holds the tree z itself, with no flat array in place of a part of it
def Plain(+m: Mem(), y: S.Lay, +shown: Spots(), +z: Gc.Tree, +w: Nt.Wd) -> Data:
  match y:
    case S.Lay{+new, +old}:
      S.Holds.at(z, m, new, old, shown, Gc.At.word{w})

# LAW: only the cells of the word count for it, and the arrays do not
def keep.plain(+m: Mem(), y: S.Lay, +shown: Spots(), +n: Mem(), y2: S.Lay, +shown2: Spots(), +z: Gc.Tree, +w: Nt.Wd, keeps: Keeps(m, y, shown, n, y2, shown2), h: Plain(m, y, shown, z, w)) ->
  Plain(n, y2, shown2, z, w):
  match y y2 keeps h:
    case S.Lay{+new, +old} S.Lay{+new2, +old2} Tuple{+k, Tuple{+ss, +ms}} h0:
      keep.at(z, m, new, old, shown, n, new2, old2, shown2, k, ss, ms, Gc.At.word{w}, Unit{}, h0)

# LAW: a word holds the same tree when only cells outside of new, old and shown change
def keep(+m: Mem(), y: S.Lay, +shown: Spots(), +n: Mem(), y2: S.Lay, +shown2: Spots(), +z: Gc.Tree, +w: Nt.Wd, keeps: Keeps(m, y, shown, n, y2, shown2), g: Ah.Grows(m, n), h: S.Holds(m, y, shown, z, w)) ->
  S.Holds(n, y2, shown2, z, w):
  match y y2 keeps g h:
    case S.Lay{+new, +old} S.Lay{+new2, +old2} Tuple{+k, Tuple{+ss, +ms}} g0 h0:
      Ah.stand.map(x => S.Holds.at(x, m, new, old, shown, Gc.At.word{w}), x => S.Holds.at(x, n, new2, old2, shown2, Gc.At.word{w}), m, n, z, g0,
        +x => p => keep.at(x, m, new, old, shown, n, new2, old2, shown2, k, ss, ms, Gc.At.word{w}, Unit{}, p), h0)

def keep.all(+m: Mem(), +y: S.Lay, +shown: Spots(), +n: Mem(), +y2: S.Lay, +shown2: Spots(), zs: Gc.Tree, ws: List<&2, Nt.Wd>, +keeps: Keeps(m, y, shown, n, y2, shown2), +g: Ah.Grows(m, n),
  h: S.Holds.all(m, y, shown, zs, ws)) -> S.Holds.all(n, y2, shown2, zs, ws):
  match zs ws h:
    case Gc.Tree.nil{} Nil{} _:
      Unit{}
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      (keep(m, y, shown, n, y2, shown2, x, w, keeps, g, a), keep.all(m, y, shown, n, y2, shown2, rest, more, keeps, g, b))
    case Gc.Tree.nil{} Con{_, _} e:
      match e:
    case Gc.Tree.con{_, _} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} Con{_, _} e:
      match e:
    case Gc.Tree.cell{_, _, _} Nil{} e:
      match e:
    case Gc.Tree.cell{_, _, _} Con{_, _} e:
      match e:

# No array
# --------

# the word 0 of the arrays is 0, as the machine tests it (../../Machine/group.bend, Flat). Then there is no block
def Flat.none(+m: Mem()) -> Data:
  {A.At(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), 0n) == Nt.Wd.num{0n} : Nt.Wd}

def Num.at_most(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.num{n}:
      n
    case _:
      0n

def none.end(+ds: List<&2, A.Blk>, +w: Nt.Wd, z: {w == Nt.Wd.num{0n} : Nt.Wd}, e: {w == Nt.Wd.num{A.Dir.end(ds)} : Nt.Wd}) -> {0n == A.Dir.end(ds) : Nat}:
  Equal.cong(Nt.Wd, Nat, x => Num.at_most(x), Nt.Wd.num{0n}, Nt.Wd.num{A.Dir.end(ds)}, Equal.trans(Nt.Wd, Nt.Wd.num{0n}, w, Nt.Wd.num{A.Dir.end(ds)}, Equal.sym(Nt.Wd, w, Nt.Wd.num{0n}, z), e))

def none.no(+ds: List<&2, A.Blk>, e: {0n == A.Dir.end(ds) : Nat}) -> {ds == Nil{} : List<&2, A.Blk>}:
  K.ff({ds == Nil{} : List<&2, A.Blk>}, (%Equal.sym(Nat, 0n, A.Dir.end(ds), e) : Gc.Le(8n, _); Am.end.low(ds)))

def none.dir(+m: Mem(), +ds: List<&2, A.Blk>, z: Flat.none(m), h: Ah.Dir.of(m, ds)) -> {ds == Nil{} : List<&2, A.Blk>}:
  (_, (_, (_, ((ends, _), _)))) = h
  match ends:
    case Inl{Tuple{_, e}}:
      e
    case Inr{e}:
      none.no(ds, none.end(ds, A.At(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), 0n), z, e))

def cell.eq(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +u: Nt.Cell, +e: Bool, +ys: Gc.Tree, a: {t == u : Nt.Cell}, b: {d == e : Bool}, c: {xs == ys : Gc.Tree}) -> {Gc.Tree.cell{t, d, xs} == Gc.Tree.cell{u, e, ys} : Gc.Tree}:
  %a : {Gc.Tree.cell{t, d, xs} == Gc.Tree.cell{_, e, ys} : Gc.Tree}
  %b : {Gc.Tree.cell{t, d, xs} == Gc.Tree.cell{t, _, ys} : Gc.Tree}
  %c : {Gc.Tree.cell{t, d, xs} == Gc.Tree.cell{t, d, _} : Gc.Tree}
  {==}

def con.eq(+x: Gc.Tree, +xs: Gc.Tree, +y: Gc.Tree, +ys: Gc.Tree, a: {x == y : Gc.Tree}, b: {xs == ys : Gc.Tree}) -> {Gc.Tree.con{x, xs} == Gc.Tree.con{y, ys} : Gc.Tree}:
  %a : {Gc.Tree.con{x, xs} == Gc.Tree.con{_, ys} : Gc.Tree}
  %b : {Gc.Tree.con{x, xs} == Gc.Tree.con{x, _} : Gc.Tree}
  {==}

def none.arr(+z: Gc.Tree, +w: Nt.Wd, +a: Nat, +s: Nat, +k: Nat, h: A.Arr(Nil{}, a, s, k, z)) -> {z == Gc.Tree.leaf{w} : Gc.Tree}:
  (_, (_, ((_, (_, (no, _))), _))) = h
  match no:

# a tree that stands for x with no block is x
def none.rep(+x: Gc.Tree, +y: Gc.Tree, h: A.Rep(Nil{}, x, y)) -> {x == y : Gc.Tree}:
  Ah.rep.rec(Unit, _ => Nil{}, _ => x0 => y0 => {x0 == y0 : Gc.Tree},
    +c => {==},
    +c => +x1 => +xs => +y1 => +ys => _ => a => b => con.eq(x1, xs, y1, ys, a, b),
    +c => +v => +w => e => Equal.cong(Nt.Wd, Gc.Tree, u => Gc.Tree.leaf{u}, v, w, e),
    +c => +t => +d => +xs => +a => +s => +k => +u => r => none.arr(Gc.Tree.cell{t, d, xs}, Nt.Wd.arr{a, s, k, u}, a, s, k, r),
    +c => +t => +d => +xs => +u => +e => +ys => a => b => c0 => cell.eq(t, d, xs, u, e, ys, a, b, c0),
    Unit{}, x, y, h)

def plain.of(+ds: List<&2, A.Blk>, +z: Gc.Tree, +x: Gc.Tree, e: {ds == Nil{} : List<&2, A.Blk>}, r: A.Rep(ds, z, x)) -> {z == x : Gc.Tree}:
  none.rep(z, x, (%e : A.Rep(_, z, x); r))

# LAW: with no array, the word holds the tree itself
def plain(+m: Mem(), y: S.Lay, +shown: Spots(), +z: Gc.Tree, +w: Nt.Wd, none: Flat.none(m), h: S.Holds(m, y, shown, z, w)) -> Plain(m, y, shown, z, w):
  match y none h:
    case S.Lay{+new, +old} _ Inl{p}:
      p
    case S.Lay{+new, +old} n0 Inr{Tuple{+ds, Tuple{d, Tuple{+x, Tuple{r, p}}}}}:
      %Equal.sym(Gc.Tree, z, x, plain.of(ds, z, x, none.dir(m, ds, n0, d), r)) : S.Holds.at(_, m, new, old, shown, Gc.At.word{w})
      p

# What is shown has no array
# --------------------------

# x is y, or y has a word of an array
def Bared(+x: Gc.Tree, +y: Gc.Tree) -> Data:
  Gc.Alt({S.Tree.is_bare(y) == False{} : Bool}, {x == y : Gc.Tree})

def and.left(a: Bool, +b: Bool, h: {a == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, h) : {Bool.and(_, b) == False{} : Bool}
  {==}

def and.right(+a: Bool, b: Bool, h: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  %Equal.sym(Bool, b, False{}, h) : {Bool.and(a, _) == False{} : Bool}
  K.and.f(a)

def bared.con(+x: Gc.Tree, +xs: Gc.Tree, +y: Gc.Tree, +ys: Gc.Tree, f: Bared(x, y), g: Bared(xs, ys)) -> Bared(Gc.Tree.con{x, xs}, Gc.Tree.con{y, ys}):
  match f g:
    case Inl{a} _:
      Inl{and.left(S.Tree.is_bare(y), S.Tree.is_bare(ys), a)}
    case Inr{_} Inl{b}:
      Inl{and.right(S.Tree.is_bare(y), S.Tree.is_bare(ys), b)}
    case Inr{a} Inr{b}:
      Inr{con.eq(x, xs, y, ys, a, b)}

def bared.cell(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +u: Nt.Cell, +e: Bool, +ys: Gc.Tree, a: {t == u : Nt.Cell}, c: {d == e : Bool}, f: Bared(xs, ys)) -> Bared(Gc.Tree.cell{t, d, xs}, Gc.Tree.cell{u, e, ys}):
  match f:
    case Inl{b}:
      Inl{b}
    case Inr{b}:
      Inr{cell.eq(t, d, xs, u, e, ys, a, c, b)}

def bared.of(+ds: List<&2, A.Blk>, +x: Gc.Tree, +y: Gc.Tree, h: A.Rep(ds, x, y)) -> Bared(x, y):
  Ah.rep.rec(List<&2, A.Blk>, c => c, c => x0 => y0 => Bared(x0, y0),
    +c => Inr{{==}},
    +c => +x1 => +xs => +y1 => +ys => _ => f => g => bared.con(x1, xs, y1, ys, f, g),
    +c => +v => +w => e => Inr{Equal.cong(Nt.Wd, Gc.Tree, u => Gc.Tree.leaf{u}, v, w, e)},
    +c => +t => +d => +xs => +a => +s => +k => +u => _ => Inl{{==}},
    +c => +t => +d => +xs => +u => +e => +ys => a => b0 => f => bared.cell(t, d, xs, u, e, ys, a, b0, f),
    ds, x, y, h)

def bare.go(+x: Gc.Tree, +y: Gc.Tree, f: Bared(x, y), +b: S.Yes(S.Tree.is_bare(y))) -> {x == y : Gc.Tree}:
  match f:
    case Inl{a}:
      K.ff({x == y : Gc.Tree}, Equal.trans(Bool, False{}, S.Tree.is_bare(y), True{}, Equal.sym(Bool, S.Tree.is_bare(y), False{}, a), b))
    case Inr{a}:
      a

# a tree with no word of an array stands for itself only
def bare.rep(+ds: List<&2, A.Blk>, +x: Gc.Tree, +y: Gc.Tree, h: A.Rep(ds, x, y), b: S.Yes(S.Tree.is_bare(y))) -> {x == y : Gc.Tree}:
  bare.go(x, y, bared.of(ds, x, y, h), b)

def not.eq(b: Bool, h: {b == False{} : Bool}) -> S.Yes(Bool.not(b)):
  %Equal.sym(Bool, b, False{}, h) : S.Yes(Bool.not(_))
  {==}

def leaves.bare(xs: Gc.Tree, +m: Mem(), +a: Nat, h: Gc.Holds.leaves(xs, m, a)) -> S.Yes(S.Tree.is_bare(xs)):
  match xs h:
    case Gc.Tree.nil{} _:
      {==}
    case Gc.Tree.con{Gc.Tree.leaf{+w}, +rest} Tuple{_, Tuple{no, t}}:
      K.and.i(Bool.not(Gc.Wd.is_arr(w)), S.Tree.is_bare(rest), not.eq(Gc.Wd.is_arr(w), no), leaves.bare(rest, m, 1n+a, t))
    case Gc.Tree.con{Gc.Tree.cell{_, _, _}, _} e:
      match e:
    case Gc.Tree.con{Gc.Tree.nil{}, _} e:
      match e:
    case Gc.Tree.con{Gc.Tree.con{_, _}, _} e:
      match e:
    case Gc.Tree.leaf{_} e:
      match e:
    case Gc.Tree.cell{_, _, _} e:
      match e:

def shown.cell(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Mem(), +shown: Spots(), +w: Nt.Wd, h: Points(t, d, xs, m, Nil{}, Nil{}, shown, w)) -> S.Yes(S.Tree.is_bare(xs)):
  (+a, (_, (_, (_, (_, wh))))) = h
  match wh:
    case Inl{Tuple{no, _}}:
      match no:
    case Inr{Inl{Tuple{no, _}}}:
      match no:
    case Inr{Inr{Inl{Tuple{_, Tuple{b, _}}}}}:
      b
    case Inr{Inr{Inr{Tuple{_, Tuple{_, Tuple{_, lv}}}}}}:
      leaves.bare(xs, m, a, lv)

def shown.bare(x: Gc.Tree, +m: Mem(), +shown: Spots(), +w: Nt.Wd, no: {Gc.Wd.is_arr(w) == False{} : Bool}, h: S.Holds.at(x, m, Nil{}, Nil{}, shown, Gc.At.word{w})) -> S.Yes(S.Tree.is_bare(x)):
  match x h:
    case Gc.Tree.leaf{+v} Tuple{e, _}:
      %Equal.sym(Nt.Wd, v, w, e) : S.Yes(Bool.not(Gc.Wd.is_arr(_)))
      not.eq(Gc.Wd.is_arr(w), no)
    case Gc.Tree.cell{+t, +d, +xs} h0:
      shown.cell(t, d, xs, m, shown, w, points(t, d, xs, m, Nil{}, Nil{}, shown, w, h0))
    case Gc.Tree.nil{} e:
      match e:
    case Gc.Tree.con{_, _} e:
      match e:

# LAW: a word that everybody can read, and that is no word of an array, holds the tree itself. So the arrays of a lane do not count for it
def shown.plain(+m: Mem(), +shown: Spots(), +z: Gc.Tree, +w: Nt.Wd, no: {Gc.Wd.is_arr(w) == False{} : Bool}, h: S.Holds(m, S.Lay{Nil{}, Nil{}}, shown, z, w)) -> Plain(m, S.Lay{Nil{}, Nil{}}, shown, z, w):
  match h:
    case Inl{p}:
      p
    case Inr{Tuple{+ds, Tuple{_, Tuple{+x, Tuple{r, +p}}}}}:
      %Equal.sym(Gc.Tree, z, x, bare.rep(ds, z, x, r, shown.bare(x, m, shown, w, no, p))) : S.Holds.at(_, m, Nil{}, Nil{}, shown, Gc.At.word{w})
      p

# Show
# ----

# the cells of ps, without the mark of the young ones
def Spots.cells(ps: Spots()) -> Spots():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Gc.Spot{_, 0n}, rest}:
      Spots.cells(rest)
    case Con{Gc.Spot{a, 1n+n}, rest}:
      Con{Gc.Spot{a, 1n+n}, Spots.cells(rest)}

# all cells of a lane are shown now, and it has none
def Show.of(y: S.Lay, shown: Spots()) -> Spots():
  match y:
    case S.Lay{new, old}:
      List.append(&2, Gc.Spot, Spots.cells(new), List.append(&2, Gc.Spot, Spots.cells(old), shown))

def cells.has(ps: Spots(), +a: Nat, +n: Nat, +some: Gc.Le(1n, n), h: Gc.Spots.has(ps, a, n)) -> Gc.Spots.has(Spots.cells(ps), a, n):
  match ps h:
    case Nil{} e:
      match e:
    case Con{Gc.Spot{+b, 0n}, +rest} Inl{Tuple{_, e}}:
      K.ff(Gc.Spots.has(Spots.cells(rest), a, n), (%Equal.sym(Nat, 0n, n, e) : Gc.Le(1n, _); some))
    case Con{Gc.Spot{+b, 0n}, rest} Inr{t}:
      cells.has(rest, a, n, some, t)
    case Con{Gc.Spot{+b, 1n+(+j)}, _} Inl{e}:
      Inl{e}
    case Con{Gc.Spot{+b, 1n+(+j)}, rest} Inr{t}:
      Inr{cells.has(rest, a, n, some, t)}

def app.left(ps: Spots(), +qs: Spots(), +a: Nat, +n: Nat, h: Gc.Spots.has(ps, a, n)) -> Gc.Spots.has(List.append(&2, Gc.Spot, ps, qs), a, n):
  match ps h:
    case Nil{} e:
      match e:
    case Con{Gc.Spot{_, _}, _} Inl{e}:
      Inl{e}
    case Con{Gc.Spot{_, _}, rest} Inr{t}:
      Inr{app.left(rest, qs, a, n, t)}

def show.new(+new: Spots(), +old: Spots(), +shown: Spots(), +a: Nat, +n: Nat, some: Gc.Le(1n, n), h: Gc.Spots.has(new, a, n)) -> Gc.Spots.has(Show.of(S.Lay{new, old}, shown), a, n):
  app.left(Spots.cells(new), List.append(&2, Gc.Spot, Spots.cells(old), shown), a, n, cells.has(new, a, n, some, h))

def show.old(+new: Spots(), +old: Spots(), +shown: Spots(), +a: Nat, +n: Nat, some: Gc.Le(1n, n), h: Gc.Spots.has(old, a, n)) -> Gc.Spots.has(Show.of(S.Lay{new, old}, shown), a, n):
  Kp.has.app(Spots.cells(new), List.append(&2, Gc.Spot, Spots.cells(old), shown), a, n, app.left(Spots.cells(old), shown, a, n, cells.has(old, a, n, some, h)))

# what was shown before still is
def show.more(+y: S.Lay, +shown: Spots()) -> Hp.Spots.more(shown, Show.of(y, shown)):
  match y:
    case S.Lay{+new, +old}:
      (List.append(&2, Gc.Spot, Spots.cells(new), Spots.cells(old)), Equal.sym(Spots(), List.append(&2, Gc.Spot, List.append(&2, Gc.Spot, Spots.cells(new), Spots.cells(old)), shown), Show.of(S.Lay{new, old}, shown),
        K.app.assoc(Gc.Spot, Spots.cells(new), Spots.cells(old), shown)))

def show.shown(+y: S.Lay, +shown: Spots(), +a: Nat, +n: Nat, h: Gc.Spots.has(shown, a, n)) -> Gc.Spots.has(Show.of(y, shown), a, n):
  Kp.has.more(shown, Show.of(y, shown), show.more(y, shown), a, n, h)

# the words of a cell are shown when its list is
def Showed(+xs: Gc.Tree, +m: Mem(), +new0: Spots(), +old0: Spots(), +shown: Spots()) -> Type:
  @+new: Spots() -> @+old: Spots() -> Hp.Spots.more(new, new0) -> Hp.Spots.more(old, old0) -> @+a: Nat -> S.Holds.at(xs, m, new, old, shown, Gc.At.list{a}) ->
    S.Holds.at(xs, m, Nil{}, Nil{}, Show.of(S.Lay{new0, old0}, shown), Gc.At.list{a})

def show.cell(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Mem(), +new0: Spots(), +old0: Spots(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, +mn: Hp.Spots.more(new, new0), +mo: Hp.Spots.more(old, old0),
  +bare: S.Yes(S.Tree.is_bare(xs)), c: Points(t, d, xs, m, new, old, shown, w), ih: Showed(xs, m, new0, old0, shown)) -> S.Holds.at(Gc.Tree.cell{t, d, xs}, m, Nil{}, Nil{}, Show.of(S.Lay{new0, old0}, shown), Gc.At.word{w}):
  (+a, (+o, (e, (size, (+some, wh))))) = c
  match wh:
    case Inl{(has, kids)}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : S.Holds.at(Gc.Tree.cell{t, d, xs}, m, Nil{}, Nil{}, Show.of(S.Lay{new0, old0}, shown), Gc.At.word{_})
      cell.out(t, d, xs, m, Nil{}, Nil{}, Show.of(S.Lay{new0, old0}, shown), a, o, (size, (some, Inr{Inr{Inl{(show.new(new0, old0, shown, a, Gc.Tree.count(xs), some, Kp.has.more(new, new0, mn, a, Gc.Tree.count(xs), has)), (bare, ih(new, old, mn, mo, a, kids)))}}})))
    case Inr{Inl{(has, kids)}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : S.Holds.at(Gc.Tree.cell{t, d, xs}, m, Nil{}, Nil{}, Show.of(S.Lay{new0, old0}, shown), Gc.At.word{_})
      cell.out(t, d, xs, m, Nil{}, Nil{}, Show.of(S.Lay{new0, old0}, shown), a, o, (size, (some, Inr{Inr{Inl{(show.old(new0, old0, shown, a, Gc.Tree.count(xs), some, Kp.has.more(old, old0, mo, a, Gc.Tree.count(xs), has)),
        (bare, ih(Nil{}, Gc.Spots.gen(old, a), Kp.more.nil(new0), Kp.more.trans(Gc.Spots.gen(old, a), old, old0, Kp.gen.more(old, a), mo), a, kids)))}}})))
    case Inr{Inr{Inl{(has, (_, kids))}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : S.Holds.at(Gc.Tree.cell{t, d, xs}, m, Nil{}, Nil{}, Show.of(S.Lay{new0, old0}, shown), Gc.At.word{_})
      cell.out(t, d, xs, m, Nil{}, Nil{}, Show.of(S.Lay{new0, old0}, shown), a, o, (size, (some, Inr{Inr{Inl{(show.shown(S.Lay{new0, old0}, shown, a, Gc.Tree.count(xs), has), (bare, ih(Nil{}, Nil{}, Kp.more.nil(new0), Kp.more.nil(old0), a, kids)))}}})))
    case Inr{Inr{Inr{b}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : S.Holds.at(Gc.Tree.cell{t, d, xs}, m, Nil{}, Nil{}, Show.of(S.Lay{new0, old0}, shown), Gc.At.word{_})
      cell.out(t, d, xs, m, Nil{}, Nil{}, Show.of(S.Lay{new0, old0}, shown), a, o, (size, (some, Inr{Inr{Inr{b}}})))

def show.at(x: Gc.Tree, +m: Mem(), +new0: Spots(), +old0: Spots(), +new: Spots(), +old: Spots(), +shown: Spots(), +mn: Hp.Spots.more(new, new0), +mo: Hp.Spots.more(old, old0), +bare: S.Yes(S.Tree.is_bare(x)), p: Gc.At,
  h: S.Holds.at(x, m, new, old, shown, p)) -> S.Holds.at(x, m, Nil{}, Nil{}, Show.of(S.Lay{new0, old0}, shown), p):
  match x p:
    case Gc.Tree.leaf{_} Gc.At.word{_}:
      h
    case Gc.Tree.leaf{_} Gc.At.list{_}:
      match h:
    case Gc.Tree.cell{+t, +d, +xs} Gc.At.word{+w}:
      show.cell(t, d, xs, m, new0, old0, new, old, shown, w, mn, mo, bare, points(t, d, xs, m, new, old, shown, w, h),
        +new1 => +old1 => mn1 => mo1 => +a => h0 => show.at(xs, m, new0, old0, new1, old1, shown, mn1, mo1, bare, Gc.At.list{a}, h0))
    case Gc.Tree.cell{_, _, _} Gc.At.list{_}:
      match h:
    case Gc.Tree.nil{} Gc.At.word{_}:
      match h:
    case Gc.Tree.nil{} Gc.At.list{_}:
      Unit{}
    case Gc.Tree.con{_, _} Gc.At.word{_}:
      match h:
    case Gc.Tree.con{+z, +xs} Gc.At.list{+a}:
      (hz, ht) = h
      (show.at(z, m, new0, old0, new, old, shown, mn, mo, K.and.l(S.Tree.is_bare(z), S.Tree.is_bare(xs), bare), Gc.At.word{Nt.Mem.get(m, a)}, hz),
        show.at(xs, m, new0, old0, new, old, shown, mn, mo, K.and.r(S.Tree.is_bare(z), S.Tree.is_bare(xs), bare), Gc.At.list{1n+a}, ht))

def pure.bare(x: Gc.Tree, h: Ak.Pure(x)) -> S.Yes(S.Tree.is_bare(x)):
  match x:
    case Gc.Tree.leaf{+w}:
      not.eq(Gc.Wd.is_arr(w), h)
    case Gc.Tree.nil{}:
      {==}
    case Gc.Tree.cell{_, _, xs}:
      pure.bare(xs, h)
    case Gc.Tree.con{+y, +rest}:
      (a, b) = h
      K.and.i(S.Tree.is_bare(y), S.Tree.is_bare(rest), pure.bare(y, a), pure.bare(rest, b))

# LAW: with no array, all that a word of the lane holds can be shown where it is. The trees of values, frames and calls are pure
# (../../../../Compiler/Select/proofs/rel_pure.bend)
def show(+m: Mem(), y: S.Lay, +shown: Spots(), +z: Gc.Tree, +w: Nt.Wd, none: Flat.none(m), pure: Ak.Pure(z), h: S.Holds(m, y, shown, z, w)) -> S.Holds(m, S.Lay{Nil{}, Nil{}}, Show.of(y, shown), z, w):
  match y:
    case S.Lay{+new, +old}:
      Inl{show.at(z, m, new, old, new, old, shown, Kp.more.refl(new), Kp.more.refl(old), pure.bare(z, pure), Gc.At.word{w}, plain(m, S.Lay{new, old}, shown, z, w, none, h))}
