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
