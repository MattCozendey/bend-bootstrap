# roles: the fields of a value of a block go on the stack
# =======================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ./block_spec.bend as S
import ./block_items.bend as I
import ./block_row.bend as R
import ./block_mean.bend as Me
import ./block_sense.bend as Se
import ./block_put.bend as Pu
import ./block_state.bend as T
import ./block_one.bend as On
import ./block_run.bend as Ru
import ./block_count.bend as Co

def Tr(+x: Fl.Val) -> Gc.Tree:
  Gc.Tree.cell{Se.Shape(x), Se.Dat(x), Se.Trees(Se.Flds(x))}

# Loads
# -----

def Is.frame(t: Nt.Cell) -> Bool:
  match t:
    case Nt.Cell.frame{}: True{}
    case _: False{}

def shape.no(x: Fl.Val) -> {Is.frame(Se.Shape(x)) == False{} : Bool}:
  match x:
    case Fl.Val.lab{_}: {==}
    case Fl.Val.rfl{}: {==}
    case Fl.Val.opq{}: {==}
    case Fl.Val.tup{_, _, _}: {==}
    case Fl.Val.ctor{_, _}: {==}
    case Fl.Val.nat{_}: {==}
    case Fl.Val.u32{_}: {==}
    case Fl.Val.word{_, _}: {==}
    case Fl.Val.odd{_}: {==}
    case Fl.Val.fun{_, _}: {==}
    case Fl.Val.exp{_, _}: {==}
    case Fl.Val.nil{}: {==}
    case Fl.Val.con{_, _}: {==}

def frame.no(-d: Data, +x: Fl.Val, h: {Se.Shape(x) == Nt.Cell.frame{} : Nt.Cell}) -> d:
  K.ff(d, Equal.trans(Bool, False{}, Is.frame(Se.Shape(x)), True{}, Equal.sym(Bool, Is.frame(Se.Shape(x)), False{}, shape.no(x)), Equal.cong(Nt.Cell, Bool, t => Is.frame(t), Se.Shape(x), Nt.Cell.frame{}, h)))

# w is a cell when it is a pointer
def solid.of(+c: T.Ctx, +m: I.Mem(), +x: Fl.Val, +w: Nt.Wd, +ptr: {I.Wd.is_ptr(w) == True{} : Bool}, h: Gc.Alt(Ah.Flat(Tr(x), m, w), Ah.Cell(Se.Shape(x), Se.Dat(x), Se.Trees(Se.Flds(x)), m, T.C.new(c), T.C.old(c), w))) -> Ah.Cell(Se.Shape(x), Se.Dat(x), Se.Trees(Se.Flds(x)), m, T.C.new(c), T.C.old(c), w):
  match h:
    case Inl{Tuple{_, Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{+e, _}}}}}}}:
      K.ff(Ah.Cell(Se.Shape(x), Se.Dat(x), Se.Trees(Se.Flds(x)), m, T.C.new(c), T.C.old(c), w), (%e : {I.Wd.is_ptr(_) == True{} : Bool}; ptr))
    case Inr{k}: k

def solid(+c: T.Ctx, +m: I.Mem(), +x: Fl.Val, +w: Nt.Wd, +ptr: {I.Wd.is_ptr(w) == True{} : Bool}, h: Ah.Holds(Tr(x), m, T.C.new(c), T.C.old(c), w)) -> Ah.Cell(Se.Shape(x), Se.Dat(x), Se.Trees(Se.Flds(x)), m, T.C.new(c), T.C.old(c), w):
  solid.of(c, m, x, w, ptr, Ah.open(Se.Shape(x), Se.Dat(x), Se.Trees(Se.Flds(x)), m, T.C.new(c), T.C.old(c), w, h))

def loaded.of(+c: T.Ctx, +m: I.Mem(), +x: Fl.Val, +f: Fl.Val, -l: Maybe<&2, Nt.Wd>, h: Ah.Loaded(l, Se.Shape(x), Re.Tree.of(f), m, T.C.new(c), T.C.old(c))) -> Hp.Ex(Nt.Wd, w => Gc.And({l == Some{w} : Maybe<&2, Nt.Wd>}, Ah.Holds(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), w))):
  match h:
    case Tuple{+w, Tuple{e, Inl{k}}}: (w, (e, k))
    case Tuple{+w, Tuple{_, Inr{Tuple{no, _}}}}: frame.no(Hp.Ex(Nt.Wd, w1 => Gc.And({l == Some{w1} : Maybe<&2, Nt.Wd>}, Ah.Holds(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), w1))), x, no)

# the word j of the cell of x holds its field j
def loaded(+c: T.Ctx, +m: I.Mem(), +x: Fl.Val, +p: Nat, +o: Bool, +j: Nat, +f: Fl.Val, h: Ah.Holds(Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}), +at: {Hp.Tree.at(Se.Trees(Se.Flds(x)), j) == Some{Re.Tree.of(f)} : Maybe<&2, Gc.Tree>}) ->
  Hp.Ex(Nt.Wd, w => Gc.And({Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, j) == Some{w} : Maybe<&2, Nt.Wd>}, Ah.Holds(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), w))):
  loaded.of(c, m, x, f, Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, j), Ah.load(T.C.y(c), T.C.fit(c), T.C.l(c), T.C.max(c), m, T.C.r(c), T.C.g(c), T.C.new(c), T.C.old(c), T.C.live(c), Se.Shape(x), Se.Dat(x), Se.Trees(Se.Flds(x)), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, solid(c, m, x, Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, {==}, h), j, Re.Tree.of(f), at))

def wd.or(m: Maybe<&2, Nt.Wd>) -> Nt.Wd:
  Maybe.default(&2, Nt.Wd, m, Nt.Wd.none{})

def some.eq(+a: Nt.Wd, +d: Nt.Wd, -l: Maybe<&2, Nt.Wd>, h: {l == Some{a} : Maybe<&2, Nt.Wd>}, g: {l == Some{d} : Maybe<&2, Nt.Wd>}) -> {a == d : Nt.Wd}:
  Equal.trans(Nt.Wd, a, wd.or(l), d, Equal.sym(Nt.Wd, wd.or(l), a, Equal.cong(Maybe<&2, Nt.Wd>, Nt.Wd, x => wd.or(x), l, Some{a}, h)), Equal.cong(Maybe<&2, Nt.Wd>, Nt.Wd, x => wd.or(x), l, Some{d}, g))

def sure.of(+c: T.Ctx, +m: I.Mem(), +x: Fl.Val, +f: Fl.Val, +w: Nt.Wd, -l: Maybe<&2, Nt.Wd>, +e: {l == Some{w} : Maybe<&2, Nt.Wd>},
  h: Hp.Ex(Nt.Wd, w1 => Gc.And({l == Some{w1} : Maybe<&2, Nt.Wd>}, Gc.Alt(Gc.Holds(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), w1), Gc.And({Se.Shape(x) == Nt.Cell.frame{} : Nt.Cell}, {Re.Tree.of(f) == Gc.Tree.leaf{w1} : Gc.Tree}))))) -> Gc.Holds(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), w):
  match h:
    case Tuple{+w1, Tuple{e1, Inl{k}}}: (%some.eq(w1, w, l, e1, e) : Gc.Holds(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), _); k)
    case Tuple{_, Tuple{_, Inr{Tuple{no, _}}}}: frame.no(Gc.Holds(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), w), x, no)

# the same without flat arrays
def sure(+c: T.Ctx, +m: I.Mem(), +x: Fl.Val, +p: Nat, +o: Bool, +j: Nat, +f: Fl.Val, +w: Nt.Wd, +e: {Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, j) == Some{w} : Maybe<&2, Nt.Wd>}, +at: {Hp.Tree.at(Se.Trees(Se.Flds(x)), j) == Some{Re.Tree.of(f)} : Maybe<&2, Gc.Tree>},
  +h: Gc.Holds(Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o})) -> Gc.Holds(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), w):
  sure.of(c, m, x, f, w, Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, j), e,
    Ah.ex.of(Nt.Wd, w1 => Gc.And({Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, j) == Some{w1} : Maybe<&2, Nt.Wd>}, Gc.Alt(Gc.Holds(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), w1), Gc.And({Se.Shape(x) == Nt.Cell.frame{} : Nt.Cell}, {Re.Tree.of(f) == Gc.Tree.leaf{w1} : Gc.Tree}))),
      Hp.load(T.C.y(c), T.C.fit(c), T.C.l(c), T.C.max(c), m, T.C.r(c), T.C.g(c), T.C.new(c), T.C.old(c), T.C.live(c), Se.Shape(x), Se.Dat(x), Se.Trees(Se.Flds(x)), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, h, j, Re.Tree.of(f), at)))

def lt.le(a: Nat, d: Nat, h: {Nat.is_lt(a, d) == True{} : Bool}) -> Gc.Le(1n+a, d):
  match a d h:
    case 0n 0n e: K.ff(Gc.Le(1n, 0n), e)
    case 0n 1n+(+q) _: K.le.of_zero(q)
    case 1n+(+p) 0n e: K.ff(Gc.Le(2n+p, 0n), e)
    case 1n+p 1n+q e: lt.le(p, q, e)

def has.of(b: Bool, +m: I.Mem(), +a: Nat, +w: Nt.Wd, h: {Nt.Mem.load.if(b, m, a) == Some{w} : Maybe<&2, Nt.Wd>}) -> {b == True{} : Bool}:
  match b h:
    case True{} _: {==}
    case False{} e: K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)

def has(+c: T.Ctx, +m: I.Mem(), +a: Nat, +w: Nt.Wd, h: {Nt.Mem.load.if(Nt.Mem.has(a, Hp.Eng.pages(T.C.g(c))), m, a) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Mem.has(a, Hp.Eng.pages(T.C.g(c))) == True{} : Bool}:
  has.of(Nt.Mem.has(a, Hp.Eng.pages(T.C.g(c))), m, a, w, h)

def bound(+c: T.Ctx, +m: I.Mem(), +a: Nat, +w: Nt.Wd, h: {Nt.Mem.load.if(Nt.Mem.has(a, Hp.Eng.pages(T.C.g(c))), m, a) == Some{w} : Maybe<&2, Nt.Wd>}) -> Gc.Le(1n+a, T.C.end(c)):
  %Equal.sym(Nat, T.C.end(c), Nat.mul(Hp.Eng.pages(T.C.g(c)), Nt.Page.words()), T.pages.is(c)) : Gc.Le(1n+a, _)
  lt.le(a, Nat.mul(Hp.Eng.pages(T.C.g(c)), Nt.Page.words()), has(c, m, a, w, h))

# Stores
# ------

def Keep(+c: T.Ctx, +m: I.Mem(), +n: I.Mem()) -> Data:
  Ah.Keeps(m, T.C.new(c), T.C.old(c), n, T.C.new(c), T.C.old(c))

def row.keep(+c: T.Ctx, +cs: B.Cells(), +m: I.Mem(), +p: Nat, +w: Nt.Wd, +lk: Gc.Le(R.len(cs), T.C.k(c)), +zp: Gc.Le(T.C.z(c), p), +h: By.words(R.Row(cs), m, T.C.a(c))) -> By.words(R.Row(cs), Nt.Wds.set(m, p, w), T.C.a(c)):
  +n = Nt.Byte.words(By.len(R.Row(cs)))
  +e = {Equal.trans(Nat, n, Nt.Byte.words(Pu.At(R.len(cs), 0n)), R.len(cs), Equal.cong(Nat, Nat, i => Nt.Byte.words(i), By.len(R.Row(cs)), Pu.At(R.len(cs), 0n), T.row.at(cs)), T.words.at(R.len(cs))) : {n == R.len(cs) : Nat}}
  +le = {(%Equal.sym(Nat, n, R.len(cs), e) : Gc.Le(Nat.add(_, T.C.a(c)), p); K.le.trans(Nat.add(R.len(cs), T.C.a(c)), T.C.z(c), p, K.le.trans(Nat.add(R.len(cs), T.C.a(c)), Nat.add(T.C.k(c), T.C.a(c)), T.C.z(c), L.le.right(R.len(cs), T.C.k(c), T.C.a(c), lk), T.C.low(c)), zp)) : Gc.Le(Nat.add(n, T.C.a(c)), p)}
  Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n, Nt.Wds.set(m, p, w), T.C.a(c)), Hp.Mem.words(n, m, T.C.a(c)), Nt.Bytes.words(R.Row(cs)), M.words.low(n, m, p, w, T.C.a(c), le), h)

def store.of(+c: T.Ctx, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: I.Mem(), +row: By.words(R.Row(cs), n, T.C.a(c)), +pl: Me.Plain(cs), +k: Keep(c, m, n),
  h: Gc.And(I.At(js, T.C.u(c), T.C.ks(c), n, T.C.new(c), T.C.old(c), T.C.z(c)), Gc.And(S.Same.below(T.C.a(c), T.C.m0(c), n), Ah.Keeps(T.C.m0(c), T.C.new(c), T.C.old(c), n, T.C.new(c), T.C.old(c))))) -> Gc.And(T.Inv(c, js, cs, n), Keep(c, m, n)):
  (at, (same, keeps)) = h
  ((at, (row, (pl, (same, keeps)))), k)

# FACT: a store past the items
def store(+c: T.Ctx, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +p: Nat, +w: Nt.Wd, +lk: Gc.Le(R.len(cs), T.C.k(c)), +lo: Gc.Le(I.Top(js, T.C.z(c)), p), +up: Gc.Le(1n+p, T.C.hi(c)), h: T.Inv(c, js, cs, m)) ->
  Gc.And(T.Inv(c, js, cs, Nt.Wds.set(m, p, w)), Keep(c, m, Nt.Wds.set(m, p, w))):
  (+at, (+row, (+pl, (+same, +keeps)))) = h
  +zp = {K.le.trans(T.C.z(c), I.Top(js, T.C.z(c)), p, On.zt(c, js), lo) : Gc.Le(T.C.z(c), p)}
  +ap = {K.le.trans(T.C.a(c), T.C.z(c), p, T.a.z(c), zp) : Gc.Le(T.C.a(c), p)}
  store.of(c, js, cs, m, Nt.Wds.set(m, p, w), row.keep(c, cs, m, p, w, lk, zp, row), pl, I.write.keeps(m, p, w, T.C.a(c), T.C.hi(c), T.C.new(c), T.C.old(c), T.C.end(c), T.C.free(c), ap, up),
    T.inv.write(c, js, m, p, w, ap, up, Inr{lo}, at, same, keeps))

def Two(+m: I.Mem(), +s: Nat, +w: Nt.Wd) -> I.Mem():
  Nt.Wds.set(Nt.Wds.set(m, s, w), 1n+s, Nt.Wd.num{0n})

def next.ne(+s: Nat) -> {Nat.is_eq(1n+s, s) == False{} : Bool}:
  I.more.ne(1n+s, s, K.le.refl(1n+s))

def two.low(+m: I.Mem(), +s: Nat, +w: Nt.Wd) -> {Nt.Mem.get(Two(m, s, w), s) == w : Nt.Wd}:
  Equal.trans(Nt.Wd, Nt.Mem.get(Two(m, s, w), s), Nt.Mem.get(Nt.Wds.set(m, s, w), s), w, M.get.other(Nt.Wds.set(m, s, w), 1n+s, s, Nt.Wd.num{0n}, next.ne(s)), M.get.same(m, s, w))

def keeps.two(+c: T.Ctx, +m: I.Mem(), +n: I.Mem(), +o: I.Mem(), +h: Keep(c, m, n), +g: Keep(c, n, o)) -> Keep(c, m, o):
  Ah.keeps.trans(m, T.C.new(c), T.C.old(c), n, T.C.new(c), T.C.old(c), o, T.C.new(c), T.C.old(c), h, g)

def cond.keep(u: Bool, +x: Gc.Tree, -a: Data, +c: T.Ctx, +m: I.Mem(), +n: I.Mem(), +w: Nt.Wd, k: Keep(c, m, n), h: I.Cond(u, Gc.And(a, Gc.Holds(x, m, T.C.new(c), T.C.old(c), w)))) -> I.Cond(u, Gc.And(a, Gc.Holds(x, n, T.C.new(c), T.C.old(c), w))):
  match u k h:
    case True{} Tuple{+k1, _} Tuple{a1, +b1}: (a1, Hp.keep(x, m, T.C.new(c), T.C.old(c), n, T.C.new(c), T.C.old(c), k1, w, b1))
    case False{} _ _: Unit{}

def FNew(+f: Fl.Val) -> I.It:
  I.It.new{S.Entry.val{f}}

def push.end(+c: T.Ctx, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +f: Fl.Val, +w: Nt.Wd, +good: Se.Good(f), +hold: Ah.Holds(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), w), +go: I.Cond(T.C.u(c), Gc.And({S.Val.goes(f, T.C.ks(c)) == True{} : Bool}, Gc.Holds(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), w))),
  +k1: Keep(c, m, Nt.Wds.set(m, I.Top(js, T.C.z(c)), w)), h: Gc.And(T.Inv(c, js, cs, Two(m, I.Top(js, T.C.z(c)), w)), Keep(c, Nt.Wds.set(m, I.Top(js, T.C.z(c)), w), Two(m, I.Top(js, T.C.z(c)), w)))) ->
  Gc.And(T.Inv(c, Con{FNew(f), js}, cs, Two(m, I.Top(js, T.C.z(c)), w)), Keep(c, m, Two(m, I.Top(js, T.C.z(c)), w))):
  (((+at, +more)), +k2) = h
  +s = I.Top(js, T.C.z(c))
  +n = Two(m, s, w)
  +k = {keeps.two(c, m, Nt.Wds.set(m, s, w), n, k1, k2) : Keep(c, m, n)}
  +e = {Equal.sym(Nt.Wd, Nt.Mem.get(n, s), w, two.low(m, s, w)) : {w == Nt.Mem.get(n, s) : Nt.Wd}}
  ((((((good, (%e : Ah.Holds(Re.Tree.of(f), n, T.C.new(c), T.C.old(c), _); Ah.keep(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), n, T.C.new(c), T.C.old(c), k, w, hold))), M.get.same(Nt.Wds.set(m, s, w), 1n+s, Nt.Wd.num{0n})),
    (%e : I.Cond(T.C.u(c), Gc.And({S.Val.goes(f, T.C.ks(c)) == True{} : Bool}, Gc.Holds(Re.Tree.of(f), n, T.C.new(c), T.C.old(c), _))); cond.keep(T.C.u(c), Re.Tree.of(f), {S.Val.goes(f, T.C.ks(c)) == True{} : Bool}, c, m, n, w, k, go))), at), more), k)

def push.mid(+c: T.Ctx, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +f: Fl.Val, +w: Nt.Wd, +good: Se.Good(f), +hold: Ah.Holds(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), w), +go: I.Cond(T.C.u(c), Gc.And({S.Val.goes(f, T.C.ks(c)) == True{} : Bool}, Gc.Holds(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), w))),
  +lk: Gc.Le(R.len(cs), T.C.k(c)), +up: Gc.Le(2n+I.Top(js, T.C.z(c)), T.C.hi(c)), h: Gc.And(T.Inv(c, js, cs, Nt.Wds.set(m, I.Top(js, T.C.z(c)), w)), Keep(c, m, Nt.Wds.set(m, I.Top(js, T.C.z(c)), w)))) ->
  Gc.And(T.Inv(c, Con{FNew(f), js}, cs, Two(m, I.Top(js, T.C.z(c)), w)), Keep(c, m, Two(m, I.Top(js, T.C.z(c)), w))):
  (inv, k) = h
  push.end(c, js, cs, m, f, w, good, hold, go, k, store(c, js, cs, Nt.Wds.set(m, I.Top(js, T.C.z(c)), w), 1n+I.Top(js, T.C.z(c)), Nt.Wd.num{0n}, lk, L.le.up(1n, I.Top(js, T.C.z(c))), up, inv))

# FACT: a value more on the stack
def push.at(+c: T.Ctx, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +f: Fl.Val, +w: Nt.Wd, +good: Se.Good(f), +hold: Ah.Holds(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), w), +go: I.Cond(T.C.u(c), Gc.And({S.Val.goes(f, T.C.ks(c)) == True{} : Bool}, Gc.Holds(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), w))),
  +lk: Gc.Le(R.len(cs), T.C.k(c)), +up: Gc.Le(2n+I.Top(js, T.C.z(c)), T.C.hi(c)), h: T.Inv(c, js, cs, m)) -> Gc.And(T.Inv(c, Con{FNew(f), js}, cs, Two(m, I.Top(js, T.C.z(c)), w)), Keep(c, m, Two(m, I.Top(js, T.C.z(c)), w))):
  +s = I.Top(js, T.C.z(c))
  push.mid(c, js, cs, m, f, w, good, hold, go, lk, up, store(c, js, cs, m, s, w, lk, K.le.refl(s), K.le.trans(1n+s, 2n+s, T.C.hi(c), L.le.up(1n, 1n+s), up), h))

# The loop
# --------

def flds.good(+x: Fl.Val, +good: Se.Good(x), +cell: Se.Is.cell(x)) -> Se.Goods(Se.Flds(x)):
  Se.flds.good(x, good, cell)

def loop.go(+c: T.Ctx, +x: Fl.Val, +good: Se.Good(x), +cell: Se.Is.cell(x), +p: Nat, +o: Bool, +js: I.Its(), +cs: B.Cells(), +n: Nat, +q: Nat, +lk: Gc.Le(R.len(cs), T.C.k(c)), +hi: Gc.Le(I.Top(Co.News(Co.Drop(0n, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), T.C.hi(c)), +j: Nat, +m: I.Mem(), +inv: T.Inv(c, Co.News(Co.Drop(1n+j, Se.Flds(x)), Con{I.It.old{x}, js}), cs, m), +hold: Ah.Holds(Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}), +go: I.Cond(T.C.u(c), Gc.And(Co.Goes(Se.Flds(x), T.C.ks(c)), Gc.Holds(Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}))), ih: @+n1: I.Mem() -> @+inv1: T.Inv(c, Co.News(Co.Drop(j, Se.Flds(x)), Con{I.It.old{x}, js}), cs, n1) -> @+hold1: Ah.Holds(Tr(x), n1, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}) -> @+go1: I.Cond(T.C.u(c), Gc.And(Co.Goes(Se.Flds(x), T.C.ks(c)), Gc.Holds(Tr(x), n1, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}))) -> T.Res(c, Ru.Push(c, Nat.add(1n+j, q), R.len(cs), I.Top(Co.News(Co.Drop(j, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), n, p, j, n1)), +f: Fl.Val, +w: Nt.Wd,
  +dr: {Co.Drop(j, Se.Flds(x)) == Con{f, Co.Drop(1n+j, Se.Flds(x))} : Co.Vals()}, +up: Gc.Le(2n+I.Top(Co.News(Co.Drop(1n+j, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), T.C.hi(c)), +e: {Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, j) == Some{w} : Maybe<&2, Nt.Wd>},
  h: Gc.And(T.Inv(c, Con{FNew(f), Co.News(Co.Drop(1n+j, Se.Flds(x)), Con{I.It.old{x}, js})}, cs, Two(m, I.Top(Co.News(Co.Drop(1n+j, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), w)), Keep(c, m, Two(m, I.Top(Co.News(Co.Drop(1n+j, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), w)))) -> T.Res(c, Ru.Push(c, Nat.add(2n+j, q), R.len(cs), I.Top(Co.News(Co.Drop(1n+j, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), n, p, 1n+j, m)):
  (+inv1, +k) = h
  +s = I.Top(Co.News(Co.Drop(1n+j, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c))
  T.res.move(c, Ru.Push(c, Nat.add(2n+j, q), R.len(cs), s, n, p, 1n+j, m), Ru.Push(c, Nat.add(1n+j, q), R.len(cs), 2n+s, n, p, j, Two(m, s, w)),
    Ru.push.one(c, Nat.add(1n+j, q), R.len(cs), s, n, p, j, m, w, On.zt(c, Co.News(Co.Drop(1n+j, Se.Flds(x)), Con{I.It.old{x}, js})), K.le.trans(2n+s, T.C.hi(c), T.C.end(c), up, T.hi.end(c)), bound(c, m, Nat.add(j, p), w, e), e),
    (%dr : T.Res(c, Ru.Push(c, Nat.add(1n+j, q), R.len(cs), I.Top(Co.News(_, Con{I.It.old{x}, js}), T.C.z(c)), n, p, j, Two(m, s, w)));
      ih(Two(m, s, w), (%Equal.sym(Co.Vals(), Co.Drop(j, Se.Flds(x)), Con{f, Co.Drop(1n+j, Se.Flds(x))}, dr) : T.Inv(c, Co.News(_, Con{I.It.old{x}, js}), cs, Two(m, s, w)); inv1),
        Ah.keep(Tr(x), m, T.C.new(c), T.C.old(c), Two(m, s, w), T.C.new(c), T.C.old(c), k, Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, hold), cond.keep(T.C.u(c), Tr(x), Co.Goes(Se.Flds(x), T.C.ks(c)), c, m, Two(m, s, w), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, k, go))))

def go.field(u: Bool, +c: T.Ctx, +m: I.Mem(), +x: Fl.Val, +p: Nat, +o: Bool, +j: Nat, +f: Fl.Val, +w: Nt.Wd, +e: {Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, j) == Some{w} : Maybe<&2, Nt.Wd>}, +at: {Hp.Tree.at(Se.Trees(Se.Flds(x)), j) == Some{Re.Tree.of(f)} : Maybe<&2, Gc.Tree>},
  g: I.Cond(u, {S.Val.goes(f, T.C.ks(c)) == True{} : Bool}), h: I.Cond(u, Gc.And(Co.Goes(Se.Flds(x), T.C.ks(c)), Gc.Holds(Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o})))) -> I.Cond(u, Gc.And({S.Val.goes(f, T.C.ks(c)) == True{} : Bool}, Gc.Holds(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), w))):
  match u g h:
    case True{} g1 Tuple{_, +k}: (g1, sure(c, m, x, p, o, j, f, w, e, at, k))
    case False{} _ _: Unit{}

def loop.load(+c: T.Ctx, +x: Fl.Val, +good: Se.Good(x), +cell: Se.Is.cell(x), +p: Nat, +o: Bool, +js: I.Its(), +cs: B.Cells(), +n: Nat, +q: Nat, +lk: Gc.Le(R.len(cs), T.C.k(c)), +hi: Gc.Le(I.Top(Co.News(Co.Drop(0n, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), T.C.hi(c)), +j: Nat, +m: I.Mem(), +inv: T.Inv(c, Co.News(Co.Drop(1n+j, Se.Flds(x)), Con{I.It.old{x}, js}), cs, m), +hold: Ah.Holds(Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}), +go: I.Cond(T.C.u(c), Gc.And(Co.Goes(Se.Flds(x), T.C.ks(c)), Gc.Holds(Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}))), ih: @+n1: I.Mem() -> @+inv1: T.Inv(c, Co.News(Co.Drop(j, Se.Flds(x)), Con{I.It.old{x}, js}), cs, n1) -> @+hold1: Ah.Holds(Tr(x), n1, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}) -> @+go1: I.Cond(T.C.u(c), Gc.And(Co.Goes(Se.Flds(x), T.C.ks(c)), Gc.Holds(Tr(x), n1, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}))) -> T.Res(c, Ru.Push(c, Nat.add(1n+j, q), R.len(cs), I.Top(Co.News(Co.Drop(j, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), n, p, j, n1)), +f: Fl.Val, +fi: Co.Field(Se.Flds(x), j, T.C.u(c), T.C.ks(c), f),
  h: Hp.Ex(Nt.Wd, w => Gc.And({Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, j) == Some{w} : Maybe<&2, Nt.Wd>}, Ah.Holds(Re.Tree.of(f), m, T.C.new(c), T.C.old(c), w)))) -> T.Res(c, Ru.Push(c, Nat.add(2n+j, q), R.len(cs), I.Top(Co.News(Co.Drop(1n+j, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), n, p, 1n+j, m)):
  match fi h:
    case Tuple{+dr, Tuple{+at, Tuple{+gf, +cf}}} Tuple{+w, Tuple{+e, +hw}}:
      +up = {(%dr : Gc.Le(I.Top(Co.News(_, Con{I.It.old{x}, js}), T.C.z(c)), T.C.hi(c)); K.le.trans(I.Top(Co.News(Co.Drop(j, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), I.Top(Co.News(Co.Drop(0n, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), T.C.hi(c),
        L.le.right(Nat.double(I.Cnt(Co.News(Co.Drop(j, Se.Flds(x)), Con{I.It.old{x}, js}))), Nat.double(I.Cnt(Co.News(Co.Drop(0n, Se.Flds(x)), Con{I.It.old{x}, js}))), T.C.z(c), Ft.le.double(I.Cnt(Co.News(Co.Drop(j, Se.Flds(x)), Con{I.It.old{x}, js})), I.Cnt(Co.News(Co.Drop(0n, Se.Flds(x)), Con{I.It.old{x}, js})), Co.cnt.drop(Se.Flds(x), j, Con{I.It.old{x}, js}))), hi)) : Gc.Le(2n+I.Top(Co.News(Co.Drop(1n+j, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), T.C.hi(c))}
      loop.go(c, x, good, cell, p, o, js, cs, n, q, lk, hi, j, m, inv, hold, go, ih, f, w, dr, up, e, push.at(c, Co.News(Co.Drop(1n+j, Se.Flds(x)), Con{I.It.old{x}, js}), cs, m, f, w, gf, hw, go.field(T.C.u(c), c, m, x, p, o, j, f, w, e, at, cf, go), lk, up, inv))

def loop.field(+c: T.Ctx, +x: Fl.Val, +good: Se.Good(x), +cell: Se.Is.cell(x), +p: Nat, +o: Bool, +js: I.Its(), +cs: B.Cells(), +n: Nat, +q: Nat, +lk: Gc.Le(R.len(cs), T.C.k(c)), +hi: Gc.Le(I.Top(Co.News(Co.Drop(0n, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), T.C.hi(c)), +j: Nat, +m: I.Mem(), +inv: T.Inv(c, Co.News(Co.Drop(1n+j, Se.Flds(x)), Con{I.It.old{x}, js}), cs, m), +hold: Ah.Holds(Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}), +go: I.Cond(T.C.u(c), Gc.And(Co.Goes(Se.Flds(x), T.C.ks(c)), Gc.Holds(Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}))), ih: @+n1: I.Mem() -> @+inv1: T.Inv(c, Co.News(Co.Drop(j, Se.Flds(x)), Con{I.It.old{x}, js}), cs, n1) -> @+hold1: Ah.Holds(Tr(x), n1, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}) -> @+go1: I.Cond(T.C.u(c), Gc.And(Co.Goes(Se.Flds(x), T.C.ks(c)), Gc.Holds(Tr(x), n1, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}))) -> T.Res(c, Ru.Push(c, Nat.add(1n+j, q), R.len(cs), I.Top(Co.News(Co.Drop(j, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), n, p, j, n1)), h: Hp.Ex(Fl.Val, f => Co.Field(Se.Flds(x), j, T.C.u(c), T.C.ks(c), f))) -> T.Res(c, Ru.Push(c, Nat.add(2n+j, q), R.len(cs), I.Top(Co.News(Co.Drop(1n+j, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), n, p, 1n+j, m)):
  match h:
    case Tuple{+f, Tuple{+dr, Tuple{+at, +more}}}:
      loop.load(c, x, good, cell, p, o, js, cs, n, q, lk, hi, j, m, inv, hold, go, ih, f, (dr, (at, more)), loaded(c, m, x, p, o, j, f, hold, at))

# FACT: the fields go on the stack, and the run goes on
def loop(i: Nat, +c: T.Ctx, +x: Fl.Val, +good: Se.Good(x), +cell: Se.Is.cell(x), +p: Nat, +o: Bool, +js: I.Its(), +cs: B.Cells(), +n: Nat, +q: Nat, +lk: Gc.Le(R.len(cs), T.C.k(c)), +hi: Gc.Le(I.Top(Co.News(Co.Drop(0n, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), T.C.hi(c)), +pp: Nat, +qp: Gc.Le(q, pp), +num: T.Num(c, q, Co.News(Co.Drop(0n, Se.Flds(x)), Con{I.It.old{x}, js}), R.len(cs), n), +mean: T.Mn(c, Co.News(Co.Drop(0n, Se.Flds(x)), Con{I.It.old{x}, js}), cs), +li: Gc.Le(i, Se.Len(Se.Flds(x))), +m: I.Mem(), +inv: T.Inv(c, Co.News(Co.Drop(i, Se.Flds(x)), Con{I.It.old{x}, js}), cs, m), +hold: Ah.Holds(Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}), +go: I.Cond(T.C.u(c), Gc.And(Co.Goes(Se.Flds(x), T.C.ks(c)), Gc.Holds(Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}))), next: T.Next(c, pp)) -> T.Res(c, Ru.Push(c, Nat.add(1n+i, q), R.len(cs), I.Top(Co.News(Co.Drop(i, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), n, p, i, m)):
  match i li inv:
    case 0n _ +inv0:
      T.res.move(c, Ru.Push(c, 1n+q, R.len(cs), I.Top(Co.News(Co.Drop(0n, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), n, p, 0n, m), T.Run(c, q, Co.News(Co.Drop(0n, Se.Flds(x)), Con{I.It.old{x}, js}), R.len(cs), m, n), Ru.push.end(c, q, R.len(cs), I.Top(Co.News(Co.Drop(0n, Se.Flds(x)), Con{I.It.old{x}, js}), T.C.z(c)), n, p, m),
        next(q, qp, Co.News(Co.Drop(0n, Se.Flds(x)), Con{I.It.old{x}, js}), cs, m, n, (inv0, (num, mean))))
    case 1n+(+j) +lj +inv1:
      loop.field(c, x, good, cell, p, o, js, cs, n, q, lk, hi, j, m, inv1, hold, go, +n1 => +i1 => +h1 => +g1 => loop(j, c, x, good, cell, p, o, js, cs, n, q, lk, hi, pp, qp, num, mean, K.le.trans(j, 1n+j, Se.Len(Se.Flds(x)), L.le.up(1n, j), lj), n1, i1, h1, g1, next),
        Co.field.at(Se.Flds(x), j, T.C.u(c), T.C.ks(c), lj, flds.good(x, good, cell), Co.cond.fst(T.C.u(c), Co.Goes(Se.Flds(x), T.C.ks(c)), Gc.Holds(Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}), go)))
