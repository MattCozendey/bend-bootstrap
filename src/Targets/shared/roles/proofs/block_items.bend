# roles: the stack of the code that writes a block
# =================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../names.bend as Nm
import ./block_spec.bend as S

def Mem() -> Data:
  List<&2, Nt.Wd>

# Items
# -----

type It is Data:
  # to be written
  It.new{e: S.Entry}
  # its fields are written, and its own word is next
  It.old{x: Fl.Val}

def Its() -> Data:
  List<&2, It>

def Cnt(js: Its()) -> Nat:
  List.length(&2, It, js)

# where the stack ends that starts at z
def Top(+js: Its(), +z: Nat) -> Nat:
  Nat.add(Nat.double(Cnt(js)), z)

# x has a cell
def Val.is_cell(x: Fl.Val) -> Bool:
  match x:
    case Fl.Val.tup{_, _, _}:
      True{}
    case Fl.Val.ctor{_, Fl.Val.con{_, _}}:
      True{}
    case Fl.Val.con{_, Fl.Val.nil{}}:
      False{}
    case Fl.Val.con{_, _}:
      True{}
    case _:
      False{}

def Key.is(x: Fl.Val, +ks: List<&2, Nm.Name()>) -> Bool:
  match x:
    case Fl.Val.ctor{+k, _}:
      S.Names.has(ks, k)
    case _:
      True{}

# w is a cell, and no flat array
def Wd.is_ptr(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      True{}
    case _:
      False{}

def It.at(it: It, +m: Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, +f: Nt.Wd) -> Data:
  match it:
    case It.new{+e}:
      S.Entry.at(e, m, new, old, w, f)
    case It.old{+x}:
      Gc.And(Gc.And({Re.Val.is_good(x, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(x), m, new, old, w)), Gc.And(Gc.And({Val.is_cell(x) == True{} : Bool}, {Wd.is_ptr(w) == True{} : Bool}), {f == Nt.Wd.num{1n} : Nt.Wd}))

# the item can go over
def It.go(it: It, +ks: List<&2, Nm.Name()>, +m: Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd) -> Data:
  match it:
    case It.new{S.Entry.val{+x}}:
      Gc.And({S.Val.goes(x, ks) == True{} : Bool}, Gc.Holds(Re.Tree.of(x), m, new, old, w))
    case It.old{+x}:
      {Key.is(x, ks) == True{} : Bool}
    case _:
      Unit

def Cond(u: Bool, d: Data) -> Data:
  match u:
    case True{}:
      d
    case False{}:
      Unit

# the items, the first one on top, are the words from z on; u: all can go over
def At(js: Its(), +u: Bool, +ks: List<&2, Nm.Name()>, +m: Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +z: Nat) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+it, +rest}:
      Gc.And(Gc.And(It.at(it, m, new, old, Nt.Mem.get(m, Top(rest, z)), Nt.Mem.get(m, 1n+Top(rest, z))), Cond(u, It.go(it, ks, m, new, old, Nt.Mem.get(m, Top(rest, z))))), At(rest, u, ks, m, new, old, z))

# One write
# ---------

def less.ne(a: Nat, b: Nat, h: Gc.Le(1n+a, b)) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b h:
    case 0n 0n h: K.ff({True{} == False{} : Bool}, h)
    case 1n+(+p) 0n h: K.ff({Nat.is_eq(1n+p, 0n) == False{} : Bool}, h)
    case 0n 1n+_ _: {==}
    case 1n+p 1n+q h: less.ne(p, q, h)

def more.ne(a: Nat, b: Nat, h: Gc.Le(1n+b, a)) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b h:
    case 0n 0n h: K.ff({True{} == False{} : Bool}, h)
    case 0n 1n+(+p) h: K.ff({Nat.is_eq(0n, 1n+p) == False{} : Bool}, h)
    case 1n+_ 0n _: {==}
    case 1n+p 1n+q h: more.ne(p, q, h)

# the place p is not in the words from z to t
def Away(+p: Nat, +z: Nat, +t: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+p, z), Gc.Le(t, p))

def get.away(+m: Mem(), +p: Nat, +v: Nt.Wd, +z: Nat, +t: Nat, +i: Nat, h: Away(p, z, t), +lo: Gc.Le(z, i), +hi: Gc.Le(1n+i, t)) -> {Nt.Mem.get(Nt.Wds.set(m, p, v), i) == Nt.Mem.get(m, i) : Nt.Wd}:
  match h:
    case Inl{a}:
      M.get.other(m, p, i, v, less.ne(p, i, K.le.trans(1n+p, z, i, a, lo)))
    case Inr{b}:
      M.get.other(m, p, i, v, more.ne(p, i, K.le.trans(1n+i, t, p, hi, b)))

def entry.keep(e: S.Entry, +m: Mem(), +n: Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, +f: Nt.Wd, +keeps: Ah.Keeps(m, new, old, n, new, old), h: S.Entry.at(e, m, new, old, w, f)) -> S.Entry.at(e, n, new, old, w, f):
  match e h:
    case S.Entry.val{+x} Tuple{Tuple{a, b}, c}:
      ((a, Ah.keep(Re.Tree.of(x), m, new, old, n, new, old, keeps, w, b)), c)
    case S.Entry.hole{} h: h
    case S.Entry.child{_} h: h
    case S.Entry.offer{_, _} h: h

def it.keep(it: It, +m: Mem(), +n: Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, +f: Nt.Wd, +keeps: Ah.Keeps(m, new, old, n, new, old), h: It.at(it, m, new, old, w, f)) -> It.at(it, n, new, old, w, f):
  match it h:
    case It.new{+e} h:
      entry.keep(e, m, n, new, old, w, f, keeps, h)
    case It.old{+x} Tuple{Tuple{a, b}, c}:
      ((a, Ah.keep(Re.Tree.of(x), m, new, old, n, new, old, keeps, w, b)), c)

def go.keep(it: It, +ks: List<&2, Nm.Name()>, +m: Mem(), +n: Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, keeps: Ah.Keeps(m, new, old, n, new, old), h: It.go(it, ks, m, new, old, w)) -> It.go(it, ks, n, new, old, w):
  match it keeps h:
    case It.new{S.Entry.val{+x}} Tuple{+k, _} Tuple{a, +b}:
      (a, Hp.keep(Re.Tree.of(x), m, new, old, n, new, old, k, w, b))
    case It.new{S.Entry.hole{}} _ _: Unit{}
    case It.new{S.Entry.child{_}} _ _: Unit{}
    case It.new{S.Entry.offer{_, _}} _ _: Unit{}
    case It.old{_} _ h: h

def cond.keep(u: Bool, +it: It, +ks: List<&2, Nm.Name()>, +m: Mem(), +n: Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, +keeps: Ah.Keeps(m, new, old, n, new, old), h: Cond(u, It.go(it, ks, m, new, old, w))) -> Cond(u, It.go(it, ks, n, new, old, w)):
  match u h:
    case True{} h: go.keep(it, ks, m, n, new, old, w, keeps, h)
    case False{} _: Unit{}

def away.less(+p: Nat, +z: Nat, +t: Nat, h: Away(p, z, 2n+t)) -> Away(p, z, t):
  match h:
    case Inl{a}: Inl{a}
    case Inr{b}: Inr{K.le.trans(t, 2n+t, p, L.le.up(2n, t), b)}

# FACT: a write to a place that is not in the stack leaves the items
def at.keep(js: Its(), +u: Bool, +ks: List<&2, Nm.Name()>, +m: Mem(), +p: Nat, +v: Nt.Wd, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +z: Nat, +keeps: Ah.Keeps(m, new, old, Nt.Wds.set(m, p, v), new, old), +away: Away(p, z, Top(js, z)), h: At(js, u, ks, m, new, old, z)) ->
  At(js, u, ks, Nt.Wds.set(m, p, v), new, old, z):
  match js away h:
    case Nil{} _ _:
      Unit{}
    case Con{+it, +rest} +aw Tuple{Tuple{a, b}, c}:
      +n = Nt.Wds.set(m, p, v)
      +t = Top(rest, z)
      +zt = L.le.up(Nat.double(Cnt(rest)), z)
      +e0 = {Equal.sym(Nt.Wd, Nt.Mem.get(n, t), Nt.Mem.get(m, t), get.away(m, p, v, z, 2n+t, t, aw, zt, L.le.up(1n, 1n+t))) : {Nt.Mem.get(m, t) == Nt.Mem.get(n, t) : Nt.Wd}}
      +e1 = {Equal.sym(Nt.Wd, Nt.Mem.get(n, 1n+t), Nt.Mem.get(m, 1n+t), get.away(m, p, v, z, 2n+t, 1n+t, aw, K.le.trans(z, t, 1n+t, zt, L.le.up(1n, t)), K.le.refl(2n+t))) : {Nt.Mem.get(m, 1n+t) == Nt.Mem.get(n, 1n+t) : Nt.Wd}}
      (((%e0 : It.at(it, n, new, old, _, Nt.Mem.get(n, 1n+t)); %e1 : It.at(it, n, new, old, Nt.Mem.get(m, t), _); it.keep(it, m, n, new, old, Nt.Mem.get(m, t), Nt.Mem.get(m, 1n+t), keeps, a)),
        (%e0 : Cond(u, It.go(it, ks, n, new, old, _)); cond.keep(u, it, ks, m, n, new, old, Nt.Mem.get(m, t), keeps, b))),
        at.keep(rest, u, ks, m, p, v, new, old, z, keeps, away.less(p, z, t, aw), c))

# Places
# ------

# the words that the writer may change: 4 + d words from a on
def Free(+a: Nat, +hi: Nat, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +end: Nat) -> Data:
  Gc.And(Gc.Le(4n, a), Gc.And(Gc.Le(hi, end), Gc.And(Hp.Spots.apart(new, a, Nat.sub(hi, a)), Hp.Spots.apart(old, a, Nat.sub(hi, a)))))

def sub.up(a: Nat, b: Nat, h: Gc.Le(a, b)) -> {Nat.add(Nat.sub(b, a), a) == b : Nat}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+(+q) _: K.add.zero(1n+q)
    case 1n+(+p) 0n h: K.ff({Nat.add(Nat.sub(0n, 1n+p), 1n+p) == 0n : Nat}, h)
    case 1n+(+p) 1n+(+q) h:
      %Equal.sym(Nat, Nat.add(Nat.sub(q, p), 1n+p), 1n+Nat.add(Nat.sub(q, p), p), K.add.succ(Nat.sub(q, p), p)) : {_ == 1n+q : Nat}
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.sub(q, p), p), q, sub.up(p, q, h))

def one.apart(ps: List<&2, Gc.Spot>, +a: Nat, +hi: Nat, +p: Nat, +le: Gc.Le(a, hi), +lo: Gc.Le(a, p), +up: Gc.Le(1n+p, hi), h: Hp.Spots.apart(ps, a, Nat.sub(hi, a))) -> Hp.Spots.apart(ps, p, 1n):
  match ps h:
    case Nil{} _: Unit{}
    case Con{Gc.Spot{+b, +k}, +rest} Tuple{Inl{x}, c}:
      (Inl{K.le.trans(1n+p, hi, b, up, (%sub.up(a, hi, le) : Gc.Le(_, b); x))}, one.apart(rest, a, hi, p, le, lo, up, c))
    case Con{Gc.Spot{+b, +k}, +rest} Tuple{Inr{x}, c}:
      (Inr{K.le.trans(Nat.add(k, b), a, p, x, lo)}, one.apart(rest, a, hi, p, le, lo, up, c))

# FACT: a write there changes no cell, and nothing below a
def write.keeps(+m: Mem(), +p: Nat, +v: Nt.Wd, +a: Nat, +hi: Nat, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +end: Nat, free: Free(a, hi, new, old, end), +lo: Gc.Le(a, p), +up: Gc.Le(1n+p, hi)) -> Ah.Keeps(m, new, old, Nt.Wds.set(m, p, v), new, old):
  (+four, (_, (+f1, +f2))) = free
  +le = {K.le.trans(a, 1n+p, hi, K.le.trans(a, p, 1n+p, lo, L.le.up(1n, p)), up) : Gc.Le(a, hi)}
  Ah.put(m, new, old, [v], p, K.le.trans(4n, a, p, four, lo), one.apart(new, a, hi, p, le, lo, up, f1), one.apart(old, a, hi, p, le, lo, up, f2))

def write.below(+m: Mem(), +p: Nat, +v: Nt.Wd, +a: Nat, +lo: Gc.Le(a, p)) -> S.Same.below(a, m, Nt.Wds.set(m, p, v)):
  M.words.low(a, m, p, v, 0n, (%Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : Gc.Le(_, p); lo))
