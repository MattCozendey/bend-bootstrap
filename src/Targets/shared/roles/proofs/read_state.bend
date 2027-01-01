# roles: the state of the code that reads a block
# ===============================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../block.bend as Bl
import ./block_spec.bend as S
import ./names_spec.bend as Ns
import ./block_items.bend as I
import ../cut.bend as Cu
import ../worker.bend as Wk
import ./read_good.bend as Gd
import ./call_spec.bend as Cs

def Spots() -> Data:
  List<&2, Gc.Spot>

# What stays
# ----------

# what the reader has to know when the row is a call: that it takes no call (main), or how it finds the cut (a helper)
def Ext(x: B.Item, +o: Nt.Ins, +fs: List<&2, Nt.Fun>, +ns: Nm.Names, +us: List<&2, B.Func>, +d: Nat, +cs: List<&2, Cu.Cut>, +r: Gc.Regs, +y: Rt.Layout, +n: Nat, +s: Nat) -> Data:
  match x:
    case B.Item.val{_}: Unit
    case B.Item.hole{}: Empty
    case B.Item.call{_}: Gc.Alt(Gc.And({cs == Nil{} : List<&2, Cu.Cut>}, {o == Bl.No() : Nt.Ins}),
      Gc.And(Cs.Room(y, r, n, s), Gc.And({o == Wk.Read.call(d) : Nt.Ins}, Gc.And({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{Cs.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Cs.Cuts.named(cs, ns, us)))))

# all: the bytes of the whole row; the block ends at the place e of it, and has n words, which mean x. u: the reader knows each word. d, cs: the number of the function that
# knows the frames, and their cuts
type Ctx is Data:
  Ctx{fs: List<&2, Nt.Fun>, b: Nat, ns: Nm.Names, o: Nt.Ins, linked: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs), fine: Ns.Names.fine(ns), us: List<&2, B.Func>, kids: B.Vals(), y: Rt.Layout, fit: Gc.Layout.fine(y), l: Gc.Lim, max: Nat, m0: List<&2, Nt.Wd>, r: Gc.Regs, g: Hp.Eng, new: List<&2, Gc.Spot>, old: List<&2, Gc.Spot>, live: Hp.Live(y, l, max, r, g, new, old), all: List<&2, Word(8n)>, a: Nat, n: Nat, e: Nat, s: Nat, t: Nat, places: S.Places(y, m0, r, new, old, n, a, By.len(all), s, t, List.length(&2, Fl.Val, kids)), x: B.Item, good: {Gd.Item.ok(x) == True{} : Bool}, u: Bool, d: Nat, cs: List<&2, Cu.Cut>, call: Ext(x, o, fs, ns, us, d, cs, r, y, n, s)}

def C.fs(c: Ctx) -> List<&2, Nt.Fun>:
  match c:
    case Ctx{fs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: fs

def C.b(c: Ctx) -> Nat:
  match c:
    case Ctx{_, b, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: b

def C.ns(c: Ctx) -> Nm.Names:
  match c:
    case Ctx{_, _, ns, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: ns

def C.o(c: Ctx) -> Nt.Ins:
  match c:
    case Ctx{_, _, _, o, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: o

def C.linked(c: Ctx) -> Gc.Funs.in(Bl.Block.funs(C.b(c), C.ns(c), C.o(c)), C.fs(c)):
  match c:
    case Ctx{_, _, _, _, linked, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: linked

def C.fine(c: Ctx) -> Ns.Names.fine(C.ns(c)):
  match c:
    case Ctx{_, _, _, _, _, fine, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: fine

def C.us(c: Ctx) -> List<&2, B.Func>:
  match c:
    case Ctx{_, _, _, _, _, _, us, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: us

def C.kids(c: Ctx) -> B.Vals():
  match c:
    case Ctx{_, _, _, _, _, _, _, kids, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: kids

def C.y(c: Ctx) -> Rt.Layout:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, y, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: y

def C.fit(c: Ctx) -> Gc.Layout.fine(C.y(c)):
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, fit, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: fit

def C.l(c: Ctx) -> Gc.Lim:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, l, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: l

def C.max(c: Ctx) -> Nat:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, max, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: max

def C.m0(c: Ctx) -> List<&2, Nt.Wd>:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, m0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: m0

def C.r(c: Ctx) -> Gc.Regs:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, r, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: r

def C.g(c: Ctx) -> Hp.Eng:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, g, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: g

def C.new(c: Ctx) -> List<&2, Gc.Spot>:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, new, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: new

def C.old(c: Ctx) -> List<&2, Gc.Spot>:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, old, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: old

def C.live(c: Ctx) -> Hp.Live(C.y(c), C.l(c), C.max(c), C.r(c), C.g(c), C.new(c), C.old(c)):
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, live, _, _, _, _, _, _, _, _, _, _, _, _, _}: live

def C.all(c: Ctx) -> List<&2, Word(8n)>:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, all, _, _, _, _, _, _, _, _, _, _, _, _}: all

def C.a(c: Ctx) -> Nat:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a, _, _, _, _, _, _, _, _, _, _, _}: a

def C.n(c: Ctx) -> Nat:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, n, _, _, _, _, _, _, _, _, _, _}: n

def C.e(c: Ctx) -> Nat:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e, _, _, _, _, _, _, _, _, _}: e

def C.s(c: Ctx) -> Nat:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s, _, _, _, _, _, _, _, _}: s

def C.t(c: Ctx) -> Nat:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, t, _, _, _, _, _, _, _}: t

def C.places(c: Ctx) -> S.Places(C.y(c), C.m0(c), C.r(c), C.new(c), C.old(c), C.n(c), C.a(c), By.len(C.all(c)), C.s(c), C.t(c), List.length(&2, Fl.Val, C.kids(c))):
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, places, _, _, _, _, _, _}: places

def C.x(c: Ctx) -> B.Item:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, x, _, _, _, _, _}: x

def C.good(c: Ctx) -> {Gd.Item.ok(C.x(c)) == True{} : Bool}:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, good, _, _, _, _}: good

def C.u(c: Ctx) -> Bool:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, u, _, _, _}: u

def C.d(c: Ctx) -> Nat:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, d, _, _}: d

def C.cs(c: Ctx) -> List<&2, Cu.Cut>:
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cs, _}: cs

def C.call(c: Ctx) -> Ext(C.x(c), C.o(c), C.fs(c), C.ns(c), C.us(c), C.d(c), C.cs(c), C.r(c), C.y(c), C.n(c), C.s(c)):
  match c:
    case Ctx{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, call}: call

def C.bn(+c: Ctx) -> B.Names:
  Ns.Names.of(C.ns(c), C.us(c))

def C.hp(+c: Ctx) -> Nat:
  Gc.Regs.hp(C.r(c))

def C.end(+c: Ctx) -> Nat:
  Gc.Regs.end(C.r(c))

def C.rows(+c: Ctx) -> Nat:
  Nt.Byte.words(By.len(C.all(c)))

def C.kn(+c: Ctx) -> Nat:
  List.length(&2, Fl.Val, C.kids(c))

# the registers when the cells end at h
def Rg(+c: Ctx, +h: Nat) -> Gc.Regs:
  Hp.Regs.at(C.r(c), h)

def at.hp(r: Gc.Regs, +h: Nat) -> {Gc.Regs.hp(Hp.Regs.at(r, h)) == h : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def at.at(r: Gc.Regs, +h: Nat, +i: Nat) -> {Hp.Regs.at(Hp.Regs.at(r, h), i) == Hp.Regs.at(r, i) : Gc.Regs}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def at.most(r: Gc.Regs, +y: Rt.Layout, +h: Nat) -> {Hp.Regs.most(y, Hp.Regs.at(r, h)) == Hp.Regs.most(y, r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def at.end(r: Gc.Regs, +h: Nat) -> {Gc.Regs.end(Hp.Regs.at(r, h)) == Gc.Regs.end(r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def at.own(r: Gc.Regs) -> {Hp.Regs.at(r, Gc.Regs.hp(r)) == r : Gc.Regs}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

# The invariant
# -------------

def Len(st: B.Stack()) -> Nat:
  List.length(&2, B.Item, st)

# the word w is what the reader has for i: nothing in the place of a hole
def Itm(i: B.Item, +m: I.Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd) -> Data:
  match i:
    case B.Item.val{x}: Ah.Holds(Re.Tree.of(x), m, new, old, w)
    case B.Item.hole{}: {w == Nt.Wd.opq{} : Nt.Wd}
    case B.Item.call{_}: Empty

def itm.keep(i: B.Item, +m: I.Mem(), +new: Spots(), +old: Spots(), +n: I.Mem(), +new2: Spots(), +old2: Spots(), +k: Ah.Keeps(m, new, old, n, new2, old2), +w: Nt.Wd, h: Itm(i, m, new, old, w)) -> Itm(i, n, new2, old2, w):
  match i h:
    case B.Item.val{+x} h1: Ah.keep(Re.Tree.of(x), m, new, old, n, new2, old2, k, w, h1)
    case B.Item.hole{} e: e
    case B.Item.call{_} e: e

# the words from s on hold the values of st, the last one first
def Stk(st: B.Stack(), +m: I.Mem(), +new: Spots(), +old: Spots(), +s: Nat) -> Data:
  match st:
    case Nil{}: Unit
    case Con{i, +rest}: Gc.And(Itm(i, m, new, old, Nt.Mem.get(m, Nat.add(Len(rest), s))), Stk(rest, m, new, old, s))

# the first word that a run may write
def Lo(+c: Ctx) -> Nat:
  Nat.min(C.hp(c), C.s(c))

# the row, and the words below the first one that a run may write, are as they were
def Rows(+c: Ctx, +m: I.Mem()) -> Data:
  Gc.And(By.words(C.all(c), m, C.a(c)), {Hp.Mem.words(Lo(c), m, 0n) == Hp.Mem.words(Lo(c), C.m0(c), 0n) : List<&2, Nt.Wd>})

# the memory next to the cells
def Rest(+c: Ctx, +m: I.Mem(), +new: Spots(), +old: Spots(), +st: B.Stack()) -> Data:
  Gc.And(Rows(c, m), Gc.And(S.Kids.at(C.kids(c), m, new, old, C.t(c)), Gc.And({Nt.Mem.get(m, Bl.Kids.at()) == Nt.Wd.adr{C.t(c)} : Nt.Wd}, Stk(st, m, new, old, C.s(c)))))

def Room(+c: Ctx, +new: Spots(), +old: Spots()) -> Data:
  I.Free(C.s(c), Nat.add(C.n(c), C.s(c)), new, old, C.end(c))

# the heap
def Heap(+c: Ctx, +h: Nat, +m: I.Mem(), +new: Spots(), +old: Spots()) -> Data:
  Gc.And(Hp.Live(C.y(c), C.l(c), C.max(c), Rg(c, h), C.g(c), new, old), Gc.And(Ah.Keeps(C.m0(c), C.new(c), C.old(c), m, new, old), Room(c, new, old)))

def Inv(+c: Ctx, +h: Nat, +m: I.Mem(), +new: Spots(), +old: Spots(), +st: B.Stack()) -> Data:
  Gc.And(Heap(c, h, m, new, old), Rest(c, m, new, old, st))

# j words are still to come
def Num(+c: Ctx, +q: Nat, +h: Nat, +j: Nat, +k: Nat) -> Data:
  Gc.And(Gc.Le(C.hp(c), h), Gc.And(Gc.Le(Nat.add(h, Nat.add(k, j)), Nat.add(C.n(c), C.hp(c))), Gc.Le(Nat.add(Nat.mul(16n, j), Nat.add(Nat.double(k), 2n)), q)))

# Places
# ------


def most.of(+c: Ctx, h: S.Places(C.y(c), C.m0(c), C.r(c), C.new(c), C.old(c), C.n(c), C.a(c), By.len(C.all(c)), C.s(c), C.t(c), C.kn(c))) -> Gc.Le(Nat.add(C.n(c), C.hp(c)), Hp.Regs.most(C.y(c), C.r(c))):
  ((v, _), _) = h
  v

def most(+c: Ctx) -> Gc.Le(Nat.add(C.n(c), C.hp(c)), Hp.Regs.most(C.y(c), C.r(c))):
  most.of(c, C.places(c))

def room0.of(+c: Ctx, h: S.Places(C.y(c), C.m0(c), C.r(c), C.new(c), C.old(c), C.n(c), C.a(c), By.len(C.all(c)), C.s(c), C.t(c), C.kn(c))) -> S.Room(C.n(c), C.s(c), C.new(c), C.old(c), C.end(c)):
  ((_, v), _) = h
  v

def room0(+c: Ctx) -> S.Room(C.n(c), C.s(c), C.new(c), C.old(c), C.end(c)):
  room0.of(c, C.places(c))

def row.end.of(+c: Ctx, h: S.Places(C.y(c), C.m0(c), C.r(c), C.new(c), C.old(c), C.n(c), C.a(c), By.len(C.all(c)), C.s(c), C.t(c), C.kn(c))) -> Gc.Le(Nat.add(C.rows(c), C.a(c)), C.end(c)):
  (_, ((v, _), _)) = h
  v

def row.end(+c: Ctx) -> Gc.Le(Nat.add(C.rows(c), C.a(c)), C.end(c)):
  row.end.of(c, C.places(c))

def kid.end.of(+c: Ctx, h: S.Places(C.y(c), C.m0(c), C.r(c), C.new(c), C.old(c), C.n(c), C.a(c), By.len(C.all(c)), C.s(c), C.t(c), C.kn(c))) -> Gc.Le(Nat.add(C.kn(c), C.t(c)), C.end(c)):
  (_, ((_, v), _)) = h
  v

def kid.end(+c: Ctx) -> Gc.Le(Nat.add(C.kn(c), C.t(c)), C.end(c)):
  kid.end.of(c, C.places(c))

def heap.stack.of(+c: Ctx, h: S.Places(C.y(c), C.m0(c), C.r(c), C.new(c), C.old(c), C.n(c), C.a(c), By.len(C.all(c)), C.s(c), C.t(c), C.kn(c))) -> S.Apart(C.n(c), C.hp(c), C.n(c), C.s(c)):
  (_, (_, ((v, _), _))) = h
  v

def heap.stack(+c: Ctx) -> S.Apart(C.n(c), C.hp(c), C.n(c), C.s(c)):
  heap.stack.of(c, C.places(c))

def row.heap.of(+c: Ctx, h: S.Places(C.y(c), C.m0(c), C.r(c), C.new(c), C.old(c), C.n(c), C.a(c), By.len(C.all(c)), C.s(c), C.t(c), C.kn(c))) -> S.Apart(C.rows(c), C.a(c), C.n(c), C.hp(c)):
  (_, (_, ((_, (v, _)), _))) = h
  v

def row.heap(+c: Ctx) -> S.Apart(C.rows(c), C.a(c), C.n(c), C.hp(c)):
  row.heap.of(c, C.places(c))

def row.stack.of(+c: Ctx, h: S.Places(C.y(c), C.m0(c), C.r(c), C.new(c), C.old(c), C.n(c), C.a(c), By.len(C.all(c)), C.s(c), C.t(c), C.kn(c))) -> S.Apart(C.rows(c), C.a(c), C.n(c), C.s(c)):
  (_, (_, ((_, (_, v)), _))) = h
  v

def row.stack(+c: Ctx) -> S.Apart(C.rows(c), C.a(c), C.n(c), C.s(c)):
  row.stack.of(c, C.places(c))

def kid.heap.of(+c: Ctx, h: S.Places(C.y(c), C.m0(c), C.r(c), C.new(c), C.old(c), C.n(c), C.a(c), By.len(C.all(c)), C.s(c), C.t(c), C.kn(c))) -> S.Apart(C.kn(c), C.t(c), C.n(c), C.hp(c)):
  (_, (_, (_, ((v, _), _)))) = h
  v

def kid.heap(+c: Ctx) -> S.Apart(C.kn(c), C.t(c), C.n(c), C.hp(c)):
  kid.heap.of(c, C.places(c))

def kid.stack.of(+c: Ctx, h: S.Places(C.y(c), C.m0(c), C.r(c), C.new(c), C.old(c), C.n(c), C.a(c), By.len(C.all(c)), C.s(c), C.t(c), C.kn(c))) -> S.Apart(C.kn(c), C.t(c), C.n(c), C.s(c)):
  (_, (_, (_, ((_, v), _)))) = h
  v

def kid.stack(+c: Ctx) -> S.Apart(C.kn(c), C.t(c), C.n(c), C.s(c)):
  kid.stack.of(c, C.places(c))

def low.of(+c: Ctx, h: S.Places(C.y(c), C.m0(c), C.r(c), C.new(c), C.old(c), C.n(c), C.a(c), By.len(C.all(c)), C.s(c), C.t(c), C.kn(c))) -> Gc.Le(30n, Nat.min(C.hp(c), C.s(c))):
  (_, (_, (_, (_, (v, _))))) = h
  v

def low(+c: Ctx) -> Gc.Le(30n, Nat.min(C.hp(c), C.s(c))):
  low.of(c, C.places(c))

def kids.word.of(+c: Ctx, h: S.Places(C.y(c), C.m0(c), C.r(c), C.new(c), C.old(c), C.n(c), C.a(c), By.len(C.all(c)), C.s(c), C.t(c), C.kn(c))) -> {Nt.Mem.get(C.m0(c), Bl.Kids.at()) == Nt.Wd.adr{C.t(c)} : Nt.Wd}:
  (_, (_, (_, (_, (_, v))))) = h
  v

def kids.word(+c: Ctx) -> {Nt.Mem.get(C.m0(c), Bl.Kids.at()) == Nt.Wd.adr{C.t(c)} : Nt.Wd}:
  kids.word.of(c, C.places(c))

def min.le(a: Nat, d: Nat) -> Gc.Le(Nat.min(a, d), a):
  match a d:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+(+p) 0n: K.le.of_zero(1n+p)
    case 1n+p 1n+q: min.le(p, q)

def min.ge(a: Nat, d: Nat) -> Gc.Le(Nat.min(a, d), d):
  match a d:
    case 0n 0n: {==}
    case 0n 1n+(+q): K.le.of_zero(1n+q)
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: min.ge(p, q)

def low.h(+c: Ctx) -> Gc.Le(30n, C.hp(c)):
  K.le.trans(30n, Nat.min(C.hp(c), C.s(c)), C.hp(c), low(c), min.le(C.hp(c), C.s(c)))

def low.s(+c: Ctx) -> Gc.Le(30n, C.s(c)):
  K.le.trans(30n, Nat.min(C.hp(c), C.s(c)), C.s(c), low(c), min.ge(C.hp(c), C.s(c)))

# Writes
# ------

# the words from p on, as many as ws, are not the k words from z on
def Off(+ws: List<&2, Nt.Wd>, +p: Nat, +k: Nat, +z: Nat) -> Data:
  Gc.Alt(Gc.Le(Nat.add(M.len(ws), p), z), Gc.Le(Nat.add(k, z), p))

def words.off(+ws: List<&2, Nt.Wd>, +p: Nat, +m: I.Mem(), +k: Nat, +z: Nat, h: Off(ws, p, k, z)) -> {Hp.Mem.words(k, Nt.Mem.put(ws, m, p), z) == Hp.Mem.words(k, m, z) : List<&2, Nt.Wd>}:
  match h:
    case Inl{+a}: M.put.high(ws, k, m, p, z, a)
    case Inr{+d}: M.put.low(ws, k, m, p, z, d)

def off.one(+ws: List<&2, Nt.Wd>, +p: Nat, +k: Nat, +z: Nat, +i: Nat, +lt: Gc.Le(1n+i, k), h: Off(ws, p, k, z)) -> Off(ws, p, 1n, Nat.add(i, z)):
  match h:
    case Inl{+x}: Inl{K.le.trans(Nat.add(M.len(ws), p), z, Nat.add(i, z), x, L.le.up(i, z))}
    case Inr{+x}: Inr{K.le.trans(1n+Nat.add(i, z), Nat.add(k, z), p, L.le.right(1n+i, k, z, lt), x)}

def off.next(+ws: List<&2, Nt.Wd>, +p: Nat, +k: Nat, +z: Nat, h: Off(ws, p, 1n+k, z)) -> Off(ws, p, k, 1n+z):
  match h:
    case Inl{+x}: Inl{K.le.succ(Nat.add(M.len(ws), p), z, x)}
    case Inr{+x}: Inr{(%Equal.sym(Nat, Nat.add(k, 1n+z), 1n+Nat.add(k, z), K.add.succ(k, z)) : Gc.Le(_, p); x)}

def off.prev(+ws: List<&2, Nt.Wd>, +p: Nat, +k: Nat, +z: Nat, h: Off(ws, p, 1n+k, z)) -> Off(ws, p, k, z):
  match h:
    case Inl{+x}: Inl{x}
    case Inr{+x}: Inr{K.le.trans(Nat.add(k, z), 1n+Nat.add(k, z), p, L.le.up(1n, Nat.add(k, z)), x)}

def get.off(+ws: List<&2, Nt.Wd>, +p: Nat, +m: I.Mem(), +k: Nat, +z: Nat, +i: Nat, +lt: Gc.Le(1n+i, k), h: Off(ws, p, k, z)) -> {Nt.Mem.get(Nt.Mem.put(ws, m, p), Nat.add(i, z)) == Nt.Mem.get(m, Nat.add(i, z)) : Nt.Wd}:
  Equal.cong(List<&2, Nt.Wd>, Nt.Wd, xs => Nt.Mem.get(xs, 0n), Hp.Mem.words(1n, Nt.Mem.put(ws, m, p), Nat.add(i, z)), Hp.Mem.words(1n, m, Nat.add(i, z)), words.off(ws, p, m, 1n, Nat.add(i, z), off.one(ws, p, k, z, i, lt, h)))

def kids.off(kids: B.Vals(), +ws: List<&2, Nt.Wd>, +p: Nat, +m: I.Mem(), +new: Spots(), +old: Spots(), +new2: Spots(), +old2: Spots(), +k: Ah.Keeps(m, new, old, Nt.Mem.put(ws, m, p), new2, old2), +t: Nat, +off: Off(ws, p, List.length(&2, Fl.Val, kids), t), h: S.Kids.at(kids, m, new, old, t)) ->
  S.Kids.at(kids, Nt.Mem.put(ws, m, p), new2, old2, t):
  match kids off h:
    case Nil{} _ _: Unit{}
    case Con{+x, +rest} +of Tuple{a, d}:
      +n = Nt.Mem.put(ws, m, p)
      +e = {Equal.sym(Nt.Wd, Nt.Mem.get(n, t), Nt.Mem.get(m, t), get.off(ws, p, m, 1n+List.length(&2, Fl.Val, rest), t, 0n, K.le.of_zero(List.length(&2, Fl.Val, rest)), of)) : {Nt.Mem.get(m, t) == Nt.Mem.get(n, t) : Nt.Wd}}
      ((%e : Ah.Holds(Re.Tree.of(x), n, new2, old2, _); Ah.keep(Re.Tree.of(x), m, new, old, n, new2, old2, k, Nt.Mem.get(m, t), a)), kids.off(rest, ws, p, m, new, old, new2, old2, k, 1n+t, off.next(ws, p, List.length(&2, Fl.Val, rest), t, of), d))

def stk.off(st: B.Stack(), +ws: List<&2, Nt.Wd>, +p: Nat, +m: I.Mem(), +new: Spots(), +old: Spots(), +new2: Spots(), +old2: Spots(), +k: Ah.Keeps(m, new, old, Nt.Mem.put(ws, m, p), new2, old2), +s: Nat, +off: Off(ws, p, Len(st), s), h: Stk(st, m, new, old, s)) ->
  Stk(st, Nt.Mem.put(ws, m, p), new2, old2, s):
  match st off h:
    case Nil{} _ _: Unit{}
    case Con{+x, +rest} +of Tuple{a, d}:
      +n = Nt.Mem.put(ws, m, p)
      +i = Nat.add(Len(rest), s)
      +e = {Equal.sym(Nt.Wd, Nt.Mem.get(n, i), Nt.Mem.get(m, i), get.off(ws, p, m, 1n+Len(rest), s, Len(rest), K.le.refl(1n+Len(rest)), of)) : {Nt.Mem.get(m, i) == Nt.Mem.get(n, i) : Nt.Wd}}
      ((%e : Itm(x, n, new2, old2, _); itm.keep(x, m, new, old, n, new2, old2, k, Nt.Mem.get(m, i), a)), stk.off(rest, ws, p, m, new, old, new2, old2, k, s, off.prev(ws, p, Len(rest), s, of), d))

# FACT: writes that leave the row, the children and the stack
def rest.off(+c: Ctx, +ws: List<&2, Nt.Wd>, +p: Nat, +m: I.Mem(), +new: Spots(), +old: Spots(), +new2: Spots(), +old2: Spots(), +st: B.Stack(), +k: Ah.Keeps(m, new, old, Nt.Mem.put(ws, m, p), new2, old2),
  +o1: Off(ws, p, C.rows(c), C.a(c)), +o2: Off(ws, p, C.kn(c), C.t(c)), +lo: Gc.Le(Lo(c), p), +o3: Off(ws, p, Len(st), C.s(c)), h: Rest(c, m, new, old, st)) -> Rest(c, Nt.Mem.put(ws, m, p), new2, old2, st):
  ((+row, +under), (+kids, (+w, +stk))) = h
  ((Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(C.rows(c), Nt.Mem.put(ws, m, p), C.a(c)), Hp.Mem.words(C.rows(c), m, C.a(c)), Nt.Bytes.words(C.all(c)), words.off(ws, p, m, C.rows(c), C.a(c), o1), row),
    Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(Lo(c), Nt.Mem.put(ws, m, p), 0n), Hp.Mem.words(Lo(c), m, 0n), Hp.Mem.words(Lo(c), C.m0(c), 0n), words.off(ws, p, m, Lo(c), 0n, Inr{(%Equal.sym(Nat, Nat.add(Lo(c), 0n), Lo(c), K.add.zero(Lo(c))) : Gc.Le(_, p); lo)}), under)),
    (kids.off(C.kids(c), ws, p, m, new, old, new2, old2, k, C.t(c), o2, kids),
      (Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(ws, m, p), 29n), Nt.Mem.get(m, 29n), Nt.Wd.adr{C.t(c)}, M.get.low(ws, m, p, 29n, K.le.trans(30n, Lo(c), p, low(c), lo)), w), stk.off(st, ws, p, m, new, old, new2, old2, k, C.s(c), o3, stk))))

# a part of a place that is apart from z
def off.in(+ws: List<&2, Nt.Wd>, +p: Nat, +n: Nat, +b: Nat, +k: Nat, +z: Nat, +lo: Gc.Le(b, p), +hi: Gc.Le(Nat.add(M.len(ws), p), Nat.add(n, b)), h: S.Apart(k, z, n, b)) -> Off(ws, p, k, z):
  match h:
    case Inl{+x}: Inr{K.le.trans(Nat.add(k, z), b, p, x, lo)}
    case Inr{+x}: Inl{K.le.trans(Nat.add(M.len(ws), p), Nat.add(n, b), z, hi, x)}
