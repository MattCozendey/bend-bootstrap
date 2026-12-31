# roles: a push and a cell of the code that reads a block
# =======================================================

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
import ../../../Pair/body.bend as B
import ./block_spec.bend as S
import ./block_items.bend as I
import ./read_state.bend as St

# A push
# ------

def put.keeps(+c: St.Ctx, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +p: Nat, +w: Nt.Wd, +lo: Gc.Le(St.C.s(c), p), +hi: Gc.Le(1n+p, Nat.add(St.C.n(c), St.C.s(c))), +room: St.Room(c, new, old)) -> Ah.Keeps(m, new, old, Nt.Wds.set(m, p, w), new, old):
  I.write.keeps(m, p, w, St.C.s(c), Nat.add(St.C.n(c), St.C.s(c)), new, old, St.C.end(c), room, lo, hi)

def Pushes(+c: St.Ctx, +h: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +st: B.Stack(), +v: Fl.Val, +w: Nt.Wd) -> Data:
  St.Inv(c, h, Nt.Wds.set(m, Nat.add(St.Len(st), St.C.s(c)), w), new, old, Con{B.Item.val{v}, st})

def push.of(+c: St.Ctx, +h: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +st: B.Stack(), +v: Fl.Val, +w: Nt.Wd, +live: Hp.Live(St.C.y(c), St.C.l(c), St.C.max(c), St.Rg(c, h), St.C.g(c), new, old), +keeps: Ah.Keeps(St.C.m0(c), St.C.new(c), St.C.old(c), m, new, old), +room: St.Room(c, new, old),
  +hold: Ah.Holds(Re.Tree.of(v), m, new, old, w), +k: Ah.Keeps(m, new, old, Nt.Wds.set(m, Nat.add(St.Len(st), St.C.s(c)), w), new, old), r: St.Rest(c, Nt.Wds.set(m, Nat.add(St.Len(st), St.C.s(c)), w), new, old, st)) -> Pushes(c, h, m, new, old, st, v, w):
  (row, (kids, (w29, stk))) = r
  +n = Nt.Wds.set(m, Nat.add(St.Len(st), St.C.s(c)), w)
  +e = {Equal.sym(Nt.Wd, Nt.Mem.get(n, Nat.add(St.Len(st), St.C.s(c))), w, M.get.same(m, Nat.add(St.Len(st), St.C.s(c)), w)) : {w == Nt.Mem.get(n, Nat.add(St.Len(st), St.C.s(c))) : Nt.Wd}}
  ((live, (Ah.keeps.trans(St.C.m0(c), St.C.new(c), St.C.old(c), m, new, old, n, new, old, keeps, k), room)), (row, (kids, (w29, ((%e : Ah.Holds(Re.Tree.of(v), n, new, old, _); Ah.keep(Re.Tree.of(v), m, new, old, n, new, old, k, w, hold)), stk)))))

# FACT: a value more on the stack
def push(+c: St.Ctx, +h: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +st: B.Stack(), +v: Fl.Val, +w: Nt.Wd, +lt: Gc.Le(1n+St.Len(st), St.C.n(c)), +hold: Ah.Holds(Re.Tree.of(v), m, new, old, w), inv: St.Inv(c, h, m, new, old, st)) -> Pushes(c, h, m, new, old, st, v, w):
  ((+live, (+keeps, +room)), +rest) = inv
  +p = Nat.add(St.Len(st), St.C.s(c))
  +lo = L.le.up(St.Len(st), St.C.s(c))
  +hi = L.le.right(1n+St.Len(st), St.C.n(c), St.C.s(c), lt)
  +k = put.keeps(c, m, new, old, p, w, lo, hi, room)
  push.of(c, h, m, new, old, st, v, w, live, keeps, room, hold, k,
    St.rest.off(c, [w], p, m, new, old, new, old, st, k, St.off.in([w], p, St.C.n(c), St.C.s(c), St.C.rows(c), St.C.a(c), lo, hi, St.row.stack(c)), St.off.in([w], p, St.C.n(c), St.C.s(c), St.C.kn(c), St.C.t(c), lo, hi, St.kid.stack(c)),
      K.le.trans(St.Lo(c), St.C.s(c), p, St.min.ge(St.C.hp(c), St.C.s(c)), lo), Inr{K.le.refl(p)}, rest))

def pop.stk(i: B.Item, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +st: B.Stack(), +s: Nat, h: St.Stk(Con{i, st}, m, new, old, s)) -> St.Stk(st, m, new, old, s):
  match i h:
    case B.Item.val{_} Tuple{_, d}: d
    case B.Item.hole{} e: Empty.absurd(St.Stk(st, m, new, old, s), e)
    case B.Item.call{_} e: Empty.absurd(St.Stk(st, m, new, old, s), e)

# FACT: a value less
def pop(+c: St.Ctx, +h: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +i: B.Item, +st: B.Stack(), inv: St.Inv(c, h, m, new, old, Con{i, st})) -> St.Inv(c, h, m, new, old, st):
  (heap, (row, (kids, (w, stk)))) = inv
  (heap, (row, (kids, (w, pop.stk(i, m, new, old, st, St.C.s(c), stk)))))

# A cell
# ------

def sub.end(+n: Nat, +s: Nat) -> {Nat.add(Nat.sub(Nat.add(n, s), s), s) == Nat.add(n, s) : Nat}:
  I.sub.up(s, Nat.add(n, s), L.le.up(n, s))

def spot.off(+c: St.Ctx, +h: Nat, +k: Nat, +lo: Gc.Le(St.C.hp(c), h), +hi: Gc.Le(Nat.add(k, h), Nat.add(St.C.n(c), St.C.hp(c))), o: S.Apart(St.C.n(c), St.C.hp(c), St.C.n(c), St.C.s(c))) ->
  Gc.Alt(Gc.Le(Nat.add(Nat.sub(Nat.add(St.C.n(c), St.C.s(c)), St.C.s(c)), St.C.s(c)), h), Gc.Le(Nat.add(k, h), St.C.s(c))):
  match o:
    case Inl{+x}: Inr{K.le.trans(Nat.add(k, h), Nat.add(St.C.n(c), St.C.hp(c)), St.C.s(c), hi, x)}
    case Inr{+x}: Inl{(%Equal.sym(Nat, Nat.add(Nat.sub(Nat.add(St.C.n(c), St.C.s(c)), St.C.s(c)), St.C.s(c)), Nat.add(St.C.n(c), St.C.s(c)), sub.end(St.C.n(c), St.C.s(c))) : Gc.Le(_, h); K.le.trans(Nat.add(St.C.n(c), St.C.s(c)), St.C.hp(c), h, x, lo))}

def room.add(small: Bool, +c: St.Ctx, +h: Nat, +k: Nat, +new: St.Spots(), +old: St.Spots(), +o: Gc.Alt(Gc.Le(Nat.add(Nat.sub(Nat.add(St.C.n(c), St.C.s(c)), St.C.s(c)), St.C.s(c)), h), Gc.Le(Nat.add(k, h), St.C.s(c))), room: St.Room(c, new, old)) ->
  St.Room(c, Hp.New.add(small, Gc.Spot{h, k}, new), Hp.Old.add(small, Gc.Spot{h, k}, old)):
  match small room:
    case True{} Tuple{a, Tuple{d, Tuple{f1, f2}}}: (a, (d, ((o, f1), f2)))
    case False{} Tuple{a, Tuple{d, Tuple{f1, f2}}}: (a, (d, (f1, (o, f2))))

def stack.off(+c: St.Ctx, +ws: List<&2, Nt.Wd>, +h: Nat, +l: Nat, +ll: Gc.Le(l, St.C.n(c)), +lo: Gc.Le(St.C.hp(c), h), +hi: Gc.Le(Nat.add(M.len(ws), h), Nat.add(St.C.n(c), St.C.hp(c))), o: S.Apart(St.C.n(c), St.C.hp(c), St.C.n(c), St.C.s(c))) -> St.Off(ws, h, l, St.C.s(c)):
  match o:
    case Inl{+x}: Inl{K.le.trans(Nat.add(M.len(ws), h), Nat.add(St.C.n(c), St.C.hp(c)), St.C.s(c), hi, x)}
    case Inr{+x}: Inr{K.le.trans(Nat.add(l, St.C.s(c)), Nat.add(St.C.n(c), St.C.s(c)), h, L.le.right(l, St.C.n(c), St.C.s(c), ll), K.le.trans(Nat.add(St.C.n(c), St.C.s(c)), St.C.hp(c), h, x, lo))}

# what Ah.cell gives, with the place a of the cell and the registers r2 after it
def Raw(+c: St.Ctx, +h: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Gc.Tree, +small: Bool, +a: Nat, +r2: Gc.Regs) -> Data:
  +k = M.len(ws)
  +n2 = Hp.New.add(small, Gc.Spot{a, k}, new)
  +o2 = Hp.Old.add(small, Gc.Spot{a, k}, old)
  +m2 = Nt.Mem.put(ws, m, a)
  +d = Nt.Cell.is_data(t, ws)
  Gc.And({Nt.State.cell(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), t, ws) == Nt.Made{Nt.Wd.ptr{t, d, a, True{}}, Hp.State.of(m2, r2, St.C.g(c))} : Nt.Made},
    Gc.And(Hp.Live(St.C.y(c), St.C.l(c), St.C.max(c), r2, St.C.g(c), n2, o2), Gc.And(Ah.Keeps(m, new, old, m2, n2, o2), Ah.Holds(Gc.Tree.cell{t, d, xs}, m2, n2, o2, Nt.Wd.ptr{t, d, a, True{}}))))

def Celled(+c: St.Ctx, +h: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +st: B.Stack(), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Gc.Tree) -> Data:
  +k = M.len(ws)
  +m2 = Nt.Mem.put(ws, m, h)
  +d = Nt.Cell.is_data(t, ws)
  Hp.Ex(St.Spots(), n2 => Hp.Ex(St.Spots(), o2 => Gc.And({Nt.State.cell(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), t, ws) == Nt.Made{Nt.Wd.ptr{t, d, h, True{}}, Hp.State.of(m2, St.Rg(c, Nat.add(k, h)), St.C.g(c))} : Nt.Made},
    Gc.And(St.Inv(c, Nat.add(k, h), m2, n2, o2, st), Ah.Holds(Gc.Tree.cell{t, d, xs}, m2, n2, o2, Nt.Wd.ptr{t, d, h, True{}})))))

def cell.of(+c: St.Ctx, +h: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +st: B.Stack(), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Gc.Tree, +small: Bool, +keeps: Ah.Keeps(St.C.m0(c), St.C.new(c), St.C.old(c), m, new, old), +room: St.Room(c, new, old), +rest: St.Rest(c, m, new, old, st), +ll: Gc.Le(St.Len(st), St.C.n(c)), +lo: Gc.Le(St.C.hp(c), h), +hi: Gc.Le(Nat.add(M.len(ws), h), Nat.add(St.C.n(c), St.C.hp(c))),
  r: Raw(c, h, m, new, old, t, ws, xs, small, h, St.Rg(c, Nat.add(M.len(ws), h)))) -> Celled(c, h, m, new, old, st, t, ws, xs):
  (+made, (+live, (+k, +hold))) = r
  +sp = {Gc.Spot{h, M.len(ws)} : Gc.Spot}
  +n2 = Hp.New.add(small, sp, new)
  +o2 = Hp.Old.add(small, sp, old)
  (n2, (o2, (made, (((live, (Ah.keeps.trans(St.C.m0(c), St.C.new(c), St.C.old(c), m, new, old, Nt.Mem.put(ws, m, h), n2, o2, keeps, k), room.add(small, c, h, M.len(ws), new, old, spot.off(c, h, M.len(ws), lo, hi, St.heap.stack(c)), room))),
    St.rest.off(c, ws, h, m, new, old, n2, o2, st, k, St.off.in(ws, h, St.C.n(c), St.C.hp(c), St.C.rows(c), St.C.a(c), lo, hi, St.row.heap(c)), St.off.in(ws, h, St.C.n(c), St.C.hp(c), St.C.kn(c), St.C.t(c), lo, hi, St.kid.heap(c)),
      K.le.trans(St.Lo(c), St.C.hp(c), h, St.min.le(St.C.hp(c), St.C.s(c)), lo), stack.off(c, ws, h, St.Len(st), ll, lo, hi, St.heap.stack(c)), rest)), hold))))

# FACT: a new cell
def cell(+c: St.Ctx, +h: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +st: B.Stack(), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Gc.Tree, +ll: Gc.Le(St.Len(st), St.C.n(c)), +lo: Gc.Le(St.C.hp(c), h), +hi: Gc.Le(Nat.add(M.len(ws), h), Nat.add(St.C.n(c), St.C.hp(c))), +hall: Ah.Holds.all(xs, m, new, old, ws), +shape: Hp.Cell.shape(t, ws), inv: St.Inv(c, h, m, new, old, st)) -> Celled(c, h, m, new, old, st, t, ws, xs):
  ((+live, (+keeps, +room)), +rest) = inv
  +rh = St.Rg(c, h)
  +k = M.len(ws)
  +small = Hp.Regs.is_small(St.C.y(c), rh)
  +top = {(%Equal.sym(Nat, Gc.Regs.hp(rh), h, St.at.hp(St.C.r(c), h)) : Gc.Le(Nat.add(k, _), Hp.Regs.most(St.C.y(c), rh)); %Equal.sym(Nat, Hp.Regs.most(St.C.y(c), rh), Hp.Regs.most(St.C.y(c), St.C.r(c)), St.at.most(St.C.r(c), St.C.y(c), h)) : Gc.Le(Nat.add(k, h), _);
    K.le.trans(Nat.add(k, h), Nat.add(St.C.n(c), St.C.hp(c)), Hp.Regs.most(St.C.y(c), St.C.r(c)), hi, St.most(c))) : Gc.Le(Nat.add(k, Gc.Regs.hp(rh)), Hp.Regs.most(St.C.y(c), rh))}
  cell.of(c, h, m, new, old, st, t, ws, xs, small, keeps, room, rest, ll, lo, hi,
    (%St.at.hp(St.C.r(c), h) : Raw(c, h, m, new, old, t, ws, xs, small, _, St.Rg(c, Nat.add(k, _))); %St.at.at(St.C.r(c), h, Nat.add(k, Gc.Regs.hp(rh))) : Raw(c, h, m, new, old, t, ws, xs, small, Gc.Regs.hp(rh), _);
      Ah.cell(St.C.y(c), St.C.fit(c), St.C.l(c), St.C.max(c), m, rh, St.C.g(c), new, old, live, t, ws, xs, hall, shape, top)))
