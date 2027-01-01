# roles: the reader of a block at a pair, a list and a child
# ==========================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/body.bend as B
import ../block.bend as Bl
import ./block_spec.bend as S
import ./block_items.bend as I
import ./read_good.bend as Gd
import ./read_words.bend as Rw
import ./read_state.bend as St
import ./read_ops.bend as Op
import ./read_code.bend as Rc
import ./read_take.bend as Tk
import ./read_step.bend as Sp

# A cell of the two values on top
# -------------------------------

def holds(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +va: Fl.Val, +vb: Fl.Val, +s0: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old)) -> Gc.And(Ah.Holds(Re.Tree.of(vb), m, new, old, Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))), Ah.Holds(Re.Tree.of(va), m, new, old, Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))))):
  ((_, (_, (_, (_, (hb, (ha, _)))))), _) = ok
  (hb, ha)

def inv.two(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +va: Fl.Val, +vb: Fl.Val, +s0: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old)) -> St.Inv(c, h, m, new, old, s0):
  Op.pop(c, h, m, new, old, B.Item.val{va}, s0, Op.pop(c, h, m, new, old, B.Item.val{vb}, Con{B.Item.val{va}, s0}, Sp.ok.inv(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old, ok)))

def room.two(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +va: Fl.Val, +vb: Fl.Val, +s0: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), n: St.Num(c, 2n+p, h, 1n+j, 2n+St.Len(s0))) -> Gc.And(Gc.Le(St.C.hp(c), h), Gc.And(Gc.Le(2n+h, Nat.add(St.C.n(c), St.C.hp(c))), Gc.Le(1n+St.Len(s0), St.C.n(c)))):
  (+lo, (+top, _)) = n
  (lo, (L.lin([h, St.Len(s0), j, Nat.add(St.C.n(c), St.C.hp(c))], L.P{L.C{2n}, L.V{0n}}, L.V{3n}, [L.F{L.P{L.V{0n}, L.P{L.P{L.C{2n}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}}}, L.V{3n}}], (top, Unit{}), {==}),
    L.lin([h, St.Len(s0), j, St.C.n(c), St.C.hp(c)], L.P{L.C{1n}, L.V{1n}}, L.V{3n}, [L.F{L.V{4n}, L.V{0n}}, L.F{L.P{L.V{0n}, L.P{L.P{L.C{2n}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}}}, L.P{L.V{3n}, L.V{4n}}}], (lo, (top, Unit{})), {==})))

def celled(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +va: Fl.Val, +vb: Fl.Val, +s0: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old), next: Sp.Next(c, 1n+p), +y: Fl.Val, +t: Nt.Cell, +te: {Gc.Tree.cell{t, Nt.Cell.is_data(t, [Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))]), Re.Pair.trees(Re.Tree.of(va), Re.Tree.of(vb))} == Re.Tree.of(y) : Gc.Tree}, +room: Gc.Le(1n+St.Len(s0), St.C.n(c)), +mean: Sp.Means(c, Sp.Cs(rest), Sp.Got(Con{B.Item.val{y}, s0}, Sp.Cs(rest))), runs: @+w: Nt.Wd -> @+m2: I.Mem() -> @+made: {Nt.State.cell(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), t, [Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))]) == Nt.Made{w, Hp.State.of(m2, St.Rg(c, 2n+h), St.C.g(c))} : Nt.Made} -> {Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m) == Rc.Run(c, 1n+p, 2n+h, 8n+i, 1n+Nat.add(St.Len(s0), St.C.s(c)), Nt.Wds.set(m2, Nat.add(St.Len(s0), St.C.s(c)), w)) : Nt.Res},
  h1: Op.Celled(c, h, m, new, old, s0, t, [Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))], Re.Pair.trees(Re.Tree.of(va), Re.Tree.of(vb)))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)):
  (+n2, (+o2, (+made, (+inv2, +hold)))) = h1
  +w = {Nt.Wd.ptr{t, Nt.Cell.is_data(t, [Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))]), h, True{}} : Nt.Wd}
  +m2 = Nt.Mem.put([Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))], m, h)
  Sp.move(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m), Rc.Run(c, 1n+p, 2n+h, 8n+i, 1n+Nat.add(St.Len(s0), St.C.s(c)), Nt.Wds.set(m2, Nat.add(St.Len(s0), St.C.s(c)), w)), runs(w, m2, made),
    next(1n+p, K.le.refl(1n+p), 2n+h, 8n+i, rest, j, Con{B.Item.val{y}, s0}, Nt.Wds.set(m2, Nat.add(St.Len(s0), St.C.s(c)), w), n2, o2,
      (Op.push(c, 2n+h, m2, n2, o2, s0, B.Item.val{y}, w, room, (%te : Ah.Holds(_, m2, n2, o2, w); hold), inv2), (Sp.num.two(c, 1n+p, h, j, St.Len(s0), Sp.ok.num(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old, ok)), (Sp.where.next(c, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, Sp.ok.where(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old, ok)), mean)))))

def cell.go(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +va: Fl.Val, +vb: Fl.Val, +s0: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old), next: Sp.Next(c, 1n+p), +y: Fl.Val, +t: Nt.Cell, +te: {Gc.Tree.cell{t, Nt.Cell.is_data(t, [Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))]), Re.Pair.trees(Re.Tree.of(va), Re.Tree.of(vb))} == Re.Tree.of(y) : Gc.Tree}, +shape: Hp.Cell.shape(t, [Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))]), +mean: Sp.Means(c, Sp.Cs(rest), Sp.Got(Con{B.Item.val{y}, s0}, Sp.Cs(rest))), runs: @+w: Nt.Wd -> @+m2: I.Mem() -> @+made: {Nt.State.cell(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), t, [Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))]) == Nt.Made{w, Hp.State.of(m2, St.Rg(c, 2n+h), St.C.g(c))} : Nt.Made} -> {Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m) == Rc.Run(c, 1n+p, 2n+h, 8n+i, 1n+Nat.add(St.Len(s0), St.C.s(c)), Nt.Wds.set(m2, Nat.add(St.Len(s0), St.C.s(c)), w)) : Nt.Res},
  hs: Gc.And(Ah.Holds(Re.Tree.of(vb), m, new, old, Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))), Ah.Holds(Re.Tree.of(va), m, new, old, Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))))), rm: Gc.And(Gc.Le(St.C.hp(c), h), Gc.And(Gc.Le(2n+h, Nat.add(St.C.n(c), St.C.hp(c))), Gc.Le(1n+St.Len(s0), St.C.n(c))))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)):
  match hs rm:
    case Tuple{+hb, +ha} Tuple{+lo, Tuple{+hi, +room}}:
      celled(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, ok, next, y, t, te, room, mean, runs, Op.cell(c, h, m, new, old, s0, t, [Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))], Re.Pair.trees(Re.Tree.of(va), Re.Tree.of(vb)), K.le.trans(St.Len(s0), 1n+St.Len(s0), St.C.n(c), L.le.up(1n, St.Len(s0)), room), lo, hi, (ha, (hb, Unit{})), shape, inv.two(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, ok)))

def cell(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +va: Fl.Val, +vb: Fl.Val, +s0: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old), next: Sp.Next(c, 1n+p), +y: Fl.Val, +t: Nt.Cell, +te: {Gc.Tree.cell{t, Nt.Cell.is_data(t, [Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))]), Re.Pair.trees(Re.Tree.of(va), Re.Tree.of(vb))} == Re.Tree.of(y) : Gc.Tree}, +shape: Hp.Cell.shape(t, [Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))]), +mean: Sp.Means(c, Sp.Cs(rest), Sp.Got(Con{B.Item.val{y}, s0}, Sp.Cs(rest))), runs: @+w: Nt.Wd -> @+m2: I.Mem() -> @+made: {Nt.State.cell(Hp.State.of(m, St.Rg(c, h), St.C.g(c)), t, [Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))]) == Nt.Made{w, Hp.State.of(m2, St.Rg(c, 2n+h), St.C.g(c))} : Nt.Made} -> {Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m) == Rc.Run(c, 1n+p, 2n+h, 8n+i, 1n+Nat.add(St.Len(s0), St.C.s(c)), Nt.Wds.set(m2, Nat.add(St.Len(s0), St.C.s(c)), w)) : Nt.Res}) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)):
  cell.go(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, ok, next, y, t, te, shape, mean, runs, holds(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, ok), room.two(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, Sp.ok.num(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old, ok)))

# the value on top is good
def top.good(+c: St.Ctx, +cs: B.Cells(), +y: Fl.Val, +s0: B.Stack(), +mean: Sp.Means(c, cs, Sp.Got(Con{B.Item.val{y}, s0}, cs))) -> {Gd.Good(y) == True{} : Bool}:
  K.and.l(Gd.Good(y), Gd.Stack.ok(s0), Gd.ok(cs, St.C.bn(c), St.C.kids(c), Con{B.Item.val{y}, s0}, cs, St.C.x(c), St.C.good(c), mean))

# Pairs
# -----

def low.two(+c: St.Ctx, +k: Nat) -> Gc.Le(2n, Nat.add(k, St.C.s(c))):
  K.le.trans(2n, St.C.s(c), Nat.add(k, St.C.s(c)), K.le.trans(2n, 30n, St.C.s(c), {==}, St.low.s(c)), L.le.up(k, St.C.s(c)))

def pair.q0.of(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +va: Fl.Val, +vb: Fl.Val, +s0: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 3 : U32}, +mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 3n, 0n, B.Bytes.word(b0, b1, b2, b3), Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, Sp.Cs(rest))), +g: {Gd.Good(Fl.Val.tup{Bk.Quan.Q0{}, va, vb}) == True{} : Bool}, hs: Gc.And(Ah.Holds(Re.Tree.of(vb), m, new, old, Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))), Ah.Holds(Re.Tree.of(va), m, new, old, Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c)))))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)):
  (+hb, +ha) = hs
  +t2 = K.and.l(Fl.Val.is_term(va) && Fl.Val.is_term(vb), Gd.Good(va), K.and.l(Fl.Val.is_term(va) && Fl.Val.is_term(vb) && Gd.Good(va), Gd.Good(vb), g))
  +ga = K.and.r(Fl.Val.is_term(va) && Fl.Val.is_term(vb), Gd.Good(va), K.and.l(Fl.Val.is_term(va) && Fl.Val.is_term(vb) && Gd.Good(va), Gd.Good(vb), g))
  +gb = K.and.r(Fl.Val.is_term(va) && Fl.Val.is_term(vb) && Gd.Good(va), Gd.Good(vb), g)
  +ea = Rw.data(va, m, new, old, Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), K.and.l(Fl.Val.is_term(va), Fl.Val.is_term(vb), t2), ga, ha)
  +eb = Rw.data(vb, m, new, old, Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c))), K.and.r(Fl.Val.is_term(va), Fl.Val.is_term(vb), t2), gb, hb)
  cell(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, ok, next, Fl.Val.tup{Bk.Quan.Q0{}, va, vb}, Nt.Cell.pair{Bk.Quan.Q0{}}, (%Equal.sym(Bool, Nt.Wd.is_data(Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))), Fl.Val.is_data(vb), eb) : {Gc.Tree.cell{Nt.Cell.pair{Bk.Quan.Q0{}}, _ && True{}, Re.Pair.trees(Re.Tree.of(va), Re.Tree.of(vb))} == Re.Tree.of(Fl.Val.tup{Bk.Quan.Q0{}, va, vb}) : Gc.Tree}; %Equal.sym(Bool, Fl.Val.is_data(vb) && True{}, Fl.Val.is_data(vb), K.and.t(Fl.Val.is_data(vb))) : {Gc.Tree.cell{Nt.Cell.pair{Bk.Quan.Q0{}}, _, Re.Pair.trees(Re.Tree.of(va), Re.Tree.of(vb))} == Re.Tree.of(Fl.Val.tup{Bk.Quan.Q0{}, va, vb}) : Gc.Tree}; {==}), {==}, mean, +w => +m2 => +made => Tk.pair.q0(c, 1n+p, h, i, Nat.add(St.Len(s0), St.C.s(c)), m, b0, b1, b2, b3, b4, b5, b6, b7, Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.bits(B.Bytes.word(b0, b1, b2, b3)), et, Sp.bits(U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n)), Sp.ok.site(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old, ok), Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c))), w, m2, low.two(c, St.Len(s0)), {==}, {==}, made))

def pair.q0(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +va: Fl.Val, +vb: Fl.Val, +s0: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 3 : U32}, +mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 3n, 0n, B.Bytes.word(b0, b1, b2, b3), Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, Sp.Cs(rest)))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)):
  pair.q0.of(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, ok, next, et, mean, top.good(c, Sp.Cs(rest), Fl.Val.tup{Bk.Quan.Q0{}, va, vb}, s0, mean), holds(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, ok))

def pair.q1.of(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +va: Fl.Val, +vb: Fl.Val, +s0: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 4 : U32}, +mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 4n, 0n, B.Bytes.word(b0, b1, b2, b3), Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, Sp.Cs(rest))), +g: {Gd.Good(Fl.Val.tup{Bk.Quan.Q1{}, va, vb}) == True{} : Bool}, hs: Gc.And(Ah.Holds(Re.Tree.of(vb), m, new, old, Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))), Ah.Holds(Re.Tree.of(va), m, new, old, Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c)))))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)):
  (+hb, +ha) = hs
  +t2 = K.and.l(Fl.Val.is_term(va) && Fl.Val.is_term(vb), Gd.Good(va), K.and.l(Fl.Val.is_term(va) && Fl.Val.is_term(vb) && Gd.Good(va), Gd.Good(vb), g))
  +ga = K.and.r(Fl.Val.is_term(va) && Fl.Val.is_term(vb), Gd.Good(va), K.and.l(Fl.Val.is_term(va) && Fl.Val.is_term(vb) && Gd.Good(va), Gd.Good(vb), g))
  +gb = K.and.r(Fl.Val.is_term(va) && Fl.Val.is_term(vb) && Gd.Good(va), Gd.Good(vb), g)
  +ea = Rw.data(va, m, new, old, Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), K.and.l(Fl.Val.is_term(va), Fl.Val.is_term(vb), t2), ga, ha)
  +eb = Rw.data(vb, m, new, old, Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c))), K.and.r(Fl.Val.is_term(va), Fl.Val.is_term(vb), t2), gb, hb)
  cell(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, ok, next, Fl.Val.tup{Bk.Quan.Q1{}, va, vb}, Nt.Cell.pair{Bk.Quan.Q1{}}, (%Equal.sym(Bool, Nt.Wd.is_data(Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))), Fl.Val.is_data(vb), eb) : {Gc.Tree.cell{Nt.Cell.pair{Bk.Quan.Q1{}}, Nt.Wd.is_data(Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c)))) && (_ && True{}), Re.Pair.trees(Re.Tree.of(va), Re.Tree.of(vb))} == Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, va, vb}) : Gc.Tree}; %Equal.sym(Bool, Nt.Wd.is_data(Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c)))), Fl.Val.is_data(va), ea) : {Gc.Tree.cell{Nt.Cell.pair{Bk.Quan.Q1{}}, _ && (Fl.Val.is_data(vb) && True{}), Re.Pair.trees(Re.Tree.of(va), Re.Tree.of(vb))} == Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, va, vb}) : Gc.Tree}; %Equal.sym(Bool, Fl.Val.is_data(vb) && True{}, Fl.Val.is_data(vb), K.and.t(Fl.Val.is_data(vb))) : {Gc.Tree.cell{Nt.Cell.pair{Bk.Quan.Q1{}}, Fl.Val.is_data(va) && _, Re.Pair.trees(Re.Tree.of(va), Re.Tree.of(vb))} == Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, va, vb}) : Gc.Tree}; {==}), {==}, mean, +w => +m2 => +made => Tk.pair.q1(c, 1n+p, h, i, Nat.add(St.Len(s0), St.C.s(c)), m, b0, b1, b2, b3, b4, b5, b6, b7, Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.bits(B.Bytes.word(b0, b1, b2, b3)), et, Sp.bits(U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n)), Sp.ok.site(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old, ok), Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c))), w, m2, low.two(c, St.Len(s0)), {==}, {==}, made))

def pair.q1(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +va: Fl.Val, +vb: Fl.Val, +s0: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 4 : U32}, +mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 4n, 0n, B.Bytes.word(b0, b1, b2, b3), Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, Sp.Cs(rest)))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)):
  pair.q1.of(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, ok, next, et, mean, top.good(c, Sp.Cs(rest), Fl.Val.tup{Bk.Quan.Q1{}, va, vb}, s0, mean), holds(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, ok))

def pair.q2.of(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +va: Fl.Val, +vb: Fl.Val, +s0: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 5 : U32}, +mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 5n, 0n, B.Bytes.word(b0, b1, b2, b3), Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, Sp.Cs(rest))), +g: {Gd.Good(Fl.Val.tup{Bk.Quan.Q2{}, va, vb}) == True{} : Bool}, hs: Gc.And(Ah.Holds(Re.Tree.of(vb), m, new, old, Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))), Ah.Holds(Re.Tree.of(va), m, new, old, Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c)))))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)):
  (+hb, +ha) = hs
  +t2 = K.and.l(Fl.Val.is_term(va) && Fl.Val.is_term(vb), Gd.Good(va), K.and.l(Fl.Val.is_term(va) && Fl.Val.is_term(vb) && Gd.Good(va), Gd.Good(vb), g))
  +ga = K.and.r(Fl.Val.is_term(va) && Fl.Val.is_term(vb), Gd.Good(va), K.and.l(Fl.Val.is_term(va) && Fl.Val.is_term(vb) && Gd.Good(va), Gd.Good(vb), g))
  +gb = K.and.r(Fl.Val.is_term(va) && Fl.Val.is_term(vb) && Gd.Good(va), Gd.Good(vb), g)
  +ea = Rw.data(va, m, new, old, Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), K.and.l(Fl.Val.is_term(va), Fl.Val.is_term(vb), t2), ga, ha)
  +eb = Rw.data(vb, m, new, old, Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c))), K.and.r(Fl.Val.is_term(va), Fl.Val.is_term(vb), t2), gb, hb)
  cell(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, ok, next, Fl.Val.tup{Bk.Quan.Q2{}, va, vb}, Nt.Cell.pair{Bk.Quan.Q2{}}, (%Equal.sym(Bool, Nt.Wd.is_data(Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))), Fl.Val.is_data(vb), eb) : {Gc.Tree.cell{Nt.Cell.pair{Bk.Quan.Q2{}}, Nt.Wd.is_data(Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c)))) && (_ && True{}), Re.Pair.trees(Re.Tree.of(va), Re.Tree.of(vb))} == Re.Tree.of(Fl.Val.tup{Bk.Quan.Q2{}, va, vb}) : Gc.Tree}; %Equal.sym(Bool, Nt.Wd.is_data(Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c)))), Fl.Val.is_data(va), ea) : {Gc.Tree.cell{Nt.Cell.pair{Bk.Quan.Q2{}}, _ && (Fl.Val.is_data(vb) && True{}), Re.Pair.trees(Re.Tree.of(va), Re.Tree.of(vb))} == Re.Tree.of(Fl.Val.tup{Bk.Quan.Q2{}, va, vb}) : Gc.Tree}; %Equal.sym(Bool, Fl.Val.is_data(vb) && True{}, Fl.Val.is_data(vb), K.and.t(Fl.Val.is_data(vb))) : {Gc.Tree.cell{Nt.Cell.pair{Bk.Quan.Q2{}}, Fl.Val.is_data(va) && _, Re.Pair.trees(Re.Tree.of(va), Re.Tree.of(vb))} == Re.Tree.of(Fl.Val.tup{Bk.Quan.Q2{}, va, vb}) : Gc.Tree}; {==}), {==}, mean, +w => +m2 => +made => Tk.pair.q2(c, 1n+p, h, i, Nat.add(St.Len(s0), St.C.s(c)), m, b0, b1, b2, b3, b4, b5, b6, b7, Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.bits(B.Bytes.word(b0, b1, b2, b3)), et, Sp.bits(U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n)), Sp.ok.site(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old, ok), Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c))), w, m2, low.two(c, St.Len(s0)), {==}, {==}, made))

def pair.q2(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +va: Fl.Val, +vb: Fl.Val, +s0: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 5 : U32}, +mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 5n, 0n, B.Bytes.word(b0, b1, b2, b3), Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, Sp.Cs(rest)))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)):
  pair.q2.of(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, ok, next, et, mean, top.good(c, Sp.Cs(rest), Fl.Val.tup{Bk.Quan.Q2{}, va, vb}, s0, mean), holds(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, ok))

# Lists
# -----

def Nil.no(+w: Nt.Wd) -> Data:
  {Nt.Test.run(Nt.Test.nil{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}

def leaf.nil(+k: Nt.Wd, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +w: Nt.Wd, h: Ah.Holds(Gc.Tree.leaf{k}, m, new, old, w), t: Nil.no(k)) -> Nil.no(w):
  %Equal.sym(Nt.Wd, w, k, Rw.leaf.is(k, m, new, old, w, h)) : Nil.no(_)
  t

def ptr.nil(+t: Nt.Cell, +d: Bool, +w: Nt.Wd, no: @+a: Nat -> @+u: Bool -> Nil.no(Nt.Wd.ptr{t, d, a, u}), h: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd}))) -> Nil.no(w):
  (+a, (+u, +e)) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, u}, e) : Nil.no(_)
  no(a, u)

def cell.nil.of(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +w: Nt.Wd, no: @+a: Nat -> @+u: Bool -> Nil.no(Nt.Wd.ptr{t, d, a, u}), h: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, xs}, m, w), Ah.Cell(t, d, xs, m, new, old, w))) -> Nil.no(w):
  match h:
    case Inl{Tuple{_, Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{+e, _}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : Nil.no(_)
      {==}
    case Inr{+k}: ptr.nil(t, d, w, no, Ah.pointer(t, d, xs, m, new, old, w, k))

def cell.nil(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +w: Nt.Wd, no: @+a: Nat -> @+u: Bool -> Nil.no(Nt.Wd.ptr{t, d, a, u}), h: Ah.Holds(Gc.Tree.cell{t, d, xs}, m, new, old, w)) -> Nil.no(w):
  cell.nil.of(t, d, xs, m, new, old, w, no, Ah.open(t, d, xs, m, new, old, w, h))

def term.nil(x: Fl.Val, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +w: Nt.Wd, t: {Fl.Val.is_term(x) == True{} : Bool}, h: Ah.Holds(Re.Tree.of(x), m, new, old, w)) -> Nil.no(w):
  match x t h:
    case Fl.Val.lab{+k} _ h1: leaf.nil(Nt.Wd.lab{k}, m, new, old, w, h1, {==})
    case Fl.Val.rfl{} _ h1: leaf.nil(Nt.Wd.rfl{}, m, new, old, w, h1, {==})
    case Fl.Val.opq{} _ h1: leaf.nil(Nt.Wd.opq{}, m, new, old, w, h1, {==})
    case Fl.Val.tup{+q, +x, +y} _ h1: cell.nil(Nt.Cell.pair{q}, Fl.Val.is_data(Fl.Val.tup{q, x, y}), Re.Pair.trees(Re.Tree.of(x), Re.Tree.of(y)), m, new, old, w, +a => +u => {==}, h1)
    case Fl.Val.ctor{+h0, Fl.Val.lab{_}} _ h1: leaf.nil(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.rfl{}} _ h1: leaf.nil(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.opq{}} _ h1: leaf.nil(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.tup{_, _, _}} _ h1: leaf.nil(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.ctor{_, _}} _ h1: leaf.nil(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.nat{_}} _ h1: leaf.nil(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.u32{_}} _ h1: leaf.nil(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.word{_, _}} _ h1: leaf.nil(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.odd{_}} _ h1: leaf.nil(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.fun{_, _}} _ h1: leaf.nil(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.exp{_, _}} _ h1: leaf.nil(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.nil{}} _ h1: leaf.nil(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.con{+x, +y}} _ h1: cell.nil(Nt.Cell.ctor{h0, 1n+Fl.Val.length(y)}, Fl.Val.is_data(Fl.Val.ctor{h0, Fl.Val.con{x, y}}), Re.Val.tree(Fl.Val.con{x, y}, True{}), m, new, old, w, +a => +u => {==}, h1)
    case Fl.Val.nat{+n} _ h1: leaf.nil(Nt.Wd.nat{n}, m, new, old, w, h1, {==})
    case Fl.Val.u32{U32{+u}} _ h1: leaf.nil(Nt.Wd.u32{u}, m, new, old, w, h1, {==})
    case Fl.Val.word{+n, +x} _ h1: leaf.nil(Nt.Wd.word{n, x}, m, new, old, w, h1, {==})
    case Fl.Val.odd{+k} _ h1: leaf.nil(Nt.Wd.odd{k}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.lab{_}} _ h1: leaf.nil(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.rfl{}} _ h1: leaf.nil(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.opq{}} _ h1: leaf.nil(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.tup{_, _, _}} _ h1: leaf.nil(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.ctor{_, _}} _ h1: leaf.nil(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.nat{_}} _ h1: leaf.nil(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.u32{_}} _ h1: leaf.nil(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.word{_, _}} _ h1: leaf.nil(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.odd{_}} _ h1: leaf.nil(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.fun{_, _}} _ h1: leaf.nil(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.exp{_, _}} _ h1: leaf.nil(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.nil{}} _ h1: leaf.nil(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.con{+x, +y}} _ h1: cell.nil(Nt.Cell.fun{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(y), h0}}, Re.Val.tree(Fl.Val.con{x, y}, True{})}, m, new, old, w, +a => +u => {==}, h1)
    case Fl.Val.exp{+h0, Fl.Val.lab{_}} _ h1: leaf.nil(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.rfl{}} _ h1: leaf.nil(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.opq{}} _ h1: leaf.nil(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.tup{_, _, _}} _ h1: leaf.nil(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.ctor{_, _}} _ h1: leaf.nil(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.nat{_}} _ h1: leaf.nil(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.u32{_}} _ h1: leaf.nil(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.word{_, _}} _ h1: leaf.nil(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.odd{_}} _ h1: leaf.nil(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.fun{_, _}} _ h1: leaf.nil(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.exp{_, _}} _ h1: leaf.nil(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.nil{}} _ h1: leaf.nil(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.con{+x, +y}} _ h1: cell.nil(Nt.Cell.exp{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(y), h0}}, Re.Val.tree(Fl.Val.con{x, y}, True{})}, m, new, old, w, +a => +u => {==}, h1)
    case Fl.Val.nil{} e _: K.ff(Nil.no(w), e)
    case Fl.Val.con{_, _} e _: K.ff(Nil.no(w), e)

# a list with a value more, whose tail is not empty
def Two.ok(+va: Fl.Val, +vb: Fl.Val, +wb: Nt.Wd) -> Data:
  Gc.And(Nil.no(wb), {Gc.Tree.cell{Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(va), Re.Tree.of(vb))} == Re.Tree.of(Fl.Val.con{va, vb}) : Gc.Tree})

def Nil.is(x: Fl.Val) -> Bool:
  match x:
    case Fl.Val.nil{}: True{}
    case _: False{}

def two.ok(vb: Fl.Val, +va: Fl.Val, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +wb: Nt.Wd, no: {Nil.is(vb) == False{} : Bool}, good: {Gd.Good(vb) == True{} : Bool}, h: Ah.Holds(Re.Tree.of(vb), m, new, old, wb)) -> Two.ok(va, vb, wb):
  match vb no good h:
    case Fl.Val.lab{+k8} _ _ h1: (term.nil(Fl.Val.lab{k8}, m, new, old, wb, {==}, h1), {==})
    case Fl.Val.rfl{} _ _ h1: (term.nil(Fl.Val.rfl{}, m, new, old, wb, {==}, h1), {==})
    case Fl.Val.opq{} _ _ h1: (term.nil(Fl.Val.opq{}, m, new, old, wb, {==}, h1), {==})
    case Fl.Val.tup{+q8, +x8, +y8} _ _ h1: (term.nil(Fl.Val.tup{q8, x8, y8}, m, new, old, wb, {==}, h1), {==})
    case Fl.Val.ctor{+k8, +ws8} _ _ h1: (term.nil(Fl.Val.ctor{k8, ws8}, m, new, old, wb, {==}, h1), {==})
    case Fl.Val.nat{+n8} _ _ h1: (term.nil(Fl.Val.nat{n8}, m, new, old, wb, {==}, h1), {==})
    case Fl.Val.u32{+u8} _ _ h1: (term.nil(Fl.Val.u32{u8}, m, new, old, wb, {==}, h1), {==})
    case Fl.Val.word{+n8, +w8} _ _ h1: (term.nil(Fl.Val.word{n8, w8}, m, new, old, wb, {==}, h1), {==})
    case Fl.Val.odd{+k8} _ _ h1: (leaf.nil(Nt.Wd.odd{k8}, m, new, old, wb, h1, {==}), {==})
    case Fl.Val.fun{+f8, +ws8} _ _ h1: (term.nil(Fl.Val.fun{f8, ws8}, m, new, old, wb, {==}, h1), {==})
    case Fl.Val.exp{+f8, +ws8} _ _ h1: (term.nil(Fl.Val.exp{f8, ws8}, m, new, old, wb, {==}, h1), {==})
    case Fl.Val.nil{} e _ _: K.ft(Two.ok(va, Fl.Val.nil{}, wb), e)
    case Fl.Val.con{+d1, Fl.Val.nil{}} _ g h1: (term.nil(d1, m, new, old, wb, K.and.l(Fl.Val.is_term(d1), Gd.Good(d1), K.and.l(Fl.Val.is_term(d1) && Gd.Good(d1), True{}, g)), h1), {==})
    case Fl.Val.con{+d1, Fl.Val.lab{+k8}} _ _ h1: (cell.nil(Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(d1), Re.Tree.of(Fl.Val.lab{k8})), m, new, old, wb, +a => +u => {==}, h1), {==})
    case Fl.Val.con{+d1, Fl.Val.rfl{}} _ _ h1: (cell.nil(Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(d1), Re.Tree.of(Fl.Val.rfl{})), m, new, old, wb, +a => +u => {==}, h1), {==})
    case Fl.Val.con{+d1, Fl.Val.opq{}} _ _ h1: (cell.nil(Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(d1), Re.Tree.of(Fl.Val.opq{})), m, new, old, wb, +a => +u => {==}, h1), {==})
    case Fl.Val.con{+d1, Fl.Val.tup{+q8, +x8, +y8}} _ _ h1: (cell.nil(Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(d1), Re.Tree.of(Fl.Val.tup{q8, x8, y8})), m, new, old, wb, +a => +u => {==}, h1), {==})
    case Fl.Val.con{+d1, Fl.Val.ctor{+k8, +ws8}} _ _ h1: (cell.nil(Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(d1), Re.Tree.of(Fl.Val.ctor{k8, ws8})), m, new, old, wb, +a => +u => {==}, h1), {==})
    case Fl.Val.con{+d1, Fl.Val.nat{+n8}} _ _ h1: (cell.nil(Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(d1), Re.Tree.of(Fl.Val.nat{n8})), m, new, old, wb, +a => +u => {==}, h1), {==})
    case Fl.Val.con{+d1, Fl.Val.u32{+u8}} _ _ h1: (cell.nil(Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(d1), Re.Tree.of(Fl.Val.u32{u8})), m, new, old, wb, +a => +u => {==}, h1), {==})
    case Fl.Val.con{+d1, Fl.Val.word{+n8, +w8}} _ _ h1: (cell.nil(Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(d1), Re.Tree.of(Fl.Val.word{n8, w8})), m, new, old, wb, +a => +u => {==}, h1), {==})
    case Fl.Val.con{+d1, Fl.Val.odd{+k8}} _ _ h1: (cell.nil(Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(d1), Re.Tree.of(Fl.Val.odd{k8})), m, new, old, wb, +a => +u => {==}, h1), {==})
    case Fl.Val.con{+d1, Fl.Val.fun{+f8, +ws8}} _ _ h1: (cell.nil(Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(d1), Re.Tree.of(Fl.Val.fun{f8, ws8})), m, new, old, wb, +a => +u => {==}, h1), {==})
    case Fl.Val.con{+d1, Fl.Val.exp{+f8, +ws8}} _ _ h1: (cell.nil(Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(d1), Re.Tree.of(Fl.Val.exp{f8, ws8})), m, new, old, wb, +a => +u => {==}, h1), {==})
    case Fl.Val.con{+d1, Fl.Val.con{+e1, +e2}} _ _ h1: (cell.nil(Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(d1), Re.Tree.of(Fl.Val.con{e1, e2})), m, new, old, wb, +a => +u => {==}, h1), {==})

def two.go(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +va: Fl.Val, +vb: Fl.Val, +s0: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 13 : U32}, +mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 13n, 0n, B.Bytes.word(b0, b1, b2, b3), Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, Sp.Cs(rest))), h1: Two.ok(va, vb, Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c))))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)):
  (+nt, +te) = h1
  cell(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, ok, next, Fl.Val.con{va, vb}, Nt.Cell.con{}, te, {==}, mean, +w => +m2 => +made => Tk.list.two(c, 1n+p, h, i, Nat.add(St.Len(s0), St.C.s(c)), m, b0, b1, b2, b3, b4, b5, b6, b7, Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.bits(B.Bytes.word(b0, b1, b2, b3)), et, Sp.bits(U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n)), Sp.ok.site(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old, ok), Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c))), w, m2, low.two(c, St.Len(s0)), {==}, {==}, made, nt))

def one.go(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +va: Fl.Val, +s0: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, Con{B.Item.val{Fl.Val.nil{}}, Con{B.Item.val{va}, s0}}, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 13 : U32}, +mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 13n, 0n, B.Bytes.word(b0, b1, b2, b3), Con{B.Item.val{Fl.Val.nil{}}, Con{B.Item.val{va}, s0}}, Sp.Cs(rest))), hs: Gc.And(Ah.Holds(Re.Tree.of(Fl.Val.nil{}), m, new, old, Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))), Ah.Holds(Re.Tree.of(va), m, new, old, Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))))), rm: Gc.And(Gc.Le(St.C.hp(c), h), Gc.And(Gc.Le(2n+h, Nat.add(St.C.n(c), St.C.hp(c))), Gc.Le(1n+St.Len(s0), St.C.n(c))))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{Fl.Val.nil{}}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)):
  match hs rm:
    case Tuple{+hb, +ha} Tuple{_, Tuple{_, +room}}:
      +y = {Fl.Val.con{va, Fl.Val.nil{}} : Fl.Val}
      +nt = {(%Equal.sym(Nt.Wd, Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c))), Nt.Wd.nil{}, Rw.leaf.is(Nt.Wd.nil{}, m, new, old, Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c))), hb)) : {Nt.Test.run(Nt.Test.nil{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}) : {Nt.Test.run(Nt.Test.nil{}, Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c))), Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}}
      Sp.move(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{Fl.Val.nil{}}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m), Rc.Run(c, 1n+p, h, 8n+i, 1n+Nat.add(St.Len(s0), St.C.s(c)), Nt.Wds.set(m, Nat.add(St.Len(s0), St.C.s(c)), Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))))), Tk.list.one(c, 1n+p, h, i, Nat.add(St.Len(s0), St.C.s(c)), m, b0, b1, b2, b3, b4, b5, b6, b7, Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.bits(B.Bytes.word(b0, b1, b2, b3)), et, Sp.bits(U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n)), Sp.ok.site(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, Con{B.Item.val{Fl.Val.nil{}}, Con{B.Item.val{va}, s0}}, m, new, old, ok), Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c))), low.two(c, St.Len(s0)), {==}, {==}, nt),
        next(1n+p, K.le.refl(1n+p), h, 8n+i, rest, j, Con{B.Item.val{y}, s0}, Nt.Wds.set(m, Nat.add(St.Len(s0), St.C.s(c)), Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c)))), new, old,
          (Op.push(c, h, m, new, old, s0, B.Item.val{y}, Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c))), room, ha, inv.two(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, Fl.Val.nil{}, s0, m, new, old, ok)), (Sp.num.one(c, 1n+p, h, j, St.Len(s0), Sp.ok.num(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, Con{B.Item.val{Fl.Val.nil{}}, Con{B.Item.val{va}, s0}}, m, new, old, ok)), (Sp.where.next(c, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, Sp.ok.where(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, Con{B.Item.val{Fl.Val.nil{}}, Con{B.Item.val{va}, s0}}, m, new, old, ok)), mean)))))

def fst(-a: Data, -d: Data, h: Gc.And(a, d)) -> a:
  (x, _) = h
  x

def list.nil(vb: Fl.Val, +c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +va: Fl.Val, +s0: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), e: {Nil.is(vb) == True{} : Bool}, +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 13 : U32}, +mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 13n, 0n, B.Bytes.word(b0, b1, b2, b3), Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, Sp.Cs(rest)))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)):
  match vb e ok next mean:
    case Fl.Val.nil{} _ +o1 n1 +m1: one.go(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, s0, m, new, old, o1, n1, et, m1, holds(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, Fl.Val.nil{}, s0, m, new, old, o1), room.two(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, Fl.Val.nil{}, s0, m, new, old, Sp.ok.num(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, Con{B.Item.val{Fl.Val.nil{}}, Con{B.Item.val{va}, s0}}, m, new, old, o1)))
    case Fl.Val.lab{+k8} e1 _ _ _: K.ff(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{Fl.Val.lab{k8}}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)), e1)
    case Fl.Val.rfl{} e1 _ _ _: K.ff(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{Fl.Val.rfl{}}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)), e1)
    case Fl.Val.opq{} e1 _ _ _: K.ff(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{Fl.Val.opq{}}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)), e1)
    case Fl.Val.tup{+q8, +x8, +y8} e1 _ _ _: K.ff(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{Fl.Val.tup{q8, x8, y8}}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)), e1)
    case Fl.Val.ctor{+k8, +ws8} e1 _ _ _: K.ff(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{Fl.Val.ctor{k8, ws8}}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)), e1)
    case Fl.Val.nat{+n8} e1 _ _ _: K.ff(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{Fl.Val.nat{n8}}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)), e1)
    case Fl.Val.u32{+u8} e1 _ _ _: K.ff(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{Fl.Val.u32{u8}}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)), e1)
    case Fl.Val.word{+n8, +w8} e1 _ _ _: K.ff(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{Fl.Val.word{n8, w8}}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)), e1)
    case Fl.Val.odd{+k8} e1 _ _ _: K.ff(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{Fl.Val.odd{k8}}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)), e1)
    case Fl.Val.fun{+f8, +ws8} e1 _ _ _: K.ff(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{Fl.Val.fun{f8, ws8}}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)), e1)
    case Fl.Val.exp{+f8, +ws8} e1 _ _ _: K.ff(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{Fl.Val.exp{f8, ws8}}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)), e1)
    case Fl.Val.con{+e18, +e28} e1 _ _ _: K.ff(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{Fl.Val.con{e18, e28}}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)), e1)

def list.if(t: Bool, +c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +va: Fl.Val, +vb: Fl.Val, +s0: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +e: {Nil.is(vb) == t : Bool}, +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 13 : U32}, +mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 13n, 0n, B.Bytes.word(b0, b1, b2, b3), Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, Sp.Cs(rest)))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)):
  match t e:
    case False{} +e1:
      two.go(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, ok, next, et, mean, two.ok(vb, va, m, new, old, Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c))), e1, K.and.r(Fl.Val.is_term(va) && Gd.Good(va), Gd.Good(vb), top.good(c, Sp.Cs(rest), Fl.Val.con{va, vb}, s0, mean)),
        fst(Ah.Holds(Re.Tree.of(vb), m, new, old, Nt.Mem.get(m, 1n+Nat.add(St.Len(s0), St.C.s(c)))), Ah.Holds(Re.Tree.of(va), m, new, old, Nt.Mem.get(m, Nat.add(St.Len(s0), St.C.s(c)))), holds(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, ok))))
    case True{} +e1:
      list.nil(vb, c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, s0, m, new, old, e1, ok, next, et, mean)

# FACT: the word of a list
def list(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +va: Fl.Val, +vb: Fl.Val, +s0: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 13 : U32}, +mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 13n, 0n, B.Bytes.word(b0, b1, b2, b3), Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}, Sp.Cs(rest)))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{vb}, Con{B.Item.val{va}, s0}}), St.C.s(c)), m)):
  list.if(Nil.is(vb), c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, {==}, ok, next, et, mean)

# Children
# --------

def Kid(+x: Fl.Val, +k: Nat, +l: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +t: Nat) -> Data:
  Gc.And(Gc.Le(1n+k, l), Ah.Holds(Re.Tree.of(x), m, new, old, Nt.Mem.get(m, Nat.add(k, t))))

def Val.or(m: Maybe<&2, Fl.Val>) -> Fl.Val:
  Maybe.default(&2, Fl.Val, m, Fl.Val.nil{})

def some.val(+y: Fl.Val, +x: Fl.Val, h: {Some{y} == Some{x} : Maybe<&2, Fl.Val>}) -> {y == x : Fl.Val}:
  Equal.cong(Maybe<&2, Fl.Val>, Fl.Val, m => Val.or(m), Some{y}, Some{x}, h)

def kid.next(+x: Fl.Val, +k: Nat, +l: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +t: Nat, h: Kid(x, k, l, m, new, old, 1n+t)) -> Kid(x, 1n+k, 1n+l, m, new, old, t):
  (a, d) = h
  (a, (%K.add.succ(k, t) : Ah.Holds(Re.Tree.of(x), m, new, old, Nt.Mem.get(m, _)); d))

def kid.at(kids: B.Vals(), k: Nat, +x: Fl.Val, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +t: Nat, e: {List.get(&2, Fl.Val, kids, k) == Some{x} : Maybe<&2, Fl.Val>}, h: S.Kids.at(kids, m, new, old, t)) -> Kid(x, k, List.length(&2, Fl.Val, kids), m, new, old, t):
  match kids k e h:
    case Nil{} +k0 e1 _: K.none.some(Fl.Val, Kid(x, k0, 0n, m, new, old, t), x, e1)
    case Con{+y, +rest} 0n e1 Tuple{a, _}: (K.le.of_zero(List.length(&2, Fl.Val, rest)), (%some.val(y, x, e1) : Ah.Holds(Re.Tree.of(_), m, new, old, Nt.Mem.get(m, t)); a))
    case Con{_, +rest} 1n+(+k1) e1 Tuple{_, d}: kid.next(x, k1, List.length(&2, Fl.Val, rest), m, new, old, t, kid.at(rest, k1, x, m, new, old, 1n+t, e1, d))

def child.go(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 17 : U32}, +x: Fl.Val, +mean: Sp.Means(c, Sp.Cs(rest), Sp.Got(Con{B.Item.val{x}, st}, Sp.Cs(rest))), +kid: Kid(x, U32.to_nat(U32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)}), St.C.kn(c), m, new, old, St.C.t(c)),
  +w29: {Nt.Mem.get(m, Bl.Kids.at()) == Nt.Wd.adr{St.C.t(c)} : Nt.Wd}, sh: Rw.Shared(Re.Tree.of(x), m, new, old, Nt.Mem.get(m, Nat.add(U32.to_nat(U32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)}), St.C.t(c))))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  match kid sh:
    case Tuple{+lt, _} Tuple{+s1, +h1}:
      +w = Nt.Mem.get(m, Nat.add(U32.to_nat(U32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)}), St.C.t(c)))
      Sp.pushed(c, 1n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, 1n+p, K.le.refl(1n+p), 1n, {==}, x, Nt.Wd.with_u(w, False{}), h1, ok, mean, next,
        Tk.child(c, 1n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m, b0, b1, b2, b3, b4, b5, b6, b7, Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.bits(B.Bytes.word(b0, b1, b2, b3)), et, Sp.bits(U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n)), Sp.ok.site(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok), St.C.t(c), w,
          K.le.trans(30n, St.C.s(c), St.C.end(c), St.low.s(c), K.le.trans(St.C.s(c), Nat.add(St.C.n(c), St.C.s(c)), St.C.end(c), L.le.up(St.C.n(c), St.C.s(c)), Sp.end.s(c))), w29,
          K.le.trans(1n+Nat.add(U32.to_nat(U32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)}), St.C.t(c)), Nat.add(St.C.kn(c), St.C.t(c)), St.C.end(c), L.le.right(1n+U32.to_nat(U32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)}), St.C.kn(c), St.C.t(c), lt), St.kid.end(c)), {==}, s1))

def child.at(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 17 : U32}, +x: Fl.Val, +mean: Sp.Means(c, Sp.Cs(rest), Sp.Got(Con{B.Item.val{x}, st}, Sp.Cs(rest))), +e: {List.get(&2, Fl.Val, St.C.kids(c), U32.to_nat(U32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)})) == Some{x} : Maybe<&2, Fl.Val>}, iv: St.Inv(c, h, m, new, old, st)) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  ((+live, _), (_, (+kids, (+w29, _)))) = iv
  +kid = kid.at(St.C.kids(c), U32.to_nat(U32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)}), x, m, new, old, St.C.t(c), e, kids)
  child.go(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, next, et, x, mean, kid, w29, Rw.share(x, St.C.y(c), St.C.fit(c), St.C.l(c), St.C.max(c), m, St.Rg(c, h), St.C.g(c), new, old, live, Nt.Mem.get(m, Nat.add(U32.to_nat(U32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)}), St.C.t(c))), top.good(c, Sp.Cs(rest), x, st, mean),
    L.snd(Gc.Le(1n+U32.to_nat(U32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)}), St.C.kn(c)), Ah.Holds(Re.Tree.of(x), m, new, old, Nt.Mem.get(m, Nat.add(U32.to_nat(U32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)}), St.C.t(c)))), kid)))

def child.if(g: Maybe<&2, Fl.Val>, +c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 17 : U32}, +e: {List.get(&2, Fl.Val, St.C.kids(c), U32.to_nat(U32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)})) == g : Maybe<&2, Fl.Val>}, +mean: Sp.Means(c, Sp.Cs(rest), B.Got.val(st, Sp.Cs(rest), g))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  match g e mean:
    case Some{+x} +e1 +m1: child.at(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, next, et, x, m1, e1, Sp.ok.inv(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok))
    case None{} _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)

# FACT: the word of a child
def child(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 17 : U32}, +mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 17n, 0n, B.Bytes.word(b0, b1, b2, b3), st, Sp.Cs(rest)))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  child.if(List.get(&2, Fl.Val, St.C.kids(c), U32.to_nat(U32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)})), c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, next, et, {==}, (%Sp.bits(B.Bytes.word(b0, b1, b2, b3)) : Sp.Means(c, Sp.Cs(rest), B.Got.val(st, Sp.Cs(rest), List.get(&2, Fl.Val, St.C.kids(c), U32.to_nat(_)))); mean))
