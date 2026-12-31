# roles: the two functions of a role that collect
# ===============================================
#
# collect.run: Fun.collect of collect.bend after its first part, up to what the role does then. alloc.run: Fun.alloc.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_code.bend as Cd
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as By
import ../../../../Compiler/Runtime/proofs/gc_alloc.bend as Al
import ../../../../Compiler/Runtime/proofs/gc_room.bend as Rm
import ../../../../Compiler/Runtime/proofs/gc_major.bend as Mj
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Gc
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/proofs/gc_tidy.bend as Ti
import ../slots.bend as Ss
import ../collect.bend as Co
import ./slots_table.bend as T
import ./collect_run.bend as Cr
import ./collect_heap.bend as Ch
import ./collect_mid.bend as Cm
import ./collect_keeps.bend as Ck
import ./collect_does.bend as Cd2

def Ws() -> Data:
  List<&2, Nt.Wd>

# What both need
# --------------

def used.end(+y: Rt.Layout, +s: Ss.Slots, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +k: Nat, +u: Nat, heap: Ck.Heap(y, r, g, new, old, k), sl: Ck.Slots(y, s, m, u)) -> Sp.Le(u, Sp.Regs.end(r)):
  (_, (fit, _)) = heap
  (_, (_, vt)) = sl
  +v = Ss.Slots.values(s)
  K.le.trans(u, Rt.Layout.start(y), Sp.Regs.end(r), K.le.trans(u, Nat.add(u, v), Rt.Layout.start(y), K.le.add(u, v), vt), K.le.trans(Rt.Layout.start(y), Rt.Layout.old(y), Sp.Regs.end(r), K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), Cd2.old.end(y, r, new, old, fit)))

def fine.of(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +u: Nat, heap: Ck.Heap(y, r, g, new, old, k), +l32: Sp.Le(32n, Ss.Slots.values(s)), +ue: Sp.Le(u, Sp.Regs.end(r))) -> Cm.Fine(4n+k, fs, s, u):
  (_, (_, (pg, (ok, much)))) = heap
  Cd2.fine.of(y, s, k, fs, core, g, u, Sp.Regs.end(r), pg, ok, much, l32, ue)

def slots.low(-y: Rt.Layout, +s: Ss.Slots, -m: Ws(), -u: Nat, sl: Ck.Slots(y, s, m, u)) -> Sp.Le(32n, Ss.Slots.values(s)):
  (_, (l, _)) = sl
  l

def slots.used(-y: Rt.Layout, -s: Ss.Slots, -m: Ws(), -u: Nat, sl: Ck.Slots(y, s, m, u)) -> T.Used(m, u):
  (e, _) = sl
  e

def fine.both(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +u: Nat, +heap: Ck.Heap(y, r, g, new, old, k), +sl: Ck.Slots(y, s, m, u)) -> Cm.Fine(4n+k, fs, s, u):
  fine.of(y, s, k, fs, core, r, g, new, old, u, heap, slots.low(y, s, m, u, sl), used.end(y, s, m, r, g, new, old, k, u, heap, sl))

# Rt.collect of a role
# --------------------

def ask.small(-n: Nat, +a: Nat, h: Ck.Asks(n, a)) -> {Nt.Nat.fits(a) == True{} : Bool}:
  (_, small) = h
  Ft.fits.le(a, Sp.Ask.most(), small)

def ask.le(-n: Nat, -a: Nat, h: Ck.Asks(n, a)) -> Sp.Le(a, U32.to_nat(Sp.Ask.most())):
  (_, small) = h
  small

def ask.few(-n: Nat, -a: Nat, h: Ck.Asks(n, a)) -> Gc.Few(Ck.Lq(), n):
  (few, _) = h
  few

def Ls(+ws: Ws(), +a: Nat, +f: Nt.Fn) -> Ws():
  Cd.Ls(ws, a, f, [])

def len.ls(+ws: Ws(), +a: Nat, +f: Nt.Fn, +n: Nat, +len: {Nv.Wds.length(ws) == n : Nat}) -> {Nv.Wds.length(Ls(ws, a, f)) == 2n+n : Nat}:
  Lo.len.two(ws, n, Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}, len)

def words.len(+s: Ss.Slots, +m: Ws(), +r: Sp.Regs, +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, h: Ck.Holds(s, m, r, new, old, ws, xs, z, vs)) -> {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat}:
  (hx, _) = h
  Hp.holds.count(xs, m, new, old, ws, hx)

def put.one(+q: Nat, +j: Nat, +c: Nt.Ins, +m: Ws(), +ws: Ws(), +a: Nat, +f: Nt.Fn, +n: Nat, +len: {Nv.Wds.length(ws) == n : Nat}, +fs: Cr.Fs(), +top: Nat, +r: Sp.Regs, +h: Hp.Eng, +end: Nat, +res: Nt.Res, +ends: Cr.Ends(h, end), +le: Sp.Le(Nat.add(n, top), end), +two: Sp.Le(2n, top),
  rest: D.Does(c, q, Nt.Wds.snoc(Ls(ws, a, f), Nt.Wd.adr{top}), Cr.St(Nt.Mem.put(ws, m, top), r, h), fs, res)) -> D.Does(Rt.Ins.save(n, Rt.L(2n+n), 0n, c), q, Nt.Wds.snoc(Ls(ws, a, f), Nt.Wd.adr{top}), Cr.St(m, r, h), fs, res):
  +l1 = Nt.Wds.snoc(Ls(ws, a, f), Nt.Wd.adr{top})
  +at = {Cd2.is.next(Ls(ws, a, f), Nt.Wd.adr{top}, 2n+n, len.ls(ws, a, f, n, len)) : Cm.Is(l1, 2n+n, Nt.Wd.adr{top})}
  %len : D.Does(Rt.Ins.save(_, Rt.L(2n+n), 0n, c), q, l1, Cr.St(m, r, h), fs, res)
  Cr.save.does(ws, q, 2n+n, 0n, c, l1, m, r, h, fs, res, top, end, ends, at, (%Equal.sym(Ws(), l1, Cd.Ls(ws, a, f, [Nt.Wd.adr{top}]), Cd.snoc.one(ws, a, f, Nt.Wd.adr{top})) : Lo.Gets(_, 0n, ws); Lo.gets.app(ws, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}, Nt.Wd.adr{top}])),
    (%Equal.sym(Nat, Nv.Wds.length(ws), n, len) : Sp.Le(Nat.add(_, top), end); le), two, rest)

def puts(+q: Nat, +s: Ss.Slots, +room: Nt.Exp, +c: Nt.Ins, +m: Ws(), +ws: Ws(), +a: Nat, +f: Nt.Fn, +n: Nat, +len: {Nv.Wds.length(ws) == n : Nat}, +fs: Cr.Fs()) ->
  Cd2.Puts(False{}, q, 2n+n, n, s, room, Nt.Status.memory(), c, Rt.Ins.save(n, Rt.L(2n+n), 0n, Cm.Code(False{}, 2n+n, n, s, room, Nt.Status.memory(), c)), Ls(ws, a, f), m, ws, fs):
  +top => +r => +h => +end => +res => ends => le => two => rest =>
    put.one(q, 2n+n, Cm.Code(False{}, 2n+n, n, s, room, Nt.Status.memory(), c), m, ws, a, f, n, len, fs, top, r, h, end, res, ends, le, two, rest)

# LEMMA: the run of the code ends with a result of which P holds, when that is so of its ends: there is no more memory, or
# the code c goes on. a: how many words the function asks for; e more are there then
def collect.run(-P: Nt.Res -> Data, +y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: Ck.Arrs(), +a: Nat, +f: Nt.Fn, +e: Nat, +c: Nt.Ins,
  +heap: Ck.Heap(y, r, g, new, old, k), +hold: Ck.Holds(s, m, r, new, old, ws, xs, z, vs), +arr: Ck.Arrays(m, g, xs, z, vs, ds), +sl: Ck.Slots(y, s, m, Sp.Tree.count(vs)), +asks: Ck.Asks(Sp.Tree.count(Ch.Roots(xs, z, vs)), Nat.add(e, a)),
  full: Cd2.Full(P, y, g, Nt.Status.memory()), goes: Cd2.Goes(P, y, s, 4n+k, fs, m, g, xs, z, vs, ds, Nat.add(e, a), Ls(ws, a, f), c)) -> Cd2.Ends(P, Cd2.Code(Sp.Tree.count(xs), s, e, c), 4n+k, Ls(ws, a, f), Cr.St(m, r, g), fs):
  +n = Sp.Tree.count(xs)
  +u = Sp.Tree.count(vs)
  +ls = Ls(ws, a, f)
  +len = words.len(s, m, r, new, old, ws, xs, z, vs, hold)
  +fz = Cd2.size.fits(xs, z, vs, ask.few(Sp.Tree.count(Ch.Roots(xs, z, vs)), Nat.add(e, a), asks))
  Cd2.both.of(P, False{}, k, 2n+n, xs, z, vs, Unit{}, y, s, Cd2.Room(e, n), Nt.Status.memory(), c, Cd2.Code.save(n, s, e, c), ls, len.ls(ws, a, f, n, len), m, r, g, ws, fs, ds, fine.both(y, s, k, fs, core, m, r, g, new, old, u, heap, sl), Nat.add(e, a),
    slots.used(y, s, m, u, sl), slots.low(y, s, m, u, sl), Cd2.size.first(y, s, m, r, g, new, old, k, ls, n, u, heap, sl, fz), puts(4n+k, s, Cd2.Room(e, n), c, m, ws, a, f, n, len, fs),
    +t => +top => Cd2.room.at(e, n, a, ask.small(Sp.Tree.count(Ch.Roots(xs, z, vs)), Nat.add(e, a), asks), t, Cm.Ls1(Nt.Wds.snoc(ls, Nt.Wd.adr{top})), Cm.is.snoc(Nt.Wds.snoc(ls, Nt.Wd.adr{top}), Nt.Wd.num{0n}, n, Nt.Wd.num{a}, Cm.is.snoc(ls, Nt.Wd.adr{top}, n, Nt.Wd.num{a}, Lo.local(ws, n, 0n, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}], len)))),
    full, goes, Ck.out.run(y, s, k, fs, core, m, r, g, new, old, ws, xs, z, vs, ds, Nat.add(e, a), heap, hold, arr, sl, asks))

# FACT: Fun.collect has this code after its first part
def collect.code(-b: Nat, -s: Ss.Slots, -more: Nat -> Nat, -first: Nt.Ins -> Nt.Ins, -on: Nat -> Nat -> Nt.Exp -> Nt.Ins, -n: Nat) -> {Co.Fun.collect(b, s, more, first, on, n) == Rt.Def(Sl.Rt.collect(n), 2n+n, first(Cd2.Code(n, s, more(n), on(b, n, Rt.L(4n+n))))) : Nt.Fun}:
  {==}

# A row
# -----

# the words that the row asks for, and the code that takes the first of them
def Exp.room() -> Nt.Exp:
  Nt.Exp.op{Nt.Op.add{}, Nt.Exp.op{Nt.Op.add{}, Rt.L(0n), Rt.L(0n)}, Rt.L(1n)}

def Code.row() -> Nt.Ins:
  Nt.Ins.let{Rt.Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(6n), Rt.L(1n)), Nt.Ins.ret{Rt.L(6n)}}}

def Ls.row(+b: Nat) -> Ws():
  [Nt.Wd.num{b}, Nt.Wd.num{Nt.Byte.words(b)}]

def room.exp(+b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), t: Nt.State, +w: Nt.Wd) -> {Nt.State.exp(t, Exp.room(), Cm.Ls1(Nt.Wds.snoc(Ls.row(b), w))) == Some{Nt.Wd.num{Sp.Alloc.words(b)}} : Maybe<&2, Nt.Wd>}:
  match t:
    case Nt.State{_, _, _, _, _}:
      +ask = Sp.Ask.most()
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{b}, Nt.Wd.num{b}), Some{Nt.Wd.num{Nat.add(b, b)}}, O.add(b, b, Ft.fits.le(Nat.add(b, b), ask, By.sum.two(b, U32.to_nat(ask), small)))) :
        {Nt.Exp.op.run(Nt.Op.add{}, _, Some{Nt.Wd.num{Nt.Byte.words(b)}}) == Some{Nt.Wd.num{Sp.Alloc.words(b)}} : Maybe<&2, Nt.Wd>}
      O.add(Nat.add(b, b), Nt.Byte.words(b), Ft.fits.le(Sp.Alloc.words(b), ask, small))

# a row of at least one byte, and not too long; and the room of the nursery is not less than for the shortest one and 3 words
def Ask(+y: Rt.Layout, +b: Nat) -> Data:
  Sp.And(Sp.Le(b, Rt.Layout.input(y)), Sp.And(Sp.Le(1n, b), Sp.Le(4n, Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y)))))

def ask.input(+y: Rt.Layout, +b: Nat, h: Ask(y, b)) -> Sp.Le(b, Rt.Layout.input(y)):
  (a, _) = h
  a

# the row of b bytes is at hp, before Reg.hp, and there is room behind it: 3 words, and 2 for each byte
def Behind(+y: Rt.Layout, +r: Sp.Regs, +b: Nat, +hp: Nat) -> Data:
  Sp.And(Sp.Regs.room(r, 3n), Sp.And(Sp.Le(Rt.Layout.start(y), hp), Sp.And(Sp.Le(Nat.add(Nt.Byte.words(b), hp), Sp.Regs.hp(r)), Sp.Regs.room(r, Nat.add(b, b)))))

# the row of b bytes is at hp, in no cell, and all that the role has is there
def Row(+y: Rt.Layout, +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +z: Sp.Tree, +vs: Sp.Tree, +ds: Ck.Arrs(), +b: Nat, +hp: Nat, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng) -> Data:
  Hp.Ex(Ch.Spots(), cs => Hp.Ex(Ck.Arrs(), es => Hp.Ex(Nat, at => Hp.Ex(Nt.Wd, w => Sp.And(Sp.Regs.fit(y, r, Nil{}, cs), Sp.And({Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(En.Grown(g0, g), Sp.And(Ck.Spans(r),
    Sp.And(A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), es, Hp.Eng.max(g0)), Sp.And({Sp.Regs.next(r) == w : Nt.Wd}, Sp.And(Ch.After(Sp.Tree.nil{}, z, vs, ds, es, m, cs, at, w, Ss.Slots.values(s)), Sp.And(Ck.Lows(s, m0, m),
      Sp.And(Sp.Le(Nat.add(Nt.Byte.words(b), hp), Sp.Regs.end(r)), Sp.And(Hp.Spots.apart(cs, hp, Nt.Byte.words(b)), Behind(y, r, b, hp))))))))))))))))

def RowEnds(+y: Rt.Layout, +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +z: Sp.Tree, +vs: Sp.Tree, +ds: Ck.Arrs(), +b: Nat, +res: Nt.Res) -> Data:
  Sp.Alt(Hp.Ex(Nt.State, t => Sp.And({res == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}, Cd2.Stopped(y, g0, t))),
    Hp.Ex(Nat, hp => Hp.Ex(Ws(), m => Hp.Ex(Sp.Regs, r => Hp.Ex(Hp.Eng, g => Sp.And({res == Nt.Res.ret{Nt.Wd.adr{hp}, Cr.St(m, r, g)} : Nt.Res}, Row(y, s, m0, g0, z, vs, ds, b, hp, m, r, g)))))))

def hp.exp(+m: Ws(), r: Sp.Regs, +g: Hp.Eng, +ls: Ws()) -> {Nt.State.exp(Cr.St(m, r, g), Rt.Reg(Nt.Reg.hp()), ls) == Some{Nt.Wd.adr{Sp.Regs.hp(r)}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def at.regs(r: Sp.Regs, +w: Nt.Wd, +a: Nat) -> Sp.And({Sp.Regs.end(Hp.Regs.at(Hp.Regs.keep(r, w), a)) == Sp.Regs.end(Hp.Regs.keep(r, w)) : Nat}, {Sp.Regs.next(Hp.Regs.at(Hp.Regs.keep(r, w), a)) == w : Nt.Wd}):
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      ({==}, {==})

def spans.at(r: Sp.Regs, -a: Nat, h: Ck.Spans(r)) -> Ck.Spans(Hp.Regs.at(r, a)):
  match r h:
    case Sp.Regs{_, _, _, _, _, _, _, _} h:
      h

def room.most(+y: Rt.Layout, r: Sp.Regs, +w: Nat, +a: Nat, +le: Sp.Le(w, a), h: Sp.Regs.room(r, a)) -> Sp.Le(Nat.add(w, Sp.Regs.hp(r)), Hp.Regs.most(y, r)):
  match r h:
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _} +h:
      L.lin([w, a, hp, lim, Rt.Layout.spare(y)], L.P{L.V{0n}, L.V{2n}}, L.P{L.V{4n}, L.V{3n}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (le, (h, Unit{})), {==})

def apart.old(-y: Rt.Layout, -r: Sp.Regs, -cs: Ch.Spots(), -a: Nat, -n: Nat, h: Sp.And(Sp.Le(Nat.add(2n, Rt.Bottom.frame()), a), Sp.And(Hp.Spots.apart(Nil{}, a, n), Hp.Spots.apart(cs, a, n)))) -> Hp.Spots.apart(cs, a, n):
  (_, (_, o)) = h
  o

# 3 words more than the row
def three.more(+w: Nat, +p: Nat, +hp: Nat, +lim: Nat, +h: Sp.Le(Nat.add(Nat.add(w, Nat.add(2n+p, 2n+p)), hp), lim)) -> Sp.Le(3n+Nat.add(w, hp), lim):
  L.lin([w, p, hp, lim], L.P{L.C{3n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.P{L.V{0n}, L.P{L.P{L.C{2n}, L.V{1n}}, L.P{L.C{2n}, L.V{1n}}}}, L.V{2n}}, L.V{3n}}], (h, Unit{}), {==})

def three.one(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +hp: Nat, +lim: Nat, +ns: Sp.Le(4n, Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y))), h: Sp.Alt(Sp.And({hp == Rt.Layout.start(y) : Nat}, {lim == Rt.Layout.lim(y) : Nat}), Sp.Le(1n+Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y)), 3n))) -> Sp.Le(4n+hp, lim):
  match h:
    case Inl{Tuple{e, f}}:
      +sp = Mj.fine.spare(y, fine)
      %Equal.sym(Nat, hp, Rt.Layout.start(y), e) : Sp.Le(4n+_, lim)
      %Equal.sym(Nat, lim, Rt.Layout.lim(y), f) : Sp.Le(4n+Rt.Layout.start(y), _)
      Rm.small.fits(4n, Rt.Layout.spare(y), Rt.Layout.nursery(y), Rt.Layout.start(y), Rt.Layout.lim(y), Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y)), ns, K.le.sub(Rt.Layout.spare(y), Rt.Layout.nursery(y), sp), Wr.lim.eq(y, fine))
    case Inr{+big}:
      K.ff(Sp.Le(4n+hp, lim), K.le.trans(5n, 1n+Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y)), 3n, ns, big))

def three.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), r: Sp.Regs, b: Nat, some: Sp.Le(1n, b), +ns: Sp.Le(4n, Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y))), room: Sp.Regs.room(r, Sp.Alloc.words(b)), wide: Rm.Wide(y, r, Sp.Alloc.words(b))) -> Sp.Regs.room(Hp.Regs.at(r, Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r))), 3n):
  match r b some room wide:
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _} 0n e _ _:
      K.ff(Sp.Le(3n+Nat.add(Nt.Byte.words(0n), hp), lim), e)
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _} 1n+0n _ _ wide:
      three.one(y, fine, hp, lim, ns, wide)
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _} 1n+(1n+(+p)) _ room _:
      three.more(Nt.Byte.words(2n+p), p, hp, lim, room)

def row.does(+q: Nat, +ls: Ws(), +b: Nat, +e1: Cm.Is(ls, 1n, Nt.Wd.num{Nt.Byte.words(b)}), +e6: {Nv.Wds.length(ls) == 6n : Nat}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +fs: Cr.Fs(), +f: {Nt.Nat.fits(Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r))) == True{} : Bool}) ->
  D.Does(Code.row(), q, ls, Cr.St(m, r, g), fs, Nt.Res.ret{Nt.Wd.adr{Sp.Regs.hp(r)}, Cr.St(m, Hp.Regs.at(r, Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r))), g)}):
  +hp = Sp.Regs.hp(r)
  +a = Nat.add(Nt.Byte.words(b), hp)
  +l1 = Nt.Wds.snoc(ls, Nt.Wd.adr{hp})
  +i6 = {Cd2.is.next(ls, Nt.Wd.adr{hp}, 6n, e6) : Cm.Is(l1, 6n, Nt.Wd.adr{hp})}
  +i1 = {Cm.is.snoc(ls, Nt.Wd.adr{hp}, 1n, Nt.Wd.num{Nt.Byte.words(b)}, e1) : Cm.Is(l1, 1n, Nt.Wd.num{Nt.Byte.words(b)})}
  (Nt.Wd.adr{hp}, (hp.exp(m, r, g, ls), (Nt.Wd.adr{a},
    ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(l1, 6n), Some{Nt.Wd.adr{hp}}, i6) : {Nt.Exp.op.run(Nt.Op.plus{}, _, Nt.Wds.get(l1, 1n)) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>};
        %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(l1, 1n), Some{Nt.Wd.num{Nt.Byte.words(b)}}, i1) : {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{hp}}, _) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}; O.plus(hp, Nt.Byte.words(b), f)),
      (%Equal.sym(Nt.State, Nt.State.set(Cr.St(m, r, g), Nt.Reg.hp(), Nt.Wd.adr{a}), Cr.St(m, Hp.Regs.at(r, a), g), Hp.set.hp(m, r, g, a)) : D.Does(Nt.Ins.ret{Rt.L(6n)}, q, l1, _, fs, Nt.Res.ret{Nt.Wd.adr{hp}, Cr.St(m, Hp.Regs.at(r, a), g)});
        (Nt.Wd.adr{hp}, (i6, {==})))))))

def three.ask(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +r: Sp.Regs, +b: Nat, ask: Ask(y, b), room: Sp.Regs.room(r, Sp.Alloc.words(b)), wide: Rm.Wide(y, r, Sp.Alloc.words(b))) -> Sp.Regs.room(Hp.Regs.at(r, Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r))), 3n):
  (_, (some, ns)) = ask
  three.of(y, fine, r, b, some, ns, room, wide)

def hp.start(+y: Rt.Layout, r: Sp.Regs, +new: Ch.Spots(), +old: Ch.Spots(), h: Sp.Regs.fit(y, r, new, old)) -> Sp.Le(Rt.Layout.start(y), Sp.Regs.hp(r)):
  match r h:
    case Sp.Regs{+hp, +lim, +from, +to, +top, _, +end, _} Inl{Tuple{_, Tuple{fn, _}}}:
      Wr.fit.le(new, Rt.Layout.start(y), hp, fn)
    case Sp.Regs{+hp, +lim, +from, +to, +top, _, +end, _} Inr{Tuple{_, Tuple{_, Tuple{fo, _}}}}:
      K.le.trans(Rt.Layout.start(y), Rt.Layout.old(y), hp, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), Wr.old.le(from, to, old, Rt.Layout.old(y), hp, fo))

def behind.of(+y: Rt.Layout, r: Sp.Regs, +b: Nat, three: Sp.Regs.room(Hp.Regs.at(r, Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r))), 3n), st: Sp.Le(Rt.Layout.start(y), Sp.Regs.hp(r)), room: Sp.Regs.room(r, Sp.Alloc.words(b))) -> Behind(y, Hp.Regs.at(r, Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r))), b, Sp.Regs.hp(r)):
  match r three st room:
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _} three st +room:
      +w = Nt.Byte.words(b)
      (three, (st, (K.le.refl(Nat.add(w, hp)), L.lin([w, b, hp, lim], L.P{L.P{L.V{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}, L.V{2n}}, L.V{3n}}], (room, Unit{}), {==}))))

def row.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +z: Sp.Tree, +vs: Sp.Tree, +ds: Ck.Arrs(), +b: Nat, +ask: Ask(y, b), +q: Nat, +fs: Cr.Fs(), +top: Nat, +at: Nat, +m: Ws(), +rg: Sp.Regs, +g: Hp.Eng, +w: Nt.Wd,
  new: Ck.New(y, s, m0, g0, Sp.Tree.nil{}, z, vs, ds, Sp.Alloc.words(b), m, rg, g, w, at)) ->
  Cd2.Ends(res => RowEnds(y, s, m0, g0, z, vs, ds, b, res), Code.row(), q, Nt.Wds.snoc(Cm.Ls2(Nt.Wds.snoc(Ls.row(b), Nt.Wd.adr{top}), Nt.Wd.adr{at}), Nt.Wd.num{0n}), Cr.St(m, Hp.Regs.keep(rg, w), g), fs):
  (+cs, (+es, (+fit, (+pg, (+ok, (+gr, ((+room, wide), ((sp, _), (fl, (after, (lows, _))))))))))) = new
  +r = Hp.Regs.keep(rg, w)
  +hp = Sp.Regs.hp(r)
  +wb = Nt.Byte.words(b)
  +a = Nat.add(wb, hp)
  +end = Sp.Regs.end(r)
  +le = {room.most(y, r, wb, Sp.Alloc.words(b), K.le.add(wb, Nat.add(b, b)), room) : Sp.Le(a, Hp.Regs.most(y, r))}
  +ae = K.le.trans(a, Hp.Regs.most(y, r), end, le, L.snd(Sp.Le(4n, end), Sp.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, fine, r, Nil{}, cs, fit)))
  +ea = L.fst({Sp.Regs.end(Hp.Regs.at(r, a)) == end : Nat}, {Sp.Regs.next(Hp.Regs.at(r, a)) == w : Nt.Wd}, at.regs(rg, w, a))
  +en = L.snd({Sp.Regs.end(Hp.Regs.at(r, a)) == end : Nat}, {Sp.Regs.next(Hp.Regs.at(r, a)) == w : Nt.Wd}, at.regs(rg, w, a))
  (Nt.Res.ret{Nt.Wd.adr{hp}, Cr.St(m, Hp.Regs.at(r, a), g)}, (row.does(q, Nt.Wds.snoc(Cm.Ls2(Nt.Wds.snoc(Ls.row(b), Nt.Wd.adr{top}), Nt.Wd.adr{at}), Nt.Wd.num{0n}), b, {==}, {==}, m, r, g, fs, Ft.below(a, end, En.cap.of(g, end, ok, pg), ae)),
    Inr{(hp, (m, (Hp.Regs.at(r, a), (g, ({==}, (cs, (es, (at, (w, (Wr.fit.move(y, fine, r, Nil{}, cs, fit, a, L.le.up(wb, hp), le), (Equal.trans(Nat, Sp.Regs.end(Hp.Regs.at(r, a)), end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), ea, pg), (ok, (gr, (spans.at(r, a, sp), (fl, (en, (after, (lows,
      ((%Equal.sym(Nat, Sp.Regs.end(Hp.Regs.at(r, a)), end, ea) : Sp.Le(a, _); ae), (apart.old(y, r, cs, hp, wb, Hp.apart.hp(y, fine, r, Nil{}, cs, fit, hp, wb, K.le.refl(hp), Inl{le})), behind.of(y, r, b, three.ask(y, fine, r, b, ask, room, wide), hp.start(y, r, Nil{}, cs, fit), room)))))))))))))))))))))}))

# the stop of a row
def row.stop(+y: Rt.Layout, +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +z: Sp.Tree, +vs: Sp.Tree, +ds: Ck.Arrs(), +b: Nat) -> Cd2.Full(res => RowEnds(y, s, m0, g0, z, vs, ds, b, res), y, g0, Nt.Wd.none{}):
  +t => h => Inl{(t, ({==}, h))}

def alloc.does(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +vs: Sp.Tree, +ds: Ck.Arrs(), +b: Nat, +heap: Ck.Heap(y, r, g, new, old, k),
  +hold: Ck.Holds(s, m, r, new, old, Nil{}, Sp.Tree.nil{}, z, vs), +arr: Ck.Arrays(m, g, Sp.Tree.nil{}, z, vs, ds), +sl: Ck.Slots(y, s, m, Sp.Tree.count(vs)), +asks: Ck.Asks(Sp.Tree.count(Ch.Roots(Sp.Tree.nil{}, z, vs)), Sp.Alloc.words(b)), +fine: Sp.Layout.fine(y), +ask: Ask(y, b)) ->
  Cd2.Ends(res => RowEnds(y, s, m, g, z, vs, ds, b, res), Cd2.Code.first(2n, 0n, Nt.Wd.none{}, Cm.Code(True{}, 2n, 0n, s, Exp.room(), Nt.Wd.none{}, Code.row())), 4n+k, Ls.row(b), Cr.St(m, r, g), fs):
  +u = Sp.Tree.count(vs)
  +ls = Ls.row(b)
  +fz = Cd2.size.fits(Sp.Tree.nil{}, z, vs, ask.few(Sp.Tree.count(Ch.Roots(Sp.Tree.nil{}, z, vs)), Sp.Alloc.words(b), asks))
  Cd2.both.of(res => RowEnds(y, s, m, g, z, vs, ds, b, res), True{}, k, 2n, Sp.Tree.nil{}, z, vs, {==}, y, s, Exp.room(), Nt.Wd.none{}, Code.row(), Cm.Code(True{}, 2n, 0n, s, Exp.room(), Nt.Wd.none{}, Code.row()), ls, {==}, m, r, g, Nil{}, fs, ds, fine.both(y, s, k, fs, core, m, r, g, new, old, u, heap, sl), Sp.Alloc.words(b),
    slots.used(y, s, m, u, sl), slots.low(y, s, m, u, sl), Cd2.size.first(y, s, m, r, g, new, old, k, ls, 0n, u, heap, sl, fz), +top => +r1 => +h => +end => +res => _ => _ => _ => rest => rest,
    +t => +top => room.exp(b, ask.le(Sp.Tree.count(Ch.Roots(Sp.Tree.nil{}, z, vs)), Sp.Alloc.words(b), asks), t, Nt.Wd.adr{top}), row.stop(y, s, m, g, z, vs, ds, b),
    +top => +at => +m3 => +rg => +h => +w => +end => _ => _ => new2 => row.of(y, fine, s, m, g, z, vs, ds, b, ask, 4n+k, fs, top, at, m3, rg, h, w, new2),
    Ck.out.run(y, s, k, fs, core, m, r, g, new, old, Nil{}, Sp.Tree.nil{}, z, vs, ds, Sp.Alloc.words(b), heap, hold, arr, sl, asks))

def alloc.fn(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +b0: Nat, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(b0)}) == Some{Co.Fun.alloc(b0, s, y)} : Maybe<&2, Nt.Fun>}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +z: Sp.Tree, +vs: Sp.Tree, +ds: Ck.Arrs(), +b: Nat,
  +le: Sp.Le(b, Rt.Layout.input(y)), +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), h: Cd2.Ends(res => RowEnds(y, s, m, g, z, vs, ds, b, res), Cd2.Code.first(2n, 0n, Nt.Wd.none{}, Cm.Code(True{}, 2n, 0n, s, Exp.room(), Nt.Wd.none{}, Code.row())), 4n+k, Ls.row(b), Cr.St(m, r, g), fs)) ->
  RowEnds(y, s, m, g, z, vs, ds, b, Sp.Fn.run(5n+k, Nt.Fn.rt{Co.Code.alloc(b0)}, [Nt.Wd.num{b}], Cr.St(m, r, g), fs)):
  (+res, (does, p)) = h
  +wb = Nt.Byte.words(b)
  %Equal.sym(Nt.Res, Sp.Fn.run(5n+k, Nt.Fn.rt{Co.Code.alloc(b0)}, [Nt.Wd.num{b}], Cr.St(m, r, g), fs), res, D.fun.run(Co.Fun.alloc(b0, s, y), 4n+k, [Nt.Wd.num{b}], Cr.St(m, r, g), fs, res, found, {==},
    Inr{(O.less.no(Rt.Layout.input(y), b, le), (Nt.Wd.num{wb}, (O.fit.yes(Nt.Wd.num{wb}, Nt.Nat.fits(wb), Ft.fits.le(wb, Sp.Ask.most(), By.sum.one(b, U32.to_nat(Sp.Ask.most()), small))), does)))})) : RowEnds(y, s, m, g, z, vs, ds, b, _)
  p

# LEMMA: the function gives a row, or there is no more memory
def alloc.run(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +b0: Nat, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(b0)}) == Some{Co.Fun.alloc(b0, s, y)} : Maybe<&2, Nt.Fun>}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +vs: Sp.Tree, +ds: Ck.Arrs(), +b: Nat,
  +le: Ask(y, b), +heap: Ck.Heap(y, r, g, new, old, k), +hold: Ck.Holds(s, m, r, new, old, Nil{}, Sp.Tree.nil{}, z, vs), +arr: Ck.Arrays(m, g, Sp.Tree.nil{}, z, vs, ds), +sl: Ck.Slots(y, s, m, Sp.Tree.count(vs)), +few: Gc.Few(Ck.Lq(), 1n+Sp.Tree.count(vs))) ->
  RowEnds(y, s, m, g, z, vs, ds, b, Sp.Fn.run(5n+k, Nt.Fn.rt{Co.Code.alloc(b0)}, [Nt.Wd.num{b}], Cr.St(m, r, g), fs)):
  +fine = L.fst(Sp.Layout.fine(y), Sp.And(Sp.Regs.fit(y, r, new, old), Sp.And({Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Ti.Much(g, k)))), heap)
  +small = By.alloc.ask(y, fine, b, ask.input(y, b, le))
  alloc.fn(y, s, k, fs, b0, found, m, r, g, z, vs, ds, b, ask.input(y, b, le), small, alloc.does(y, s, k, fs, core, m, r, g, new, old, z, vs, ds, b, heap, hold, arr, sl, (few, small), fine, le))
