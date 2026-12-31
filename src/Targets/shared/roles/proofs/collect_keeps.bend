# roles: a collection of a role keeps all that the role has
# =========================================================
#
# The two calls of the runtime (collect_mid.bend) end with the same trees for the words of the function, for Reg.next and
# for the values of the slots; and with the words before the values as they were.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_list.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_reach.bend as Re
import ../../../../Compiler/Runtime/proofs/gc_room.bend as Rm
import ../../../../Compiler/Runtime/proofs/gc_major.bend as Mj
import ../../../../Compiler/Runtime/proofs/gc_gather.bend as Ga
import ../../../../Compiler/Runtime/proofs/gc_reserve.bend as Rs
import ../../../../Compiler/Runtime/proofs/gc_tidy.bend as Ti
import ../../../../Compiler/Runtime/proofs/gc_olds.bend as Gw
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lows.bend as Lws
import ../../../../Compiler/Runtime/proofs/gc_kept.bend as Ke
import ../../../../Compiler/Runtime/proofs/gc_collect.bend as Cl
import ../../../../Compiler/Runtime/proofs/gc_alloc.bend as Al
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_heap.bend as Ah
import ../slots.bend as Ss
import ./slots_table.bend as T
import ./collect_run.bend as Cr
import ./collect_heap.bend as Ch
import ./collect_mid.bend as Cm

def Ws() -> Data:
  List<&2, Nt.Wd>

def Arrs() -> Data:
  List<&2, A.Blk>

def Lq() -> Sp.Lim:
  Sp.Lim.none{}

# Before it
# ---------

# the heap of the role; k: the steps
def Heap(+y: Rt.Layout, +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +k: Nat) -> Data:
  Sp.And(Sp.Layout.fine(y), Sp.And(Sp.Regs.fit(y, r, new, old), Sp.And({Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Ti.Much(g, k)))))

# the words ws hold the trees xs, Reg.next holds z, and the values of the slots hold vs
def Holds(+s: Ss.Slots, +m: Ws(), +r: Sp.Regs, +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree) -> Data:
  Sp.And(Sp.Holds.all(xs, m, new, old, ws), Sp.And(Sp.Holds(z, m, new, old, Sp.Regs.next(r)), Sp.Holds.list(vs, m, new, old, Ss.Slots.values(s))))

def Arrays(+m: Ws(), +g: Hp.Eng, +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: Arrs()) -> Data:
  Sp.And(A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)), Ke.Valid(Ch.Roots(xs, z, vs), ds))

# the slots are before the cells, and past the words with numbers
def Slots(+y: Rt.Layout, +s: Ss.Slots, +m: Ws(), +u: Nat) -> Data:
  Sp.And(T.Used(m, u), Sp.And(Sp.Le(32n, Ss.Slots.values(s)), Sp.Le(Nat.add(u, Ss.Slots.values(s)), Rt.Layout.start(y))))

# the roots are not too many, and a words are asked for
def Asks(+n: Nat, +a: Nat) -> Data:
  Sp.And(Gc.Few(Lq(), n), Sp.Le(a, U32.to_nat(Ft.Ask.wide())))

# After it
# --------

# there is no more memory
def Stop(+y: Rt.Layout, +g: Hp.Eng, +res: Nt.Res) -> Data:
  Hp.Ex(Hp.Eng, h => Hp.Ex(Nt.State, t => Sp.And({res == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}, Sp.And({Rs.State.eng(t) == h : Hp.Eng}, Sp.And(En.Grown(g, h), En.Stopped(y, g, h))))))

# the words from 2 up to the values are as they were
def Lows(+s: Ss.Slots, +m: Ws(), +n: Ws()) -> Data:
  {Hp.Mem.words(Nat.sub(Ss.Slots.values(s), 2n), n, 2n) == Hp.Mem.words(Nat.sub(Ss.Slots.values(s), 2n), m, 2n) : Ws()}

# Reg.from is an address, and not past Reg.top, which is in the memory: the function that gives rows takes the words between them
def Spans(r: Sp.Regs) -> Data:
  match r:
    case Sp.Regs{_, _, +from, _, +top, _, +end, _}:
      Sp.And({from == Nt.Wd.adr{Sp.Wd.place(from)} : Nt.Wd}, Sp.And(Sp.Le(Sp.Wd.place(from), top), Sp.Le(top, end)))

# and the words of the role, at b, are in the old space
def Sure(+y: Rt.Layout, +r: Sp.Regs, +b: Nat) -> Data:
  Sp.And(Spans(r), Sp.Le(Rt.Layout.old(y), b))

def spans.of(+y: Rt.Layout, r: Sp.Regs, +cs: Ch.Spots(), +w: Nt.Wd, h: Rm.Topped(y, r, cs), te: Sp.Le(Rm.Top(r), Sp.Regs.end(r))) -> Spans(Hp.Regs.keep(r, w)):
  match r h te:
    case Sp.Regs{_, _, +from, +to, +top, _, _, _} Tuple{Tuple{e, Tuple{_, ages}}, _} te:
      (e, (L.snd(Sp.Le(Rt.Layout.old(y), Sp.Wd.place(from)), Sp.Le(Sp.Wd.place(from), top), Wr.aged.from(cs, Rt.Layout.old(y), top, Sp.Wd.place(from), ages)), te))

# there are a words of room, and all of the nursery when that is more
def Rooms(+y: Rt.Layout, +r: Sp.Regs, +a: Nat) -> Data:
  Sp.And(Sp.Regs.room(r, a), Rm.Wide(y, r, a))

def wide.keep(-y: Rt.Layout, r: Sp.Regs, -w: Nt.Wd, -a: Nat, h: Rm.Wide(y, r, a)) -> Rm.Wide(y, Hp.Regs.keep(r, w), a):
  match r h:
    case Sp.Regs{_, _, _, _, _, _, _, _} h:
      h

# the n words at b are in the old space, which no new cell has: they are before Reg.hp, or past the end of the room
def Past(+y: Rt.Layout, +r: Sp.Regs, +n: Nat, +b: Nat) -> Data:
  Sp.And(Sp.Le(Rt.Layout.old(y), b), Sp.Alt(Sp.Le(Nat.add(n, b), Sp.Regs.hp(r)), Sp.Le(Hp.Regs.most(y, r), b)))

def past.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), r: Sp.Regs, +cs: Ch.Spots(), +n: Nat, +k: Nat, +b: Nat, +nk: Sp.Le(n, k), h: Rm.Topped(y, r, cs), +top: Sp.Le(Nat.add(k, b), Rm.Top(r)), +ob: Sp.Le(Rt.Layout.old(y), b)) -> Past(y, r, n, b):
  match r h top:
    case Sp.Regs{+hp, +lim, +from, +to, +tp, _, _, _} Tuple{_, Inl{+e}} _:
      (ob, Inr{(%Equal.sym(Nat, lim, Rt.Layout.lim(y), e) : Sp.Le(Nat.add(Rt.Layout.spare(y), _), b); (%Equal.sym(Nat, Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), Rt.Layout.old(y), Wr.lim.eq(y, fine)) : Sp.Le(_, b); ob))})
    case Sp.Regs{+hp, +lim, +from, +to, +tp, _, _, _} Tuple{_, Inr{+th}} +top:
      (ob, Inl{L.lin([n, k, b, tp, hp], L.P{L.V{0n}, L.V{2n}}, L.V{4n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (nk, (top, (th, Unit{}))), {==})})

# the role goes on with the memory m, the registers r and w in Reg.next; its words are at b
def New(+y: Rt.Layout, +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: Arrs(), +a: Nat, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +w: Nt.Wd, +b: Nat) -> Data:
  Hp.Ex(Ch.Spots(), cs => Hp.Ex(Arrs(), es => Sp.And(Sp.Regs.fit(y, Hp.Regs.keep(r, w), Nil{}, cs), Sp.And({Sp.Regs.end(Hp.Regs.keep(r, w)) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(En.Grown(g0, g),
    Sp.And(Rooms(y, Hp.Regs.keep(r, w), a), Sp.And(Sure(y, Hp.Regs.keep(r, w), b), Sp.And(A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), es, Hp.Eng.max(g0)), Sp.And(Ch.After(xs, z, vs, ds, es, m, cs, b, w, Ss.Slots.values(s)), Sp.And(Lows(s, m0, m), Past(y, r, Sp.Tree.count(xs), b))))))))))))

# the call of Rt.tidy ends as res: with the roots at b, or for want of memory
def Done(+y: Rt.Layout, +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: Arrs(), +a: Nat, +res: Nt.Res) -> Data:
  Hp.Ex(Nat, b => Hp.Ex(Ws(), m2 => Hp.Ex(Sp.Regs, r => Hp.Ex(Hp.Eng, g => Hp.Ex(Nat, end => Sp.And({res == Nt.Res.ret{Nt.Wd.adr{b}, Cr.St(m2, r, g)} : Nt.Res}, Sp.And(Cr.Ends(g, end), Sp.And(Cm.Placed(s, Sp.Tree.count(xs), Sp.Tree.count(vs), b, end),
    Sp.And(T.Used(m2, Sp.Tree.count(vs)), New(y, s, m0, g0, xs, z, vs, ds, a, Cr.Loaded(m2, Nat.add(Sp.Tree.count(xs), b), Ss.Slots.values(s), Sp.Tree.count(vs)), r, g, Nt.Mem.get(m2, Nat.add(Sp.Tree.count(xs), b)), b)))))))))) 

# the two calls. The first one gives the address at
def Out(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +ws: Ws(), +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: Arrs(), +a: Nat) -> Data:
  Sp.Alt(Stop(y, g, Rs.Reserve(4n+k, Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs)), m, r, g, fs)),
    Hp.Ex(Nat, at => Hp.Ex(Sp.Regs, r1 => Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Sp.And({Rs.Reserve(4n+k, Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs)), m, r, g, fs) == Nt.Res.ret{Nt.Wd.adr{at}, Cr.St(m, r1, h)} : Nt.Res},
      Sp.And(Cr.Ends(h, end), Sp.And(Cm.Placed(s, Sp.Tree.count(xs), Sp.Tree.count(vs), at, end),
        Sp.Alt(Stop(y, g, Ti.Tidy(4n+k, at, Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs)), a, Rs.Regs.full(r1), Cr.St(Ch.Rooted(m, ws, Sp.Regs.next(r1), Sp.Tree.count(xs), at, Ss.Slots.values(s), Sp.Tree.count(vs)), r1, h), fs)),
          Done(y, s, m, g, xs, z, vs, ds, a, Ti.Tidy(4n+k, at, Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs)), a, Rs.Regs.full(r1), Cr.St(Ch.Rooted(m, ws, Sp.Regs.next(r1), Sp.Tree.count(xs), at, Ss.Slots.values(s), Sp.Tree.count(vs)), r1, h), fs)))))))))))

# How it ends
# -----------

def size.eq(+xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree) -> {Sp.Tree.count(Ch.Roots(xs, z, vs)) == Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs)) : Nat}:
  Equal.trans(Nat, Sp.Tree.count(Ch.Roots(xs, z, vs)), Nat.add(Sp.Tree.count(xs), 1n+Sp.Tree.count(vs)), Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs)), Li.count.app(xs, Sp.Tree.con{z, vs}), K.add.succ(Sp.Tree.count(xs), Sp.Tree.count(vs)))

def sims.of(-f: Nt.Wd, -max: Nat, -ds: Arrs(), -es: Arrs(), -xs: Sp.Tree, -ys: Sp.Tree, h: Sp.And(A.Flat.is(f, es, max), Ke.Sims(xs, ys, ds, es))) -> Ke.Sims(xs, ys, ds, es):
  (_, s) = h
  s

# a word before the cells after the collection
def low.keep(+b: Nat, +q: Nat, +m: Ws(), +n: Ws(), +le: Sp.Le(1n+b, q), +h: Ah.Low(q, m, n)) -> {Nt.Mem.get(n, 2n+b) == Nt.Mem.get(m, 2n+b) : Nt.Wd}:
  Equal.cong(Ws(), Nt.Wd, ws => Nt.Mem.get(ws, 0n), Hp.Mem.words(1n, n, 2n+b), Hp.Mem.words(1n, m, 2n+b), Ch.low.words(1n, b, q, m, n, le, h))

# the topmost cells of the old space
def topped(+y: Rt.Layout, r: Sp.Regs, +cs: Ch.Spots(), h: Rm.Topped(y, r, cs), +a: Nat, +n: Nat, +le: Sp.Le(Nat.add(n, a), Rt.Layout.old(y))) -> Hp.Spots.apart(cs, a, n):
  match r h:
    case Sp.Regs{_, _, +from, +to, +top, _, _, _} Tuple{ag, _}:
      Wr.old.below(from, to, cs, Rt.Layout.old(y), top, ag, a, n, le)

# the words of the role from the save to the end
def lows.of(+y: Rt.Layout, +s: Ss.Slots, +m: Ws(), +ws: Ws(), +w: Nt.Wd, +n: Nat, +top: Nat, +u: Nat, +two: Sp.Le(2n, Ss.Slots.values(s)), +vs: Sp.Le(Ss.Slots.values(s), Rt.Layout.start(y)), +st: Sp.Le(Rt.Layout.start(y), top), +m2: Ws(), +p: Nat,
  +h: Ah.Low(Nat.sub(Rt.Layout.start(y), 2n), Ch.Rooted(m, ws, w, n, top, Ss.Slots.values(s), u), m2)) -> Lows(s, m, Cr.Loaded(m2, p, Ss.Slots.values(s), u)):
  +v = Ss.Slots.values(s)
  +k = Nat.sub(v, 2n)
  +q = Nat.sub(Rt.Layout.start(y), 2n)
  +m1 = Ch.Rooted(m, ws, w, n, top, v, u)
  +m3 = Cr.Loaded(m2, p, v, u)
  +ek = {Equal.trans(Nat, Nat.add(k, 2n), Nat.add(2n, k), v, K.add.comm(k, 2n), K.le.sub(2n, v, two)) : {Nat.add(k, 2n) == v : Nat}}
  +eq = {K.le.sub(2n, Rt.Layout.start(y), K.le.trans(2n, v, Rt.Layout.start(y), two, vs)) : {Nat.add(2n, q) == Rt.Layout.start(y) : Nat}}
  +kv = {(%Equal.sym(Nat, Nat.add(k, 2n), v, ek) : Sp.Le(_, v); K.le.refl(v)) : Sp.Le(Nat.add(k, 2n), v)}
  +kq = {L.lin([k, q, v, Rt.Layout.start(y)], L.P{L.V{0n}, L.C{0n}}, L.V{1n}, [L.F{L.P{L.V{0n}, L.C{2n}}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{3n}, L.P{L.C{2n}, L.V{1n}}}], (kv, (vs, (L.eq.le(Rt.Layout.start(y), Nat.add(2n, q), eq), Unit{}))), {==}) : Sp.Le(Nat.add(k, 0n), q)}
  Equal.trans(Ws(), Hp.Mem.words(k, m3, 2n), Hp.Mem.words(k, m2, 2n), Hp.Mem.words(k, m, 2n), Ch.back.low(k, 2n, m2, p, v, u, kv),
    Equal.trans(Ws(), Hp.Mem.words(k, m2, 2n), Hp.Mem.words(k, m1, 2n), Hp.Mem.words(k, m, 2n), Ch.low.words(k, 0n, q, m1, m2, kq, h),
      Ch.rooted.low(k, 2n, m, ws, w, n, top, v, u, K.le.trans(Nat.add(k, 2n), v, top, kv, K.le.trans(v, Rt.Layout.start(y), top, vs, st)))))

def used.of(+y: Rt.Layout, +m: Ws(), +ws: Ws(), +w: Nt.Wd, +n: Nat, +top: Nat, +v: Nat, +u: Nat, +lo: Sp.Le(32n, Rt.Layout.start(y)), +st: Sp.Le(Rt.Layout.start(y), top), +m2: Ws(),
  +h: Ah.Low(Nat.sub(Rt.Layout.start(y), 2n), Ch.Rooted(m, ws, w, n, top, v, u), m2), +e: T.Used(m, u)) -> T.Used(m2, u):
  +m1 = Ch.Rooted(m, ws, w, n, top, v, u)
  +q = Nat.sub(Rt.Layout.start(y), 2n)
  +eq = {K.le.sub(2n, Rt.Layout.start(y), K.le.trans(2n, 32n, Rt.Layout.start(y), {==}, lo)) : {Nat.add(2n, q) == Rt.Layout.start(y) : Nat}}
  +lq = {(%Equal.sym(Nat, Nat.add(2n, q), Rt.Layout.start(y), eq) : Sp.Le(32n, _); lo) : Sp.Le(32n, Nat.add(2n, q))}
  Equal.trans(Nt.Wd, Nt.Mem.get(m2, 31n), Nt.Mem.get(m1, 31n), Nt.Wd.num{u}, low.keep(29n, q, m1, m2, lq, h),
    Equal.trans(Nt.Wd, Nt.Mem.get(m1, 31n), Nt.Mem.get(m, 31n), Nt.Wd.num{u}, Equal.cong(Ws(), Nt.Wd, ws => Nt.Mem.get(ws, 0n), Hp.Mem.words(1n, m1, 31n), Hp.Mem.words(1n, m, 31n), Ch.rooted.low(1n, 31n, m, ws, w, n, top, v, u, K.le.trans(32n, Rt.Layout.start(y), top, lo, st))), e))

# the second call ended with the roots at b
def done.goes(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +s: Ss.Slots, +m: Ws(), +g: Hp.Eng, +ws: Ws(), +w: Nt.Wd, +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: Arrs(), +a: Nat, +top: Nat, +sl: Slots(y, s, m, Sp.Tree.count(vs)), +st: Sp.Le(Rt.Layout.start(y), top), +ls: Ch.Listed(xs), +res: Nt.Res,
  +b: Nat, +m2: Ws(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Ch.Spots(), +run: {res == Nt.Res.ret{Nt.Wd.adr{b}, Cr.St(m2, rg, h2)} : Nt.Res}, +fl: Lws.Low, +ys: Sp.Tree, got: Rm.Got.is(y, Lq(), fl, False{}, g, ys, a, Rm.Got.goes{b, m2, rg, h2, cs}),
  +low: Ah.Low(Nat.sub(Rt.Layout.start(y), 2n), Ch.Rooted(m, ws, w, Sp.Tree.count(xs), top, Ss.Slots.values(s), Sp.Tree.count(vs)), m2), kp: Ke.Flat.kept(Lws.Low.flat(fl), Hp.Eng.max(g), ds, Ch.Roots(xs, z, vs), ys)) -> Done(y, s, m, g, xs, z, vs, ds, a, res):
  (us, (+l32, +vt)) = sl
  ((((lw, _), +ob), +wd), (+f1, (+f2, (+f3, (+f4, (+f5, (+f6, (_, (+f8, (+f9, (+f10, _))))))))))) = got
  (+es, (+fe, +sm)) = kp
  +n = Sp.Tree.count(xs)
  +u = Sp.Tree.count(vs)
  +v = Ss.Slots.values(s)
  +p = Nat.add(n, b)
  +w2 = Nt.Mem.get(m2, p)
  +end = Sp.Regs.end(rg)
  +two = K.le.trans(2n, 32n, v, {==}, l32)
  +vv = K.le.trans(v, Nat.add(u, v), Rt.Layout.start(y), L.le.up(u, v), vt)
  +so = K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y))
  +vo = {K.le.trans(Nat.add(u, v), Rt.Layout.start(y), Rt.Layout.old(y), vt, so) : Sp.Le(Nat.add(u, v), Rt.Layout.old(y))}
  +vb = K.le.trans(Nat.add(u, v), Rt.Layout.old(y), b, vo, ob)
  +ey = {Equal.trans(Nat, Sp.Tree.count(ys), Sp.Tree.count(Ch.Roots(xs, z, vs)), Cm.Size(n, u), Gw.sims.count(Ch.Roots(xs, z, vs), ys, ds, es, sm), size.eq(xs, z, vs)) : {Sp.Tree.count(ys) == Cm.Size(n, u) : Nat}}
  +len = Li.len.words(u, m2, 1n+p)
  +ap = topped(y, rg, cs, f9, v, Nv.Wds.length(Hp.Mem.words(u, m2, 1n+p)), (%Equal.sym(Nat, M.len(Hp.Mem.words(u, m2, 1n+p)), u, len) : Sp.Le(Nat.add(_, v), Rt.Layout.old(y)); vo))
  +kc = {Ch.back.keeps(m2, cs, p, v, u, K.le.trans(4n, 32n, v, {==}, l32), ap) : Hp.Keeps(m2, Nil{}, cs, Ch.Back(m2, p, v, u), Nil{}, cs)}
  +m3 = Cr.Loaded(m2, p, v, u)
  +ef = {Equal.trans(Nt.Wd, Nt.Mem.get(m3, Nt.Flat.at()), Nt.Mem.get(m2, Nt.Flat.at()), Lws.Low.flat(fl), M.get.low(Hp.Mem.words(u, m2, 1n+p), m2, v, Nt.Flat.at(), two), Lws.flat(m2, fl, lw)) : {Nt.Mem.get(m3, Nt.Flat.at()) == Lws.Low.flat(fl) : Nt.Wd}}
  (b, (m2, (rg, (h2, (end, (run, ((f2, En.cap.of(h2, end, f3, f2)), ((vb, (%ey : Sp.Le(Nat.add(_, b), end); K.le.trans(Nat.add(Sp.Tree.count(ys), b), Rm.Top(rg), end, f8, f10))), (used.of(y, m, ws, w, n, top, v, u, K.le.trans(32n, v, Rt.Layout.start(y), l32, vv), st, m2, low, us),
    (cs, (es, (Al.fit.keep(y, rg, Nil{}, cs, w2, f1), (Equal.trans(Nat, Sp.Regs.end(Hp.Regs.keep(rg, w2)), end, Nat.mul(Hp.Eng.pages(h2), Nt.Page.words()), Al.end.keep(rg, w2), f2), (f3, (f4, ((Al.room.keep(rg, w2, a, f6), wide.keep(y, rg, w2, a, wd)), ((spans.of(y, rg, cs, w2, f9, f10), ob), ((%Equal.sym(Nt.Wd, Nt.Mem.get(m3, Nt.Flat.at()), Lws.Low.flat(fl), ef) : A.Flat.is(_, es, Hp.Eng.max(g)); fe),
      (Ch.after.of(xs, z, vs, ds, es, m2, cs, b, p, v, u, {==}, kc, vb, Ch.split(xs, z, vs, ys, ds, es, ls, sm, m2, cs, b, f5)), lows.of(y, s, m, ws, w, n, top, u, two, vv, st, m2, p, low), past.of(y, fine, rg, cs, n, Cm.Size(n, u), b, L.lin([n, u], L.V{0n}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), f9, (%ey : Sp.Le(Nat.add(_, b), Rm.Top(rg)); f8), ob))))))))))))))))))))

# The second call
# ---------------

# how it ends, with n roots
def Second(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +m: Ws(), +g: Hp.Eng, +ws: Ws(), +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: Arrs(), +a: Nat, +at: Nat, +r1: Sp.Regs, +h: Hp.Eng, +n: Nat) -> Data:
  Sp.Alt(Stop(y, g, Ti.Tidy(k, at, n, a, Rs.Regs.full(r1), Cr.St(Ch.Rooted(m, ws, Sp.Regs.next(r1), Sp.Tree.count(xs), at, Ss.Slots.values(s), Sp.Tree.count(vs)), r1, h), fs)),
    Done(y, s, m, g, xs, z, vs, ds, a, Ti.Tidy(k, at, n, a, Rs.Regs.full(r1), Cr.St(Ch.Rooted(m, ws, Sp.Regs.next(r1), Sp.Tree.count(xs), at, Ss.Slots.values(s), Sp.Tree.count(vs)), r1, h), fs)))

def second.got(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +s: Ss.Slots, +m: Ws(), +g: Hp.Eng, +ws: Ws(), +w: Nt.Wd, +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: Arrs(), +a: Nat, +top: Nat, +sl: Slots(y, s, m, Sp.Tree.count(vs)), +st: Sp.Le(Rt.Layout.start(y), top), +ls: Ch.Listed(xs), +res: Nt.Res, +fl: Lws.Low, +ys: Sp.Tree,
  e: Rm.Got, +run: {res == Rm.Got.res(e) : Nt.Res}, got: Rm.Got.is(y, Lq(), fl, False{}, g, ys, a, e), low: Ti.Stays(y, Ch.Rooted(m, ws, w, Sp.Tree.count(xs), top, Ss.Slots.values(s), Sp.Tree.count(vs)), e), kp: Ke.Flat.kept(Lws.Low.flat(fl), Hp.Eng.max(g), ds, Ch.Roots(xs, z, vs), ys)) ->
  Sp.Alt(Stop(y, g, res), Done(y, s, m, g, xs, z, vs, ds, a, res)):
  match e run got low kp:
    case Rm.Got.goes{+b, +m2, +rg, +h2, +cs} +run got low kp:
      Inr{done.goes(y, fine, s, m, g, ws, w, xs, z, vs, ds, a, top, sl, st, ls, res, b, m2, rg, h2, cs, run, fl, ys, got, low, kp)}
    case Rm.Got.full{+m2, +rg, +h2} +run Tuple{gr, Tuple{_, why}} _ _:
      Inl{(h2, (Cr.St(m2, rg, h2), (run, (Rs.eng.of(m2, rg, h2), (gr, why)))))}

def second.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +s: Ss.Slots, +m: Ws(), +g: Hp.Eng, +h: Hp.Eng, +gr: En.Grown(g, h), +ws: Ws(), +w: Nt.Wd, +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: Arrs(), +a: Nat, +top: Nat, +sl: Slots(y, s, m, Sp.Tree.count(vs)), +st: Sp.Le(Rt.Layout.start(y), top), +ls: Ch.Listed(xs), +res: Nt.Res,
  ga: Ti.Got.kept(y, Lq(), Hp.Eng.max(h), ds, h, Ch.Roots(xs, z, vs), a, Ch.Rooted(m, ws, w, Sp.Tree.count(xs), top, Ss.Slots.values(s), Sp.Tree.count(vs)), res)) -> Sp.Alt(Stop(y, g, res), Done(y, s, m, g, xs, z, vs, ds, a, res)):
  (+e, (+fl, (+ys, (run, (got, (low, kp)))))) = ga
  second.got(y, fine, s, m, g, ws, w, xs, z, vs, ds, a, top, sl, st, ls, res, fl, ys, e, run, Rm.got.back(y, Lq(), fl, False{}, g, h, ys, a, e, gr, got), low, (%Re.max.later(g, h, gr) : Ke.Flat.kept(Lws.Low.flat(fl), _, ds, Ch.Roots(xs, z, vs), ys); kp))

# Both
# ----

def flat.same(+m: Ws(), +ws: Ws(), +w: Nt.Wd, +n: Nat, +top: Nat, +v: Nat, +u: Nat, +le: Sp.Le(2n, top)) -> {Nt.Mem.get(Ch.Rooted(m, ws, w, n, top, v, u), Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}:
  Equal.cong(Ws(), Nt.Wd, ws => Nt.Mem.get(ws, 0n), Hp.Mem.words(1n, Ch.Rooted(m, ws, w, n, top, v, u), 1n), Hp.Mem.words(1n, m, 1n), Ch.rooted.low(1n, 1n, m, ws, w, n, top, v, u, le))

def much.up(+g: Hp.Eng, +k: Nat, +h: Ti.Much(g, k)) -> Ti.Much(g, 2n+k):
  K.le.trans(8n+Nat.double(Nat.double(Nat.mul(Hp.Eng.max(g), Nt.Page.words()))), k, 2n+k, h, L.le.up(2n, k))

def out.of(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +m: Ws(), r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: Arrs(), +a: Nat, +fine: Sp.Layout.fine(y), +ok: En.Engine(g), +much: Ti.Much(g, k),
  +hold: Holds(s, m, r, new, old, ws, xs, z, vs), +arr: Arrays(m, g, xs, z, vs, ds), +sl: Slots(y, s, m, Sp.Tree.count(vs)), +asks: Asks(Sp.Tree.count(Ch.Roots(xs, z, vs)), a),
  p: Rs.Pre, pre: Rs.Pre.is(y, Lq(), new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p),
  kept: Rs.Kept(y, Lq(), p, Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs)), m, r, g, Rs.Reserve(4n+k, Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs)), m, r, g, fs))) -> Out(y, s, k, fs, m, r, g, ws, xs, z, vs, ds, a):
  match r hold arr sl asks p pre kept:
    case Sp.Regs{+hp0, +lim0, +from, +to, +top0, +full, +end, +next} Tuple{+hx, Tuple{+hz, +hv}} Tuple{+flat, +valid} Tuple{+us, Tuple{+l32, +vt}} Tuple{+few, +small} Rs.Pre{+hp, +top} Tuple{+fn, Tuple{+ho, Tuple{+fo, _}}} Inl{Tuple{+h, Tuple{+end1, Tuple{+run, Tuple{+pg1, Tuple{+gr, Tuple{_, +ge}}}}}}}:
      +n = Sp.Tree.count(xs)
      +u = Sp.Tree.count(vs)
      +size = Cm.Size(n, u)
      +v = Ss.Slots.values(s)
      +lo = Rt.Layout.old(y)
      +rs = Ch.Roots(xs, z, vs)
      +es = {size.eq(xs, z, vs) : {Sp.Tree.count(rs) == size : Nat}}
      +r1 = {Sp.Regs{hp, Rt.Layout.lim(y), from, to, Nat.add(size, top), full, end1, next} : Sp.Regs}
      +ok1 = Re.engine.later(g, h, gr, ok)
      +ot = Wr.old.le(from, to, old, lo, top, fo)
      +so = K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y))
      +st = K.le.trans(Rt.Layout.start(y), lo, top, so, ot)
      +four = K.le.trans(4n, Rt.Layout.start(y), top, Mj.fine.start(y, fine), st)
      +uv = K.le.trans(Nat.add(u, v), Rt.Layout.start(y), top, vt, st)
      +nt = K.le.trans(Nat.add(size, top), Ga.Gather.arg(y, hp, size, top), end1, L.le.up(Nat.sub(hp, Rt.Layout.start(y)), Nat.add(size, top)), ge)
      +ages = Wr.old.aged(from, to, old, lo, top, fo)
      +hr = Ch.rooted.holds(m, new, old, ws, next, top, v, xs, z, vs, hx, hz, hv, four, uv, ((Rt.Layout.start(y), (hp, (fn, K.le.trans(hp, lo, top, ho, ot)))), (lo, (Sp.Wd.place(from), ages))))
      +m1 = Ch.Rooted(m, ws, next, n, top, v, u)
      +gt = {(%Equal.sym(Nat, Sp.Tree.count(rs), size, es) : Sp.Le(Ga.Gather.arg(y, hp, _, top), end1); ge) : Sp.Le(Ga.Gather.arg(y, hp, Sp.Tree.count(rs), top), end1)}
      Inr{(top, (r1, (h, (end1, (run, ((pg1, En.cap.of(h, end1, ok1, pg1)), ((uv, nt),
        (%es : Second(y, s, 4n+k, fs, m, g, ws, xs, z, vs, ds, a, top, Sp.Regs{hp, Rt.Layout.lim(y), from, to, Nat.add(_, top), full, end1, next}, h, _);
          second.of(y, fine, s, m, g, h, gr, ws, next, xs, z, vs, ds, a, top, (us, (l32, vt)), st, Ch.listed.of(xs, m, new, old, ws, hx), Ti.Tidy(4n+k, top, Sp.Tree.count(rs), a, full, Cr.St(m1, Sp.Regs{hp, Rt.Layout.lim(y), from, to, Nat.add(Sp.Tree.count(rs), top), full, end1, next}, h), fs),
            Cl.gathered.regs(y, Lq(), 4n+k, ds, top, full, a, m1, hp, from, to, Nat.add(Sp.Tree.count(rs), top), full, end1, next, h, rs, fs, old, top, fo,
              Ti.tidy.run(k, y, Lq(), Nt.Mem.get(m, Nt.Flat.at()), ds, fs, rs, a, (fine, (core, (few, (Unit{}, small)))), top, full, m1, Sp.Wd.place(from), Sp.Wd.place(to), hp, full, end1, next, h, new, old, pg1, ok1, Cl.much.later(g, h, k, gr, much), fn, ages, ho, gt, Unit{}, Unit{}, hr,
                flat.same(m, ws, next, n, top, v, u, K.le.trans(2n, 4n, top, {==}, four)), (%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr)) : A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, _); flat), valid, K.le.refl(full))))))))))))}
    case _ _ _ _ _ _ _ Inr{Tuple{+h, Tuple{+t, Tuple{run, Tuple{e, Tuple{gr, Tuple{_, why}}}}}}}:
      Inl{(h, (t, (run, (e, (gr, why)))))}

def out.pre(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: Arrs(), +a: Nat, +fine: Sp.Layout.fine(y), +ok: En.Engine(g), +much: Ti.Much(g, k),
  +hold: Holds(s, m, r, new, old, ws, xs, z, vs), +arr: Arrays(m, g, xs, z, vs, ds), +sl: Slots(y, s, m, Sp.Tree.count(vs)), +asks: Asks(Sp.Tree.count(Ch.Roots(xs, z, vs)), a), h: Rs.Reserved(y, Lq(), 4n+k, Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs)), m, r, g, new, old, fs)) -> Out(y, s, k, fs, m, r, g, ws, xs, z, vs, ds, a):
  (+p, (pre, kept)) = h
  out.of(y, s, k, fs, core, m, r, g, new, old, ws, xs, z, vs, ds, a, fine, ok, much, hold, arr, sl, asks, p, pre, kept)

# LEMMA: a collection of a role
def out.run(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: Arrs(), +a: Nat, heap: Heap(y, r, g, new, old, k),
  +hold: Holds(s, m, r, new, old, ws, xs, z, vs), +arr: Arrays(m, g, xs, z, vs, ds), +sl: Slots(y, s, m, Sp.Tree.count(vs)), +asks: Asks(Sp.Tree.count(Ch.Roots(xs, z, vs)), a)) -> Out(y, s, k, fs, m, r, g, ws, xs, z, vs, ds, a):
  (+fine, (+fit, (+pg, (+ok, +much)))) = heap
  +few = {L.fst(Gc.Few(Lq(), Sp.Tree.count(Ch.Roots(xs, z, vs))), Sp.Le(a, U32.to_nat(Ft.Ask.wide())), asks) : Gc.Few(Lq(), Sp.Tree.count(Ch.Roots(xs, z, vs)))}
  out.pre(y, s, k, fs, core, m, r, g, new, old, ws, xs, z, vs, ds, a, fine, ok, much, hold, arr, sl, asks,
    Rs.reserve.run(2n+k, y, fine, Lq(), fs, core, Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs)), (%size.eq(xs, z, vs) : Gc.Few(Lq(), _); few), m, r, g, new, old, pg, ok, Ti.enough.much(g, 2n+k, much.up(g, k, much)), Unit{}, fit, Unit{}))
