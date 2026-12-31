# roles: the reader of a block at the word of an offer
# ====================================================
#
# A call on the stack is what the row means (read_good.bend: alone). So no row that means a value has this word, and in one
# that means a call all of the stack are its values.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ./block_items.bend as I
import ./read_good.bend as Gd
import ./read_state.bend as St
import ./read_code.bend as Rc
import ./read_step.bend as Sp
import ./read_held.bend as Hd
import ./read_ctor.bend as Ct
import ./call_spec.bend as C
import ./call_part.bend as Pt
import ./call_cell.bend as Ce
import ./call_run.bend as Rn
import ./block_spec.bend as S
import ./names_spec.bend as Ns
import ../names.bend as Nm
import ../cut.bend as Cu
import ../worker.bend as Wk
import ../block.bend as Bl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L

# what the word of an offer needs: the frame of its name, and all of the stack as its values
def Whole(+f: Nt.Fn, +vs: Fl.Val, +hs: List<&2, Nat>, +t: Maybe<&2, B.Took>, +g: Maybe<&2, Nt.Fn>, +cs: B.Cells(), +x: B.Item) -> Data:
  Gc.And({g == Some{f} : Maybe<&2, Nt.Fn>}, Gc.And({t == Some{B.Took{vs, hs, Nil{}}} : Maybe<&2, B.Took>}, Gc.And({cs == Nil{} : B.Cells()}, {x == B.Item.call{Pa.Offer{f, vs, Con{0n, hs}}} : B.Item})))

def Wholes(+t: Maybe<&2, B.Took>, +g: Maybe<&2, Nt.Fn>, +cs: B.Cells(), +x: B.Item) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(Fl.Val, vs => Hp.Ex(List<&2, Nat>, hs => Whole(f, vs, hs, t, g, cs, x))))

def whole.of(+f: Nt.Fn, +vs: Fl.Val, +hs: List<&2, Nat>, +s0: B.Stack(), +cs: B.Cells(), +x: B.Item, h: Gd.Alone(Pa.Offer{f, vs, Con{0n, hs}}, s0, cs, x)) -> Wholes(Some{B.Took{vs, hs, s0}}, Some{f}, cs, x):
  (ec, (+es, ex)) = h
  (f, (vs, (hs, ({==}, ((%Equal.sym(B.Stack(), s0, Nil{}, es) : {Some{B.Took{vs, hs, _}} == Some{B.Took{vs, hs, Nil{}}} : Maybe<&2, B.Took>}; {==}), (ec, ex))))))

# FACT: so the row means this offer
def whole(g: Maybe<&2, Nt.Fn>, t: Maybe<&2, B.Took>, +cs: B.Cells(), +bn: B.Names, +kids: B.Vals(), +x: B.Item, m: Gd.Means(cs, bn, kids, B.Got.offer(g, cs, t), x)) -> Wholes(t, g, cs, x):
  match g t m:
    case Some{+f} Some{B.Took{+vs, +hs, +s0}} m1: whole.of(f, vs, hs, s0, cs, x, Gd.alone(cs, s0, bn, kids, Pa.Offer{f, vs, Con{0n, hs}}, x, m1))
    case Some{+f} None{} m1: Gd.none.no(Wholes(None{}, Some{f}, cs, x), cs, bn, kids, x, m1)
    case None{} Some{+t1} m1: Gd.none.no(Wholes(Some{t1}, None{}, cs, x), cs, bn, kids, x, m1)
    case None{} None{} m1: Gd.none.no(Wholes(None{}, None{}, cs, x), cs, bn, kids, x, m1)

def fn.of(ns: Nm.Names, +us: List<&2, B.Func>, +u: U32) -> {B.Names.fn(Ns.Names.of(ns, us), u) == B.Funcs.find(us, u) : Maybe<&2, Nt.Fn>}:
  match ns:
    case Nm.Names{_, _, _, _}: {==}

# No values
# ---------

def bare.holds(+vs: Fl.Val, +g: Nt.Fn, +n: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +e: {n == 0n : Nat}) -> Ah.Holds(Re.Held.tree(n, Nt.Wd.fun{g}, Nt.Cell.fun{}, g, Re.Val.tree(vs, True{})), m, new, old, Nt.Wd.fun{g}):
  %Equal.sym(Nat, n, 0n, e) : Ah.Holds(Re.Held.tree(_, Nt.Wd.fun{g}, Nt.Cell.fun{}, g, Re.Val.tree(vs, True{})), m, new, old, Nt.Wd.fun{g})
  Inl{({==}, {==})}

def shows(+c: St.Ctx, +f: Nt.Fn, +vs: Fl.Val, +hs: List<&2, Nat>, +g: Nt.Fn, +k: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +w: Nt.Wd, has: C.Cuts.has(St.C.cs(c), f, g, k), +el: {Fl.Val.length(vs) == k : Nat}, hold: Ah.Holds(Re.Tree.of(Fl.Val.fun{g, vs}), m, new, old, w)) -> Sp.Shows(B.Item.call{Pa.Offer{f, vs, hs}}, St.C.cs(c), m, new, old, w):
  (g, ((%Equal.sym(Nat, Fl.Val.length(vs), k, el) : C.Cuts.has(St.C.cs(c), f, g, _); has), hold))

def Full(+c: St.Ctx, +r: Nt.Res, +f: Nt.Fn, +vs: Fl.Val, +hs: List<&2, Nat>) -> Data:
  Sp.Full.at(c, B.Item.call{Pa.Offer{f, vs, hs}}, Nat.add(St.C.n(c), St.C.s(c)), r)

def top.call(cs: List<&2, Cu.Cut>, +low: Nat, +top: Nat, +f: Nt.Fn, +g: Nt.Fn, +k: Nat, h: C.Cuts.has(cs, f, g, k)) -> {Sp.Top.call(cs, low, top) == top : Nat}:
  match cs h:
    case Nil{} e: Empty.absurd({low == top : Nat}, e)
    case Con{_, _} _: {==}

def back(+c: St.Ctx, +r: Nt.Res, +f: Nt.Fn, +vs: Fl.Val, +hs: List<&2, Nat>, +g: Nt.Fn, +k: Nat, +has: C.Cuts.has(St.C.cs(c), f, g, k), +ex: {St.C.x(c) == B.Item.call{Pa.Offer{f, vs, hs}} : B.Item}, no: I.Cond(St.C.u(c), Empty), h: Full(c, r, f, vs, hs)) -> Sp.Res(c, r):
  ((%Equal.sym(B.Item, St.C.x(c), B.Item.call{Pa.Offer{f, vs, hs}}, ex) : Sp.Full.at(c, _, Sp.Top(_, St.C.cs(c), St.C.n(c), St.C.hp(c), St.C.s(c)), r);
    %Equal.sym(Nat, Sp.Top.call(St.C.cs(c), Nat.add(St.C.n(c), St.C.hp(c)), Nat.add(St.C.n(c), St.C.s(c))), Nat.add(St.C.n(c), St.C.s(c)), top.call(St.C.cs(c), Nat.add(St.C.n(c), St.C.hp(c)), Nat.add(St.C.n(c), St.C.s(c)), f, g, k, has)) : Sp.Full.at(c, B.Item.call{Pa.Offer{f, vs, hs}}, _, r); h),
    Sp.absurd(St.C.u(c), S.Gives(r), no))

# the cells end below n + s
def low.top(+c: St.Ctx, +q: Nat, +h: Nat, +j: Nat, +k: Nat, +es: {Nat.add(St.C.n(c), St.C.hp(c)) == St.C.s(c) : Nat}, n: St.Num(c, q, h, 1n+j, k)) -> Gc.And(Gc.Le(St.C.hp(c), h), Gc.Le(h, Nat.add(St.C.n(c), St.C.s(c)))):
  (lo, (+top, _)) = n
  (lo, L.lin([h, k, j, Nat.add(St.C.n(c), St.C.hp(c)), St.C.s(c), St.C.n(c)], L.V{0n}, L.P{L.V{5n}, L.V{4n}}, [L.F{L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.C{1n}, L.V{2n}}}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (top, (L.le.eq(Nat.add(St.C.n(c), St.C.hp(c)), St.C.s(c), es), Unit{})), {==}))

def bare(+c: St.Ctx, +r: Nt.Res, +h: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nt.Fn, +vs: Fl.Val, +hs: List<&2, Nat>, +g: Nt.Fn, +le: Gc.And(Gc.Le(St.C.hp(c), h), Gc.Le(h, Nat.add(St.C.n(c), St.C.s(c)))), has: C.Cuts.has(St.C.cs(c), f, g, 0n), +el: {Fl.Val.length(vs) == 0n : Nat}, inv: St.Inv(c, h, m, new, old, st),
  +e: {r == Nt.Res.ret{Nt.Wd.fun{g}, Hp.State.of(m, St.Rg(c, h), St.C.g(c))} : Nt.Res}) -> Full(c, r, f, vs, hs):
  ((live, (keeps, _)), (rows, _)) = inv
  (Nt.Wd.fun{g}, (m, (h, (new, (old, (e, (le, (live, (keeps, (Inr{shows(c, f, vs, hs, g, 0n, m, new, old, Nt.Wd.fun{g}, has, el, bare.holds(vs, g, Fl.Val.length(vs), m, new, old, el))}, rows))))))))))

# Some values
# -----------

# the write in front of the stack leaves the row and what is below the cells
def rows(+c: St.Ctx, +m: I.Mem(), +a: Nat, +w: Nt.Wd, +lo: Gc.Le(St.C.hp(c), a), +hi: Gc.Le(1n+a, Nat.add(St.C.n(c), St.C.hp(c))), r: St.Rows(c, m)) -> St.Rows(c, Nt.Wds.set(m, a, w)):
  (row, under) = r
  (Equal.trans(I.Mem(), Hp.Mem.words(St.C.rows(c), Nt.Wds.set(m, a, w), St.C.a(c)), Hp.Mem.words(St.C.rows(c), m, St.C.a(c)), Nt.Bytes.words(St.C.all(c)), St.words.off([w], a, m, St.C.rows(c), St.C.a(c), St.off.in([w], a, St.C.n(c), St.C.hp(c), St.C.rows(c), St.C.a(c), lo, hi, St.row.heap(c))), row),
    Equal.trans(I.Mem(), Hp.Mem.words(St.Lo(c), Nt.Wds.set(m, a, w), 0n), Hp.Mem.words(St.Lo(c), m, 0n), Hp.Mem.words(St.Lo(c), St.C.m0(c), 0n), St.words.off([w], a, m, St.Lo(c), 0n, Inr{(%Equal.sym(Nat, Nat.add(St.Lo(c), 0n), St.Lo(c), K.add.zero(St.Lo(c))) : Gc.Le(_, a); K.le.trans(St.Lo(c), St.C.hp(c), a, St.min.le(St.C.hp(c), St.C.s(c)), lo))}), under))

def full.of(+c: St.Ctx, +r: Nt.Res, +h: Nat, +a: Nat, +e: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nt.Fn, +vs: Fl.Val, +hs: List<&2, Nat>, +g: Nt.Fn, +lo: Gc.Le(St.C.hp(c), a), +le: Gc.Le(Nat.add(2n+e, a), Nat.add(St.C.n(c), St.C.s(c))), has: C.Cuts.has(St.C.cs(c), f, g, 1n+e), +el: {Fl.Val.length(vs) == 1n+e : Nat},
  +keeps: Ah.Keeps(St.C.m0(c), St.C.new(c), St.C.old(c), m, new, old), rs: St.Rows(c, Ce.Put(m, a, e, g)), +er: {r == Nt.Res.ret{Rn.Cell(a), Hp.State.of(Ce.Put(m, a, e, g), St.Rg(c, Nat.add(2n+e, a)), St.C.g(c))} : Nt.Res},
  mk: Ce.Made(St.C.y(c), St.C.l(c), St.C.max(c), St.Rg(c, h), St.C.g(c), m, new, old, a, e, g, Re.Tree.of(Fl.Val.fun{g, vs}))) -> Full(c, r, f, vs, hs):
  (+n2, (+o2, (live, (+k2, hold)))) = mk
  +n = Ce.Put(m, a, e, g)
  (Rn.Cell(a), (n, (Nat.add(2n+e, a), (n2, (o2, (er, ((K.le.trans(St.C.hp(c), a, Nat.add(2n+e, a), lo, L.le.up(2n+e, a)), le), ((%St.at.at(St.C.r(c), h, Nat.add(2n+e, a)) : Hp.Live(St.C.y(c), St.C.l(c), St.C.max(c), _, St.C.g(c), n2, o2); live),
    (Ah.keeps.trans(St.C.m0(c), St.C.new(c), St.C.old(c), m, new, old, n, n2, o2, keeps, k2), (Inr{shows(c, f, vs, hs, g, 1n+e, n, n2, o2, Rn.Cell(a), has, el, hold)}, rs))))))))))

# the places, for the stack that starts at 1 + a
def Spot(+c: St.Ctx, +h: Nat, +a: Nat, +e: Nat) -> Data:
  Gc.And(Gc.Le(h, a), Gc.And(Gc.Le(St.C.hp(c), a), Gc.And(Gc.Le(1n+a, Nat.add(St.C.n(c), St.C.hp(c))), Gc.And(Gc.Le(Nat.add(2n+e, a), Nat.add(St.C.n(c), St.C.s(c))), Gc.And(Gc.Le(2n, a), Gc.Le(Nat.add(2n+e, a), St.C.end(c)))))))

def spot(+c: St.Ctx, +q: Nat, +h: Nat, +j: Nat, +a: Nat, +e: Nat, +es: {Nat.add(St.C.n(c), St.C.hp(c)) == St.C.s(c) : Nat}, +ea: {1n+a == St.C.s(c) : Nat}, n: St.Num(c, q, h, 1n+j, 1n+e)) -> Spot(c, h, a, e):
  (+lo, (+top, _)) = n
  +l1 = L.le.eq(Nat.add(St.C.n(c), St.C.hp(c)), St.C.s(c), es)
  +l2 = L.le.eq(1n+a, St.C.s(c), ea)
  +l3 = L.le.eq(St.C.s(c), 1n+a, Equal.sym(Nat, 1n+a, St.C.s(c), ea))
  +l4 = L.le.eq(St.C.s(c), Nat.add(St.C.n(c), St.C.hp(c)), Equal.sym(Nat, Nat.add(St.C.n(c), St.C.hp(c)), St.C.s(c), es))
  +ha = {L.lin([h, e, j, Nat.add(St.C.n(c), St.C.hp(c)), St.C.s(c), a], L.V{0n}, L.V{5n}, [L.F{L.P{L.V{0n}, L.P{L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}, L.F{L.V{4n}, L.P{L.C{1n}, L.V{5n}}}], (top, (l1, (l3, Unit{}))), {==}) : Gc.Le(h, a)}
  +up = {L.lin([h, e, j, St.C.n(c), St.C.hp(c), St.C.s(c), a], L.P{L.P{L.C{2n}, L.V{1n}}, L.V{6n}}, L.P{L.V{3n}, L.V{5n}}, [L.F{L.P{L.V{0n}, L.P{L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}}}, L.P{L.V{3n}, L.V{4n}}}, L.F{L.V{4n}, L.V{0n}}, L.F{L.P{L.C{1n}, L.V{6n}}, L.V{5n}}], (top, (lo, (l2, Unit{}))), {==}) : Gc.Le(Nat.add(2n+e, a), Nat.add(St.C.n(c), St.C.s(c)))}
  (ha, (K.le.trans(St.C.hp(c), h, a, lo, ha), (K.le.trans(1n+a, St.C.s(c), Nat.add(St.C.n(c), St.C.hp(c)), l2, l4), (up,
    (L.lin([a, St.C.s(c)], L.C{2n}, L.V{0n}, [L.F{L.C{30n}, L.V{1n}}, L.F{L.V{1n}, L.P{L.C{1n}, L.V{0n}}}], (St.low.s(c), (l3, Unit{})), {==}), K.le.trans(Nat.add(2n+e, a), Nat.add(St.C.n(c), St.C.s(c)), St.C.end(c), up, Sp.end.s(c)))))))

def made(+c: St.Ctx, +h: Nat, +a: Nat, +e: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +vs: Fl.Val, +g: Nt.Fn, +live: Hp.Live(St.C.y(c), St.C.l(c), St.C.max(c), St.Rg(c, h), St.C.g(c), new, old), +ha: Gc.Le(h, a), +top: Gc.Le(Nat.add(2n+e, a), Hp.Regs.most(St.C.y(c), St.C.r(c))), +el: {Fl.Val.length(vs) == 1n+e : Nat},
  +hall: Ah.Holds.all(Re.Val.tree(vs, True{}), m, new, old, Hp.Mem.words(1n+e, m, 1n+a))) -> Ce.Made(St.C.y(c), St.C.l(c), St.C.max(c), St.Rg(c, h), St.C.g(c), m, new, old, a, e, g, Re.Tree.of(Fl.Val.fun{g, vs})):
  Ce.made(St.C.y(c), St.C.fit(c), St.C.l(c), St.C.max(c), St.Rg(c, h), St.C.g(c), m, new, old, a, e, g, vs, live, (%Equal.sym(Nat, Gc.Regs.hp(St.Rg(c, h)), h, St.at.hp(St.C.r(c), h)) : Gc.Le(_, a); ha),
    (%Equal.sym(Nat, Hp.Regs.most(St.C.y(c), St.Rg(c, h)), Hp.Regs.most(St.C.y(c), St.C.r(c)), St.at.most(St.C.r(c), St.C.y(c), h)) : Gc.Le(2n+Nat.add(e, a), _); top), el, hall)

def full(+c: St.Ctx, +r: Nt.Res, +h: Nat, +a: Nat, +e: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +f: Nt.Fn, +vs: Fl.Val, +hs: List<&2, Nat>, +g: Nt.Fn, +most: Gc.Le(Nat.add(St.C.n(c), St.C.s(c)), Hp.Regs.most(St.C.y(c), St.C.r(c))), has: C.Cuts.has(St.C.cs(c), f, g, 1n+e), +el: {Fl.Val.length(vs) == 1n+e : Nat}, +hall: Ah.Holds.all(Re.Val.tree(vs, True{}), m, new, old, Hp.Mem.words(1n+e, m, 1n+a)),
  +er: {r == Nt.Res.ret{Rn.Cell(a), Hp.State.of(Ce.Put(m, a, e, g), St.Rg(c, Nat.add(2n+e, a)), St.C.g(c))} : Nt.Res}, inv: St.Inv(c, h, m, new, old, st), sp: Spot(c, h, a, e)) -> Full(c, r, f, vs, hs):
  match inv sp:
    case Tuple{Tuple{+live, Tuple{+keeps, _}}, Tuple{rs, _}} Tuple{+ha, Tuple{+lo, Tuple{+hi, Tuple{+up, _}}}}:
      full.of(c, r, h, a, e, m, new, old, f, vs, hs, g, lo, up, has, el, keeps, rows(c, m, a, Ce.Head(e, g), lo, hi, rs), er, made(c, h, a, e, m, new, old, vs, g, live, ha, K.le.trans(Nat.add(2n+e, a), Nat.add(St.C.n(c), St.C.s(c)), Hp.Regs.most(St.C.y(c), St.C.r(c)), up, most), el, hall))

# The word of the offer
# ---------------------

# the end of the stack
def end.is(+l: Nat, +e: Nat, +a: Nat, +s: Nat, +el: {l == 1n+e : Nat}, +ea: {1n+a == s : Nat}) -> {Nat.add(l, s) == Nat.add(2n+e, a) : Nat}:
  %ea : {Nat.add(l, _) == Nat.add(2n+e, a) : Nat}
  %Equal.sym(Nat, l, 1n+e, el) : {Nat.add(_, 1n+a) == Nat.add(2n+e, a) : Nat}
  K.add.succ(1n+e, a)

def spot.run(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +et: {Sd.Byte.to_u32(b4) == 15 : U32}, +l: Nat, +a: Nat, +e: Nat, +m: I.Mem(), +site: Rc.Site(c, i, Nat.add(l, St.C.s(c)), m, b0, b1, b2, b3, b4, b5, b6, b7), +ep: {Nat.add(l, St.C.s(c)) == Nat.add(2n+e, a) : Nat}, +eo: {St.C.o(c) == Wk.Read.call(St.C.d(c)) : Nt.Ins}, +ek: Ct.Num(Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), 1n+e), +g: Nt.Fn,
  +found: Rn.Finds(c, p, h, m, St.C.d(c), Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), 1n+e, Nt.Wd.hdr{2n+e, g}), sp: Spot(c, h, a, e)) -> {Rc.Run(c, 2n+p, h, i, Nat.add(l, St.C.s(c)), m) == Nt.Res.ret{Rn.Cell(a), Hp.State.of(Ce.Put(m, a, e, g), St.Rg(c, Nat.add(2n+e, a)), St.C.g(c))} : Nt.Res}:
  (_, (_, (_, (_, (+two, +end))))) = sp
  %Equal.sym(Nat, Nat.add(l, St.C.s(c)), Nat.add(2n+e, a), ep) : {Rc.Run(c, 2n+p, h, i, _, m) == Nt.Res.ret{Rn.Cell(a), Hp.State.of(Ce.Put(m, a, e, g), St.Rg(c, Nat.add(2n+e, a)), St.C.g(c))} : Nt.Res}
  Rn.full(c, p, h, i, a, e, m, b0, b1, b2, b3, b4, b5, b6, b7, Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.bits(B.Bytes.word(b0, b1, b2, b3)), et, Sp.bits(U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n)), (%ep : Rc.Site(c, i, _, m, b0, b1, b2, b3, b4, b5, b6, b7); site), St.C.d(c), eo, ek, g, found, two, end)

def some(k: Nat, +c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), +et: {Sd.Byte.to_u32(b4) == 15 : U32}, +ek: Ct.Num(Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), k), +f: Nt.Fn, +vs: Fl.Val, +hs: List<&2, Nat>, +ex: {St.C.x(c) == B.Item.call{Pa.Offer{f, vs, hs}} : B.Item}, no: I.Cond(St.C.u(c), Empty), +a: Nat, +ea: {1n+a == St.C.s(c) : Nat},
  +es: {Nat.add(St.C.n(c), St.C.hp(c)) == St.C.s(c) : Nat}, +most: Gc.Le(Nat.add(St.C.n(c), St.C.s(c)), Hp.Regs.most(St.C.y(c), St.C.r(c))), +eo: {St.C.o(c) == Wk.Read.call(St.C.d(c)) : Nt.Ins}, +sl: {St.Len(st) == k : Nat}, +el: {Fl.Val.length(vs) == k : Nat}, +hall: Ah.Holds.all(Re.Val.tree(vs, True{}), m, new, old, Hp.Mem.words(k, m, 1n+a)),
  +g: Nt.Fn, +has: C.Cuts.has(St.C.cs(c), f, g, k), +found: Rn.Finds(c, p, h, m, St.C.d(c), Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), k, Pt.First(k, g))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  match k ek sl el hall has found:
    case 0n +ek1 _ +el1 _ +has1 +fd:
      back(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m), f, vs, hs, g, 0n, has1, ex, no, bare(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m), h, st, m, new, old, f, vs, hs, g, low.top(c, 2n+p, h, j, St.Len(st), es, Sp.ok.num(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok)), has1, el1, Sp.ok.inv(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok),
        Rn.bare(c, p, h, i, Nat.add(St.Len(st), St.C.s(c)), m, b0, b1, b2, b3, b4, b5, b6, b7, Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.bits(B.Bytes.word(b0, b1, b2, b3)), et, Sp.bits(U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n)), Sp.ok.site(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok), St.C.d(c), eo, ek1, g, fd)))
    case 1n+(+e) +ek1 +sl1 +el1 +ha +has1 +fd:
      +sp = spot(c, 2n+p, h, j, a, e, es, ea, (%sl1 : St.Num(c, 2n+p, h, 1n+j, _); Sp.ok.num(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok)))
      back(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m), f, vs, hs, g, 1n+e, has1, ex, no, full(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m), h, a, e, st, m, new, old, f, vs, hs, g, most, has1, el1, ha,
        spot.run(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, et, St.Len(st), a, e, m, Sp.ok.site(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok), end.is(St.Len(st), e, a, St.C.s(c), sl1, ea), eo, ek1, g, fd, sp), Sp.ok.inv(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok), sp))

def none(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), +et: {Sd.Byte.to_u32(b4) == 15 : U32}, +k: Nat, +ek: Ct.Num(Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), k), +eo: {St.C.o(c) == Wk.Read.call(St.C.d(c)) : Nt.Ins}, no: I.Cond(St.C.u(c), Empty), +found: Rn.Finds(c, p, h, m, St.C.d(c), Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), k, Wk.Part.none())) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  Sp.stopped(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, Rn.none(c, p, h, i, Nat.add(St.Len(st), St.C.s(c)), m, b0, b1, b2, b3, b4, b5, b6, b7, Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.bits(B.Bytes.word(b0, b1, b2, b3)), et, Sp.bits(U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n)), Sp.ok.site(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok), St.C.d(c), eo, k, ek, found), no)

# all of the stack are the k values
def Held(+c: St.Ctx, +k: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +vs: Fl.Val, +a: Nat) -> Data:
  Gc.And({St.Len(st) == k : Nat}, Gc.And({Fl.Val.length(vs) == k : Nat}, Ah.Holds.all(Re.Val.tree(vs, True{}), m, new, old, Hp.Mem.words(k, m, 1n+a))))

def held.of(+c: St.Ctx, +k: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +vs: Fl.Val, +hs: List<&2, Nat>, +a: Nat, +ea: {1n+a == St.C.s(c) : Nat}, h: Hd.Taken(k, St.Len(st), Some{B.Took{vs, hs, Nil{}}}, m, new, old, St.C.s(c))) -> Held(c, k, st, m, new, old, vs, a):
  (+e1, (_, (e2, e3))) = h
  (Equal.trans(Nat, St.Len(st), Nat.add(k, 0n), k, e1, K.add.zero(k)), (e2, (%Equal.sym(Nat, 1n+a, St.C.s(c), ea) : Ah.Holds.all(Re.Val.tree(vs, True{}), m, new, old, Hp.Mem.words(k, m, _)); e3)))

def stk(+c: St.Ctx, +h: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +st: B.Stack(), inv: St.Inv(c, h, m, new, old, st)) -> St.Stk(st, m, new, old, St.C.s(c)):
  (_, (_, (_, (_, v)))) = inv
  v

def chosen(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), +et: {Sd.Byte.to_u32(b4) == 15 : U32}, +k: Nat, +ek: Ct.Num(Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), k), +f: Nt.Fn, +vs: Fl.Val, +hs: List<&2, Nat>, +ex: {St.C.x(c) == B.Item.call{Pa.Offer{f, vs, hs}} : B.Item}, no: I.Cond(St.C.u(c), Empty), +a: Nat, +ea: {1n+a == St.C.s(c) : Nat},
  +es: {Nat.add(St.C.n(c), St.C.hp(c)) == St.C.s(c) : Nat}, +most: Gc.Le(Nat.add(St.C.n(c), St.C.s(c)), Hp.Regs.most(St.C.y(c), St.C.r(c))), +eo: {St.C.o(c) == Wk.Read.call(St.C.d(c)) : Nt.Ins}, hd: Held(c, k, st, m, new, old, vs, a),
  +w: Nt.Wd, +found: Rn.Finds(c, p, h, m, St.C.d(c), Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), k, w), fd: Pt.Found(St.C.cs(c), f, k, w)) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  match hd fd:
    case _ Inl{+ew}: none(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, et, k, ek, eo, no, (%ew : Rn.Finds(c, p, h, m, St.C.d(c), Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), k, _); found))
    case Tuple{+sl, Tuple{+el, +hall}} Inr{Tuple{+g, Tuple{has, +ew}}}:
      some(k, c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, et, ek, f, vs, hs, ex, no, a, ea, es, most, eo, sl, el, hall, g, has, (%ew : Rn.Finds(c, p, h, m, St.C.d(c), Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), k, _); found))

# what St.Ext has for a call
def Known(+c: St.Ctx) -> Data:
  Gc.And(C.Room(St.C.y(c), St.C.r(c), St.C.n(c), St.C.s(c)), Gc.And({St.C.o(c) == Wk.Read.call(St.C.d(c)) : Nt.Ins}, Gc.And({Nt.Fun.find(St.C.fs(c), Nt.Fn.rt{Wk.Code.part(St.C.d(c))}) == Some{C.Part.fun(St.C.d(c), St.C.cs(c), St.C.ns(c))} : Maybe<&2, Nt.Fun>}, C.Cuts.named(St.C.cs(c), St.C.ns(c), St.C.us(c)))))

def known(+c: St.Ctx, +t: Pa.Offer, +ex: {St.C.x(c) == B.Item.call{t} : B.Item}) -> Gc.Alt(Gc.And({St.C.cs(c) == Nil{} : List<&2, Cu.Cut>}, {St.C.o(c) == Bl.No() : Nt.Ins}), Known(c)):
  %ex : St.Ext(_, St.C.o(c), St.C.fs(c), St.C.ns(c), St.C.us(c), St.C.d(c), St.C.cs(c), St.C.r(c), St.C.y(c), St.C.n(c), St.C.s(c))
  St.C.call(c)

def found.if(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), +et: {Sd.Byte.to_u32(b4) == 15 : U32}, +k: Nat, +ek: Ct.Num(Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), k), +f: Nt.Fn, +vs: Fl.Val, +hs: List<&2, Nat>, +ex: {St.C.x(c) == B.Item.call{Pa.Offer{f, vs, hs}} : B.Item}, no: I.Cond(St.C.u(c), Empty), +a: Nat, +ea: {1n+a == St.C.s(c) : Nat},
  +es: {Nat.add(St.C.n(c), St.C.hp(c)) == St.C.s(c) : Nat}, +most: Gc.Le(Nat.add(St.C.n(c), St.C.s(c)), Hp.Regs.most(St.C.y(c), St.C.r(c))), +eo: {St.C.o(c) == Wk.Read.call(St.C.d(c)) : Nt.Ins}, hd: Held(c, k, st, m, new, old, vs, a),
  fw: Hp.Ex(Nt.Wd, w => Gc.And(Pt.Found(St.C.cs(c), f, k, w), Rn.Finds(c, p, h, m, St.C.d(c), Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), k, w)))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  (+w, (fd, +fn)) = fw
  chosen(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, et, k, ek, f, vs, hs, ex, no, a, ea, es, most, eo, hd, w, fn, fd)

def whole.run(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), +et: {Sd.Byte.to_u32(b4) == 15 : U32}, +k: Nat, +ek: Ct.Num(Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), k), +f: Nt.Fn, +vs: Fl.Val, +hs: List<&2, Nat>, no: I.Cond(St.C.u(c), Empty), +ef: {B.Names.fn(St.C.bn(c), B.Bytes.word(b0, b1, b2, b3)) == Some{f} : Maybe<&2, Nt.Fn>},
  +ex: {St.C.x(c) == B.Item.call{Pa.Offer{f, vs, hs}} : B.Item}, +hs1: List<&2, Nat>, tk: Hd.Taken(k, St.Len(st), Some{B.Took{vs, hs1, Nil{}}}, m, new, old, St.C.s(c)), kn: Known(c)) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  ((+es, +most), (+eo, (+find, named))) = kn
  +a = Nat.sub(St.C.s(c), 1n)
  +ea = {K.le.sub(1n, St.C.s(c), K.le.trans(1n, 30n, St.C.s(c), {==}, St.low.s(c))) : {1n+a == St.C.s(c) : Nat}}
  +e1 = {(%Sp.bits(B.Bytes.word(b0, b1, b2, b3)) : {B.Funcs.find(St.C.us(c), _) == Some{f} : Maybe<&2, Nt.Fn>}; %fn.of(St.C.ns(c), St.C.us(c), B.Bytes.word(b0, b1, b2, b3)) : {_ == Some{f} : Maybe<&2, Nt.Fn>}; ef) : {B.Funcs.find(St.C.us(c), U32{Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7)}) == Some{f} : Maybe<&2, Nt.Fn>}}
  found.if(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, et, k, ek, f, vs, hs, ex, no, a, ea, es, most, eo, held.of(c, k, st, m, new, old, vs, hs1, a, ea, tk),
    Pt.found(St.C.d(c), St.C.cs(c), St.C.ns(c), St.C.us(c), Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), f, k, p, m, St.Rg(c, h), St.C.g(c), St.C.fs(c), find, e1, named))

def quit(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), +et: {Sd.Byte.to_u32(b4) == 15 : U32}, +k: Nat, +ek: Ct.Num(Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), k), no: I.Cond(St.C.u(c), Empty), +eo: {St.C.o(c) == Bl.No() : Nt.Ins}) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  Sp.stopped(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, Rn.quit(c, p, h, i, Nat.add(St.Len(st), St.C.s(c)), m, b0, b1, b2, b3, b4, b5, b6, b7, Sp.Lw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), Sp.bits(B.Bytes.word(b0, b1, b2, b3)), et, Sp.bits(U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n)), Sp.ok.site(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok), eo), no)

def mode(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), +et: {Sd.Byte.to_u32(b4) == 15 : U32}, +k: Nat, +ek: Ct.Num(Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), k), +f: Nt.Fn, +vs: Fl.Val, +hs: List<&2, Nat>, no: I.Cond(St.C.u(c), Empty), +ef: {B.Names.fn(St.C.bn(c), B.Bytes.word(b0, b1, b2, b3)) == Some{f} : Maybe<&2, Nt.Fn>},
  +ex: {St.C.x(c) == B.Item.call{Pa.Offer{f, vs, hs}} : B.Item}, +hs1: List<&2, Nat>, tk: Hd.Taken(k, St.Len(st), Some{B.Took{vs, hs1, Nil{}}}, m, new, old, St.C.s(c)), kn: Gc.Alt(Gc.And({St.C.cs(c) == Nil{} : List<&2, Cu.Cut>}, {St.C.o(c) == Bl.No() : Nt.Ins}), Known(c))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  match kn:
    case Inl{Tuple{_, +eo}}: quit(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, et, k, ek, no, eo)
    case Inr{kn1}: whole.run(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, et, k, ek, f, vs, hs, no, ef, ex, hs1, tk, kn1)

def offer.of(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), +et: {Sd.Byte.to_u32(b4) == 15 : U32}, +k: Nat, +ek: Ct.Num(Sp.Cw(b0, b1, b2, b3, b4, b5, b6, b7), k), no: I.Cond(St.C.u(c), Empty), +t: Maybe<&2, B.Took>, tk: Hd.Taken(k, St.Len(st), t, m, new, old, St.C.s(c)), w: Wholes(t, B.Names.fn(St.C.bn(c), B.Bytes.word(b0, b1, b2, b3)), Sp.Cs(rest), St.C.x(c))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  (+f, (+vs, (+hs, (+ef, (+eh, (_, +ex)))))) = w
  mode(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, et, k, ek, f, vs, Con{0n, hs}, no, ef, ex, hs, (%eh : Hd.Taken(k, St.Len(st), _, m, new, old, St.C.s(c)); tk), known(c, Pa.Offer{f, vs, Con{0n, hs}}, ex))

# FACT: the word of an offer
def offer(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), +et: {Sd.Byte.to_u32(b4) == 15 : U32}, +k: Nat, +ec: {B.Word.count(B.Bytes.word(b4, b5, b6, b7)) == k : Nat}, no: I.Cond(St.C.u(c), Empty),
  +mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 15n, k, B.Bytes.word(b0, b1, b2, b3), st, Sp.Cs(rest)))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  offer.of(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, et, k, (%Sp.bits(U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n)) : {U32.to_nat(_) == k : Nat}; ec), no, B.Stack.take(k, st, True{}, Fl.Val.nil{}, Nil{}), Hd.take(k, st, True{}, m, new, old, St.C.s(c), stk(c, h, m, new, old, st, Sp.ok.inv(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok))),
    whole(B.Names.fn(St.C.bn(c), B.Bytes.word(b0, b1, b2, b3)), B.Stack.take(k, st, True{}, Fl.Val.nil{}, Nil{}), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), mean))
