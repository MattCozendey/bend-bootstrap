# The word that a lane owes, from the deal
# ========================================
#
# From the state before the first lane, as the deal knows it (Rel of ./lanes_stay_places.bend). LEMMA root: a lane that knows the epoch and owes a word of the bank that this dispatch does not read, has this word in its zones, when the word is in the memory. A dispatch that stops
# gives all the memory to the first lane, and the other lanes owe nothing.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Model/proofs/up.bend as Up
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as Wr
import ../../../../Shared/proofs/double.bend as Dou
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/writes.bend as Wn
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_memory.bend as Mk
import ./lanes_gone_owner.bend as Go
import ./lanes_echo_touched.bend as Et
import ./lanes_stay_deal.bend as De
import ./lanes_stay_places.bend as Pl
import ./lanes_touch_own.bend as Ow
import ./lanes_touch_record.bend as Re
import ./lanes_touch_owed.bend as Oe

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The memory has whole pairs
# --------------------------

def Pairs(+n: U32) -> Data:
  Hp.Ex(Nat, x => Gc.And({U32.to_nat(n) == Nat.double(x) : Nat}, {U32.to_nat(U32.shrn(n, 1n)) == x : Nat}))

def sixteen(+q: Nat, +h: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}) -> {Nu.fits(Nm.n16(), q) == True{} : Bool}:
  Wn.lt.fits.of(Nm.n16(), q, K.lt.le(q, Mn.T(16n, 1n), h))

def four.fits(+q: Nat, +h: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}) -> Mn.Fits(Mn.T(14n, q)):
  Nu.fits.le(Nm.n32(), Mn.T(14n, q), Mn.T(16n, q), (%Mn.twice.up(14n, 2n, q) : Gc.Le(Mn.T(14n, q), _); Dou.times2.le(14n, q, Mn.T(2n, q), K.le.trans(q, Nat.double(q), Nat.double(Nat.double(q)), Oe.twice(q), Oe.twice(Nat.double(q))))), Dou.fits.times2(16n, Nm.n16(), q, sixteen(q, h)))

def pairs.of(+q: Nat, +h: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}) -> Pairs(U32.mul(U32.from_nat(q), 16384)):
  +x = Mn.T(13n, q)
  (x, ((%Equal.sym(U32, U32.mul(U32.from_nat(q), 16384), Gr.U(Mn.T(14n, q)), Fm.u32.mul.page(q, sixteen(q, h))) : {U32.to_nat(_) == Nat.double(x) : Nat}; (%Equal.sym(Nat, Nat.double(x), Mn.T(14n, q), Q.times2.out(13n, q)) : {U32.to_nat(Gr.U(Mn.T(14n, q))) == _ : Nat}; Et.number(Mn.T(14n, q), four.fits(q, h)))),
    Equal.trans(Nat, U32.to_nat(U32.shrn(U32.mul(U32.from_nat(q), 16384), 1n)), Mn.W(q), x, Mk.half.size(q, h), Fm.mul.times2(13n, q))))

def pairs(+n: U32, h: Up.Paged(n)) -> Pairs(n):
  match h:
    case (+a, +e):
      +d = U32.div(n, 16384)
      +q = {U32.to_nat(d) : Nat}
      +l = {(%K.most.number() : {Nat.is_lt(q, _) == True{} : Bool}; Equal.trans(Bool, Nat.is_lt(q, U32.to_nat(65536)), U32.is_lt(d, 65536), True{}, Equal.sym(Bool, U32.is_lt(d, 65536), Nat.is_lt(q, U32.to_nat(65536)), Nt.lt.to(d, 65536)), a)) : {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}}
      %e : Pairs(_)
      %Nt.from.to(d) : Pairs(U32.mul(_, 16384))
      pairs.of(q, l)

def half.lt(a: Nat, x: Nat, h: Yes(Nat.is_lt(a, Nat.double(x)))) -> Yes(Nat.is_lt(Q.half(a), x)):
  match a x h:
    case 0n 0n h:
      h
    case 0n 1n+x h:
      {==}
    case 1n 0n h:
      h
    case 1n 1n+x h:
      {==}
    case 2n+a 0n h:
      h
    case 2n+a 1n+x h:
      half.lt(a, x, h)

def half.low(a: Nat) -> Gc.Le(Nat.double(Q.half(a)), a):
  match a:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+b:
      half.low(b)

def half.top(a: Nat) -> Gc.Le(1n+a, Nat.double(1n+Q.half(a))):
  match a:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+b:
      half.top(b)

# a word that is there is in the memory of the places
def there.of(+bs: Mm.Buffers, +j: U32, +n: U32, +m: U32, +e: {Wr.Size(bs, 1) == Some{n} : Mu()}, +f: {Wr.Size(bs, 1) == Some{m} : Mu()}, +l: Yes(U32.is_lt(j, n)), p: Pairs(m)) -> Yes(Nat.is_lt(Q.half(U32.to_nat(j)), Pl.Memory(bs))):
  match p:
    case Tuple{+x, Tuple{+a, +b}}:
      +nm = {K.some.inj(U32, n, m, Equal.trans(Mu(), Some{n}, Wr.Size(bs, 1), Some{m}, Equal.sym(Mu(), Wr.Size(bs, 1), Some{n}, e), f)) : {n == m : U32}}
      %Equal.sym(Mu(), Wr.Size(bs, 1), Some{m}, f) : Yes(Nat.is_lt(Q.half(U32.to_nat(j)), U32.to_nat(U32.shrn(Maybe.default(&2, U32, _, 0), 1n))))
      %Equal.sym(Nat, U32.to_nat(U32.shrn(m, 1n)), x, b) : Yes(Nat.is_lt(Q.half(U32.to_nat(j)), _))
      half.lt(U32.to_nat(j), x, (%a : Yes(Nat.is_lt(U32.to_nat(j), _)); (%Nt.lt.to(j, m) : Yes(_); (%nm : Yes(U32.is_lt(j, _)); l))))

def there(+bs: Mm.Buffers, +j: U32, i: Gc.Alt(Gc.Le(1n, 0n), Wr.In(bs, 1, j)), w: M.Whole(bs, 1)) -> Yes(Nat.is_lt(Q.half(U32.to_nat(j)), Pl.Memory(bs))):
  match i w:
    case Inl{no} _:
      K.ff(Yes(Nat.is_lt(Q.half(U32.to_nat(j)), Pl.Memory(bs))), no)
    case Inr{Tuple{+n, Tuple{+e, +l}}} Tuple{+m, Tuple{+f, +pg}}:
      there.of(bs, j, n, m, e, f, K.and.r(U32.is_lt(j, 1073741824), U32.is_lt(j, n), l), pairs(m, pg))

# A dispatch that stops
# ---------------------

def nobody(-R: Type, +two: Nat, +bs: Mm.Buffers, +l: Nat, +ts: Pl.Tasks(), +x: U32, +hx: Bt.Slot.is(bs, two, l, 104n, x), +nz: Yes(U32.is_ne(x, 0)), h: Go.Owes(two, bs, l, Nil{}, ts)) -> R:
  match h:
    case Inl{+h}:
      K.ff(R, (%Oe.slot.same(bs, two, l, 104n, x, 0, hx, h) : Yes(U32.is_ne(_, 0)); nz))
    case Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{no, _}}}}}}:
      Empty.absurd(R, no)

def stop(l: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, +code: Nat, +arr: Nat, +ds: D.Deals(), +x: U32, +j: U32, +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(bs, 1),
  +f: De.Shaped(N.Turn{g, q, s, r, e, w}, code, arr, Pl.Free(Pl.Memory(bs), Nil{}, 0n, 0, 0), ds), la: N.Lanes.now(63n, N.Turn{g, q, s, r, e, w}, g, e, 0n, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, bs, 0, 0, 0),
  +le: Gc.Le(1n+l, 64n), +ep: N.Lane.link(bs, N.Prog.two(g), l, 47, e), +hx: Bt.Slot.is(bs, N.Prog.two(g), l, 104n, x), +nz: Yes(U32.is_ne(x, 0)), +i: Gc.Alt(Gc.Le(1n, l), Wr.In(bs, 1, j))) -> Yes(Zo.Zones.have(D.Zones(l, ds), T.Touch{True{}, 1, j})):
  match l:
    case 0n:
      +v = {Q.half(U32.to_nat(j)) : Nat}
      Ow.zones(N.Turn{g, q, s, r, e, w}, code, arr, Pl.Free(Pl.Memory(bs), Nil{}, 0n, 0, 0), ds, 0n, v, True{}, j, f, Ow.free(Pl.Memory(bs), Nil{}, 0n, 0, 0, 0n, v, there(bs, j, i, wh), {==}, {==}), (half.low(U32.to_nat(j)), half.top(U32.to_nat(j))))
    case 1n++k:
      nobody(Yes(Zo.Zones.have(D.Zones(1n+k, ds), T.Touch{True{}, 1, j})), N.Prog.two(g), bs, 1n+k, Nil{}, x, hx, nz,
        Go.owes.at(63n, k, N.Turn{g, q, s, r, e, w}, g, e, 0n, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, bs, 0, 0, 0, sm, le, la, ep))

def stop.lanes(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, h: N.Mid.stop(N.Turn{g, q, s, r, e, w}, 0n, w0, a, bs)) -> N.Lanes.now(63n, N.Turn{g, q, s, r, e, w}, g, e, 0n, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, bs, 0, 0, 0):
  match h:
    case Tuple{Tuple{_, Tuple{la, _}}, _}:
      la

# A dispatch that works
# ---------------------

def Seen(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(N.Cells.real(N.Prog.layout(g), bs, cs), Gc.And(N.Echo.now(N.Turn{g, q, s, r, e, w}, 0n, N.Prog.two(g), bs, bs, N.Cells.notes(cs), N.All.tasks(a), S.Said.ids(N.All.said(a))),
    N.Lanes.now(63n, N.Turn{g, q, s, r, e, w}, g, e, 0n, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, bs, p, k, c)))

def seen(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: Pl.On(N.Turn{g, q, s, r, e, w}, w0, a, cs, bs, m, p, k, c)) -> Seen(g, q, s, r, e, w, a, cs, bs, p, k, c):
  match h:
    case Tuple{Tuple{Tuple{Tuple{Tuple{_, Tuple{rl, _}}, _}, Tuple{_, Tuple{_, Tuple{_, Tuple{ec, la}}}}}, _}, _}:
      (rl, (ec, la))

def on.root(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +code: Nat, +arr: Nat, +ds: D.Deals(), +l: Nat, +x: U32, +j: U32, +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(bs, 1),
  +f: De.Shaped(N.Turn{g, q, s, r, e, w}, code, arr, Pl.Places.on(N.Turn{g, q, s, r, e, w}, a, cs, bs, p, k, c), ds), +o: Re.Sole(bs, N.Prog.two(g), e), +hl: Yes(Nat.is_lt(l, 64n)), +le: Gc.Le(1n+l, 64n), +ep: N.Lane.link(bs, N.Prog.two(g), l, 47, e), +he: Bt.Slot.is(bs, N.Prog.two(g), l, 47n, e), +hx: Bt.Slot.is(bs, N.Prog.two(g), l, 104n, x), +nz: Yes(U32.is_ne(x, 0)),
  +hj: {Me.Bin.eval(Sh.Bin.shr{}, x, 2) == Some{j} : Mu()}, +hb: Yes(U32.is_ne(U32.and(j, 1), Me.Bit(De.Bank(N.Turn{g, q, s, r, e, w})))), h: Seen(g, q, s, r, e, w, a, cs, bs, p, k, c)) -> Yes(Zo.Zones.have(D.Zones(l, ds), T.Touch{True{}, 1, j})):
  match h:
    case Tuple{+rl, Tuple{+ec, +la}}:
      Oe.owed(g, q, s, r, e, w, a, cs, bs, p, k, c, code, arr, ds, l, x, j, sm, wh, f, rl, ec, la, o, hl, le, ep, he, hx, nz, hj, hb)

# LEMMA
def root(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +code: Nat, +arr: Nat, +xs: Dd.Places(), +ds: D.Deals(), +l: Nat, +x: U32, +j: U32, +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(bs, 1), +f: De.Shaped(N.Turn{g, q, s, r, e, w}, code, arr, xs, ds),
  rel: Pl.Rel()(N.Turn{g, q, s, r, e, w})(w0)(a)(bs)(xs), +o: Re.Sole(bs, N.Prog.two(g), e), +hl: Yes(Nat.is_lt(l, 64n)), +le: Gc.Le(1n+l, 64n), +ep: N.Lane.link(bs, N.Prog.two(g), l, 47, e), +he: Bt.Slot.is(bs, N.Prog.two(g), l, 47n, e), +hx: Bt.Slot.is(bs, N.Prog.two(g), l, 104n, x), +nz: Yes(U32.is_ne(x, 0)),
  +hj: {Me.Bin.eval(Sh.Bin.shr{}, x, 2) == Some{j} : Mu()}, +hb: Yes(U32.is_ne(U32.and(j, 1), Me.Bit(De.Bank(N.Turn{g, q, s, r, e, w})))), +i: Gc.Alt(Gc.Le(1n, l), Wr.In(bs, 1, j))) -> Yes(Zo.Zones.have(D.Zones(l, ds), T.Touch{True{}, 1, j})):
  match rel:
    case Inl{Tuple{+cs, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{+on, +ex}}}}}}}:
      +se = {seen(g, q, s, r, e, w, w0, a, cs, bs, m, p, k, c, on) : Seen(g, q, s, r, e, w, a, cs, bs, p, k, c)}
      +t = {N.Turn{g, q, s, r, e, w} : N.Turn}
      on.root(g, q, s, r, e, w, a, cs, bs, p, k, c, code, arr, ds, l, x, j, sm, wh, (%ex : De.Shaped(t, code, arr, _, ds); f), o, hl, le, ep, he, hx, nz, hj, hb, se)
    case Inr{Tuple{+st, +ex}}:
      stop(l, g, q, s, r, e, w, bs, code, arr, ds, x, j, sm, wh, (%ex : De.Shaped(N.Turn{g, q, s, r, e, w}, code, arr, _, ds); f), stop.lanes(g, q, s, r, e, w, w0, a, bs, st), le, ep, hx, nz, i)
