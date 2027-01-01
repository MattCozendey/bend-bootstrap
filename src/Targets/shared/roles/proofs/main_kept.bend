# roles: what a role has while its own functions run
# ==================================================
#
# The functions of a role write low words, make cells, set Reg.next and leave slots free. Each of this keeps the heap, the table
# of the slots and all that a word holds.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../main.bend as Ma
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Tu
import ./state.bend as St
import ./talk_held.bend as H
import ./talk_slots.bend as Ts

def Spots() -> Data:
  List<&2, Gc.Spot>

# the c slots from a on are past the low words, and in front of all cells
def Slots.in(+y: Rt.Layout, +a: Nat, +c: Nat) -> Data:
  Gc.And(Gc.Le(40n, a), Gc.And(Gc.Le(Nat.add(c, Nat.add(a, c)), Rt.Layout.start(y)), Gc.Le(Nat.add(c, Nat.add(a, c)), Rt.Layout.old(y))))

def Stand(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots()) -> Data:
  Gc.And(Hp.Live(y, q, max, r, g, new, old), Gc.And(Ah.Flats(m, max), Gc.And(H.Table(ss, xs, m, new, old, a, c), St.Floor.at(Ss.Here{m, r, g, new, old}))))

# the parts of these facts
def in.a(-y: Rt.Layout, -a: Nat, -c: Nat, h: Slots.in(y, a, c)) -> Gc.Le(40n, a):
  (h, _) = h
  h

def in.start(-y: Rt.Layout, -a: Nat, -c: Nat, h: Slots.in(y, a, c)) -> Gc.Le(Nat.add(c, Nat.add(a, c)), Rt.Layout.start(y)):
  (_, (h, _)) = h
  h

def in.old(-y: Rt.Layout, -a: Nat, -c: Nat, h: Slots.in(y, a, c)) -> Gc.Le(Nat.add(c, Nat.add(a, c)), Rt.Layout.old(y)):
  (_, (_, h)) = h
  h

def low.a(+y: Rt.Layout, +a: Nat, +c: Nat, h: Slots.in(y, a, c)) -> Gc.Le(32n, a):
  K.le.trans(32n, 40n, a, {==}, in.a(y, a, c, h))

def st.live(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -a: Nat, -c: Nat, -ss: H.Seens(), -xs: T.Slots(), -m: T.Mem(), -r: Gc.Regs, -g: Hp.Eng, -new: Spots(), -old: Spots(), h: Stand(y, q, max, a, c, ss, xs, m, r, g, new, old)) -> Hp.Live(y, q, max, r, g, new, old):
  (h, _) = h
  h

def st.flats(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -a: Nat, -c: Nat, -ss: H.Seens(), -xs: T.Slots(), -m: T.Mem(), -r: Gc.Regs, -g: Hp.Eng, -new: Spots(), -old: Spots(), h: Stand(y, q, max, a, c, ss, xs, m, r, g, new, old)) -> Ah.Flats(m, max):
  (_, (h, _)) = h
  h

def st.table(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -a: Nat, -c: Nat, -ss: H.Seens(), -xs: T.Slots(), -m: T.Mem(), -r: Gc.Regs, -g: Hp.Eng, -new: Spots(), -old: Spots(), h: Stand(y, q, max, a, c, ss, xs, m, r, g, new, old)) -> H.Table(ss, xs, m, new, old, a, c):
  (_, (_, (h, _))) = h
  h

def st.floor(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -a: Nat, -c: Nat, -ss: H.Seens(), -xs: T.Slots(), -m: T.Mem(), -r: Gc.Regs, -g: Hp.Eng, -new: Spots(), -old: Spots(), h: Stand(y, q, max, a, c, ss, xs, m, r, g, new, old)) -> St.Floor.at(Ss.Here{m, r, g, new, old}):
  (_, (_, (_, h))) = h
  h

# the frame at the bottom, and where Reg.from is
def floor.mem(+r: Gc.Regs, +g: Hp.Eng, +m: T.Mem(), +new: Spots(), +old: Spots(), +n: T.Mem(), +new2: Spots(), +old2: Spots(), +k: Ah.Keeps(m, new, old, n, new2, old2), h: St.Floor.at(Ss.Here{m, r, g, new, old})) -> St.Floor.at(Ss.Here{n, r, g, new2, old2}):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} Tuple{b, s}: (Ah.keep(Re.Frames.tree(Nil{}), m, new, old, n, new2, old2, k, Tu.Turn.frame(), b), s)

def floor.up(r: Gc.Regs, +g: Hp.Eng, +m: T.Mem(), +new: Spots(), +old: Spots(), +p: Nat, h: St.Floor.at(Ss.Here{m, r, g, new, old})) -> St.Floor.at(Ss.Here{m, Hp.Regs.at(r, p), g, new, old}):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h: h

def floor.next(r: Gc.Regs, +g: Hp.Eng, +m: T.Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, h: St.Floor.at(Ss.Here{m, r, g, new, old})) -> St.Floor.at(Ss.Here{m, Hp.Regs.keep(r, w), g, new, old}):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h: h

def floor.ended(r: Gc.Regs, +g: Hp.Eng, +e: Hp.Eng, +m: T.Mem(), +new: Spots(), +old: Spots(), +end: Nat, +up: Gc.Le(Gc.Regs.end(r), end), h: St.Floor.at(Ss.Here{m, r, g, new, old})) -> St.Floor.at(Ss.Here{m, Hp.Regs.ended(r, end), e, new, old}):
  match r up h:
    case Gc.Regs{_, _, +from, _, +top, _, +e0, _} +up Tuple{b, Tuple{f, Tuple{l, t}}}: (b, (f, (l, K.le.trans(top, e0, end, t, up))))

def tb.raw(-ss: H.Seens(), -xs: T.Slots(), -m: T.Mem(), -new: Spots(), -old: Spots(), -a: Nat, -c: Nat, h: H.Table(ss, xs, m, new, old, a, c)) -> T.Table(xs, m, a, c):
  (h, _) = h
  h

def tb.few(-ss: H.Seens(), -xs: T.Slots(), -m: T.Mem(), -new: Spots(), -old: Spots(), -a: Nat, -c: Nat, h: H.Table(ss, xs, m, new, old, a, c)) -> Gc.Le(T.Len(xs), c):
  ((_, (h, _)), _) = h
  h

def tb.gaps(-ss: H.Seens(), -xs: T.Slots(), -m: T.Mem(), -new: Spots(), -old: Spots(), -a: Nat, -c: Nat, h: H.Table(ss, xs, m, new, old, a, c)) -> H.Gaps(xs, m, Nat.add(a, c)):
  (_, (h, _)) = h
  h

def tb.held(-ss: H.Seens(), -xs: T.Slots(), -m: T.Mem(), -new: Spots(), -old: Spots(), -a: Nat, -c: Nat, h: H.Table(ss, xs, m, new, old, a, c)) -> H.Seens.held(ss, xs, m, new, old):
  (_, (_, h)) = h
  h

# Where the cells are
# -------------------

def top.fit(+y: Rt.Layout, r: Gc.Regs, +new: Spots(), +old: Spots(), +top: Nat, +ls: Gc.Le(top, Rt.Layout.start(y)), +lo: Gc.Le(top, Rt.Layout.old(y)), h: Gc.Regs.fit(y, r, new, old)) -> Gc.Le(top, Gc.Regs.hp(r)):
  match r h:
    case Gc.Regs{+hp, _, +from, +to, +tp, _, _, _} Inl{Tuple{_, Tuple{f, _}}}:
      K.le.trans(top, Rt.Layout.start(y), hp, ls, Wr.fit.le(new, Rt.Layout.start(y), hp, f))
    case Gc.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{_, Tuple{g, _}}}}:
      K.le.trans(top, Rt.Layout.old(y), hp, lo, Wr.old.le(from, to, old, Rt.Layout.old(y), hp, g))

def end.fit(+y: Rt.Layout, r: Gc.Regs, +new: Spots(), +old: Spots(), h: Gc.Regs.fit(y, r, new, old)) -> Gc.And(Gc.Le(Gc.Regs.hp(r), Gc.Regs.end(r)), Gc.Le(Rt.Layout.old(y), Gc.Regs.end(r))):
  match r h:
    case Gc.Regs{+hp, _, +from, +to, +tp, _, +end, _} Inl{Tuple{_, Tuple{_, Tuple{+ho, Tuple{g, +te}}}}}:
      +oe = {K.le.trans(Rt.Layout.old(y), tp, end, Wr.old.le(from, to, old, Rt.Layout.old(y), tp, g), te) : Gc.Le(Rt.Layout.old(y), end)}
      (K.le.trans(hp, Rt.Layout.old(y), end, ho, oe), oe)
    case Gc.Regs{+hp, +lim, +from, +to, _, _, +end, _} Inr{Tuple{+ol, Tuple{_, Tuple{_, Tuple{+hl, +le}}}}}:
      (K.le.trans(hp, Nat.add(Rt.Layout.spare(y), lim), end, hl, le), K.le.trans(Rt.Layout.old(y), lim, end, ol, K.le.trans(lim, Nat.add(Rt.Layout.spare(y), lim), end, L.le.up(Rt.Layout.spare(y), lim), le)))

# the pages end at end
def Ends(+g: Hp.Eng, +end: Nat) -> Data:
  Gc.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Gc.Pages.most(), end))

def ends.of(+r: Gc.Regs, g: Hp.Eng, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +new: Spots(), +old: Spots(), live: Hp.Live(y, q, max, r, g, new, old)) -> Ends(g, Gc.Regs.end(r)):
  match g live:
    case Hp.Eng{+pages, +mx, +oks} Tuple{Tuple{_, Tuple{_, Tuple{+e, Tuple{+le, +up}}}}, _}:
      (e, (%Equal.sym(Nat, Gc.Regs.end(r), Nat.mul(pages, Nt.Page.words()), e) : Ft.Cap(Gc.Pages.most(), _); Ft.cap.of(Gc.Pages.most(), pages, K.le.trans(pages, mx, U32.to_nat(Gc.Pages.most()), le, Ft.upto.le(mx, Gc.Pages.most(), up)))))

# Where the slots are
# -------------------

def end.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Hp.Live(y, q, max, r, g, new, old)) -> {Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  L.fst({Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Gc.Pages.most(), Gc.Regs.end(r)), ends.of(r, g, y, q, max, new, old, live))

def cap.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Hp.Live(y, q, max, r, g, new, old)) -> Ft.Cap(Gc.Pages.most(), Gc.Regs.end(r)):
  L.snd({Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Gc.Pages.most(), Gc.Regs.end(r)), ends.of(r, g, y, q, max, new, old, live))

def hp.end(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Hp.Live(y, q, max, r, g, new, old)) -> Gc.Le(Gc.Regs.hp(r), Gc.Regs.end(r)):
  L.fst(Gc.Le(Gc.Regs.hp(r), Gc.Regs.end(r)), Gc.Le(Rt.Layout.old(y), Gc.Regs.end(r)), end.fit(y, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live)))

def top.end(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +in: Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old)) -> Gc.Le(Nat.add(c, Nat.add(a, c)), Gc.Regs.end(r)):
  K.le.trans(Nat.add(c, Nat.add(a, c)), Rt.Layout.old(y), Gc.Regs.end(r), in.old(y, a, c, in), L.snd(Gc.Le(Gc.Regs.hp(r), Gc.Regs.end(r)), Gc.Le(Rt.Layout.old(y), Gc.Regs.end(r)), end.fit(y, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live))))

def top.hp(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +in: Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old)) -> Gc.Le(Nat.add(c, Nat.add(a, c)), Gc.Regs.hp(r)):
  top.fit(y, r, new, old, Nat.add(c, Nat.add(a, c)), in.start(y, a, c, in), in.old(y, a, c, in), Wr.live.fit(y, q, max, r, g, new, old, live))

# FACT: what the proofs on the code of a slot ask
def place(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +in: Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old)) -> R.Place(a, c, Gc.Regs.end(r), g):
  (end.of(y, q, max, r, g, new, old, live), (cap.of(y, q, max, r, g, new, old, live), (low.a(y, a, c, in), top.end(y, q, max, a, c, r, g, new, old, in, live))))

def low.cells(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +in: Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old)) -> Ts.Low(new, old, Nat.add(c, Nat.add(a, c))):
  Ts.low.live(y, q, max, r, g, new, old, Nat.add(c, Nat.add(a, c)), in.start(y, a, c, in), in.old(y, a, c, in), live)

# Low words
# ---------

def Is.low(+b: Nat) -> Data:
  Gc.And(Gc.Le(4n, b), Gc.And({Nat.is_eq(31n, b) == False{} : Bool}, Gc.Le(1n+b, 40n)))

def low.four(-b: Nat, h: Is.low(b)) -> Gc.Le(4n, b):
  (h, _) = h
  h

def low.used(-b: Nat, h: Is.low(b)) -> {Nat.is_eq(31n, b) == False{} : Bool}:
  (_, (h, _)) = h
  h

def low.most(-b: Nat, h: Is.low(b)) -> Gc.Le(1n+b, 40n):
  (_, (_, h)) = h
  h

def low.out(+b: Nat, +a: Nat, +c: Nat, +a40: Gc.Le(40n, a), +h: Is.low(b)) -> Fe.Out(b, a, c):
  +ba = {K.le.trans(1n+b, 40n, a, low.most(b, h), a40) : Gc.Le(1n+b, a)}
  (low.used(b, h), (Inl{ba}, Inl{K.le.trans(1n+b, a, Nat.add(a, c), ba, K.le.add(a, c))}))

def low.end(+b: Nat, +y: Rt.Layout, +a: Nat, +c: Nat, +end: Nat, +in: Slots.in(y, a, c), h: Is.low(b), +le: Gc.Le(Nat.add(c, Nat.add(a, c)), end)) -> Gc.Le(1n+b, end):
  K.le.trans(1n+b, a, end, K.le.trans(1n+b, 40n, a, low.most(b, h), in.a(y, a, c, in)), K.le.trans(a, Nat.add(c, Nat.add(a, c)), end, L.lin([a, c], L.V{0n}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), le))

# FACT: a low word is written
def low.keeps(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +in: Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +b: Nat, +w: Nt.Wd, +lb: Is.low(b)) -> Ah.Keeps(m, new, old, Nt.Wds.set(m, b, w), new, old):
  +top = Nat.add(c, Nat.add(a, c))
  Ts.quiet(m, new, old, top, b, w, low.four(b, lb), low.end(b, y, a, c, top, in, lb, K.le.refl(top)), low.cells(y, q, max, a, c, r, g, new, old, in, live))

def low.stand(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +in: Slots.in(y, a, c), h: Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +b: Nat, +w: Nt.Wd, +lb: Is.low(b)) ->
  Stand(y, q, max, a, c, ss, xs, Nt.Wds.set(m, b, w), r, g, new, old):
  (+live, (fl, (t, fo))) = h
  +kp = {low.keeps(y, q, max, a, c, m, r, g, new, old, in, live, b, w, lb) : Ah.Keeps(m, new, old, Nt.Wds.set(m, b, w), new, old)}
  (live, (Ah.flats.move(m, Nt.Wds.set(m, b, w), max, Me.get.other(m, b, Nt.Flat.at(), w, Me.ne.gt(b, Nt.Flat.at(), K.le.trans(2n, 4n, b, {==}, low.four(b, lb)))), fl),
    (Ts.table.set(ss, xs, m, new, old, a, c, b, w, low.out(b, a, c, in.a(y, a, c, in), lb), kp, t), floor.mem(r, g, m, new, old, Nt.Wds.set(m, b, w), new, old, kp, fo))))

# FACT: what the code does with a low word
def low.store(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +in: Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +b: Nat, +w: Nt.Wd, +lb: Is.low(b)) ->
  {Nt.State.store(R.St(m, r, g), b, w) == Some{R.St(Nt.Wds.set(m, b, w), r, g)} : Maybe<&2, Nt.State>}:
  O.store(m, r, g, Gc.Regs.end(r), b, w, end.of(y, q, max, r, g, new, old, live), low.end(b, y, a, c, Gc.Regs.end(r), in, lb, top.end(y, q, max, a, c, r, g, new, old, in, live)), K.le.trans(2n, 4n, b, {==}, low.four(b, lb)))

def low.load(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +in: Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +b: Nat, +w: Nt.Wd, +lb: Is.low(b), +h: {Nt.Mem.get(m, b) == w : Nt.Wd}, +ls: T.Mem()) ->
  {Nt.State.exp(R.St(m, r, g), Ma.Low.get(b), ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  %h : {Nt.State.exp(R.St(m, r, g), Ma.Low.get(b), ls) == Some{_} : Maybe<&2, Nt.Wd>}
  O.load(m, Hp.Eng.pages(g), Gc.Regs.end(r), b, 0n, end.of(y, q, max, r, g, new, old, live), low.end(b, y, a, c, Gc.Regs.end(r), in, lb, top.end(y, q, max, a, c, r, g, new, old, in, live)))

# Cells
# -----

def past.put(ws: T.Mem(), +xs: T.Slots(), +m: T.Mem(), +k: Nat, +a: Nat, +c: Nat, +lo: Gc.Le(32n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), k), t: Gc.And(T.Table(xs, m, a, c), H.Gaps(xs, m, Nat.add(a, c)))) ->
  Gc.And(T.Table(xs, Nt.Mem.put(ws, m, k), a, c), H.Gaps(xs, Nt.Mem.put(ws, m, k), Nat.add(a, c))):
  match ws t:
    case Nil{} t:
      t
    case Con{+w, +rest} Tuple{Tuple{hu, Tuple{+hc, h}}, g}:
      +n = T.Len(xs)
      +ov = {Inr{L.lin([n, a, c, k], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}], (hc, (past, Unit{})), {==})} : T.Apart(k, n, Nat.add(a, c))}
      +os = {Inr{L.lin([n, a, c, k], L.P{L.V{0n}, L.V{1n}}, L.V{3n}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}], (hc, (past, Unit{})), {==})} : T.Apart(k, n, a)}
      +lk = {K.le.trans(32n, a, k, lo, K.le.trans(a, Nat.add(c, Nat.add(a, c)), k, L.lin([a, c], L.V{0n}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), past)) : Gc.Le(32n, k)}
      past.put(rest, xs, Nt.Wds.set(m, k, w), 1n+k, a, c, lo, K.le.trans(Nat.add(c, Nat.add(a, c)), k, 1n+k, past, L.le.up(1n, k)),
        ((R.used.keep(m, k, w, n, lk, hu), (hc, T.has.keep(xs, m, k, w, a, Nat.add(a, c), os, ov, h))), Ts.gaps.keep(xs, m, k, w, Nat.add(a, c), ov, g)))

# the heap after a new cell with the words ws
def New(+y: Rt.Layout, +r: Gc.Regs, +new: Spots(), +ws: T.Mem()) -> Spots():
  Hp.New.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), Nv.Wds.length(ws)}, new)

def Old(+y: Rt.Layout, +r: Gc.Regs, +old: Spots(), +ws: T.Mem()) -> Spots():
  Hp.Old.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), Nv.Wds.length(ws)}, old)

def Up(+r: Gc.Regs, +ws: T.Mem()) -> Gc.Regs:
  Hp.Regs.at(r, Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r)))

def cell.kept(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +t: Nt.Cell, +ws: T.Mem(), +zs: Gc.Tree, fl: Ah.Flats(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), max),
  p: Gc.And(T.Table(xs, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), a, c), H.Gaps(xs, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Nat.add(a, c))), +hh: H.Seens.held(ss, xs, m, new, old), +fo: St.Floor.at(Ss.Here{m, r, g, new, old}), made: Ah.Cell.made(y, q, max, m, r, g, new, old, t, ws, zs)) ->
  Stand(y, q, max, a, c, ss, xs, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Up(r, ws), g, New(y, r, new, ws), Old(y, r, old, ws)):
  (tt, gg) = p
  (_, (live, (+keeps, _))) = made
  (live, (fl, ((tt, (gg, Ts.held.keep(ss, xs, m, new, old, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), New(y, r, new, ws), Old(y, r, old, ws), keeps, hh))),
    floor.up(r, g, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), New(y, r, new, ws), Old(y, r, old, ws), Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r)), floor.mem(r, g, m, new, old, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), New(y, r, new, ws), Old(y, r, old, ws), keeps, fo)))))

# FACT: a new cell
def cell.stand(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +in: Slots.in(y, a, c), +h: Stand(y, q, max, a, c, ss, xs, m, r, g, new, old),
  +t: Nt.Cell, +ws: T.Mem(), +zs: Gc.Tree, +holds: Ah.Holds.all(zs, m, new, old, ws), +shape: Hp.Cell.shape(t, ws), +room: Gc.Le(Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r)), Hp.Regs.lim(r))) ->
  Gc.And(Ah.Cell.made(y, q, max, m, r, g, new, old, t, ws, zs), Stand(y, q, max, a, c, ss, xs, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Up(r, ws), g, New(y, r, new, ws), Old(y, r, old, ws))):
  +live = {st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
  +t0 = {st.table(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : H.Table(ss, xs, m, new, old, a, c)}
  +hp = Gc.Regs.hp(r)
  +made = {Ah.cell(y, fine, q, max, m, r, g, new, old, live, t, ws, zs, holds, shape, K.le.trans(Nat.add(Nv.Wds.length(ws), hp), Hp.Regs.lim(r), Hp.Regs.most(y, r), room, L.le.up(Rt.Layout.spare(y), Hp.Regs.lim(r)))) : Ah.Cell.made(y, q, max, m, r, g, new, old, t, ws, zs)}
  (made, cell.kept(y, q, max, a, c, ss, xs, m, r, g, new, old, t, ws, zs, Ah.flats.put(ws, m, hp, max, Ah.low.hp(y, fine, q, max, r, g, new, old, live), st.flats(y, q, max, a, c, ss, xs, m, r, g, new, old, h)),
    past.put(ws, xs, m, hp, a, c, low.a(y, a, c, in), top.hp(y, q, max, a, c, r, g, new, old, in, live), (tb.raw(ss, xs, m, new, old, a, c, t0), tb.gaps(ss, xs, m, new, old, a, c, t0))), tb.held(ss, xs, m, new, old, a, c, t0), st.floor(y, q, max, a, c, ss, xs, m, r, g, new, old, h), made))

# FACT: a new cell leaves the low words
def cell.low(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +in: Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +ws: T.Mem(), +b: Nat, lb: Is.low(b)) -> {Nt.Mem.get(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  Me.get.low(ws, m, Gc.Regs.hp(r), b, low.end(b, y, a, c, Gc.Regs.hp(r), in, lb, top.hp(y, q, max, a, c, r, g, new, old, in, live)))

# Reg.next
# --------

def next.stand(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), h: Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +w: Nt.Wd) -> Stand(y, q, max, a, c, ss, xs, m, Hp.Regs.keep(r, w), g, new, old):
  (+live, (fl, (t, fo))) = h
  (Hp.next(y, q, max, r, g, new, old, live, w), (fl, (t, floor.next(r, g, m, new, old, w, fo))))

# A slot that is free
# -------------------

def Is.in(+xs: T.Slots(), +i: Nat) -> Bool:
  Nat.is_lt(i, T.Len(xs))

def free.stand(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +in: Slots.in(y, a, c), +h: Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +i: Nat) ->
  Gc.And(Ah.Keeps(m, new, old, Fe.Free.mem(Is.in(xs, i), xs, m, a, c, i), new, old), Stand(y, q, max, a, c, Ts.Free(Is.in(xs, i), ss, i), Fe.Free(Is.in(xs, i), xs, i), Fe.Free.mem(Is.in(xs, i), xs, m, a, c, i), r, g, new, old)):
  +live = {st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
  +t = {st.table(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : H.Table(ss, xs, m, new, old, a, c)}
  +hc = {tb.few(ss, xs, m, new, old, a, c, t) : Gc.Le(T.Len(xs), c)}
  +low = {low.cells(y, q, max, a, c, r, g, new, old, in, live) : Ts.Low(new, old, Nat.add(c, Nat.add(a, c)))}
  +lo = {low.a(y, a, c, in) : Gc.Le(32n, a)}
  +k = {Ts.quiet.free(Is.in(xs, i), xs, m, new, old, a, c, i, lo, hc, {==}, low) : Ah.Keeps(m, new, old, Fe.Free.mem(Is.in(xs, i), xs, m, a, c, i), new, old)}
  +l1 = {K.le.trans(2n, 32n, a, {==}, lo) : Gc.Le(2n, a)}
  (k, (live, (Ah.flats.move(m, Fe.Free.mem(Is.in(xs, i), xs, m, a, c, i), max, Fe.free.same(Is.in(xs, i), xs, m, a, c, i, Nt.Flat.at(), {==}, hc, ({==}, (Inl{l1}, Inl{K.le.trans(2n, a, Nat.add(a, c), l1, K.le.add(a, c))}))), st.flats(y, q, max, a, c, ss, xs, m, r, g, new, old, h)),
    (Ts.table.free(Is.in(xs, i), ss, xs, m, new, old, a, c, i, lo, {==}, low, t), floor.mem(r, g, m, new, old, Fe.Free.mem(Is.in(xs, i), xs, m, a, c, i), new, old, k, st.floor(y, q, max, a, c, ss, xs, m, r, g, new, old, h))))))

def free.low(+y: Rt.Layout, +a: Nat, +c: Nat, +xs: T.Slots(), +m: T.Mem(), +in: Slots.in(y, a, c), +hc: Gc.Le(T.Len(xs), c), +i: Nat, +b: Nat, +lb: Is.low(b)) -> {Nt.Mem.get(Fe.Free.mem(Is.in(xs, i), xs, m, a, c, i), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  Fe.free.same(Is.in(xs, i), xs, m, a, c, i, b, {==}, hc, low.out(b, a, c, in.a(y, a, c, in), lb))
