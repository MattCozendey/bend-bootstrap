# roles: the ticket of an offer, and the memory that the host reads
# =================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Gl
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as Gb
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../Pair/role.bend as Ro
import ../slots.bend as Ss
import ../main.bend as Ma
import ../../../Pair/tuning.bend as Pt
import ./offer_off.bend as Oo
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./row_bytes.bend as Rb
import ./message_fields.bend as Mf
import ./block_spec.bend as Bs
import ./block_read.bend as Br
import ./commands_evict.bend as Ev
import ./said_base.bend as Sb
import ./said_put.bend as Sp
import ./said_rows.bend as Sr
import ./offer_fields.bend as Of
import ./offer_levels.bend as Lv
import ./offer_open.bend as Op
import ./offer_write.bend as Ow
import ./offer_say.bend as Os

# The slot
# --------

def Open() -> T.Slot():
  Some{T.Full{0n, Nt.Wd.nil{}}}

# whether the ticket t has a slot
def Few(+t: Nat) -> Data:
  {Nat.is_lt(t, U32.to_nat(Pt.slots())) == True{} : Bool}

def least.exp(+k: Nat, +e: Maybe<&2, Nt.Wd>, +he: {e == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +few: Few(k)) -> {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, e, Some{Nt.Wd.num{U32.to_nat(Pt.slots())}}), e, Some{Nt.Wd.num{U32.to_nat(Pt.slots())}}) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}:
  +n = U32.to_nat(Pt.slots())
  %Equal.sym(Maybe<&2, Nt.Wd>, e, Some{Nt.Wd.num{k}}, he) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, _, Some{Nt.Wd.num{n}}), _, Some{Nt.Wd.num{n}}) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Bool, Nat.is_lt(k, n), True{}, few) : {Nt.Exp.if.run(Some{_}, Some{Nt.Wd.num{k}}, Some{Nt.Wd.num{n}}) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}
  {==}

def slot.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, v: U32, +k: Nat, +hv: {U32.to_nat(v) == k : Nat}, +he: {Nt.State.exp(R.St(m, r, g), e, ls) == Some{S.Wd.u32(v)} : Maybe<&2, Nt.Wd>}, +f: {Nt.Nat.fits(Nat.mul(2n, k)) == True{} : Bool}, +few: Few(k)) ->
  R.Num(m, r, g, ls, Ss.Slot.ticket(e), Nat.mul(2n, k)):
  match v hv he:
    case U32{+w} +hv +he:
      +n = Rt.Op1(Nt.Op.num{}, e)
      +most = Rt.N(U32.to_nat(Pt.slots()))
      Ao.op.at(Nt.Op.mul{}, Nt.State.exp(R.St(m, r, g), Nt.Exp.if{Nt.Test.lt{}, n, most, n, most}, ls), Some{Nt.Wd.num{2n}}, Nt.Wd.num{k}, Nt.Wd.num{2n}, Some{Nt.Wd.num{Nat.mul(2n, k)}},
        least.exp(k, Nt.State.exp(R.St(m, r, g), n, ls), Ao.op.at(Nt.Op.num{}, Nt.State.exp(R.St(m, r, g), e, ls), Some{Nt.Wd.none{}}, Nt.Wd.u32{w}, Nt.Wd.none{}, Some{Nt.Wd.num{k}}, he, {==}, (%hv : {Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{w}, Nt.Wd.none{}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; Ev.num.run(w, Nt.Wd.none{}))), few),
        {==}, Ao.mul(k, 2n, f))

# the memory with the slot of the ticket. j: how many slots get a place
def Slots(+j: Nat, +m: T.Mem(), +a: Nat, +c: Nat, +xs: T.Slots(), +t: Nat) -> T.Mem():
  R.Put.mem(j, m, a, c, T.Len(xs), Nat.mul(2n, t), Open())

def out.past(+a: Nat, +c: Nat, +b: Nat, +lo: Gc.Le(32n, a), +h: Gc.Le(Nat.add(c, Nat.add(a, c)), b)) -> Fe.Out(b, a, c):
  (Me.ne.lt(31n, b, L.lin([a, c, b], L.C{32n}, L.V{2n}, [L.F{L.C{32n}, L.V{0n}}, L.F{L.P{L.V{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (lo, (h, Unit{})), {==})),
    (Inr{L.lin([a, c, b], L.P{L.V{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.V{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (h, Unit{}), {==})}, Inr{h}))

def slots.high(k: Nat, +j: Nat, +m: T.Mem(), +a: Nat, +c: Nat, +xs: T.Slots(), +t: Nat, +hi: Gc.Le(1n+Nat.mul(2n, t), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, t)), +lo: Gc.Le(32n, a), +b: Nat, +h: Gc.Le(Nat.add(c, Nat.add(a, c)), b)) -> {Hp.Mem.words(k, Slots(j, m, a, c, xs, t), b) == Hp.Mem.words(k, m, b) : T.Mem()}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +n = Slots(j, m, a, c, xs, t)
      Me.words.eq(Nt.Mem.get(n, b), Nt.Mem.get(m, b), Hp.Mem.words(p, n, 1n+b), Hp.Mem.words(p, m, 1n+b), Fe.put.same(j, m, a, c, T.Len(xs), Nat.mul(2n, t), Open(), b, hi, far, out.past(a, c, b, lo, h)),
        slots.high(p, j, m, a, c, xs, t, hi, far, lo, 1n+b, K.le.trans(Nat.add(c, Nat.add(a, c)), b, 1n+b, h, L.le.up(1n, b))))

def slots.low(+j: Nat, +m: T.Mem(), +a: Nat, +c: Nat, +xs: T.Slots(), +t: Nat, +hi: Gc.Le(1n+Nat.mul(2n, t), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, t)), +lo: Gc.Le(32n, a)) -> {Nt.Mem.get(Slots(j, m, a, c, xs, t), 26n) == Nt.Mem.get(m, 26n) : Nt.Wd}:
  +h = {K.le.trans(27n, 32n, a, {==}, lo) : Gc.Le(27n, a)}
  Fe.put.same(j, m, a, c, T.Len(xs), Nat.mul(2n, t), Open(), 26n, hi, far, ({==}, (Inl{h}, Inl{K.le.trans(27n, a, Nat.add(a, c), h, K.le.add(a, c))})))

# LEMMA: the code after a block: its bytes bs are at p, and the slots before p
def say.does(+b: Nat, +n: Nat, +ls: T.Mem(), +len: {Nv.Wds.length(ls) == 10n+n : Nat}, +bs: S.Bytes(), +k: Nat, +m: T.Mem(), +p: Nat, +t: Nat, +w: Nt.Wd, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +low: Gc.Le(39n, end), +q: Nat, +fs: R.Funs(),
  +a: Nat, +c: Nat, +xs: T.Slots(), +j: Nat, +tab: T.Table(xs, m, a, c), +fput: {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.put(Ma.Code.slots(b))}) == Some{Ss.Fun.put(Ma.Code.slots(b), Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, +lo: Gc.Le(32n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), p), +hi: Gc.Le(1n+Nat.mul(2n, t), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, t)), +sj: Gc.Le(1n+j, q),
  +fw: Mf.Writes(Ma.Code.codec(b), fs), +ip: Of.Is(ls, 5n+n, Nt.Wd.adr{p}), +ie: Of.Is(ls, 9n+n, Nt.Wd.num{By.len(bs)}), +ic: Of.Is(ls, 4n+n, w), +ht: {Nt.Mem.get(m, 26n) == Nt.Wd.num{t} : Nt.Wd}, +ft: {Nt.Nat.fits(1n+t) == True{} : Bool}, +f0: {Nt.Nat.fits(t) == True{} : Bool}, +f2: {Nt.Nat.fits(Nat.mul(2n, t)) == True{} : Bool}, +e8: Sr.Eights(bs, k), +fs0: Few(t),
  +fk: {Nt.Nat.fits(Nat.add(k, p)) == True{} : Bool}, +f8: {Nt.Nat.fits8(Nat.add(k, p)) == True{} : Bool}, +fp: {Nt.Nat.fits(p) == True{} : Bool}, +fm: {Nt.Nat.fits(Nat.mul(8n, p)) == True{} : Bool}, +fl: {Nt.Nat.fits(By.len(bs)) == True{} : Bool},
  +has: By.words(bs, m, p), +room: S.Room(Rb.End(Os.Vs(t, p, By.len(bs)), bs), p, end, g), +steps: Gc.Le(5n, q)) ->
  Do.Does(Op.Say(b, n), q, ls, R.St(m, r, g), fs, Nt.Res.ret{Nt.Status.more(), R.St(Os.Final(Slots(j, m, a, c, xs, t), p, bs, Ro.Tell.bytes(Os.Tell(t, p, By.len(bs))), k, t), Hp.Regs.keep(r, w), g)}):
  +n0 = {Nt.Wd.num{0n} : Nt.Wd}
  +ms = Slots(j, m, a, c, xs, t)
  +l3 = {K.le.trans(Nat.add(a, c), Nat.add(c, Nat.add(a, c)), p, L.le.up(c, Nat.add(a, c)), past) : Gc.Le(Nat.add(a, c), p)}
  +a32 = {K.le.trans(32n, a, p, lo, K.le.trans(a, Nat.add(a, c), p, K.le.add(a, c), l3)) : Gc.Le(32n, p)}
  +pe = {L.lin([p, end, Nt.Byte.words(By.len(Rb.End(Os.Vs(t, p, By.len(bs)), bs)))], L.V{0n}, L.V{1n}, [L.F{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}], (L.snd(Gc.Le(2n, p), Gc.Le(Nat.add(Nt.Byte.words(By.len(Rb.End(Os.Vs(t, p, By.len(bs)), bs))), p), end), L.snd(Ft.Cap(Gc.Pages.most(), end), Gc.And(Gc.Le(2n, p), Gc.Le(Nat.add(Nt.Byte.words(By.len(Rb.End(Os.Vs(t, p, By.len(bs)), bs))), p), end)),
    L.snd({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Gc.And(Ft.Cap(Gc.Pages.most(), end), Gc.And(Gc.Le(2n, p), Gc.Le(Nat.add(Nt.Byte.words(By.len(Rb.End(Os.Vs(t, p, By.len(bs)), bs))), p), end))), room))), Unit{}), {==}) : Gc.Le(p, end)}
  (R.Put.args(Nat.mul(2n, t), Open()), (n0, (R.St(ms, r, g),
    (Gl.cons.to(Nt.State.exp(R.St(m, r, g), Ss.Slot.ticket(Of.Ticket()), ls), Some{[Nt.Wd.num{1n}, Nt.Wd.nil{}]}, Nt.Wd.num{Nat.mul(2n, t)}, [Nt.Wd.num{1n}, Nt.Wd.nil{}],
      slot.exp(m, r, g, ls, Of.Ticket(), U32.from_nat(t), t, Sp.fits.of(t, f0), Sp.u32.exp(m, r, g, ls, Ma.Low.get(26n), t, Sp.low.exp(m, r, g, end, pg, ls, 26n, t, K.le.trans(27n, 39n, end, {==}, low), ht), f0), f2, fs0), {==}),
    (R.put.run(j, q, Ma.Code.slots(b), m, r, g, a, c, end, (pg, (cap, (lo, K.le.trans(Nat.add(c, Nat.add(a, c)), p, end, past, pe)))), fs, fput, T.Len(xs), Nat.mul(2n, t), Open(), L.fst(T.Used(m, T.Len(xs)), Gc.And(Gc.Le(T.Len(xs), c), T.Has(xs, m, a, Nat.add(a, c))), tab), hi, far, sj),
      Os.tell.does(b, n, Nt.Wds.snoc(ls, n0), Equal.trans(Nat, Nv.Wds.length(Nt.Wds.snoc(ls, n0)), 1n+Nv.Wds.length(ls), 11n+n, Of.snoc.len(ls, n0), Equal.cong(Nat, Nat, i => 1n+i, Nv.Wds.length(ls), 10n+n, len)), bs, k, ms, p, t, w, r, g, end, pg, low, q, fs, fw,
        Of.snoc.old(ls, 5n+n, Nt.Wd.adr{p}, n0, ip), Of.snoc.old(ls, 9n+n, Nt.Wd.num{By.len(bs)}, n0, ie), Of.snoc.old(ls, 4n+n, w, n0, ic), K.le.trans(27n, 32n, p, {==}, a32),
        Equal.trans(Nt.Wd, Nt.Mem.get(ms, 26n), Nt.Mem.get(m, 26n), Nt.Wd.num{t}, slots.low(j, m, a, c, xs, t, hi, far, lo), ht), ft, f0, e8, fk, f8, fp, fm, fl,
        Equal.trans(T.Mem(), Hp.Mem.words(Nt.Byte.words(By.len(bs)), ms, p), Hp.Mem.words(Nt.Byte.words(By.len(bs)), m, p), Nt.Bytes.words(bs), slots.high(Nt.Byte.words(By.len(bs)), j, m, a, c, xs, t, hi, far, lo, p, past), has), room, steps))))))

# What the host reads
# -------------------

def final.high(+j: Nat, +m: T.Mem(), +t: Nat, +w: Nt.Wd, +b: Nat, +h: Gc.Le(31n, b)) -> {Hp.Mem.words(j, Nt.Wds.set(Os.Kept(m, t), 0n, w), b) == Hp.Mem.words(j, m, b) : T.Mem()}:
  +m1 = {Nt.Wds.set(m, 26n, Nt.Wd.num{1n+t}) : T.Mem()}
  +m2 = Os.Kept(m, t)
  Equal.trans(T.Mem(), Hp.Mem.words(j, Nt.Wds.set(m2, 0n, w), b), Hp.Mem.words(j, m2, b), Hp.Mem.words(j, m, b), Me.words.high(j, m2, 0n, w, b, K.le.trans(1n, 31n, b, {==}, h)),
    Equal.trans(T.Mem(), Hp.Mem.words(j, m2, b), Hp.Mem.words(j, m1, b), Hp.Mem.words(j, m, b), Me.words.high(j, m1, 30n, Nt.Wd.num{1n}, b, h), Me.words.high(j, m, 26n, Nt.Wd.num{1n+t}, b, K.le.trans(27n, 31n, b, {==}, h))))

def final.two(+m: T.Mem(), +p: Nat, +bs: S.Bytes(), +cs: S.Bytes(), +k: Nat, +t: Nat, +h: Gc.Le(31n, p), two: Gc.And(By.words(bs, S.Mem.with(S.Plus(bs, cs), m, p), p), By.words(cs, S.Mem.with(S.Plus(bs, cs), m, p), Nat.add(k, p)))) ->
  Gc.And(By.words(bs, Os.Final(m, p, bs, cs, k, t), p), By.words(cs, Os.Final(m, p, bs, cs, k, t), Nat.add(k, p))):
  (one, two) = two
  +n = {S.Mem.with(S.Plus(bs, cs), m, p) : T.Mem()}
  +w = {Nt.Wd.slot{Nat.add(k, p), By.len(cs)} : Nt.Wd}
  +i = Nt.Byte.words(By.len(bs))
  +j = Nt.Byte.words(By.len(cs))
  (Equal.trans(T.Mem(), Hp.Mem.words(i, Os.Final(m, p, bs, cs, k, t), p), Hp.Mem.words(i, n, p), Nt.Bytes.words(bs), final.high(i, n, t, w, p, h), one),
    Equal.trans(T.Mem(), Hp.Mem.words(j, Os.Final(m, p, bs, cs, k, t), Nat.add(k, p)), Hp.Mem.words(j, n, Nat.add(k, p)), Nt.Bytes.words(cs), final.high(j, n, t, w, Nat.add(k, p), K.le.trans(31n, p, Nat.add(k, p), h, L.le.up(k, p))), two))

# LEMMA: after the step the block is at p, and the message after it
def final.words(+m: T.Mem(), +p: Nat, +bs: S.Bytes(), +cs: S.Bytes(), +k: Nat, +t: Nat, +w: Sr.Eights(bs, k), +h: Gc.Le(31n, p)) -> Gc.And(By.words(bs, Os.Final(m, p, bs, cs, k, t), p), By.words(cs, Os.Final(m, p, bs, cs, k, t), Nat.add(k, p))):
  final.two(m, p, bs, cs, k, t, h, Sr.two.rows(bs, k, cs, S.Mem.with(S.Plus(bs, cs), m, p), p, w, Sb.with.len(S.Plus(bs, cs), m, p)))

# LEMMA: so the host reads this message
def final.says(+m: T.Mem(), +p: Nat, +bs: S.Bytes(), +tell: Ro.Tell, +k: Nat, +t: Nat, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +f8: {Nt.Nat.fits8(Nat.add(k, p)) == True{} : Bool}, +le: Gc.Le(Nat.add(Nt.Byte.words(By.len(Ro.Tell.bytes(tell))), Nat.add(k, p)), end),
  +h: By.words(Ro.Tell.bytes(tell), Os.Final(m, p, bs, Ro.Tell.bytes(tell), k, t), Nat.add(k, p))) -> Sb.Says(tell, R.St(Os.Final(m, p, bs, Ro.Tell.bytes(tell), k, t), r, g)):
  +cs = Ro.Tell.bytes(tell)
  Db.read.all(Os.Final(m, p, bs, cs, k, t), Hp.Eng.pages(g), end, Nat.add(k, p), cs, pg, Me.get.same(Os.Kept(S.Mem.with(S.Plus(bs, cs), m, p), t), 0n, Nt.Wd.slot{Nat.add(k, p), By.len(cs)}), f8, le, h)

# how many words the block and the message have
def end.words(+t: Nat, +p: Nat, +bs: S.Bytes(), +k: Nat, +w: Sr.Eights(bs, k), +fits: {Rb.End(Os.Vs(t, p, By.len(bs)), bs) == S.Plus(bs, Ro.Tell.bytes(Os.Tell(t, p, By.len(bs)))) : S.Bytes()}, +few: Gc.Le(By.len(Ro.Tell.bytes(Os.Tell(t, p, By.len(bs)))), 50n)) ->
  Gc.And(Gc.Le(Nt.Byte.words(By.len(Rb.End(Os.Vs(t, p, By.len(bs)), bs))), 7n+k), Gc.Le(Nt.Byte.words(By.len(Ro.Tell.bytes(Os.Tell(t, p, By.len(bs))))), 7n)):
  +cs = Ro.Tell.bytes(Os.Tell(t, p, By.len(bs)))
  +j = Nt.Byte.words(By.len(cs))
  +j7 = {Gb.words.mono(By.len(cs), 50n, few) : Gc.Le(j, 7n)}
  +xs = {Nt.Bytes.words(bs) : T.Mem()}
  +ys = {Nt.Bytes.words(cs) : T.Mem()}
  +all = S.Plus(bs, cs)
  +ex = {Equal.trans(Nat, Me.len(xs), Nt.Byte.words(By.len(bs)), k, Sr.raw.len(bs), Sr.eights.words(bs, k, w)) : {Me.len(xs) == k : Nat}}
  +en = {Equal.trans(Nat, Nt.Byte.words(By.len(all)), Me.len(Sr.app(xs, ys)), Nat.add(k, j), (%Sr.eights.app(bs, k, cs, w) : {Nt.Byte.words(By.len(all)) == Me.len(_) : Nat}; Equal.sym(Nat, Me.len(Nt.Bytes.words(all)), Nt.Byte.words(By.len(all)), Sr.raw.len(all))),
    (%Sr.raw.len(cs) : {Me.len(Sr.app(xs, ys)) == Nat.add(k, _) : Nat}; %ex : {Me.len(Sr.app(xs, ys)) == Nat.add(_, Me.len(ys)) : Nat}; Sr.len.app(xs, ys))) : {Nt.Byte.words(By.len(all)) == Nat.add(k, j) : Nat}}
  ((%Equal.sym(S.Bytes(), Rb.End(Os.Vs(t, p, By.len(bs)), bs), all, fits) : Gc.Le(Nt.Byte.words(By.len(_)), 7n+k); %Equal.sym(Nat, Nt.Byte.words(By.len(all)), Nat.add(k, j), en) : Gc.Le(_, 7n+k); L.lin([k, j], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{7n}, L.V{0n}}, [L.F{L.V{1n}, L.C{7n}}], (j7, Unit{}), {==})), j7)

# The memory before the stack
# ---------------------------

def two.below(+m: T.Mem(), +s: Nat, +w: Nt.Wd, +v: Nt.Wd, +p: Nat, +le: Gc.Le(p, s)) -> {Hp.Mem.words(p, Lv.Two(m, s, w, v), 0n) == Hp.Mem.words(p, m, 0n) : T.Mem()}:
  +m1 = {Nt.Wds.set(m, s, w) : T.Mem()}
  Equal.trans(T.Mem(), Hp.Mem.words(p, Lv.Two(m, s, w, v), 0n), Hp.Mem.words(p, m1, 0n), Hp.Mem.words(p, m, 0n), Me.words.low(p, m1, 1n+s, v, 0n, (%Equal.sym(Nat, Nat.add(p, 0n), p, K.add.zero(p)) : Gc.Le(_, 1n+s); K.le.trans(p, s, 1n+s, le, L.le.up(1n, s)))),
    Me.words.low(p, m, s, w, 0n, (%Equal.sym(Nat, Nat.add(p, 0n), p, K.add.zero(p)) : Gc.Le(_, s); le)))

def mem.below(rs: Lv.Vals(), +mask: U32, +m: T.Mem(), +a: Nat, +s: Nat, +p: Nat, +le: Gc.Le(p, s)) -> {Hp.Mem.words(p, Lv.Mem(rs, mask, m, a, s), 0n) == Hp.Mem.words(p, m, 0n) : T.Mem()}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +w = Lv.Put(Lv.Stays(mask, 1n+Lv.len(rest)), Nt.Mem.get(m, 2n+Nat.add(Lv.len(rest), a)))
      +m1 = {Nt.Wds.set(m, s, w) : T.Mem()}
      +m2 = {Lv.Two(m, s, w, Nt.Wd.num{0n}) : T.Mem()}
      Equal.trans(T.Mem(), Hp.Mem.words(p, Lv.Mem(rest, mask, m2, a, 2n+s), 0n), Hp.Mem.words(p, m2, 0n), Hp.Mem.words(p, m, 0n), mem.below(rest, mask, m2, a, 2n+s, p, K.le.trans(p, s, 2n+s, le, L.le.up(2n, s))), two.below(m, s, w, Nt.Wd.num{0n}, p, le))

# LEMMA: the entries change nothing before the free memory
def all.below(+rs: Lv.Vals(), +mask: U32, +m: T.Mem(), +a: Nat, +p: Nat, +name: U32, +c: Word(24n)) -> Bs.Same.below(p, m, Ow.All(rs, mask, m, a, p, name, c)):
  +s = {Ow.At(p) : Nat}
  +le = {L.le.up(Op.Far(), p) : Gc.Le(p, s)}
  Equal.trans(T.Mem(), Hp.Mem.words(p, Ow.All(rs, mask, m, a, p, name, c), 0n), Hp.Mem.words(p, Ow.First(m, p, name, c), 0n), Hp.Mem.words(p, m, 0n), mem.below(rs, mask, Ow.First(m, p, name, c), a, 2n+s, p, K.le.trans(p, s, 2n+s, le, L.le.up(2n, s))), two.below(m, s, S.Wd.u32(name), Ow.Flag(c), p, le))

# LEMMA: a word before p is the same
def below.get(+p: Nat, +m: T.Mem(), +n: T.Mem(), +i: Nat, +lt: Gc.Le(1n+i, p), +h: Bs.Same.below(p, m, n)) -> {Nt.Mem.get(n, i) == Nt.Mem.get(m, i) : Nt.Wd}:
  %K.add.zero(i) : {Nt.Mem.get(n, _) == Nt.Mem.get(m, _) : Nt.Wd}
  %Br.words.get(p, m, 0n, i, lt) : {Nt.Mem.get(n, Nat.add(i, 0n)) == _ : Nt.Wd}
  %h : {Nt.Mem.get(n, Nat.add(i, 0n)) == Nt.Mem.get(_, i) : Nt.Wd}
  Equal.sym(Nt.Wd, Nt.Mem.get(Hp.Mem.words(p, n, 0n), i), Nt.Mem.get(n, Nat.add(i, 0n)), Br.words.get(p, n, 0n, i, lt))
