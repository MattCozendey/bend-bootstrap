# roles: a message past the cells
# ===============================
#
# A role puts its message where no cell is, and leaves its address and its length in the word 0 (Ret.message of ../main.bend).
# So the heap stays what it was, and the host reads the bytes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Ub
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Hk
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Fr
import ../../../../Compiler/Runtime/proofs/gc_input.bend as Gi
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as Gb
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_major.bend as Mj
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_env.bend as Sv
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../../Compiler/Select/proofs/done_put.bend as Dp
import ../../../../Compiler/Select/proofs/done_slot.bend as Ds
import ../main.bend as Ma
import ./field_spec.bend as S
import ./field_go.bend as G
import ./field_size.bend as Fz
import ./row_bytes.bend as Rb
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./talk_slots.bend as Ts
import ./main_kept.bend as Ke
import ./main_mark.bend as Mm
import ./main_cell.bend as Mc

# Words past the cells
# --------------------

def grows.put(+ws: T.Mem(), +m: T.Mem(), +p: Nat, +low: Gc.Le(4n, p)) -> {Nt.Mem.get(Nt.Mem.put(ws, m, p), Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}:
  Me.get.low(ws, m, p, Nt.Flat.at(), K.le.trans(2n, 4n, p, {==}, low))

def Apart(+new: Ke.Spots(), +old: Ke.Spots(), +p: Nat, +n: Nat) -> Data:
  Gc.And(Hp.Spots.apart(new, p, n), Hp.Spots.apart(old, p, n))

def past.keeps(+m: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots(), +ws: T.Mem(), +p: Nat, +low: Gc.Le(4n, p), h: Apart(new, old, p, Me.len(ws))) -> Ah.Keeps(m, new, old, Nt.Mem.put(ws, m, p), new, old):
  match h:
    case Tuple{hn, ho}:
      ((Wr.same.put(new, m, ws, p, hn), (Wr.same.put(old, m, ws, p, ho), (Hk.more.refl(new), (Hk.more.refl(old), Me.put.low(ws, 2n, m, p, Rt.Bottom.frame(), low))))), Inl{grows.put(ws, m, p, low)})

def free.low(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +p: Nat, +past: Gc.Le(Hp.Regs.free(y, r), p), +n: Nat) -> Gc.And(Gc.Le(4n, p), Apart(new, old, p, n)):
  Hp.apart.free(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live), p, n, past)

def free.hp(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +p: Nat, +past: Gc.Le(Hp.Regs.free(y, r), p)) -> Gc.Le(Gc.Regs.hp(r), p):
  L.fst(Gc.Le(Gc.Regs.hp(r), p), Apart(new, old, p, 0n), Fr.free.apart(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live), p, 0n, past))

# FACT: words past the cells and the slots change nothing that main has
def past.stand(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old),
  +ws: T.Mem(), +p: Nat, +past: Gc.Le(Hp.Regs.free(y, r), p)) -> Gc.And(Ah.Keeps(m, new, old, Nt.Mem.put(ws, m, p), new, old), Ke.Stand(y, q, max, a, c, ss, xs, Nt.Mem.put(ws, m, p), r, g, new, old)):
  +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
  +t0 = {Ke.st.table(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Th.Table(ss, xs, m, new, old, a, c)}
  +fl = {free.low(y, fine, q, max, r, g, new, old, live, p, past, Me.len(ws)) : Gc.And(Gc.Le(4n, p), Apart(new, old, p, Me.len(ws)))}
  +low = {L.fst(Gc.Le(4n, p), Apart(new, old, p, Me.len(ws)), fl) : Gc.Le(4n, p)}
  +k = {past.keeps(m, new, old, ws, p, low, L.snd(Gc.Le(4n, p), Apart(new, old, p, Me.len(ws)), fl)) : Ah.Keeps(m, new, old, Nt.Mem.put(ws, m, p), new, old)}
  +top = Nat.add(c, Nat.add(a, c))
  +tp = {K.le.trans(top, Gc.Regs.hp(r), p, Ke.top.hp(y, q, max, a, c, r, g, new, old, in, live), free.hp(y, fine, q, max, r, g, new, old, live, p, past)) : Gc.Le(top, p)}
  +tt = {Ke.past.put(ws, xs, m, p, a, c, Ke.low.a(y, a, c, in), tp, (Ke.tb.raw(ss, xs, m, new, old, a, c, t0), Ke.tb.gaps(ss, xs, m, new, old, a, c, t0))) : Gc.And(T.Table(xs, Nt.Mem.put(ws, m, p), a, c), Th.Gaps(xs, Nt.Mem.put(ws, m, p), Nat.add(a, c)))}
  (k, (live, (Ah.flats.put(ws, m, p, max, low, Ke.st.flats(y, q, max, a, c, ss, xs, m, r, g, new, old, h)),
    ((L.fst(T.Table(xs, Nt.Mem.put(ws, m, p), a, c), Th.Gaps(xs, Nt.Mem.put(ws, m, p), Nat.add(a, c)), tt), (L.snd(T.Table(xs, Nt.Mem.put(ws, m, p), a, c), Th.Gaps(xs, Nt.Mem.put(ws, m, p), Nat.add(a, c)), tt),
      Ts.held.keep(ss, xs, m, new, old, Nt.Mem.put(ws, m, p), new, old, k, Ke.tb.held(ss, xs, m, new, old, a, c, t0)))), Ke.floor.mem(r, g, m, new, old, Nt.Mem.put(ws, m, p), new, old, k, Ke.st.floor(y, q, max, a, c, ss, xs, m, r, g, new, old, h))))))

def past.low(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +ws: T.Mem(), +p: Nat, +past: Gc.Le(Hp.Regs.free(y, r), p), +b: Nat, +lb: Ke.Is.low(b)) ->
  {Nt.Mem.get(Nt.Mem.put(ws, m, p), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  +hp = Gc.Regs.hp(r)
  Me.get.low(ws, m, p, b, K.le.trans(1n+b, hp, p, Ke.low.end(b, y, a, c, hp, in, lb, Ke.top.hp(y, q, max, a, c, r, g, new, old, in, live)), free.hp(y, fine, q, max, r, g, new, old, live, p, past)))

# FACT: the word 0 is in no cell and no slot
def zero.stand(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +w: Nt.Wd) ->
  Gc.And(Ah.Keeps(m, new, old, Nt.Wds.set(m, 0n, w), new, old), Ke.Stand(y, q, max, a, c, ss, xs, Nt.Wds.set(m, 0n, w), r, g, new, old)):
  match h:
    case Tuple{+live, Tuple{fl, Tuple{t, fo}}}:
      +k = {Ds.zero.keeps(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live), m, w) : Ah.Keeps(m, new, old, Nt.Wds.set(m, 0n, w), new, old)}
      +la = {K.le.trans(1n, 32n, a, {==}, Ke.low.a(y, a, c, in)) : Gc.Le(1n, a)}
      (k, (live, (Ah.flats.move(m, Nt.Wds.set(m, 0n, w), max, Ds.two.same(m, w), fl), (Ts.table.set(ss, xs, m, new, old, a, c, 0n, w, ({==}, (Inl{la}, Inl{K.le.trans(1n, a, Nat.add(a, c), la, K.le.add(a, c))})), k, t), Ke.floor.mem(r, g, m, new, old, Nt.Wds.set(m, 0n, w), new, old, k, fo)))))

# How long the message is
# -----------------------

def pick.few(b: Bool, +n: Nat, +k: Nat, h: Gc.Le(n, k)) -> Gc.Le(Fz.Pick(b, n), 1n+k):
  match b:
    case True{}: K.le.of_zero(k)
    case False{}: h

def count.few(k: Nat, +x: U32) -> Gc.Le(Fz.Count(k, x), 1n+k):
  match k:
    case 0n: {==}
    case 1n+(+j): pick.few(U32.is_lt(x, 128), Fz.Count(j, U32.shrn(x, 7n)), 1n+j, count.few(j, U32.shrn(x, 7n)))

def field.few(+x: U32) -> Gc.Le(By.len(S.Field(x)), 5n):
  %Equal.sym(Nat, By.len(S.Field(x)), Fz.Count(4n, x), Fz.count.is(4n, x, G.few.all(x))) : Gc.Le(_, 5n)
  count.few(4n, x)

def Most(vs: Rb.Us()) -> Nat:
  match vs:
    case Nil{}: 0n
    case Con{_, rest}: Nat.add(5n, Most(rest))

def total.few(vs: Rb.Us(), +k: Nat, +n: Nat, +le: Gc.Le(k, n)) -> Gc.Le(Rb.Total(vs, k), Nat.add(Most(vs), n)):
  match vs:
    case Nil{}: le
    case Con{+v, +rest}:
      +f = By.len(S.Field(v))
      +j = Rb.Total(rest, Nat.add(k, f))
      +w = Most(rest)
      L.lin([j, w, n], L.V{0n}, L.P{L.P{L.C{5n}, L.V{1n}}, L.V{2n}}, [L.F{L.V{0n}, L.P{L.V{1n}, L.P{L.C{5n}, L.V{2n}}}}],
        (total.few(rest, Nat.add(k, f), Nat.add(5n, n), L.lin([k, f, n], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{5n}, L.V{2n}}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.C{5n}}], (le, (field.few(v), Unit{})), {==})), Unit{}), {==})

def end.few(+vs: Rb.Us()) -> Gc.Le(By.len(Rb.End(vs, Nil{})), Nat.add(Most(vs), 0n)):
  %Rb.total.len(vs, Nil{}) : Gc.Le(_, Nat.add(Most(vs), 0n))
  total.few(vs, 0n, 0n, {==})

# The place
# ---------

def eight.sum(+p: Nat, +end: Nat, +cap: Nat, +ask: Nat, a: Gc.Le(p, Nat.add(end, end)), +b: Gc.Le(end, cap), c: Gc.Le(8n, ask)) -> Gc.Le(8n+p, Nat.add(ask, Nat.add(cap, cap))):
  L.lin([p, end, cap, ask], L.P{L.C{8n}, L.V{0n}}, L.P{L.V{3n}, L.P{L.V{2n}, L.V{2n}}}, [L.F{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.C{8n}, L.V{3n}}], (a, (b, (b, (c, Unit{})))), {==})

def eight.le(+k: U32, h: {U32.is_le(8, k) == True{} : Bool}) -> Gc.Le(8n, U32.to_nat(k)):
  Nu.lit.le(8, k, h)

# the word after the message has an address of 32 bits
def place.fits(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Hp.Live(y, q, max, r, g, new, old)) -> {Nt.Nat.fits(8n+Hp.Regs.free(y, r)) == True{} : Bool}:
  +p = Hp.Regs.free(y, r)
  Fr.near.live(y, q, max, r, g, new, old, live, 8n+p,
    eight.sum(p, Gc.Regs.end(r), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), U32.to_nat(Gc.Ask.most()), Dp.free.two(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live)), Fr.end.cap(y, q, max, r, g, new, old, live), eight.le(Gc.Ask.most(), {==})))

def live.max(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -r: Gc.Regs, -g: Hp.Eng, -new: Ke.Spots(), -old: Ke.Spots(), h: Hp.Live(y, q, max, r, g, new, old)) -> {Hp.Eng.max(g) == max : Nat}:
  (_, (_, h)) = h
  h

# FACT: Rt.ensure ends. u: the steps left
def ensured(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +fs: R.Funs(), +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +e: Nat, +u: Nat, +steps: Gc.Le(2n+max, u), +live: Hp.Live(y, q, max, r, g, new, old)) ->
  En.Ensured(y, u, e, m, r, g, fs):
  match g live:
    case Hp.Eng{+pages, +top, +oks} +live0:
      +g0 = {Hp.Eng{pages, top, oks} : Hp.Eng}
      +en = {Gr.live.engine(y, q, max, r, g0, new, old, live0) : En.Engine(g0)}
      En.ensure.run(u, y, fs, found, Mj.fine.grow(y, fine), e, m, r, pages, top, Me.le.or(e, Gc.Regs.end(r)), oks, Ke.end.of(y, q, max, r, g0, new, old, live0), L.fst(Gc.Le(pages, top), Gc.Le(top, U32.to_nat(Gc.Pages.most())), en), L.snd(Gc.Le(pages, top), Gc.Le(top, U32.to_nat(Gc.Pages.most())), en),
        (%Equal.sym(Nat, top, max, live.max(y, q, max, r, g0, new, old, live0)) : Gc.Le(2n+_, Nat.add(u, pages)); K.le.trans(2n+max, u, Nat.add(u, pages), steps, K.le.add(u, pages))))

# The end of a step
# -----------------

# FACT: Ret.message leaves the bytes where the host reads them
def ret.does(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +p: Nat, +bs: S.Bytes(), +low: Gc.Le(4n, p), +some: Gc.Le(1n, By.len(bs)), +few: Mm.Small(By.len(bs)), +room: Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), p), Gc.Regs.end(r)),
  +ls: T.Mem(), +i: Nat, +j: Nat, +hi: {Nt.Wds.get(ls, i) == Some{Nt.Wd.adr{p}} : Maybe<&2, Nt.Wd>}, +hj: {Nt.Wds.get(ls, j) == Some{Nt.Wd.num{By.len(bs)}} : Maybe<&2, Nt.Wd>}, +fs: R.Funs(), +u: Nat) ->
  Gc.And(Do.Does(Ma.Ret.message(Rt.L(i), Rt.L(j)), u, ls, R.St(S.Mem.with(bs, m, p), r, g), fs, Nt.Res.ret{Nt.Status.more(), R.St(Nt.Wds.set(S.Mem.with(bs, m, p), 0n, Nt.Wd.slot{p, By.len(bs)}), r, g)}),
    {Nt.State.read(R.St(Nt.Wds.set(S.Mem.with(bs, m, p), 0n, Nt.Wd.slot{p, By.len(bs)}), r, g)) == Some{bs} : Maybe<&2, S.Bytes()>}):
  +n = By.len(bs)
  +end = Gc.Regs.end(r)
  +m1 = {S.Mem.with(bs, m, p) : T.Mem()}
  +sw = {Nt.Wd.slot{p, n} : Nt.Wd}
  +m2 = {Nt.Wds.set(m1, 0n, sw) : T.Mem()}
  +h1 = {Ss.Here{m1, r, g, new, old} : Ss.Here}
  +f8 = {Dp.to.eight(y, q, max, r, g, new, old, live, p, By.bound.first(Nt.Byte.words(n), p, end, By.some.words(n, some), room)) : {Nt.Nat.fits8(p) == True{} : Bool}}
  +ez = {K.le.trans(1n, 4n, end, {==}, K.le.trans(4n, p, end, low, K.le.trans(p, Nat.add(Nt.Byte.words(n), p), end, L.le.up(Nt.Byte.words(n), p), room))) : Gc.Le(1n, end)}
  ((0n, (sw, (R.St(m2, r, g), ({==}, (Mc.op.two(h1, Nt.Op.slot{}, Rt.L(i), Rt.L(j), ls, Nt.Wd.adr{p}, Nt.Wd.num{n}, Some{sw}, Sv.exp.loc(h1, i, ls, Nt.Wd.adr{p}, hi), Sv.exp.loc(h1, j, ls, Nt.Wd.num{n}, hj), Ds.slot.op(p, n, f8, Mm.small.fits(n, few))),
      (Hp.store(y, q, max, m1, r, g, new, old, live, 0n, sw, Me.lt.of(0n, end, ez), {==}), (Nt.Status.more(), ({==}, {==})))))))),
    Db.read.all(m2, Hp.Eng.pages(g), end, p, bs, Ke.end.of(y, q, max, r, g, new, old, live), Me.get.same(m1, 0n, sw), f8, room,
      Equal.trans(T.Mem(), Hp.Mem.words(Nt.Byte.words(n), m2, p), Hp.Mem.words(Nt.Byte.words(n), m1, p), Nt.Bytes.words(bs), Me.words.high(Nt.Byte.words(n), m1, 0n, sw, p, K.le.trans(1n, 4n, p, {==}, low)), Gi.bytes.at(m, p, bs))))
