# roles: the places of an offer
# =============================
#
# How much memory an offer needs, and what stays the same in the words before it and in the cells.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../main.bend as Ma
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./block_spec.bend as S
import ./block_items.bend as I
import ./said_rows.bend as Sr
import ./offer_levels.bend as Lv
import ./offer_open.bend as Op
import ./offer_write.bend as Ow
import ./offer_slot.bend as Ot

# Sums
# ----

def W() -> Nat:
  Ma.Offer.words()

# k words from p on are in the memory when Op.Want of them are
def in.want(+k: Nat, +p: Nat, +end: Nat, +le: Gc.Le(Nat.add(Op.Want(), p), end), +h: Gc.Le(k, Op.Want())) -> Gc.Le(Nat.add(k, p), end):
  K.le.trans(Nat.add(k, p), Nat.add(Op.Want(), p), end, L.le.right(k, Op.Want(), p, h), le)

# the stack has at most 32 entries
def top.sum(+d: Nat, +p: Nat) -> {Nat.add(d, 2n+Nat.add(Op.Far(), p)) == Nat.add(Nat.add(d, 2n+Op.Far()), p) : Nat}:
  Equal.sym(Nat, Nat.add(Nat.add(d, 2n+Op.Far()), p), Nat.add(d, 2n+Nat.add(Op.Far(), p)), K.add.assoc(d, 2n+Op.Far(), p))

def top.le(+rs: Lv.Vals(), +p: Nat, +end: Nat, +few: Gc.Le(Lv.len(rs), 31n), +le: Gc.Le(Nat.add(Op.Want(), p), end)) -> Gc.Le(Ow.Top(rs, p), end):
  +d = Nat.double(Lv.len(rs))
  %Equal.sym(Nat, Ow.Top(rs, p), Nat.add(d, 2n+Ow.At(p)), Ow.next.is(rs, 2n+Ow.At(p))) : Gc.Le(_, end)
  %Equal.sym(Nat, Nat.add(d, 2n+Ow.At(p)), Nat.add(Nat.add(d, 2n+Op.Far()), p), top.sum(d, p)) : Gc.Le(_, end)
  in.want(Nat.add(d, 2n+Op.Far()), p, end, le, K.le.trans(Nat.add(d, 2n+Op.Far()), Nat.add(62n, 2n+Op.Far()), Op.Want(), L.le.right(d, 62n, 2n+Op.Far(), K.double.le(Lv.len(rs), 31n, few)), {==}))

def count.le(+rs: Lv.Vals(), +mask: U32, +name: U32, +c: Word(24n), +few: Gc.Le(Lv.len(rs), 31n), +most: Nat, +hm: Gc.Le(most, W())) -> Gc.Le(Nat.add(S.Count(Ow.Stack(rs, mask, name, c)), most), Nat.add(32n, W())):
  %Equal.sym(Nat, S.Count(Ow.Stack(rs, mask, name, c)), 1n+Lv.len(rs), Ow.stack.count(rs, mask, name, c)) : Gc.Le(Nat.add(_, most), Nat.add(32n, W()))
  L.le.both(1n+Lv.len(rs), 32n, most, W(), few, hm)

# the block ends before the stack
def low.le(+k: Nat, +p: Nat, +h: Gc.Le(k, Nat.add(32n, W()))) -> Gc.Le(Nat.add(k, p), Ow.At(p)):
  L.le.right(k, Op.Far(), p, K.le.trans(k, Nat.add(32n, W()), Op.Far(), h, {==}))

def far.sub(+p: Nat) -> {Nat.sub(Ow.At(p), p) == Op.Far() : Nat}:
  %K.add.comm(p, Op.Far()) : {Nat.sub(_, p) == Op.Far() : Nat}
  K.sub.add(p, Op.Far())

def room.le(+k: Nat, +p: Nat, +end: Nat, +h: Gc.Le(k, Nat.add(32n, W())), +le: Gc.Le(Nat.add(Op.Want(), p), end)) -> Gc.Le(Nat.add(Nat.add(Nat.double(k), Nat.sub(Ow.At(p), p)), p), end):
  %Equal.sym(Nat, Nat.sub(Ow.At(p), p), Op.Far(), far.sub(p)) : Gc.Le(Nat.add(Nat.add(Nat.double(k), _), p), end)
  in.want(Nat.add(Nat.double(k), Op.Far()), p, end, le, K.le.trans(Nat.add(Nat.double(k), Op.Far()), Nat.add(Nat.double(Nat.add(32n, W())), Op.Far()), Op.Want(), L.le.right(Nat.double(k), Nat.double(Nat.add(32n, W())), Op.Far(), K.double.le(k, Nat.add(32n, W()), h)), {==}))

# the message after a block of k words
def tell.le(+j: Nat, +k: Nat, +p: Nat, +end: Nat, +hj: Gc.Le(j, 7n+k), +h: Gc.Le(k, Nat.add(32n, W())), +le: Gc.Le(Nat.add(Op.Want(), p), end)) -> Gc.Le(Nat.add(j, p), end):
  in.want(j, p, end, le, K.le.trans(j, 7n+k, Op.Want(), hj, K.le.trans(7n+k, 7n+Nat.add(32n, W()), Op.Want(), h, {==})))

def tell.after(+j: Nat, +k: Nat, +p: Nat, +end: Nat, +hj: Gc.Le(j, 7n), +h: Gc.Le(k, Nat.add(32n, W())), +le: Gc.Le(Nat.add(Op.Want(), p), end)) -> Gc.Le(Nat.add(j, Nat.add(k, p)), end):
  K.le.trans(Nat.add(j, Nat.add(k, p)), Nat.add(7n+k, p), end, L.lin([j, k, p], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.C{7n}, L.V{1n}}, L.V{2n}}, [L.F{L.V{0n}, L.C{7n}}], (hj, Unit{}), {==}), tell.le(7n+k, k, p, end, K.le.refl(7n+k), h, le))

def Eight(+k: Nat) -> Nat:
  Nat.double(Nat.double(Nat.double(k)))

def eights.len(bs: Fs.Bytes(), k: Nat, h: Sr.Eights(bs, k)) -> Gc.Le(By.len(bs), Eight(k)):
  match bs k h:
    case Nil{} +k0 _:
      K.le.of_zero(Eight(k0))
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, +rest}}}}}}}} 1n+(+p) h:
      eights.len(rest, p, h)
    case Con{+x0, Nil{}} +q e:
      Empty.absurd(Gc.Le(1n, Eight(q)), e)
    case Con{+x0, Con{+x1, Nil{}}} +q e:
      Empty.absurd(Gc.Le(2n, Eight(q)), e)
    case Con{+x0, Con{+x1, Con{+x2, Nil{}}}} +q e:
      Empty.absurd(Gc.Le(3n, Eight(q)), e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Nil{}}}}} +q e:
      Empty.absurd(Gc.Le(4n, Eight(q)), e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Nil{}}}}}} +q e:
      Empty.absurd(Gc.Le(5n, Eight(q)), e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Nil{}}}}}}} +q e:
      Empty.absurd(Gc.Le(6n, Eight(q)), e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Nil{}}}}}}}} +q e:
      Empty.absurd(Gc.Le(7n, Eight(q)), e)
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, +rest}}}}}}}} 0n e:
      Empty.absurd(Gc.Le(8n+By.len(rest), 0n), e)

def eight.le(+k: Nat, +n: Nat, +h: Gc.Le(k, n)) -> Gc.Le(Eight(k), Eight(n)):
  K.double.le(Nat.double(Nat.double(k)), Nat.double(Nat.double(n)), K.double.le(Nat.double(k), Nat.double(n), K.double.le(k, n, h)))

def two.le(+t: Nat, +h: Gc.Le(t, 64n)) -> Gc.Le(Nat.mul(2n, t), 128n):
  L.le.both(t, 64n, Nat.add(t, 0n), 64n, h, L.le.right(t, 64n, 0n, h))

# Words before the offer
# ----------------------

def below.part(k: Nat, +b: Nat, +p: Nat, +m: T.Mem(), +n: T.Mem(), +le: Gc.Le(Nat.add(k, b), p), +h: S.Same.below(p, m, n)) -> {Hp.Mem.words(k, n, b) == Hp.Mem.words(k, m, b) : T.Mem()}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Me.words.eq(Nt.Mem.get(n, b), Nt.Mem.get(m, b), Hp.Mem.words(j, n, 1n+b), Hp.Mem.words(j, m, 1n+b), Ot.below.get(p, m, n, b, K.le.trans(1n+b, 1n+Nat.add(j, b), p, L.le.up(j, b), le), h),
        below.part(j, 1n+b, p, m, n, (%Equal.sym(Nat, Nat.add(j, 1n+b), 1n+Nat.add(j, b), K.add.succ(j, b)) : Gc.Le(_, p); le), h))

# LEMMA: what is the same before p is the same before q
def below.less(+q: Nat, +p: Nat, +m: T.Mem(), +n: T.Mem(), +le: Gc.Le(q, p), +h: S.Same.below(p, m, n)) -> S.Same.below(q, m, n):
  below.part(q, 0n, p, m, n, (%Equal.sym(Nat, Nat.add(q, 0n), q, K.add.zero(q)) : Gc.Le(_, p); le), h)

def below.trans(+p: Nat, +m: T.Mem(), +n: T.Mem(), +o: T.Mem(), +h: S.Same.below(p, m, n), +g: S.Same.below(p, n, o)) -> S.Same.below(p, m, o):
  Equal.trans(T.Mem(), Hp.Mem.words(p, o, 0n), Hp.Mem.words(p, n, 0n), Hp.Mem.words(p, m, 0n), g, h)

def slot.below(x: T.Slot(), +p: Nat, +m: T.Mem(), +n: T.Mem(), +s: Nat, +v: Nat, +ls: Gc.Le(1n+s, p), +lv: Gc.Le(1n+v, p), +g: S.Same.below(p, m, n), h: T.Slot.in(x, m, s, v)) -> T.Slot.in(x, n, s, v):
  match x h:
    case None{} h:
      %Equal.sym(Nt.Wd, Nt.Mem.get(n, s), Nt.Mem.get(m, s), Ot.below.get(p, m, n, s, ls, g)) : {_ == Nt.Wd.num{0n} : Nt.Wd}
      h
    case Some{T.Full{+t, +w}} Tuple{h, h2}:
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(n, s), Nt.Mem.get(m, s), Ot.below.get(p, m, n, s, ls, g)) : {_ == Nt.Wd.num{1n+t} : Nt.Wd}; h), (%Equal.sym(Nt.Wd, Nt.Mem.get(n, v), Nt.Mem.get(m, v), Ot.below.get(p, m, n, v, lv, g)) : {_ == w : Nt.Wd}; h2))

def has.below(xs: T.Slots(), +p: Nat, +m: T.Mem(), +n: T.Mem(), +s: Nat, +v: Nat, +ls: Gc.Le(Nat.add(T.Len(xs), s), p), +lv: Gc.Le(Nat.add(T.Len(xs), v), p), +g: S.Same.below(p, m, n), h: T.Has(xs, m, s, v)) -> T.Has(xs, n, s, v):
  match xs ls lv h:
    case Nil{} _ _ _:
      Unit{}
    case Con{+x, +rest} +ls +lv Tuple{h, r}:
      +j = T.Len(rest)
      (slot.below(x, p, m, n, s, v, K.le.trans(1n+s, 1n+Nat.add(j, s), p, L.le.up(j, s), ls), K.le.trans(1n+v, 1n+Nat.add(j, v), p, L.le.up(j, v), lv), g, h),
        has.below(rest, p, m, n, 1n+s, 1n+v, (%Equal.sym(Nat, Nat.add(j, 1n+s), 1n+Nat.add(j, s), K.add.succ(j, s)) : Gc.Le(_, p); ls), (%Equal.sym(Nat, Nat.add(j, 1n+v), 1n+Nat.add(j, v), K.add.succ(j, v)) : Gc.Le(_, p); lv), g, r))

# LEMMA: the slots stay when nothing changes before p
def table.below(+xs: T.Slots(), +p: Nat, +m: T.Mem(), +n: T.Mem(), +a: Nat, +c: Nat, +lo: Gc.Le(32n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), p), +g: S.Same.below(p, m, n), t: T.Table(xs, m, a, c)) -> T.Table(xs, n, a, c):
  match t:
    case Tuple{+hu, Tuple{+hc, h}}:
      +k = T.Len(xs)
      (Equal.trans(Nt.Wd, Nt.Mem.get(n, 31n), Nt.Mem.get(m, 31n), Nt.Wd.num{k}, Ot.below.get(p, m, n, 31n, L.lin([a, c, p], L.C{32n}, L.V{2n}, [L.F{L.C{32n}, L.V{0n}}, L.F{L.P{L.V{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (lo, (past, Unit{})), {==}), g), hu), (hc,
        has.below(xs, p, m, n, a, Nat.add(a, c), L.lin([k, a, c, p], L.P{L.V{0n}, L.V{1n}}, L.V{3n}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}], (hc, (past, Unit{})), {==}),
          L.lin([k, a, c, p], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}], (hc, (past, Unit{})), {==}), g, h)))

# Cells
# -----

# LEMMA: the values on the stack change no cell
def mem.keeps(rs: Lv.Vals(), +mask: U32, +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), +a: Nat, +z: Nat, +s: Nat, +end: Nat, +free: I.Free(z, end, new, old, end), +zs: Gc.Le(z, s), +top: Gc.Le(Lv.Next(rs, s), end)) -> Ah.Keeps(m, new, old, Lv.Mem(rs, mask, m, a, s), new, old):
  match rs top:
    case Nil{} _:
      Ah.keeps.refl(m, new, old)
    case Con{+x, +rest} +top:
      +w = Lv.Put(Lv.Stays(mask, 1n+Lv.len(rest)), Nt.Mem.get(m, 2n+Nat.add(Lv.len(rest), a)))
      +m1 = {Nt.Wds.set(m, s, w) : T.Mem()}
      +m2 = {Lv.Two(m, s, w, Nt.Wd.num{0n}) : T.Mem()}
      +sh = {K.le.trans(2n+s, Lv.Next(rest, 2n+s), end, Lv.next.le(rest, 2n+s), top) : Gc.Le(2n+s, end)}
      +k1 = {I.write.keeps(m, s, w, z, end, new, old, end, free, zs, K.le.trans(1n+s, 2n+s, end, L.le.up(1n, 1n+s), sh)) : Ah.Keeps(m, new, old, m1, new, old)}
      +k2 = {I.write.keeps(m1, 1n+s, Nt.Wd.num{0n}, z, end, new, old, end, free, K.le.trans(z, s, 1n+s, zs, L.le.up(1n, s)), sh) : Ah.Keeps(m1, new, old, m2, new, old)}
      Ah.keeps.trans(m, new, old, m2, new, old, Lv.Mem(rest, mask, m2, a, 2n+s), new, old, Ah.keeps.trans(m, new, old, m1, new, old, m2, new, old, k1, k2),
        mem.keeps(rest, mask, m2, new, old, a, z, 2n+s, end, free, K.le.trans(z, s, 2n+s, zs, L.le.up(2n, s)), top))
