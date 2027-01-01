# The memory of a lane after Top
# ==============================
#
# Top of ../../Machine/group.bend writes how many frames the lane watches, c, in the word b of its memory, and how many words a collection may keep in the last word of this room, b + 959.
# So N.Room.now of lanes_now.bend holds for c after it, and all that the lane holds stays.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/exp.bend as Ex
import ../../Code/impl.bend as Cd
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa
import ./lanes_frame.bend as Fr
import ./lanes_pop.bend as Po
import ./lanes_told.bend as Td
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_note_run.bend as Nr
import ./lanes_top.bend as Tp
import ./lanes_now.bend as Nw
import ../../Link/proofs/ins_step.bend as In
import ../../Link/proofs/grow.bend as Gw

# how many words a collection may keep
def Keep(q: Bool) -> Nat:
  match q:
    case True{}:
      0n
    case False{}:
      24n

def Alone(+me: U32, +md: U32) -> Bool:
  U32.is_ne(U32.or(me, U32.or(Me.Bit(U32.is_eq(md, G.Mode.many())), U32.or(Me.Bit(U32.is_eq(md, G.Mode.stop())), Me.Bit(U32.is_eq(md, G.Mode.new()))))), 0)

def cap.of(q: Bool, +t: U32, e: {U32.is_ne(t, 0) == q : Bool}) -> {Me.Pick(t, 0, 24) == U32.from_nat(Keep(q)) : U32}:
  match q:
    case True{}:
      %Equal.sym(Bool, U32.is_ne(t, 0), True{}, e) : {Bool.pick(U32, _, 0, 24) == 0 : U32}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_ne(t, 0), False{}, e) : {Bool.pick(U32, _, 0, 24) == 24 : U32}
      {==}

def cap(+me: U32, +md: U32) -> {Tp.Cap(me, md) == U32.from_nat(Keep(Alone(me, md))) : U32}:
  cap.of(Alone(me, md), U32.or(me, U32.or(Me.Bit(U32.is_eq(md, G.Mode.many())), U32.or(Me.Bit(U32.is_eq(md, G.Mode.stop())), Me.Bit(U32.is_eq(md, G.Mode.new()))))), {==})

def keep.few(q: Bool) -> Gc.Le(Keep(q), 24n):
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def small(+k: Nat, h: Gc.Le(k, 24n)) -> {N.fits(Nu.n32(), k) == True{} : Bool}:
  N.fits.le(Nu.n32(), k, 24n, h, {==})

# A word that is a small number
# -----------------------------

def is.raw(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.raw{_}:
      True{}
    case _:
      False{}

def has(ws: H.Mem(), k: Nat, +i: Nat, +x: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, h: Lw.Words(ws, n, ms, v, 1, i), +e: {Nt.Mem.get(ws, k) == Nt.Wd.num{x} : Nt.Wd}) -> Lw.Has(n, ms, Nt.Wd.num{x}, v, 1, Nat.add(k, i)):
  match ws k:
    case Nil{} 0n:
      K.ft(Lw.Has(n, ms, Nt.Wd.num{x}, v, 1, i), Equal.cong(Nt.Wd, Bool, z => is.raw(z), Nt.Wd.raw{Nil{}}, Nt.Wd.num{x}, e))
    case Nil{} 1n+(+p):
      K.ft(Lw.Has(n, ms, Nt.Wd.num{x}, v, 1, 1n+Nat.add(p, i)), Equal.cong(Nt.Wd, Bool, z => is.raw(z), Nt.Wd.raw{Nil{}}, Nt.Wd.num{x}, e))
    case Con{+w, +rest} 0n:
      (a, _) = h
      %e : Lw.Has(n, ms, _, v, 1, i)
      a
    case Con{+w, +rest} 1n+(+p):
      (_, r) = h
      %K.add.succ(p, i) : Lw.Has(n, ms, Nt.Wd.num{x}, v, 1, _)
      has(rest, p, 1n+i, x, n, ms, v, r, e)

# its high half is 0
def high.of(+x: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +k: Nat, h: Lw.Has(n, ms, Nt.Wd.num{x}, v, 1, k)) -> {Me.Read(v, 1, U32.add(Ls.At(k), 1)) == Some{0} : Maybe<&2, U32>}:
  (+lo, (+hi, (+a, (_, b)))) = h
  %In.wd.num.hi(Lw.Marked(n, ms), x, lo, hi, a) : {Me.Read(v, 1, U32.add(Ls.At(k), 1)) == Some{_} : Maybe<&2, U32>}
  b

def high(+m: H.Mem(), +k: Nat, +x: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, h: Lw.Words(m, n, ms, v, 1, 0n), +e: {Nt.Mem.get(m, k) == Nt.Wd.num{x} : Nt.Wd}) -> {Me.Read(v, 1, U32.add(Ls.At(k), 1)) == Some{0} : Maybe<&2, U32>}:
  high.of(x, n, ms, v, k, (%K.add.zero(k) : Lw.Has(n, ms, Nt.Wd.num{x}, v, 1, _); has(m, k, 0n, x, n, ms, v, h, e)))

def slot(+v: Mm.Buffers, +k: Nat, +p: Nat, +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Gc.Le(1n+k, Q.times2(13n, p))) -> W.In(v, 1, Ls.At(k)):
  K.p2.fst(W.In(v, 1, Ls.At(k)), W.In(v, 1, U32.add(Ls.At(k), 1)), Rf.buf.in.slot(v, 1, p, k, pg, fq, le))

# LEMMA: the low half of a small number is written, and now it is the number x
def put(+m: H.Mem(), +k: Nat, +old: Nat, +x: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +p: Nat, +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Gc.Le(1n+k, Q.times2(13n, p)), +fx: {N.fits(Nu.n32(), x) == True{} : Bool}, +e: {Nt.Mem.get(m, k) == Nt.Wd.num{old} : Nt.Wd}, +h: Lw.Words(m, n, ms, v, 1, 0n)) ->
  Lw.Words(Nt.Wds.set(m, k, Nt.Wd.num{x}), n, ms, St.After([St.Store{1, Ls.At(k), U32.from_nat(x)}], v), 1, 0n):
  +j = Ls.At(k)
  +cs = {[St.Store{1, j, U32.from_nat(x)}] : St.Stores()}
  +t = {(slot(v, k, p, fq, pg, le), Unit{}) : St.There(cs, v)}
  +ne = Ls.at.ne.next(k, Wa.fits31(k, p, fq, Wa.before(k, Q.times2(13n, p), le)))
  Wa.put(m, k, n, ms, cs, v, p, Nt.Wd.num{x}, t, fq, pg, (({==}, Inl{{==}}), Unit{}), le,
    (U32.from_nat(x), (0, (Gw.num.is(Lw.Marked(n, ms), x, fx),
      (Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 1, j), St.Get(cs, v, 1, j), Some{U32.from_nat(x)}, St.get(cs, v, 1, j, t), (%Equal.sym(Bool, U32.is_eq(j, j), True{}, Q.eq.same(j)) : {Bool.pick(Maybe<&2, U32>, Bool.and(True{}, _), Some{U32.from_nat(x)}, Me.Read(v, 1, j)) == Some{U32.from_nat(x)} : Maybe<&2, U32>}; {==})),
        Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 1, U32.add(j, 1)), St.Get(cs, v, 1, U32.add(j, 1)), Some{0}, St.get(cs, v, 1, U32.add(j, 1), t), (%Equal.sym(Bool, U32.is_eq(j, U32.add(j, 1)), False{}, ne) : {Bool.pick(Maybe<&2, U32>, Bool.and(True{}, _), Some{U32.from_nat(x)}, Me.Read(v, 1, U32.add(j, 1))) == Some{0} : Maybe<&2, U32>};
          high(m, k, old, n, ms, v, h, e))))))), h)

# The two words
# -------------

def Late(+b: Nat) -> Nat:
  959n+b

def Mem(+m: H.Mem(), +b: Nat, +c: Nat, +x: Nat) -> H.Mem():
  Nt.Wds.set(Nt.Wds.set(m, b, Nt.Wd.num{c}), Late(b), Nt.Wd.num{x})

def Puts(+b: Nat, +c: Nat, +x: Nat) -> List<&2, S.Put>:
  [S.Put{b, Nt.Wd.num{c}}, S.Put{Late(b), Nt.Wd.num{x}}]

def Cs(+b: Nat, +c: Nat, +x: Nat) -> St.Stores():
  Tp.Wrote(U32.from_nat(c), U32.from_nat(x), Ls.At(b), Ls.At(Late(b)))

def Long(+b: Nat, +p: Nat) -> Data:
  Gc.Le(960n+b, Q.times2(13n, p))

def long.low(+b: Nat, +p: Nat, le: Long(b, p)) -> Gc.Le(1n+b, Q.times2(13n, p)):
  K.le.trans(1n+b, 960n+b, Q.times2(13n, p), Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Unit{}, {==}), le)

def one(+b: Nat, +c: Nat) -> St.Stores():
  Tp.One(U32.from_nat(c), Ls.At(b))

def there(+b: Nat, +c: Nat, +x: Nat, +v: Mm.Buffers, +p: Nat, +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Long(b, p)) -> St.There(Cs(b, c, x), v):
  (slot(v, Late(b), p, fq, pg, le), (slot(v, b, p, fq, pg, long.low(b, p, le)), Unit{}))

def late.ne(+b: Nat) -> {Nat.is_eq(b, Late(b)) == False{} : Bool}:
  K.lt.ne(b, Late(b), K.le.lt(b, Late(b), Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}, Unit{}, {==})))

# LEMMA: they are in the buffer of the cells
def words(+m: H.Mem(), +b: Nat, +c: Nat, +x: Nat, +c0: Nat, +x0: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +p: Nat, +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Long(b, p), +fc: {N.fits(Nu.n32(), c) == True{} : Bool}, +fx: {N.fits(Nu.n32(), x) == True{} : Bool},
  +e: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f: {Nt.Mem.get(m, Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +h: Lw.Words(m, n, ms, v, 1, 0n)) -> Lw.Words(Mem(m, b, c, x), n, ms, St.After(Cs(b, c, x), v), 1, 0n):
  +c1 = {one(b, c) : St.Stores()}
  +t1 = {(slot(v, b, p, fq, pg, long.low(b, p, le)), Unit{}) : St.There(c1, v)}
  put(Nt.Wds.set(m, b, Nt.Wd.num{c}), Late(b), x0, x, n, ms, St.After(c1, v), p, fq, Td.pages(c1, v, p, t1, pg), le, fx, Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, b, Nt.Wd.num{c}), Late(b)), Nt.Mem.get(m, Late(b)), Nt.Wd.num{x0}, M.get.other(m, b, Late(b), Nt.Wd.num{c}, late.ne(b)), f),
    put(m, b, c0, c, n, ms, v, p, fq, pg, long.low(b, p, le), fc, e, h))

# LEMMA: they are numbers again
def found(+m: H.Mem(), +b: Nat, +c: Nat, +x: Nat) -> Gc.And({Nt.Mem.get(Mem(m, b, c, x), b) == Nt.Wd.num{c} : Nt.Wd}, {Nt.Mem.get(Mem(m, b, c, x), Late(b)) == Nt.Wd.num{x} : Nt.Wd}):
  +m1 = {Nt.Wds.set(m, b, Nt.Wd.num{c}) : H.Mem()}
  (Equal.trans(Nt.Wd, Nt.Mem.get(Mem(m, b, c, x), b), Nt.Mem.get(m1, b), Nt.Wd.num{c}, M.get.other(m1, Late(b), b, Nt.Wd.num{x}, Equal.trans(Bool, Nat.is_eq(Late(b), b), Nat.is_eq(b, Late(b)), False{}, Q.neq.sym(Late(b), b), late.ne(b))), M.get.same(m, b, Nt.Wd.num{c})),
    M.get.same(m1, Late(b), Nt.Wd.num{x}))
