# roles: the state of a helper in its row, and the parts of Inv
# =============================================================
#
# The state and the run of Fun.handle in the words of help_state.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../commands.bend as Cm
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./read_words.bend as Rw
import ./commands_held.bend as Hd
import ./help_state.bend as Cs

def St(+x: Cs.Env, +h: Nat, +m: T.Mem()) -> Nt.State:
  R.St(m, Hp.Regs.at(Cs.E.r(x), h), Cs.E.g(x))

# The slots
# ---------

def slots.few(+x: Cs.Env, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), ok: Cs.Mem.ok(x, m, new, old, ss, xs)) -> Gc.And(Gc.Le(T.Len(xs), Cs.E.c(x)), {T.Len(xs) == Ts.Len(ss) : Nat}):
  (_, (((_, (few, _)), (_, held)), _)) = ok
  (few, Ts.held.len(ss, xs, m, new, old, held))

def slots.used(+x: Cs.Env, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), ok: Cs.Mem.ok(x, m, new, old, ss, xs)) -> T.Table(xs, m, Cs.E.a(x), Cs.E.c(x)):
  (_, ((t, _), _)) = ok
  t

# The run of a handle
# -------------------

def Args(+x: Cs.Env, +p: Nat, +root: U32, +n: Nat) -> T.Mem():
  [Nt.Wd.adr{Cs.E.e(x)}, Nt.Wd.num{p}, Fs.Wd.u32(root), Nt.Wd.num{n}]

def Run(+x: Cs.Env, +q: Nat, +p: Nat, +root: U32, +n: Nat, +h: Nat, +m: T.Mem()) -> Nt.Res:
  Gc.Fn.run(q, Nt.Fn.rt{Cm.Code.handle(Cs.E.v(x))}, Args(x, p, root, n), St(x, h, m), Cs.E.fs(x))

def Something(+w: Nt.Wd) -> Data:
  {Nt.Test.run(Nt.Test.none{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}

# a word that can be shared is there
def something(w: Nt.Wd, h: Rw.Shares(w)) -> Something(w):
  match w h:
    case Nt.Wd.ptr{+x0, +x1, +x2, +x3} _: {==}
    case Nt.Wd.ctor{+x0} _: {==}
    case Nt.Wd.odd{+x0} _: {==}
    case Nt.Wd.lab{+x0} _: {==}
    case Nt.Wd.rfl{} _: {==}
    case Nt.Wd.opq{} _: {==}
    case Nt.Wd.nil{} _: {==}
    case Nt.Wd.nat{+x0} _: {==}
    case Nt.Wd.word{+x0, +x1} _: {==}
    case Nt.Wd.u32{+x0} _: {==}
    case Nt.Wd.fun{+x0} _: {==}
    case Nt.Wd.exp{+x0} _: {==}
    case Nt.Wd.none{} e: K.none.some(Nt.Wd, Something(Nt.Wd.none{}), Nt.Wd.with_u(Nt.Wd.none{}, False{}), e)
    case Nt.Wd.fwd{+x0} e: K.none.some(Nt.Wd, Something(Nt.Wd.fwd{x0}), Nt.Wd.with_u(Nt.Wd.fwd{x0}, False{}), e)
    case Nt.Wd.adr{+x0} e: K.none.some(Nt.Wd, Something(Nt.Wd.adr{x0}), Nt.Wd.with_u(Nt.Wd.adr{x0}, False{}), e)
    case Nt.Wd.num{+x0} e: K.none.some(Nt.Wd, Something(Nt.Wd.num{x0}), Nt.Wd.with_u(Nt.Wd.num{x0}, False{}), e)
    case Nt.Wd.arr{+x0, +x1, +x2, +x3} _: {==}
    case Nt.Wd.flat{+x0, +x1} e: K.none.some(Nt.Wd, Something(Nt.Wd.flat{x0, x1}), Nt.Wd.with_u(Nt.Wd.flat{x0, x1}, False{}), e)
    case Nt.Wd.slot{+x0, +x1} e: K.none.some(Nt.Wd, Something(Nt.Wd.slot{x0, x1}), Nt.Wd.with_u(Nt.Wd.slot{x0, x1}, False{}), e)
    case Nt.Wd.raw{+x0} e: K.none.some(Nt.Wd, Something(Nt.Wd.raw{x0}), Nt.Wd.with_u(Nt.Wd.raw{x0}, False{}), e)
    case Nt.Wd.hdr{+x0, +x1} e: K.none.some(Nt.Wd, Something(Nt.Wd.hdr{x0, x1}), Nt.Wd.with_u(Nt.Wd.hdr{x0, x1}, False{}), e)

def inv.live(+x: Cs.Env, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), inv: Cs.Inv(x, Cs.Now{h, m, new, old, ss, xs})) -> Cs.Live(x, h, new, old): ((_, a), _) = inv; a
def inv.up(+x: Cs.Env, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), inv: Cs.Inv(x, Cs.Now{h, m, new, old, ss, xs})) -> Gc.Le(Gc.Regs.hp(Cs.E.r(x)), h): ((a, _), _) = inv; a
def inv.evens(+x: Cs.Env, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), inv: Cs.Inv(x, Cs.Now{h, m, new, old, ss, xs})) -> Hd.Evens(Cs.E.k(x), Cs.E.ss0(x), ss): (_, (a, _)) = inv; a
def inv.mem(+x: Cs.Env, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), inv: Cs.Inv(x, Cs.Now{h, m, new, old, ss, xs})) -> Cs.Mem.ok(x, m, new, old, ss, xs): (_, (_, a)) = inv; a
