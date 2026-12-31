# roles: numbers of the row of a helper
# =====================================
#
# The limits of the memory, and the steps that a handle has.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_number.bend as Nu
import ./talk_held.bend as H
import ./help_state.bend as Cs

# the last place for a cell
def Lim(+x: Cs.Env) -> Nat:
  Hp.Regs.lim(Cs.E.r(x))

# Numbers
# -------

def room.pages(+bs: Fs.Bytes(), +a: Nat, +end: Nat, +g: Hp.Eng, h: Fs.Room(bs, a, end, g)) -> {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  (c, _) = h
  c

def lim.most(+y: Rt.Layout, r: Gc.Regs) -> Gc.Le(Hp.Regs.lim(r), Hp.Regs.most(y, r)):
  L.le.up(Rt.Layout.spare(y), Hp.Regs.lim(r))

def hp.exp(+m: T.Mem(), r: Gc.Regs, +h: Nat, +g: Hp.Eng, +ls: T.Mem()) -> {Nt.State.exp(R.St(m, Hp.Regs.at(r, h), g), Rt.Reg(Nt.Reg.hp()), ls) == Some{Nt.Wd.adr{h}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def count.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +v: U32, +n: Nat, +ev: {U32.to_nat(v) == n : Nat}, +he: {Nt.State.exp(R.St(m, r, g), e, ls) == Some{Fs.Wd.u32(v)} : Maybe<&2, Nt.Wd>}) -> R.Num(m, r, g, ls, Rt.Op1(Nt.Op.num{}, e), n):
  %ev : R.Num(m, r, g, ls, Rt.Op1(Nt.Op.num{}, e), _)
  Nu.num.exp(m, r, g, ls, e, v, he)

# enough steps for a handle, without one for each slice
def Enough(+x: Cs.Env, +q: Nat) -> Data:
  Gc.Le(Nat.add(Nat.mul(2n, By.len(Cs.E.all(x))), Nat.add(40n, Cs.E.c(x))), q)

def rows.of(+x: Cs.Env, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), ok: Cs.Mem.ok(x, m, new, old, ss, xs)) -> By.words(Cs.E.all(x), m, Cs.E.e(x)):
  (_, (_, (a, _))) = ok
  a

def place.end(+a: Nat, +c: Nat, +end: Nat, +g: Hp.Eng, h: R.Place(a, c, end, g)) -> Gc.Le(Nat.add(c, Nat.add(a, c)), end):
  (_, (_, (_, le))) = h
  le

def live.pages(+x: Cs.Env, g: Hp.Eng, +h: Nat, +new: Cs.Spots(), +old: Cs.Spots(), l: Hp.Live(Cs.E.y(x), Cs.E.l(x), Cs.E.max(x), Hp.Regs.at(Cs.E.r(x), h), g, new, old)) -> {Gc.Regs.end(Hp.Regs.at(Cs.E.r(x), h)) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  match g l:
    case Hp.Eng{_, _, _} Tuple{Tuple{_, Tuple{_, Tuple{e, _}}}, _}: e
