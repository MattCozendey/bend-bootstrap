# The registers of a lane that goes back from work of its own
# ============================================================
#
# The first lane goes back to its place also when it has a task: at work, or when it said that it leaves (the link 17 is 1 or 4). Its registers are those of that work. LEMMA idle: they say all that Clean asks for (Cc.Idle of
# ./lanes_clean_code.bend), when no address of hp, lim, from and top is past 2^32 bytes. Of to and full nothing is asked, as Clean writes both halves of them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/nums.bend as Nms
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_clean_code.bend as Cc

def MU() -> Data:
  Maybe<&2, U32>

def adr.of(+a: Nat, +v: Mm.Buffers, +i: Nat, +lo: U32, +hi: U32, l: Cc.Low(a), +e: {lo == Cd.Low8(a) : U32}, +f: {hi == U32.shrn(U32.from_nat(a), Nms.n29()) : U32}, x: {Me.Read(v, 0, Ls.At(i)) == Some{lo} : MU()}, y: {Me.Read(v, 0, U32.add(Ls.At(i), 1)) == Some{hi} : MU()}) -> Cc.Adr(v, i, a):
  (_, +z) = l
  ((%e : {Me.Read(v, 0, Ls.At(i)) == Some{_} : MU()}; x), (%z : {Me.Read(v, 0, U32.add(Ls.At(i), 1)) == Some{_} : MU()}; (%f : {Me.Read(v, 0, U32.add(Ls.At(i), 1)) == Some{_} : MU()}; y)))

# the word i of 64 bits of control has a small address: both halves are known
def adr(n: Lr.Nums, +a: Nat, +v: Mm.Buffers, +i: Nat, +l: Cc.Low(a), h: Ls.Has(n, Nt.Wd.adr{a}, v, 0, i)) -> Cc.Adr(v, i, a):
  match n h:
    case Lr.Nums{_, _, _} Tuple{+lo, Tuple{+hi, Tuple{Tuple{_, Tuple{+e, +f}}, Tuple{x, y}}}}:
      adr.of(a, v, i, lo, hi, l, e, f, x, y)

def high(+a: Nat, +v: Mm.Buffers, +i: Nat, h: Cc.Adr(v, i, a)) -> {Me.Read(v, 0, U32.add(Ls.At(i), 1)) == Some{0} : MU()}:
  (_, y) = h
  y

# LEMMA. hp, end2, from, top: the registers of the work
def idle(+n: Lr.Nums, +v: Mm.Buffers, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +end2: Nat, +from: Nat, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +y: S.Lay, +l1: Cc.Low(hp), +l2: Cc.Low(end2), +l3: Cc.Low(from), +l4: Cc.Low(top), +k: Nat, ls: Cc.Lows(k, start, lim, base, old, end),
  h: S.Space.at(n, v, S.Space{start, lim, base, old, Gc.Regs{hp, end2, Nt.Wd.adr{from}, to, top, full, end, next}, y})) -> Cc.Idle(n, v, start, lim, base, old, end, next):
  (m1, (m2, (m3, (m4, (m5, _))))) = ls
  ((r1, (r2, (r3, (_, (r4, (_, (r5, (r6, _)))))))), (a1, (a2, (z, (a3, a4))))) = h
  (((adr(n, start, v, 20n, m1, a1)), (adr(n, lim, v, 25n, m2, a3), (adr(n, base, v, 27n, m3, a4), (adr(n, old, v, 21n, m4, a2), adr(n, end, v, 14n, m5, r5))))),
    (r6, (z, (high(hp, v, 8n, adr(n, hp, v, 8n, l1, r1)), (high(end2, v, 9n, adr(n, end2, v, 9n, l2, r2)), (high(from, v, 10n, adr(n, from, v, 10n, l3, r3)), high(top, v, 12n, adr(n, top, v, 12n, l4, r4))))))))
