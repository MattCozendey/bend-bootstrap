# Link: the start of a module
# ===========================
#
# limit: the most pages that the memory gets are those of the law (Ls.Source.run). allows: the
# engine lets the memory start when Native's program may start. glob: at the start the globals
# are the registers of the program, and its memory is empty.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Wasm/shared/exec.bend as Ex
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/sums.bend as U
import ../../shared/wasm/access.bend as A
import ../../shared/wasm/index.bend as I
import ../../shared/wasm/eight.bend as Ei
import ../../shared/wasm/func.bend as F
import ../../shared/wasm/step.bend as S
import ../../shared/wasm/grow.bend as Gw
import ../../shared/wasm/inst.bend as In
import ../spec.bend as Ls
import ./nums.bend as Nu
import ./rel.bend as Re
import ./state.bend as Sa
import ./does.bend as Do
import ./turn_seen.bend as Ts

# The most pages
# --------------

def min.l(x: Nat, y: Nat, h: {Nat.is_le(x, y) == True{} : Bool}) -> {x == Nat.min(x, y) : Nat}:
  match x y:
    case 0n _:
      {==}
    case 1n++a 0n:
      K.ff({1n+a == Nat.min(1n+a, 0n) : Nat}, h)
    case 1n++a 1n++b:
      Equal.cong(Nat, Nat, z => 1n+z, a, Nat.min(a, b), min.l(a, b, h))

def min.r(x: Nat, y: Nat, h: {Nat.is_le(x, y) == False{} : Bool}) -> {y == Nat.min(x, y) : Nat}:
  match x y:
    case 0n +b:
      K.ft({b == Nat.min(0n, b) : Nat}, Equal.trans(Bool, True{}, Nat.is_le(0n, b), False{}, Equal.sym(Bool, Nat.is_le(0n, b), True{}, K.le.of_zero(b)), h))
    case 1n+_ 0n:
      {==}
    case 1n++a 1n++b:
      Equal.cong(Nat, Nat, z => 1n+z, b, Nat.min(a, b), min.r(a, b, h))

def cmp.number(+lim: Word(64n), u: U32) -> {Cmp.is_le(Word.cmp(64n, lim, Ex.Wasm.w64(u))) == Nat.is_le(N.to(64n, lim), U32.to_nat(u)) : Bool}:
  match u:
    case U32{+w}:
      %N.to.pad(32n, 32n, w) : {Cmp.is_le(Word.cmp(64n, lim, Sd.Word.pad(32n, 32n, w))) == Nat.is_le(N.to(64n, lim), _) : Bool}
      Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Word.cmp(64n, lim, Sd.Word.pad(32n, 32n, w)), Nat.cmp(N.to(64n, lim), N.to(64n, Sd.Word.pad(32n, 32n, w))), Q.cmp.to(64n, lim, Sd.Word.pad(32n, 32n, w)))

def limit.if(c: Bool, +lim: Word(64n), +u: U32, +e: {Nat.is_le(N.to(64n, lim), U32.to_nat(u)) == c : Bool}) -> {U32.to_nat(Bool.pick(U32, c, Ex.Wasm.u32(lim), u)) == Nat.min(N.to(64n, lim), U32.to_nat(u)) : Nat}:
  match c:
    case True{}:
      Equal.trans(Nat, U32.to_nat(Ex.Wasm.u32(lim)), N.to(64n, lim), Nat.min(N.to(64n, lim), U32.to_nat(u)), Gw.small(lim, u, e), min.l(N.to(64n, lim), U32.to_nat(u), e))
    case False{}:
      min.r(N.to(64n, lim), U32.to_nat(u), e)

def limit.of(+lim: Word(64n), +u: U32) -> {U32.to_nat(Bool.pick(U32, Cmp.is_le(Word.cmp(64n, lim, Ex.Wasm.w64(u))), Ex.Wasm.u32(lim), u)) == Nat.min(N.to(64n, lim), U32.to_nat(u)) : Nat}:
  %Equal.sym(Bool, Cmp.is_le(Word.cmp(64n, lim, Ex.Wasm.w64(u))), Nat.is_le(N.to(64n, lim), U32.to_nat(u)), cmp.number(lim, u)) : {U32.to_nat(Bool.pick(U32, _, Ex.Wasm.u32(lim), u)) == Nat.min(N.to(64n, lim), U32.to_nat(u)) : Nat}
  limit.if(Nat.is_le(N.to(64n, lim), U32.to_nat(u)), lim, u, {==})

def most() -> {U32.to_nat(65536) == 65536n : Nat}:
  {==}
