# compiler: the laws of sessions, for each optimization fuel
# ==========================================================
#
# Bd.Bytes.build(n) is the compiler with the fuel n. Here are the four laws of
# Session/spec.bend for it, for every n.

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Sn
import ../../Session/spec.bend as Sp
import ../../Wasm/impl.bend as Wa
import ../Naive/proofs/kit.bend as K
import ../Naive/proofs/lin.bend as Li
import ../Naive/proofs/size.bend as Si
import ../Native/impl.bend as Nt
import ../Flow/spec.bend as Fs
import ../Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob
import ../Select/proofs/spec.bend as Ss
import ../Link/spec.bend as Ls
import ../Build/impl.bend as Bd
import ../Build/program.bend as Pr
import ../Runtime/proofs/gc_num.bend as Nm
import ./reader_spec.bend as Rd
import ./core.bend as Co
import ./modules.bend as Mo
import ./build.bend as Bu

# Books of a compile
# ------------------

# twice a is at most l, and l is less than twice b
def half.lt(+a: Nat, +l: Nat, +b: Nat, +c: Nat, h: Li.Le(Nat.mul(2n, a), l), g: {Nat.is_lt(l, c) == True{} : Bool}, e: {c == Nat.add(b, b) : Nat}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  ?TODO
