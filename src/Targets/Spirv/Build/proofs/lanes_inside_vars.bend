# The variables of a lane, when only those of the machine changed
# ===============================================================
#
# A lane has the 28 variables of the machine first. LEMMA sets: when these change but for the size of a half, and the rest stays, the change is one of J.Sets of ./lanes_jumps.bend, which the laws of ./lanes_knows_on.bend ask for.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/lets.bend as Le
import ./lanes_jumps.bend as J
import ./lane_group.bend as Lg

def Vs() -> Data:
  List<&2, U32>

# The machine has 28 variables
# ----------------------------

def Long(+vs: Vs()) -> Data:
  Hp.Ex(U32, a0 => Hp.Ex(U32, a1 => Hp.Ex(U32, a2 => Hp.Ex(U32, a3 => Hp.Ex(U32, a4 => Hp.Ex(U32, a5 => Hp.Ex(U32, a6 => Hp.Ex(U32, a7 => Hp.Ex(U32, a8 => Hp.Ex(U32, a9 => Hp.Ex(U32, a10 => Hp.Ex(U32, a11 => Hp.Ex(U32, a12 => Hp.Ex(U32, a13 => Hp.Ex(U32, a14 => Hp.Ex(U32, a15 => Hp.Ex(U32, a16 => Hp.Ex(U32, a17 => Hp.Ex(U32, a18 => Hp.Ex(U32, a19 => Hp.Ex(U32, a20 => Hp.Ex(U32, a21 => Hp.Ex(U32, a22 => Hp.Ex(U32, a23 => Hp.Ex(U32, a24 => Hp.Ex(U32, a25 => Hp.Ex(U32, a26 => Hp.Ex(U32, a27 => {vs == Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Con{a17, Con{a18, Con{a19, Con{a20, Con{a21, Con{a22, Con{a23, Con{a24, Con{a25, Con{a26, Con{a27, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : Vs()}))))))))))))))))))))))))))))

def no(+vs: Vs(), +n: Nat, +ne: {Nat.is_eq(n, 28n) == False{} : Bool}, h: {n == 28n : Nat}) -> Long(vs):
  K.ff(Long(vs), Equal.trans(Bool, False{}, Nat.is_eq(n, 28n), True{}, Equal.sym(Bool, Nat.is_eq(n, 28n), False{}, ne), Equal.cong(Nat, Bool, x => Nat.is_eq(x, 28n), n, 28n, h)))

def long(vs: Vs(), h: {List.length(&2, U32, vs) == 28n : Nat}) -> Long(vs):
  match vs h:
    case Nil{} h:
      no(Nil{}, 0n, {==}, h)
    case Con{+a0, Nil{}} h:
      no(Con{a0, Nil{}}, 1n, {==}, h)
    case Con{+a0, Con{+a1, Nil{}}} h:
      no(Con{a0, Con{a1, Nil{}}}, 2n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Nil{}}}} h:
      no(Con{a0, Con{a1, Con{a2, Nil{}}}}, 3n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Nil{}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Nil{}}}}}, 4n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Nil{}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Nil{}}}}}}, 5n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Nil{}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Nil{}}}}}}}, 6n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Nil{}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Nil{}}}}}}}}, 7n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Nil{}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Nil{}}}}}}}}}, 8n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Nil{}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Nil{}}}}}}}}}}, 9n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Nil{}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Nil{}}}}}}}}}}}, 10n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Nil{}}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Nil{}}}}}}}}}}}}, 11n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Nil{}}}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Nil{}}}}}}}}}}}}}, 12n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Con{+a12, Nil{}}}}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Nil{}}}}}}}}}}}}}}, 13n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Con{+a12, Con{+a13, Nil{}}}}}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Nil{}}}}}}}}}}}}}}}, 14n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Con{+a12, Con{+a13, Con{+a14, Nil{}}}}}}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Nil{}}}}}}}}}}}}}}}}, 15n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Con{+a12, Con{+a13, Con{+a14, Con{+a15, Nil{}}}}}}}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Nil{}}}}}}}}}}}}}}}}}, 16n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Con{+a12, Con{+a13, Con{+a14, Con{+a15, Con{+a16, Nil{}}}}}}}}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Nil{}}}}}}}}}}}}}}}}}}, 17n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Con{+a12, Con{+a13, Con{+a14, Con{+a15, Con{+a16, Con{+a17, Nil{}}}}}}}}}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Con{a17, Nil{}}}}}}}}}}}}}}}}}}}, 18n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Con{+a12, Con{+a13, Con{+a14, Con{+a15, Con{+a16, Con{+a17, Con{+a18, Nil{}}}}}}}}}}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Con{a17, Con{a18, Nil{}}}}}}}}}}}}}}}}}}}}, 19n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Con{+a12, Con{+a13, Con{+a14, Con{+a15, Con{+a16, Con{+a17, Con{+a18, Con{+a19, Nil{}}}}}}}}}}}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Con{a17, Con{a18, Con{a19, Nil{}}}}}}}}}}}}}}}}}}}}}, 20n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Con{+a12, Con{+a13, Con{+a14, Con{+a15, Con{+a16, Con{+a17, Con{+a18, Con{+a19, Con{+a20, Nil{}}}}}}}}}}}}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Con{a17, Con{a18, Con{a19, Con{a20, Nil{}}}}}}}}}}}}}}}}}}}}}}, 21n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Con{+a12, Con{+a13, Con{+a14, Con{+a15, Con{+a16, Con{+a17, Con{+a18, Con{+a19, Con{+a20, Con{+a21, Nil{}}}}}}}}}}}}}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Con{a17, Con{a18, Con{a19, Con{a20, Con{a21, Nil{}}}}}}}}}}}}}}}}}}}}}}}, 22n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Con{+a12, Con{+a13, Con{+a14, Con{+a15, Con{+a16, Con{+a17, Con{+a18, Con{+a19, Con{+a20, Con{+a21, Con{+a22, Nil{}}}}}}}}}}}}}}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Con{a17, Con{a18, Con{a19, Con{a20, Con{a21, Con{a22, Nil{}}}}}}}}}}}}}}}}}}}}}}}}, 23n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Con{+a12, Con{+a13, Con{+a14, Con{+a15, Con{+a16, Con{+a17, Con{+a18, Con{+a19, Con{+a20, Con{+a21, Con{+a22, Con{+a23, Nil{}}}}}}}}}}}}}}}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Con{a17, Con{a18, Con{a19, Con{a20, Con{a21, Con{a22, Con{a23, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}, 24n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Con{+a12, Con{+a13, Con{+a14, Con{+a15, Con{+a16, Con{+a17, Con{+a18, Con{+a19, Con{+a20, Con{+a21, Con{+a22, Con{+a23, Con{+a24, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Con{a17, Con{a18, Con{a19, Con{a20, Con{a21, Con{a22, Con{a23, Con{a24, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}, 25n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Con{+a12, Con{+a13, Con{+a14, Con{+a15, Con{+a16, Con{+a17, Con{+a18, Con{+a19, Con{+a20, Con{+a21, Con{+a22, Con{+a23, Con{+a24, Con{+a25, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Con{a17, Con{a18, Con{a19, Con{a20, Con{a21, Con{a22, Con{a23, Con{a24, Con{a25, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}, 26n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Con{+a12, Con{+a13, Con{+a14, Con{+a15, Con{+a16, Con{+a17, Con{+a18, Con{+a19, Con{+a20, Con{+a21, Con{+a22, Con{+a23, Con{+a24, Con{+a25, Con{+a26, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}} h:
      no(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Con{a17, Con{a18, Con{a19, Con{a20, Con{a21, Con{a22, Con{a23, Con{a24, Con{a25, Con{a26, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}, 27n, {==}, h)
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Con{+a12, Con{+a13, Con{+a14, Con{+a15, Con{+a16, Con{+a17, Con{+a18, Con{+a19, Con{+a20, Con{+a21, Con{+a22, Con{+a23, Con{+a24, Con{+a25, Con{+a26, Con{+a27, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}} _:
      (a0, (a1, (a2, (a3, (a4, (a5, (a6, (a7, (a8, (a9, (a10, (a11, (a12, (a13, (a14, (a15, (a16, (a17, (a18, (a19, (a20, (a21, (a22, (a23, (a24, (a25, (a26, (a27, {==}))))))))))))))))))))))))))))
    case Con{+a0, Con{+a1, Con{+a2, Con{+a3, Con{+a4, Con{+a5, Con{+a6, Con{+a7, Con{+a8, Con{+a9, Con{+a10, Con{+a11, Con{+a12, Con{+a13, Con{+a14, Con{+a15, Con{+a16, Con{+a17, Con{+a18, Con{+a19, Con{+a20, Con{+a21, Con{+a22, Con{+a23, Con{+a24, Con{+a25, Con{+a26, Con{+a27, Con{+b, +rest}}}}}}}}}}}}}}}}}}}}}}}}}}}}} h:
      K.ff(Long(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Con{a17, Con{a18, Con{a19, Con{a20, Con{a21, Con{a22, Con{a23, Con{a24, Con{a25, Con{a26, Con{a27, Con{b, rest}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Equal.cong(Nat, Bool, x => Nat.is_le(x, 28n), Nat.add(29n, List.length(&2, U32, rest)), 28n, h))

# The change
# ----------

def Names() -> Vs():
  [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def Mu() -> Data:
  Maybe<&2, U32>

# the variable of the size of a half, which the machine never sets
def Seven(+vs: Vs()) -> Mu():
  Me.At(U32, vs, Ma.Two(), 0)

def sets.of(+vm: Vs(), +wm: Vs(), +more: Vs(), +s: {Seven(vm) == Seven(wm) : Mu()}, h: Long(vm), g: Long(wm)) -> J.Sets(Gt.Lane.vars(vm, more), Gt.Lane.vars(wm, more), Names()):
  match h g:
    case Tuple{+a0, Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, Tuple{+a5, Tuple{+a6, Tuple{+a7, Tuple{+a8, Tuple{+a9, Tuple{+a10, Tuple{+a11, Tuple{+a12, Tuple{+a13, Tuple{+a14, Tuple{+a15, Tuple{+a16, Tuple{+a17, Tuple{+a18, Tuple{+a19, Tuple{+a20, Tuple{+a21, Tuple{+a22, Tuple{+a23, Tuple{+a24, Tuple{+a25, Tuple{+a26, Tuple{+a27, +ea}}}}}}}}}}}}}}}}}}}}}}}}}}}} Tuple{+b0, Tuple{+b1, Tuple{+b2, Tuple{+b3, Tuple{+b4, Tuple{+b5, Tuple{+b6, Tuple{+b7, Tuple{+b8, Tuple{+b9, Tuple{+b10, Tuple{+b11, Tuple{+b12, Tuple{+b13, Tuple{+b14, Tuple{+b15, Tuple{+b16, Tuple{+b17, Tuple{+b18, Tuple{+b19, Tuple{+b20, Tuple{+b21, Tuple{+b22, Tuple{+b23, Tuple{+b24, Tuple{+b25, Tuple{+b26, Tuple{+b27, +eb}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +e = {K.some.inj(U32, a7, b7, Equal.trans(Mu(), Some{a7}, Seven(vm), Some{b7}, Equal.sym(Mu(), Seven(vm), Some{a7}, Equal.cong(Vs(), Mu(), x => Seven(x), vm, Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Con{a17, Con{a18, Con{a19, Con{a20, Con{a21, Con{a22, Con{a23, Con{a24, Con{a25, Con{a26, Con{a27, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, ea)), Equal.trans(Mu(), Seven(vm), Seven(wm), Some{b7}, s, Equal.cong(Vs(), Mu(), x => Seven(x), wm, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, Con{b8, Con{b9, Con{b10, Con{b11, Con{b12, Con{b13, Con{b14, Con{b15, Con{b16, Con{b17, Con{b18, Con{b19, Con{b20, Con{b21, Con{b22, Con{b23, Con{b24, Con{b25, Con{b26, Con{b27, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, eb)))) : {a7 == b7 : U32}}
      %Equal.sym(Vs(), vm, Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Con{a17, Con{a18, Con{a19, Con{a20, Con{a21, Con{a22, Con{a23, Con{a24, Con{a25, Con{a26, Con{a27, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, ea) : J.Sets(Gt.Lane.vars(_, more), Gt.Lane.vars(wm, more), Names())
      %Equal.sym(Vs(), wm, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, Con{b8, Con{b9, Con{b10, Con{b11, Con{b12, Con{b13, Con{b14, Con{b15, Con{b16, Con{b17, Con{b18, Con{b19, Con{b20, Con{b21, Con{b22, Con{b23, Con{b24, Con{b25, Con{b26, Con{b27, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, eb) : J.Sets(Gt.Lane.vars(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Con{a17, Con{a18, Con{a19, Con{a20, Con{a21, Con{a22, Con{a23, Con{a24, Con{a25, Con{a26, Con{a27, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, more), Gt.Lane.vars(_, more), Names())
      %e : J.Sets(Gt.Lane.vars(Con{a0, Con{a1, Con{a2, Con{a3, Con{a4, Con{a5, Con{a6, Con{a7, Con{a8, Con{a9, Con{a10, Con{a11, Con{a12, Con{a13, Con{a14, Con{a15, Con{a16, Con{a17, Con{a18, Con{a19, Con{a20, Con{a21, Con{a22, Con{a23, Con{a24, Con{a25, Con{a26, Con{a27, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, more), Gt.Lane.vars(Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{_, Con{b8, Con{b9, Con{b10, Con{b11, Con{b12, Con{b13, Con{b14, Con{b15, Con{b16, Con{b17, Con{b18, Con{b19, Con{b20, Con{b21, Con{b22, Con{b23, Con{b24, Con{b25, Con{b26, Con{b27, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, more), Names())
      (Con{Le.Known{0, b0}, Con{Le.Known{1, b1}, Con{Le.Known{2, b2}, Con{Le.Known{3, b3}, Con{Le.Known{4, b4}, Con{Le.Known{5, b5}, Con{Le.Known{6, b6}, Con{Le.Known{8, b8}, Con{Le.Known{9, b9}, Con{Le.Known{10, b10}, Con{Le.Known{11, b11}, Con{Le.Known{12, b12}, Con{Le.Known{13, b13}, Con{Le.Known{14, b14}, Con{Le.Known{15, b15}, Con{Le.Known{16, b16}, Con{Le.Known{17, b17}, Con{Le.Known{18, b18}, Con{Le.Known{19, b19}, Con{Le.Known{20, b20}, Con{Le.Known{21, b21}, Con{Le.Known{22, b22}, Con{Le.Known{23, b23}, Con{Le.Known{24, b24}, Con{Le.Known{25, b25}, Con{Le.Known{26, b26}, Con{Le.Known{27, b27}, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}, ({==}, ({==}, {==})))

# LEMMA
def sets(+vm: Vs(), +wm: Vs(), +more: Vs(), +s: {Seven(vm) == Seven(wm) : Mu()}, h: Gt.Full(vm), g: Gt.Full(wm)) -> J.Sets(Gt.Lane.vars(vm, more), Gt.Lane.vars(wm, more), Names()):
  sets.of(vm, wm, more, s, long(vm, Lg.full.back(vm, h)), long(wm, Lg.full.back(wm, g)))
