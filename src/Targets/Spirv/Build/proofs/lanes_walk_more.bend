# A walk of the plain machine gets one turn longer
# ===============================================
#
# Walk of lanes_now.bend says that the machine came from the start of a call to where the lane is. LEMMA more: when one more turn takes the machine from there to d2 and w2, whatever its other variables
# are, the walk goes there. LEMMA any: a turn that some variables have, all have that agree on the registers of the machine.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Sr
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def Vars() -> Data:
  List<&2, U32>

def Z(n: Nat) -> Vars():
  Sr.Zeros(n)

def Is.nil(xs: Vars()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def Rest(xs: Vars()) -> Vars():
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# What two lists of variables have the same
# -----------------------------------------

def Falses(n: Nat) -> Ts.Mask():
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{False{}, Falses(p)}

def nothing(n: Nat, vs: Vars(), +full: {Gt.Shape(vs) == Z(n) : Vars()}) -> {Ts.Only(vs, Falses(n)) == Z(n) : Vars()}:
  match n vs full:
    case 0n Nil{} _:
      {==}
    case 0n Con{x, rest} f:
      K.ff({Ts.Only(Con{x, rest}, Falses(0n)) == Z(0n) : Vars()}, Equal.cong(Vars(), Bool, l => Is.nil(l), Con{0, Gt.Shape(rest)}, Nil{}, f))
    case 1n+(+p) Nil{} f:
      K.ft({Ts.Only(Nil{}, Falses(1n+p)) == Z(1n+p) : Vars()}, Equal.cong(Vars(), Bool, l => Is.nil(l), Nil{}, Con{0, Z(p)}, f))
    case 1n+(+p) Con{_, +rest} f:
      Equal.cong(Vars(), Vars(), l => Con{0, l}, Ts.Only(rest, Falses(p)), Z(p), nothing(p, rest, Equal.cong(Vars(), Vars(), l => Rest(l), Con{0, Gt.Shape(rest)}, Con{0, Z(p)}, f)))

def from9(vs: Vars(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: U32, +full: {Gt.Shape(vs) == Z(19n) : Vars()}) -> {Ts.Only(vs, [False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Z(19n) : Vars()}:
  nothing(19n, vs, full)

def from8(vs: Vars(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: U32, +full: {Gt.Shape(vs) == Z(20n) : Vars()}, +e_acc: {Me.At(U32, vs, 8, 8) == Some{acc} : Maybe<&2, U32>}) -> {Ts.Only(vs, [True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{acc, Z(19n)} : Vars()}:
  match vs full e_acc:
    case Nil{} f _:
      K.ft({Ts.Only(Nil{}, [True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{acc, Z(19n)} : Vars()}, Equal.cong(Vars(), Bool, l => Is.nil(l), Nil{}, Z(20n), f))
    case Con{+x, +rest} +f +e_acc:
      +r = Equal.cong(Vars(), Vars(), l => Rest(l), Con{0, Gt.Shape(rest)}, Z(20n), f)
      %K.some.inj(U32, x, acc, e_acc) : {Con{x, Ts.Only(rest, [False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}])} == Con{_, Z(19n)} : Vars()}
      Equal.cong(Vars(), Vars(), l => Con{x, l}, Ts.Only(rest, [False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]), Z(19n), from9(rest, pc, fp, alt, sp, acc, two, r))

def from7(vs: Vars(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: U32, +full: {Gt.Shape(vs) == Z(21n) : Vars()}, +e_two: {Me.At(U32, vs, 7, 7) == Some{two} : Maybe<&2, U32>}, +e_acc: {Me.At(U32, vs, 8, 7) == Some{acc} : Maybe<&2, U32>}) -> {Ts.Only(vs, [True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{two, Con{acc, Z(19n)}} : Vars()}:
  match vs full e_two e_acc:
    case Nil{} f _ _:
      K.ft({Ts.Only(Nil{}, [True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{two, Con{acc, Z(19n)}} : Vars()}, Equal.cong(Vars(), Bool, l => Is.nil(l), Nil{}, Z(21n), f))
    case Con{+x, +rest} +f +e_two +e_acc:
      +r = Equal.cong(Vars(), Vars(), l => Rest(l), Con{0, Gt.Shape(rest)}, Z(21n), f)
      %K.some.inj(U32, x, two, e_two) : {Con{x, Ts.Only(rest, [True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}])} == Con{_, Con{acc, Z(19n)}} : Vars()}
      Equal.cong(Vars(), Vars(), l => Con{x, l}, Ts.Only(rest, [True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]), Con{acc, Z(19n)}, from8(rest, pc, fp, alt, sp, acc, two, r, e_acc))

def from6(vs: Vars(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: U32, +full: {Gt.Shape(vs) == Z(22n) : Vars()}, +e_sp: {Me.At(U32, vs, 6, 6) == Some{sp} : Maybe<&2, U32>}, +e_two: {Me.At(U32, vs, 7, 6) == Some{two} : Maybe<&2, U32>}, +e_acc: {Me.At(U32, vs, 8, 6) == Some{acc} : Maybe<&2, U32>}) -> {Ts.Only(vs, [True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{sp, Con{two, Con{acc, Z(19n)}}} : Vars()}:
  match vs full e_sp e_two e_acc:
    case Nil{} f _ _ _:
      K.ft({Ts.Only(Nil{}, [True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{sp, Con{two, Con{acc, Z(19n)}}} : Vars()}, Equal.cong(Vars(), Bool, l => Is.nil(l), Nil{}, Z(22n), f))
    case Con{+x, +rest} +f +e_sp +e_two +e_acc:
      +r = Equal.cong(Vars(), Vars(), l => Rest(l), Con{0, Gt.Shape(rest)}, Z(22n), f)
      %K.some.inj(U32, x, sp, e_sp) : {Con{x, Ts.Only(rest, [True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}])} == Con{_, Con{two, Con{acc, Z(19n)}}} : Vars()}
      Equal.cong(Vars(), Vars(), l => Con{x, l}, Ts.Only(rest, [True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]), Con{two, Con{acc, Z(19n)}}, from7(rest, pc, fp, alt, sp, acc, two, r, e_two, e_acc))

def from5(vs: Vars(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: U32, +full: {Gt.Shape(vs) == Z(23n) : Vars()}, +e_alt: {Me.At(U32, vs, 5, 5) == Some{alt} : Maybe<&2, U32>}, +e_sp: {Me.At(U32, vs, 6, 5) == Some{sp} : Maybe<&2, U32>}, +e_two: {Me.At(U32, vs, 7, 5) == Some{two} : Maybe<&2, U32>}, +e_acc: {Me.At(U32, vs, 8, 5) == Some{acc} : Maybe<&2, U32>}) -> {Ts.Only(vs, [True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}} : Vars()}:
  match vs full e_alt e_sp e_two e_acc:
    case Nil{} f _ _ _ _:
      K.ft({Ts.Only(Nil{}, [True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}} : Vars()}, Equal.cong(Vars(), Bool, l => Is.nil(l), Nil{}, Z(23n), f))
    case Con{+x, +rest} +f +e_alt +e_sp +e_two +e_acc:
      +r = Equal.cong(Vars(), Vars(), l => Rest(l), Con{0, Gt.Shape(rest)}, Z(23n), f)
      %K.some.inj(U32, x, alt, e_alt) : {Con{x, Ts.Only(rest, [True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}])} == Con{_, Con{sp, Con{two, Con{acc, Z(19n)}}}} : Vars()}
      Equal.cong(Vars(), Vars(), l => Con{x, l}, Ts.Only(rest, [True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]), Con{sp, Con{two, Con{acc, Z(19n)}}}, from6(rest, pc, fp, alt, sp, acc, two, r, e_sp, e_two, e_acc))

def from4(vs: Vars(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: U32, +full: {Gt.Shape(vs) == Z(24n) : Vars()}, +e_fp: {Me.At(U32, vs, 4, 4) == Some{fp} : Maybe<&2, U32>}, +e_alt: {Me.At(U32, vs, 5, 4) == Some{alt} : Maybe<&2, U32>}, +e_sp: {Me.At(U32, vs, 6, 4) == Some{sp} : Maybe<&2, U32>}, +e_two: {Me.At(U32, vs, 7, 4) == Some{two} : Maybe<&2, U32>}, +e_acc: {Me.At(U32, vs, 8, 4) == Some{acc} : Maybe<&2, U32>}) -> {Ts.Only(vs, [True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}}} : Vars()}:
  match vs full e_fp e_alt e_sp e_two e_acc:
    case Nil{} f _ _ _ _ _:
      K.ft({Ts.Only(Nil{}, [True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}}} : Vars()}, Equal.cong(Vars(), Bool, l => Is.nil(l), Nil{}, Z(24n), f))
    case Con{+x, +rest} +f +e_fp +e_alt +e_sp +e_two +e_acc:
      +r = Equal.cong(Vars(), Vars(), l => Rest(l), Con{0, Gt.Shape(rest)}, Z(24n), f)
      %K.some.inj(U32, x, fp, e_fp) : {Con{x, Ts.Only(rest, [True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}])} == Con{_, Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}}} : Vars()}
      Equal.cong(Vars(), Vars(), l => Con{x, l}, Ts.Only(rest, [True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]), Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}}, from5(rest, pc, fp, alt, sp, acc, two, r, e_alt, e_sp, e_two, e_acc))

def from3(vs: Vars(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: U32, +full: {Gt.Shape(vs) == Z(25n) : Vars()}, +e_fp: {Me.At(U32, vs, 4, 3) == Some{fp} : Maybe<&2, U32>}, +e_alt: {Me.At(U32, vs, 5, 3) == Some{alt} : Maybe<&2, U32>}, +e_sp: {Me.At(U32, vs, 6, 3) == Some{sp} : Maybe<&2, U32>}, +e_two: {Me.At(U32, vs, 7, 3) == Some{two} : Maybe<&2, U32>}, +e_acc: {Me.At(U32, vs, 8, 3) == Some{acc} : Maybe<&2, U32>}) -> {Ts.Only(vs, [False{}, True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{0, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}}}} : Vars()}:
  match vs full e_fp e_alt e_sp e_two e_acc:
    case Nil{} f _ _ _ _ _:
      K.ft({Ts.Only(Nil{}, [False{}, True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{0, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}}}} : Vars()}, Equal.cong(Vars(), Bool, l => Is.nil(l), Nil{}, Z(25n), f))
    case Con{+x, +rest} +f +e_fp +e_alt +e_sp +e_two +e_acc:
      +r = Equal.cong(Vars(), Vars(), l => Rest(l), Con{0, Gt.Shape(rest)}, Z(25n), f)
      Equal.cong(Vars(), Vars(), l => Con{0, l}, Ts.Only(rest, [True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]), Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}}}, from4(rest, pc, fp, alt, sp, acc, two, r, e_fp, e_alt, e_sp, e_two, e_acc))

def from2(vs: Vars(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: U32, +full: {Gt.Shape(vs) == Z(26n) : Vars()}, +e_pc: {Me.At(U32, vs, 2, 2) == Some{pc} : Maybe<&2, U32>}, +e_fp: {Me.At(U32, vs, 4, 2) == Some{fp} : Maybe<&2, U32>}, +e_alt: {Me.At(U32, vs, 5, 2) == Some{alt} : Maybe<&2, U32>}, +e_sp: {Me.At(U32, vs, 6, 2) == Some{sp} : Maybe<&2, U32>}, +e_two: {Me.At(U32, vs, 7, 2) == Some{two} : Maybe<&2, U32>}, +e_acc: {Me.At(U32, vs, 8, 2) == Some{acc} : Maybe<&2, U32>}) -> {Ts.Only(vs, [True{}, False{}, True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{pc, Con{0, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}}}}} : Vars()}:
  match vs full e_pc e_fp e_alt e_sp e_two e_acc:
    case Nil{} f _ _ _ _ _ _:
      K.ft({Ts.Only(Nil{}, [True{}, False{}, True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{pc, Con{0, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}}}}} : Vars()}, Equal.cong(Vars(), Bool, l => Is.nil(l), Nil{}, Z(26n), f))
    case Con{+x, +rest} +f +e_pc +e_fp +e_alt +e_sp +e_two +e_acc:
      +r = Equal.cong(Vars(), Vars(), l => Rest(l), Con{0, Gt.Shape(rest)}, Z(26n), f)
      %K.some.inj(U32, x, pc, e_pc) : {Con{x, Ts.Only(rest, [False{}, True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}])} == Con{_, Con{0, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}}}}} : Vars()}
      Equal.cong(Vars(), Vars(), l => Con{x, l}, Ts.Only(rest, [False{}, True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]), Con{0, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}}}}, from3(rest, pc, fp, alt, sp, acc, two, r, e_fp, e_alt, e_sp, e_two, e_acc))

def from1(vs: Vars(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: U32, +full: {Gt.Shape(vs) == Z(27n) : Vars()}, +e_pc: {Me.At(U32, vs, 2, 1) == Some{pc} : Maybe<&2, U32>}, +e_fp: {Me.At(U32, vs, 4, 1) == Some{fp} : Maybe<&2, U32>}, +e_alt: {Me.At(U32, vs, 5, 1) == Some{alt} : Maybe<&2, U32>}, +e_sp: {Me.At(U32, vs, 6, 1) == Some{sp} : Maybe<&2, U32>}, +e_two: {Me.At(U32, vs, 7, 1) == Some{two} : Maybe<&2, U32>}, +e_acc: {Me.At(U32, vs, 8, 1) == Some{acc} : Maybe<&2, U32>}) -> {Ts.Only(vs, [False{}, True{}, False{}, True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{0, Con{pc, Con{0, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}}}}}} : Vars()}:
  match vs full e_pc e_fp e_alt e_sp e_two e_acc:
    case Nil{} f _ _ _ _ _ _:
      K.ft({Ts.Only(Nil{}, [False{}, True{}, False{}, True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{0, Con{pc, Con{0, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}}}}}} : Vars()}, Equal.cong(Vars(), Bool, l => Is.nil(l), Nil{}, Z(27n), f))
    case Con{+x, +rest} +f +e_pc +e_fp +e_alt +e_sp +e_two +e_acc:
      +r = Equal.cong(Vars(), Vars(), l => Rest(l), Con{0, Gt.Shape(rest)}, Z(27n), f)
      Equal.cong(Vars(), Vars(), l => Con{0, l}, Ts.Only(rest, [True{}, False{}, True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]), Con{pc, Con{0, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}}}}}, from2(rest, pc, fp, alt, sp, acc, two, r, e_pc, e_fp, e_alt, e_sp, e_two, e_acc))

def from0(vs: Vars(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: U32, +full: {Gt.Shape(vs) == Z(28n) : Vars()}, +e_pc: {Me.At(U32, vs, 2, 0) == Some{pc} : Maybe<&2, U32>}, +e_fp: {Me.At(U32, vs, 4, 0) == Some{fp} : Maybe<&2, U32>}, +e_alt: {Me.At(U32, vs, 5, 0) == Some{alt} : Maybe<&2, U32>}, +e_sp: {Me.At(U32, vs, 6, 0) == Some{sp} : Maybe<&2, U32>}, +e_two: {Me.At(U32, vs, 7, 0) == Some{two} : Maybe<&2, U32>}, +e_acc: {Me.At(U32, vs, 8, 0) == Some{acc} : Maybe<&2, U32>}) -> {Ts.Only(vs, [False{}, False{}, True{}, False{}, True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{0, Con{0, Con{pc, Con{0, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}}}}}}} : Vars()}:
  match vs full e_pc e_fp e_alt e_sp e_two e_acc:
    case Nil{} f _ _ _ _ _ _:
      K.ft({Ts.Only(Nil{}, [False{}, False{}, True{}, False{}, True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]) == Con{0, Con{0, Con{pc, Con{0, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}}}}}}} : Vars()}, Equal.cong(Vars(), Bool, l => Is.nil(l), Nil{}, Z(28n), f))
    case Con{+x, +rest} +f +e_pc +e_fp +e_alt +e_sp +e_two +e_acc:
      +r = Equal.cong(Vars(), Vars(), l => Rest(l), Con{0, Gt.Shape(rest)}, Z(28n), f)
      Equal.cong(Vars(), Vars(), l => Con{0, l}, Ts.Only(rest, [False{}, True{}, False{}, True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]), Con{0, Con{pc, Con{0, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Z(19n)}}}}}}}}, from1(rest, pc, fp, alt, sp, acc, two, r, e_pc, e_fp, e_alt, e_sp, e_two, e_acc))

def Two.is(+vs: Vars(), +two: U32) -> Data:
  S.Vars.has(vs, Ma.Two(), two)

# what a turn reads of the variables, when the machine is at d
def Seen(d: S.Cpu, two: U32) -> Vars():
  match d:
    case S.Cpu{pc, fp, alt, sp, acc}:
      [0, 0, pc, 0, fp, alt, sp, two, acc, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def seen(+vs: Vars(), d: S.Cpu, +two: U32, +full: Gt.Full(vs), c: S.Vars.cpu(vs, d), +t: Two.is(vs, two)) -> {Ts.Only(vs, Ts.Kept()) == Seen(d, two) : Vars()}:
  match d c:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+a, Tuple{+b, Tuple{+e, Tuple{+f, +g}}}}:
      from0(vs, pc, fp, alt, sp, acc, two, full, a, b, e, f, t, g)

def agree(+vs: Vars(), +us: Vars(), +d: S.Cpu, +two: U32, +fv: Gt.Full(vs), +fu: Gt.Full(us), a: S.Vars.cpu(vs, d), b: S.Vars.cpu(us, d), +tv: Two.is(vs, two), +tu: Two.is(us, two)) -> {Ts.Only(vs, Ts.Kept()) == Ts.Only(us, Ts.Kept()) : Vars()}:
  Equal.trans(Vars(), Ts.Only(vs, Ts.Kept()), Seen(d, two), Ts.Only(us, Ts.Kept()), seen(vs, d, two, fv, a, tv), Equal.sym(Vars(), Ts.Only(us, Ts.Kept()), Seen(d, two), seen(us, d, two, fu, b, tu)))

# and back: the same values give the same place
def same.at(+vs: Vars(), +us: Vars(), +i: U32, +x: U32, +q: {Ts.Only(vs, Ts.Kept()) == Ts.Only(us, Ts.Kept()) : Vars()}, +h: Ts.Yes(Ts.Mask.has(Ts.Kept(), i, 0)), a: S.Vars.has(vs, i, x)) -> S.Vars.has(us, i, x):
  K.trans3(Maybe<&2, U32>, Me.At(U32, us, i, 0), Me.At(U32, Ts.Only(us, Ts.Kept()), i, 0), Me.At(U32, vs, i, 0), Some{x}, Equal.sym(Maybe<&2, U32>, Me.At(U32, Ts.Only(us, Ts.Kept()), i, 0), Me.At(U32, us, i, 0), Ts.at(us, Ts.Kept(), i, 0, h)),
    (%q : {Me.At(U32, _, i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}; Ts.at(vs, Ts.Kept(), i, 0, h)), a)

def same.cpu(+vs: Vars(), +us: Vars(), d: S.Cpu, +q: {Ts.Only(vs, Ts.Kept()) == Ts.Only(us, Ts.Kept()) : Vars()}, c: S.Vars.cpu(vs, d)) -> S.Vars.cpu(us, d):
  match d c:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{a, Tuple{b, Tuple{e, Tuple{f, g}}}}:
      (same.at(vs, us, Ma.Pc(), pc, q, {==}, a), (same.at(vs, us, Ma.Fp(), fp, q, {==}, b), (same.at(vs, us, Ma.Alt(), alt, q, {==}, e), (same.at(vs, us, Ma.Sp(), sp, q, {==}, f), same.at(vs, us, Ma.Acc(), acc, q, {==}, g)))))

# One turn
# --------

def Turns.to(+us: Vars(), +w: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers) -> Data:
  Gt.Runs(Ma.Turn(), 0, 0, us, w, ws, u)

def any.of(+us: Vars(), +w: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, +d2: S.Cpu, +c: S.Vars.cpu(ws, d2), h: Ts.Same(Ts.Kept(), R.Run(Ma.Turn(), 0, 0, us, w), Me.St{ws, u})) -> Hp.Ex(Vars(), xs => Gc.And(Turns.to(us, w, xs, u), S.Vars.cpu(xs, d2))):
  (+xs, h1) = h
  (r, h2) = h1
  (+q, _) = h2
  (xs, (r, same.cpu(ws, xs, d2, q, c)))

# LEMMA
def any(+vs: Vars(), +us: Vars(), +w: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, +d: S.Cpu, +d2: S.Cpu, +two: U32, +fv: Gt.Full(vs), +fu: Gt.Full(us), a: S.Vars.cpu(vs, d), b: S.Vars.cpu(us, d), +tv: Two.is(vs, two), +tu: Two.is(us, two),
  +run: Turns.to(vs, w, ws, u), +c: S.Vars.cpu(ws, d2)) -> Hp.Ex(Vars(), xs => Gc.And(Turns.to(us, w, xs, u), S.Vars.cpu(xs, d2))):
  any.of(us, w, ws, u, d2, c, Ts.turn(vs, us, w, Me.St{ws, u}, agree(vs, us, d, two, fv, fu, a, b, tv, tu), fv, fu, run))

# Two is never set
# ----------------

def two.turn(+vs: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, +two: U32, +t: Two.is(vs, two), +run: Turns.to(vs, v, ws, u)) -> Two.is(ws, two):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, Ma.Two(), 0), Me.At(U32, vs, Ma.Two(), 0), Some{two}, Ts.stays(Ma.Turn(), 0, 0, Ma.Two(), vs, v, Me.St{ws, u}, {==}, run), t)

def Less(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def full.len(ws: Vars(), vs: Vars(), +e: {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}) -> {Gt.Shape(ws) == Gt.Shape(vs) : Vars()}:
  match ws vs e:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{y, r} e:
      K.ff({Gt.Shape(Nil{}) == Gt.Shape(Con{y, r}) : Vars()}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 0n), 1n+List.length(&2, U32, r), 0n, Equal.sym(Nat, 0n, 1n+List.length(&2, U32, r), e)))
    case Con{x, r} Nil{} e:
      K.ff({Gt.Shape(Con{x, r}) == Gt.Shape(Nil{}) : Vars()}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 0n), 1n+List.length(&2, U32, r), 0n, e))
    case Con{_, +r} Con{_, +s} e:
      Equal.cong(Vars(), Vars(), l => Con{0, l}, Gt.Shape(r), Gt.Shape(s), full.len(r, s, Equal.cong(Nat, Nat, n => Less(n), 1n+List.length(&2, U32, r), 1n+List.length(&2, U32, s), e)))

def two.back(+ws: Vars(), +ys: Vars(), +u: Mm.Buffers, +two: U32, +e: Two.is(List.append(&2, U32, ws, ys), two), s: Sigma<&2, &2, U32, x => {Me.At(U32, ws, Ma.Two(), 0) == Some{x} : Maybe<&2, U32>}>) -> Two.is(ws, two):
  (+x, +a) = s
  %K.some.inj(U32, x, two, Equal.trans(Maybe<&2, U32>, Some{x}, Me.At(U32, List.append(&2, U32, ws, ys), Ma.Two(), 0), Some{two}, Equal.sym(Maybe<&2, U32>, Me.At(U32, List.append(&2, U32, ws, ys), Ma.Two(), 0), Some{x}, Gt.wide.exp(Ma.V(Ma.Two()), ws, ys, u, x, a)), e)) : Two.is(ws, _)
  a

def two.bulk(+vs: Vars(), +xs: Vars(), +v: Mm.Buffers, +ws: Vars(), +ys: Vars(), +u: Mm.Buffers, +two: U32, +t: Two.is(vs, two), +fw: Gt.Full(ws), +run: Gt.Runs(G.Group.turn(), 0, 0, List.append(&2, U32, vs, xs), v, List.append(&2, U32, ws, ys), u)) -> Two.is(ws, two):
  two.back(ws, ys, u, two, Equal.trans(Maybe<&2, U32>, Me.At(U32, List.append(&2, U32, ws, ys), Ma.Two(), 0), Me.At(U32, List.append(&2, U32, vs, xs), Ma.Two(), 0), Some{two},
    Ts.stays(G.Group.turn(), 0, 0, Ma.Two(), List.append(&2, U32, vs, xs), v, Me.St{List.append(&2, U32, ws, ys), u}, {==}, run), Gt.wide.exp(Ma.V(Ma.Two()), vs, xs, v, two, t)),
    Ts.some(ws, Ma.Two(), 0, (%Equal.sym(Vars(), Gt.Shape(ws), Gt.First(), fw) : Ts.Yes(Gt.Has(_, Ma.Two(), 0)); {==})))

# The walk
# --------

# from any variables that have the machine at d, one more turn goes to d2 and w2 and pushes the forks gs
def More(+two: U32, +d: S.Cpu, +w: Mm.Buffers, +d2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs()) -> Type:
  @+us: Vars() -> Gt.Full(us) -> S.Vars.cpu(us, d) -> Two.is(us, two) -> Hp.Ex(Vars(), ws => Gc.And(Turns.to(us, w, ws, w2), Gc.And(S.Vars.cpu(ws, d2), {N.Turn.half(ws, w2) == gs : N.Halfs()})))

def app.nil(gs: N.Halfs()) -> {gs == List.append(&2, N.Half, gs, Nil{}) : N.Halfs()}:
  match gs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(N.Halfs(), N.Halfs(), l => Con{x, l}, r, List.append(&2, N.Half, r, Nil{}), app.nil(r))

def app.app(a: N.Halfs(), +b: N.Halfs(), +c: N.Halfs()) -> {List.append(&2, N.Half, List.append(&2, N.Half, a, b), c) == List.append(&2, N.Half, a, List.append(&2, N.Half, b, c)) : N.Halfs()}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(N.Halfs(), N.Halfs(), l => Con{x, l}, List.append(&2, N.Half, List.append(&2, N.Half, r, b), c), List.append(&2, N.Half, r, List.append(&2, N.Half, b, c)), app.app(r, b, c))

def last(+tw: Nat, +vs: Vars(), +v: Mm.Buffers, +q: S.Control.is(v, 0, 0), +d2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs(), h: Hp.Ex(Vars(), ws => Gc.And(Turns.to(vs, v, ws, w2), Gc.And(S.Vars.cpu(ws, d2), {N.Turn.half(ws, w2) == gs : N.Halfs()})))) -> N.Walk.go(1n, tw, vs, v, d2, w2, gs):
  (+ws, h1) = h
  (r, h2) = h1
  (c, +e) = h2
  Inl{(ws, (w2, (Nil{}, ((q, r), (Equal.trans(N.Halfs(), gs, N.Turn.half(ws, w2), List.append(&2, N.Half, N.Turn.half(ws, w2), Nil{}), Equal.sym(N.Halfs(), N.Turn.half(ws, w2), gs, e), app.nil(N.Turn.half(ws, w2))), ({==}, ({==}, c)))))))}

def full.bulk(+tw: Nat, +vs: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, +full: Gt.Full(vs), b: N.Bulk(tw, vs, v, ws, u)) -> Gt.Full(ws):
  match b:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}:
      Equal.trans(Vars(), Gt.Shape(ws), Gt.Shape(vs), Gt.First(), full.len(ws, vs, e), full)

def two.marked(+tw: Nat, +vs: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, +two: U32, +t: Two.is(vs, two), +fw: Gt.Full(ws), b: N.Bulk(tw, vs, v, ws, u)) -> Two.is(ws, two):
  match b:
    case Tuple{+xs, Tuple{+ys, Tuple{_, Tuple{_, Tuple{_, r}}}}}:
      two.bulk(vs, xs, v, ws, ys, u, two, t, fw, r)

# LEMMA
def more(j: Nat, +tw: Nat, +two: U32, +vs: Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs(), +full: Gt.Full(vs), +t: Two.is(vs, two), +q: S.Control.is(w, 0, 0), h: N.Walk.go(j, tw, vs, v, d, w, hs), f: More(two, d, w, d2, w2, gs)) ->
  N.Walk.go(1n+j, tw, vs, v, d2, w2, List.append(&2, N.Half, hs, gs)):
  match j h:
    case 0n Tuple{+e, Tuple{+e2, c}}:
      %Equal.sym(N.Halfs(), hs, Nil{}, e) : N.Walk.go(1n, tw, vs, v, d2, w2, List.append(&2, N.Half, _, gs))
      %e2 : N.Walk.go(1n, tw, vs, _, d2, w2, gs)
      last(tw, vs, w, q, d2, w2, gs, f(vs)(full)(c)(t))
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{+ps, Tuple{Tuple{o, +r}, Tuple{+e, rest}}}}}}:
      Inl{(ws, (u, (List.append(&2, N.Half, ps, gs), ((o, r), ((%Equal.sym(N.Halfs(), hs, List.append(&2, N.Half, N.Turn.half(ws, u), ps), e) : {List.append(&2, N.Half, _, gs) == List.append(&2, N.Half, N.Turn.half(ws, u), List.append(&2, N.Half, ps, gs)) : N.Halfs()}; app.app(N.Turn.half(ws, u), ps, gs)),
        more(k, tw, two, ws, u, d, w, ps, d2, w2, gs, Gt.turn.full(vs, v, ws, u, full, r), two.turn(vs, v, ws, u, two, t, r), q, rest, f))))))}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{+b, rest}}}}}:
      +fw = full.bulk(tw, vs, v, ws, u, full, b)
      Inr{Inl{(ws, (u, (b, more(k, tw, two, ws, u, d, w, hs, d2, w2, gs, fw, two.marked(tw, vs, v, ws, u, two, t, fw, b), q, rest, f))))}}
    case 1n+(+k) Inr{Inr{Tuple{+u, Tuple{b, rest}}}}:
      Inr{Inr{(u, (b, more(k, tw, two, vs, u, d, w, hs, d2, w2, gs, full, t, q, rest, f)))}}

# any one step
def Step(+tw: Nat, +two: U32, +d: S.Cpu, +w: Mm.Buffers, +d2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs()) -> Type:
  @+us: Vars() -> Gt.Full(us) -> S.Vars.cpu(us, d) -> Two.is(us, two) -> N.Walk.go(1n, tw, us, w, d2, w2, gs)

# LEMMA: the same for any one step
def step(j: Nat, +tw: Nat, +two: U32, +vs: Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs(), +full: Gt.Full(vs), +t: Two.is(vs, two), h: N.Walk.go(j, tw, vs, v, d, w, hs), f: Step(tw, two, d, w, d2, w2, gs)) ->
  N.Walk.go(1n+j, tw, vs, v, d2, w2, List.append(&2, N.Half, hs, gs)):
  match j h:
    case 0n Tuple{+e, Tuple{+e2, c}}:
      %Equal.sym(N.Halfs(), hs, Nil{}, e) : N.Walk.go(1n, tw, vs, v, d2, w2, List.append(&2, N.Half, _, gs))
      %e2 : N.Walk.go(1n, tw, vs, _, d2, w2, gs)
      f(vs)(full)(c)(t)
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{+ps, Tuple{Tuple{+q0, +r}, Tuple{+e, rest}}}}}}:
      Inl{(ws, (u, (List.append(&2, N.Half, ps, gs), ((q0, r), ((%Equal.sym(N.Halfs(), hs, List.append(&2, N.Half, N.Turn.half(ws, u), ps), e) : {List.append(&2, N.Half, _, gs) == List.append(&2, N.Half, N.Turn.half(ws, u), List.append(&2, N.Half, ps, gs)) : N.Halfs()}; app.app(N.Turn.half(ws, u), ps, gs)),
        step(k, tw, two, ws, u, d, w, ps, d2, w2, gs, Gt.turn.full(vs, v, ws, u, full, r), two.turn(vs, v, ws, u, two, t, r), rest, f))))))}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{+b, rest}}}}}:
      +fw = full.bulk(tw, vs, v, ws, u, full, b)
      Inr{Inl{(ws, (u, (b, step(k, tw, two, ws, u, d, w, hs, d2, w2, gs, fw, two.marked(tw, vs, v, ws, u, two, t, fw, b), rest, f))))}}
    case 1n+(+k) Inr{Inr{Tuple{+u, Tuple{b, rest}}}}:
      Inr{Inr{(u, (b, step(k, tw, two, vs, u, d, w, hs, d2, w2, gs, full, t, rest, f)))}}
