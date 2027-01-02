# Select: the same code
# =====================
#
# code, block: the tests that Select does on the code of an array function say yes for the same
# code only.

import Base
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Sl
import ../../Recode/impl.bend as Rc
import ../../Recode/proofs/eq.bend as Rq
import ../../../Shared/proofs/u32.bend as U32
import ../../Native/proofs/same.bend as Sam

def nat(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n++q:
      K.ff({0n == 1n+q : Nat}, h)
    case 1n++p 0n:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n++p 1n++q:
      Equal.cong(Nat, Nat, k => 1n+k, p, q, nat(p, q, h))

def atom(a: Fl.Atom, b: Fl.Atom, +h: {Sl.Atom.same(a, b) == True{} : Bool}) -> {a == b : Fl.Atom}:
  match a b:
    case Fl.Atom.loc{+i1} Fl.Atom.loc{+i2}:
      %nat(i1, i2, h) : {a == Fl.Atom.loc{_} : Fl.Atom}
      {==}
    case Fl.Atom.loc{_} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{_} Fl.Atom.loc{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.lab{_}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.rfl{}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.opq{}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.tup{_, _, _}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.lab{_}}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.rfl{}}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.opq{}}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.ctor{_, _}}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nat{_}}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.u32{_}}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.word{_, _}}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.odd{_}}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.fun{_, _}}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.exp{_, _}}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.lab{_}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.rfl{}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.opq{}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.tup{_, _, _}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.lab{_}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.rfl{}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.opq{}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.ctor{_, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nat{_}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.u32{_}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.word{_, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.odd{_}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.fun{_, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.exp{_, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.nil{}}}:
      %Np.same.eq(k1, k2, h) : {a == Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} : Fl.Atom}
      {==}
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.con{_, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.nat{_}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.u32{_}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.word{_, _}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.odd{_}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.fun{_, _}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.exp{_, _}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.nil{}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.con{_, _}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.con{_, _}}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.lab{_}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.rfl{}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.opq{}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.tup{_, _, _}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.lab{_}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.rfl{}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.opq{}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.ctor{_, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nat{_}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.u32{_}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.word{_, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.odd{_}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.fun{_, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.exp{_, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.con{_, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.nat{+n2}}:
      %nat(n1, n2, h) : {a == Fl.Atom.imm{Fl.Val.nat{_}} : Fl.Atom}
      {==}
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.u32{_}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.word{_, _}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.odd{_}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.fun{_, _}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.exp{_, _}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.nil{}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}} Fl.Atom.imm{Fl.Val.con{_, _}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.lab{_}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.rfl{}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.opq{}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.tup{_, _, _}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.lab{_}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.rfl{}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.opq{}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.ctor{_, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nat{_}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.u32{_}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.word{_, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.odd{_}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.fun{_, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.exp{_, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.con{_, _}}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.nat{_}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.u32{+x2}}:
      %U32.u32.eq(x1, x2, h) : {a == Fl.Atom.imm{Fl.Val.u32{_}} : Fl.Atom}
      {==}
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.word{_, _}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.odd{_}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.fun{_, _}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.exp{_, _}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.nil{}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{_}} Fl.Atom.imm{Fl.Val.con{_, _}}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.word{_, _}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.odd{_}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.fun{_, _}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.exp{_, _}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nil{}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.con{_, _}} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)

def atoms(a: List<&2, Fl.Atom>, b: List<&2, Fl.Atom>, +h: {Sl.Atoms.same(a, b) == True{} : Bool}) -> {a == b : List<&2, Fl.Atom>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({a == b : List<&2, Fl.Atom>}, h)
    case Con{_, _} Nil{}:
      K.ff({a == b : List<&2, Fl.Atom>}, h)
    case Con{+x, +r} Con{+y, +s}:
      %atom(x, y, K.and.l(Sl.Atom.same(x, y), Sl.Atoms.same(r, s), h)) : {a == Con{_, s} : List<&2, Fl.Atom>}
      %atoms(r, s, K.and.r(Sl.Atom.same(x, y), Sl.Atoms.same(r, s), h)) : {a == Con{x, _} : List<&2, Fl.Atom>}
      {==}

def op(a: Fl.Op, b: Fl.Op, +h: {Sl.Op.same(a, b) == True{} : Bool}) -> {a == b : Fl.Op}:
  match a b:
    case Fl.Op.tup{_, _, _} +q:
      K.ff({a == q : Fl.Op}, h)
    case Fl.Op.whole{_} +q:
      K.ff({a == q : Fl.Op}, h)
    case Fl.Op.con{_, _} +q:
      K.ff({a == q : Fl.Op}, h)
    case Fl.Op.ctor{_, _} Fl.Op.tup{_, _, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.ctor{_, _} Fl.Op.con{_, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.ctor{_, _} Fl.Op.whole{_}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.ctor{+k1, +as1} Fl.Op.ctor{+k2, +as2}:
      %Np.same.eq(k1, k2, K.and.l(Nm.Name.same(k1, k2), Sl.Atoms.same(as1, as2), h)) : {a == Fl.Op.ctor{_, as2} : Fl.Op}
      %atoms(as1, as2, K.and.r(Nm.Name.same(k1, k2), Sl.Atoms.same(as1, as2), h)) : {a == Fl.Op.ctor{k1, _} : Fl.Op}
      {==}
    case Fl.Op.ctor{_, _} Fl.Op.fun{_, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.ctor{_, _} Fl.Op.exp{_, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.ctor{_, _} Fl.Op.prim{_, _, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.ctor{_, _} Fl.Op.pick{_, _, _, _, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.fun{_, _} +q:
      K.ff({a == q : Fl.Op}, h)
    case Fl.Op.exp{_, _} +q:
      K.ff({a == q : Fl.Op}, h)
    case Fl.Op.prim{_, _, _} Fl.Op.tup{_, _, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.prim{_, _, _} Fl.Op.con{_, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.prim{_, _, _} Fl.Op.whole{_}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.prim{_, _, _} Fl.Op.ctor{_, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.prim{_, _, _} Fl.Op.fun{_, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.prim{_, _, _} Fl.Op.exp{_, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.prim{+p1, +a1, +b1} Fl.Op.prim{+p2, +a2, +b2}:
      %Rq.prim.eq(p1, p2, K.and.l(Rc.Prim.same(p1, p2), Sl.Atom.same(a1, a2) && Sl.Atom.same(b1, b2), h)) : {a == Fl.Op.prim{_, a2, b2} : Fl.Op}
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2), K.and.r(Rc.Prim.same(p1, p2), Sl.Atom.same(a1, a2) && Sl.Atom.same(b1, b2), h))) : {a == Fl.Op.prim{p1, _, b2} : Fl.Op}
      %atom(b1, b2, K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2), K.and.r(Rc.Prim.same(p1, p2), Sl.Atom.same(a1, a2) && Sl.Atom.same(b1, b2), h))) : {a == Fl.Op.prim{p1, a1, _} : Fl.Op}
      {==}
    case Fl.Op.prim{_, _, _} Fl.Op.pick{_, _, _, _, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.tup{_, _, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.con{_, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.whole{_}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.ctor{_, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.fun{_, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.exp{_, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.pick{_, _, _, _, _} Fl.Op.prim{_, _, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.pick{Nt.Rel.eq{}, _, _, _, _} Fl.Op.pick{Nt.Rel.eq{}, _, _, _, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.pick{Nt.Rel.eq{}, _, _, _, _} Fl.Op.pick{Nt.Rel.lt{}, _, _, _, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.pick{Nt.Rel.eq{}, _, _, _, _} Fl.Op.pick{Nt.Rel.bit{}, _, _, _, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.pick{Nt.Rel.lt{}, _, _, _, _} Fl.Op.pick{Nt.Rel.eq{}, _, _, _, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.pick{Nt.Rel.lt{}, +a1, +b1, +x1, +y1} Fl.Op.pick{Nt.Rel.lt{}, +a2, +b2, +x2, +y2}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2)), h)) : {a == Fl.Op.pick{Nt.Rel.lt{}, _, b2, x2, y2} : Fl.Op}
      %atom(b1, b2, K.and.l(Sl.Atom.same(b1, b2), Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2)), h))) : {a == Fl.Op.pick{Nt.Rel.lt{}, a1, _, x2, y2} : Fl.Op}
      %atom(x1, x2, K.and.l(Sl.Atom.same(x1, x2), Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(b1, b2), Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2)), h)))) : {a == Fl.Op.pick{Nt.Rel.lt{}, a1, b1, _, y2} : Fl.Op}
      %atom(y1, y2, K.and.r(Sl.Atom.same(x1, x2), Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(b1, b2), Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2)), h)))) : {a == Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, _} : Fl.Op}
      {==}
    case Fl.Op.pick{Nt.Rel.lt{}, _, _, _, _} Fl.Op.pick{Nt.Rel.bit{}, _, _, _, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.pick{Nt.Rel.bit{}, _, _, _, _} Fl.Op.pick{Nt.Rel.eq{}, _, _, _, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.pick{Nt.Rel.bit{}, _, _, _, _} Fl.Op.pick{Nt.Rel.lt{}, _, _, _, _}:
      K.ff({a == b : Fl.Op}, h)
    case Fl.Op.pick{Nt.Rel.bit{}, _, _, _, _} Fl.Op.pick{Nt.Rel.bit{}, _, _, _, _}:
      K.ff({a == b : Fl.Op}, h)

def code(a: Fl.Code, b: Fl.Code, +h: {Sl.Code.same(a, b) == True{} : Bool}) -> {a == b : Fl.Code}:
  match a b:
    case Fl.Code.op{+o1, +c1} Fl.Code.op{+o2, +c2}:
      %op(o1, o2, K.and.l(Sl.Op.same(o1, o2), Sl.Code.same(c1, c2), h)) : {a == Fl.Code.op{_, c2} : Fl.Code}
      %code(c1, c2, K.and.r(Sl.Op.same(o1, o2), Sl.Code.same(c1, c2), h)) : {a == Fl.Code.op{o1, _} : Fl.Code}
      {==}
    case Fl.Code.op{_, _} Fl.Code.push{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.open{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.split{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.unpair{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.pair{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.data{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.rfl{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.mat{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.norm{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.arm{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.more{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.num{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.test{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.ret{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.eval{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.app{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.apply{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.jump{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.min{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.stuck{}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.op{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.push{+f2, +as2, +c2}:
      %Sam.fn.eq(f1, f2, K.and.l(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2) && Sl.Code.same(c1, c2), h)) : {a == Fl.Code.push{_, as2, c2} : Fl.Code}
      %atoms(as1, as2, K.and.l(Sl.Atoms.same(as1, as2), Sl.Code.same(c1, c2), K.and.r(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2) && Sl.Code.same(c1, c2), h))) : {a == Fl.Code.push{f1, _, c2} : Fl.Code}
      %code(c1, c2, K.and.r(Sl.Atoms.same(as1, as2), Sl.Code.same(c1, c2), K.and.r(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2) && Sl.Code.same(c1, c2), h))) : {a == Fl.Code.push{f1, as1, _} : Fl.Code}
      {==}
    case Fl.Code.push{_, _, _} Fl.Code.open{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.split{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.unpair{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.pair{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.data{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.rfl{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.mat{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.norm{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.arm{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.more{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.num{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.test{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.ret{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.eval{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.app{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.apply{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.jump{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.min{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.stuck{}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.open{_, _} +q:
      K.ff({a == q : Fl.Code}, h)
    case Fl.Code.split{_, _, _} +q:
      K.ff({a == q : Fl.Code}, h)
    case Fl.Code.unpair{_, _} +q:
      K.ff({a == q : Fl.Code}, h)
    case Fl.Code.pair{_, _, _} +q:
      K.ff({a == q : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.op{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.push{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.open{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.split{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.unpair{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.pair{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.data{+a2, +c2}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Code.same(c1, c2), h)) : {a == Fl.Code.data{_, c2} : Fl.Code}
      %code(c1, c2, K.and.r(Sl.Atom.same(a1, a2), Sl.Code.same(c1, c2), h)) : {a == Fl.Code.data{a1, _} : Fl.Code}
      {==}
    case Fl.Code.data{_, _} Fl.Code.rfl{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.mat{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.norm{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.arm{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.more{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.num{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.test{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.ret{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.eval{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.app{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.apply{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.jump{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.min{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.stuck{}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.rfl{_, _} +q:
      K.ff({a == q : Fl.Code}, h)
    case Fl.Code.mat{_, _, _, _} +q:
      K.ff({a == q : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.op{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.push{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.open{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.split{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.unpair{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.pair{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.data{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.rfl{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.mat{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.norm{+a2, +c2}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Code.same(c1, c2), h)) : {a == Fl.Code.norm{_, c2} : Fl.Code}
      %code(c1, c2, K.and.r(Sl.Atom.same(a1, a2), Sl.Code.same(c1, c2), h)) : {a == Fl.Code.norm{a1, _} : Fl.Code}
      {==}
    case Fl.Code.norm{_, _} Fl.Code.arm{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.more{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.num{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.test{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.ret{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.eval{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.app{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.apply{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.jump{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.min{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.stuck{}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.op{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.push{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.open{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.split{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.unpair{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.pair{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.data{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.rfl{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.mat{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.norm{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.arm{+a2, +k2, +n2, +h2, +o2, +m2}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h)) : {a == Fl.Code.arm{_, k2, n2, h2, o2, m2} : Fl.Code}
      %Np.same.eq(k1, k2, K.and.l(Nm.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h))) : {a == Fl.Code.arm{a1, _, n2, h2, o2, m2} : Fl.Code}
      %nat(n1, n2, K.and.l(Nat.is_eq(n1, n2), Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)), K.and.r(Nm.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h)))) : {a == Fl.Code.arm{a1, k1, _, h2, o2, m2} : Fl.Code}
      %code(h1, h2, K.and.l(Sl.Code.same(h1, h2), Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2), K.and.r(Nat.is_eq(n1, n2), Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)), K.and.r(Nm.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h))))) : {a == Fl.Code.arm{a1, k1, n1, _, o2, m2} : Fl.Code}
      %code(o1, o2, K.and.l(Sl.Code.same(o1, o2), Sl.Code.same(m1, m2), K.and.r(Sl.Code.same(h1, h2), Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2), K.and.r(Nat.is_eq(n1, n2), Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)), K.and.r(Nm.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h)))))) : {a == Fl.Code.arm{a1, k1, n1, h1, _, m2} : Fl.Code}
      %code(m1, m2, K.and.r(Sl.Code.same(o1, o2), Sl.Code.same(m1, m2), K.and.r(Sl.Code.same(h1, h2), Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2), K.and.r(Nat.is_eq(n1, n2), Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)), K.and.r(Nm.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h)))))) : {a == Fl.Code.arm{a1, k1, n1, h1, o1, _} : Fl.Code}
      {==}
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.more{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.num{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.test{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.ret{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.eval{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.app{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.apply{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.jump{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.min{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.stuck{}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.more{_, _, _} +q:
      K.ff({a == q : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.op{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.push{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.open{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.split{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.unpair{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.pair{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.data{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.rfl{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.mat{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.norm{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.arm{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.more{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.nat{}, _, _, _} Fl.Code.num{Nt.Num.nat{}, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.nat{}, _, _, _} Fl.Code.num{Nt.Num.u32{}, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.nat{}, _, _, _} Fl.Code.num{Nt.Num.word{_}, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.u32{}, _, _, _} Fl.Code.num{Nt.Num.nat{}, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.u32{}, +a1, +h1, +m1} Fl.Code.num{Nt.Num.u32{}, +a2, +h2, +m2}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), h)) : {a == Fl.Code.num{Nt.Num.u32{}, _, h2, m2} : Fl.Code}
      %code(h1, h2, K.and.l(Sl.Code.same(h1, h2), Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), h))) : {a == Fl.Code.num{Nt.Num.u32{}, a1, _, m2} : Fl.Code}
      %code(m1, m2, K.and.r(Sl.Code.same(h1, h2), Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), h))) : {a == Fl.Code.num{Nt.Num.u32{}, a1, h1, _} : Fl.Code}
      {==}
    case Fl.Code.num{Nt.Num.u32{}, _, _, _} Fl.Code.num{Nt.Num.word{_}, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.word{_}, _, _, _} Fl.Code.num{Nt.Num.nat{}, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.word{_}, _, _, _} Fl.Code.num{Nt.Num.u32{}, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.word{_}, _, _, _} Fl.Code.num{Nt.Num.word{_}, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.test{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.ret{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.eval{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.app{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.apply{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.jump{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.min{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.stuck{}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.op{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.push{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.open{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.split{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.unpair{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.pair{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.data{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.rfl{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.mat{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.norm{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.arm{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.more{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.num{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.eq{}, +a1, +b1, +h1, +m1} Fl.Code.test{Nt.Rel.eq{}, +a2, +b2, +h2, +m2}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2)), h)) : {a == Fl.Code.test{Nt.Rel.eq{}, _, b2, h2, m2} : Fl.Code}
      %atom(b1, b2, K.and.l(Sl.Atom.same(b1, b2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2)), h))) : {a == Fl.Code.test{Nt.Rel.eq{}, a1, _, h2, m2} : Fl.Code}
      %code(h1, h2, K.and.l(Sl.Code.same(h1, h2), Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(b1, b2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2)), h)))) : {a == Fl.Code.test{Nt.Rel.eq{}, a1, b1, _, m2} : Fl.Code}
      %code(m1, m2, K.and.r(Sl.Code.same(h1, h2), Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(b1, b2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2)), h)))) : {a == Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, _} : Fl.Code}
      {==}
    case Fl.Code.test{Nt.Rel.eq{}, _, _, _, _} Fl.Code.test{Nt.Rel.lt{}, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.eq{}, _, _, _, _} Fl.Code.test{Nt.Rel.bit{}, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.lt{}, _, _, _, _} Fl.Code.test{Nt.Rel.eq{}, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.lt{}, _, _, _, _} Fl.Code.test{Nt.Rel.lt{}, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.lt{}, _, _, _, _} Fl.Code.test{Nt.Rel.bit{}, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.bit{}, _, _, _, _} Fl.Code.test{Nt.Rel.eq{}, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.bit{}, _, _, _, _} Fl.Code.test{Nt.Rel.lt{}, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.bit{}, _, _, _, _} Fl.Code.test{Nt.Rel.bit{}, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.ret{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.eval{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.app{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.apply{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.jump{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.min{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.stuck{}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.op{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.push{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.open{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.split{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.unpair{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.pair{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.data{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.rfl{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.mat{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.norm{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.arm{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.more{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.num{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.test{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.ret{+a2}:
      %atom(a1, a2, h) : {a == Fl.Code.ret{_} : Fl.Code}
      {==}
    case Fl.Code.ret{_} Fl.Code.eval{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.app{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.apply{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.jump{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.min{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.stuck{}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.eval{_} +q:
      K.ff({a == q : Fl.Code}, h)
    case Fl.Code.app{_, _, _} +q:
      K.ff({a == q : Fl.Code}, h)
    case Fl.Code.apply{_, _, _} +q:
      K.ff({a == q : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.op{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.push{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.open{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.split{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.unpair{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.pair{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.data{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.rfl{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.mat{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.norm{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.arm{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.more{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.num{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.test{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.ret{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.eval{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.app{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.apply{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.jump{+f2, +as2}:
      %Sam.fn.eq(f1, f2, K.and.l(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2), h)) : {a == Fl.Code.jump{_, as2} : Fl.Code}
      %atoms(as1, as2, K.and.r(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2), h)) : {a == Fl.Code.jump{f1, _} : Fl.Code}
      {==}
    case Fl.Code.jump{_, _} Fl.Code.min{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.stuck{}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.min{_, _} +q:
      K.ff({a == q : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.op{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.push{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.open{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.split{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.unpair{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.pair{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.data{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.rfl{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.mat{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.norm{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.arm{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.more{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.num{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.test{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.ret{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.eval{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.app{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.apply{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.jump{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.min{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.stuck{}:
      {==}
    case Fl.Code.op{_, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.op{_, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.push{_, _, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.open{_, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.open{_, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.open{_, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.split{_, _, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.split{_, _, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.split{_, _, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.unpair{_, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.unpair{_, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.unpair{_, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.pair{_, _, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.pair{_, _, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.pair{_, _, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.data{_, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.rfl{_, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.rfl{_, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.rfl{_, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.mat{_, _, _, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.mat{_, _, _, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.mat{_, _, _, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.norm{_, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.arm{_, _, _, _, _, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.more{_, _, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.more{_, _, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.more{_, _, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.num{_, _, _, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.test{_, _, _, _, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.op{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.push{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.open{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.split{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.unpair{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.pair{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.data{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.rfl{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.mat{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.norm{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.arm{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.more{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.num{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.test{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.ret{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.eval{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.app{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.apply{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.jump{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.min{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.len{_, _, _} Fl.Code.stuck{}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.op{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.push{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.open{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.split{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.unpair{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.pair{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.data{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.rfl{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.mat{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.norm{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.arm{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.more{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.num{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.test{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.ret{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.eval{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.app{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.apply{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.jump{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.min{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.at{_, _, _, _, _} Fl.Code.stuck{}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.op{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.push{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.open{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.split{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.unpair{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.pair{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.data{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.rfl{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.mat{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.norm{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.arm{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.more{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.num{_, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.test{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.ret{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.eval{_}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.app{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.apply{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.jump{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.min{_, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.put{_, _, _, _, _, _} Fl.Code.stuck{}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.ret{_} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.eval{_} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.eval{_} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.eval{_} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.app{_, _, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.app{_, _, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.app{_, _, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.apply{_, _, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.apply{_, _, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.apply{_, _, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.jump{_, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.min{_, _} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.min{_, _} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.min{_, _} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.len{_, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.at{_, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.put{_, _, _, _, _, _}:
      K.ff({a == b : Fl.Code}, h)
