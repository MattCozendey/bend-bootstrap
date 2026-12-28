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

def Name() -> Data:
  List<&2, Word(8n)>

def atom(a: Fl.Atom, b: Fl.Atom, +h: {Sl.Atom.same(a, b) == True{} : Bool}) -> {a == b : Fl.Atom}:
  match a b:
    case Fl.Atom.loc{+i1} Fl.Atom.loc{+i2}:
      %nat(i1, i2, h) : {Fl.Atom.loc{i1} == Fl.Atom.loc{_} : Fl.Atom}
      {==}
    case Fl.Atom.loc{+i1} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.loc{i1} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{+v1} Fl.Atom.loc{+i2}:
      K.ff({Fl.Atom.imm{v1} == Fl.Atom.loc{i2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.lab{+k1}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.lab{k1}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.rfl{}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.rfl{}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.opq{}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.opq{}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.tup{+q1, +a1, +b1}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.tup{q1, a1, b1}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.lab{+kv1}}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.lab{kv1}}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.rfl{}}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.rfl{}}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.opq{}}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.opq{}}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.tup{+qv1, +av1, +bv1}}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.tup{qv1, av1, bv1}}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.ctor{+kv1, +vsv1}}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.ctor{kv1, vsv1}}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nat{+nv1}}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nat{nv1}}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.u32{+xv1}}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.u32{xv1}}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.word{+nv1, +wv1}}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.word{nv1, wv1}}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.odd{+kv1}}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.odd{kv1}}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.fun{+fv1, +vsv1}}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.fun{fv1, vsv1}}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.exp{+fv1, +vsv1}}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.exp{fv1, vsv1}}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.lab{+k2}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.lab{k2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.rfl{}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.rfl{}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.opq{}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.opq{}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.tup{+q2, +a2, +b2}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.tup{q2, a2, b2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.lab{+kv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.lab{kv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.rfl{}}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.rfl{}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.opq{}}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.opq{}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.tup{+qv2, +av2, +bv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.tup{qv2, av2, bv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.ctor{+kv2, +vsv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.ctor{kv2, vsv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.nat{+nv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.nat{nv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.u32{+xv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.u32{xv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.word{+nv2, +wv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.word{nv2, wv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.odd{+kv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.odd{kv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.fun{+fv2, +vsv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.fun{fv2, vsv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.exp{+fv2, +vsv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.exp{fv2, vsv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.nil{}}}:
      %Np.same.eq(k1, k2, h) : {Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} : Fl.Atom}
      {==}
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.con{+av2, +bv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.con{av2, bv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.nat{+n2}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.nat{n2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.u32{+x2}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.u32{x2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.word{+n2, +w2}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.word{n2, w2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.odd{+k2}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.odd{k2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.fun{+f2, +vs2}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.fun{f2, vs2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.exp{+f2, +vs2}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.exp{f2, vs2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.nil{}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.con{+a2, +b2}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.con{a2, b2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+k1, Fl.Val.con{+av1, +bv1}}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.con{av1, bv1}}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.lab{+k2}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.lab{k2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.rfl{}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.rfl{}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.opq{}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.opq{}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.tup{+q2, +a2, +b2}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.tup{q2, a2, b2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.lab{+kv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.lab{kv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.rfl{}}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.rfl{}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.opq{}}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.opq{}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.tup{+qv2, +av2, +bv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.tup{qv2, av2, bv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.ctor{+kv2, +vsv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.ctor{kv2, vsv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.nat{+nv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.nat{nv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.u32{+xv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.u32{xv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.word{+nv2, +wv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.word{nv2, wv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.odd{+kv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.odd{kv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.fun{+fv2, +vsv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.fun{fv2, vsv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.exp{+fv2, +vsv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.exp{fv2, vsv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.nil{}}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.nil{}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.con{+av2, +bv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.con{av2, bv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.nat{+n2}}:
      %nat(n1, n2, h) : {Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.nat{_}} : Fl.Atom}
      {==}
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.u32{+x2}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.u32{x2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.word{+n2, +w2}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.word{n2, w2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.odd{+k2}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.odd{k2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.fun{+f2, +vs2}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.fun{f2, vs2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.exp{+f2, +vs2}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.exp{f2, vs2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.nil{}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+n1}} Fl.Atom.imm{Fl.Val.con{+a2, +b2}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.con{a2, b2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.lab{+k2}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.lab{k2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.rfl{}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.rfl{}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.opq{}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.opq{}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.tup{+q2, +a2, +b2}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.tup{q2, a2, b2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.lab{+kv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.lab{kv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.rfl{}}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.rfl{}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.opq{}}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.opq{}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.tup{+qv2, +av2, +bv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.tup{qv2, av2, bv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.ctor{+kv2, +vsv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.ctor{kv2, vsv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.nat{+nv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.nat{nv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.u32{+xv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.u32{xv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.word{+nv2, +wv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.word{nv2, wv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.odd{+kv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.odd{kv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.fun{+fv2, +vsv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.fun{fv2, vsv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.exp{+fv2, +vsv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.exp{fv2, vsv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.nil{}}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.nil{}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.ctor{+k2, Fl.Val.con{+av2, +bv2}}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.ctor{k2, Fl.Val.con{av2, bv2}}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.nat{+n2}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.nat{n2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.u32{+x2}}:
      %U32.u32.eq(x1, x2, h) : {Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.u32{_}} : Fl.Atom}
      {==}
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.word{+n2, +w2}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.word{n2, w2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.odd{+k2}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.odd{k2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.fun{+f2, +vs2}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.fun{f2, vs2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.exp{+f2, +vs2}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.exp{f2, vs2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.nil{}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.nil{}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+x1}} Fl.Atom.imm{Fl.Val.con{+a2, +b2}}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.con{a2, b2}} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.word{+n1, +w1}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.word{n1, w1}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.odd{+k1}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.odd{k1}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.fun{+f1, +vs1}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.fun{f1, vs1}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.exp{+f1, +vs1}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.exp{f1, vs1}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nil{}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.nil{}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.con{+a1, +b1}} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.imm{Fl.Val.con{a1, b1}} == Fl.Atom.imm{v2} : Fl.Atom}, h)

def atoms(a: List<&2, Fl.Atom>, b: List<&2, Fl.Atom>, +h: {Sl.Atoms.same(a, b) == True{} : Bool}) -> {a == b : List<&2, Fl.Atom>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +s}:
      K.ff({Nil{} == Con{y, s} : List<&2, Fl.Atom>}, h)
    case Con{+x, +r} Nil{}:
      K.ff({Con{x, r} == Nil{} : List<&2, Fl.Atom>}, h)
    case Con{+x, +r} Con{+y, +s}:
      %atom(x, y, K.and.l(Sl.Atom.same(x, y), Sl.Atoms.same(r, s), h)) : {Con{x, r} == Con{_, s} : List<&2, Fl.Atom>}
      %atoms(r, s, K.and.r(Sl.Atom.same(x, y), Sl.Atoms.same(r, s), h)) : {Con{x, r} == Con{x, _} : List<&2, Fl.Atom>}
      {==}

def prim(a: Nt.Prim, b: Nt.Prim, +h: {Sl.Prim.same(a, b) == True{} : Bool}) -> {a == b : Nt.Prim}:
  match a b:
    case Nt.Prim.nat_add{} +q:
      K.ff({Nt.Prim.nat_add{} == q : Nt.Prim}, h)
    case Nt.Prim.nat_sub{} +q:
      K.ff({Nt.Prim.nat_sub{} == q : Nt.Prim}, h)
    case Nt.Prim.nat_mul{} +q:
      K.ff({Nt.Prim.nat_mul{} == q : Nt.Prim}, h)
    case Nt.Prim.nat_double{} +q:
      K.ff({Nt.Prim.nat_double{} == q : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.nat_add{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.nat_add{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.nat_sub{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.nat_sub{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.nat_mul{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.nat_mul{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.nat_double{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.nat_double{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.nat_pred{}:
      {==}
    case Nt.Prim.nat_pred{} Nt.Prim.nat_div{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.nat_div{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.nat_mod{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.nat_mod{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_add{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_add{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_sub{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_sub{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_mul{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_mul{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_div{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_div{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_mod{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_mod{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_and{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_and{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_or{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_or{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_xor{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_xor{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_not{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_not{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_inc{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_inc{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_shl{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_shl{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_shr{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_shr{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_shln{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_shln{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_shrn{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_shrn{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_to_nat{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_to_nat{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_count{+c0}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_count{c0} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_from_nat{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_from_nat{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_fit{+n2}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_fit{n2} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.word_u32{+n2}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.word_u32{n2} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.word_nat{+n2}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.word_nat{n2} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.u32_word{}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.u32_word{} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.word_tail{+n2}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.word_tail{n2} : Nt.Prim}, h)
    case Nt.Prim.nat_pred{} Nt.Prim.f32{+n2}:
      K.ff({Nt.Prim.nat_pred{} == Nt.Prim.f32{n2} : Nt.Prim}, h)
    case Nt.Prim.nat_div{} +q:
      K.ff({Nt.Prim.nat_div{} == q : Nt.Prim}, h)
    case Nt.Prim.nat_mod{} +q:
      K.ff({Nt.Prim.nat_mod{} == q : Nt.Prim}, h)
    case Nt.Prim.u32_add{} +q:
      K.ff({Nt.Prim.u32_add{} == q : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.nat_add{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.nat_add{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.nat_sub{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.nat_sub{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.nat_mul{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.nat_mul{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.nat_double{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.nat_double{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.nat_pred{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.nat_pred{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.nat_div{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.nat_div{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.nat_mod{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.nat_mod{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_add{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_add{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_sub{}:
      {==}
    case Nt.Prim.u32_sub{} Nt.Prim.u32_mul{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_mul{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_div{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_div{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_mod{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_mod{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_and{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_and{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_or{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_or{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_xor{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_xor{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_not{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_not{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_inc{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_inc{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_shl{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_shl{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_shr{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_shr{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_shln{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_shln{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_shrn{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_shrn{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_to_nat{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_to_nat{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_count{+c0}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_count{c0} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_from_nat{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_from_nat{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_fit{+n2}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_fit{n2} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.word_u32{+n2}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.word_u32{n2} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.word_nat{+n2}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.word_nat{n2} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.u32_word{}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.u32_word{} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.word_tail{+n2}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.word_tail{n2} : Nt.Prim}, h)
    case Nt.Prim.u32_sub{} Nt.Prim.f32{+n2}:
      K.ff({Nt.Prim.u32_sub{} == Nt.Prim.f32{n2} : Nt.Prim}, h)
    case Nt.Prim.u32_mul{} +q:
      K.ff({Nt.Prim.u32_mul{} == q : Nt.Prim}, h)
    case Nt.Prim.u32_div{} +q:
      K.ff({Nt.Prim.u32_div{} == q : Nt.Prim}, h)
    case Nt.Prim.u32_mod{} +q:
      K.ff({Nt.Prim.u32_mod{} == q : Nt.Prim}, h)
    case Nt.Prim.u32_and{} +q:
      K.ff({Nt.Prim.u32_and{} == q : Nt.Prim}, h)
    case Nt.Prim.u32_or{} +q:
      K.ff({Nt.Prim.u32_or{} == q : Nt.Prim}, h)
    case Nt.Prim.u32_xor{} +q:
      K.ff({Nt.Prim.u32_xor{} == q : Nt.Prim}, h)
    case Nt.Prim.u32_not{} +q:
      K.ff({Nt.Prim.u32_not{} == q : Nt.Prim}, h)
    case Nt.Prim.u32_inc{} +q:
      K.ff({Nt.Prim.u32_inc{} == q : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.nat_add{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.nat_add{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.nat_sub{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.nat_sub{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.nat_mul{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.nat_mul{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.nat_double{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.nat_double{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.nat_pred{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.nat_pred{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.nat_div{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.nat_div{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.nat_mod{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.nat_mod{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_add{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_add{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_sub{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_sub{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_mul{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_mul{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_div{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_div{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_mod{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_mod{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_and{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_and{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_or{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_or{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_xor{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_xor{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_not{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_not{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_inc{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_inc{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_shl{}:
      {==}
    case Nt.Prim.u32_shl{} Nt.Prim.u32_shr{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_shr{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_shln{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_shln{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_shrn{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_shrn{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_to_nat{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_to_nat{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_count{+c0}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_count{c0} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_from_nat{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_from_nat{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_fit{+n2}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_fit{n2} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.word_u32{+n2}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.word_u32{n2} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.word_nat{+n2}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.word_nat{n2} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.u32_word{}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.u32_word{} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.word_tail{+n2}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.word_tail{n2} : Nt.Prim}, h)
    case Nt.Prim.u32_shl{} Nt.Prim.f32{+n2}:
      K.ff({Nt.Prim.u32_shl{} == Nt.Prim.f32{n2} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.nat_add{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.nat_add{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.nat_sub{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.nat_sub{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.nat_mul{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.nat_mul{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.nat_double{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.nat_double{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.nat_pred{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.nat_pred{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.nat_div{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.nat_div{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.nat_mod{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.nat_mod{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_add{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_add{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_sub{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_sub{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_mul{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_mul{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_div{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_div{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_mod{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_mod{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_and{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_and{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_or{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_or{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_xor{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_xor{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_not{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_not{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_inc{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_inc{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_shl{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_shl{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_shr{}:
      {==}
    case Nt.Prim.u32_shr{} Nt.Prim.u32_shln{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_shln{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_shrn{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_shrn{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_to_nat{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_to_nat{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_count{+c0}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_count{c0} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_from_nat{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_from_nat{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_fit{+n2}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_fit{n2} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.word_u32{+n2}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.word_u32{n2} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.word_nat{+n2}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.word_nat{n2} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.u32_word{}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.u32_word{} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.word_tail{+n2}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.word_tail{n2} : Nt.Prim}, h)
    case Nt.Prim.u32_shr{} Nt.Prim.f32{+n2}:
      K.ff({Nt.Prim.u32_shr{} == Nt.Prim.f32{n2} : Nt.Prim}, h)
    case Nt.Prim.u32_shln{} +q:
      K.ff({Nt.Prim.u32_shln{} == q : Nt.Prim}, h)
    case Nt.Prim.u32_shrn{} +q:
      K.ff({Nt.Prim.u32_shrn{} == q : Nt.Prim}, h)
    case Nt.Prim.u32_to_nat{} +q:
      K.ff({Nt.Prim.u32_to_nat{} == q : Nt.Prim}, h)
    case Nt.Prim.u32_count{+c0} +q:
      K.ff({Nt.Prim.u32_count{c0} == q : Nt.Prim}, h)
    case Nt.Prim.u32_from_nat{} +q:
      K.ff({Nt.Prim.u32_from_nat{} == q : Nt.Prim}, h)
    case Nt.Prim.u32_fit{+n1} +q:
      K.ff({Nt.Prim.u32_fit{n1} == q : Nt.Prim}, h)
    case Nt.Prim.word_u32{+n1} +q:
      K.ff({Nt.Prim.word_u32{n1} == q : Nt.Prim}, h)
    case Nt.Prim.word_nat{+n1} +q:
      K.ff({Nt.Prim.word_nat{n1} == q : Nt.Prim}, h)
    case Nt.Prim.u32_word{} +q:
      K.ff({Nt.Prim.u32_word{} == q : Nt.Prim}, h)
    case Nt.Prim.word_tail{+n1} +q:
      K.ff({Nt.Prim.word_tail{n1} == q : Nt.Prim}, h)
    case Nt.Prim.f32{+n1} +q:
      K.ff({Nt.Prim.f32{n1} == q : Nt.Prim}, h)

def op(a: Fl.Op, b: Fl.Op, +h: {Sl.Op.same(a, b) == True{} : Bool}) -> {a == b : Fl.Op}:
  match a b:
    case Fl.Op.tup{+q1, +a1, +b1} +q:
      K.ff({Fl.Op.tup{q1, a1, b1} == q : Fl.Op}, h)
    case Fl.Op.whole{+x1} +q:
      K.ff({Fl.Op.whole{x1} == q : Fl.Op}, h)
    case Fl.Op.con{+a1, +b1} +q:
      K.ff({Fl.Op.con{a1, b1} == q : Fl.Op}, h)
    case Fl.Op.ctor{+k1, +as1} Fl.Op.tup{+q2, +a2, +b2}:
      K.ff({Fl.Op.ctor{k1, as1} == Fl.Op.tup{q2, a2, b2} : Fl.Op}, h)
    case Fl.Op.ctor{+k1, +as1} Fl.Op.con{+a2, +b2}:
      K.ff({Fl.Op.ctor{k1, as1} == Fl.Op.con{a2, b2} : Fl.Op}, h)
    case Fl.Op.ctor{+k1, +as1} Fl.Op.whole{+x2}:
      K.ff({Fl.Op.ctor{k1, as1} == Fl.Op.whole{x2} : Fl.Op}, h)
    case Fl.Op.ctor{+k1, +as1} Fl.Op.ctor{+k2, +as2}:
      %Np.same.eq(k1, k2, K.and.l(Nm.Name.same(k1, k2), Sl.Atoms.same(as1, as2), h)) : {Fl.Op.ctor{k1, as1} == Fl.Op.ctor{_, as2} : Fl.Op}
      %atoms(as1, as2, K.and.r(Nm.Name.same(k1, k2), Sl.Atoms.same(as1, as2), h)) : {Fl.Op.ctor{k1, as1} == Fl.Op.ctor{k1, _} : Fl.Op}
      {==}
    case Fl.Op.ctor{+k1, +as1} Fl.Op.fun{+f2, +as2}:
      K.ff({Fl.Op.ctor{k1, as1} == Fl.Op.fun{f2, as2} : Fl.Op}, h)
    case Fl.Op.ctor{+k1, +as1} Fl.Op.exp{+f2, +as2}:
      K.ff({Fl.Op.ctor{k1, as1} == Fl.Op.exp{f2, as2} : Fl.Op}, h)
    case Fl.Op.ctor{+k1, +as1} Fl.Op.prim{+p2, +a2, +b2}:
      K.ff({Fl.Op.ctor{k1, as1} == Fl.Op.prim{p2, a2, b2} : Fl.Op}, h)
    case Fl.Op.ctor{+k1, +as1} Fl.Op.pick{+r2, +a2, +b2, +x2, +y2}:
      K.ff({Fl.Op.ctor{k1, as1} == Fl.Op.pick{r2, a2, b2, x2, y2} : Fl.Op}, h)
    case Fl.Op.fun{+f1, +as1} +q:
      K.ff({Fl.Op.fun{f1, as1} == q : Fl.Op}, h)
    case Fl.Op.exp{+f1, +as1} +q:
      K.ff({Fl.Op.exp{f1, as1} == q : Fl.Op}, h)
    case Fl.Op.prim{+p1, +a1, +b1} Fl.Op.tup{+q2, +a2, +b2}:
      K.ff({Fl.Op.prim{p1, a1, b1} == Fl.Op.tup{q2, a2, b2} : Fl.Op}, h)
    case Fl.Op.prim{+p1, +a1, +b1} Fl.Op.con{+a2, +b2}:
      K.ff({Fl.Op.prim{p1, a1, b1} == Fl.Op.con{a2, b2} : Fl.Op}, h)
    case Fl.Op.prim{+p1, +a1, +b1} Fl.Op.whole{+x2}:
      K.ff({Fl.Op.prim{p1, a1, b1} == Fl.Op.whole{x2} : Fl.Op}, h)
    case Fl.Op.prim{+p1, +a1, +b1} Fl.Op.ctor{+k2, +as2}:
      K.ff({Fl.Op.prim{p1, a1, b1} == Fl.Op.ctor{k2, as2} : Fl.Op}, h)
    case Fl.Op.prim{+p1, +a1, +b1} Fl.Op.fun{+f2, +as2}:
      K.ff({Fl.Op.prim{p1, a1, b1} == Fl.Op.fun{f2, as2} : Fl.Op}, h)
    case Fl.Op.prim{+p1, +a1, +b1} Fl.Op.exp{+f2, +as2}:
      K.ff({Fl.Op.prim{p1, a1, b1} == Fl.Op.exp{f2, as2} : Fl.Op}, h)
    case Fl.Op.prim{+p1, +a1, +b1} Fl.Op.prim{+p2, +a2, +b2}:
      %prim(p1, p2, K.and.l(Sl.Prim.same(p1, p2), Sl.Atom.same(a1, a2) && Sl.Atom.same(b1, b2), h)) : {Fl.Op.prim{p1, a1, b1} == Fl.Op.prim{_, a2, b2} : Fl.Op}
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2), K.and.r(Sl.Prim.same(p1, p2), Sl.Atom.same(a1, a2) && Sl.Atom.same(b1, b2), h))) : {Fl.Op.prim{p1, a1, b1} == Fl.Op.prim{p1, _, b2} : Fl.Op}
      %atom(b1, b2, K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2), K.and.r(Sl.Prim.same(p1, p2), Sl.Atom.same(a1, a2) && Sl.Atom.same(b1, b2), h))) : {Fl.Op.prim{p1, a1, b1} == Fl.Op.prim{p1, a1, _} : Fl.Op}
      {==}
    case Fl.Op.prim{+p1, +a1, +b1} Fl.Op.pick{+r2, +a2, +b2, +x2, +y2}:
      K.ff({Fl.Op.prim{p1, a1, b1} == Fl.Op.pick{r2, a2, b2, x2, y2} : Fl.Op}, h)
    case Fl.Op.pick{+r1, +a1, +b1, +x1, +y1} Fl.Op.tup{+q2, +a2, +b2}:
      K.ff({Fl.Op.pick{r1, a1, b1, x1, y1} == Fl.Op.tup{q2, a2, b2} : Fl.Op}, h)
    case Fl.Op.pick{+r1, +a1, +b1, +x1, +y1} Fl.Op.con{+a2, +b2}:
      K.ff({Fl.Op.pick{r1, a1, b1, x1, y1} == Fl.Op.con{a2, b2} : Fl.Op}, h)
    case Fl.Op.pick{+r1, +a1, +b1, +x1, +y1} Fl.Op.whole{+x2}:
      K.ff({Fl.Op.pick{r1, a1, b1, x1, y1} == Fl.Op.whole{x2} : Fl.Op}, h)
    case Fl.Op.pick{+r1, +a1, +b1, +x1, +y1} Fl.Op.ctor{+k2, +as2}:
      K.ff({Fl.Op.pick{r1, a1, b1, x1, y1} == Fl.Op.ctor{k2, as2} : Fl.Op}, h)
    case Fl.Op.pick{+r1, +a1, +b1, +x1, +y1} Fl.Op.fun{+f2, +as2}:
      K.ff({Fl.Op.pick{r1, a1, b1, x1, y1} == Fl.Op.fun{f2, as2} : Fl.Op}, h)
    case Fl.Op.pick{+r1, +a1, +b1, +x1, +y1} Fl.Op.exp{+f2, +as2}:
      K.ff({Fl.Op.pick{r1, a1, b1, x1, y1} == Fl.Op.exp{f2, as2} : Fl.Op}, h)
    case Fl.Op.pick{+r1, +a1, +b1, +x1, +y1} Fl.Op.prim{+p2, +a2, +b2}:
      K.ff({Fl.Op.pick{r1, a1, b1, x1, y1} == Fl.Op.prim{p2, a2, b2} : Fl.Op}, h)
    case Fl.Op.pick{Nt.Rel.eq{}, +a1, +b1, +x1, +y1} Fl.Op.pick{Nt.Rel.eq{}, +a2, +b2, +x2, +y2}:
      K.ff({Fl.Op.pick{Nt.Rel.eq{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.eq{}, a2, b2, x2, y2} : Fl.Op}, h)
    case Fl.Op.pick{Nt.Rel.eq{}, +a1, +b1, +x1, +y1} Fl.Op.pick{Nt.Rel.lt{}, +a2, +b2, +x2, +y2}:
      K.ff({Fl.Op.pick{Nt.Rel.eq{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.lt{}, a2, b2, x2, y2} : Fl.Op}, h)
    case Fl.Op.pick{Nt.Rel.eq{}, +a1, +b1, +x1, +y1} Fl.Op.pick{Nt.Rel.bit{}, +a2, +b2, +x2, +y2}:
      K.ff({Fl.Op.pick{Nt.Rel.eq{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.bit{}, a2, b2, x2, y2} : Fl.Op}, h)
    case Fl.Op.pick{Nt.Rel.lt{}, +a1, +b1, +x1, +y1} Fl.Op.pick{Nt.Rel.eq{}, +a2, +b2, +x2, +y2}:
      K.ff({Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.eq{}, a2, b2, x2, y2} : Fl.Op}, h)
    case Fl.Op.pick{Nt.Rel.lt{}, +a1, +b1, +x1, +y1} Fl.Op.pick{Nt.Rel.lt{}, +a2, +b2, +x2, +y2}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2)), h)) : {Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.lt{}, _, b2, x2, y2} : Fl.Op}
      %atom(b1, b2, K.and.l(Sl.Atom.same(b1, b2), Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2)), h))) : {Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.lt{}, a1, _, x2, y2} : Fl.Op}
      %atom(x1, x2, K.and.l(Sl.Atom.same(x1, x2), Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(b1, b2), Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2)), h)))) : {Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.lt{}, a1, b1, _, y2} : Fl.Op}
      %atom(y1, y2, K.and.r(Sl.Atom.same(x1, x2), Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(b1, b2), Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2)), h)))) : {Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, _} : Fl.Op}
      {==}
    case Fl.Op.pick{Nt.Rel.lt{}, +a1, +b1, +x1, +y1} Fl.Op.pick{Nt.Rel.bit{}, +a2, +b2, +x2, +y2}:
      K.ff({Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.bit{}, a2, b2, x2, y2} : Fl.Op}, h)
    case Fl.Op.pick{Nt.Rel.bit{}, +a1, +b1, +x1, +y1} Fl.Op.pick{Nt.Rel.eq{}, +a2, +b2, +x2, +y2}:
      K.ff({Fl.Op.pick{Nt.Rel.bit{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.eq{}, a2, b2, x2, y2} : Fl.Op}, h)
    case Fl.Op.pick{Nt.Rel.bit{}, +a1, +b1, +x1, +y1} Fl.Op.pick{Nt.Rel.lt{}, +a2, +b2, +x2, +y2}:
      K.ff({Fl.Op.pick{Nt.Rel.bit{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.lt{}, a2, b2, x2, y2} : Fl.Op}, h)
    case Fl.Op.pick{Nt.Rel.bit{}, +a1, +b1, +x1, +y1} Fl.Op.pick{Nt.Rel.bit{}, +a2, +b2, +x2, +y2}:
      K.ff({Fl.Op.pick{Nt.Rel.bit{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.bit{}, a2, b2, x2, y2} : Fl.Op}, h)

def code(a: Fl.Code, b: Fl.Code, +h: {Sl.Code.same(a, b) == True{} : Bool}) -> {a == b : Fl.Code}:
  match a b:
    case Fl.Code.op{+o1, +c1} Fl.Code.op{+o2, +c2}:
      %op(o1, o2, K.and.l(Sl.Op.same(o1, o2), Sl.Code.same(c1, c2), h)) : {Fl.Code.op{o1, c1} == Fl.Code.op{_, c2} : Fl.Code}
      %code(c1, c2, K.and.r(Sl.Op.same(o1, o2), Sl.Code.same(c1, c2), h)) : {Fl.Code.op{o1, c1} == Fl.Code.op{o1, _} : Fl.Code}
      {==}
    case Fl.Code.op{+o1, +c1} Fl.Code.push{+f2, +as2, +c2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.push{f2, as2, c2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.open{+a2, +c2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.open{a2, c2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.split{+d2, +a2, +c2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.split{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.unpair{+a2, +c2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.unpair{a2, c2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.pair{+d2, +a2, +c2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.pair{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.data{+a2, +c2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.data{a2, c2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.rfl{+a2, +c2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.rfl{a2, c2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.mat{+a2, +k2, +h2, +m2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.mat{a2, k2, h2, m2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.norm{+a2, +c2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.norm{a2, c2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.arm{+a2, +k2, +n2, +h2, +o2, +m2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.arm{a2, k2, n2, h2, o2, m2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.more{+a2, +h2, +m2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.more{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.num{+t2, +a2, +h2, +m2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.num{t2, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.test{+r2, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.test{r2, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.ret{+a2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.ret{a2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.eval{+a2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.eval{a2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.app{+d2, +f2, +x2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.app{d2, f2, x2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.apply{+t2, +f2, +p2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.apply{t2, f2, p2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.jump{+f2, +as2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.jump{f2, as2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.min{+a2, +b2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.min{a2, b2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.stuck{}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.stuck{} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.op{+o2, +c2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.op{o2, c2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.push{+f2, +as2, +c2}:
      %Sam.fn.eq(f1, f2, K.and.l(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2) && Sl.Code.same(c1, c2), h)) : {Fl.Code.push{f1, as1, c1} == Fl.Code.push{_, as2, c2} : Fl.Code}
      %atoms(as1, as2, K.and.l(Sl.Atoms.same(as1, as2), Sl.Code.same(c1, c2), K.and.r(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2) && Sl.Code.same(c1, c2), h))) : {Fl.Code.push{f1, as1, c1} == Fl.Code.push{f1, _, c2} : Fl.Code}
      %code(c1, c2, K.and.r(Sl.Atoms.same(as1, as2), Sl.Code.same(c1, c2), K.and.r(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2) && Sl.Code.same(c1, c2), h))) : {Fl.Code.push{f1, as1, c1} == Fl.Code.push{f1, as1, _} : Fl.Code}
      {==}
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.open{+a2, +c2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.open{a2, c2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.split{+d2, +a2, +c2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.split{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.unpair{+a2, +c2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.unpair{a2, c2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.pair{+d2, +a2, +c2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.pair{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.data{+a2, +c2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.data{a2, c2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.rfl{+a2, +c2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.rfl{a2, c2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.mat{+a2, +k2, +h2, +m2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.mat{a2, k2, h2, m2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.norm{+a2, +c2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.norm{a2, c2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.arm{+a2, +k2, +n2, +h2, +o2, +m2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.arm{a2, k2, n2, h2, o2, m2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.more{+a2, +h2, +m2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.more{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.num{+t2, +a2, +h2, +m2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.num{t2, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.test{+r2, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.test{r2, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.ret{+a2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.ret{a2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.eval{+a2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.eval{a2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.app{+d2, +f2, +x2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.app{d2, f2, x2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.apply{+t2, +f2, +p2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.apply{t2, f2, p2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.jump{+f2, +as2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.jump{f2, as2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.min{+a2, +b2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.min{a2, b2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.stuck{}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.stuck{} : Fl.Code}, h)
    case Fl.Code.open{+a1, +c1} +q:
      K.ff({Fl.Code.open{a1, c1} == q : Fl.Code}, h)
    case Fl.Code.split{+d1, +a1, +c1} +q:
      K.ff({Fl.Code.split{d1, a1, c1} == q : Fl.Code}, h)
    case Fl.Code.unpair{+a1, +c1} +q:
      K.ff({Fl.Code.unpair{a1, c1} == q : Fl.Code}, h)
    case Fl.Code.pair{+d1, +a1, +c1} +q:
      K.ff({Fl.Code.pair{d1, a1, c1} == q : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.op{+o2, +c2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.op{o2, c2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.push{+f2, +as2, +c2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.push{f2, as2, c2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.open{+a2, +c2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.open{a2, c2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.split{+d2, +a2, +c2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.split{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.unpair{+a2, +c2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.unpair{a2, c2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.pair{+d2, +a2, +c2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.pair{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.data{+a2, +c2}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Code.same(c1, c2), h)) : {Fl.Code.data{a1, c1} == Fl.Code.data{_, c2} : Fl.Code}
      %code(c1, c2, K.and.r(Sl.Atom.same(a1, a2), Sl.Code.same(c1, c2), h)) : {Fl.Code.data{a1, c1} == Fl.Code.data{a1, _} : Fl.Code}
      {==}
    case Fl.Code.data{+a1, +c1} Fl.Code.rfl{+a2, +c2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.rfl{a2, c2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.mat{+a2, +k2, +h2, +m2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.mat{a2, k2, h2, m2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.norm{+a2, +c2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.norm{a2, c2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.arm{+a2, +k2, +n2, +h2, +o2, +m2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.arm{a2, k2, n2, h2, o2, m2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.more{+a2, +h2, +m2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.more{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.num{+t2, +a2, +h2, +m2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.num{t2, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.test{+r2, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.test{r2, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.ret{+a2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.ret{a2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.eval{+a2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.eval{a2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.app{+d2, +f2, +x2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.app{d2, f2, x2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.apply{+t2, +f2, +p2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.apply{t2, f2, p2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.jump{+f2, +as2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.jump{f2, as2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.min{+a2, +b2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.min{a2, b2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.stuck{}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.stuck{} : Fl.Code}, h)
    case Fl.Code.rfl{+a1, +c1} +q:
      K.ff({Fl.Code.rfl{a1, c1} == q : Fl.Code}, h)
    case Fl.Code.mat{+a1, +k1, +h1, +m1} +q:
      K.ff({Fl.Code.mat{a1, k1, h1, m1} == q : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.op{+o2, +c2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.op{o2, c2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.push{+f2, +as2, +c2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.push{f2, as2, c2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.open{+a2, +c2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.open{a2, c2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.split{+d2, +a2, +c2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.split{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.unpair{+a2, +c2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.unpair{a2, c2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.pair{+d2, +a2, +c2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.pair{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.data{+a2, +c2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.data{a2, c2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.rfl{+a2, +c2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.rfl{a2, c2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.mat{+a2, +k2, +h2, +m2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.mat{a2, k2, h2, m2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.norm{+a2, +c2}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Code.same(c1, c2), h)) : {Fl.Code.norm{a1, c1} == Fl.Code.norm{_, c2} : Fl.Code}
      %code(c1, c2, K.and.r(Sl.Atom.same(a1, a2), Sl.Code.same(c1, c2), h)) : {Fl.Code.norm{a1, c1} == Fl.Code.norm{a1, _} : Fl.Code}
      {==}
    case Fl.Code.norm{+a1, +c1} Fl.Code.arm{+a2, +k2, +n2, +h2, +o2, +m2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.arm{a2, k2, n2, h2, o2, m2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.more{+a2, +h2, +m2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.more{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.num{+t2, +a2, +h2, +m2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.num{t2, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.test{+r2, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.test{r2, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.ret{+a2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.ret{a2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.eval{+a2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.eval{a2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.app{+d2, +f2, +x2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.app{d2, f2, x2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.apply{+t2, +f2, +p2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.apply{t2, f2, p2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.jump{+f2, +as2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.jump{f2, as2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.min{+a2, +b2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.min{a2, b2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.stuck{}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.stuck{} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.op{+o2, +c2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.op{o2, c2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.push{+f2, +as2, +c2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.push{f2, as2, c2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.open{+a2, +c2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.open{a2, c2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.split{+d2, +a2, +c2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.split{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.unpair{+a2, +c2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.unpair{a2, c2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.pair{+d2, +a2, +c2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.pair{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.data{+a2, +c2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.data{a2, c2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.rfl{+a2, +c2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.rfl{a2, c2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.mat{+a2, +k2, +h2, +m2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.mat{a2, k2, h2, m2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.norm{+a2, +c2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.norm{a2, c2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.arm{+a2, +k2, +n2, +h2, +o2, +m2}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h)) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{_, k2, n2, h2, o2, m2} : Fl.Code}
      %Np.same.eq(k1, k2, K.and.l(Nm.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h))) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{a1, _, n2, h2, o2, m2} : Fl.Code}
      %nat(n1, n2, K.and.l(Nat.is_eq(n1, n2), Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)), K.and.r(Nm.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h)))) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{a1, k1, _, h2, o2, m2} : Fl.Code}
      %code(h1, h2, K.and.l(Sl.Code.same(h1, h2), Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2), K.and.r(Nat.is_eq(n1, n2), Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)), K.and.r(Nm.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h))))) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{a1, k1, n1, _, o2, m2} : Fl.Code}
      %code(o1, o2, K.and.l(Sl.Code.same(o1, o2), Sl.Code.same(m1, m2), K.and.r(Sl.Code.same(h1, h2), Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2), K.and.r(Nat.is_eq(n1, n2), Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)), K.and.r(Nm.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h)))))) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{a1, k1, n1, h1, _, m2} : Fl.Code}
      %code(m1, m2, K.and.r(Sl.Code.same(o1, o2), Sl.Code.same(m1, m2), K.and.r(Sl.Code.same(h1, h2), Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2), K.and.r(Nat.is_eq(n1, n2), Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)), K.and.r(Nm.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h)))))) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{a1, k1, n1, h1, o1, _} : Fl.Code}
      {==}
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.more{+a2, +h2, +m2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.more{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.num{+t2, +a2, +h2, +m2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.num{t2, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.test{+r2, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.test{r2, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.ret{+a2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.ret{a2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.eval{+a2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.eval{a2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.app{+d2, +f2, +x2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.app{d2, f2, x2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.apply{+t2, +f2, +p2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.apply{t2, f2, p2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.jump{+f2, +as2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.jump{f2, as2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.min{+a2, +b2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.min{a2, b2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.stuck{}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.stuck{} : Fl.Code}, h)
    case Fl.Code.more{+a1, +h1, +m1} +q:
      K.ff({Fl.Code.more{a1, h1, m1} == q : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.op{+o2, +c2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.op{o2, c2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.push{+f2, +as2, +c2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.push{f2, as2, c2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.open{+a2, +c2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.open{a2, c2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.split{+d2, +a2, +c2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.split{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.unpair{+a2, +c2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.unpair{a2, c2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.pair{+d2, +a2, +c2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.pair{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.data{+a2, +c2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.data{a2, c2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.rfl{+a2, +c2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.rfl{a2, c2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.mat{+a2, +k2, +h2, +m2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.mat{a2, k2, h2, m2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.norm{+a2, +c2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.norm{a2, c2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.arm{+a2, +k2, +n2, +h2, +o2, +m2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.arm{a2, k2, n2, h2, o2, m2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.more{+a2, +h2, +m2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.more{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.nat{}, +a1, +h1, +m1} Fl.Code.num{Nt.Num.nat{}, +a2, +h2, +m2}:
      K.ff({Fl.Code.num{Nt.Num.nat{}, a1, h1, m1} == Fl.Code.num{Nt.Num.nat{}, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.nat{}, +a1, +h1, +m1} Fl.Code.num{Nt.Num.u32{}, +a2, +h2, +m2}:
      K.ff({Fl.Code.num{Nt.Num.nat{}, a1, h1, m1} == Fl.Code.num{Nt.Num.u32{}, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.nat{}, +a1, +h1, +m1} Fl.Code.num{Nt.Num.word{+n2}, +a2, +h2, +m2}:
      K.ff({Fl.Code.num{Nt.Num.nat{}, a1, h1, m1} == Fl.Code.num{Nt.Num.word{n2}, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.u32{}, +a1, +h1, +m1} Fl.Code.num{Nt.Num.nat{}, +a2, +h2, +m2}:
      K.ff({Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == Fl.Code.num{Nt.Num.nat{}, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.u32{}, +a1, +h1, +m1} Fl.Code.num{Nt.Num.u32{}, +a2, +h2, +m2}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), h)) : {Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == Fl.Code.num{Nt.Num.u32{}, _, h2, m2} : Fl.Code}
      %code(h1, h2, K.and.l(Sl.Code.same(h1, h2), Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), h))) : {Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == Fl.Code.num{Nt.Num.u32{}, a1, _, m2} : Fl.Code}
      %code(m1, m2, K.and.r(Sl.Code.same(h1, h2), Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), h))) : {Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == Fl.Code.num{Nt.Num.u32{}, a1, h1, _} : Fl.Code}
      {==}
    case Fl.Code.num{Nt.Num.u32{}, +a1, +h1, +m1} Fl.Code.num{Nt.Num.word{+n2}, +a2, +h2, +m2}:
      K.ff({Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == Fl.Code.num{Nt.Num.word{n2}, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.word{+n1}, +a1, +h1, +m1} Fl.Code.num{Nt.Num.nat{}, +a2, +h2, +m2}:
      K.ff({Fl.Code.num{Nt.Num.word{n1}, a1, h1, m1} == Fl.Code.num{Nt.Num.nat{}, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.word{+n1}, +a1, +h1, +m1} Fl.Code.num{Nt.Num.u32{}, +a2, +h2, +m2}:
      K.ff({Fl.Code.num{Nt.Num.word{n1}, a1, h1, m1} == Fl.Code.num{Nt.Num.u32{}, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.word{+n1}, +a1, +h1, +m1} Fl.Code.num{Nt.Num.word{+n2}, +a2, +h2, +m2}:
      K.ff({Fl.Code.num{Nt.Num.word{n1}, a1, h1, m1} == Fl.Code.num{Nt.Num.word{n2}, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.test{+r2, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.test{r2, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.ret{+a2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.ret{a2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.eval{+a2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.eval{a2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.app{+d2, +f2, +x2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.app{d2, f2, x2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.apply{+t2, +f2, +p2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.apply{t2, f2, p2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.jump{+f2, +as2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.jump{f2, as2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.min{+a2, +b2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.min{a2, b2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.stuck{}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.stuck{} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.op{+o2, +c2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.op{o2, c2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.push{+f2, +as2, +c2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.push{f2, as2, c2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.open{+a2, +c2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.open{a2, c2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.split{+d2, +a2, +c2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.split{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.unpair{+a2, +c2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.unpair{a2, c2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.pair{+d2, +a2, +c2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.pair{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.data{+a2, +c2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.data{a2, c2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.rfl{+a2, +c2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.rfl{a2, c2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.mat{+a2, +k2, +h2, +m2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.mat{a2, k2, h2, m2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.norm{+a2, +c2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.norm{a2, c2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.arm{+a2, +k2, +n2, +h2, +o2, +m2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.arm{a2, k2, n2, h2, o2, m2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.more{+a2, +h2, +m2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.more{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.num{+t2, +a2, +h2, +m2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.num{t2, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.eq{}, +a1, +b1, +h1, +m1} Fl.Code.test{Nt.Rel.eq{}, +a2, +b2, +h2, +m2}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2)), h)) : {Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.eq{}, _, b2, h2, m2} : Fl.Code}
      %atom(b1, b2, K.and.l(Sl.Atom.same(b1, b2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2)), h))) : {Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.eq{}, a1, _, h2, m2} : Fl.Code}
      %code(h1, h2, K.and.l(Sl.Code.same(h1, h2), Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(b1, b2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2)), h)))) : {Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.eq{}, a1, b1, _, m2} : Fl.Code}
      %code(m1, m2, K.and.r(Sl.Code.same(h1, h2), Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(b1, b2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2)), h)))) : {Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, _} : Fl.Code}
      {==}
    case Fl.Code.test{Nt.Rel.eq{}, +a1, +b1, +h1, +m1} Fl.Code.test{Nt.Rel.lt{}, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.lt{}, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.eq{}, +a1, +b1, +h1, +m1} Fl.Code.test{Nt.Rel.bit{}, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.bit{}, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.lt{}, +a1, +b1, +h1, +m1} Fl.Code.test{Nt.Rel.eq{}, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.test{Nt.Rel.lt{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.eq{}, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.lt{}, +a1, +b1, +h1, +m1} Fl.Code.test{Nt.Rel.lt{}, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.test{Nt.Rel.lt{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.lt{}, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.lt{}, +a1, +b1, +h1, +m1} Fl.Code.test{Nt.Rel.bit{}, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.test{Nt.Rel.lt{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.bit{}, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.bit{}, +a1, +b1, +h1, +m1} Fl.Code.test{Nt.Rel.eq{}, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.test{Nt.Rel.bit{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.eq{}, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.bit{}, +a1, +b1, +h1, +m1} Fl.Code.test{Nt.Rel.lt{}, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.test{Nt.Rel.bit{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.lt{}, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.bit{}, +a1, +b1, +h1, +m1} Fl.Code.test{Nt.Rel.bit{}, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.test{Nt.Rel.bit{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.bit{}, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.ret{+a2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.ret{a2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.eval{+a2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.eval{a2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.app{+d2, +f2, +x2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.app{d2, f2, x2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.apply{+t2, +f2, +p2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.apply{t2, f2, p2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.jump{+f2, +as2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.jump{f2, as2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.min{+a2, +b2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.min{a2, b2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.stuck{}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.stuck{} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.op{+o2, +c2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.op{o2, c2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.push{+f2, +as2, +c2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.push{f2, as2, c2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.open{+a2, +c2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.open{a2, c2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.split{+d2, +a2, +c2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.split{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.unpair{+a2, +c2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.unpair{a2, c2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.pair{+d2, +a2, +c2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.pair{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.data{+a2, +c2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.data{a2, c2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.rfl{+a2, +c2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.rfl{a2, c2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.mat{+a2, +k2, +h2, +m2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.mat{a2, k2, h2, m2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.norm{+a2, +c2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.norm{a2, c2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.arm{+a2, +k2, +n2, +h2, +o2, +m2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.arm{a2, k2, n2, h2, o2, m2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.more{+a2, +h2, +m2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.more{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.num{+t2, +a2, +h2, +m2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.num{t2, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.test{+r2, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.test{r2, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.ret{+a2}:
      %atom(a1, a2, h) : {Fl.Code.ret{a1} == Fl.Code.ret{_} : Fl.Code}
      {==}
    case Fl.Code.ret{+a1} Fl.Code.eval{+a2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.eval{a2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.app{+d2, +f2, +x2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.app{d2, f2, x2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.apply{+t2, +f2, +p2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.apply{t2, f2, p2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.jump{+f2, +as2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.jump{f2, as2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.min{+a2, +b2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.min{a2, b2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.stuck{}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.stuck{} : Fl.Code}, h)
    case Fl.Code.eval{+a1} +q:
      K.ff({Fl.Code.eval{a1} == q : Fl.Code}, h)
    case Fl.Code.app{+d1, +f1, +x1} +q:
      K.ff({Fl.Code.app{d1, f1, x1} == q : Fl.Code}, h)
    case Fl.Code.apply{+t1, +f1, +p1} +q:
      K.ff({Fl.Code.apply{t1, f1, p1} == q : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.op{+o2, +c2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.op{o2, c2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.push{+f2, +as2, +c2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.push{f2, as2, c2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.open{+a2, +c2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.open{a2, c2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.split{+d2, +a2, +c2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.split{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.unpair{+a2, +c2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.unpair{a2, c2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.pair{+d2, +a2, +c2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.pair{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.data{+a2, +c2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.data{a2, c2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.rfl{+a2, +c2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.rfl{a2, c2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.mat{+a2, +k2, +h2, +m2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.mat{a2, k2, h2, m2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.norm{+a2, +c2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.norm{a2, c2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.arm{+a2, +k2, +n2, +h2, +o2, +m2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.arm{a2, k2, n2, h2, o2, m2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.more{+a2, +h2, +m2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.more{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.num{+t2, +a2, +h2, +m2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.num{t2, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.test{+r2, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.test{r2, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.ret{+a2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.ret{a2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.eval{+a2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.eval{a2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.app{+d2, +f2, +x2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.app{d2, f2, x2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.apply{+t2, +f2, +p2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.apply{t2, f2, p2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.jump{+f2, +as2}:
      %Sam.fn.eq(f1, f2, K.and.l(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2), h)) : {Fl.Code.jump{f1, as1} == Fl.Code.jump{_, as2} : Fl.Code}
      %atoms(as1, as2, K.and.r(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2), h)) : {Fl.Code.jump{f1, as1} == Fl.Code.jump{f1, _} : Fl.Code}
      {==}
    case Fl.Code.jump{+f1, +as1} Fl.Code.min{+a2, +b2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.min{a2, b2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.stuck{}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.stuck{} : Fl.Code}, h)
    case Fl.Code.min{+a1, +b1} +q:
      K.ff({Fl.Code.min{a1, b1} == q : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.op{+o2, +c2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.op{o2, c2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.push{+f2, +as2, +c2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.push{f2, as2, c2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.open{+a2, +c2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.open{a2, c2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.split{+d2, +a2, +c2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.split{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.unpair{+a2, +c2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.unpair{a2, c2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.pair{+d2, +a2, +c2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.pair{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.data{+a2, +c2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.data{a2, c2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.rfl{+a2, +c2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.rfl{a2, c2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.mat{+a2, +k2, +h2, +m2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.mat{a2, k2, h2, m2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.norm{+a2, +c2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.norm{a2, c2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.arm{+a2, +k2, +n2, +h2, +o2, +m2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.arm{a2, k2, n2, h2, o2, m2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.more{+a2, +h2, +m2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.more{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.num{+t2, +a2, +h2, +m2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.num{t2, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.test{+r2, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.test{r2, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.ret{+a2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.ret{a2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.eval{+a2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.eval{a2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.app{+d2, +f2, +x2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.app{d2, f2, x2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.apply{+t2, +f2, +p2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.apply{t2, f2, p2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.jump{+f2, +as2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.jump{f2, as2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.min{+a2, +b2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.min{a2, b2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.stuck{}:
      {==}
    case Fl.Code.op{+o1, +c1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.op{+o1, +c1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.op{o1, c1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.push{+f1, +as1, +c1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.push{f1, as1, c1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.open{+a1, +c1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.open{a1, c1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.open{+a1, +c1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.open{a1, c1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.open{+a1, +c1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.open{a1, c1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.split{+d1, +a1, +c1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.split{d1, a1, c1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.split{+d1, +a1, +c1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.split{d1, a1, c1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.split{+d1, +a1, +c1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.split{d1, a1, c1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.unpair{+a1, +c1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.unpair{a1, c1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.unpair{+a1, +c1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.unpair{a1, c1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.unpair{+a1, +c1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.unpair{a1, c1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.pair{+d1, +a1, +c1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.pair{d1, a1, c1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.pair{+d1, +a1, +c1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.pair{d1, a1, c1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.pair{+d1, +a1, +c1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.pair{d1, a1, c1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.data{+a1, +c1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.data{a1, c1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.rfl{+a1, +c1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.rfl{a1, c1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.rfl{+a1, +c1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.rfl{a1, c1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.rfl{+a1, +c1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.rfl{a1, c1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.mat{+a1, +k1, +h1, +m1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.mat{a1, k1, h1, m1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.mat{+a1, +k1, +h1, +m1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.mat{a1, k1, h1, m1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.mat{+a1, +k1, +h1, +m1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.mat{a1, k1, h1, m1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.norm{+a1, +c1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.norm{a1, c1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.more{+a1, +h1, +m1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.more{a1, h1, m1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.more{+a1, +h1, +m1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.more{a1, h1, m1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.more{+a1, +h1, +m1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.more{a1, h1, m1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.num{+t1, +a1, +h1, +m1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.num{t1, a1, h1, m1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.test{+r1, +a1, +b1, +h1, +m1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.test{r1, a1, b1, h1, m1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.op{+o2, +c2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.op{o2, c2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.push{+f2, +as2, +c2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.push{f2, as2, c2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.open{+a2, +c2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.open{a2, c2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.split{+d2, +a2, +c2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.split{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.unpair{+a2, +c2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.unpair{a2, c2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.pair{+d2, +a2, +c2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.pair{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.data{+a2, +c2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.data{a2, c2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.rfl{+a2, +c2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.rfl{a2, c2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.mat{+a2, +k2, +h2, +m2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.mat{a2, k2, h2, m2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.norm{+a2, +c2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.norm{a2, c2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.arm{+a2, +k2, +n2, +h2, +o2, +m2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.arm{a2, k2, n2, h2, o2, m2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.more{+a2, +h2, +m2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.more{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.num{+t2, +a2, +h2, +m2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.num{t2, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.test{+r2, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.test{r2, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.ret{+a2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.ret{a2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.eval{+a2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.eval{a2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.app{+d2, +f2, +x2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.app{d2, f2, x2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.apply{+t2, +f2, +p2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.apply{t2, f2, p2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.jump{+f2, +as2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.jump{f2, as2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.min{+a2, +b2}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.min{a2, b2} : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1} Fl.Code.stuck{}:
      K.ff({Fl.Code.len{a1, h1, m1} == Fl.Code.stuck{} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.op{+o2, +c2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.op{o2, c2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.push{+f2, +as2, +c2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.push{f2, as2, c2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.open{+a2, +c2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.open{a2, c2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.split{+d2, +a2, +c2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.split{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.unpair{+a2, +c2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.unpair{a2, c2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.pair{+d2, +a2, +c2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.pair{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.data{+a2, +c2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.data{a2, c2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.rfl{+a2, +c2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.rfl{a2, c2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.mat{+a2, +k2, +h2, +m2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.mat{a2, k2, h2, m2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.norm{+a2, +c2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.norm{a2, c2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.arm{+a2, +k2, +n2, +h2, +o2, +m2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.arm{a2, k2, n2, h2, o2, m2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.more{+a2, +h2, +m2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.more{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.num{+t2, +a2, +h2, +m2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.num{t2, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.test{+r2, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.test{r2, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.ret{+a2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.ret{a2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.eval{+a2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.eval{a2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.app{+d2, +f2, +x2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.app{d2, f2, x2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.apply{+t2, +f2, +p2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.apply{t2, f2, p2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.jump{+f2, +as2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.jump{f2, as2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.min{+a2, +b2}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.min{a2, b2} : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1} Fl.Code.stuck{}:
      K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == Fl.Code.stuck{} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.op{+o2, +c2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.op{o2, c2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.push{+f2, +as2, +c2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.push{f2, as2, c2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.open{+a2, +c2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.open{a2, c2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.split{+d2, +a2, +c2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.split{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.unpair{+a2, +c2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.unpair{a2, c2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.pair{+d2, +a2, +c2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.pair{d2, a2, c2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.data{+a2, +c2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.data{a2, c2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.rfl{+a2, +c2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.rfl{a2, c2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.mat{+a2, +k2, +h2, +m2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.mat{a2, k2, h2, m2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.norm{+a2, +c2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.norm{a2, c2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.arm{+a2, +k2, +n2, +h2, +o2, +m2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.arm{a2, k2, n2, h2, o2, m2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.more{+a2, +h2, +m2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.more{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.num{+t2, +a2, +h2, +m2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.num{t2, a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.test{+r2, +a2, +b2, +h2, +m2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.test{r2, a2, b2, h2, m2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.ret{+a2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.ret{a2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.eval{+a2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.eval{a2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.app{+d2, +f2, +x2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.app{d2, f2, x2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.apply{+t2, +f2, +p2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.apply{t2, f2, p2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.jump{+f2, +as2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.jump{f2, as2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.min{+a2, +b2}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.min{a2, b2} : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1} Fl.Code.stuck{}:
      K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == Fl.Code.stuck{} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.ret{+a1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.ret{a1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.eval{+a1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.eval{a1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.eval{+a1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.eval{a1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.eval{+a1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.eval{a1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.app{+d1, +f1, +x1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.app{d1, f1, x1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.app{+d1, +f1, +x1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.app{d1, f1, x1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.app{+d1, +f1, +x1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.app{d1, f1, x1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.apply{+t1, +f1, +p1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.apply{t1, f1, p1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.apply{+t1, +f1, +p1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.apply{t1, f1, p1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.apply{+t1, +f1, +p1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.apply{t1, f1, p1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.jump{+f1, +as1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.jump{f1, as1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.min{+a1, +b1} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.min{a1, b1} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.min{+a1, +b1} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.min{a1, b1} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.min{+a1, +b1} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.min{a1, b1} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.len{+a2, +h2, +m2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.len{a2, h2, m2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.at{+a2, +n2, +i2, +h2, +m2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.at{a2, n2, i2, h2, m2} : Fl.Code}, h)
    case Fl.Code.stuck{} Fl.Code.put{+a2, +n2, +i2, +x2, +h2, +m2}:
      K.ff({Fl.Code.stuck{} == Fl.Code.put{a2, n2, i2, x2, h2, m2} : Fl.Code}, h)
