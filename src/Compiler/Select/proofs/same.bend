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
import ../../../Shared/proofs/view_pick.bend as P
import ../../Flow/proofs/view.bend as Vf
import ../impl.bend as Sl
import ../../../Shared/proofs/u32.bend as U32
import ../../Native/proofs/same.bend as Sam

def nat(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  K.eq.nat(a, b, h)

def Name() -> Data:
  List<&2, Word(8n)>

def val.same(v1: Fl.Val, +v2: Fl.Val, +h: {Sl.Atom.same(Fl.Atom.imm{v1}, Fl.Atom.imm{v2}) == True{} : Bool}) -> {Fl.Atom.imm{v1} == Fl.Atom.imm{v2} : Fl.Atom}:
  match v1:
    case Fl.Val.ctor{+k1, +vs1}:
      Vf.val.at(11n, vs1, u => Sl.Atom.same(Fl.Atom.imm{Fl.Val.ctor{k1, u}}, Fl.Atom.imm{v2}), u => {Fl.Atom.imm{Fl.Val.ctor{k1, u}} == Fl.Atom.imm{v2} : Fl.Atom}, h, {==},
        h0 => Vf.val.at(4n, v2, w => Sl.Atom.same(Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}}, Fl.Atom.imm{w}), w => {Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{w} : Fl.Atom}, h0, {==},
          k2 => vs2 => h1 => Vf.val.at(11n, vs2, u2 => Sl.Atom.same(Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}}, Fl.Atom.imm{Fl.Val.ctor{k2, u2}}), u2 => {Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.ctor{k2, u2}} : Fl.Atom}, h1, {==},
            h2 => (%Np.same.eq(k1, k2, h2) : {Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} : Fl.Atom}; {==}))))
    case Fl.Val.nat{+n1}:
      Vf.val.at(5n, v2, w => Sl.Atom.same(Fl.Atom.imm{Fl.Val.nat{n1}}, Fl.Atom.imm{w}), w => {Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{w} : Fl.Atom}, h, {==},
        n2 => h0 => (%K.eq.nat(n1, n2, h0) : {Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.nat{_}} : Fl.Atom}; {==}))
    case Fl.Val.u32{+x1}:
      Vf.val.at(6n, v2, w => Sl.Atom.same(Fl.Atom.imm{Fl.Val.u32{x1}}, Fl.Atom.imm{w}), w => {Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{w} : Fl.Atom}, h, {==},
        x2 => h0 => (%U32.u32.eq(x1, x2, h0) : {Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.u32{_}} : Fl.Atom}; {==}))
    case Fl.Val.lab{+k1}: K.ff({Fl.Atom.imm{Fl.Val.lab{k1}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Val.rfl{}: K.ff({Fl.Atom.imm{Fl.Val.rfl{}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Val.opq{}: K.ff({Fl.Atom.imm{Fl.Val.opq{}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Val.tup{+q1, +a1, +b1}: K.ff({Fl.Atom.imm{Fl.Val.tup{q1, a1, b1}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Val.word{+n1, +w1}: K.ff({Fl.Atom.imm{Fl.Val.word{n1, w1}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Val.odd{+k1}: K.ff({Fl.Atom.imm{Fl.Val.odd{k1}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Val.fun{+f1, +vs1}: K.ff({Fl.Atom.imm{Fl.Val.fun{f1, vs1}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Val.exp{+f1, +vs1}: K.ff({Fl.Atom.imm{Fl.Val.exp{f1, vs1}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Val.nil{}: K.ff({Fl.Atom.imm{Fl.Val.nil{}} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Val.con{+a1, +b1}: K.ff({Fl.Atom.imm{Fl.Val.con{a1, b1}} == Fl.Atom.imm{v2} : Fl.Atom}, h)

def atom(a: Fl.Atom, b: Fl.Atom, +h: {Sl.Atom.same(a, b) == True{} : Bool}) -> {a == b : Fl.Atom}:
  match a b:
    case Fl.Atom.loc{+i1} Fl.Atom.loc{+i2}:
      %K.eq.nat(i1, i2, h) : {Fl.Atom.loc{i1} == Fl.Atom.loc{_} : Fl.Atom}
      {==}
    case Fl.Atom.loc{+i1} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.loc{i1} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{+v1} Fl.Atom.loc{+i2}:
      Vf.val.at(4n, v1, u => Sl.Atom.same(Fl.Atom.imm{u}, Fl.Atom.loc{i2}), u => {Fl.Atom.imm{u} == Fl.Atom.loc{i2} : Fl.Atom}, h, {==},
        k1 => vs1 => h0 => Vf.val.at(13n, vs1, u => Sl.Atom.same(Fl.Atom.imm{Fl.Val.ctor{k1, u}}, Fl.Atom.loc{i2}), u => {Fl.Atom.imm{Fl.Val.ctor{k1, u}} == Fl.Atom.loc{i2} : Fl.Atom}, h0, {==}, Unit{}))
    case Fl.Atom.imm{+v1} Fl.Atom.imm{+v2}:
      val.same(v1, v2, h)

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

def prim.no() -> Nt.Prim -> Bool:
  \{Nt.Prim.nat_add: False{}; \{Nt.Prim.nat_sub: False{}; \{Nt.Prim.nat_mul: False{}; \{Nt.Prim.nat_double: False{};
  \{Nt.Prim.nat_pred: False{}; \{Nt.Prim.nat_div: False{}; \{Nt.Prim.nat_mod: False{}; \{Nt.Prim.u32_add: False{};
  \{Nt.Prim.u32_sub: False{}; \{Nt.Prim.u32_mul: False{}; \{Nt.Prim.u32_div: False{}; \{Nt.Prim.u32_mod: False{};
  \{Nt.Prim.u32_and: False{}; \{Nt.Prim.u32_or: False{}; \{Nt.Prim.u32_xor: False{}; \{Nt.Prim.u32_not: False{};
  \{Nt.Prim.u32_inc: False{}; \{Nt.Prim.u32_shl: False{}; \{Nt.Prim.u32_shr: False{}; \{Nt.Prim.u32_shln: False{};
  \{Nt.Prim.u32_shrn: False{}; \{Nt.Prim.u32_to_nat: False{}; \{Nt.Prim.u32_count: c => False{}; \{Nt.Prim.u32_from_nat: False{};
  \{Nt.Prim.u32_fit: n => False{}; \{Nt.Prim.word_u32: n => False{}; \{Nt.Prim.word_nat: n => False{};
  \{Nt.Prim.u32_word: False{}; \{Nt.Prim.word_tail: n => False{}; \{Nt.Prim.f32: o => False{}; \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def prim.mask(+idx: Nat, pr: Nt.Prim -> Bool) -> Nt.Prim -> Bool:
  \{Nt.Prim.nat_add: pr(Nt.Prim.nat_add{}); \{Nt.Prim.nat_sub: pr(Nt.Prim.nat_sub{});
  \{Nt.Prim.nat_mul: pr(Nt.Prim.nat_mul{}); \{Nt.Prim.nat_double: pr(Nt.Prim.nat_double{});
  \{Nt.Prim.nat_pred: P.mask.b(Nat.is_eq(idx, 0n), pr(Nt.Prim.nat_pred{}));
  \{Nt.Prim.nat_div: pr(Nt.Prim.nat_div{}); \{Nt.Prim.nat_mod: pr(Nt.Prim.nat_mod{}); \{Nt.Prim.u32_add: pr(Nt.Prim.u32_add{});
  \{Nt.Prim.u32_sub: P.mask.b(Nat.is_eq(idx, 1n), pr(Nt.Prim.u32_sub{}));
  \{Nt.Prim.u32_mul: pr(Nt.Prim.u32_mul{}); \{Nt.Prim.u32_div: pr(Nt.Prim.u32_div{}); \{Nt.Prim.u32_mod: pr(Nt.Prim.u32_mod{});
  \{Nt.Prim.u32_and: pr(Nt.Prim.u32_and{}); \{Nt.Prim.u32_or: pr(Nt.Prim.u32_or{}); \{Nt.Prim.u32_xor: pr(Nt.Prim.u32_xor{});
  \{Nt.Prim.u32_not: pr(Nt.Prim.u32_not{}); \{Nt.Prim.u32_inc: pr(Nt.Prim.u32_inc{});
  \{Nt.Prim.u32_shl: P.mask.b(Nat.is_eq(idx, 2n), pr(Nt.Prim.u32_shl{}));
  \{Nt.Prim.u32_shr: P.mask.b(Nat.is_eq(idx, 3n), pr(Nt.Prim.u32_shr{}));
  \{Nt.Prim.u32_shln: pr(Nt.Prim.u32_shln{}); \{Nt.Prim.u32_shrn: pr(Nt.Prim.u32_shrn{}); \{Nt.Prim.u32_to_nat: pr(Nt.Prim.u32_to_nat{});
  \{Nt.Prim.u32_count: c => pr(Nt.Prim.u32_count{c}); \{Nt.Prim.u32_from_nat: pr(Nt.Prim.u32_from_nat{});
  \{Nt.Prim.u32_fit: n => pr(Nt.Prim.u32_fit{n}); \{Nt.Prim.word_u32: n => pr(Nt.Prim.word_u32{n});
  \{Nt.Prim.word_nat: n => pr(Nt.Prim.word_nat{n}); \{Nt.Prim.u32_word: pr(Nt.Prim.u32_word{});
  \{Nt.Prim.word_tail: n => pr(Nt.Prim.word_tail{n}); \{Nt.Prim.f32: o => pr(Nt.Prim.f32{o}); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def Prim.Hit(idx: Nat, G: Nt.Prim -> Type) -> Type:
  match idx:
    case 0n: G(Nt.Prim.nat_pred{})
    case 1n: G(Nt.Prim.u32_sub{})
    case 2n: G(Nt.Prim.u32_shl{})
    case 3n: G(Nt.Prim.u32_shr{})
    case _: Unit

def prim.dead(+p: Nt.Prim, -pr: Nt.Prim -> Bool, -G: Nt.Prim -> Type, h: {pr(p) == True{} : Bool}, ec: {pr(p) == False{} : Bool}) -> G(p):
  K.ff(G(p), (%ec : {_ == True{} : Bool}; h))

def prim.at(+idx: Nat, b: Nt.Prim, -pr: Nt.Prim -> Bool, -G: Nt.Prim -> Type,
  h: {pr(b) == True{} : Bool},
  e: {prim.mask(idx, pr) == prim.no() : Nt.Prim -> Bool},
  hit: Prim.Hit(idx, G)) -> G(b):
  match b:
    case Nt.Prim.nat_pred{}:
      P.at.b(idx, 0n, pr(Nt.Prim.nat_pred{}), G(Nt.Prim.nat_pred{}), n => Prim.Hit(n, G), h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.nat_pred{}), prim.mask(idx, pr), prim.no(), e), hit, x => _ => x)
    case Nt.Prim.u32_sub{}:
      P.at.b(idx, 1n, pr(Nt.Prim.u32_sub{}), G(Nt.Prim.u32_sub{}), n => Prim.Hit(n, G), h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_sub{}), prim.mask(idx, pr), prim.no(), e), hit, x => _ => x)
    case Nt.Prim.u32_shl{}:
      P.at.b(idx, 2n, pr(Nt.Prim.u32_shl{}), G(Nt.Prim.u32_shl{}), n => Prim.Hit(n, G), h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_shl{}), prim.mask(idx, pr), prim.no(), e), hit, x => _ => x)
    case Nt.Prim.u32_shr{}:
      P.at.b(idx, 3n, pr(Nt.Prim.u32_shr{}), G(Nt.Prim.u32_shr{}), n => Prim.Hit(n, G), h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_shr{}), prim.mask(idx, pr), prim.no(), e), hit, x => _ => x)
    case Nt.Prim.nat_add{}: prim.dead(Nt.Prim.nat_add{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.nat_add{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.nat_sub{}: prim.dead(Nt.Prim.nat_sub{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.nat_sub{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.nat_mul{}: prim.dead(Nt.Prim.nat_mul{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.nat_mul{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.nat_double{}: prim.dead(Nt.Prim.nat_double{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.nat_double{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.nat_div{}: prim.dead(Nt.Prim.nat_div{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.nat_div{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.nat_mod{}: prim.dead(Nt.Prim.nat_mod{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.nat_mod{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.u32_add{}: prim.dead(Nt.Prim.u32_add{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_add{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.u32_mul{}: prim.dead(Nt.Prim.u32_mul{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_mul{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.u32_div{}: prim.dead(Nt.Prim.u32_div{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_div{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.u32_mod{}: prim.dead(Nt.Prim.u32_mod{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_mod{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.u32_and{}: prim.dead(Nt.Prim.u32_and{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_and{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.u32_or{}: prim.dead(Nt.Prim.u32_or{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_or{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.u32_xor{}: prim.dead(Nt.Prim.u32_xor{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_xor{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.u32_not{}: prim.dead(Nt.Prim.u32_not{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_not{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.u32_inc{}: prim.dead(Nt.Prim.u32_inc{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_inc{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.u32_shln{}: prim.dead(Nt.Prim.u32_shln{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_shln{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.u32_shrn{}: prim.dead(Nt.Prim.u32_shrn{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_shrn{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.u32_to_nat{}: prim.dead(Nt.Prim.u32_to_nat{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_to_nat{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.u32_count{+c}: prim.dead(Nt.Prim.u32_count{c}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_count{c}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.u32_from_nat{}: prim.dead(Nt.Prim.u32_from_nat{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_from_nat{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.u32_fit{+n}: prim.dead(Nt.Prim.u32_fit{n}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_fit{n}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.word_u32{+n}: prim.dead(Nt.Prim.word_u32{n}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.word_u32{n}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.word_nat{+n}: prim.dead(Nt.Prim.word_nat{n}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.word_nat{n}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.u32_word{}: prim.dead(Nt.Prim.u32_word{}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.u32_word{}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.word_tail{+n}: prim.dead(Nt.Prim.word_tail{n}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.word_tail{n}), prim.mask(idx, pr), prim.no(), e))
    case Nt.Prim.f32{+o}: prim.dead(Nt.Prim.f32{o}, pr, G, h, Equal.cong(Nt.Prim -> Bool, Bool, f => f(Nt.Prim.f32{o}), prim.mask(idx, pr), prim.no(), e))

def prim(a: Nt.Prim, b: Nt.Prim, +h: {Sl.Prim.same(a, b) == True{} : Bool}) -> {a == b : Nt.Prim}:
  match a:
    case Nt.Prim.nat_pred{}: prim.at(0n, b, q => Sl.Prim.same(Nt.Prim.nat_pred{}, q), q => {Nt.Prim.nat_pred{} == q : Nt.Prim}, h, {==}, {==})
    case Nt.Prim.u32_sub{}: prim.at(1n, b, q => Sl.Prim.same(Nt.Prim.u32_sub{}, q), q => {Nt.Prim.u32_sub{} == q : Nt.Prim}, h, {==}, {==})
    case Nt.Prim.u32_shl{}: prim.at(2n, b, q => Sl.Prim.same(Nt.Prim.u32_shl{}, q), q => {Nt.Prim.u32_shl{} == q : Nt.Prim}, h, {==}, {==})
    case Nt.Prim.u32_shr{}: prim.at(3n, b, q => Sl.Prim.same(Nt.Prim.u32_shr{}, q), q => {Nt.Prim.u32_shr{} == q : Nt.Prim}, h, {==}, {==})
    case Nt.Prim.nat_add{}: K.ff({Nt.Prim.nat_add{} == b : Nt.Prim}, h)
    case Nt.Prim.nat_sub{}: K.ff({Nt.Prim.nat_sub{} == b : Nt.Prim}, h)
    case Nt.Prim.nat_mul{}: K.ff({Nt.Prim.nat_mul{} == b : Nt.Prim}, h)
    case Nt.Prim.nat_double{}: K.ff({Nt.Prim.nat_double{} == b : Nt.Prim}, h)
    case Nt.Prim.nat_div{}: K.ff({Nt.Prim.nat_div{} == b : Nt.Prim}, h)
    case Nt.Prim.nat_mod{}: K.ff({Nt.Prim.nat_mod{} == b : Nt.Prim}, h)
    case Nt.Prim.u32_add{}: K.ff({Nt.Prim.u32_add{} == b : Nt.Prim}, h)
    case Nt.Prim.u32_mul{}: K.ff({Nt.Prim.u32_mul{} == b : Nt.Prim}, h)
    case Nt.Prim.u32_div{}: K.ff({Nt.Prim.u32_div{} == b : Nt.Prim}, h)
    case Nt.Prim.u32_mod{}: K.ff({Nt.Prim.u32_mod{} == b : Nt.Prim}, h)
    case Nt.Prim.u32_and{}: K.ff({Nt.Prim.u32_and{} == b : Nt.Prim}, h)
    case Nt.Prim.u32_or{}: K.ff({Nt.Prim.u32_or{} == b : Nt.Prim}, h)
    case Nt.Prim.u32_xor{}: K.ff({Nt.Prim.u32_xor{} == b : Nt.Prim}, h)
    case Nt.Prim.u32_not{}: K.ff({Nt.Prim.u32_not{} == b : Nt.Prim}, h)
    case Nt.Prim.u32_inc{}: K.ff({Nt.Prim.u32_inc{} == b : Nt.Prim}, h)
    case Nt.Prim.u32_shln{}: K.ff({Nt.Prim.u32_shln{} == b : Nt.Prim}, h)
    case Nt.Prim.u32_shrn{}: K.ff({Nt.Prim.u32_shrn{} == b : Nt.Prim}, h)
    case Nt.Prim.u32_to_nat{}: K.ff({Nt.Prim.u32_to_nat{} == b : Nt.Prim}, h)
    case Nt.Prim.u32_count{+c}: K.ff({Nt.Prim.u32_count{c} == b : Nt.Prim}, h)
    case Nt.Prim.u32_from_nat{}: K.ff({Nt.Prim.u32_from_nat{} == b : Nt.Prim}, h)
    case Nt.Prim.u32_fit{+n}: K.ff({Nt.Prim.u32_fit{n} == b : Nt.Prim}, h)
    case Nt.Prim.word_u32{+n}: K.ff({Nt.Prim.word_u32{n} == b : Nt.Prim}, h)
    case Nt.Prim.word_nat{+n}: K.ff({Nt.Prim.word_nat{n} == b : Nt.Prim}, h)
    case Nt.Prim.u32_word{}: K.ff({Nt.Prim.u32_word{} == b : Nt.Prim}, h)
    case Nt.Prim.word_tail{+n}: K.ff({Nt.Prim.word_tail{n} == b : Nt.Prim}, h)
    case Nt.Prim.f32{+o}: K.ff({Nt.Prim.f32{o} == b : Nt.Prim}, h)

def op.pick.lt(+a1: Fl.Atom, +b1: Fl.Atom, +x1: Fl.Atom, +y1: Fl.Atom, r2: Nt.Rel, +a2: Fl.Atom, +b2: Fl.Atom, +x2: Fl.Atom, +y2: Fl.Atom, +h: {Sl.Op.same(Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1}, Fl.Op.pick{r2, a2, b2, x2, y2}) == True{} : Bool}) -> {Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{r2, a2, b2, x2, y2} : Fl.Op}:
  match r2:
    case Nt.Rel.lt{}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2)), h)) : {Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.lt{}, _, b2, x2, y2} : Fl.Op}
      %atom(b1, b2, K.and.l(Sl.Atom.same(b1, b2), Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2)), h))) : {Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.lt{}, a1, _, x2, y2} : Fl.Op}
      %atom(x1, x2, K.and.l(Sl.Atom.same(x1, x2), Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(b1, b2), Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2)), h)))) : {Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.lt{}, a1, b1, _, y2} : Fl.Op}
      %atom(y1, y2, K.and.r(Sl.Atom.same(x1, x2), Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(b1, b2), Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2)), h)))) : {Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, _} : Fl.Op}
      {==}
    case Nt.Rel.eq{}: K.ff({Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.eq{}, a2, b2, x2, y2} : Fl.Op}, h)
    case Nt.Rel.bit{}: K.ff({Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.bit{}, a2, b2, x2, y2} : Fl.Op}, h)

def op(a: Fl.Op, b: Fl.Op, +h: {Sl.Op.same(a, b) == True{} : Bool}) -> {a == b : Fl.Op}:
  match a:
    case Fl.Op.ctor{+k1, +as1}:
      Vf.op.at(2n, b, q => Sl.Op.same(Fl.Op.ctor{k1, as1}, q), q => {Fl.Op.ctor{k1, as1} == q : Fl.Op}, h, {==},
        k2 => as2 => h0 =>
          (%Np.same.eq(k1, k2, K.and.l(Nm.Name.same(k1, k2), Sl.Atoms.same(as1, as2), h0)) : {Fl.Op.ctor{k1, as1} == Fl.Op.ctor{_, as2} : Fl.Op};
          %atoms(as1, as2, K.and.r(Nm.Name.same(k1, k2), Sl.Atoms.same(as1, as2), h0)) : {Fl.Op.ctor{k1, as1} == Fl.Op.ctor{k1, _} : Fl.Op}; {==}))
    case Fl.Op.prim{+p1, +a1, +b1}:
      Vf.op.at(5n, b, q => Sl.Op.same(Fl.Op.prim{p1, a1, b1}, q), q => {Fl.Op.prim{p1, a1, b1} == q : Fl.Op}, h, {==},
        p2 => a2 => b2 => h0 =>
          (%prim(p1, p2, K.and.l(Sl.Prim.same(p1, p2), Sl.Atom.same(a1, a2) && Sl.Atom.same(b1, b2), h0)) : {Fl.Op.prim{p1, a1, b1} == Fl.Op.prim{_, a2, b2} : Fl.Op};
          %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2), K.and.r(Sl.Prim.same(p1, p2), Sl.Atom.same(a1, a2) && Sl.Atom.same(b1, b2), h0))) : {Fl.Op.prim{p1, a1, b1} == Fl.Op.prim{p1, _, b2} : Fl.Op};
          %atom(b1, b2, K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2), K.and.r(Sl.Prim.same(p1, p2), Sl.Atom.same(a1, a2) && Sl.Atom.same(b1, b2), h0))) : {Fl.Op.prim{p1, a1, b1} == Fl.Op.prim{p1, a1, _} : Fl.Op}; {==}))
    case Fl.Op.pick{Nt.Rel.lt{}, +a1, +b1, +x1, +y1}:
      Vf.op.at(6n, b, q => Sl.Op.same(Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1}, q), q => {Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == q : Fl.Op}, h, {==},
        r2 => a2 => b2 => x2 => y2 => h0 => op.pick.lt(a1, b1, x1, y1, r2, a2, b2, x2, y2, h0))
    case Fl.Op.pick{Nt.Rel.eq{}, +a1, +b1, +x1, +y1}: K.ff({Fl.Op.pick{Nt.Rel.eq{}, a1, b1, x1, y1} == b : Fl.Op}, h)
    case Fl.Op.pick{Nt.Rel.bit{}, +a1, +b1, +x1, +y1}: K.ff({Fl.Op.pick{Nt.Rel.bit{}, a1, b1, x1, y1} == b : Fl.Op}, h)
    case Fl.Op.tup{+q1, +a1, +b1}: K.ff({Fl.Op.tup{q1, a1, b1} == b : Fl.Op}, h)
    case Fl.Op.con{+a1, +b1}: K.ff({Fl.Op.con{a1, b1} == b : Fl.Op}, h)
    case Fl.Op.fun{+f1, +as1}: K.ff({Fl.Op.fun{f1, as1} == b : Fl.Op}, h)
    case Fl.Op.exp{+f1, +as1}: K.ff({Fl.Op.exp{f1, as1} == b : Fl.Op}, h)
    case Fl.Op.whole{+x1}: K.ff({Fl.Op.whole{x1} == b : Fl.Op}, h)

def code.num.u32(+a1: Fl.Atom, +h1: Fl.Code, +m1: Fl.Code, t2: Nt.Num, +a2: Fl.Atom, +h2: Fl.Code, +m2: Fl.Code,
  +h: {Sl.Code.same(Fl.Code.num{Nt.Num.u32{}, a1, h1, m1}, Fl.Code.num{t2, a2, h2, m2}) == True{} : Bool},
  rec_h: {Sl.Code.same(h1, h2) == True{} : Bool} -> {h1 == h2 : Fl.Code},
  rec_m: {Sl.Code.same(m1, m2) == True{} : Bool} -> {m1 == m2 : Fl.Code}) -> {Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == Fl.Code.num{t2, a2, h2, m2} : Fl.Code}:
  match t2:
    case Nt.Num.u32{}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), h)) : {Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == Fl.Code.num{Nt.Num.u32{}, _, h2, m2} : Fl.Code}
      %rec_h(K.and.l(Sl.Code.same(h1, h2), Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), h))) : {Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == Fl.Code.num{Nt.Num.u32{}, a1, _, m2} : Fl.Code}
      %rec_m(K.and.r(Sl.Code.same(h1, h2), Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), h))) : {Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == Fl.Code.num{Nt.Num.u32{}, a1, h1, _} : Fl.Code}
      {==}
    case Nt.Num.nat{}: K.ff({Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == Fl.Code.num{Nt.Num.nat{}, a2, h2, m2} : Fl.Code}, h)
    case Nt.Num.word{+n2}: K.ff({Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == Fl.Code.num{Nt.Num.word{n2}, a2, h2, m2} : Fl.Code}, h)

def code.test.eq(+a1: Fl.Atom, +b1: Fl.Atom, +h1: Fl.Code, +m1: Fl.Code, r2: Nt.Rel, +a2: Fl.Atom, +b2: Fl.Atom, +h2: Fl.Code, +m2: Fl.Code,
  +h: {Sl.Code.same(Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1}, Fl.Code.test{r2, a2, b2, h2, m2}) == True{} : Bool},
  rec_h: {Sl.Code.same(h1, h2) == True{} : Bool} -> {h1 == h2 : Fl.Code},
  rec_m: {Sl.Code.same(m1, m2) == True{} : Bool} -> {m1 == m2 : Fl.Code}) -> {Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{r2, a2, b2, h2, m2} : Fl.Code}:
  match r2:
    case Nt.Rel.eq{}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2)), h)) : {Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.eq{}, _, b2, h2, m2} : Fl.Code}
      %atom(b1, b2, K.and.l(Sl.Atom.same(b1, b2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2)), h))) : {Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.eq{}, a1, _, h2, m2} : Fl.Code}
      %rec_h(K.and.l(Sl.Code.same(h1, h2), Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(b1, b2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2)), h)))) : {Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.eq{}, a1, b1, _, m2} : Fl.Code}
      %rec_m(K.and.r(Sl.Code.same(h1, h2), Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(b1, b2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2)), h)))) : {Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, _} : Fl.Code}
      {==}
    case Nt.Rel.lt{}: K.ff({Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.lt{}, a2, b2, h2, m2} : Fl.Code}, h)
    case Nt.Rel.bit{}: K.ff({Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.bit{}, a2, b2, h2, m2} : Fl.Code}, h)

def code(a: Fl.Code, b: Fl.Code, +h: {Sl.Code.same(a, b) == True{} : Bool}) -> {a == b : Fl.Code}:
  match a:
    case Fl.Code.op{+o1, +c1}:
      Vf.code.at(0n, b, q => Sl.Code.same(Fl.Code.op{o1, c1}, q), q => {Fl.Code.op{o1, c1} == q : Fl.Code}, h, {==},
        o2 => c2 => h0 =>
          (%op(o1, o2, K.and.l(Sl.Op.same(o1, o2), Sl.Code.same(c1, c2), h0)) : {Fl.Code.op{o1, c1} == Fl.Code.op{_, c2} : Fl.Code};
          %code(c1, c2, K.and.r(Sl.Op.same(o1, o2), Sl.Code.same(c1, c2), h0)) : {Fl.Code.op{o1, c1} == Fl.Code.op{o1, _} : Fl.Code}; {==}))
    case Fl.Code.push{+f1, +as1, +c1}:
      Vf.code.at(1n, b, q => Sl.Code.same(Fl.Code.push{f1, as1, c1}, q), q => {Fl.Code.push{f1, as1, c1} == q : Fl.Code}, h, {==},
        f2 => as2 => c2 => h0 =>
          (%Sam.fn.eq(f1, f2, K.and.l(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2) && Sl.Code.same(c1, c2), h0)) : {Fl.Code.push{f1, as1, c1} == Fl.Code.push{_, as2, c2} : Fl.Code};
          %atoms(as1, as2, K.and.l(Sl.Atoms.same(as1, as2), Sl.Code.same(c1, c2), K.and.r(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2) && Sl.Code.same(c1, c2), h0))) : {Fl.Code.push{f1, as1, c1} == Fl.Code.push{f1, _, c2} : Fl.Code};
          %code(c1, c2, K.and.r(Sl.Atoms.same(as1, as2), Sl.Code.same(c1, c2), K.and.r(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2) && Sl.Code.same(c1, c2), h0))) : {Fl.Code.push{f1, as1, c1} == Fl.Code.push{f1, as1, _} : Fl.Code}; {==}))
    case Fl.Code.data{+a1, +c1}:
      Vf.code.at(6n, b, q => Sl.Code.same(Fl.Code.data{a1, c1}, q), q => {Fl.Code.data{a1, c1} == q : Fl.Code}, h, {==},
        a2 => c2 => h0 =>
          (%atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Code.same(c1, c2), h0)) : {Fl.Code.data{a1, c1} == Fl.Code.data{_, c2} : Fl.Code};
          %code(c1, c2, K.and.r(Sl.Atom.same(a1, a2), Sl.Code.same(c1, c2), h0)) : {Fl.Code.data{a1, c1} == Fl.Code.data{a1, _} : Fl.Code}; {==}))
    case Fl.Code.norm{+a1, +c1}:
      Vf.code.at(9n, b, q => Sl.Code.same(Fl.Code.norm{a1, c1}, q), q => {Fl.Code.norm{a1, c1} == q : Fl.Code}, h, {==},
        a2 => c2 => h0 =>
          (%atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Code.same(c1, c2), h0)) : {Fl.Code.norm{a1, c1} == Fl.Code.norm{_, c2} : Fl.Code};
          %code(c1, c2, K.and.r(Sl.Atom.same(a1, a2), Sl.Code.same(c1, c2), h0)) : {Fl.Code.norm{a1, c1} == Fl.Code.norm{a1, _} : Fl.Code}; {==}))
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1}:
      Vf.code.at(10n, b, q => Sl.Code.same(Fl.Code.arm{a1, k1, n1, h1, o1, m1}, q), q => {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == q : Fl.Code}, h, {==},
        a2 => k2 => n2 => h2 => o2 => m2 => h0 =>
          (%atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h0)) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{_, k2, n2, h2, o2, m2} : Fl.Code};
          %Np.same.eq(k1, k2, K.and.l(Nm.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h0))) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{a1, _, n2, h2, o2, m2} : Fl.Code};
          %K.eq.nat(n1, n2, K.and.l(Nat.is_eq(n1, n2), Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)), K.and.r(Nm.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h0)))) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{a1, k1, _, h2, o2, m2} : Fl.Code};
          %code(h1, h2, K.and.l(Sl.Code.same(h1, h2), Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2), K.and.r(Nat.is_eq(n1, n2), Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)), K.and.r(Nm.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h0))))) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{a1, k1, n1, _, o2, m2} : Fl.Code};
          %code(o1, o2, K.and.l(Sl.Code.same(o1, o2), Sl.Code.same(m1, m2), K.and.r(Sl.Code.same(h1, h2), Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2), K.and.r(Nat.is_eq(n1, n2), Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)), K.and.r(Nm.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h0)))))) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{a1, k1, n1, h1, _, m2} : Fl.Code};
          %code(m1, m2, K.and.r(Sl.Code.same(o1, o2), Sl.Code.same(m1, m2), K.and.r(Sl.Code.same(h1, h2), Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2), K.and.r(Nat.is_eq(n1, n2), Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)), K.and.r(Nm.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Nm.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h0)))))) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{a1, k1, n1, h1, o1, _} : Fl.Code}; {==}))
    case Fl.Code.num{Nt.Num.u32{}, +a1, +h1, +m1}:
      Vf.code.at(12n, b, q => Sl.Code.same(Fl.Code.num{Nt.Num.u32{}, a1, h1, m1}, q), q => {Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == q : Fl.Code}, h, {==},
        t2 => a2 => h2 => m2 => h0 => code.num.u32(a1, h1, m1, t2, a2, h2, m2, h0, e => code(h1, h2, e), e => code(m1, m2, e)))
    case Fl.Code.num{Nt.Num.nat{}, +a1, +h1, +m1}: K.ff({Fl.Code.num{Nt.Num.nat{}, a1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.word{+n1}, +a1, +h1, +m1}: K.ff({Fl.Code.num{Nt.Num.word{n1}, a1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.eq{}, +a1, +b1, +h1, +m1}:
      Vf.code.at(13n, b, q => Sl.Code.same(Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1}, q), q => {Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == q : Fl.Code}, h, {==},
        r2 => a2 => b2 => h2 => m2 => h0 => code.test.eq(a1, b1, h1, m1, r2, a2, b2, h2, m2, h0, e => code(h1, h2, e), e => code(m1, m2, e)))
    case Fl.Code.test{Nt.Rel.lt{}, +a1, +b1, +h1, +m1}: K.ff({Fl.Code.test{Nt.Rel.lt{}, a1, b1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.bit{}, +a1, +b1, +h1, +m1}: K.ff({Fl.Code.test{Nt.Rel.bit{}, a1, b1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.ret{+a1}:
      Vf.code.at(17n, b, q => Sl.Code.same(Fl.Code.ret{a1}, q), q => {Fl.Code.ret{a1} == q : Fl.Code}, h, {==},
        a2 => h0 => (%atom(a1, a2, h0) : {Fl.Code.ret{a1} == Fl.Code.ret{_} : Fl.Code}; {==}))
    case Fl.Code.jump{+f1, +as1}:
      Vf.code.at(21n, b, q => Sl.Code.same(Fl.Code.jump{f1, as1}, q), q => {Fl.Code.jump{f1, as1} == q : Fl.Code}, h, {==},
        f2 => as2 => h0 =>
          (%Sam.fn.eq(f1, f2, K.and.l(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2), h0)) : {Fl.Code.jump{f1, as1} == Fl.Code.jump{_, as2} : Fl.Code};
          %atoms(as1, as2, K.and.r(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2), h0)) : {Fl.Code.jump{f1, as1} == Fl.Code.jump{f1, _} : Fl.Code}; {==}))
    case Fl.Code.stuck{}:
      Vf.code.at(23n, b, q => Sl.Code.same(Fl.Code.stuck{}, q), q => {Fl.Code.stuck{} == q : Fl.Code}, h, {==}, _ => {==})
    case Fl.Code.open{+a1, +c1}: K.ff({Fl.Code.open{a1, c1} == b : Fl.Code}, h)
    case Fl.Code.split{+d1, +a1, +c1}: K.ff({Fl.Code.split{d1, a1, c1} == b : Fl.Code}, h)
    case Fl.Code.unpair{+a1, +c1}: K.ff({Fl.Code.unpair{a1, c1} == b : Fl.Code}, h)
    case Fl.Code.pair{+d1, +a1, +c1}: K.ff({Fl.Code.pair{d1, a1, c1} == b : Fl.Code}, h)
    case Fl.Code.rfl{+a1, +c1}: K.ff({Fl.Code.rfl{a1, c1} == b : Fl.Code}, h)
    case Fl.Code.mat{+a1, +k1, +h1, +m1}: K.ff({Fl.Code.mat{a1, k1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.more{+a1, +h1, +m1}: K.ff({Fl.Code.more{a1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1}: K.ff({Fl.Code.len{a1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1}: K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1}: K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.eval{+a1}: K.ff({Fl.Code.eval{a1} == b : Fl.Code}, h)
    case Fl.Code.app{+d1, +f1, +x1}: K.ff({Fl.Code.app{d1, f1, x1} == b : Fl.Code}, h)
    case Fl.Code.apply{+t1, +f1, +p1}: K.ff({Fl.Code.apply{t1, f1, p1} == b : Fl.Code}, h)
    case Fl.Code.min{+a1, +b1}: K.ff({Fl.Code.min{a1, b1} == b : Fl.Code}, h)
