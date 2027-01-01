# The answer of the driver with which the host of the model gives what the host of the lane gave
# ==============================================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../shared/proofs/word.bend as Wp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ./lanes_walk_reads.bend as Wr
import ./lanes_like_host.bend as Lh

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# from p pages to q, when the program asked for y more. None: nothing came
def Gift.if(same: Bool, +p: U32, +y: U32, +q: U32) -> Maybe<&2, Nat>:
  Bool.pick(Maybe<&2, Nat>, same, None{}, Some{Nat.sub(U32.to_nat(q), Nat.add(U32.to_nat(p), U32.to_nat(y)))})

def Gift(+p: U32, +y: U32, +q: U32) -> Maybe<&2, Nat>:
  Gift.if(U32.is_eq(p, q), p, y, q)

def least(a: Nat, b: Nat, h: Gc.Le(a, b)) -> {Sv.Spirv.least(a, b) == a : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n++p 0n:
      K.ff({Sv.Spirv.least(1n+p, 0n) == 1n+p : Nat}, h)
    case 1n++p 1n++q:
      Equal.cong(Nat, Nat, x => 1n+x, Sv.Spirv.least(p, q), p, least(p, q, h))

def lt.self(a: Nat) -> {Nat.is_lt(a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      lt.self(p)

def lt.no.if(b: Bool, +a: Nat, +c: Nat, +e: {Nat.is_lt(a, c) == b : Bool}, h: Gc.Le(c, a)) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(a, a), False{}, Equal.sym(Bool, Nat.is_lt(a, a), True{}, K.lt.le.lt(a, c, a, e, h)), lt.self(a)))

def lt.no(+a: U32, +b: U32, +h: Gc.Le(U32.to_nat(b), U32.to_nat(a))) -> {U32.is_lt(a, b) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), False{}, Na.lt.to(a, b), lt.no.if(Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(a), U32.to_nat(b), {==}, h))

def back(+u: U32) -> {Gr.U(U32.to_nat(u)) == u : U32}:
  (%Nm.u32.from(U32.to_nat(u)) : {_ == u : U32}; U.back(u))

# p + (y + k) is q, which is no more than most
def sums(+p: U32, +y: U32, +k: Nat, +q: U32, +e: {Nat.add(U32.to_nat(p), Nat.add(U32.to_nat(y), k)) == U32.to_nat(q) : Nat}) -> {U32.add(p, U32.add(y, U32.from_nat(k))) == q : U32}:
  +n = {Nat.add(U32.to_nat(p), Nat.add(U32.to_nat(y), k)) : Nat}
  +a = {Gr.nat(U32.to_nat(p), Nat.add(U32.to_nat(y), k)) : {Gr.U(n) == U32.add(Gr.U(U32.to_nat(p)), Gr.U(Nat.add(U32.to_nat(y), k))) : U32}}
  +b = {(%Gr.nat(U32.to_nat(y), k) : {Gr.U(n) == U32.add(Gr.U(U32.to_nat(p)), _) : U32}; a) : {Gr.U(n) == U32.add(Gr.U(U32.to_nat(p)), U32.add(Gr.U(U32.to_nat(y)), Gr.U(k))) : U32}}
  +c = {(%back(p) : {Gr.U(n) == U32.add(_, U32.add(Gr.U(U32.to_nat(y)), Gr.U(k))) : U32}; b) : {Gr.U(n) == U32.add(p, U32.add(Gr.U(U32.to_nat(y)), Gr.U(k))) : U32}}
  +d = {(%back(y) : {Gr.U(n) == U32.add(p, U32.add(_, Gr.U(k))) : U32}; c) : {Gr.U(n) == U32.add(p, U32.add(y, Gr.U(k))) : U32}}
  (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), Nm.u32.from(k)) : {U32.add(p, U32.add(y, _)) == q : U32};
    Equal.trans(U32, U32.add(p, U32.add(y, Gr.U(k))), Gr.U(n), q, Equal.sym(U32, Gr.U(n), U32.add(p, U32.add(y, Gr.U(k))), d), (%Equal.sym(Nat, n, U32.to_nat(q), e) : {Gr.U(_) == q : U32}; back(q))))

def some.in(+k: Nat, +p: U32, +y: U32, +q: U32, +most: U32, +a: {U32.is_le(p, most) == True{} : Bool}, +b: {U32.is_lt(U32.sub(most, p), y) == False{} : Bool}, +l: {Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, p), y))) == k : Nat}, +e: {Nat.add(U32.to_nat(p), Nat.add(U32.to_nat(y), k)) == U32.to_nat(q) : Nat}) ->
  {Sv.Spirv.grown(Some{k}, p, y, most) == q : U32}:
  (%Equal.sym(Bool, U32.is_le(p, most), True{}, a) : {Bool.pick(U32, _, Bool.pick(U32, U32.is_lt(U32.sub(most, p), y), p, U32.add(p, U32.add(y, U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, p), y))))))), p) == q : U32};
    (%Equal.sym(Bool, U32.is_lt(U32.sub(most, p), y), False{}, b) : {Bool.pick(U32, _, p, U32.add(p, U32.add(y, U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, p), y))))))) == q : U32};
      (%Equal.sym(Nat, Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, p), y))), k, l) : {U32.add(p, U32.add(y, U32.from_nat(_))) == q : U32}; sums(p, y, k, q, e))))

def some(+k: Nat, +p: U32, +y: U32, +q: U32, +most: U32, +e: {Nat.add(U32.to_nat(p), Nat.add(U32.to_nat(y), k)) == U32.to_nat(q) : Nat}, +m: Yes(U32.is_le(q, most))) -> {Sv.Spirv.grown(Some{k}, p, y, most) == q : U32}:
  +lm = {(%Equal.sym(Nat, Nat.add(U32.to_nat(p), Nat.add(U32.to_nat(y), k)), U32.to_nat(q), e) : Gc.Le(_, U32.to_nat(most)); Q.le.nat(q, most, m)) : Gc.Le(Nat.add(U32.to_nat(p), Nat.add(U32.to_nat(y), k)), U32.to_nat(most))}
  +lp = {Lh.le.of.nat(p, most, K.le.trans(U32.to_nat(p), Nat.add(U32.to_nat(p), Nat.add(U32.to_nat(y), k)), U32.to_nat(most), K.le.add(U32.to_nat(p), Nat.add(U32.to_nat(y), k)), lm)) : Yes(U32.is_le(p, most))}
  +r1 = {(%Equal.sym(Nat, U32.to_nat(U32.sub(most, p)), Nat.sub(U32.to_nat(most), U32.to_nat(p)), Wp.u32.sub.to_nat(most, p, lp)) : Gc.Le(Nat.add(U32.to_nat(y), k), _); Wr.down(U32.to_nat(p), Nat.add(U32.to_nat(y), k), U32.to_nat(most), lm)) : Gc.Le(Nat.add(U32.to_nat(y), k), U32.to_nat(U32.sub(most, p)))}
  +ly = {K.le.trans(U32.to_nat(y), Nat.add(U32.to_nat(y), k), U32.to_nat(U32.sub(most, p)), K.le.add(U32.to_nat(y), k), r1) : Gc.Le(U32.to_nat(y), U32.to_nat(U32.sub(most, p)))}
  +r2 = {(%Equal.sym(Nat, U32.to_nat(U32.sub(U32.sub(most, p), y)), Nat.sub(U32.to_nat(U32.sub(most, p)), U32.to_nat(y)), Wp.u32.sub.to_nat(U32.sub(most, p), y, Lh.le.of.nat(y, U32.sub(most, p), ly))) : Gc.Le(k, _); Wr.down(U32.to_nat(y), k, U32.to_nat(U32.sub(most, p)), r1)) : Gc.Le(k, U32.to_nat(U32.sub(U32.sub(most, p), y)))}
  some.in(k, p, y, q, most, lp, lt.no(U32.sub(most, p), y, ly), least(k, U32.to_nat(U32.sub(U32.sub(most, p), y)), r2), e)

def none(-G: Type, +p: U32, +q: U32, +e: {U32.is_eq(p, q) == False{} : Bool}, h: {p == q : U32}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, U32.is_eq(p, q), False{}, (%h : {True{} == U32.is_eq(p, _) : Bool}; Equal.sym(Bool, U32.is_eq(p, p), True{}, Q.eq.same(p))), e))

def gift.if(s: Bool, +p: U32, +y: U32, +q: U32, +most: U32, +e: {U32.is_eq(p, q) == s : Bool}, +m: Yes(U32.is_le(q, most)), h: Gc.Alt({p == q : U32}, Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q)))) -> {Sv.Spirv.grown(Gift.if(s, p, y, q), p, y, most) == q : U32}:
  match s h:
    case True{} _:
      Q.eq.of(p, q, e)
    case False{} Inl{x}:
      none({Sv.Spirv.grown(Gift.if(False{}, p, y, q), p, y, most) == q : U32}, p, q, e, x)
    case False{} Inr{l}:
      +k = {Nat.sub(U32.to_nat(q), Nat.add(U32.to_nat(p), U32.to_nat(y))) : Nat}
      some(k, p, y, q, most, Equal.trans(Nat, Nat.add(U32.to_nat(p), Nat.add(U32.to_nat(y), k)), Nat.add(Nat.add(U32.to_nat(p), U32.to_nat(y)), k), U32.to_nat(q), Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat(p), U32.to_nat(y)), k), Nat.add(U32.to_nat(p), Nat.add(U32.to_nat(y), k)), K.add.assoc(U32.to_nat(p), U32.to_nat(y), k)),
        K.le.sub(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q), l)), m)

# LEMMA
def gift(+p: U32, +y: U32, +q: U32, +most: U32, +m: Yes(U32.is_le(q, most)), h: Gc.Alt({p == q : U32}, Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q)))) -> {Sv.Spirv.grown(Gift(p, y, q), p, y, most) == q : U32}:
  gift.if(U32.is_eq(p, q), p, y, q, most, {==}, m, h)
