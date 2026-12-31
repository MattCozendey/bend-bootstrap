# Prims: how many bits of a U32 are so
# ====================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./kit.bend as K
import ./ctx.bend as C
import ./walk.bend as W
import ./expr.bend as E
import ./good.bend as G
import ./plain.bend as P
import ./nat.bend as Nt
import ./u32.bend as U
import ./divide.bend as Dv
import ./ids.bend as I
import ../../../Shared/proofs/nums.bend as Nu

# One of the defs that a primitive calls
# --------------------------------------

def has(ps: List<&2, Pm.Prim>, i: Nat) -> Bool:
  match ps i:
    case Nil{} _:
      False{}
    case Con{_, _} 0n:
      True{}
    case Con{_, rest} 1n+j:
      has(rest, j)

def us(p: Pm.Prim) -> List<&2, Pm.Prim>:
  G.us(p)

def pick(ps: List<&2, Pm.Prim>, ns: List<&2, List<&2, Word(8n)>>, i: Nat, -ds: List<&2, Bk.Def>, h: G.Goods(ds, ps, ns), +e: {has(ps, i) == True{} : Bool}) -> G.Good<ds, I.nth(ps, i), Pm.Names.at(ns, i)>:
  match ps ns i:
    case Con{+p, +ps2} Con{+n, +ns2} 0n:
      (g, _) = h
      g
    case Con{+p, +ps2} Con{+n, +ns2} 1n+j:
      (_, r) = h
      pick(ps2, ns2, j, ds, r, e)
    case Nil{} +ms +j:
      K.ff(G.Good<ds, I.nth(Nil{}, j), Pm.Names.at(ms, j)>, e)
    case Con{+p, +ps2} Nil{} +j:
      Empty.absurd(G.Good<ds, I.nth(Con{p, ps2}, j), Pm.Names.at(Nil{}, j)>, h)

# Constants
# ---------

def lit1(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I0<ds, n, Pm.Prim.u32_lit1{}>) -> E.Cl<ds, n, [], Sp.T.u32(1)>:
  match i:
    case G.I0.mk{hb}:
      E.cl(ds, n, [], Sp.T.u32(1), G.tm(Pm.Prim.u32_lit1{}, [n]), U.u(1), hb, {==}, P.u32(1), {==})

def lit_5(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I0<ds, n, Pm.Prim.u32_lit_5{}>) -> E.Cl<ds, n, [], Sp.T.u32(1431655765)>:
  match i:
    case G.I0.mk{hb}:
      E.cl(ds, n, [], Sp.T.u32(1431655765), G.tm(Pm.Prim.u32_lit_5{}, [n]), U.u(1431655765), hb, {==}, P.u32(1431655765), {==})

def lit_3(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I0<ds, n, Pm.Prim.u32_lit_3{}>) -> E.Cl<ds, n, [], Sp.T.u32(858993459)>:
  match i:
    case G.I0.mk{hb}:
      E.cl(ds, n, [], Sp.T.u32(858993459), G.tm(Pm.Prim.u32_lit_3{}, [n]), U.u(858993459), hb, {==}, P.u32(858993459), {==})

def lit_f(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I0<ds, n, Pm.Prim.u32_lit_f{}>) -> E.Cl<ds, n, [], Sp.T.u32(252645135)>:
  match i:
    case G.I0.mk{hb}:
      E.cl(ds, n, [], Sp.T.u32(252645135), G.tm(Pm.Prim.u32_lit_f{}, [n]), U.u(252645135), hb, {==}, P.u32(252645135), {==})

def lit_01(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I0<ds, n, Pm.Prim.u32_lit_01{}>) -> E.Cl<ds, n, [], Sp.T.u32(16843009)>:
  match i:
    case G.I0.mk{hb}:
      E.cl(ds, n, [], Sp.T.u32(16843009), G.tm(Pm.Prim.u32_lit_01{}, [n]), U.u(16843009), hb, {==}, P.u32(16843009), {==})

def to_u32(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.bool_to_u32{}, n>, b: Bool) -> E.Cl<ds, n, [W.A.l{Sp.T.bool(b)}], Sp.T.u32(Bool.to_u32(b))>:
  match g b:
    case G.Good.mk{+ns, +hb, +hg} False{}:
      +k = Pm.Names.at(ns, 0n)
      E.cl(ds, n, [W.A.l{Sp.T.bool(False{})}], Sp.T.u32(0), G.tm(Pm.Prim.bool_to_u32{}, Con{n, ns}), E.X.f{k, E.X.nil{}, Sp.T.u32(0)}, hb, {==},
        (Unit{}, U.lit0(ds, k, G.i0(ds, k, Pm.Prim.u32_lit0{}, pick(us(Pm.Prim.bool_to_u32{}), ns, 0n, ds, hg, {==}), {==}))), {==})
    case G.Good.mk{+ns, +hb, +hg} True{}:
      +k = Pm.Names.at(ns, 1n)
      E.cl(ds, n, [W.A.l{Sp.T.bool(True{})}], Sp.T.u32(1), G.tm(Pm.Prim.bool_to_u32{}, Con{n, ns}), E.X.f{k, E.X.nil{}, Sp.T.u32(1)}, hb, {==},
        (Unit{}, lit1(ds, k, G.i0(ds, k, Pm.Prim.u32_lit1{}, pick(us(Pm.Prim.bool_to_u32{}), ns, 1n, ds, hg, {==}), {==}))), {==})

# U32.popcount
def popcount(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_popcount{}, n>, +m: U32) -> E.Cl<ds, n, U.u1(m), Sp.T.nat(U32.popcount(m))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +k1 = Pm.Names.at(ns, 0n)
      +k2 = Pm.Names.at(ns, 1n)
      +k3 = Pm.Names.at(ns, 2n)
      +k4 = Pm.Names.at(ns, 3n)
      +k5 = Pm.Names.at(ns, 4n)
      +k6 = Pm.Names.at(ns, 5n)
      +k7 = Pm.Names.at(ns, 6n)
      +k8 = Pm.Names.at(ns, 7n)
      +k9 = Pm.Names.at(ns, 8n)
      +k10 = Pm.Names.at(ns, 9n)
      +v1 = U32.shrn(m, 1n)
      +x1 = {E.X.f{k3, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.u32(m)}, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(1n)}, E.X.nil{}}}, Sp.T.u32(v1)} : E.X}
      +v2 = U32.and(v1, 1431655765)
      +x2 = {E.X.f{k2, E.X.arg{Bk.Quan.Q1{}, x1, E.X.arg{Bk.Quan.Q1{}, E.X.f{k4, E.X.nil{}, Sp.T.u32(1431655765)}, E.X.nil{}}}, Sp.T.u32(v2)} : E.X}
      +v3 = U32.sub(m, v2)
      +x3 = {E.X.f{k1, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.u32(m)}, E.X.arg{Bk.Quan.Q1{}, x2, E.X.nil{}}}, Sp.T.u32(v3)} : E.X}
      +v4 = U32.and(v3, 858993459)
      +x4 = {E.X.f{k2, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.u32(v3)}, E.X.arg{Bk.Quan.Q1{}, E.X.f{k6, E.X.nil{}, Sp.T.u32(858993459)}, E.X.nil{}}}, Sp.T.u32(v4)} : E.X}
      +v5 = U32.shrn(v3, 2n)
      +x5 = {E.X.f{k3, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.u32(v3)}, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(2n)}, E.X.nil{}}}, Sp.T.u32(v5)} : E.X}
      +v6 = U32.and(v5, 858993459)
      +x6 = {E.X.f{k2, E.X.arg{Bk.Quan.Q1{}, x5, E.X.arg{Bk.Quan.Q1{}, E.X.f{k6, E.X.nil{}, Sp.T.u32(858993459)}, E.X.nil{}}}, Sp.T.u32(v6)} : E.X}
      +v7 = U32.add(v4, v6)
      +x7 = {E.X.f{k5, E.X.arg{Bk.Quan.Q1{}, x4, E.X.arg{Bk.Quan.Q1{}, x6, E.X.nil{}}}, Sp.T.u32(v7)} : E.X}
      +v8 = U32.shrn(v7, 4n)
      +x8 = {E.X.f{k3, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.u32(v7)}, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(4n)}, E.X.nil{}}}, Sp.T.u32(v8)} : E.X}
      +v9 = U32.add(v7, v8)
      +x9 = {E.X.f{k5, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.u32(v7)}, E.X.arg{Bk.Quan.Q1{}, x8, E.X.nil{}}}, Sp.T.u32(v9)} : E.X}
      +v10 = U32.and(v9, 252645135)
      +x10 = {E.X.f{k2, E.X.arg{Bk.Quan.Q1{}, x9, E.X.arg{Bk.Quan.Q1{}, E.X.f{k7, E.X.nil{}, Sp.T.u32(252645135)}, E.X.nil{}}}, Sp.T.u32(v10)} : E.X}
      +v11 = U32.mul(v10, 16843009)
      +x11 = {E.X.f{k9, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.u32(v10)}, E.X.arg{Bk.Quan.Q1{}, E.X.f{k10, E.X.nil{}, Sp.T.u32(16843009)}, E.X.nil{}}}, Sp.T.u32(v11)} : E.X}
      +v12 = U32.shrn(v11, Nu.n24())
      +x12 = {E.X.f{k3, E.X.arg{Bk.Quan.Q1{}, x11, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(Nu.n24())}, E.X.nil{}}}, Sp.T.u32(v12)} : E.X}
      +v13 = U32.to_nat(v12)
      +x13 = {E.X.f{k8, E.X.arg{Bk.Quan.Q1{}, x12, E.X.nil{}}, Sp.T.nat(v13)} : E.X}
      +td = {Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k8}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k3}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k9}, Bk.Term.Var{0n}}, Bk.Term.Ref{k10}}}, Sp.T.nat(Nu.n24())}} : Bk.Term}
      +tc = {Bk.Term.Let{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k2}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k5}, Bk.Term.Var{0n}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k3}, Bk.Term.Var{0n}}, Sp.T.nat(4n)}}}, Bk.Term.Ref{k7}}, td} : Bk.Term}
      +tb = {Bk.Term.Let{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k5}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k2}, Bk.Term.Var{0n}}, Bk.Term.Ref{k6}}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k2}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k3}, Bk.Term.Var{0n}}, Sp.T.nat(2n)}}, Bk.Term.Ref{k6}}}, tc} : Bk.Term}
      E.cl(ds, n, U.u1(m), Sp.T.nat(U32.popcount(m)), G.tm(Pm.Prim.u32_popcount{}, Con{n, ns}), E.X.let{Bk.Quan.Q2{}, x3, tb, E.X.let{Bk.Quan.Q2{}, x7, tc, E.X.let{Bk.Quan.Q1{}, x10, td, x13}}}, hb, {==},
        (({==}, ((({==}, P.u32(m)), (({==}, ((({==}, ((({==}, P.u32(m)), (({==}, P.nat(1n)), Unit{})), U.shrn(ds, k3, G.i1(ds, k3, Pm.Prim.u32_shrn{}, Pm.Prim.u32_shr{}, pick(us(Pm.Prim.u32_popcount{}), ns, 2n, ds, hg, {==}), {==}), m, 1n))), (({==}, (Unit{}, lit_5(ds, k4, G.i0(ds, k4, Pm.Prim.u32_lit_5{}, pick(us(Pm.Prim.u32_popcount{}), ns, 3n, ds, hg, {==}), {==})))), Unit{})), U.and(ds, k2, G.i1(ds, k2, Pm.Prim.u32_and{}, Pm.Prim.word_and{}, pick(us(Pm.Prim.u32_popcount{}), ns, 1n, ds, hg, {==}), {==}), v1, 1431655765))), Unit{})), U.sub(ds, k1, G.i1(ds, k1, Pm.Prim.u32_sub{}, Pm.Prim.word_sub{}, pick(us(Pm.Prim.u32_popcount{}), ns, 0n, ds, hg, {==}), {==}), m, v2))), ({==}, (({==}, ((({==}, ((({==}, P.u32(v3)), (({==}, (Unit{}, lit_3(ds, k6, G.i0(ds, k6, Pm.Prim.u32_lit_3{}, pick(us(Pm.Prim.u32_popcount{}), ns, 5n, ds, hg, {==}), {==})))), Unit{})), U.and(ds, k2, G.i1(ds, k2, Pm.Prim.u32_and{}, Pm.Prim.word_and{}, pick(us(Pm.Prim.u32_popcount{}), ns, 1n, ds, hg, {==}), {==}), v3, 858993459))), (({==}, ((({==}, ((({==}, P.u32(v3)), (({==}, P.nat(2n)), Unit{})), U.shrn(ds, k3, G.i1(ds, k3, Pm.Prim.u32_shrn{}, Pm.Prim.u32_shr{}, pick(us(Pm.Prim.u32_popcount{}), ns, 2n, ds, hg, {==}), {==}), v3, 2n))), (({==}, (Unit{}, lit_3(ds, k6, G.i0(ds, k6, Pm.Prim.u32_lit_3{}, pick(us(Pm.Prim.u32_popcount{}), ns, 5n, ds, hg, {==}), {==})))), Unit{})), U.and(ds, k2, G.i1(ds, k2, Pm.Prim.u32_and{}, Pm.Prim.word_and{}, pick(us(Pm.Prim.u32_popcount{}), ns, 1n, ds, hg, {==}), {==}), v5, 858993459))), Unit{})), U.add(ds, k5, G.i1(ds, k5, Pm.Prim.u32_add{}, Pm.Prim.word_add{}, pick(us(Pm.Prim.u32_popcount{}), ns, 4n, ds, hg, {==}), {==}), v4, v6))), ({==}, (({==}, ((({==}, ((({==}, P.u32(v7)), (({==}, ((({==}, P.u32(v7)), (({==}, P.nat(4n)), Unit{})), U.shrn(ds, k3, G.i1(ds, k3, Pm.Prim.u32_shrn{}, Pm.Prim.u32_shr{}, pick(us(Pm.Prim.u32_popcount{}), ns, 2n, ds, hg, {==}), {==}), v7, 4n))), Unit{})), U.add(ds, k5, G.i1(ds, k5, Pm.Prim.u32_add{}, Pm.Prim.word_add{}, pick(us(Pm.Prim.u32_popcount{}), ns, 4n, ds, hg, {==}), {==}), v7, v8))), (({==}, (Unit{}, lit_f(ds, k7, G.i0(ds, k7, Pm.Prim.u32_lit_f{}, pick(us(Pm.Prim.u32_popcount{}), ns, 6n, ds, hg, {==}), {==})))), Unit{})), U.and(ds, k2, G.i1(ds, k2, Pm.Prim.u32_and{}, Pm.Prim.word_and{}, pick(us(Pm.Prim.u32_popcount{}), ns, 1n, ds, hg, {==}), {==}), v9, 252645135))), ({==}, ((({==}, ((({==}, ((({==}, P.u32(v10)), (({==}, (Unit{}, lit_01(ds, k10, G.i0(ds, k10, Pm.Prim.u32_lit_01{}, pick(us(Pm.Prim.u32_popcount{}), ns, 9n, ds, hg, {==}), {==})))), Unit{})), U.mul(ds, k9, G.i1(ds, k9, Pm.Prim.u32_mul{}, Pm.Prim.word_mul{}, pick(us(Pm.Prim.u32_popcount{}), ns, 8n, ds, hg, {==}), {==}), v10, 16843009))), (({==}, P.nat(Nu.n24())), Unit{})), U.shrn(ds, k3, G.i1(ds, k3, Pm.Prim.u32_shrn{}, Pm.Prim.u32_shr{}, pick(us(Pm.Prim.u32_popcount{}), ns, 2n, ds, hg, {==}), {==}), v11, Nu.n24()))), Unit{}), U.to_nat(ds, k8, G.i1(ds, k8, Pm.Prim.u32_to_nat{}, Pm.Prim.word_to_nat{}, pick(us(Pm.Prim.u32_popcount{}), ns, 7n, ds, hg, {==}), {==}), v12)))))))), {==})

# U32.ctz
def ctz(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_ctz{}, n>, +m: U32) -> E.Cl<ds, n, U.u1(m), Sp.T.nat(U32.ctz(m))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +k1 = Pm.Names.at(ns, 0n)
      +k2 = Pm.Names.at(ns, 1n)
      +k3 = Pm.Names.at(ns, 2n)
      +k4 = Pm.Names.at(ns, 3n)
      +k5 = Pm.Names.at(ns, 4n)
      +v1 = U32.not(m)
      +x1 = {E.X.f{k3, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.u32(m)}, E.X.nil{}}, Sp.T.u32(v1)} : E.X}
      +v2 = U32.sub(m, 1)
      +x2 = {E.X.f{k4, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.u32(m)}, E.X.arg{Bk.Quan.Q1{}, E.X.f{k5, E.X.nil{}, Sp.T.u32(1)}, E.X.nil{}}}, Sp.T.u32(v2)} : E.X}
      +v3 = U32.and(v1, v2)
      +x3 = {E.X.f{k2, E.X.arg{Bk.Quan.Q1{}, x1, E.X.arg{Bk.Quan.Q1{}, x2, E.X.nil{}}}, Sp.T.u32(v3)} : E.X}
      +v4 = U32.popcount(v3)
      +x4 = {E.X.f{k1, E.X.arg{Bk.Quan.Q1{}, x3, E.X.nil{}}, Sp.T.nat(v4)} : E.X}
      E.cl(ds, n, U.u1(m), Sp.T.nat(U32.ctz(m)), G.tm(Pm.Prim.u32_ctz{}, Con{n, ns}), x4, hb, {==}, ((({==}, ((({==}, ((({==}, P.u32(m)), Unit{}), U.not(ds, k3, G.i1(ds, k3, Pm.Prim.u32_not{}, Pm.Prim.word_not{}, pick(us(Pm.Prim.u32_ctz{}), ns, 2n, ds, hg, {==}), {==}), m))), (({==}, ((({==}, P.u32(m)), (({==}, (Unit{}, lit1(ds, k5, G.i0(ds, k5, Pm.Prim.u32_lit1{}, pick(us(Pm.Prim.u32_ctz{}), ns, 4n, ds, hg, {==}), {==})))), Unit{})), U.sub(ds, k4, G.i1(ds, k4, Pm.Prim.u32_sub{}, Pm.Prim.word_sub{}, pick(us(Pm.Prim.u32_ctz{}), ns, 3n, ds, hg, {==}), {==}), m, 1))), Unit{})), U.and(ds, k2, G.i1(ds, k2, Pm.Prim.u32_and{}, Pm.Prim.word_and{}, pick(us(Pm.Prim.u32_ctz{}), ns, 1n, ds, hg, {==}), {==}), v1, v2))), Unit{}), popcount(ds, k1, pick(us(Pm.Prim.u32_ctz{}), ns, 0n, ds, hg, {==}), v3)), {==})

# U32.log2.go
# -----------

# the second let, where x and s are terms
def tm.bit(k1: List<&2, Word(8n)>, k4: List<&2, Word(8n)>, k5: List<&2, Word(8n)>, k6: List<&2, Word(8n)>, k7: List<&2, Word(8n)>, k8: List<&2, Word(8n)>, x: Bk.Term, +s: Bk.Term) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k4}, s}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k1}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k5}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k6}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k7}, x}, s}}, Bk.Term.Ref{k8}}}}}

# the call at the end
def tm.next(n: List<&2, Word(8n)>, k7: List<&2, Word(8n)>, k9: List<&2, Word(8n)>, p: Bk.Term, x: Bk.Term, b: Bk.Term, +t: Bk.Term) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.Ref{n}, p}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k7}, x}, t}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k9}, b}, t}}

# a plain term under the lets
def clean(+t: Bk.Term, +e: List<&2, Bk.Term>, +m: Nat, +d: Nat, +h: C.Pl(t)) -> {t == El.Term.subst(El.Term.shift(t, m, 0n), e, d) : Bk.Term}:
  %Equal.sym(Bk.Term, El.Term.shift(t, m, 0n), t, Dv.shift.plain(t, m, 0n, h)) : {t == El.Term.subst(_, e, d) : Bk.Term}
  Equal.sym(Bk.Term, El.Term.subst(t, e, d), t, Dv.subst.plain(t, e, d, h))

def tm.fst(+n: List<&2, Word(8n)>, +k1: List<&2, Word(8n)>, +k4: List<&2, Word(8n)>, +k5: List<&2, Word(8n)>, +k6: List<&2, Word(8n)>, +k7: List<&2, Word(8n)>, +k8: List<&2, Word(8n)>, +k9: List<&2, Word(8n)>, +p: Bk.Term, +x: Bk.Term, +b: Bk.Term, +s: Bk.Term, +hp: C.Pl(p), +hx: C.Pl(x), +hb: C.Pl(b)) ->
  {El.Term.inst(Bk.Term.Let{Bk.Quan.Q2{}, tm.bit(k1, k4, k5, k6, k7, k8, El.Term.shift(x, 1n, 0n), Bk.Term.Var{0n}), tm.next(n, k7, k9, El.Term.shift(p, 2n, 0n), El.Term.shift(x, 2n, 0n), El.Term.shift(b, 2n, 0n), Bk.Term.Var{0n})}, s) == Bk.Term.Let{Bk.Quan.Q2{}, tm.bit(k1, k4, k5, k6, k7, k8, x, s), tm.next(n, k7, k9, p, x, b, Bk.Term.Var{0n})} : Bk.Term}:
  %clean(x, [s], 1n, 0n, hx) : {Bk.Term.Let{Bk.Quan.Q2{}, tm.bit(k1, k4, k5, k6, k7, k8, _, s), tm.next(n, k7, k9, El.Term.subst(El.Term.shift(p, 2n, 0n), [s], 1n), El.Term.subst(El.Term.shift(x, 2n, 0n), [s], 1n), El.Term.subst(El.Term.shift(b, 2n, 0n), [s], 1n), Bk.Term.Var{0n})} == Bk.Term.Let{Bk.Quan.Q2{}, tm.bit(k1, k4, k5, k6, k7, k8, x, s), tm.next(n, k7, k9, p, x, b, Bk.Term.Var{0n})} : Bk.Term}
  %clean(p, [s], 2n, 1n, hp) : {Bk.Term.Let{Bk.Quan.Q2{}, tm.bit(k1, k4, k5, k6, k7, k8, x, s), tm.next(n, k7, k9, _, El.Term.subst(El.Term.shift(x, 2n, 0n), [s], 1n), El.Term.subst(El.Term.shift(b, 2n, 0n), [s], 1n), Bk.Term.Var{0n})} == Bk.Term.Let{Bk.Quan.Q2{}, tm.bit(k1, k4, k5, k6, k7, k8, x, s), tm.next(n, k7, k9, p, x, b, Bk.Term.Var{0n})} : Bk.Term}
  %clean(x, [s], 2n, 1n, hx) : {Bk.Term.Let{Bk.Quan.Q2{}, tm.bit(k1, k4, k5, k6, k7, k8, x, s), tm.next(n, k7, k9, p, _, El.Term.subst(El.Term.shift(b, 2n, 0n), [s], 1n), Bk.Term.Var{0n})} == Bk.Term.Let{Bk.Quan.Q2{}, tm.bit(k1, k4, k5, k6, k7, k8, x, s), tm.next(n, k7, k9, p, x, b, Bk.Term.Var{0n})} : Bk.Term}
  %clean(b, [s], 2n, 1n, hb) : {Bk.Term.Let{Bk.Quan.Q2{}, tm.bit(k1, k4, k5, k6, k7, k8, x, s), tm.next(n, k7, k9, p, x, _, Bk.Term.Var{0n})} == Bk.Term.Let{Bk.Quan.Q2{}, tm.bit(k1, k4, k5, k6, k7, k8, x, s), tm.next(n, k7, k9, p, x, b, Bk.Term.Var{0n})} : Bk.Term}
  {==}

def tm.snd(+n: List<&2, Word(8n)>, +k7: List<&2, Word(8n)>, +k9: List<&2, Word(8n)>, +p: Bk.Term, +x: Bk.Term, +b: Bk.Term, +t: Bk.Term, +hp: C.Pl(p), +hx: C.Pl(x), +hb: C.Pl(b)) ->
  {El.Term.inst(tm.next(n, k7, k9, p, x, b, Bk.Term.Var{0n}), t) == tm.next(n, k7, k9, p, x, b, t) : Bk.Term}:
  %Equal.sym(Bk.Term, El.Term.subst(p, [t], 0n), p, Dv.subst.plain(p, [t], 0n, hp)) : {tm.next(n, k7, k9, _, El.Term.subst(x, [t], 0n), El.Term.subst(b, [t], 0n), t) == tm.next(n, k7, k9, p, x, b, t) : Bk.Term}
  %Equal.sym(Bk.Term, El.Term.subst(x, [t], 0n), x, Dv.subst.plain(x, [t], 0n, hx)) : {tm.next(n, k7, k9, p, _, El.Term.subst(b, [t], 0n), t) == tm.next(n, k7, k9, p, x, b, t) : Bk.Term}
  %Equal.sym(Bk.Term, El.Term.subst(b, [t], 0n), b, Dv.subst.plain(b, [t], 0n, hb)) : {tm.next(n, k7, k9, p, x, _, t) == tm.next(n, k7, k9, p, x, b, t) : Bk.Term}
  {==}

def l3(m: Nat, x: U32, b: Nat) -> List<&2, W.A>:
  [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.u32(x)}, W.A.l{Sp.T.nat(b)}]

def log2_go(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_log2_go{}, n>, m: Nat, +x: U32, +b: Nat) -> E.Cl<ds, n, l3(m, x, b), Sp.T.nat(U32.log2.go(m, x, b))>:
  match g m:
    case G.Good.mk{+ns, +hb, +hg} 0n:
      E.cl(ds, n, l3(0n, x, b), Sp.T.nat(b), G.tm(Pm.Prim.u32_log2_go{}, Con{n, ns}), E.X.v{Sp.T.nat(b)}, hb, {==}, P.nat(b), {==})
    case G.Good.mk{+ns, +hb, +hg} 1n++p:
      +k1 = Pm.Names.at(ns, 0n)
      +k2 = Pm.Names.at(ns, 1n)
      +k3 = Pm.Names.at(ns, 2n)
      +k4 = Pm.Names.at(ns, 3n)
      +k5 = Pm.Names.at(ns, 4n)
      +k6 = Pm.Names.at(ns, 5n)
      +k7 = Pm.Names.at(ns, 6n)
      +k8 = Pm.Names.at(ns, 7n)
      +k9 = Pm.Names.at(ns, 8n)
      +v1 = U32.shln(1, p)
      +x1 = {E.X.f{k2, E.X.arg{Bk.Quan.Q1{}, E.X.f{k3, E.X.nil{}, Sp.T.u32(1)}, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(p)}, E.X.nil{}}}, Sp.T.u32(v1)} : E.X}
      +v2 = U32.to_nat(v1)
      +x2 = {E.X.f{k1, E.X.arg{Bk.Quan.Q1{}, x1, E.X.nil{}}, Sp.T.nat(v2)} : E.X}
      +v3 = U32.shrn(x, v2)
      +x3 = {E.X.f{k7, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.u32(x)}, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(v2)}, E.X.nil{}}}, Sp.T.u32(v3)} : E.X}
      +v4 = U32.is_ne(v3, 0)
      +x4 = {E.X.f{k6, E.X.arg{Bk.Quan.Q1{}, x3, E.X.arg{Bk.Quan.Q1{}, E.X.f{k8, E.X.nil{}, Sp.T.u32(0)}, E.X.nil{}}}, Sp.T.bool(v4)} : E.X}
      +v5 = Bool.to_u32(v4)
      +x5 = {E.X.f{k5, E.X.arg{Bk.Quan.Q1{}, x4, E.X.nil{}}, Sp.T.u32(v5)} : E.X}
      +v6 = U32.to_nat(v5)
      +x6 = {E.X.f{k1, E.X.arg{Bk.Quan.Q1{}, x5, E.X.nil{}}, Sp.T.nat(v6)} : E.X}
      +v7 = Nat.mul(v2, v6)
      +x7 = {E.X.f{k4, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(v2)}, E.X.arg{Bk.Quan.Q2{}, x6, E.X.nil{}}}, Sp.T.nat(v7)} : E.X}
      +v8 = U32.shrn(x, v7)
      +x8 = {E.X.f{k7, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.u32(x)}, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(v7)}, E.X.nil{}}}, Sp.T.u32(v8)} : E.X}
      +v9 = Nat.add(b, v7)
      +x9 = {E.X.f{k9, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(b)}, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(v7)}, E.X.nil{}}}, Sp.T.nat(v9)} : E.X}
      +g1 = {Bk.Term.Let{Bk.Quan.Q2{}, tm.bit(k1, k4, k5, k6, k7, k8, El.Term.shift(Sp.T.u32(x), 1n, 0n), Bk.Term.Var{0n}), tm.next(n, k7, k9, El.Term.shift(Sp.T.nat(p), 2n, 0n), El.Term.shift(Sp.T.u32(x), 2n, 0n), El.Term.shift(Sp.T.nat(b), 2n, 0n), Bk.Term.Var{0n})} : Bk.Term}
      +g2 = {tm.next(n, k7, k9, Sp.T.nat(p), Sp.T.u32(x), Sp.T.nat(b), Bk.Term.Var{0n}) : Bk.Term}
      E.cl(ds, n, l3(1n+p, x, b), Sp.T.nat(U32.log2.go(p, v8, v9)), G.tm(Pm.Prim.u32_log2_go{}, Con{n, ns}), E.X.let{Bk.Quan.Q2{}, x2, g1, E.X.let{Bk.Quan.Q2{}, x7, g2, E.X.f{n, E.X.arg{Bk.Quan.Q2{}, E.X.v{Sp.T.nat(p)}, E.X.arg{Bk.Quan.Q2{}, x8, E.X.arg{Bk.Quan.Q1{}, x9, E.X.nil{}}}}, Sp.T.nat(U32.log2.go(p, v8, v9))}}}, hb, {==},
        (({==}, ((({==}, ((({==}, (Unit{}, lit1(ds, k3, G.i0(ds, k3, Pm.Prim.u32_lit1{}, pick(us(Pm.Prim.u32_log2_go{}), ns, 2n, ds, hg, {==}), {==})))), (({==}, P.nat(p)), Unit{})), U.shln(ds, k2, G.i1(ds, k2, Pm.Prim.u32_shln{}, Pm.Prim.u32_shl{}, pick(us(Pm.Prim.u32_log2_go{}), ns, 1n, ds, hg, {==}), {==}), 1, p))), Unit{}), U.to_nat(ds, k1, G.i1(ds, k1, Pm.Prim.u32_to_nat{}, Pm.Prim.word_to_nat{}, pick(us(Pm.Prim.u32_log2_go{}), ns, 0n, ds, hg, {==}), {==}), v1))), (tm.fst(n, k1, k4, k5, k6, k7, k8, k9, Sp.T.nat(p), Sp.T.u32(x), Sp.T.nat(b), Sp.T.nat(v2), P.nat(p), P.u32(x), P.nat(b)),
          (({==}, ((({==}, P.nat(v2)), (({==}, ((({==}, ((({==}, ((({==}, ((({==}, P.u32(x)), (({==}, P.nat(v2)), Unit{})), U.shrn(ds, k7, G.i1(ds, k7, Pm.Prim.u32_shrn{}, Pm.Prim.u32_shr{}, pick(us(Pm.Prim.u32_log2_go{}), ns, 6n, ds, hg, {==}), {==}), x, v2))), (({==}, (Unit{}, U.lit0(ds, k8, G.i0(ds, k8, Pm.Prim.u32_lit0{}, pick(us(Pm.Prim.u32_log2_go{}), ns, 7n, ds, hg, {==}), {==})))), Unit{})), U.is_ne(ds, k6, G.i3(ds, k6, Pm.Prim.u32_is_ne{}, Pm.Prim.bool_not{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.u32_cmp{}, pick(us(Pm.Prim.u32_log2_go{}), ns, 5n, ds, hg, {==}), {==}), v3, 0))), Unit{}), to_u32(ds, k5, pick(us(Pm.Prim.u32_log2_go{}), ns, 4n, ds, hg, {==}), v4))), Unit{}), U.to_nat(ds, k1, G.i1(ds, k1, Pm.Prim.u32_to_nat{}, Pm.Prim.word_to_nat{}, pick(us(Pm.Prim.u32_log2_go{}), ns, 0n, ds, hg, {==}), {==}), v5))), Unit{})), Nt.mul(ds, k4, G.i1(ds, k4, Pm.Prim.nat_mul{}, Pm.Prim.nat_add{}, pick(us(Pm.Prim.u32_log2_go{}), ns, 3n, ds, hg, {==}), {==}), v2, v6))), (tm.snd(n, k7, k9, Sp.T.nat(p), Sp.T.u32(x), Sp.T.nat(b), Sp.T.nat(v7), P.nat(p), P.u32(x), P.nat(b)), ((({==}, P.nat(p)), (({==}, ((({==}, P.u32(x)), (({==}, P.nat(v7)), Unit{})), U.shrn(ds, k7, G.i1(ds, k7, Pm.Prim.u32_shrn{}, Pm.Prim.u32_shr{}, pick(us(Pm.Prim.u32_log2_go{}), ns, 6n, ds, hg, {==}), {==}), x, v7))), (({==}, ((({==}, P.nat(b)), (({==}, P.nat(v7)), Unit{})), Nt.add(ds, k9, G.i0(ds, k9, Pm.Prim.nat_add{}, pick(us(Pm.Prim.u32_log2_go{}), ns, 8n, ds, hg, {==}), {==}), b, v7))), Unit{}))), log2_go(ds, n, G.Good.mk{ns, hb, hg}, p, v8, v9)))))), {==})

# U32.log2
def log2(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_log2{}, n>, +m: U32) -> E.Cl<ds, n, U.u1(m), Sp.T.nat(U32.log2(m))>:
  match g:
    case G.Good.mk{+ns, +hb, +hg}:
      +k1 = Pm.Names.at(ns, 0n)
      +v1 = U32.log2.go(5n, m, 0n)
      +x1 = {E.X.f{k1, E.X.arg{Bk.Quan.Q2{}, E.X.v{Sp.T.nat(5n)}, E.X.arg{Bk.Quan.Q2{}, E.X.v{Sp.T.u32(m)}, E.X.arg{Bk.Quan.Q1{}, E.X.v{Sp.T.nat(0n)}, E.X.nil{}}}}, Sp.T.nat(v1)} : E.X}
      E.cl(ds, n, U.u1(m), Sp.T.nat(U32.log2(m)), G.tm(Pm.Prim.u32_log2{}, Con{n, ns}), x1, hb, {==}, ((({==}, P.nat(5n)), (({==}, P.u32(m)), (({==}, P.nat(0n)), Unit{}))), log2_go(ds, k1, pick(us(Pm.Prim.u32_log2{}), ns, 0n, ds, hg, {==}), 5n, m, 0n)), {==})
