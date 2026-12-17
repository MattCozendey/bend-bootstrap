# compiler: statement and expression Cir well-formedness for Codegen
# ==================================================================
#
# Proves that every Cir statement emitted by Codegen's helpers, primitives,
# direct calls, and unified expression compiler (Cg.expr) satisfies
# Cir/module_valid.bend's V.ok.stmt.go, along with core-signature transfer
# from Machine/impl.bend's Mach.funcs() to Codegen's extended function table.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Cir/impl.bend as Cr
import ../Cir/module_valid.bend as V
import ../Cir/simulation_numbers.bend as Z
import ../Machine/impl.bend as Mc
import ../need_big.bend as N
import ./impl.bend as C
import ./spec.bend as S
import ./proof.bend as P

# Arithmetic, boolean, and Cg.nat_max helpers
# -------------------------------------------

def bool.or_l(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}) -> {a || b == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      P.ft({b == True{} : Bool}, ha)

def lt_to_le(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      P.ft(Empty, h)
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      P.ft(Empty, h)
    case 1n+p 1n+q:
      lt_to_le(p, q, h)

def le_to_lt(+a: Nat, +b: Nat, +h: N.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 1n+p 1n+q:
      le_to_lt(p, q, h)

def lt_mono(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: N.Le(b, c)) -> {Nat.is_lt(a, c) == True{} : Bool}:
  le_to_lt(a, c, N.le_trans(1n+a, b, c, lt_to_le(a, b, h1), h2))

def le_to_bool(+a: Nat, +b: Nat, +h: N.Le(a, b)) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 1n+p 1n+q:
      le_to_bool(p, q, h)

def le_mono_bool(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool}, +h2: N.Le(b, c)) -> {Nat.is_le(a, c) == True{} : Bool}:
  le_to_bool(a, c, N.le_trans(a, b, c, N.toLe(a, b, h1), h2))

def ge_to_le(+a: Nat, +b: Nat, +h: {Nat.is_ge(a, b) == True{} : Bool}) -> N.Le(b, a):
  match a b:
    case a0 0n:
      N.le_zero(a0)
    case 0n 1n+q:
      P.ft(Empty, h)
    case 1n+p 1n+q:
      ge_to_le(p, q, h)

def ge_false_le(+a: Nat, +b: Nat, +h: {Nat.is_ge(a, b) == False{} : Bool}) -> N.Le(a, b):
  match a b:
    case 0n b0:
      N.le_zero(b0)
    case 1n+p 0n:
      P.ft(Empty, Equal.sym(Bool, True{}, False{}, h))
    case 1n+p 1n+q:
      ge_false_le(p, q, h)

def nat_max.le_l.go(b: Bool, +x: Nat, +y: Nat, +e: {Nat.is_ge(x, y) == b : Bool}) -> N.Le(x, Bool.pick(Nat, b, x, y)):
  match b:
    case True{}:
      N.le_refl(x)
    case False{}:
      ge_false_le(x, y, e)

def nat_max.le_l(+x: Nat, +y: Nat) -> N.Le(x, C.Cg.nat_max(x, y)):
  nat_max.le_l.go(Nat.is_ge(x, y), x, y, {==})

def nat_max.le_r.go(b: Bool, +x: Nat, +y: Nat, +e: {Nat.is_ge(x, y) == b : Bool}) -> N.Le(y, Bool.pick(Nat, b, x, y)):
  match b:
    case True{}:
      ge_to_le(x, y, e)
    case False{}:
      N.le_refl(y)

def nat_max.le_r(+x: Nat, +y: Nat) -> N.Le(y, C.Cg.nat_max(x, y)):
  nat_max.le_r.go(Nat.is_ge(x, y), x, y, {==})

def nat_max.lub.go(b: Bool, +x: Nat, +y: Nat, +z: Nat, +hx: N.Le(x, z), +hy: N.Le(y, z)) -> N.Le(Bool.pick(Nat, b, x, y), z):
  match b:
    case True{}:
      hx
    case False{}:
      hy

def nat_max.lub(+x: Nat, +y: Nat, +z: Nat, +hx: N.Le(x, z), +hy: N.Le(y, z)) -> N.Le(C.Cg.nat_max(x, y), z):
  nat_max.lub.go(Nat.is_ge(x, y), x, y, z, hx, hy)

def le_add_l(+c: Nat, +a: Nat, +b: Nat, +h: N.Le(a, b)) -> N.Le(Nat.add(c, a), Nat.add(c, b)):
  N.add_mono(c, c, a, b, N.le_refl(c), h)

def le_add_r(+a: Nat, +b: Nat, +c: Nat, +h: N.Le(a, b)) -> N.Le(Nat.add(a, c), Nat.add(b, c)):
  N.add_mono(a, b, c, c, h, N.le_refl(c))

def nat_is_eq.refl(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat_is_eq.refl(p)

def nat_is_eq.sym(+a: Nat, +b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {Nat.is_eq(b, a) == True{} : Bool}:
  +e = V.nat.eq_of_is_eq(a, b, h)
  %e : {Nat.is_eq(_, a) == True{} : Bool}
  nat_is_eq.refl(a)

def nat_sub_zero(p: Nat) -> {Nat.sub(p, 0n) == p : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      {==}

def nat_sub1_le(+rem: Nat, +d: Nat, +hd: N.Le(1n, d), +h: N.Le(rem, d)) -> N.Le(1n+Nat.sub(rem, 1n), d):
  match rem:
    case 0n:
      hd
    case 1n+p:
      %Equal.sym(Nat, Nat.sub(p, 0n), p, nat_sub_zero(p)) : N.Le(1n+_, d)
      h

def list_get.app_l(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +i: Nat, +x: A,
  +h: {List.get(&2, A, xs, i) == Some{x} : Maybe<&2, A>}
) -> {List.get(&2, A, List.append(&2, A, xs, ys), i) == Some{x} : Maybe<&2, A>}:
  match xs i:
    case Nil{} _:
      P.ft({List.get(&2, A, ys, i) == Some{x} : Maybe<&2, A>},
        Equal.cong(Maybe<&2, A>, Bool, m => Maybe.is_some(&2, A, m), None{}, Some{x}, h))
    case Con{a, rest} 0n:
      h
    case Con{a, rest} 1n+p:
      list_get.app_l(A, rest, ys, p, x, h)

# Monotonicity of V.ok.* in regs and depth
# ----------------------------------------

def ok.expr.mono(+inf: Bool, e: Cr.Cir.Expr, +r1: Nat, +r2: Nat, +hr: N.Le(r1, r2),
  +h: {V.ok.expr.in(inf, e, r1) == True{} : Bool}
) -> {V.ok.expr.in(inf, e, r2) == True{} : Bool}:
  match e:
    case Cr.Cir.Expr.const{_}:
      {==}
    case Cr.Cir.Expr.get{+r}:
      lt_mono(r, r1, r2, h, hr)
    case Cr.Cir.Expr.op{_, +a, +b}:
      P.and.both(V.ok.expr.in(inf, a, r2), V.ok.expr.in(inf, b, r2),
        ok.expr.mono(inf, a, r1, r2, hr, P.and.l(V.ok.expr.in(inf, a, r1), V.ok.expr.in(inf, b, r1), h)),
        ok.expr.mono(inf, b, r1, r2, hr, P.and.r(V.ok.expr.in(inf, a, r1), V.ok.expr.in(inf, b, r1), h)))
    case Cr.Cir.Expr.eqz{+a}:
      ok.expr.mono(inf, a, r1, r2, hr, h)
    case Cr.Cir.Expr.field{+k, +c}:
      P.and.both(Nat.is_le(k, 3n), V.ok.expr.in(inf, c, r2),
        P.and.l(Nat.is_le(k, 3n), V.ok.expr.in(inf, c, r1), h),
        ok.expr.mono(inf, c, r1, r2, hr, P.and.r(Nat.is_le(k, 3n), V.ok.expr.in(inf, c, r1), h)))
    case Cr.Cir.Expr.byte{+i}:
      P.and.both(Bool.not(inf), V.ok.expr.in(inf, i, r2),
        P.and.l(Bool.not(inf), V.ok.expr.in(inf, i, r1), h),
        ok.expr.mono(inf, i, r1, r2, hr, P.and.r(Bool.not(inf), V.ok.expr.in(inf, i, r1), h)))
    case Cr.Cir.Expr.size{}:
      h

def ok.exprs.mono(+inf: Bool, es: List<&2, Cr.Cir.Expr>, +r1: Nat, +r2: Nat, +hr: N.Le(r1, r2),
  +h: {V.ok.exprs(inf, es, r1) == True{} : Bool}
) -> {V.ok.exprs(inf, es, r2) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      P.and.both(V.ok.expr.in(inf, e, r2), V.ok.exprs(inf, rest, r2),
        ok.expr.mono(inf, e, r1, r2, hr, P.and.l(V.ok.expr.in(inf, e, r1), V.ok.exprs(inf, rest, r1), h)),
        ok.exprs.mono(inf, rest, r1, r2, hr, P.and.r(V.ok.expr.in(inf, e, r1), V.ok.exprs(inf, rest, r1), h)))

def ok.regs.mono(rs: List<&2, Nat>, +r1: Nat, +r2: Nat, +hr: N.Le(r1, r2),
  +h: {V.ok.regs(rs, r1) == True{} : Bool}
) -> {V.ok.regs(rs, r2) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      P.and.both(Nat.is_lt(r, r2), V.ok.regs(rest, r2),
        lt_mono(r, r1, r2, P.and.l(Nat.is_lt(r, r1), V.ok.regs(rest, r1), h), hr),
        ok.regs.mono(rest, r1, r2, hr, P.and.r(Nat.is_lt(r, r1), V.ok.regs(rest, r1), h)))

def ok.call.of.mono(
  mf: Maybe<&2, Cr.Cir.Func>, +inf: Bool, +co: Bool, +r1: Nat, +r2: Nat,
  +args: List<&2, Cr.Cir.Expr>, +dsts: List<&2, Nat>, +oz: Bool,
  +hr: N.Le(r1, r2), +h: {V.ok.call.of(mf, inf, co, r1, args, dsts, oz) == True{} : Bool}
) -> {V.ok.call.of(mf, inf, co, r2, args, dsts, oz) == True{} : Bool}:
  match mf:
    case None{}:
      h
    case Some{Cr.Cir.Func{+p, _, _, +ret, +foom}}:
      +b1 = Nat.is_eq(List.length(&2, Cr.Cir.Expr, args), p)
      +b2 = Nat.is_eq(List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, ret))
      +b5 = (Bool.not(oz) || co) && (List.is_empty(&2, U32, foom) || oz)
      +t1 = P.and.r(b1, b2 && (V.ok.exprs(inf, args, r1) && (V.ok.regs(dsts, r1) && b5)), h)
      +t2 = P.and.r(b2, V.ok.exprs(inf, args, r1) && (V.ok.regs(dsts, r1) && b5), t1)
      +t3 = P.and.r(V.ok.exprs(inf, args, r1), V.ok.regs(dsts, r1) && b5, t2)
      P.and.both(b1, b2 && (V.ok.exprs(inf, args, r2) && (V.ok.regs(dsts, r2) && b5)),
        P.and.l(b1, b2 && (V.ok.exprs(inf, args, r1) && (V.ok.regs(dsts, r1) && b5)), h),
        P.and.both(b2, V.ok.exprs(inf, args, r2) && (V.ok.regs(dsts, r2) && b5),
          P.and.l(b2, V.ok.exprs(inf, args, r1) && (V.ok.regs(dsts, r1) && b5), t1),
          P.and.both(V.ok.exprs(inf, args, r2), V.ok.regs(dsts, r2) && b5,
            ok.exprs.mono(inf, args, r1, r2, hr, P.and.l(V.ok.exprs(inf, args, r1), V.ok.regs(dsts, r1) && b5, t2)),
            P.and.both(V.ok.regs(dsts, r2), b5,
              ok.regs.mono(dsts, r1, r2, hr, P.and.l(V.ok.regs(dsts, r1), b5, t3)),
              P.and.r(V.ok.regs(dsts, r1), b5, t3)))))

def ok.stmt.mono(
  +inf: Bool, +co: Bool, +fs: List<&2, Cr.Cir.Func>, s: Cr.Cir.Stmt,
  +r1: Nat, +r2: Nat, +d1: Nat, +d2: Nat,
  +hr: N.Le(r1, r2), +hd: N.Le(d1, d2),
  +h: {V.ok.stmt.go(inf, co, fs, s, r1, d1) == True{} : Bool}
) -> {V.ok.stmt.go(inf, co, fs, s, r2, d2) == True{} : Bool}:
  match s:
    case Cr.Cir.Stmt.nop{}:
      {==}
    case Cr.Cir.Stmt.set{+r, +e}:
      P.and.both(Nat.is_lt(r, r2), V.ok.expr.in(inf, e, r2),
        lt_mono(r, r1, r2, P.and.l(Nat.is_lt(r, r1), V.ok.expr.in(inf, e, r1), h), hr),
        ok.expr.mono(inf, e, r1, r2, hr, P.and.r(Nat.is_lt(r, r1), V.ok.expr.in(inf, e, r1), h)))
    case Cr.Cir.Stmt.store{+k, +c, +v}:
      +t = P.and.r(Nat.is_le(k, 3n), V.ok.expr.in(inf, c, r1) && V.ok.expr.in(inf, v, r1), h)
      P.and.both(Nat.is_le(k, 3n), V.ok.expr.in(inf, c, r2) && V.ok.expr.in(inf, v, r2),
        P.and.l(Nat.is_le(k, 3n), V.ok.expr.in(inf, c, r1) && V.ok.expr.in(inf, v, r1), h),
        P.and.both(V.ok.expr.in(inf, c, r2), V.ok.expr.in(inf, v, r2),
          ok.expr.mono(inf, c, r1, r2, hr, P.and.l(V.ok.expr.in(inf, c, r1), V.ok.expr.in(inf, v, r1), t)),
          ok.expr.mono(inf, v, r1, r2, hr, P.and.r(V.ok.expr.in(inf, c, r1), V.ok.expr.in(inf, v, r1), t))))
    case Cr.Cir.Stmt.alloc{+r}:
      P.and.both(co, Nat.is_lt(r, r2),
        P.and.l(co, Nat.is_lt(r, r1), h),
        lt_mono(r, r1, r2, P.and.r(co, Nat.is_lt(r, r1), h), hr))
    case Cr.Cir.Stmt.make{+r, +f0, +f1, +f2, +f3}:
      +q3 = V.ok.expr.in(inf, f2, r1) && V.ok.expr.in(inf, f3, r1)
      +q2 = V.ok.expr.in(inf, f1, r1) && q3
      +q1 = V.ok.expr.in(inf, f0, r1) && q2
      +q0 = Nat.is_lt(r, r1) && q1
      +t0 = P.and.r(co, q0, h)
      +t1 = P.and.r(Nat.is_lt(r, r1), q1, t0)
      +t2 = P.and.r(V.ok.expr.in(inf, f0, r1), q2, t1)
      +t3 = P.and.r(V.ok.expr.in(inf, f1, r1), q3, t2)
      +p3 = V.ok.expr.in(inf, f2, r2) && V.ok.expr.in(inf, f3, r2)
      +p2 = V.ok.expr.in(inf, f1, r2) && p3
      +p1 = V.ok.expr.in(inf, f0, r2) && p2
      P.and.both(co, Nat.is_lt(r, r2) && p1,
        P.and.l(co, q0, h),
        P.and.both(Nat.is_lt(r, r2), p1,
          lt_mono(r, r1, r2, P.and.l(Nat.is_lt(r, r1), q1, t0), hr),
          P.and.both(V.ok.expr.in(inf, f0, r2), p2,
            ok.expr.mono(inf, f0, r1, r2, hr, P.and.l(V.ok.expr.in(inf, f0, r1), q2, t1)),
            P.and.both(V.ok.expr.in(inf, f1, r2), p3,
              ok.expr.mono(inf, f1, r1, r2, hr, P.and.l(V.ok.expr.in(inf, f1, r1), q3, t2)),
              P.and.both(V.ok.expr.in(inf, f2, r2), V.ok.expr.in(inf, f3, r2),
                ok.expr.mono(inf, f2, r1, r2, hr, P.and.l(V.ok.expr.in(inf, f2, r1), V.ok.expr.in(inf, f3, r1), t3)),
                ok.expr.mono(inf, f3, r1, r2, hr, P.and.r(V.ok.expr.in(inf, f2, r1), V.ok.expr.in(inf, f3, r1), t3)))))))
    case Cr.Cir.Stmt.release{+c}:
      ok.expr.mono(inf, c, r1, r2, hr, h)
    case Cr.Cir.Stmt.emit{+v}:
      P.and.both(Bool.not(inf), V.ok.expr.in(inf, v, r2),
        P.and.l(Bool.not(inf), V.ok.expr.in(inf, v, r1), h),
        ok.expr.mono(inf, v, r1, r2, hr, P.and.r(Bool.not(inf), V.ok.expr.in(inf, v, r1), h)))
    case Cr.Cir.Stmt.seq{+a, +b}:
      P.and.both(V.ok.stmt.go(inf, co, fs, a, r2, d2), V.ok.stmt.go(inf, co, fs, b, r2, d2),
        ok.stmt.mono(inf, co, fs, a, r1, r2, d1, d2, hr, hd,
          P.and.l(V.ok.stmt.go(inf, co, fs, a, r1, d1), V.ok.stmt.go(inf, co, fs, b, r1, d1), h)),
        ok.stmt.mono(inf, co, fs, b, r1, r2, d1, d2, hr, hd,
          P.and.r(V.ok.stmt.go(inf, co, fs, a, r1, d1), V.ok.stmt.go(inf, co, fs, b, r1, d1), h)))
    case Cr.Cir.Stmt.if{+c, +t, +e}:
      +q1 = V.ok.stmt.go(inf, co, fs, t, r1, 2n+d1) && V.ok.stmt.go(inf, co, fs, e, r1, 1n+d1)
      +h1 = P.and.r(V.ok.expr.in(inf, c, r1), q1, h)
      P.and.both(V.ok.expr.in(inf, c, r2),
        V.ok.stmt.go(inf, co, fs, t, r2, 2n+d2) && V.ok.stmt.go(inf, co, fs, e, r2, 1n+d2),
        ok.expr.mono(inf, c, r1, r2, hr, P.and.l(V.ok.expr.in(inf, c, r1), q1, h)),
        P.and.both(V.ok.stmt.go(inf, co, fs, t, r2, 2n+d2), V.ok.stmt.go(inf, co, fs, e, r2, 1n+d2),
          ok.stmt.mono(inf, co, fs, t, r1, r2, 2n+d1, 2n+d2, hr, hd,
            P.and.l(V.ok.stmt.go(inf, co, fs, t, r1, 2n+d1), V.ok.stmt.go(inf, co, fs, e, r1, 1n+d1), h1)),
          ok.stmt.mono(inf, co, fs, e, r1, r2, 1n+d1, 1n+d2, hr, hd,
            P.and.r(V.ok.stmt.go(inf, co, fs, t, r1, 2n+d1), V.ok.stmt.go(inf, co, fs, e, r1, 1n+d1), h1))))
    case Cr.Cir.Stmt.br_table{+e, +n}:
      P.and.both(Nat.is_le(n, d2), V.ok.expr.in(inf, e, r2),
        le_mono_bool(n, d1, d2, P.and.l(Nat.is_le(n, d1), V.ok.expr.in(inf, e, r1), h), hd),
        ok.expr.mono(inf, e, r1, r2, hr, P.and.r(Nat.is_le(n, d1), V.ok.expr.in(inf, e, r1), h)))
    case Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      +q1 = V.ok.stmt.go(inf, co, fs, inner, r1, 1n+d1) && V.ok.stmt.go(inf, co, fs, body, r1, 1n+d1)
      +h1 = P.and.r(Nat.is_le(rem, d1), q1, h)
      P.and.both(Nat.is_le(rem, d2),
        V.ok.stmt.go(inf, co, fs, inner, r2, 1n+d2) && V.ok.stmt.go(inf, co, fs, body, r2, 1n+d2),
        le_mono_bool(rem, d1, d2, P.and.l(Nat.is_le(rem, d1), q1, h), hd),
        P.and.both(V.ok.stmt.go(inf, co, fs, inner, r2, 1n+d2), V.ok.stmt.go(inf, co, fs, body, r2, 1n+d2),
          ok.stmt.mono(inf, co, fs, inner, r1, r2, 1n+d1, 1n+d2, hr, hd,
            P.and.l(V.ok.stmt.go(inf, co, fs, inner, r1, 1n+d1), V.ok.stmt.go(inf, co, fs, body, r1, 1n+d1), h1)),
          ok.stmt.mono(inf, co, fs, body, r1, r2, 1n+d1, 1n+d2, hr, hd,
            P.and.r(V.ok.stmt.go(inf, co, fs, inner, r1, 1n+d1), V.ok.stmt.go(inf, co, fs, body, r1, 1n+d1), h1))))
    case Cr.Cir.Stmt.switch_end{+inner, +other}:
      P.and.both(V.ok.stmt.go(inf, co, fs, inner, r2, 1n+d2), V.ok.stmt.go(inf, co, fs, other, r2, 1n+d2),
        ok.stmt.mono(inf, co, fs, inner, r1, r2, 1n+d1, 1n+d2, hr, hd,
          P.and.l(V.ok.stmt.go(inf, co, fs, inner, r1, 1n+d1), V.ok.stmt.go(inf, co, fs, other, r1, 1n+d1), h)),
        ok.stmt.mono(inf, co, fs, other, r1, r2, 1n+d1, 1n+d2, hr, hd,
          P.and.r(V.ok.stmt.go(inf, co, fs, inner, r1, 1n+d1), V.ok.stmt.go(inf, co, fs, other, r1, 1n+d1), h)))
    case Cr.Cir.Stmt.while{+c, +body}:
      P.and.both(V.ok.expr.in(inf, c, r2), V.ok.stmt.go(inf, co, fs, body, r2, 2n+d2),
        ok.expr.mono(inf, c, r1, r2, hr, P.and.l(V.ok.expr.in(inf, c, r1), V.ok.stmt.go(inf, co, fs, body, r1, 2n+d1), h)),
        ok.stmt.mono(inf, co, fs, body, r1, r2, 2n+d1, 2n+d2, hr, hd,
          P.and.r(V.ok.expr.in(inf, c, r1), V.ok.stmt.go(inf, co, fs, body, r1, 2n+d1), h)))
    case Cr.Cir.Stmt.call{+fn, +args, +dsts, +oz}:
      ok.call.of.mono(List.get(&2, Cr.Cir.Func, fs, U32.to_nat(fn)), inf, co, r1, r2, args, dsts, oz, hr, h)
    case Cr.Cir.Stmt.halt{_}:
      h

# Core-signature transfer (Mach.funcs() -> all_fs)
# ------------------------------------------------

def FuncSigEq(f1: Cr.Cir.Func, f2: Cr.Cir.Func) -> Data:
  match f1 f2:
    case Cr.Cir.Func{p1, _, _, r1, o1} Cr.Cir.Func{p2, _, _, r2, o2}:
      Sigma<&2, &2, {p1 == p2 : Nat}, _ =>
      Sigma<&2, &2, {List.length(&2, Cr.Cir.Expr, r1) == List.length(&2, Cr.Cir.Expr, r2) : Nat}, _ =>
        {List.is_empty(&2, U32, o1) == List.is_empty(&2, U32, o2) : Bool}>>

def PrefixSigEq(fs1: List<&2, Cr.Cir.Func>, fs2: List<&2, Cr.Cir.Func>) -> Data:
  match fs1 fs2:
    case Nil{} _:
      Unit
    case Con{_, _} Nil{}:
      Empty
    case Con{a, r1} Con{b, r2}:
      Sigma<&2, &2, FuncSigEq(a, b), _ => PrefixSigEq(r1, r2)>

def ok.call.of.sig(
  +f1: Cr.Cir.Func, +f2: Cr.Cir.Func, +inf: Bool, +co: Bool, +r: Nat,
  +args: List<&2, Cr.Cir.Expr>, +dsts: List<&2, Nat>, +oz: Bool,
  +hs: FuncSigEq(f1, f2), +h: {V.ok.call.of(Some{f1}, inf, co, r, args, dsts, oz) == True{} : Bool}
) -> {V.ok.call.of(Some{f2}, inf, co, r, args, dsts, oz) == True{} : Bool}:
  match f1 f2:
    case Cr.Cir.Func{+p1, _, _, +r1, +o1} Cr.Cir.Func{+p2, _, _, +r2, +o2}:
      (+ep, (+er, +eo)) = hs
      %ep :
        {Nat.is_eq(List.length(&2, Cr.Cir.Expr, args), _) &&
         (Nat.is_eq(List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, r2)) &&
         (V.ok.exprs(inf, args, r) &&
         (V.ok.regs(dsts, r) &&
         ((Bool.not(oz) || co) &&
         (List.is_empty(&2, U32, o2) || oz))))) == True{} : Bool}
      %er :
        {Nat.is_eq(List.length(&2, Cr.Cir.Expr, args), p1) &&
         (Nat.is_eq(List.length(&2, Nat, dsts), _) &&
         (V.ok.exprs(inf, args, r) &&
         (V.ok.regs(dsts, r) &&
         ((Bool.not(oz) || co) &&
         (List.is_empty(&2, U32, o2) || oz))))) == True{} : Bool}
      %eo :
        {Nat.is_eq(List.length(&2, Cr.Cir.Expr, args), p1) &&
         (Nat.is_eq(List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, r1)) &&
         (V.ok.exprs(inf, args, r) &&
         (V.ok.regs(dsts, r) &&
         ((Bool.not(oz) || co) &&
         (_ || oz))))) == True{} : Bool}
      h

def ok.call.agree.idx(
  fs1: List<&2, Cr.Cir.Func>, fs2: List<&2, Cr.Cir.Func>, i: Nat,
  +inf: Bool, +co: Bool, +r: Nat, +args: List<&2, Cr.Cir.Expr>, +dsts: List<&2, Nat>, +oz: Bool,
  +hp: PrefixSigEq(fs1, fs2),
  +h: {V.ok.call.of(List.get(&2, Cr.Cir.Func, fs1, i), inf, co, r, args, dsts, oz) == True{} : Bool}
) -> {V.ok.call.of(List.get(&2, Cr.Cir.Func, fs2, i), inf, co, r, args, dsts, oz) == True{} : Bool}:
  match fs1 fs2 i:
    case Nil{} _ _:
      P.ft({V.ok.call.of(List.get(&2, Cr.Cir.Func, fs2, i), inf, co, r, args, dsts, oz) == True{} : Bool}, h)
    case Con{_, _} Nil{} _:
      Empty.absurd({V.ok.call.of(List.get(&2, Cr.Cir.Func, Nil{}, i), inf, co, r, args, dsts, oz) == True{} : Bool}, hp)
    case Con{+a, _} Con{+b, _} 0n:
      (+hs, _) = hp
      ok.call.of.sig(a, b, inf, co, r, args, dsts, oz, hs, h)
    case Con{_, +r1} Con{_, +r2} 1n+p:
      (_, +hr) = hp
      ok.call.agree.idx(r1, r2, p, inf, co, r, args, dsts, oz, hr, h)

def ok.stmt.agree(
  +inf: Bool, +co: Bool, +fs1: List<&2, Cr.Cir.Func>, +fs2: List<&2, Cr.Cir.Func>,
  s: Cr.Cir.Stmt, +r: Nat, +d: Nat,
  +hp: PrefixSigEq(fs1, fs2), +h: {V.ok.stmt.go(inf, co, fs1, s, r, d) == True{} : Bool}
) -> {V.ok.stmt.go(inf, co, fs2, s, r, d) == True{} : Bool}:
  match s:
    case Cr.Cir.Stmt.nop{}:
      {==}
    case Cr.Cir.Stmt.set{_, _}:
      h
    case Cr.Cir.Stmt.store{_, _, _}:
      h
    case Cr.Cir.Stmt.alloc{_}:
      h
    case Cr.Cir.Stmt.make{_, _, _, _, _}:
      h
    case Cr.Cir.Stmt.release{_}:
      h
    case Cr.Cir.Stmt.emit{_}:
      h
    case Cr.Cir.Stmt.seq{+a, +b}:
      P.and.both(V.ok.stmt.go(inf, co, fs2, a, r, d), V.ok.stmt.go(inf, co, fs2, b, r, d),
        ok.stmt.agree(inf, co, fs1, fs2, a, r, d, hp,
          P.and.l(V.ok.stmt.go(inf, co, fs1, a, r, d), V.ok.stmt.go(inf, co, fs1, b, r, d), h)),
        ok.stmt.agree(inf, co, fs1, fs2, b, r, d, hp,
          P.and.r(V.ok.stmt.go(inf, co, fs1, a, r, d), V.ok.stmt.go(inf, co, fs1, b, r, d), h)))
    case Cr.Cir.Stmt.if{+c, +t, +e}:
      +q1 = V.ok.stmt.go(inf, co, fs1, t, r, 2n+d) && V.ok.stmt.go(inf, co, fs1, e, r, 1n+d)
      +h1 = P.and.r(V.ok.expr.in(inf, c, r), q1, h)
      P.and.both(V.ok.expr.in(inf, c, r),
        V.ok.stmt.go(inf, co, fs2, t, r, 2n+d) && V.ok.stmt.go(inf, co, fs2, e, r, 1n+d),
        P.and.l(V.ok.expr.in(inf, c, r), q1, h),
        P.and.both(V.ok.stmt.go(inf, co, fs2, t, r, 2n+d), V.ok.stmt.go(inf, co, fs2, e, r, 1n+d),
          ok.stmt.agree(inf, co, fs1, fs2, t, r, 2n+d, hp,
            P.and.l(V.ok.stmt.go(inf, co, fs1, t, r, 2n+d), V.ok.stmt.go(inf, co, fs1, e, r, 1n+d), h1)),
          ok.stmt.agree(inf, co, fs1, fs2, e, r, 1n+d, hp,
            P.and.r(V.ok.stmt.go(inf, co, fs1, t, r, 2n+d), V.ok.stmt.go(inf, co, fs1, e, r, 1n+d), h1))))
    case Cr.Cir.Stmt.br_table{_, _}:
      h
    case Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      +q1 = V.ok.stmt.go(inf, co, fs1, inner, r, 1n+d) && V.ok.stmt.go(inf, co, fs1, body, r, 1n+d)
      +h1 = P.and.r(Nat.is_le(rem, d), q1, h)
      P.and.both(Nat.is_le(rem, d),
        V.ok.stmt.go(inf, co, fs2, inner, r, 1n+d) && V.ok.stmt.go(inf, co, fs2, body, r, 1n+d),
        P.and.l(Nat.is_le(rem, d), q1, h),
        P.and.both(V.ok.stmt.go(inf, co, fs2, inner, r, 1n+d), V.ok.stmt.go(inf, co, fs2, body, r, 1n+d),
          ok.stmt.agree(inf, co, fs1, fs2, inner, r, 1n+d, hp,
            P.and.l(V.ok.stmt.go(inf, co, fs1, inner, r, 1n+d), V.ok.stmt.go(inf, co, fs1, body, r, 1n+d), h1)),
          ok.stmt.agree(inf, co, fs1, fs2, body, r, 1n+d, hp,
            P.and.r(V.ok.stmt.go(inf, co, fs1, inner, r, 1n+d), V.ok.stmt.go(inf, co, fs1, body, r, 1n+d), h1))))
    case Cr.Cir.Stmt.switch_end{+inner, +other}:
      P.and.both(V.ok.stmt.go(inf, co, fs2, inner, r, 1n+d), V.ok.stmt.go(inf, co, fs2, other, r, 1n+d),
        ok.stmt.agree(inf, co, fs1, fs2, inner, r, 1n+d, hp,
          P.and.l(V.ok.stmt.go(inf, co, fs1, inner, r, 1n+d), V.ok.stmt.go(inf, co, fs1, other, r, 1n+d), h)),
        ok.stmt.agree(inf, co, fs1, fs2, other, r, 1n+d, hp,
          P.and.r(V.ok.stmt.go(inf, co, fs1, inner, r, 1n+d), V.ok.stmt.go(inf, co, fs1, other, r, 1n+d), h)))
    case Cr.Cir.Stmt.while{+c, +body}:
      P.and.both(V.ok.expr.in(inf, c, r), V.ok.stmt.go(inf, co, fs2, body, r, 2n+d),
        P.and.l(V.ok.expr.in(inf, c, r), V.ok.stmt.go(inf, co, fs1, body, r, 2n+d), h),
        ok.stmt.agree(inf, co, fs1, fs2, body, r, 2n+d, hp,
          P.and.r(V.ok.expr.in(inf, c, r), V.ok.stmt.go(inf, co, fs1, body, r, 2n+d), h)))
    case Cr.Cir.Stmt.call{+fn, +args, +dsts, +oz}:
      ok.call.agree.idx(fs1, fs2, U32.to_nat(fn), inf, co, r, args, dsts, oz, hp, h)
    case Cr.Cir.Stmt.halt{_}:
      h

def ok.func.agree(
  +fs1: List<&2, Cr.Cir.Func>, +fs2: List<&2, Cr.Cir.Func>, f: Cr.Cir.Func,
  +hp: PrefixSigEq(fs1, fs2), +h: {V.ok.func(fs1, f) == True{} : Bool}
) -> {V.ok.func(fs2, f) == True{} : Bool}:
  match f:
    case Cr.Cir.Func{+p, +regs, +body, +ret, +oom}:
      +co = Bool.not(List.is_empty(&2, U32, oom))
      +q2 = V.ok.exprs(True{}, ret, regs) && V.ok.stmt.go(True{}, co, fs1, body, regs, 0n)
      +q1 = V.ok.oom(oom, List.length(&2, Cr.Cir.Expr, ret)) && q2
      +t1 = P.and.r(Nat.is_le(p, regs), q1, h)
      +t2 = P.and.r(V.ok.oom(oom, List.length(&2, Cr.Cir.Expr, ret)), q2, t1)
      P.and.both(Nat.is_le(p, regs), V.ok.oom(oom, List.length(&2, Cr.Cir.Expr, ret)) && (V.ok.exprs(True{}, ret, regs) && V.ok.stmt.go(True{}, co, fs2, body, regs, 0n)),
        P.and.l(Nat.is_le(p, regs), q1, h),
        P.and.both(V.ok.oom(oom, List.length(&2, Cr.Cir.Expr, ret)), V.ok.exprs(True{}, ret, regs) && V.ok.stmt.go(True{}, co, fs2, body, regs, 0n),
          P.and.l(V.ok.oom(oom, List.length(&2, Cr.Cir.Expr, ret)), q2, t1),
          P.and.both(V.ok.exprs(True{}, ret, regs), V.ok.stmt.go(True{}, co, fs2, body, regs, 0n),
            P.and.l(V.ok.exprs(True{}, ret, regs), V.ok.stmt.go(True{}, co, fs1, body, regs, 0n), t2),
            ok.stmt.agree(True{}, co, fs1, fs2, body, regs, 0n, hp,
              P.and.r(V.ok.exprs(True{}, ret, regs), V.ok.stmt.go(True{}, co, fs1, body, regs, 0n), t2)))))

def ok.funcs.agree(
  +fs1: List<&2, Cr.Cir.Func>, +fs2: List<&2, Cr.Cir.Func>, gs: List<&2, Cr.Cir.Func>,
  +hp: PrefixSigEq(fs1, fs2), +h: {V.ok.funcs(fs1, gs) == True{} : Bool}
) -> {V.ok.funcs(fs2, gs) == True{} : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      P.and.both(V.ok.func(fs2, f), V.ok.funcs(fs2, rest),
        ok.func.agree(fs1, fs2, f, hp, P.and.l(V.ok.func(fs1, f), V.ok.funcs(fs1, rest), h)),
        ok.funcs.agree(fs1, fs2, rest, hp, P.and.r(V.ok.func(fs1, f), V.ok.funcs(fs1, rest), h)))

def ok.funcs.app(
  +all_fs: List<&2, Cr.Cir.Func>, xs: List<&2, Cr.Cir.Func>, +ys: List<&2, Cr.Cir.Func>,
  +hx: {V.ok.funcs(all_fs, xs) == True{} : Bool}, +hy: {V.ok.funcs(all_fs, ys) == True{} : Bool}
) -> {V.ok.funcs(all_fs, List.append(&2, Cr.Cir.Func, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+f, +rest}:
      P.and.both(V.ok.func(all_fs, f), V.ok.funcs(all_fs, List.append(&2, Cr.Cir.Func, rest, ys)),
        P.and.l(V.ok.func(all_fs, f), V.ok.funcs(all_fs, rest), hx),
        ok.funcs.app(all_fs, rest, ys, P.and.r(V.ok.func(all_fs, f), V.ok.funcs(all_fs, rest), hx), hy))

def ok.funcs.take_l(
  +all_fs: List<&2, Cr.Cir.Func>, xs: List<&2, Cr.Cir.Func>, +ys: List<&2, Cr.Cir.Func>,
  +h: {V.ok.funcs(all_fs, List.append(&2, Cr.Cir.Func, xs, ys)) == True{} : Bool}
) -> {V.ok.funcs(all_fs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      P.and.both(V.ok.func(all_fs, f), V.ok.funcs(all_fs, rest),
        P.and.l(V.ok.func(all_fs, f), V.ok.funcs(all_fs, List.append(&2, Cr.Cir.Func, rest, ys)), h),
        ok.funcs.take_l(all_fs, rest, ys, P.and.r(V.ok.func(all_fs, f), V.ok.funcs(all_fs, List.append(&2, Cr.Cir.Func, rest, ys)), h)))

def func_sig.refl(f: Cr.Cir.Func) -> FuncSigEq(f, f):
  match f:
    case Cr.Cir.Func{_, _, _, _, _}:
      ({==}, ({==}, {==}))

def make_dispatch.sig(fs: List<&2, C.Cg.Compiled>) -> FuncSigEq(Mc.Fn.cg_dispatch.empty(), C.Cg.make_dispatch(fs)):
  match fs:
    case Nil{}:
      ({==}, ({==}, {==}))
    case Con{_, _}:
      ({==}, ({==}, {==}))

def core_prefix_sig(+fs: List<&2, C.Cg.Compiled>) ->
  PrefixSigEq(Mc.Mach.funcs(), List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(), Con{C.Cg.make_dispatch(fs), C.Cg.extract_funcs(fs)})):
  (func_sig.refl(Mc.Fn.dec()),
   (func_sig.refl(Mc.Fn.release_all()),
    (func_sig.refl(Mc.Fn.copy()),
     (func_sig.refl(Mc.Fn.unpack_pair()),
      (func_sig.refl(Mc.Fn.walk()),
       (func_sig.refl(Mc.Fn.free_cascade()),
        (func_sig.refl(Mc.Fn.copy_slow()),
         (make_dispatch.sig(fs), Unit{}))))))))

# Compiled-function context & statement combinators
# -------------------------------------------------

def HasDec(all_fs: List<&2, Cr.Cir.Func>) -> Data:
  match all_fs:
    case Nil{}:
      Empty
    case Con{Cr.Cir.Func{p, _, _, ret, oom}, _}:
      Sigma<&2, &2, {p == 1n : Nat}, _ =>
      Sigma<&2, &2, {List.length(&2, Cr.Cir.Expr, ret) == 0n : Nat}, _ =>
        {List.is_empty(&2, U32, oom) == True{} : Bool}>>

def has_dec.core(+tail: List<&2, Cr.Cir.Func>) -> HasDec(List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(), tail)):
  ({==}, ({==}, {==}))

def CtxOk(all_fs: List<&2, Cr.Cir.Func>, ctx: C.Cg.Ctx) -> Data:
  match ctx:
    case C.Cg.Ctx{_, _, _, _, _, _, _, _, _, _, cg}:
      Sigma<&2, &2, HasDec(all_fs), _ =>
        S.Trie.all(info => {S.Info.ok(all_fs, info) == True{} : Bool}, cg)>

def ctx_ok.dec(+all_fs: List<&2, Cr.Cir.Func>, +ctx: C.Cg.Ctx, +h: CtxOk(all_fs, ctx)) -> HasDec(all_fs):
  match ctx:
    case C.Cg.Ctx{_, _, _, _, _, _, _, _, _, _, _}:
      (+hd, _) = h
      hd

def ok.seq(+fs: List<&2, Cr.Cir.Func>, +a: Cr.Cir.Stmt, +b: Cr.Cir.Stmt, +R: Nat, +d: Nat,
  +ha: {V.ok.stmt.go(True{}, True{}, fs, a, R, d) == True{} : Bool},
  +hb: {V.ok.stmt.go(True{}, True{}, fs, b, R, d) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, Cr.Cir.Stmt.seq{a, b}, R, d) == True{} : Bool}:
  P.and.both(V.ok.stmt.go(True{}, True{}, fs, a, R, d), V.ok.stmt.go(True{}, True{}, fs, b, R, d), ha, hb)

def ok.if(+fs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +R: Nat, +d: Nat,
  +hc: {V.ok.expr.in(True{}, c, R) == True{} : Bool},
  +ht: {V.ok.stmt.go(True{}, True{}, fs, t, R, 2n+d) == True{} : Bool},
  +he: {V.ok.stmt.go(True{}, True{}, fs, e, R, 1n+d) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, Mc.M.if(c, t, e), R, d) == True{} : Bool}:
  P.and.both(V.ok.expr.in(True{}, c, R),
    V.ok.stmt.go(True{}, True{}, fs, t, R, 2n+d) && V.ok.stmt.go(True{}, True{}, fs, e, R, 1n+d),
    hc, P.and.both(V.ok.stmt.go(True{}, True{}, fs, t, R, 2n+d), V.ok.stmt.go(True{}, True{}, fs, e, R, 1n+d), ht, he))

def ok.when(+fs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +R: Nat, +d: Nat,
  +hc: {V.ok.expr.in(True{}, c, R) == True{} : Bool},
  +ht: {V.ok.stmt.go(True{}, True{}, fs, t, R, 2n+d) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, Mc.M.when(c, t), R, d) == True{} : Bool}:
  ok.if(fs, c, t, Cr.Cir.Stmt.nop{}, R, d, hc, ht, {==})

def ok.while(+fs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +b: Cr.Cir.Stmt, +R: Nat, +d: Nat,
  +hc: {V.ok.expr.in(True{}, c, R) == True{} : Bool},
  +hb: {V.ok.stmt.go(True{}, True{}, fs, b, R, 2n+d) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, Mc.M.while(c, b), R, d) == True{} : Bool}:
  P.and.both(V.ok.expr.in(True{}, c, R), V.ok.stmt.go(True{}, True{}, fs, b, R, 2n+d), hc, hb)

def ok.set(+fs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, +R: Nat, +d: Nat,
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +he: {V.ok.expr.in(True{}, e, R) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, Mc.M.set(r, e), R, d) == True{} : Bool}:
  P.and.both(Nat.is_lt(r, R), V.ok.expr.in(True{}, e, R), hr, he)

def ok.make(+fs: List<&2, Cr.Cir.Func>, +r: Nat, +h: Cr.Cir.Expr, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +R: Nat, +d: Nat,
  +hr: {Nat.is_lt(r, R) == True{} : Bool},
  +hh: {V.ok.expr.in(True{}, h, R) == True{} : Bool},
  +ha: {V.ok.expr.in(True{}, a, R) == True{} : Bool},
  +hb: {V.ok.expr.in(True{}, b, R) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, Mc.M.make(r, h, a, b), R, d) == True{} : Bool}:
  P.and.both(Nat.is_lt(r, R), V.ok.expr.in(True{}, h, R) && (True{} && (V.ok.expr.in(True{}, a, R) && V.ok.expr.in(True{}, b, R))),
    hr, P.and.both(V.ok.expr.in(True{}, h, R), True{} && (V.ok.expr.in(True{}, a, R) && V.ok.expr.in(True{}, b, R)),
      hh, P.and.both(V.ok.expr.in(True{}, a, R), V.ok.expr.in(True{}, b, R), ha, hb)))

def ok.e_op(+op: Cr.Cir.Op, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +R: Nat,
  +ha: {V.ok.expr.in(True{}, a, R) == True{} : Bool},
  +hb: {V.ok.expr.in(True{}, b, R) == True{} : Bool}
) -> {V.ok.expr.in(True{}, Cr.Cir.Expr.op{op, a, b}, R) == True{} : Bool}:
  P.and.both(V.ok.expr.in(True{}, a, R), V.ok.expr.in(True{}, b, R), ha, hb)

def ok.e_pick(+c: Cr.Cir.Expr, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +R: Nat,
  +hc: {V.ok.expr.in(True{}, c, R) == True{} : Bool},
  +ha: {V.ok.expr.in(True{}, a, R) == True{} : Bool},
  +hb: {V.ok.expr.in(True{}, b, R) == True{} : Bool}
) -> {V.ok.expr.in(True{}, Mc.M.pick(c, a, b), R) == True{} : Bool}:
  P.and.both(V.ok.expr.in(True{}, Mc.M.and(a, Mc.M.sub(Mc.M.c(0), c)), R),
    V.ok.expr.in(True{}, Mc.M.and(b, Mc.M.sub(c, Mc.M.c(1))), R),
    P.and.both(V.ok.expr.in(True{}, a, R), V.ok.expr.in(True{}, c, R), ha, hc),
    P.and.both(V.ok.expr.in(True{}, b, R), V.ok.expr.in(True{}, Mc.M.sub(c, Mc.M.c(1)), R), hb,
      P.and.both(V.ok.expr.in(True{}, c, R), True{}, hc, {==})))

def ok.e_max(+a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +R: Nat,
  +ha: {V.ok.expr.in(True{}, a, R) == True{} : Bool},
  +hb: {V.ok.expr.in(True{}, b, R) == True{} : Bool}
) -> {V.ok.expr.in(True{}, Mc.M.max(a, b), R) == True{} : Bool}:
  ok.e_pick(Mc.M.gt(a, b), a, b, R, ok.e_op(Cr.Cir.Op.gt_u{}, a, b, R, ha, hb), ha, hb)

def ok.e_data_of(+a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +q: Cr.Cir.Expr, +R: Nat,
  +ha: {V.ok.expr.in(True{}, a, R) == True{} : Bool},
  +hb: {V.ok.expr.in(True{}, b, R) == True{} : Bool},
  +hq: {V.ok.expr.in(True{}, q, R) == True{} : Bool}
) -> {V.ok.expr.in(True{}, Mc.M.data.of(a, b, q), R) == True{} : Bool}:
  P.and.both(V.ok.expr.in(True{}, Mc.M.and(Mc.M.f(0n, b), Mc.M.or(Mc.M.f(0n, a), Mc.M.sub(Mc.M.c(0), Mc.M.eq(q, Mc.M.c(0))))), R), True{},
    P.and.both(V.ok.expr.in(True{}, b, R),
      V.ok.expr.in(True{}, Mc.M.or(Mc.M.f(0n, a), Mc.M.sub(Mc.M.c(0), Mc.M.eq(q, Mc.M.c(0)))), R),
      hb, P.and.both(V.ok.expr.in(True{}, a, R), V.ok.expr.in(True{}, Mc.M.eq(q, Mc.M.c(0)), R),
        ha, P.and.both(V.ok.expr.in(True{}, q, R), True{}, hq, {==}))),
    {==})

def ok.e_header(+k: U32, +q: Cr.Cir.Expr, +fl: Cr.Cir.Expr, +R: Nat,
  +hq: {V.ok.expr.in(True{}, q, R) == True{} : Bool},
  +hf: {V.ok.expr.in(True{}, fl, R) == True{} : Bool}
) -> {V.ok.expr.in(True{}, Mc.M.header(k, q, fl), R) == True{} : Bool}:
  P.and.both(V.ok.expr.in(True{}, Mc.M.shl(q, Mc.M.c(6)), R), V.ok.expr.in(True{}, fl, R),
    P.and.both(V.ok.expr.in(True{}, q, R), True{}, hq, {==}), hf)

def ok.e_tag(+e: Cr.Cir.Expr, +R: Nat, +he: {V.ok.expr.in(True{}, e, R) == True{} : Bool}) ->
  {V.ok.expr.in(True{}, Mc.M.tag(e), R) == True{} : Bool}:
  P.and.both(V.ok.expr.in(True{}, e, R), True{}, he, {==})

def ok.e_tag_eq(+e: Cr.Cir.Expr, +R: Nat, +he: {V.ok.expr.in(True{}, e, R) == True{} : Bool}) ->
  {V.ok.expr.in(True{}, Mc.M.tag(e), R) && True{} == True{} : Bool}:
  P.and.both(V.ok.expr.in(True{}, Mc.M.tag(e), R), True{}, ok.e_tag(e, R, he), {==})

def ok.e_fv(+e: Cr.Cir.Expr, +R: Nat, +he: {V.ok.expr.in(True{}, e, R) == True{} : Bool}) ->
  {V.ok.expr.in(True{}, Mc.M.fv(e), R) == True{} : Bool}:
  P.and.both(V.ok.expr.in(True{}, e, R), True{}, he, {==})

def ok.e_q(+e: Cr.Cir.Expr, +R: Nat, +he: {V.ok.expr.in(True{}, e, R) == True{} : Bool}) ->
  {V.ok.expr.in(True{}, Mc.M.q(e), R) == True{} : Bool}:
  P.and.both(V.ok.expr.in(True{}, Mc.M.shr(Mc.M.f(0n, e), Mc.M.c(6)), R), True{},
    P.and.both(V.ok.expr.in(True{}, e, R), True{}, he, {==}), {==})

def ok.e_pair(+r: Nat, +R: Nat, +hr: {Nat.is_lt(r, R) == True{} : Bool}) ->
  {V.ok.expr.in(True{}, Mc.M.pair(r), R) == True{} : Bool}:
  P.and.both(V.ok.expr.in(True{}, Mc.M.and(Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(255)), R), True{},
    P.and.both(Nat.is_lt(r, R), True{}, hr, {==}), {==})

def ok.e_last(+r: Nat, +R: Nat, +hr: {Nat.is_lt(r, R) == True{} : Bool}) ->
  {V.ok.expr.in(True{}, Mc.M.last(r), R) == True{} : Bool}:
  P.and.both(
    V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.f(3n, Mc.M.g(r))), Mc.M.c(Mc.T.lab())), R),
    V.ok.expr.in(True{}, Mc.M.eq(Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(r))), Mc.M.c(Mc.N.unit())), R),
    ok.e_tag_eq(Mc.M.f(3n, Mc.M.g(r)), R, hr),
    P.and.both(Nat.is_lt(r, R), True{}, hr, {==}))

def ok.e_tup1_hdr(+r: Nat, +R: Nat, +hr: {Nat.is_lt(r, R) == True{} : Bool}) ->
  {V.ok.expr.in(True{}, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
    Mc.M.and(Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(Mc.F.data()))),
    Mc.M.shl(Mc.M.fv(Mc.M.g(r)), Mc.M.c(13))), R) == True{} : Bool}:
  P.and.both(
    V.ok.expr.in(True{}, Mc.M.and(Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(Mc.F.data())), R),
    V.ok.expr.in(True{}, Mc.M.shl(Mc.M.fv(Mc.M.g(r)), Mc.M.c(13)), R),
    P.and.both(Nat.is_lt(r, R), True{}, hr, {==}),
    P.and.both(V.ok.expr.in(True{}, Mc.M.fv(Mc.M.g(r)), R), True{}, ok.e_fv(Mc.M.g(r), R, hr), {==}))

def ok.e_flag_clean(+e: Cr.Cir.Expr, +fl: U32, +R: Nat, +he: {V.ok.expr.in(True{}, e, R) == True{} : Bool}) ->
  {V.ok.expr.in(True{}, Mc.M.flag(e, fl), R) == True{} : Bool}:
  P.and.both(V.ok.expr.in(True{}, Mc.M.and(Mc.M.f(0n, e), Mc.M.c(fl)), R), True{},
    P.and.both(V.ok.expr.in(True{}, e, R), True{}, he, {==}), {==})

def ok.inc(+fs: List<&2, Cr.Cir.Func>, +r: Nat, +R: Nat, +d: Nat,
  +hr: {Nat.is_lt(r, R) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, Mc.M.inc(r), R, d) == True{} : Bool}:
  ok.when(fs, Mc.M.ne(Mc.M.g(r), Mc.M.c(0)),
    Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
      Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))),
    R, d, P.and.both(Nat.is_lt(r, R), True{}, hr, {==}),
    ok.when(fs, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
      Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
      R, 2n+d, ok.e_flag_clean(Mc.M.g(r), Mc.F.static(), R, hr),
      P.and.both(Nat.is_lt(r, R), V.ok.expr.in(True{}, Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)), R),
        hr, P.and.both(Nat.is_lt(r, R), True{}, hr, {==}))))

def ok.dec(fs: List<&2, Cr.Cir.Func>, +r: Nat, +R: Nat, +d: Nat,
  +hd: HasDec(fs), +hr: {Nat.is_lt(r, R) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, Mc.M.dec(r), R, d) == True{} : Bool}:
  match fs:
    case Nil{}:
      Empty.absurd({V.ok.stmt.go(True{}, True{}, Nil{}, Mc.M.dec(r), R, d) == True{} : Bool}, hd)
    case Con{Cr.Cir.Func{+p, _, _, +ret, +oom}, _}:
      (+ep, (+er, +eo)) = hd
      %Equal.sym(Nat, p, 1n, ep) :
        {Nat.is_eq(1n, _) && (Nat.is_eq(0n, List.length(&2, Cr.Cir.Expr, ret)) &&
        ((Nat.is_lt(r, R) && True{}) && (True{} && (True{} && (List.is_empty(&2, U32, oom) || False{}))))) == True{} : Bool}
      %Equal.sym(Nat, List.length(&2, Cr.Cir.Expr, ret), 0n, er) :
        {Nat.is_eq(0n, _) && ((Nat.is_lt(r, R) && True{}) && (True{} && (True{} && (List.is_empty(&2, U32, oom) || False{})))) == True{} : Bool}
      %Equal.sym(Bool, List.is_empty(&2, U32, oom), True{}, eo) :
        {(Nat.is_lt(r, R) && True{}) && (True{} && (True{} && (_ || False{}))) == True{} : Bool}
      P.and.both(Nat.is_lt(r, R) && True{}, True{}, P.and.both(Nat.is_lt(r, R), True{}, hr, {==}), {==})

def ok.read_bool(+fs: List<&2, Cr.Cir.Func>, +r: Nat, +dst: Nat, +R: Nat, +d: Nat,
  +hr: {Nat.is_lt(r, R) == True{} : Bool}, +hdst: {Nat.is_lt(dst, R) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, Mc.M.read_bool(r, dst), R, d) == True{} : Bool}:
  +s_inner = ok.if(fs, Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.true())), Mc.M.set(dst, Mc.M.c(1)),
    Mc.M.if(Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.false())), Mc.M.set(dst, Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(2))),
    R, 6n+d, P.and.both(Nat.is_lt(dst, R), True{}, hdst, {==}),
    ok.set(fs, dst, Mc.M.c(1), R, 8n+d, hdst, {==}),
    ok.if(fs, Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.false())), Mc.M.set(dst, Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(2)),
      R, 7n+d, P.and.both(Nat.is_lt(dst, R), True{}, hdst, {==}),
      ok.set(fs, dst, Mc.M.c(0), R, 9n+d, hdst, {==}),
      ok.set(fs, dst, Mc.M.c(2), R, 8n+d, hdst, {==})))
  +c3 = Mc.M.and(Mc.M.last(r), Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(r))), Mc.M.c(Mc.T.lab())))
  +hc3 = P.and.both(V.ok.expr.in(True{}, Mc.M.last(r), R),
    V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(r))), Mc.M.c(Mc.T.lab())), R),
    ok.e_last(r, R, hr),
    ok.e_tag_eq(Mc.M.f(2n, Mc.M.g(r)), R, hr))
  +s_then = Mc.M.do([Mc.M.set(dst, Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(r)))),
    Mc.M.if(Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.true())), Mc.M.set(dst, Mc.M.c(1)),
      Mc.M.if(Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.false())), Mc.M.set(dst, Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(2))))])
  +s_mid = Mc.M.if(c3, s_then, Mc.M.set(dst, Mc.M.c(2)))
  +s_pair = Mc.M.if(Mc.M.pair(r), s_mid, Mc.M.set(dst, Mc.M.c(2)))
  ok.if(fs, Mc.M.eq(Mc.M.g(r), Mc.M.c(Mc.I.true())), Mc.M.set(dst, Mc.M.c(1)),
    Mc.M.if(Mc.M.eq(Mc.M.g(r), Mc.M.c(Mc.I.false())), Mc.M.set(dst, Mc.M.c(0)), s_pair),
    R, d, P.and.both(Nat.is_lt(r, R), True{}, hr, {==}),
    ok.set(fs, dst, Mc.M.c(1), R, 2n+d, hdst, {==}),
    ok.if(fs, Mc.M.eq(Mc.M.g(r), Mc.M.c(Mc.I.false())), Mc.M.set(dst, Mc.M.c(0)), s_pair,
      R, 1n+d, P.and.both(Nat.is_lt(r, R), True{}, hr, {==}),
      ok.set(fs, dst, Mc.M.c(0), R, 3n+d, hdst, {==}),
      ok.if(fs, Mc.M.pair(r), s_mid, Mc.M.set(dst, Mc.M.c(2)), R, 2n+d, ok.e_pair(r, R, hr),
        ok.if(fs, c3, s_then, Mc.M.set(dst, Mc.M.c(2)), R, 4n+d, hc3,
          ok.seq(fs, Mc.M.set(dst, Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(r)))),
            Mc.M.do([Mc.M.if(Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.true())), Mc.M.set(dst, Mc.M.c(1)),
              Mc.M.if(Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.false())), Mc.M.set(dst, Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(2))))]),
            R, 6n+d, ok.set(fs, dst, Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(r))), R, 6n+d, hdst, hr),
            ok.seq(fs, Mc.M.if(Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.true())), Mc.M.set(dst, Mc.M.c(1)),
              Mc.M.if(Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.false())), Mc.M.set(dst, Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(2)))),
              Mc.M.nop(), R, 6n+d, s_inner, {==})),
          ok.set(fs, dst, Mc.M.c(2), R, 5n+d, hdst, {==})),
        ok.set(fs, dst, Mc.M.c(2), R, 3n+d, hdst, {==}))))


# Statement lift & switch well-formedness (Data-valued)
# -----------------------------------------------------

def ok.stmt.lift(
  +fs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt, +r1: Nat, +r2: Nat, +d: Nat,
  +hr: N.Le(r1, r2), +h: {V.ok.stmt.go(True{}, True{}, fs, s, r1, 0n) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, s, r2, d) == True{} : Bool}:
  ok.stmt.mono(True{}, True{}, fs, s, r1, r2, 0n, d, hr, N.le_zero(d), h)

def StmtsOk(+fs: List<&2, Cr.Cir.Func>, ss: List<&2, Cr.Cir.Stmt>, +R: Nat) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{s, rest}:
      Sigma<&2, &2, {V.ok.stmt.go(True{}, True{}, fs, s, R, 0n) == True{} : Bool}, _ => StmtsOk(fs, rest, R)>

def stmts_ok.mono(
  +fs: List<&2, Cr.Cir.Func>, ss: List<&2, Cr.Cir.Stmt>, +r1: Nat, +r2: Nat,
  +hr: N.Le(r1, r2), +hss: StmtsOk(fs, ss, r1)
) -> StmtsOk(fs, ss, r2):
  match ss:
    case Nil{}:
      Unit{}
    case Con{+s, +rest}:
      (+hs, +hrest) = hss
      (ok.stmt.lift(fs, s, r1, r2, 0n, hr, hs), stmts_ok.mono(fs, rest, r1, r2, hr, hrest))

def ok.switch.wrap(
  +fs: List<&2, Cr.Cir.Func>, cases: List<&2, Cr.Cir.Stmt>, +inner: Cr.Cir.Stmt, +rem: Nat, +R: Nat, +d: Nat,
  +hd: N.Le(1n, d),
  +hrem: N.Le(1n+rem, Nat.add(List.length(&2, Cr.Cir.Stmt, cases), d)),
  +hinner: {V.ok.stmt.go(True{}, True{}, fs, inner, R, Nat.add(List.length(&2, Cr.Cir.Stmt, cases), d)) == True{} : Bool},
  +hcases: StmtsOk(fs, cases, R)
) -> {V.ok.stmt.go(True{}, True{}, fs, Mc.M.switch.wrap(cases, inner, rem), R, d) == True{} : Bool}:
  match cases:
    case Nil{}:
      hinner
    case Con{+s, +rest}:
      (+hs, +hrest) = hcases
      +d1 = Nat.add(List.length(&2, Cr.Cir.Stmt, rest), d)
      +hr1 : N.Le(rem, d1) = hrem
      +hrem2 : N.Le(1n+Nat.sub(rem, 1n), d1) = nat_sub1_le(rem, d1, N.le_trans(1n, d, d1, hd, N.le_add_l(List.length(&2, Cr.Cir.Stmt, rest), d)), hr1)
      +harm : {V.ok.stmt.go(True{}, True{}, fs, Cr.Cir.Stmt.arm{inner, s, rem}, R, d1) == True{} : Bool} =
        P.and.both(Nat.is_le(rem, d1),
          V.ok.stmt.go(True{}, True{}, fs, inner, R, 1n+d1) && V.ok.stmt.go(True{}, True{}, fs, s, R, 1n+d1),
          le_to_bool(rem, d1, hr1),
          P.and.both(V.ok.stmt.go(True{}, True{}, fs, inner, R, 1n+d1), V.ok.stmt.go(True{}, True{}, fs, s, R, 1n+d1),
            hinner, ok.stmt.lift(fs, s, R, R, 1n+d1, N.le_refl(R), hs)))
      ok.switch.wrap(fs, rest, Cr.Cir.Stmt.arm{inner, s, rem}, Nat.sub(rem, 1n), R, d, hd, hrem2, harm, hrest)

def ok.switch(
  +fs: List<&2, Cr.Cir.Func>, +e: Cr.Cir.Expr, +cases: List<&2, Cr.Cir.Stmt>, +other: Cr.Cir.Stmt, +R: Nat, +d: Nat,
  +he: {V.ok.expr.in(True{}, e, R) == True{} : Bool},
  +hcases: StmtsOk(fs, cases, R),
  +hother: {V.ok.stmt.go(True{}, True{}, fs, other, R, 1n+d) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, Mc.M.switch(e, cases, other), R, d) == True{} : Bool}:
  +n = List.length(&2, Cr.Cir.Stmt, cases)
  +e1 : {Nat.add(n, 1n+d) == 1n+Nat.add(n, d) : Nat} = N.add_succ_r(n, d)
  +hrem : N.Le(1n+n, Nat.add(n, 1n+d)) =
    N.le_rw_r(1n+n, 1n+Nat.add(n, d), Nat.add(n, 1n+d), Equal.sym(Nat, Nat.add(n, 1n+d), 1n+Nat.add(n, d), e1), N.le_add_r(n, d))
  +hbr : {V.ok.stmt.go(True{}, True{}, fs, Cr.Cir.Stmt.br_table{e, n}, R, Nat.add(n, 1n+d)) == True{} : Bool} =
    P.and.both(Nat.is_le(n, Nat.add(n, 1n+d)), V.ok.expr.in(True{}, e, R),
      le_to_bool(n, Nat.add(n, 1n+d), N.le_add_r(n, 1n+d)), he)
  P.and.both(V.ok.stmt.go(True{}, True{}, fs, Mc.M.switch.wrap(cases, Cr.Cir.Stmt.br_table{e, n}, n), R, 1n+d),
    V.ok.stmt.go(True{}, True{}, fs, other, R, 1n+d),
    ok.switch.wrap(fs, cases, Cr.Cir.Stmt.br_table{e, n}, n, R, 1n+d, N.le_zero(d), hrem, hbr, hcases),
    hother)

# Codegen statement helpers
# -------------------------

def ok.r_lt(+offset: Nat, +k: Nat, +R: Nat, +hk: N.Le(7n+k, R), +ho: N.Le(1n+offset, 7n)) ->
  {Nat.is_lt(Nat.add(offset, k), R) == True{} : Bool}:
  le_to_lt(Nat.add(offset, k), R, N.le_trans(1n+Nat.add(offset, k), 7n+k, R, le_add_r(1n+offset, 7n, k, ho), hk))

def ok.dec_list(+fs: List<&2, Cr.Cir.Func>, rs: List<&2, Nat>, +R: Nat, +d: Nat,
  +hd: HasDec(fs), +hrs: {V.ok.regs(rs, R) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, C.Cg.dec_list(rs), R, d) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      ok.seq(fs, Mc.M.dec(r), C.Cg.dec_list(rest), R, d,
        ok.dec(fs, r, R, d, hd, P.and.l(Nat.is_lt(r, R), V.ok.regs(rest, R), hrs)),
        ok.dec_list(fs, rest, R, d, hd, P.and.r(Nat.is_lt(r, R), V.ok.regs(rest, R), hrs)))

def ok.dec_params(+fs: List<&2, Cr.Cir.Func>, k: Nat, +R: Nat, +d: Nat,
  +hd: HasDec(fs), +hk: N.Le(k, R)
) -> {V.ok.stmt.go(True{}, True{}, fs, C.Cg.dec_params(k), R, d) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +q = p
      ok.seq(fs, Mc.M.dec(q), C.Cg.dec_params(q), R, d,
        ok.dec(fs, q, R, d, hd, le_to_lt(q, R, hk)),
        ok.dec_params(fs, q, R, d, hd, N.weaken(q, R, hk)))

def ok.stuck(+fs: List<&2, Cr.Cir.Func>, +k: Nat, +owned: List<&2, Nat>, +R: Nat, +d: Nat,
  +hd: HasDec(fs), +hk: N.Le(7n+k, R), +hown: {V.ok.regs(owned, R) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, C.Cg.stuck(k, owned), R, d) == True{} : Bool}:
  +hk0 = N.le_trans(k, 7n+k, R, N.le_add_l(7n, k), hk)
  ok.seq(fs, C.Cg.dec_list(owned),
    Mc.M.do([C.Cg.dec_params(k), Mc.M.set(C.Cg.r.st(k), Mc.M.c(3)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, d,
    ok.dec_list(fs, owned, R, d, hd, hown),
    ok.seq(fs, C.Cg.dec_params(k),
      Mc.M.do([Mc.M.set(C.Cg.r.st(k), Mc.M.c(3)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, d,
      ok.dec_params(fs, k, R, d, hd, hk0),
      ok.seq(fs, Mc.M.set(C.Cg.r.st(k), Mc.M.c(3)), Mc.M.do([Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, d,
        ok.set(fs, C.Cg.r.st(k), Mc.M.c(3), R, d, ok.r_lt(0n, k, R, hk, Unit{}), {==}),
        ok.seq(fs, Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0)), Mc.M.nop(), R, d,
          ok.set(fs, C.Cg.r.cont(k), Mc.M.c(0), R, d, ok.r_lt(2n, k, R, hk, Unit{}), {==}), {==}))))

def ok.build_self_apps(+fs: List<&2, Cr.Cir.Func>, +k: Nat, +qm: U32, i: Nat, +ta: Nat, +R: Nat, +d: Nat,
  +hi: N.Le(i, R), +hta: {Nat.is_lt(ta, R) == True{} : Bool}, +hlp: {Nat.is_lt(C.Cg.r.loop(k), R) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, C.Cg.build_self_apps(k, qm, i, ta), R, d) == True{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      +ip = p
      +qi = U32.and(U32.shrn(qm, ip), 1)
      +lp = C.Cg.r.loop(k)
      +hip = le_to_lt(ip, R, hi)
      +hglp = P.and.both(Nat.is_lt(lp, R), True{}, hlp, {==})
      +hfe = P.and.both(True{},
        V.ok.expr.in(True{}, Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(ta)), Mc.M.fv(Mc.M.g(ip))), Mc.M.c(13)), R),
        {==},
        P.and.both(V.ok.expr.in(True{}, Mc.M.max(Mc.M.fv(Mc.M.g(ta)), Mc.M.fv(Mc.M.g(ip))), R), True{},
          ok.e_max(Mc.M.fv(Mc.M.g(ta)), Mc.M.fv(Mc.M.g(ip)), R, ok.e_fv(Mc.M.g(ta), R, hta), ok.e_fv(Mc.M.g(ip), R, hip)), {==}))
      +m2 = Mc.M.make(ta, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(2, 6n))),
              Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(ta)), Mc.M.fv(Mc.M.g(ip))), Mc.M.c(13))), Mc.M.g(ta), Mc.M.g(ip))
      +mq = Mc.M.make(ta, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(qi, 6n))),
              Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(ta)), Mc.M.fv(Mc.M.g(ip))), Mc.M.c(13))), Mc.M.g(ta), Mc.M.g(ip))
      ok.seq(fs, C.Cg.build_self_apps(k, qm, ip, ta),
        Cr.Cir.Stmt.seq{Mc.M.set(lp, Mc.M.shr(Mc.M.g(lp), Mc.M.c(1))), Mc.M.if(Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), m2, mq)}, R, d,
        ok.build_self_apps(fs, k, qm, ip, ta, R, d, N.weaken(ip, R, hi), hta, hlp),
        ok.seq(fs, Mc.M.set(lp, Mc.M.shr(Mc.M.g(lp), Mc.M.c(1))), Mc.M.if(Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), m2, mq), R, d,
          ok.set(fs, lp, Mc.M.shr(Mc.M.g(lp), Mc.M.c(1)), R, d, hlp, hglp),
          ok.if(fs, Mc.M.and(Mc.M.g(lp), Mc.M.c(1)), m2, mq, R, d, hglp,
            ok.make(fs, ta, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(2, 6n))),
              Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(ta)), Mc.M.fv(Mc.M.g(ip))), Mc.M.c(13))), Mc.M.g(ta), Mc.M.g(ip), R, 2n+d,
              hta, hfe, hta, hip),
            ok.make(fs, ta, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(qi, 6n))),
              Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(ta)), Mc.M.fv(Mc.M.g(ip))), Mc.M.c(13))), Mc.M.g(ta), Mc.M.g(ip), R, 1n+d,
              hta, hfe, hta, hip))))

def ok.bail(+fs: List<&2, Cr.Cir.Func>, ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +R: Nat, +d: Nat,
  +hd: HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), R), +hown: {V.ok.regs(owned, R) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, C.Cg.bail(ctx, owned), R, d) == True{} : Bool}:
  match ctx:
    case C.Cg.Ctx{+sk, _, _, +k, +qm, _, _, +rc, _, _, _}:
      +ta = C.Cg.r.ta(k)
      +srat = Mc.Img.trie.find(rc, sk)
      +hta = ok.r_lt(4n, k, R, hk, Unit{})
      +hst = ok.r_lt(0n, k, R, hk, Unit{})
      +hres = ok.r_lt(1n, k, R, hk, Unit{})
      +hcnt = ok.r_lt(2n, k, R, hk, Unit{})
      +hloop = ok.r_lt(3n, k, R, hk, Unit{})
      +hk0 = N.le_trans(k, 7n+k, R, N.le_add_l(7n, k), hk)
      +s_t = Mc.M.do([Mc.M.set(C.Cg.r.st(k), Mc.M.c(4)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))])
      +s_e = Mc.M.do([
        Mc.M.set(ta, Mc.M.c(srat)),
        C.Cg.build_self_apps(k, qm, k, ta),
        Mc.M.set(C.Cg.r.res(k), Mc.M.g(ta)),
        Mc.M.set(C.Cg.r.st(k), Mc.M.c(2)),
        Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))])
      +ht = ok.seq(fs, Mc.M.set(C.Cg.r.st(k), Mc.M.c(4)), Mc.M.do([Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, 2n+d,
        ok.set(fs, C.Cg.r.st(k), Mc.M.c(4), R, 2n+d, hst, {==}),
        ok.seq(fs, Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0)), Mc.M.nop(), R, 2n+d,
          ok.set(fs, C.Cg.r.cont(k), Mc.M.c(0), R, 2n+d, hcnt, {==}), {==}))
      +he = ok.seq(fs, Mc.M.set(ta, Mc.M.c(srat)),
        Mc.M.do([C.Cg.build_self_apps(k, qm, k, ta), Mc.M.set(C.Cg.r.res(k), Mc.M.g(ta)),
          Mc.M.set(C.Cg.r.st(k), Mc.M.c(2)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, 1n+d,
        ok.set(fs, ta, Mc.M.c(srat), R, 1n+d, hta, {==}),
        ok.seq(fs, C.Cg.build_self_apps(k, qm, k, ta),
          Mc.M.do([Mc.M.set(C.Cg.r.res(k), Mc.M.g(ta)), Mc.M.set(C.Cg.r.st(k), Mc.M.c(2)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, 1n+d,
          ok.build_self_apps(fs, k, qm, k, ta, R, 1n+d, hk0, hta, hloop),
          ok.seq(fs, Mc.M.set(C.Cg.r.res(k), Mc.M.g(ta)),
            Mc.M.do([Mc.M.set(C.Cg.r.st(k), Mc.M.c(2)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, 1n+d,
            ok.set(fs, C.Cg.r.res(k), Mc.M.g(ta), R, 1n+d, hres, hta),
            ok.seq(fs, Mc.M.set(C.Cg.r.st(k), Mc.M.c(2)), Mc.M.do([Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, 1n+d,
              ok.set(fs, C.Cg.r.st(k), Mc.M.c(2), R, 1n+d, hst, {==}),
              ok.seq(fs, Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0)), Mc.M.nop(), R, 1n+d,
                ok.set(fs, C.Cg.r.cont(k), Mc.M.c(0), R, 1n+d, hcnt, {==}), {==})))))
      ok.seq(fs, C.Cg.dec_list(owned), Mc.M.do([Mc.M.if(Mc.M.eq(Mc.M.g(C.Cg.r.loop(k)), Mc.M.c(0)), s_t, s_e)]), R, d,
        ok.dec_list(fs, owned, R, d, hd, hown),
        ok.seq(fs, Mc.M.if(Mc.M.eq(Mc.M.g(C.Cg.r.loop(k)), Mc.M.c(0)), s_t, s_e), Mc.M.nop(), R, d,
          ok.if(fs, Mc.M.eq(Mc.M.g(C.Cg.r.loop(k)), Mc.M.c(0)), s_t, s_e, R, d,
            P.and.both(Nat.is_lt(C.Cg.r.loop(k), R), True{}, hloop, {==}), ht, he),
          {==}))

def ok.ret_val(+fs: List<&2, Cr.Cir.Func>, +k: Nat, +owned: List<&2, Nat>, +rval: Nat, +R: Nat, +d: Nat,
  +hd: HasDec(fs), +hk: N.Le(7n+k, R), +hown: {V.ok.regs(owned, R) == True{} : Bool}, +hr: {Nat.is_lt(rval, R) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, C.Cg.ret_val(k, owned, rval), R, d) == True{} : Bool}:
  +hk0 = N.le_trans(k, 7n+k, R, N.le_add_l(7n, k), hk)
  ok.seq(fs, Mc.M.set(C.Cg.r.res(k), Mc.M.g(rval)),
    Mc.M.do([C.Cg.dec_list(owned), C.Cg.dec_params(k), Mc.M.set(C.Cg.r.st(k), Mc.M.c(1)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, d,
    ok.set(fs, C.Cg.r.res(k), Mc.M.g(rval), R, d, ok.r_lt(1n, k, R, hk, Unit{}), hr),
    ok.seq(fs, C.Cg.dec_list(owned),
      Mc.M.do([C.Cg.dec_params(k), Mc.M.set(C.Cg.r.st(k), Mc.M.c(1)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, d,
      ok.dec_list(fs, owned, R, d, hd, hown),
      ok.seq(fs, C.Cg.dec_params(k),
        Mc.M.do([Mc.M.set(C.Cg.r.st(k), Mc.M.c(1)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, d,
        ok.dec_params(fs, k, R, d, hd, hk0),
        ok.seq(fs, Mc.M.set(C.Cg.r.st(k), Mc.M.c(1)), Mc.M.do([Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, d,
          ok.set(fs, C.Cg.r.st(k), Mc.M.c(1), R, d, ok.r_lt(0n, k, R, hk, Unit{}), {==}),
          ok.seq(fs, Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0)), Mc.M.nop(), R, d,
            ok.set(fs, C.Cg.r.cont(k), Mc.M.c(0), R, d, ok.r_lt(2n, k, R, hk, Unit{}), {==}), {==})))))

def ok.ret_eval(+fs: List<&2, Cr.Cir.Func>, +k: Nat, +owned: List<&2, Nat>, +reval: Nat, +R: Nat, +d: Nat,
  +hd: HasDec(fs), +hk: N.Le(7n+k, R), +hown: {V.ok.regs(owned, R) == True{} : Bool}, +hr: {Nat.is_lt(reval, R) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, C.Cg.ret_eval(k, owned, reval), R, d) == True{} : Bool}:
  +hk0 = N.le_trans(k, 7n+k, R, N.le_add_l(7n, k), hk)
  ok.seq(fs, Mc.M.set(C.Cg.r.res(k), Mc.M.g(reval)),
    Mc.M.do([C.Cg.dec_list(owned), C.Cg.dec_params(k), Mc.M.set(C.Cg.r.st(k), Mc.M.c(2)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, d,
    ok.set(fs, C.Cg.r.res(k), Mc.M.g(reval), R, d, ok.r_lt(1n, k, R, hk, Unit{}), hr),
    ok.seq(fs, C.Cg.dec_list(owned),
      Mc.M.do([C.Cg.dec_params(k), Mc.M.set(C.Cg.r.st(k), Mc.M.c(2)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, d,
      ok.dec_list(fs, owned, R, d, hd, hown),
      ok.seq(fs, C.Cg.dec_params(k),
        Mc.M.do([Mc.M.set(C.Cg.r.st(k), Mc.M.c(2)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, d,
        ok.dec_params(fs, k, R, d, hd, hk0),
        ok.seq(fs, Mc.M.set(C.Cg.r.st(k), Mc.M.c(2)), Mc.M.do([Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, d,
          ok.set(fs, C.Cg.r.st(k), Mc.M.c(2), R, d, ok.r_lt(0n, k, R, hk, Unit{}), {==}),
          ok.seq(fs, Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0)), Mc.M.nop(), R, d,
            ok.set(fs, C.Cg.r.cont(k), Mc.M.c(0), R, d, ok.r_lt(2n, k, R, hk, Unit{}), {==}), {==})))))

def ok.seq_if(+fs: List<&2, Cr.Cir.Func>, cf: Bool, +k: Nat, +s1: Cr.Cir.Stmt, +s2: Cr.Cir.Stmt, +R: Nat, +d: Nat,
  +hk: N.Le(7n+k, R),
  +h1: {V.ok.stmt.go(True{}, True{}, fs, s1, R, d) == True{} : Bool},
  +h2: {V.ok.stmt.go(True{}, True{}, fs, s2, R, 0n) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, C.Cg.seq_if(cf, k, s1, s2), R, d) == True{} : Bool}:
  match cf:
    case False{}:
      ok.seq(fs, s1, s2, R, d, h1, ok.stmt.lift(fs, s2, R, R, d, N.le_refl(R), h2))
    case True{}:
      ok.seq(fs, s1, Mc.M.when(Mc.M.eq(Mc.M.g(C.Cg.r.st(k)), Mc.M.c(0)), s2), R, d, h1,
        ok.when(fs, Mc.M.eq(Mc.M.g(C.Cg.r.st(k)), Mc.M.c(0)), s2, R, d,
          P.and.both(Nat.is_lt(C.Cg.r.st(k), R), True{}, ok.r_lt(0n, k, R, hk, Unit{}), {==}),
          ok.stmt.lift(fs, s2, R, R, 2n+d, N.le_refl(R), h2)))

def ok.assign_params(+fs: List<&2, Cr.Cir.Func>, rs: List<&2, Nat>, +i: Nat, +R: Nat, +d: Nat,
  +hl: N.Le(Nat.add(i, List.length(&2, Nat, rs)), R),
  +hrs: {V.ok.regs(rs, R) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, C.Cg.assign_params(rs, i), R, d) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +e1 = N.add_succ_r(i, List.length(&2, Nat, rest))
      +hl1 : N.Le(1n+Nat.add(i, List.length(&2, Nat, rest)), R) =
        N.le_rw_l(Nat.add(i, 1n+List.length(&2, Nat, rest)), 1n+Nat.add(i, List.length(&2, Nat, rest)), R, e1, hl)
      +hi : N.Le(1n+i, R) = N.le_trans(1n+i, 1n+Nat.add(i, List.length(&2, Nat, rest)), R, N.le_add_r(i, List.length(&2, Nat, rest)), hl1)
      ok.seq(fs, Mc.M.set(i, Mc.M.g(r)), C.Cg.assign_params(rest, 1n+i), R, d,
        ok.set(fs, i, Mc.M.g(r), R, d, le_to_lt(i, R, hi), P.and.l(Nat.is_lt(r, R), V.ok.regs(rest, R), hrs)),
        ok.assign_params(fs, rest, 1n+i, R, d, hl1, P.and.r(Nat.is_lt(r, R), V.ok.regs(rest, R), hrs)))

def expr_list.len(rs: List<&2, Nat>) ->
  {List.length(&2, Cr.Cir.Expr, C.Cg.expr_list(rs)) == List.length(&2, Nat, rs) : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Cr.Cir.Expr, C.Cg.expr_list(rest)),
        List.length(&2, Nat, rest), expr_list.len(rest))

def ok.expr_list(rs: List<&2, Nat>, +R: Nat, +hrs: {V.ok.regs(rs, R) == True{} : Bool}) ->
  {V.ok.exprs(True{}, C.Cg.expr_list(rs), R) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      P.and.both(Nat.is_lt(r, R), V.ok.exprs(True{}, C.Cg.expr_list(rest), R),
        P.and.l(Nat.is_lt(r, R), V.ok.regs(rest, R), hrs),
        ok.expr_list(rest, R, P.and.r(Nat.is_lt(r, R), V.ok.regs(rest, R), hrs)))

def ok.build_apps_regs(+fs: List<&2, Cr.Cir.Func>, args: List<&2, C.Cg.Arg>, rs: List<&2, Nat>, +dst: Nat, +R: Nat, +d: Nat,
  +hdst: {Nat.is_lt(dst, R) == True{} : Bool}, +hrs: {V.ok.regs(rs, R) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, C.Cg.build_apps_regs(args, rs, dst), R, d) == True{} : Bool}:
  match args rs:
    case Con{C.Cg.Arg{+q, _}, +rargs} Con{+r, +rrs}:
      +qv = Mc.Img.quan(q)
      +hr = P.and.l(Nat.is_lt(r, R), V.ok.regs(rrs, R), hrs)
      +hfe = P.and.both(True{},
        V.ok.expr.in(True{}, Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(r))), Mc.M.c(13)), R),
        {==},
        P.and.both(V.ok.expr.in(True{}, Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(r))), R), True{},
          ok.e_max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(r)), R, ok.e_fv(Mc.M.g(dst), R, hdst), ok.e_fv(Mc.M.g(r), R, hr)), {==}))
      ok.seq(fs, Mc.M.make(dst, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(qv, 6n))),
          Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(r))), Mc.M.c(13))), Mc.M.g(dst), Mc.M.g(r)),
        C.Cg.build_apps_regs(rargs, rrs, dst), R, d,
        ok.make(fs, dst, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(qv, 6n))),
          Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(r))), Mc.M.c(13))), Mc.M.g(dst), Mc.M.g(r), R, d,
          hdst, hfe, hdst, hr),
        ok.build_apps_regs(fs, rargs, rrs, dst, R, d, hdst, P.and.r(Nat.is_lt(r, R), V.ok.regs(rrs, R), hrs)))
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}

# Inline primitive well-formedness (Data-valued)
# ----------------------------------------------

def StmtOk0(+fs: List<&2, Cr.Cir.Func>, m: Maybe<&2, Cr.Cir.Stmt>, +R: Nat) -> Data:
  match m:
    case None{}:
      Unit
    case Some{s}:
      {V.ok.stmt.go(True{}, True{}, fs, s, R, 0n) == True{} : Bool}

def ok.emit_prim1.u32(
  +fs: List<&2, Cr.Cir.Func>, +r0: Nat, +ta: Nat, +bail: Cr.Cir.Stmt, +body: Cr.Cir.Stmt, +R: Nat,
  +hd: HasDec(fs), +hr0: {Nat.is_lt(r0, R) == True{} : Bool}, +hta: {Nat.is_lt(ta, R) == True{} : Bool},
  +hbail: {V.ok.stmt.go(True{}, True{}, fs, bail, R, 0n) == True{} : Bool},
  +hbody: {V.ok.stmt.go(True{}, True{}, fs, body, R, 0n) == True{} : Bool}
) -> StmtOk0(fs, C.Cg.emit_prim1.u32(r0, ta, bail, body), R):
  ok.if(fs, Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())),
    Mc.M.do([Mc.M.set(ta, Mc.M.f(2n, Mc.M.g(r0))), body, Mc.M.dec(r0)]), bail, R, 0n,
    ok.e_tag_eq(Mc.M.g(r0), R, hr0),
    ok.seq(fs, Mc.M.set(ta, Mc.M.f(2n, Mc.M.g(r0))), Mc.M.do([body, Mc.M.dec(r0)]), R, 2n,
      ok.set(fs, ta, Mc.M.f(2n, Mc.M.g(r0)), R, 2n, hta, hr0),
      ok.seq(fs, body, Mc.M.do([Mc.M.dec(r0)]), R, 2n, ok.stmt.lift(fs, body, R, R, 2n, N.le_refl(R), hbody),
        ok.seq(fs, Mc.M.dec(r0), Mc.M.nop(), R, 2n, ok.dec(fs, r0, R, 2n, hd, hr0), {==}))),
    ok.stmt.lift(fs, bail, R, R, 1n, N.le_refl(R), hbail))

def ok.emit_prim1.go(
  +fs: List<&2, Cr.Cir.Func>, n: Nat, +r0: Nat, +dst: Nat, +ta: Nat, +bail: Cr.Cir.Stmt, +R: Nat,
  +hd: HasDec(fs),
  +hr0: {Nat.is_lt(r0, R) == True{} : Bool}, +hdst: {Nat.is_lt(dst, R) == True{} : Bool}, +hta: {Nat.is_lt(ta, R) == True{} : Bool},
  +hbail: {V.ok.stmt.go(True{}, True{}, fs, bail, R, 0n) == True{} : Bool}
) -> StmtOk0(fs, C.Cg.emit_prim1.go(n, r0, dst, ta, bail), R):
  match n:
    case 0n:
      Unit{}
    case 1n:
      ok.emit_prim1.u32(fs, r0, ta, bail,
        Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.add(Mc.M.g(ta), Mc.M.c(1)), Mc.M.c(0)), R, hd, hr0, hta, hbail,
        ok.make(fs, dst, Mc.M.c(Mc.M.h.u32()), Mc.M.add(Mc.M.g(ta), Mc.M.c(1)), Mc.M.c(0), R, 0n,
          hdst, {==}, P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}), {==}))
    case 2n:
      ok.emit_prim1.u32(fs, r0, ta, bail,
        Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.shl(Mc.M.g(ta), Mc.M.c(1)), Mc.M.c(0)), R, hd, hr0, hta, hbail,
        ok.make(fs, dst, Mc.M.c(Mc.M.h.u32()), Mc.M.shl(Mc.M.g(ta), Mc.M.c(1)), Mc.M.c(0), R, 0n,
          hdst, {==}, P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}), {==}))
    case 3n:
      ok.emit_prim1.u32(fs, r0, ta, bail,
        Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.shr(Mc.M.g(ta), Mc.M.c(1)), Mc.M.c(0)), R, hd, hr0, hta, hbail,
        ok.make(fs, dst, Mc.M.c(Mc.M.h.u32()), Mc.M.shr(Mc.M.g(ta), Mc.M.c(1)), Mc.M.c(0), R, 0n,
          hdst, {==}, P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}), {==}))
    case 4n:
      ok.emit_prim1.u32(fs, r0, ta, bail,
        Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.sub(Mc.M.c(4294967295), Mc.M.g(ta)), Mc.M.c(0)), R, hd, hr0, hta, hbail,
        ok.make(fs, dst, Mc.M.c(Mc.M.h.u32()), Mc.M.sub(Mc.M.c(4294967295), Mc.M.g(ta)), Mc.M.c(0), R, 0n,
          hdst, {==}, hta, {==}))
    case 5n:
      ok.emit_prim1.u32(fs, r0, ta, bail,
        Mc.M.set(dst, Mc.M.pick(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))), R, hd, hr0, hta, hbail,
        ok.set(fs, dst, Mc.M.pick(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), R, 0n,
          hdst, ok.e_pick(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), R,
            P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}), {==}, {==})))
    case 6n:
      ok.if(fs, Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())),
        Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.dec(r0)]), bail, R, 0n,
        ok.e_tag_eq(Mc.M.g(r0), R, hr0),
        ok.seq(fs, Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.do([Mc.M.dec(r0)]), R, 2n,
          ok.make(fs, dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(0), R, 2n, hdst, {==}, hr0, {==}),
          ok.seq(fs, Mc.M.dec(r0), Mc.M.nop(), R, 2n, ok.dec(fs, r0, R, 2n, hd, hr0), {==})),
        ok.stmt.lift(fs, bail, R, R, 1n, N.le_refl(R), hbail))
    case 7n:
      ok.emit_prim1.u32(fs, r0, ta, bail,
        Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
          Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0))), R, hd, hr0, hta, hbail,
        ok.if(fs, Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
          Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0)), R, 0n,
          P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}),
          ok.set(fs, dst, Mc.M.c(Mc.I.zero()), R, 2n, hdst, {==}),
          ok.make(fs, dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0), R, 1n, hdst, {==}, hta, {==})))
    case 8n:
      ok.emit_prim1.u32(fs, r0, ta, bail,
        Mc.M.set(dst, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.and(Mc.M.g(ta), Mc.M.c(255)))), R, hd, hr0, hta, hbail,
        ok.set(fs, dst, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.and(Mc.M.g(ta), Mc.M.c(255))), R, 0n,
          hdst, P.and.both(Nat.is_lt(ta, R), True{}, hta, {==})))
    case 9n:
      ok.if(fs, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(8))),
        Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(3n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.dec(r0)]), bail, R, 0n,
        P.and.both(V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.word())), R),
          V.ok.expr.in(True{}, Mc.M.eq(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(8)), R),
          ok.e_tag_eq(Mc.M.g(r0), R, hr0), P.and.both(Nat.is_lt(r0, R), True{}, hr0, {==})),
        ok.seq(fs, Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(3n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.do([Mc.M.dec(r0)]), R, 2n,
          ok.make(fs, dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(3n, Mc.M.g(r0)), Mc.M.c(0), R, 2n, hdst, {==}, hr0, {==}),
          ok.seq(fs, Mc.M.dec(r0), Mc.M.nop(), R, 2n, ok.dec(fs, r0, R, 2n, hd, hr0), {==})),
        ok.stmt.lift(fs, bail, R, R, 1n, N.le_refl(R), hbail))
    case 10n:
      ok.if(fs, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(2147483648))),
        Mc.M.do([
          Mc.M.set(ta, Mc.M.shl(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(1))),
          Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
            Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0))),
          Mc.M.dec(r0)]), bail, R, 0n,
        P.and.both(V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), R),
          V.ok.expr.in(True{}, Mc.M.lt(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(2147483648)), R),
          ok.e_tag_eq(Mc.M.g(r0), R, hr0), P.and.both(Nat.is_lt(r0, R), True{}, hr0, {==})),
        ok.seq(fs, Mc.M.set(ta, Mc.M.shl(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(1))),
          Mc.M.do([
            Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
              Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0))),
            Mc.M.dec(r0)]), R, 2n,
          ok.set(fs, ta, Mc.M.shl(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(1)), R, 2n, hta, P.and.both(Nat.is_lt(r0, R), True{}, hr0, {==})),
          ok.seq(fs, Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
            Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0))), Mc.M.do([Mc.M.dec(r0)]), R, 2n,
            ok.if(fs, Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
              Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0)), R, 2n,
              P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}),
              ok.set(fs, dst, Mc.M.c(Mc.I.zero()), R, 4n, hdst, {==}),
              ok.make(fs, dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0), R, 3n, hdst, {==}, hta, {==})),
            ok.seq(fs, Mc.M.dec(r0), Mc.M.nop(), R, 2n, ok.dec(fs, r0, R, 2n, hd, hr0), {==}))),
        ok.stmt.lift(fs, bail, R, R, 1n, N.le_refl(R), hbail))
    case 11n:
      ok.seq(fs, Mc.M.read_bool(r0, ta),
        Mc.M.do([Mc.M.if(Mc.M.lt(Mc.M.g(ta), Mc.M.c(2)),
          Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(ta), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), bail)]), R, 0n,
        ok.read_bool(fs, r0, ta, R, 0n, hr0, hta),
        ok.seq(fs, Mc.M.if(Mc.M.lt(Mc.M.g(ta), Mc.M.c(2)),
          Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(ta), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), bail),
          Mc.M.nop(), R, 0n,
          ok.if(fs, Mc.M.lt(Mc.M.g(ta), Mc.M.c(2)),
            Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(ta), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), bail, R, 0n,
            P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}),
            ok.seq(fs, Mc.M.set(dst, Mc.M.pick(Mc.M.g(ta), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.do([Mc.M.dec(r0)]), R, 2n,
              ok.set(fs, dst, Mc.M.pick(Mc.M.g(ta), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true())), R, 2n,
                hdst, ok.e_pick(Mc.M.g(ta), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()), R, hta, {==}, {==})),
              ok.seq(fs, Mc.M.dec(r0), Mc.M.nop(), R, 2n, ok.dec(fs, r0, R, 2n, hd, hr0), {==})),
            ok.stmt.lift(fs, bail, R, R, 1n, N.le_refl(R), hbail)),
          {==}))
    case 12n+_:
      Unit{}

def ok.emit_prim1(
  +fs: List<&2, Cr.Cir.Func>, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +pid: U32, +r0: Nat, +dst: Nat, +R: Nat,
  +hd: HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), R), +hown: {V.ok.regs(owned, R) == True{} : Bool},
  +hr0: {Nat.is_lt(r0, R) == True{} : Bool}, +hdst: {Nat.is_lt(dst, R) == True{} : Bool}
) -> StmtOk0(fs, C.Cg.emit_prim1(ctx, owned, pid, r0, dst), R):
  +k = C.Cg.ctx.arity(ctx)
  ok.emit_prim1.go(fs, U32.to_nat(pid), r0, dst, C.Cg.r.ta(k), Mc.M.do([Mc.M.dec(r0), C.Cg.bail(ctx, owned)]), R, hd,
    hr0, hdst, ok.r_lt(4n, k, R, hk, Unit{}),
    ok.seq(fs, Mc.M.dec(r0), Mc.M.do([C.Cg.bail(ctx, owned)]), R, 0n,
      ok.dec(fs, r0, R, 0n, hd, hr0),
      ok.seq(fs, C.Cg.bail(ctx, owned), Mc.M.nop(), R, 0n, ok.bail(fs, ctx, owned, R, 0n, hd, hk, hown), {==})))

def ok.emit_prim2.pair(
  +fs: List<&2, Cr.Cir.Func>, +t0: U32, +t1: U32, +r0: Nat, +r1: Nat, +ta: Nat, +tb: Nat,
  +bail: Cr.Cir.Stmt, +body: Cr.Cir.Stmt, +R: Nat,
  +hd: HasDec(fs),
  +hr0: {Nat.is_lt(r0, R) == True{} : Bool}, +hr1: {Nat.is_lt(r1, R) == True{} : Bool},
  +hta: {Nat.is_lt(ta, R) == True{} : Bool}, +htb: {Nat.is_lt(tb, R) == True{} : Bool},
  +hbail: {V.ok.stmt.go(True{}, True{}, fs, bail, R, 0n) == True{} : Bool},
  +hbody: {V.ok.stmt.go(True{}, True{}, fs, body, R, 0n) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs,
  Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(t0)), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(t1))),
    Mc.M.do([Mc.M.set(ta, Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(tb, Mc.M.f(2n, Mc.M.g(r1))), body, Mc.M.dec(r0), Mc.M.dec(r1)]),
    bail), R, 0n) == True{} : Bool}:
  ok.if(fs, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(t0)), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(t1))),
    Mc.M.do([Mc.M.set(ta, Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(tb, Mc.M.f(2n, Mc.M.g(r1))), body, Mc.M.dec(r0), Mc.M.dec(r1)]),
    bail, R, 0n,
    P.and.both(V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(t0)), R),
      V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(t1)), R),
      ok.e_tag_eq(Mc.M.g(r0), R, hr0), ok.e_tag_eq(Mc.M.g(r1), R, hr1)),
    ok.seq(fs, Mc.M.set(ta, Mc.M.f(2n, Mc.M.g(r0))),
      Mc.M.do([Mc.M.set(tb, Mc.M.f(2n, Mc.M.g(r1))), body, Mc.M.dec(r0), Mc.M.dec(r1)]), R, 2n,
      ok.set(fs, ta, Mc.M.f(2n, Mc.M.g(r0)), R, 2n, hta, hr0),
      ok.seq(fs, Mc.M.set(tb, Mc.M.f(2n, Mc.M.g(r1))), Mc.M.do([body, Mc.M.dec(r0), Mc.M.dec(r1)]), R, 2n,
        ok.set(fs, tb, Mc.M.f(2n, Mc.M.g(r1)), R, 2n, htb, hr1),
        ok.seq(fs, body, Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1)]), R, 2n, ok.stmt.lift(fs, body, R, R, 2n, N.le_refl(R), hbody),
          ok.seq(fs, Mc.M.dec(r0), Mc.M.do([Mc.M.dec(r1)]), R, 2n, ok.dec(fs, r0, R, 2n, hd, hr0),
            ok.seq(fs, Mc.M.dec(r1), Mc.M.nop(), R, 2n, ok.dec(fs, r1, R, 2n, hd, hr1), {==}))))),
    ok.stmt.lift(fs, bail, R, R, 1n, N.le_refl(R), hbail))

def ok.emit_prim2.hi(
  +fs: List<&2, Cr.Cir.Func>, n: Nat, +r0: Nat, +r1: Nat, +dst: Nat, +ta: Nat, +tb: Nat, +tc: Nat,
  +bail: Cr.Cir.Stmt, +R: Nat,
  +hd: HasDec(fs),
  +hr0: {Nat.is_lt(r0, R) == True{} : Bool}, +hr1: {Nat.is_lt(r1, R) == True{} : Bool},
  +hdst: {Nat.is_lt(dst, R) == True{} : Bool},
  +hta: {Nat.is_lt(ta, R) == True{} : Bool}, +htb: {Nat.is_lt(tb, R) == True{} : Bool}, +htc: {Nat.is_lt(tc, R) == True{} : Bool},
  +hbail: {V.ok.stmt.go(True{}, True{}, fs, bail, R, 0n) == True{} : Bool}
) -> StmtOk0(fs, C.Cg.emit_prim2.hi(n, r0, r1, dst, ta, tb, tc, bail), R):
  match n:
    case 0n:
      ok.emit_prim2.pair(fs, Mc.T.u32(), Mc.T.u32(), r0, r1, ta, tb, bail,
        Mc.M.set(dst, Mc.M.pick(Mc.M.gt(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
        R, hd, hr0, hr1, hta, htb, hbail,
        ok.set(fs, dst, Mc.M.pick(Mc.M.gt(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), R, 0n,
          hdst, ok.e_pick(Mc.M.gt(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), R,
            P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==}, {==})))
    case 1n:
      ok.emit_prim2.pair(fs, Mc.T.u32(), Mc.T.u32(), r0, r1, ta, tb, bail,
        Mc.M.set(dst, Mc.M.pick(Mc.M.ge(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
        R, hd, hr0, hr1, hta, htb, hbail,
        ok.set(fs, dst, Mc.M.pick(Mc.M.ge(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), R, 0n,
          hdst, ok.e_pick(Mc.M.ge(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), R,
            P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==}, {==})))
    case 2n:
      +c0 = Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(8)))
      +c1 = Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r1)), Mc.M.c(8)))
      ok.if(fs, Mc.M.and(c0, c1),
        Mc.M.do([
          Mc.M.set(dst, Mc.M.pick(Mc.M.eq(Mc.M.f(3n, Mc.M.g(r0)), Mc.M.f(3n, Mc.M.g(r1))), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
          Mc.M.dec(r0), Mc.M.dec(r1)]), bail, R, 0n,
        P.and.both(V.ok.expr.in(True{}, c0, R), V.ok.expr.in(True{}, c1, R),
          P.and.both(V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.word())), R),
            V.ok.expr.in(True{}, Mc.M.eq(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(8)), R),
            ok.e_tag_eq(Mc.M.g(r0), R, hr0), P.and.both(Nat.is_lt(r0, R), True{}, hr0, {==})),
          P.and.both(V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.word())), R),
            V.ok.expr.in(True{}, Mc.M.eq(Mc.M.f(2n, Mc.M.g(r1)), Mc.M.c(8)), R),
            ok.e_tag_eq(Mc.M.g(r1), R, hr1), P.and.both(Nat.is_lt(r1, R), True{}, hr1, {==}))),
        ok.seq(fs, Mc.M.set(dst, Mc.M.pick(Mc.M.eq(Mc.M.f(3n, Mc.M.g(r0)), Mc.M.f(3n, Mc.M.g(r1))), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
          Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1)]), R, 2n,
          ok.set(fs, dst, Mc.M.pick(Mc.M.eq(Mc.M.f(3n, Mc.M.g(r0)), Mc.M.f(3n, Mc.M.g(r1))), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), R, 2n,
            hdst, ok.e_pick(Mc.M.eq(Mc.M.f(3n, Mc.M.g(r0)), Mc.M.f(3n, Mc.M.g(r1))), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), R,
              P.and.both(Nat.is_lt(r0, R), Nat.is_lt(r1, R), hr0, hr1), {==}, {==})),
          ok.seq(fs, Mc.M.dec(r0), Mc.M.do([Mc.M.dec(r1)]), R, 2n, ok.dec(fs, r0, R, 2n, hd, hr0),
            ok.seq(fs, Mc.M.dec(r1), Mc.M.nop(), R, 2n, ok.dec(fs, r1, R, 2n, hd, hr1), {==}))),
        ok.stmt.lift(fs, bail, R, R, 1n, N.le_refl(R), hbail))
    case 3n:
      +s_in = Mc.M.if(Mc.M.ge(Mc.M.g(tb), Mc.M.g(ta)),
        Mc.M.do([
          Mc.M.if(Mc.M.eq(Mc.M.g(tb), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
            Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(tb), Mc.M.c(0))),
          Mc.M.dec(r0), Mc.M.dec(r1)]), bail)
      ok.if(fs, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.nat()))),
        Mc.M.do([Mc.M.set(ta, Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(tb, Mc.M.add(Mc.M.g(ta), Mc.M.f(2n, Mc.M.g(r1)))), s_in]), bail, R, 0n,
        P.and.both(V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), R),
          V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.nat())), R),
          ok.e_tag_eq(Mc.M.g(r0), R, hr0), ok.e_tag_eq(Mc.M.g(r1), R, hr1)),
        ok.seq(fs, Mc.M.set(ta, Mc.M.f(2n, Mc.M.g(r0))),
          Mc.M.do([Mc.M.set(tb, Mc.M.add(Mc.M.g(ta), Mc.M.f(2n, Mc.M.g(r1)))), s_in]), R, 2n,
          ok.set(fs, ta, Mc.M.f(2n, Mc.M.g(r0)), R, 2n, hta, hr0),
          ok.seq(fs, Mc.M.set(tb, Mc.M.add(Mc.M.g(ta), Mc.M.f(2n, Mc.M.g(r1)))), Mc.M.do([s_in]), R, 2n,
            ok.set(fs, tb, Mc.M.add(Mc.M.g(ta), Mc.M.f(2n, Mc.M.g(r1))), R, 2n, htb, P.and.both(Nat.is_lt(ta, R), Nat.is_lt(r1, R), hta, hr1)),
            ok.seq(fs, s_in, Mc.M.nop(), R, 2n,
              ok.if(fs, Mc.M.ge(Mc.M.g(tb), Mc.M.g(ta)),
                Mc.M.do([
                  Mc.M.if(Mc.M.eq(Mc.M.g(tb), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
                    Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(tb), Mc.M.c(0))),
                  Mc.M.dec(r0), Mc.M.dec(r1)]), bail, R, 2n,
                P.and.both(Nat.is_lt(tb, R), Nat.is_lt(ta, R), htb, hta),
                ok.seq(fs, Mc.M.if(Mc.M.eq(Mc.M.g(tb), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
                  Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(tb), Mc.M.c(0))),
                  Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1)]), R, 4n,
                  ok.if(fs, Mc.M.eq(Mc.M.g(tb), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
                    Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(tb), Mc.M.c(0)), R, 4n,
                    P.and.both(Nat.is_lt(tb, R), True{}, htb, {==}),
                    ok.set(fs, dst, Mc.M.c(Mc.I.zero()), R, 6n, hdst, {==}),
                    ok.make(fs, dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(tb), Mc.M.c(0), R, 5n, hdst, {==}, htb, {==})),
                  ok.seq(fs, Mc.M.dec(r0), Mc.M.do([Mc.M.dec(r1)]), R, 4n, ok.dec(fs, r0, R, 4n, hd, hr0),
                    ok.seq(fs, Mc.M.dec(r1), Mc.M.nop(), R, 4n, ok.dec(fs, r1, R, 4n, hd, hr1), {==}))),
                ok.stmt.lift(fs, bail, R, R, 3n, N.le_refl(R), hbail)),
              {==}))),
        ok.stmt.lift(fs, bail, R, R, 1n, N.le_refl(R), hbail))
    case 4n:
      ok.emit_prim2.pair(fs, Mc.T.nat(), Mc.T.nat(), r0, r1, ta, tb, bail,
        Mc.M.if(Mc.M.le(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
          Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.sub(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0))),
        R, hd, hr0, hr1, hta, htb, hbail,
        ok.if(fs, Mc.M.le(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
          Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.sub(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0)), R, 0n,
          P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb),
          ok.set(fs, dst, Mc.M.c(Mc.I.zero()), R, 2n, hdst, {==}),
          ok.make(fs, dst, Mc.M.c(Mc.M.h.nat()), Mc.M.sub(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0), R, 1n,
            hdst, {==}, P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==})))
    case 5n:
      ok.emit_prim2.pair(fs, Mc.T.nat(), Mc.T.nat(), r0, r1, ta, tb, bail,
        Mc.M.set(dst, Mc.M.pick(Mc.M.eq(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
        R, hd, hr0, hr1, hta, htb, hbail,
        ok.set(fs, dst, Mc.M.pick(Mc.M.eq(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), R, 0n,
          hdst, ok.e_pick(Mc.M.eq(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), R,
            P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==}, {==})))
    case 6n:
      ok.emit_prim2.pair(fs, Mc.T.nat(), Mc.T.nat(), r0, r1, ta, tb, bail,
        Mc.M.set(dst, Mc.M.pick(Mc.M.lt(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
        R, hd, hr0, hr1, hta, htb, hbail,
        ok.set(fs, dst, Mc.M.pick(Mc.M.lt(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), R, 0n,
          hdst, ok.e_pick(Mc.M.lt(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), R,
            P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==}, {==})))
    case 7n:
      ok.emit_prim2.pair(fs, Mc.T.nat(), Mc.T.nat(), r0, r1, ta, tb, bail,
        Mc.M.set(dst, Mc.M.pick(Mc.M.ge(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
        R, hd, hr0, hr1, hta, htb, hbail,
        ok.set(fs, dst, Mc.M.pick(Mc.M.ge(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), R, 0n,
          hdst, ok.e_pick(Mc.M.ge(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), R,
            P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==}, {==})))
    case 8n:
      ok.emit_prim2.pair(fs, Mc.T.nat(), Mc.T.nat(), r0, r1, ta, tb, bail,
        Mc.M.do([Mc.M.set(tc, Mc.M.max(Mc.M.g(ta), Mc.M.g(tb))),
          Mc.M.if(Mc.M.eq(Mc.M.g(tc), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
            Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(tc), Mc.M.c(0)))]),
        R, hd, hr0, hr1, hta, htb, hbail,
        ok.seq(fs, Mc.M.set(tc, Mc.M.max(Mc.M.g(ta), Mc.M.g(tb))),
          Mc.M.do([Mc.M.if(Mc.M.eq(Mc.M.g(tc), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
            Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(tc), Mc.M.c(0)))]), R, 0n,
          ok.set(fs, tc, Mc.M.max(Mc.M.g(ta), Mc.M.g(tb)), R, 0n, htc, ok.e_max(Mc.M.g(ta), Mc.M.g(tb), R, hta, htb)),
          ok.seq(fs, Mc.M.if(Mc.M.eq(Mc.M.g(tc), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
            Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(tc), Mc.M.c(0))), Mc.M.nop(), R, 0n,
            ok.if(fs, Mc.M.eq(Mc.M.g(tc), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
              Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(tc), Mc.M.c(0)), R, 0n,
              P.and.both(Nat.is_lt(tc, R), True{}, htc, {==}),
              ok.set(fs, dst, Mc.M.c(Mc.I.zero()), R, 2n, hdst, {==}),
              ok.make(fs, dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(tc), Mc.M.c(0), R, 1n, hdst, {==}, htc, {==})),
            {==})))
    case 9n:
      +c1 = Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r1)), Mc.M.f(2n, Mc.M.g(r0))))
      ok.if(fs, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), c1),
        Mc.M.do([
          Mc.M.set(ta, Mc.M.f(3n, Mc.M.g(r1))),
          Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
            Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0))),
          Mc.M.dec(r0), Mc.M.dec(r1)]), bail, R, 0n,
        P.and.both(V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), R), V.ok.expr.in(True{}, c1, R),
          ok.e_tag_eq(Mc.M.g(r0), R, hr0),
          P.and.both(V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r1)), Mc.M.c(Mc.T.word())), R),
            V.ok.expr.in(True{}, Mc.M.eq(Mc.M.f(2n, Mc.M.g(r1)), Mc.M.f(2n, Mc.M.g(r0))), R),
            ok.e_tag_eq(Mc.M.g(r1), R, hr1), P.and.both(Nat.is_lt(r1, R), Nat.is_lt(r0, R), hr1, hr0))),
        ok.seq(fs, Mc.M.set(ta, Mc.M.f(3n, Mc.M.g(r1))),
          Mc.M.do([
            Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
              Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0))),
            Mc.M.dec(r0), Mc.M.dec(r1)]), R, 2n,
          ok.set(fs, ta, Mc.M.f(3n, Mc.M.g(r1)), R, 2n, hta, hr1),
          ok.seq(fs, Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
            Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0))),
            Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1)]), R, 2n,
            ok.if(fs, Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
              Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0)), R, 2n,
              P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}),
              ok.set(fs, dst, Mc.M.c(Mc.I.zero()), R, 4n, hdst, {==}),
              ok.make(fs, dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0), R, 3n, hdst, {==}, hta, {==})),
            ok.seq(fs, Mc.M.dec(r0), Mc.M.do([Mc.M.dec(r1)]), R, 2n, ok.dec(fs, r0, R, 2n, hd, hr0),
              ok.seq(fs, Mc.M.dec(r1), Mc.M.nop(), R, 2n, ok.dec(fs, r1, R, 2n, hd, hr1), {==})))),
        ok.stmt.lift(fs, bail, R, R, 1n, N.le_refl(R), hbail))
    case 10n:
      +hw_a = P.and.both(V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(ta))), Mc.M.c(Mc.T.word())), R),
        V.ok.expr.in(True{}, Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(ta))), Mc.M.c(8)), R),
        ok.e_tag_eq(Mc.M.f(2n, Mc.M.g(ta)), R, hta), P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}))
      +hw_b = P.and.both(V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(tb))), Mc.M.c(Mc.T.word())), R),
        V.ok.expr.in(True{}, Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(tb))), Mc.M.c(8)), R),
        ok.e_tag_eq(Mc.M.f(2n, Mc.M.g(tb)), R, htb), P.and.both(Nat.is_lt(tb, R), True{}, htb, {==}))
      +s_loop = Mc.M.while(Mc.M.or(Mc.M.eq(Mc.M.g(tc), Mc.M.c(1)), Mc.M.eq(Mc.M.g(tc), Mc.M.c(4))),
        Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(ta)), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.tag(Mc.M.g(tb)), Mc.M.c(Mc.T.con()))),
          Mc.M.if(Mc.M.and(
            Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(ta))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(ta))), Mc.M.c(8))),
            Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(tb))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(tb))), Mc.M.c(8)))),
            Mc.M.do([
              Mc.M.when(Mc.M.ne(Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(ta))), Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(tb)))),
                Mc.M.set(tc, Mc.M.c(4))),
              Mc.M.set(ta, Mc.M.f(3n, Mc.M.g(ta))), Mc.M.set(tb, Mc.M.f(3n, Mc.M.g(tb)))]),
            Mc.M.set(tc, Mc.M.c(0))),
        Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.g(ta), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.g(tb), Mc.M.c(Mc.I.nil()))),
          Mc.M.set(tc, Mc.M.pick(Mc.M.eq(Mc.M.g(tc), Mc.M.c(1)), Mc.M.c(3), Mc.M.c(2))),
        Mc.M.if(Mc.M.or(
          Mc.M.and(Mc.M.eq(Mc.M.g(ta), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.tag(Mc.M.g(tb)), Mc.M.c(Mc.T.con()))),
          Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(ta)), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(tb), Mc.M.c(Mc.I.nil())))),
          Mc.M.set(tc, Mc.M.c(2)),
          Mc.M.set(tc, Mc.M.c(0))))))
      +h_loop = ok.while(fs, Mc.M.or(Mc.M.eq(Mc.M.g(tc), Mc.M.c(1)), Mc.M.eq(Mc.M.g(tc), Mc.M.c(4))),
        Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(ta)), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.tag(Mc.M.g(tb)), Mc.M.c(Mc.T.con()))),
          Mc.M.if(Mc.M.and(
            Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(ta))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(ta))), Mc.M.c(8))),
            Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(tb))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(tb))), Mc.M.c(8)))),
            Mc.M.do([
              Mc.M.when(Mc.M.ne(Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(ta))), Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(tb)))),
                Mc.M.set(tc, Mc.M.c(4))),
              Mc.M.set(ta, Mc.M.f(3n, Mc.M.g(ta))), Mc.M.set(tb, Mc.M.f(3n, Mc.M.g(tb)))]),
            Mc.M.set(tc, Mc.M.c(0))),
        Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.g(ta), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.g(tb), Mc.M.c(Mc.I.nil()))),
          Mc.M.set(tc, Mc.M.pick(Mc.M.eq(Mc.M.g(tc), Mc.M.c(1)), Mc.M.c(3), Mc.M.c(2))),
        Mc.M.if(Mc.M.or(
          Mc.M.and(Mc.M.eq(Mc.M.g(ta), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.tag(Mc.M.g(tb)), Mc.M.c(Mc.T.con()))),
          Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(ta)), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(tb), Mc.M.c(Mc.I.nil())))),
          Mc.M.set(tc, Mc.M.c(2)),
          Mc.M.set(tc, Mc.M.c(0))))), R, 0n,
        P.and.both(V.ok.expr.in(True{}, Mc.M.eq(Mc.M.g(tc), Mc.M.c(1)), R),
          V.ok.expr.in(True{}, Mc.M.eq(Mc.M.g(tc), Mc.M.c(4)), R),
          P.and.both(Nat.is_lt(tc, R), True{}, htc, {==}), P.and.both(Nat.is_lt(tc, R), True{}, htc, {==})),
        ok.if(fs, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(ta)), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.tag(Mc.M.g(tb)), Mc.M.c(Mc.T.con()))),
          Mc.M.if(Mc.M.and(
            Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(ta))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(ta))), Mc.M.c(8))),
            Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(tb))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(tb))), Mc.M.c(8)))),
            Mc.M.do([
              Mc.M.when(Mc.M.ne(Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(ta))), Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(tb)))),
                Mc.M.set(tc, Mc.M.c(4))),
              Mc.M.set(ta, Mc.M.f(3n, Mc.M.g(ta))), Mc.M.set(tb, Mc.M.f(3n, Mc.M.g(tb)))]),
            Mc.M.set(tc, Mc.M.c(0))),
          Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.g(ta), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.g(tb), Mc.M.c(Mc.I.nil()))),
            Mc.M.set(tc, Mc.M.pick(Mc.M.eq(Mc.M.g(tc), Mc.M.c(1)), Mc.M.c(3), Mc.M.c(2))),
          Mc.M.if(Mc.M.or(
            Mc.M.and(Mc.M.eq(Mc.M.g(ta), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.tag(Mc.M.g(tb)), Mc.M.c(Mc.T.con()))),
            Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(ta)), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(tb), Mc.M.c(Mc.I.nil())))),
            Mc.M.set(tc, Mc.M.c(2)), Mc.M.set(tc, Mc.M.c(0)))), R, 2n,
          P.and.both(V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(ta)), Mc.M.c(Mc.T.con())), R),
            V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(tb)), Mc.M.c(Mc.T.con())), R),
            ok.e_tag_eq(Mc.M.g(ta), R, hta), ok.e_tag_eq(Mc.M.g(tb), R, htb)),
          ok.if(fs, Mc.M.and(
            Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(ta))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(ta))), Mc.M.c(8))),
            Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(tb))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(tb))), Mc.M.c(8)))),
            Mc.M.do([
              Mc.M.when(Mc.M.ne(Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(ta))), Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(tb)))),
                Mc.M.set(tc, Mc.M.c(4))),
              Mc.M.set(ta, Mc.M.f(3n, Mc.M.g(ta))), Mc.M.set(tb, Mc.M.f(3n, Mc.M.g(tb)))]),
            Mc.M.set(tc, Mc.M.c(0)), R, 4n,
            P.and.both(
              V.ok.expr.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(ta))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(ta))), Mc.M.c(8))), R),
              V.ok.expr.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(tb))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(tb))), Mc.M.c(8))), R),
              hw_a, hw_b),
            ok.seq(fs, Mc.M.when(Mc.M.ne(Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(ta))), Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(tb)))), Mc.M.set(tc, Mc.M.c(4))),
              Mc.M.do([Mc.M.set(ta, Mc.M.f(3n, Mc.M.g(ta))), Mc.M.set(tb, Mc.M.f(3n, Mc.M.g(tb)))]), R, 6n,
              ok.when(fs, Mc.M.ne(Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(ta))), Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(tb)))), Mc.M.set(tc, Mc.M.c(4)), R, 6n,
                P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), ok.set(fs, tc, Mc.M.c(4), R, 8n, htc, {==})),
              ok.seq(fs, Mc.M.set(ta, Mc.M.f(3n, Mc.M.g(ta))), Mc.M.do([Mc.M.set(tb, Mc.M.f(3n, Mc.M.g(tb)))]), R, 6n,
                ok.set(fs, ta, Mc.M.f(3n, Mc.M.g(ta)), R, 6n, hta, hta),
                ok.seq(fs, Mc.M.set(tb, Mc.M.f(3n, Mc.M.g(tb))), Mc.M.nop(), R, 6n,
                  ok.set(fs, tb, Mc.M.f(3n, Mc.M.g(tb)), R, 6n, htb, htb), {==}))),
            ok.set(fs, tc, Mc.M.c(0), R, 5n, htc, {==})),
          ok.if(fs, Mc.M.and(Mc.M.eq(Mc.M.g(ta), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.g(tb), Mc.M.c(Mc.I.nil()))),
            Mc.M.set(tc, Mc.M.pick(Mc.M.eq(Mc.M.g(tc), Mc.M.c(1)), Mc.M.c(3), Mc.M.c(2))),
            Mc.M.if(Mc.M.or(
              Mc.M.and(Mc.M.eq(Mc.M.g(ta), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.tag(Mc.M.g(tb)), Mc.M.c(Mc.T.con()))),
              Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(ta)), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(tb), Mc.M.c(Mc.I.nil())))),
              Mc.M.set(tc, Mc.M.c(2)), Mc.M.set(tc, Mc.M.c(0))), R, 3n,
            P.and.both(V.ok.expr.in(True{}, Mc.M.eq(Mc.M.g(ta), Mc.M.c(Mc.I.nil())), R),
              V.ok.expr.in(True{}, Mc.M.eq(Mc.M.g(tb), Mc.M.c(Mc.I.nil())), R),
              P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}), P.and.both(Nat.is_lt(tb, R), True{}, htb, {==})),
            ok.set(fs, tc, Mc.M.pick(Mc.M.eq(Mc.M.g(tc), Mc.M.c(1)), Mc.M.c(3), Mc.M.c(2)), R, 5n,
              htc, ok.e_pick(Mc.M.eq(Mc.M.g(tc), Mc.M.c(1)), Mc.M.c(3), Mc.M.c(2), R,
                P.and.both(Nat.is_lt(tc, R), True{}, htc, {==}), {==}, {==})),
            ok.if(fs, Mc.M.or(
              Mc.M.and(Mc.M.eq(Mc.M.g(ta), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.tag(Mc.M.g(tb)), Mc.M.c(Mc.T.con()))),
              Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(ta)), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(tb), Mc.M.c(Mc.I.nil())))),
              Mc.M.set(tc, Mc.M.c(2)), Mc.M.set(tc, Mc.M.c(0)), R, 4n,
              P.and.both(
                V.ok.expr.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.g(ta), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.tag(Mc.M.g(tb)), Mc.M.c(Mc.T.con()))), R),
                V.ok.expr.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(ta)), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(tb), Mc.M.c(Mc.I.nil()))), R),
                P.and.both(V.ok.expr.in(True{}, Mc.M.eq(Mc.M.g(ta), Mc.M.c(Mc.I.nil())), R),
                  V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(tb)), Mc.M.c(Mc.T.con())), R),
                  P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}), ok.e_tag_eq(Mc.M.g(tb), R, htb)),
                P.and.both(V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(ta)), Mc.M.c(Mc.T.con())), R),
                  V.ok.expr.in(True{}, Mc.M.eq(Mc.M.g(tb), Mc.M.c(Mc.I.nil())), R),
                  ok.e_tag_eq(Mc.M.g(ta), R, hta), P.and.both(Nat.is_lt(tb, R), True{}, htb, {==}))),
              ok.set(fs, tc, Mc.M.c(2), R, 6n, htc, {==}),
              ok.set(fs, tc, Mc.M.c(0), R, 5n, htc, {==})))))
      +s_end = Mc.M.if(Mc.M.ge(Mc.M.g(tc), Mc.M.c(2)),
        Mc.M.do([
          Mc.M.set(dst, Mc.M.pick(Mc.M.eq(Mc.M.g(tc), Mc.M.c(3)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
          Mc.M.dec(r0), Mc.M.dec(r1)]), bail)
      +h_end = ok.if(fs, Mc.M.ge(Mc.M.g(tc), Mc.M.c(2)),
        Mc.M.do([
          Mc.M.set(dst, Mc.M.pick(Mc.M.eq(Mc.M.g(tc), Mc.M.c(3)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
          Mc.M.dec(r0), Mc.M.dec(r1)]), bail, R, 0n,
        P.and.both(Nat.is_lt(tc, R), True{}, htc, {==}),
        ok.seq(fs, Mc.M.set(dst, Mc.M.pick(Mc.M.eq(Mc.M.g(tc), Mc.M.c(3)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
          Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1)]), R, 2n,
          ok.set(fs, dst, Mc.M.pick(Mc.M.eq(Mc.M.g(tc), Mc.M.c(3)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), R, 2n,
            hdst, ok.e_pick(Mc.M.eq(Mc.M.g(tc), Mc.M.c(3)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), R,
              P.and.both(Nat.is_lt(tc, R), True{}, htc, {==}), {==}, {==})),
          ok.seq(fs, Mc.M.dec(r0), Mc.M.do([Mc.M.dec(r1)]), R, 2n, ok.dec(fs, r0, R, 2n, hd, hr0),
            ok.seq(fs, Mc.M.dec(r1), Mc.M.nop(), R, 2n, ok.dec(fs, r1, R, 2n, hd, hr1), {==}))),
        ok.stmt.lift(fs, bail, R, R, 1n, N.le_refl(R), hbail))
      ok.seq(fs, Mc.M.set(ta, Mc.M.g(r0)), Mc.M.do([Mc.M.set(tb, Mc.M.g(r1)), Mc.M.set(tc, Mc.M.c(1)), s_loop, s_end]), R, 0n,
        ok.set(fs, ta, Mc.M.g(r0), R, 0n, hta, hr0),
        ok.seq(fs, Mc.M.set(tb, Mc.M.g(r1)), Mc.M.do([Mc.M.set(tc, Mc.M.c(1)), s_loop, s_end]), R, 0n,
          ok.set(fs, tb, Mc.M.g(r1), R, 0n, htb, hr1),
          ok.seq(fs, Mc.M.set(tc, Mc.M.c(1)), Mc.M.do([s_loop, s_end]), R, 0n,
            ok.set(fs, tc, Mc.M.c(1), R, 0n, htc, {==}),
            ok.seq(fs, s_loop, Mc.M.do([s_end]), R, 0n, h_loop,
              ok.seq(fs, s_end, Mc.M.nop(), R, 0n, h_end, {==})))))
    case 11n:
      +s_if = Mc.M.if(Mc.M.and(Mc.M.lt(Mc.M.g(ta), Mc.M.c(2)), Mc.M.lt(Mc.M.g(tb), Mc.M.c(2))),
        Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.and(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
          Mc.M.dec(r0), Mc.M.dec(r1)]), bail)
      ok.seq(fs, Mc.M.read_bool(r0, ta), Mc.M.do([Mc.M.read_bool(r1, tb), s_if]), R, 0n,
        ok.read_bool(fs, r0, ta, R, 0n, hr0, hta),
        ok.seq(fs, Mc.M.read_bool(r1, tb), Mc.M.do([s_if]), R, 0n,
          ok.read_bool(fs, r1, tb, R, 0n, hr1, htb),
          ok.seq(fs, s_if, Mc.M.nop(), R, 0n,
            ok.if(fs, Mc.M.and(Mc.M.lt(Mc.M.g(ta), Mc.M.c(2)), Mc.M.lt(Mc.M.g(tb), Mc.M.c(2))),
              Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.and(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
                Mc.M.dec(r0), Mc.M.dec(r1)]), bail, R, 0n,
              P.and.both(V.ok.expr.in(True{}, Mc.M.lt(Mc.M.g(ta), Mc.M.c(2)), R),
                V.ok.expr.in(True{}, Mc.M.lt(Mc.M.g(tb), Mc.M.c(2)), R),
                P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}), P.and.both(Nat.is_lt(tb, R), True{}, htb, {==})),
              ok.seq(fs, Mc.M.set(dst, Mc.M.pick(Mc.M.and(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
                Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1)]), R, 2n,
                ok.set(fs, dst, Mc.M.pick(Mc.M.and(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), R, 2n,
                  hdst, ok.e_pick(Mc.M.and(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), R,
                    P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==}, {==})),
                ok.seq(fs, Mc.M.dec(r0), Mc.M.do([Mc.M.dec(r1)]), R, 2n, ok.dec(fs, r0, R, 2n, hd, hr0),
                  ok.seq(fs, Mc.M.dec(r1), Mc.M.nop(), R, 2n, ok.dec(fs, r1, R, 2n, hd, hr1), {==}))),
              ok.stmt.lift(fs, bail, R, R, 1n, N.le_refl(R), hbail)),
            {==})))
    case 12n:
      +s_if = Mc.M.if(Mc.M.and(Mc.M.lt(Mc.M.g(ta), Mc.M.c(2)), Mc.M.lt(Mc.M.g(tb), Mc.M.c(2))),
        Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.or(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
          Mc.M.dec(r0), Mc.M.dec(r1)]), bail)
      ok.seq(fs, Mc.M.read_bool(r0, ta), Mc.M.do([Mc.M.read_bool(r1, tb), s_if]), R, 0n,
        ok.read_bool(fs, r0, ta, R, 0n, hr0, hta),
        ok.seq(fs, Mc.M.read_bool(r1, tb), Mc.M.do([s_if]), R, 0n,
          ok.read_bool(fs, r1, tb, R, 0n, hr1, htb),
          ok.seq(fs, s_if, Mc.M.nop(), R, 0n,
            ok.if(fs, Mc.M.and(Mc.M.lt(Mc.M.g(ta), Mc.M.c(2)), Mc.M.lt(Mc.M.g(tb), Mc.M.c(2))),
              Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.or(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
                Mc.M.dec(r0), Mc.M.dec(r1)]), bail, R, 0n,
              P.and.both(V.ok.expr.in(True{}, Mc.M.lt(Mc.M.g(ta), Mc.M.c(2)), R),
                V.ok.expr.in(True{}, Mc.M.lt(Mc.M.g(tb), Mc.M.c(2)), R),
                P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}), P.and.both(Nat.is_lt(tb, R), True{}, htb, {==})),
              ok.seq(fs, Mc.M.set(dst, Mc.M.pick(Mc.M.or(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
                Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1)]), R, 2n,
                ok.set(fs, dst, Mc.M.pick(Mc.M.or(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), R, 2n,
                  hdst, ok.e_pick(Mc.M.or(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), R,
                    P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==}, {==})),
                ok.seq(fs, Mc.M.dec(r0), Mc.M.do([Mc.M.dec(r1)]), R, 2n, ok.dec(fs, r0, R, 2n, hd, hr0),
                  ok.seq(fs, Mc.M.dec(r1), Mc.M.nop(), R, 2n, ok.dec(fs, r1, R, 2n, hd, hr1), {==}))),
              ok.stmt.lift(fs, bail, R, R, 1n, N.le_refl(R), hbail)),
            {==})))
    case 13n+_:
      Unit{}

def ok.emit_prim2.go(
  +fs: List<&2, Cr.Cir.Func>, n: Nat, +r0: Nat, +r1: Nat, +dst: Nat, +ta: Nat, +tb: Nat, +tc: Nat,
  +bail: Cr.Cir.Stmt, +R: Nat,
  +hd: HasDec(fs),
  +hr0: {Nat.is_lt(r0, R) == True{} : Bool}, +hr1: {Nat.is_lt(r1, R) == True{} : Bool},
  +hdst: {Nat.is_lt(dst, R) == True{} : Bool},
  +hta: {Nat.is_lt(ta, R) == True{} : Bool}, +htb: {Nat.is_lt(tb, R) == True{} : Bool}, +htc: {Nat.is_lt(tc, R) == True{} : Bool},
  +hbail: {V.ok.stmt.go(True{}, True{}, fs, bail, R, 0n) == True{} : Bool}
) -> StmtOk0(fs, C.Cg.emit_prim2.go(n, r0, r1, dst, ta, tb, tc, bail), R):
  match n:
    case 0n:
      ok.emit_prim2.pair(fs, Mc.T.u32(), Mc.T.u32(), r0, r1, ta, tb, bail,
        Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.add(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0)), R, hd, hr0, hr1, hta, htb, hbail,
        ok.make(fs, dst, Mc.M.c(Mc.M.h.u32()), Mc.M.add(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0), R, 0n,
          hdst, {==}, P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==}))
    case 1n:
      ok.emit_prim2.pair(fs, Mc.T.u32(), Mc.T.u32(), r0, r1, ta, tb, bail,
        Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.sub(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0)), R, hd, hr0, hr1, hta, htb, hbail,
        ok.make(fs, dst, Mc.M.c(Mc.M.h.u32()), Mc.M.sub(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0), R, 0n,
          hdst, {==}, P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==}))
    case 2n:
      ok.emit_prim2.pair(fs, Mc.T.u32(), Mc.T.u32(), r0, r1, ta, tb, bail,
        Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.and(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0)), R, hd, hr0, hr1, hta, htb, hbail,
        ok.make(fs, dst, Mc.M.c(Mc.M.h.u32()), Mc.M.and(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0), R, 0n,
          hdst, {==}, P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==}))
    case 3n:
      ok.emit_prim2.pair(fs, Mc.T.u32(), Mc.T.u32(), r0, r1, ta, tb, bail,
        Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.or(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0)), R, hd, hr0, hr1, hta, htb, hbail,
        ok.make(fs, dst, Mc.M.c(Mc.M.h.u32()), Mc.M.or(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0), R, 0n,
          hdst, {==}, P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==}))
    case 4n:
      ok.emit_prim2.pair(fs, Mc.T.u32(), Mc.T.u32(), r0, r1, ta, tb, bail,
        Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.max(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0)), R, hd, hr0, hr1, hta, htb, hbail,
        ok.make(fs, dst, Mc.M.c(Mc.M.h.u32()), Mc.M.max(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(0), R, 0n,
          hdst, {==}, ok.e_max(Mc.M.g(ta), Mc.M.g(tb), R, hta, htb), {==}))
    case 5n:
      ok.emit_prim2.pair(fs, Mc.T.u32(), Mc.T.nat(), r0, r1, ta, tb, bail,
        Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.pick(Mc.M.ge(Mc.M.g(tb), Mc.M.c(32)), Mc.M.c(0), Mc.M.shl(Mc.M.g(ta), Mc.M.g(tb))), Mc.M.c(0)),
        R, hd, hr0, hr1, hta, htb, hbail,
        ok.make(fs, dst, Mc.M.c(Mc.M.h.u32()), Mc.M.pick(Mc.M.ge(Mc.M.g(tb), Mc.M.c(32)), Mc.M.c(0), Mc.M.shl(Mc.M.g(ta), Mc.M.g(tb))), Mc.M.c(0), R, 0n,
          hdst, {==}, ok.e_pick(Mc.M.ge(Mc.M.g(tb), Mc.M.c(32)), Mc.M.c(0), Mc.M.shl(Mc.M.g(ta), Mc.M.g(tb)), R,
            P.and.both(Nat.is_lt(tb, R), True{}, htb, {==}), {==}, P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb)), {==}))
    case 6n:
      ok.emit_prim2.pair(fs, Mc.T.u32(), Mc.T.nat(), r0, r1, ta, tb, bail,
        Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.pick(Mc.M.ge(Mc.M.g(tb), Mc.M.c(32)), Mc.M.c(0), Mc.M.shr(Mc.M.g(ta), Mc.M.g(tb))), Mc.M.c(0)),
        R, hd, hr0, hr1, hta, htb, hbail,
        ok.make(fs, dst, Mc.M.c(Mc.M.h.u32()), Mc.M.pick(Mc.M.ge(Mc.M.g(tb), Mc.M.c(32)), Mc.M.c(0), Mc.M.shr(Mc.M.g(ta), Mc.M.g(tb))), Mc.M.c(0), R, 0n,
          hdst, {==}, ok.e_pick(Mc.M.ge(Mc.M.g(tb), Mc.M.c(32)), Mc.M.c(0), Mc.M.shr(Mc.M.g(ta), Mc.M.g(tb)), R,
            P.and.both(Nat.is_lt(tb, R), True{}, htb, {==}), {==}, P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb)), {==}))
    case 7n:
      ok.emit_prim2.pair(fs, Mc.T.u32(), Mc.T.u32(), r0, r1, ta, tb, bail,
        Mc.M.set(dst, Mc.M.pick(Mc.M.lt(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.lt()),
          Mc.M.pick(Mc.M.eq(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.eq()), Mc.M.c(Mc.I.gt())))),
        R, hd, hr0, hr1, hta, htb, hbail,
        ok.set(fs, dst, Mc.M.pick(Mc.M.lt(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.lt()),
          Mc.M.pick(Mc.M.eq(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.eq()), Mc.M.c(Mc.I.gt()))), R, 0n, hdst,
          ok.e_pick(Mc.M.lt(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.lt()),
            Mc.M.pick(Mc.M.eq(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.eq()), Mc.M.c(Mc.I.gt())), R,
            P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==},
            ok.e_pick(Mc.M.eq(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.eq()), Mc.M.c(Mc.I.gt()), R,
              P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==}, {==}))))
    case 8n:
      ok.emit_prim2.pair(fs, Mc.T.u32(), Mc.T.u32(), r0, r1, ta, tb, bail,
        Mc.M.set(dst, Mc.M.pick(Mc.M.eq(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
        R, hd, hr0, hr1, hta, htb, hbail,
        ok.set(fs, dst, Mc.M.pick(Mc.M.eq(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), R, 0n,
          hdst, ok.e_pick(Mc.M.eq(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), R,
            P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==}, {==})))
    case 9n:
      ok.emit_prim2.pair(fs, Mc.T.u32(), Mc.T.u32(), r0, r1, ta, tb, bail,
        Mc.M.set(dst, Mc.M.pick(Mc.M.ne(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
        R, hd, hr0, hr1, hta, htb, hbail,
        ok.set(fs, dst, Mc.M.pick(Mc.M.ne(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), R, 0n,
          hdst, ok.e_pick(Mc.M.ne(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), R,
            P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==}, {==})))
    case 10n:
      ok.emit_prim2.pair(fs, Mc.T.u32(), Mc.T.u32(), r0, r1, ta, tb, bail,
        Mc.M.set(dst, Mc.M.pick(Mc.M.lt(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
        R, hd, hr0, hr1, hta, htb, hbail,
        ok.set(fs, dst, Mc.M.pick(Mc.M.lt(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), R, 0n,
          hdst, ok.e_pick(Mc.M.lt(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), R,
            P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==}, {==})))
    case 11n:
      ok.emit_prim2.pair(fs, Mc.T.u32(), Mc.T.u32(), r0, r1, ta, tb, bail,
        Mc.M.set(dst, Mc.M.pick(Mc.M.le(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
        R, hd, hr0, hr1, hta, htb, hbail,
        ok.set(fs, dst, Mc.M.pick(Mc.M.le(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), R, 0n,
          hdst, ok.e_pick(Mc.M.le(Mc.M.g(ta), Mc.M.g(tb)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), R,
            P.and.both(Nat.is_lt(ta, R), Nat.is_lt(tb, R), hta, htb), {==}, {==})))
    case 12n+p:
      ok.emit_prim2.hi(fs, p, r0, r1, dst, ta, tb, tc, bail, R, hd, hr0, hr1, hdst, hta, htb, htc, hbail)

def ok.emit_prim2(
  +fs: List<&2, Cr.Cir.Func>, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +pid: U32, +r0: Nat, +r1: Nat, +dst: Nat, +R: Nat,
  +hd: HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), R), +hown: {V.ok.regs(owned, R) == True{} : Bool},
  +hr0: {Nat.is_lt(r0, R) == True{} : Bool}, +hr1: {Nat.is_lt(r1, R) == True{} : Bool}, +hdst: {Nat.is_lt(dst, R) == True{} : Bool}
) -> StmtOk0(fs, C.Cg.emit_prim2(ctx, owned, pid, r0, r1, dst), R):
  +k = C.Cg.ctx.arity(ctx)
  ok.emit_prim2.go(fs, U32.to_nat(U32.sub(pid, 12)), r0, r1, dst, C.Cg.r.ta(k), C.Cg.r.tb(k), C.Cg.r.tc(k),
    Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1), C.Cg.bail(ctx, owned)]), R, hd, hr0, hr1, hdst,
    ok.r_lt(4n, k, R, hk, Unit{}), ok.r_lt(5n, k, R, hk, Unit{}), ok.r_lt(6n, k, R, hk, Unit{}),
    ok.seq(fs, Mc.M.dec(r0), Mc.M.do([Mc.M.dec(r1), C.Cg.bail(ctx, owned)]), R, 0n,
      ok.dec(fs, r0, R, 0n, hd, hr0),
      ok.seq(fs, Mc.M.dec(r1), Mc.M.do([C.Cg.bail(ctx, owned)]), R, 0n,
        ok.dec(fs, r1, R, 0n, hd, hr1),
        ok.seq(fs, C.Cg.bail(ctx, owned), Mc.M.nop(), R, 0n, ok.bail(fs, ctx, owned, R, 0n, hd, hk, hown), {==}))))

# Data-valued Out / ArgsOut well-formedness predicates
# ----------------------------------------------------

def OutOk(+fs: List<&2, Cr.Cir.Func>, +lo: Nat, +hi: Nat, o: C.Cg.Out) -> Data:
  match o:
    case C.Cg.Out{s, mr, _, _, _, _, _}:
      Sigma<&2, &2, N.Le(lo, mr), _ =>
      Sigma<&2, &2, N.Le(mr, hi), _ =>
        {V.ok.stmt.go(True{}, True{}, fs, s, mr, 0n) == True{} : Bool}>>

def MOutOk(+fs: List<&2, Cr.Cir.Func>, +lo: Nat, +hi: Nat, m: Maybe<&2, C.Cg.Out>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{o}:
      OutOk(fs, lo, hi, o)

def ArgsOk(+fs: List<&2, Cr.Cir.Func>, +nargs: Nat, +lo: Nat, +hi: Nat, a: C.Cg.ArgsOut) -> Data:
  match a:
    case C.Cg.ArgsOut{s, rs, nr2, mr, _, _, _}:
      Sigma<&2, &2, N.Le(lo, nr2), _ =>
      Sigma<&2, &2, N.Le(nr2, mr), _ =>
      Sigma<&2, &2, N.Le(mr, hi), _ =>
      Sigma<&2, &2, {List.length(&2, Nat, rs) == nargs : Nat}, _ =>
      Sigma<&2, &2, {V.ok.regs(rs, nr2) == True{} : Bool}, _ =>
        {V.ok.stmt.go(True{}, True{}, fs, s, mr, 0n) == True{} : Bool}>>>>>

def MArgsOk(+fs: List<&2, Cr.Cir.Func>, +nargs: Nat, +lo: Nat, +hi: Nat, m: Maybe<&2, C.Cg.ArgsOut>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{a}:
      ArgsOk(fs, nargs, lo, hi, a)

def out_ok.weaken(+fs: List<&2, Cr.Cir.Func>, +lo1: Nat, +lo2: Nat, +hi1: Nat, +hi2: Nat, o: C.Cg.Out,
  +hlo: N.Le(lo2, lo1), +hhi: N.Le(hi1, hi2), +ho: OutOk(fs, lo1, hi1, o)
) -> OutOk(fs, lo2, hi2, o):
  match o:
    case C.Cg.Out{_, +mr, _, _, _, _, _}:
      (+hl, (+hu, +hs)) = ho
      (N.le_trans(lo2, lo1, mr, hlo, hl), (N.le_trans(mr, hi1, hi2, hu, hhi), hs))

def mout_ok.weaken(+fs: List<&2, Cr.Cir.Func>, +lo1: Nat, +lo2: Nat, +hi1: Nat, +hi2: Nat, m: Maybe<&2, C.Cg.Out>,
  +hlo: N.Le(lo2, lo1), +hhi: N.Le(hi1, hi2), +hm: MOutOk(fs, lo1, hi1, m)
) -> MOutOk(fs, lo2, hi2, m):
  match m:
    case None{}:
      Unit{}
    case Some{o}:
      out_ok.weaken(fs, lo1, lo2, hi1, hi2, o, hlo, hhi, hm)

def margs_ok.weaken_hi(
  +fs: List<&2, Cr.Cir.Func>, +nargs: Nat, +lo: Nat, +hi1: Nat, +hi2: Nat, m: Maybe<&2, C.Cg.ArgsOut>,
  +hhi: N.Le(hi1, hi2), +hm: MArgsOk(fs, nargs, lo, hi1, m)
) -> MArgsOk(fs, nargs, lo, hi2, m):
  match m:
    case None{}:
      Unit{}
    case Some{C.Cg.ArgsOut{_, _, _, +mr, _, _, _}}:
      (+hl, (+hm1, (+hu, (+hlen, (+hrs, +hs))))) = hm
      (hl, (hm1, (N.le_trans(mr, hi1, hi2, hu, hhi), (hlen, (hrs, hs)))))

def ok.maybe_if(
  +fs: List<&2, Cr.Cir.Func>, +lo: Nat, +hi: Nat, b: Bool,
  -on_t: Unit -> Maybe<&2, C.Cg.Out>, -on_f: Unit -> Maybe<&2, C.Cg.Out>,
  +ht: MOutOk(fs, lo, hi, on_t(Unit{})), +hf: MOutOk(fs, lo, hi, on_f(Unit{}))
) -> MOutOk(fs, lo, hi, Mc.Img.maybe_if(C.Cg.Out, b, on_t, on_f)):
  match b:
    case True{}:
      ht
    case False{}:
      hf

def ok.ebr.live(
  +fs: List<&2, Cr.Cir.Func>, +lo: Nat, +hi: Nat, b: Bool, -on_t: Unit -> Maybe<&2, C.Cg.Out>,
  +ht: MOutOk(fs, lo, hi, on_t(Unit{}))
) -> MOutOk(fs, lo, hi, C.Cg.ebr.live(b, on_t)):
  match b:
    case True{}:
      ht
    case False{}:
      Unit{}

def ok.pick_stmt(+fs: List<&2, Cr.Cir.Func>, b: Bool, +s1: Cr.Cir.Stmt, +s2: Cr.Cir.Stmt, +R: Nat, +d: Nat,
  +h1: {V.ok.stmt.go(True{}, True{}, fs, s1, R, d) == True{} : Bool},
  +h2: {V.ok.stmt.go(True{}, True{}, fs, s2, R, d) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs, Bool.pick(Cr.Cir.Stmt, b, s1, s2), R, d) == True{} : Bool}:
  match b:
    case True{}:
      h1
    case False{}:
      h2

def ok.finish_val(
  +fs: List<&2, Cr.Cir.Func>, tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +lo: Nat, +hi: Nat, o: C.Cg.Out,
  +hd: HasDec(fs), +hk: N.Le(7n+k, lo), +hown: {V.ok.regs(owned, lo) == True{} : Bool}, +hdst: N.Le(1n+dst, lo),
  +ho: OutOk(fs, lo, hi, o)
) -> MOutOk(fs, lo, hi, C.Cg.finish_val(tail, k, owned, dst, o)):
  match tail o:
    case False{} C.Cg.Out{_, _, _, _, _, _, _}:
      ho
    case True{} C.Cg.Out{+s, +mr, _, +cf, _, _, _}:
      (+hl, (+hu, +hs)) = ho
      +hkR = N.le_trans(7n+k, lo, mr, hk, hl)
      (hl, (hu, ok.seq_if(fs, cf, k, s, C.Cg.ret_val(k, owned, dst), mr, 0n, hkR, hs,
        ok.ret_val(fs, k, owned, dst, mr, 0n, hd, hkR,
          ok.regs.mono(owned, lo, mr, hl, hown),
          le_to_lt(dst, mr, N.le_trans(1n+dst, lo, mr, hdst, hl))))))

def ok.expr_fold.stmt(
  +fs: List<&2, Cr.Cir.Func>, +dst: Nat, +f0: U32, +f2: U32, +f3: U32, +R: Nat, +d: Nat,
  +hdst: {Nat.is_lt(dst, R) == True{} : Bool}
) -> {V.ok.stmt.go(True{}, True{}, fs,
  Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1877) && U32.is_eq(f2, 0),
    Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
    Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 0),
      Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
      Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 8),
        Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
        Mc.M.make(dst, Mc.M.c(U32.sub(f0, 1024)), Mc.M.c(f2), Mc.M.c(f3))))), R, d) == True{} : Bool}:
  +b1 = U32.is_eq(f0, 1877) && U32.is_eq(f2, 0)
  +b2 = U32.is_eq(f0, 1875) && U32.is_eq(f2, 0)
  +b3 = U32.is_eq(f0, 1875) && U32.is_eq(f2, 8)
  ok.pick_stmt(fs, b1, Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
    Bool.pick(Cr.Cir.Stmt, b2, Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
      Bool.pick(Cr.Cir.Stmt, b3, Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
        Mc.M.make(dst, Mc.M.c(U32.sub(f0, 1024)), Mc.M.c(f2), Mc.M.c(f3)))), R, d,
    ok.set(fs, dst, Mc.M.c(Mc.I.zero()), R, d, hdst, {==}),
    ok.pick_stmt(fs, b2, Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
      Bool.pick(Cr.Cir.Stmt, b3, Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
        Mc.M.make(dst, Mc.M.c(U32.sub(f0, 1024)), Mc.M.c(f2), Mc.M.c(f3))), R, d,
      ok.set(fs, dst, Mc.M.c(Mc.I.wnil()), R, d, hdst, {==}),
      ok.pick_stmt(fs, b3, Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
        Mc.M.make(dst, Mc.M.c(U32.sub(f0, 1024)), Mc.M.c(f2), Mc.M.c(f3)), R, d,
        ok.set(fs, dst, Mc.M.c(U32.add(Mc.I.cache(), f3)), R, d, hdst, {==}),
        ok.make(fs, dst, Mc.M.c(U32.sub(f0, 1024)), Mc.M.c(f2), Mc.M.c(f3), R, d, hdst, {==}, {==}, {==}))))

def ok.expr_fold(
  +fs: List<&2, Cr.Cir.Func>, tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +nr: Nat, +hi: Nat, cell: Cr.Cir.Cell,
  +hd: HasDec(fs), +hk: N.Le(7n+k, nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hdst: N.Le(1n+dst, nr), +hhi: N.Le(nr, hi)
) -> MOutOk(fs, nr, hi, C.Cg.expr_fold(tail, k, owned, dst, nr, cell)):
  match cell:
    case Cr.Cir.Cell{+f0, _, +f2, +f3}:
      +mr = C.Cg.nat_max(nr, 1n+dst)
      +s = Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1877) && U32.is_eq(f2, 0),
        Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 0),
          Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
          Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 8),
            Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
            Mc.M.make(dst, Mc.M.c(U32.sub(f0, 1024)), Mc.M.c(f2), Mc.M.c(f3)))))
      ok.finish_val(fs, tail, k, owned, dst, nr, hi, C.Cg.Out{s, mr, 0, False{}, False{}, False{}, False{}},
        hd, hk, hown, hdst,
        (nat_max.le_l(nr, 1n+dst),
         (nat_max.lub(nr, 1n+dst, hi, hhi, N.le_trans(1n+dst, nr, hi, hdst, hhi)),
          ok.expr_fold.stmt(fs, dst, f0, f2, f3, mr, 0n, le_to_lt(dst, mr, nat_max.le_r(nr, 1n+dst))))))

# Direct call, fallback, prim, self-tail-call well-formedness
# -----------------------------------------------------------

def ok.direct_call.of(
  mf: Maybe<&2, Cr.Cir.Func>, +ar: Nat, +rs: List<&2, Nat>, +ta: Nat, +dst: Nat, +R: Nat,
  +hhas: {S.Funcs.has.of(mf, ar) == True{} : Bool},
  +hlen: {List.length(&2, Nat, rs) == ar : Nat},
  +hrs: {V.ok.regs(rs, R) == True{} : Bool},
  +hta: {Nat.is_lt(ta, R) == True{} : Bool},
  +hdst: {Nat.is_lt(dst, R) == True{} : Bool}
) -> {V.ok.call.of(mf, True{}, True{}, R, C.Cg.expr_list(rs), [ta, dst], True{}) == True{} : Bool}:
  match mf:
    case None{}:
      P.ft({False{} == True{} : Bool}, hhas)
    case Some{Cr.Cir.Func{+p, _, _, +ret, +foom}}:
      +hp1 = P.and.l(Nat.is_eq(p, ar), Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), 2n),
        P.and.l(Nat.is_eq(p, ar) && Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), 2n), Bool.not(List.is_empty(&2, U32, foom)), hhas))
      +hr1 = P.and.r(Nat.is_eq(p, ar), Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), 2n),
        P.and.l(Nat.is_eq(p, ar) && Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), 2n), Bool.not(List.is_empty(&2, U32, foom)), hhas))
      +ep = V.nat.eq_of_is_eq(p, ar, hp1)
      +elen = Equal.trans(Nat, List.length(&2, Cr.Cir.Expr, C.Cg.expr_list(rs)), List.length(&2, Nat, rs), p,
        expr_list.len(rs), Equal.trans(Nat, List.length(&2, Nat, rs), ar, p, hlen, Equal.sym(Nat, p, ar, ep)))
      +b1 : {Nat.is_eq(List.length(&2, Cr.Cir.Expr, C.Cg.expr_list(rs)), p) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, Cr.Cir.Expr, C.Cg.expr_list(rs)), p, elen) : {Nat.is_eq(_, p) == True{} : Bool}; nat_is_eq.refl(p))
      +b2 : {Nat.is_eq(2n, List.length(&2, Cr.Cir.Expr, ret)) == True{} : Bool} = nat_is_eq.sym(List.length(&2, Cr.Cir.Expr, ret), 2n, hr1)
      +b3 : {V.ok.exprs(True{}, C.Cg.expr_list(rs), R) == True{} : Bool} = ok.expr_list(rs, R, hrs)
      +b4 : {V.ok.regs([ta, dst], R) == True{} : Bool} =
        P.and.both(Nat.is_lt(ta, R), Nat.is_lt(dst, R) && True{}, hta, P.and.both(Nat.is_lt(dst, R), True{}, hdst, {==}))
      P.and.both(Nat.is_eq(List.length(&2, Cr.Cir.Expr, C.Cg.expr_list(rs)), p),
        Nat.is_eq(2n, List.length(&2, Cr.Cir.Expr, ret)) &&
        (V.ok.exprs(True{}, C.Cg.expr_list(rs), R) && (V.ok.regs([ta, dst], R) && (True{} && (List.is_empty(&2, U32, foom) || True{})))),
        b1,
        P.and.both(Nat.is_eq(2n, List.length(&2, Cr.Cir.Expr, ret)),
          V.ok.exprs(True{}, C.Cg.expr_list(rs), R) && (V.ok.regs([ta, dst], R) && (True{} && (List.is_empty(&2, U32, foom) || True{}))),
          b2,
          P.and.both(V.ok.exprs(True{}, C.Cg.expr_list(rs), R),
            V.ok.regs([ta, dst], R) && (True{} && (List.is_empty(&2, U32, foom) || True{})),
            b3,
            P.and.both(V.ok.regs([ta, dst], R), True{} && (List.is_empty(&2, U32, foom) || True{}),
              b4, P.or.r(List.is_empty(&2, U32, foom), True{}, {==})))))

def ok.ref_call.direct(
  +fs: List<&2, Cr.Cir.Func>, tail: Bool, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +rat: U32,
  +args: List<&2, C.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +hi: Nat,
  +cid: U32, +cdp: U32, +cpure: Bool, +chnt: Bool, +ar: Nat,
  +hd: HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr),
  +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hrs: {V.ok.regs(rs, nr) == True{} : Bool},
  +hdst: N.Le(1n+dst, nr), +hhi: N.Le(nr, hi),
  +hhas: {S.Funcs.has(fs, cid, ar) == True{} : Bool},
  +hlen: {List.length(&2, Nat, rs) == ar : Nat}
) -> MOutOk(fs, nr, hi, C.Cg.ref_call.direct(tail, ctx, owned, rat, args, rs, dst, nr, cid, cdp, cpure, chnt)):
  match tail:
    case True{}:
      +k = C.Cg.ctx.arity(ctx)
      +ta = C.Cg.r.ta(k)
      +R = C.Cg.nat_max(nr, 1n+dst)
      +hnrR = nat_max.le_l(nr, 1n+dst)
      +hkR = N.le_trans(7n+k, nr, R, hk, hnrR)
      +hk0 = N.le_trans(k, 7n+k, R, N.le_add_l(7n, k), hkR)
      +hta = ok.r_lt(4n, k, R, hkR, Unit{})
      +hst = ok.r_lt(0n, k, R, hkR, Unit{})
      +hres = ok.r_lt(1n, k, R, hkR, Unit{})
      +hcnt = ok.r_lt(2n, k, R, hkR, Unit{})
      +hdstR = le_to_lt(dst, R, nat_max.le_r(nr, 1n+dst))
      +hrsR = ok.regs.mono(rs, nr, R, hnrR, hrs)
      +hownR = ok.regs.mono(owned, nr, R, hnrR, hown)
      +call_s = Mc.M.fn_call(U32.add(7, cid), C.Cg.expr_list(rs), [ta, dst], True{})
      +hcall : {V.ok.stmt.go(True{}, True{}, fs, call_s, R, 0n) == True{} : Bool} =
        ok.direct_call.of(List.get(&2, Cr.Cir.Func, fs, U32.to_nat(U32.add(7, cid))), ar, rs, ta, dst, R, hhas, hlen, hrsR, hta, hdstR)
      +a1 = Mc.M.do([Mc.M.set(C.Cg.r.res(k), Mc.M.g(dst)), Mc.M.set(C.Cg.r.st(k), Mc.M.c(1)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))])
      +a2 = Mc.M.do([Mc.M.set(C.Cg.r.res(k), Mc.M.g(dst)), Mc.M.set(C.Cg.r.st(k), Mc.M.c(2)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))])
      +a3 = Mc.M.do([Mc.M.set(C.Cg.r.st(k), Mc.M.c(3)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))])
      +a4 = Mc.M.do([
        Mc.M.set(dst, Mc.M.c(rat)),
        C.Cg.build_apps_regs(args, rs, dst),
        Mc.M.set(C.Cg.r.res(k), Mc.M.g(dst)),
        Mc.M.set(C.Cg.r.st(k), Mc.M.c(2)),
        Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))])
      +cases : List<&2, Cr.Cir.Stmt> = [a1, a2, a3, a4]
      +hcases : StmtsOk(fs, cases, R) =
        (ok.seq(fs, Mc.M.set(C.Cg.r.res(k), Mc.M.g(dst)), Mc.M.do([Mc.M.set(C.Cg.r.st(k), Mc.M.c(1)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, 0n,
          ok.set(fs, C.Cg.r.res(k), Mc.M.g(dst), R, 0n, hres, hdstR),
          ok.seq(fs, Mc.M.set(C.Cg.r.st(k), Mc.M.c(1)), Mc.M.do([Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, 0n,
            ok.set(fs, C.Cg.r.st(k), Mc.M.c(1), R, 0n, hst, {==}),
            ok.seq(fs, Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0)), Mc.M.nop(), R, 0n, ok.set(fs, C.Cg.r.cont(k), Mc.M.c(0), R, 0n, hcnt, {==}), {==}))),
        (ok.seq(fs, Mc.M.set(C.Cg.r.res(k), Mc.M.g(dst)), Mc.M.do([Mc.M.set(C.Cg.r.st(k), Mc.M.c(2)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, 0n,
          ok.set(fs, C.Cg.r.res(k), Mc.M.g(dst), R, 0n, hres, hdstR),
          ok.seq(fs, Mc.M.set(C.Cg.r.st(k), Mc.M.c(2)), Mc.M.do([Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, 0n,
            ok.set(fs, C.Cg.r.st(k), Mc.M.c(2), R, 0n, hst, {==}),
            ok.seq(fs, Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0)), Mc.M.nop(), R, 0n, ok.set(fs, C.Cg.r.cont(k), Mc.M.c(0), R, 0n, hcnt, {==}), {==}))),
        (ok.seq(fs, Mc.M.set(C.Cg.r.st(k), Mc.M.c(3)), Mc.M.do([Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, 0n,
          ok.set(fs, C.Cg.r.st(k), Mc.M.c(3), R, 0n, hst, {==}),
          ok.seq(fs, Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0)), Mc.M.nop(), R, 0n, ok.set(fs, C.Cg.r.cont(k), Mc.M.c(0), R, 0n, hcnt, {==}), {==})),
        (ok.seq(fs, Mc.M.set(dst, Mc.M.c(rat)),
          Mc.M.do([C.Cg.build_apps_regs(args, rs, dst), Mc.M.set(C.Cg.r.res(k), Mc.M.g(dst)),
            Mc.M.set(C.Cg.r.st(k), Mc.M.c(2)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, 0n,
          ok.set(fs, dst, Mc.M.c(rat), R, 0n, hdstR, {==}),
          ok.seq(fs, C.Cg.build_apps_regs(args, rs, dst),
            Mc.M.do([Mc.M.set(C.Cg.r.res(k), Mc.M.g(dst)), Mc.M.set(C.Cg.r.st(k), Mc.M.c(2)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, 0n,
            ok.build_apps_regs(fs, args, rs, dst, R, 0n, hdstR, hrsR),
            ok.seq(fs, Mc.M.set(C.Cg.r.res(k), Mc.M.g(dst)), Mc.M.do([Mc.M.set(C.Cg.r.st(k), Mc.M.c(2)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, 0n,
              ok.set(fs, C.Cg.r.res(k), Mc.M.g(dst), R, 0n, hres, hdstR),
              ok.seq(fs, Mc.M.set(C.Cg.r.st(k), Mc.M.c(2)), Mc.M.do([Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0))]), R, 0n,
                ok.set(fs, C.Cg.r.st(k), Mc.M.c(2), R, 0n, hst, {==}),
                ok.seq(fs, Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0)), Mc.M.nop(), R, 0n, ok.set(fs, C.Cg.r.cont(k), Mc.M.c(0), R, 0n, hcnt, {==}), {==}))))),
         Unit{}))))
      +sw = Mc.M.switch(Mc.M.sub(Mc.M.g(ta), Mc.M.c(1)), cases, Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0)))
      (hnrR,
       (nat_max.lub(nr, 1n+dst, hi, hhi, N.le_trans(1n+dst, nr, hi, hdst, hhi)),
        ok.seq(fs, C.Cg.dec_list(owned), Mc.M.do([C.Cg.dec_params(k), call_s, sw]), R, 0n,
          ok.dec_list(fs, owned, R, 0n, hd, hownR),
          ok.seq(fs, C.Cg.dec_params(k), Mc.M.do([call_s, sw]), R, 0n,
            ok.dec_params(fs, k, R, 0n, hd, hk0),
            ok.seq(fs, call_s, Mc.M.do([sw]), R, 0n, hcall,
              ok.seq(fs, sw, Mc.M.nop(), R, 0n,
                ok.switch(fs, Mc.M.sub(Mc.M.g(ta), Mc.M.c(1)), cases, Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0)), R, 0n,
                  P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}), hcases,
                  ok.set(fs, C.Cg.r.cont(k), Mc.M.c(0), R, 1n, hcnt, {==})),
                {==}))))))
    case False{}:
      +k = C.Cg.ctx.arity(ctx)
      +ta = C.Cg.r.ta(k)
      +R = C.Cg.nat_max(nr, 1n+dst)
      +hnrR = nat_max.le_l(nr, 1n+dst)
      +hkR = N.le_trans(7n+k, nr, R, hk, hnrR)
      +hta = ok.r_lt(4n, k, R, hkR, Unit{})
      +hcnt = ok.r_lt(2n, k, R, hkR, Unit{})
      +hdstR = le_to_lt(dst, R, nat_max.le_r(nr, 1n+dst))
      +hrsR = ok.regs.mono(rs, nr, R, hnrR, hrs)
      +hownR = ok.regs.mono(owned, nr, R, hnrR, hown)
      +call_s = Mc.M.fn_call(U32.add(7, cid), C.Cg.expr_list(rs), [ta, dst], True{})
      +hcall : {V.ok.stmt.go(True{}, True{}, fs, call_s, R, 0n) == True{} : Bool} =
        ok.direct_call.of(List.get(&2, Cr.Cir.Func, fs, U32.to_nat(U32.add(7, cid))), ar, rs, ta, dst, R, hhas, hlen, hrsR, hta, hdstR)
      +s4 = Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(2)), Mc.M.do([Mc.M.dec(dst), C.Cg.bail(ctx, owned)]),
        Mc.M.do([C.Cg.dec_list(rs), C.Cg.bail(ctx, owned)]))
      +s3 = Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(3)), C.Cg.stuck(k, owned), s4)
      +s2 = Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0)), s3)
      +s1 = Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(1)), Mc.M.nop(), s2)
      (hnrR,
       (nat_max.lub(nr, 1n+dst, hi, hhi, N.le_trans(1n+dst, nr, hi, hdst, hhi)),
        ok.seq(fs, call_s, Mc.M.do([s1]), R, 0n, hcall,
          ok.seq(fs, s1, Mc.M.nop(), R, 0n,
            ok.if(fs, Mc.M.eq(Mc.M.g(ta), Mc.M.c(1)), Mc.M.nop(), s2, R, 0n,
              P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}), {==},
              ok.if(fs, Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(0)), s3, R, 1n,
                P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}),
                ok.set(fs, C.Cg.r.cont(k), Mc.M.c(0), R, 3n, hcnt, {==}),
                ok.if(fs, Mc.M.eq(Mc.M.g(ta), Mc.M.c(3)), C.Cg.stuck(k, owned), s4, R, 2n,
                  P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}),
                  ok.stuck(fs, k, owned, R, 4n, hd, hkR, hownR),
                  ok.if(fs, Mc.M.eq(Mc.M.g(ta), Mc.M.c(2)), Mc.M.do([Mc.M.dec(dst), C.Cg.bail(ctx, owned)]),
                    Mc.M.do([C.Cg.dec_list(rs), C.Cg.bail(ctx, owned)]), R, 3n,
                    P.and.both(Nat.is_lt(ta, R), True{}, hta, {==}),
                    ok.seq(fs, Mc.M.dec(dst), Mc.M.do([C.Cg.bail(ctx, owned)]), R, 5n,
                      ok.dec(fs, dst, R, 5n, hd, hdstR),
                      ok.seq(fs, C.Cg.bail(ctx, owned), Mc.M.nop(), R, 5n, ok.bail(fs, ctx, owned, R, 5n, hd, hkR, hownR), {==})),
                    ok.seq(fs, C.Cg.dec_list(rs), Mc.M.do([C.Cg.bail(ctx, owned)]), R, 4n,
                      ok.dec_list(fs, rs, R, 4n, hd, hrsR),
                      ok.seq(fs, C.Cg.bail(ctx, owned), Mc.M.nop(), R, 4n, ok.bail(fs, ctx, owned, R, 4n, hd, hkR, hownR), {==})))))),
            {==}))))

def ok.ref_call.fallback(
  +fs: List<&2, Cr.Cir.Func>, tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rat: U32, +cat: U32,
  +args: List<&2, C.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +hi: Nat,
  +hd: HasDec(fs), +hk: N.Le(7n+k, nr),
  +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hrs: {V.ok.regs(rs, nr) == True{} : Bool},
  +hdst: N.Le(1n+dst, nr), +hhi: N.Le(nr, hi)
) -> MOutOk(fs, nr, hi, C.Cg.ref_call.fallback(tail, k, owned, rat, cat, args, rs, dst, nr)):
  match tail:
    case False{}:
      Unit{}
    case True{}:
      +R = C.Cg.nat_max(nr, 1n+dst)
      +hnrR = nat_max.le_l(nr, 1n+dst)
      +hkR = N.le_trans(7n+k, nr, R, hk, hnrR)
      +hdstR = le_to_lt(dst, R, nat_max.le_r(nr, 1n+dst))
      +s = Mc.M.do([Mc.M.set(dst, Mc.M.c(rat)), C.Cg.build_apps_regs(args, rs, dst), C.Cg.ret_eval(k, owned, dst)])
      ok.maybe_if(fs, nr, hi, C.Cg.args_all_live(args) && U32.is_ne(rat, 0) &&
        Nat.is_eq(List.length(&2, C.Cg.Arg, args), 1n) && U32.is_eq(cat, 1),
        _ => Some{C.Cg.Out{s, R, 0, False{}, True{}, False{}, False{}}}, _ => None{},
        (hnrR,
         (nat_max.lub(nr, 1n+dst, hi, hhi, N.le_trans(1n+dst, nr, hi, hdst, hhi)),
          ok.seq(fs, Mc.M.set(dst, Mc.M.c(rat)), Mc.M.do([C.Cg.build_apps_regs(args, rs, dst), C.Cg.ret_eval(k, owned, dst)]), R, 0n,
            ok.set(fs, dst, Mc.M.c(rat), R, 0n, hdstR, {==}),
            ok.seq(fs, C.Cg.build_apps_regs(args, rs, dst), Mc.M.do([C.Cg.ret_eval(k, owned, dst)]), R, 0n,
              ok.build_apps_regs(fs, args, rs, dst, R, 0n, hdstR, ok.regs.mono(rs, nr, R, hnrR, hrs)),
              ok.seq(fs, C.Cg.ret_eval(k, owned, dst), Mc.M.nop(), R, 0n,
                ok.ret_eval(fs, k, owned, dst, R, 0n, hd, hkR, ok.regs.mono(owned, nr, R, hnrR, hown), hdstR), {==}))))),
        Unit{})

def not_true_false(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      P.ft({True{} == False{} : Bool}, h)

def info_ok.has(+fs: List<&2, Cr.Cir.Func>, +info: U32,
  +hok: {S.Info.ok(fs, info) == True{} : Bool}, +hnz: {U32.is_ne(C.Cg.info.id(info), 0) == True{} : Bool}
) -> {S.Funcs.has(fs, C.Cg.info.id(info), C.Cg.info.arity(info)) == True{} : Bool}:
  +cid = C.Cg.info.id(info)
  +ez = not_true_false(U32.is_zero(cid), hnz)
  %ez : {(_ || S.Funcs.has(fs, cid, C.Cg.info.arity(info))) == True{} : Bool}
  hok

def ok.ref_call.other(
  +fs: List<&2, Cr.Cir.Func>, can_direct: Bool, +tail: Bool, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>,
  +rat: U32, +cat: U32, +args: List<&2, C.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +hi: Nat,
  +cinfo: U32, +nargs: Nat, +aqm: U32,
  +hd: HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr),
  +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hrs: {V.ok.regs(rs, nr) == True{} : Bool},
  +hdst: N.Le(1n+dst, nr), +hhi: N.Le(nr, hi),
  +hinfo: {S.Info.ok(fs, cinfo) == True{} : Bool},
  +hlen: {List.length(&2, Nat, rs) == nargs : Nat},
  +ecd: {can_direct == (U32.is_ne(C.Cg.info.id(cinfo), 0) && Nat.is_eq(nargs, C.Cg.info.arity(cinfo)) &&
        U32.is_eq(aqm, C.Cg.info.qmask(cinfo)) && U32.is_lt(C.Cg.info.depth(cinfo), 10) &&
        U32.is_ne(rat, 0) && tail) : Bool}
) -> MOutOk(fs, nr, hi, C.Cg.ref_call.other(can_direct, tail, ctx, owned, rat, cat, args, rs, dst, nr,
      C.Cg.info.id(cinfo), C.Cg.info.depth(cinfo), C.Cg.info.pure(cinfo), C.Cg.info.has_nt(cinfo))):
  match can_direct:
    case False{}:
      ok.ref_call.fallback(fs, tail, C.Cg.ctx.arity(ctx), owned, rat, cat, args, rs, dst, nr, hi, hd, hk, hown, hrs, hdst, hhi)
    case True{}:
      +cid = C.Cg.info.id(cinfo)
      +car = C.Cg.info.arity(cinfo)
      +cqm = C.Cg.info.qmask(cinfo)
      +cdp = C.Cg.info.depth(cinfo)
      +cpure = C.Cg.info.pure(cinfo)
      +chnt = C.Cg.info.has_nt(cinfo)
      +b1 = U32.is_ne(cid, 0) && Nat.is_eq(nargs, car)
      +b2 = b1 && U32.is_eq(aqm, cqm)
      +b3 = b2 && U32.is_lt(cdp, 10)
      +b4 = b3 && U32.is_ne(rat, 0)
      +b5 = tail
      +h4 = P.and.l(b4, b5, Equal.sym(Bool, True{}, b4 && b5, ecd))
      +h3 = P.and.l(b3, U32.is_ne(rat, 0), h4)
      +h2 = P.and.l(b2, U32.is_lt(cdp, 10), h3)
      +h1 = P.and.l(b1, U32.is_eq(aqm, cqm), h2)
      +hnz = P.and.l(U32.is_ne(cid, 0), Nat.is_eq(nargs, car), h1)
      +har = P.and.r(U32.is_ne(cid, 0), Nat.is_eq(nargs, car), h1)
      ok.ref_call.direct(fs, tail, ctx, owned, rat, args, rs, dst, nr, hi, cid, cdp, cpure, chnt, car,
        hd, hk, hown, hrs, hdst, hhi,
        info_ok.has(fs, cinfo, hinfo, hnz),
        Equal.trans(Nat, List.length(&2, Nat, rs), nargs, car, hlen, V.nat.eq_of_is_eq(nargs, car, har)))

def ok.bind_stmt.prim(
  +fs: List<&2, Cr.Cir.Func>, +tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +nr: Nat, +hi: Nat,
  m: Maybe<&2, Cr.Cir.Stmt>,
  +hd: HasDec(fs), +hk: N.Le(7n+k, nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hdst: N.Le(1n+dst, nr), +hhi: N.Le(nr, hi),
  +hm: StmtOk0(fs, m, C.Cg.nat_max(nr, 1n+dst))
) -> MOutOk(fs, nr, hi, C.Cg.bind_stmt(m, s => C.Cg.finish_val(tail, k, owned, dst,
      C.Cg.Out{s, C.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}}))):
  match m:
    case None{}:
      Unit{}
    case Some{s}:
      ok.finish_val(fs, tail, k, owned, dst, nr, hi,
        C.Cg.Out{s, C.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}},
        hd, hk, hown, hdst,
        (nat_max.le_l(nr, 1n+dst),
         (nat_max.lub(nr, 1n+dst, hi, hhi, N.le_trans(1n+dst, nr, hi, hdst, hhi)), hm)))

def ref_call.prim.body(
  +tail: Bool, ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +hk_name: List<&2, Word(8n)>,
  +nargs: Nat, +aqm: U32, +args: List<&2, C.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat
) -> Maybe<&2, C.Cg.Out>:
  match ctx:
    case C.Cg.Ctx{_, _, _, _, _, _, _, +rc, _, +consts, +cg}:
      +cinfo = Mc.Img.trie.find(cg, hk_name)
      +cid = C.Cg.info.id(cinfo)
      +car = C.Cg.info.arity(cinfo)
      +cqm = C.Cg.info.qmask(cinfo)
      +cdp = C.Cg.info.depth(cinfo)
      +cpure = C.Cg.info.pure(cinfo)
      +chnt = C.Cg.info.has_nt(cinfo)
      +rat = Mc.Img.trie.find(rc, hk_name)
      +cat = Mc.Img.trie.find(consts, hk_name)
      +can_direct = U32.is_ne(cid, 0) && Nat.is_eq(nargs, car) && U32.is_eq(aqm, cqm) &&
        U32.is_lt(cdp, 10) && U32.is_ne(rat, 0) && tail
      C.Cg.ref_call.other(can_direct, tail, ctx, owned, rat, cat,
        args, rs, dst, nr, cid, cdp, cpure, chnt)

def ok.ref_call.prim.other(
  +fs: List<&2, Cr.Cir.Func>, +tail: Bool, ctx: C.Cg.Ctx, +owned: List<&2, Nat>,
  +hk_name: List<&2, Word(8n)>, +nargs: Nat, +aqm: U32,
  +args: List<&2, C.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +hi: Nat,
  +hctx: CtxOk(fs, ctx), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr),
  +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hrs: {V.ok.regs(rs, nr) == True{} : Bool},
  +hdst: N.Le(1n+dst, nr), +hhi: N.Le(nr, hi), +hlen: {List.length(&2, Nat, rs) == nargs : Nat}
) -> MOutOk(fs, nr, hi, ref_call.prim.body(tail, ctx, owned, hk_name, nargs, aqm, args, rs, dst, nr)):
  match ctx:
    case C.Cg.Ctx{+sk, +sat, +sm, +kar, +sqm, +ids, +refs, +rc, +meta, +consts, +cg}:
      (+hd, +hcg) = hctx
      +cinfo = Mc.Img.trie.find(cg, hk_name)
      +rat = Mc.Img.trie.find(rc, hk_name)
      +cat = Mc.Img.trie.find(consts, hk_name)
      +hinfo : {S.Info.ok(fs, cinfo) == True{} : Bool} =
        P.trie.all.find(info => {S.Info.ok(fs, info) == True{} : Bool}, cg, hk_name, {==}, hcg)
      +cd = U32.is_ne(C.Cg.info.id(cinfo), 0) && Nat.is_eq(nargs, C.Cg.info.arity(cinfo)) &&
        U32.is_eq(aqm, C.Cg.info.qmask(cinfo)) && U32.is_lt(C.Cg.info.depth(cinfo), 10) &&
        U32.is_ne(rat, 0) && tail
      ok.ref_call.other(fs, cd, tail, C.Cg.Ctx{sk, sat, sm, kar, sqm, ids, refs, rc, meta, consts, cg},
        owned, rat, cat, args, rs, dst, nr, hi,
        cinfo, nargs, aqm, hd, hk, hown, hrs, hdst, hhi, hinfo, hlen, {==})

def ok.ref_call.prim(
  +fs: List<&2, Cr.Cir.Func>, ctx: C.Cg.Ctx, is_p1: Bool, is_p2: Bool, rs: List<&2, Nat>,
  +tail: Bool, +owned: List<&2, Nat>, +hk_name: List<&2, Word(8n)>,
  +pid: U32, +nargs: Nat, +aqm: U32, +args: List<&2, C.Cg.Arg>, +dst: Nat, +nr: Nat, +hi: Nat,
  +hctx: CtxOk(fs, ctx), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr),
  +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hrs: {V.ok.regs(rs, nr) == True{} : Bool},
  +hdst: N.Le(1n+dst, nr), +hhi: N.Le(nr, hi), +hlen: {List.length(&2, Nat, rs) == nargs : Nat}
) -> MOutOk(fs, nr, hi, C.Cg.ref_call.prim(is_p1, is_p2, rs, tail, ctx, owned, hk_name, pid, nargs, aqm, args, dst, nr)):
  match ctx is_p1 is_p2 rs:
    case C.Cg.Ctx{+sk, +sat, +sm, +kar, +sqm, +ids, +refs, +rc, +meta, +consts, +cg} True{} _ Con{+r0, +rr}:
      +ctx1 : C.Cg.Ctx = C.Cg.Ctx{sk, sat, sm, kar, sqm, ids, refs, rc, meta, consts, cg}
      +hd = ctx_ok.dec(fs, ctx1, hctx)
      +R = C.Cg.nat_max(nr, 1n+dst)
      +hnrR = nat_max.le_l(nr, 1n+dst)
      +hr0 = P.and.l(Nat.is_lt(r0, nr), V.ok.regs(rr, nr), hrs)
      ok.bind_stmt.prim(fs, tail, kar, owned, dst, nr, hi, C.Cg.emit_prim1(ctx1, owned, pid, r0, dst),
        hd, hk, hown, hdst, hhi,
        ok.emit_prim1(fs, ctx1, owned, pid, r0, dst, R, hd,
          N.le_trans(7n+kar, nr, R, hk, hnrR), ok.regs.mono(owned, nr, R, hnrR, hown),
          lt_mono(r0, nr, R, hr0, hnrR), le_to_lt(dst, R, nat_max.le_r(nr, 1n+dst))))
    case C.Cg.Ctx{+sk, +sat, +sm, +kar, +sqm, +ids, +refs, +rc, +meta, +consts, +cg} False{} True{} Con{+r0, Con{+r1, +rr}}:
      +ctx1 : C.Cg.Ctx = C.Cg.Ctx{sk, sat, sm, kar, sqm, ids, refs, rc, meta, consts, cg}
      +hd = ctx_ok.dec(fs, ctx1, hctx)
      +R = C.Cg.nat_max(nr, 1n+dst)
      +hnrR = nat_max.le_l(nr, 1n+dst)
      +hr0 = P.and.l(Nat.is_lt(r0, nr), Nat.is_lt(r1, nr) && V.ok.regs(rr, nr), hrs)
      +hr1 = P.and.l(Nat.is_lt(r1, nr), V.ok.regs(rr, nr), P.and.r(Nat.is_lt(r0, nr), Nat.is_lt(r1, nr) && V.ok.regs(rr, nr), hrs))
      ok.bind_stmt.prim(fs, tail, kar, owned, dst, nr, hi, C.Cg.emit_prim2(ctx1, owned, pid, r0, r1, dst),
        hd, hk, hown, hdst, hhi,
        ok.emit_prim2(fs, ctx1, owned, pid, r0, r1, dst, R, hd,
          N.le_trans(7n+kar, nr, R, hk, hnrR), ok.regs.mono(owned, nr, R, hnrR, hown),
          lt_mono(r0, nr, R, hr0, hnrR), lt_mono(r1, nr, R, hr1, hnrR), le_to_lt(dst, R, nat_max.le_r(nr, 1n+dst))))
    case C.Cg.Ctx{+sk, +sat, +sm, +kar, +sqm, +ids, +refs, +rc, +meta, +consts, +cg} True{} True{} Nil{}:
      ok.ref_call.prim.other(fs, tail, C.Cg.Ctx{sk, sat, sm, kar, sqm, ids, refs, rc, meta, consts, cg}, owned, hk_name, nargs, aqm, args, Nil{}, dst, nr, hi, hctx, hk, hown, hrs, hdst, hhi, hlen)
    case C.Cg.Ctx{+sk, +sat, +sm, +kar, +sqm, +ids, +refs, +rc, +meta, +consts, +cg} True{} False{} Nil{}:
      ok.ref_call.prim.other(fs, tail, C.Cg.Ctx{sk, sat, sm, kar, sqm, ids, refs, rc, meta, consts, cg}, owned, hk_name, nargs, aqm, args, Nil{}, dst, nr, hi, hctx, hk, hown, hrs, hdst, hhi, hlen)
    case C.Cg.Ctx{+sk, +sat, +sm, +kar, +sqm, +ids, +refs, +rc, +meta, +consts, +cg} False{} True{} Nil{}:
      ok.ref_call.prim.other(fs, tail, C.Cg.Ctx{sk, sat, sm, kar, sqm, ids, refs, rc, meta, consts, cg}, owned, hk_name, nargs, aqm, args, Nil{}, dst, nr, hi, hctx, hk, hown, hrs, hdst, hhi, hlen)
    case C.Cg.Ctx{+sk, +sat, +sm, +kar, +sqm, +ids, +refs, +rc, +meta, +consts, +cg} False{} True{} Con{+r0, Nil{}}:
      ok.ref_call.prim.other(fs, tail, C.Cg.Ctx{sk, sat, sm, kar, sqm, ids, refs, rc, meta, consts, cg}, owned, hk_name, nargs, aqm, args, Con{r0, Nil{}}, dst, nr, hi, hctx, hk, hown, hrs, hdst, hhi, hlen)
    case C.Cg.Ctx{+sk, +sat, +sm, +kar, +sqm, +ids, +refs, +rc, +meta, +consts, +cg} False{} False{} +rs_all:
      ok.ref_call.prim.other(fs, tail, C.Cg.Ctx{sk, sat, sm, kar, sqm, ids, refs, rc, meta, consts, cg}, owned, hk_name, nargs, aqm, args, rs_all, dst, nr, hi, hctx, hk, hown, hrs, hdst, hhi, hlen)

def ok.ref_call.self.go(
  +fs: List<&2, Cr.Cir.Func>, is_self: Bool, +tail: Bool, +ctx: C.Cg.Ctx, +sk: List<&2, Word(8n)>, +sqm: U32, +rc: Mc.Img.Trie,
  +owned: List<&2, Nat>, +hk_name: List<&2, Word(8n)>, +nargs: Nat, +aqm: U32, +args: List<&2, C.Cg.Arg>,
  +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +hi: Nat,
  +hctx: CtxOk(fs, ctx), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr),
  +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hrs: {V.ok.regs(rs, nr) == True{} : Bool},
  +hdst: N.Le(1n+dst, nr), +hhi: N.Le(nr, hi),
  +hlen: {List.length(&2, Nat, rs) == nargs : Nat},
  +eself: {is_self == (tail && Sd.Name.is_eq(hk_name, sk) && Nat.is_eq(nargs, C.Cg.ctx.arity(ctx)) && U32.is_eq(aqm, sqm) && U32.is_ne(Mc.Img.trie.find(rc, sk), 0)) : Bool}
) -> MOutOk(fs, nr, hi, C.Cg.ref_call.self(is_self, tail, ctx, owned, hk_name, nargs, aqm, args, rs, dst, nr)):
  match is_self:
    case True{}:
      +hd = ctx_ok.dec(fs, ctx, hctx)
      +k = C.Cg.ctx.arity(ctx)
      +hself0 = Equal.sym(Bool, True{}, tail && Sd.Name.is_eq(hk_name, sk) && Nat.is_eq(nargs, k) && U32.is_eq(aqm, sqm) && U32.is_ne(Mc.Img.trie.find(rc, sk), 0), eself)
      +hself = P.and.l(tail && Sd.Name.is_eq(hk_name, sk) && Nat.is_eq(nargs, k) && U32.is_eq(aqm, sqm), U32.is_ne(Mc.Img.trie.find(rc, sk), 0), hself0)
      +enk = V.nat.eq_of_is_eq(nargs, k,
        P.and.r(tail && Sd.Name.is_eq(hk_name, sk), Nat.is_eq(nargs, k),
          P.and.l(tail && Sd.Name.is_eq(hk_name, sk) && Nat.is_eq(nargs, k), U32.is_eq(aqm, sqm), hself)))
      +ers_k : {List.length(&2, Nat, rs) == k : Nat} = Equal.trans(Nat, List.length(&2, Nat, rs), nargs, k, hlen, enk)
      +hk0 = N.le_trans(k, 7n+k, nr, N.le_add_l(7n, k), hk)
      +hlrs : N.Le(List.length(&2, Nat, rs), nr) =
        N.le_rw_l(k, List.length(&2, Nat, rs), nr, Equal.sym(Nat, List.length(&2, Nat, rs), k, ers_k), hk0)
      (N.le_refl(nr),
       (hhi,
        ok.seq(fs, C.Cg.dec_list(owned),
          Mc.M.do([C.Cg.dec_params(k), C.Cg.assign_params(rs, 0n), Mc.M.set(C.Cg.r.loop(k), Mc.M.c(U32.or(1, U32.shln(C.Cg.args_q2mask(args, 0n, 0), 1n)))), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(1))]), nr, 0n,
          ok.dec_list(fs, owned, nr, 0n, hd, hown),
          ok.seq(fs, C.Cg.dec_params(k),
            Mc.M.do([C.Cg.assign_params(rs, 0n), Mc.M.set(C.Cg.r.loop(k), Mc.M.c(U32.or(1, U32.shln(C.Cg.args_q2mask(args, 0n, 0), 1n)))), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(1))]), nr, 0n,
            ok.dec_params(fs, k, nr, 0n, hd, hk0),
            ok.seq(fs, C.Cg.assign_params(rs, 0n),
              Mc.M.do([Mc.M.set(C.Cg.r.loop(k), Mc.M.c(U32.or(1, U32.shln(C.Cg.args_q2mask(args, 0n, 0), 1n)))), Mc.M.set(C.Cg.r.cont(k), Mc.M.c(1))]), nr, 0n,
              ok.assign_params(fs, rs, 0n, nr, 0n, hlrs, hrs),
              ok.seq(fs, Mc.M.set(C.Cg.r.loop(k), Mc.M.c(U32.or(1, U32.shln(C.Cg.args_q2mask(args, 0n, 0), 1n)))), Mc.M.do([Mc.M.set(C.Cg.r.cont(k), Mc.M.c(1))]), nr, 0n,
                ok.set(fs, C.Cg.r.loop(k), Mc.M.c(U32.or(1, U32.shln(C.Cg.args_q2mask(args, 0n, 0), 1n))), nr, 0n, ok.r_lt(3n, k, nr, hk, Unit{}), {==}),
                ok.seq(fs, Mc.M.set(C.Cg.r.cont(k), Mc.M.c(1)), Mc.M.nop(), nr, 0n,
                  ok.set(fs, C.Cg.r.cont(k), Mc.M.c(1), nr, 0n, ok.r_lt(2n, k, nr, hk, Unit{}), {==}), {==})))))))
    case False{}:
      +mval = Mc.Img.trie.find(C.Cg.ctx.meta(ctx), hk_name)
      +pid = U32.and(mval, 255)
      +is_p1 = U32.is_ne(pid, 0) && U32.is_le(pid, 11) && Nat.is_eq(nargs, 1n) && U32.is_eq(aqm, 1)
      +is_p2 = U32.is_ge(pid, 12) && Nat.is_eq(nargs, 2n) && U32.is_eq(aqm, 3)
      ok.ref_call.prim(fs, ctx, is_p1, is_p2, rs, tail, owned, hk_name, pid, nargs, aqm, args, dst, nr, hi,
        hctx, hk, hown, hrs, hdst, hhi, hlen)

def ok.expr.ref_call(
  +fs: List<&2, Cr.Cir.Func>, +tail: Bool, ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +hk_name: List<&2, Word(8n)>,
  +args: List<&2, C.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +hi: Nat,
  +hctx: CtxOk(fs, ctx), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr),
  +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hrs: {V.ok.regs(rs, nr) == True{} : Bool},
  +hdst: N.Le(1n+dst, nr), +hhi: N.Le(nr, hi),
  +hlen: {List.length(&2, Nat, rs) == List.length(&2, C.Cg.Arg, args) : Nat}
) -> MOutOk(fs, nr, hi, C.Cg.expr.ref_call(tail, ctx, owned, hk_name, args, rs, dst, nr)):
  match ctx:
    case C.Cg.Ctx{+sk, +sat, +sm, +k, +sqm, +ids, +refs, +rc, +meta, +consts, +cg}:
      +nargs = List.length(&2, C.Cg.Arg, args)
      +aqm = C.Cg.args_qmask(args, 0n, 0)
      +is_self = tail && Sd.Name.is_eq(hk_name, sk) && Nat.is_eq(nargs, k) && U32.is_eq(aqm, sqm) &&
        U32.is_ne(Mc.Img.trie.find(rc, sk), 0)
      ok.ref_call.self.go(fs, is_self, tail, C.Cg.Ctx{sk, sat, sm, k, sqm, ids, refs, rc, meta, consts, cg}, sk, sqm, rc,
        owned, hk_name, nargs, aqm, args, rs, dst, nr, hi, hctx, hk, hown, hrs, hdst, hhi, hlen, {==})

# Expression-joining combinators (Data-valued, zero arrow closures)
# -----------------------------------------------------------------

def maybe_nat(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{n}:
      n

def env_get.lt(env: List<&2, Nat>, i: Nat, +nr: Nat, r: Nat,
  +henv: {V.ok.regs(env, nr) == True{} : Bool},
  +hg: {C.Cg.env.get(env, i) == Some{r} : Maybe<&2, Nat>}
) -> {Nat.is_lt(r, nr) == True{} : Bool}:
  match env i:
    case Nil{} _:
      P.ft({Nat.is_lt(r, nr) == True{} : Bool},
        Equal.cong(Maybe<&2, Nat>, Bool, m => Maybe.is_some(&2, Nat, m), None{}, Some{r}, hg))
    case Con{+x, +rest} 0n:
      +ex : {x == r : Nat} =
        Equal.cong(Maybe<&2, Nat>, Nat, m => maybe_nat(m), Some{x}, Some{r}, hg)
      %ex : {Nat.is_lt(_, nr) == True{} : Bool}
      P.and.l(Nat.is_lt(x, nr), V.ok.regs(rest, nr), henv)
    case Con{+x, +rest} 1n+p:
      env_get.lt(rest, p, nr, r, P.and.r(Nat.is_lt(x, nr), V.ok.regs(rest, nr), henv), hg)

def ok.expr.var.go(
  +fs: List<&2, Cr.Cir.Func>, m: Maybe<&2, Nat>, +env: List<&2, Nat>, +i: Nat,
  tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +nr: Nat, +hi: Nat,
  +hd: HasDec(fs), +hk: N.Le(7n+k, nr), +henv: {V.ok.regs(env, nr) == True{} : Bool},
  +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hdst: N.Le(1n+dst, nr), +hhi: N.Le(nr, hi),
  +em: {C.Cg.env.get(env, i) == m : Maybe<&2, Nat>}
) -> MOutOk(fs, nr, hi, C.Cg.expr.var(m, tail, k, owned, dst, nr)):
  match m:
    case None{}:
      Unit{}
    case Some{+r}:
      +hr0 = env_get.lt(env, i, nr, r, henv, em)
      +R = C.Cg.nat_max(nr, 1n+dst)
      +hnrR = nat_max.le_l(nr, 1n+dst)
      +hdstR = le_to_lt(dst, R, nat_max.le_r(nr, 1n+dst))
      +s = Mc.M.do([Mc.M.set(dst, Mc.M.g(r)), Mc.M.inc(dst)])
      ok.finish_val(fs, tail, k, owned, dst, nr, hi,
        C.Cg.Out{s, R, 0, False{}, False{}, False{}, False{}}, hd, hk, hown, hdst,
        (hnrR,
         (nat_max.lub(nr, 1n+dst, hi, hhi, N.le_trans(1n+dst, nr, hi, hdst, hhi)),
          ok.seq(fs, Mc.M.set(dst, Mc.M.g(r)), Mc.M.do([Mc.M.inc(dst)]), R, 0n,
            ok.set(fs, dst, Mc.M.g(r), R, 0n, hdstR, lt_mono(r, nr, R, hr0, hnrR)),
            ok.seq(fs, Mc.M.inc(dst), Mc.M.nop(), R, 0n, ok.inc(fs, dst, R, 0n, hdstR), {==})))))

def ok.expr.ref.tail(
  +fs: List<&2, Cr.Cir.Func>, tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rat: U32, +dst: Nat, +nr: Nat, +hi: Nat,
  +hd: HasDec(fs), +hk: N.Le(7n+k, nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hdst: N.Le(1n+dst, nr), +hhi: N.Le(nr, hi)
) -> MOutOk(fs, nr, hi, C.Cg.expr.ref.tail(tail, k, owned, rat, dst, nr)):
  match tail:
    case False{}:
      Unit{}
    case True{}:
      +R = C.Cg.nat_max(nr, 1n+dst)
      +hnrR = nat_max.le_l(nr, 1n+dst)
      +hdstR = le_to_lt(dst, R, nat_max.le_r(nr, 1n+dst))
      +s = Mc.M.do([Mc.M.set(dst, Mc.M.c(rat)), C.Cg.ret_eval(k, owned, dst)])
      ok.maybe_if(fs, nr, hi, U32.is_ne(rat, 0),
        _ => Some{C.Cg.Out{s, R, 0, False{}, True{}, False{}, False{}}}, _ => None{},
        (hnrR,
         (nat_max.lub(nr, 1n+dst, hi, hhi, N.le_trans(1n+dst, nr, hi, hdst, hhi)),
          ok.seq(fs, Mc.M.set(dst, Mc.M.c(rat)), Mc.M.do([C.Cg.ret_eval(k, owned, dst)]), R, 0n,
            ok.set(fs, dst, Mc.M.c(rat), R, 0n, hdstR, {==}),
            ok.seq(fs, C.Cg.ret_eval(k, owned, dst), Mc.M.nop(), R, 0n,
              ok.ret_eval(fs, k, owned, dst, R, 0n, hd, N.le_trans(7n+k, nr, R, hk, hnrR),
                ok.regs.mono(owned, nr, R, hnrR, hown), hdstR), {==})))),
        Unit{})

def ok.expr.ref.const(
  +fs: List<&2, Cr.Cir.Func>, is_c: Bool, is_t: Bool, +cat: U32, tail: Bool, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>,
  +rk: List<&2, Word(8n)>, +dst: Nat, +nr: Nat, +hi: Nat,
  +hd: HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hdst: N.Le(1n+dst, nr), +hhi: N.Le(nr, hi)
) -> MOutOk(fs, nr, hi, C.Cg.expr.ref.const(is_c, is_t, cat, tail, ctx, owned, rk, dst, nr)):
  match is_c is_t:
    case True{} _:
      +k = C.Cg.ctx.arity(ctx)
      +R = C.Cg.nat_max(nr, 1n+dst)
      ok.finish_val(fs, tail, k, owned, dst, nr, hi,
        C.Cg.Out{Mc.M.set(dst, Mc.M.c(cat)), R, 0, False{}, False{}, False{}, False{}}, hd, hk, hown, hdst,
        (nat_max.le_l(nr, 1n+dst),
         (nat_max.lub(nr, 1n+dst, hi, hhi, N.le_trans(1n+dst, nr, hi, hdst, hhi)),
          ok.set(fs, dst, Mc.M.c(cat), R, 0n, le_to_lt(dst, R, nat_max.le_r(nr, 1n+dst)), {==}))))
    case False{} True{}:
      +k = C.Cg.ctx.arity(ctx)
      +R = C.Cg.nat_max(nr, 1n+dst)
      +rat = Mc.Img.trie.find(C.Cg.ctx.ref_cells(ctx), rk)
      ok.maybe_if(fs, nr, hi, U32.is_ne(rat, 0),
        _ => C.Cg.finish_val(tail, k, owned, dst, C.Cg.Out{Mc.M.set(dst, Mc.M.c(rat)), R, 0, False{}, False{}, False{}, False{}}),
        _ => None{},
        ok.finish_val(fs, tail, k, owned, dst, nr, hi,
          C.Cg.Out{Mc.M.set(dst, Mc.M.c(rat)), R, 0, False{}, False{}, False{}, False{}}, hd, hk, hown, hdst,
          (nat_max.le_l(nr, 1n+dst),
           (nat_max.lub(nr, 1n+dst, hi, hhi, N.le_trans(1n+dst, nr, hi, hdst, hhi)),
            ok.set(fs, dst, Mc.M.c(rat), R, 0n, le_to_lt(dst, R, nat_max.le_r(nr, 1n+dst)), {==})))),
        Unit{})
    case False{} False{}:
      ok.expr.ref.tail(fs, tail, C.Cg.ctx.arity(ctx), owned, Mc.Img.trie.find(C.Cg.ctx.ref_cells(ctx), rk), dst, nr, hi, hd, hk, hown, hdst, hhi)

def ok.out.join_let(
  +fs: List<&2, Cr.Cir.Func>, +tail: Bool, +k: Nat, +q: Bk.Quan, +rv: Nat, +owned: List<&2, Nat>, +nr: Nat, +hi: Nat,
  ov: C.Cg.Out, ob: C.Cg.Out,
  +hd: HasDec(fs), +hk: N.Le(7n+k, nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hrv: N.Le(1n+rv, 1n+nr),
  +hov: OutOk(fs, 1n+nr, hi, ov), +hob: OutOk(fs, 1n+nr, hi, ob)
) -> MOutOk(fs, nr, hi, C.Cg.out.join_let(tail, k, q, rv, owned, ov, ob)):
  match ov ob:
    case C.Cg.Out{+sv, +mrv, +dpv, +cfv, _, _, +hntv} C.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}:
      (+hlv, (+huv, +hsv)) = hov
      (+hlb, (+hub, +hsb)) = hob
      +R = C.Cg.nat_max(mrv, mrb)
      +hmrv = nat_max.le_l(mrv, mrb)
      +hmrb = nat_max.le_r(mrv, mrb)
      +h1R = N.le_trans(1n+nr, mrv, R, hlv, hmrv)
      +hnrR = N.le_trans(nr, 1n+nr, R, N.le_add_l(1n, nr), h1R)
      +hkR = N.le_trans(7n+k, nr, R, hk, hnrR)
      +hrvR = le_to_lt(rv, R, N.le_trans(1n+rv, 1n+nr, R, hrv, h1R))
      +hownR : {V.ok.regs(Con{rv, owned}, R) == True{} : Bool} =
        P.and.both(Nat.is_lt(rv, R), V.ok.regs(owned, R), hrvR, ok.regs.mono(owned, nr, R, hnrR, hown))
      +need_d = U32.is_eq(Mc.Img.quan(q), 2)
      +chk = Bool.pick(Cr.Cir.Stmt, need_d,
        Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(rv), Mc.F.data())), C.Cg.stuck(k, Con{rv, owned})),
        Mc.M.nop())
      +cf1 = cfv || need_d
      +s1 = C.Cg.seq_if(cfv, k, sv, chk)
      +s2 = C.Cg.seq_if(cf1, k, s1, sb)
      +s3 = Bool.pick(Cr.Cir.Stmt, tail, s2, C.Cg.seq_if(cf1 || cfb, k, s2, Mc.M.dec(rv)))
      +hs2 : {V.ok.stmt.go(True{}, True{}, fs, s2, R, 0n) == True{} : Bool} =
        ok.seq_if(fs, cf1, k, s1, sb, R, 0n, hkR,
          ok.seq_if(fs, cfv, k, sv, chk, R, 0n, hkR, ok.stmt.lift(fs, sv, mrv, R, 0n, hmrv, hsv),
            ok.pick_stmt(fs, need_d,
              Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(rv), Mc.F.data())), C.Cg.stuck(k, Con{rv, owned})),
              Mc.M.nop(), R, 0n,
              ok.when(fs, Mc.M.not(Mc.M.flag(Mc.M.g(rv), Mc.F.data())), C.Cg.stuck(k, Con{rv, owned}), R, 0n,
                ok.e_flag_clean(Mc.M.g(rv), Mc.F.data(), R, hrvR),
                ok.stuck(fs, k, Con{rv, owned}, R, 2n, hd, hkR, hownR)),
              {==})),
          ok.stmt.lift(fs, sb, mrb, R, 0n, hmrb, hsb))
      ok.maybe_if(fs, nr, hi, Bool.not(hntv),
        _ => Some{C.Cg.Out{s3, R, U32.max(dpv, dpb), cf1 || cfb, ueb, ulb, hntb}}, _ => None{},
        (hnrR, (nat_max.lub(mrv, mrb, hi, huv, hub),
          ok.pick_stmt(fs, tail, s2, C.Cg.seq_if(cf1 || cfb, k, s2, Mc.M.dec(rv)), R, 0n,
            hs2, ok.seq_if(fs, cf1 || cfb, k, s2, Mc.M.dec(rv), R, 0n, hkR, hs2, ok.dec(fs, rv, R, 0n, hd, hrvR))))),
        Unit{})

def ok.out.join_con(
  +fs: List<&2, Cr.Cir.Func>, tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rh: Nat, +rt: Nat, +dst: Nat, +nr: Nat, +hi: Nat,
  oh: C.Cg.Out, ot: C.Cg.Out,
  +hd: HasDec(fs), +hk: N.Le(7n+k, nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hrh: N.Le(1n+rh, 2n+nr), +hrt: N.Le(1n+rt, 2n+nr), +hdst: N.Le(1n+dst, nr),
  +hoh: OutOk(fs, 2n+nr, hi, oh), +hot: OutOk(fs, 2n+nr, hi, ot)
) -> MOutOk(fs, nr, hi, C.Cg.out.join_con(tail, k, owned, rh, rt, dst, oh, ot)):
  match oh ot:
    case C.Cg.Out{+sh, +mrh, +dph, +cfh, _, _, +hnth} C.Cg.Out{+st, +mrt, +dpt, +cft, _, _, +hntt}:
      (+hlh, (+huh, +hsh)) = hoh
      (+hlt, (+hut, +hst)) = hot
      +mk = Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.con(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
        Mc.M.data.of(Mc.M.g(rh), Mc.M.g(rt), Mc.M.c(1))),
        Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(rh)), Mc.M.fv(Mc.M.g(rt))), Mc.M.c(13))),
        Mc.M.g(rh), Mc.M.g(rt))
      +s1 = C.Cg.seq_if(cfh, k, sh, st)
      +s2 = C.Cg.seq_if(cfh || cft, k, s1, mk)
      +R = C.Cg.nat_max(C.Cg.nat_max(mrh, mrt), 1n+dst)
      +hmht = nat_max.le_l(C.Cg.nat_max(mrh, mrt), 1n+dst)
      +hmrh = N.le_trans(mrh, C.Cg.nat_max(mrh, mrt), R, nat_max.le_l(mrh, mrt), hmht)
      +hmrt = N.le_trans(mrt, C.Cg.nat_max(mrh, mrt), R, nat_max.le_r(mrh, mrt), hmht)
      +h2R = N.le_trans(2n+nr, mrh, R, hlh, hmrh)
      +hnrR = N.le_trans(nr, 2n+nr, R, N.le_add_l(2n, nr), h2R)
      +hkR = N.le_trans(7n+k, nr, R, hk, hnrR)
      +hrhR = le_to_lt(rh, R, N.le_trans(1n+rh, 2n+nr, R, hrh, h2R))
      +hrtR = le_to_lt(rt, R, N.le_trans(1n+rt, 2n+nr, R, hrt, h2R))
      +hdstR = le_to_lt(dst, R, nat_max.le_r(C.Cg.nat_max(mrh, mrt), 1n+dst))
      +hhi_dst = N.le_trans(1n+dst, nr, hi, hdst, N.le_trans(nr, mrh, hi, N.le_trans(nr, 2n+nr, mrh, N.le_add_l(2n, nr), hlh), huh))
      ok.finish_val(fs, tail, k, owned, dst, nr, hi,
        C.Cg.Out{s2, R, U32.max(dph, dpt), cfh || cft, False{}, False{}, hnth || hntt}, hd, hk, hown, hdst,
        (hnrR,
         (nat_max.lub(C.Cg.nat_max(mrh, mrt), 1n+dst, hi, nat_max.lub(mrh, mrt, hi, huh, hut), hhi_dst),
          ok.seq_if(fs, cfh || cft, k, s1, mk, R, 0n, hkR,
            ok.seq_if(fs, cfh, k, sh, st, R, 0n, hkR, ok.stmt.lift(fs, sh, mrh, R, 0n, hmrh, hsh),
              ok.stmt.lift(fs, st, mrt, R, 0n, hmrt, hst)),
            ok.make(fs, dst,
              Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.con(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
                Mc.M.data.of(Mc.M.g(rh), Mc.M.g(rt), Mc.M.c(1))),
                Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(rh)), Mc.M.fv(Mc.M.g(rt))), Mc.M.c(13))),
              Mc.M.g(rh), Mc.M.g(rt), R, 0n, hdstR,
              P.and.both(
                V.ok.expr.in(True{}, Mc.M.or(Mc.M.header(Mc.T.con(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(rh), Mc.M.g(rt), Mc.M.c(1))), R),
                V.ok.expr.in(True{}, Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(rh)), Mc.M.fv(Mc.M.g(rt))), Mc.M.c(13)), R),
                ok.e_data_of(Mc.M.g(rh), Mc.M.g(rt), Mc.M.c(1), R, hrhR, hrtR, {==}),
                P.and.both(V.ok.expr.in(True{}, Mc.M.max(Mc.M.fv(Mc.M.g(rh)), Mc.M.fv(Mc.M.g(rt))), R), True{},
                  ok.e_max(Mc.M.fv(Mc.M.g(rh)), Mc.M.fv(Mc.M.g(rt)), R, ok.e_fv(Mc.M.g(rh), R, hrhR), ok.e_fv(Mc.M.g(rt), R, hrtR)), {==})),
              hrhR, hrtR)))))

def ok.out.join_succ(
  +fs: List<&2, Cr.Cir.Func>, tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rn: Nat, +dst: Nat, +nr: Nat, +hi: Nat,
  on: C.Cg.Out,
  +hd: HasDec(fs), +hk: N.Le(7n+k, nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hrn: N.Le(1n+rn, 1n+nr), +hdst: N.Le(1n+dst, nr), +hon: OutOk(fs, 1n+nr, hi, on)
) -> MOutOk(fs, nr, hi, C.Cg.out.join_succ(tail, k, owned, rn, dst, on)):
  match on:
    case C.Cg.Out{+ss, +mrn, +dpn, +cfn, _, _, +hntn}:
      (+hln, (+hun, +hsn)) = hon
      +ta = C.Cg.r.ta(k)
      +mk = Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(rn)), Mc.M.c(Mc.T.nat())),
        Mc.M.lt(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(4294967295))),
        Mc.M.do([
          Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(1)), Mc.M.c(0)),
          Mc.M.dec(rn)]),
        Mc.M.do([
          Mc.M.make(ta, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
            Mc.M.and(Mc.M.f(0n, Mc.M.g(rn)), Mc.M.c(Mc.F.data()))),
            Mc.M.shl(Mc.M.fv(Mc.M.g(rn)), Mc.M.c(13))), Mc.M.g(rn), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
          Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
            Mc.M.and(Mc.M.f(0n, Mc.M.g(ta)), Mc.M.c(Mc.F.data()))),
            Mc.M.shl(Mc.M.fv(Mc.M.g(ta)), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(ta))]))
      +R = C.Cg.nat_max(mrn, 1n+dst)
      +hmrn = nat_max.le_l(mrn, 1n+dst)
      +h1R = N.le_trans(1n+nr, mrn, R, hln, hmrn)
      +hnrR = N.le_trans(nr, 1n+nr, R, N.le_add_l(1n, nr), h1R)
      +hkR = N.le_trans(7n+k, nr, R, hk, hnrR)
      +hrnR = le_to_lt(rn, R, N.le_trans(1n+rn, 1n+nr, R, hrn, h1R))
      +htaR = ok.r_lt(4n, k, R, hkR, Unit{})
      +hdstR = le_to_lt(dst, R, nat_max.le_r(mrn, 1n+dst))
      +hhi_dst = N.le_trans(1n+dst, nr, hi, hdst, N.le_trans(nr, mrn, hi, N.le_trans(nr, 1n+nr, mrn, N.le_add_l(1n, nr), hln), hun))
      ok.finish_val(fs, tail, k, owned, dst, nr, hi,
        C.Cg.Out{C.Cg.seq_if(cfn, k, ss, mk), R, dpn, cfn, False{}, False{}, hntn}, hd, hk, hown, hdst,
        (hnrR,
         (nat_max.lub(mrn, 1n+dst, hi, hun, hhi_dst),
          ok.seq_if(fs, cfn, k, ss, mk, R, 0n, hkR, ok.stmt.lift(fs, ss, mrn, R, 0n, hmrn, hsn),
            ok.if(fs, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(rn)), Mc.M.c(Mc.T.nat())),
              Mc.M.lt(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(4294967295))),
              Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(1)), Mc.M.c(0)), Mc.M.dec(rn)]),
              Mc.M.do([
                Mc.M.make(ta, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
                  Mc.M.and(Mc.M.f(0n, Mc.M.g(rn)), Mc.M.c(Mc.F.data()))),
                  Mc.M.shl(Mc.M.fv(Mc.M.g(rn)), Mc.M.c(13))), Mc.M.g(rn), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
                Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
                  Mc.M.and(Mc.M.f(0n, Mc.M.g(ta)), Mc.M.c(Mc.F.data()))),
                  Mc.M.shl(Mc.M.fv(Mc.M.g(ta)), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(ta))]),
              R, 0n,
              P.and.both(V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(rn)), Mc.M.c(Mc.T.nat())), R),
                V.ok.expr.in(True{}, Mc.M.lt(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(4294967295)), R),
                ok.e_tag_eq(Mc.M.g(rn), R, hrnR), P.and.both(Nat.is_lt(rn, R), True{}, hrnR, {==})),
              ok.seq(fs, Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(1)), Mc.M.c(0)),
                Mc.M.do([Mc.M.dec(rn)]), R, 2n,
                ok.make(fs, dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(1)), Mc.M.c(0), R, 2n,
                  hdstR, {==}, P.and.both(Nat.is_lt(rn, R), True{}, hrnR, {==}), {==}),
                ok.seq(fs, Mc.M.dec(rn), Mc.M.nop(), R, 2n, ok.dec(fs, rn, R, 2n, hd, hrnR), {==})),
              ok.seq(fs, Mc.M.make(ta, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
                  Mc.M.and(Mc.M.f(0n, Mc.M.g(rn)), Mc.M.c(Mc.F.data()))),
                  Mc.M.shl(Mc.M.fv(Mc.M.g(rn)), Mc.M.c(13))), Mc.M.g(rn), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
                Mc.M.do([Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
                  Mc.M.and(Mc.M.f(0n, Mc.M.g(ta)), Mc.M.c(Mc.F.data()))),
                  Mc.M.shl(Mc.M.fv(Mc.M.g(ta)), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(ta))]), R, 1n,
                ok.make(fs, ta, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
                    Mc.M.and(Mc.M.f(0n, Mc.M.g(rn)), Mc.M.c(Mc.F.data()))),
                    Mc.M.shl(Mc.M.fv(Mc.M.g(rn)), Mc.M.c(13))), Mc.M.g(rn), Mc.M.c(Mc.I.lab(Mc.N.unit())), R, 1n,
                  htaR, ok.e_tup1_hdr(rn, R, hrnR), hrnR, {==}),
                ok.seq(fs, Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
                    Mc.M.and(Mc.M.f(0n, Mc.M.g(ta)), Mc.M.c(Mc.F.data()))),
                    Mc.M.shl(Mc.M.fv(Mc.M.g(ta)), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(ta)),
                  Mc.M.nop(), R, 1n,
                  ok.make(fs, dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
                      Mc.M.and(Mc.M.f(0n, Mc.M.g(ta)), Mc.M.c(Mc.F.data()))),
                      Mc.M.shl(Mc.M.fv(Mc.M.g(ta)), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(ta), R, 1n,
                    hdstR, ok.e_tup1_hdr(ta, R, htaR), {==}, htaR),
                  {==})))))))

def ok.out.join_tup(
  +fs: List<&2, Cr.Cir.Func>, tail: Bool, +k: Nat, +qv: U32, +owned: List<&2, Nat>, +ra: Nat, +rb: Nat, +dst: Nat, +nr: Nat, +hi: Nat,
  oa: C.Cg.Out, ob: C.Cg.Out,
  +hd: HasDec(fs), +hk: N.Le(7n+k, nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hra: N.Le(1n+ra, 2n+nr), +hrb: N.Le(1n+rb, 2n+nr), +hdst: N.Le(1n+dst, nr),
  +hoa: OutOk(fs, 2n+nr, hi, oa), +hob: OutOk(fs, 2n+nr, hi, ob)
) -> MOutOk(fs, nr, hi, C.Cg.out.join_tup(tail, k, qv, owned, ra, rb, dst, oa, ob)):
  match oa ob:
    case C.Cg.Out{+sa, +mra, +dpa, +cfa, _, _, +hnta} C.Cg.Out{+sb, +mrb, +dpb, +cfb, _, _, +hntb}:
      (+hla, (+hua, +hsa)) = hoa
      (+hlb, (+hub, +hsb)) = hob
      +mk = Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(qv), Mc.M.c(Mc.F.value())),
        Mc.M.data.of(Mc.M.g(ra), Mc.M.g(rb), Mc.M.c(qv))),
        Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(ra)), Mc.M.fv(Mc.M.g(rb))), Mc.M.c(13))),
        Mc.M.g(ra), Mc.M.g(rb))
      +s1 = C.Cg.seq_if(cfa, k, sa, sb)
      +s2 = C.Cg.seq_if(cfa || cfb, k, s1, mk)
      +R = C.Cg.nat_max(C.Cg.nat_max(mra, mrb), 1n+dst)
      +hmab = nat_max.le_l(C.Cg.nat_max(mra, mrb), 1n+dst)
      +hmra = N.le_trans(mra, C.Cg.nat_max(mra, mrb), R, nat_max.le_l(mra, mrb), hmab)
      +hmrb = N.le_trans(mrb, C.Cg.nat_max(mra, mrb), R, nat_max.le_r(mra, mrb), hmab)
      +h2R = N.le_trans(2n+nr, mra, R, hla, hmra)
      +hnrR = N.le_trans(nr, 2n+nr, R, N.le_add_l(2n, nr), h2R)
      +hkR = N.le_trans(7n+k, nr, R, hk, hnrR)
      +hraR = le_to_lt(ra, R, N.le_trans(1n+ra, 2n+nr, R, hra, h2R))
      +hrbR = le_to_lt(rb, R, N.le_trans(1n+rb, 2n+nr, R, hrb, h2R))
      +hdstR = le_to_lt(dst, R, nat_max.le_r(C.Cg.nat_max(mra, mrb), 1n+dst))
      +hhi_dst = N.le_trans(1n+dst, nr, hi, hdst, N.le_trans(nr, mra, hi, N.le_trans(nr, 2n+nr, mra, N.le_add_l(2n, nr), hla), hua))
      ok.finish_val(fs, tail, k, owned, dst, nr, hi,
        C.Cg.Out{s2, R, U32.max(dpa, dpb), cfa || cfb, False{}, False{}, hnta || hntb}, hd, hk, hown, hdst,
        (hnrR,
         (nat_max.lub(C.Cg.nat_max(mra, mrb), 1n+dst, hi, nat_max.lub(mra, mrb, hi, hua, hub), hhi_dst),
          ok.seq_if(fs, cfa || cfb, k, s1, mk, R, 0n, hkR,
            ok.seq_if(fs, cfa, k, sa, sb, R, 0n, hkR, ok.stmt.lift(fs, sa, mra, R, 0n, hmra, hsa),
              ok.stmt.lift(fs, sb, mrb, R, 0n, hmrb, hsb)),
            ok.make(fs, dst,
              Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(qv), Mc.M.c(Mc.F.value())),
                Mc.M.data.of(Mc.M.g(ra), Mc.M.g(rb), Mc.M.c(qv))),
                Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(ra)), Mc.M.fv(Mc.M.g(rb))), Mc.M.c(13))),
              Mc.M.g(ra), Mc.M.g(rb), R, 0n, hdstR,
              P.and.both(
                V.ok.expr.in(True{}, Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(qv), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(ra), Mc.M.g(rb), Mc.M.c(qv))), R),
                V.ok.expr.in(True{}, Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(ra)), Mc.M.fv(Mc.M.g(rb))), Mc.M.c(13)), R),
                ok.e_data_of(Mc.M.g(ra), Mc.M.g(rb), Mc.M.c(qv), R, hraR, hrbR, {==}),
                P.and.both(V.ok.expr.in(True{}, Mc.M.max(Mc.M.fv(Mc.M.g(ra)), Mc.M.fv(Mc.M.g(rb))), R), True{},
                  ok.e_max(Mc.M.fv(Mc.M.g(ra)), Mc.M.fv(Mc.M.g(rb)), R, ok.e_fv(Mc.M.g(ra), R, hraR), ok.e_fv(Mc.M.g(rb), R, hrbR)), {==})),
              hraR, hrbR)))))

def ok.args_out.cons(
  +fs: List<&2, Cr.Cir.Func>, +k: Nat, +r: Nat, +nrest: Nat, +nr: Nat, +hi: Nat,
  o1: C.Cg.Out, m2: Maybe<&2, C.Cg.ArgsOut>,
  +hk: N.Le(7n+k, nr), +hr: N.Le(1n+r, 1n+nr),
  +ho1: OutOk(fs, 1n+nr, hi, o1), +hm2: MArgsOk(fs, nrest, 1n+nr, hi, m2)
) -> MArgsOk(fs, 1n+nrest, nr, hi, C.Cg.args_out.cons(k, r, o1, m2)):
  match o1 m2:
    case _ None{}:
      Unit{}
    case C.Cg.Out{+s1, +mr1, _, +cf1, _, _, _} Some{C.Cg.ArgsOut{+s2, +rs, +nr2, +mr2, _, _, _}}:
      (+hl1, (+hu1, +hs1)) = ho1
      (+hl2, (+h2m, (+hu2, (+hlen, (+hrs, +hs2))))) = hm2
      +R = C.Cg.nat_max(mr1, mr2)
      +hm1 = nat_max.le_l(mr1, mr2)
      +hm2r = nat_max.le_r(mr1, mr2)
      +hkR = N.le_trans(7n+k, nr, R, hk, N.le_trans(nr, 1n+nr, R, N.le_add_l(1n, nr), N.le_trans(1n+nr, mr1, R, hl1, hm1)))
      (N.le_trans(nr, 1n+nr, nr2, N.le_add_l(1n, nr), hl2),
       (N.le_trans(nr2, mr2, R, h2m, hm2r),
        (nat_max.lub(mr1, mr2, hi, hu1, hu2),
         (Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Nat, rs), nrest, hlen),
          (P.and.both(Nat.is_lt(r, nr2), V.ok.regs(rs, nr2),
            le_to_lt(r, nr2, N.le_trans(1n+r, 1n+nr, nr2, hr, hl2)), hrs),
           ok.seq_if(fs, cf1, k, s1, s2, R, 0n, hkR, ok.stmt.lift(fs, s1, mr1, R, 0n, hm1, hs1),
             ok.stmt.lift(fs, s2, mr2, R, 0n, hm2r, hs2)))))))

def args_out.nr2(ao: C.Cg.ArgsOut) -> Nat:
  match ao:
    case C.Cg.ArgsOut{_, _, nr2, _, _, _, _}:
      nr2

def ok.args_out.then(
  +fs: List<&2, Cr.Cir.Func>, +k: Nat, +nargs: Nat, +nr: Nat, +hi: Nat,
  ao: C.Cg.ArgsOut, mo: Maybe<&2, C.Cg.Out>,
  +hk: N.Le(7n+k, nr),
  +hao: ArgsOk(fs, nargs, nr, hi, ao),
  +hmo: MOutOk(fs, args_out.nr2(ao), hi, mo)
) -> MOutOk(fs, nr, hi, C.Cg.args_out.then(k, ao, mo)):
  match ao mo:
    case _ None{}:
      Unit{}
    case C.Cg.ArgsOut{+sa, _, +nr2, +mra, _, +cfa, _} Some{C.Cg.Out{+sb, +mrb, _, _, _, _, _}}:
      (+hla, (+ham, (+hua, (_, (_, +hsa))))) = hao
      (+hlb, (+hub, +hsb)) = hmo
      +R = C.Cg.nat_max(mra, mrb)
      +hma = nat_max.le_l(mra, mrb)
      +hmb = nat_max.le_r(mra, mrb)
      +hnrR = N.le_trans(nr, mra, R, N.le_trans(nr, nr2, mra, hla, ham), hma)
      +hkR = N.le_trans(7n+k, nr, R, hk, hnrR)
      (hnrR,
       (nat_max.lub(mra, mrb, hi, hua, hub),
        ok.seq_if(fs, cfa, k, sa, sb, R, 0n, hkR, ok.stmt.lift(fs, sa, mra, R, 0n, hma, hsa),
          ok.stmt.lift(fs, sb, mrb, R, 0n, hmb, hsb))))

def ok.out.seq_pair(
  +fs: List<&2, Cr.Cir.Func>, +k: Nat, +nr: Nat, +hi: Nat, oh: C.Cg.Out, oa: C.Cg.Out,
  +hk: N.Le(7n+k, nr), +hoh: OutOk(fs, nr, hi, oh), +hoa: OutOk(fs, nr, hi, oa)
) -> MOutOk(fs, nr, hi, C.Cg.out.seq_pair(k, oh, oa)):
  match oh oa:
    case C.Cg.Out{+sh, +mrh, _, +cfh, _, _, _} C.Cg.Out{+sa, +mra, _, _, _, _, _}:
      (+hlh, (+huh, +hsh)) = hoh
      (+hla, (+hua, +hsa)) = hoa
      +R = C.Cg.nat_max(mrh, mra)
      +hmh = nat_max.le_l(mrh, mra)
      +hma = nat_max.le_r(mrh, mra)
      +hnrR = N.le_trans(nr, mrh, R, hlh, hmh)
      +hkR = N.le_trans(7n+k, nr, R, hk, hnrR)
      (hnrR,
       (nat_max.lub(mrh, mra, hi, huh, hua),
        ok.seq_if(fs, cfh, k, sh, sa, R, 0n, hkR, ok.stmt.lift(fs, sh, mrh, R, 0n, hmh, hsh),
          ok.stmt.lift(fs, sa, mra, R, 0n, hma, hsa))))

def ok.out.seq_bounded(
  +fs: List<&2, Cr.Cir.Func>, +k: Nat, +nr: Nat, +hi: Nat, oa: C.Cg.Out, ob: C.Cg.Out,
  +hk: N.Le(7n+k, nr), +hoa: OutOk(fs, nr, hi, oa), +hob: OutOk(fs, nr, hi, ob)
) -> MOutOk(fs, nr, hi, C.Cg.out.seq_bounded(k, oa, ob)):
  match oa ob:
    case C.Cg.Out{+sa, +mra, +dpa, +cfa, _, _, +hnta} C.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}:
      (+hla, (+hua, +hsa)) = hoa
      (+hlb, (+hub, +hsb)) = hob
      +R = C.Cg.nat_max(mra, mrb)
      +hma = nat_max.le_l(mra, mrb)
      +hmb = nat_max.le_r(mra, mrb)
      +hnrR = N.le_trans(nr, mra, R, hla, hma)
      +hkR = N.le_trans(7n+k, nr, R, hk, hnrR)
      ok.maybe_if(fs, nr, hi, Bool.not(hnta),
        _ => Some{C.Cg.Out{C.Cg.seq_if(cfa, k, sa, sb), R, U32.max(dpa, dpb), cfa || cfb, ueb, ulb, hntb}}, _ => None{},
        (hnrR,
         (nat_max.lub(mra, mrb, hi, hua, hub),
          ok.seq_if(fs, cfa, k, sa, sb, R, 0n, hkR, ok.stmt.lift(fs, sa, mra, R, 0n, hma, hsa),
            ok.stmt.lift(fs, sb, mrb, R, 0n, hmb, hsb)))),
        Unit{})

def ok.ebr.ref_args(
  +fs: List<&2, Cr.Cir.Func>, +tail: Bool, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +hk_name: List<&2, Word(8n)>,
  +args: List<&2, C.Cg.Arg>, +dst: Nat, +nr: Nat, +hi: Nat, ao: C.Cg.ArgsOut,
  +hctx: CtxOk(fs, ctx), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr),
  +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hdst: N.Le(1n+dst, nr),
  +hao: ArgsOk(fs, List.length(&2, C.Cg.Arg, args), nr, hi, ao)
) -> MOutOk(fs, nr, hi, C.Cg.ebr.ref_args(tail, ctx, owned, hk_name, args, dst, ao)):
  match ao:
    case C.Cg.ArgsOut{+sa, +rs, +nr2, +mra, +dpa, +cfa, +hnta}:
      (+hla, (+ham, (+hua, (+hlen, (+hrs, _))))) = hao
      +hhi2 = N.le_trans(nr2, mra, hi, ham, hua)
      ok.args_out.then(fs, C.Cg.ctx.arity(ctx), List.length(&2, C.Cg.Arg, args), nr, hi,
        C.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta},
        C.Cg.expr.ref_call(tail, ctx, owned, hk_name, args, rs, dst, nr2), hk, hao,
        ok.expr.ref_call(fs, tail, ctx, owned, hk_name, args, rs, dst, nr2, hi, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, nr2, hk, hla),
          ok.regs.mono(owned, nr, nr2, hla, hown), hrs, N.le_trans(1n+dst, nr, nr2, hdst, hla), hhi2, hlen))

def ok.ebr.gen_args(
  +fs: List<&2, Cr.Cir.Func>, +k: Nat, +owned: List<&2, Nat>, +rh: Nat, +args: List<&2, C.Cg.Arg>, +dst: Nat,
  +nr: Nat, +hi: Nat, ao: C.Cg.ArgsOut,
  +hd: HasDec(fs), +hk: N.Le(7n+k, nr),
  +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hrh: N.Le(1n+rh, 1n+nr), +hdst: N.Le(1n+dst, nr),
  +hao: ArgsOk(fs, List.length(&2, C.Cg.Arg, args), 1n+nr, hi, ao)
) -> MOutOk(fs, 1n+nr, hi, C.Cg.ebr.gen_args(k, owned, rh, args, dst, ao)):
  match ao:
    case C.Cg.ArgsOut{+sa, +rs, +nr2, +mra, +dpa, +cfa, +hnta}:
      (+hla, (+ham, (+hua, (_, (+hrs, _))))) = hao
      +R = C.Cg.nat_max(nr2, 1n+dst)
      +hnr2R = nat_max.le_l(nr2, 1n+dst)
      +h1R = N.le_trans(1n+nr, nr2, R, hla, hnr2R)
      +hnrR = N.le_trans(nr, 1n+nr, R, N.le_add_l(1n, nr), h1R)
      +hdstR = le_to_lt(dst, R, nat_max.le_r(nr2, 1n+dst))
      +hrhR = le_to_lt(rh, R, N.le_trans(1n+rh, 1n+nr, R, hrh, h1R))
      +s = Mc.M.do([Mc.M.set(dst, Mc.M.g(rh)), C.Cg.build_apps_regs(args, rs, dst), C.Cg.ret_eval(k, owned, dst)])
      +hk1 = N.le_trans(7n+k, nr, 1n+nr, hk, N.le_add_l(1n, nr))
      +hdst2 = N.le_trans(1n+dst, 1n+nr, nr2, N.le_trans(1n+dst, nr, 1n+nr, hdst, N.le_add_l(1n, nr)), hla)
      +hhi2 = N.le_trans(nr2, mra, hi, ham, hua)
      ok.maybe_if(fs, 1n+nr, hi, C.Cg.args_all_live(args) && Nat.is_eq(List.length(&2, C.Cg.Arg, args), 1n),
        _ => C.Cg.args_out.then(k, C.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta},
          Some{C.Cg.Out{s, R, 0, False{}, True{}, False{}, False{}}}),
        _ => None{},
        ok.args_out.then(fs, k, List.length(&2, C.Cg.Arg, args), 1n+nr, hi,
          C.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta},
          Some{C.Cg.Out{s, R, 0, False{}, True{}, False{}, False{}}}, hk1, hao,
          (hnr2R,
           (nat_max.lub(nr2, 1n+dst, hi, hhi2, N.le_trans(1n+dst, nr2, hi, hdst2, hhi2)),
            ok.seq(fs, Mc.M.set(dst, Mc.M.g(rh)), Mc.M.do([C.Cg.build_apps_regs(args, rs, dst), C.Cg.ret_eval(k, owned, dst)]), R, 0n,
              ok.set(fs, dst, Mc.M.g(rh), R, 0n, hdstR, hrhR),
              ok.seq(fs, C.Cg.build_apps_regs(args, rs, dst), Mc.M.do([C.Cg.ret_eval(k, owned, dst)]), R, 0n,
                ok.build_apps_regs(fs, args, rs, dst, R, 0n, hdstR, ok.regs.mono(rs, nr2, R, hnr2R, hrs)),
                ok.seq(fs, C.Cg.ret_eval(k, owned, dst), Mc.M.nop(), R, 0n,
                  ok.ret_eval(fs, k, owned, dst, R, 0n, hd, N.le_trans(7n+k, nr, R, hk, hnrR),
                    ok.regs.mono(owned, nr, R, hnrR, hown), hdstR), {==})))))),
        Unit{})

# Direct pattern-matching helpers for Cg.expr (zero arrow closures)
# -----------------------------------------------------------------

def ETaskPre(task: C.Cg.ETask, nr: Nat) -> Data:
  match task:
    case C.Cg.ETask.expr{_, _, dst}:
      N.Le(1n+dst, nr)
    case C.Cg.ETask.args{_}:
      Unit

def EResOk(+fs: List<&2, Cr.Cir.Func>, +nr: Nat, +fuel: Nat, task: C.Cg.ETask, res: C.Cg.ERes) -> Data:
  match task:
    case C.Cg.ETask.expr{_, _, _}:
      MOutOk(fs, nr, Nat.add(nr, Nat.double(fuel)), C.Cg.eres.out(res))
    case C.Cg.ETask.args{args}:
      MArgsOk(fs, List.length(&2, C.Cg.Arg, args), nr, Nat.add(nr, Nat.double(fuel)), C.Cg.eres.args(res))

def le_add_double1(+nr: Nat, +f: Nat) -> N.Le(Nat.add(1n+nr, Nat.double(f)), Nat.add(nr, Nat.double(1n+f))):
  +e1 : {Nat.add(nr, 2n+Nat.double(f)) == 2n+Nat.add(nr, Nat.double(f)) : Nat} =
    Equal.trans(Nat, Nat.add(nr, 2n+Nat.double(f)), 1n+Nat.add(nr, 1n+Nat.double(f)), 2n+Nat.add(nr, Nat.double(f)),
      N.add_succ_r(nr, 1n+Nat.double(f)),
      Equal.cong(Nat, Nat, v => 1n+v, Nat.add(nr, 1n+Nat.double(f)), 1n+Nat.add(nr, Nat.double(f)), N.add_succ_r(nr, Nat.double(f))))
  N.le_rw_r(1n+Nat.add(nr, Nat.double(f)), 2n+Nat.add(nr, Nat.double(f)), Nat.add(nr, 2n+Nat.double(f)),
    Equal.sym(Nat, Nat.add(nr, 2n+Nat.double(f)), 2n+Nat.add(nr, Nat.double(f)), e1),
    N.le_add_l(1n, Nat.add(nr, Nat.double(f))))

def le_add_double2(+nr: Nat, +f: Nat) -> N.Le(Nat.add(2n+nr, Nat.double(f)), Nat.add(nr, Nat.double(1n+f))):
  +e1 : {Nat.add(nr, 2n+Nat.double(f)) == 2n+Nat.add(nr, Nat.double(f)) : Nat} =
    Equal.trans(Nat, Nat.add(nr, 2n+Nat.double(f)), 1n+Nat.add(nr, 1n+Nat.double(f)), 2n+Nat.add(nr, Nat.double(f)),
      N.add_succ_r(nr, 1n+Nat.double(f)),
      Equal.cong(Nat, Nat, v => 1n+v, Nat.add(nr, 1n+Nat.double(f)), 1n+Nat.add(nr, Nat.double(f)), N.add_succ_r(nr, Nat.double(f))))
  N.le_rw_r(2n+Nat.add(nr, Nat.double(f)), 2n+Nat.add(nr, Nat.double(f)), Nat.add(nr, 2n+Nat.double(f)),
    Equal.sym(Nat, Nat.add(nr, 2n+Nat.double(f)), 2n+Nat.add(nr, Nat.double(f)), e1),
    N.le_refl(2n+Nat.add(nr, Nat.double(f))))

def le_add_double0(+nr: Nat, +f: Nat) -> N.Le(Nat.add(nr, Nat.double(f)), Nat.add(nr, Nat.double(1n+f))):
  le_add_l(nr, Nat.double(f), 2n+Nat.double(f), N.le_add_l(2n, Nat.double(f)))

def ok.expr.args_step(
  +fs: List<&2, Cr.Cir.Func>, +k: Nat, +nrest: Nat, +nr: Nat, +hi: Nat,
  m1: Maybe<&2, C.Cg.Out>, +m2: Maybe<&2, C.Cg.ArgsOut>,
  +hk: N.Le(7n+k, nr), +hm1: MOutOk(fs, 1n+nr, hi, m1), +hm2: MArgsOk(fs, nrest, 1n+nr, hi, m2)
) -> MArgsOk(fs, 1n+nrest, nr, hi, C.Cg.ebr.args_one(m1, o1 => C.Cg.args_out.cons(k, nr, o1, m2))):
  match m1:
    case None{}:
      Unit{}
    case Some{o1}:
      ok.args_out.cons(fs, k, nr, nrest, nr, hi, o1, m2, hk, N.le_refl(1n+nr), hm1, hm2)

def ok.expr.let_step(
  +fs: List<&2, Cr.Cir.Func>, +tail: Bool, +k: Nat, +q: Bk.Quan, +owned: List<&2, Nat>, +nr: Nat, +hi: Nat,
  mv: Maybe<&2, C.Cg.Out>, mb: Maybe<&2, C.Cg.Out>,
  +hd: HasDec(fs), +hk: N.Le(7n+k, nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hmv: MOutOk(fs, 1n+nr, hi, mv), +hmb: MOutOk(fs, 1n+nr, hi, mb)
) -> MOutOk(fs, nr, hi, C.Cg.bind_out(mv, ov => C.Cg.bind_out(mb, ob => C.Cg.out.join_let(tail, k, q, nr, owned, ov, ob)))):
  match mv mb:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{ov} Some{ob}:
      ok.out.join_let(fs, tail, k, q, nr, owned, nr, hi, ov, ob, hd, hk, hown, N.le_refl(1n+nr), hmv, hmb)

def ok.expr.con_step(
  +fs: List<&2, Cr.Cir.Func>, +tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +nr: Nat, +hi: Nat,
  mh: Maybe<&2, C.Cg.Out>, mt: Maybe<&2, C.Cg.Out>,
  +hd: HasDec(fs), +hk: N.Le(7n+k, nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hdst: N.Le(1n+dst, nr),
  +hmh: MOutOk(fs, 2n+nr, hi, mh), +hmt: MOutOk(fs, 2n+nr, hi, mt)
) -> MOutOk(fs, nr, hi, C.Cg.bind_out(mh, oh => C.Cg.bind_out(mt, ot => C.Cg.out.join_con(tail, k, owned, nr, 1n+nr, dst, oh, ot)))):
  match mh mt:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{oh} Some{ot}:
      ok.out.join_con(fs, tail, k, owned, nr, 1n+nr, dst, nr, hi, oh, ot, hd, hk, hown, N.le_add_l(1n, 1n+nr), N.le_refl(2n+nr), hdst, hmh, hmt)

def ok.expr.succ_step(
  +fs: List<&2, Cr.Cir.Func>, +tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +nr: Nat, +hi: Nat,
  mn: Maybe<&2, C.Cg.Out>,
  +hd: HasDec(fs), +hk: N.Le(7n+k, nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hdst: N.Le(1n+dst, nr),
  +hmn: MOutOk(fs, 1n+nr, hi, mn)
) -> MOutOk(fs, nr, hi, C.Cg.bind_out(mn, on => C.Cg.out.join_succ(tail, k, owned, nr, dst, on))):
  match mn:
    case None{}:
      Unit{}
    case Some{on}:
      ok.out.join_succ(fs, tail, k, owned, nr, dst, nr, hi, on, hd, hk, hown, N.le_refl(1n+nr), hdst, hmn)

def ok.expr.tup_step(
  +fs: List<&2, Cr.Cir.Func>, +tail: Bool, +k: Nat, +qv: U32, +owned: List<&2, Nat>, +dst: Nat, +nr: Nat, +hi: Nat,
  ma: Maybe<&2, C.Cg.Out>, mb: Maybe<&2, C.Cg.Out>,
  +hd: HasDec(fs), +hk: N.Le(7n+k, nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hdst: N.Le(1n+dst, nr),
  +hma: MOutOk(fs, 2n+nr, hi, ma), +hmb: MOutOk(fs, 2n+nr, hi, mb)
) -> MOutOk(fs, nr, hi, C.Cg.bind_out(ma, oa => C.Cg.bind_out(mb, ob => C.Cg.out.join_tup(tail, k, qv, owned, nr, 1n+nr, dst, oa, ob)))):
  match ma mb:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{oa} Some{ob}:
      ok.out.join_tup(fs, tail, k, qv, owned, nr, 1n+nr, dst, nr, hi, oa, ob, hd, hk, hown, N.le_add_l(1n, 1n+nr), N.le_refl(2n+nr), hdst, hma, hmb)

def ok.expr.ref_args_bind(
  +fs: List<&2, Cr.Cir.Func>, +tail: Bool, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +hk_name: List<&2, Word(8n)>,
  +args: List<&2, C.Cg.Arg>, +dst: Nat, +nr: Nat, +hi: Nat, mao: Maybe<&2, C.Cg.ArgsOut>,
  +hctx: CtxOk(fs, ctx), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr),
  +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hdst: N.Le(1n+dst, nr),
  +hmao: MArgsOk(fs, List.length(&2, C.Cg.Arg, args), nr, hi, mao)
) -> MOutOk(fs, nr, hi, C.Cg.bind_args(mao, ao => C.Cg.ebr.ref_args(tail, ctx, owned, hk_name, args, dst, ao))):
  match mao:
    case None{}:
      Unit{}
    case Some{ao}:
      ok.ebr.ref_args(fs, tail, ctx, owned, hk_name, args, dst, nr, hi, ao, hctx, hk, hown, hdst, hmao)

def ok.expr.gen_args_bind(
  +fs: List<&2, Cr.Cir.Func>, +k: Nat, +owned: List<&2, Nat>, +args: List<&2, C.Cg.Arg>, +dst: Nat,
  +nr: Nat, +hi: Nat, mao: Maybe<&2, C.Cg.ArgsOut>,
  +hd: HasDec(fs), +hk: N.Le(7n+k, nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hdst: N.Le(1n+dst, nr),
  +hmao: MArgsOk(fs, List.length(&2, C.Cg.Arg, args), 1n+nr, hi, mao)
) -> MOutOk(fs, 1n+nr, hi, C.Cg.bind_args(mao, ao => C.Cg.ebr.gen_args(k, owned, nr, args, dst, ao))):
  match mao:
    case None{}:
      Unit{}
    case Some{ao}:
      ok.ebr.gen_args(fs, k, owned, nr, args, dst, nr, hi, ao, hd, hk, hown, N.le_refl(1n+nr), hdst, hmao)

def ok.expr.seq_pair_bind(
  +fs: List<&2, Cr.Cir.Func>, +k: Nat, +nr: Nat, +hi: Nat, mh: Maybe<&2, C.Cg.Out>, ma: Maybe<&2, C.Cg.Out>,
  +hk: N.Le(7n+k, nr), +hmh: MOutOk(fs, nr, hi, mh), +hma: MOutOk(fs, nr, hi, ma)
) -> MOutOk(fs, nr, hi, C.Cg.bind_out(mh, oh => C.Cg.bind_out(ma, oa => C.Cg.out.seq_pair(k, oh, oa)))):
  match mh ma:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{oh} Some{oa}:
      ok.out.seq_pair(fs, k, nr, hi, oh, oa, hk, hmh, hma)

def tup.con_h(m: Maybe<&2, C.Cg.ConParts>) -> Bk.Term:
  match m:
    case Some{C.Cg.ConParts{h, _}}:
      h
    case None{}:
      Bk.Term.Rfl{}

def tup.con_t(m: Maybe<&2, C.Cg.ConParts>) -> Bk.Term:
  match m:
    case Some{C.Cg.ConParts{_, t}}:
      t
    case None{}:
      Bk.Term.Rfl{}

def tup.succ_n(m: Maybe<&2, Bk.Term>) -> Bk.Term:
  match m:
    case Some{n}:
      n
    case None{}:
      Bk.Term.Rfl{}

def spine.head(sp: C.Cg.Spine) -> Bk.Term:
  match sp:
    case C.Cg.Spine{hd, _}:
      hd

def spine.args(sp: C.Cg.Spine) -> List<&2, C.Cg.Arg>:
  match sp:
    case C.Cg.Spine{_, args}:
      args

def ok.expr.tup.go(
  +fs: List<&2, Cr.Cir.Func>, +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat,
  mfold: Maybe<&2, Cr.Cir.Cell>, msing: Maybe<&2, U32>, mcon: Maybe<&2, C.Cg.ConParts>, msucc: Maybe<&2, Bk.Term>,
  +hctx: CtxOk(fs, ctx), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr),
  +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hdst: N.Le(1n+dst, nr),
  +hch: MOutOk(fs, 2n+nr, Nat.add(2n+nr, Nat.double(f)), C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 2n+nr, C.Cg.ETask.expr{False{}, tup.con_h(mcon), nr}))),
  +hct: MOutOk(fs, 2n+nr, Nat.add(2n+nr, Nat.double(f)), C.Cg.eres.out(C.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, C.Cg.ETask.expr{False{}, tup.con_t(mcon), 1n+nr}))),
  +hsn: MOutOk(fs, 1n+nr, Nat.add(1n+nr, Nat.double(f)), C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, tup.succ_n(msucc), nr}))),
  +ha: MOutOk(fs, 2n+nr, Nat.add(2n+nr, Nat.double(f)), C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 2n+nr, C.Cg.ETask.expr{False{}, a, nr}))),
  +hb: MOutOk(fs, 2n+nr, Nat.add(2n+nr, Nat.double(f)), C.Cg.eres.out(C.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, C.Cg.ETask.expr{False{}, b, 1n+nr})))
) -> MOutOk(fs, nr, Nat.add(nr, Nat.double(1n+f)),
  C.Cg.ebr.maybe(Cr.Cir.Cell, mfold,
    cell => C.Cg.expr_fold(tail, C.Cg.ctx.arity(ctx), owned, dst, nr, cell),
    _ => C.Cg.ebr.maybe(U32, msing,
      sc => C.Cg.finish_val(tail, C.Cg.ctx.arity(ctx), owned, dst,
        C.Cg.Out{Mc.M.set(dst, Mc.M.c(sc)), C.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}),
      _ => C.Cg.ebr.maybe(C.Cg.ConParts, mcon,
        cp => C.Cg.tbr.con_parts(cp, ch => ct =>
          C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 2n+nr, C.Cg.ETask.expr{False{}, ch, nr})), oh =>
            C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, C.Cg.ETask.expr{False{}, ct, 1n+nr})), ot =>
              C.Cg.out.join_con(tail, C.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oh, ot)))),
        _ => C.Cg.ebr.maybe(Bk.Term, msucc,
          sn => C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, sn, nr})), on =>
            C.Cg.out.join_succ(tail, C.Cg.ctx.arity(ctx), owned, nr, dst, on)),
          _ => C.Cg.ebr.live(El.Quan.live(q), _ =>
            C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 2n+nr, C.Cg.ETask.expr{False{}, a, nr})), oa =>
              C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, C.Cg.ETask.expr{False{}, b, 1n+nr})), ob =>
                C.Cg.out.join_tup(tail, C.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))))))))):
  match mfold msing mcon msucc:
    case Some{cell} _ _ _:
      ok.expr_fold(fs, tail, C.Cg.ctx.arity(ctx), owned, dst, nr, Nat.add(nr, Nat.double(1n+f)), cell,
        ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, N.le_add_r(nr, Nat.double(1n+f)))
    case None{} Some{+sc} _ _:
      +hi = Nat.add(nr, Nat.double(1n+f))
      +R = C.Cg.nat_max(nr, 1n+dst)
      ok.finish_val(fs, tail, C.Cg.ctx.arity(ctx), owned, dst, nr, hi,
        C.Cg.Out{Mc.M.set(dst, Mc.M.c(sc)), R, 0, False{}, False{}, False{}, False{}}, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst,
        (nat_max.le_l(nr, 1n+dst),
         (nat_max.lub(nr, 1n+dst, hi, N.le_add_r(nr, Nat.double(1n+f)), N.le_trans(1n+dst, nr, hi, hdst, N.le_add_r(nr, Nat.double(1n+f)))),
          ok.set(fs, dst, Mc.M.c(sc), R, 0n, le_to_lt(dst, R, nat_max.le_r(nr, 1n+dst)), {==}))))
    case None{} None{} Some{C.Cg.ConParts{+ch, +ct}} _:
      +hi2 = Nat.add(2n+nr, Nat.double(f))
      +hi = Nat.add(nr, Nat.double(1n+f))
      +hmh = mout_ok.weaken(fs, 2n+nr, 2n+nr, hi2, hi,
        C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 2n+nr, C.Cg.ETask.expr{False{}, ch, nr})), N.le_refl(2n+nr), le_add_double2(nr, f), hch)
      +hmt = mout_ok.weaken(fs, 2n+nr, 2n+nr, hi2, hi,
        C.Cg.eres.out(C.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, C.Cg.ETask.expr{False{}, ct, 1n+nr})), N.le_refl(2n+nr), le_add_double2(nr, f), hct)
      ok.expr.con_step(fs, tail, C.Cg.ctx.arity(ctx), owned, dst, nr, hi,
        C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 2n+nr, C.Cg.ETask.expr{False{}, ch, nr})),
        C.Cg.eres.out(C.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, C.Cg.ETask.expr{False{}, ct, 1n+nr})),
        ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hmh, hmt)
    case None{} None{} None{} Some{+sn}:
      +hi1 = Nat.add(1n+nr, Nat.double(f))
      +hi = Nat.add(nr, Nat.double(1n+f))
      +hmn = mout_ok.weaken(fs, 1n+nr, 1n+nr, hi1, hi,
        C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, sn, nr})), N.le_refl(1n+nr), le_add_double1(nr, f), hsn)
      ok.expr.succ_step(fs, tail, C.Cg.ctx.arity(ctx), owned, dst, nr, hi,
        C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, sn, nr})), ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hmn)
    case None{} None{} None{} None{}:
      +k = C.Cg.ctx.arity(ctx)
      +hi2 = Nat.add(2n+nr, Nat.double(f))
      +hi = Nat.add(nr, Nat.double(1n+f))
      +hma = mout_ok.weaken(fs, 2n+nr, 2n+nr, hi2, hi,
        C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 2n+nr, C.Cg.ETask.expr{False{}, a, nr})), N.le_refl(2n+nr), le_add_double2(nr, f), ha)
      +hmb = mout_ok.weaken(fs, 2n+nr, 2n+nr, hi2, hi,
        C.Cg.eres.out(C.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, C.Cg.ETask.expr{False{}, b, 1n+nr})), N.le_refl(2n+nr), le_add_double2(nr, f), hb)
      ok.ebr.live(fs, nr, hi, El.Quan.live(q),
        _ => C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 2n+nr, C.Cg.ETask.expr{False{}, a, nr})), oa =>
          C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, C.Cg.ETask.expr{False{}, b, 1n+nr})), ob =>
            C.Cg.out.join_tup(tail, k, Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))),
        ok.expr.tup_step(fs, tail, k, Mc.Img.quan(q), owned, dst, nr, hi,
          C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 2n+nr, C.Cg.ETask.expr{False{}, a, nr})),
          C.Cg.eres.out(C.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, C.Cg.ETask.expr{False{}, b, 1n+nr})),
          ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hma, hmb))

def ok.expr.app.gen(
  +fs: List<&2, Cr.Cir.Func>, +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +dst: Nat, +head: Bk.Term, +args: List<&2, C.Cg.Arg>,
  +hd: HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hdst: N.Le(1n+dst, nr),
  +hhead: MOutOk(fs, 1n+nr, Nat.add(1n+nr, Nat.double(f)), C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, head, nr}))),
  +hargs: MArgsOk(fs, List.length(&2, C.Cg.Arg, args), 1n+nr, Nat.add(1n+nr, Nat.double(f)), C.Cg.eres.args(C.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{args})))
) -> MOutOk(fs, nr, Nat.add(nr, Nat.double(1n+f)),
  C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, head, nr})), oh =>
    C.Cg.bind_out(C.Cg.bind_args(C.Cg.eres.args(C.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{args})),
      ao => C.Cg.ebr.gen_args(C.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), oa =>
      C.Cg.out.seq_pair(C.Cg.ctx.arity(ctx), oh, oa)))):
  +k = C.Cg.ctx.arity(ctx)
  +hi1 = Nat.add(1n+nr, Nat.double(f))
  +hi = Nat.add(nr, Nat.double(1n+f))
  +h12 = le_add_double1(nr, f)
  +h1 = N.le_add_l(1n, nr)
  +hoh = mout_ok.weaken(fs, 1n+nr, nr, hi1, hi, C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, head, nr})), h1, h12, hhead)
  +hao = margs_ok.weaken_hi(fs, List.length(&2, C.Cg.Arg, args), 1n+nr, hi1, hi,
    C.Cg.eres.args(C.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{args})), h12, hargs)
  +hoa1 = ok.expr.gen_args_bind(fs, k, owned, args, dst, nr, hi,
    C.Cg.eres.args(C.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{args})), hd, hk, hown, hdst, hao)
  +hoa = mout_ok.weaken(fs, 1n+nr, nr, hi, hi,
    C.Cg.bind_args(C.Cg.eres.args(C.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{args})),
      ao => C.Cg.ebr.gen_args(k, owned, nr, args, dst, ao)), h1, N.le_refl(hi), hoa1)
  ok.expr.seq_pair_bind(fs, k, nr, hi,
    C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, head, nr})),
    C.Cg.bind_args(C.Cg.eres.args(C.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{args})),
      ao => C.Cg.ebr.gen_args(k, owned, nr, args, dst, ao)), hk, hoh, hoa)

def ok.expr.app.go(
  +fs: List<&2, Cr.Cir.Func>, +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +dst: Nat, sp: C.Cg.Spine, tail: Bool,
  +hctx: CtxOk(fs, ctx), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr),
  +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hdst: N.Le(1n+dst, nr),
  +hargs_r: MArgsOk(fs, List.length(&2, C.Cg.Arg, spine.args(sp)), nr, Nat.add(nr, Nat.double(f)), C.Cg.eres.args(C.Cg.expr(f, ctx, env, owned, nr, C.Cg.ETask.args{spine.args(sp)}))),
  +hhead: MOutOk(fs, 1n+nr, Nat.add(1n+nr, Nat.double(f)), C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, spine.head(sp), nr}))),
  +hargs_g: MArgsOk(fs, List.length(&2, C.Cg.Arg, spine.args(sp)), 1n+nr, Nat.add(1n+nr, Nat.double(f)), C.Cg.eres.args(C.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{spine.args(sp)})))
) -> MOutOk(fs, nr, Nat.add(nr, Nat.double(1n+f)),
  C.Cg.ebr.spine(sp, tail,
    hk_n => +args => C.Cg.bind_args(C.Cg.eres.args(C.Cg.expr(f, ctx, env, owned, nr, C.Cg.ETask.args{args})),
      ao => C.Cg.ebr.ref_args(tail, ctx, owned, hk_n, args, dst, ao)),
    head => +args => C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, head, nr})), oh =>
      C.Cg.bind_out(C.Cg.bind_args(C.Cg.eres.args(C.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{args})),
        ao => C.Cg.ebr.gen_args(C.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), oa =>
        C.Cg.out.seq_pair(C.Cg.ctx.arity(ctx), oh, oa))))):
  match sp tail:
    case C.Cg.Spine{Bk.Term.Ref{+hk_n}, +args} True{}:
      +hi0 = Nat.add(nr, Nat.double(f))
      +hi = Nat.add(nr, Nat.double(1n+f))
      +hao = margs_ok.weaken_hi(fs, List.length(&2, C.Cg.Arg, args), nr, hi0, hi,
        C.Cg.eres.args(C.Cg.expr(f, ctx, env, owned, nr, C.Cg.ETask.args{args})), le_add_double0(nr, f), hargs_r)
      ok.expr.ref_args_bind(fs, True{}, ctx, owned, hk_n, args, dst, nr, hi,
        C.Cg.eres.args(C.Cg.expr(f, ctx, env, owned, nr, C.Cg.ETask.args{args})), hctx, hk, hown, hdst, hao)
    case C.Cg.Spine{Bk.Term.Ref{+hk_n}, +args} False{}:
      +hi0 = Nat.add(nr, Nat.double(f))
      +hi = Nat.add(nr, Nat.double(1n+f))
      +hao = margs_ok.weaken_hi(fs, List.length(&2, C.Cg.Arg, args), nr, hi0, hi,
        C.Cg.eres.args(C.Cg.expr(f, ctx, env, owned, nr, C.Cg.ETask.args{args})), le_add_double0(nr, f), hargs_r)
      ok.expr.ref_args_bind(fs, False{}, ctx, owned, hk_n, args, dst, nr, hi,
        C.Cg.eres.args(C.Cg.expr(f, ctx, env, owned, nr, C.Cg.ETask.args{args})), hctx, hk, hown, hdst, hao)
    case C.Cg.Spine{Bk.Term.Var{x}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.Var{x}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.Ann{x, y}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.Ann{x, y}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.Let{q, v, b}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.Let{q, v, b}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.Typ{x}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.Typ{x}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.Min{x, y}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.Min{x, y}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.All{q, x, y}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.All{q, x, y}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.Lam{q, b}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.Lam{q, b}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.App{q, g, x}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.App{q, g, x}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.Sig{q, x, y}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.Sig{q, x, y}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.Tup{q, x, y}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.Tup{q, x, y}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.Prj{h}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.Prj{h}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.Enu{xs}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.Enu{xs}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.Lab{k}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.Lab{k}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.Mat{k, h, m}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.Mat{k, h, m}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.Efq{}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.Efq{}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.Eql{x, y, z}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.Eql{x, y, z}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.Rfl{}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.Rfl{}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.Rwt{e, p, b}, args} True{}:
      ok.expr.app.gen(fs, f, ctx, env, owned, nr, dst, Bk.Term.Rwt{e, p, b}, args, ctx_ok.dec(fs, ctx, hctx), hk, hown, hdst, hhead, hargs_g)
    case C.Cg.Spine{Bk.Term.Var{_}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Ann{_, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Let{_, _, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Typ{_}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Min{_, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.All{_, _, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Lam{_, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.App{_, _, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Sig{_, _, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Tup{_, _, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Prj{_}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Enu{_}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Lab{_}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Mat{_, _, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Efq{}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Eql{_, _, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Rfl{}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Rwt{_, _, _}, _} False{}:
      Unit{}

def ok.expr.q0_arg(
  +fs: List<&2, Cr.Cir.Func>, t: Bk.Term, +k: Nat, +env: List<&2, Nat>, +owned: List<&2, Nat>,
  +r: Nat, +nr1: Nat, +hi: Nat,
  +hd: HasDec(fs), +hk: N.Le(7n+k, nr1),
  +henv: {V.ok.regs(env, nr1) == True{} : Bool}, +hown: {V.ok.regs(owned, nr1) == True{} : Bool},
  +hr: N.Le(1n+r, nr1), +hhi: N.Le(nr1, hi)
) -> MOutOk(fs, nr1, hi, C.Cg.expr.q0_arg(t, k, env, owned, r, nr1)):
  match t:
    case Bk.Term.Var{+i}:
      ok.expr.var.go(fs, C.Cg.env.get(env, i), env, i, False{}, k, owned, r, nr1, hi, hd, hk, henv, hown, hr, hhi, {==})
    case Bk.Term.Ref{_}: Unit{}
    case Bk.Term.Ann{_, _}: Unit{}
    case Bk.Term.Let{_, _, _}: Unit{}
    case Bk.Term.Typ{_}: Unit{}
    case Bk.Term.Min{_, _}: Unit{}
    case Bk.Term.All{_, _, _}: Unit{}
    case Bk.Term.Lam{_, _}: Unit{}
    case Bk.Term.App{_, _, _}: Unit{}
    case Bk.Term.Sig{_, _, _}: Unit{}
    case Bk.Term.Tup{_, _, _}: Unit{}
    case Bk.Term.Prj{_}: Unit{}
    case Bk.Term.Enu{_}: Unit{}
    case Bk.Term.Lab{_}: Unit{}
    case Bk.Term.Mat{_, _, _}: Unit{}
    case Bk.Term.Efq{}: Unit{}
    case Bk.Term.Eql{_, _, _}: Unit{}
    case Bk.Term.Rfl{}: Unit{}
    case Bk.Term.Rwt{_, _, _}: Unit{}

def ok.expr(
  +fs: List<&2, Cr.Cir.Func>, +fuel: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>,
  +nr: Nat, +task: C.Cg.ETask,
  +hctx: CtxOk(fs, ctx), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr),
  +henv: {V.ok.regs(env, nr) == True{} : Bool}, +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hpre: ETaskPre(task, nr)
) -> EResOk(fs, nr, fuel, task, C.Cg.expr(fuel, ctx, env, owned, nr, task)):
  match fuel task:
    case 0n C.Cg.ETask.expr{_, _, _}:
      Unit{}
    case 0n C.Cg.ETask.args{_}:
      Unit{}
    case 1n+f C.Cg.ETask.args{Nil{}}:
      (N.le_refl(nr), (N.le_refl(nr), (N.le_add_r(nr, Nat.double(1n+f)), ({==}, ({==}, {==})))))
    case 1n+f C.Cg.ETask.args{Con{C.Cg.Arg{Bk.Quan.Q0{}, +t}, +rest}}:
      +k = C.Cg.ctx.arity(ctx)
      +hi1 = Nat.add(1n+nr, Nat.double(f))
      +hi = Nat.add(nr, Nat.double(1n+f))
      +h12 = le_add_double1(nr, f)
      +h1 = N.le_add_l(1n, nr)
      +hk1 = N.le_trans(7n+k, nr, 1n+nr, hk, h1)
      +henv1 = ok.regs.mono(env, nr, 1n+nr, h1, henv)
      +hown1 = ok.regs.mono(owned, nr, 1n+nr, h1, hown)
      +hown_c : {V.ok.regs(Con{nr, owned}, 1n+nr) == True{} : Bool} =
        P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), le_to_lt(nr, 1n+nr, N.le_refl(1n+nr)), hown1)
      +ho1 = ok.expr.q0_arg(fs, t, k, env, owned, nr, 1n+nr, hi, ctx_ok.dec(fs, ctx, hctx), hk1, henv1, hown1,
        N.le_refl(1n+nr), N.le_trans(1n+nr, hi1, hi, N.le_add_r(1n+nr, Nat.double(f)), h12))
      +hrec2 = margs_ok.weaken_hi(fs, List.length(&2, C.Cg.Arg, rest), 1n+nr, hi1, hi,
        C.Cg.eres.args(C.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{rest})), h12,
        ok.expr(fs, f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{rest}, hctx, hk1, henv1, hown_c, Unit{}))
      ok.expr.args_step(fs, k, List.length(&2, C.Cg.Arg, rest), nr, hi,
        C.Cg.expr.q0_arg(t, k, env, owned, nr, 1n+nr),
        C.Cg.eres.args(C.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{rest})), hk, ho1, hrec2)
    case 1n+f C.Cg.ETask.args{Con{C.Cg.Arg{Bk.Quan.Q1{}, +t}, +rest}}:
      +k = C.Cg.ctx.arity(ctx)
      +hi1 = Nat.add(1n+nr, Nat.double(f))
      +hi = Nat.add(nr, Nat.double(1n+f))
      +h12 = le_add_double1(nr, f)
      +h1 = N.le_add_l(1n, nr)
      +hk1 = N.le_trans(7n+k, nr, 1n+nr, hk, h1)
      +henv1 = ok.regs.mono(env, nr, 1n+nr, h1, henv)
      +hown1 = ok.regs.mono(owned, nr, 1n+nr, h1, hown)
      +hown_c : {V.ok.regs(Con{nr, owned}, 1n+nr) == True{} : Bool} =
        P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), le_to_lt(nr, 1n+nr, N.le_refl(1n+nr)), hown1)
      +ho1 = mout_ok.weaken(fs, 1n+nr, 1n+nr, hi1, hi,
        C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, t, nr})), N.le_refl(1n+nr), h12,
        ok.expr(fs, f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, t, nr}, hctx, hk1, henv1, hown1, N.le_refl(1n+nr)))
      +hrec2 = margs_ok.weaken_hi(fs, List.length(&2, C.Cg.Arg, rest), 1n+nr, hi1, hi,
        C.Cg.eres.args(C.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{rest})), h12,
        ok.expr(fs, f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{rest}, hctx, hk1, henv1, hown_c, Unit{}))
      ok.expr.args_step(fs, k, List.length(&2, C.Cg.Arg, rest), nr, hi,
        C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, t, nr})),
        C.Cg.eres.args(C.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{rest})), hk, ho1, hrec2)
    case 1n+f C.Cg.ETask.args{Con{C.Cg.Arg{Bk.Quan.Q2{}, +t}, +rest}}:
      +k = C.Cg.ctx.arity(ctx)
      +hi1 = Nat.add(1n+nr, Nat.double(f))
      +hi = Nat.add(nr, Nat.double(1n+f))
      +h12 = le_add_double1(nr, f)
      +h1 = N.le_add_l(1n, nr)
      +hk1 = N.le_trans(7n+k, nr, 1n+nr, hk, h1)
      +henv1 = ok.regs.mono(env, nr, 1n+nr, h1, henv)
      +hown1 = ok.regs.mono(owned, nr, 1n+nr, h1, hown)
      +hown_c : {V.ok.regs(Con{nr, owned}, 1n+nr) == True{} : Bool} =
        P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), le_to_lt(nr, 1n+nr, N.le_refl(1n+nr)), hown1)
      +ho1 = mout_ok.weaken(fs, 1n+nr, 1n+nr, hi1, hi,
        C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, t, nr})), N.le_refl(1n+nr), h12,
        ok.expr(fs, f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, t, nr}, hctx, hk1, henv1, hown1, N.le_refl(1n+nr)))
      +hrec2 = margs_ok.weaken_hi(fs, List.length(&2, C.Cg.Arg, rest), 1n+nr, hi1, hi,
        C.Cg.eres.args(C.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{rest})), h12,
        ok.expr(fs, f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{rest}, hctx, hk1, henv1, hown_c, Unit{}))
      ok.expr.args_step(fs, k, List.length(&2, C.Cg.Arg, rest), nr, hi,
        C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, t, nr})),
        C.Cg.eres.args(C.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{rest})), hk, ho1, hrec2)
    case 1n+f C.Cg.ETask.expr{+tail, Bk.Term.Var{+i}, +dst}:
      ok.expr.var.go(fs, C.Cg.env.get(env, i), env, i, tail, C.Cg.ctx.arity(ctx), owned, dst, nr, Nat.add(nr, Nat.double(1n+f)),
        ctx_ok.dec(fs, ctx, hctx), hk, henv, hown, hpre, N.le_add_r(nr, Nat.double(1n+f)), {==})
    case 1n+f C.Cg.ETask.expr{+tail, Bk.Term.Lab{+lk}, +dst}:
      +hd = ctx_ok.dec(fs, ctx, hctx)
      +k = C.Cg.ctx.arity(ctx)
      +hi = Nat.add(nr, Nat.double(1n+f))
      +R = C.Cg.nat_max(nr, 1n+dst)
      +hdstR = le_to_lt(dst, R, nat_max.le_r(nr, 1n+dst))
      +lid = Mc.Img.trie.find(C.Cg.ctx.ids(ctx), lk)
      +s = Bool.pick(Cr.Cir.Stmt, U32.is_le(lid, 16), Mc.M.set(dst, Mc.M.c(Mc.I.lab(lid))), Mc.M.make(dst, Mc.M.c(525), Mc.M.c(lid), Mc.M.c(0)))
      ok.finish_val(fs, tail, k, owned, dst, nr, hi, C.Cg.Out{s, R, 0, False{}, False{}, False{}, False{}},
        hd, hk, hown, hpre,
        (nat_max.le_l(nr, 1n+dst),
         (nat_max.lub(nr, 1n+dst, hi, N.le_add_r(nr, Nat.double(1n+f)), N.le_trans(1n+dst, nr, hi, hpre, N.le_add_r(nr, Nat.double(1n+f)))),
          ok.pick_stmt(fs, U32.is_le(lid, 16), Mc.M.set(dst, Mc.M.c(Mc.I.lab(lid))), Mc.M.make(dst, Mc.M.c(525), Mc.M.c(lid), Mc.M.c(0)), R, 0n,
            ok.set(fs, dst, Mc.M.c(Mc.I.lab(lid)), R, 0n, hdstR, {==}),
            ok.make(fs, dst, Mc.M.c(525), Mc.M.c(lid), Mc.M.c(0), R, 0n, hdstR, {==}, {==}, {==})))))
    case 1n+f C.Cg.ETask.expr{+tail, Bk.Term.Ref{+rk}, +dst}:
      +cat = Mc.Img.trie.find(C.Cg.ctx.consts(ctx), rk)
      ok.expr.ref.const(fs, U32.is_ge(cat, 2), U32.is_eq(cat, 1), cat, tail, ctx, owned, rk, dst, nr, Nat.add(nr, Nat.double(1n+f)),
        ctx_ok.dec(fs, ctx, hctx), hk, hown, hpre, N.le_add_r(nr, Nat.double(1n+f)))
    case 1n+f C.Cg.ETask.expr{+tail, Bk.Term.Rfl{}, +dst}:
      +hd = ctx_ok.dec(fs, ctx, hctx)
      +k = C.Cg.ctx.arity(ctx)
      +hi = Nat.add(nr, Nat.double(1n+f))
      +R = C.Cg.nat_max(nr, 1n+dst)
      +s = Mc.M.make(dst, Mc.M.c(U32.or(Mc.T.rfl(), Mc.F.data())), Mc.M.c(0), Mc.M.c(0))
      ok.finish_val(fs, tail, k, owned, dst, nr, hi, C.Cg.Out{s, R, 0, False{}, False{}, False{}, False{}},
        hd, hk, hown, hpre,
        (nat_max.le_l(nr, 1n+dst),
         (nat_max.lub(nr, 1n+dst, hi, N.le_add_r(nr, Nat.double(1n+f)), N.le_trans(1n+dst, nr, hi, hpre, N.le_add_r(nr, Nat.double(1n+f)))),
          ok.make(fs, dst, Mc.M.c(U32.or(Mc.T.rfl(), Mc.F.data())), Mc.M.c(0), Mc.M.c(0), R, 0n,
            le_to_lt(dst, R, nat_max.le_r(nr, 1n+dst)), {==}, {==}, {==}))))
    case 1n+f C.Cg.ETask.expr{+tail, Bk.Term.Ann{+x, _}, +dst}:
      mout_ok.weaken(fs, nr, nr, Nat.add(nr, Nat.double(f)), Nat.add(nr, Nat.double(1n+f)),
        C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, nr, C.Cg.ETask.expr{tail, x, dst})),
        N.le_refl(nr), le_add_double0(nr, f),
        ok.expr(fs, f, ctx, env, owned, nr, C.Cg.ETask.expr{tail, x, dst}, hctx, hk, henv, hown, hpre))
    case 1n+f C.Cg.ETask.expr{+tail, Bk.Term.Let{+q, +v, +body}, +dst}:
      +hd = ctx_ok.dec(fs, ctx, hctx)
      +k = C.Cg.ctx.arity(ctx)
      +hi1 = Nat.add(1n+nr, Nat.double(f))
      +hi = Nat.add(nr, Nat.double(1n+f))
      +h12 = le_add_double1(nr, f)
      +h1 = N.le_add_l(1n, nr)
      +hk1 = N.le_trans(7n+k, nr, 1n+nr, hk, h1)
      +henv1 = ok.regs.mono(env, nr, 1n+nr, h1, henv)
      +hown1 = ok.regs.mono(owned, nr, 1n+nr, h1, hown)
      +hnr_lt = le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      +henv_c : {V.ok.regs(Con{nr, env}, 1n+nr) == True{} : Bool} = P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(env, 1n+nr), hnr_lt, henv1)
      +hown_c : {V.ok.regs(Con{nr, owned}, 1n+nr) == True{} : Bool} = P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, hown1)
      +hov = mout_ok.weaken(fs, 1n+nr, 1n+nr, hi1, hi,
        C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, v, nr})), N.le_refl(1n+nr), h12,
        ok.expr(fs, f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, v, nr}, hctx, hk1, henv1, hown1, N.le_refl(1n+nr)))
      +hob = mout_ok.weaken(fs, 1n+nr, 1n+nr, hi1, hi,
        C.Cg.eres.out(C.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, C.Cg.ETask.expr{tail, body, dst})), N.le_refl(1n+nr), h12,
        ok.expr(fs, f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, C.Cg.ETask.expr{tail, body, dst}, hctx, hk1, henv_c, hown_c,
          N.le_trans(1n+dst, nr, 1n+nr, hpre, h1)))
      ok.ebr.live(fs, nr, hi, El.Quan.live(q),
        _ => C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, v, nr})), ov =>
          C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, C.Cg.ETask.expr{tail, body, dst})), ob =>
            C.Cg.out.join_let(tail, k, q, nr, owned, ov, ob))),
        ok.expr.let_step(fs, tail, k, q, owned, nr, hi,
          C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, v, nr})),
          C.Cg.eres.out(C.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, C.Cg.ETask.expr{tail, body, dst})),
          hd, hk, hown, hov, hob))
    case 1n+f C.Cg.ETask.expr{+tail, Bk.Term.Tup{+q, +a, +b}, +dst}:
      +k = C.Cg.ctx.arity(ctx)
      +e : Bk.Term = Bk.Term.Tup{q, a, b}
      +mcon = C.Cg.as_con(e)
      +msucc = C.Cg.as_succ(e)
      +h1 = N.le_add_l(1n, nr)
      +h2 = N.le_add_l(2n, nr)
      +hk1 = N.le_trans(7n+k, nr, 1n+nr, hk, h1)
      +hk2 = N.le_trans(7n+k, nr, 2n+nr, hk, h2)
      +henv1 = ok.regs.mono(env, nr, 1n+nr, h1, henv)
      +hown1 = ok.regs.mono(owned, nr, 1n+nr, h1, hown)
      +henv2 = ok.regs.mono(env, nr, 2n+nr, h2, henv)
      +hown2 = ok.regs.mono(owned, nr, 2n+nr, h2, hown)
      +hown_c2 : {V.ok.regs(Con{nr, owned}, 2n+nr) == True{} : Bool} =
        P.and.both(Nat.is_lt(nr, 2n+nr), V.ok.regs(owned, 2n+nr), le_to_lt(nr, 2n+nr, N.le_add_l(1n, 1n+nr)), hown2)
      ok.expr.tup.go(fs, f, ctx, env, owned, nr, tail, q, a, b, dst,
        Mc.Img.fold(e), C.Cg.static_singleton(e), mcon, msucc,
        hctx, hk, hown, hpre,
        ok.expr(fs, f, ctx, env, owned, 2n+nr, C.Cg.ETask.expr{False{}, tup.con_h(mcon), nr}, hctx, hk2, henv2, hown2, N.le_add_l(1n, 1n+nr)),
        ok.expr(fs, f, ctx, env, Con{nr, owned}, 2n+nr, C.Cg.ETask.expr{False{}, tup.con_t(mcon), 1n+nr}, hctx, hk2, henv2, hown_c2, N.le_refl(2n+nr)),
        ok.expr(fs, f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, tup.succ_n(msucc), nr}, hctx, hk1, henv1, hown1, N.le_refl(1n+nr)),
        ok.expr(fs, f, ctx, env, owned, 2n+nr, C.Cg.ETask.expr{False{}, a, nr}, hctx, hk2, henv2, hown2, N.le_add_l(1n, 1n+nr)),
        ok.expr(fs, f, ctx, env, Con{nr, owned}, 2n+nr, C.Cg.ETask.expr{False{}, b, 1n+nr}, hctx, hk2, henv2, hown_c2, N.le_refl(2n+nr)))
    case 1n+f C.Cg.ETask.expr{+tail, Bk.Term.App{+aq, +af, +ax}, +dst}:
      +k = C.Cg.ctx.arity(ctx)
      +sp = C.Cg.spine(Bk.Term.App{aq, af, ax})
      +h1 = N.le_add_l(1n, nr)
      +hk1 = N.le_trans(7n+k, nr, 1n+nr, hk, h1)
      +henv1 = ok.regs.mono(env, nr, 1n+nr, h1, henv)
      +hown1 = ok.regs.mono(owned, nr, 1n+nr, h1, hown)
      +hown_c : {V.ok.regs(Con{nr, owned}, 1n+nr) == True{} : Bool} =
        P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), le_to_lt(nr, 1n+nr, N.le_refl(1n+nr)), hown1)
      ok.expr.app.go(fs, f, ctx, env, owned, nr, dst, sp, tail, hctx, hk, hown, hpre,
        ok.expr(fs, f, ctx, env, owned, nr, C.Cg.ETask.args{spine.args(sp)}, hctx, hk, henv, hown, Unit{}),
        ok.expr(fs, f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, spine.head(sp), nr}, hctx, hk1, henv1, hown1, N.le_refl(1n+nr)),
        ok.expr(fs, f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{spine.args(sp)}, hctx, hk1, henv1, hown_c, Unit{}))
    case 1n+f C.Cg.ETask.expr{_, Bk.Term.Typ{_}, _}:
      Unit{}
    case 1n+f C.Cg.ETask.expr{_, Bk.Term.Min{_, _}, _}:
      Unit{}
    case 1n+f C.Cg.ETask.expr{_, Bk.Term.All{_, _, _}, _}:
      Unit{}
    case 1n+f C.Cg.ETask.expr{_, Bk.Term.Lam{_, _}, _}:
      Unit{}
    case 1n+f C.Cg.ETask.expr{_, Bk.Term.Sig{_, _, _}, _}:
      Unit{}
    case 1n+f C.Cg.ETask.expr{_, Bk.Term.Prj{_}, _}:
      Unit{}
    case 1n+f C.Cg.ETask.expr{_, Bk.Term.Enu{_}, _}:
      Unit{}
    case 1n+f C.Cg.ETask.expr{_, Bk.Term.Mat{_, _, _}, _}:
      Unit{}
    case 1n+f C.Cg.ETask.expr{_, Bk.Term.Efq{}, _}:
      Unit{}
    case 1n+f C.Cg.ETask.expr{_, Bk.Term.Eql{_, _, _}, _}:
      Unit{}
    case 1n+f C.Cg.ETask.expr{_, Bk.Term.Rwt{_, _, _}, _}:
      Unit{}
