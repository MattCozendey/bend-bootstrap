# compiler: semantic simulation of Codegen primitives & statement building blocks
# ===============================================================================
#
# Proves Lg.Tot.go(R.Funcs(extra), True{}, ...) inside compiled Codegen helper
# functions (in_func = True, arbitrary local register file) for:
#   1. Helper-frame lift of Machine/routines (make, inc, dec, h.node, static_root)
#   2. List/param/app builders: Cg.dec_list, Cg.dec_params, Cg.assign_params,
#      Cg.build_apps_regs, Cg.build_self_apps
#   3. Exits: Cg.ret_val, Cg.ret_eval, Cg.stuck, Cg.bail (loop == 0 & loop != 0)
#   4. Value/expression combinators: Cg.static_singleton, Cg.expr_fold,
#      Cg.out.join_con, Cg.out.join_succ, Cg.out.join_tup, Cg.out.join_let
#   5. Inline primitives: Cg.emit_prim1 (IDs 1..11) and Cg.emit_prim2 (IDs 12..36,
#      including the 5-state P.name_is_eq loop), plugging directly into
#      Machine/prims/spec.bend (Pr.eval.*).

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../../Wasm/impl.bend as Wa
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/header/spec.bend as Hs
import ../Machine/canon/spec.bend as C
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ../Machine/logic/impl.bend as LgP
import ../Machine/header/impl.bend as HsP
import ../Machine/canon/impl.bend as CP
import ../Machine/am/impl.bend as AP
import ../Machine/heap/view.bend as HpV
import ../Machine/heap/count.bend as HpC
import ../Machine/image/impl.bend as IP
import ../Machine/prims/impl.bend as PrP
import ../Machine/routines/prims.bend as RP
import ./impl.bend as Cg
import ./spec.bend as CS

# =============================================================================
# Section 0: Core Bool, Nat, U32, List, and State Helpers
# =============================================================================

def sp.fst(-A: Type, -B: Type, p: A & B) -> A:
  match p:
    case (a, _):
      a

def sp.snd(-A: Type, -B: Type, p: A & B) -> B:
  match p:
    case (_, b):
      b

def sp.elim(-A: Type, -B: A -> Type, -R: Type, p: &a:A -> B(a), k: @a:A -> B(a) -> R) -> R:
  match p:
    case (a, b):
      k(a, b)

def sp.pair_elim(-A: Type, -B: Type, -R: Type, p: A & B, k: A -> B -> R) -> R:
  match p:
    case (a, b):
      k(a, b)

def sp.fn_body(fn: Cr.Cir.Func) -> Cr.Cir.Stmt:
  match fn:
    case Cr.Cir.Func{_, _, b, _, _}:
      b

def sp.all_in_set(cs: List<&2, U32>, +x: Hp.Cx, st: Cr.Cir.State, +r: Nat, +v: U32, +L: List<&2, U32>) ->
  {Hp.V.all.in(cs, x, Lg.St.set(st, r, v), L) == Hp.V.all.in(cs, x, st, L) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{c, rest}:
      match st:
        case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
          +s0 : Cr.Cir.State = Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}
          Equal.cong(Bool, Bool, z => Bool.and(Hp.V.in(x, s0, L, c), z),
            Hp.V.all.in(rest, x, Lg.St.set(s0, r, v), L), Hp.V.all.in(rest, x, s0, L),
            sp.all_in_set(rest, x, s0, r, v, L))

def sp.node_ok_set(+x: Hp.Cx, st2: Cr.Cir.State, +r: Nat, +v: U32, +n: U32, +ps: List<&2, Hp.Rt>, +t: Bk.Term) ->
  {R.Node.ok(x, Lg.St.set(st2, r, v), n, ps, t) == R.Node.ok(x, st2, n, ps, t) : Bool}:
  match st2:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def sp.and_l(+a: Bool, -b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def sp.and_r(+a: Bool, -b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.bool.ff({b == True{} : Bool}, h)

def sp.and_i(+a: Bool, -b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) ->
  {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      K.bool.ff({Bool.and(False{}, b) == True{} : Bool}, ha)

def sp.or_l(+a: Bool, -b: Bool, +ha: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.bool.ff({Bool.or(False{}, b) == True{} : Bool}, ha)

def sp.or_r(+a: Bool, -b: Bool, +hb: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      hb

def sp.not_t(a: Bool, +h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      Equal.sym(Bool, False{}, True{}, h)

def sp.not_f(a: Bool, +h: {Bool.not(a) == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.bool.tf({False{} == True{} : Bool}, h)

def sp.some_inj(-A: Data, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, a), Some{a}, Some{b}, e)

def sp.none_ne_some(-A: Data, -G: Type, +a: A, +e: {None{} == Some{a} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%e : K.maybe.T(A, _); Unit{}))

def sp.nat_le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      sp.nat_le_refl(p)

def sp.nat_le_0(a: Nat) -> {Nat.is_le(0n, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sp.nat_le_succ(a: Nat) -> {Nat.is_le(a, 1n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      sp.nat_le_succ(p)

def sp.nat_le_trans(a: Nat, b: Nat, c: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool},
  +h2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ 0n:
      {==}
    case 0n _ 1n+_:
      {==}
    case 1n+p 0n _:
      K.bool.ff({Nat.is_le(1n+p, c) == True{} : Bool}, h1)
    case 1n+p 1n+q 0n:
      K.bool.ff({False{} == True{} : Bool}, h2)
    case 1n+p 1n+q 1n+r:
      sp.nat_le_trans(p, q, r, h1, h2)

def sp.nat_add_mono(a: Nat, b: Nat, +c: Nat, +d: Nat,
  +h1: {Nat.is_le(a, b) == True{} : Bool}, +h2: {Nat.is_le(c, d) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      h2
    case 0n 1n+q:
      +qq = q
      sp.nat_le_trans(c, d, 1n+Nat.add(qq, d), h2,
        sp.nat_le_trans(d, Nat.add(qq, d), 1n+Nat.add(qq, d),
          sp.nat_add_mono(0n, qq, d, d, sp.nat_le_0(qq), sp.nat_le_refl(d)), sp.nat_le_succ(Nat.add(qq, d))))
    case 1n+p 0n:
      K.bool.ff({Nat.is_le(1n+Nat.add(p, c), d) == True{} : Bool}, h1)
    case 1n+p 1n+q:
      sp.nat_add_mono(p, q, c, d, h1, h2)

def sp.nat_mul_mono_r(k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(k, a), Nat.mul(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +q = p
      sp.nat_add_mono(a, b, Nat.mul(q, a), Nat.mul(q, b), h, sp.nat_mul_mono_r(q, a, b, h))

def sp.bytes_mono(+fi: U32, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(I.Cells.bytes(fi, a), I.Cells.bytes(fi, b)) == True{} : Bool}:
  sp.nat_mul_mono_r(16n, Nat.add(U32.to_nat(fi), a), Nat.add(U32.to_nat(fi), b),
    sp.nat_add_mono(U32.to_nat(fi), U32.to_nat(fi), a, b, sp.nat_le_refl(U32.to_nat(fi)), h))

def sp.nat_eq_refl(a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      sp.nat_eq_refl(p)

def sp.nat_eq_ok(a: Nat, b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      K.bool.ff({0n == 1n+q : Nat}, h)
    case 1n+p 0n:
      K.bool.ff({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, p, q, sp.nat_eq_ok(p, q, h))

def sp.nat_eq_sym(+a: Nat, +b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      sp.nat_eq_sym(p, q)

def sp.nat_lt_not_eq(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      K.bool.ff({True{} == False{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      K.bool.ff({False{} == False{} : Bool}, h)
    case 1n+p 1n+q:
      sp.nat_lt_not_eq(p, q, h)

def sp.nat_lt_le(a: Nat, b: Nat, c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool},
  +h2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case _ 0n _:
      K.bool.ff({Nat.is_lt(a, c) == True{} : Bool}, h1)
    case _ 1n+_ 0n:
      K.bool.ff({Nat.is_lt(a, 0n) == True{} : Bool}, h2)
    case 0n 1n+_ 1n+_:
      {==}
    case 1n+p 1n+q 1n+r:
      sp.nat_lt_le(p, q, r, h1, h2)

def sp.nat_pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def sp.nat_succ_inj(+a: Nat, +b: Nat, +e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, n => sp.nat_pred(n), 1n+a, 1n+b, e)

def sp.fin_ft(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, True{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def sp.fin_tf(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, False{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def sp.fin_ff(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def sp.fin_tt(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, True{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def sp.word_cmp_refl(n: Nat, a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, sp.word_cmp_refl(p, t)) : {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
      {==}
    case 1n+p WCon{True{}, t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, sp.word_cmp_refl(p, t)) : {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
      {==}

def sp.word_cmp_ok(+n: Nat, +a: Word(n), +b: Word(n), +e: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{False{}, +at} WCon{False{}, +bt}:
          +ht = Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, at, bt))),
            True{}, Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, at, bt))), Cmp.is_eq(Word.cmp(p, at, bt)),
              sp.fin_ff(Word.cmp(p, at, bt))), e)
          Equal.cong(Word(p), Word(1n+p), t => WCon{False{}, t}, at, bt, sp.word_cmp_ok(p, at, bt, ht))
        case WCon{False{}, +at} WCon{True{}, +bt}:
          K.bool.ff({WCon{False{}, at} == WCon{True{}, bt} : Word(1n+p)},
            Equal.sym(Bool, True{}, False{}, Equal.trans(Bool, True{}, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, at, bt))), False{},
              Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, at, bt))), True{}, e), sp.fin_ft(Word.cmp(p, at, bt)))))
        case WCon{True{}, +at} WCon{False{}, +bt}:
          K.bool.ff({WCon{True{}, at} == WCon{False{}, bt} : Word(1n+p)},
            Equal.sym(Bool, True{}, False{}, Equal.trans(Bool, True{}, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, at, bt))), False{},
              Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, at, bt))), True{}, e), sp.fin_tf(Word.cmp(p, at, bt)))))
        case WCon{True{}, +at} WCon{True{}, +bt}:
          +ht = Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, at, bt))),
            True{}, Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, at, bt))), Cmp.is_eq(Word.cmp(p, at, bt)),
              sp.fin_tt(Word.cmp(p, at, bt))), e)
          Equal.cong(Word(p), Word(1n+p), t => WCon{True{}, t}, at, bt, sp.word_cmp_ok(p, at, bt, ht))

def sp.u32_eq_refl(a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, sp.word_cmp_refl(32n, w)) : {Cmp.is_eq(_) == True{} : Bool}
      {==}

def sp.u32_eq_of(+a: U32, +b: U32, +e: {a == b : U32}) -> {U32.is_eq(a, b) == True{} : Bool}:
  %e : {U32.is_eq(a, _) == True{} : Bool}
  sp.u32_eq_refl(a)

def sp.u32_cmp_eq(a: U32, b: U32, +e: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Word(32n), U32, w => U32{w}, wa, wb, sp.word_cmp_ok(32n, wa, wb, e))

def sp.name_eq_refl(xs: List<&2, Word(8n)>) -> {Sd.Name.is_eq(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      sp.and_i(Sd.Byte.is_eq(b, b), Sd.Name.is_eq(rest, rest),
        (%Equal.sym(Cmp, Word.cmp(8n, b, b), EQ{}, sp.word_cmp_refl(8n, b)) : {Cmp.is_eq(_) == True{} : Bool}; {==}),
        sp.name_eq_refl(rest))

def sp.name_eq_ok(xs: List<&2, Word(8n)>, ys: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(xs, ys) == True{} : Bool}) ->
  {xs == ys : List<&2, Word(8n)>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, yt}:
      K.bool.ff({Nil{} == Con{y, yt} : List<&2, Word(8n)>}, e)
    case Con{x, xt} Nil{}:
      K.bool.ff({Con{x, xt} == Nil{} : List<&2, Word(8n)>}, e)
    case Con{+x, +xt} Con{+y, +yt}:
      +ex = sp.word_cmp_ok(8n, x, y, sp.and_l(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xt, yt), e))
      +et = sp.name_eq_ok(xt, yt, sp.and_r(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xt, yt), e))
      %ex : {Con{x, xt} == Con{_, yt} : List<&2, Word(8n)>}
      %et : {Con{x, xt} == Con{x, _} : List<&2, Word(8n)>}
      {==}

def sp.same_cell_refl(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.same(m, m, c) == True{} : Bool}:
  sp.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
    sp.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
      sp.u32_eq_refl(Hp.Fd(0n, m, c)), sp.u32_eq_refl(Hp.Fd(2n, m, c))),
    sp.u32_eq_refl(Hp.Fd(3n, m, c)))

def sp.same_cell_trans(+m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells, +c: U32,
  +h12: {Hp.V.same(m1, m2, c) == True{} : Bool}, +h23: {Hp.V.same(m2, m3, c) == True{} : Bool}) ->
  {Hp.V.same(m1, m3, c) == True{} : Bool}:
  +a12 = sp.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), h12)
  +f3_12 = sp.u32_cmp_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c),
    sp.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), h12))
  +f0_12 = sp.u32_cmp_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c),
    sp.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), a12))
  +f2_12 = sp.u32_cmp_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c),
    sp.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), a12))
  +a23 = sp.and_l(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
    U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), h23)
  +f3_23 = sp.u32_cmp_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c),
    sp.and_r(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
      U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), h23))
  +f0_23 = sp.u32_cmp_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c),
    sp.and_l(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)), a23))
  +f2_23 = sp.u32_cmp_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c),
    sp.and_r(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)), a23))
  sp.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
    U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)),
    sp.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
      sp.u32_eq_of(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c), Equal.trans(U32, Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), f0_23, f0_12)),
      sp.u32_eq_of(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c), Equal.trans(U32, Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c), f2_23, f2_12))),
    sp.u32_eq_of(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c), Equal.trans(U32, Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c), f3_23, f3_12)))

def sp.list_set_set_get(xs: List<&2, U32>, r: Nat, +v: U32,
  +h: {Nat.is_lt(r, List.length(&2, U32, xs)) == True{} : Bool}) ->
  {List.set(&2, U32, List.set(&2, U32, xs, r, v), r, Maybe.default(&2, U32, List.get(&2, U32, xs, r), 0)) == xs : List<&2, U32>}:
  match xs r:
    case Nil{} 0n:
      K.bool.ff({Nil{} == Nil{} : List<&2, U32>}, h)
    case Nil{} 1n+_:
      K.bool.ff({Nil{} == Nil{} : List<&2, U32>}, h)
    case Con{_, _} 0n:
      {==}
    case Con{+x, +rest} 1n+p:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z},
        List.set(&2, U32, List.set(&2, U32, rest, p, v), p, Maybe.default(&2, U32, List.get(&2, U32, rest, p), 0)),
        rest, sp.list_set_set_get(rest, p, v, h))

def sp.list_len_set(xs: List<&2, U32>, r: Nat, +v: U32) ->
  {List.length(&2, U32, List.set(&2, U32, xs, r, v)) == List.length(&2, U32, xs) : Nat}:
  match xs r:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.set(&2, U32, rest, p, v)),
        List.length(&2, U32, rest), sp.list_len_set(rest, p, v))

def sp.list_get_set(xs: List<&2, U32>, r: Nat, +v: U32, q: Nat,
  +hr: {Nat.is_lt(r, List.length(&2, U32, xs)) == True{} : Bool}) ->
  {List.get(&2, U32, List.set(&2, U32, xs, r, v), q) ==
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{v}, List.get(&2, U32, xs, q)) : Maybe<&2, U32>}:
  match xs r q:
    case Nil{} 0n _:
      K.bool.ff({None{} == Bool.pick(Maybe<&2, U32>, Nat.is_eq(0n, q), Some{v}, None{}) : Maybe<&2, U32>}, hr)
    case Nil{} 1n+p _:
      K.bool.ff({None{} == Bool.pick(Maybe<&2, U32>, Nat.is_eq(1n+p, q), Some{v}, None{}) : Maybe<&2, U32>}, hr)
    case Con{_, _} 0n 0n:
      {==}
    case Con{_, _} 0n 1n+_:
      {==}
    case Con{_, _} 1n+_ 0n:
      {==}
    case Con{_, +rest} 1n+rp 1n+qp:
      sp.list_get_set(rest, rp, v, qp, hr)

def sp.list_app_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z}, List.append(&2, A, rest, Nil{}), rest, sp.list_app_nil(A, rest))

def sp.list_app_assoc(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) ->
  {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z},
        List.append(&2, A, List.append(&2, A, rest, ys), zs),
        List.append(&2, A, rest, List.append(&2, A, ys, zs)),
        sp.list_app_assoc(A, rest, ys, zs))

# Membership and Live.sub / Shrunk helpers
# ----------------------------------------

def sp.live_sub_cons_r(xs: List<&2, U32>, +y: U32, +ys: List<&2, U32>,
  +h: {R.Live.sub(xs, ys) == True{} : Bool}) -> {R.Live.sub(xs, Con{y, ys}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      sp.and_i(K.Mem(Con{y, ys}, x), R.Live.sub(rest, Con{y, ys}),
        sp.or_r(U32.is_eq(y, x), K.Mem(ys, x), sp.and_l(K.Mem(ys, x), R.Live.sub(rest, ys), h)),
        sp.live_sub_cons_r(rest, y, ys, sp.and_r(K.Mem(ys, x), R.Live.sub(rest, ys), h)))

def sp.live_sub_refl(xs: List<&2, U32>) -> {R.Live.sub(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      sp.and_i(K.Mem(Con{x, rest}, x), R.Live.sub(rest, Con{x, rest}),
        sp.or_l(U32.is_eq(x, x), K.Mem(rest, x), sp.u32_eq_refl(x)),
        sp.live_sub_cons_r(rest, x, rest, sp.live_sub_refl(rest)))

def sp.live_sub_mem(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +hs: {R.Live.sub(xs, ys) == True{} : Bool}, +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {K.Mem(ys, c) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Mem(ys, c) == True{} : Bool}, hm)
    case Con{+x, +rest}:
      +hyx = sp.and_l(K.Mem(ys, x), R.Live.sub(rest, ys), hs)
      +hsr = sp.and_r(K.Mem(ys, x), R.Live.sub(rest, ys), hs)
      K.bool.case(U32.is_eq(x, c), {K.Mem(ys, c) == True{} : Bool},
        +heq => (%sp.u32_cmp_eq(x, c, heq) : {K.Mem(ys, _) == True{} : Bool}; hyx),
        +hne => sp.live_sub_mem(rest, ys, c, hsr, (%hne : {Bool.or(_, K.Mem(rest, c)) == True{} : Bool}; hm)))

def sp.live_sub_trans(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +h1: {R.Live.sub(xs, ys) == True{} : Bool}, +h2: {R.Live.sub(ys, zs) == True{} : Bool}) ->
  {R.Live.sub(xs, zs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      sp.and_i(K.Mem(zs, x), R.Live.sub(rest, zs),
        sp.live_sub_mem(ys, zs, x, h2, sp.and_l(K.Mem(ys, x), R.Live.sub(rest, ys), h1)),
        sp.live_sub_trans(rest, ys, zs, sp.and_r(K.Mem(ys, x), R.Live.sub(rest, ys), h1), h2))

def sp.shrunk_refl(+L: List<&2, U32>) -> {R.Shrunk(L, L) == True{} : Bool}:
  sp.and_i(R.Live.sub(L, L), Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, L)),
    sp.live_sub_refl(L), sp.nat_le_refl(List.length(&2, U32, L)))

def sp.shrunk_trans(+L1: List<&2, U32>, +L2: List<&2, U32>, +L3: List<&2, U32>,
  +h1: {R.Shrunk(L1, L2) == True{} : Bool}, +h2: {R.Shrunk(L2, L3) == True{} : Bool}) ->
  {R.Shrunk(L1, L3) == True{} : Bool}:
  sp.and_i(R.Live.sub(L1, L3), Nat.is_le(List.length(&2, U32, L1), List.length(&2, U32, L3)),
    sp.live_sub_trans(L1, L2, L3,
      sp.and_l(R.Live.sub(L1, L2), Nat.is_le(List.length(&2, U32, L1), List.length(&2, U32, L2)), h1),
      sp.and_l(R.Live.sub(L2, L3), Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L3)), h2)),
    sp.nat_le_trans(List.length(&2, U32, L1), List.length(&2, U32, L2), List.length(&2, U32, L3),
      sp.and_r(R.Live.sub(L1, L2), Nat.is_le(List.length(&2, U32, L1), List.length(&2, U32, L2)), h1),
      sp.and_r(R.Live.sub(L2, L3), Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L3)), h2)))

def sp.agree_mem(xs: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {Hp.Agree(xs, m1, m2) == True{} : Bool}, +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {Hp.V.same(m1, m2, c) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({Hp.V.same(m1, m2, c) == True{} : Bool}, hm)
    case Con{+x, +rest}:
      +hax = sp.and_l(Hp.V.same(m1, m2, x), Hp.Agree(rest, m1, m2), ha)
      +har = sp.and_r(Hp.V.same(m1, m2, x), Hp.Agree(rest, m1, m2), ha)
      K.bool.case(U32.is_eq(x, c), {Hp.V.same(m1, m2, c) == True{} : Bool},
        +heq => (%sp.u32_cmp_eq(x, c, heq) : {Hp.V.same(m1, m2, _) == True{} : Bool}; hax),
        +hne => sp.agree_mem(rest, m1, m2, c, har, (%hne : {Bool.or(_, K.Mem(rest, c)) == True{} : Bool}; hm)))

def sp.agree_sub(xs: List<&2, U32>, +ys: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hs: {R.Live.sub(xs, ys) == True{} : Bool}, +ha: {Hp.Agree(ys, m1, m2) == True{} : Bool}) ->
  {Hp.Agree(xs, m1, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      sp.and_i(Hp.V.same(m1, m2, x), Hp.Agree(rest, m1, m2),
        sp.agree_mem(ys, m1, m2, x, ha, sp.and_l(K.Mem(ys, x), R.Live.sub(rest, ys), hs)),
        sp.agree_sub(rest, ys, m1, m2, sp.and_r(K.Mem(ys, x), R.Live.sub(rest, ys), hs), ha))

# Regs.kept & Same helpers
# ------------------------

def sp.has_sub(xs: List<&2, Nat>, +ys: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      K.Has(ys, x) && sp.has_sub(rest, ys)

def sp.has_of_sub(xs: List<&2, Nat>, +ys: List<&2, Nat>, +r: Nat,
  +hs: {sp.has_sub(xs, ys) == True{} : Bool}, +hx: {K.Has(xs, r) == True{} : Bool}) ->
  {K.Has(ys, r) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Has(ys, r) == True{} : Bool}, hx)
    case Con{+x, +rest}:
      +hyx = sp.and_l(K.Has(ys, x), sp.has_sub(rest, ys), hs)
      +hsr = sp.and_r(K.Has(ys, x), sp.has_sub(rest, ys), hs)
      K.bool.case(Nat.is_eq(x, r), {K.Has(ys, r) == True{} : Bool},
        +heq => (%sp.nat_eq_ok(x, r, heq) : {K.Has(ys, _) == True{} : Bool}; hyx),
        +hne => sp.has_of_sub(rest, ys, r, hsr, (%hne : {Bool.or(_, K.Has(rest, r)) == True{} : Bool}; hx)))

def sp.has_sub_cons_r(xs: List<&2, Nat>, +y: Nat, +ys: List<&2, Nat>,
  +h: {sp.has_sub(xs, ys) == True{} : Bool}) -> {sp.has_sub(xs, Con{y, ys}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      sp.and_i(K.Has(Con{y, ys}, x), sp.has_sub(rest, Con{y, ys}),
        sp.or_r(Nat.is_eq(y, x), K.Has(ys, x), sp.and_l(K.Has(ys, x), sp.has_sub(rest, ys), h)),
        sp.has_sub_cons_r(rest, y, ys, sp.and_r(K.Has(ys, x), sp.has_sub(rest, ys), h)))

def sp.has_sub_refl(xs: List<&2, Nat>) -> {sp.has_sub(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      sp.and_i(K.Has(Con{x, rest}, x), sp.has_sub(rest, Con{x, rest}),
        sp.or_l(Nat.is_eq(x, x), K.Has(rest, x), sp.nat_eq_refl(x)),
        sp.has_sub_cons_r(rest, x, rest, sp.has_sub_refl(rest)))

def sp.regs_kept_refl(rs: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat) ->
  {Lg.Regs.kept(rs, rs, ws, i) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      sp.and_i(K.Has(ws, i) || U32.is_eq(x, x), Lg.Regs.kept(rest, rest, ws, 1n+i),
        sp.or_r(K.Has(ws, i), U32.is_eq(x, x), sp.u32_eq_refl(x)),
        sp.regs_kept_refl(rest, ws, 1n+i))

def sp.regs_kept_get(rs: List<&2, U32>, rs2: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat, r: Nat,
  +hk: {Lg.Regs.kept(rs, rs2, ws, i) == True{} : Bool},
  +hw: {K.Has(ws, Nat.add(i, r)) == False{} : Bool}) ->
  {List.get(&2, U32, rs2, r) == List.get(&2, U32, rs, r) : Maybe<&2, U32>}:
  match rs rs2 r:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{_, _} _:
      K.bool.ff({List.get(&2, U32, rs2, r) == None{} : Maybe<&2, U32>}, hk)
    case Con{_, _} Nil{} _:
      K.bool.ff({None{} == List.get(&2, U32, rs, r) : Maybe<&2, U32>}, hk)
    case Con{+x, +xr} Con{+y, +yr} 0n:
      +hxy = sp.and_l(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), hk)
      +hw0 : {K.Has(ws, i) == False{} : Bool} = (%N.add_zero(i) : {K.Has(ws, _) == False{} : Bool}; hw)
      +eq = {(%hw0 : {Bool.or(_, U32.is_eq(x, y)) == True{} : Bool}; hxy) : {U32.is_eq(x, y) == True{} : Bool}}
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, y, x, Equal.sym(U32, x, y, sp.u32_cmp_eq(x, y, eq)))
    case Con{+x, +xr} Con{+y, +yr} 1n+rp0:
      +rp = rp0
      +hrest = sp.and_r(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), hk)
      +hw1 : {K.Has(ws, Nat.add(1n+i, rp)) == False{} : Bool} =
        (%N.add_succ_r(i, rp) : {K.Has(ws, _) == False{} : Bool}; hw)
      sp.regs_kept_get(xr, yr, ws, 1n+i, rp, hrest, hw1)

def sp.regs_kept_len(rs: List<&2, U32>, rs2: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat,
  +hk: {Lg.Regs.kept(rs, rs2, ws, i) == True{} : Bool}) ->
  {List.length(&2, U32, rs2) == List.length(&2, U32, rs) : Nat}:
  match rs rs2:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.bool.ff({List.length(&2, U32, rs2) == 0n : Nat}, hk)
    case Con{_, _} Nil{}:
      K.bool.ff({0n == List.length(&2, U32, rs) : Nat}, hk)
    case Con{+x, +xr} Con{+y, +yr}:
      +hrest = sp.and_r(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), hk)
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, yr), List.length(&2, U32, xr),
        sp.regs_kept_len(xr, yr, ws, 1n+i, hrest))

def sp.regs_kept_set(rs: List<&2, U32>, r: Nat, +v: U32, +ws: List<&2, Nat>, +i: Nat,
  +hw: {K.Has(ws, Nat.add(i, r)) == True{} : Bool}) ->
  {Lg.Regs.kept(rs, List.set(&2, U32, rs, r, v), ws, i) == True{} : Bool}:
  match rs r:
    case Nil{} _:
      {==}
    case Con{+x, +rest} 0n:
      +hw0 : {K.Has(ws, i) == True{} : Bool} = (%N.add_zero(i) : {K.Has(ws, _) == True{} : Bool}; hw)
      sp.and_i(K.Has(ws, i) || U32.is_eq(x, v), Lg.Regs.kept(rest, rest, ws, 1n+i),
        sp.or_l(K.Has(ws, i), U32.is_eq(x, v), hw0), sp.regs_kept_refl(rest, ws, 1n+i))
    case Con{+x, +rest} 1n+rp0:
      +rp = rp0
      +hw1 : {K.Has(ws, Nat.add(1n+i, rp)) == True{} : Bool} =
        (%N.add_succ_r(i, rp) : {K.Has(ws, _) == True{} : Bool}; hw)
      sp.and_i(K.Has(ws, i) || U32.is_eq(x, x), Lg.Regs.kept(rest, List.set(&2, U32, rest, rp, v), ws, 1n+i),
        sp.or_r(K.Has(ws, i), U32.is_eq(x, x), sp.u32_eq_refl(x)),
        sp.regs_kept_set(rest, rp, v, ws, 1n+i, hw1))

def sp.regs_kept_trans(r1: List<&2, U32>, r2: List<&2, U32>, r3: List<&2, U32>,
  +w1: List<&2, Nat>, +w2: List<&2, Nat>, +w3: List<&2, Nat>, +i: Nat,
  +hs1: {sp.has_sub(w1, w3) == True{} : Bool}, +hs2: {sp.has_sub(w2, w3) == True{} : Bool},
  +hk1: {Lg.Regs.kept(r1, r2, w1, i) == True{} : Bool}, +hk2: {Lg.Regs.kept(r2, r3, w2, i) == True{} : Bool}) ->
  {Lg.Regs.kept(r1, r3, w3, i) == True{} : Bool}:
  match r1 r2 r3:
    case Nil{} Nil{} Nil{}:
      {==}
    case Con{+x, +xr} Con{+y, +yr} Con{+z, +zr}:
      +h1a = sp.and_l(K.Has(w1, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, w1, 1n+i), hk1)
      +h1r = sp.and_r(K.Has(w1, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, w1, 1n+i), hk1)
      +h2a = sp.and_l(K.Has(w2, i) || U32.is_eq(y, z), Lg.Regs.kept(yr, zr, w2, 1n+i), hk2)
      +h2r = sp.and_r(K.Has(w2, i) || U32.is_eq(y, z), Lg.Regs.kept(yr, zr, w2, 1n+i), hk2)
      +hhd = K.bool.case(K.Has(w1, i), {K.Has(w3, i) || U32.is_eq(x, z) == True{} : Bool},
        +hw1 => sp.or_l(K.Has(w3, i), U32.is_eq(x, z), sp.has_of_sub(w1, w3, i, hs1, hw1)),
        +hn1 =>
          +exy = sp.u32_cmp_eq(x, y, (%hn1 : {Bool.or(_, U32.is_eq(x, y)) == True{} : Bool}; h1a))
          K.bool.case(K.Has(w2, i), {K.Has(w3, i) || U32.is_eq(x, z) == True{} : Bool},
            +hw2 => sp.or_l(K.Has(w3, i), U32.is_eq(x, z), sp.has_of_sub(w2, w3, i, hs2, hw2)),
            +hn2 =>
              +eyz = sp.u32_cmp_eq(y, z, (%hn2 : {Bool.or(_, U32.is_eq(y, z)) == True{} : Bool}; h2a))
              sp.or_r(K.Has(w3, i), U32.is_eq(x, z), sp.u32_eq_of(x, z, Equal.trans(U32, x, y, z, exy, eyz)))))
      sp.and_i(K.Has(w3, i) || U32.is_eq(x, z), Lg.Regs.kept(xr, zr, w3, 1n+i), hhd,
        sp.regs_kept_trans(xr, yr, zr, w1, w2, w3, 1n+i, hs1, hs2, h1r, h2r))
    case Nil{} Con{_, _} _:
      K.bool.ff({Lg.Regs.kept(Nil{}, r3, w3, i) == True{} : Bool}, hk1)
    case Con{_, _} Nil{} _:
      K.bool.ff({Lg.Regs.kept(r1, r3, w3, i) == True{} : Bool}, hk1)
    case Nil{} Nil{} Con{_, _}:
      K.bool.ff({Lg.Regs.kept(Nil{}, r3, w3, i) == True{} : Bool}, hk2)
    case Con{_, _} Con{_, _} Nil{}:
      K.bool.ff({Lg.Regs.kept(r1, Nil{}, w3, i) == True{} : Bool}, hk2)

# Unpacking R.Same (left-associative &&)
def sp.same_mk(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hk: {Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) == True{} : Bool},
  +el: {Lg.St.limit(st2) == Lg.St.limit(st) : U32},
  +ei: {Lg.St.input(st2) == Lg.St.input(st) : List<&2, Word(8n)>},
  +ef: {Lg.St.first(st2) == Lg.St.first(st) : U32},
  +em: {Lg.St.image(st2) == Lg.St.image(st) : U32},
  +en: {Lg.St.outn(st2) == Lg.St.outn(st) : U32},
  +eo: {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>}) -> {R.Same(st, st2, ws) == True{} : Bool}:
  +a1 = sp.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)),
    hk, sp.u32_eq_of(Lg.St.limit(st2), Lg.St.limit(st), el))
  +a2 = sp.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), a1,
    (%ei : {Sd.Name.is_eq(Lg.St.input(st2), _) == True{} : Bool}; sp.name_eq_refl(Lg.St.input(st2))))
  +a3 = sp.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)),
    U32.is_eq(Lg.St.first(st2), Lg.St.first(st)), a2, sp.u32_eq_of(Lg.St.first(st2), Lg.St.first(st), ef))
  +a4 = sp.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), a3, sp.u32_eq_of(Lg.St.image(st2), Lg.St.image(st), em))
  +a5 = sp.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)),
    U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)), a4, sp.u32_eq_of(Lg.St.outn(st2), Lg.St.outn(st), en))
  sp.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), a5,
    (%eo : {Sd.Name.is_eq(Lg.St.out(st2), _) == True{} : Bool}; sp.name_eq_refl(Lg.St.out(st2))))

def sp.same_kept(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}) ->
  {Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) == True{} : Bool}:
  +a5 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), hs)
  +a4 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)),
    U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)), a5)
  +a3 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), a4)
  +a2 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)),
    U32.is_eq(Lg.St.first(st2), Lg.St.first(st)), a3)
  +a1 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), a2)
  sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)), a1)

def sp.same_refl(+st: Cr.Cir.State, +ws: List<&2, Nat>) -> {R.Same(st, st, ws) == True{} : Bool}:
  sp.same_mk(st, st, ws, sp.regs_kept_refl(Lg.St.regs(st), ws, 0n), {==}, {==}, {==}, {==}, {==}, {==})

def sp.same_set(st: Cr.Cir.State, +r: Nat, +v: U32, +ws: List<&2, Nat>,
  +hw: {K.Has(ws, r) == True{} : Bool}) -> {R.Same(st, Lg.St.set(st, r, v), ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cl, fr, nx, fi, im, pg, lm, in0, ou, on}
      sp.same_mk(s0, Lg.St.set(s0, r, v), ws, sp.regs_kept_set(regs, r, v, ws, 0n, hw), {==}, {==}, {==}, {==}, {==}, {==})

def sp.reg_eq_get(st: Cr.Cir.State, +r: Nat) -> {Lg.Reg(st, r) == List.get(&2, U32, Lg.St.regs(st), r) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def sp.same_reg(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>, +r: Nat,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}, +hw: {K.Has(ws, r) == False{} : Bool}) ->
  {Lg.Reg(st2, r) == Lg.Reg(st, r) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, r), List.get(&2, U32, Lg.St.regs(st2), r), Lg.Reg(st, r),
    sp.reg_eq_get(st2, r),
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(st2), r), List.get(&2, U32, Lg.St.regs(st), r), Lg.Reg(st, r),
      sp.regs_kept_get(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n, r, sp.same_kept(st, st2, ws, hs), hw),
      Equal.sym(Maybe<&2, U32>, Lg.Reg(st, r), List.get(&2, U32, Lg.St.regs(st), r), sp.reg_eq_get(st, r))))

def sp.same_nregs(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}) -> {Lg.St.nregs(st2) == Lg.St.nregs(st) : Nat}:
  sp.regs_kept_len(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n, sp.same_kept(st, st2, ws, hs))

def sp.same_limit(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}) -> {Lg.St.limit(st2) == Lg.St.limit(st) : U32}:
  +a5 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), hs)
  +a4 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)), a5)
  +a3 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), a4)
  +a2 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st)), a3)
  +a1 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), a2)
  sp.u32_cmp_eq(Lg.St.limit(st2), Lg.St.limit(st),
    sp.and_r(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)), a1))

def sp.same_input(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}) -> {Lg.St.input(st2) == Lg.St.input(st) : List<&2, Word(8n)>}:
  +a5 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), hs)
  +a4 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)), a5)
  +a3 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), a4)
  +a2 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st)), a3)
  sp.name_eq_ok(Lg.St.input(st2), Lg.St.input(st),
    sp.and_r(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)),
      Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), a2))

def sp.same_first(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}) -> {Lg.St.first(st2) == Lg.St.first(st) : U32}:
  +a5 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), hs)
  +a4 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)), a5)
  +a3 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), a4)
  sp.u32_cmp_eq(Lg.St.first(st2), Lg.St.first(st),
    sp.and_r(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
      Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st)), a3))

def sp.same_image(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}) -> {Lg.St.image(st2) == Lg.St.image(st) : U32}:
  +a5 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), hs)
  +a4 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)), a5)
  sp.u32_cmp_eq(Lg.St.image(st2), Lg.St.image(st),
    sp.and_r(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
      Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)),
      U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), a4))

def sp.same_outn(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}) -> {Lg.St.outn(st2) == Lg.St.outn(st) : U32}:
  +a5 = sp.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), hs)
  sp.u32_cmp_eq(Lg.St.outn(st2), Lg.St.outn(st),
    sp.and_r(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
      Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
      U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)), a5))

def sp.same_out(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}) -> {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>}:
  sp.name_eq_ok(Lg.St.out(st2), Lg.St.out(st),
    sp.and_r(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
      Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
      U32.is_eq(Lg.St.image(st2), Lg.St.image(st)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
      Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), hs))

def sp.same_trans(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +st3: Cr.Cir.State,
  +w1: List<&2, Nat>, +w2: List<&2, Nat>, +w3: List<&2, Nat>,
  +hs1: {sp.has_sub(w1, w3) == True{} : Bool}, +hs2: {sp.has_sub(w2, w3) == True{} : Bool},
  +h1: {R.Same(st1, st2, w1) == True{} : Bool}, +h2: {R.Same(st2, st3, w2) == True{} : Bool}) ->
  {R.Same(st1, st3, w3) == True{} : Bool}:
  sp.same_mk(st1, st3, w3,
    sp.regs_kept_trans(Lg.St.regs(st1), Lg.St.regs(st2), Lg.St.regs(st3), w1, w2, w3, 0n, hs1, hs2,
      sp.same_kept(st1, st2, w1, h1), sp.same_kept(st2, st3, w2, h2)),
    Equal.trans(U32, Lg.St.limit(st3), Lg.St.limit(st2), Lg.St.limit(st1), sp.same_limit(st2, st3, w2, h2), sp.same_limit(st1, st2, w1, h1)),
    Equal.trans(List<&2, Word(8n)>, Lg.St.input(st3), Lg.St.input(st2), Lg.St.input(st1), sp.same_input(st2, st3, w2, h2), sp.same_input(st1, st2, w1, h1)),
    Equal.trans(U32, Lg.St.first(st3), Lg.St.first(st2), Lg.St.first(st1), sp.same_first(st2, st3, w2, h2), sp.same_first(st1, st2, w1, h1)),
    Equal.trans(U32, Lg.St.image(st3), Lg.St.image(st2), Lg.St.image(st1), sp.same_image(st2, st3, w2, h2), sp.same_image(st1, st2, w1, h1)),
    Equal.trans(U32, Lg.St.outn(st3), Lg.St.outn(st2), Lg.St.outn(st1), sp.same_outn(st2, st3, w2, h2), sp.same_outn(st1, st2, w1, h1)),
    Equal.trans(List<&2, Word(8n)>, Lg.St.out(st3), Lg.St.out(st2), Lg.St.out(st1), sp.same_out(st2, st3, w2, h2), sp.same_out(st1, st2, w1, h1)))

# Unpacking Hp.H components (left-associative &&)
def sp.h_room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Room(x, st, L) == True{} : Bool}:
  +a5 = sp.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), hh)
  +a4 = sp.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), a5)
  +a3 = sp.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), a4)
  +a2 = sp.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), a3)
  +a1 = sp.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), a2)
  sp.and_l(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), a1)

def sp.h_rts(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Rts(rs, x, st) == True{} : Bool}:
  +a5 = sp.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), hh)
  +a4 = sp.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), a5)
  +a3 = sp.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), a4)
  sp.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), a3)

def sp.h_cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool}:
  sp.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), hh)

def sp.room_fix(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hr: {Hp.Room(x, st, L) == True{} : Bool}) -> {Hp.Fix(x, st) == True{} : Bool}:
  sp.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hr)

def sp.fix_nregs(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}:
  +f8 = sp.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)
  +f7 = sp.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), f8)
  +f6 = sp.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), f7)
  sp.nat_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(),
    sp.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
      U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456),
      Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), f6))

def sp.fix_img(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool}:
  +f8 = sp.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)
  +f7 = sp.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), f8)
  +f6 = sp.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), f7)
  +f5 = sp.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), f6)
  +f4 = sp.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 268435456), f5)
  +f3 = sp.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), f4)
  +f2 = sp.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), f3)
  +f1 = sp.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), f2)
  sp.and_l(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), f1)

# =============================================================================
# Section 1: Helper-Frame Lift (in_func = True, arbitrary local register file)
# =============================================================================

# Pair the VM caller's register file crg (holding sp) with a helper frame's heap
def HSt(+crg: List<&2, U32>, st: Cr.Cir.State) -> Cr.Cir.State:
  match st:
    case Cr.Cir.State{_, cells, free, next, first, image, pages, limit, input, out, outn}:
      Cr.Cir.State{crg, cells, free, next, first, image, pages, limit, input, out, outn}

def sp.hst_regs(+crg: List<&2, U32>, st: Cr.Cir.State) -> {Lg.St.regs(HSt(crg, st)) == crg : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# Heap invariant on a helper frame's state st, viewed with VM caller regs crg
def FHeap(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>) -> Bool:
  Hp.H(x, HSt(crg, st), L, rs, fs, chs)

def sp.hst_set(+crg: List<&2, U32>, st: Cr.Cir.State, +r: Nat, +v: U32) ->
  {HSt(crg, Lg.St.set(st, r, v)) == HSt(crg, st) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def sp.hst_lim(+crg: List<&2, U32>, st: Cr.Cir.State) -> {Lg.Lim(HSt(crg, st)) == Lg.Lim(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def sp.hst_cells(+crg: List<&2, U32>, st: Cr.Cir.State) -> {Lg.St.cells(HSt(crg, st)) == Lg.St.cells(st) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def sp.hst_next(+crg: List<&2, U32>, st: Cr.Cir.State) -> {Lg.St.next(HSt(crg, st)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def sp.hst_is_cell(+crg: List<&2, U32>, st: Cr.Cir.State, +c: U32) ->
  {Lg.St.is_cell(HSt(crg, st), c) == Lg.St.is_cell(st, c) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def sp.hst_free(+crg: List<&2, U32>, st: Cr.Cir.State) -> {Lg.St.free(HSt(crg, st)) == Lg.St.free(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def sp.hst_make_eq(z: Bool, +crg: List<&2, U32>, st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell,
  +hlen: {List.length(&2, U32, crg) == Mc.Mach.regs() : Nat}) ->
  {HSt(crg, R.Make.st.of(z, st, r, v)) ==
    Lg.St.set(R.Make.st.of(z, HSt(crg, st), Mc.R.n(), v), Mc.R.n(), Lg.St.reg(HSt(crg, st), Mc.R.n())) : Cr.Cir.State}:
  match z st:
    case True{} Cr.Cir.State{_, cells, free, +next, fi, im, pg, lim, inp, ou, on}:
      +hl : {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, U32, crg), Mc.Mach.regs(), hlen) : {Nat.is_lt(Mc.R.n(), _) == True{} : Bool}; {==})
      +er = sp.list_set_set_get(crg, Mc.R.n(), next, hl)
      Equal.sym(Cr.Cir.State,
        Cr.Cir.State{List.set(&2, U32, List.set(&2, U32, crg, Mc.R.n(), next), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)),
          Cr.Cir.Cells.set(cells, next, v), 0, U32.inc(next), fi, im, R.Alloc.pages(Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}), lim, inp, ou, on},
        Cr.Cir.State{crg, Cr.Cir.Cells.set(cells, next, v), 0, U32.inc(next), fi, im,
          R.Alloc.pages(Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}), lim, inp, ou, on},
        Equal.cong(List<&2, U32>, Cr.Cir.State,
          rs => Cr.Cir.State{rs, Cr.Cir.Cells.set(cells, next, v), 0, U32.inc(next), fi, im,
            R.Alloc.pages(Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}), lim, inp, ou, on},
          List.set(&2, U32, List.set(&2, U32, crg, Mc.R.n(), next), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)),
          crg, er))
    case False{} Cr.Cir.State{_, +cells, +free, next, fi, im, pg, lim, inp, ou, on}:
      +hl : {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, U32, crg), Mc.Mach.regs(), hlen) : {Nat.is_lt(Mc.R.n(), _) == True{} : Bool}; {==})
      +er = sp.list_set_set_get(crg, Mc.R.n(), free, hl)
      +nf = Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cells, free))
      Equal.sym(Cr.Cir.State,
        Cr.Cir.State{List.set(&2, U32, List.set(&2, U32, crg, Mc.R.n(), free), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)),
          Cr.Cir.Cells.set(cells, free, v), nf, next, fi, im, pg, lim, inp, ou, on},
        Cr.Cir.State{crg, Cr.Cir.Cells.set(cells, free, v), nf, next, fi, im, pg, lim, inp, ou, on},
        Equal.cong(List<&2, U32>, Cr.Cir.State,
          rs => Cr.Cir.State{rs, Cr.Cir.Cells.set(cells, free, v), nf, next, fi, im, pg, lim, inp, ou, on},
          List.set(&2, U32, List.set(&2, U32, crg, Mc.R.n(), free), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)),
          crg, er))

def sp.hst_make(+crg: List<&2, U32>, +st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell,
  +hlen: {List.length(&2, U32, crg) == Mc.Mach.regs() : Nat}) ->
  {HSt(crg, R.Make.st(st, r, v)) ==
    Lg.St.set(R.Make.st(HSt(crg, st), Mc.R.n(), v), Mc.R.n(), Lg.St.reg(HSt(crg, st), Mc.R.n())) : Cr.Cir.State}:
  %Equal.sym(U32, Lg.St.free(HSt(crg, st)), Lg.St.free(st), sp.hst_free(crg, st)) :
    {HSt(crg, R.Make.st(st, r, v)) ==
      Lg.St.set(R.Make.st.of(U32.is_zero(_), HSt(crg, st), Mc.R.n(), v), Mc.R.n(), Lg.St.reg(HSt(crg, st), Mc.R.n())) : Cr.Cir.State}
  sp.hst_make_eq(U32.is_zero(Lg.St.free(st)), crg, st, r, v, hlen)

def sp.alloc_cell_hst(+crg: List<&2, U32>, st: Cr.Cir.State) ->
  {R.Alloc.cell(HSt(crg, st)) == R.Alloc.cell(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def sp.make_same(z: Bool, st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +ws: List<&2, Nat>,
  +hw: {K.Has(ws, r) == True{} : Bool}) -> {R.Same(st, R.Make.st.of(z, st, r, v), ws) == True{} : Bool}:
  match z st:
    case True{} Cr.Cir.State{+regs, +cl, +fr, +next, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cl, fr, next, fi, im, pg, lm, in0, ou, on}
      sp.same_mk(s0, R.Make.st.of(True{}, s0, r, v), ws, sp.regs_kept_set(regs, r, next, ws, 0n, hw), {==}, {==}, {==}, {==}, {==}, {==})
    case False{} Cr.Cir.State{+regs, +cl, +free, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cl, free, nx, fi, im, pg, lm, in0, ou, on}
      sp.same_mk(s0, R.Make.st.of(False{}, s0, r, v), ws, sp.regs_kept_set(regs, r, free, ws, 0n, hw), {==}, {==}, {==}, {==}, {==}, {==})

# Pure expression evaluation helpers for in_func = True
def sp.eval_get(st: Cr.Cir.State, +r: Nat, +v: U32, +h: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.g(r), st) == Some{v} : Maybe<&2, U32>}:
  h

def sp.eval_op(+o: Cr.Cir.Op, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32, +vb: U32,
  +ha: {Cr.Cir.eval.in(True{}, a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval.in(True{}, b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Cr.Cir.Expr.op{o, a, b}, st) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, a, st), Some{va}, ha) :
    {Cr.Cir.eval.op(o, _, Cr.Cir.eval.in(True{}, b, st)) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, b, st), Some{vb}, hb) :
    {Cr.Cir.eval.op(o, Some{va}, _) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}
  {==}

def sp.eval_eqz(+a: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32,
  +ha: {Cr.Cir.eval.in(True{}, a, st) == Some{va} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Cr.Cir.Expr.eqz{a}, st) == Some{Bool.to_u32(U32.is_zero(va))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, a, st), Some{va}, ha) :
    {Cr.Cir.eval.eqz(_) == Some{Bool.to_u32(U32.is_zero(va))} : Maybe<&2, U32>}
  {==}

def sp.eval_field(+k: Nat, +c: Cr.Cir.Expr, st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval.in(True{}, c, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Cr.Cir.Expr.field{k, c}, st) == Some{Hp.Fd(k, Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, c, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}), Some{i}, hc) :
        {Cr.Cir.eval.field(k, _, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{Hp.Fd(k, cells, i)} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(i, image, first, next), True{}, hi) :
        {Cr.Cir.eval.field.if(_, k, cells, i) == Some{Hp.Fd(k, cells, i)} : Maybe<&2, U32>}
      {==}

# Basic Tot.go rules for in_func = True
# -------------------------------------

def tot.nop.fn(+funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State, +b: Nat) ->
  Lg.Tot.go(funcs, True{}, Mc.M.nop(), st, b, st2 => {st2 == st : Cr.Cir.State}, Lg.No):
  (0n, {==})

def tot.set.fn(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat, +v: U32,
  +he: {Cr.Cir.eval.in(True{}, e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.set{r, e}, st, b, st2 => {st2 == Lg.St.set(st, r, v) : Cr.Cir.State}, Lg.No):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      (0n,
        %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, e, s0), Some{v}, he) :
          Lg.Ok(Cr.Cir.exec.set(r, _, s0), Lg.Lim(s0), b, st2 => {st2 == Lg.St.set(s0, r, v) : Cr.Cir.State}, Lg.No)
        %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hr) :
          Lg.Ok(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, v), s0), Lg.Lim(s0), b, st2 => {st2 == Lg.St.set(s0, r, v) : Cr.Cir.State}, Lg.No)
        {==})

def tot.when.fn(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +body: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval.in(True{}, c, st) == Some{v} : Maybe<&2, U32>},
  ht: {U32.is_zero(v) == False{} : Bool} -> Lg.Tot.go(funcs, True{}, body, st, b, Q, Lg.No),
  hf: {U32.is_zero(v) == True{} : Bool} -> Q(st)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.when(c, body), st, b, Q, Lg.No):
  Lg.tot.if.go(funcs, True{}, c, body, Mc.M.nop(), st, b, Q, Lg.No, v, he,
    K.bool.case(U32.is_zero(v), Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, U32.is_zero(v), Mc.M.nop(), body), st, b, Q, Lg.No),
      +hz =>
        %Equal.sym(Bool, U32.is_zero(v), True{}, hz) : Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, _, Mc.M.nop(), body), st, b, Q, Lg.No)
        (0n, hf(hz)),
      +hnz =>
        %Equal.sym(Bool, U32.is_zero(v), False{}, hnz) : Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, _, Mc.M.nop(), body), st, b, Q, Lg.No)
        ht(hnz)))

# Lift R.make.spec to helper frame (in_func = True, arbitrary nregs)
# ------------------------------------------------------------------

def sp.take_transfer.bump(mp: Maybe<&2, U32>, +r: Nat, +c: Cr.Cir.Cell, +nx: U32, +st: Cr.Cir.State, +crg: List<&2, U32>, +b: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hrn: {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool},
  +hfr: {Lg.St.free(st) == 0 : U32},
  +hnx: {Lg.St.next(st) == nx : U32},
  +emp: {Cr.Cir.room(U32.add(Cr.Cir.at(nx), 15), Lg.St.pages(st), Lg.St.limit(st)) == mp : Maybe<&2, U32>},
  ok: Lg.Ok(Cr.Cir.exec.bump.of(Mc.R.n(), c, nx, HSt(crg, st), mp), Lg.Lim(HSt(crg, st)), b,
    st2 => {st2 == R.Make.st(HSt(crg, st), Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.bump.of(r, c, nx, st, mp), Lg.Lim(st), b,
    st2 => {st2 == R.Make.st(st, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No):
  match mp st:
    case None{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      ok
    case Some{+p2} Cr.Cir.State{+regs, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +sv : Cr.Cir.State = Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}
      ok1 : Lg.Ok(Cr.Cir.exec.set.of(Some{List.set(&2, U32, crg, Mc.R.n(), nx)},
          Cr.Cir.State{crg, Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im, p2, lim, inp, ou, on}),
          Lg.Lim(sv), b,
          st2 => {st2 == R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No) =
        (%hrn : Lg.Ok(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, crg, Mc.R.n(), nx),
            Cr.Cir.State{crg, Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im, p2, lim, inp, ou, on}),
            Lg.Lim(sv), b,
            st2 => {st2 == R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No); ok)
      +hle = sp.snd({Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), nx), Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im, p2, lim, inp, ou, on} == R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State},
        {U32.is_le(U32.inc(nx), 268435456) == True{} : Bool}, ok1)
      %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hr) :
        Lg.Ok(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, nx),
          Cr.Cir.State{regs, Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im, p2, lim, inp, ou, on}),
          Lg.Lim(s0), b,
          st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
      +er : {Cr.Cir.State{List.set(&2, U32, regs, r, nx), Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im, p2, lim, inp, ou, on} ==
          R.Make.st(s0, r, c) : Cr.Cir.State} =
        %Equal.sym(U32, free, 0, hfr) :
          {Cr.Cir.State{List.set(&2, U32, regs, r, nx), Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im, p2, lim, inp, ou, on} ==
            R.Make.st.of(U32.is_zero(_), s0, r, c) : Cr.Cir.State}
        %Equal.sym(U32, next, nx, hnx) :
          {Cr.Cir.State{List.set(&2, U32, regs, r, nx), Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im, p2, lim, inp, ou, on} ==
            Cr.Cir.State{List.set(&2, U32, regs, r, _), Cr.Cir.Cells.set(cells, _, c), 0, U32.inc(_), fi, im,
              R.Alloc.or(Cr.Cir.room(U32.add(Cr.Cir.at(_), 15), pg, lim), pg), lim, inp, ou, on} : Cr.Cir.State}
        %Equal.sym(Maybe<&2, U32>, Cr.Cir.room(U32.add(Cr.Cir.at(nx), 15), pg, lim), Some{p2}, emp) :
          {Cr.Cir.State{List.set(&2, U32, regs, r, nx), Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im, p2, lim, inp, ou, on} ==
            Cr.Cir.State{List.set(&2, U32, regs, r, nx), Cr.Cir.Cells.set(cells, nx, c), 0, U32.inc(nx), fi, im,
              R.Alloc.or(_, pg), lim, inp, ou, on} : Cr.Cir.State}
        {==}
      (er, hle)

def sp.exec_nop_eq(f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(f, funcs, in_func, Mc.M.nop(), st) == Cr.Cir.Out.next{st} : Cr.Cir.Out}:
  match f:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sp.exec_make_eq(f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +r: Nat,
  +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, st) ==
    Cr.Cir.exec.make(r, Cr.Cir.eval.in(in_func, f0, st), Cr.Cir.eval.in(in_func, f1, st),
      Cr.Cir.eval.in(in_func, f2, st), Cr.Cir.eval.in(in_func, f3, st), st) : Cr.Cir.Out}:
  match f:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sp.exec_if_eq(f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr,
  +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.if{c, t, e}, st) ==
    Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
      _ => Cr.Cir.exec.go(f, funcs, in_func, t, st),
      _ => Cr.Cir.exec.go(f, funcs, in_func, e, st))) : Cr.Cir.Out}:
  match f:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sp.exec_store_eq(f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +k: Nat,
  +c: Cr.Cir.Expr, +v: Cr.Cir.Expr, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.store{k, c, v}, st) ==
    Cr.Cir.exec.store(k, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), st) : Cr.Cir.Out}:
  match f:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sp.take_transfer.lt(lt: Bool, +r: Nat, +c: Cr.Cir.Cell, +next: U32, +pg: U32, +lim: U32,
  +s0: Cr.Cir.State, +crg: List<&2, U32>, +b: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(s0)) == True{} : Bool},
  +hrn: {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool},
  +hfr: {Lg.St.free(s0) == 0 : U32},
  +hnx: {Lg.St.next(s0) == next : U32},
  +hpg: {Lg.St.pages(s0) == pg : U32},
  +hlm: {Lg.St.limit(s0) == lim : U32},
  ok1: Lg.Ok(Cr.Cir.exec.bump.if(lt, Mc.R.n(), c, next, pg, lim, HSt(crg, s0)), Lg.Lim(HSt(crg, s0)), b,
    st2 => {st2 == R.Make.st(HSt(crg, s0), Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.bump.if(lt, r, c, next, pg, lim, s0), Lg.Lim(s0), b,
    st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No):
  match lt:
    case True{}:
      sp.take_transfer.bump(Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), pg, lim), r, c, next, s0, crg, b,
        hr, hrn, hfr, hnx,
        (%Equal.sym(U32, Lg.St.pages(s0), pg, hpg) : {Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), _, Lg.St.limit(s0)) == Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), pg, lim) : Maybe<&2, U32>};
          %Equal.sym(U32, Lg.St.limit(s0), lim, hlm) : {Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), pg, _) == Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), pg, lim) : Maybe<&2, U32>}; {==}),
        ok1)
    case False{}:
      %sp.hst_lim(crg, s0) : {Nat.is_lt(_, b) == True{} : Bool}
      ok1

def sp.take_transfer.b1(b1: Bool, +r: Nat, +c: Cr.Cir.Cell, +free: U32, +next: U32, +pg: U32, +lim: U32,
  +s0: Cr.Cir.State, +crg: List<&2, U32>, +b: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(s0)) == True{} : Bool},
  +hrn: {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool},
  +hfr: {Lg.St.free(s0) == 0 : U32},
  +hnx: {Lg.St.next(s0) == next : U32},
  +hpg: {Lg.St.pages(s0) == pg : U32},
  +hlm: {Lg.St.limit(s0) == lim : U32},
  ok: Lg.Ok(Cr.Cir.exec.bump(b1, Mc.R.n(), c, HSt(crg, s0)), Lg.Lim(HSt(crg, s0)), b,
    st2 => {st2 == R.Make.st(HSt(crg, s0), Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.bump(b1, r, c, s0), Lg.Lim(s0), b,
    st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No):
  match b1:
    case False{}:
      Empty.absurd(Lg.Ok(Cr.Cir.exec.bump(False{}, r, c, s0), Lg.Lim(s0), b,
        st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No), ok)
    case True{}:
      match s0 hfr hnx hpg hlm hr ok:
        case Cr.Cir.State{+regs, +cells, +fr0, +nx0, +fi, +im, +pg0, +lm0, +inp, +ou, +on} hfr hnx hpg hlm hr ok:
          +st0 : Cr.Cir.State = Cr.Cir.State{regs, cells, fr0, nx0, fi, im, pg0, lm0, inp, ou, on}
          sp.take_transfer.lt(U32.is_lt(nx0, 268435456), r, c, nx0, pg0, lm0, st0, crg, b, hr, hrn, hfr, {==}, {==}, {==}, ok)

def sp.take_transfer.pop(ic: Bool, +r: Nat, +c: Cr.Cir.Cell,
  +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32, +fi: U32, +im: U32,
  +pg: U32, +lim: U32, +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +crg: List<&2, U32>, +b: Nat,
  +hr: {Nat.is_lt(r, List.length(&2, U32, regs)) == True{} : Bool},
  +hrn: {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool},
  +ez: {U32.is_zero(free) == False{} : Bool},
  ok: Lg.Ok(Cr.Cir.exec.pop.if(ic, Mc.R.n(), Some{c}, free,
    Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}),
    Lg.Lim(Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}), b,
    st2 => {st2 == R.Make.st(Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}, Mc.R.n(), c) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.pop.if(ic, r, Some{c}, free,
    Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}),
    Lg.Lim(Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}), b,
    st2 => {st2 == R.Make.st(Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}, r, c) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No):
  match ic:
    case False{}:
      Empty.absurd(Lg.Ok(Cr.Cir.exec.pop.if(False{}, r, Some{c}, free,
        Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}),
        Lg.Lim(Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}), b,
        st2 => {st2 == R.Make.st(Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}, r, c) : Cr.Cir.State} &
          {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No), ok)
    case True{}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +sv : Cr.Cir.State = Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +nf = Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cells, free))
      ok2 : {Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), free), Cr.Cir.Cells.set(cells, free, c), nf, next, fi, im, pg, lim, inp, ou, on} ==
          R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(next, 268435456) == True{} : Bool} =
        (%hrn : Lg.Ok(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, crg, Mc.R.n(), free),
          Cr.Cir.State{crg, Cr.Cir.Cells.set(cells, free, c), nf, next, fi, im, pg, lim, inp, ou, on}),
          Lg.Lim(sv), b,
          st2 => {st2 == R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No); ok)
      +hle = sp.snd({Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), free), Cr.Cir.Cells.set(cells, free, c), nf, next, fi, im, pg, lim, inp, ou, on} == R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State},
        {U32.is_le(next, 268435456) == True{} : Bool}, ok2)
      %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hr) :
        Lg.Ok(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, free),
          Cr.Cir.State{regs, Cr.Cir.Cells.set(cells, free, c), nf, next, fi, im, pg, lim, inp, ou, on}),
          Lg.Lim(s0), b,
          st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
      +er : {Cr.Cir.State{List.set(&2, U32, regs, r, free), Cr.Cir.Cells.set(cells, free, c), nf, next, fi, im, pg, lim, inp, ou, on} ==
          R.Make.st(s0, r, c) : Cr.Cir.State} =
        %Equal.sym(Bool, U32.is_zero(free), False{}, ez) :
          {Cr.Cir.State{List.set(&2, U32, regs, r, free), Cr.Cir.Cells.set(cells, free, c), nf, next, fi, im, pg, lim, inp, ou, on} ==
            R.Make.st.of(_, s0, r, c) : Cr.Cir.State}
        {==}
      (er, hle)

def sp.take_transfer.z(z: Bool, +r: Nat, +c: Cr.Cir.Cell, +st: Cr.Cir.State, +crg: List<&2, U32>, +b: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hrn: {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool},
  +ez: {U32.is_zero(Lg.St.free(st)) == z : Bool},
  ok: Lg.Ok(Cr.Cir.exec.take(z, Mc.R.n(), c, Some{c}, HSt(crg, st)), Lg.Lim(HSt(crg, st)), b,
    st2 => {st2 == R.Make.st(HSt(crg, st), Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.take(z, r, c, Some{c}, st), Lg.Lim(st), b,
    st2 => {st2 == R.Make.st(st, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No):
  match z st:
    case True{} Cr.Cir.State{+regs, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +sv : Cr.Cir.State = Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +b1 = Bool.and(U32.is_zero(on), Bool.not(U32.is_zero(next)))
      sp.take_transfer.b1(b1, r, c, free, next, pg, lim, s0, crg, b, hr, hrn, sp.u32_cmp_eq(free, 0, ez), {==}, {==}, {==}, ok)
    case False{} Cr.Cir.State{+regs, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +sv : Cr.Cir.State = Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +ic = Cr.Cir.is_cell(free, im, fi, next)
      sp.take_transfer.pop(ic, r, c, regs, cells, free, next, fi, im, pg, lim, inp, ou, on, crg, b, hr, hrn, ez, ok)

def tot.make.fn(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +L: List<&2, U32>,
  +r: Nat, +h: Cr.Cir.Expr, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +hv: U32, +av: U32, +bv: U32,
  +hs: {Hp.Room(x, HSt(crg, st), L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hh: {Cr.Cir.eval.in(True{}, h, st) == Some{hv} : Maybe<&2, U32>},
  +ha: {Cr.Cir.eval.in(True{}, a, st) == Some{av} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval.in(True{}, b, st) == Some{bv} : Maybe<&2, U32>}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.make(r, h, a, b), st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    st2 => {st2 == R.Make.st(st, r, Cr.Cir.Cell{hv, 1, av, bv}) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +sv : Cr.Cir.State = Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +hlen = sp.fix_nregs(x, sv, sp.room_fix(x, sv, L, hs))
      +hrn : {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, U32, crg), Mc.Mach.regs(), hlen) : {Nat.is_lt(Mc.R.n(), _) == True{} : Bool}; {==})
      t = R.make.spec(funcs, x, sv, L, Mc.R.n(), Mc.M.c(hv), Mc.M.c(av), Mc.M.c(bv), hv, av, bv, hs, {==}, {==})
      +c : Cr.Cir.Cell = Cr.Cir.Cell{hv, 1, av, bv}
      sp.elim(Nat,
        f => Lg.Ok(Cr.Cir.exec.go(f, funcs, False{}, Mc.M.make(Mc.R.n(), Mc.M.c(hv), Mc.M.c(av), Mc.M.c(bv)), sv), Lg.Lim(sv),
          I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
          st2 => {st2 == R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No),
        Lg.Tot.go(funcs, True{}, Mc.M.make(r, h, a, b), s0, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
          st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No),
        t, f => ok =>
          ok_t : Lg.Ok(Cr.Cir.exec.take(U32.is_zero(free), Mc.R.n(), c, Some{c}, sv), Lg.Lim(sv),
              I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
              st2 => {st2 == R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No) =
            (%sp.exec_make_eq(f, funcs, False{}, Mc.R.n(), Mc.M.c(hv), Mc.M.c(1), Mc.M.c(av), Mc.M.c(bv), sv) :
              Lg.Ok(_, Lg.Lim(sv), I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
                st2 => {st2 == R.Make.st(sv, Mc.R.n(), c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No); ok)
          (0n,
            %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, h, s0), Some{hv}, hh) :
              Lg.Ok(Cr.Cir.exec.make(r, _, Cr.Cir.eval.in(True{}, Mc.M.c(1), s0), Cr.Cir.eval.in(True{}, a, s0), Cr.Cir.eval.in(True{}, b, s0), s0),
                Lg.Lim(s0), I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
                st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
            %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, a, s0), Some{av}, ha) :
              Lg.Ok(Cr.Cir.exec.make(r, Some{hv}, Some{1}, _, Cr.Cir.eval.in(True{}, b, s0), s0),
                Lg.Lim(s0), I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
                st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
            %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, b, s0), Some{bv}, hb) :
              Lg.Ok(Cr.Cir.exec.make(r, Some{hv}, Some{1}, Some{av}, _, s0),
                Lg.Lim(s0), I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
                st2 => {st2 == R.Make.st(s0, r, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)
            sp.take_transfer.z(U32.is_zero(free), r, c, s0, crg, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
              hr, hrn, {==}, ok_t)))

# Lift R.h.node and Hp.h.static_root to FHeap
# -------------------------------------------

def h.node.fn(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +v: Cr.Cir.Cell, +ps: List<&2, Hp.Rt>, +t: Bk.Term,
  +hs: {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, ps, rs), fs, chs) == True{} : Bool},
  +hn: {U32.is_le(Lg.St.next(R.Make.st(st, r, v)), 268435456) == True{} : Bool},
  +hc: {U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v), R.Alloc.cell(st)) &&
    R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), ps, t) == True{} : Bool}) ->
  {FHeap(x, crg, R.Make.st(st, r, v), Con{R.Alloc.cell(st), L}, Con{Hp.Rt{R.Alloc.cell(st), 0n, t}, rs}, fs, chs) == True{} : Bool}:
  +sv = HSt(crg, st)
  +hlen0 = sp.fix_nregs(x, sv, sp.room_fix(x, sv, L, sp.h_room(x, sv, L, List.append(&2, Hp.Rt, ps, rs), fs, chs, hs)))
  +hlen : {List.length(&2, U32, crg) == Mc.Mach.regs() : Nat} =
    (%sp.hst_regs(crg, st) : {List.length(&2, U32, _) == Mc.Mach.regs() : Nat}; hlen0)
  +em = sp.hst_make(crg, st, r, v, hlen)
  +eac = sp.alloc_cell_hst(crg, st)
  +sv2 = R.Make.st(sv, Mc.R.n(), v)
  +e1 = sp.hst_next(crg, R.Make.st(st, r, v))
  +e2 = Equal.trans(U32, Lg.St.next(HSt(crg, R.Make.st(st, r, v))),
      Lg.St.next(Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n()))), Lg.St.next(sv2),
      Equal.cong(Cr.Cir.State, U32, s => Lg.St.next(s), HSt(crg, R.Make.st(st, r, v)),
        Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n())), em),
      Lg.next.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n())))
  +enx : {U32.is_le(Lg.St.next(sv2), 268435456) == True{} : Bool} =
    (%Equal.trans(U32, Lg.St.next(R.Make.st(st, r, v)), Lg.St.next(HSt(crg, R.Make.st(st, r, v))), Lg.St.next(sv2),
      Equal.sym(U32, Lg.St.next(HSt(crg, R.Make.st(st, r, v))), Lg.St.next(R.Make.st(st, r, v)), e1), e2) :
      {U32.is_le(_, 268435456) == True{} : Bool}; hn)
  +hc1 = sp.and_l(U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) && Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v), R.Alloc.cell(st)),
    R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), ps, t), hc)
  +hno0 = sp.and_r(U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) && Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v), R.Alloc.cell(st)),
    R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), ps, t), hc)
  +hno1 : {R.Node.ok(x, Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n())), R.Alloc.cell(st), ps, t) == True{} : Bool} =
    (%em : {R.Node.ok(x, _, R.Alloc.cell(st), ps, t) == True{} : Bool}; hno0)
  +hno2 : {R.Node.ok(x, sv2, R.Alloc.cell(st), ps, t) == True{} : Bool} =
    (%sp.node_ok_set(x, sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n()), R.Alloc.cell(st), ps, t) : {_ == True{} : Bool}; hno1)
  +hc_sv : {U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) &&
      Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(sv), R.Alloc.cell(sv), v), R.Alloc.cell(sv)) &&
      R.Node.ok(x, sv2, R.Alloc.cell(sv), ps, t) == True{} : Bool} =
    %Equal.sym(U32, R.Alloc.cell(sv), R.Alloc.cell(st), eac) :
      {U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) &&
        Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(sv), _, v), _) &&
        R.Node.ok(x, sv2, _, ps, t) == True{} : Bool}
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(sv), Lg.St.cells(st), sp.hst_cells(crg, st)) :
      {U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) &&
        Hp.V.counted(Cr.Cir.Cells.set(_, R.Alloc.cell(st), v), R.Alloc.cell(st)) &&
        R.Node.ok(x, sv2, R.Alloc.cell(st), ps, t) == True{} : Bool}
    sp.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) && Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v), R.Alloc.cell(st)),
      R.Node.ok(x, sv2, R.Alloc.cell(st), ps, t), hc1, hno2)
  +h2 = R.h.node(x, sv, L, rs, fs, chs, Mc.R.n(), v, ps, t, hs, {==}, enx, hc_sv)
  +h3 = Hp.h.set(x, sv2, Con{R.Alloc.cell(sv), L}, Con{Hp.Rt{R.Alloc.cell(sv), 0n, t}, rs}, fs, chs, Mc.R.n(), Lg.St.reg(sv, Mc.R.n()), h2, {==})
  +h4 : {Hp.H(x, HSt(crg, R.Make.st(st, r, v)), Con{R.Alloc.cell(sv), L}, Con{Hp.Rt{R.Alloc.cell(sv), 0n, t}, rs}, fs, chs) == True{} : Bool} =
    (%Equal.sym(Cr.Cir.State, HSt(crg, R.Make.st(st, r, v)), Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n())), em) :
      {Hp.H(x, _, Con{R.Alloc.cell(sv), L}, Con{Hp.Rt{R.Alloc.cell(sv), 0n, t}, rs}, fs, chs) == True{} : Bool}; h3)
  (%eac : {Hp.H(x, HSt(crg, R.Make.st(st, r, v)), Con{_, L}, Con{Hp.Rt{_, 0n, t}, rs}, fs, chs) == True{} : Bool}; h4)

def h.static_root.fn(+x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {FHeap(x, crg, st, L, rs, fs, chs) == True{} : Bool},
  +hc: {Hp.V.img(x, Lg.St.cells(st), c) && Hp.V.held.at(x, HSt(crg, st), c, d, t) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, HSt(crg, st), L) == True{} : Bool}) ->
  {FHeap(x, crg, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool}:
  match st:
    case Cr.Cir.State{_, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on}:
      +sv : Cr.Cir.State = Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}
      Hp.h.static_root(x, sv, L, rs, fs, chs, c, d, t, h, hc)

# Lift R.inc.spec to helper frame (in_func = True)
# ------------------------------------------------

def sp.no_br_idem(o: Cr.Cir.Out) -> {Cr.Cir.exec.no_br(Cr.Cir.exec.no_br(o)) == Cr.Cir.exec.no_br(o) : Cr.Cir.Out}:
  match o:
    case Cr.Cir.Out.next{_}:
      {==}
    case Cr.Cir.Out.br{_, _}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

def sp.inc_step_eq(+fi: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +r: Nat, +st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>}) ->
  {Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.inc(r), st) ==
    Bool.pick(Cr.Cir.Out, U32.is_zero(c), Cr.Cir.Out.next{st},
      Cr.Cir.exec.go(fi, funcs, in_func,
        Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
          Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st)) : Cr.Cir.Out}:
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.inc(r), st),
    Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, Mc.M.ne(Mc.M.g(r), Mc.M.c(0)), st),
      _ => Cr.Cir.exec.go(fi, funcs, in_func,
        Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
          Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st),
      _ => Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.nop(), st))),
    sp.exec_if_eq(fi, funcs, in_func, Mc.M.ne(Mc.M.g(r), Mc.M.c(0)),
      Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
        Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), Mc.M.nop(), st)) :
    {_ == Bool.pick(Cr.Cir.Out, U32.is_zero(c), Cr.Cir.Out.next{st},
      Cr.Cir.exec.go(fi, funcs, in_func,
        Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
          Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st)) : Cr.Cir.Out}
  %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, r), Some{c}, hr) :
    {Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, _, Some{0}),
      _ => Cr.Cir.exec.go(fi, funcs, in_func,
        Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
          Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st),
      _ => Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.nop(), st))) ==
    Bool.pick(Cr.Cir.Out, U32.is_zero(c), Cr.Cir.Out.next{st},
      Cr.Cir.exec.go(fi, funcs, in_func,
        Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
          Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st)) : Cr.Cir.Out}
  K.bool.case(U32.is_zero(c),
    {Cr.Cir.exec.no_br(Cr.Cir.exec.if(Some{Bool.to_u32(Bool.not(U32.is_zero(c)))},
      _ => Cr.Cir.exec.go(fi, funcs, in_func,
        Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
          Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st),
      _ => Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.nop(), st))) ==
    Bool.pick(Cr.Cir.Out, U32.is_zero(c), Cr.Cir.Out.next{st},
      Cr.Cir.exec.go(fi, funcs, in_func,
        Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
          Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st)) : Cr.Cir.Out},
    +hz =>
      %Equal.sym(Bool, U32.is_zero(c), True{}, hz) :
        {Cr.Cir.exec.no_br(Cr.Cir.exec.if(Some{Bool.to_u32(Bool.not(_))},
          _ => Cr.Cir.exec.go(fi, funcs, in_func,
            Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
              Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st),
          _ => Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.nop(), st))) ==
        Bool.pick(Cr.Cir.Out, _, Cr.Cir.Out.next{st},
          Cr.Cir.exec.go(fi, funcs, in_func,
            Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
              Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st)) : Cr.Cir.Out}
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.nop(), st), Cr.Cir.Out.next{st},
        sp.exec_nop_eq(fi, funcs, in_func, st)) : {Cr.Cir.exec.no_br(_) == Cr.Cir.Out.next{st} : Cr.Cir.Out}
      {==},
    +hnz =>
      %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
        {Cr.Cir.exec.no_br(Cr.Cir.exec.if(Some{Bool.to_u32(Bool.not(_))},
          _ => Cr.Cir.exec.go(fi, funcs, in_func,
            Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
              Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st),
          _ => Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.nop(), st))) ==
        Bool.pick(Cr.Cir.Out, _, Cr.Cir.Out.next{st},
          Cr.Cir.exec.go(fi, funcs, in_func,
            Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
              Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st)) : Cr.Cir.Out}
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fi, funcs, in_func,
          Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
            Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st),
        Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st),
          _ => Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), st),
          _ => Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.nop(), st))),
        sp.exec_if_eq(fi, funcs, in_func, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
          Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), Mc.M.nop(), st)) :
        {Cr.Cir.exec.no_br(_) == _ : Cr.Cir.Out}
      +es = Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st),
        _ => Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), st),
        _ => Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.nop(), st))
      sp.no_br_idem(es))

def sp.inc_inner_eq(+fi: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +r: Nat, +st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>}, +hz: {U32.is_zero(c) == False{} : Bool}) ->
  {Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.inc(r), st) ==
    Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st),
      _ => Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), st),
      _ => Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.nop(), st))) : Cr.Cir.Out}:
  +e1 : {Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.inc(r), st) ==
      Cr.Cir.exec.go(fi, funcs, in_func,
        Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
          Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st) : Cr.Cir.Out} =
    (%hz : {Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.inc(r), st) ==
      Bool.pick(Cr.Cir.Out, _, Cr.Cir.Out.next{st},
        Cr.Cir.exec.go(fi, funcs, in_func,
          Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
            Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st)) : Cr.Cir.Out};
      sp.inc_step_eq(fi, funcs, in_func, r, st, c, hr))
  Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.inc(r), st),
    Cr.Cir.exec.go(fi, funcs, in_func,
      Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
        Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st),
    Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st),
      _ => Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), st),
      _ => Cr.Cir.exec.go(fi, funcs, in_func, Mc.M.nop(), st))),
    e1,
    sp.exec_if_eq(fi, funcs, in_func, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
      Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), Mc.M.nop(), st))

def sp.inc_post_nop(+x: Hp.Cx, +crg: List<&2, U32>,
  +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32, +fi0: U32, +im0: U32,
  +pg: U32, +lim: U32, +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +c: U32, +d: Nat, +t: Bk.Term,
  +ecrg: {List.set(&2, U32, List.set(&2, U32, crg, Mc.R.n(), c), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)) == crg : List<&2, U32>},
  +post_v: {Hp.H(x, Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on}, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) &&
    R.Kept(Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on},
           Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on}, L, []) &&
    U32.is_eq(next, next) &&
    Nat.is_le(R.Stat(Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on}),
              R.Stat(Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on})) &&
    I.ImgOK.agree(x, cells, cells) == True{} : Bool}) ->
  {FHeap(x, crg, Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on}, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) &&
    R.Kept(Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on},
           Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on}, L, []) &&
    U32.is_eq(next, next) &&
    Nat.is_le(R.Stat(Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on}),
              R.Stat(Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on})) &&
    I.ImgOK.agree(x, cells, cells) == True{} : Bool}:
  +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on}
  +sv1c : Cr.Cir.State = Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on}
  +h4 = sp.and_l(Hp.H(x, sv1c, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, sv1c, L, []) &&
    U32.is_eq(next, next) && Nat.is_le(R.Stat(sv1c), R.Stat(sv1c)), I.ImgOK.agree(x, cells, cells), post_v)
  +himg = sp.and_r(Hp.H(x, sv1c, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, sv1c, L, []) &&
    U32.is_eq(next, next) && Nat.is_le(R.Stat(sv1c), R.Stat(sv1c)), I.ImgOK.agree(x, cells, cells), post_v)
  +h3 = sp.and_l(Hp.H(x, sv1c, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, sv1c, L, []) &&
    U32.is_eq(next, next), Nat.is_le(R.Stat(sv1c), R.Stat(sv1c)), h4)
  +h2 = sp.and_l(Hp.H(x, sv1c, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, sv1c, L, []), U32.is_eq(next, next), h3)
  +hhv = sp.and_l(Hp.H(x, sv1c, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs), R.Kept(sv1c, sv1c, L, []), h2)
  +hh2 = Hp.h.set(x, sv1c, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0), hhv, {==})
  +hh_s0 : {FHeap(x, crg, s0, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool} =
    (%Equal.cong(List<&2, U32>, Cr.Cir.State,
      rs0 => Cr.Cir.State{rs0, cells, free, next, fi0, im0, pg, lim, inp, ou, on},
      List.set(&2, U32, List.set(&2, U32, crg, Mc.R.n(), c), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)),
      crg, ecrg) : {Hp.H(x, _, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool}; hh2)
  sp.and_i(FHeap(x, crg, s0, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, s0, L, []) &&
    U32.is_eq(next, next) && Nat.is_le(R.Stat(s0), R.Stat(s0)), I.ImgOK.agree(x, cells, cells),
  sp.and_i(FHeap(x, crg, s0, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, s0, L, []) &&
    U32.is_eq(next, next), Nat.is_le(R.Stat(s0), R.Stat(s0)),
  sp.and_i(FHeap(x, crg, s0, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, s0, L, []), U32.is_eq(next, next),
  sp.and_i(FHeap(x, crg, s0, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs), R.Kept(s0, s0, L, []), hh_s0,
    sp.and_i(Hp.Agree(L, cells, cells), R.Same(s0, s0, []), Hp.agree.refl(L, cells), sp.same_refl(s0, []))),
    sp.u32_eq_refl(next)), sp.nat_le_refl(R.Stat(s0))), himg)

def sp.inc_transfer.fl(zfl: Bool, +fi: Nat, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>,
  +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32, +fi0: U32, +im0: U32,
  +pg: U32, +lim: U32, +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +c: U32, +d: Nat, +t: Bk.Term,
  +hr: {Lg.Reg(Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on}, r) == Some{c} : Maybe<&2, U32>},
  +hreg1: {Lg.Reg(Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on}, Mc.R.n()) == Some{c} : Maybe<&2, U32>},
  +ezc: {U32.is_zero(c) == False{} : Bool},
  +hic: {Cr.Cir.is_cell(c, im0, fi0, next) == True{} : Bool},
  +ezfl: {U32.is_zero(U32.and(Hp.Fd(0n, cells, c), Mc.F.static())) == zfl : Bool},
  +ecrg: {List.set(&2, U32, List.set(&2, U32, crg, Mc.R.n(), c), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)) == crg : List<&2, U32>},
  oki: Lg.Ok(Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.inc(Mc.R.n()),
      Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on}),
    Lg.Lim(Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on}), 0n,
    st2 => {Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) &&
      R.Kept(Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on}, st2, L, []) &&
      U32.is_eq(Lg.St.next(st2), next) &&
      Nat.is_le(R.Stat(st2), R.Stat(Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on})) &&
      I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.inc(r), Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on}, 0n,
    st2 => {FHeap(x, crg, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) &&
      R.Kept(Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on}, st2, L, []) &&
      U32.is_eq(Lg.St.next(st2), next) &&
      Nat.is_le(R.Stat(st2), R.Stat(Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on})) &&
      I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No):
  match zfl:
    case True{}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on}
      +sv1c : Cr.Cir.State = Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on}
      +fl = U32.and(Hp.Fd(0n, cells, c), Mc.F.static())
      +fl_nz = Bool.to_u32(U32.is_ne(fl, 0))
      +econd_s : {Cr.Cir.eval.in(True{}, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), s0) == Some{Bool.to_u32(U32.is_zero(fl_nz))} : Maybe<&2, U32>} =
        sp.eval_eqz(Mc.M.flag(Mc.M.g(r), Mc.F.static()), s0, fl_nz,
          sp.eval_op(Cr.Cir.Op.ne{}, Mc.M.and(Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(Mc.F.static())), Mc.M.c(0), s0, fl, 0,
            sp.eval_op(Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(Mc.F.static()), s0, Hp.Fd(0n, cells, c), Mc.F.static(),
              sp.eval_field(0n, Mc.M.g(r), s0, c, hr, hic), {==}), {==}))
      +econd_v : {Cr.Cir.eval.in(False{}, Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.n()), Mc.F.static())), sv1c) == Some{Bool.to_u32(U32.is_zero(fl_nz))} : Maybe<&2, U32>} =
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(sv1c, Mc.R.n()), Some{c}, hreg1) :
          {Cr.Cir.eval.eqz(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.field(0n, _, sv1c), Some{Mc.F.static()}), Some{0})) == Some{Bool.to_u32(U32.is_zero(fl_nz))} : Maybe<&2, U32>}
        %Equal.sym(Bool, Cr.Cir.is_cell(c, im0, fi0, next), True{}, hic) :
          {Cr.Cir.eval.eqz(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.field.if(_, 0n, cells, c), Some{Mc.F.static()}), Some{0})) == Some{Bool.to_u32(U32.is_zero(fl_nz))} : Maybe<&2, U32>}
        {==}
      +f1 = Hp.Fd(1n, cells, c)
      +s2 = Lg.St.store(s0, 1n, c, U32.add(f1, 1))
      +sv2 = Lg.St.store(sv1c, 1n, c, U32.add(f1, 1))
      +ev_ok : {Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.inc(Mc.R.n()), sv1c) == Cr.Cir.Out.next{sv2} : Cr.Cir.Out} =
        %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.inc(Mc.R.n()), sv1c),
          Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(False{}, Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.n()), Mc.F.static())), sv1c),
            _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.st(1n, Mc.M.g(Mc.R.n()), Mc.M.add(Mc.M.f(1n, Mc.M.g(Mc.R.n())), Mc.M.c(1))), sv1c),
            _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.nop(), sv1c))),
          sp.inc_inner_eq(fi, funcs, False{}, Mc.R.n(), sv1c, c, hreg1, ezc)) :
          {_ == Cr.Cir.Out.next{sv2} : Cr.Cir.Out}
        %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(False{}, Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.n()), Mc.F.static())), sv1c),
            Some{Bool.to_u32(U32.is_zero(fl_nz))}, econd_v) :
          {Cr.Cir.exec.no_br(Cr.Cir.exec.if(_, _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.st(1n, Mc.M.g(Mc.R.n()), Mc.M.add(Mc.M.f(1n, Mc.M.g(Mc.R.n())), Mc.M.c(1))), sv1c), _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.nop(), sv1c))) == Cr.Cir.Out.next{sv2} : Cr.Cir.Out}
        %Equal.sym(Bool, U32.is_zero(fl), True{}, ezfl) :
          {Cr.Cir.exec.no_br(Cr.Cir.exec.if(Some{Bool.to_u32(U32.is_zero(Bool.to_u32(Bool.not(_))))}, _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.st(1n, Mc.M.g(Mc.R.n()), Mc.M.add(Mc.M.f(1n, Mc.M.g(Mc.R.n())), Mc.M.c(1))), sv1c), _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.nop(), sv1c))) == Cr.Cir.Out.next{sv2} : Cr.Cir.Out}
        %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.st(1n, Mc.M.g(Mc.R.n()), Mc.M.add(Mc.M.f(1n, Mc.M.g(Mc.R.n())), Mc.M.c(1))), sv1c),
          Cr.Cir.exec.store(1n, Cr.Cir.eval.in(False{}, Mc.M.g(Mc.R.n()), sv1c), Cr.Cir.eval.in(False{}, Mc.M.add(Mc.M.f(1n, Mc.M.g(Mc.R.n())), Mc.M.c(1)), sv1c), sv1c),
          sp.exec_store_eq(fi, funcs, False{}, 1n, Mc.M.g(Mc.R.n()), Mc.M.add(Mc.M.f(1n, Mc.M.g(Mc.R.n())), Mc.M.c(1)), sv1c)) :
          {Cr.Cir.exec.no_br(_) == Cr.Cir.Out.next{sv2} : Cr.Cir.Out}
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(sv1c, Mc.R.n()), Some{c}, hreg1) :
          {Cr.Cir.exec.no_br(Cr.Cir.exec.store(1n, _, Cr.Cir.eval.op(Cr.Cir.Op.add{}, Cr.Cir.eval.field(1n, _, sv1c), Some{1}), sv1c)) == Cr.Cir.Out.next{sv2} : Cr.Cir.Out}
        %Equal.sym(Bool, Cr.Cir.is_cell(c, im0, fi0, next), True{}, hic) :
          {Cr.Cir.exec.no_br(Cr.Cir.exec.store(1n, Some{c}, Cr.Cir.eval.op(Cr.Cir.Op.add{}, Cr.Cir.eval.field.if(_, 1n, cells, c), Some{1}), sv1c)) == Cr.Cir.Out.next{sv2} : Cr.Cir.Out}
        %Equal.sym(Bool, Cr.Cir.is_cell(c, im0, fi0, next), True{}, hic) :
          {Cr.Cir.exec.no_br(Cr.Cir.exec.store.if(_, 1n, c, U32.add(f1, 1), sv1c)) == Cr.Cir.Out.next{sv2} : Cr.Cir.Out}
        {==}
      +post_v : {Hp.H(x, sv2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, sv2, L, []) &&
          U32.is_eq(Lg.St.next(sv2), next) && Nat.is_le(R.Stat(sv2), R.Stat(sv1c)) &&
          I.ImgOK.agree(x, cells, Lg.St.cells(sv2)) == True{} : Bool} =
        (%ev_ok : Lg.Ok(_, Lg.Lim(sv1c), 0n,
          st2 => {Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, st2, L, []) &&
            U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(sv1c)) &&
            I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No); oki)
      +h4 = sp.and_l(Hp.H(x, sv2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, sv2, L, []) &&
        U32.is_eq(Lg.St.next(sv2), next) && Nat.is_le(R.Stat(sv2), R.Stat(sv1c)), I.ImgOK.agree(x, cells, Lg.St.cells(sv2)), post_v)
      +himg = sp.and_r(Hp.H(x, sv2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, sv2, L, []) &&
        U32.is_eq(Lg.St.next(sv2), next) && Nat.is_le(R.Stat(sv2), R.Stat(sv1c)), I.ImgOK.agree(x, cells, Lg.St.cells(sv2)), post_v)
      +h3 = sp.and_l(Hp.H(x, sv2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, sv2, L, []) &&
        U32.is_eq(Lg.St.next(sv2), next), Nat.is_le(R.Stat(sv2), R.Stat(sv1c)), h4)
      +hstat = sp.and_r(Hp.H(x, sv2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, sv2, L, []) &&
        U32.is_eq(Lg.St.next(sv2), next), Nat.is_le(R.Stat(sv2), R.Stat(sv1c)), h4)
      +h2 = sp.and_l(Hp.H(x, sv2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, sv2, L, []), U32.is_eq(Lg.St.next(sv2), next), h3)
      +hnx = sp.and_r(Hp.H(x, sv2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, sv2, L, []), U32.is_eq(Lg.St.next(sv2), next), h3)
      +hhv = sp.and_l(Hp.H(x, sv2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs), R.Kept(sv1c, sv2, L, []), h2)
      +hkv = sp.and_r(Hp.H(x, sv2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs), R.Kept(sv1c, sv2, L, []), h2)
      +hag = sp.and_l(Hp.Agree(L, cells, Lg.St.cells(sv2)), R.Same(sv1c, sv2, []), hkv)
      +hh2 = Hp.h.set(x, sv2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0), hhv, {==})
      +hh_s2 : {FHeap(x, crg, s2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool} =
        (%Equal.cong(List<&2, U32>, Cr.Cir.State,
          rs0 => Cr.Cir.State{rs0, Lg.St.cells(sv2), free, next, fi0, im0, pg, lim, inp, ou, on},
          List.set(&2, U32, List.set(&2, U32, crg, Mc.R.n(), c), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)),
          crg, ecrg) : {Hp.H(x, _, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool}; hh2)
      +post_s2 : {FHeap(x, crg, s2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, s2, L, []) &&
          U32.is_eq(Lg.St.next(s2), next) && Nat.is_le(R.Stat(s2), R.Stat(s0)) &&
          I.ImgOK.agree(x, cells, Lg.St.cells(s2)) == True{} : Bool} =
        sp.and_i(FHeap(x, crg, s2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, s2, L, []) &&
          U32.is_eq(Lg.St.next(s2), next) && Nat.is_le(R.Stat(s2), R.Stat(s0)), I.ImgOK.agree(x, cells, Lg.St.cells(s2)),
        sp.and_i(FHeap(x, crg, s2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, s2, L, []) &&
          U32.is_eq(Lg.St.next(s2), next), Nat.is_le(R.Stat(s2), R.Stat(s0)),
        sp.and_i(FHeap(x, crg, s2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, s2, L, []), U32.is_eq(Lg.St.next(s2), next),
        sp.and_i(FHeap(x, crg, s2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs), R.Kept(s0, s2, L, []), hh_s2,
          sp.and_i(Hp.Agree(L, cells, Lg.St.cells(s2)), R.Same(s0, s2, []), hag, sp.same_refl(s0, []))),
          hnx), hstat), himg)
      (0n,
        %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(0n, funcs, True{}, Mc.M.inc(r), s0),
          Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(True{}, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), s0),
            _ => Cr.Cir.exec.go(0n, funcs, True{}, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), s0),
            _ => Cr.Cir.exec.go(0n, funcs, True{}, Mc.M.nop(), s0))),
          sp.inc_inner_eq(0n, funcs, True{}, r, s0, c, hr, ezc)) :
          Lg.Ok(_, Lg.Lim(s0), 0n,
            st2 => {FHeap(x, crg, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, st2, L, []) &&
              U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s0)) &&
              I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)
        %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), s0),
            Some{Bool.to_u32(U32.is_zero(fl_nz))}, econd_s) :
          Lg.Ok(Cr.Cir.exec.no_br(Cr.Cir.exec.if(_, _ => Cr.Cir.exec.go(0n, funcs, True{}, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), s0), _ => Cr.Cir.Out.next{s0})),
            Lg.Lim(s0), 0n,
            st2 => {FHeap(x, crg, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, st2, L, []) &&
              U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s0)) &&
              I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)
        %Equal.sym(Bool, U32.is_zero(fl), True{}, ezfl) :
          Lg.Ok(Cr.Cir.exec.no_br(Cr.Cir.exec.if(Some{Bool.to_u32(U32.is_zero(Bool.to_u32(Bool.not(_))))}, _ => Cr.Cir.exec.go(0n, funcs, True{}, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), s0), _ => Cr.Cir.Out.next{s0})),
            Lg.Lim(s0), 0n,
            st2 => {FHeap(x, crg, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, st2, L, []) &&
              U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s0)) &&
              I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(s0, r), Some{c}, hr) :
          Lg.Ok(Cr.Cir.exec.no_br(Cr.Cir.exec.store(1n, _, Cr.Cir.eval.op(Cr.Cir.Op.add{}, Cr.Cir.eval.field(1n, _, s0), Some{1}), s0)),
            Lg.Lim(s0), 0n,
            st2 => {FHeap(x, crg, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, st2, L, []) &&
              U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s0)) &&
              I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)
        %Equal.sym(Bool, Cr.Cir.is_cell(c, im0, fi0, next), True{}, hic) :
          Lg.Ok(Cr.Cir.exec.no_br(Cr.Cir.exec.store(1n, Some{c}, Cr.Cir.eval.op(Cr.Cir.Op.add{}, Cr.Cir.eval.field.if(_, 1n, cells, c), Some{1}), s0)),
            Lg.Lim(s0), 0n,
            st2 => {FHeap(x, crg, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, st2, L, []) &&
              U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s0)) &&
              I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)
        %Equal.sym(Bool, Cr.Cir.is_cell(c, im0, fi0, next), True{}, hic) :
          Lg.Ok(Cr.Cir.exec.no_br(Cr.Cir.exec.store.if(_, 1n, c, U32.add(f1, 1), s0)),
            Lg.Lim(s0), 0n,
            st2 => {FHeap(x, crg, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, st2, L, []) &&
              U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s0)) &&
              I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)
        post_s2)
    case False{}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on}
      +sv1c : Cr.Cir.State = Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on}
      +fl = U32.and(Hp.Fd(0n, cells, c), Mc.F.static())
      +fl_nz = Bool.to_u32(U32.is_ne(fl, 0))
      +econd_s : {Cr.Cir.eval.in(True{}, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), s0) == Some{Bool.to_u32(U32.is_zero(fl_nz))} : Maybe<&2, U32>} =
        sp.eval_eqz(Mc.M.flag(Mc.M.g(r), Mc.F.static()), s0, fl_nz,
          sp.eval_op(Cr.Cir.Op.ne{}, Mc.M.and(Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(Mc.F.static())), Mc.M.c(0), s0, fl, 0,
            sp.eval_op(Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(Mc.F.static()), s0, Hp.Fd(0n, cells, c), Mc.F.static(),
              sp.eval_field(0n, Mc.M.g(r), s0, c, hr, hic), {==}), {==}))
      +econd_v : {Cr.Cir.eval.in(False{}, Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.n()), Mc.F.static())), sv1c) == Some{Bool.to_u32(U32.is_zero(fl_nz))} : Maybe<&2, U32>} =
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(sv1c, Mc.R.n()), Some{c}, hreg1) :
          {Cr.Cir.eval.eqz(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.field(0n, _, sv1c), Some{Mc.F.static()}), Some{0})) == Some{Bool.to_u32(U32.is_zero(fl_nz))} : Maybe<&2, U32>}
        %Equal.sym(Bool, Cr.Cir.is_cell(c, im0, fi0, next), True{}, hic) :
          {Cr.Cir.eval.eqz(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.field.if(_, 0n, cells, c), Some{Mc.F.static()}), Some{0})) == Some{Bool.to_u32(U32.is_zero(fl_nz))} : Maybe<&2, U32>}
        {==}
      +ev_ok : {Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.inc(Mc.R.n()), sv1c) == Cr.Cir.Out.next{sv1c} : Cr.Cir.Out} =
        %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.inc(Mc.R.n()), sv1c),
          Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(False{}, Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.n()), Mc.F.static())), sv1c),
            _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.st(1n, Mc.M.g(Mc.R.n()), Mc.M.add(Mc.M.f(1n, Mc.M.g(Mc.R.n())), Mc.M.c(1))), sv1c),
            _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.nop(), sv1c))),
          sp.inc_inner_eq(fi, funcs, False{}, Mc.R.n(), sv1c, c, hreg1, ezc)) :
          {_ == Cr.Cir.Out.next{sv1c} : Cr.Cir.Out}
        %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(False{}, Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.n()), Mc.F.static())), sv1c),
            Some{Bool.to_u32(U32.is_zero(fl_nz))}, econd_v) :
          {Cr.Cir.exec.no_br(Cr.Cir.exec.if(_, _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.st(1n, Mc.M.g(Mc.R.n()), Mc.M.add(Mc.M.f(1n, Mc.M.g(Mc.R.n())), Mc.M.c(1))), sv1c), _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.nop(), sv1c))) == Cr.Cir.Out.next{sv1c} : Cr.Cir.Out}
        %Equal.sym(Bool, U32.is_zero(fl), False{}, ezfl) :
          {Cr.Cir.exec.no_br(Cr.Cir.exec.if(Some{Bool.to_u32(U32.is_zero(Bool.to_u32(Bool.not(_))))}, _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.st(1n, Mc.M.g(Mc.R.n()), Mc.M.add(Mc.M.f(1n, Mc.M.g(Mc.R.n())), Mc.M.c(1))), sv1c), _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.nop(), sv1c))) == Cr.Cir.Out.next{sv1c} : Cr.Cir.Out}
        %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.nop(), sv1c), Cr.Cir.Out.next{sv1c},
          sp.exec_nop_eq(fi, funcs, False{}, sv1c)) :
          {Cr.Cir.exec.no_br(_) == Cr.Cir.Out.next{sv1c} : Cr.Cir.Out}
        {==}
      +post_v : {Hp.H(x, sv1c, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, sv1c, L, []) &&
          U32.is_eq(next, next) && Nat.is_le(R.Stat(sv1c), R.Stat(sv1c)) &&
          I.ImgOK.agree(x, cells, cells) == True{} : Bool} =
        (%ev_ok : Lg.Ok(_, Lg.Lim(sv1c), 0n,
          st2 => {Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, st2, L, []) &&
            U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(sv1c)) &&
            I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No); oki)
      (0n,
        %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(0n, funcs, True{}, Mc.M.inc(r), s0),
          Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(True{}, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), s0),
            _ => Cr.Cir.exec.go(0n, funcs, True{}, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), s0),
            _ => Cr.Cir.exec.go(0n, funcs, True{}, Mc.M.nop(), s0))),
          sp.inc_inner_eq(0n, funcs, True{}, r, s0, c, hr, ezc)) :
          Lg.Ok(_, Lg.Lim(s0), 0n,
            st2 => {FHeap(x, crg, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, st2, L, []) &&
              U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s0)) &&
              I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)
        %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), s0),
            Some{Bool.to_u32(U32.is_zero(fl_nz))}, econd_s) :
          Lg.Ok(Cr.Cir.exec.no_br(Cr.Cir.exec.if(_, _ => Cr.Cir.exec.go(0n, funcs, True{}, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), s0), _ => Cr.Cir.Out.next{s0})),
            Lg.Lim(s0), 0n,
            st2 => {FHeap(x, crg, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, st2, L, []) &&
              U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s0)) &&
              I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)
        %Equal.sym(Bool, U32.is_zero(fl), False{}, ezfl) :
          Lg.Ok(Cr.Cir.exec.no_br(Cr.Cir.exec.if(Some{Bool.to_u32(U32.is_zero(Bool.to_u32(Bool.not(_))))}, _ => Cr.Cir.exec.go(0n, funcs, True{}, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), s0), _ => Cr.Cir.Out.next{s0})),
            Lg.Lim(s0), 0n,
            st2 => {FHeap(x, crg, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, st2, L, []) &&
              U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s0)) &&
              I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)
        sp.inc_post_nop(x, crg, regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on, L, rs, fs, chs, c, d, t, ecrg, post_v))

def sp.inc_transfer(zc: Bool, ic: Bool, +fi: Nat, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>,
  +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32, +fi0: U32, +im0: U32,
  +pg: U32, +lim: U32, +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +c: U32, +d: Nat, +t: Bk.Term,
  +hr: {Lg.Reg(Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on}, r) == Some{c} : Maybe<&2, U32>},
  +hreg1: {Lg.Reg(Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on}, Mc.R.n()) == Some{c} : Maybe<&2, U32>},
  +ezc: {U32.is_zero(c) == zc : Bool},
  +eic: {Cr.Cir.is_cell(c, im0, fi0, next) == ic : Bool},
  +ecrg: {List.set(&2, U32, List.set(&2, U32, crg, Mc.R.n(), c), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)) == crg : List<&2, U32>},
  oki: Lg.Ok(Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.inc(Mc.R.n()),
      Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on}),
    Lg.Lim(Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on}), 0n,
    st2 => {Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) &&
      R.Kept(Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on}, st2, L, []) &&
      U32.is_eq(Lg.St.next(st2), next) &&
      Nat.is_le(R.Stat(st2), R.Stat(Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on})) &&
      I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.inc(r), Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on}, 0n,
    st2 => {FHeap(x, crg, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) &&
      R.Kept(Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on}, st2, L, []) &&
      U32.is_eq(Lg.St.next(st2), next) &&
      Nat.is_le(R.Stat(st2), R.Stat(Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on})) &&
      I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No):
  match zc ic:
    case True{} _:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on}
      +sv1c : Cr.Cir.State = Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on}
      +ev_v : {Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.inc(Mc.R.n()), sv1c) == Cr.Cir.Out.next{sv1c} : Cr.Cir.Out} =
        (%ezc : {Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.inc(Mc.R.n()), sv1c) ==
          Bool.pick(Cr.Cir.Out, _, Cr.Cir.Out.next{sv1c},
            Cr.Cir.exec.go(fi, funcs, False{},
              Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.n()), Mc.F.static())),
                Mc.M.st(1n, Mc.M.g(Mc.R.n()), Mc.M.add(Mc.M.f(1n, Mc.M.g(Mc.R.n())), Mc.M.c(1)))), sv1c)) : Cr.Cir.Out};
          sp.inc_step_eq(fi, funcs, False{}, Mc.R.n(), sv1c, c, hreg1))
      +ev_s : {Cr.Cir.exec.go(0n, funcs, True{}, Mc.M.inc(r), s0) == Cr.Cir.Out.next{s0} : Cr.Cir.Out} =
        (%ezc : {Cr.Cir.exec.go(0n, funcs, True{}, Mc.M.inc(r), s0) ==
          Bool.pick(Cr.Cir.Out, _, Cr.Cir.Out.next{s0},
            Cr.Cir.exec.go(0n, funcs, True{},
              Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
                Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), s0)) : Cr.Cir.Out};
          sp.inc_step_eq(0n, funcs, True{}, r, s0, c, hr))
      +post_v : {Hp.H(x, sv1c, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, sv1c, L, []) &&
          U32.is_eq(next, next) && Nat.is_le(R.Stat(sv1c), R.Stat(sv1c)) &&
          I.ImgOK.agree(x, cells, cells) == True{} : Bool} =
        (%ev_v : Lg.Ok(_, Lg.Lim(sv1c), 0n,
          st2 => {Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, st2, L, []) &&
            U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(sv1c)) &&
            I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No); oki)
      (0n,
        %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(0n, funcs, True{}, Mc.M.inc(r), s0), Cr.Cir.Out.next{s0}, ev_s) :
          Lg.Ok(_, Lg.Lim(s0), 0n,
            st2 => {FHeap(x, crg, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, st2, L, []) &&
              U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s0)) &&
              I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)
        sp.inc_post_nop(x, crg, regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on, L, rs, fs, chs, c, d, t, ecrg, post_v))
    case False{} False{}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on}
      +sv1c : Cr.Cir.State = Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on}
      +ev_trap : {Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.inc(Mc.R.n()), sv1c) == Cr.Cir.Out.trap{} : Cr.Cir.Out} =
        %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.inc(Mc.R.n()), sv1c),
          Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(False{}, Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.n()), Mc.F.static())), sv1c),
            _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.st(1n, Mc.M.g(Mc.R.n()), Mc.M.add(Mc.M.f(1n, Mc.M.g(Mc.R.n())), Mc.M.c(1))), sv1c),
            _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.nop(), sv1c))),
          sp.inc_inner_eq(fi, funcs, False{}, Mc.R.n(), sv1c, c, hreg1, ezc)) :
          {_ == Cr.Cir.Out.trap{} : Cr.Cir.Out}
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(sv1c, Mc.R.n()), Some{c}, hreg1) :
          {Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.eqz(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.field(0n, _, sv1c), Some{Mc.F.static()}), Some{0})),
            _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.st(1n, Mc.M.g(Mc.R.n()), Mc.M.add(Mc.M.f(1n, Mc.M.g(Mc.R.n())), Mc.M.c(1))), sv1c),
            _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.nop(), sv1c))) == Cr.Cir.Out.trap{} : Cr.Cir.Out}
        %Equal.sym(Bool, Cr.Cir.is_cell(c, im0, fi0, next), False{}, eic) :
          {Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.eqz(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.field.if(_, 0n, cells, c), Some{Mc.F.static()}), Some{0})),
            _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.st(1n, Mc.M.g(Mc.R.n()), Mc.M.add(Mc.M.f(1n, Mc.M.g(Mc.R.n())), Mc.M.c(1))), sv1c),
            _ => Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.nop(), sv1c))) == Cr.Cir.Out.trap{} : Cr.Cir.Out}
        {==}
      +emp : Empty =
        (%ev_trap : Lg.Ok(_, Lg.Lim(sv1c), 0n,
          st2 => {Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, st2, L, []) &&
            U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(sv1c)) &&
            I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No); oki)
      Empty.absurd(Lg.Tot.go(funcs, True{}, Mc.M.inc(r), s0, 0n,
        st2 => {FHeap(x, crg, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, st2, L, []) &&
          U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s0)) &&
          I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No), emp)
    case False{} True{}:
      sp.inc_transfer.fl(U32.is_zero(U32.and(Hp.Fd(0n, cells, c), Mc.F.static())),
        fi, funcs, x, crg, regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on, L, rs, fs, chs, r, c, d, t,
        hr, hreg1, ezc, eic, {==}, ecrg, oki)

def tot.inc.fn(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat, +c: U32, +d: Nat, +t: Bk.Term,
  +hs: {FHeap(x, crg, st, L, rs, fs, chs) == True{} : Bool},
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hn: {Hp.V.Held(x, HSt(crg, st), L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, HSt(crg, st), L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.inc(r), st, 0n,
    st2 => {FHeap(x, crg, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(st, st2, L, []) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +fi0, +im0, +pg, +lim, +inp, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on}
      +sv : Cr.Cir.State = Cr.Cir.State{crg, cells, free, next, fi0, im0, pg, lim, inp, ou, on}
      +hlen = sp.fix_nregs(x, sv, sp.room_fix(x, sv, L, sp.h_room(x, sv, L, rs, fs, chs, hs)))
      +hrn : {Nat.is_lt(Mc.R.n(), Lg.St.nregs(sv)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, U32, crg), Mc.Mach.regs(), hlen) : {Nat.is_lt(Mc.R.n(), _) == True{} : Bool}; {==})
      +sv1c : Cr.Cir.State = Cr.Cir.State{List.set(&2, U32, crg, Mc.R.n(), c), cells, free, next, fi0, im0, pg, lim, inp, ou, on}
      +hs1 = Hp.h.set(x, sv, L, rs, fs, chs, Mc.R.n(), c, hs, {==})
      +hreg1 : {Lg.Reg(sv1c, Mc.R.n()) == Some{c} : Maybe<&2, U32>} = Lg.reg.set(sv, Mc.R.n(), c, Mc.R.n(), hrn)
      +hn1 : {Hp.V.Held(x, sv1c, L, c, d, t) && Hp.V.rc(U32.to_nat(next), cells, c, d) &&
          Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, c), x, sv1c, L) == True{} : Bool} =
        %Equal.sym(Bool, Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, c), x, sv1c, L),
          Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, c), x, sv, L),
          sp.all_in_set(Hp.V.cells(U32.to_nat(next), cells, c), x, sv, Mc.R.n(), c, L)) :
          {Hp.V.Held(x, sv, L, c, d, t) && Hp.V.rc(U32.to_nat(next), cells, c, d) && _ == True{} : Bool}
        hn
      ti = R.inc.spec(funcs, x, sv1c, L, rs, fs, chs, Mc.R.n(), c, d, t, hs1, hreg1, hn1, hb)
      +hlr : {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, U32, crg), Mc.Mach.regs(), hlen) : {Nat.is_lt(Mc.R.n(), _) == True{} : Bool}; {==})
      +ecrg = sp.list_set_set_get(crg, Mc.R.n(), c, hlr)
      sp.elim(Nat,
        fi => Lg.Ok(Cr.Cir.exec.go(fi, funcs, False{}, Mc.M.inc(Mc.R.n()), sv1c), Lg.Lim(sv1c), 0n,
          st2 => {Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(sv1c, st2, L, []) &&
            U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(sv1c)) &&
            I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
        Lg.Tot.go(funcs, True{}, Mc.M.inc(r), s0, 0n,
          st2 => {FHeap(x, crg, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, st2, L, []) &&
            U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s0)) &&
            I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
        ti, +fi => oki =>
          sp.inc_transfer(U32.is_zero(c), Cr.Cir.is_cell(c, im0, fi0, next), fi, funcs, x, crg,
            regs, cells, free, next, fi0, im0, pg, lim, inp, ou, on, L, rs, fs, chs, r, c, d, t,
            hr, hreg1, {==}, {==}, ecrg, oki))

# Lift R.dec.spec to helper frame (in_func = True)
# ------------------------------------------------

def sp.dec_done_transfer(o: Cr.Cir.Out, +x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +sv1: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ecrg: {List.set(&2, U32, Lg.St.regs(sv1), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)) == crg : List<&2, U32>},
  +el: {Lg.Lim(sv1) == Lg.Lim(st) : Nat},
  +ec: {Lg.St.cells(sv1) == Lg.St.cells(st) : Cr.Cir.Cells},
  +en: {Lg.St.next(sv1) == Lg.St.next(st) : U32},
  +es: {R.Stat(sv1) == R.Stat(st) : Nat},
  +ef: {Lg.St.first(sv1) == Lg.St.first(st) : U32},
  +eim: {Lg.St.image(sv1) == Lg.St.image(st) : U32},
  +elm: {Lg.St.limit(sv1) == Lg.St.limit(st) : U32},
  +ein: {Lg.St.input(sv1) == Lg.St.input(st) : List<&2, Word(8n)>},
  +eon: {Lg.St.outn(sv1) == Lg.St.outn(st) : U32},
  +eou: {Lg.St.out(sv1) == Lg.St.out(st) : List<&2, Word(8n)>},
  ok: Lg.Ok(Cr.Cir.exec.call.done(o, [], [], Lg.St.regs(sv1), [], False{}), Lg.Lim(sv1), 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1)) && Nat.is_le(R.Stat(st2), R.Stat(sv1)) &&
      I.ImgOK.agree(x, Lg.St.cells(sv1), Lg.St.cells(st2)) == True{} : Bool}, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.call.done(o, [], [], Lg.St.regs(st), [], False{}), Lg.Lim(st), 0n,
    st2 => &L2:List<&2, U32> -> {FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No):
  match o:
    case Cr.Cir.Out.next{st_c}:
      match st_c:
        case Cr.Cir.State{_, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +in2, +ou2, +on2}:
          +sv2 : Cr.Cir.State = Cr.Cir.State{Lg.St.regs(sv1), cl2, fr2, nx2, fi2, im2, pg2, lm2, in2, ou2, on2}
          +st2 : Cr.Cir.State = Cr.Cir.State{Lg.St.regs(st), cl2, fr2, nx2, fi2, im2, pg2, lm2, in2, ou2, on2}
          sp.elim(List<&2, U32>,
            L2 => {Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L) &&
              U32.is_eq(nx2, Lg.St.next(sv1)) && Nat.is_le(R.Stat(sv2), R.Stat(sv1)) &&
              I.ImgOK.agree(x, Lg.St.cells(sv1), cl2) == True{} : Bool},
            &L2:List<&2, U32> -> {FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
              U32.is_eq(nx2, Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
              I.ImgOK.agree(x, Lg.St.cells(st), cl2) == True{} : Bool},
            ok, +L2 => +hp =>
              +h5 = sp.and_l(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(nx2, Lg.St.next(sv1)) && Nat.is_le(R.Stat(sv2), R.Stat(sv1)), I.ImgOK.agree(x, Lg.St.cells(sv1), cl2), hp)
              +himg = sp.and_r(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(nx2, Lg.St.next(sv1)) && Nat.is_le(R.Stat(sv2), R.Stat(sv1)), I.ImgOK.agree(x, Lg.St.cells(sv1), cl2), hp)
              +h4 = sp.and_l(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(nx2, Lg.St.next(sv1)), Nat.is_le(R.Stat(sv2), R.Stat(sv1)), h5)
              +hstat = sp.and_r(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(nx2, Lg.St.next(sv1)), Nat.is_le(R.Stat(sv2), R.Stat(sv1)), h5)
              +h3 = sp.and_l(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L), U32.is_eq(nx2, Lg.St.next(sv1)), h4)
              +hnx = sp.and_r(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L), U32.is_eq(nx2, Lg.St.next(sv1)), h4)
              +h2 = sp.and_l(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []), R.Shrunk(L2, L), h3)
              +hsh = sp.and_r(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []), R.Shrunk(L2, L), h3)
              +hhv = sp.and_l(Hp.H(x, sv2, L2, rs, fs, chs), R.Kept(sv1, sv2, L2, []), h2)
              +hkv = sp.and_r(Hp.H(x, sv2, L2, rs, fs, chs), R.Kept(sv1, sv2, L2, []), h2)
              +hag = sp.and_l(Hp.Agree(L2, Lg.St.cells(sv1), cl2), R.Same(sv1, sv2, []), hkv)
              +hsm = sp.and_r(Hp.Agree(L2, Lg.St.cells(sv1), cl2), R.Same(sv1, sv2, []), hkv)
              +hh2 = Hp.h.set(x, sv2, L2, rs, fs, chs, Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0), hhv, {==})
              +hh_st2 : {FHeap(x, crg, st2, L2, rs, fs, chs) == True{} : Bool} =
                (%Equal.cong(List<&2, U32>, Cr.Cir.State,
                  rs0 => Cr.Cir.State{rs0, cl2, fr2, nx2, fi2, im2, pg2, lm2, in2, ou2, on2},
                  List.set(&2, U32, Lg.St.regs(sv1), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)),
                  crg, ecrg) : {Hp.H(x, _, L2, rs, fs, chs) == True{} : Bool}; hh2)
              +hsm_st2 : {R.Same(st, st2, []) == True{} : Bool} =
                sp.same_mk(st, st2, [], sp.regs_kept_refl(Lg.St.regs(st), [], 0n),
                  Equal.trans(U32, lm2, Lg.St.limit(sv1), Lg.St.limit(st), sp.same_limit(sv1, sv2, [], hsm), elm),
                  Equal.trans(List<&2, Word(8n)>, in2, Lg.St.input(sv1), Lg.St.input(st), sp.same_input(sv1, sv2, [], hsm), ein),
                  Equal.trans(U32, fi2, Lg.St.first(sv1), Lg.St.first(st), sp.same_first(sv1, sv2, [], hsm), ef),
                  Equal.trans(U32, im2, Lg.St.image(sv1), Lg.St.image(st), sp.same_image(sv1, sv2, [], hsm), eim),
                  Equal.trans(U32, on2, Lg.St.outn(sv1), Lg.St.outn(st), sp.same_outn(sv1, sv2, [], hsm), eon),
                  Equal.trans(List<&2, Word(8n)>, ou2, Lg.St.out(sv1), Lg.St.out(st), sp.same_out(sv1, sv2, [], hsm), eou))
              +hag_st2 : {Hp.Agree(L2, Lg.St.cells(st), cl2) == True{} : Bool} = (%ec : {Hp.Agree(L2, _, cl2) == True{} : Bool}; hag)
              +hnx_st2 : {U32.is_eq(nx2, Lg.St.next(st)) == True{} : Bool} = (%en : {U32.is_eq(nx2, _) == True{} : Bool}; hnx)
              +hstat_st2 : {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool} = (%es : {Nat.is_le(R.Stat(st2), _) == True{} : Bool}; hstat)
              +himg_st2 : {I.ImgOK.agree(x, Lg.St.cells(st), cl2) == True{} : Bool} = (%ec : {I.ImgOK.agree(x, _, cl2) == True{} : Bool}; himg)
              (L2,
                sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
                  U32.is_eq(nx2, Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)), I.ImgOK.agree(x, Lg.St.cells(st), cl2),
                sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
                  U32.is_eq(nx2, Lg.St.next(st)), Nat.is_le(R.Stat(st2), R.Stat(st)),
                sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L), U32.is_eq(nx2, Lg.St.next(st)),
                sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []), R.Shrunk(L2, L),
                sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs), R.Kept(st, st2, L2, []), hh_st2,
                  sp.and_i(Hp.Agree(L2, Lg.St.cells(st), cl2), R.Same(st, st2, []), hag_st2, hsm_st2)),
                  hsh), hnx_st2), hstat_st2), himg_st2)))
    case Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(Empty, ok)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(Empty, ok)
    case Cr.Cir.Out.halt{_, _}:
      Empty.absurd(Empty, ok)
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(Empty, ok)
    case Cr.Cir.Out.trap{}:
      Empty.absurd(Empty, ok)

def sp.dec_fuel_go(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +sv1: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hreg1: {Lg.Reg(sv1, Mc.R.n()) == Some{c} : Maybe<&2, U32>},
  +ecrg: {List.set(&2, U32, Lg.St.regs(sv1), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)) == crg : List<&2, U32>},
  +eh: {HSt(Lg.St.regs(sv1), st) == sv1 : Cr.Cir.State},
  ok: Lg.Ok(Cr.Cir.exec.go(f, R.Funcs(extra), False{}, Mc.M.dec(Mc.R.n()), sv1), Lg.Lim(sv1), 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1)) && Nat.is_le(R.Stat(st2), R.Stat(sv1)) &&
      I.ImgOK.agree(x, Lg.St.cells(sv1), Lg.St.cells(st2)) == True{} : Bool}, Lg.No)) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r), st, 0n,
    st2 => &L2:List<&2, U32> -> {FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No):
  match f:
    case 0n:
      Empty.absurd(Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r), st, 0n,
        st2 => &L2:List<&2, U32> -> {FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
          U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
          I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No), ok)
    case 1n+fp:
      match st:
        case Cr.Cir.State{+regs, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on}:
          +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
          +sv1c : Cr.Cir.State = Cr.Cir.State{Lg.St.regs(sv1), cells, free, next, fi, im, pg, lim, inp, ou, on}
          ok_c : Lg.Ok(Cr.Cir.exec.go(1n+fp, R.Funcs(extra), False{}, Mc.M.dec(Mc.R.n()), sv1c), Lg.Lim(sv1c), 0n,
              st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1c, st2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1c)) && Nat.is_le(R.Stat(st2), R.Stat(sv1c)) &&
                I.ImgOK.agree(x, Lg.St.cells(sv1c), Lg.St.cells(st2)) == True{} : Bool}, Lg.No) =
            (%Equal.sym(Cr.Cir.State, sv1c, sv1, eh) :
              Lg.Ok(Cr.Cir.exec.go(1n+fp, R.Funcs(extra), False{}, Mc.M.dec(Mc.R.n()), _), Lg.Lim(_), 0n,
                st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(_, st2, L2, []) && R.Shrunk(L2, L) &&
                  U32.is_eq(Lg.St.next(st2), Lg.St.next(_)) && Nat.is_le(R.Stat(st2), R.Stat(_)) &&
                  I.ImgOK.agree(x, Lg.St.cells(_), Lg.St.cells(st2)) == True{} : Bool}, Lg.No); ok)
          +hreg1c : {Lg.Reg(sv1c, Mc.R.n()) == Some{c} : Maybe<&2, U32>} =
            (%Equal.sym(Cr.Cir.State, sv1c, sv1, eh) : {Lg.Reg(_, Mc.R.n()) == Some{c} : Maybe<&2, U32>}; hreg1)
          +cst : Cr.Cir.State = Cr.Cir.State{List.append(&2, U32, [c], List.replicate(U32, 1n, 0)), cells, free, next, fi, im, pg, lim, inp, ou, on}
          +body = sp.fn_body(Mc.Fn.dec())
          +o = Cr.Cir.exec.go(fp, R.Funcs(extra), True{}, body, cst)
          ok_o : Lg.Ok(Cr.Cir.exec.call.done(o, [], [], Lg.St.regs(sv1c), [], False{}), Lg.Lim(sv1c), 0n,
              st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1c, st2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1c)) && Nat.is_le(R.Stat(st2), R.Stat(sv1c)) &&
                I.ImgOK.agree(x, Lg.St.cells(sv1c), Lg.St.cells(st2)) == True{} : Bool}, Lg.No) =
            (%hreg1c : Lg.Ok(Cr.Cir.exec.call.of(Some{Mc.Fn.dec()}, Cr.Cir.eval.many.cons(_, Some{[]}), [], False{}, sv1c,
                b => cs => Cr.Cir.exec.go(fp, R.Funcs(extra), True{}, b, cs)), Lg.Lim(sv1c), 0n,
              st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1c, st2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1c)) && Nat.is_le(R.Stat(st2), R.Stat(sv1c)) &&
                I.ImgOK.agree(x, Lg.St.cells(sv1c), Lg.St.cells(st2)) == True{} : Bool}, Lg.No); ok_c)
          (1n+fp,
            %Equal.sym(Maybe<&2, U32>, Lg.Reg(s0, r), Some{c}, hr) :
              Lg.Ok(Cr.Cir.exec.call.of(Some{Mc.Fn.dec()}, Cr.Cir.eval.many.cons(_, Some{[]}), [], False{}, s0,
                b => cs => Cr.Cir.exec.go(fp, R.Funcs(extra), True{}, b, cs)), Lg.Lim(s0), 0n,
                st2 => &L2:List<&2, U32> -> {FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(s0, st2, L2, []) && R.Shrunk(L2, L) &&
                  U32.is_eq(Lg.St.next(st2), Lg.St.next(s0)) && Nat.is_le(R.Stat(st2), R.Stat(s0)) &&
                  I.ImgOK.agree(x, Lg.St.cells(s0), Lg.St.cells(st2)) == True{} : Bool}, Lg.No)
            sp.dec_done_transfer(o, x, crg, s0, sv1c, L, rs, fs, chs, ecrg, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, ok_o))

# Exact signature of R.dec.spec(extra, x) so sem_prims checks independently of routines/dec.bend
def DecOk(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx) -> Type:
  @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+rs:List<&2, Hp.Rt> -> @+fs:List<&2, A.AF> -> @+chs:List<&2, Hp.Ch> ->
  @+r:Nat -> @+c:U32 -> @+d:Nat -> @+t:Bk.Term ->
  {Hp.H(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool} ->
  {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>} ->
  Lg.Tot.go(R.Funcs(extra), False{}, Mc.M.dec(r), st, 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No)

def DecSupply(n: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      DecOk(extra, x) & DecSupply(p, extra, x)

def tot.dec.fn(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, hdec: DecOk(extra, x), +crg: List<&2, U32>, st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat, +c: U32, +d: Nat, +t: Bk.Term,
  +hs: {FHeap(x, crg, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool},
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r), st, 0n,
    st2 => &L2:List<&2, U32> -> {FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +sv : Cr.Cir.State = Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +hlen = sp.fix_nregs(x, sv, sp.room_fix(x, sv, L, sp.h_room(x, sv, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hs)))
      +hrn : {Nat.is_lt(Mc.R.n(), Lg.St.nregs(sv)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, U32, crg), Mc.Mach.regs(), hlen) : {Nat.is_lt(Mc.R.n(), _) == True{} : Bool}; {==})
      +sv1 = Lg.St.set(sv, Mc.R.n(), c)
      +hs1 = Hp.h.set(x, sv, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, Mc.R.n(), c, hs, {==})
      +hreg1 : {Lg.Reg(sv1, Mc.R.n()) == Some{c} : Maybe<&2, U32>} = Lg.reg.set(sv, Mc.R.n(), c, Mc.R.n(), hrn)
      +hlr : {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, U32, crg), Mc.Mach.regs(), hlen) : {Nat.is_lt(Mc.R.n(), _) == True{} : Bool}; {==})
      +ecrg = sp.list_set_set_get(crg, Mc.R.n(), c, hlr)
      td = hdec(sv1, L, rs, fs, chs, Mc.R.n(), c, d, t, hs1, hreg1)
      sp.elim(Nat,
        fd => Lg.Ok(Cr.Cir.exec.go(fd, R.Funcs(extra), False{}, Mc.M.dec(Mc.R.n()), sv1), Lg.Lim(sv1), 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1, st2, L2, []) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1)) && Nat.is_le(R.Stat(st2), R.Stat(sv1)) &&
            I.ImgOK.agree(x, Lg.St.cells(sv1), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
        Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r), s0, 0n,
          st2 => &L2:List<&2, U32> -> {FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(s0, st2, L2, []) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), Lg.St.next(s0)) && Nat.is_le(R.Stat(st2), R.Stat(s0)) &&
            I.ImgOK.agree(x, Lg.St.cells(s0), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
        td, fd => okd => sp.dec_fuel_go(fd, extra, x, crg, s0, sv1, L, rs, fs, chs, r, c, hr, hreg1, ecrg, {==}, okd))

# Cg.seq_if combinator for Lg.Tot.go
# ----------------------------------

def tot.seq_if.fn(+can_fail: Bool, +funcs: List<&2, Cr.Cir.Func>, +k: Nat, +s1: Cr.Cir.Stmt, +s2: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q1: Cr.Cir.State -> Type, -Q2: Cr.Cir.State -> Type,
  t1: Lg.Tot.go(funcs, True{}, s1, st, b, Q1, Lg.No),
  cont: @st1:Cr.Cir.State -> Q1(st1) ->
    Bool.pick(Type, can_fail,
      &v:U32 -> {Lg.Reg(st1, Cg.Cg.r.st(k)) == Some{v} : Maybe<&2, U32>} &
        (({U32.is_zero(v) == True{} : Bool} -> Lg.Tot.go(funcs, True{}, s2, st1, b, Q2, Lg.No)) &
         ({U32.is_zero(v) == False{} : Bool} -> Q2(st1))),
      Lg.Tot.go(funcs, True{}, s2, st1, b, Q2, Lg.No))) ->
  Lg.Tot.go(funcs, True{}, Cg.Cg.seq_if(can_fail, k, s1, s2), st, b, Q2, Lg.No):
  match can_fail:
    case False{}:
      Lg.tot.seq.go(funcs, True{}, s1, s2, st, b, Q2, Lg.No,
        Lg.tot.wk.go(funcs, True{}, s1, st, b, b, Q1, x => Lg.Tot.go(funcs, True{}, s2, x, b, Q2, Lg.No), Lg.No, Lg.No,
          sp.nat_le_refl(b), x => q1 => cont(x, q1), _ => _ => e => e, t1))
    case True{}:
      Lg.tot.seq.go(funcs, True{}, s1, Mc.M.when(Mc.M.eq(Mc.M.g(Cg.Cg.r.st(k)), Mc.M.c(0)), s2), st, b, Q2, Lg.No,
        Lg.tot.wk.go(funcs, True{}, s1, st, b, b, Q1,
          x => Lg.Tot.go(funcs, True{}, Mc.M.when(Mc.M.eq(Mc.M.g(Cg.Cg.r.st(k)), Mc.M.c(0)), s2), x, b, Q2, Lg.No),
          Lg.No, Lg.No, sp.nat_le_refl(b),
          +x => q1 =>
            sp.elim(U32,
              v => {Lg.Reg(x, Cg.Cg.r.st(k)) == Some{v} : Maybe<&2, U32>} &
                (({U32.is_zero(v) == True{} : Bool} -> Lg.Tot.go(funcs, True{}, s2, x, b, Q2, Lg.No)) &
                 ({U32.is_zero(v) == False{} : Bool} -> Q2(x))),
              Lg.Tot.go(funcs, True{}, Mc.M.when(Mc.M.eq(Mc.M.g(Cg.Cg.r.st(k)), Mc.M.c(0)), s2), x, b, Q2, Lg.No),
              cont(x, q1), +v => rest =>
                sp.elim({Lg.Reg(x, Cg.Cg.r.st(k)) == Some{v} : Maybe<&2, U32>},
                  _ => ({U32.is_zero(v) == True{} : Bool} -> Lg.Tot.go(funcs, True{}, s2, x, b, Q2, Lg.No)) &
                       ({U32.is_zero(v) == False{} : Bool} -> Q2(x)),
                  Lg.Tot.go(funcs, True{}, Mc.M.when(Mc.M.eq(Mc.M.g(Cg.Cg.r.st(k)), Mc.M.c(0)), s2), x, b, Q2, Lg.No),
                  rest, +hv => b2 =>
                    sp.elim({U32.is_zero(v) == True{} : Bool} -> Lg.Tot.go(funcs, True{}, s2, x, b, Q2, Lg.No),
                      _ => {U32.is_zero(v) == False{} : Bool} -> Q2(x),
                      Lg.Tot.go(funcs, True{}, Mc.M.when(Mc.M.eq(Mc.M.g(Cg.Cg.r.st(k)), Mc.M.c(0)), s2), x, b, Q2, Lg.No),
                      b2, hy => hn =>
                        +ev = sp.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Cg.Cg.r.st(k)), Mc.M.c(0), x, v, 0, hv, {==})
                        tot.when.fn(funcs, Mc.M.eq(Mc.M.g(Cg.Cg.r.st(k)), Mc.M.c(0)), s2, x, b, Q2,
                          Bool.to_u32(U32.is_eq(v, 0)), ev,
                          hnz =>
                            K.bool.case(U32.is_eq(v, 0), Lg.Tot.go(funcs, True{}, s2, x, b, Q2, Lg.No),
                              +he0 => hy(he0),
                              +hne0 => K.bool.tf(Lg.Tot.go(funcs, True{}, s2, x, b, Q2, Lg.No),
                                (%hne0 : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; hnz))),
                          hz =>
                            K.bool.case(U32.is_eq(v, 0), Q2(x),
                              +he0 => K.bool.ff(Q2(x), (%he0 : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; hz)),
                              +hne0 => hn(hne0)))))),
          _ => _ => e => e, t1))

# =============================================================================
# Section 2: List, Parameter, and Application Builders
# =============================================================================

# Roots held in a list of registers rs, paired with their terms ts
def OwnRts(+st: Cr.Cir.State, rs: List<&2, Nat>, ts: List<&2, Bk.Term>) -> List<&2, Hp.Rt>:
  match rs ts:
    case Con{r, rr} Con{t, rt}:
      Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, OwnRts(st, rr, rt)}
    case _ _:
      Nil{}

def AllRegIn(+st: Cr.Cir.State, rs: List<&2, Nat>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{r, rest}:
      Nat.is_lt(r, Lg.St.nregs(st)) && AllRegIn(st, rest)

def sp.disj(rs: List<&2, Nat>, +ws: List<&2, Nat>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{r, rest}:
      Bool.not(K.Has(ws, r)) && sp.disj(rest, ws)

def sp.disj_nil(rs: List<&2, Nat>) -> {sp.disj(rs, []) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      sp.disj_nil(rest)

def sp.all_reg_in_eq(+st: Cr.Cir.State, +st2: Cr.Cir.State, rs: List<&2, Nat>,
  +en: {Lg.St.nregs(st2) == Lg.St.nregs(st) : Nat},
  +hin: {AllRegIn(st, rs) == True{} : Bool}) -> {AllRegIn(st2, rs) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +h1 = sp.and_l(Nat.is_lt(r, Lg.St.nregs(st)), AllRegIn(st, rest), hin)
      +h2 = sp.and_r(Nat.is_lt(r, Lg.St.nregs(st)), AllRegIn(st, rest), hin)
      sp.and_i(Nat.is_lt(r, Lg.St.nregs(st2)), AllRegIn(st2, rest),
        (%Equal.sym(Nat, Lg.St.nregs(st2), Lg.St.nregs(st), en) : {Nat.is_lt(r, _) == True{} : Bool}; h1),
        sp.all_reg_in_eq(st, st2, rest, en, h2))

def sp.img_agree_go_refl(n: Nat, +c: U32, +m: Cr.Cir.Cells) -> {I.ImgOK.agree.go(n, c, m, m) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      sp.and_i(Hp.V.same(m, m, c), I.ImgOK.agree.go(j, U32.inc(c), m, m),
        sp.same_cell_refl(m, c), sp.img_agree_go_refl(j, U32.inc(c), m))

def sp.img_agree_tbl_refl(n: Nat, +c: U32, +m: Cr.Cir.Cells) -> {I.ImgOK.agree.tbl(n, c, m, m) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      sp.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)) &&
        U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m, m),
        sp.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
          U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
          sp.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
            sp.u32_eq_refl(Hp.Fd(1n, m, c)), sp.u32_eq_refl(Hp.Fd(2n, m, c))),
          sp.u32_eq_refl(Hp.Fd(3n, m, c))),
        sp.img_agree_tbl_refl(j, U32.inc(c), m))

def sp.img_agree_refl(+x: Hp.Cx, +m: Cr.Cir.Cells) -> {I.ImgOK.agree(x, m, m) == True{} : Bool}:
  I.ImgOK.agree.fold(x, m, m, sp.or_r(U32.is_lt(Hp.Cx.im(x), 307),
    I.ImgOK.agree.go(282n, 1, m, m) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m) &&
    I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m),
    sp.and_i(I.ImgOK.agree.go(282n, 1, m, m) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m),
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m),
      sp.and_i(I.ImgOK.agree.go(282n, 1, m, m), I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m),
        sp.img_agree_go_refl(282n, 1, m), sp.img_agree_tbl_refl(25n, Mc.I.table(), m)),
      sp.img_agree_go_refl(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m))))

def sp.img_agree_go_trans(n: Nat, +c: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h1: {I.ImgOK.agree.go(n, c, m1, m2) == True{} : Bool},
  +h2: {I.ImgOK.agree.go(n, c, m2, m3) == True{} : Bool}) -> {I.ImgOK.agree.go(n, c, m1, m3) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      sp.and_i(Hp.V.same(m1, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m3),
        sp.same_cell_trans(m1, m2, m3, c,
          sp.and_l(Hp.V.same(m1, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m2), h1),
          sp.and_l(Hp.V.same(m2, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m2, m3), h2)),
        sp.img_agree_go_trans(j, U32.inc(c), m1, m2, m3,
          sp.and_r(Hp.V.same(m1, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m2), h1),
          sp.and_r(Hp.V.same(m2, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m2, m3), h2)))

def sp.img_agree_tbl_trans(n: Nat, +c: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h1: {I.ImgOK.agree.tbl(n, c, m1, m2) == True{} : Bool},
  +h2: {I.ImgOK.agree.tbl(n, c, m2, m3) == True{} : Bool}) -> {I.ImgOK.agree.tbl(n, c, m1, m3) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      +a1 = sp.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)) &&
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m1, m2), h1)
      +r1 = sp.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)) &&
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m1, m2), h1)
      +a2 = sp.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)) &&
        U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m2, m3), h2)
      +r2 = sp.and_r(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)) &&
        U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m2, m3), h2)
      +f1_12 = sp.u32_cmp_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c),
        sp.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
          sp.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
            U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), a1)))
      +f2_12 = sp.u32_cmp_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c),
        sp.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
          sp.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
            U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), a1)))
      +f3_12 = sp.u32_cmp_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c),
        sp.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
          U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), a1))
      +f1_23 = sp.u32_cmp_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c),
        sp.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
          sp.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
            U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), a2)))
      +f2_23 = sp.u32_cmp_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c),
        sp.and_r(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
          sp.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
            U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), a2)))
      +f3_23 = sp.u32_cmp_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c),
        sp.and_r(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
          U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), a2))
      sp.and_i(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)) &&
        U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m1, m3),
        sp.and_i(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
          U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)),
          sp.and_i(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
            sp.u32_eq_of(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c), Equal.trans(U32, Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c), f1_23, f1_12)),
            sp.u32_eq_of(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c), Equal.trans(U32, Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c), f2_23, f2_12))),
          sp.u32_eq_of(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c), Equal.trans(U32, Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c), f3_23, f3_12))),
        sp.img_agree_tbl_trans(j, U32.inc(c), m1, m2, m3, r1, r2))

def sp.img_agree_trans(+x: Hp.Cx, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h1: {I.ImgOK.agree(x, m1, m2) == True{} : Bool},
  +h2: {I.ImgOK.agree(x, m2, m3) == True{} : Bool}) -> {I.ImgOK.agree(x, m1, m3) == True{} : Bool}:
  K.bool.case(U32.is_lt(Hp.Cx.im(x), 307), {I.ImgOK.agree(x, m1, m3) == True{} : Bool},
    +hlt => I.ImgOK.agree.fold(x, m1, m3, sp.or_l(U32.is_lt(Hp.Cx.im(x), 307),
      I.ImgOK.agree.go(282n, 1, m1, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3) &&
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m3), hlt)),
    +hnlt =>
      +b1 : {I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2) &&
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2) == True{} : Bool} =
        (%hnlt : {Bool.or(_, I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2) &&
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2)) == True{} : Bool}; I.ImgOK.agree.unf(x, m1, m2, h1))
      +b2 : {I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3) &&
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m2, m3) == True{} : Bool} =
        (%hnlt : {Bool.or(_, I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3) &&
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m2, m3)) == True{} : Bool}; I.ImgOK.agree.unf(x, m2, m3, h2))
      I.ImgOK.agree.fold(x, m1, m3, sp.or_r(U32.is_lt(Hp.Cx.im(x), 307),
        I.ImgOK.agree.go(282n, 1, m1, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3) &&
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m3),
        sp.and_i(I.ImgOK.agree.go(282n, 1, m1, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3),
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m3),
          sp.and_i(I.ImgOK.agree.go(282n, 1, m1, m3), I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3),
            sp.img_agree_go_trans(282n, 1, m1, m2, m3,
              sp.and_l(I.ImgOK.agree.go(282n, 1, m1, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2),
                sp.and_l(I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2),
                  I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2), b1)),
              sp.and_l(I.ImgOK.agree.go(282n, 1, m2, m3), I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3),
                sp.and_l(I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3),
                  I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m2, m3), b2))),
            sp.img_agree_tbl_trans(25n, Mc.I.table(), m1, m2, m3,
              sp.and_r(I.ImgOK.agree.go(282n, 1, m1, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2),
                sp.and_l(I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2),
                  I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2), b1)),
              sp.and_r(I.ImgOK.agree.go(282n, 1, m2, m3), I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3),
                sp.and_l(I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3),
                  I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m2, m3), b2)))),
          sp.img_agree_go_trans(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2, m3,
            sp.and_r(I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2),
              I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2), b1),
            sp.and_r(I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3),
              I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m2, m3), b2))))))

def sp.own_rts_same(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  rs: List<&2, Nat>, ts: List<&2, Bk.Term>,
  +hs: {R.Same(st, st2, ws) == True{} : Bool},
  +hd: {sp.disj(rs, ws) == True{} : Bool}) -> {OwnRts(st2, rs, ts) == OwnRts(st, rs, ts) : List<&2, Hp.Rt>}:
  match rs ts:
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+r, +rr} Con{+t, +rt}:
      +hrw = sp.not_t(K.Has(ws, r), sp.and_l(Bool.not(K.Has(ws, r)), sp.disj(rr, ws), hd))
      +hdr = sp.and_r(Bool.not(K.Has(ws, r)), sp.disj(rr, ws), hd)
      +er = Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Lg.Reg(st2, r), Lg.Reg(st, r),
        sp.same_reg(st, st2, ws, r, hs, hrw))
      +et = sp.own_rts_same(st, st2, ws, rr, rt, hs, hdr)
      %Equal.sym(U32, Lg.St.reg(st2, r), Lg.St.reg(st, r), er) :
        {Con{Hp.Rt{_, 0n, t}, OwnRts(st2, rr, rt)} == Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, OwnRts(st, rr, rt)} : List<&2, Hp.Rt>}
      Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, z}, OwnRts(st2, rr, rt), OwnRts(st, rr, rt), et)

# 2.1: Cg.dec_list
# ----------------

def dec_list.spec(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>,
  owned: List<&2, Nat>, ts: List<&2, Bk.Term>, hdecs: DecSupply(List.length(&2, Nat, owned), extra, x), +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hlen: {List.length(&2, Nat, owned) == List.length(&2, Bk.Term, ts) : Nat},
  +hin: {AllRegIn(st, owned) == True{} : Bool},
  +hs: {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, OwnRts(st, owned, ts), rs), fs, chs) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cg.Cg.dec_list(owned), st, 0n,
    st2 => &L2:List<&2, U32> -> {FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No):
  match owned ts:
    case Nil{} Nil{}:
      (0n, (L,
        sp.and_i(FHeap(x, crg, st, L, rs, fs, chs) && R.Kept(st, st, L, []) && R.Shrunk(L, L) &&
          U32.is_eq(Lg.St.next(st), Lg.St.next(st)) && Nat.is_le(R.Stat(st), R.Stat(st)),
          I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)),
        sp.and_i(FHeap(x, crg, st, L, rs, fs, chs) && R.Kept(st, st, L, []) && R.Shrunk(L, L) &&
          U32.is_eq(Lg.St.next(st), Lg.St.next(st)), Nat.is_le(R.Stat(st), R.Stat(st)),
        sp.and_i(FHeap(x, crg, st, L, rs, fs, chs) && R.Kept(st, st, L, []) && R.Shrunk(L, L), U32.is_eq(Lg.St.next(st), Lg.St.next(st)),
        sp.and_i(FHeap(x, crg, st, L, rs, fs, chs) && R.Kept(st, st, L, []), R.Shrunk(L, L),
        sp.and_i(FHeap(x, crg, st, L, rs, fs, chs), R.Kept(st, st, L, []), hs,
          sp.and_i(Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st)), R.Same(st, st, []), Hp.agree.refl(L, Lg.St.cells(st)), sp.same_refl(st, []))),
          sp.shrunk_refl(L)), sp.u32_eq_refl(Lg.St.next(st))), sp.nat_le_refl(R.Stat(st))),
          sp.img_agree_refl(x, Lg.St.cells(st)))))
    case Nil{} Con{_, +rt}:
      K.bool.tf(Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.nop(), st, 0n,
        st2 => &L2:List<&2, U32> -> {FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
          U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
          I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 1n+List.length(&2, Bk.Term, rt), hlen))
    case Con{r0, +rr} Nil{}:
      K.bool.ff(Lg.Tot.go(R.Funcs(extra), True{}, Cg.Cg.dec_list(Con{r0, rr}), st, 0n,
        st2 => &L2:List<&2, U32> -> {FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
          U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
          I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
        Equal.cong(Nat, Bool, z => Nat.is_eq(0n, z), 1n+List.length(&2, Nat, rr), 0n, hlen))
    case Con{+r, +rr} Con{+t, +rt}:
      match hdecs:
        case (hdec, hdecs_r):
          +hr = sp.and_l(Nat.is_lt(r, Lg.St.nregs(st)), AllRegIn(st, rr), hin)
          +hrr = sp.and_r(Nat.is_lt(r, Lg.St.nregs(st)), AllRegIn(st, rr), hin)
          +hlen_r = sp.nat_succ_inj(List.length(&2, Nat, rr), List.length(&2, Bk.Term, rt), hlen)
          td1 = tot.dec.fn(extra, x, hdec, crg, st, L, List.append(&2, Hp.Rt, OwnRts(st, rr, rt), rs), fs, chs,
            r, Lg.St.reg(st, r), 0n, t, hs, Lg.reg.some(st, r, hr))
          Lg.tot.seq.go(R.Funcs(extra), True{}, Mc.M.dec(r), Cg.Cg.dec_list(rr), st, 0n,
            st2 => &L2:List<&2, U32> -> {FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
              U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
              I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No,
            Lg.tot.wk.go(R.Funcs(extra), True{}, Mc.M.dec(r), st, 0n, 0n,
              st1 => &L1:List<&2, U32> -> {FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, OwnRts(st, rr, rt), rs), fs, chs) &&
                R.Kept(st, st1, L1, []) && R.Shrunk(L1, L) && U32.is_eq(Lg.St.next(st1), Lg.St.next(st)) &&
                Nat.is_le(R.Stat(st1), R.Stat(st)) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
              st1 => Lg.Tot.go(R.Funcs(extra), True{}, Cg.Cg.dec_list(rr), st1, 0n,
                st2 => &L2:List<&2, U32> -> {FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
                  U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
                  I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
              Lg.No, Lg.No, {==},
              +st1 => p1 =>
                sp.elim(List<&2, U32>,
                  L1 => {FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, OwnRts(st, rr, rt), rs), fs, chs) &&
                    R.Kept(st, st1, L1, []) && R.Shrunk(L1, L) && U32.is_eq(Lg.St.next(st1), Lg.St.next(st)) &&
                    Nat.is_le(R.Stat(st1), R.Stat(st)) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
                  Lg.Tot.go(R.Funcs(extra), True{}, Cg.Cg.dec_list(rr), st1, 0n,
                    st2 => &L2:List<&2, U32> -> {FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
                      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
                      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
                  p1, +L1 => +hp1 =>
                    +h5 = sp.and_l(FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, OwnRts(st, rr, rt), rs), fs, chs) && R.Kept(st, st1, L1, []) &&
                      R.Shrunk(L1, L) && U32.is_eq(Lg.St.next(st1), Lg.St.next(st)) && Nat.is_le(R.Stat(st1), R.Stat(st)),
                      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hp1)
                    +himg1 = sp.and_r(FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, OwnRts(st, rr, rt), rs), fs, chs) && R.Kept(st, st1, L1, []) &&
                      R.Shrunk(L1, L) && U32.is_eq(Lg.St.next(st1), Lg.St.next(st)) && Nat.is_le(R.Stat(st1), R.Stat(st)),
                      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hp1)
                    +h4 = sp.and_l(FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, OwnRts(st, rr, rt), rs), fs, chs) && R.Kept(st, st1, L1, []) &&
                      R.Shrunk(L1, L) && U32.is_eq(Lg.St.next(st1), Lg.St.next(st)), Nat.is_le(R.Stat(st1), R.Stat(st)), h5)
                    +hstat1 = sp.and_r(FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, OwnRts(st, rr, rt), rs), fs, chs) && R.Kept(st, st1, L1, []) &&
                      R.Shrunk(L1, L) && U32.is_eq(Lg.St.next(st1), Lg.St.next(st)), Nat.is_le(R.Stat(st1), R.Stat(st)), h5)
                    +h3 = sp.and_l(FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, OwnRts(st, rr, rt), rs), fs, chs) && R.Kept(st, st1, L1, []) &&
                      R.Shrunk(L1, L), U32.is_eq(Lg.St.next(st1), Lg.St.next(st)), h4)
                    +hnx1 = sp.and_r(FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, OwnRts(st, rr, rt), rs), fs, chs) && R.Kept(st, st1, L1, []) &&
                      R.Shrunk(L1, L), U32.is_eq(Lg.St.next(st1), Lg.St.next(st)), h4)
                    +h2 = sp.and_l(FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, OwnRts(st, rr, rt), rs), fs, chs) && R.Kept(st, st1, L1, []), R.Shrunk(L1, L), h3)
                    +hsh1 = sp.and_r(FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, OwnRts(st, rr, rt), rs), fs, chs) && R.Kept(st, st1, L1, []), R.Shrunk(L1, L), h3)
                    +hh1 = sp.and_l(FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, OwnRts(st, rr, rt), rs), fs, chs), R.Kept(st, st1, L1, []), h2)
                    +hk1 = sp.and_r(FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, OwnRts(st, rr, rt), rs), fs, chs), R.Kept(st, st1, L1, []), h2)
                    +hag1 = sp.and_l(Hp.Agree(L1, Lg.St.cells(st), Lg.St.cells(st1)), R.Same(st, st1, []), hk1)
                    +hsm1 = sp.and_r(Hp.Agree(L1, Lg.St.cells(st), Lg.St.cells(st1)), R.Same(st, st1, []), hk1)
                    +eown = sp.own_rts_same(st, st1, [], rr, rt, hsm1, sp.disj_nil(rr))
                    +hh1b : {FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, OwnRts(st1, rr, rt), rs), fs, chs) == True{} : Bool} =
                      (%Equal.sym(List<&2, Hp.Rt>, OwnRts(st1, rr, rt), OwnRts(st, rr, rt), eown) :
                        {FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, _, rs), fs, chs) == True{} : Bool}; hh1)
                    +hrr1 : {AllRegIn(st1, rr) == True{} : Bool} = sp.all_reg_in_eq(st, st1, rr, sp.same_nregs(st, st1, [], hsm1), hrr)
                    td2 = dec_list.spec(extra, x, crg, rr, rt, hdecs_r, st1, L1, rs, fs, chs, hlen_r, hrr1, hh1b)
                    Lg.tot.wk.go(R.Funcs(extra), True{}, Cg.Cg.dec_list(rr), st1, 0n, 0n,
                      st2 => &L2:List<&2, U32> -> {FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st1, st2, L2, []) && R.Shrunk(L2, L1) &&
                        U32.is_eq(Lg.St.next(st2), Lg.St.next(st1)) && Nat.is_le(R.Stat(st2), R.Stat(st1)) &&
                        I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
                      st2 => &L2:List<&2, U32> -> {FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
                        U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
                        I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
                      Lg.No, Lg.No, {==},
                      +st2 => p2 =>
                        sp.elim(List<&2, U32>,
                          L2 => {FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st1, st2, L2, []) && R.Shrunk(L2, L1) &&
                            U32.is_eq(Lg.St.next(st2), Lg.St.next(st1)) && Nat.is_le(R.Stat(st2), R.Stat(st1)) &&
                            I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
                          &L2:List<&2, U32> -> {FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
                            U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
                            I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
                          p2, +L2 => +hp2 =>
                            +j5 = sp.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st1, st2, L2, []) && R.Shrunk(L2, L1) &&
                              U32.is_eq(Lg.St.next(st2), Lg.St.next(st1)) && Nat.is_le(R.Stat(st2), R.Stat(st1)),
                              I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hp2)
                            +jimg = sp.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st1, st2, L2, []) && R.Shrunk(L2, L1) &&
                              U32.is_eq(Lg.St.next(st2), Lg.St.next(st1)) && Nat.is_le(R.Stat(st2), R.Stat(st1)),
                              I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hp2)
                            +j4 = sp.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st1, st2, L2, []) && R.Shrunk(L2, L1) &&
                              U32.is_eq(Lg.St.next(st2), Lg.St.next(st1)), Nat.is_le(R.Stat(st2), R.Stat(st1)), j5)
                            +jstat = sp.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st1, st2, L2, []) && R.Shrunk(L2, L1) &&
                              U32.is_eq(Lg.St.next(st2), Lg.St.next(st1)), Nat.is_le(R.Stat(st2), R.Stat(st1)), j5)
                            +j3 = sp.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st1, st2, L2, []) && R.Shrunk(L2, L1),
                              U32.is_eq(Lg.St.next(st2), Lg.St.next(st1)), j4)
                            +jnx = sp.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st1, st2, L2, []) && R.Shrunk(L2, L1),
                              U32.is_eq(Lg.St.next(st2), Lg.St.next(st1)), j4)
                            +j2 = sp.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st1, st2, L2, []), R.Shrunk(L2, L1), j3)
                            +jsh = sp.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st1, st2, L2, []), R.Shrunk(L2, L1), j3)
                            +jhh = sp.and_l(FHeap(x, crg, st2, L2, rs, fs, chs), R.Kept(st1, st2, L2, []), j2)
                            +jkp = sp.and_r(FHeap(x, crg, st2, L2, rs, fs, chs), R.Kept(st1, st2, L2, []), j2)
                            +jag = sp.and_l(Hp.Agree(L2, Lg.St.cells(st1), Lg.St.cells(st2)), R.Same(st1, st2, []), jkp)
                            +jsm = sp.and_r(Hp.Agree(L2, Lg.St.cells(st1), Lg.St.cells(st2)), R.Same(st1, st2, []), jkp)
                            +ag02 = Hp.agree.trans(L2, Lg.St.cells(st), Lg.St.cells(st1), Lg.St.cells(st2),
                              sp.agree_sub(L2, L1, Lg.St.cells(st), Lg.St.cells(st1), sp.and_l(R.Live.sub(L2, L1), Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L1)), jsh), hag1),
                              jag)
                            +sm02 = sp.same_trans(st, st1, st2, [], [], [], {==}, {==}, hsm1, jsm)
                            +nx02 = sp.u32_eq_of(Lg.St.next(st2), Lg.St.next(st),
                              Equal.trans(U32, Lg.St.next(st2), Lg.St.next(st1), Lg.St.next(st),
                                sp.u32_cmp_eq(Lg.St.next(st2), Lg.St.next(st1), jnx),
                                sp.u32_cmp_eq(Lg.St.next(st1), Lg.St.next(st), hnx1)))
                            +img02 = sp.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(st1), Lg.St.cells(st2), himg1, jimg)
                            (L2,
                              sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
                                U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)),
                                I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)),
                              sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
                                U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), Nat.is_le(R.Stat(st2), R.Stat(st)),
                              sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L),
                                U32.is_eq(Lg.St.next(st2), Lg.St.next(st)),
                              sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []), R.Shrunk(L2, L),
                              sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs), R.Kept(st, st2, L2, []), jhh,
                                sp.and_i(Hp.Agree(L2, Lg.St.cells(st), Lg.St.cells(st2)), R.Same(st, st2, []), ag02, sm02)),
                                sp.shrunk_trans(L2, L1, L, jsh, hsh1)), nx02),
                                sp.nat_le_trans(R.Stat(st2), R.Stat(st1), R.Stat(st), jstat, hstat1)), img02))),
                      _ => _ => e => e, td2)),
              _ => _ => e => e, td1))


# =============================================================================
# Section 2 (cont.): DecPost, ParamRts, dec_params, assign_params
# =============================================================================

def DecPost(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ws: List<&2, Nat>) -> Bool:
  FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2))

def sp.dec_post_mk(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ws: List<&2, Nat>,
  +hh: {FHeap(x, crg, st2, L2, rs, fs, chs) == True{} : Bool},
  +hk: {R.Kept(st, st2, L2, ws) == True{} : Bool},
  +hsh: {R.Shrunk(L2, L) == True{} : Bool},
  +hnx: {U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool},
  +him: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}) ->
  {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws) == True{} : Bool}:
  sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)),
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)),
  sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), Nat.is_le(R.Stat(st2), R.Stat(st)),
  sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws) && R.Shrunk(L2, L),
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)),
  sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws), R.Shrunk(L2, L),
  sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs), R.Kept(st, st2, L2, ws), hh, hk), hsh), hnx), hst), him)

def sp.dec_post_elim(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ws: List<&2, Nat>, -G: Type,
  +hp: {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws) == True{} : Bool},
  k: @+hh:{FHeap(x, crg, st2, L2, rs, fs, chs) == True{} : Bool} ->
     @+hag:{Hp.Agree(L2, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} ->
     @+hsm:{R.Same(st, st2, ws) == True{} : Bool} ->
     @+hsh:{R.Shrunk(L2, L) == True{} : Bool} ->
     @+hnx:{Lg.St.next(st2) == Lg.St.next(st) : U32} ->
     @+hst:{Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool} ->
     @+him:{I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} -> G) -> G:
  +h5 = sp.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)),
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), hp)
  +him = sp.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)),
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), hp)
  +h4 = sp.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), Nat.is_le(R.Stat(st2), R.Stat(st)), h5)
  +hst = sp.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), Nat.is_le(R.Stat(st2), R.Stat(st)), h5)
  +h3 = sp.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws) && R.Shrunk(L2, L),
    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), h4)
  +hnx = sp.u32_cmp_eq(Lg.St.next(st2), Lg.St.next(st),
    sp.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws) && R.Shrunk(L2, L),
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), h4))
  +h2 = sp.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws), R.Shrunk(L2, L), h3)
  +hsh = sp.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, ws), R.Shrunk(L2, L), h3)
  +hh = sp.and_l(FHeap(x, crg, st2, L2, rs, fs, chs), R.Kept(st, st2, L2, ws), h2)
  +hk = sp.and_r(FHeap(x, crg, st2, L2, rs, fs, chs), R.Kept(st, st2, L2, ws), h2)
  +hag = sp.and_l(Hp.Agree(L2, Lg.St.cells(st), Lg.St.cells(st2)), R.Same(st, st2, ws), hk)
  +hsm = sp.and_r(Hp.Agree(L2, Lg.St.cells(st), Lg.St.cells(st2)), R.Same(st, st2, ws), hk)
  k(hh, hag, hsm, hsh, hnx, hst, him)

def sp.dec_post_refl(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +ws: List<&2, Nat>,
  +hh: {FHeap(x, crg, st, L, rs, fs, chs) == True{} : Bool}) ->
  {DecPost(x, crg, st, st, L, L, rs, fs, chs, ws) == True{} : Bool}:
  sp.dec_post_mk(x, crg, st, st, L, L, rs, fs, chs, ws, hh,
    sp.and_i(Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st)), R.Same(st, st, ws),
      Hp.agree.refl(L, Lg.St.cells(st)), sp.same_refl(st, ws)),
    sp.shrunk_refl(L), sp.u32_eq_refl(Lg.St.next(st)), sp.nat_le_refl(R.Stat(st)),
    sp.img_agree_refl(x, Lg.St.cells(st)))

def sp.dec_post_trans(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L1: List<&2, U32>, +L2: List<&2, U32>,
  +rs1: List<&2, Hp.Rt>, +rs2: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +w1: List<&2, Nat>, +w2: List<&2, Nat>, +w3: List<&2, Nat>,
  +hs1: {sp.has_sub(w1, w3) == True{} : Bool}, +hs2: {sp.has_sub(w2, w3) == True{} : Bool},
  +hp1: {DecPost(x, crg, st, st1, L, L1, rs1, fs, chs, w1) == True{} : Bool},
  +hp2: {DecPost(x, crg, st1, st2, L1, L2, rs2, fs, chs, w2) == True{} : Bool}) ->
  {DecPost(x, crg, st, st2, L, L2, rs2, fs, chs, w3) == True{} : Bool}:
  sp.dec_post_elim(x, crg, st, st1, L, L1, rs1, fs, chs, w1,
    {DecPost(x, crg, st, st2, L, L2, rs2, fs, chs, w3) == True{} : Bool}, hp1,
    +_ => +hag1 => +hsm1 => +hsh1 => +enx1 => +hst1 => +him1 =>
      sp.dec_post_elim(x, crg, st1, st2, L1, L2, rs2, fs, chs, w2,
        {DecPost(x, crg, st, st2, L, L2, rs2, fs, chs, w3) == True{} : Bool}, hp2,
        +hh2 => +hag2 => +hsm2 => +hsh2 => +enx2 => +hst2 => +him2 =>
          +ag02 = Hp.agree.trans(L2, Lg.St.cells(st), Lg.St.cells(st1), Lg.St.cells(st2),
            sp.agree_sub(L2, L1, Lg.St.cells(st), Lg.St.cells(st1),
              sp.and_l(R.Live.sub(L2, L1), Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L1)), hsh2), hag1),
            hag2)
          sp.dec_post_mk(x, crg, st, st2, L, L2, rs2, fs, chs, w3, hh2,
            sp.and_i(Hp.Agree(L2, Lg.St.cells(st), Lg.St.cells(st2)), R.Same(st, st2, w3),
              ag02, sp.same_trans(st, st1, st2, w1, w2, w3, hs1, hs2, hsm1, hsm2)),
            sp.shrunk_trans(L2, L1, L, hsh2, hsh1),
            sp.u32_eq_of(Lg.St.next(st2), Lg.St.next(st), Equal.trans(U32, Lg.St.next(st2), Lg.St.next(st1), Lg.St.next(st), enx2, enx1)),
            sp.nat_le_trans(R.Stat(st2), R.Stat(st1), R.Stat(st), hst2, hst1),
            sp.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(st1), Lg.St.cells(st2), him1, him2))))

# HSt / FHeap / M.set helpers
# ---------------------------

def sp.fheap_set(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat, +v: U32,
  +h: {FHeap(x, crg, st, L, rs, fs, chs) == True{} : Bool}) ->
  {FHeap(x, crg, Lg.St.set(st, r, v), L, rs, fs, chs) == True{} : Bool}:
  %Equal.sym(Cr.Cir.State, HSt(crg, Lg.St.set(st, r, v)), HSt(crg, st), sp.hst_set(crg, st, r, v)) :
    {Hp.H(x, _, L, rs, fs, chs) == True{} : Bool}
  h

def sp.stat_set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {R.Stat(Lg.St.set(st, r, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def sp.nregs_set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.nregs(Lg.St.set(st, r, v)) == Lg.St.nregs(st) : Nat}:
  match st:
    case Cr.Cir.State{regs, _, _, _, _, _, _, _, _, _, _}:
      sp.list_len_set(regs, r, v)

def sp.reg_set_eq(st: Cr.Cir.State, +r: Nat, +v: U32, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), r) == Some{v} : Maybe<&2, U32>}:
  match st hr:
    case Cr.Cir.State{regs, _, _, _, _, _, _, _, _, _, _} hr:
      %sp.nat_eq_refl(r) :
        {List.get(&2, U32, List.set(&2, U32, regs, r, v), r) == Bool.pick(Maybe<&2, U32>, _, Some{v}, List.get(&2, U32, regs, r)) : Maybe<&2, U32>}
      sp.list_get_set(regs, r, v, r, hr)

def sp.reg_set_ne(st: Cr.Cir.State, +r: Nat, +v: U32, +q: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hne: {Nat.is_eq(r, q) == False{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), q) == Lg.Reg(st, q) : Maybe<&2, U32>}:
  match st hr:
    case Cr.Cir.State{regs, _, _, _, _, _, _, _, _, _, _} hr:
      %hne :
        {List.get(&2, U32, List.set(&2, U32, regs, r, v), q) == Bool.pick(Maybe<&2, U32>, _, Some{v}, List.get(&2, U32, regs, q)) : Maybe<&2, U32>}
      sp.list_get_set(regs, r, v, q, hr)

def sp.dec_post_set(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +v: U32, +ws: List<&2, Nat>,
  +hw: {K.Has(ws, r) == True{} : Bool},
  +hh: {FHeap(x, crg, st, L, rs, fs, chs) == True{} : Bool}) ->
  {DecPost(x, crg, st, Lg.St.set(st, r, v), L, L, rs, fs, chs, ws) == True{} : Bool}:
  +st2 = Lg.St.set(st, r, v)
  +ec = Lg.cells.set(st, r, v)
  +en = Lg.next.set(st, r, v)
  +es = sp.stat_set(st, r, v)
  sp.dec_post_mk(x, crg, st, st2, L, L, rs, fs, chs, ws,
    sp.fheap_set(x, crg, st, L, rs, fs, chs, r, v, hh),
    sp.and_i(Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)), R.Same(st, st2, ws),
      (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st), ec) : {Hp.Agree(L, Lg.St.cells(st), _) == True{} : Bool}; Hp.agree.refl(L, Lg.St.cells(st))),
      sp.same_set(st, r, v, ws, hw)),
    sp.shrunk_refl(L),
    sp.u32_eq_of(Lg.St.next(st2), Lg.St.next(st), en),
    (%Equal.sym(Nat, R.Stat(st2), R.Stat(st), es) : {Nat.is_le(_, R.Stat(st)) == True{} : Bool}; sp.nat_le_refl(R.Stat(st))),
    (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st), ec) : {I.ImgOK.agree(x, Lg.St.cells(st), _) == True{} : Bool}; sp.img_agree_refl(x, Lg.St.cells(st))))

def sp.tot_set_seq(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, +s2: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval.in(True{}, e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  t2: Lg.Tot.go(funcs, True{}, s2, Lg.St.set(st, r, v), b, Q, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.set(r, e), s2}, st, b, Q, Lg.No):
  t1 = tot.set.fn(funcs, r, e, st, b, v, he, hr)
  Lg.tot.seq.go(funcs, True{}, Mc.M.set(r, e), s2, st, b, Q, Lg.No,
    Lg.tot.wk.go(funcs, True{}, Mc.M.set(r, e), st, b, b,
      st1 => {st1 == Lg.St.set(st, r, v) : Cr.Cir.State},
      st1 => Lg.Tot.go(funcs, True{}, s2, st1, b, Q, Lg.No), Lg.No, Lg.No, sp.nat_le_refl(b),
      +st1 => +eq1 => (%Equal.sym(Cr.Cir.State, st1, Lg.St.set(st, r, v), eq1) : Lg.Tot.go(funcs, True{}, s2, _, b, Q, Lg.No); t2),
      _ => _ => err => err, t1))

def sp.fheap_rts_swap(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>,
  +pre: List<&2, Hp.Rt>, +a: Hp.Rt, +b: Hp.Rt, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, pre, Con{a, Con{b, rs}}), fs, chs) == True{} : Bool}) ->
  {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, pre, Con{b, Con{a, rs}}), fs, chs) == True{} : Bool}:
  Hp.h.rts_swap(x, HSt(crg, st), L, pre, a, b, rs, fs, chs, h)

def sp.fheap_rts_pull_mid(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>,
  xs: List<&2, Hp.Rt>, +pre: List<&2, Hp.Rt>, +a: Hp.Rt, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, pre, List.append(&2, Hp.Rt, xs, Con{a, rs})), fs, chs) == True{} : Bool}) ->
  {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, pre, Con{a, List.append(&2, Hp.Rt, xs, rs)}), fs, chs) == True{} : Bool}:
  match xs h:
    case Nil{} h:
      h
    case Con{+b, +xr} h:
      +e1 = sp.list_app_assoc(Hp.Rt, pre, [b], List.append(&2, Hp.Rt, xr, Con{a, rs}))
      +h1 : {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, pre, [b]), List.append(&2, Hp.Rt, xr, Con{a, rs})), fs, chs) == True{} : Bool} =
        (%Equal.sym(List<&2, Hp.Rt>, List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, pre, [b]), List.append(&2, Hp.Rt, xr, Con{a, rs})),
          List.append(&2, Hp.Rt, pre, Con{b, List.append(&2, Hp.Rt, xr, Con{a, rs})}), e1) :
          {FHeap(x, crg, st, L, _, fs, chs) == True{} : Bool}; h)
      +h2 = sp.fheap_rts_pull_mid(x, crg, st, L, xr, List.append(&2, Hp.Rt, pre, [b]), a, rs, fs, chs, h1)
      +e2 = sp.list_app_assoc(Hp.Rt, pre, [b], Con{a, List.append(&2, Hp.Rt, xr, rs)})
      +h3 : {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, pre, Con{b, Con{a, List.append(&2, Hp.Rt, xr, rs)}}), fs, chs) == True{} : Bool} =
        (%e2 : {FHeap(x, crg, st, L, _, fs, chs) == True{} : Bool}; h2)
      sp.fheap_rts_swap(x, crg, st, L, pre, b, a, List.append(&2, Hp.Rt, xr, rs), fs, chs, h3)

def sp.fheap_rts_pull_front(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>,
  xs: List<&2, Hp.Rt>, +a: Hp.Rt, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, xs, Con{a, rs}), fs, chs) == True{} : Bool}) ->
  {FHeap(x, crg, st, L, Con{a, List.append(&2, Hp.Rt, xs, rs)}, fs, chs) == True{} : Bool}:
  sp.fheap_rts_pull_mid(x, crg, st, L, xs, [], a, rs, fs, chs, h)

# 2.2: ParamRts & Cg.dec_params
# -----------------------------

def ParamRts.go(+st: Cr.Cir.State, ts: List<&2, Bk.Term>, +i: Nat) -> List<&2, Hp.Rt>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      Con{Hp.Rt{Lg.St.reg(st, i), 0n, t}, ParamRts.go(st, rest, 1n+i)}

def ParamRts(+st: Cr.Cir.State, ts: List<&2, Bk.Term>) -> List<&2, Hp.Rt>:
  ParamRts.go(st, ts, 0n)

def sp.param_rts_app(+st: Cr.Cir.State, xs: List<&2, Bk.Term>, +ys: List<&2, Bk.Term>, +i: Nat) ->
  {ParamRts.go(st, List.append(&2, Bk.Term, xs, ys), i) ==
    List.append(&2, Hp.Rt, ParamRts.go(st, xs, i), ParamRts.go(st, ys, Nat.add(i, List.length(&2, Bk.Term, xs)))) : List<&2, Hp.Rt>}:
  match xs:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(i, 0n), i, N.add_zero(i)) : {ParamRts.go(st, ys, i) == ParamRts.go(st, ys, _) : List<&2, Hp.Rt>}
      {==}
    case Con{+t, +xr}:
      +ih = sp.param_rts_app(st, xr, ys, 1n+i)
      %Equal.sym(Nat, Nat.add(i, 1n+List.length(&2, Bk.Term, xr)), 1n+Nat.add(i, List.length(&2, Bk.Term, xr)),
        N.add_succ_r(i, List.length(&2, Bk.Term, xr))) :
        {Con{Hp.Rt{Lg.St.reg(st, i), 0n, t}, ParamRts.go(st, List.append(&2, Bk.Term, xr, ys), 1n+i)} ==
          Con{Hp.Rt{Lg.St.reg(st, i), 0n, t}, List.append(&2, Hp.Rt, ParamRts.go(st, xr, 1n+i), ParamRts.go(st, ys, _))} : List<&2, Hp.Rt>}
      Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{Lg.St.reg(st, i), 0n, t}, z},
        ParamRts.go(st, List.append(&2, Bk.Term, xr, ys), 1n+i),
        List.append(&2, Hp.Rt, ParamRts.go(st, xr, 1n+i), ParamRts.go(st, ys, Nat.add(1n+i, List.length(&2, Bk.Term, xr)))), ih)

def sp.all_not_has_range(+ws: List<&2, Nat>, n: Nat, +i: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Bool.not(K.Has(ws, i)) && sp.all_not_has_range(ws, p, 1n+i)

def sp.all_not_has_range_nil(n: Nat, +i: Nat) -> {sp.all_not_has_range([], n, i) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      sp.all_not_has_range_nil(p, 1n+i)

def sp.param_rts_same(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  ts: List<&2, Bk.Term>, +i: Nat,
  +hs: {R.Same(st, st2, ws) == True{} : Bool},
  +hd: {sp.all_not_has_range(ws, List.length(&2, Bk.Term, ts), i) == True{} : Bool}) ->
  {ParamRts.go(st2, ts, i) == ParamRts.go(st, ts, i) : List<&2, Hp.Rt>}:
  match ts hd:
    case Nil{} _:
      {==}
    case Con{+t, +tr} hd:
      +hni = sp.not_t(K.Has(ws, i), sp.and_l(Bool.not(K.Has(ws, i)), sp.all_not_has_range(ws, List.length(&2, Bk.Term, tr), 1n+i), hd))
      +hnr = sp.and_r(Bool.not(K.Has(ws, i)), sp.all_not_has_range(ws, List.length(&2, Bk.Term, tr), 1n+i), hd)
      +er = Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Lg.Reg(st2, i), Lg.Reg(st, i),
        sp.same_reg(st, st2, ws, i, hs, hni))
      +et = sp.param_rts_same(st, st2, ws, tr, 1n+i, hs, hnr)
      %Equal.sym(U32, Lg.St.reg(st2, i), Lg.St.reg(st, i), er) :
        {Con{Hp.Rt{_, 0n, t}, ParamRts.go(st2, tr, 1n+i)} == Con{Hp.Rt{Lg.St.reg(st, i), 0n, t}, ParamRts.go(st, tr, 1n+i)} : List<&2, Hp.Rt>}
      Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{Lg.St.reg(st, i), 0n, t}, z},
        ParamRts.go(st2, tr, 1n+i), ParamRts.go(st, tr, 1n+i), et)

def sp.list_snoc_elim(-A: Data, xs: List<&2, A>, +q: Nat, -G: Type,
  +hlen: {List.length(&2, A, xs) == 1n+q : Nat},
  k: @+init:List<&2, A> -> @+last:A ->
     @+eq:{xs == List.append(&2, A, init, [last]) : List<&2, A>} ->
     @+hli:{List.length(&2, A, init) == q : Nat} -> G) -> G:
  match xs hlen:
    case Nil{} hlen:
      K.bool.tf(G, Equal.cong(Nat, Bool, z => Nat.is_eq(0n, z), 0n, 1n+q, hlen))
    case Con{+a, +rest} hlen:
      match rest hlen:
        case Nil{} hlen:
          +eq0 = sp.nat_succ_inj(0n, q, hlen)
          k(Nil{}, a, {==}, eq0)
        case Con{+b, +rr} hlen:
          match q hlen:
            case 0n hlen:
              K.bool.ff(G, Equal.cong(Nat, Bool, z => Nat.is_eq(0n, z), 1n+List.length(&2, A, rr), 0n,
                sp.nat_succ_inj(1n+List.length(&2, A, rr), 0n, hlen)))
            case 1n+qp hlen:
              sp.list_snoc_elim(A, Con{b, rr}, qp, G, sp.nat_succ_inj(1n+List.length(&2, A, rr), 1n+qp, hlen),
                +init => +last => +eqr => +hlr =>
                  k(Con{a, init}, last,
                    Equal.cong(List<&2, A>, List<&2, A>, z => Con{a, z}, Con{b, rr}, List.append(&2, A, init, [last]), eqr),
                    Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, init), qp, hlr)))

def sp.nat_lt_of_le_succ(+a: Nat, +b: Nat, +h: {Nat.is_le(1n+a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  match a b h:
    case 0n 0n h:
      h
    case 0n 1n+_ _:
      {==}
    case 1n+ap 0n h:
      h
    case 1n+ap 1n+bp h:
      sp.nat_lt_of_le_succ(ap, bp, h)

def dec_params.spec(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>,
  k: Nat, pts: List<&2, Bk.Term>, hdecs: DecSupply(k, extra, x), +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hlen: {List.length(&2, Bk.Term, pts) == k : Nat},
  +hnr: {Nat.is_le(k, Lg.St.nregs(st)) == True{} : Bool},
  +hs: {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, ParamRts(st, pts), rs), fs, chs) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cg.Cg.dec_params(k), st, 0n,
    st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, []) == True{} : Bool}, Lg.No):
  match k hlen hnr:
    case 0n hlen _:
      match pts hlen hs:
        case Nil{} _ hs:
          (0n, (L, sp.dec_post_refl(x, crg, st, L, rs, fs, chs, [], hs)))
        case Con{_, +pr} hlen _:
          K.bool.ff(Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.nop(), st, 0n,
            st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, []) == True{} : Bool}, Lg.No),
            Equal.cong(Nat, Bool, z => Nat.is_eq(0n, z), 1n+List.length(&2, Bk.Term, pr), 0n, hlen))
    case 1n+q hlen hnr:
      match hdecs:
        case (hdec, hdecs_r):
          +q0 = q
          sp.list_snoc_elim(Bk.Term, pts, q0,
            Lg.Tot.go(R.Funcs(extra), True{}, Cg.Cg.dec_params(1n+q0), st, 0n,
              st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, []) == True{} : Bool}, Lg.No),
            hlen,
            +init => +last => +epts => +hli =>
              +eapp = Equal.trans(List<&2, Hp.Rt>, ParamRts(st, pts),
                ParamRts(st, List.append(&2, Bk.Term, init, [last])),
                List.append(&2, Hp.Rt, ParamRts(st, init), [Hp.Rt{Lg.St.reg(st, q0), 0n, last}]),
                Equal.cong(List<&2, Bk.Term>, List<&2, Hp.Rt>, z => ParamRts(st, z), pts, List.append(&2, Bk.Term, init, [last]), epts),
                %hli :
                  {ParamRts(st, List.append(&2, Bk.Term, init, [last])) ==
                    List.append(&2, Hp.Rt, ParamRts(st, init), [Hp.Rt{Lg.St.reg(st, _), 0n, last}]) : List<&2, Hp.Rt>}
                sp.param_rts_app(st, init, [last], 0n))
              +hs1 : {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, ParamRts(st, init), [Hp.Rt{Lg.St.reg(st, q0), 0n, last}]), rs), fs, chs) == True{} : Bool} =
                (%eapp : {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, _, rs), fs, chs) == True{} : Bool}; hs)
              +hs2 : {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, ParamRts(st, init), Con{Hp.Rt{Lg.St.reg(st, q0), 0n, last}, rs}), fs, chs) == True{} : Bool} =
                (%sp.list_app_assoc(Hp.Rt, ParamRts(st, init), [Hp.Rt{Lg.St.reg(st, q0), 0n, last}], rs) :
                  {FHeap(x, crg, st, L, _, fs, chs) == True{} : Bool}; hs1)
              +hs3 = sp.fheap_rts_pull_front(x, crg, st, L, ParamRts(st, init), Hp.Rt{Lg.St.reg(st, q0), 0n, last}, rs, fs, chs, hs2)
              +hqlt = sp.nat_lt_of_le_succ(q0, Lg.St.nregs(st), hnr)
              td1 = tot.dec.fn(extra, x, hdec, crg, st, L, List.append(&2, Hp.Rt, ParamRts(st, init), rs), fs, chs,
                q0, Lg.St.reg(st, q0), 0n, last, hs3, Lg.reg.some(st, q0, hqlt))
              Lg.tot.seq.go(R.Funcs(extra), True{}, Mc.M.dec(q0), Cg.Cg.dec_params(q0), st, 0n,
                st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, []) == True{} : Bool}, Lg.No,
                Lg.tot.wk.go(R.Funcs(extra), True{}, Mc.M.dec(q0), st, 0n, 0n,
                  st1 => &L1:List<&2, U32> -> {DecPost(x, crg, st, st1, L, L1, List.append(&2, Hp.Rt, ParamRts(st, init), rs), fs, chs, []) == True{} : Bool},
                  st1 => Lg.Tot.go(R.Funcs(extra), True{}, Cg.Cg.dec_params(q0), st1, 0n,
                    st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, []) == True{} : Bool}, Lg.No),
                  Lg.No, Lg.No, {==},
                  +st1 => p1 =>
                    sp.elim(List<&2, U32>,
                      L1 => {DecPost(x, crg, st, st1, L, L1, List.append(&2, Hp.Rt, ParamRts(st, init), rs), fs, chs, []) == True{} : Bool},
                      Lg.Tot.go(R.Funcs(extra), True{}, Cg.Cg.dec_params(q0), st1, 0n,
                        st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, []) == True{} : Bool}, Lg.No),
                      p1, +L1 => +hp1 =>
                        sp.dec_post_elim(x, crg, st, st1, L, L1, List.append(&2, Hp.Rt, ParamRts(st, init), rs), fs, chs, [],
                          Lg.Tot.go(R.Funcs(extra), True{}, Cg.Cg.dec_params(q0), st1, 0n,
                            st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, []) == True{} : Bool}, Lg.No),
                          hp1,
                          +hh1 => +_ => +hsm1 => +_ => +_ => +_ => +_ =>
                            +ep1 = sp.param_rts_same(st, st1, [], init, 0n, hsm1, sp.all_not_has_range_nil(List.length(&2, Bk.Term, init), 0n))
                            +hh1b : {FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, ParamRts(st1, init), rs), fs, chs) == True{} : Bool} =
                              (%Equal.sym(List<&2, Hp.Rt>, ParamRts(st1, init), ParamRts(st, init), ep1) :
                                {FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, _, rs), fs, chs) == True{} : Bool}; hh1)
                            +hnr1 : {Nat.is_le(q0, Lg.St.nregs(st1)) == True{} : Bool} =
                              %Equal.sym(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), sp.same_nregs(st, st1, [], hsm1)) :
                                {Nat.is_le(q0, _) == True{} : Bool}
                              sp.nat_le_trans(q0, 1n+q0, Lg.St.nregs(st), sp.nat_le_succ(q0), hnr)
                            td2 = dec_params.spec(extra, x, crg, q0, init, hdecs_r, st1, L1, rs, fs, chs, hli, hnr1, hh1b)
                            Lg.tot.wk.go(R.Funcs(extra), True{}, Cg.Cg.dec_params(q0), st1, 0n, 0n,
                              st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st1, st2, L1, L2, rs, fs, chs, []) == True{} : Bool},
                              st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, []) == True{} : Bool},
                              Lg.No, Lg.No, {==},
                              +st2 => p2 =>
                                sp.elim(List<&2, U32>,
                                  L2 => {DecPost(x, crg, st1, st2, L1, L2, rs, fs, chs, []) == True{} : Bool},
                                  &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, []) == True{} : Bool},
                                  p2, +L2 => +hp2 =>
                                    (L2, sp.dec_post_trans(x, crg, st, st1, st2, L, L1, L2,
                                      List.append(&2, Hp.Rt, ParamRts(st, init), rs), rs, fs, chs, [], [], [], {==}, {==}, hp1, hp2))),
                              _ => _ => e => e, td2))),
                  _ => _ => e => e, td1)))

# 2.3: Cg.assign_params
# ---------------------

def RangeNats(n: Nat, +i: Nat) -> List<&2, Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{i, RangeNats(p, 1n+i)}

def RegsGe(rs: List<&2, Nat>, +lo: Nat) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{r, rest}:
      Nat.is_le(lo, r) && RegsGe(rest, lo)

def sp.regs_ge_mono(rs: List<&2, Nat>, +a: Nat, +b: Nat,
  +hab: {Nat.is_le(a, b) == True{} : Bool}, +hg: {RegsGe(rs, b) == True{} : Bool}) ->
  {RegsGe(rs, a) == True{} : Bool}:
  match rs hg:
    case Nil{} _:
      {==}
    case Con{+r, +rr} hg:
      sp.and_i(Nat.is_le(a, r), RegsGe(rr, a),
        sp.nat_le_trans(a, b, r, hab, sp.and_l(Nat.is_le(b, r), RegsGe(rr, b), hg)),
        sp.regs_ge_mono(rr, a, b, hab, sp.and_r(Nat.is_le(b, r), RegsGe(rr, b), hg)))

def sp.has_range_lt(n: Nat, +i: Nat, +r: Nat, +h: {Nat.is_lt(r, i) == True{} : Bool}) ->
  {K.Has(RangeNats(n, i), r) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +hne : {Nat.is_eq(i, r) == False{} : Bool} = (%sp.nat_eq_sym(r, i) : {_ == False{} : Bool}; sp.nat_lt_not_eq(r, i, h))
      +h1 = sp.nat_lt_le(r, i, 1n+i, h, sp.nat_le_succ(i))
      %Equal.sym(Bool, Nat.is_eq(i, r), False{}, hne) : {Bool.or(_, K.Has(RangeNats(p, 1n+i), r)) == False{} : Bool}
      sp.has_range_lt(p, 1n+i, r, h1)

def sp.nat_le_add_r(+a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  %N.add_zero(a) : {Nat.is_le(_, Nat.add(a, b)) == True{} : Bool}
  sp.nat_add_mono(a, a, 0n, b, sp.nat_le_refl(a), sp.nat_le_0(b))

def sp.has_range_ge2(n: Nat, +i: Nat, +r: Nat, +h: {Nat.is_le(Nat.add(i, n), r) == True{} : Bool}) ->
  {K.Has(RangeNats(n, i), r) == False{} : Bool}:
  match n h:
    case 0n _:
      {==}
    case 1n+p h:
      +p0 = p
      +h1 : {Nat.is_le(1n+Nat.add(i, p0), r) == True{} : Bool} = (%N.add_succ_r(i, p0) : {Nat.is_le(_, r) == True{} : Bool}; h)
      +hlt = sp.nat_lt_le(i, 1n+Nat.add(i, p0), r, sp.nat_lt_of_le_succ(i, 1n+Nat.add(i, p0), sp.nat_le_add_r(i, p0)), h1)
      +hne = sp.nat_lt_not_eq(i, r, hlt)
      %Equal.sym(Bool, Nat.is_eq(i, r), False{}, hne) : {Bool.or(_, K.Has(RangeNats(p0, 1n+i), r)) == False{} : Bool}
      sp.has_range_ge2(p0, 1n+i, r, h1)

def sp.disj_ge_range(rs: List<&2, Nat>, +i: Nat, +n: Nat, +hg: {RegsGe(rs, Nat.add(i, n)) == True{} : Bool}) ->
  {sp.disj(rs, RangeNats(n, i)) == True{} : Bool}:
  match rs hg:
    case Nil{} _:
      {==}
    case Con{+r, +rr} hg:
      +hr = sp.and_l(Nat.is_le(Nat.add(i, n), r), RegsGe(rr, Nat.add(i, n)), hg)
      +hrr = sp.and_r(Nat.is_le(Nat.add(i, n), r), RegsGe(rr, Nat.add(i, n)), hg)
      sp.and_i(Bool.not(K.Has(RangeNats(n, i), r)), sp.disj(rr, RangeNats(n, i)),
        (%Equal.sym(Bool, K.Has(RangeNats(n, i), r), False{}, sp.has_range_ge2(n, i, r, hr)) : {Bool.not(_) == True{} : Bool}; {==}),
        sp.disj_ge_range(rr, i, n, hrr))

def sp.nat_lt_of_add_succ(+i: Nat, +p: Nat, +n: Nat, +h: {Nat.is_le(Nat.add(i, 1n+p), n) == True{} : Bool}) ->
  {Nat.is_lt(i, n) == True{} : Bool}:
  +h1 : {Nat.is_le(1n+Nat.add(i, p), n) == True{} : Bool} = (%N.add_succ_r(i, p) : {Nat.is_le(_, n) == True{} : Bool}; h)
  sp.nat_lt_le(i, 1n+Nat.add(i, p), n, sp.nat_lt_of_le_succ(i, 1n+Nat.add(i, p), sp.nat_le_add_r(i, p)), h1)

def assign_params.spec(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>,
  rs: List<&2, Nat>, ts: List<&2, Bk.Term>, +i: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rts: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hlen: {List.length(&2, Nat, rs) == List.length(&2, Bk.Term, ts) : Nat},
  +hin: {AllRegIn(st, rs) == True{} : Bool},
  +hge: {RegsGe(rs, Nat.add(i, List.length(&2, Nat, rs))) == True{} : Bool},
  +hnr: {Nat.is_le(Nat.add(i, List.length(&2, Nat, rs)), Lg.St.nregs(st)) == True{} : Bool},
  +hs: {FHeap(x, crg, st, L, rts, fs, chs) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Cg.Cg.assign_params(rs, i), st, 0n,
    st2 => {DecPost(x, crg, st, st2, L, L, rts, fs, chs, RangeNats(List.length(&2, Nat, rs), i)) == True{} : Bool} &
      {ParamRts.go(st2, ts, i) == OwnRts(st, rs, ts) : List<&2, Hp.Rt>}, Lg.No):
  match rs ts hlen hin hge hnr:
    case Nil{} Nil{} _ _ _ _:
      (0n, (sp.dec_post_refl(x, crg, st, L, rts, fs, chs, [], hs), {==}))
    case Nil{} Con{+t0, +tr} hlen _ _ _:
      K.bool.tf(Lg.Tot.go(funcs, True{}, Mc.M.nop(), st, 0n,
        st2 => {DecPost(x, crg, st, st2, L, L, rts, fs, chs, []) == True{} : Bool} &
          {ParamRts.go(st2, Con{t0, tr}, i) == Nil{} : List<&2, Hp.Rt>}, Lg.No),
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 1n+List.length(&2, Bk.Term, tr), hlen))
    case Con{r0, +rr} Nil{} hlen _ _ _:
      K.bool.ff(Lg.Tot.go(funcs, True{}, Cg.Cg.assign_params(Con{r0, rr}, i), st, 0n,
        st2 => {DecPost(x, crg, st, st2, L, L, rts, fs, chs, RangeNats(1n+List.length(&2, Nat, rr), i)) == True{} : Bool} &
          {Nil{} == OwnRts(st, Con{r0, rr}, Nil{}) : List<&2, Hp.Rt>}, Lg.No),
        Equal.cong(Nat, Bool, z => Nat.is_eq(0n, z), 1n+List.length(&2, Nat, rr), 0n, hlen))
    case Con{+r, +rr} Con{+t, +tr} hlen hin hge hnr:
      +hr = sp.and_l(Nat.is_lt(r, Lg.St.nregs(st)), AllRegIn(st, rr), hin)
      +hrr = sp.and_r(Nat.is_lt(r, Lg.St.nregs(st)), AllRegIn(st, rr), hin)
      +hlen_r = sp.nat_succ_inj(List.length(&2, Nat, rr), List.length(&2, Bk.Term, tr), hlen)
      +hilt = sp.nat_lt_of_add_succ(i, List.length(&2, Nat, rr), Lg.St.nregs(st), hnr)
      +rv = Lg.St.reg(st, r)
      +hgr = Lg.reg.some(st, r, hr)
      +st1 = Lg.St.set(st, i, rv)
      +hs1 = sp.fheap_set(x, crg, st, L, rts, fs, chs, i, rv, hs)
      +hrr1 = sp.all_reg_in_eq(st, st1, rr, sp.nregs_set(st, i, rv), hrr)
      +eadd = N.add_succ_r(i, List.length(&2, Nat, rr))
      +hge_r0 = sp.and_r(Nat.is_le(Nat.add(i, 1n+List.length(&2, Nat, rr)), r), RegsGe(rr, Nat.add(i, 1n+List.length(&2, Nat, rr))), hge)
      +hge_r : {RegsGe(rr, Nat.add(1n+i, List.length(&2, Nat, rr))) == True{} : Bool} = (%eadd : {RegsGe(rr, _) == True{} : Bool}; hge_r0)
      +hnr_r : {Nat.is_le(Nat.add(1n+i, List.length(&2, Nat, rr)), Lg.St.nregs(st1)) == True{} : Bool} =
        %Equal.sym(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), sp.nregs_set(st, i, rv)) : {Nat.is_le(Nat.add(1n+i, List.length(&2, Nat, rr)), _) == True{} : Bool}
        (%eadd : {Nat.is_le(_, Lg.St.nregs(st)) == True{} : Bool}; hnr)
      +hws1 = sp.or_l(Nat.is_eq(i, i), K.Has(RangeNats(List.length(&2, Nat, rr), 1n+i), i), sp.nat_eq_refl(i))
      +hp1 = sp.dec_post_set(x, crg, st, L, rts, fs, chs, i, rv, Con{i, RangeNats(List.length(&2, Nat, rr), 1n+i)}, hws1, hs)
      t2 = assign_params.spec(funcs, x, crg, rr, tr, 1n+i, st1, L, rts, fs, chs, hlen_r, hrr1, hge_r, hnr_r, hs1)
      sp.tot_set_seq(funcs, i, Mc.M.g(r), Cg.Cg.assign_params(rr, 1n+i), st, 0n,
        st2 => {DecPost(x, crg, st, st2, L, L, rts, fs, chs, Con{i, RangeNats(List.length(&2, Nat, rr), 1n+i)}) == True{} : Bool} &
          {ParamRts.go(st2, Con{t, tr}, i) == OwnRts(st, Con{r, rr}, Con{t, tr}) : List<&2, Hp.Rt>},
        rv, sp.eval_get(st, r, rv, hgr), hilt,
        Lg.tot.wk.go(funcs, True{}, Cg.Cg.assign_params(rr, 1n+i), st1, 0n, 0n,
          st2 => {DecPost(x, crg, st1, st2, L, L, rts, fs, chs, RangeNats(List.length(&2, Nat, rr), 1n+i)) == True{} : Bool} &
            {ParamRts.go(st2, tr, 1n+i) == OwnRts(st1, rr, tr) : List<&2, Hp.Rt>},
          st2 => {DecPost(x, crg, st, st2, L, L, rts, fs, chs, Con{i, RangeNats(List.length(&2, Nat, rr), 1n+i)}) == True{} : Bool} &
            {ParamRts.go(st2, Con{t, tr}, i) == OwnRts(st, Con{r, rr}, Con{t, tr}) : List<&2, Hp.Rt>},
          Lg.No, Lg.No, {==},
          +st2 => p2 =>
            sp.pair_elim(
              {DecPost(x, crg, st1, st2, L, L, rts, fs, chs, RangeNats(List.length(&2, Nat, rr), 1n+i)) == True{} : Bool},
              {ParamRts.go(st2, tr, 1n+i) == OwnRts(st1, rr, tr) : List<&2, Hp.Rt>},
              {DecPost(x, crg, st, st2, L, L, rts, fs, chs, Con{i, RangeNats(List.length(&2, Nat, rr), 1n+i)}) == True{} : Bool} &
                {ParamRts.go(st2, Con{t, tr}, i) == OwnRts(st, Con{r, rr}, Con{t, tr}) : List<&2, Hp.Rt>},
              p2, +hp2 => +epr2 =>
                +w_full : List<&2, Nat> = Con{i, RangeNats(List.length(&2, Nat, rr), 1n+i)}
                +w_tail : List<&2, Nat> = RangeNats(List.length(&2, Nat, rr), 1n+i)
                +hsub2 = sp.has_sub_cons_r(w_tail, i, w_tail, sp.has_sub_refl(w_tail))
                +hp02 = sp.dec_post_trans(x, crg, st, st1, st2, L, L, L, rts, rts, fs, chs, w_full, w_tail, w_full,
                  sp.has_sub_refl(w_full), hsub2, hp1, hp2)
                +hsm2 = sp.dec_post_elim(x, crg, st1, st2, L, L, rts, fs, chs, w_tail, {R.Same(st1, st2, w_tail) == True{} : Bool}, hp2,
                  +_ => +_ => +h => +_ => +_ => +_ => +_ => h)
                +hi_not = sp.has_range_lt(List.length(&2, Nat, rr), 1n+i, i, sp.nat_lt_of_le_succ(i, 1n+i, sp.nat_le_refl(i)))
                +eri2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, i), Lg.Reg(st1, i), Some{rv},
                  sp.same_reg(st1, st2, w_tail, i, hsm2, hi_not), sp.reg_set_eq(st, i, rv, hilt))
                +ei2 = Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Lg.Reg(st2, i), Some{rv}, eri2)
                +hsm1 = sp.same_set(st, i, rv, [i], sp.or_l(Nat.is_eq(i, i), False{}, sp.nat_eq_refl(i)))
                +hd_rr = sp.disj_ge_range(rr, i, 1n,
                  sp.regs_ge_mono(rr, Nat.add(i, 1n), Nat.add(i, 1n+List.length(&2, Nat, rr)),
                    sp.nat_add_mono(i, i, 1n, 1n+List.length(&2, Nat, rr), sp.nat_le_refl(i), sp.nat_le_0(List.length(&2, Nat, rr))),
                    hge_r0))
                +eown1 = sp.own_rts_same(st, st1, [i], rr, tr, hsm1, hd_rr)
                +epr_full = Equal.trans(List<&2, Hp.Rt>, ParamRts.go(st2, tr, 1n+i), OwnRts(st1, rr, tr), OwnRts(st, rr, tr), epr2, eown1)
                (hp02,
                  %Equal.sym(U32, Lg.St.reg(st2, i), rv, ei2) :
                    {Con{Hp.Rt{_, 0n, t}, ParamRts.go(st2, tr, 1n+i)} == Con{Hp.Rt{rv, 0n, t}, OwnRts(st, rr, tr)} : List<&2, Hp.Rt>}
                  Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{rv, 0n, t}, z},
                    ParamRts.go(st2, tr, 1n+i), OwnRts(st, rr, tr), epr_full))),
          _ => _ => e => e, t2))

# =============================================================================
# Section 3: Cg.ret_val, Cg.ret_eval, Cg.stuck, Cg.bail (loop == 0)
# =============================================================================

def sp.nat_le_add_l(a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      sp.nat_le_refl(b)
    case 1n+ap:
      +ap0 = ap
      sp.nat_le_trans(b, Nat.add(ap0, b), 1n+Nat.add(ap0, b), sp.nat_le_add_l(ap0, b), sp.nat_le_succ(Nat.add(ap0, b)))

def sp.nat_add_lt_r(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}:
  match a b h:
    case 0n 0n h:
      K.bool.ff({Nat.is_lt(c, c) == True{} : Bool}, h)
    case 0n 1n+bp _:
      +bp0 = bp
      sp.nat_lt_of_le_succ(c, 1n+Nat.add(bp0, c), sp.nat_le_add_l(bp0, c))
    case 1n+ap 0n h:
      K.bool.ff({Nat.is_lt(1n+Nat.add(ap, c), c) == True{} : Bool}, h)
    case 1n+ap 1n+bp h:
      sp.nat_add_lt_r(ap, bp, c, h)

def sp.nat_lt_k_of_first(+j: Nat, +k: Nat, +n: Nat,
  +hj: {Nat.is_lt(j, 7n) == True{} : Bool},
  +hn: {Nat.is_le(Cg.Cg.r.first(k), n) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(j, k), n) == True{} : Bool}:
  sp.nat_lt_le(Nat.add(j, k), Nat.add(7n, k), n, sp.nat_add_lt_r(j, 7n, k, hj), hn)

def sp.nat_eq_add_k(a: Nat, b: Nat, +k: Nat) -> {Nat.is_eq(Nat.add(a, k), Nat.add(b, k)) == Nat.is_eq(a, b) : Bool}:
  match a b:
    case 0n 0n:
      sp.nat_eq_refl(k)
    case 0n 1n+bp:
      +bp0 = bp
      sp.nat_lt_not_eq(k, 1n+Nat.add(bp0, k),
        sp.nat_lt_of_le_succ(k, 1n+Nat.add(bp0, k), sp.nat_le_add_l(bp0, k)))
    case 1n+ap 0n:
      +ap0 = ap
      %sp.nat_eq_sym(k, 1n+Nat.add(ap0, k)) : {_ == False{} : Bool}
      sp.nat_lt_not_eq(k, 1n+Nat.add(ap0, k),
        sp.nat_lt_of_le_succ(k, 1n+Nat.add(ap0, k), sp.nat_le_add_l(ap0, k)))
    case 1n+ap 1n+bp:
      sp.nat_eq_add_k(ap, bp, k)

def sp.set_two_fin(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>,
  +k: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +sv: U32,
  +hnr: {Nat.is_le(Cg.Cg.r.first(k), Lg.St.nregs(st)) == True{} : Bool},
  +hh: {FHeap(x, crg, st, L, rs, fs, chs) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.set(Cg.Cg.r.st(k), Mc.M.c(sv)), Mc.M.set(Cg.Cg.r.cont(k), Mc.M.c(0))]),
    st, 0n,
    st2 => {DecPost(x, crg, st, st2, L, L, rs, fs, chs, [Cg.Cg.r.st(k), Cg.Cg.r.cont(k)]) == True{} : Bool} &
      {Lg.Reg(st2, Cg.Cg.r.st(k)) == Some{sv} : Maybe<&2, U32>} &
      {Lg.Reg(st2, Cg.Cg.r.cont(k)) == Some{0} : Maybe<&2, U32>}, Lg.No):
  +rst = Cg.Cg.r.st(k)
  +rcont = Cg.Cg.r.cont(k)
  +ws : List<&2, Nat> = [rst, rcont]
  +hlt_st = sp.nat_lt_k_of_first(0n, k, Lg.St.nregs(st), {==}, hnr)
  +st1 = Lg.St.set(st, rst, sv)
  +hlt_cont : {Nat.is_lt(rcont, Lg.St.nregs(st1)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), sp.nregs_set(st, rst, sv)) : {Nat.is_lt(rcont, _) == True{} : Bool}
    sp.nat_lt_k_of_first(2n, k, Lg.St.nregs(st), {==}, hnr)
  +hh1 = sp.fheap_set(x, crg, st, L, rs, fs, chs, rst, sv, hh)
  +hp1 = sp.dec_post_set(x, crg, st, L, rs, fs, chs, rst, sv, ws, sp.or_l(Nat.is_eq(rst, rst), K.Has([rcont], rst), sp.nat_eq_refl(rst)), hh)
  +st2 = Lg.St.set(st1, rcont, 0)
  +hp2 = sp.dec_post_set(x, crg, st1, L, rs, fs, chs, rcont, 0, ws,
    sp.or_r(Nat.is_eq(rst, rcont), K.Has([rcont], rcont), sp.or_l(Nat.is_eq(rcont, rcont), False{}, sp.nat_eq_refl(rcont))), hh1)
  +hp02 = sp.dec_post_trans(x, crg, st, st1, st2, L, L, L, rs, rs, fs, chs, ws, ws, ws, sp.has_sub_refl(ws), sp.has_sub_refl(ws), hp1, hp2)
  +hne : {Nat.is_eq(rcont, rst) == False{} : Bool} = sp.nat_eq_add_k(2n, 0n, k)
  +est2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, rst), Lg.Reg(st1, rst), Some{sv},
    sp.reg_set_ne(st1, rcont, 0, rst, hlt_cont, hne), sp.reg_set_eq(st, rst, sv, hlt_st))
  +econt2 = sp.reg_set_eq(st1, rcont, 0, hlt_cont)
  sp.tot_set_seq(funcs, rst, Mc.M.c(sv), Mc.M.do([Mc.M.set(rcont, Mc.M.c(0))]), st, 0n,
    s => {DecPost(x, crg, st, s, L, L, rs, fs, chs, ws) == True{} : Bool} &
      {Lg.Reg(s, rst) == Some{sv} : Maybe<&2, U32>} & {Lg.Reg(s, rcont) == Some{0} : Maybe<&2, U32>},
    sv, {==}, hlt_st,
    sp.tot_set_seq(funcs, rcont, Mc.M.c(0), Mc.M.nop(), st1, 0n,
      s => {DecPost(x, crg, st, s, L, L, rs, fs, chs, ws) == True{} : Bool} &
        {Lg.Reg(s, rst) == Some{sv} : Maybe<&2, U32>} & {Lg.Reg(s, rcont) == Some{0} : Maybe<&2, U32>},
      0, {==}, hlt_cont,
      (0n, (hp02, (est2, econt2)))))

def sp.dec_then_set2(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>,
  +k: Nat, +owned: List<&2, Nat>, +ots: List<&2, Bk.Term>, +pts: List<&2, Bk.Term>,
  hdecs_o: DecSupply(List.length(&2, Nat, owned), extra, x), hdecs_p: DecSupply(k, extra, x),
  +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +sv: U32,
  +hlen_o: {List.length(&2, Nat, owned) == List.length(&2, Bk.Term, ots) : Nat},
  +hlen_p: {List.length(&2, Bk.Term, pts) == k : Nat},
  +hin_o: {AllRegIn(st, owned) == True{} : Bool},
  +hnr: {Nat.is_le(Cg.Cg.r.first(k), Lg.St.nregs(st)) == True{} : Bool},
  +hs: {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, OwnRts(st, owned, ots),
    List.append(&2, Hp.Rt, ParamRts(st, pts), rs)), fs, chs) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{},
    Mc.M.do([Cg.Cg.dec_list(owned), Cg.Cg.dec_params(k),
      Mc.M.set(Cg.Cg.r.st(k), Mc.M.c(sv)), Mc.M.set(Cg.Cg.r.cont(k), Mc.M.c(0))]),
    st, 0n,
    st2 => &L2:List<&2, U32> ->
      {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, [Cg.Cg.r.st(k), Cg.Cg.r.cont(k)]) == True{} : Bool} &
      {Lg.Reg(st2, Cg.Cg.r.st(k)) == Some{sv} : Maybe<&2, U32>} &
      {Lg.Reg(st2, Cg.Cg.r.cont(k)) == Some{0} : Maybe<&2, U32>}, Lg.No):
  +rst = Cg.Cg.r.st(k)
  +rcont = Cg.Cg.r.cont(k)
  +ws : List<&2, Nat> = [rst, rcont]
  +fin_s = Mc.M.do([Mc.M.set(rst, Mc.M.c(sv)), Mc.M.set(rcont, Mc.M.c(0))])
  +rest_s = Mc.M.do([Cg.Cg.dec_params(k), Mc.M.set(rst, Mc.M.c(sv)), Mc.M.set(rcont, Mc.M.c(0))])
  t1 = dec_list.spec(extra, x, crg, owned, ots, hdecs_o, st, L, List.append(&2, Hp.Rt, ParamRts(st, pts), rs), fs, chs, hlen_o, hin_o, hs)
  Lg.tot.seq.go(R.Funcs(extra), True{}, Cg.Cg.dec_list(owned), rest_s, st, 0n,
    st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws) == True{} : Bool} &
      {Lg.Reg(st2, rst) == Some{sv} : Maybe<&2, U32>} & {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>}, Lg.No,
    Lg.tot.wk.go(R.Funcs(extra), True{}, Cg.Cg.dec_list(owned), st, 0n, 0n,
      st1 => &L1:List<&2, U32> -> {DecPost(x, crg, st, st1, L, L1, List.append(&2, Hp.Rt, ParamRts(st, pts), rs), fs, chs, []) == True{} : Bool},
      st1 => Lg.Tot.go(R.Funcs(extra), True{}, rest_s, st1, 0n,
        st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws) == True{} : Bool} &
          {Lg.Reg(st2, rst) == Some{sv} : Maybe<&2, U32>} & {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>}, Lg.No),
      Lg.No, Lg.No, {==},
      +st1 => p1 =>
        sp.elim(List<&2, U32>,
          L1 => {DecPost(x, crg, st, st1, L, L1, List.append(&2, Hp.Rt, ParamRts(st, pts), rs), fs, chs, []) == True{} : Bool},
          Lg.Tot.go(R.Funcs(extra), True{}, rest_s, st1, 0n,
            st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws) == True{} : Bool} &
              {Lg.Reg(st2, rst) == Some{sv} : Maybe<&2, U32>} & {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>}, Lg.No),
          p1, +L1 => +hp1 =>
            sp.dec_post_elim(x, crg, st, st1, L, L1, List.append(&2, Hp.Rt, ParamRts(st, pts), rs), fs, chs, [],
              Lg.Tot.go(R.Funcs(extra), True{}, rest_s, st1, 0n,
                st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws) == True{} : Bool} &
                  {Lg.Reg(st2, rst) == Some{sv} : Maybe<&2, U32>} & {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>}, Lg.No),
              hp1,
              +hh1 => +_ => +hsm1 => +_ => +_ => +_ => +_ =>
                +ep1 = sp.param_rts_same(st, st1, [], pts, 0n, hsm1, sp.all_not_has_range_nil(List.length(&2, Bk.Term, pts), 0n))
                +hh1b : {FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, ParamRts(st1, pts), rs), fs, chs) == True{} : Bool} =
                  (%Equal.sym(List<&2, Hp.Rt>, ParamRts(st1, pts), ParamRts(st, pts), ep1) :
                    {FHeap(x, crg, st1, L1, List.append(&2, Hp.Rt, _, rs), fs, chs) == True{} : Bool}; hh1)
                +hnr1 : {Nat.is_le(Cg.Cg.r.first(k), Lg.St.nregs(st1)) == True{} : Bool} =
                  %Equal.sym(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), sp.same_nregs(st, st1, [], hsm1)) :
                    {Nat.is_le(Cg.Cg.r.first(k), _) == True{} : Bool}
                  hnr
                +hk1 = sp.nat_le_trans(k, Cg.Cg.r.first(k), Lg.St.nregs(st1), sp.nat_le_add_l(7n, k), hnr1)
                t2 = dec_params.spec(extra, x, crg, k, pts, hdecs_p, st1, L1, rs, fs, chs, hlen_p, hk1, hh1b)
                Lg.tot.seq.go(R.Funcs(extra), True{}, Cg.Cg.dec_params(k), fin_s, st1, 0n,
                  st3 => &L3:List<&2, U32> -> {DecPost(x, crg, st, st3, L, L3, rs, fs, chs, ws) == True{} : Bool} &
                    {Lg.Reg(st3, rst) == Some{sv} : Maybe<&2, U32>} & {Lg.Reg(st3, rcont) == Some{0} : Maybe<&2, U32>}, Lg.No,
                  Lg.tot.wk.go(R.Funcs(extra), True{}, Cg.Cg.dec_params(k), st1, 0n, 0n,
                    st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st1, st2, L1, L2, rs, fs, chs, []) == True{} : Bool},
                    st2 => Lg.Tot.go(R.Funcs(extra), True{}, fin_s, st2, 0n,
                      st3 => &L3:List<&2, U32> -> {DecPost(x, crg, st, st3, L, L3, rs, fs, chs, ws) == True{} : Bool} &
                        {Lg.Reg(st3, rst) == Some{sv} : Maybe<&2, U32>} & {Lg.Reg(st3, rcont) == Some{0} : Maybe<&2, U32>}, Lg.No),
                    Lg.No, Lg.No, {==},
                    +st2 => p2 =>
                      sp.elim(List<&2, U32>,
                        L2 => {DecPost(x, crg, st1, st2, L1, L2, rs, fs, chs, []) == True{} : Bool},
                        Lg.Tot.go(R.Funcs(extra), True{}, fin_s, st2, 0n,
                          st3 => &L3:List<&2, U32> -> {DecPost(x, crg, st, st3, L, L3, rs, fs, chs, ws) == True{} : Bool} &
                            {Lg.Reg(st3, rst) == Some{sv} : Maybe<&2, U32>} & {Lg.Reg(st3, rcont) == Some{0} : Maybe<&2, U32>}, Lg.No),
                        p2, +L2 => +hp2 =>
                          +hp02 = sp.dec_post_trans(x, crg, st, st1, st2, L, L1, L2,
                            List.append(&2, Hp.Rt, ParamRts(st, pts), rs), rs, fs, chs, [], [], [], {==}, {==}, hp1, hp2)
                          sp.dec_post_elim(x, crg, st, st2, L, L2, rs, fs, chs, [],
                            Lg.Tot.go(R.Funcs(extra), True{}, fin_s, st2, 0n,
                              st3 => &L3:List<&2, U32> -> {DecPost(x, crg, st, st3, L, L3, rs, fs, chs, ws) == True{} : Bool} &
                                {Lg.Reg(st3, rst) == Some{sv} : Maybe<&2, U32>} & {Lg.Reg(st3, rcont) == Some{0} : Maybe<&2, U32>}, Lg.No),
                            hp02,
                            +hh2 => +_ => +hsm2 => +_ => +_ => +_ => +_ =>
                              +hnr2 : {Nat.is_le(Cg.Cg.r.first(k), Lg.St.nregs(st2)) == True{} : Bool} =
                                %Equal.sym(Nat, Lg.St.nregs(st2), Lg.St.nregs(st), sp.same_nregs(st, st2, [], hsm2)) :
                                  {Nat.is_le(Cg.Cg.r.first(k), _) == True{} : Bool}
                                hnr
                              t3 = sp.set_two_fin(R.Funcs(extra), x, crg, k, st2, L2, rs, fs, chs, sv, hnr2, hh2)
                              Lg.tot.wk.go(R.Funcs(extra), True{}, fin_s, st2, 0n, 0n,
                                st3 => {DecPost(x, crg, st2, st3, L2, L2, rs, fs, chs, ws) == True{} : Bool} &
                                  {Lg.Reg(st3, rst) == Some{sv} : Maybe<&2, U32>} & {Lg.Reg(st3, rcont) == Some{0} : Maybe<&2, U32>},
                                st3 => &L3:List<&2, U32> -> {DecPost(x, crg, st, st3, L, L3, rs, fs, chs, ws) == True{} : Bool} &
                                  {Lg.Reg(st3, rst) == Some{sv} : Maybe<&2, U32>} & {Lg.Reg(st3, rcont) == Some{0} : Maybe<&2, U32>},
                                Lg.No, Lg.No, {==},
                                +st3 => p3 =>
                                  sp.pair_elim(
                                    {DecPost(x, crg, st2, st3, L2, L2, rs, fs, chs, ws) == True{} : Bool},
                                    {Lg.Reg(st3, rst) == Some{sv} : Maybe<&2, U32>} & {Lg.Reg(st3, rcont) == Some{0} : Maybe<&2, U32>},
                                    &L3:List<&2, U32> -> {DecPost(x, crg, st, st3, L, L3, rs, fs, chs, ws) == True{} : Bool} &
                                      {Lg.Reg(st3, rst) == Some{sv} : Maybe<&2, U32>} & {Lg.Reg(st3, rcont) == Some{0} : Maybe<&2, U32>},
                                    p3, +hp3 => er3 =>
                                      (L2, (sp.dec_post_trans(x, crg, st, st2, st3, L, L2, L2, rs, rs, fs, chs, [], ws, ws, {==}, sp.has_sub_refl(ws), hp02, hp3), er3))),
                                _ => _ => e => e, t3))),
                    _ => _ => e => e, t2)))),
      _ => _ => e => e, t1))

# 3.1: Cg.stuck
# -------------

def stuck.spec(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>,
  +k: Nat, +owned: List<&2, Nat>, +ots: List<&2, Bk.Term>, +pts: List<&2, Bk.Term>,
  hdecs_o: DecSupply(List.length(&2, Nat, owned), extra, x), hdecs_p: DecSupply(k, extra, x),
  +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hlen_o: {List.length(&2, Nat, owned) == List.length(&2, Bk.Term, ots) : Nat},
  +hlen_p: {List.length(&2, Bk.Term, pts) == k : Nat},
  +hin_o: {AllRegIn(st, owned) == True{} : Bool},
  +hnr: {Nat.is_le(Cg.Cg.r.first(k), Lg.St.nregs(st)) == True{} : Bool},
  +hs: {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, OwnRts(st, owned, ots),
    List.append(&2, Hp.Rt, ParamRts(st, pts), rs)), fs, chs) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cg.Cg.stuck(k, owned), st, 0n,
    st2 => &L2:List<&2, U32> ->
      {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, [Cg.Cg.r.st(k), Cg.Cg.r.cont(k)]) == True{} : Bool} &
      {Lg.Reg(st2, Cg.Cg.r.st(k)) == Some{3} : Maybe<&2, U32>} &
      {Lg.Reg(st2, Cg.Cg.r.cont(k)) == Some{0} : Maybe<&2, U32>}, Lg.No):
  sp.dec_then_set2(extra, x, crg, k, owned, ots, pts, hdecs_o, hdecs_p, st, L, rs, fs, chs, 3,
    hlen_o, hlen_p, hin_o, hnr, hs)

# 3.2 & 3.3: Cg.ret_val & Cg.ret_eval
# -----------------------------------

def sp.all_not_has_single_lt(+r: Nat, n: Nat, +i: Nat, +h: {Nat.is_le(Nat.add(i, n), r) == True{} : Bool}) ->
  {sp.all_not_has_range([r], n, i) == True{} : Bool}:
  match n h:
    case 0n _:
      {==}
    case 1n+p h:
      +p0 = p
      +h1 : {Nat.is_le(1n+Nat.add(i, p0), r) == True{} : Bool} = (%N.add_succ_r(i, p0) : {Nat.is_le(_, r) == True{} : Bool}; h)
      +hlt = sp.nat_lt_le(i, 1n+Nat.add(i, p0), r, sp.nat_lt_of_le_succ(i, 1n+Nat.add(i, p0), sp.nat_le_add_r(i, p0)), h1)
      +hne : {Nat.is_eq(r, i) == False{} : Bool} = (%sp.nat_eq_sym(i, r) : {_ == False{} : Bool}; sp.nat_lt_not_eq(i, r, hlt))
      +hhas : {K.Has([r], i) == False{} : Bool} = (%Equal.sym(Bool, Nat.is_eq(r, i), False{}, hne) : {Bool.or(_, False{}) == False{} : Bool}; {==})
      sp.and_i(Bool.not(K.Has([r], i)), sp.all_not_has_range([r], p0, 1n+i),
        (%Equal.sym(Bool, K.Has([r], i), False{}, hhas) : {Bool.not(_) == True{} : Bool}; {==}),
        sp.all_not_has_single_lt(r, p0, 1n+i, h1))

def sp.disj_single_not_has(rs: List<&2, Nat>, +r: Nat, +h: {K.Has(rs, r) == False{} : Bool}) ->
  {sp.disj(rs, [r]) == True{} : Bool}:
  match rs h:
    case Nil{} _:
      {==}
    case Con{+x, +rr} h:
      +hne = K.bool.case(Nat.is_eq(x, r), {Nat.is_eq(x, r) == False{} : Bool},
        +ht => K.bool.tf({Nat.is_eq(x, r) == False{} : Bool}, (%ht : {Bool.or(_, K.Has(rr, r)) == False{} : Bool}; h)),
        +hf => hf)
      +hrr : {K.Has(rr, r) == False{} : Bool} = (%hne : {Bool.or(_, K.Has(rr, r)) == False{} : Bool}; h)
      +hne2 : {Nat.is_eq(r, x) == False{} : Bool} = (%sp.nat_eq_sym(x, r) : {_ == False{} : Bool}; hne)
      +hnot : {Bool.not(K.Has([r], x)) == True{} : Bool} =
        %Equal.sym(Bool, Nat.is_eq(r, x), False{}, hne2) : {Bool.not(Bool.or(_, False{})) == True{} : Bool}
        {==}
      sp.and_i(Bool.not(K.Has([r], x)), sp.disj(rr, [r]), hnot, sp.disj_single_not_has(rr, r, hrr))

def sp.ret_common(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>,
  +k: Nat, +owned: List<&2, Nat>, +ots: List<&2, Bk.Term>, +pts: List<&2, Bk.Term>,
  +rval: Nat, +val_c: U32, +sv: U32,
  hdecs_o: DecSupply(List.length(&2, Nat, owned), extra, x), hdecs_p: DecSupply(k, extra, x),
  +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hlen_o: {List.length(&2, Nat, owned) == List.length(&2, Bk.Term, ots) : Nat},
  +hlen_p: {List.length(&2, Bk.Term, pts) == k : Nat},
  +hin_o: {AllRegIn(st, owned) == True{} : Bool},
  +hno_res: {K.Has(owned, Cg.Cg.r.res(k)) == False{} : Bool},
  +hnr: {Nat.is_le(Cg.Cg.r.first(k), Lg.St.nregs(st)) == True{} : Bool},
  +hrval: {Lg.Reg(st, rval) == Some{val_c} : Maybe<&2, U32>},
  +hs: {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, OwnRts(st, owned, ots),
    List.append(&2, Hp.Rt, ParamRts(st, pts), rs)), fs, chs) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{},
    Mc.M.do([Mc.M.set(Cg.Cg.r.res(k), Mc.M.g(rval)), Cg.Cg.dec_list(owned), Cg.Cg.dec_params(k),
      Mc.M.set(Cg.Cg.r.st(k), Mc.M.c(sv)), Mc.M.set(Cg.Cg.r.cont(k), Mc.M.c(0))]),
    st, 0n,
    st2 => &L2:List<&2, U32> ->
      {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, [Cg.Cg.r.res(k), Cg.Cg.r.st(k), Cg.Cg.r.cont(k)]) == True{} : Bool} &
      {Lg.Reg(st2, Cg.Cg.r.res(k)) == Some{val_c} : Maybe<&2, U32>} &
      {Lg.Reg(st2, Cg.Cg.r.st(k)) == Some{sv} : Maybe<&2, U32>} &
      {Lg.Reg(st2, Cg.Cg.r.cont(k)) == Some{0} : Maybe<&2, U32>}, Lg.No):
  +rres = Cg.Cg.r.res(k)
  +rst = Cg.Cg.r.st(k)
  +rcont = Cg.Cg.r.cont(k)
  +ws2 : List<&2, Nat> = [rst, rcont]
  +ws3 : List<&2, Nat> = [rres, rst, rcont]
  +body_s = Mc.M.do([Cg.Cg.dec_list(owned), Cg.Cg.dec_params(k), Mc.M.set(rst, Mc.M.c(sv)), Mc.M.set(rcont, Mc.M.c(0))])
  +hlt_res = sp.nat_lt_k_of_first(1n, k, Lg.St.nregs(st), {==}, hnr)
  +st1 = Lg.St.set(st, rres, val_c)
  +hsm1 = sp.same_set(st, rres, val_c, [rres], sp.or_l(Nat.is_eq(rres, rres), False{}, sp.nat_eq_refl(rres)))
  +hp1 = sp.dec_post_set(x, crg, st, L, List.append(&2, Hp.Rt, OwnRts(st, owned, ots),
    List.append(&2, Hp.Rt, ParamRts(st, pts), rs)), fs, chs, rres, val_c, ws3,
    sp.or_l(Nat.is_eq(rres, rres), K.Has(ws2, rres), sp.nat_eq_refl(rres)), hs)
  +hh1 = sp.fheap_set(x, crg, st, L, List.append(&2, Hp.Rt, OwnRts(st, owned, ots),
    List.append(&2, Hp.Rt, ParamRts(st, pts), rs)), fs, chs, rres, val_c, hs)
  +hdisj_o = sp.disj_single_not_has(owned, rres, hno_res)
  +eown1 = sp.own_rts_same(st, st1, [rres], owned, ots, hsm1, hdisj_o)
  +epar1 = sp.param_rts_same(st, st1, [rres], pts, 0n, hsm1,
    sp.all_not_has_single_lt(rres, List.length(&2, Bk.Term, pts), 0n,
      (%Equal.sym(Nat, List.length(&2, Bk.Term, pts), k, hlen_p) : {Nat.is_le(_, 1n+k) == True{} : Bool}; sp.nat_le_succ(k))))
  +hh1b : {FHeap(x, crg, st1, L, List.append(&2, Hp.Rt, OwnRts(st1, owned, ots),
    List.append(&2, Hp.Rt, ParamRts(st1, pts), rs)), fs, chs) == True{} : Bool} =
    %Equal.sym(List<&2, Hp.Rt>, OwnRts(st1, owned, ots), OwnRts(st, owned, ots), eown1) :
      {FHeap(x, crg, st1, L, List.append(&2, Hp.Rt, _, List.append(&2, Hp.Rt, ParamRts(st1, pts), rs)), fs, chs) == True{} : Bool}
    %Equal.sym(List<&2, Hp.Rt>, ParamRts(st1, pts), ParamRts(st, pts), epar1) :
      {FHeap(x, crg, st1, L, List.append(&2, Hp.Rt, OwnRts(st, owned, ots), List.append(&2, Hp.Rt, _, rs)), fs, chs) == True{} : Bool}
    hh1
  +hin_o1 = sp.all_reg_in_eq(st, st1, owned, sp.nregs_set(st, rres, val_c), hin_o)
  +hnr1 : {Nat.is_le(Cg.Cg.r.first(k), Lg.St.nregs(st1)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), sp.nregs_set(st, rres, val_c)) : {Nat.is_le(Cg.Cg.r.first(k), _) == True{} : Bool}
    hnr
  t2 = sp.dec_then_set2(extra, x, crg, k, owned, ots, pts, hdecs_o, hdecs_p, st1, L, rs, fs, chs, sv, hlen_o, hlen_p, hin_o1, hnr1, hh1b)
  sp.tot_set_seq(R.Funcs(extra), rres, Mc.M.g(rval), body_s,
    st, 0n,
    st2 => &L2:List<&2, U32> ->
      {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws3) == True{} : Bool} &
      {Lg.Reg(st2, rres) == Some{val_c} : Maybe<&2, U32>} &
      {Lg.Reg(st2, rst) == Some{sv} : Maybe<&2, U32>} &
      {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>},
    val_c, sp.eval_get(st, rval, val_c, hrval), hlt_res,
    Lg.tot.wk.go(R.Funcs(extra), True{}, body_s,
      st1, 0n, 0n,
      st2 => &L2:List<&2, U32> ->
        {DecPost(x, crg, st1, st2, L, L2, rs, fs, chs, ws2) == True{} : Bool} &
        {Lg.Reg(st2, rst) == Some{sv} : Maybe<&2, U32>} &
        {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>},
      st2 => &L2:List<&2, U32> ->
        {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws3) == True{} : Bool} &
        {Lg.Reg(st2, rres) == Some{val_c} : Maybe<&2, U32>} &
        {Lg.Reg(st2, rst) == Some{sv} : Maybe<&2, U32>} &
        {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>},
      Lg.No, Lg.No, {==},
      +st2 => p2 =>
        sp.elim(List<&2, U32>,
          L2 => {DecPost(x, crg, st1, st2, L, L2, rs, fs, chs, ws2) == True{} : Bool} &
            {Lg.Reg(st2, rst) == Some{sv} : Maybe<&2, U32>} & {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>},
          &L2:List<&2, U32> ->
            {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws3) == True{} : Bool} &
            {Lg.Reg(st2, rres) == Some{val_c} : Maybe<&2, U32>} &
            {Lg.Reg(st2, rst) == Some{sv} : Maybe<&2, U32>} &
            {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>},
          p2, +L2 => p2a =>
            sp.pair_elim(
              {DecPost(x, crg, st1, st2, L, L2, rs, fs, chs, ws2) == True{} : Bool},
              {Lg.Reg(st2, rst) == Some{sv} : Maybe<&2, U32>} & {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>},
              &L2:List<&2, U32> ->
                {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws3) == True{} : Bool} &
                {Lg.Reg(st2, rres) == Some{val_c} : Maybe<&2, U32>} &
                {Lg.Reg(st2, rst) == Some{sv} : Maybe<&2, U32>} &
                {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>},
              p2a, +hp2 => er2 =>
                +hsub2 = sp.has_sub_cons_r(ws2, rres, ws2, sp.has_sub_refl(ws2))
                +hp02 = sp.dec_post_trans(x, crg, st, st1, st2, L, L, L2,
                  List.append(&2, Hp.Rt, OwnRts(st, owned, ots), List.append(&2, Hp.Rt, ParamRts(st, pts), rs)),
                  rs, fs, chs, ws3, ws2, ws3, sp.has_sub_refl(ws3), hsub2, hp1, hp2)
                +hsm2 = sp.dec_post_elim(x, crg, st1, st2, L, L2, rs, fs, chs, ws2, {R.Same(st1, st2, ws2) == True{} : Bool}, hp2,
                  +_ => +_ => +h => +_ => +_ => +_ => +_ => h)
                +hne0 = sp.nat_eq_add_k(0n, 1n, k)
                +hne2 = sp.nat_eq_add_k(2n, 1n, k)
                +hnot_ws2 : {K.Has(ws2, rres) == False{} : Bool} =
                  %Equal.sym(Bool, Nat.is_eq(rst, rres), False{}, hne0) : {Bool.or(_, Bool.or(Nat.is_eq(rcont, rres), False{})) == False{} : Bool}
                  %Equal.sym(Bool, Nat.is_eq(rcont, rres), False{}, hne2) : {Bool.or(_, False{}) == False{} : Bool}
                  {==}
                +eres2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, rres), Lg.Reg(st1, rres), Some{val_c},
                  sp.same_reg(st1, st2, ws2, rres, hsm2, hnot_ws2), sp.reg_set_eq(st, rres, val_c, hlt_res))
                (L2, (hp02, (eres2, er2))))),
      _ => _ => e => e, t2))

def ret_val.spec(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>,
  +k: Nat, +owned: List<&2, Nat>, +ots: List<&2, Bk.Term>, +pts: List<&2, Bk.Term>,
  +rval: Nat, +val_c: U32,
  hdecs_o: DecSupply(List.length(&2, Nat, owned), extra, x), hdecs_p: DecSupply(k, extra, x),
  +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hlen_o: {List.length(&2, Nat, owned) == List.length(&2, Bk.Term, ots) : Nat},
  +hlen_p: {List.length(&2, Bk.Term, pts) == k : Nat},
  +hin_o: {AllRegIn(st, owned) == True{} : Bool},
  +hno_res: {K.Has(owned, Cg.Cg.r.res(k)) == False{} : Bool},
  +hnr: {Nat.is_le(Cg.Cg.r.first(k), Lg.St.nregs(st)) == True{} : Bool},
  +hrval: {Lg.Reg(st, rval) == Some{val_c} : Maybe<&2, U32>},
  +hs: {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, OwnRts(st, owned, ots),
    List.append(&2, Hp.Rt, ParamRts(st, pts), rs)), fs, chs) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cg.Cg.ret_val(k, owned, rval), st, 0n,
    st2 => &L2:List<&2, U32> ->
      {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, [Cg.Cg.r.res(k), Cg.Cg.r.st(k), Cg.Cg.r.cont(k)]) == True{} : Bool} &
      {Lg.Reg(st2, Cg.Cg.r.res(k)) == Some{val_c} : Maybe<&2, U32>} &
      {Lg.Reg(st2, Cg.Cg.r.st(k)) == Some{1} : Maybe<&2, U32>} &
      {Lg.Reg(st2, Cg.Cg.r.cont(k)) == Some{0} : Maybe<&2, U32>}, Lg.No):
  sp.ret_common(extra, x, crg, k, owned, ots, pts, rval, val_c, 1, hdecs_o, hdecs_p, st, L, rs, fs, chs,
    hlen_o, hlen_p, hin_o, hno_res, hnr, hrval, hs)

def ret_eval.spec(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>,
  +k: Nat, +owned: List<&2, Nat>, +ots: List<&2, Bk.Term>, +pts: List<&2, Bk.Term>,
  +reval: Nat, +ev_c: U32,
  hdecs_o: DecSupply(List.length(&2, Nat, owned), extra, x), hdecs_p: DecSupply(k, extra, x),
  +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hlen_o: {List.length(&2, Nat, owned) == List.length(&2, Bk.Term, ots) : Nat},
  +hlen_p: {List.length(&2, Bk.Term, pts) == k : Nat},
  +hin_o: {AllRegIn(st, owned) == True{} : Bool},
  +hno_res: {K.Has(owned, Cg.Cg.r.res(k)) == False{} : Bool},
  +hnr: {Nat.is_le(Cg.Cg.r.first(k), Lg.St.nregs(st)) == True{} : Bool},
  +hreval: {Lg.Reg(st, reval) == Some{ev_c} : Maybe<&2, U32>},
  +hs: {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, OwnRts(st, owned, ots),
    List.append(&2, Hp.Rt, ParamRts(st, pts), rs)), fs, chs) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cg.Cg.ret_eval(k, owned, reval), st, 0n,
    st2 => &L2:List<&2, U32> ->
      {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, [Cg.Cg.r.res(k), Cg.Cg.r.st(k), Cg.Cg.r.cont(k)]) == True{} : Bool} &
      {Lg.Reg(st2, Cg.Cg.r.res(k)) == Some{ev_c} : Maybe<&2, U32>} &
      {Lg.Reg(st2, Cg.Cg.r.st(k)) == Some{2} : Maybe<&2, U32>} &
      {Lg.Reg(st2, Cg.Cg.r.cont(k)) == Some{0} : Maybe<&2, U32>}, Lg.No):
  sp.ret_common(extra, x, crg, k, owned, ots, pts, reval, ev_c, 2, hdecs_o, hdecs_p, st, L, rs, fs, chs,
    hlen_o, hlen_p, hin_o, hno_res, hnr, hreval, hs)

# 3.4: Cg.bail (loop == 0 -> st=4, params preserved)
# --------------------------------------------------

def bail.zero.spec(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>,
  ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +ots: List<&2, Bk.Term>,
  hdecs_o: DecSupply(List.length(&2, Nat, owned), extra, x),
  +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hlen_o: {List.length(&2, Nat, owned) == List.length(&2, Bk.Term, ots) : Nat},
  +hin_o: {AllRegIn(st, owned) == True{} : Bool},
  +hnr: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), Lg.St.nregs(st)) == True{} : Bool},
  +hloop0: {Lg.Reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))) == Some{0} : Maybe<&2, U32>},
  +hs: {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, OwnRts(st, owned, ots), rs), fs, chs) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cg.Cg.bail(ctx, owned), st, 0n,
    st2 => &L2:List<&2, U32> ->
      {DecPost(x, crg, st, st2, L, L2, rs, fs, chs,
        [Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx))]) == True{} : Bool} &
      {Lg.Reg(st2, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx))) == Some{4} : Maybe<&2, U32>} &
      {Lg.Reg(st2, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx))) == Some{0} : Maybe<&2, U32>}, Lg.No):
  match ctx hnr hloop0:
    case Cg.Cg.Ctx{+sk, _, _, +k, +qmask, _, _, +rc, _, _, _} hnr hloop0:
      +rst = Cg.Cg.r.st(k)
      +rcont = Cg.Cg.r.cont(k)
      +rloop = Cg.Cg.r.loop(k)
      +ta = Cg.Cg.r.ta(k)
      +srat = Mc.Img.trie.find(rc, sk)
      +ws : List<&2, Nat> = [rst, rcont]
      +s_then = Mc.M.do([Mc.M.set(rst, Mc.M.c(4)), Mc.M.set(rcont, Mc.M.c(0))])
      +s_else = Mc.M.do([Mc.M.set(ta, Mc.M.c(srat)), Cg.Cg.build_self_apps(k, qmask, k, ta),
        Mc.M.set(Cg.Cg.r.res(k), Mc.M.g(ta)), Mc.M.set(rst, Mc.M.c(2)), Mc.M.set(rcont, Mc.M.c(0))])
      +s_if = Mc.M.do([Mc.M.if(Mc.M.eq(Mc.M.g(rloop), Mc.M.c(0)), s_then, s_else)])
      t1 = dec_list.spec(extra, x, crg, owned, ots, hdecs_o, st, L, rs, fs, chs, hlen_o, hin_o, hs)
      Lg.tot.seq.go(R.Funcs(extra), True{}, Cg.Cg.dec_list(owned), s_if, st, 0n,
        st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws) == True{} : Bool} &
          {Lg.Reg(st2, rst) == Some{4} : Maybe<&2, U32>} & {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>}, Lg.No,
        Lg.tot.wk.go(R.Funcs(extra), True{}, Cg.Cg.dec_list(owned), st, 0n, 0n,
          st1 => &L1:List<&2, U32> -> {DecPost(x, crg, st, st1, L, L1, rs, fs, chs, []) == True{} : Bool},
          st1 => Lg.Tot.go(R.Funcs(extra), True{}, s_if, st1, 0n,
            st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws) == True{} : Bool} &
              {Lg.Reg(st2, rst) == Some{4} : Maybe<&2, U32>} & {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>}, Lg.No),
          Lg.No, Lg.No, {==},
          +st1 => p1 =>
            sp.elim(List<&2, U32>,
              L1 => {DecPost(x, crg, st, st1, L, L1, rs, fs, chs, []) == True{} : Bool},
              Lg.Tot.go(R.Funcs(extra), True{}, s_if, st1, 0n,
                st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws) == True{} : Bool} &
                  {Lg.Reg(st2, rst) == Some{4} : Maybe<&2, U32>} & {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>}, Lg.No),
              p1, +L1 => +hp1 =>
                sp.dec_post_elim(x, crg, st, st1, L, L1, rs, fs, chs, [],
                  Lg.Tot.go(R.Funcs(extra), True{}, s_if, st1, 0n,
                    st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws) == True{} : Bool} &
                      {Lg.Reg(st2, rst) == Some{4} : Maybe<&2, U32>} & {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>}, Lg.No),
                  hp1,
                  +hh1 => +_ => +hsm1 => +_ => +_ => +_ => +_ =>
                    +hloop1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, rloop), Lg.Reg(st, rloop), Some{0},
                      sp.same_reg(st, st1, [], rloop, hsm1, {==}), hloop0)
                    +he_cond = sp.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(rloop), Mc.M.c(0), st1, 0, 0, sp.eval_get(st1, rloop, 0, hloop1), {==})
                    +hnr1 : {Nat.is_le(Cg.Cg.r.first(k), Lg.St.nregs(st1)) == True{} : Bool} =
                      %Equal.sym(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), sp.same_nregs(st, st1, [], hsm1)) :
                        {Nat.is_le(Cg.Cg.r.first(k), _) == True{} : Bool}
                      hnr
                    t2 = sp.set_two_fin(R.Funcs(extra), x, crg, k, st1, L1, rs, fs, chs, 4, hnr1, hh1)
                    Lg.tot.seq.go(R.Funcs(extra), True{}, Mc.M.if(Mc.M.eq(Mc.M.g(rloop), Mc.M.c(0)), s_then, s_else), Mc.M.nop(), st1, 0n,
                      st2 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws) == True{} : Bool} &
                        {Lg.Reg(st2, rst) == Some{4} : Maybe<&2, U32>} & {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>}, Lg.No,
                      Lg.tot.if.go(R.Funcs(extra), True{}, Mc.M.eq(Mc.M.g(rloop), Mc.M.c(0)), s_then, s_else, st1, 0n,
                        st2 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.nop(), st2, 0n,
                          st3 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st3, L, L2, rs, fs, chs, ws) == True{} : Bool} &
                            {Lg.Reg(st3, rst) == Some{4} : Maybe<&2, U32>} & {Lg.Reg(st3, rcont) == Some{0} : Maybe<&2, U32>}, Lg.No),
                        Lg.No, 1, he_cond,
                        Lg.tot.wk.go(R.Funcs(extra), True{}, s_then, st1, 0n, 0n,
                          st2 => {DecPost(x, crg, st1, st2, L1, L1, rs, fs, chs, ws) == True{} : Bool} &
                            {Lg.Reg(st2, rst) == Some{4} : Maybe<&2, U32>} & {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>},
                          st2 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.nop(), st2, 0n,
                            st3 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st3, L, L2, rs, fs, chs, ws) == True{} : Bool} &
                              {Lg.Reg(st3, rst) == Some{4} : Maybe<&2, U32>} & {Lg.Reg(st3, rcont) == Some{0} : Maybe<&2, U32>}, Lg.No),
                          Lg.No, Lg.No, {==},
                          +st2 => p2 =>
                            sp.pair_elim(
                              {DecPost(x, crg, st1, st2, L1, L1, rs, fs, chs, ws) == True{} : Bool},
                              {Lg.Reg(st2, rst) == Some{4} : Maybe<&2, U32>} & {Lg.Reg(st2, rcont) == Some{0} : Maybe<&2, U32>},
                              Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.nop(), st2, 0n,
                                st3 => &L2:List<&2, U32> -> {DecPost(x, crg, st, st3, L, L2, rs, fs, chs, ws) == True{} : Bool} &
                                  {Lg.Reg(st3, rst) == Some{4} : Maybe<&2, U32>} & {Lg.Reg(st3, rcont) == Some{0} : Maybe<&2, U32>}, Lg.No),
                              p2, +hp2 => er2 =>
                                (0n, (L1, (sp.dec_post_trans(x, crg, st, st1, st2, L, L1, L1, rs, rs, fs, chs, [], ws, ws, {==}, sp.has_sub_refl(ws), hp1, hp2), er2)))),
                          _ => _ => e => e, t2))))),
          _ => _ => e => e, t1))


# =============================================================================
# Section 2B: AllocPost, Universal V.tm Fuel-Shrinking, and Node Builders
# =============================================================================

def AllocPost(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ws: List<&2, Nat>, +cap: Nat) -> Bool:
  FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) &&
    Nat.is_le(List.length(&2, U32, L2), cap) &&
    R.Hw(st, st2, Hp.Cx.fi(x), cap) &&
    Nat.is_le(R.Stat(st2), R.Stat(st)) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2))

def sp.alloc_post_mk(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ws: List<&2, Nat>, +cap: Nat,
  +hh: {FHeap(x, crg, st2, L2, rs, fs, chs) == True{} : Bool},
  +hsm: {R.Same(st, st2, ws) == True{} : Bool},
  +hlen: {Nat.is_le(List.length(&2, U32, L2), cap) == True{} : Bool},
  +hhw: {R.Hw(st, st2, Hp.Cx.fi(x), cap) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool},
  +him: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}) ->
  {AllocPost(x, crg, st, st2, L, L2, rs, fs, chs, ws, cap) == True{} : Bool}:
  sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) &&
    Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(st, st2, Hp.Cx.fi(x), cap) && Nat.is_le(R.Stat(st2), R.Stat(st)),
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)),
  sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) &&
    Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(st, st2, Hp.Cx.fi(x), cap), Nat.is_le(R.Stat(st2), R.Stat(st)),
  sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) && Nat.is_le(List.length(&2, U32, L2), cap),
    R.Hw(st, st2, Hp.Cx.fi(x), cap),
  sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws), Nat.is_le(List.length(&2, U32, L2), cap),
  sp.and_i(FHeap(x, crg, st2, L2, rs, fs, chs), R.Same(st, st2, ws), hh, hsm), hlen), hhw), hst), him)

def sp.alloc_post_elim(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ws: List<&2, Nat>, +cap: Nat, -G: Type,
  +hp: {AllocPost(x, crg, st, st2, L, L2, rs, fs, chs, ws, cap) == True{} : Bool},
  k: @+hh:{FHeap(x, crg, st2, L2, rs, fs, chs) == True{} : Bool} ->
     @+hsm:{R.Same(st, st2, ws) == True{} : Bool} ->
     @+hlen:{Nat.is_le(List.length(&2, U32, L2), cap) == True{} : Bool} ->
     @+hhw:{R.Hw(st, st2, Hp.Cx.fi(x), cap) == True{} : Bool} ->
     @+hst:{Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool} ->
     @+him:{I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} -> G) -> G:
  +h5 = sp.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) &&
    Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(st, st2, Hp.Cx.fi(x), cap) && Nat.is_le(R.Stat(st2), R.Stat(st)),
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), hp)
  +him = sp.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) &&
    Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(st, st2, Hp.Cx.fi(x), cap) && Nat.is_le(R.Stat(st2), R.Stat(st)),
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), hp)
  +h4 = sp.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) &&
    Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(st, st2, Hp.Cx.fi(x), cap), Nat.is_le(R.Stat(st2), R.Stat(st)), h5)
  +hst = sp.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) &&
    Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(st, st2, Hp.Cx.fi(x), cap), Nat.is_le(R.Stat(st2), R.Stat(st)), h5)
  +h3 = sp.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) && Nat.is_le(List.length(&2, U32, L2), cap),
    R.Hw(st, st2, Hp.Cx.fi(x), cap), h4)
  +hhw = sp.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws) && Nat.is_le(List.length(&2, U32, L2), cap),
    R.Hw(st, st2, Hp.Cx.fi(x), cap), h4)
  +h2 = sp.and_l(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws), Nat.is_le(List.length(&2, U32, L2), cap), h3)
  +hlen = sp.and_r(FHeap(x, crg, st2, L2, rs, fs, chs) && R.Same(st, st2, ws), Nat.is_le(List.length(&2, U32, L2), cap), h3)
  +hh = sp.and_l(FHeap(x, crg, st2, L2, rs, fs, chs), R.Same(st, st2, ws), h2)
  +hsm = sp.and_r(FHeap(x, crg, st2, L2, rs, fs, chs), R.Same(st, st2, ws), h2)
  k(hh, hsm, hlen, hhw, hst, him)

def sp.nat_le_max_l(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+ap 0n:
      sp.nat_le_refl(ap)
    case 1n+ap 1n+bp:
      sp.nat_le_max_l(ap, bp)

def sp.nat_le_max_r(a: Nat, b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n bp:
      sp.nat_le_refl(bp)
    case 1n+_ 0n:
      {==}
    case 1n+ap 1n+bp:
      sp.nat_le_max_r(ap, bp)

def sp.nat_max_le(a: Nat, b: Nat, c: Nat,
  +ha: {Nat.is_le(a, c) == True{} : Bool}, +hb: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(Nat.max(a, b), c) == True{} : Bool}:
  match a b c ha hb:
    case 0n _ _ _ hb:
      hb
    case 1n+_ 0n _ ha _:
      ha
    case 1n+ap 1n+bp 0n ha _:
      ha
    case 1n+ap 1n+bp 1n+cp ha hb:
      sp.nat_max_le(ap, bp, cp, ha, hb)

def sp.hw_of_eq(+st: Cr.Cir.State, +st2: Cr.Cir.State, +fi: U32, +cap: Nat,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32}) -> {R.Hw(st, st2, fi, cap) == True{} : Bool}:
  %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), enx) :
    {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), cap))) == True{} : Bool}
  sp.nat_le_max_l(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), cap))

def sp.hw_trans(+st: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +fi: U32,
  +c1: Nat, +c2: Nat, +c3: Nat,
  +h1: {R.Hw(st, st1, fi, c1) == True{} : Bool},
  +h2: {R.Hw(st1, st2, fi, c2) == True{} : Bool},
  +hl1: {Nat.is_le(c1, c3) == True{} : Bool},
  +hl2: {Nat.is_le(c2, c3) == True{} : Bool}) -> {R.Hw(st, st2, fi, c3) == True{} : Bool}:
  +M = Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), c3))
  +hm1 = sp.nat_le_trans(U32.to_nat(Lg.St.next(st1)),
    Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), c1)), M, h1,
    sp.nat_max_le(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), c1), M,
      sp.nat_le_max_l(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), c3)),
      sp.nat_le_trans(Nat.add(U32.to_nat(fi), c1), Nat.add(U32.to_nat(fi), c3), M,
        sp.nat_add_mono(U32.to_nat(fi), U32.to_nat(fi), c1, c3, sp.nat_le_refl(U32.to_nat(fi)), hl1),
        sp.nat_le_max_r(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), c3)))))
  +hm2 = sp.nat_le_trans(Nat.add(U32.to_nat(fi), c2), Nat.add(U32.to_nat(fi), c3), M,
    sp.nat_add_mono(U32.to_nat(fi), U32.to_nat(fi), c2, c3, sp.nat_le_refl(U32.to_nat(fi)), hl2),
    sp.nat_le_max_r(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), c3)))
  sp.nat_le_trans(U32.to_nat(Lg.St.next(st2)),
    Nat.max(U32.to_nat(Lg.St.next(st1)), Nat.add(U32.to_nat(fi), c2)), M, h2,
    sp.nat_max_le(U32.to_nat(Lg.St.next(st1)), Nat.add(U32.to_nat(fi), c2), M, hm1, hm2))

def sp.alloc_post_of_dec(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ws: List<&2, Nat>, +cap: Nat,
  +hcap: {Nat.is_le(List.length(&2, U32, L), cap) == True{} : Bool},
  +hd: {DecPost(x, crg, st, st2, L, L2, rs, fs, chs, ws) == True{} : Bool}) ->
  {AllocPost(x, crg, st, st2, L, L2, rs, fs, chs, ws, cap) == True{} : Bool}:
  sp.dec_post_elim(x, crg, st, st2, L, L2, rs, fs, chs, ws,
    {AllocPost(x, crg, st, st2, L, L2, rs, fs, chs, ws, cap) == True{} : Bool}, hd,
    +hh => +_ => +hsm => +hsh => +enx => +hst => +him =>
      sp.alloc_post_mk(x, crg, st, st2, L, L2, rs, fs, chs, ws, cap, hh, hsm,
        sp.nat_le_trans(List.length(&2, U32, L2), List.length(&2, U32, L), cap,
          sp.and_r(R.Live.sub(L2, L), Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)), hsh), hcap),
        sp.hw_of_eq(st, st2, Hp.Cx.fi(x), cap, enx), hst, him))

def sp.alloc_post_trans(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L1: List<&2, U32>, +L2: List<&2, U32>,
  +rs1: List<&2, Hp.Rt>, +rs2: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +w1: List<&2, Nat>, +w2: List<&2, Nat>, +w3: List<&2, Nat>, +c1: Nat, +c2: Nat, +c3: Nat,
  +hs1: {sp.has_sub(w1, w3) == True{} : Bool}, +hs2: {sp.has_sub(w2, w3) == True{} : Bool},
  +hl1: {Nat.is_le(c1, c3) == True{} : Bool}, +hl2: {Nat.is_le(c2, c3) == True{} : Bool},
  +hp1: {AllocPost(x, crg, st, st1, L, L1, rs1, fs, chs, w1, c1) == True{} : Bool},
  +hp2: {AllocPost(x, crg, st1, st2, L1, L2, rs2, fs, chs, w2, c2) == True{} : Bool}) ->
  {AllocPost(x, crg, st, st2, L, L2, rs2, fs, chs, w3, c3) == True{} : Bool}:
  sp.alloc_post_elim(x, crg, st, st1, L, L1, rs1, fs, chs, w1, c1,
    {AllocPost(x, crg, st, st2, L, L2, rs2, fs, chs, w3, c3) == True{} : Bool}, hp1,
    +_ => +hsm1 => +_ => +hhw1 => +hst1 => +him1 =>
      sp.alloc_post_elim(x, crg, st1, st2, L1, L2, rs2, fs, chs, w2, c2,
        {AllocPost(x, crg, st, st2, L, L2, rs2, fs, chs, w3, c3) == True{} : Bool}, hp2,
        +hh2 => +hsm2 => +hlen2 => +hhw2 => +hst2 => +him2 =>
          sp.alloc_post_mk(x, crg, st, st2, L, L2, rs2, fs, chs, w3, c3, hh2,
            sp.same_trans(st, st1, st2, w1, w2, w3, hs1, hs2, hsm1, hsm2),
            sp.nat_le_trans(List.length(&2, U32, L2), c2, c3, hlen2, hl2),
            sp.hw_trans(st, st1, st2, Hp.Cx.fi(x), c1, c2, c3, hhw1, hhw2, hl1, hl2),
            sp.nat_le_trans(R.Stat(st2), R.Stat(st1), R.Stat(st), hst2, hst1),
            sp.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(st1), Lg.St.cells(st2), him1, him2))))

# ImgOK.agree after putting a fresh cell o > Cx.im(x)
# ---------------------------------------------------

def sp.u32_get_set_ne(+m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +c: U32,
  +hne: {U32.is_eq(o, c) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c) == Cr.Cir.Cells.get(m, c) : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), v, Cr.Cir.Cells.get(m, c)), Cr.Cir.Cells.get(m, c),
    Lg.cells.get_set(m, o, v, c),
    Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, v, Cr.Cir.Cells.get(m, c)), U32.is_eq(o, c), False{}, hne))

def sp.nat_le_to_T(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> N.Le(a, b):
  match a b h:
    case 0n bp _:
      N.le_zero(bp)
    case 1n+ap 0n h:
      K.bool.ff(N.Le(1n+ap, 0n), h)
    case 1n+ap 1n+bp h:
      sp.nat_le_to_T(ap, bp, h)

def sp.nat_lt_to_T(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+a, b):
  match a b h:
    case 0n 0n h:
      K.bool.ff(N.Le(1n, 0n), h)
    case 0n 1n+bp _:
      N.le_zero(bp)
    case 1n+ap 0n h:
      K.bool.ff(N.Le(2n+ap, 0n), h)
    case 1n+ap 1n+bp h:
      sp.nat_lt_to_T(ap, bp, h)

def sp.nat_add_2(+d: Nat) -> {Nat.add(d, 2n) == 2n+d : Nat}:
  %N.add_zero(d) : {Nat.add(d, 2n) == 2n+_ : Nat}
  %N.add_succ_r(d, 0n) : {Nat.add(d, 2n) == 1n+_ : Nat}
  N.add_succ_r(d, 1n)

def sp.img_agree_go_put_gt(n: Nat, +c: U32, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell,
  +h: {Nat.is_le(Nat.add(U32.to_nat(c), n), U32.to_nat(o)) == True{} : Bool}) ->
  {I.ImgOK.agree.go(n, c, m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}:
  match n h:
    case 0n _:
      {==}
    case 1n+j h:
      +j0 = j
      +h1 : {Nat.is_le(1n+Nat.add(U32.to_nat(c), j0), U32.to_nat(o)) == True{} : Bool} =
        (%N.add_succ_r(U32.to_nat(c), j0) : {Nat.is_le(_, U32.to_nat(o)) == True{} : Bool}; h)
      +hclt_n = sp.nat_lt_le(U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), j0), U32.to_nat(o),
        sp.nat_lt_of_le_succ(U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), j0), sp.nat_le_add_r(U32.to_nat(c), j0)), h1)
      +hcltT = sp.nat_lt_to_T(U32.to_nat(c), U32.to_nat(o), hclt_n)
      +hclt = RP.pr.u32_lt_of_nat(c, o, hcltT)
      +hne = RP.pr.u32_ne_sym(c, o, RP.pr.u32_ne_of_lt(c, o, hclt))
      +eget = sp.u32_get_set_ne(m, o, v, c, hne)
      +hinc = RP.pr.u32_inc_nat(c, o, hcltT)
      +h2 : {Nat.is_le(Nat.add(U32.to_nat(U32.inc(c)), j0), U32.to_nat(o)) == True{} : Bool} =
        %Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), hinc) : {Nat.is_le(Nat.add(_, j0), U32.to_nat(o)) == True{} : Bool}
        h1
      +hsame : {Hp.V.same(m, Cr.Cir.Cells.set(m, o, v), c) == True{} : Bool} =
        %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c), Cr.Cir.Cells.get(m, c), eget) :
          {U32.is_eq(Cr.Cir.Cell.get(0n, _), Hp.Fd(0n, m, c)) && U32.is_eq(Cr.Cir.Cell.get(2n, _), Hp.Fd(2n, m, c)) &&
            U32.is_eq(Cr.Cir.Cell.get(3n, _), Hp.Fd(3n, m, c)) == True{} : Bool}
        sp.same_cell_refl(m, c)
      sp.and_i(Hp.V.same(m, Cr.Cir.Cells.set(m, o, v), c), I.ImgOK.agree.go(j0, U32.inc(c), m, Cr.Cir.Cells.set(m, o, v)),
        hsame, sp.img_agree_go_put_gt(j0, U32.inc(c), m, o, v, h2))

def sp.img_agree_tbl_put_gt(n: Nat, +c: U32, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell,
  +h: {Nat.is_le(Nat.add(U32.to_nat(c), n), U32.to_nat(o)) == True{} : Bool}) ->
  {I.ImgOK.agree.tbl(n, c, m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}:
  match n h:
    case 0n _:
      {==}
    case 1n+j h:
      +j0 = j
      +h1 : {Nat.is_le(1n+Nat.add(U32.to_nat(c), j0), U32.to_nat(o)) == True{} : Bool} =
        (%N.add_succ_r(U32.to_nat(c), j0) : {Nat.is_le(_, U32.to_nat(o)) == True{} : Bool}; h)
      +hclt_n = sp.nat_lt_le(U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), j0), U32.to_nat(o),
        sp.nat_lt_of_le_succ(U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), j0), sp.nat_le_add_r(U32.to_nat(c), j0)), h1)
      +hcltT = sp.nat_lt_to_T(U32.to_nat(c), U32.to_nat(o), hclt_n)
      +hclt = RP.pr.u32_lt_of_nat(c, o, hcltT)
      +hne = RP.pr.u32_ne_sym(c, o, RP.pr.u32_ne_of_lt(c, o, hclt))
      +eget = sp.u32_get_set_ne(m, o, v, c, hne)
      +hinc = RP.pr.u32_inc_nat(c, o, hcltT)
      +h2 : {Nat.is_le(Nat.add(U32.to_nat(U32.inc(c)), j0), U32.to_nat(o)) == True{} : Bool} =
        %Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), hinc) : {Nat.is_le(Nat.add(_, j0), U32.to_nat(o)) == True{} : Bool}
        h1
      +ht : {U32.is_eq(Hp.Fd(1n, Cr.Cir.Cells.set(m, o, v), c), Hp.Fd(1n, m, c)) &&
        U32.is_eq(Hp.Fd(2n, Cr.Cir.Cells.set(m, o, v), c), Hp.Fd(2n, m, c)) &&
        U32.is_eq(Hp.Fd(3n, Cr.Cir.Cells.set(m, o, v), c), Hp.Fd(3n, m, c)) == True{} : Bool} =
        %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c), Cr.Cir.Cells.get(m, c), eget) :
          {U32.is_eq(Cr.Cir.Cell.get(1n, _), Hp.Fd(1n, m, c)) && U32.is_eq(Cr.Cir.Cell.get(2n, _), Hp.Fd(2n, m, c)) &&
            U32.is_eq(Cr.Cir.Cell.get(3n, _), Hp.Fd(3n, m, c)) == True{} : Bool}
        sp.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
          U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
          sp.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
            sp.u32_eq_refl(Hp.Fd(1n, m, c)), sp.u32_eq_refl(Hp.Fd(2n, m, c))),
          sp.u32_eq_refl(Hp.Fd(3n, m, c)))
      sp.and_i(U32.is_eq(Hp.Fd(1n, Cr.Cir.Cells.set(m, o, v), c), Hp.Fd(1n, m, c)) &&
        U32.is_eq(Hp.Fd(2n, Cr.Cir.Cells.set(m, o, v), c), Hp.Fd(2n, m, c)) &&
        U32.is_eq(Hp.Fd(3n, Cr.Cir.Cells.set(m, o, v), c), Hp.Fd(3n, m, c)),
        I.ImgOK.agree.tbl(j0, U32.inc(c), m, Cr.Cir.Cells.set(m, o, v)),
        ht, sp.img_agree_tbl_put_gt(j0, U32.inc(c), m, o, v, h2))

def sp.nat_add_sub_eq(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b h:
    case 0n 0n _:
      {==}
    case 0n 1n+_ _:
      {==}
    case 1n+ap 0n h:
      K.bool.ff({1n+Nat.add(ap, 0n) == 0n : Nat}, h)
    case 1n+ap 1n+bp h:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(ap, Nat.sub(bp, ap)), bp, sp.nat_add_sub_eq(ap, bp, h))

def sp.img_agree_put_gt(+x: Hp.Cx, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell,
  +hgt: {U32.is_lt(Hp.Cx.im(x), o) == True{} : Bool}) ->
  {I.ImgOK.agree(x, m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}:
  +m2 = Cr.Cir.Cells.set(m, o, v)
  +im = Hp.Cx.im(x)
  K.bool.case(U32.is_lt(im, 307), {I.ImgOK.agree(x, m, m2) == True{} : Bool},
    +hlt => I.ImgOK.agree.fold(x, m, m2, sp.or_l(U32.is_lt(im, 307),
      I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) &&
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 307n), Mc.I.book(), m, m2), hlt)),
    +hnlt =>
      +h307 : {Nat.is_le(307n, U32.to_nat(im)) == True{} : Bool} =
        RP.pr.nat_le_from_T(307n, U32.to_nat(im), HpV.view.u32.not_lt_le(im, 307, hnlt))
      +him_o : {Nat.is_le(1n+U32.to_nat(im), U32.to_nat(o)) == True{} : Bool} =
        RP.pr.nat_le_from_T(1n+U32.to_nat(im), U32.to_nat(o), RP.pr.u32_lt_nat(im, o, hgt))
      +h308 : {Nat.is_le(308n, U32.to_nat(o)) == True{} : Bool} =
        sp.nat_le_trans(308n, 1n+U32.to_nat(im), U32.to_nat(o), h307, him_o)
      +hgo1 = sp.img_agree_go_put_gt(282n, 1, m, o, v, sp.nat_le_trans(283n, 308n, U32.to_nat(o), {==}, h308))
      +htbl = sp.img_agree_tbl_put_gt(25n, Mc.I.table(), m, o, v, h308)
      +eb : {Nat.add(308n, Nat.sub(U32.to_nat(im), 307n)) == 1n+U32.to_nat(im) : Nat} =
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(307n, Nat.sub(U32.to_nat(im), 307n)), U32.to_nat(im),
          sp.nat_add_sub_eq(307n, U32.to_nat(im), h307))
      +hgo2 = sp.img_agree_go_put_gt(Nat.sub(U32.to_nat(im), 307n), Mc.I.book(), m, o, v,
        (%Equal.sym(Nat, Nat.add(308n, Nat.sub(U32.to_nat(im), 307n)), 1n+U32.to_nat(im), eb) :
          {Nat.is_le(_, U32.to_nat(o)) == True{} : Bool}; him_o))
      I.ImgOK.agree.fold(x, m, m2, sp.or_r(U32.is_lt(im, 307),
        I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) &&
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 307n), Mc.I.book(), m, m2),
        sp.and_i(I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2),
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(im), 307n), Mc.I.book(), m, m2),
          sp.and_i(I.ImgOK.agree.go(282n, 1, m, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2), hgo1, htbl), hgo2))))

def sp.stat_hst(+crg: List<&2, U32>, st: Cr.Cir.State) -> {R.Stat(HSt(crg, st)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def sp.hw_hst(+crg: List<&2, U32>, st: Cr.Cir.State, st2: Cr.Cir.State, +fi: U32, +cap: Nat) ->
  {R.Hw(HSt(crg, st), HSt(crg, st2), fi, cap) == R.Hw(st, st2, fi, cap) : Bool}:
  match st st2:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def sp.alloc_post_make(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +v: Cr.Cir.Cell, +ps: List<&2, Hp.Rt>, +t: Bk.Term,
  +hs: {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, ps, rs), fs, chs) == True{} : Bool},
  +hn: {U32.is_le(Lg.St.next(R.Make.st(st, r, v)), 268435456) == True{} : Bool},
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0) == False{} : Bool},
  +hc: {U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v), R.Alloc.cell(st)) &&
    R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), ps, t) == True{} : Bool}) ->
  {AllocPost(x, crg, st, R.Make.st(st, r, v), L, Con{R.Alloc.cell(st), L},
    Con{Hp.Rt{R.Alloc.cell(st), 0n, t}, rs}, fs, chs, [r], 1n+List.length(&2, U32, L)) == True{} : Bool}:
  +st2 = R.Make.st(st, r, v)
  +sv = HSt(crg, st)
  +hroom = sp.h_room(x, sv, L, List.append(&2, Hp.Rt, ps, rs), fs, chs, hs)
  +hh2 = h.node.fn(x, crg, st, L, rs, fs, chs, r, v, ps, t, hs, hn, hc)
  +hsm2 = sp.make_same(U32.is_zero(Lg.St.free(st)), st, r, v, [r], sp.or_l(Nat.is_eq(r, r), False{}, sp.nat_eq_refl(r)))
  +hlen0 = sp.fix_nregs(x, sv, sp.room_fix(x, sv, L, hroom))
  +hlen : {List.length(&2, U32, crg) == Mc.Mach.regs() : Nat} =
    (%sp.hst_regs(crg, st) : {List.length(&2, U32, _) == Mc.Mach.regs() : Nat}; hlen0)
  +em = sp.hst_make(crg, st, r, v, hlen)
  +sv2 = R.Make.st(sv, Mc.R.n(), v)
  +hhw_sv = RP.pr.hw_make(x, sv, L, Mc.R.n(), v, hroom)
  +enx_sv2 = Equal.trans(U32, Lg.St.next(st2), Lg.St.next(HSt(crg, st2)), Lg.St.next(sv2),
    Equal.sym(U32, Lg.St.next(HSt(crg, st2)), Lg.St.next(st2), sp.hst_next(crg, st2)),
    Equal.trans(U32, Lg.St.next(HSt(crg, st2)), Lg.St.next(Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n()))), Lg.St.next(sv2),
      Equal.cong(Cr.Cir.State, U32, s => Lg.St.next(s), HSt(crg, st2), Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n())), em),
      Lg.next.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n()))))
  +hhw2 : {R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(sv2), enx_sv2) :
      {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool}
    %sp.hst_next(crg, st) :
      {Nat.is_le(U32.to_nat(Lg.St.next(sv2)), Nat.max(U32.to_nat(_), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool}
    hhw_sv
  +hstat_sv = RP.pr.stat_make_le(x, sv, L, Mc.R.n(), v, hroom, hns)
  +estat_sv2 = Equal.trans(Nat, R.Stat(st2), R.Stat(HSt(crg, st2)), R.Stat(sv2),
    Equal.sym(Nat, R.Stat(HSt(crg, st2)), R.Stat(st2), sp.stat_hst(crg, st2)),
    Equal.trans(Nat, R.Stat(HSt(crg, st2)), R.Stat(Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n()))), R.Stat(sv2),
      Equal.cong(Cr.Cir.State, Nat, s => R.Stat(s), HSt(crg, st2), Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n())), em),
      sp.stat_set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n()))))
  +hstat2 : {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool} =
    %Equal.sym(Nat, R.Stat(st2), R.Stat(sv2), estat_sv2) : {Nat.is_le(_, R.Stat(st)) == True{} : Bool}
    %sp.stat_hst(crg, st) : {Nat.is_le(R.Stat(sv2), _) == True{} : Bool}
    hstat_sv
  +hgt : {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(st)) == True{} : Bool} =
    (%sp.alloc_cell_hst(crg, st) : {U32.is_lt(Hp.Cx.im(x), _) == True{} : Bool}; RP.pr.fresh_gt_im(x, sv, L, hroom))
  +ecells = RP.pr.put_alloc_cells(st, r, v)
  +himg2 : {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} =
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v), ecells) :
      {I.ImgOK.agree(x, Lg.St.cells(st), _) == True{} : Bool}
    sp.img_agree_put_gt(x, Lg.St.cells(st), R.Alloc.cell(st), v, hgt)
  sp.alloc_post_mk(x, crg, st, st2, L, Con{R.Alloc.cell(st), L}, Con{Hp.Rt{R.Alloc.cell(st), 0n, t}, rs},
    fs, chs, [r], 1n+List.length(&2, U32, L), hh2, hsm2, sp.nat_le_refl(1n+List.length(&2, U32, L)), hhw2, hstat2, himg2)

# Universal V.tm fuel shrinking (4-field cells)
# ---------------------------------------------

def sp.nat_add_comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b))
    case 1n+ap:
      +ap0 = ap
      Equal.trans(Nat, 1n+Nat.add(ap0, b), 1n+Nat.add(b, ap0), Nat.add(b, 1n+ap0),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(ap0, b), Nat.add(b, ap0), sp.nat_add_comm(ap0, b)),
        Equal.sym(Nat, Nat.add(b, 1n+ap0), 1n+Nat.add(b, ap0), N.add_succ_r(b, ap0)))

def sp.tm_size_pos(t: Bk.Term) -> N.Le(1n, Pg.Term.size(t)):
  match t:
    case Bk.Term.Var{_}: N.le_zero(0n)
    case Bk.Term.Ref{_}: N.le_zero(0n)
    case Bk.Term.Ann{a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Let{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Typ{a}: N.le_zero(Pg.Term.size(a))
    case Bk.Term.Min{a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.All{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Lam{_, a}: N.le_zero(Pg.Term.size(a))
    case Bk.Term.App{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Sig{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Tup{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Prj{a}: N.le_zero(Pg.Term.size(a))
    case Bk.Term.Enu{_}: N.le_zero(0n)
    case Bk.Term.Lab{_}: N.le_zero(0n)
    case Bk.Term.Mat{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Efq{}: N.le_zero(0n)
    case Bk.Term.Eql{a, b, c}: N.le_zero(Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))))
    case Bk.Term.Rfl{}: N.le_zero(0n)
    case Bk.Term.Rwt{a, b, c}: N.le_zero(Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))))

def sp.keep_some(z: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {Hp.V.keep(z, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {z == False{} : Bool} & {r == Some{t} : Maybe<&2, Bk.Term>}:
  match z r e:
    case False{} Some{+u} e:
      K.bool.case(Hp.V.chk(x, m, c, d, u), {False{} == False{} : Bool} & {Some{u} == Some{t} : Maybe<&2, Bk.Term>},
        +hc =>
          +e1 : {Some{u} == Some{t} : Maybe<&2, Bk.Term>} =
            (%hc : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)
          ({==}, e1),
        +hnc =>
          +e1 : {None{} == Some{t} : Maybe<&2, Bk.Term>} =
            (%hnc : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)
          sp.none_ne_some(Bk.Term, {False{} == False{} : Bool} & {Some{u} == Some{t} : Maybe<&2, Bk.Term>}, t, e1))
    case True{} _ e:
      sp.none_ne_some(Bk.Term, {True{} == False{} : Bool} & {r == Some{t} : Maybe<&2, Bk.Term>}, t, e)
    case False{} None{} e:
      sp.none_ne_some(Bk.Term, {False{} == False{} : Bool} & {None{} == Some{t} : Maybe<&2, Bk.Term>}, t, e)

def sp.mk1_elim(f: Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, +t: Bk.Term, -G: Type,
  +e: {Hp.V.mk1(f, r) == Some{t} : Maybe<&2, Bk.Term>},
  k: @+a:Bk.Term -> @+er:{r == Some{a} : Maybe<&2, Bk.Term>} -> @+et:{f(a) == t : Bk.Term} -> G) -> G:
  match r e:
    case None{} e:
      sp.none_ne_some(Bk.Term, G, t, e)
    case Some{+a} e:
      k(a, {==}, sp.some_inj(Bk.Term, f(a), t, e))

def sp.mk2_elim(f: Bk.Term -> Bk.Term -> Bk.Term, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>, +t: Bk.Term, -G: Type,
  +e: {Hp.V.mk2(f, r1, r2) == Some{t} : Maybe<&2, Bk.Term>},
  k: @+a:Bk.Term -> @+b:Bk.Term -> @+e1:{r1 == Some{a} : Maybe<&2, Bk.Term>} ->
     @+e2:{r2 == Some{b} : Maybe<&2, Bk.Term>} -> @+et:{f(a, b) == t : Bk.Term} -> G) -> G:
  match r1 r2 e:
    case Some{+a} Some{+b} e:
      k(a, b, {==}, {==}, sp.some_inj(Bk.Term, f(a, b), t, e))
    case None{} _ e:
      sp.none_ne_some(Bk.Term, G, t, e)
    case Some{_} None{} e:
      sp.none_ne_some(Bk.Term, G, t, e)

def sp.aux_elim(+m: Cr.Cir.Cells, +p: U32, +tg: U32, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  -f: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>, +t: Bk.Term, -G: Type,
  +e: {Hp.V.aux(m, p, tg, r1, r2, f) == Some{t} : Maybe<&2, Bk.Term>},
  k: @+a:Bk.Term -> @+b:Bk.Term -> @+e1:{r1 == Some{a} : Maybe<&2, Bk.Term>} ->
     @+e2:{r2 == Some{b} : Maybe<&2, Bk.Term>} -> @+hc:{Hp.V.aux.chk(m, p, tg) == True{} : Bool} ->
     @+ef:{f(a, b) == Some{t} : Maybe<&2, Bk.Term>} -> G) -> G:
  match r1 r2 e:
    case Some{+a} Some{+b} e:
      K.bool.case(Hp.V.aux.chk(m, p, tg), G,
        +hc => k(a, b, {==}, {==}, hc, (%hc : {Bool.pick(Maybe<&2, Bk.Term>, _, f(a, b), None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)),
        +hnc => sp.none_ne_some(Bk.Term, G, t, (%hnc : {Bool.pick(Maybe<&2, Bk.Term>, _, f(a, b), None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)))
    case None{} _ e:
      sp.none_ne_some(Bk.Term, G, t, e)
    case Some{_} None{} e:
      sp.none_ne_some(Bk.Term, G, t, e)

def sp.bind_elim(r: Maybe<&2, Bk.Term>, f: Bk.Term -> Maybe<&2, Bk.Term>, +t: Bk.Term, -G: Type,
  +e: {Hp.V.bind(r, f) == Some{t} : Maybe<&2, Bk.Term>},
  k: @+a:Bk.Term -> @+er:{r == Some{a} : Maybe<&2, Bk.Term>} -> @+ef:{f(a) == Some{t} : Maybe<&2, Bk.Term>} -> G) -> G:
  match r e:
    case None{} e:
      sp.none_ne_some(Bk.Term, G, t, e)
    case Some{+a} e:
      k(a, {==}, e)

def sp.v_mat_size_eq(mn: Maybe<&2, List<&2, Word(8n)>>, +x1: Bk.Term, +y1: Bk.Term, +x2: Bk.Term, +y2: Bk.Term,
  +t1: Bk.Term, +t2: Bk.Term,
  +ex: {Pg.Term.size(x1) == Pg.Term.size(x2) : Nat}, +ey: {Pg.Term.size(y1) == Pg.Term.size(y2) : Nat},
  +ef1: {Hp.V.mat(mn, Some{x1}, Some{y1}) == Some{t1} : Maybe<&2, Bk.Term>},
  +ef2: {Hp.V.mat(mn, Some{x2}, Some{y2}) == Some{t2} : Maybe<&2, Bk.Term>}) ->
  {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  match mn ef1 ef2:
    case None{} ef1 _:
      sp.none_ne_some(Bk.Term, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, t1, ef1)
    case Some{+nm} ef1 ef2:
      +et1 = sp.some_inj(Bk.Term, Bk.Term.Mat{nm, x1, y1}, t1, ef1)
      +et2 = sp.some_inj(Bk.Term, Bk.Term.Mat{nm, x2, y2}, t2, ef2)
      %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
      %et2 : {Pg.Term.size(Bk.Term.Mat{nm, x1, y1}) == Pg.Term.size(_) : Nat}
      %Equal.sym(Nat, Pg.Term.size(x1), Pg.Term.size(x2), ex) :
        {1n+Nat.add(_, Pg.Term.size(y1)) == 1n+Nat.add(Pg.Term.size(x2), Pg.Term.size(y2)) : Nat}
      Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(x2), z), Pg.Term.size(y1), Pg.Term.size(y2), ey)

def sp.v_build_size_eq(tg: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat, +q: Bk.Quan,
  r2a: Nat -> Maybe<&2, Bk.Term>, r3a: Nat -> Maybe<&2, Bk.Term>,
  r3pa: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  r2b: Nat -> Maybe<&2, Bk.Term>, r3b: Nat -> Maybe<&2, Bk.Term>,
  r3pb: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  +t1: Bk.Term, +t2: Bk.Term,
  h2: @+e1:Nat -> @+e2:Nat -> @+u1:Bk.Term -> @+u2:Bk.Term ->
    {r2a(e1) == Some{u1} : Maybe<&2, Bk.Term>} -> {r2b(e2) == Some{u2} : Maybe<&2, Bk.Term>} ->
    {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat},
  h3: @+e1:Nat -> @+e2:Nat -> @+u1:Bk.Term -> @+u2:Bk.Term ->
    {r3a(e1) == Some{u1} : Maybe<&2, Bk.Term>} -> {r3b(e2) == Some{u2} : Maybe<&2, Bk.Term>} ->
    {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat},
  hp: @+atg:U32 -> @+a1:Nat -> @+b1:Nat -> @+a2:Nat -> @+b2:Nat ->
    @-f1:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> @-f2:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) ->
    @+u1:Bk.Term -> @+u2:Bk.Term ->
    {r3pa(atg, a1, b1, f1) == Some{u1} : Maybe<&2, Bk.Term>} ->
    {r3pb(atg, a2, b2, f2) == Some{u2} : Maybe<&2, Bk.Term>} ->
    (@+x1:Bk.Term -> @+y1:Bk.Term -> @+x2:Bk.Term -> @+y2:Bk.Term ->
      {Pg.Term.size(x1) == Pg.Term.size(x2) : Nat} -> {Pg.Term.size(y1) == Pg.Term.size(y2) : Nat} ->
      {f1(x1, y1) == Some{u1} : Maybe<&2, Bk.Term>} -> {f2(x2, y2) == Some{u2} : Maybe<&2, Bk.Term>} ->
      {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat}) ->
    {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat},
  +eb1: {Hp.V.build(tg, x, m, c, d1, q, r2a, r3a, r3pa) == Some{t1} : Maybe<&2, Bk.Term>},
  +eb2: {Hp.V.build(tg, x, m, c, d2, q, r2b, r3b, r3pb) == Some{t2} : Maybe<&2, Bk.Term>}) ->
  {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  match tg eb1 eb2:
    case 0n eb1 eb2:
      +e1 = sp.some_inj(Bk.Term, Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d1, U32.to_nat(Hp.Fd(2n, m, c)))}, t1, eb1)
      +e2 = sp.some_inj(Bk.Term, Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d2, U32.to_nat(Hp.Fd(2n, m, c)))}, t2, eb2)
      %e1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
      %e2 : {1n == Pg.Term.size(_) : Nat}
      {==}
    case 1n eb1 eb2:
      Equal.cong(Bk.Term, Nat, Pg.Term.size, t1, t2,
        sp.some_inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1},
          Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)), Some{t2},
          Equal.sym(Maybe<&2, Bk.Term>, Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)), Some{t1}, eb1), eb2)))
    case 2n eb1 eb2:
      sp.mk2_elim(a => b => Bk.Term.Ann{a, b}, r2a(d1), r3a(d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +b1 => +ea1 => +eb1a => +et1 =>
          sp.mk2_elim(a => b => Bk.Term.Ann{a, b}, r2b(d2), r3b(d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +b2 => +ea2 => +eb2a => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.Ann{a1, b1}) == Pg.Term.size(_) : Nat}
              %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2)) :
                {1n+Nat.add(_, Pg.Term.size(b1)) == 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)) : Nat}
              Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), z), Pg.Term.size(b1), Pg.Term.size(b2), h3(d1, d2, b1, b2, eb1a, eb2a))))
    case 3n eb1 eb2:
      sp.mk2_elim(a => b => Bk.Term.Let{q, a, b}, r2a(d1), r3a(1n+d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +b1 => +ea1 => +eb1a => +et1 =>
          sp.mk2_elim(a => b => Bk.Term.Let{q, a, b}, r2b(d2), r3b(1n+d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +b2 => +ea2 => +eb2a => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.Let{q, a1, b1}) == Pg.Term.size(_) : Nat}
              %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2)) :
                {1n+Nat.add(_, Pg.Term.size(b1)) == 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)) : Nat}
              Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), z), Pg.Term.size(b1), Pg.Term.size(b2), h3(1n+d1, 1n+d2, b1, b2, eb1a, eb2a))))
    case 4n eb1 eb2:
      sp.mk1_elim(a => Bk.Term.Typ{a}, r2a(d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +ea1 => +et1 =>
          sp.mk1_elim(a => Bk.Term.Typ{a}, r2b(d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +ea2 => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.Typ{a1}) == Pg.Term.size(_) : Nat}
              Equal.cong(Nat, Nat, z => 1n+z, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2))))
    case 5n eb1 eb2:
      sp.mk2_elim(a => b => Bk.Term.Min{a, b}, r2a(d1), r3a(d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +b1 => +ea1 => +eb1a => +et1 =>
          sp.mk2_elim(a => b => Bk.Term.Min{a, b}, r2b(d2), r3b(d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +b2 => +ea2 => +eb2a => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.Min{a1, b1}) == Pg.Term.size(_) : Nat}
              %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2)) :
                {1n+Nat.add(_, Pg.Term.size(b1)) == 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)) : Nat}
              Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), z), Pg.Term.size(b1), Pg.Term.size(b2), h3(d1, d2, b1, b2, eb1a, eb2a))))
    case 6n eb1 eb2:
      sp.mk2_elim(a => b => Bk.Term.All{q, a, b}, r2a(d1), r3a(1n+d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +b1 => +ea1 => +eb1a => +et1 =>
          sp.mk2_elim(a => b => Bk.Term.All{q, a, b}, r2b(d2), r3b(1n+d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +b2 => +ea2 => +eb2a => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.All{q, a1, b1}) == Pg.Term.size(_) : Nat}
              %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2)) :
                {1n+Nat.add(_, Pg.Term.size(b1)) == 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)) : Nat}
              Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), z), Pg.Term.size(b1), Pg.Term.size(b2), h3(1n+d1, 1n+d2, b1, b2, eb1a, eb2a))))
    case 7n eb1 eb2:
      sp.mk1_elim(a => Bk.Term.Lam{q, a}, r2a(1n+d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +ea1 => +et1 =>
          sp.mk1_elim(a => Bk.Term.Lam{q, a}, r2b(1n+d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +ea2 => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.Lam{q, a1}) == Pg.Term.size(_) : Nat}
              Equal.cong(Nat, Nat, z => 1n+z, Pg.Term.size(a1), Pg.Term.size(a2), h2(1n+d1, 1n+d2, a1, a2, ea1, ea2))))
    case 8n eb1 eb2:
      sp.mk2_elim(a => b => Bk.Term.App{q, a, b}, r2a(d1), r3a(d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +b1 => +ea1 => +eb1a => +et1 =>
          sp.mk2_elim(a => b => Bk.Term.App{q, a, b}, r2b(d2), r3b(d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +b2 => +ea2 => +eb2a => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.App{q, a1, b1}) == Pg.Term.size(_) : Nat}
              %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2)) :
                {1n+Nat.add(_, Pg.Term.size(b1)) == 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)) : Nat}
              Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), z), Pg.Term.size(b1), Pg.Term.size(b2), h3(d1, d2, b1, b2, eb1a, eb2a))))
    case 9n eb1 eb2:
      sp.mk2_elim(a => b => Bk.Term.Sig{q, a, b}, r2a(d1), r3a(1n+d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +b1 => +ea1 => +eb1a => +et1 =>
          sp.mk2_elim(a => b => Bk.Term.Sig{q, a, b}, r2b(d2), r3b(1n+d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +b2 => +ea2 => +eb2a => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.Sig{q, a1, b1}) == Pg.Term.size(_) : Nat}
              %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2)) :
                {1n+Nat.add(_, Pg.Term.size(b1)) == 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)) : Nat}
              Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), z), Pg.Term.size(b1), Pg.Term.size(b2), h3(1n+d1, 1n+d2, b1, b2, eb1a, eb2a))))
    case 10n eb1 eb2:
      sp.mk2_elim(a => b => Bk.Term.Tup{q, a, b}, r2a(d1), r3a(d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +b1 => +ea1 => +eb1a => +et1 =>
          sp.mk2_elim(a => b => Bk.Term.Tup{q, a, b}, r2b(d2), r3b(d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +b2 => +ea2 => +eb2a => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.Tup{q, a1, b1}) == Pg.Term.size(_) : Nat}
              %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2)) :
                {1n+Nat.add(_, Pg.Term.size(b1)) == 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)) : Nat}
              Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), z), Pg.Term.size(b1), Pg.Term.size(b2), h3(d1, d2, b1, b2, eb1a, eb2a))))
    case 11n eb1 eb2:
      sp.mk1_elim(a => Bk.Term.Prj{a}, r2a(d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +ea1 => +et1 =>
          sp.mk1_elim(a => Bk.Term.Prj{a}, r2b(d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +ea2 => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.Prj{a1}) == Pg.Term.size(_) : Nat}
              Equal.cong(Nat, Nat, z => 1n+z, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2))))
    case 12n eb1 eb2:
      Equal.cong(Bk.Term, Nat, Pg.Term.size, t1, t2,
        sp.some_inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1},
          Hp.V.enu(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)), Some{t2},
          Equal.sym(Maybe<&2, Bk.Term>, Hp.V.enu(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)), Some{t1}, eb1), eb2)))
    case 13n eb1 eb2:
      Equal.cong(Bk.Term, Nat, Pg.Term.size, t1, t2,
        sp.some_inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1},
          Hp.V.lab(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c))), Some{t2},
          Equal.sym(Maybe<&2, Bk.Term>, Hp.V.lab(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c))), Some{t1}, eb1), eb2)))
    case 14n eb1 eb2:
      hp(Mc.T.pair(), d1, d1, d2, d2,
        a => b => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{a}, Some{b}),
        a => b => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{a}, Some{b}),
        t1, t2, eb1, eb2,
        +x1 => +y1 => +x2 => +y2 => +ex => +ey => +ef1 => +ef2 =>
          sp.v_mat_size_eq(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), x1, y1, x2, y2, t1, t2, ex, ey, ef1, ef2))
    case 15n eb1 eb2:
      Equal.cong(Bk.Term, Nat, Pg.Term.size, t1, t2,
        sp.some_inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1}, Some{Bk.Term.Efq{}}, Some{t2},
          Equal.sym(Maybe<&2, Bk.Term>, Some{Bk.Term.Efq{}}, Some{t1}, eb1), eb2)))
    case 16n eb1 eb2:
      sp.bind_elim(r2a(d1), a => r3pa(Mc.T.pair(), d1, d1, b => T => Some{Bk.Term.Eql{a, b, T}}), t1,
        {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +ea1 => +er1 =>
          sp.bind_elim(r2b(d2), a => r3pb(Mc.T.pair(), d2, d2, b => T => Some{Bk.Term.Eql{a, b, T}}), t2,
            {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +ea2 => +er2 =>
              +esa = h2(d1, d2, a1, a2, ea1, ea2)
              hp(Mc.T.pair(), d1, d1, d2, d2,
                b => T => Some{Bk.Term.Eql{a1, b, T}}, b => T => Some{Bk.Term.Eql{a2, b, T}},
                t1, t2, er1, er2,
                +x1 => +y1 => +x2 => +y2 => +ex => +ey => +ef1 => +ef2 =>
                  +et1 = sp.some_inj(Bk.Term, Bk.Term.Eql{a1, x1, y1}, t1, ef1)
                  +et2 = sp.some_inj(Bk.Term, Bk.Term.Eql{a2, x2, y2}, t2, ef2)
                  %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
                  %et2 : {Pg.Term.size(Bk.Term.Eql{a1, x1, y1}) == Pg.Term.size(_) : Nat}
                  %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), esa) :
                    {1n+Nat.add(_, Nat.add(Pg.Term.size(x1), Pg.Term.size(y1))) == 1n+Nat.add(Pg.Term.size(a2), Nat.add(Pg.Term.size(x2), Pg.Term.size(y2))) : Nat}
                  %Equal.sym(Nat, Pg.Term.size(x1), Pg.Term.size(x2), ex) :
                    {1n+Nat.add(Pg.Term.size(a2), Nat.add(_, Pg.Term.size(y1))) == 1n+Nat.add(Pg.Term.size(a2), Nat.add(Pg.Term.size(x2), Pg.Term.size(y2))) : Nat}
                  Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), Nat.add(Pg.Term.size(x2), z)), Pg.Term.size(y1), Pg.Term.size(y2), ey))))
    case 17n eb1 eb2:
      Equal.cong(Bk.Term, Nat, Pg.Term.size, t1, t2,
        sp.some_inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1}, Some{Bk.Term.Rfl{}}, Some{t2},
          Equal.sym(Maybe<&2, Bk.Term>, Some{Bk.Term.Rfl{}}, Some{t1}, eb1), eb2)))
    case 18n eb1 eb2:
      sp.bind_elim(r2a(d1), e => r3pa(Mc.T.rwt_pf(), 2n+d1, d1, P => f => Some{Bk.Term.Rwt{e, P, f}}), t1,
        {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +ea1 => +er1 =>
          sp.bind_elim(r2b(d2), e => r3pb(Mc.T.rwt_pf(), 2n+d2, d2, P => f => Some{Bk.Term.Rwt{e, P, f}}), t2,
            {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +ea2 => +er2 =>
              +esa = h2(d1, d2, a1, a2, ea1, ea2)
              hp(Mc.T.rwt_pf(), 2n+d1, d1, 2n+d2, d2,
                P => f => Some{Bk.Term.Rwt{a1, P, f}}, P => f => Some{Bk.Term.Rwt{a2, P, f}},
                t1, t2, er1, er2,
                +x1 => +y1 => +x2 => +y2 => +ex => +ey => +ef1 => +ef2 =>
                  +et1 = sp.some_inj(Bk.Term, Bk.Term.Rwt{a1, x1, y1}, t1, ef1)
                  +et2 = sp.some_inj(Bk.Term, Bk.Term.Rwt{a2, x2, y2}, t2, ef2)
                  %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
                  %et2 : {Pg.Term.size(Bk.Term.Rwt{a1, x1, y1}) == Pg.Term.size(_) : Nat}
                  %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), esa) :
                    {1n+Nat.add(_, Nat.add(Pg.Term.size(x1), Pg.Term.size(y1))) == 1n+Nat.add(Pg.Term.size(a2), Nat.add(Pg.Term.size(x2), Pg.Term.size(y2))) : Nat}
                  %Equal.sym(Nat, Pg.Term.size(x1), Pg.Term.size(x2), ex) :
                    {1n+Nat.add(Pg.Term.size(a2), Nat.add(_, Pg.Term.size(y1))) == 1n+Nat.add(Pg.Term.size(a2), Nat.add(Pg.Term.size(x2), Pg.Term.size(y2))) : Nat}
                  Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), Nat.add(Pg.Term.size(x2), z)), Pg.Term.size(y1), Pg.Term.size(y2), ey))))
    case 19n eb1 eb2:
      +w = Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)),
        Some{Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c))}, None{})
      Equal.cong(Bk.Term, Nat, Pg.Term.size, t1, t2,
        sp.some_inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1}, w, Some{t2},
          Equal.sym(Maybe<&2, Bk.Term>, w, Some{t1}, eb1), eb2)))
    case 20n eb1 eb2:
      Equal.cong(Bk.Term, Nat, Pg.Term.size, t1, t2,
        sp.some_inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1}, Some{Hp.V.u32(Hp.Fd(2n, m, c))}, Some{t2},
          Equal.sym(Maybe<&2, Bk.Term>, Some{Hp.V.u32(Hp.Fd(2n, m, c))}, Some{t1}, eb1), eb2)))
    case 21n eb1 eb2:
      Equal.cong(Bk.Term, Nat, Pg.Term.size, t1, t2,
        sp.some_inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1}, Some{Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c)))}, Some{t2},
          Equal.sym(Maybe<&2, Bk.Term>, Some{Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c)))}, Some{t1}, eb1), eb2)))
    case 22n eb1 eb2:
      sp.mk2_elim(h => tl => Hp.V.con(h, tl), r2a(d1), r3a(d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +b1 => +ea1 => +eb1a => +et1 =>
          sp.mk2_elim(h => tl => Hp.V.con(h, tl), r2b(d2), r3b(d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +b2 => +ea2 => +eb2a => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Hp.V.con(a1, b1)) == Pg.Term.size(_) : Nat}
              %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2)) :
                {3n+Nat.add(_, 1n+Nat.add(Pg.Term.size(b1), 1n)) == 3n+Nat.add(Pg.Term.size(a2), 1n+Nat.add(Pg.Term.size(b2), 1n)) : Nat}
              Equal.cong(Nat, Nat, z => 3n+Nat.add(Pg.Term.size(a2), 1n+Nat.add(z, 1n)), Pg.Term.size(b1), Pg.Term.size(b2), h3(d1, d2, b1, b2, eb1a, eb2a))))
    case 23n+_ eb1 _:
      sp.none_ne_some(Bk.Term, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, t1, eb1)

def sp.v_tm_size_same_g(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat, +t1: Bk.Term, +t2: Bk.Term,
  +h1: {Hp.V.tm(g, x, m, c, d1) == Some{t1} : Maybe<&2, Bk.Term>},
  +h2: {Hp.V.tm(g, x, m, c, d2) == Some{t2} : Maybe<&2, Bk.Term>}) ->
  {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  match g h1 h2:
    case 0n h1 _:
      sp.none_ne_some(Bk.Term, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, t1, h1)
    case 1n h1 h2:
      +eb1 = sp.snd({U32.is_zero(c) == False{} : Bool},
        {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d1, Hp.V.quan(Hp.Qn(m, c)),
          e => None{}, e => None{}, tg => a => b => k => None{}) == Some{t1} : Maybe<&2, Bk.Term>},
        sp.keep_some(U32.is_zero(c),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d1, Hp.V.quan(Hp.Qn(m, c)),
            e => None{}, e => None{}, tg => a => b => k => None{}),
          x, m, c, d1, t1, h1))
      +eb2 = sp.snd({U32.is_zero(c) == False{} : Bool},
        {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d2, Hp.V.quan(Hp.Qn(m, c)),
          e => None{}, e => None{}, tg => a => b => k => None{}) == Some{t2} : Maybe<&2, Bk.Term>},
        sp.keep_some(U32.is_zero(c),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d2, Hp.V.quan(Hp.Qn(m, c)),
            e => None{}, e => None{}, tg => a => b => k => None{}),
          x, m, c, d2, t2, h2))
      sp.v_build_size_eq(U32.to_nat(Hp.Tg(m, c)), x, m, c, d1, d2, Hp.V.quan(Hp.Qn(m, c)),
        e => None{}, e => None{}, tg => a => b => k => None{},
        e => None{}, e => None{}, tg => a => b => k => None{},
        t1, t2,
        +_ => +_ => +u1 => +u2 => +en => +_ => sp.none_ne_some(Bk.Term, {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat}, u1, en),
        +_ => +_ => +u1 => +u2 => +en => +_ => sp.none_ne_some(Bk.Term, {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat}, u1, en),
        +_ => +_ => +_ => +_ => +_ => _ => _ => +u1 => +u2 => +en => +_ => _ => sp.none_ne_some(Bk.Term, {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat}, u1, en),
        eb1, eb2)
    case 2n++f2 h1 h2:
      +p = Hp.Fd(3n, m, c)
      +eb1 = sp.snd({U32.is_zero(c) == False{} : Bool},
        {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d1, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
          e => Hp.V.tm(1n+f2, x, m, p, e),
          tg => a => b => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), a), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), b), k)) == Some{t1} : Maybe<&2, Bk.Term>},
        sp.keep_some(U32.is_zero(c),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d1, Hp.V.quan(Hp.Qn(m, c)),
            e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
            e => Hp.V.tm(1n+f2, x, m, p, e),
            tg => a => b => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), a), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), b), k)),
          x, m, c, d1, t1, h1))
      +eb2 = sp.snd({U32.is_zero(c) == False{} : Bool},
        {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d2, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
          e => Hp.V.tm(1n+f2, x, m, p, e),
          tg => a => b => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), a), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), b), k)) == Some{t2} : Maybe<&2, Bk.Term>},
        sp.keep_some(U32.is_zero(c),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d2, Hp.V.quan(Hp.Qn(m, c)),
            e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
            e => Hp.V.tm(1n+f2, x, m, p, e),
            tg => a => b => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), a), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), b), k)),
          x, m, c, d2, t2, h2))
      sp.v_build_size_eq(U32.to_nat(Hp.Tg(m, c)), x, m, c, d1, d2, Hp.V.quan(Hp.Qn(m, c)),
        e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
        e => Hp.V.tm(1n+f2, x, m, p, e),
        tg => a => b => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), a), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), b), k),
        e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
        e => Hp.V.tm(1n+f2, x, m, p, e),
        tg => a => b => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), a), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), b), k),
        t1, t2,
        +e1 => +e2 => +u1 => +u2 => +ea => +eb => sp.v_tm_size_same_g(1n+f2, x, m, Hp.Fd(2n, m, c), e1, e2, u1, u2, ea, eb),
        +e1 => +e2 => +u1 => +u2 => +ea => +eb => sp.v_tm_size_same_g(1n+f2, x, m, p, e1, e2, u1, u2, ea, eb),
        +atg => +a1 => +b1 => +a2 => +b2 => fn1 => fn2 => +u1 => +u2 => +er1 => +er2 => cont =>
          sp.aux_elim(m, p, atg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), a1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), b1), fn1, u1,
            {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat}, er1,
            +x1 => +y1 => +ex1 => +ey1 => +_ => +ef1 =>
              sp.aux_elim(m, p, atg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), a2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), b2), fn2, u2,
                {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat}, er2,
                +x2 => +y2 => +ex2 => +ey2 => +_ => +ef2 =>
                  cont(x1, y1, x2, y2,
                    sp.v_tm_size_same_g(f2, x, m, Hp.Fd(2n, m, p), a1, a2, x1, x2, ex1, ex2),
                    sp.v_tm_size_same_g(f2, x, m, Hp.Fd(3n, m, p), b1, b2, y1, y2, ey1, ey2), ef1, ef2))),
        eb1, eb2)

def sp.v_tm_size_eq(+g1: Nat, +g2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat, +t1: Bk.Term, +t2: Bk.Term,
  +h1: {Hp.V.tm(g1, x, m, c, d1) == Some{t1} : Maybe<&2, Bk.Term>},
  +h2: {Hp.V.tm(g2, x, m, c, d2) == Some{t2} : Maybe<&2, Bk.Term>}) ->
  {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  +h1m = Hp.view.more(g1, g2, x, m, c, d1, t1, h1)
  +h2m0 = Hp.view.more(g2, g1, x, m, c, d2, t2, h2)
  +h2m : {Hp.V.tm(Nat.add(g1, g2), x, m, c, d2) == Some{t2} : Maybe<&2, Bk.Term>} =
    (%sp.nat_add_comm(g2, g1) : {Hp.V.tm(_, x, m, c, d2) == Some{t2} : Maybe<&2, Bk.Term>}; h2m0)
  sp.v_tm_size_same_g(Nat.add(g1, g2), x, m, c, d1, d2, t1, t2, h1m, h2m)

def sp.cell_sz_le(+x: Hp.Cx, +m: Cr.Cir.Cells, +u: U32, +N: Nat) -> Type:
  (@+g1:Nat -> @+d1:Nat -> @+tu:Bk.Term ->
    {Hp.V.tm(g1, x, m, u, d1) == Some{tu} : Maybe<&2, Bk.Term>} -> N.Le(Pg.Term.size(tu), N)) &
  (@+g1:Nat -> @+g2:Nat -> @+d1:Nat -> @+d2:Nat -> @+a:Bk.Term -> @+b:Bk.Term ->
    {U32.is_eq(Hp.Tg(m, u), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, u), Mc.T.rwt_pf()) == True{} : Bool} ->
    {Hp.V.tm(g1, x, m, Hp.Fd(2n, m, u), d1) == Some{a} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(g2, x, m, Hp.Fd(3n, m, u), d2) == Some{b} : Maybe<&2, Bk.Term>} ->
    N.Le(Nat.add(Pg.Term.size(a), Pg.Term.size(b)), N))

def sp.cell_sz_le_mono(+x: Hp.Cx, +m: Cr.Cir.Cells, +u: U32, +N1: Nat, +N2: Nat,
  +hle: N.Le(N1, N2), h: sp.cell_sz_le(x, m, u, N1)) -> sp.cell_sz_le(x, m, u, N2):
  sp.pair_elim(
    @+g1:Nat -> @+d1:Nat -> @+tu:Bk.Term -> {Hp.V.tm(g1, x, m, u, d1) == Some{tu} : Maybe<&2, Bk.Term>} -> N.Le(Pg.Term.size(tu), N1),
    @+g1:Nat -> @+g2:Nat -> @+d1:Nat -> @+d2:Nat -> @+a:Bk.Term -> @+b:Bk.Term ->
      {U32.is_eq(Hp.Tg(m, u), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, u), Mc.T.rwt_pf()) == True{} : Bool} ->
      {Hp.V.tm(g1, x, m, Hp.Fd(2n, m, u), d1) == Some{a} : Maybe<&2, Bk.Term>} ->
      {Hp.V.tm(g2, x, m, Hp.Fd(3n, m, u), d2) == Some{b} : Maybe<&2, Bk.Term>} ->
      N.Le(Nat.add(Pg.Term.size(a), Pg.Term.size(b)), N1),
    sp.cell_sz_le(x, m, u, N2), h,
    f1 => f2 =>
      (+g1 => +d1 => +tu => htm => N.le_trans(Pg.Term.size(tu), N1, N2, f1(g1, d1, tu, htm), hle),
       +g1 => +g2 => +d1 => +d2 => +a => +b => +htg => +ha => +hb =>
         N.le_trans(Nat.add(Pg.Term.size(a), Pg.Term.size(b)), N1, N2, f2(g1, g2, d1, d2, a, b, htg, ha, hb), hle)))

def sp.bool_and_false_r(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def sp.v_tag_le18(t: Bk.Term) -> {U32.is_le(Hp.V.tag(t), 18) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ref{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.App{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

def sp.v_tm_not_aux(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +htm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +haux: {U32.is_eq(Hp.Tg(m, c), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, c), Mc.T.rwt_pf()) == True{} : Bool}) -> Empty:
  +etg = Hp.view.tag(g, x, m, c, d, t, htm)
  +h2324 : {U32.is_le(23, Hp.Tg(m, c)) == True{} : Bool} =
    K.bool.case(U32.is_eq(Hp.Tg(m, c), 23), {U32.is_le(23, Hp.Tg(m, c)) == True{} : Bool},
      +e23 => (%Equal.sym(U32, Hp.Tg(m, c), 23, sp.u32_cmp_eq(Hp.Tg(m, c), 23, e23)) : {U32.is_le(23, _) == True{} : Bool}; {==}),
      +n23 =>
        +e24 : {U32.is_eq(Hp.Tg(m, c), 24) == True{} : Bool} = (%n23 : {Bool.or(_, U32.is_eq(Hp.Tg(m, c), 24)) == True{} : Bool}; haux)
        %Equal.sym(U32, Hp.Tg(m, c), 24, sp.u32_cmp_eq(Hp.Tg(m, c), 24, e24)) : {U32.is_le(23, _) == True{} : Bool}
        {==})
  +hnot19 : {U32.is_le(Hp.Tg(m, c), 22) == False{} : Bool} =
    K.bool.case(U32.is_le(Hp.Tg(m, c), 22), {U32.is_le(Hp.Tg(m, c), 22) == False{} : Bool},
      +hle => K.bool.ff({U32.is_le(Hp.Tg(m, c), 22) == False{} : Bool}, RP.pr.u32_le_trans(23, Hp.Tg(m, c), 22, h2324, hle)),
      +hnle => hnle)
  +eof : {Hp.V.tag.of(Hp.Tg(m, c)) == Hp.Tg(m, c) : U32} =
    %Equal.sym(Bool, U32.is_le(Hp.Tg(m, c), 22), False{}, hnot19) :
      {Bool.pick(U32, U32.is_le(19, Hp.Tg(m, c)) && _, 10, Hp.Tg(m, c)) == Hp.Tg(m, c) : U32}
    %Equal.sym(Bool, U32.is_le(19, Hp.Tg(m, c)) && False{}, False{}, sp.bool_and_false_r(U32.is_le(19, Hp.Tg(m, c)))) :
      {Bool.pick(U32, _, 10, Hp.Tg(m, c)) == Hp.Tg(m, c) : U32}
    {==}
  +etg2 = Equal.trans(U32, Hp.Tg(m, c), Hp.V.tag.of(Hp.Tg(m, c)), Hp.V.tag(t),
    Equal.sym(U32, Hp.V.tag.of(Hp.Tg(m, c)), Hp.Tg(m, c), eof), etg)
  +h2318 : {U32.is_le(23, 18) == True{} : Bool} =
    RP.pr.u32_le_trans(23, Hp.V.tag(t), 18, (%etg2 : {U32.is_le(23, _) == True{} : Bool}; h2324), sp.v_tag_le18(t))
  K.bool.ff(Empty, h2318)

def sp.v_kid_sz_lt(t: Bk.Term, k: Nat, +tk: Bk.Term, +e: {Hp.V.kid(t, k) == Some{tk} : Maybe<&2, Bk.Term>}) ->
  N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)):
  match t k e:
    case Bk.Term.Ann{+a, +b} 2n e:
      %sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Ann{+a, +b} 3n e:
      %sp.some_inj(Bk.Term, b, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Let{_, +a, +b} 2n e:
      %sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Let{_, +a, +b} 3n e:
      %sp.some_inj(Bk.Term, b, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Typ{+a} 2n e:
      %sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Pg.Term.size(a))
      N.le_refl(Pg.Term.size(a))
    case Bk.Term.Min{+a, +b} 2n e:
      %sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Min{+a, +b} 3n e:
      %sp.some_inj(Bk.Term, b, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.All{_, +a, +b} 2n e:
      %sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.All{_, +a, +b} 3n e:
      %sp.some_inj(Bk.Term, b, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Lam{_, +a} 2n e:
      %sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Pg.Term.size(a))
      N.le_refl(Pg.Term.size(a))
    case Bk.Term.App{_, +a, +b} 2n e:
      %sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.App{_, +a, +b} 3n e:
      %sp.some_inj(Bk.Term, b, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Sig{_, +a, +b} 2n e:
      %sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Sig{_, +a, +b} 3n e:
      %sp.some_inj(Bk.Term, b, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Tup{_, +a, +b} 2n e:
      %sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Tup{_, +a, +b} 3n e:
      %sp.some_inj(Bk.Term, b, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Prj{+a} 2n e:
      %sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Pg.Term.size(a))
      N.le_refl(Pg.Term.size(a))
    case Bk.Term.Eql{+a, +b, +c} 2n e:
      %sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))))
      N.le_add_r(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c)))
    case Bk.Term.Rwt{+a, +b, +c} 2n e:
      %sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))))
      N.le_add_r(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c)))
    case Bk.Term.Ann{_, _} 4n+_ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Let{_, _, _} 4n+_ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Typ{_} 3n+_ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Min{_, _} 4n+_ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.All{_, _, _} 4n+_ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Lam{_, _} 3n+_ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.App{_, _, _} 4n+_ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Sig{_, _, _} 4n+_ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Tup{_, _, _} 4n+_ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Prj{_} 3n+_ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Eql{_, _, _} 3n+_ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Rwt{_, _, _} 3n+_ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Ann{_, _} 0n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Ann{_, _} 1n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Let{_, _, _} 0n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Let{_, _, _} 1n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Typ{_} 0n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Typ{_} 1n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Min{_, _} 0n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Min{_, _} 1n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.All{_, _, _} 0n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.All{_, _, _} 1n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Lam{_, _} 0n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Lam{_, _} 1n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.App{_, _, _} 0n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.App{_, _, _} 1n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Sig{_, _, _} 0n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Sig{_, _, _} 1n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Tup{_, _, _} 0n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Tup{_, _, _} 1n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Prj{_} 0n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Prj{_} 1n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Eql{_, _, _} 0n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Eql{_, _, _} 1n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Rwt{_, _, _} 0n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Rwt{_, _, _} 1n e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Var{_} _ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Ref{_} _ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Enu{_} _ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Lab{_} _ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Mat{_, _, _} _ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Efq{} _ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Rfl{} _ e:
      sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)

def sp.v_aux_sz_lt(t: Bk.Term, +a: Bk.Term, +b: Bk.Term,
  +ea: {Hp.V.aux.a(t) == Some{a} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.aux.b(t) == Some{b} : Maybe<&2, Bk.Term>}) ->
  N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)):
  match t ea eb:
    case Bk.Term.Mat{_, +h, +m} ea eb:
      %sp.some_inj(Bk.Term, h, a, ea) : N.Le(1n+Nat.add(Pg.Term.size(_), Pg.Term.size(b)), 1n+Nat.add(Pg.Term.size(h), Pg.Term.size(m)))
      %sp.some_inj(Bk.Term, m, b, eb) : N.Le(1n+Nat.add(Pg.Term.size(h), Pg.Term.size(_)), 1n+Nat.add(Pg.Term.size(h), Pg.Term.size(m)))
      N.le_refl(Nat.add(Pg.Term.size(h), Pg.Term.size(m)))
    case Bk.Term.Eql{+e0, +b0, +T0} ea eb:
      %sp.some_inj(Bk.Term, b0, a, ea) : N.Le(1n+Nat.add(Pg.Term.size(_), Pg.Term.size(b)), 1n+Nat.add(Pg.Term.size(e0), Nat.add(Pg.Term.size(b0), Pg.Term.size(T0))))
      %sp.some_inj(Bk.Term, T0, b, eb) : N.Le(1n+Nat.add(Pg.Term.size(b0), Pg.Term.size(_)), 1n+Nat.add(Pg.Term.size(e0), Nat.add(Pg.Term.size(b0), Pg.Term.size(T0))))
      N.le_add_l(Pg.Term.size(e0), Nat.add(Pg.Term.size(b0), Pg.Term.size(T0)))
    case Bk.Term.Rwt{+e0, +P0, +f0} ea eb:
      %sp.some_inj(Bk.Term, P0, a, ea) : N.Le(1n+Nat.add(Pg.Term.size(_), Pg.Term.size(b)), 1n+Nat.add(Pg.Term.size(e0), Nat.add(Pg.Term.size(P0), Pg.Term.size(f0))))
      %sp.some_inj(Bk.Term, f0, b, eb) : N.Le(1n+Nat.add(Pg.Term.size(P0), Pg.Term.size(_)), 1n+Nat.add(Pg.Term.size(e0), Nat.add(Pg.Term.size(P0), Pg.Term.size(f0))))
      N.le_add_l(Pg.Term.size(e0), Nat.add(Pg.Term.size(P0), Pg.Term.size(f0)))
    case Bk.Term.Var{_} ea _:
      sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Ref{_} ea _:
      sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Ann{_, _} ea _:
      sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Let{_, _, _} ea _:
      sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Typ{_} ea _:
      sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Min{_, _} ea _:
      sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.All{_, _, _} ea _:
      sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Lam{_, _} ea _:
      sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.App{_, _, _} ea _:
      sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Sig{_, _, _} ea _:
      sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Tup{_, _, _} ea _:
      sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Prj{_} ea _:
      sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Enu{_} ea _:
      sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Lab{_} ea _:
      sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Efq{} ea _:
      sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Rfl{} ea _:
      sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)

def sp.v_con_sz_lt_h(+h: Bk.Term, +tl: Bk.Term) -> N.Le(1n+Pg.Term.size(h), Pg.Term.size(Hp.V.con(h, tl))):
  N.le_succ(Pg.Term.size(h), 1n+Nat.add(Pg.Term.size(h), 1n+Nat.add(Pg.Term.size(tl), 1n)),
    N.le_succ(Pg.Term.size(h), Nat.add(Pg.Term.size(h), 1n+Nat.add(Pg.Term.size(tl), 1n)),
      N.le_add_r(Pg.Term.size(h), 1n+Nat.add(Pg.Term.size(tl), 1n))))

def sp.v_con_sz_lt_tl(+h: Bk.Term, +tl: Bk.Term) -> N.Le(1n+Pg.Term.size(tl), Pg.Term.size(Hp.V.con(h, tl))):
  N.le_succ(Pg.Term.size(tl), 1n+Nat.add(Pg.Term.size(h), 1n+Nat.add(Pg.Term.size(tl), 1n)),
    N.le_succ(Pg.Term.size(tl), Nat.add(Pg.Term.size(h), 1n+Nat.add(Pg.Term.size(tl), 1n)),
      N.le_trans(Pg.Term.size(tl), 1n+Nat.add(Pg.Term.size(tl), 1n), Nat.add(Pg.Term.size(h), 1n+Nat.add(Pg.Term.size(tl), 1n)),
        N.le_succ(Pg.Term.size(tl), Nat.add(Pg.Term.size(tl), 1n), N.le_add_r(Pg.Term.size(tl), 1n)),
        N.le_add_l(Pg.Term.size(h), 1n+Nat.add(Pg.Term.size(tl), 1n)))))

def sp.mem_v_app_elim.go(z: Bool, +b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +u: U32, -G: Type,
  +ez: {U32.is_zero(b) == z : Bool},
  +hm: {K.Mem(Hp.V.app(b, xs, rest), u) == True{} : Bool},
  on_xs: @+hb:{U32.is_zero(b) == False{} : Bool} -> @+hx:{K.Mem(xs, u) == True{} : Bool} -> G,
  on_r: @+hr:{K.Mem(rest, u) == True{} : Bool} -> G) -> G:
  match z ez:
    case True{} ez:
      on_r((%ez : {K.Mem(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), u) == True{} : Bool}; hm))
    case False{} ez:
      +hm2 : {K.Mem(List.append(&2, U32, xs, rest), u) == True{} : Bool} =
        (%ez : {K.Mem(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), u) == True{} : Bool}; hm)
      RP.pr.mem_app_elim(xs, rest, u, G, hm2, +hx => on_xs(ez, hx), on_r)

def sp.mem_v_app_elim(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +u: U32, -G: Type,
  +hm: {K.Mem(Hp.V.app(b, xs, rest), u) == True{} : Bool},
  on_xs: @+hb:{U32.is_zero(b) == False{} : Bool} -> @+hx:{K.Mem(xs, u) == True{} : Bool} -> G,
  on_r: @+hr:{K.Mem(rest, u) == True{} : Bool} -> G) -> G:
  sp.mem_v_app_elim.go(U32.is_zero(b), b, xs, rest, u, G, {==}, hm, on_xs, on_r)

def sp.chk_not_build(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +p1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +p2 = p1 && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +p3 = p2 && (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}))
  +p4 = p3 && (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()))
  +p5 = p4 && Hp.V.q.ok(Hp.Qn(m, c), t)
  +p6 = p5 && Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +p7 = p6 && Hp.V.fv.ok(m, c)
  sp.not_t(Hp.Fl(m, c, Mc.F.build()),
    sp.and_l(p1, Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
    sp.and_l(p2, Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}),
    sp.and_l(p3, Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()),
    sp.and_l(p4, Hp.V.q.ok(Hp.Qn(m, c), t),
    sp.and_l(p5, Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
    sp.and_l(p6, Hp.V.fv.ok(m, c), sp.and_l(p7, Hp.V.st.ok(m, c), hc))))))))

def sp.v_mask_not_build(+m: Cr.Cir.Cells, +c: U32, +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}:
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hnb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}
  {==}

def sp.v_con_elim(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, -G: Type,
  +he: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +htg: {Hp.Tg(m, c) == Mc.T.con() : U32},
  cont: @+hd:Bk.Term -> @+tl:Bk.Term ->
    @+et:{t == Hp.V.con(hd, tl) : Bk.Term} ->
    @+eh:{Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{hd} : Maybe<&2, Bk.Term>} ->
    @+etl:{Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>} -> G) -> G:
  sp.elim(Bk.Term, hd => &tl:Bk.Term -> Pair({t == Hp.V.con(hd, tl) : Bk.Term},
    Pair({Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{hd} : Maybe<&2, Bk.Term>},
      {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>})),
    G, Hp.view.con(f, x, m, c, d, t, he, htg),
    +hd => p1 =>
      sp.elim(Bk.Term, tl => Pair({t == Hp.V.con(hd, tl) : Bk.Term},
        Pair({Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{hd} : Maybe<&2, Bk.Term>},
          {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>})),
        G, p1,
        +tl => p2 =>
          RP.pr.p_eq_elim(Bk.Term, t, Hp.V.con(hd, tl),
            Pair({Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{hd} : Maybe<&2, Bk.Term>},
              {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>}), G, p2,
            +et => p3 =>
              RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Some{hd},
                {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>}, G, p3,
                +eh => +etl => cont(hd, tl, et, eh, etl)))))

def sp.v_kid_elim(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +t: Bk.Term, -G: Type,
  +he: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool},
  +hd: {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(k, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool},
  cont: @+tk:Bk.Term ->
    @+evk:{Hp.V.kid(t, k) == Some{tk} : Maybe<&2, Bk.Term>} ->
    @+etk:{Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Some{tk} : Maybe<&2, Bk.Term>} -> G) -> G:
  RP.pr.vcells_kid_elim(f, x, m, c, d, k, t, G, he, hk, hd,
    +tk => +etk =>
      +evk = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.kid(t, k),
        Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))), Some{tk},
        Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))),
          Hp.V.kid(t, k), Hp.view.kid(f, x, m, c, d, k, t, he, hk, hd)), etk)
      cont(tk, evk, etk))

def sp.v_aux_elim(+f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, -G: Type,
  +he: {Hp.V.tm(2n+f2, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +haux: {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
  cont: @+ta:Bk.Term -> @+tb:Bk.Term ->
    @+hachk:{Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)) == True{} : Bool} ->
    @+eaa:{Hp.V.aux.a(t) == Some{ta} : Maybe<&2, Bk.Term>} ->
    @+ebb:{Hp.V.aux.b(t) == Some{tb} : Maybe<&2, Bk.Term>} ->
    @+ea:{Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Some{ta} : Maybe<&2, Bk.Term>} ->
    @+eb:{Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Some{tb} : Maybe<&2, Bk.Term>} -> G) -> G:
  RP.pr.vaux_elim(f2, x, m, c, d, t, G, he, haux,
    +ta => +tb => +hachk => +ea => +eb =>
      p = Hp.view.aux(f2, x, m, c, d, t, he, haux)
      RP.pr.p_eq_elim(Bool, Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)), True{},
        Pair({Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.aux.a(t) : Maybe<&2, Bk.Term>},
          {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.aux.b(t) : Maybe<&2, Bk.Term>}), G, p,
        +_ => p2 =>
          RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))),
            Hp.V.aux.a(t),
            {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.aux.b(t) : Maybe<&2, Bk.Term>}, G, p2,
            +ea0 => +eb0 =>
              +eaa = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.aux.a(t),
                Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))), Some{ta},
                Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))),
                  Hp.V.aux.a(t), ea0), ea)
              +ebb = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.aux.b(t),
                Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d), Some{tb},
                Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d),
                  Hp.V.aux.b(t), eb0), eb)
              cont(ta, tb, hachk, eaa, ebb, ea, eb))))

def sp.v_aux_tag_is_23_24(t: Bk.Term) ->
  {U32.is_eq(Hp.V.aux.tag(t), Mc.T.pair()) || U32.is_eq(Hp.V.aux.tag(t), Mc.T.rwt_pf()) == True{} : Bool}:
  match t:
    case Bk.Term.Rwt{_, _, _}: {==}
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ref{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.App{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}

def sp.mem_app_or_t(+xs: List<&2, U32>, +ys: List<&2, U32>, +u: U32,
  +hm: {K.Mem(List.append(&2, U32, xs, ys), u) == True{} : Bool}) ->
  Or({K.Mem(xs, u) == True{} : Bool}, {K.Mem(ys, u) == True{} : Bool}):
  RP.pr.mem_app_elim(xs, ys, u, Or({K.Mem(xs, u) == True{} : Bool}, {K.Mem(ys, u) == True{} : Bool}), hm,
    +hx => Inl{hx}, +hy => Inr{hy})

def sp.v_cells_sz_le_aux_pick(
  +f20: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +p: U32, +d: Nat, +t: Bk.Term, +u: U32,
  +ta: Bk.Term, +tb: Bk.Term,
  o: Or({K.Mem(Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), u) == True{} : Bool},
        {K.Mem(Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), u) == True{} : Bool}),
  +ea: {Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Some{ta} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) == Some{tb} : Maybe<&2, Bk.Term>},
  +hsz_ab: N.Le(1n+Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(t)),
  rec: @+c2:U32 -> @+d2:Nat -> @+t2:Bk.Term ->
    {Hp.V.tm(f20, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} ->
    {K.Mem(Hp.V.cells(f20, m, c2), u) == True{} : Bool} -> sp.cell_sz_le(x, m, u, Pg.Term.size(t2))) ->
  sp.cell_sz_le(x, m, u, Pg.Term.size(t)):
  match o:
    case Inl{+hm_a}:
      sp.cell_sz_le_mono(x, m, u, Pg.Term.size(ta), Pg.Term.size(t),
        N.le_trans(Pg.Term.size(ta), Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(t),
          N.le_add_r(Pg.Term.size(ta), Pg.Term.size(tb)),
          N.weaken(Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(t), hsz_ab)),
        rec(Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), ta, ea, hm_a))
    case Inr{+hm_b}:
      sp.cell_sz_le_mono(x, m, u, Pg.Term.size(tb), Pg.Term.size(t),
        N.le_trans(Pg.Term.size(tb), Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(t),
          N.le_add_l(Pg.Term.size(ta), Pg.Term.size(tb)),
          N.weaken(Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(t), hsz_ab)),
        rec(Hp.Fd(3n, m, p), d, tb, eb, hm_b))

def sp.v_cells_sz_le_aux(f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +u: U32,
  +htm: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +haux: {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
  +hm3k: {K.Mem(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), u) == True{} : Bool},
  rec: @+f2:Nat -> @+e:{f == 1n+f2 : Nat} -> @+c2:U32 -> @+d2:Nat -> @+t2:Bk.Term ->
    {Hp.V.tm(f2, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} ->
    {K.Mem(Hp.V.cells(f2, m, c2), u) == True{} : Bool} -> sp.cell_sz_le(x, m, u, Pg.Term.size(t2))) ->
  sp.cell_sz_le(x, m, u, Pg.Term.size(t)):
  match f htm hm3k rec:
    case 0n htm _ _:
      Empty.absurd(sp.cell_sz_le(x, m, u, Pg.Term.size(t)), Hp.view.aux_deep(x, m, c, d, t, htm, haux))
    case 1n+f2 htm hm3k rec:
      +f20 = f2
      +p = Hp.Fd(3n, m, c)
      sp.v_aux_elim(f20, x, m, c, d, t, sp.cell_sz_le(x, m, u, Pg.Term.size(t)), htm, haux,
        +ta => +tb => +hachk => +eaa => +ebb => +ea => +eb =>
          +emkp = RP.pr.vaux_mask_3(m, p, t, hachk)
          +hmp : {K.Mem(Con{p, List.append(&2, U32, Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), Hp.V.cells(f20, m, Hp.Fd(3n, m, p)))}, u) == True{} : Bool} =
            %sp.list_app_nil(U32, Hp.V.cells(f20, m, Hp.Fd(3n, m, p))) :
              {K.Mem(Con{p, List.append(&2, U32, Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), _)}, u) == True{} : Bool}
            (%emkp : {K.Mem(Con{p, Hp.V.app(U32.and(_, 1), Hp.V.cells(f20, m, Hp.Fd(2n, m, p)),
              Hp.V.app(U32.and(_, 2), Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), []))}, u) == True{} : Bool}; hm3k)
          +hsz_ab = sp.v_aux_sz_lt(t, ta, tb, eaa, ebb)
          K.bool.case(U32.is_eq(p, u), sp.cell_sz_le(x, m, u, Pg.Term.size(t)),
            +hep =>
              +epu = sp.u32_cmp_eq(p, u, hep)
              +hachk_u : {Hp.V.aux.chk(m, u, Hp.V.aux.tag(t)) == True{} : Bool} = (%epu : {Hp.V.aux.chk(m, _, Hp.V.aux.tag(t)) == True{} : Bool}; hachk)
              +htgu = sp.u32_cmp_eq(Hp.Tg(m, u), Hp.V.aux.tag(t),
                sp.and_r(Bool.not(U32.is_zero(u)), U32.is_eq(Hp.Tg(m, u), Hp.V.aux.tag(t)),
                  sp.and_l(Bool.not(U32.is_zero(u)) && U32.is_eq(Hp.Tg(m, u), Hp.V.aux.tag(t)), Bool.not(Hp.Fl(m, u, Mc.F.build())),
                    sp.and_l(Bool.not(U32.is_zero(u)) && U32.is_eq(Hp.Tg(m, u), Hp.V.aux.tag(t)) && Bool.not(Hp.Fl(m, u, Mc.F.build())), Hp.V.fv.ok(m, u),
                      sp.and_l(Bool.not(U32.is_zero(u)) && U32.is_eq(Hp.Tg(m, u), Hp.V.aux.tag(t)) && Bool.not(Hp.Fl(m, u, Mc.F.build())) && Hp.V.fv.ok(m, u),
                        Hp.V.st.ok(m, u), hachk_u)))))
              +haux_u : {U32.is_eq(Hp.Tg(m, u), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, u), Mc.T.rwt_pf()) == True{} : Bool} =
                (%Equal.sym(U32, Hp.Tg(m, u), Hp.V.aux.tag(t), htgu) : {U32.is_eq(_, Mc.T.pair()) || U32.is_eq(_, Mc.T.rwt_pf()) == True{} : Bool};
                  sp.v_aux_tag_is_23_24(t))
              +ea_u : {Hp.V.tm(f20, x, m, Hp.Fd(2n, m, u), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Some{ta} : Maybe<&2, Bk.Term>} =
                (%epu : {Hp.V.tm(f20, x, m, Hp.Fd(2n, m, _), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Some{ta} : Maybe<&2, Bk.Term>}; ea)
              +eb_u : {Hp.V.tm(f20, x, m, Hp.Fd(3n, m, u), d) == Some{tb} : Maybe<&2, Bk.Term>} =
                (%epu : {Hp.V.tm(f20, x, m, Hp.Fd(3n, m, _), d) == Some{tb} : Maybe<&2, Bk.Term>}; eb)
              (+g1 => +d1 => +tu => htm1 =>
                Empty.absurd(N.Le(Pg.Term.size(tu), Pg.Term.size(t)), sp.v_tm_not_aux(g1, x, m, u, d1, tu, htm1, haux_u)),
               +g1 => +g2 => +d1 => +d2 => +a1 => +b1 => +_ => +ha1 => +hb1 =>
                +esa = sp.v_tm_size_eq(g1, f20, x, m, Hp.Fd(2n, m, u), d1, Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), a1, ta, ha1, ea_u)
                +esb = sp.v_tm_size_eq(g2, f20, x, m, Hp.Fd(3n, m, u), d2, d, b1, tb, hb1, eb_u)
                %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(ta), esa) : N.Le(Nat.add(_, Pg.Term.size(b1)), Pg.Term.size(t))
                %Equal.sym(Nat, Pg.Term.size(b1), Pg.Term.size(tb), esb) : N.Le(Nat.add(Pg.Term.size(ta), _), Pg.Term.size(t))
                N.weaken(Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(t), hsz_ab)),
            +hnep =>
              +hmpk : {K.Mem(List.append(&2, U32, Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), Hp.V.cells(f20, m, Hp.Fd(3n, m, p))), u) == True{} : Bool} =
                (%hnep : {Bool.or(_, K.Mem(List.append(&2, U32, Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), Hp.V.cells(f20, m, Hp.Fd(3n, m, p))), u)) == True{} : Bool}; hmp)
              sp.v_cells_sz_le_aux_pick(f20, x, m, p, d, t, u, ta, tb,
                sp.mem_app_or_t(Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), u, hmpk),
                ea, eb, hsz_ab,
                +c2 => +d2 => +t2 => +et2 => +hm2 => rec(f20, {==}, c2, d2, t2, et2, hm2))))

def sp.v_cells_sz_le(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +u: U32,
  +htm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hm: {K.Mem(Hp.V.cells(g, m, c), u) == True{} : Bool}) -> sp.cell_sz_le(x, m, u, Pg.Term.size(t)):
  match g htm hm:
    case 0n htm _:
      sp.none_ne_some(Bk.Term, sp.cell_sz_le(x, m, u, Pg.Term.size(t)), t, htm)
    case 1n++f htm hm:
      +hnb = sp.chk_not_build(x, m, c, d, t, Hp.view.chk(1n+f, x, m, c, d, t, htm))
      +emk = sp.v_mask_not_build(m, c, hnb)
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +hm2 : {K.Mem(Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))}, u) == True{} : Bool} =
        (%emk : {K.Mem(Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))}, u) == True{} : Bool}; hm)
      K.bool.case(U32.is_eq(c, u), sp.cell_sz_le(x, m, u, Pg.Term.size(t)),
        +heq =>
          +ecu = sp.u32_cmp_eq(c, u, heq)
          +htm_u : {Hp.V.tm(1n+f, x, m, u, d) == Some{t} : Maybe<&2, Bk.Term>} = (%ecu : {Hp.V.tm(1n+f, x, m, _, d) == Some{t} : Maybe<&2, Bk.Term>}; htm)
          (+g1 => +d1 => +tu => htm1 =>
            %Equal.sym(Nat, Pg.Term.size(tu), Pg.Term.size(t), sp.v_tm_size_eq(g1, 1n+f, x, m, u, d1, d, tu, t, htm1, htm_u)) :
              N.Le(_, Pg.Term.size(t))
            N.le_refl(Pg.Term.size(t)),
           +g1 => +g2 => +d1 => +d2 => +a => +b => +haux => +_ => +_ =>
            Empty.absurd(N.Le(Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), sp.v_tm_not_aux(1n+f, x, m, u, d, t, htm_u, haux))),
        +hne =>
          +hm_kids : {K.Mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), u) == True{} : Bool} =
            (%hne : {Bool.or(_, K.Mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), u)) == True{} : Bool}; hm2)
          sp.mem_v_app_elim(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), u, sp.cell_sz_le(x, m, u, Pg.Term.size(t)), hm_kids,
            +hb2 => +hm2k =>
              K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), sp.cell_sz_le(x, m, u, Pg.Term.size(t)),
                +hcon =>
                  sp.v_con_elim(f, x, m, c, d, t, sp.cell_sz_le(x, m, u, Pg.Term.size(t)), htm, sp.u32_cmp_eq(Hp.Tg(m, c), Mc.T.con(), hcon),
                    +hh => +htl => +et => +eh => +_ =>
                      sp.cell_sz_le_mono(x, m, u, Pg.Term.size(hh), Pg.Term.size(t),
                        N.le_rw_r(Pg.Term.size(hh), Pg.Term.size(Hp.V.con(hh, htl)), Pg.Term.size(t),
                          Equal.sym(Nat, Pg.Term.size(t), Pg.Term.size(Hp.V.con(hh, htl)), Equal.cong(Bk.Term, Nat, Pg.Term.size, t, Hp.V.con(hh, htl), et)),
                          N.weaken(Pg.Term.size(hh), Pg.Term.size(Hp.V.con(hh, htl)), sp.v_con_sz_lt_h(hh, htl))),
                        sp.v_cells_sz_le(f, x, m, Hp.Fd(2n, m, c), d, hh, u, eh, hm2k))),
                +hncon =>
                  +hd2 : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(2n, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool} =
                    %Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon) : {Bool.not(_) && True{} == True{} : Bool}
                    {==}
                  sp.v_kid_elim(f, x, m, c, d, 2n, t, sp.cell_sz_le(x, m, u, Pg.Term.size(t)), htm, hb2, hd2,
                    +tk => +evk => +etk =>
                      sp.cell_sz_le_mono(x, m, u, Pg.Term.size(tk), Pg.Term.size(t),
                        N.weaken(Pg.Term.size(tk), Pg.Term.size(t), sp.v_kid_sz_lt(t, 2n, tk, evk)),
                        sp.v_cells_sz_le(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), tk, u, etk, hm2k)))),
            +hm3a =>
              sp.mem_v_app_elim(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [], u, sp.cell_sz_le(x, m, u, Pg.Term.size(t)), hm3a,
                +hb3 => +hm3k =>
                  K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), sp.cell_sz_le(x, m, u, Pg.Term.size(t)),
                    +hcon =>
                      sp.v_con_elim(f, x, m, c, d, t, sp.cell_sz_le(x, m, u, Pg.Term.size(t)), htm, sp.u32_cmp_eq(Hp.Tg(m, c), Mc.T.con(), hcon),
                        +hh => +htl => +et => +_ => +etl =>
                          sp.cell_sz_le_mono(x, m, u, Pg.Term.size(htl), Pg.Term.size(t),
                            N.le_rw_r(Pg.Term.size(htl), Pg.Term.size(Hp.V.con(hh, htl)), Pg.Term.size(t),
                              Equal.sym(Nat, Pg.Term.size(t), Pg.Term.size(Hp.V.con(hh, htl)), Equal.cong(Bk.Term, Nat, Pg.Term.size, t, Hp.V.con(hh, htl), et)),
                              N.weaken(Pg.Term.size(htl), Pg.Term.size(Hp.V.con(hh, htl)), sp.v_con_sz_lt_tl(hh, htl))),
                            sp.v_cells_sz_le(f, x, m, Hp.Fd(3n, m, c), d, htl, u, etl, hm3k))),
                    +hncon =>
                      K.bool.case(Hp.V.has_aux(Hp.Tg(m, c)), sp.cell_sz_le(x, m, u, Pg.Term.size(t)),
                        +haux =>
                          sp.v_cells_sz_le_aux(f, x, m, c, d, t, u, htm, haux, hm3k,
                            +f2 => +ef => +c2 => +d2 => +t2 => +et2 => +hm2a =>
                              sp.v_cells_sz_le(f, x, m, c2, d2, t2, u,
                                (%Equal.sym(Nat, f, 1n+f2, ef) : {Hp.V.tm(_, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>};
                                  %N.add_zero(f2) : {Hp.V.tm(1n+_, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>}
                                  %N.add_succ_r(f2, 0n) : {Hp.V.tm(_, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>}
                                  Hp.view.more(f2, 1n, x, m, c2, d2, t2, et2)),
                                (%Equal.sym(Nat, f, 1n+f2, ef) : {K.Mem(Hp.V.cells(_, m, c2), u) == True{} : Bool};
                                  %Equal.sym(List<&2, U32>, Hp.V.cells(1n+f2, m, c2), Hp.V.cells(f2, m, c2),
                                    RP.pr.vcells_le(f2, 1n+f2, x, m, c2, d2, t2, N.le_succ(f2, f2, N.le_refl(f2)), et2)) :
                                    {K.Mem(_, u) == True{} : Bool}
                                  hm2a))),
                        +hnaux =>
                          +hd3 : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(3n, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool} =
                            %Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon) :
                              {Bool.not(_) && Bool.not(True{} && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool}
                            %Equal.sym(Bool, Hp.V.has_aux(Hp.Tg(m, c)), False{}, hnaux) : {Bool.not(_) == True{} : Bool}
                            {==}
                          sp.v_kid_elim(f, x, m, c, d, 3n, t, sp.cell_sz_le(x, m, u, Pg.Term.size(t)), htm, hb3, hd3,
                            +tk => +evk => +etk =>
                              sp.cell_sz_le_mono(x, m, u, Pg.Term.size(tk), Pg.Term.size(t),
                                N.weaken(Pg.Term.size(tk), Pg.Term.size(t), sp.v_kid_sz_lt(t, 3n, tk, evk)),
                                sp.v_cells_sz_le(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), tk, u, etk, hm3k))))),
                +hm_nil => K.bool.ff(sp.cell_sz_le(x, m, u, Pg.Term.size(t)), hm_nil))))


def sp.all_mem(xs: List<&2, U32>, +S: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      K.Mem(S, x) && sp.all_mem(rest, S)

def sp.all_mem_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +S: List<&2, U32>,
  +h: {sp.all_mem(List.append(&2, U32, xs, ys), S) == True{} : Bool}) ->
  {sp.all_mem(xs, S) == True{} : Bool}:
  match xs h:
    case Nil{} _:
      {==}
    case Con{+x, +xr} h:
      sp.and_i(K.Mem(S, x), sp.all_mem(xr, S),
        sp.and_l(K.Mem(S, x), sp.all_mem(List.append(&2, U32, xr, ys), S), h),
        sp.all_mem_app_l(xr, ys, S, sp.and_r(K.Mem(S, x), sp.all_mem(List.append(&2, U32, xr, ys), S), h)))

def sp.all_mem_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +S: List<&2, U32>,
  +h: {sp.all_mem(List.append(&2, U32, xs, ys), S) == True{} : Bool}) ->
  {sp.all_mem(ys, S) == True{} : Bool}:
  match xs h:
    case Nil{} h:
      h
    case Con{+x, +xr} h:
      sp.all_mem_app_r(xr, ys, S, sp.and_r(K.Mem(S, x), sp.all_mem(List.append(&2, U32, xr, ys), S), h))

def sp.all_mem_v_app_l(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +S: List<&2, U32>,
  +hb: {U32.is_zero(b) == False{} : Bool},
  +h: {sp.all_mem(Hp.V.app(b, xs, rest), S) == True{} : Bool}) ->
  {sp.all_mem(xs, S) == True{} : Bool}:
  +h2 : {sp.all_mem(List.append(&2, U32, xs, rest), S) == True{} : Bool} =
    (%hb : {sp.all_mem(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), S) == True{} : Bool}; h)
  sp.all_mem_app_l(xs, rest, S, h2)

def sp.all_mem_v_app_r(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +S: List<&2, U32>,
  +h: {sp.all_mem(Hp.V.app(b, xs, rest), S) == True{} : Bool}) ->
  {sp.all_mem(rest, S) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {sp.all_mem(rest, S) == True{} : Bool},
    +hz => (%hz : {sp.all_mem(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), S) == True{} : Bool}; h),
    +hnz => sp.all_mem_app_r(xs, rest, S,
      (%hnz : {sp.all_mem(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), S) == True{} : Bool}; h)))

def sp.all_mem_rm(xs: List<&2, U32>, +S: List<&2, U32>, +c: U32,
  +h: {sp.all_mem(xs, S) == True{} : Bool},
  +hnm: {K.Mem(xs, c) == False{} : Bool}) ->
  {sp.all_mem(xs, RP.pr.rm_u32(S, c)) == True{} : Bool}:
  match xs h hnm:
    case Nil{} _ _:
      {==}
    case Con{+x, +xr} h hnm:
      +hx = sp.and_l(K.Mem(S, x), sp.all_mem(xr, S), h)
      +hxr = sp.and_r(K.Mem(S, x), sp.all_mem(xr, S), h)
      +hne = K.bool.case(U32.is_eq(x, c), {U32.is_eq(x, c) == False{} : Bool},
        +ht => K.bool.tf({U32.is_eq(x, c) == False{} : Bool}, (%ht : {Bool.or(_, K.Mem(xr, c)) == False{} : Bool}; hnm)),
        +hf => hf)
      +hnmr : {K.Mem(xr, c) == False{} : Bool} = (%hne : {Bool.or(_, K.Mem(xr, c)) == False{} : Bool}; hnm)
      +hne_cx = RP.pr.u32_ne_sym(x, c, hne)
      +hrmx : {K.Mem(RP.pr.rm_u32(S, c), x) == True{} : Bool} =
        (%Equal.sym(Bool, K.Mem(RP.pr.rm_u32(S, c), x), K.Mem(S, x), RP.pr.rm_mem_ne(S, c, x, hne_cx)) : {_ == True{} : Bool}; hx)
      sp.and_i(K.Mem(RP.pr.rm_u32(S, c), x), sp.all_mem(xr, RP.pr.rm_u32(S, c)), hrmx, sp.all_mem_rm(xr, S, c, hxr, hnmr))

def sp.v_cells_not_self_kid(+g: Nat, +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +ck: U32, +dk: Nat, +tk: Bk.Term,
  +hc: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hk: {Hp.V.tm(f, x, m, ck, dk) == Some{tk} : Maybe<&2, Bk.Term>},
  +hlt: N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t))) ->
  {K.Mem(Hp.V.cells(f, m, ck), c) == False{} : Bool}:
  K.bool.case(K.Mem(Hp.V.cells(f, m, ck), c), {K.Mem(Hp.V.cells(f, m, ck), c) == False{} : Bool},
    +hm =>
      sz = sp.v_cells_sz_le(f, x, m, ck, dk, tk, c, hk, hm)
      +hle = sp.fst(
        @+g1:Nat -> @+d1:Nat -> @+tu:Bk.Term -> {Hp.V.tm(g1, x, m, c, d1) == Some{tu} : Maybe<&2, Bk.Term>} -> N.Le(Pg.Term.size(tu), Pg.Term.size(tk)),
        @+g1:Nat -> @+g2:Nat -> @+d1:Nat -> @+d2:Nat -> @+a:Bk.Term -> @+b:Bk.Term ->
          {U32.is_eq(Hp.Tg(m, c), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, c), Mc.T.rwt_pf()) == True{} : Bool} ->
          {Hp.V.tm(g1, x, m, Hp.Fd(2n, m, c), d1) == Some{a} : Maybe<&2, Bk.Term>} ->
          {Hp.V.tm(g2, x, m, Hp.Fd(3n, m, c), d2) == Some{b} : Maybe<&2, Bk.Term>} ->
          N.Le(Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(tk)), sz)(g, d, t, hc)
      Empty.absurd({K.Mem(Hp.V.cells(f, m, ck), c) == False{} : Bool},
        N.not_succ_le(Pg.Term.size(tk), N.le_trans(1n+Pg.Term.size(tk), Pg.Term.size(t), Pg.Term.size(tk), hlt, hle))),
    +hnm => hnm)

def sp.v_cells_not_aux_l(+f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +p: U32, +da: Nat, +db: Nat, +ta: Bk.Term, +tb: Bk.Term,
  +haux: {U32.is_eq(Hp.Tg(m, p), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, p), Mc.T.rwt_pf()) == True{} : Bool},
  +ea: {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), da) == Some{ta} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), db) == Some{tb} : Maybe<&2, Bk.Term>}) ->
  {K.Mem(Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), p) == False{} : Bool}:
  K.bool.case(K.Mem(Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), p), {K.Mem(Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), p) == False{} : Bool},
    +hm =>
      sz = sp.v_cells_sz_le(f2, x, m, Hp.Fd(2n, m, p), da, ta, p, ea, hm)
      +hle = sp.snd(
        @+g1:Nat -> @+d1:Nat -> @+tu:Bk.Term -> {Hp.V.tm(g1, x, m, p, d1) == Some{tu} : Maybe<&2, Bk.Term>} -> N.Le(Pg.Term.size(tu), Pg.Term.size(ta)),
        @+g1:Nat -> @+g2:Nat -> @+d1:Nat -> @+d2:Nat -> @+a:Bk.Term -> @+b:Bk.Term ->
          {U32.is_eq(Hp.Tg(m, p), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, p), Mc.T.rwt_pf()) == True{} : Bool} ->
          {Hp.V.tm(g1, x, m, Hp.Fd(2n, m, p), d1) == Some{a} : Maybe<&2, Bk.Term>} ->
          {Hp.V.tm(g2, x, m, Hp.Fd(3n, m, p), d2) == Some{b} : Maybe<&2, Bk.Term>} ->
          N.Le(Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(ta)), sz)(f2, f2, da, db, ta, tb, haux, ea, eb)
      +h1 = N.add_mono(Pg.Term.size(ta), Pg.Term.size(ta), 1n, Pg.Term.size(tb), N.le_refl(Pg.Term.size(ta)), sp.tm_size_pos(tb))
      +h2 = N.le_trans(1n+Pg.Term.size(ta), Nat.add(Pg.Term.size(ta), 1n), Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)),
        N.le_succ_add(Pg.Term.size(ta)), h1)
      Empty.absurd({K.Mem(Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), p) == False{} : Bool},
        N.not_succ_le(Pg.Term.size(ta), N.le_trans(1n+Pg.Term.size(ta), Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(ta), h2, hle))),
    +hnm => hnm)

def sp.v_cells_not_aux_r(+f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +p: U32, +da: Nat, +db: Nat, +ta: Bk.Term, +tb: Bk.Term,
  +haux: {U32.is_eq(Hp.Tg(m, p), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, p), Mc.T.rwt_pf()) == True{} : Bool},
  +ea: {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), da) == Some{ta} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), db) == Some{tb} : Maybe<&2, Bk.Term>}) ->
  {K.Mem(Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), p) == False{} : Bool}:
  K.bool.case(K.Mem(Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), p), {K.Mem(Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), p) == False{} : Bool},
    +hm =>
      sz = sp.v_cells_sz_le(f2, x, m, Hp.Fd(3n, m, p), db, tb, p, eb, hm)
      +hle = sp.snd(
        @+g1:Nat -> @+d1:Nat -> @+tu:Bk.Term -> {Hp.V.tm(g1, x, m, p, d1) == Some{tu} : Maybe<&2, Bk.Term>} -> N.Le(Pg.Term.size(tu), Pg.Term.size(tb)),
        @+g1:Nat -> @+g2:Nat -> @+d1:Nat -> @+d2:Nat -> @+a:Bk.Term -> @+b:Bk.Term ->
          {U32.is_eq(Hp.Tg(m, p), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, p), Mc.T.rwt_pf()) == True{} : Bool} ->
          {Hp.V.tm(g1, x, m, Hp.Fd(2n, m, p), d1) == Some{a} : Maybe<&2, Bk.Term>} ->
          {Hp.V.tm(g2, x, m, Hp.Fd(3n, m, p), d2) == Some{b} : Maybe<&2, Bk.Term>} ->
          N.Le(Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(tb)), sz)(f2, f2, da, db, ta, tb, haux, ea, eb)
      +h1 = N.add_mono(1n, Pg.Term.size(ta), Pg.Term.size(tb), Pg.Term.size(tb), sp.tm_size_pos(ta), N.le_refl(Pg.Term.size(tb)))
      Empty.absurd({K.Mem(Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), p) == False{} : Bool},
        N.not_succ_le(Pg.Term.size(tb), N.le_trans(1n+Pg.Term.size(tb), Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(tb), h1, hle))),
    +hnm => hnm)

def sp.bind_ext(r: Maybe<&2, Bk.Term>, f: Bk.Term -> Maybe<&2, Bk.Term>, g: Bk.Term -> Maybe<&2, Bk.Term>,
  h: @+a:Bk.Term -> {f(a) == g(a) : Maybe<&2, Bk.Term>}) ->
  {Hp.V.bind(r, f) == Hp.V.bind(r, g) : Maybe<&2, Bk.Term>}:
  match r:
    case None{}: {==}
    case Some{+a}: h(a)

def sp.v_build_ext(tg: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan,
  r2a: Nat -> Maybe<&2, Bk.Term>, r3a: Nat -> Maybe<&2, Bk.Term>,
  r3pa: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  r2b: Nat -> Maybe<&2, Bk.Term>, r3b: Nat -> Maybe<&2, Bk.Term>,
  r3pb: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  h2: {U32.is_zero(U32.and(Hs.Tbl.mask(U32.from_nat(tg)), 1)) == False{} : Bool} ->
    {r2a(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 2n))) == r2b(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 2n))) : Maybe<&2, Bk.Term>},
  h3: {U32.is_zero(U32.and(Hs.Tbl.mask(U32.from_nat(tg)), 2)) == False{} : Bool} ->
    {Hp.V.has_aux(U32.from_nat(tg)) == False{} : Bool} ->
    {r3a(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 3n))) == r3b(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 3n))) : Maybe<&2, Bk.Term>},
  hp: {Hp.V.has_aux(U32.from_nat(tg)) == True{} : Bool} ->
    @+atg:U32 -> @+d1:Nat -> @+d2:Nat -> @-k:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) ->
    {d1 == Nat.add(d, Hs.Tbl.bind(atg, 2n)) : Nat} -> {d2 == d : Nat} ->
    {r3pa(atg, d1, d2, k) == r3pb(atg, d1, d2, k) : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(tg, x, m, c, d, q, r2a, r3a, r3pa) == Hp.V.build(tg, x, m, c, d, q, r2b, r3b, r3pb) : Maybe<&2, Bk.Term>}:
  match tg h2 h3 hp:
    case 0n _ _ _: {==}
    case 1n _ _ _: {==}
    case 2n h2 h3 _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      +e3 : {r3a(d) == r3b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r3a(_) == r3b(_) : Maybe<&2, Bk.Term>}; h3({==}, {==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) : {Hp.V.mk2(a => b => Bk.Term.Ann{a, b}, _, r3a(d)) == Hp.V.mk2(a => b => Bk.Term.Ann{a, b}, r2b(d), r3b(d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.Ann{a, b}, r2b(d), z), r3a(d), r3b(d), e3)
    case 3n h2 h3 _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      +e3 : {r3a(1n+d) == r3b(1n+d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r3a(1n+_) == r3b(1n+_) : Maybe<&2, Bk.Term>}; %N.add_succ_r(d, 0n) : {r3a(_) == r3b(_) : Maybe<&2, Bk.Term>}; h3({==}, {==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) : {Hp.V.mk2(a => b => Bk.Term.Let{q, a, b}, _, r3a(1n+d)) == Hp.V.mk2(a => b => Bk.Term.Let{q, a, b}, r2b(d), r3b(1n+d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.Let{q, a, b}, r2b(d), z), r3a(1n+d), r3b(1n+d), e3)
    case 4n h2 _ _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk1(a => Bk.Term.Typ{a}, z), r2a(d), r2b(d), e2)
    case 5n h2 h3 _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      +e3 : {r3a(d) == r3b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r3a(_) == r3b(_) : Maybe<&2, Bk.Term>}; h3({==}, {==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) : {Hp.V.mk2(a => b => Bk.Term.Min{a, b}, _, r3a(d)) == Hp.V.mk2(a => b => Bk.Term.Min{a, b}, r2b(d), r3b(d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.Min{a, b}, r2b(d), z), r3a(d), r3b(d), e3)
    case 6n h2 h3 _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      +e3 : {r3a(1n+d) == r3b(1n+d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r3a(1n+_) == r3b(1n+_) : Maybe<&2, Bk.Term>}; %N.add_succ_r(d, 0n) : {r3a(_) == r3b(_) : Maybe<&2, Bk.Term>}; h3({==}, {==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) : {Hp.V.mk2(a => b => Bk.Term.All{q, a, b}, _, r3a(1n+d)) == Hp.V.mk2(a => b => Bk.Term.All{q, a, b}, r2b(d), r3b(1n+d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.All{q, a, b}, r2b(d), z), r3a(1n+d), r3b(1n+d), e3)
    case 7n h2 _ _:
      +e2 : {r2a(1n+d) == r2b(1n+d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(1n+_) == r2b(1n+_) : Maybe<&2, Bk.Term>}; %N.add_succ_r(d, 0n) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk1(a => Bk.Term.Lam{q, a}, z), r2a(1n+d), r2b(1n+d), e2)
    case 8n h2 h3 _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      +e3 : {r3a(d) == r3b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r3a(_) == r3b(_) : Maybe<&2, Bk.Term>}; h3({==}, {==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) : {Hp.V.mk2(a => b => Bk.Term.App{q, a, b}, _, r3a(d)) == Hp.V.mk2(a => b => Bk.Term.App{q, a, b}, r2b(d), r3b(d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.App{q, a, b}, r2b(d), z), r3a(d), r3b(d), e3)
    case 9n h2 h3 _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      +e3 : {r3a(1n+d) == r3b(1n+d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r3a(1n+_) == r3b(1n+_) : Maybe<&2, Bk.Term>}; %N.add_succ_r(d, 0n) : {r3a(_) == r3b(_) : Maybe<&2, Bk.Term>}; h3({==}, {==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) : {Hp.V.mk2(a => b => Bk.Term.Sig{q, a, b}, _, r3a(1n+d)) == Hp.V.mk2(a => b => Bk.Term.Sig{q, a, b}, r2b(d), r3b(1n+d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.Sig{q, a, b}, r2b(d), z), r3a(1n+d), r3b(1n+d), e3)
    case 10n h2 h3 _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      +e3 : {r3a(d) == r3b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r3a(_) == r3b(_) : Maybe<&2, Bk.Term>}; h3({==}, {==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) : {Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, _, r3a(d)) == Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, r2b(d), r3b(d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, r2b(d), z), r3a(d), r3b(d), e3)
    case 11n h2 _ _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk1(a => Bk.Term.Prj{a}, z), r2a(d), r2b(d), e2)
    case 12n _ _ _: {==}
    case 13n _ _ _: {==}
    case 14n _ _ hp:
      hp({==}, Mc.T.pair(), d, d, a => b => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{a}, Some{b}),
        Equal.sym(Nat, Nat.add(d, 0n), d, N.add_zero(d)), {==})
    case 15n _ _ _: {==}
    case 16n h2 _ hp:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) :
        {Hp.V.bind(_, a => r3pa(Mc.T.pair(), d, d, b => T => Some{Bk.Term.Eql{a, b, T}})) ==
          Hp.V.bind(r2b(d), a => r3pb(Mc.T.pair(), d, d, b => T => Some{Bk.Term.Eql{a, b, T}})) : Maybe<&2, Bk.Term>}
      sp.bind_ext(r2b(d),
        a => r3pa(Mc.T.pair(), d, d, b => T => Some{Bk.Term.Eql{a, b, T}}),
        a => r3pb(Mc.T.pair(), d, d, b => T => Some{Bk.Term.Eql{a, b, T}}),
        +a => hp({==}, Mc.T.pair(), d, d, b => T => Some{Bk.Term.Eql{a, b, T}}, Equal.sym(Nat, Nat.add(d, 0n), d, N.add_zero(d)), {==}))
    case 17n _ _ _: {==}
    case 18n h2 _ hp:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) :
        {Hp.V.bind(_, e => r3pa(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}})) ==
          Hp.V.bind(r2b(d), e => r3pb(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}})) : Maybe<&2, Bk.Term>}
      sp.bind_ext(r2b(d),
        e => r3pa(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}}),
        e => r3pb(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}}),
        +e => hp({==}, Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}},
          Equal.sym(Nat, Nat.add(d, 2n), 2n+d, sp.nat_add_2(d)), {==}))
    case 19n _ _ _: {==}
    case 20n _ _ _: {==}
    case 21n _ _ _: {==}
    case 22n h2 h3 _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      +e3 : {r3a(d) == r3b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r3a(_) == r3b(_) : Maybe<&2, Bk.Term>}; h3({==}, {==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) : {Hp.V.mk2(h => tl => Hp.V.con(h, tl), _, r3a(d)) == Hp.V.mk2(h => tl => Hp.V.con(h, tl), r2b(d), r3b(d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(h => tl => Hp.V.con(h, tl), r2b(d), z), r3a(d), r3b(d), e3)
    case 23n+_ _ _ _: {==}

def sp.to_nat_from_nat_le(n: Nat, h: N.Le(n, 22n)) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  match n h:
    case 0n _: {==}
    case 1n _: {==}
    case 2n _: {==}
    case 3n _: {==}
    case 4n _: {==}
    case 5n _: {==}
    case 6n _: {==}
    case 7n _: {==}
    case 8n _: {==}
    case 9n _: {==}
    case 10n _: {==}
    case 11n _: {==}
    case 12n _: {==}
    case 13n _: {==}
    case 14n _: {==}
    case 15n _: {==}
    case 16n _: {==}
    case 17n _: {==}
    case 18n _: {==}
    case 19n _: {==}
    case 20n _: {==}
    case 21n _: {==}
    case 22n _: {==}
    case 23n+p h:
      +p0 = p
      Empty.absurd({U32.to_nat(U32.from_nat(23n+p0)) == 23n+p0 : Nat}, h)

def sp.u32_from_to_nat_le22(+tg: U32, +h: {U32.is_le(tg, 22) == True{} : Bool}) -> {U32.from_nat(U32.to_nat(tg)) == tg : U32}:
  RP.pr.u32_to_nat_inj(U32.from_nat(U32.to_nat(tg)), tg,
    sp.to_nat_from_nat_le(U32.to_nat(tg), RP.pr.u32_le_nat(tg, 22, h)))

def sp.v_keep_none(z: Bool, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat) ->
  {Hp.V.keep(z, None{}, x, m, c, d) == None{} : Maybe<&2, Bk.Term>}:
  match z:
    case False{}: {==}
    case True{}: {==}

def sp.v_build_ge23(tg: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan,
  r2: Nat -> Maybe<&2, Bk.Term>, r3: Nat -> Maybe<&2, Bk.Term>,
  r3p: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  h: N.Le(23n, tg)) ->
  {Hp.V.build(tg, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}:
  match tg h:
    case 0n h: Empty.absurd({Hp.V.build(0n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 1n h: Empty.absurd({Hp.V.build(1n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 2n h: Empty.absurd({Hp.V.build(2n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 3n h: Empty.absurd({Hp.V.build(3n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 4n h: Empty.absurd({Hp.V.build(4n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 5n h: Empty.absurd({Hp.V.build(5n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 6n h: Empty.absurd({Hp.V.build(6n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 7n h: Empty.absurd({Hp.V.build(7n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 8n h: Empty.absurd({Hp.V.build(8n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 9n h: Empty.absurd({Hp.V.build(9n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 10n h: Empty.absurd({Hp.V.build(10n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 11n h: Empty.absurd({Hp.V.build(11n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 12n h: Empty.absurd({Hp.V.build(12n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 13n h: Empty.absurd({Hp.V.build(13n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 14n h: Empty.absurd({Hp.V.build(14n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 15n h: Empty.absurd({Hp.V.build(15n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 16n h: Empty.absurd({Hp.V.build(16n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 17n h: Empty.absurd({Hp.V.build(17n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 18n h: Empty.absurd({Hp.V.build(18n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 19n h: Empty.absurd({Hp.V.build(19n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 20n h: Empty.absurd({Hp.V.build(20n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 21n h: Empty.absurd({Hp.V.build(21n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 22n h: Empty.absurd({Hp.V.build(22n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 23n+_ _: {==}

def sp.nat_not_le_gt(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> N.Le(1n+b, a):
  match a b h:
    case 0n 0n h: K.bool.tf(N.Le(1n, 0n), h)
    case 0n 1n+bp h: K.bool.tf(N.Le(2n+bp, 0n), h)
    case 1n+ap 0n _: N.le_zero(ap)
    case 1n+ap 1n+bp h: sp.nat_not_le_gt(ap, bp, h)

def sp.v_tm_tg_ge23_absurd(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hge: N.Le(23n, U32.to_nat(Hp.Tg(m, c))),
  +et: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {U32.is_le(Hp.Tg(m, c), 22) == True{} : Bool}:
  match g et:
    case 0n et: sp.none_ne_some(Bk.Term, {U32.is_le(Hp.Tg(m, c), 22) == True{} : Bool}, t, et)
    case 1n et:
      +eb = sp.v_build_ge23(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e => None{}, e => None{}, tg => d1 => d2 => k => None{}, hge)
      +en = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n, x, m, c, d), Hp.V.keep(U32.is_zero(c), None{}, x, m, c, d), None{},
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.keep(U32.is_zero(c), z, x, m, c, d),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), None{}, eb),
        sp.v_keep_none(U32.is_zero(c), x, m, c, d))
      sp.none_ne_some(Bk.Term, {U32.is_le(Hp.Tg(m, c), 22) == True{} : Bool}, t,
        Equal.trans(Maybe<&2, Bk.Term>, None{}, Hp.V.tm(1n, x, m, c, d), Some{t}, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n, x, m, c, d), None{}, en), et))
    case 2n+f2 et:
      +f0 = f2
      +p = Hp.Fd(3n, m, c)
      +eb = sp.v_build_ge23(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e => Hp.V.tm(1n+f0, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f0, x, m, p, e),
        tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f0, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f0, x, m, Hp.Fd(3n, m, p), d2), k), hge)
      +en = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(2n+f0, x, m, c, d), Hp.V.keep(U32.is_zero(c), None{}, x, m, c, d), None{},
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.keep(U32.is_zero(c), z, x, m, c, d),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
            e => Hp.V.tm(1n+f0, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f0, x, m, p, e),
            tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f0, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f0, x, m, Hp.Fd(3n, m, p), d2), k)), None{}, eb),
        sp.v_keep_none(U32.is_zero(c), x, m, c, d))
      sp.none_ne_some(Bk.Term, {U32.is_le(Hp.Tg(m, c), 22) == True{} : Bool}, t,
        Equal.trans(Maybe<&2, Bk.Term>, None{}, Hp.V.tm(2n+f0, x, m, c, d), Some{t}, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(2n+f0, x, m, c, d), None{}, en), et))

def sp.v_tm_tg_le22(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +et: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {U32.is_le(Hp.Tg(m, c), 22) == True{} : Bool}:
  K.bool.case(U32.is_le(Hp.Tg(m, c), 22), {U32.is_le(Hp.Tg(m, c), 22) == True{} : Bool},
    +ht => ht,
    +hf =>
      +hnl : {Nat.is_le(U32.to_nat(Hp.Tg(m, c)), 22n) == False{} : Bool} =
        K.bool.case(Nat.is_le(U32.to_nat(Hp.Tg(m, c)), 22n), {Nat.is_le(U32.to_nat(Hp.Tg(m, c)), 22n) == False{} : Bool},
          +hlt => K.bool.tf({Nat.is_le(U32.to_nat(Hp.Tg(m, c)), 22n) == False{} : Bool},
            Equal.trans(Bool, True{}, U32.is_le(Hp.Tg(m, c), 22), False{},
              Equal.sym(Bool, U32.is_le(Hp.Tg(m, c), 22), True{}, RP.pr.u32_le_of_nat(Hp.Tg(m, c), 22, sp.nat_le_to_T(U32.to_nat(Hp.Tg(m, c)), 22n, hlt))), hf)),
          +hlf => hlf)
      sp.v_tm_tg_ge23_absurd(g, x, m, c, d, t, sp.nat_not_le_gt(U32.to_nat(Hp.Tg(m, c)), 22n, hnl), et))

def sp.v_rc_kid_more(+b: U32, r1: Bool, r2: Bool, h: {r1 == True{} : Bool} -> {r2 == True{} : Bool},
  hk: {Hp.V.rc.kid(b, r1) == True{} : Bool}) -> {Hp.V.rc.kid(b, r2) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.V.rc.kid(b, r2) == True{} : Bool},
    +hz => (%Equal.sym(Bool, U32.is_zero(b), True{}, hz) : {Bool.or(_, r2) == True{} : Bool}; {==}),
    +hnz =>
      +hr1 : {r1 == True{} : Bool} = (%hnz : {Bool.or(_, r1) == True{} : Bool}; hk)
      %Equal.sym(Bool, U32.is_zero(b), False{}, hnz) : {Bool.or(_, r2) == True{} : Bool}
      h(hr1))

def sp.v_rc_more(g: Nat, +h: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +hrc: {Hp.V.rc(g, m, c, d) == True{} : Bool}) ->
  {Hp.V.rc(Nat.add(g, h), m, c, d) == True{} : Bool}:
  match g hrc:
    case 0n hrc:
      K.bool.ff({Hp.V.rc(h, m, c, d) == True{} : Bool}, hrc)
    case 1n+f hrc:
      +f0 = f
      +mk = Hp.V.mask(m, c)
      K.bool.case(U32.is_zero(Hp.Tg(m, c)), {Hp.V.rc(1n+Nat.add(f0, h), m, c, d) == True{} : Bool},
        +hz =>
          +h0 : {U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d) == True{} : Bool} =
            (%hz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f0, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f0, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}; hrc)
          %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), True{}, hz) :
            {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(Nat.add(f0, h), m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(Nat.add(f0, h), m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}
          h0,
        +hnz =>
          +h0 : {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f0, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f0, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool} =
            (%hnz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f0, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f0, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}; hrc)
          %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, hnz) :
            {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(Nat.add(f0, h), m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(Nat.add(f0, h), m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}
          sp.and_i(
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(Nat.add(f0, h), m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(Nat.add(f0, h), m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
            sp.v_rc_kid_more(U32.and(mk, 1),
              Hp.V.rc(f0, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
              Hp.V.rc(Nat.add(f0, h), m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
              +hr => sp.v_rc_more(f0, h, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), hr),
              sp.and_l(Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f0, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
                Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f0, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))), h0)),
            sp.v_rc_kid_more(U32.and(mk, 2),
              Hp.V.rc(f0, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
              Hp.V.rc(Nat.add(f0, h), m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
              +hr => sp.v_rc_more(f0, h, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), hr),
              sp.and_r(Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f0, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
                Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f0, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))), h0))))

def sp.has_aux_elim(+tg: U32, -G: Type, +h: {Hp.V.has_aux(tg) == True{} : Bool},
  on14: @+e:{tg == Mc.T.mat() : U32} -> G,
  on16: @+e:{tg == 16 : U32} -> G,
  on18: @+e:{tg == Mc.T.rwt() : U32} -> G) -> G:
  K.bool.case(U32.is_eq(tg, Mc.T.mat()), G,
    +h14 => on14(sp.u32_cmp_eq(tg, Mc.T.mat(), h14)),
    +hn14 =>
      +h1 : {U32.is_eq(tg, 16) || U32.is_eq(tg, Mc.T.rwt()) == True{} : Bool} =
        (%hn14 : {Bool.or(Bool.or(_, U32.is_eq(tg, 16)), U32.is_eq(tg, Mc.T.rwt())) == True{} : Bool}; h)
      K.bool.case(U32.is_eq(tg, 16), G,
        +h16 => on16(sp.u32_cmp_eq(tg, 16, h16)),
        +hn16 =>
          +h18 : {U32.is_eq(tg, Mc.T.rwt()) == True{} : Bool} = (%hn16 : {Bool.or(_, U32.is_eq(tg, Mc.T.rwt())) == True{} : Bool}; h1)
          on18(sp.u32_cmp_eq(tg, Mc.T.rwt(), h18))))

def sp.v_aux_chk_false(+m: Cr.Cir.Cells, +p: U32, +atg: U32,
  r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>, -k: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>,
  +hf: {Hp.V.aux.chk(m, p, atg) == False{} : Bool}) ->
  {Hp.V.aux(m, p, atg, r1, r2, k) == None{} : Maybe<&2, Bk.Term>}:
  match r1 r2:
    case Some{a} Some{b}:
      %Equal.sym(Bool, Hp.V.aux.chk(m, p, atg), False{}, hf) : {Bool.pick(Maybe<&2, Bk.Term>, _, k(a, b), None{}) == None{} : Maybe<&2, Bk.Term>}
      {==}
    case None{} _: {==}
    case Some{_} None{}: {==}

def sp.or_elim(-A: Type, -B: Type, -G: Type, x: Or(A, B), fl: A -> G, fr: B -> G) -> G:
  match x:
    case Inl{a}: fl(a)
    case Inr{b}: fr(b)

def sp.p_elim(-A: Type, -B: Type, -G: Type, p: Pair(A, B), k: A -> B -> G) -> G:
  match p:
    case Tuple{a, b}: k(a, b)

def sp.len_zero_nil(xs: List<&2, U32>, h: N.Le(List.length(&2, U32, xs), 0n)) -> {xs == [] : List<&2, U32>}:
  match xs h:
    case Nil{} _: {==}
    case Con{+x, +xr} h: Empty.absurd({Con{x, xr} == [] : List<&2, U32>}, h)

def sp.v_rc_kid2(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +emk: {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32},
  +hrc: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool},
  +hb1: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool}) ->
  {Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool}:
  +htgz : {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} =
    K.bool.case(U32.is_zero(Hp.Tg(m, c)), {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
      +hz =>
        +et0 = K.u32.is_zero_t(Hp.Tg(m, c), hz)
        K.bool.tf({U32.is_zero(Hp.Tg(m, c)) == False{} : Bool}, (%et0 : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; hb1)),
      +hnz => hnz)
  +mk = Hs.Tbl.mask(Hp.Tg(m, c))
  +h0 : {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool} =
    (%emk : {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool};
    (%htgz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}; hrc))
  +h1 = sp.and_l(Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
    Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))), h0)
  (%hb1 : {Bool.or(_, Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool}; h1)

def sp.v_rc_kid3(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +emk: {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32},
  +hrc: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool},
  +hb2: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool}) ->
  {Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool}:
  +htgz : {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} =
    K.bool.case(U32.is_zero(Hp.Tg(m, c)), {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
      +hz =>
        +et0 = K.u32.is_zero_t(Hp.Tg(m, c), hz)
        K.bool.tf({U32.is_zero(Hp.Tg(m, c)) == False{} : Bool}, (%et0 : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; hb2)),
      +hnz => hnz)
  +mk = Hs.Tbl.mask(Hp.Tg(m, c))
  +h0 : {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool} =
    (%emk : {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool};
    (%htgz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}; hrc))
  +h2 = sp.and_r(Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
    Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))), h0)
  (%hb2 : {Bool.or(_, Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}; h2)

def sp.v_aux_tag_nz(t: Bk.Term) -> {U32.is_zero(Hp.V.aux.tag(t)) == False{} : Bool}:
  match t:
    case Bk.Term.Rwt{_, _, _}: {==}
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ref{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.App{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}

def sp.v_aux_bind3(t: Bk.Term) -> {Hs.Tbl.bind(Hp.V.aux.tag(t), 3n) == 0n : Nat}:
  match t:
    case Bk.Term.Rwt{_, _, _}: {==}
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ref{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.App{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}

def sp.v_rc_aux_kids(+f2: Nat, +m: Cr.Cir.Cells, +p: U32, +d: Nat, +t: Bk.Term,
  +hachk: {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool},
  +hrcp: {Hp.V.rc(1n+f2, m, p, d) == True{} : Bool}) ->
  {Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == True{} : Bool} &
  {Hp.V.rc(f2, m, Hp.Fd(3n, m, p), d) == True{} : Bool}:
  +emkp = RP.pr.vaux_mask_3(m, p, t, hachk)
  RP.pr.vaux_chk_parts(m, p, Hp.V.aux.tag(t),
    {Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == True{} : Bool} &
    {Hp.V.rc(f2, m, Hp.Fd(3n, m, p), d) == True{} : Bool}, hachk,
    +etgp => +_ =>
      +hnz : {U32.is_zero(Hp.Tg(m, p)) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(m, p), Hp.V.aux.tag(t), etgp) : {U32.is_zero(_) == False{} : Bool}; sp.v_aux_tag_nz(t))
      +h0 : {Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 2n))) &&
          Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 3n))) == True{} : Bool} =
        (%emkp : {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 2n)))) &&
          Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 3n)))) == True{} : Bool};
        (%hnz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, p)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, p)), d),
          Hp.V.rc.kid(U32.and(Hp.V.mask(m, p), 1), Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 2n)))) &&
          Hp.V.rc.kid(U32.and(Hp.V.mask(m, p), 2), Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 3n))))) == True{} : Bool}; hrcp))
      +ha : {Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == True{} : Bool} =
        (%etgp : {Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(_, 2n))) == True{} : Bool};
        sp.and_l(Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 2n))),
          Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 3n))), h0))
      +hb0 : {Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 3n))) == True{} : Bool} =
        (%etgp : {Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(_, 3n))) == True{} : Bool};
        sp.and_r(Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 2n))),
          Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 3n))), h0))
      +hb : {Hp.V.rc(f2, m, Hp.Fd(3n, m, p), d) == True{} : Bool} =
        (%N.add_zero(d) : {Hp.V.rc(f2, m, Hp.Fd(3n, m, p), _) == True{} : Bool};
        (%sp.v_aux_bind3(t) : {Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d, _)) == True{} : Bool}; hb0))
      (ha, hb))

def sp.v_rc_aux_mk(+k2: Nat, +m: Cr.Cir.Cells, +p: U32, +d: Nat, +t: Bk.Term,
  +hachk: {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool},
  +ha: {Hp.V.rc(k2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == True{} : Bool},
  +hb: {Hp.V.rc(k2, m, Hp.Fd(3n, m, p), d) == True{} : Bool}) ->
  {Hp.V.rc(1n+k2, m, p, d) == True{} : Bool}:
  +emkp = RP.pr.vaux_mask_3(m, p, t, hachk)
  RP.pr.vaux_chk_parts(m, p, Hp.V.aux.tag(t), {Hp.V.rc(1n+k2, m, p, d) == True{} : Bool}, hachk,
    +etgp => +_ =>
      +hnz : {U32.is_zero(Hp.Tg(m, p)) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(m, p), Hp.V.aux.tag(t), etgp) : {U32.is_zero(_) == False{} : Bool}; sp.v_aux_tag_nz(t))
      %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, p)), False{}, hnz) :
        {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, p)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, p)), d),
          Hp.V.rc.kid(U32.and(Hp.V.mask(m, p), 1), Hp.V.rc(k2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 2n)))) &&
          Hp.V.rc.kid(U32.and(Hp.V.mask(m, p), 2), Hp.V.rc(k2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 3n))))) == True{} : Bool}
      %Equal.sym(U32, Hp.V.mask(m, p), 3, emkp) :
        {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(k2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 2n)))) &&
          Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(k2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 3n)))) == True{} : Bool}
      %Equal.sym(U32, Hp.Tg(m, p), Hp.V.aux.tag(t), etgp) :
        {Hp.V.rc(k2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(_, 2n))) &&
          Hp.V.rc(k2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(_, 3n))) == True{} : Bool}
      %Equal.sym(Nat, Hs.Tbl.bind(Hp.V.aux.tag(t), 3n), 0n, sp.v_aux_bind3(t)) :
        {Hp.V.rc(k2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) &&
          Hp.V.rc(k2, m, Hp.Fd(3n, m, p), Nat.add(d, _)) == True{} : Bool}
      %Equal.sym(Nat, Nat.add(d, 0n), d, N.add_zero(d)) :
        {Hp.V.rc(k2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) &&
          Hp.V.rc(k2, m, Hp.Fd(3n, m, p), _) == True{} : Bool}
      sp.and_i(Hp.V.rc(k2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))),
        Hp.V.rc(k2, m, Hp.Fd(3n, m, p), d), ha, hb))

def sp.v_shrink_h2(+k20: Nat, +f20: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +etg_nat: {U32.from_nat(U32.to_nat(Hp.Tg(m, c))) == Hp.Tg(m, c) : U32},
  o2: Or({U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == True{} : Bool},
    {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>}),
  +hb1: {U32.is_zero(U32.and(Hs.Tbl.mask(U32.from_nat(U32.to_nat(Hp.Tg(m, c)))), 1)) == False{} : Bool}) ->
  {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 2n))) ==
   Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 2n))) : Maybe<&2, Bk.Term>}:
  match o2:
    case Inl{+hz1}:
      +hb1_tg : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool} = (%etg_nat : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; hb1)
      K.bool.tf2({Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 2n))) ==
        Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 2n))) : Maybe<&2, Bk.Term>},
        U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)), hz1, hb1_tg)
    case Inr{+e2}:
      (%Equal.sym(U32, U32.from_nat(U32.to_nat(Hp.Tg(m, c))), Hp.Tg(m, c), etg_nat) :
        {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) : Maybe<&2, Bk.Term>}; e2)

def sp.v_shrink_build(+k20: Nat, +f20: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +etg_nat: {U32.from_nat(U32.to_nat(Hp.Tg(m, c))) == Hp.Tg(m, c) : U32},
  o2: Or({U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == True{} : Bool},
    {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>}),
  o3: Or({U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == True{} : Bool},
    Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
        {Hp.V.tm(1n+k20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
       Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
        Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
         Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) : Maybe<&2, Bk.Term>},
          {Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)) == True{} : Bool})))))) ->
  {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, Hp.Fd(3n, m, c), e),
    tg => d1 => d2 => kf => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), kf)) ==
   Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), e),
    tg => d1 => d2 => kf => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), kf)) : Maybe<&2, Bk.Term>}:
  match o3:
    case Inl{+hz2}:
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +p = Hp.Fd(3n, m, c)
      sp.v_build_ext(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, p, e),
        tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf),
        e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, p, e),
        tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf),
        +hb1 => sp.v_shrink_h2(k20, f20, x, m, c, d, etg_nat, o2, hb1),
        +hb2 => +_ =>
          +hb2_tg : {U32.is_zero(U32.and(mk, 2)) == False{} : Bool} = (%etg_nat : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; hb2)
          K.bool.tf2({Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 3n))) ==
            Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 3n))) : Maybe<&2, Bk.Term>},
            U32.is_zero(U32.and(mk, 2)), hz2, hb2_tg),
        +hax => +atg => +d1 => +d2 => kf => +_ => +_ =>
          +hax_tg : {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool} = (%etg_nat : {Hp.V.has_aux(_) == True{} : Bool}; hax)
          +hb2_tg : {U32.is_zero(U32.and(mk, 2)) == False{} : Bool} =
            sp.has_aux_elim(Hp.Tg(m, c), {U32.is_zero(U32.and(mk, 2)) == False{} : Bool}, hax_tg,
              +e14 => (%Equal.sym(U32, Hp.Tg(m, c), Mc.T.mat(), e14) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}),
              +e16 => (%Equal.sym(U32, Hp.Tg(m, c), 16, e16) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}),
              +e18 => (%Equal.sym(U32, Hp.Tg(m, c), Mc.T.rwt(), e18) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}))
          K.bool.tf2({Hp.V.aux(m, p, atg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf) ==
            Hp.V.aux(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf) : Maybe<&2, Bk.Term>},
            U32.is_zero(U32.and(mk, 2)), hz2, hb2_tg))
    case Inr{o3b}:
      match o3b:
        case Inl{p3a}:
          +p = Hp.Fd(3n, m, c)
          sp.p_elim(
            {Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
            {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>},
            {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, p, e),
              tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf)) ==
             Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, p, e),
              tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf)) : Maybe<&2, Bk.Term>},
            p3a, +hnax => +e3 =>
              sp.v_build_ext(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, p, e),
                tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf),
                e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, p, e),
                tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf),
                +hb1 => sp.v_shrink_h2(k20, f20, x, m, c, d, etg_nat, o2, hb1),
                +_ => +_ => (%Equal.sym(U32, U32.from_nat(U32.to_nat(Hp.Tg(m, c))), Hp.Tg(m, c), etg_nat) :
                  {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(_, 3n))) : Maybe<&2, Bk.Term>}; e3),
                +hax => +atg => +d1 => +d2 => kf => +_ => +_ =>
                  +hax_tg : {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool} = (%etg_nat : {Hp.V.has_aux(_) == True{} : Bool}; hax)
                  K.bool.tf2({Hp.V.aux(m, p, atg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf) ==
                    Hp.V.aux(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf) : Maybe<&2, Bk.Term>},
                    Hp.V.has_aux(Hp.Tg(m, c)), hax_tg, hnax)))
        case Inr{p3b}:
          +p = Hp.Fd(3n, m, c)
          sp.p_elim(
            {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
            Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
              Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool})),
            {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, p, e),
              tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf)) ==
             Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, p, e),
              tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf)) : Maybe<&2, Bk.Term>},
            p3b, +hax0 => q1 => sp.p_elim(
              {Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
              Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool}),
              {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, p, e),
                tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf)) ==
               Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, p, e),
                tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf)) : Maybe<&2, Bk.Term>},
              q1, +ea_eq => q2 => sp.p_elim(
                {Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool},
                {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                  e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, p, e),
                  tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf)) ==
                 Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                  e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, p, e),
                  tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf)) : Maybe<&2, Bk.Term>},
                q2, +eb_eq => +hachk =>
                  sp.v_build_ext(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                    e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, p, e),
                    tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf),
                    e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, p, e),
                    tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf),
                    +hb1 => sp.v_shrink_h2(k20, f20, x, m, c, d, etg_nat, o2, hb1),
                    +_ => +hnaux =>
                      +hnaux_tg : {Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool} = (%etg_nat : {Hp.V.has_aux(_) == False{} : Bool}; hnaux)
                      K.bool.tf2({Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 3n))) ==
                        Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 3n))) : Maybe<&2, Bk.Term>},
                        Hp.V.has_aux(Hp.Tg(m, c)), hax0, hnaux_tg),
                    +_ => +atg => +d1 => +d2 => kf => +ed1 => +ed2 =>
                      K.bool.case(U32.is_eq(atg, Hp.V.aux.tag(t)),
                        {Hp.V.aux(m, p, atg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf) ==
                          Hp.V.aux(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf) : Maybe<&2, Bk.Term>},
                        +heq =>
                          +eatg = sp.u32_cmp_eq(atg, Hp.V.aux.tag(t), heq)
                          +ed1t : {d1 == Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)) : Nat} =
                            (%eatg : {d1 == Nat.add(d, Hs.Tbl.bind(_, 2n)) : Nat}; ed1)
                          +ea1 : {Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1) : Maybe<&2, Bk.Term>} =
                            (%Equal.sym(Nat, d1, Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), ed1t) :
                              {Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), _) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), _) : Maybe<&2, Bk.Term>}; ea_eq)
                          +eb1 : {Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2) : Maybe<&2, Bk.Term>} =
                            (%Equal.sym(Nat, d2, d, ed2) :
                              {Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), _) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), _) : Maybe<&2, Bk.Term>}; eb_eq)
                          %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), ea1) :
                            {Hp.V.aux(m, p, atg, _, Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf) ==
                              Hp.V.aux(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf) : Maybe<&2, Bk.Term>}
                          Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.aux(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), z, kf),
                            Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), eb1),
                        +hne =>
                          RP.pr.vaux_chk_parts(m, p, Hp.V.aux.tag(t),
                            {Hp.V.aux(m, p, atg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf) ==
                              Hp.V.aux(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf) : Maybe<&2, Bk.Term>},
                            hachk,
                            +etgp => +_ =>
                              +hneq_p : {U32.is_eq(Hp.Tg(m, p), atg) == False{} : Bool} =
                                (%Equal.sym(U32, Hp.Tg(m, p), Hp.V.aux.tag(t), etgp) : {U32.is_eq(_, atg) == False{} : Bool}; RP.pr.u32_ne_sym(atg, Hp.V.aux.tag(t), hne))
                              +hcf : {Hp.V.aux.chk(m, p, atg) == False{} : Bool} =
                                K.bool.case(U32.is_zero(p), {Hp.V.aux.chk(m, p, atg) == False{} : Bool},
                                  +hzp => (%Equal.sym(Bool, U32.is_zero(p), True{}, hzp) :
                                    {Bool.not(_) && U32.is_eq(Hp.Tg(m, p), atg) && Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p) && Hp.V.st.ok(m, p) == False{} : Bool}; {==}),
                                  +hnzp =>
                                    %Equal.sym(Bool, U32.is_zero(p), False{}, hnzp) :
                                      {Bool.not(_) && U32.is_eq(Hp.Tg(m, p), atg) && Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p) && Hp.V.st.ok(m, p) == False{} : Bool}
                                    %Equal.sym(Bool, U32.is_eq(Hp.Tg(m, p), atg), False{}, hneq_p) :
                                      {_ && Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p) && Hp.V.st.ok(m, p) == False{} : Bool}
                                    {==})
                              Equal.trans(Maybe<&2, Bk.Term>,
                                Hp.V.aux(m, p, atg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf), None{},
                                Hp.V.aux(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf),
                                sp.v_aux_chk_false(m, p, atg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf, hcf),
                                Equal.sym(Maybe<&2, Bk.Term>, Hp.V.aux(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf), None{},
                                  sp.v_aux_chk_false(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf, hcf)))))))))

def sp.v_tm_shrink_go(k: Nat, +S: List<&2, U32>, g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hlen: N.Le(List.length(&2, U32, S), k),
  +et: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hrc: {Hp.V.rc(g, m, c, d) == True{} : Bool},
  +hall: {sp.all_mem(Hp.V.cells(g, m, c), S) == True{} : Bool}) ->
  Pair({Hp.V.tm(k, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.rc(k, m, c, d) == True{} : Bool}):
  match k g hlen et hrc hall:
    case _ 0n _ et _ _:
      Tuple{sp.none_ne_some(Bk.Term, {Hp.V.tm(k, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}, t, et),
            sp.none_ne_some(Bk.Term, {Hp.V.rc(k, m, c, d) == True{} : Bool}, t, et)}
    case 0n 1n+f hlen _ _ hall:
      +f0 = f
      +hcS = sp.and_l(K.Mem(S, c), sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f0, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f0, m, Hp.Fd(3n, m, c)), [])), S), hall)
      +hle_S1 = N.le_rw_l(List.length(&2, U32, S), 1n+List.length(&2, U32, RP.pr.rm_u32(S, c)), 0n,
        Equal.sym(Nat, 1n+List.length(&2, U32, RP.pr.rm_u32(S, c)), List.length(&2, U32, S), RP.pr.rm_len_mem(S, c, hcS)), hlen)
      Tuple{Empty.absurd({Hp.V.tm(0n, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}, hle_S1),
            Empty.absurd({Hp.V.rc(0n, m, c, d) == True{} : Bool}, hle_S1)}
    case 1n 1n _ et hrc _:
      Tuple{et, hrc}
    case 1n 2n+f2 hlen et hrc hall:
      +f20 = f2
      +hnb = sp.chk_not_build(x, m, c, d, t, Hp.view.chk(2n+f20, x, m, c, d, t, et))
      +emk = sp.v_mask_not_build(m, c, hnb)
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +hcS = sp.and_l(K.Mem(S, c), sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [])), S), hall)
      +hrestS : {sp.all_mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [])), S) == True{} : Bool} =
        (%emk : {sp.all_mem(Hp.V.app(U32.and(_, 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [])), S) == True{} : Bool};
        sp.and_r(K.Mem(S, c), sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [])), S), hall))
      +S1 = RP.pr.rm_u32(S, c)
      +hle_S1 = N.le_rw_l(List.length(&2, U32, S), 1n+List.length(&2, U32, S1), 1n,
        Equal.sym(Nat, 1n+List.length(&2, U32, S1), List.length(&2, U32, S), RP.pr.rm_len_mem(S, c, hcS)), hlen)
      +etg_nat = sp.u32_from_to_nat_le22(Hp.Tg(m, c), sp.v_tm_tg_le22(2n+f20, x, m, c, d, t, et))
      +eS1 = sp.len_zero_nil(S1, hle_S1)
      +hmk1 : {U32.is_zero(U32.and(mk, 1)) == True{} : Bool} =
        K.bool.case(U32.is_zero(U32.and(mk, 1)), {U32.is_zero(U32.and(mk, 1)) == True{} : Bool},
          +ht => ht,
          +hf =>
            +h2S = sp.all_mem_v_app_l(U32.and(mk, 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), []), S, hf, hrestS)
            +hnotc : {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)), c) == False{} : Bool} =
              K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)), c) == False{} : Bool},
                +hcon =>
                  sp.v_con_elim(1n+f20, x, m, c, d, t, {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)), c) == False{} : Bool},
                    et, sp.u32_cmp_eq(Hp.Tg(m, c), Mc.T.con(), hcon),
                    +hh => +htl => +et_c => +eh => +_ =>
                      sp.v_cells_not_self_kid(2n+f20, 1n+f20, x, m, c, d, t, Hp.Fd(2n, m, c), d, hh, et, eh,
                        N.le_rw_r(1n+Pg.Term.size(hh), Pg.Term.size(Hp.V.con(hh, htl)), Pg.Term.size(t),
                          Equal.sym(Nat, Pg.Term.size(t), Pg.Term.size(Hp.V.con(hh, htl)), Equal.cong(Bk.Term, Nat, Pg.Term.size, t, Hp.V.con(hh, htl), et_c)),
                          sp.v_con_sz_lt_h(hh, htl)))),
                +hncon =>
                  +hd2 : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(2n, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool} =
                    (%Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon) : {Bool.not(_) && True{} == True{} : Bool}; {==})
                  sp.v_kid_elim(1n+f20, x, m, c, d, 2n, t, {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)), c) == False{} : Bool},
                    et, hf, hd2,
                    +tk => +evk => +etk =>
                      sp.v_cells_not_self_kid(2n+f20, 1n+f20, x, m, c, d, t, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), tk,
                        et, etk, sp.v_kid_sz_lt(t, 2n, tk, evk))))
            +h2S1 = sp.all_mem_rm(Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)), S, c, h2S, hnotc)
            +h2nil : {K.Mem([], Hp.Fd(2n, m, c)) == True{} : Bool} =
              (%eS1 : {K.Mem(_, Hp.Fd(2n, m, c)) == True{} : Bool};
                sp.and_l(K.Mem(S1, Hp.Fd(2n, m, c)), sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, Hp.Fd(2n, m, c)), 1),
                  Hp.V.cells(f20, m, Hp.Fd(2n, m, Hp.Fd(2n, m, c))),
                  Hp.V.app(U32.and(Hp.V.mask(m, Hp.Fd(2n, m, c)), 2), Hp.V.cells(f20, m, Hp.Fd(3n, m, Hp.Fd(2n, m, c))), [])), S1), h2S1))
            K.bool.ff({U32.is_zero(U32.and(mk, 1)) == True{} : Bool}, h2nil))
      +hmk2 : {U32.is_zero(U32.and(mk, 2)) == True{} : Bool} =
        K.bool.case(U32.is_zero(U32.and(mk, 2)), {U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
          +ht => ht,
          +hf =>
            +h3S0 = sp.all_mem_v_app_r(U32.and(mk, 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), []), S, hrestS)
            +h3S = sp.all_mem_v_app_l(U32.and(mk, 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [], S, hf, h3S0)
            +h3hd = sp.and_l(K.Mem(S, Hp.Fd(3n, m, c)), sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, Hp.Fd(3n, m, c)), 1),
              Hp.V.cells(f20, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c))),
              Hp.V.app(U32.and(Hp.V.mask(m, Hp.Fd(3n, m, c)), 2), Hp.V.cells(f20, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c))), [])), S), h3S)
            +hne_c3 : {U32.is_eq(c, Hp.Fd(3n, m, c)) == False{} : Bool} =
              K.bool.case(U32.is_eq(c, Hp.Fd(3n, m, c)), {U32.is_eq(c, Hp.Fd(3n, m, c)) == False{} : Bool},
                +heq =>
                  +ec3 = sp.u32_cmp_eq(c, Hp.Fd(3n, m, c), heq)
                  K.bool.case(Hp.V.has_aux(Hp.Tg(m, c)), {U32.is_eq(c, Hp.Fd(3n, m, c)) == False{} : Bool},
                    +haux =>
                      sp.v_aux_elim(f20, x, m, c, d, t, {U32.is_eq(c, Hp.Fd(3n, m, c)) == False{} : Bool}, et, haux,
                        +ta => +tb => +hachk => +_ => +_ => +_ => +_ =>
                          RP.pr.vaux_chk_parts(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t), {U32.is_eq(c, Hp.Fd(3n, m, c)) == False{} : Bool}, hachk,
                            +etgp => +_ =>
                              +haux_c : {U32.is_eq(Hp.Tg(m, c), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, c), Mc.T.rwt_pf()) == True{} : Bool} =
                                (%Equal.sym(U32, c, Hp.Fd(3n, m, c), ec3) : {U32.is_eq(Hp.Tg(m, _), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, _), Mc.T.rwt_pf()) == True{} : Bool};
                                (%Equal.sym(U32, Hp.Tg(m, Hp.Fd(3n, m, c)), Hp.V.aux.tag(t), etgp) :
                                  {U32.is_eq(_, Mc.T.pair()) || U32.is_eq(_, Mc.T.rwt_pf()) == True{} : Bool};
                                sp.v_aux_tag_is_23_24(t)))
                              Empty.absurd({U32.is_eq(c, Hp.Fd(3n, m, c)) == False{} : Bool}, sp.v_tm_not_aux(2n+f20, x, m, c, d, t, et, haux_c)))),
                    +hnaux =>
                      +hnotc : {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), c) == False{} : Bool} =
                        K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), c) == False{} : Bool},
                          +hcon =>
                            sp.v_con_elim(1n+f20, x, m, c, d, t, {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), c) == False{} : Bool},
                              et, sp.u32_cmp_eq(Hp.Tg(m, c), Mc.T.con(), hcon),
                              +hh => +htl => +et_c => +_ => +etl =>
                                sp.v_cells_not_self_kid(2n+f20, 1n+f20, x, m, c, d, t, Hp.Fd(3n, m, c), d, htl, et, etl,
                                  N.le_rw_r(1n+Pg.Term.size(htl), Pg.Term.size(Hp.V.con(hh, htl)), Pg.Term.size(t),
                                    Equal.sym(Nat, Pg.Term.size(t), Pg.Term.size(Hp.V.con(hh, htl)), Equal.cong(Bk.Term, Nat, Pg.Term.size, t, Hp.V.con(hh, htl), et_c)),
                                    sp.v_con_sz_lt_tl(hh, htl)))),
                          +hncon =>
                            +hd3 : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(3n, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool} =
                              (%Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon) :
                                {Bool.not(_) && Bool.not(True{} && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool};
                              (%Equal.sym(Bool, Hp.V.has_aux(Hp.Tg(m, c)), False{}, hnaux) : {Bool.not(_) == True{} : Bool}; {==}))
                            sp.v_kid_elim(1n+f20, x, m, c, d, 3n, t, {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), c) == False{} : Bool},
                              et, hf, hd3,
                              +tk => +evk => +etk =>
                                sp.v_cells_not_self_kid(2n+f20, 1n+f20, x, m, c, d, t, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), tk,
                                  et, etk, sp.v_kid_sz_lt(t, 3n, tk, evk))))
                      +hmc : {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), c) == True{} : Bool} =
                        (%Equal.sym(U32, c, Hp.Fd(3n, m, c), ec3) : {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), _) == True{} : Bool};
                          RP.pr.vcells_head_mem(1n+f20, m, Hp.Fd(3n, m, c), N.le_zero(f20)))
                      K.bool.tf2({U32.is_eq(c, Hp.Fd(3n, m, c)) == False{} : Bool}, K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), c), hmc, hnotc)),
                +hne => hne)
            +h3S1 : {K.Mem(S1, Hp.Fd(3n, m, c)) == True{} : Bool} =
              (%Equal.sym(Bool, K.Mem(S1, Hp.Fd(3n, m, c)), K.Mem(S, Hp.Fd(3n, m, c)), RP.pr.rm_mem_ne(S, c, Hp.Fd(3n, m, c), hne_c3)) : {_ == True{} : Bool}; h3hd)
            +h3nil : {K.Mem([], Hp.Fd(3n, m, c)) == True{} : Bool} = (%eS1 : {K.Mem(_, Hp.Fd(3n, m, c)) == True{} : Bool}; h3S1)
            K.bool.ff({U32.is_zero(U32.and(mk, 2)) == True{} : Bool}, h3nil))
      +eb = sp.v_build_ext(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e => None{}, e => None{}, tg => d1 => d2 => k => None{},
        e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), e),
        tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k),
        +h1 => K.bool.tf({None{} == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 2n))) : Maybe<&2, Bk.Term>},
          Equal.trans(Bool, True{}, U32.is_zero(U32.and(mk, 1)), False{}, Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, hmk1),
            (%etg_nat : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; h1))),
        +h2 => +_ => K.bool.tf({None{} == Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 3n))) : Maybe<&2, Bk.Term>},
          Equal.trans(Bool, True{}, U32.is_zero(U32.and(mk, 2)), False{}, Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, hmk2),
            (%etg_nat : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; h2))),
        +hax => +atg => +d1 => +d2 => kf => +_ => +_ =>
          sp.has_aux_elim(Hp.Tg(m, c),
            {None{} == Hp.V.aux(m, Hp.Fd(3n, m, c), atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), kf) : Maybe<&2, Bk.Term>},
            (%etg_nat : {Hp.V.has_aux(_) == True{} : Bool}; hax),
            +e14 => K.bool.ff({None{} == Hp.V.aux(m, Hp.Fd(3n, m, c), atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), kf) : Maybe<&2, Bk.Term>},
              (%e14 : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == True{} : Bool}; hmk2)),
            +e16 => K.bool.ff({None{} == Hp.V.aux(m, Hp.Fd(3n, m, c), atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), kf) : Maybe<&2, Bk.Term>},
              (%e16 : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == True{} : Bool}; hmk2)),
            +e18 => K.bool.ff({None{} == Hp.V.aux(m, Hp.Fd(3n, m, c), atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), kf) : Maybe<&2, Bk.Term>},
              (%e18 : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == True{} : Bool}; hmk2))))
      +et1 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n, x, m, c, d), Hp.V.tm(2n+f20, x, m, c, d), Some{t},
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.keep(U32.is_zero(c), z, x, m, c, d),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
            e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), e),
            tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)), eb), et)
      +hrc1 : {Hp.V.rc(1n, m, c, d) == True{} : Bool} =
        K.bool.case(U32.is_zero(Hp.Tg(m, c)), {Hp.V.rc(1n, m, c, d) == True{} : Bool},
          +hz =>
            +h0 : {U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d) == True{} : Bool} =
              (%hz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
                Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(1n+f20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
                Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(1n+f20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}; hrc)
            (%Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), True{}, hz) :
              {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
                Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), False{}) && Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), False{})) == True{} : Bool}; h0),
          +hnz =>
            %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, hnz) :
              {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
                Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), False{}) && Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), False{})) == True{} : Bool}
            %Equal.sym(U32, Hp.V.mask(m, c), mk, emk) :
              {Hp.V.rc.kid(U32.and(_, 1), False{}) && Hp.V.rc.kid(U32.and(_, 2), False{}) == True{} : Bool}
            %Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, hmk1) :
              {Bool.or(_, False{}) && Bool.or(U32.is_zero(U32.and(mk, 2)), False{}) == True{} : Bool}
            %Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, hmk2) : {Bool.or(_, False{}) == True{} : Bool}
            {==})
      Tuple{et1, hrc1}
    case 2n+k2 1n _ et hrc _:
      +k20 = k2
      Tuple{Hp.view.more(1n, 1n+k20, x, m, c, d, t, et), sp.v_rc_more(1n, 1n+k20, m, c, d, hrc)}
    case 2n+k2 2n+f2 hlen et hrc hall:
      +k20 = k2
      +f20 = f2
      +hnb = sp.chk_not_build(x, m, c, d, t, Hp.view.chk(2n+f20, x, m, c, d, t, et))
      +emk = sp.v_mask_not_build(m, c, hnb)
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +hcS = sp.and_l(K.Mem(S, c), sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [])), S), hall)
      +hrestS : {sp.all_mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [])), S) == True{} : Bool} =
        (%emk : {sp.all_mem(Hp.V.app(U32.and(_, 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [])), S) == True{} : Bool};
        sp.and_r(K.Mem(S, c), sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [])), S), hall))
      +S1 = RP.pr.rm_u32(S, c)
      +hle_S1 : N.Le(List.length(&2, U32, S1), 1n+k20) = N.le_rw_l(List.length(&2, U32, S), 1n+List.length(&2, U32, S1), 2n+k20,
        Equal.sym(Nat, 1n+List.length(&2, U32, S1), List.length(&2, U32, S), RP.pr.rm_len_mem(S, c, hcS)), hlen)
      +etg_nat = sp.u32_from_to_nat_le22(Hp.Tg(m, c), sp.v_tm_tg_le22(2n+f20, x, m, c, d, t, et))
      r2 : Pair(Or({U32.is_zero(U32.and(mk, 1)) == True{} : Bool},
          {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>}),
          {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool}) =
        K.bool.case(U32.is_zero(U32.and(mk, 1)),
          Pair(Or({U32.is_zero(U32.and(mk, 1)) == True{} : Bool},
            {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>}),
            {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool}),
          +hz1 => Tuple{Inl{hz1}, (%Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, hz1) : {Bool.or(_, Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool}; {==})},
          +hb1 =>
            +h2S = sp.all_mem_v_app_l(U32.and(mk, 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), []), S, hb1, hrestS)
            +hrc2 = sp.v_rc_kid2(1n+f20, m, c, d, emk, hrc, hb1)
            p2 : Pair({Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>},
                {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool}) =
              K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()),
                Pair({Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>},
                  {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool}),
                +hcon =>
                  +ec = sp.u32_cmp_eq(Hp.Tg(m, c), Mc.T.con(), hcon)
                  +ed2 : {Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)) == d : Nat} =
                    (%Equal.sym(U32, Hp.Tg(m, c), Mc.T.con(), ec) : {Nat.add(d, Hs.Tbl.bind(_, 2n)) == d : Nat}; N.add_zero(d))
                  sp.v_con_elim(1n+f20, x, m, c, d, t,
                    Pair({Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>},
                      {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool}),
                    et, ec,
                    +hh => +htl => +et_c => +eh => +_ =>
                      +hnotc = sp.v_cells_not_self_kid(2n+f20, 1n+f20, x, m, c, d, t, Hp.Fd(2n, m, c), d, hh, et, eh,
                        N.le_rw_r(1n+Pg.Term.size(hh), Pg.Term.size(Hp.V.con(hh, htl)), Pg.Term.size(t),
                          Equal.sym(Nat, Pg.Term.size(t), Pg.Term.size(Hp.V.con(hh, htl)), Equal.cong(Bk.Term, Nat, Pg.Term.size, t, Hp.V.con(hh, htl), et_c)),
                          sp.v_con_sz_lt_h(hh, htl)))
                      RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), d), Some{hh},
                        {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), d) == True{} : Bool},
                        Pair({Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>},
                          {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool}),
                        sp.v_tm_shrink_go(1n+k20, S1, 1n+f20, x, m, Hp.Fd(2n, m, c), d, hh, hle_S1, eh,
                          (%ed2 : {Hp.V.rc(1n+f20, m, Hp.Fd(2n, m, c), _) == True{} : Bool}; hrc2),
                          sp.all_mem_rm(Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)), S, c, h2S, hnotc)),
                        +etk => +hrck =>
                          Tuple{(%Equal.sym(Nat, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), d, ed2) :
                              {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), _) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), _) : Maybe<&2, Bk.Term>};
                            Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), d), Some{hh}, Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), d),
                              etk, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), d), Some{hh}, eh))),
                           (%Equal.sym(Nat, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), d, ed2) : {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), _) == True{} : Bool}; hrck)})),
                +hncon =>
                  +hd2 : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(2n, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool} =
                    (%Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon) : {Bool.not(_) && True{} == True{} : Bool}; {==})
                  sp.v_kid_elim(1n+f20, x, m, c, d, 2n, t,
                    Pair({Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>},
                      {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool}),
                    et, hb1, hd2,
                    +tk => +evk => +etk =>
                      +hnotc = sp.v_cells_not_self_kid(2n+f20, 1n+f20, x, m, c, d, t, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), tk,
                        et, etk, sp.v_kid_sz_lt(t, 2n, tk, evk))
                      RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), Some{tk},
                        {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool},
                        Pair({Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>},
                          {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool}),
                        sp.v_tm_shrink_go(1n+k20, S1, 1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), tk,
                          hle_S1, etk, hrc2, sp.all_mem_rm(Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)), S, c, h2S, hnotc)),
                        +etk2 => +hrck2 =>
                          Tuple{Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
                            Some{tk}, Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
                            etk2, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), Some{tk}, etk)),
                           hrck2})))
            RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
              Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
              {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool},
              Pair(Or({U32.is_zero(U32.and(mk, 1)) == True{} : Bool},
                {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>}),
                {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool}),
              p2, +et2 => +hr2 =>
                Tuple{Inr{et2}, (%Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), False{}, hb1) : {Bool.or(_, Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool}; hr2)}))
      r3 : Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
          Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
              {Hp.V.tm(1n+k20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
             Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
              Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
               Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) : Maybe<&2, Bk.Term>},
                {Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)) == True{} : Bool}))))),
          {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}) =
        K.bool.case(U32.is_zero(U32.and(mk, 2)),
          Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
            Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                {Hp.V.tm(1n+k20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
               Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                 Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) : Maybe<&2, Bk.Term>},
                  {Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)) == True{} : Bool}))))),
            {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}),
          +hz2 => Tuple{Inl{hz2}, (%Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, hz2) : {Bool.or(_, Hp.V.rc(1n+k20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}; {==})},
          +hb2 =>
            +p = Hp.Fd(3n, m, c)
            +h3S0 = sp.all_mem_v_app_r(U32.and(mk, 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f20, m, p), []), S, hrestS)
            +h3S = sp.all_mem_v_app_l(U32.and(mk, 2), Hp.V.cells(1n+f20, m, p), [], S, hb2, h3S0)
            +hrc3 = sp.v_rc_kid3(1n+f20, m, c, d, emk, hrc, hb2)
            K.bool.case(Hp.V.has_aux(Hp.Tg(m, c)),
              Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
                Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                    {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
                   Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                    Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                     Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                      {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool}))))),
                {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}),
              +haux =>
                +ebind3 : {Hs.Tbl.bind(Hp.Tg(m, c), 3n) == 0n : Nat} =
                  sp.has_aux_elim(Hp.Tg(m, c), {Hs.Tbl.bind(Hp.Tg(m, c), 3n) == 0n : Nat}, haux,
                    +e14 => (%Equal.sym(U32, Hp.Tg(m, c), Mc.T.mat(), e14) : {Hs.Tbl.bind(_, 3n) == 0n : Nat}; {==}),
                    +e16 => (%Equal.sym(U32, Hp.Tg(m, c), 16, e16) : {Hs.Tbl.bind(_, 3n) == 0n : Nat}; {==}),
                    +e18 => (%Equal.sym(U32, Hp.Tg(m, c), Mc.T.rwt(), e18) : {Hs.Tbl.bind(_, 3n) == 0n : Nat}; {==}))
                +hrcp : {Hp.V.rc(1n+f20, m, p, d) == True{} : Bool} =
                  (%N.add_zero(d) : {Hp.V.rc(1n+f20, m, p, _) == True{} : Bool};
                  (%ebind3 : {Hp.V.rc(1n+f20, m, p, Nat.add(d, _)) == True{} : Bool}; hrc3))
                sp.v_aux_elim(f20, x, m, c, d, t,
                  Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
                    Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                        {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
                       Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                        Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                         Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                          {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool}))))),
                    {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}),
                  et, haux,
                  +ta => +tb => +hachk => +eaa => +ebb => +ea => +eb =>
                    +emkp = RP.pr.vaux_mask_3(m, p, t, hachk)
                    +hpS = sp.and_l(K.Mem(S, p), sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, p), 1), Hp.V.cells(f20, m, Hp.Fd(2n, m, p)),
                      Hp.V.app(U32.and(Hp.V.mask(m, p), 2), Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), [])), S), h3S)
                    +hpkidsS : {sp.all_mem(List.append(&2, U32, Hp.V.cells(f20, m, Hp.Fd(2n, m, p)),
                        List.append(&2, U32, Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), [])), S) == True{} : Bool} =
                      (%emkp : {sp.all_mem(Hp.V.app(U32.and(_, 1), Hp.V.cells(f20, m, Hp.Fd(2n, m, p)),
                        Hp.V.app(U32.and(_, 2), Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), [])), S) == True{} : Bool};
                      sp.and_r(K.Mem(S, p), sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, p), 1), Hp.V.cells(f20, m, Hp.Fd(2n, m, p)),
                        Hp.V.app(U32.and(Hp.V.mask(m, p), 2), Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), [])), S), h3S))
                    +haS = sp.all_mem_app_l(Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), List.append(&2, U32, Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), []), S, hpkidsS)
                    +hbS = sp.all_mem_app_l(Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), [], S,
                      sp.all_mem_app_r(Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), List.append(&2, U32, Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), []), S, hpkidsS))
                    RP.pr.vaux_chk_parts(m, p, Hp.V.aux.tag(t),
                      Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
                        Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                            {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
                           Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                            Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                             Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                              {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool}))))),
                        {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}),
                      hachk,
                      +etgp => +_ =>
                        +haux_p : {U32.is_eq(Hp.Tg(m, p), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, p), Mc.T.rwt_pf()) == True{} : Bool} =
                          (%Equal.sym(U32, Hp.Tg(m, p), Hp.V.aux.tag(t), etgp) : {U32.is_eq(_, Mc.T.pair()) || U32.is_eq(_, Mc.T.rwt_pf()) == True{} : Bool};
                            sp.v_aux_tag_is_23_24(t))
                        +hne_cp : {U32.is_eq(c, p) == False{} : Bool} =
                          K.bool.case(U32.is_eq(c, p), {U32.is_eq(c, p) == False{} : Bool},
                            +heq =>
                              +ecp = sp.u32_cmp_eq(c, p, heq)
                              +haux_c : {U32.is_eq(Hp.Tg(m, c), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, c), Mc.T.rwt_pf()) == True{} : Bool} =
                                (%Equal.sym(U32, c, p, ecp) : {U32.is_eq(Hp.Tg(m, _), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, _), Mc.T.rwt_pf()) == True{} : Bool}; haux_p)
                              Empty.absurd({U32.is_eq(c, p) == False{} : Bool}, sp.v_tm_not_aux(2n+f20, x, m, c, d, t, et, haux_c)),
                            +hne => hne)
                        +hpS1 : {K.Mem(S1, p) == True{} : Bool} =
                          (%Equal.sym(Bool, K.Mem(S1, p), K.Mem(S, p), RP.pr.rm_mem_ne(S, c, p, hne_cp)) : {_ == True{} : Bool}; hpS)
                        +S2 = RP.pr.rm_u32(S1, p)
                        +hle_S2 : N.Le(List.length(&2, U32, S2), k20) =
                          N.le_rw_l(List.length(&2, U32, S1), 1n+List.length(&2, U32, S2), 1n+k20,
                            Equal.sym(Nat, 1n+List.length(&2, U32, S2), List.length(&2, U32, S1), RP.pr.rm_len_mem(S1, p, hpS1)), hle_S1)
                        +hsz_ab = sp.v_aux_sz_lt(t, ta, tb, eaa, ebb)
                        +hsz_a = N.le_trans(1n+Pg.Term.size(ta), 1n+Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(t),
                          N.le_add_r(Pg.Term.size(ta), Pg.Term.size(tb)), hsz_ab)
                        +hsz_b = N.le_trans(1n+Pg.Term.size(tb), 1n+Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(t),
                          N.le_add_l(Pg.Term.size(ta), Pg.Term.size(tb)), hsz_ab)
                        +hanotc = sp.v_cells_not_self_kid(2n+f20, f20, x, m, c, d, t, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), ta, et, ea, hsz_a)
                        +hbnotc = sp.v_cells_not_self_kid(2n+f20, f20, x, m, c, d, t, Hp.Fd(3n, m, p), d, tb, et, eb, hsz_b)
                        +hanotp = sp.v_cells_not_aux_l(f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), d, ta, tb, haux_p, ea, eb)
                        +hbnotp = sp.v_cells_not_aux_r(f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), d, ta, tb, haux_p, ea, eb)
                        +haS2 = sp.all_mem_rm(Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), S1, p, sp.all_mem_rm(Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), S, c, haS, hanotc), hanotp)
                        +hbS2 = sp.all_mem_rm(Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), S1, p, sp.all_mem_rm(Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), S, c, hbS, hbnotc), hbnotp)
                        sp.pair_elim(
                          {Hp.V.rc(f20, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == True{} : Bool},
                          {Hp.V.rc(f20, m, Hp.Fd(3n, m, p), d) == True{} : Bool},
                          Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
                            Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                                {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
                               Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                                Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                                 Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                                  {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool}))))),
                            {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}),
                          sp.v_rc_aux_kids(f20, m, p, d, t, hachk, hrcp),
                          +hrca => +hrcb =>
                            RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))), Some{ta},
                              {Hp.V.rc(k20, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == True{} : Bool},
                              Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
                                Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                                    {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
                                   Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                                    Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                                     Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                                      {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool}))))),
                                {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}),
                              sp.v_tm_shrink_go(k20, S2, f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), ta, hle_S2, ea, hrca, haS2),
                              +eta2 => +hrca2 =>
                                RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d), Some{tb},
                                  {Hp.V.rc(k20, m, Hp.Fd(3n, m, p), d) == True{} : Bool},
                                  Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
                                    Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                                        {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
                                       Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                                        Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                                         Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                                          {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool}))))),
                                    {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}),
                                  sp.v_tm_shrink_go(k20, S2, f20, x, m, Hp.Fd(3n, m, p), d, tb, hle_S2, eb, hrcb, hbS2),
                                  +etb2 => +hrcb2 =>
                                    +hrcp2 = sp.v_rc_aux_mk(k20, m, p, d, t, hachk, hrca2, hrcb2)
                                    +hrcp2_b : {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool} =
                                      (%Equal.sym(Nat, Hs.Tbl.bind(Hp.Tg(m, c), 3n), 0n, ebind3) : {Hp.V.rc(1n+k20, m, p, Nat.add(d, _)) == True{} : Bool};
                                      (%Equal.sym(Nat, Nat.add(d, 0n), d, N.add_zero(d)) : {Hp.V.rc(1n+k20, m, p, _) == True{} : Bool}; hrcp2))
                                    Tuple{Inr{Inr{Tuple{haux, Tuple{
                                      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))),
                                        Some{ta}, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))),
                                        eta2, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))), Some{ta}, ea)),
                                      Tuple{Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d),
                                        Some{tb}, Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d),
                                        etb2, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d), Some{tb}, eb)),
                                       hachk}}}}},
                                     (%Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), False{}, hb2) :
                                       {Bool.or(_, Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}; hrcp2_b)}))))),
              +hnaux =>
                p3 : Pair({Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>},
                    {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool}) =
                  K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()),
                    Pair({Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>},
                      {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool}),
                    +hcon =>
                      +ec = sp.u32_cmp_eq(Hp.Tg(m, c), Mc.T.con(), hcon)
                      +ed3 : {Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)) == d : Nat} =
                        (%Equal.sym(U32, Hp.Tg(m, c), Mc.T.con(), ec) : {Nat.add(d, Hs.Tbl.bind(_, 3n)) == d : Nat}; N.add_zero(d))
                      sp.v_con_elim(1n+f20, x, m, c, d, t,
                        Pair({Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>},
                          {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool}),
                        et, ec,
                        +hh => +htl => +et_c => +_ => +etl =>
                          +hnotc = sp.v_cells_not_self_kid(2n+f20, 1n+f20, x, m, c, d, t, p, d, htl, et, etl,
                            N.le_rw_r(1n+Pg.Term.size(htl), Pg.Term.size(Hp.V.con(hh, htl)), Pg.Term.size(t),
                              Equal.sym(Nat, Pg.Term.size(t), Pg.Term.size(Hp.V.con(hh, htl)), Equal.cong(Bk.Term, Nat, Pg.Term.size, t, Hp.V.con(hh, htl), et_c)),
                              sp.v_con_sz_lt_tl(hh, htl)))
                          RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, p, d), Some{htl},
                            {Hp.V.rc(1n+k20, m, p, d) == True{} : Bool},
                            Pair({Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>},
                              {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool}),
                            sp.v_tm_shrink_go(1n+k20, S1, 1n+f20, x, m, p, d, htl, hle_S1, etl,
                              (%ed3 : {Hp.V.rc(1n+f20, m, p, _) == True{} : Bool}; hrc3),
                              sp.all_mem_rm(Hp.V.cells(1n+f20, m, p), S, c, h3S, hnotc)),
                            +etk => +hrck =>
                              Tuple{(%Equal.sym(Nat, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), d, ed3) :
                                  {Hp.V.tm(1n+k20, x, m, p, _) == Hp.V.tm(1n+f20, x, m, p, _) : Maybe<&2, Bk.Term>};
                                Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, p, d), Some{htl}, Hp.V.tm(1n+f20, x, m, p, d),
                                  etk, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f20, x, m, p, d), Some{htl}, etl))),
                               (%Equal.sym(Nat, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), d, ed3) : {Hp.V.rc(1n+k20, m, p, _) == True{} : Bool}; hrck)})),
                    +hncon =>
                      +hd3 : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(3n, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool} =
                        (%Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon) :
                          {Bool.not(_) && Bool.not(True{} && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool};
                        (%Equal.sym(Bool, Hp.V.has_aux(Hp.Tg(m, c)), False{}, hnaux) : {Bool.not(_) == True{} : Bool}; {==}))
                      sp.v_kid_elim(1n+f20, x, m, c, d, 3n, t,
                        Pair({Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>},
                          {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool}),
                        et, hb2, hd3,
                        +tk => +evk => +etk =>
                          +hnotc = sp.v_cells_not_self_kid(2n+f20, 1n+f20, x, m, c, d, t, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), tk,
                            et, etk, sp.v_kid_sz_lt(t, 3n, tk, evk))
                          RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), Some{tk},
                            {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool},
                            Pair({Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>},
                              {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool}),
                            sp.v_tm_shrink_go(1n+k20, S1, 1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), tk,
                              hle_S1, etk, hrc3, sp.all_mem_rm(Hp.V.cells(1n+f20, m, p), S, c, h3S, hnotc)),
                            +etk2 => +hrck2 =>
                              Tuple{Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
                                Some{tk}, Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
                                etk2, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), Some{tk}, etk)),
                               hrck2})))
                RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
                  Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
                  {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool},
                  Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
                    Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                        {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
                       Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                        Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                         Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                          {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool}))))),
                    {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}),
                  p3, +et3 => +hr3 =>
                    Tuple{Inr{Inl{Tuple{hnaux, et3}}},
                      (%Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), False{}, hb2) :
                        {Bool.or(_, Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}; hr3)})))
      sp.p_elim(
        Or({U32.is_zero(U32.and(mk, 1)) == True{} : Bool},
          {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>}),
        {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool},
        Pair({Hp.V.tm(2n+k20, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.rc(2n+k20, m, c, d) == True{} : Bool}),
        r2, o2 => +hrk1 =>
        sp.p_elim(
          Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
            Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                {Hp.V.tm(1n+k20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
               Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                 Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) : Maybe<&2, Bk.Term>},
                  {Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)) == True{} : Bool}))))),
          {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool},
          Pair({Hp.V.tm(2n+k20, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.rc(2n+k20, m, c, d) == True{} : Bool}),
          r3, o3 => +hrk2 =>
          +eb = sp.v_shrink_build(k20, f20, x, m, c, d, t, etg_nat, o2, o3)
          +et_k = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(2n+k20, x, m, c, d), Hp.V.tm(2n+f20, x, m, c, d), Some{t},
            Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.keep(U32.is_zero(c), z, x, m, c, d),
              Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, Hp.Fd(3n, m, c), e),
                tg => d1 => d2 => kf => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), kf)),
              Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), e),
                tg => d1 => d2 => kf => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), kf)), eb), et)
          +hrc_k : {Hp.V.rc(2n+k20, m, c, d) == True{} : Bool} =
            K.bool.case(U32.is_zero(Hp.Tg(m, c)), {Hp.V.rc(2n+k20, m, c, d) == True{} : Bool},
              +hz =>
                +h0 : {U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d) == True{} : Bool} =
                  (%hz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
                    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(1n+f20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
                    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(1n+f20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}; hrc)
                (%Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), True{}, hz) :
                  {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
                    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
                    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(1n+k20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}; h0),
              +hnz =>
                %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, hnz) :
                  {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
                    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
                    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(1n+k20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}
                %Equal.sym(U32, Hp.V.mask(m, c), mk, emk) :
                  {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
                    Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(1n+k20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}
                sp.and_i(
                  Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
                  Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
                  hrk1, hrk2))
          Tuple{et_k, hrc_k}))

# Universal make-kid readiness (S = [1..im] ++ L, 1 + len(S) <= next(st2))
# ------------------------------------------------------------------------

def sp.range_u32(n: Nat, +a: U32) -> List<&2, U32>:
  match n:
    case 0n: []
    case 1n+p: Con{a, sp.range_u32(p, U32.inc(a))}

def sp.range_u32_len(n: Nat, +a: U32) -> {List.length(&2, U32, sp.range_u32(n, a)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p:
      +p0 = p
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, sp.range_u32(p0, U32.inc(a))), p0, sp.range_u32_len(p0, U32.inc(a)))

def sp.nat_le_ne_lt(a: Nat, b: Nat, hle: N.Le(a, b), hne: {Nat.is_eq(a, b) == False{} : Bool}) -> N.Le(1n+a, b):
  match a b hle hne:
    case 0n 0n _ hne: K.bool.tf(N.Le(1n, 0n), hne)
    case 0n 1n+bp _ _: N.le_zero(bp)
    case 1n+ap 0n hle _: Empty.absurd(N.Le(2n+ap, 0n), hle)
    case 1n+ap 1n+bp hle hne: sp.nat_le_ne_lt(ap, bp, hle, hne)

def sp.u32_ne_to_nat_ne(+a: U32, +b: U32, +hne: {U32.is_eq(a, b) == False{} : Bool}) ->
  {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool}:
  K.bool.case(Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool},
    +ht =>
      +eq = RP.pr.u32_to_nat_inj(a, b, K.nat.is_eq_ok(U32.to_nat(a), U32.to_nat(b), ht))
      K.bool.tf({Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool},
        Equal.trans(Bool, True{}, U32.is_eq(a, b), False{},
          Equal.sym(Bool, U32.is_eq(a, b), True{}, (%Equal.sym(U32, a, b, eq) : {U32.is_eq(_, b) == True{} : Bool}; sp.u32_eq_refl(b))), hne)),
    +hf => hf)

def sp.range_u32_mem(n: Nat, +a: U32, +u: U32,
  h1: N.Le(U32.to_nat(a), U32.to_nat(u)),
  h2: N.Le(1n+U32.to_nat(u), Nat.add(U32.to_nat(a), n))) ->
  {K.Mem(sp.range_u32(n, a), u) == True{} : Bool}:
  match n h2:
    case 0n h2:
      +h2a = N.le_rw_r(1n+U32.to_nat(u), Nat.add(U32.to_nat(a), 0n), U32.to_nat(a), N.add_zero(U32.to_nat(a)), h2)
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(U32.to_nat(u), N.le_trans(1n+U32.to_nat(u), U32.to_nat(a), U32.to_nat(u), h2a, h1)))
    case 1n+p h2:
      +p0 = p
      K.bool.case(U32.is_eq(a, u), {K.Mem(Con{a, sp.range_u32(p0, U32.inc(a))}, u) == True{} : Bool},
        +ht => (%Equal.sym(Bool, U32.is_eq(a, u), True{}, ht) : {Bool.or(_, K.Mem(sp.range_u32(p0, U32.inc(a)), u)) == True{} : Bool}; {==}),
        +hf =>
          %Equal.sym(Bool, U32.is_eq(a, u), False{}, hf) : {Bool.or(_, K.Mem(sp.range_u32(p0, U32.inc(a)), u)) == True{} : Bool}
          +hlt = sp.nat_le_ne_lt(U32.to_nat(a), U32.to_nat(u), h1, sp.u32_ne_to_nat_ne(a, u, hf))
          +einc = RP.pr.u32_inc_nat(a, u, hlt)
          +h1b = N.le_rw_l(1n+U32.to_nat(a), U32.to_nat(U32.inc(a)), U32.to_nat(u), Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), einc), hlt)
          +h2b = N.le_rw_r(1n+U32.to_nat(u), Nat.add(U32.to_nat(a), 1n+p0), Nat.add(U32.to_nat(U32.inc(a)), p0),
            Equal.trans(Nat, Nat.add(U32.to_nat(a), 1n+p0), 1n+Nat.add(U32.to_nat(a), p0), Nat.add(U32.to_nat(U32.inc(a)), p0),
              N.add_succ_r(U32.to_nat(a), p0),
              Equal.cong(Nat, Nat, z => Nat.add(z, p0), 1n+U32.to_nat(a), U32.to_nat(U32.inc(a)),
                Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), einc))), h2)
          sp.range_u32_mem(p0, U32.inc(a), u, h1b, h2b))

def sp.S_of(+x: Hp.Cx, +L: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, sp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1), L)

def sp.mem_app_i_l(xs: List<&2, U32>, +ys: List<&2, U32>, +u: U32,
  +h: {K.Mem(xs, u) == True{} : Bool}) -> {K.Mem(List.append(&2, U32, xs, ys), u) == True{} : Bool}:
  match xs h:
    case Nil{} h: K.bool.ff({K.Mem(ys, u) == True{} : Bool}, h)
    case Con{+a, +xr} h:
      K.bool.case(U32.is_eq(a, u), {K.Mem(Con{a, List.append(&2, U32, xr, ys)}, u) == True{} : Bool},
        +ht => (%Equal.sym(Bool, U32.is_eq(a, u), True{}, ht) : {Bool.or(_, K.Mem(List.append(&2, U32, xr, ys), u)) == True{} : Bool}; {==}),
        +hf =>
          %Equal.sym(Bool, U32.is_eq(a, u), False{}, hf) : {Bool.or(_, K.Mem(List.append(&2, U32, xr, ys), u)) == True{} : Bool}
          sp.mem_app_i_l(xr, ys, u, (%hf : {Bool.or(_, K.Mem(xr, u)) == True{} : Bool}; h)))

def sp.mem_app_i_r(xs: List<&2, U32>, +ys: List<&2, U32>, +u: U32,
  +h: {K.Mem(ys, u) == True{} : Bool}) -> {K.Mem(List.append(&2, U32, xs, ys), u) == True{} : Bool}:
  match xs:
    case Nil{}: h
    case Con{+a, +xr}:
      K.bool.case(U32.is_eq(a, u), {K.Mem(Con{a, List.append(&2, U32, xr, ys)}, u) == True{} : Bool},
        +ht => (%Equal.sym(Bool, U32.is_eq(a, u), True{}, ht) : {Bool.or(_, K.Mem(List.append(&2, U32, xr, ys), u)) == True{} : Bool}; {==}),
        +hf =>
          %Equal.sym(Bool, U32.is_eq(a, u), False{}, hf) : {Bool.or(_, K.Mem(List.append(&2, U32, xr, ys), u)) == True{} : Bool}
          sp.mem_app_i_r(xr, ys, u, h))

def sp.v_in_to_mem_S(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +u: U32,
  +hin: {Hp.V.in(x, st, L, u) == True{} : Bool}) -> {K.Mem(sp.S_of(x, L), u) == True{} : Bool}:
  K.bool.case(K.Mem(L, u), {K.Mem(sp.S_of(x, L), u) == True{} : Bool},
    +hmL => sp.mem_app_i_r(sp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1), L, u, hmL),
    +hnmL =>
      +himg : {Hp.V.img(x, Lg.St.cells(st), u) == True{} : Bool} =
        (%hnmL : {Bool.or(_, Hp.V.img(x, Lg.St.cells(st), u)) == True{} : Bool}; hin)
      +h12 = sp.and_l(Bool.not(U32.is_zero(u)) && U32.is_le(u, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), u, Mc.F.static()), himg)
      +hnz = sp.not_t(U32.is_zero(u), sp.and_l(Bool.not(U32.is_zero(u)), U32.is_le(u, Hp.Cx.im(x)), h12))
      +hle = RP.pr.u32_le_nat(u, Hp.Cx.im(x), sp.and_r(Bool.not(U32.is_zero(u)), U32.is_le(u, Hp.Cx.im(x)), h12))
      +hge1 : N.Le(1n, U32.to_nat(u)) =
        sp.nat_le_ne_lt(0n, U32.to_nat(u), N.le_zero(U32.to_nat(u)), sp.u32_ne_to_nat_ne(0, u, RP.pr.u32_ne_sym(u, 0, hnz)))
      sp.mem_app_i_l(sp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1), L, u,
        sp.range_u32_mem(U32.to_nat(Hp.Cx.im(x)), 1, u, hge1, hle)))

def sp.all_in_to_all_mem(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(cs, x, st, L) == True{} : Bool}) -> {sp.all_mem(cs, sp.S_of(x, L)) == True{} : Bool}:
  match cs h:
    case Nil{} _: {==}
    case Con{+c, +cr} h:
      sp.and_i(K.Mem(sp.S_of(x, L), c), sp.all_mem(cr, sp.S_of(x, L)),
        sp.v_in_to_mem_S(x, st, L, c, sp.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(cr, x, st, L), h)),
        sp.all_in_to_all_mem(cr, x, st, L, sp.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(cr, x, st, L), h)))

def sp.list_len_app(xs: List<&2, U32>, +ys: List<&2, U32>) ->
  {List.length(&2, U32, List.append(&2, U32, xs, ys)) == Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_, +xr}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.append(&2, U32, xr, ys)),
        Nat.add(List.length(&2, U32, xr), List.length(&2, U32, ys)), sp.list_len_app(xr, ys))

def sp.nat_add_sub(a: Nat, b: Nat, h: N.Le(a, b)) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+bp _: {==}
    case 1n+ap 0n h: Empty.absurd({1n+Nat.add(ap, 0n) == 0n : Nat}, h)
    case 1n+ap 1n+bp h:
      +ap0 = ap
      +bp0 = bp
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(ap0, Nat.sub(bp0, ap0)), bp0, sp.nat_add_sub(ap0, bp0, h))

def sp.part_len_L_le(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool}) ->
  N.Le(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))):
  match r hp:
    case None{} hp:
      K.bool.ff(N.Le(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
    case Some{+F} hp:
      +all = List.append(&2, U32, L, F)
      +eq = K.nat.is_eq_ok(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        sp.and_r(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
          Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp))
      N.le_rw_r(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)),
        Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        Equal.trans(Nat, Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), List.length(&2, U32, all),
          Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
          Equal.sym(Nat, List.length(&2, U32, all), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), sp.list_len_app(L, F)), eq),
        N.le_add_r(List.length(&2, U32, L), List.length(&2, U32, F)))

def sp.room_S_le(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}) ->
  N.Le(1n+List.length(&2, U32, sp.S_of(x, L)), U32.to_nat(Lg.St.next(st))):
  +hp = sp.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = sp.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +him_lt_fi = RP.pr.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), RP.pr.fix_im_lt_fi(x, st, hfix))
  +hfi_le_nx = RP.pr.u32_le_nat(Hp.Cx.fi(x), Lg.St.next(st), RP.pr.fix_fi_le_next(x, st, hfix))
  +hL_le = sp.part_len_L_le(Hp.V.free(st), x, st, L, hp)
  +elenS = Equal.trans(Nat, List.length(&2, U32, sp.S_of(x, L)),
    Nat.add(List.length(&2, U32, sp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1)), List.length(&2, U32, L)),
    Nat.add(U32.to_nat(Hp.Cx.im(x)), List.length(&2, U32, L)),
    sp.list_len_app(sp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1), L),
    Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, U32, L)),
      List.length(&2, U32, sp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1)), U32.to_nat(Hp.Cx.im(x)),
      sp.range_u32_len(U32.to_nat(Hp.Cx.im(x)), 1)))
  +hsum = N.add_mono(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)),
    List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), him_lt_fi, hL_le)
  N.le_rw_l(1n+Nat.add(U32.to_nat(Hp.Cx.im(x)), List.length(&2, U32, L)), 1n+List.length(&2, U32, sp.S_of(x, L)), U32.to_nat(Lg.St.next(st)),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(U32.to_nat(Hp.Cx.im(x)), List.length(&2, U32, L)), List.length(&2, U32, sp.S_of(x, L)),
      Equal.sym(Nat, List.length(&2, U32, sp.S_of(x, L)), Nat.add(U32.to_nat(Hp.Cx.im(x)), List.length(&2, U32, L)), elenS)),
    N.le_rw_r(1n+Nat.add(U32.to_nat(Hp.Cx.im(x)), List.length(&2, U32, L)),
      Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))),
      U32.to_nat(Lg.St.next(st)), sp.nat_add_sub(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)), hfi_le_nx), hsum))

def sp.nat_succ_of_le_1(n: Nat, +k: Nat, h: N.Le(1n+k, n)) -> &f:Nat -> Pair({n == 1n+f : Nat}, N.Le(k, f)):
  match n h:
    case 0n h: Empty.absurd(&f:Nat -> Pair({0n == 1n+f : Nat}, N.Le(k, f)), h)
    case 1n+f h: (f, Tuple{{==}, h})

def sp.make_next_succ(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}) ->
  &f:Nat -> Pair({U32.to_nat(Lg.St.next(R.Make.st(st, r, v))) == 1n+f : Nat}, N.Le(List.length(&2, U32, sp.S_of(x, L)), f)):
  +h1 = sp.room_S_le(x, st, L, hroom)
  +h2 = RP.pr.u32_le_nat(Lg.St.next(st), Lg.St.next(R.Make.st(st, r, v)), RP.pr.fresh_next_le(x, st, L, r, v, hroom))
  sp.nat_succ_of_le_1(U32.to_nat(Lg.St.next(R.Make.st(st, r, v))), List.length(&2, U32, sp.S_of(x, L)),
    N.le_trans(1n+List.length(&2, U32, sp.S_of(x, L)), U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(R.Make.st(st, r, v))), h1, h2))

def sp.agree_of_not_mem_set(cs: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +v: Cr.Cir.Cell,
  +hnm: {K.Mem(cs, n) == False{} : Bool}) -> {Hp.Agree(cs, m, Cr.Cir.Cells.set(m, n, v)) == True{} : Bool}:
  match cs hnm:
    case Nil{} _: {==}
    case Con{+c, +cr} hnm:
      +hne : {U32.is_eq(c, n) == False{} : Bool} =
        K.bool.case(U32.is_eq(c, n), {U32.is_eq(c, n) == False{} : Bool},
          +ht => K.bool.tf({U32.is_eq(c, n) == False{} : Bool}, (%ht : {Bool.or(_, K.Mem(cr, n)) == False{} : Bool}; hnm)),
          +hf => hf)
      +hnmr : {K.Mem(cr, n) == False{} : Bool} = (%hne : {Bool.or(_, K.Mem(cr, n)) == False{} : Bool}; hnm)
      +ecell = sp.u32_get_set_ne(m, n, v, c, RP.pr.u32_ne_sym(c, n, hne))
      +hsame : {Hp.V.same(m, Cr.Cir.Cells.set(m, n, v), c) == True{} : Bool} =
        %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, v), c), Cr.Cir.Cells.get(m, c), ecell) :
          {U32.is_eq(Cr.Cir.Cell.get(0n, _), Hp.Fd(0n, m, c)) && U32.is_eq(Cr.Cir.Cell.get(2n, _), Hp.Fd(2n, m, c)) && U32.is_eq(Cr.Cir.Cell.get(3n, _), Hp.Fd(3n, m, c)) == True{} : Bool}
        sp.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
          U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
          sp.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
            sp.u32_eq_refl(Hp.Fd(0n, m, c)), sp.u32_eq_refl(Hp.Fd(2n, m, c))),
          sp.u32_eq_refl(Hp.Fd(3n, m, c)))
      sp.and_i(Hp.V.same(m, Cr.Cir.Cells.set(m, n, v), c), Hp.Agree(cr, m, Cr.Cir.Cells.set(m, n, v)),
        hsame, sp.agree_of_not_mem_set(cr, m, n, v, hnmr))

def sp.make_kid_ready(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell, +f: Nat, +c: U32, +t: Bk.Term,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hle: N.Le(List.length(&2, U32, sp.S_of(x, L)), f),
  +he: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  Pair({Hp.V.tm(f, x, Lg.St.cells(R.Make.st(st, r, v)), c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
       {Hp.V.rc(f, Lg.St.cells(R.Make.st(st, r, v)), c, 0n) == True{} : Bool}):
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(R.Make.st(st, r, v))
  +g = U32.to_nat(Lg.St.next(st))
  +em2 = RP.pr.put_alloc_cells(st, r, v)
  +hnm = RP.pr.all_in_not_mem_fresh(Hp.V.cells(g, m, c), x, st, L, hroom, hin)
  +hag : {Hp.Agree(Hp.V.cells(g, m, c), m, m2) == True{} : Bool} =
    (%Equal.sym(Cr.Cir.Cells, m2, Cr.Cir.Cells.set(m, R.Alloc.cell(st), v), em2) : {Hp.Agree(Hp.V.cells(g, m, c), m, _) == True{} : Bool};
      sp.agree_of_not_mem_set(Hp.V.cells(g, m, c), m, R.Alloc.cell(st), v, hnm))
  +he2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m2, c, 0n), Hp.V.tm(g, x, m, c, 0n), Some{t},
    Hp.view.frame(g, x, m, m2, c, 0n, hag), he)
  +hrc2 = Equal.trans(Bool, Hp.V.rc(g, m2, c, 0n), Hp.V.rc(g, m, c, 0n), True{},
    Hp.view.rc_frame(g, m, m2, c, 0n, hag), hrc)
  +ecells = RP.pr.vcells_frame(g, m, m2, c, hag)
  +hall2 : {sp.all_mem(Hp.V.cells(g, m2, c), sp.S_of(x, L)) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, Hp.V.cells(g, m2, c), Hp.V.cells(g, m, c), ecells) : {sp.all_mem(_, sp.S_of(x, L)) == True{} : Bool};
      sp.all_in_to_all_mem(Hp.V.cells(g, m, c), x, st, L, hin))
  sp.v_tm_shrink_go(f, sp.S_of(x, L), g, x, m2, c, 0n, t, hle, he2, hrc2, hall2)

# Header & Fv helpers for dynamic node creation
# ---------------------------------------------

def sp.word_ones(n: Nat) -> Word(n):
  match n:
    case 0n: WNil{}
    case 1n+p: WCon{True{}, sp.word_ones(p)}

def sp.bool_and_true(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def sp.word_and_ones(n: Nat, w: Word(n)) -> {Word.and(n, w, sp.word_ones(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{b, wr}:
      +p0 = p
      +wr0 = wr
      %Equal.sym(Bool, Bool.and(b, True{}), b, sp.bool_and_true(b)) : {WCon{_, Word.and(p0, wr0, sp.word_ones(p0))} == WCon{b, wr0} : Word(1n+p0)}
      Equal.cong(Word(p0), Word(1n+p0), z => WCon{b, z}, Word.and(p0, wr0, sp.word_ones(p0)), wr0, sp.word_and_ones(p0, wr0))

def sp.u32_sub_zero(v: U32) -> {U32.sub(v, 0) == v : U32}:
  match v:
    case U32{+wd}:
      Equal.trans(U32, U32.sub(U32{wd}, 0), U32.and(U32{wd}, U32.not(0)), U32{wd},
        Hs.mask.sub_bit(U32{wd}, 0, Hs.mask.and_zero(U32{wd})),
        Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, wd, sp.word_ones(32n)), wd, sp.word_and_ones(32n, wd)))

def sp.nat_zero_of_not_gt(c: Cmp, +n: Nat, hr: N.Rel(c, n, 0n), hngt: {Cmp.is_gt(c) == False{} : Bool}) -> {n == 0n : Nat}:
  match c hr hngt:
    case LT{} h _: Empty.absurd({n == 0n : Nat}, h)
    case EQ{} h _: h
    case GT{} _ hngt: K.bool.tf({n == 0n : Nat}, hngt)

def sp.img_down_0(+v: U32) -> {Mc.Img.down(v, 0) == v : U32}:
  K.bool.case(U32.is_eq(v, 524287), {Mc.Img.down(v, 0) == v : U32},
    +hmax =>
      %Equal.sym(Bool, U32.is_eq(v, 524287), True{}, hmax) : {Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(v, 0), U32.sub(v, 0), 0)) == v : U32}
      Equal.sym(U32, v, 524287, sp.u32_cmp_eq(v, 524287, hmax)),
    +hnmax =>
      %Equal.sym(Bool, U32.is_eq(v, 524287), False{}, hnmax) : {Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(v, 0), U32.sub(v, 0), 0)) == v : U32}
      K.bool.case(U32.is_gt(v, 0), {Bool.pick(U32, U32.is_gt(v, 0), U32.sub(v, 0), 0) == v : U32},
        +hgt =>
          %Equal.sym(Bool, U32.is_gt(v, 0), True{}, hgt) : {Bool.pick(U32, _, U32.sub(v, 0), 0) == v : U32}
          sp.u32_sub_zero(v),
        +hngt =>
          %Equal.sym(Bool, U32.is_gt(v, 0), False{}, hngt) : {Bool.pick(U32, _, U32.sub(v, 0), 0) == v : U32}
          +hz = sp.nat_zero_of_not_gt(U32.cmp(v, 0), U32.to_nat(v), N.U32.rel(v, 0), hngt)
          RP.pr.u32_to_nat_inj(0, v, Equal.sym(Nat, U32.to_nat(v), 0n, hz))))

def sp.cmp_fin_le_t(b: Bool, c: Cmp, +h: {Cmp.is_le(c) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp.fin(b, True{}, c)) == True{} : Bool}:
  match b c h:
    case False{} LT{} _: {==}
    case False{} EQ{} _: {==}
    case False{} GT{} h: K.bool.ff({False{} == True{} : Bool}, h)
    case True{} LT{} _: {==}
    case True{} EQ{} _: {==}
    case True{} GT{} h: K.bool.ff({False{} == True{} : Bool}, h)

def sp.word_le_ones(n: Nat, w: Word(n)) -> {Cmp.is_le(Word.cmp(n, w, sp.word_ones(n))) == True{} : Bool}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{b, wr}:
      +p0 = p
      +wr0 = wr
      sp.cmp_fin_le_t(b, Word.cmp(p0, wr0, sp.word_ones(p0)), sp.word_le_ones(p0, wr0))

def sp.u32_le_max(w: U32) -> {U32.is_le(w, 4294967295) == True{} : Bool}:
  match w:
    case U32{wd}: sp.word_le_ones(32n, wd)

def sp.word_cmp_shr_pad(n: Nat, a: Word(n), b: Word(n)) ->
  {Word.cmp(1n+n, Word.shr.pad(n, a), Word.shr.pad(n, b)) == Word.cmp(n, a, b) : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}: {==}
    case 1n+p WCon{x, ar} WCon{y, br}:
      +p0 = p
      +ar0 = ar
      +br0 = br
      Equal.cong(Cmp, Cmp, z => Word.cmp.fin(x, y, z),
        Word.cmp(1n+p0, Word.shr.pad(p0, ar0), Word.shr.pad(p0, br0)),
        Word.cmp(p0, ar0, br0), sp.word_cmp_shr_pad(p0, ar0, br0))

def sp.cmp_fin_le_inv(x: Bool, y: Bool, c: Cmp, +h: {Cmp.is_le(Word.cmp.fin(x, y, c)) == True{} : Bool}) ->
  {Cmp.is_le(c) == True{} : Bool}:
  match x y c h:
    case False{} False{} LT{} _: {==}
    case False{} False{} EQ{} _: {==}
    case False{} False{} GT{} h: K.bool.ff({False{} == True{} : Bool}, h)
    case False{} True{} LT{} _: {==}
    case False{} True{} EQ{} _: {==}
    case False{} True{} GT{} h: K.bool.ff({False{} == True{} : Bool}, h)
    case True{} False{} LT{} _: {==}
    case True{} False{} EQ{} _: {==}
    case True{} False{} GT{} h: K.bool.ff({False{} == True{} : Bool}, h)
    case True{} True{} LT{} _: {==}
    case True{} True{} EQ{} _: {==}
    case True{} True{} GT{} h: K.bool.ff({False{} == True{} : Bool}, h)

def sp.u32_shr_mono(a: U32, b: U32, +h: {U32.is_le(a, b) == True{} : Bool}) ->
  {U32.is_le(U32.shr(a), U32.shr(b)) == True{} : Bool}:
  match a b h:
    case U32{WCon{x, ar}} U32{WCon{y, br}} h:
      +ar0 = ar
      +br0 = br
      %Equal.sym(Cmp, Word.cmp(32n, Word.shr.pad(31n, ar0), Word.shr.pad(31n, br0)),
        Word.cmp(31n, ar0, br0), sp.word_cmp_shr_pad(31n, ar0, br0)) : {Cmp.is_le(_) == True{} : Bool}
      sp.cmp_fin_le_inv(x, y, Word.cmp(31n, ar0, br0), h)

def sp.u32_shrn_mono(n: Nat, +a: U32, +b: U32, +h: {U32.is_le(a, b) == True{} : Bool}) ->
  {U32.is_le(U32.shrn(a, n), U32.shrn(b, n)) == True{} : Bool}:
  match n:
    case 0n: h
    case 1n+p:
      +p0 = p
      sp.u32_shr_mono(U32.shrn(a, p0), U32.shrn(b, p0), sp.u32_shrn_mono(p0, a, b, h))

def sp.fv_le_max(+w: U32) -> {U32.is_le(U32.shrn(w, 13n), 524287) == True{} : Bool}:
  sp.u32_shrn_mono(13n, w, 4294967295, sp.u32_le_max(w))

def sp.u32_max_le(a: U32, b: U32, +k: U32,
  +ha: {U32.is_le(a, k) == True{} : Bool}, +hb: {U32.is_le(b, k) == True{} : Bool}) ->
  {U32.is_le(U32.max(a, b), k) == True{} : Bool}:
  match a b ha hb:
    case U32{+x} U32{+y} ha hb:
      K.bool.case(U32.is_lt(U32{x}, U32{y}), {U32.is_le(Bool.pick(U32, U32.is_lt(U32{x}, U32{y}), U32{y}, U32{x}), k) == True{} : Bool},
        +ht => (%Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), True{}, ht) : {U32.is_le(Bool.pick(U32, _, U32{y}, U32{x}), k) == True{} : Bool}; hb),
        +hf => (%Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), False{}, hf) : {U32.is_le(Bool.pick(U32, _, U32{y}, U32{x}), k) == True{} : Bool}; ha))

def sp.u32_pick_gt_max_go(c: Cmp, +a: U32, +b: U32, h: N.Rel(c, U32.to_nat(a), U32.to_nat(b))) ->
  {Bool.pick(U32, Cmp.is_gt(c), a, b) == Bool.pick(U32, Cmp.is_lt(c), b, a) : U32}:
  match c h:
    case LT{} _: {==}
    case GT{} _: {==}
    case EQ{} h: RP.pr.u32_to_nat_inj(b, a, Equal.sym(Nat, U32.to_nat(a), U32.to_nat(b), h))

def sp.u32_pick_gt_max(a: U32, b: U32) -> {Bool.pick(U32, U32.is_gt(a, b), a, b) == U32.max(a, b) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      sp.u32_pick_gt_max_go(U32.cmp(U32{x}, U32{y}), U32{x}, U32{y}, N.U32.rel(U32{x}, U32{y}))

def sp.eval_fv(st: Cr.Cir.State, +r: Nat, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hic: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.fv(Mc.M.g(r)), st) == Some{Hp.Fv(Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  match st hr hic:
    case Cr.Cir.State{+regs, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on} hr hic:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
      %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, regs, r), Some{c}, hr) :
        {Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, Cr.Cir.eval.field(0n, _, s0), Some{13}) == Some{Hp.Fv(cells, c)} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(c, im, fi, next), True{}, hic) :
        {Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, Cr.Cir.eval.field.if(_, 0n, cells, c), Some{13}) == Some{Hp.Fv(cells, c)} : Maybe<&2, U32>}
      {==}

def sp.u32_and_all(a: U32) -> {U32.and(a, 4294967295) == a : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, sp.word_ones(32n)), w, sp.word_and_ones(32n, w))

def sp.word_and_zero_r(n: Nat, w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), sp.word_and_zero_r(p, t))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), sp.word_and_zero_r(p, t))

def sp.u32_and_zero(a: U32) -> {U32.and(a, 0) == 0 : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, Word.zero(32n)), Word.zero(32n), sp.word_and_zero_r(32n, w))

def sp.word_or_zero_l(n: Nat, w: Word(n)) -> {Word.or(n, Word.zero(n), w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{b, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{b, z}, Word.or(p, Word.zero(p), t), t, sp.word_or_zero_l(p, t))

def sp.word_or_zero_r(n: Nat, w: Word(n)) -> {Word.or(n, w, Word.zero(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.or(p, t, Word.zero(p)), t, sp.word_or_zero_r(p, t))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.or(p, t, Word.zero(p)), t, sp.word_or_zero_r(p, t))

def sp.u32_or_zero_l(a: U32) -> {U32.or(0, a) == a : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.or(32n, Word.zero(32n), w), w, sp.word_or_zero_l(32n, w))

def sp.u32_or_zero_r(a: U32) -> {U32.or(a, 0) == a : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.or(32n, w, Word.zero(32n)), w, sp.word_or_zero_r(32n, w))

# M.pick(c, a, b) evaluation for Bool.to_u32(c)
def sp.pick_eval(c: Bool, +a: U32, +b: U32) ->
  {U32.or(U32.and(a, U32.sub(0, Bool.to_u32(c))), U32.and(b, U32.sub(Bool.to_u32(c), 1))) == Bool.pick(U32, c, a, b) : U32}:
  match c:
    case True{}:
      %Equal.sym(U32, U32.and(a, 4294967295), a, sp.u32_and_all(a)) : {U32.or(_, U32.and(b, 0)) == a : U32}
      %Equal.sym(U32, U32.and(b, 0), 0, sp.u32_and_zero(b)) : {U32.or(a, _) == a : U32}
      sp.u32_or_zero_r(a)
    case False{}:
      %Equal.sym(U32, U32.and(a, 0), 0, sp.u32_and_zero(a)) : {U32.or(_, U32.and(b, 4294967295)) == b : U32}
      %Equal.sym(U32, U32.and(b, 4294967295), b, sp.u32_and_all(b)) : {U32.or(0, _) == b : U32}
      sp.u32_or_zero_l(b)

def sp.eval_pick(+c: Cr.Cir.Expr, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +cb: Bool, +va: U32, +vb: U32,
  +hc: {Cr.Cir.eval.in(True{}, c, st) == Some{Bool.to_u32(cb)} : Maybe<&2, U32>},
  +ha: {Cr.Cir.eval.in(True{}, a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval.in(True{}, b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.pick(c, a, b), st) == Some{Bool.pick(U32, cb, va, vb)} : Maybe<&2, U32>}:
  +e1 = sp.eval_op(Cr.Cir.Op.or{}, Mc.M.and(a, Mc.M.sub(Mc.M.c(0), c)), Mc.M.and(b, Mc.M.sub(c, Mc.M.c(1))), st,
    U32.and(va, U32.sub(0, Bool.to_u32(cb))), U32.and(vb, U32.sub(Bool.to_u32(cb), 1)),
    sp.eval_op(Cr.Cir.Op.and{}, a, Mc.M.sub(Mc.M.c(0), c), st, va, U32.sub(0, Bool.to_u32(cb)), ha,
      sp.eval_op(Cr.Cir.Op.sub{}, Mc.M.c(0), c, st, 0, Bool.to_u32(cb), {==}, hc)),
    sp.eval_op(Cr.Cir.Op.and{}, b, Mc.M.sub(c, Mc.M.c(1)), st, vb, U32.sub(Bool.to_u32(cb), 1), hb,
      sp.eval_op(Cr.Cir.Op.sub{}, c, Mc.M.c(1), st, Bool.to_u32(cb), 1, hc, {==})))
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.pick(c, a, b), st),
    Some{U32.or(U32.and(va, U32.sub(0, Bool.to_u32(cb))), U32.and(vb, U32.sub(Bool.to_u32(cb), 1)))},
    Some{Bool.pick(U32, cb, va, vb)},
    e1, Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
      U32.or(U32.and(va, U32.sub(0, Bool.to_u32(cb))), U32.and(vb, U32.sub(Bool.to_u32(cb), 1))),
      Bool.pick(U32, cb, va, vb), sp.pick_eval(cb, va, vb)))

def sp.eval_max(+st: Cr.Cir.State, +e1: Cr.Cir.Expr, +e2: Cr.Cir.Expr, +v1: U32, +v2: U32,
  +h1: {Cr.Cir.eval.in(True{}, e1, st) == Some{v1} : Maybe<&2, U32>},
  +h2: {Cr.Cir.eval.in(True{}, e2, st) == Some{v2} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.max(e1, e2), st) == Some{U32.max(v1, v2)} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.max(e1, e2), st),
    Some{Bool.pick(U32, U32.is_gt(v1, v2), v1, v2)}, Some{U32.max(v1, v2)},
    sp.eval_pick(Mc.M.gt(e1, e2), e1, e2, st, U32.is_gt(v1, v2), v1, v2,
      sp.eval_op(Cr.Cir.Op.gt_u{}, e1, e2, st, v1, v2, h1, h2), h1, h2),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Bool.pick(U32, U32.is_gt(v1, v2), v1, v2), U32.max(v1, v2), sp.u32_pick_gt_max(v1, v2)))

def sp.eval_app_hd(+st: Cr.Cir.State, +r1: Nat, +r2: Nat, +c1: U32, +c2: U32, +qv: U32,
  +hr1: {Lg.Reg(st, r1) == Some{c1} : Maybe<&2, U32>},
  +hr2: {Lg.Reg(st, r2) == Some{c2} : Maybe<&2, U32>},
  +hic1: {Lg.St.is_cell(st, c1) == True{} : Bool},
  +hic2: {Lg.St.is_cell(st, c2) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(qv, 6n))),
    Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(r1)), Mc.M.fv(Mc.M.g(r2))), Mc.M.c(13))), st) ==
   Some{U32.or(U32.or(Mc.T.app(), U32.shln(qv, 6n)), U32.shln(U32.max(Hp.Fv(Lg.St.cells(st), c1), Hp.Fv(Lg.St.cells(st), c2)), 13n))} : Maybe<&2, U32>}:
  +em = sp.eval_max(st, Mc.M.fv(Mc.M.g(r1)), Mc.M.fv(Mc.M.g(r2)), Hp.Fv(Lg.St.cells(st), c1), Hp.Fv(Lg.St.cells(st), c2),
    sp.eval_fv(st, r1, c1, hr1, hic1), sp.eval_fv(st, r2, c2, hr2, hic2))
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.max(Mc.M.fv(Mc.M.g(r1)), Mc.M.fv(Mc.M.g(r2))), st),
    Some{U32.max(Hp.Fv(Lg.St.cells(st), c1), Hp.Fv(Lg.St.cells(st), c2))}, em) :
    {Cr.Cir.eval.op(Cr.Cir.Op.or{}, Some{U32.or(Mc.T.app(), U32.shln(qv, 6n))}, Cr.Cir.eval.op(Cr.Cir.Op.shl{}, _, Some{13})) ==
     Some{U32.or(U32.or(Mc.T.app(), U32.shln(qv, 6n)), U32.shln(U32.max(Hp.Fv(Lg.St.cells(st), c1), Hp.Fv(Lg.St.cells(st), c2)), 13n))} : Maybe<&2, U32>}
  {==}

def sp.quan_lt4(q: Bk.Quan) -> {U32.is_lt(Mc.Img.quan(q), 4) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

def sp.v_quan_img(q: Bk.Quan) -> {Hp.V.quan(Mc.Img.quan(q)) == q : Bk.Quan}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

def sp.u32_le_lt_trans(+a: U32, +b: U32, +c: U32,
  +h1: {U32.is_le(a, b) == True{} : Bool}, +h2: {U32.is_lt(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  RP.pr.u32_lt_of_nat(a, c,
    N.le_trans(1n+U32.to_nat(a), 1n+U32.to_nat(b), U32.to_nat(c),
      RP.pr.u32_le_nat(a, b, h1), RP.pr.u32_lt_nat(b, c, h2)))

def sp.fv_lt_524288(+fv: U32, +h: {U32.is_le(fv, 524287) == True{} : Bool}) -> {U32.is_lt(fv, 524288) == True{} : Bool}:
  sp.u32_le_lt_trans(fv, 524287, 524288, h, {==})

def sp.u32_get_set_eq(+m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell) -> {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), o) == v : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), o),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(o, o), v, Cr.Cir.Cells.get(m, o)), v,
    Lg.cells.get_set(m, o, v, o),
    (%Equal.sym(Bool, U32.is_eq(o, o), True{}, sp.u32_eq_refl(o)) : {Bool.pick(Cr.Cir.Cell, _, v, Cr.Cir.Cells.get(m, o)) == v : Cr.Cir.Cell}; {==}))

def sp.fresh_nz(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hroom: {Hp.Room(x, st, L) == True{} : Bool}) ->
  {U32.is_zero(R.Alloc.cell(st)) == False{} : Bool}:
  +hgt = RP.pr.u32_lt_nat(Hp.Cx.im(x), R.Alloc.cell(st), RP.pr.fresh_gt_im(x, st, L, hroom))
  +hne = RP.pr.u32_ne_of_lt(0, R.Alloc.cell(st), RP.pr.u32_lt_of_nat(0, R.Alloc.cell(st),
    N.le_trans(1n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(R.Alloc.cell(st)), N.le_zero(U32.to_nat(Hp.Cx.im(x))), hgt)))
  RP.pr.u32_ne_sym(0, R.Alloc.cell(st), hne)

def sp.v_is_some(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +h: {Hp.V.is(r, t) == True{} : Bool}) ->
  {r == Some{t} : Maybe<&2, Bk.Term>}:
  match r h:
    case None{} h: K.bool.ff({None{} == Some{t} : Maybe<&2, Bk.Term>}, h)
    case Some{+u} h: Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))

def sp.v_held_at_parts(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +t: Bk.Term,
  +h: {Hp.V.held.at(x, st, c, 0n, t) == True{} : Bool}) ->
  Pair({Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
       {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) == True{} : Bool}):
  +his = sp.and_l(Hp.V.is(Hp.V.at(x, st, c, 0n), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n), h)
  +hrc = sp.and_r(Hp.V.is(Hp.V.at(x, st, c, 0n), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n), h)
  Tuple{sp.v_is_some(Hp.V.at(x, st, c, 0n), t, his), hrc}

def sp.h_rts_head_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hH: {Hp.H(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs) == True{} : Bool}) ->
  Pair({Hp.V.held.at(x, st, c, 0n, t) == True{} : Bool},
       {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}):
  +h1 = sp.h_rts(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs, hH)
  +hhead = sp.and_l(((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c)) && Hp.V.held.at(x, st, c, 0n, t),
    Hp.Rts(rs, x, st), h1)
  +hc = sp.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, 0n, t), hhead)
  +hcov = sp.h_cov(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs, hH)
  +hall = RP.pr.all_in_app_l(Hp.Rts.cells(Con{Hp.Rt{c, 0n, t}, rs}, st),
    List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L,
    sp.and_r(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs)),
      Hp.V.all.in(Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs), x, st, L),
      sp.and_l(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs)) &&
        Hp.V.all.in(Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs), x, st, L),
        Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov)))
  +hcin = RP.pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rs, st), x, st, L, hall)
  Tuple{hc, hcin}

def sp.node_ok_app_go(f: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat,
  +q: Bk.Quan, +cf: U32, +ca: U32, +tf: Bk.Term, +ta: Bk.Term,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +ef: {U32.to_nat(Lg.St.next(R.Make.st(st, r, Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(Lg.St.cells(st), cf), Hp.Fv(Lg.St.cells(st), ca)), 13n)), 1, cf, ca}))) == 1n+f : Nat},
  +hf_tm: {Hp.V.tm(f, x, Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(Lg.St.cells(st), cf), Hp.Fv(Lg.St.cells(st), ca)), 13n)), 1, cf, ca})), cf, 0n) == Some{tf} : Maybe<&2, Bk.Term>},
  +hf_rc: {Hp.V.rc(f, Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(Lg.St.cells(st), cf), Hp.Fv(Lg.St.cells(st), ca)), 13n)), 1, cf, ca})), cf, 0n) == True{} : Bool},
  +ha_tm: {Hp.V.tm(f, x, Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(Lg.St.cells(st), cf), Hp.Fv(Lg.St.cells(st), ca)), 13n)), 1, cf, ca})), ca, 0n) == Some{ta} : Maybe<&2, Bk.Term>},
  +ha_rc: {Hp.V.rc(f, Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(Lg.St.cells(st), cf), Hp.Fv(Lg.St.cells(st), ca)), 13n)), 1, cf, ca})), ca, 0n) == True{} : Bool},
  +hne_f: {U32.is_eq(R.Alloc.cell(st), cf) == False{} : Bool},
  +hne_a: {U32.is_eq(R.Alloc.cell(st), ca) == False{} : Bool}) ->
  {U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(Lg.St.cells(st), cf), Hp.Fv(Lg.St.cells(st), ca)), 13n)), 1, cf, ca}), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(Lg.St.cells(st), cf), Hp.Fv(Lg.St.cells(st), ca)), 13n)), 1, cf, ca}), R.Alloc.cell(st)) &&
    R.Node.ok(x, R.Make.st(st, r, Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(Lg.St.cells(st), cf), Hp.Fv(Lg.St.cells(st), ca)), 13n)), 1, cf, ca}), R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool}:
  match f ef hf_tm hf_rc ha_tm ha_rc:
    case 0n _ hf_tm _ _ _:
      +m = Lg.St.cells(st)
      +hv = U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(m, cf), Hp.Fv(m, ca)), 13n))
      +v : Cr.Cir.Cell = Cr.Cir.Cell{hv, 1, cf, ca}
      +n = R.Alloc.cell(st)
      sp.none_ne_some(Bk.Term,
        {U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, n, v), n) && R.Node.ok(x, R.Make.st(st, r, v), n, [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool},
        tf, hf_tm)
    case 1n+f2 ef hf_tm hf_rc ha_tm ha_rc:
      +f20 = f2
      +m = Lg.St.cells(st)
      +qv = Mc.Img.quan(q)
      +fv = U32.max(Hp.Fv(m, cf), Hp.Fv(m, ca))
      +hv = U32.or(U32.or(Mc.T.app(), U32.shln(qv, 6n)), U32.shln(fv, 13n))
      +v : Cr.Cir.Cell = Cr.Cir.Cell{hv, 1, cf, ca}
      +n = R.Alloc.cell(st)
      +st2 = R.Make.st(st, r, v)
      +m2 = Lg.St.cells(st2)
      +em2 = RP.pr.put_alloc_cells(st, r, v)
      +ehv : {hv == Mc.Img.header(Mc.T.app(), qv, 0, fv) : U32} =
        Equal.cong(U32, U32, z => U32.or(z, U32.shln(fv, 13n)), U32.or(Mc.T.app(), U32.shln(qv, 6n)), U32.or(U32.or(Mc.T.app(), U32.shln(qv, 6n)), 0),
          Equal.sym(U32, U32.or(U32.or(Mc.T.app(), U32.shln(qv, 6n)), 0), U32.or(Mc.T.app(), U32.shln(qv, 6n)), Hs.mask.or_zero(U32.or(Mc.T.app(), U32.shln(qv, 6n)))))
      +hfv_le = sp.u32_max_le(Hp.Fv(m, cf), Hp.Fv(m, ca), 524287, sp.fv_le_max(Hp.Fd(0n, m, cf)), sp.fv_le_max(Hp.Fd(0n, m, ca)))
      +hfits : {Hs.Hd.fits(Mc.T.app(), qv, 0, fv) == True{} : Bool} =
        sp.and_i(U32.is_lt(Mc.T.app(), 64) && U32.is_lt(qv, 4) && U32.is_eq(U32.and(0, 4294959359), 0), U32.is_lt(fv, 524288),
          sp.and_i(U32.is_lt(Mc.T.app(), 64) && U32.is_lt(qv, 4), U32.is_eq(U32.and(0, 4294959359), 0),
            sp.and_i(U32.is_lt(Mc.T.app(), 64), U32.is_lt(qv, 4), {==}, sp.quan_lt4(q)), {==}),
          sp.fv_lt_524288(fv, hfv_le))
      +ecell_m2 : {Cr.Cir.Cells.get(m2, n) == v : Cr.Cir.Cell} =
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, n), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, v), n), v,
          Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, mm => Cr.Cir.Cells.get(mm, n), m2, Cr.Cir.Cells.set(m, n, v), em2),
          sp.u32_get_set_eq(m, n, v))
      +etg : {Hp.Tg(m2, n) == Mc.T.app() : U32} =
        Equal.trans(U32, Hp.Tg(m2, n), Hs.Hd.tag(Mc.Img.header(Mc.T.app(), qv, 0, fv)), Mc.T.app(),
          Equal.cong(U32, U32, z => Hs.Hd.tag(z), Hp.Fd(0n, m2, n), Mc.Img.header(Mc.T.app(), qv, 0, fv),
            Equal.trans(U32, Hp.Fd(0n, m2, n), hv, Mc.Img.header(Mc.T.app(), qv, 0, fv),
              Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, n), v, ecell_m2), ehv)),
          Hs.hd.tag_of(Mc.T.app(), qv, 0, fv, hfits))
      +eqv : {Hp.Qn(m2, n) == qv : U32} =
        Equal.trans(U32, Hp.Qn(m2, n), Hs.Hd.q(Mc.Img.header(Mc.T.app(), qv, 0, fv)), qv,
          Equal.cong(U32, U32, z => Hs.Hd.q(z), Hp.Fd(0n, m2, n), Mc.Img.header(Mc.T.app(), qv, 0, fv),
            Equal.trans(U32, Hp.Fd(0n, m2, n), hv, Mc.Img.header(Mc.T.app(), qv, 0, fv),
              Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, n), v, ecell_m2), ehv)),
          Hs.hd.q_of(Mc.T.app(), qv, 0, fv, hfits))
      +efv : {Hp.Fv(m2, n) == fv : U32} =
        Equal.trans(U32, Hp.Fv(m2, n), Hs.Hd.fv(Mc.Img.header(Mc.T.app(), qv, 0, fv)), fv,
          Equal.cong(U32, U32, z => Hs.Hd.fv(z), Hp.Fd(0n, m2, n), Mc.Img.header(Mc.T.app(), qv, 0, fv),
            Equal.trans(U32, Hp.Fd(0n, m2, n), hv, Mc.Img.header(Mc.T.app(), qv, 0, fv),
              Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, n), v, ecell_m2), ehv)),
          Hs.hd.fv_of(Mc.T.app(), qv, 0, fv, hfits))
      +efl_b : {Hp.Fl(m2, n, Mc.F.build()) == False{} : Bool} =
        Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.build()), Hs.Hd.has(Mc.Img.header(Mc.T.app(), qv, 0, fv), Mc.F.build()), False{},
          Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.build()), Hp.Fd(0n, m2, n), Mc.Img.header(Mc.T.app(), qv, 0, fv),
            Equal.trans(U32, Hp.Fd(0n, m2, n), hv, Mc.Img.header(Mc.T.app(), qv, 0, fv),
              Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, n), v, ecell_m2), ehv)),
          Hs.hd.has_of(Mc.T.app(), qv, 0, fv, Mc.F.build(), hfits, {==}))
      +efl_s : {Hp.Fl(m2, n, Mc.F.static()) == False{} : Bool} =
        Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.static()), Hs.Hd.has(Mc.Img.header(Mc.T.app(), qv, 0, fv), Mc.F.static()), False{},
          Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.static()), Hp.Fd(0n, m2, n), Mc.Img.header(Mc.T.app(), qv, 0, fv),
            Equal.trans(U32, Hp.Fd(0n, m2, n), hv, Mc.Img.header(Mc.T.app(), qv, 0, fv),
              Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, n), v, ecell_m2), ehv)),
          Hs.hd.has_of(Mc.T.app(), qv, 0, fv, Mc.F.static(), hfits, {==}))
      +efl_d : {Hp.Fl(m2, n, Mc.F.data()) == False{} : Bool} =
        Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.data()), Hs.Hd.has(Mc.Img.header(Mc.T.app(), qv, 0, fv), Mc.F.data()), False{},
          Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.data()), Hp.Fd(0n, m2, n), Mc.Img.header(Mc.T.app(), qv, 0, fv),
            Equal.trans(U32, Hp.Fd(0n, m2, n), hv, Mc.Img.header(Mc.T.app(), qv, 0, fv),
              Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, n), v, ecell_m2), ehv)),
          Hs.hd.has_of(Mc.T.app(), qv, 0, fv, Mc.F.data(), hfits, {==}))
      +efl_v : {Hp.Fl(m2, n, Mc.F.value()) == False{} : Bool} =
        Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.value()), Hs.Hd.has(Mc.Img.header(Mc.T.app(), qv, 0, fv), Mc.F.value()), False{},
          Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.value()), Hp.Fd(0n, m2, n), Mc.Img.header(Mc.T.app(), qv, 0, fv),
            Equal.trans(U32, Hp.Fd(0n, m2, n), hv, Mc.Img.header(Mc.T.app(), qv, 0, fv),
              Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, n), v, ecell_m2), ehv)),
          Hs.hd.has_of(Mc.T.app(), qv, 0, fv, Mc.F.value(), hfits, {==}))
      +efd2 : {Hp.Fd(2n, m2, n) == cf : U32} = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, n), v, ecell_m2)
      +efd3 : {Hp.Fd(3n, m2, n) == ca : U32} = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m2, n), v, ecell_m2)
      +hcnt : {Hp.V.counted(Cr.Cir.Cells.set(m, n, v), n) == True{} : Bool} =
        %em2 : {Hp.V.counted(_, n) == True{} : Bool}
        %Equal.sym(U32, Hp.Tg(m2, n), Mc.T.app(), etg) : {U32.is_lt(_, 25) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && Bool.not(Hp.Fl(m2, n, Mc.F.build())) == True{} : Bool}
        %Equal.sym(Bool, Hp.Fl(m2, n, Mc.F.static()), False{}, efl_s) : {True{} && Bool.not(_) && Bool.not(Hp.Fl(m2, n, Mc.F.build())) == True{} : Bool}
        %Equal.sym(Bool, Hp.Fl(m2, n, Mc.F.build()), False{}, efl_b) : {True{} && Bool.not(_) == True{} : Bool}
        {==}
      +efvf : {Hp.Fv(m2, cf) == Hp.Fv(m, cf) : U32} =
        Equal.cong(Cr.Cir.Cell, U32, z => Hs.Hd.fv(Cr.Cir.Cell.get(0n, z)), Cr.Cir.Cells.get(m2, cf), Cr.Cir.Cells.get(m, cf), RP.pr.fresh_get_ne(st, r, v, cf, hne_f))
      +efva : {Hp.Fv(m2, ca) == Hp.Fv(m, ca) : U32} =
        Equal.cong(Cr.Cir.Cell, U32, z => Hs.Hd.fv(Cr.Cir.Cell.get(0n, z)), Cr.Cir.Cells.get(m2, ca), Cr.Cir.Cells.get(m, ca), RP.pr.fresh_get_ne(st, r, v, ca, hne_a))
      +hfvok : {Hp.V.fv.ok(m2, n) == True{} : Bool} =
        %Equal.sym(U32, Hp.Tg(m2, n), Mc.T.app(), etg) :
          {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m2, n)) || U32.is_eq(Hp.Fv(m2, n), Hp.V.fv.var(Hp.Fd(2n, m2, n))),
            U32.is_eq(Hp.Fv(m2, n), U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)), 0, Mc.Img.down(Hp.Fv(m2, Hp.Fd(2n, m2, n)), U32.from_nat(Hs.Tbl.bind(_, 2n)))),
              Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0, Mc.Img.down(Hp.Fv(m2, Hp.Fd(3n, m2, n)), U32.from_nat(Hs.Tbl.bind(_, 3n))))))) == True{} : Bool}
        %Equal.sym(U32, Hp.Fv(m2, n), fv, efv) :
          {U32.is_eq(_, U32.max(Mc.Img.down(Hp.Fv(m2, Hp.Fd(2n, m2, n)), 0), Mc.Img.down(Hp.Fv(m2, Hp.Fd(3n, m2, n)), 0))) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(2n, m2, n), cf, efd2) : {U32.is_eq(fv, U32.max(Mc.Img.down(Hp.Fv(m2, _), 0), Mc.Img.down(Hp.Fv(m2, Hp.Fd(3n, m2, n)), 0))) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(3n, m2, n), ca, efd3) : {U32.is_eq(fv, U32.max(Mc.Img.down(Hp.Fv(m2, cf), 0), Mc.Img.down(Hp.Fv(m2, _), 0))) == True{} : Bool}
        %Equal.sym(U32, Hp.Fv(m2, cf), Hp.Fv(m, cf), efvf) : {U32.is_eq(fv, U32.max(Mc.Img.down(_, 0), Mc.Img.down(Hp.Fv(m2, ca), 0))) == True{} : Bool}
        %Equal.sym(U32, Hp.Fv(m2, ca), Hp.Fv(m, ca), efva) : {U32.is_eq(fv, U32.max(Mc.Img.down(Hp.Fv(m, cf), 0), Mc.Img.down(_, 0))) == True{} : Bool}
        %Equal.sym(U32, Mc.Img.down(Hp.Fv(m, cf), 0), Hp.Fv(m, cf), sp.img_down_0(Hp.Fv(m, cf))) : {U32.is_eq(fv, U32.max(_, Mc.Img.down(Hp.Fv(m, ca), 0))) == True{} : Bool}
        %Equal.sym(U32, Mc.Img.down(Hp.Fv(m, ca), 0), Hp.Fv(m, ca), sp.img_down_0(Hp.Fv(m, ca))) : {U32.is_eq(fv, U32.max(Hp.Fv(m, cf), _)) == True{} : Bool}
        sp.u32_eq_refl(fv)
      +hchk : {Hp.V.chk(x, m2, n, 0n, Bk.Term.App{q, tf, ta}) == True{} : Bool} =
        %Equal.sym(Bool, Hp.Fl(m2, n, Mc.F.build()), False{}, efl_b) :
          {Bool.not(_) && Hp.V.beq(Hp.Fl(m2, n, Mc.F.data()), False{}) &&
           (Bool.not(Hp.Fl(m2, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.App{q, tf, ta}, False{})) &&
           (Bool.not(U32.is_eq(Hp.Tg(m2, n), Mc.T.con())) || Hp.Fl(m2, n, Mc.F.value())) &&
           U32.is_eq(Hp.Qn(m2, n), qv) && True{} && Hp.V.fv.ok(m2, n) && Hp.V.st.ok(m2, n) == True{} : Bool}
        %Equal.sym(Bool, Hp.Fl(m2, n, Mc.F.data()), False{}, efl_d) :
          {True{} && Hp.V.beq(_, False{}) &&
           (Bool.not(Hp.Fl(m2, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.App{q, tf, ta}, False{})) &&
           (Bool.not(U32.is_eq(Hp.Tg(m2, n), Mc.T.con())) || Hp.Fl(m2, n, Mc.F.value())) &&
           U32.is_eq(Hp.Qn(m2, n), qv) && True{} && Hp.V.fv.ok(m2, n) && Hp.V.st.ok(m2, n) == True{} : Bool}
        %Equal.sym(Bool, Hp.Fl(m2, n, Mc.F.value()), False{}, efl_v) :
          {True{} && (Bool.not(_) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.App{q, tf, ta}, False{})) &&
           (Bool.not(U32.is_eq(Hp.Tg(m2, n), Mc.T.con())) || _) &&
           U32.is_eq(Hp.Qn(m2, n), qv) && True{} && Hp.V.fv.ok(m2, n) && Hp.V.st.ok(m2, n) == True{} : Bool}
        %Equal.sym(U32, Hp.Tg(m2, n), Mc.T.app(), etg) :
          {True{} && (Bool.not(U32.is_eq(_, Mc.T.con())) || False{}) &&
           U32.is_eq(Hp.Qn(m2, n), qv) && True{} && Hp.V.fv.ok(m2, n) && Hp.V.st.ok(m2, n) == True{} : Bool}
        %Equal.sym(U32, Hp.Qn(m2, n), qv, eqv) :
          {True{} && U32.is_eq(_, qv) && True{} && Hp.V.fv.ok(m2, n) && Hp.V.st.ok(m2, n) == True{} : Bool}
        %Equal.sym(Bool, U32.is_eq(qv, qv), True{}, sp.u32_eq_refl(qv)) :
          {True{} && _ && True{} && Hp.V.fv.ok(m2, n) && Hp.V.st.ok(m2, n) == True{} : Bool}
        %Equal.sym(Bool, Hp.V.fv.ok(m2, n), True{}, hfvok) :
          {True{} && _ && Hp.V.st.ok(m2, n) == True{} : Bool}
        %Equal.sym(Bool, Hp.Fl(m2, n, Mc.F.static()), False{}, efl_s) :
          {Bool.not(_) || (Hp.V.all.static(Hp.Ptrs(m2, n), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, n))) || Bool.not(U32.is_zero(Hp.Fv(m2, n))))) == True{} : Bool}
        {==}
      +hptrs : {R.Cells.is_eq([cf, ca], Hp.Ptrs(m2, n)) == True{} : Bool} =
        %Equal.sym(U32, Hp.V.mask(m2, n), Hs.Tbl.mask(Hp.Tg(m2, n)), sp.v_mask_not_build(m2, n, efl_b)) :
          {R.Cells.is_eq([cf, ca], Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m2, n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m2, n), []))) == True{} : Bool}
        %Equal.sym(U32, Hp.Tg(m2, n), Mc.T.app(), etg) :
          {R.Cells.is_eq([cf, ca], Hp.V.opt(U32.and(Hs.Tbl.mask(_), 1), Hp.Fd(2n, m2, n), Hp.V.opt(U32.and(Hs.Tbl.mask(_), 2), Hp.Fd(3n, m2, n), []))) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(2n, m2, n), cf, efd2) : {R.Cells.is_eq([cf, ca], [_, Hp.Fd(3n, m2, n)]) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(3n, m2, n), ca, efd3) : {R.Cells.is_eq([cf, ca], [cf, _]) == True{} : Bool}
        sp.and_i(U32.is_eq(cf, cf), U32.is_eq(ca, ca) && True{}, sp.u32_eq_refl(cf),
          sp.and_i(U32.is_eq(ca, ca), True{}, sp.u32_eq_refl(ca), {==}))
      +hnz = sp.fresh_nz(x, st, L, hroom)
      +htm : {Hp.V.at(x, st2, n, 0n) == Some{Bk.Term.App{q, tf, ta}} : Maybe<&2, Bk.Term>} =
        %Equal.sym(Nat, U32.to_nat(Lg.St.next(st2)), 2n+f20, ef) : {Hp.V.tm(_, x, m2, n, 0n) == Some{Bk.Term.App{q, tf, ta}} : Maybe<&2, Bk.Term>}
        %Equal.sym(Bool, U32.is_zero(n), False{}, hnz) :
          {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m2, n)), x, m2, n, 0n, Hp.V.quan(Hp.Qn(m2, n)),
            e => Hp.V.tm(1n+f20, x, m2, Hp.Fd(2n, m2, n), e), e => Hp.V.tm(1n+f20, x, m2, Hp.Fd(3n, m2, n), e),
            tg => d1 => d2 => kf => Hp.V.aux(m2, Hp.Fd(3n, m2, n), tg, Hp.V.tm(f20, x, m2, Hp.Fd(2n, m2, Hp.Fd(3n, m2, n)), d1), Hp.V.tm(f20, x, m2, Hp.Fd(3n, m2, Hp.Fd(3n, m2, n)), d2), kf)),
            x, m2, n, 0n) == Some{Bk.Term.App{q, tf, ta}} : Maybe<&2, Bk.Term>}
        %Equal.sym(U32, Hp.Tg(m2, n), Mc.T.app(), etg) :
          {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(_), x, m2, n, 0n, Hp.V.quan(Hp.Qn(m2, n)),
            e => Hp.V.tm(1n+f20, x, m2, Hp.Fd(2n, m2, n), e), e => Hp.V.tm(1n+f20, x, m2, Hp.Fd(3n, m2, n), e),
            tg => d1 => d2 => kf => Hp.V.aux(m2, Hp.Fd(3n, m2, n), tg, Hp.V.tm(f20, x, m2, Hp.Fd(2n, m2, Hp.Fd(3n, m2, n)), d1), Hp.V.tm(f20, x, m2, Hp.Fd(3n, m2, Hp.Fd(3n, m2, n)), d2), kf)),
            x, m2, n, 0n) == Some{Bk.Term.App{q, tf, ta}} : Maybe<&2, Bk.Term>}
        %Equal.sym(U32, Hp.Qn(m2, n), qv, eqv) :
          {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.App{Hp.V.quan(_), a, b}, Hp.V.tm(1n+f20, x, m2, Hp.Fd(2n, m2, n), 0n), Hp.V.tm(1n+f20, x, m2, Hp.Fd(3n, m2, n), 0n)),
            x, m2, n, 0n) == Some{Bk.Term.App{q, tf, ta}} : Maybe<&2, Bk.Term>}
        %Equal.sym(Bk.Quan, Hp.V.quan(qv), q, sp.v_quan_img(q)) :
          {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.App{_, a, b}, Hp.V.tm(1n+f20, x, m2, Hp.Fd(2n, m2, n), 0n), Hp.V.tm(1n+f20, x, m2, Hp.Fd(3n, m2, n), 0n)),
            x, m2, n, 0n) == Some{Bk.Term.App{q, tf, ta}} : Maybe<&2, Bk.Term>}
        %Equal.sym(U32, Hp.Fd(2n, m2, n), cf, efd2) :
          {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.App{q, a, b}, Hp.V.tm(1n+f20, x, m2, _, 0n), Hp.V.tm(1n+f20, x, m2, Hp.Fd(3n, m2, n), 0n)),
            x, m2, n, 0n) == Some{Bk.Term.App{q, tf, ta}} : Maybe<&2, Bk.Term>}
        %Equal.sym(U32, Hp.Fd(3n, m2, n), ca, efd3) :
          {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.App{q, a, b}, Hp.V.tm(1n+f20, x, m2, cf, 0n), Hp.V.tm(1n+f20, x, m2, _, 0n)),
            x, m2, n, 0n) == Some{Bk.Term.App{q, tf, ta}} : Maybe<&2, Bk.Term>}
        %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f20, x, m2, cf, 0n), Some{tf}, hf_tm) :
          {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.App{q, a, b}, _, Hp.V.tm(1n+f20, x, m2, ca, 0n)), x, m2, n, 0n) == Some{Bk.Term.App{q, tf, ta}} : Maybe<&2, Bk.Term>}
        %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f20, x, m2, ca, 0n), Some{ta}, ha_tm) :
          {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.App{q, a, b}, Some{tf}, _), x, m2, n, 0n) == Some{Bk.Term.App{q, tf, ta}} : Maybe<&2, Bk.Term>}
        %Equal.sym(Bool, Hp.V.chk(x, m2, n, 0n, Bk.Term.App{q, tf, ta}), True{}, hchk) :
          {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Bk.Term.App{q, tf, ta}}, None{}) == Some{Bk.Term.App{q, tf, ta}} : Maybe<&2, Bk.Term>}
        {==}
      +hrc : {Hp.V.rc(U32.to_nat(Lg.St.next(st2)), m2, n, 0n) == True{} : Bool} =
        %Equal.sym(Nat, U32.to_nat(Lg.St.next(st2)), 2n+f20, ef) : {Hp.V.rc(_, m2, n, 0n) == True{} : Bool}
        %Equal.sym(U32, Hp.V.mask(m2, n), Hs.Tbl.mask(Hp.Tg(m2, n)), sp.v_mask_not_build(m2, n, efl_b)) :
          {Bool.pick(Bool, U32.is_zero(Hp.Tg(m2, n)), U32.is_zero(Hp.Fv(m2, n)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m2, n)), 0n),
            Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(1n+f20, m2, Hp.Fd(2n, m2, n), Nat.add(0n, Hs.Tbl.bind(Hp.Tg(m2, n), 2n)))) &&
            Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(1n+f20, m2, Hp.Fd(3n, m2, n), Nat.add(0n, Hs.Tbl.bind(Hp.Tg(m2, n), 3n))))) == True{} : Bool}
        %Equal.sym(U32, Hp.Tg(m2, n), Mc.T.app(), etg) :
          {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m2, n)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m2, n)), 0n),
            Hp.V.rc.kid(U32.and(Hs.Tbl.mask(_), 1), Hp.V.rc(1n+f20, m2, Hp.Fd(2n, m2, n), Nat.add(0n, Hs.Tbl.bind(_, 2n)))) &&
            Hp.V.rc.kid(U32.and(Hs.Tbl.mask(_), 2), Hp.V.rc(1n+f20, m2, Hp.Fd(3n, m2, n), Nat.add(0n, Hs.Tbl.bind(_, 3n))))) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(2n, m2, n), cf, efd2) : {Hp.V.rc(1n+f20, m2, _, 0n) && Hp.V.rc(1n+f20, m2, Hp.Fd(3n, m2, n), 0n) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(3n, m2, n), ca, efd3) : {Hp.V.rc(1n+f20, m2, cf, 0n) && Hp.V.rc(1n+f20, m2, _, 0n) == True{} : Bool}
        sp.and_i(Hp.V.rc(1n+f20, m2, cf, 0n), Hp.V.rc(1n+f20, m2, ca, 0n), hf_rc, ha_rc)
      +hheld : {Hp.V.held.at(x, st2, n, 0n, Bk.Term.App{q, tf, ta}) == True{} : Bool} =
        sp.and_i(Hp.V.is(Hp.V.at(x, st2, n, 0n), Bk.Term.App{q, tf, ta}), Hp.V.rc(U32.to_nat(Lg.St.next(st2)), m2, n, 0n),
          (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.at(x, st2, n, 0n), Some{Bk.Term.App{q, tf, ta}}, htm) : {Hp.V.is(_, Bk.Term.App{q, tf, ta}) == True{} : Bool};
            C.term.is_eq_refl(Bk.Term.App{q, tf, ta})), hrc)
      sp.and_i(U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, n, v), n),
        R.Node.ok(x, st2, n, [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}),
        sp.and_i(U32.is_eq(1, 1), Hp.V.counted(Cr.Cir.Cells.set(m, n, v), n), {==}, hcnt),
        sp.and_i(Hp.V.held.at(x, st2, n, 0n, Bk.Term.App{q, tf, ta}), R.Cells.is_eq([cf, ca], Hp.Ptrs(m2, n)), hheld, hptrs))

def sp.node_ok_app(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat, +q: Bk.Quan, +cf: U32, +ca: U32, +tf: Bk.Term, +ta: Bk.Term,
  +hs: {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], rs), fs, chs) == True{} : Bool}) ->
  {U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(Lg.St.cells(st), cf), Hp.Fv(Lg.St.cells(st), ca)), 13n)), 1, cf, ca}), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(Lg.St.cells(st), cf), Hp.Fv(Lg.St.cells(st), ca)), 13n)), 1, cf, ca}), R.Alloc.cell(st)) &&
    R.Node.ok(x, HSt(crg, R.Make.st(st, r, Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(Lg.St.cells(st), cf), Hp.Fv(Lg.St.cells(st), ca)), 13n)), 1, cf, ca})), R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool}:
  +sv = HSt(crg, st)
  +m = Lg.St.cells(st)
  +hv = U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(m, cf), Hp.Fv(m, ca)), 13n))
  +v : Cr.Cir.Cell = Cr.Cir.Cell{hv, 1, cf, ca}
  +hroom = sp.h_room(x, sv, L, Con{Hp.Rt{cf, 0n, tf}, Con{Hp.Rt{ca, 0n, ta}, rs}}, fs, chs, hs)
  +hlen0 = sp.fix_nregs(x, sv, sp.room_fix(x, sv, L, hroom))
  +hlen : {List.length(&2, U32, crg) == Mc.Mach.regs() : Nat} = (%sp.hst_regs(crg, st) : {List.length(&2, U32, _) == Mc.Mach.regs() : Nat}; hlen0)
  +em = sp.hst_make(crg, st, r, v, hlen)
  +eac = sp.alloc_cell_hst(crg, st)
  +sv2 = R.Make.st(sv, Mc.R.n(), v)
  hfa = sp.h_rts_head_in(x, sv, L, cf, tf, Con{Hp.Rt{ca, 0n, ta}, rs}, fs, chs, hs)
  +hs_sw = Hp.h.rts_swap(x, sv, L, [], Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}, rs, fs, chs, hs)
  haa = sp.h_rts_head_in(x, sv, L, ca, ta, Con{Hp.Rt{cf, 0n, tf}, rs}, fs, chs, hs_sw)
  hns = sp.make_next_succ(x, sv, L, Mc.R.n(), v, hroom)
  sp.p_elim({Hp.V.held.at(x, sv, cf, 0n, tf) == True{} : Bool},
    {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), cf), x, sv, L) == True{} : Bool},
    {U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, R.Alloc.cell(st), v), R.Alloc.cell(st)) &&
      R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool},
    hfa, +hf_held => +hf_in =>
    sp.p_elim({Hp.V.held.at(x, sv, ca, 0n, ta) == True{} : Bool},
      {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), ca), x, sv, L) == True{} : Bool},
      {U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, R.Alloc.cell(st), v), R.Alloc.cell(st)) &&
        R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool},
      haa, +ha_held => +ha_in =>
      sp.p_elim({Hp.V.tm(U32.to_nat(Lg.St.next(sv)), x, Lg.St.cells(sv), cf, 0n) == Some{tf} : Maybe<&2, Bk.Term>},
        {Hp.V.rc(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), cf, 0n) == True{} : Bool},
        {U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, R.Alloc.cell(st), v), R.Alloc.cell(st)) &&
          R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool},
        sp.v_held_at_parts(x, sv, cf, tf, hf_held), +hf_tm0 => +hf_rc0 =>
        sp.p_elim({Hp.V.tm(U32.to_nat(Lg.St.next(sv)), x, Lg.St.cells(sv), ca, 0n) == Some{ta} : Maybe<&2, Bk.Term>},
          {Hp.V.rc(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), ca, 0n) == True{} : Bool},
          {U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, R.Alloc.cell(st), v), R.Alloc.cell(st)) &&
            R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool},
          sp.v_held_at_parts(x, sv, ca, ta, ha_held), +ha_tm0 => +ha_rc0 =>
          sp.elim(Nat, f => Pair({U32.to_nat(Lg.St.next(sv2)) == 1n+f : Nat}, N.Le(List.length(&2, U32, sp.S_of(x, L)), f)),
            {U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, R.Alloc.cell(st), v), R.Alloc.cell(st)) &&
              R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool},
            hns, +f => pf =>
            sp.p_elim({U32.to_nat(Lg.St.next(sv2)) == 1n+f : Nat}, N.Le(List.length(&2, U32, sp.S_of(x, L)), f),
              {U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, R.Alloc.cell(st), v), R.Alloc.cell(st)) &&
                R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool},
              pf, +ef => +hle =>
              +hnext_pos = RP.pr.next_pos(x, sv, sp.room_fix(x, sv, L, hroom))
              +hin_f = RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), cf), x, sv, L, cf, hf_in,
                RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), cf, hnext_pos))
              +hin_a = RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), ca), x, sv, L, ca, ha_in,
                RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), ca, hnext_pos))
              +hne_f = RP.pr.in_ne_fresh(x, sv, L, cf, hroom, hin_f)
              +hne_a = RP.pr.in_ne_fresh(x, sv, L, ca, hroom, hin_a)
              sp.p_elim({Hp.V.tm(f, x, Lg.St.cells(sv2), cf, 0n) == Some{tf} : Maybe<&2, Bk.Term>},
                {Hp.V.rc(f, Lg.St.cells(sv2), cf, 0n) == True{} : Bool},
                {U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, R.Alloc.cell(st), v), R.Alloc.cell(st)) &&
                  R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool},
                sp.make_kid_ready(x, sv, L, Mc.R.n(), v, f, cf, tf, hroom, hle, hf_tm0, hf_rc0, hf_in),
                +hf_tm => +hf_rc =>
                sp.p_elim({Hp.V.tm(f, x, Lg.St.cells(sv2), ca, 0n) == Some{ta} : Maybe<&2, Bk.Term>},
                  {Hp.V.rc(f, Lg.St.cells(sv2), ca, 0n) == True{} : Bool},
                  {U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, R.Alloc.cell(st), v), R.Alloc.cell(st)) &&
                    R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool},
                  sp.make_kid_ready(x, sv, L, Mc.R.n(), v, f, ca, ta, hroom, hle, ha_tm0, ha_rc0, ha_in),
                  +ha_tm => +ha_rc =>
                  +ec_sv = sp.hst_cells(crg, st)
                  +hgo0 = sp.node_ok_app_go(f, x, sv, L, Mc.R.n(), q, cf, ca, tf, ta, hroom,
                    (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(sv), m, ec_sv) : {U32.to_nat(Lg.St.next(R.Make.st(sv, Mc.R.n(), Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(_, cf), Hp.Fv(_, ca)), 13n)), 1, cf, ca}))) == 1n+f : Nat}; ef),
                    (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(sv), m, ec_sv) : {Hp.V.tm(f, x, Lg.St.cells(R.Make.st(sv, Mc.R.n(), Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(_, cf), Hp.Fv(_, ca)), 13n)), 1, cf, ca})), cf, 0n) == Some{tf} : Maybe<&2, Bk.Term>}; hf_tm),
                    (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(sv), m, ec_sv) : {Hp.V.rc(f, Lg.St.cells(R.Make.st(sv, Mc.R.n(), Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(_, cf), Hp.Fv(_, ca)), 13n)), 1, cf, ca})), cf, 0n) == True{} : Bool}; hf_rc),
                    (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(sv), m, ec_sv) : {Hp.V.tm(f, x, Lg.St.cells(R.Make.st(sv, Mc.R.n(), Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(_, cf), Hp.Fv(_, ca)), 13n)), 1, cf, ca})), ca, 0n) == Some{ta} : Maybe<&2, Bk.Term>}; ha_tm),
                    (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(sv), m, ec_sv) : {Hp.V.rc(f, Lg.St.cells(R.Make.st(sv, Mc.R.n(), Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(_, cf), Hp.Fv(_, ca)), 13n)), 1, cf, ca})), ca, 0n) == True{} : Bool}; ha_rc),
                    hne_f, hne_a)
                  +hgo1 : {U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, R.Alloc.cell(sv), v), R.Alloc.cell(sv)) &&
                      R.Node.ok(x, sv2, R.Alloc.cell(sv), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool} =
                    (%ec_sv : {U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(_, R.Alloc.cell(sv), Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(_, cf), Hp.Fv(_, ca)), 13n)), 1, cf, ca}), R.Alloc.cell(sv)) &&
                      R.Node.ok(x, R.Make.st(sv, Mc.R.n(), Cr.Cir.Cell{U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(_, cf), Hp.Fv(_, ca)), 13n)), 1, cf, ca}), R.Alloc.cell(sv), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool}; hgo0)
                  +hgo2 : {U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, R.Alloc.cell(st), v), R.Alloc.cell(st)) &&
                      R.Node.ok(x, sv2, R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool} =
                    (%eac : {U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, _, v), _) && R.Node.ok(x, sv2, _, [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool}; hgo1)
                  +hc1 = sp.and_l(U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, R.Alloc.cell(st), v), R.Alloc.cell(st)),
                    R.Node.ok(x, sv2, R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}), hgo2)
                  +hno0 = sp.and_r(U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, R.Alloc.cell(st), v), R.Alloc.cell(st)),
                    R.Node.ok(x, sv2, R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}), hgo2)
                  +hno1 : {R.Node.ok(x, Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n())), R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool} =
                    (%Equal.sym(Bool, R.Node.ok(x, Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n())), R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}),
                      R.Node.ok(x, sv2, R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}),
                      sp.node_ok_set(x, sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n()), R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta})) : {_ == True{} : Bool}; hno0)
                  +hno2 : {R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool} =
                    (%Equal.sym(Cr.Cir.State, HSt(crg, R.Make.st(st, r, v)), Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n())), em) :
                      {R.Node.ok(x, _, R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}) == True{} : Bool}; hno1)
                  sp.and_i(U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, R.Alloc.cell(st), v), R.Alloc.cell(st)),
                    R.Node.ok(x, HSt(crg, R.Make.st(st, r, v)), R.Alloc.cell(st), [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}), hc1, hno2)))))))))

def sp.app_hd_not_static(+q: Bk.Quan, +m: Cr.Cir.Cells, +cf: U32, +ca: U32) ->
  {U32.is_ne(U32.and(U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(m, cf), Hp.Fv(m, ca)), 13n)), Mc.F.static()), 0) == False{} : Bool}:
  +qv = Mc.Img.quan(q)
  +fv = U32.max(Hp.Fv(m, cf), Hp.Fv(m, ca))
  +hv = U32.or(U32.or(Mc.T.app(), U32.shln(qv, 6n)), U32.shln(fv, 13n))
  +ehv : {hv == Mc.Img.header(Mc.T.app(), qv, 0, fv) : U32} =
    Equal.cong(U32, U32, z => U32.or(z, U32.shln(fv, 13n)), U32.or(Mc.T.app(), U32.shln(qv, 6n)), U32.or(U32.or(Mc.T.app(), U32.shln(qv, 6n)), 0),
      Equal.sym(U32, U32.or(U32.or(Mc.T.app(), U32.shln(qv, 6n)), 0), U32.or(Mc.T.app(), U32.shln(qv, 6n)), Hs.mask.or_zero(U32.or(Mc.T.app(), U32.shln(qv, 6n)))))
  +hfv_le = sp.u32_max_le(Hp.Fv(m, cf), Hp.Fv(m, ca), 524287, sp.fv_le_max(Hp.Fd(0n, m, cf)), sp.fv_le_max(Hp.Fd(0n, m, ca)))
  +hfits : {Hs.Hd.fits(Mc.T.app(), qv, 0, fv) == True{} : Bool} =
    sp.and_i(U32.is_lt(Mc.T.app(), 64) && U32.is_lt(qv, 4) && U32.is_eq(U32.and(0, 4294959359), 0), U32.is_lt(fv, 524288),
      sp.and_i(U32.is_lt(Mc.T.app(), 64) && U32.is_lt(qv, 4), U32.is_eq(U32.and(0, 4294959359), 0),
        sp.and_i(U32.is_lt(Mc.T.app(), 64), U32.is_lt(qv, 4), {==}, sp.quan_lt4(q)), {==}),
      sp.fv_lt_524288(fv, hfv_le))
  Equal.trans(Bool, Hs.Hd.has(hv, Mc.F.static()), Hs.Hd.has(Mc.Img.header(Mc.T.app(), qv, 0, fv), Mc.F.static()), False{},
    Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.static()), hv, Mc.Img.header(Mc.T.app(), qv, 0, fv), ehv),
    Hs.hd.has_of(Mc.T.app(), qv, 0, fv, Mc.F.static(), hfits, {==}))

def sp.make_app.fn(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +dst: Nat, +rarg: Nat, +q: Bk.Quan, +cf: U32, +ca: U32, +tf: Bk.Term, +ta: Bk.Term,
  +hs: {FHeap(x, crg, st, L, List.append(&2, Hp.Rt, [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], rs), fs, chs) == True{} : Bool},
  +hdst: {Lg.Reg(st, dst) == Some{cf} : Maybe<&2, U32>},
  +harg: {Lg.Reg(st, rarg) == Some{ca} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{},
    Mc.M.make(dst, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n))),
      Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(rarg))), Mc.M.c(13))), Mc.M.g(dst), Mc.M.g(rarg)),
    st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    st2 => {AllocPost(x, crg, st, st2, L, Con{R.Alloc.cell(st), L}, Con{Hp.Rt{R.Alloc.cell(st), 0n, Bk.Term.App{q, tf, ta}}, rs}, fs, chs, [dst], 1n+List.length(&2, U32, L)) == True{} : Bool} &
      {Lg.Reg(st2, dst) == Some{R.Alloc.cell(st)} : Maybe<&2, U32>}, Lg.No):
  +sv = HSt(crg, st)
  +hroom = sp.h_room(x, sv, L, Con{Hp.Rt{cf, 0n, tf}, Con{Hp.Rt{ca, 0n, ta}, rs}}, fs, chs, hs)
  +hnext_pos = RP.pr.next_pos(x, sv, sp.room_fix(x, sv, L, hroom))
  hfa = sp.h_rts_head_in(x, sv, L, cf, tf, Con{Hp.Rt{ca, 0n, ta}, rs}, fs, chs, hs)
  haa = sp.h_rts_head_in(x, sv, L, ca, ta, Con{Hp.Rt{cf, 0n, tf}, rs}, fs, chs, Hp.h.rts_swap(x, sv, L, [], Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}, rs, fs, chs, hs))
  +m = Lg.St.cells(st)
  +hv = U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(m, cf), Hp.Fv(m, ca)), 13n))
  +v : Cr.Cir.Cell = Cr.Cir.Cell{hv, 1, cf, ca}
  sp.p_elim({Hp.V.held.at(x, sv, cf, 0n, tf) == True{} : Bool},
    {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), cf), x, sv, L) == True{} : Bool},
    Lg.Tot.go(funcs, True{},
      Mc.M.make(dst, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n))),
        Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(rarg))), Mc.M.c(13))), Mc.M.g(dst), Mc.M.g(rarg)),
      st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
      st2 => {AllocPost(x, crg, st, st2, L, Con{R.Alloc.cell(st), L}, Con{Hp.Rt{R.Alloc.cell(st), 0n, Bk.Term.App{q, tf, ta}}, rs}, fs, chs, [dst], 1n+List.length(&2, U32, L)) == True{} : Bool} &
        {Lg.Reg(st2, dst) == Some{R.Alloc.cell(st)} : Maybe<&2, U32>}, Lg.No),
    hfa, +_ => +hf_in =>
    sp.p_elim({Hp.V.held.at(x, sv, ca, 0n, ta) == True{} : Bool},
      {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), ca), x, sv, L) == True{} : Bool},
      Lg.Tot.go(funcs, True{},
        Mc.M.make(dst, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n))),
          Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(rarg))), Mc.M.c(13))), Mc.M.g(dst), Mc.M.g(rarg)),
        st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
        st2 => {AllocPost(x, crg, st, st2, L, Con{R.Alloc.cell(st), L}, Con{Hp.Rt{R.Alloc.cell(st), 0n, Bk.Term.App{q, tf, ta}}, rs}, fs, chs, [dst], 1n+List.length(&2, U32, L)) == True{} : Bool} &
          {Lg.Reg(st2, dst) == Some{R.Alloc.cell(st)} : Maybe<&2, U32>}, Lg.No),
      haa, +_ => +ha_in =>
      +hicf_sv = RP.pr.in_is_cell(x, sv, L, cf, hroom, RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), cf), x, sv, L, cf, hf_in,
        RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), cf, hnext_pos)))
      +hica_sv = RP.pr.in_is_cell(x, sv, L, ca, hroom, RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), ca), x, sv, L, ca, ha_in,
        RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), ca, hnext_pos)))
      +hicf : {Lg.St.is_cell(st, cf) == True{} : Bool} = (%sp.hst_is_cell(crg, st, cf) : {_ == True{} : Bool}; hicf_sv)
      +hica : {Lg.St.is_cell(st, ca) == True{} : Bool} = (%sp.hst_is_cell(crg, st, ca) : {_ == True{} : Bool}; hica_sv)
      +ehd = sp.eval_app_hd(st, dst, rarg, cf, ca, Mc.Img.quan(q), hdst, harg, hicf, hica)
      +egf : {Cr.Cir.eval.in(True{}, Mc.M.g(dst), st) == Some{cf} : Maybe<&2, U32>} = sp.eval_get(st, dst, cf, hdst)
      +ega : {Cr.Cir.eval.in(True{}, Mc.M.g(rarg), st) == Some{ca} : Maybe<&2, U32>} = sp.eval_get(st, rarg, ca, harg)
      +hno = sp.node_ok_app(x, crg, st, L, rs, fs, chs, dst, q, cf, ca, tf, ta, hs)
      Lg.tot.wk.go(funcs, True{},
        Mc.M.make(dst, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n))),
          Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(rarg))), Mc.M.c(13))), Mc.M.g(dst), Mc.M.g(rarg)),
        st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
        st2 => {st2 == R.Make.st(st, dst, v) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool},
        st2 => {AllocPost(x, crg, st, st2, L, Con{R.Alloc.cell(st), L}, Con{Hp.Rt{R.Alloc.cell(st), 0n, Bk.Term.App{q, tf, ta}}, rs}, fs, chs, [dst], 1n+List.length(&2, U32, L)) == True{} : Bool} &
          {Lg.Reg(st2, dst) == Some{R.Alloc.cell(st)} : Maybe<&2, U32>},
        Lg.No, Lg.No, sp.nat_le_refl(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L))),
        +st2 => p => sp.pair_elim({st2 == R.Make.st(st, dst, v) : Cr.Cir.State}, {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool},
          {AllocPost(x, crg, st, st2, L, Con{R.Alloc.cell(st), L}, Con{Hp.Rt{R.Alloc.cell(st), 0n, Bk.Term.App{q, tf, ta}}, rs}, fs, chs, [dst], 1n+List.length(&2, U32, L)) == True{} : Bool} &
            {Lg.Reg(st2, dst) == Some{R.Alloc.cell(st)} : Maybe<&2, U32>},
          p, +es => +hn =>
            +hn2 : {U32.is_le(Lg.St.next(R.Make.st(st, dst, v)), 268435456) == True{} : Bool} =
              (%es : {U32.is_le(Lg.St.next(_), 268435456) == True{} : Bool}; hn)
            +hap = sp.alloc_post_make(x, crg, st, L, rs, fs, chs, dst, v, [Hp.Rt{cf, 0n, tf}, Hp.Rt{ca, 0n, ta}], Bk.Term.App{q, tf, ta}, hs, hn2,
              sp.app_hd_not_static(q, m, cf, ca), hno)
            +ereg = RP.pr.make_reg_self(st, dst, v, hr)
            (%Equal.sym(Cr.Cir.State, st2, R.Make.st(st, dst, v), es) :
              {AllocPost(x, crg, st, _, L, Con{R.Alloc.cell(st), L}, Con{Hp.Rt{R.Alloc.cell(st), 0n, Bk.Term.App{q, tf, ta}}, rs}, fs, chs, [dst], 1n+List.length(&2, U32, L)) == True{} : Bool} &
                {Lg.Reg(_, dst) == Some{R.Alloc.cell(st)} : Maybe<&2, U32>};
              (hap, ereg))),
        +s => +a => h => h,
        tot.make.fn(funcs, x, crg, st, L, dst,
          Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n))),
            Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(rarg))), Mc.M.c(13))),
          Mc.M.g(dst), Mc.M.g(rarg), hv, cf, ca, hroom, hr, ehd, egf, ega))))
