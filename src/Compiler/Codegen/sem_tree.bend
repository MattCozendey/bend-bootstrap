# compiler: semantic simulation of Codegen case trees, loops, and dispatch
# ========================================================================
#
# Proves:
#   1. Unified Exec combinators (Bound.any{} & Bound.fin{n, s, cap}):
#      nop, set, seq, if, when, seq_if, switch, safe/tot while, and call.
#   2. Eval / Eval.walk / Eval.call / Eval.peak / Steps0B / Steps1B / TermBound /
#      Eval.stuck meta-theory and spine evaluation-context lemmas.
#   3. Cg.wrap_body simulation (self-tail-recursion while loop) -> SS.FuncOk.
#   4. Cg.make_dispatch simulation -> SS.DispatchSpec & SS.DispatchOk.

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
import ../Machine/logic/impl.bend as LgP
import ../Machine/header/spec.bend as Hs
import ../Machine/canon/spec.bend as C
import ../Machine/canon/impl.bend as CP
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./spec.bend as CS
import ./sem_spec.bend as SS
import ./sem_vm.bend as VM
import ../Machine/image/impl.bend as IP
import ./sem_expr.bend as SE

# =============================================================================
# Section 0: Small Nat / Bool / U32 / List / State / CgH Utilities
# =============================================================================

def st.nat_le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      st.nat_le_refl(p)

def st.nat_le_0(b: Nat) -> {Nat.is_le(0n, b) == True{} : Bool}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def st.nat_le_trans(a: Nat, +b: Nat, +c: Nat,
  +h1: {Nat.is_le(a, b) == True{} : Bool}, +h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ _:
      st.nat_le_0(c)
    case 1n+ap 0n _:
      K.bool.ff({Nat.is_le(1n+ap, c) == True{} : Bool}, h1)
    case 1n+_ 1n+_ 0n:
      K.bool.ff({False{} == True{} : Bool}, h2)
    case 1n+ap 1n+bp 1n+cp:
      st.nat_le_trans(ap, bp, cp, h1, h2)

def st.nat_le_add_r(a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      st.nat_le_0(b)
    case 1n+p:
      st.nat_le_add_r(p, b)

def st.nat_le_succ_r(a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+ap 0n:
      K.bool.ff({Nat.is_le(1n+ap, 1n) == True{} : Bool}, h)
    case 1n+ap 1n+bp:
      st.nat_le_succ_r(ap, bp, h)

def st.nat_le_add_l(+a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      st.nat_le_refl(b)
    case 1n+p:
      st.nat_le_succ_r(b, Nat.add(p, b), st.nat_le_add_l(p, b))

def st.nat_sub_add(+a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+ap 0n:
      K.bool.ff({1n+Nat.add(ap, 0n) == 0n : Nat}, h)
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(ap, Nat.sub(bp, ap)), bp, st.nat_sub_add(ap, bp, h))

def st.nat_sub_zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def st.nat_add_zero(+a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 0n), p, st.nat_add_zero(p))

def st.nat_max_le_l(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n bp:
      st.nat_le_0(bp)
    case 1n+ap 0n:
      st.nat_le_refl(ap)
    case 1n+ap 1n+bp:
      st.nat_max_le_l(ap, bp)

def st.nat_max_le_r(a: Nat, b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n bp:
      st.nat_le_refl(bp)
    case 1n+_ 0n:
      {==}
    case 1n+ap 1n+bp:
      st.nat_max_le_r(ap, bp)

def st.nat_max_lub(a: Nat, b: Nat, +c: Nat,
  +ha: {Nat.is_le(a, c) == True{} : Bool}, +hb: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(Nat.max(a, b), c) == True{} : Bool}:
  match a b c:
    case 0n _ _:
      hb
    case 1n+_ 0n _:
      ha
    case 1n+_ 1n+_ 0n:
      K.bool.ff({False{} == True{} : Bool}, ha)
    case 1n+ap 1n+bp 1n+cp:
      st.nat_max_lub(ap, bp, cp, ha, hb)

def st.u32_eq_ok(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{wa} U32{wb}:
      Equal.cong(Word(32n), U32, z => U32{z}, wa, wb, CP.canon.word.cmp.ok(32n, wa, wb, h))

def st.u32_eq_refl(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{wa}:
      CP.canon.word.cmp.refl(32n, wa)

def st.u32_eq_sym(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {U32.is_eq(b, a) == True{} : Bool}:
  %st.u32_eq_ok(a, b, h) : {U32.is_eq(_, a) == True{} : Bool}
  st.u32_eq_refl(a)

def st.u32_eq_trans(+a: U32, +b: U32, +c: U32,
  +h1: {U32.is_eq(a, b) == True{} : Bool}, +h2: {U32.is_eq(b, c) == True{} : Bool}) ->
  {U32.is_eq(a, c) == True{} : Bool}:
  %Equal.sym(U32, a, b, st.u32_eq_ok(a, b, h1)) : {U32.is_eq(_, c) == True{} : Bool}
  h2

def st.name_eq_trans(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +c: List<&2, Word(8n)>,
  +h1: {Sd.Name.is_eq(a, b) == True{} : Bool}, +h2: {Sd.Name.is_eq(b, c) == True{} : Bool}) ->
  {Sd.Name.is_eq(a, c) == True{} : Bool}:
  %Equal.sym(List<&2, Word(8n)>, a, b, CP.canon.name.is_eq.ok(a, b, h1)) : {Sd.Name.is_eq(_, c) == True{} : Bool}
  h2

def st.list_len_app(-A: Data, +xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.append(&2, A, rest, ys)),
        Nat.add(List.length(&2, A, rest), List.length(&2, A, ys)), st.list_len_app(A, rest, ys))

def st.list_len_rep(-A: Data, +n: Nat, +v: A) -> {List.length(&2, A, List.replicate(A, n, v)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.replicate(A, p, v)), p, st.list_len_rep(A, p, v))

def st.regs_get_lt(rs: List<&2, U32>, i: Nat, +h: {Nat.is_lt(i, List.length(&2, U32, rs)) == True{} : Bool}) ->
  {List.get(&2, U32, rs, i) == Some{Maybe.default(&2, U32, List.get(&2, U32, rs, i), 0)} : Maybe<&2, U32>}:
  match rs i:
    case Nil{} 0n:
      K.bool.ff({None{} == Some{0} : Maybe<&2, U32>}, h)
    case Nil{} 1n+_:
      K.bool.ff({None{} == Some{0} : Maybe<&2, U32>}, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      st.regs_get_lt(rest, p, h)

def st.reg_some(st: Cr.Cir.State, +r: Nat, +h: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.Reg(st, r) == Some{Lg.St.reg(st, r)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{regs, _, _, _, _, _, _, _, _, _, _}:
      st.regs_get_lt(regs, r, h)

def st.regs_set_len(+rs: List<&2, U32>, +i: Nat, +v: U32) ->
  {List.length(&2, U32, List.set(&2, U32, rs, i, v)) == List.length(&2, U32, rs) : Nat}:
  match rs i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.set(&2, U32, rest, p, v)),
        List.length(&2, U32, rest), st.regs_set_len(rest, p, v))

def st.regs_set_hit(rs: List<&2, U32>, i: Nat, +v: U32,
  +h: {Nat.is_lt(i, List.length(&2, U32, rs)) == True{} : Bool}) ->
  {List.get(&2, U32, List.set(&2, U32, rs, i, v), i) == Some{v} : Maybe<&2, U32>}:
  match rs i:
    case Nil{} 0n:
      K.bool.ff({None{} == Some{v} : Maybe<&2, U32>}, h)
    case Nil{} 1n+_:
      K.bool.ff({None{} == Some{v} : Maybe<&2, U32>}, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      st.regs_set_hit(rest, p, v, h)

def st.regs_set_miss(rs: List<&2, U32>, i: Nat, j: Nat, +v: U32,
  +hne: {Nat.is_eq(i, j) == False{} : Bool}) ->
  {List.get(&2, U32, List.set(&2, U32, rs, i, v), j) == List.get(&2, U32, rs, j) : Maybe<&2, U32>}:
  match rs i j:
    case Nil{} _ _:
      {==}
    case Con{h0, _} 0n 0n:
      K.bool.tf({Some{v} == Some{h0} : Maybe<&2, U32>}, hne)
    case Con{_, _} 0n 1n+_:
      {==}
    case Con{_, _} 1n+_ 0n:
      {==}
    case Con{_, rest} 1n+ip 1n+jp:
      st.regs_set_miss(rest, ip, jp, v, hne)

def st.st_set_reg_hit(+st: Cr.Cir.State, +i: Nat, +v: U32,
  +h: {Nat.is_lt(i, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.St.reg(Lg.St.set(st, i, v), i) == v : U32}:
  match st:
    case Cr.Cir.State{regs, _, _, _, _, _, _, _, _, _, _}:
      Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0),
        List.get(&2, U32, List.set(&2, U32, regs, i, v), i), Some{v}, st.regs_set_hit(regs, i, v, h))

def st.st_set_reg_miss(+st: Cr.Cir.State, +i: Nat, +j: Nat, +v: U32,
  +hne: {Nat.is_eq(i, j) == False{} : Bool}) ->
  {Lg.St.reg(Lg.St.set(st, i, v), j) == Lg.St.reg(st, j) : U32}:
  match st:
    case Cr.Cir.State{regs, _, _, _, _, _, _, _, _, _, _}:
      Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0),
        List.get(&2, U32, List.set(&2, U32, regs, i, v), j), List.get(&2, U32, regs, j),
        st.regs_set_miss(regs, i, j, v, hne))

def st.regs_kept_len(+rs1: List<&2, U32>, +rs2: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat,
  +h: {Lg.Regs.kept(rs1, rs2, ws, i) == True{} : Bool}) ->
  {List.length(&2, U32, rs2) == List.length(&2, U32, rs1) : Nat}:
  match rs1 rs2:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, t2}:
      K.bool.ff({1n+List.length(&2, U32, t2) == 0n : Nat}, h)
    case Con{_, t1} Nil{}:
      K.bool.ff({0n == 1n+List.length(&2, U32, t1) : Nat}, h)
    case Con{h1, t1} Con{h2, t2}:
      +hr = K.bool.and_r(K.Has(ws, i) || U32.is_eq(h1, h2), Lg.Regs.kept(t1, t2, ws, 1n+i), h)
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, t2), List.length(&2, U32, t1),
        st.regs_kept_len(t1, t2, ws, 1n+i, hr))

def st.frame_nregs(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>, +no_em: Bool,
  h: LgP.lg.Frame(st1, st2, ws, no_em)) -> {Lg.St.nregs(st2) == Lg.St.nregs(st1) : Nat}:
  match h:
    case Tuple{+hk, _}:
      +kr = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n), U32.is_le(Lg.St.next(st1), Lg.St.next(st2)), hk)
      st.regs_kept_len(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n, kr)

def st.with_regs(st: Cr.Cir.State, regs2: List<&2, U32>) -> Cr.Cir.State:
  match st:
    case Cr.Cir.State{_, cells, free, next, first, image, pages, limit, input, out, outn}:
      Cr.Cir.State{regs2, cells, free, next, first, image, pages, limit, input, out, outn}

def st.fix_with_regs(+x: Hp.Cx, +meta: Mc.Img.Trie, +n1: Nat, +n2: Nat, st: Cr.Cir.State,
  +regs2: List<&2, U32>, +hn2: {Nat.is_le(n2, List.length(&2, U32, regs2)) == True{} : Bool},
  +hf: {SS.Fix(x, meta, n1, st) == True{} : Bool}) ->
  {SS.Fix(x, meta, n2, st.with_regs(st, regs2)) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +p1 = SS.ImgOK(x, meta, cells) && U32.is_eq(Hp.Cx.im(x), image) && U32.is_eq(Hp.Cx.fi(x), first) &&
            U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), next) && U32.is_le(next, 268435456)
      +q1 = U32.is_zero(outn)
      +q2 = Hp.V.no_out(out)
      +q3 = U32.is_zero(free) || Cr.Cir.is_cell(free, image, first, next)
      +ha = K.bool.and_l(p1 && Nat.is_le(n1, List.length(&2, U32, regs)) && q1 && q2, q3, hf)
      +hq3 = K.bool.and_r(p1 && Nat.is_le(n1, List.length(&2, U32, regs)) && q1 && q2, q3, hf)
      +hb = K.bool.and_l(p1 && Nat.is_le(n1, List.length(&2, U32, regs)) && q1, q2, ha)
      +hq2 = K.bool.and_r(p1 && Nat.is_le(n1, List.length(&2, U32, regs)) && q1, q2, ha)
      +hc = K.bool.and_l(p1 && Nat.is_le(n1, List.length(&2, U32, regs)), q1, hb)
      +hq1 = K.bool.and_r(p1 && Nat.is_le(n1, List.length(&2, U32, regs)), q1, hb)
      +hp1 = K.bool.and_l(p1, Nat.is_le(n1, List.length(&2, U32, regs)), hc)
      K.bool.and_i(p1 && Nat.is_le(n2, List.length(&2, U32, regs2)) && q1 && q2, q3,
        K.bool.and_i(p1 && Nat.is_le(n2, List.length(&2, U32, regs2)) && q1, q2,
          K.bool.and_i(p1 && Nat.is_le(n2, List.length(&2, U32, regs2)), q1,
            K.bool.and_i(p1, Nat.is_le(n2, List.length(&2, U32, regs2)), hp1, hn2), hq1), hq2), hq3)

def st.all_own_eq(cs: List<&2, U32>, +x: Hp.Cx, +s1: Cr.Cir.State, +s2: Cr.Cir.State,
  +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32}) ->
  {Hp.V.all.own(cs, x, s2) == Hp.V.all.own(cs, x, s1) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      %Equal.sym(U32, Lg.St.next(s2), Lg.St.next(s1), en) :
        {((U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, _)) && Hp.V.all.own(rest, x, s2)) ==
         ((U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, Lg.St.next(s1))) && Hp.V.all.own(rest, x, s1)) : Bool}
      Equal.cong(Bool, Bool, z => (U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, Lg.St.next(s1))) && z,
        Hp.V.all.own(rest, x, s2), Hp.V.all.own(rest, x, s1), st.all_own_eq(rest, x, s1, s2, en))

def st.part_of_eq(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +L: List<&2, U32>,
  +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32}) ->
  {Hp.Part.of(r, x, s2, L) == Hp.Part.of(r, x, s1, L) : Bool}:
  match r:
    case None{}:
      {==}
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      %Equal.sym(U32, Lg.St.next(s2), Lg.St.next(s1), en) :
        {(Hp.V.nodup(all) && Hp.V.all.own(all, x, s2) &&
          Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(_), U32.to_nat(Hp.Cx.fi(x))))) ==
         (Hp.V.nodup(all) && Hp.V.all.own(all, x, s1) &&
          Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(s1)), U32.to_nat(Hp.Cx.fi(x))))) : Bool}
      Equal.cong(Bool, Bool,
        z => Hp.V.nodup(all) && z && Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(s1)), U32.to_nat(Hp.Cx.fi(x)))),
        Hp.V.all.own(all, x, s2), Hp.V.all.own(all, x, s1), st.all_own_eq(all, x, s1, s2, en))

def st.all_in_eq(ps: List<&2, U32>, +x: Hp.Cx, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +L: List<&2, U32>,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}) ->
  {Hp.V.all.in(ps, x, s2, L) == Hp.V.all.in(ps, x, s1, L) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, rest}:
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), ec) :
        {((K.Mem(L, p) || Hp.V.img(x, _, p)) && Hp.V.all.in(rest, x, s2, L)) ==
         ((K.Mem(L, p) || Hp.V.img(x, Lg.St.cells(s1), p)) && Hp.V.all.in(rest, x, s1, L)) : Bool}
      Equal.cong(Bool, Bool, z => (K.Mem(L, p) || Hp.V.img(x, Lg.St.cells(s1), p)) && z,
        Hp.V.all.in(rest, x, s2, L), Hp.V.all.in(rest, x, s1, L), st.all_in_eq(rest, x, s1, s2, L, ec))

def st.clo_eq(cs: List<&2, U32>, +x: Hp.Cx, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +L: List<&2, U32>,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}) ->
  {Hp.Clo.go(cs, x, s2, L) == Hp.Clo.go(cs, x, s1, L) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), ec) :
        {(Hp.V.all.in(Hp.Ptrs(_, c), x, s2, L) && Hp.Clo.go(rest, x, s2, L)) ==
         (Hp.V.all.in(Hp.Ptrs(Lg.St.cells(s1), c), x, s1, L) && Hp.Clo.go(rest, x, s1, L)) : Bool}
      %Equal.sym(Bool, Hp.V.all.in(Hp.Ptrs(Lg.St.cells(s1), c), x, s2, L), Hp.V.all.in(Hp.Ptrs(Lg.St.cells(s1), c), x, s1, L),
        st.all_in_eq(Hp.Ptrs(Lg.St.cells(s1), c), x, s1, s2, L, ec)) :
        {(_ && Hp.Clo.go(rest, x, s2, L)) ==
         (Hp.V.all.in(Hp.Ptrs(Lg.St.cells(s1), c), x, s1, L) && Hp.Clo.go(rest, x, s1, L)) : Bool}
      Equal.cong(Bool, Bool, z => Hp.V.all.in(Hp.Ptrs(Lg.St.cells(s1), c), x, s1, L) && z,
        Hp.Clo.go(rest, x, s2, L), Hp.Clo.go(rest, x, s1, L), st.clo_eq(rest, x, s1, s2, L, ec))

def st.held_at_eq(+x: Hp.Cx, +meta: Mc.Img.Trie, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32}) ->
  {SS.V.held.at(x, meta, s2, c, d, t) == SS.V.held.at(x, meta, s1, c, d, t) : Bool}:
  %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), ec) :
    {(Hp.V.is(SS.V.tm(U32.to_nat(Lg.St.next(s2)), x, meta, _, c, d), t) && Hp.V.rc(U32.to_nat(Lg.St.next(s2)), _, c, d)) ==
     SS.V.held.at(x, meta, s1, c, d, t) : Bool}
  %Equal.sym(U32, Lg.St.next(s2), Lg.St.next(s1), en) :
    {(Hp.V.is(SS.V.tm(U32.to_nat(_), x, meta, Lg.St.cells(s1), c, d), t) && Hp.V.rc(U32.to_nat(_), Lg.St.cells(s1), c, d)) ==
     SS.V.held.at(x, meta, s1, c, d, t) : Bool}
  {==}

def st.rts_eq(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, +s1: Cr.Cir.State, +s2: Cr.Cir.State,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32},
  +eim: {Lg.St.image(s2) == Lg.St.image(s1) : U32}, +efi: {Lg.St.first(s2) == Lg.St.first(s1) : U32}) ->
  {SS.Rts(rs, x, meta, s2) == SS.Rts(rs, x, meta, s1) : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, rest}:
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), ec) :
        {(((U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, Lg.St.next(s2))) || Hp.V.img(x, _, c)) &&
          Cr.Cir.is_cell(c, Lg.St.image(s2), Lg.St.first(s2), Lg.St.next(s2)) &&
          SS.V.held.at(x, meta, s2, c, d, t) && SS.Rts(rest, x, meta, s2)) ==
         SS.Rts(Con{Hp.Rt{c, d, t}, rest}, x, meta, s1) : Bool}
      %Equal.sym(U32, Lg.St.next(s2), Lg.St.next(s1), en) :
        {(((U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, _)) || Hp.V.img(x, Lg.St.cells(s1), c)) &&
          Cr.Cir.is_cell(c, Lg.St.image(s2), Lg.St.first(s2), _) &&
          SS.V.held.at(x, meta, s2, c, d, t) && SS.Rts(rest, x, meta, s2)) ==
         SS.Rts(Con{Hp.Rt{c, d, t}, rest}, x, meta, s1) : Bool}
      %Equal.sym(U32, Lg.St.image(s2), Lg.St.image(s1), eim) :
        {(((U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, Lg.St.next(s1))) || Hp.V.img(x, Lg.St.cells(s1), c)) &&
          Cr.Cir.is_cell(c, _, Lg.St.first(s2), Lg.St.next(s1)) &&
          SS.V.held.at(x, meta, s2, c, d, t) && SS.Rts(rest, x, meta, s2)) ==
         SS.Rts(Con{Hp.Rt{c, d, t}, rest}, x, meta, s1) : Bool}
      %Equal.sym(U32, Lg.St.first(s2), Lg.St.first(s1), efi) :
        {(((U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, Lg.St.next(s1))) || Hp.V.img(x, Lg.St.cells(s1), c)) &&
          Cr.Cir.is_cell(c, Lg.St.image(s1), _, Lg.St.next(s1)) &&
          SS.V.held.at(x, meta, s2, c, d, t) && SS.Rts(rest, x, meta, s2)) ==
         SS.Rts(Con{Hp.Rt{c, d, t}, rest}, x, meta, s1) : Bool}
      %Equal.sym(Bool, SS.V.held.at(x, meta, s2, c, d, t), SS.V.held.at(x, meta, s1, c, d, t),
        st.held_at_eq(x, meta, s1, s2, c, d, t, ec, en)) :
        {(((U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, Lg.St.next(s1))) || Hp.V.img(x, Lg.St.cells(s1), c)) &&
          Cr.Cir.is_cell(c, Lg.St.image(s1), Lg.St.first(s1), Lg.St.next(s1)) &&
          _ && SS.Rts(rest, x, meta, s2)) ==
         SS.Rts(Con{Hp.Rt{c, d, t}, rest}, x, meta, s1) : Bool}
      Equal.cong(Bool, Bool,
        z => (Hp.V.own(x, s1, c) || Hp.V.img(x, Lg.St.cells(s1), c)) &&
             Cr.Cir.is_cell(c, Lg.St.image(s1), Lg.St.first(s1), Lg.St.next(s1)) &&
             SS.V.held.at(x, meta, s1, c, d, t) && z,
        SS.Rts(rest, x, meta, s2), SS.Rts(rest, x, meta, s1), st.rts_eq(rest, x, meta, s1, s2, ec, en, eim, efi))

def st.frame_b_eq(k: A.FK, +x: Hp.Cx, +meta: Mc.Img.Trie, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +c: U32, +b: Bk.Term,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32}) ->
  {SS.V.frame.b(k, x, meta, s2, c, b) == SS.V.frame.b(k, x, meta, s1, c, b) : Bool}:
  match k:
    case A.FK.rwt{}:
      st.held_at_eq(x, meta, s1, s2, c, 0n, b, ec, en)
    case A.FK.arg{}:
      {==}
    case A.FK.val{}:
      {==}
    case A.FK.fun{}:
      {==}
    case A.FK.let{}:
      {==}
    case A.FK.tupb{}:
      {==}
    case A.FK.tupa{}:
      {==}
    case A.FK.minb{}:
      {==}
    case A.FK.mina{}:
      {==}

def st.frame_eq(+x: Hp.Cx, +meta: Mc.Img.Trie, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +c: U32, fr: A.AF,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32}) ->
  {SS.V.frame(x, meta, s2, c, fr) == SS.V.frame(x, meta, s1, c, fr) : Bool}:
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      +m1 = Lg.St.cells(s1)
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), m1, ec) :
        {(Bool.not(Hp.Fl(_, c, Mc.F.static())) && U32.is_eq(Hp.Tg(_, c), A.FK.tag(kind)) &&
          U32.is_eq(Hp.Qn(_, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(_, c, Mc.F.known()), k) &&
          SS.V.held.at(x, meta, s2, Hp.Fd(2n, _, c), Hp.V.FK.depth(kind), a) &&
          SS.V.frame.b(kind, x, meta, s2, Hp.Fd(3n, _, c), b)) ==
         SS.V.frame(x, meta, s1, c, A.AF{kind, q, k, a, b}) : Bool}
      %Equal.sym(Bool, SS.V.held.at(x, meta, s2, Hp.Fd(2n, m1, c), Hp.V.FK.depth(kind), a),
        SS.V.held.at(x, meta, s1, Hp.Fd(2n, m1, c), Hp.V.FK.depth(kind), a),
        st.held_at_eq(x, meta, s1, s2, Hp.Fd(2n, m1, c), Hp.V.FK.depth(kind), a, ec, en)) :
        {(Bool.not(Hp.Fl(m1, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m1, c), A.FK.tag(kind)) &&
          U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), k) &&
          _ && SS.V.frame.b(kind, x, meta, s2, Hp.Fd(3n, m1, c), b)) ==
         SS.V.frame(x, meta, s1, c, A.AF{kind, q, k, a, b}) : Bool}
      Equal.cong(Bool, Bool,
        z => Bool.not(Hp.Fl(m1, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m1, c), A.FK.tag(kind)) &&
             U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), k) &&
             SS.V.held.at(x, meta, s1, Hp.Fd(2n, m1, c), Hp.V.FK.depth(kind), a) && z,
        SS.V.frame.b(kind, x, meta, s2, Hp.Fd(3n, m1, c), b),
        SS.V.frame.b(kind, x, meta, s1, Hp.Fd(3n, m1, c), b),
        st.frame_b_eq(kind, x, meta, s1, s2, Hp.Fd(3n, m1, c), b, ec, en))

def st.frs_go_eq(fs: List<&2, A.AF>, +x: Hp.Cx, +meta: Mc.Img.Trie, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +c: U32,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32},
  +eim: {Lg.St.image(s2) == Lg.St.image(s1) : U32}, +efi: {Lg.St.first(s2) == Lg.St.first(s1) : U32}) ->
  {SS.Frs.go(fs, x, meta, s2, c) == SS.Frs.go(fs, x, meta, s1, c) : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+fr, rest}:
      +m1 = Lg.St.cells(s1)
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), m1, ec) :
        {(Hp.V.own(x, s2, c) && Cr.Cir.is_cell(c, Lg.St.image(s2), Lg.St.first(s2), Lg.St.next(s2)) &&
          SS.V.frame(x, meta, s2, c, fr) && SS.Frs.go(rest, x, meta, s2, Hp.Fd(1n, _, c))) ==
         SS.Frs.go(Con{fr, rest}, x, meta, s1, c) : Bool}
      %Equal.sym(U32, Lg.St.next(s2), Lg.St.next(s1), en) :
        {((U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, _)) &&
          Cr.Cir.is_cell(c, Lg.St.image(s2), Lg.St.first(s2), _) &&
          SS.V.frame(x, meta, s2, c, fr) && SS.Frs.go(rest, x, meta, s2, Hp.Fd(1n, m1, c))) ==
         SS.Frs.go(Con{fr, rest}, x, meta, s1, c) : Bool}
      %Equal.sym(U32, Lg.St.image(s2), Lg.St.image(s1), eim) :
        {(Hp.V.own(x, s1, c) && Cr.Cir.is_cell(c, _, Lg.St.first(s2), Lg.St.next(s1)) &&
          SS.V.frame(x, meta, s2, c, fr) && SS.Frs.go(rest, x, meta, s2, Hp.Fd(1n, m1, c))) ==
         SS.Frs.go(Con{fr, rest}, x, meta, s1, c) : Bool}
      %Equal.sym(U32, Lg.St.first(s2), Lg.St.first(s1), efi) :
        {(Hp.V.own(x, s1, c) && Cr.Cir.is_cell(c, Lg.St.image(s1), _, Lg.St.next(s1)) &&
          SS.V.frame(x, meta, s2, c, fr) && SS.Frs.go(rest, x, meta, s2, Hp.Fd(1n, m1, c))) ==
         SS.Frs.go(Con{fr, rest}, x, meta, s1, c) : Bool}
      %Equal.sym(Bool, SS.V.frame(x, meta, s2, c, fr), SS.V.frame(x, meta, s1, c, fr),
        st.frame_eq(x, meta, s1, s2, c, fr, ec, en)) :
        {(Hp.V.own(x, s1, c) && Cr.Cir.is_cell(c, Lg.St.image(s1), Lg.St.first(s1), Lg.St.next(s1)) &&
          _ && SS.Frs.go(rest, x, meta, s2, Hp.Fd(1n, m1, c))) ==
         SS.Frs.go(Con{fr, rest}, x, meta, s1, c) : Bool}
      Equal.cong(Bool, Bool,
        z => Hp.V.own(x, s1, c) && Cr.Cir.is_cell(c, Lg.St.image(s1), Lg.St.first(s1), Lg.St.next(s1)) &&
             SS.V.frame(x, meta, s1, c, fr) && z,
        SS.Frs.go(rest, x, meta, s2, Hp.Fd(1n, m1, c)),
        SS.Frs.go(rest, x, meta, s1, Hp.Fd(1n, m1, c)),
        st.frs_go_eq(rest, x, meta, s1, s2, Hp.Fd(1n, m1, c), ec, en, eim, efi))

def st.chs_go_eq(as: List<&2, A.Ag>, +x: Hp.Cx, +meta: Mc.Img.Trie, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +c: U32,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32},
  +eim: {Lg.St.image(s2) == Lg.St.image(s1) : U32}, +efi: {Lg.St.first(s2) == Lg.St.first(s1) : U32}) ->
  {SS.Chs.go(as, x, meta, s2, c) == SS.Chs.go(as, x, meta, s1, c) : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, rest}:
      +m1 = Lg.St.cells(s1)
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), m1, ec) :
        {(Hp.V.own(x, s2, c) && Cr.Cir.is_cell(c, Lg.St.image(s2), Lg.St.first(s2), Lg.St.next(s2)) &&
          Bool.not(Hp.Fl(_, c, Mc.F.static())) && U32.is_eq(Hp.Tg(_, c), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(_, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
          Hp.V.beq(Hp.Fl(_, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
          SS.V.held.at(x, meta, s2, Hp.Fd(2n, _, c), 0n, Hp.V.ag.t(ag)) &&
          SS.Chs.go(rest, x, meta, s2, Hp.Fd(1n, _, c))) ==
         SS.Chs.go(Con{ag, rest}, x, meta, s1, c) : Bool}
      %Equal.sym(U32, Lg.St.next(s2), Lg.St.next(s1), en) :
        {((U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, _)) &&
          Cr.Cir.is_cell(c, Lg.St.image(s2), Lg.St.first(s2), _) &&
          Bool.not(Hp.Fl(m1, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
          Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
          SS.V.held.at(x, meta, s2, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)) &&
          SS.Chs.go(rest, x, meta, s2, Hp.Fd(1n, m1, c))) ==
         SS.Chs.go(Con{ag, rest}, x, meta, s1, c) : Bool}
      %Equal.sym(U32, Lg.St.image(s2), Lg.St.image(s1), eim) :
        {(Hp.V.own(x, s1, c) && Cr.Cir.is_cell(c, _, Lg.St.first(s2), Lg.St.next(s1)) &&
          Bool.not(Hp.Fl(m1, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
          Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
          SS.V.held.at(x, meta, s2, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)) &&
          SS.Chs.go(rest, x, meta, s2, Hp.Fd(1n, m1, c))) ==
         SS.Chs.go(Con{ag, rest}, x, meta, s1, c) : Bool}
      %Equal.sym(U32, Lg.St.first(s2), Lg.St.first(s1), efi) :
        {(Hp.V.own(x, s1, c) && Cr.Cir.is_cell(c, Lg.St.image(s1), _, Lg.St.next(s1)) &&
          Bool.not(Hp.Fl(m1, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
          Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
          SS.V.held.at(x, meta, s2, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)) &&
          SS.Chs.go(rest, x, meta, s2, Hp.Fd(1n, m1, c))) ==
         SS.Chs.go(Con{ag, rest}, x, meta, s1, c) : Bool}
      %Equal.sym(Bool, SS.V.held.at(x, meta, s2, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)),
        SS.V.held.at(x, meta, s1, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)),
        st.held_at_eq(x, meta, s1, s2, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag), ec, en)) :
        {(Hp.V.own(x, s1, c) && Cr.Cir.is_cell(c, Lg.St.image(s1), Lg.St.first(s1), Lg.St.next(s1)) &&
          Bool.not(Hp.Fl(m1, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
          Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
          _ && SS.Chs.go(rest, x, meta, s2, Hp.Fd(1n, m1, c))) ==
         SS.Chs.go(Con{ag, rest}, x, meta, s1, c) : Bool}
      Equal.cong(Bool, Bool,
        z => Hp.V.own(x, s1, c) && Cr.Cir.is_cell(c, Lg.St.image(s1), Lg.St.first(s1), Lg.St.next(s1)) &&
             Bool.not(Hp.Fl(m1, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()) &&
             U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
             Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
             SS.V.held.at(x, meta, s1, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)) && z,
        SS.Chs.go(rest, x, meta, s2, Hp.Fd(1n, m1, c)),
        SS.Chs.go(rest, x, meta, s1, Hp.Fd(1n, m1, c)),
        st.chs_go_eq(rest, x, meta, s1, s2, Hp.Fd(1n, m1, c), ec, en, eim, efi))

def st.chs_all_eq(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +meta: Mc.Img.Trie, +s1: Cr.Cir.State, +s2: Cr.Cir.State,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32},
  +eim: {Lg.St.image(s2) == Lg.St.image(s1) : U32}, +efi: {Lg.St.first(s2) == Lg.St.first(s1) : U32}) ->
  {SS.Chs.all(chs, x, meta, s2) == SS.Chs.all(chs, x, meta, s1) : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, rest}:
      %Equal.sym(Bool, SS.Chs.go(as, x, meta, s2, c), SS.Chs.go(as, x, meta, s1, c),
        st.chs_go_eq(as, x, meta, s1, s2, c, ec, en, eim, efi)) :
        {(_ && SS.Chs.all(rest, x, meta, s2)) == (SS.Chs.go(as, x, meta, s1, c) && SS.Chs.all(rest, x, meta, s1)) : Bool}
      Equal.cong(Bool, Bool, z => SS.Chs.go(as, x, meta, s1, c) && z,
        SS.Chs.all(rest, x, meta, s2), SS.Chs.all(rest, x, meta, s1),
        st.chs_all_eq(rest, x, meta, s1, s2, ec, en, eim, efi))

def st.cells_ptrs_eq(ps: List<&2, U32>, +s1: Cr.Cir.State, +s2: Cr.Cir.State,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32}) ->
  {Hp.V.cells.ptrs(ps, s2) == Hp.V.cells.ptrs(ps, s1) : List<&2, U32>}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, rest}:
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), ec) :
        {List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(s2)), _, p), Hp.V.cells.ptrs(rest, s2)) ==
         List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), p), Hp.V.cells.ptrs(rest, s1)) : List<&2, U32>}
      %Equal.sym(U32, Lg.St.next(s2), Lg.St.next(s1), en) :
        {List.append(&2, U32, Hp.V.cells(U32.to_nat(_), Lg.St.cells(s1), p), Hp.V.cells.ptrs(rest, s2)) ==
         List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), p), Hp.V.cells.ptrs(rest, s1)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>,
        z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), p), z),
        Hp.V.cells.ptrs(rest, s2), Hp.V.cells.ptrs(rest, s1), st.cells_ptrs_eq(rest, s1, s2, ec, en))

def st.rts_cells_eq(rs: List<&2, Hp.Rt>, +s1: Cr.Cir.State, +s2: Cr.Cir.State,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32}) ->
  {Hp.Rts.cells(rs, s2) == Hp.Rts.cells(rs, s1) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, _, _}, rest}:
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), ec) :
        {List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(s2)), _, c), Hp.Rts.cells(rest, s2)) ==
         List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), c), Hp.Rts.cells(rest, s1)) : List<&2, U32>}
      %Equal.sym(U32, Lg.St.next(s2), Lg.St.next(s1), en) :
        {List.append(&2, U32, Hp.V.cells(U32.to_nat(_), Lg.St.cells(s1), c), Hp.Rts.cells(rest, s2)) ==
         List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), c), Hp.Rts.cells(rest, s1)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>,
        z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), c), z),
        Hp.Rts.cells(rest, s2), Hp.Rts.cells(rest, s1), st.rts_cells_eq(rest, s1, s2, ec, en))

def st.frs_cells_eq(fs: List<&2, A.AF>, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +c: U32,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32}) ->
  {Hp.Frs.cells(fs, s2, c) == Hp.Frs.cells(fs, s1, c) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      +m1 = Lg.St.cells(s1)
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), m1, ec) :
        {Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(_, c), s2), Hp.Frs.cells(rest, s2, Hp.Fd(1n, _, c)))} ==
         Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), s1), Hp.Frs.cells(rest, s1, Hp.Fd(1n, m1, c)))} : List<&2, U32>}
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), s2), Hp.V.cells.ptrs(Hp.Ptrs(m1, c), s1),
        st.cells_ptrs_eq(Hp.Ptrs(m1, c), s1, s2, ec, en)) :
        {Con{c, List.append(&2, U32, _, Hp.Frs.cells(rest, s2, Hp.Fd(1n, m1, c)))} ==
         Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), s1), Hp.Frs.cells(rest, s1, Hp.Fd(1n, m1, c)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>,
        z => Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), s1), z)},
        Hp.Frs.cells(rest, s2, Hp.Fd(1n, m1, c)), Hp.Frs.cells(rest, s1, Hp.Fd(1n, m1, c)),
        st.frs_cells_eq(rest, s1, s2, Hp.Fd(1n, m1, c), ec, en))

def st.chs_cells_go_eq(as: List<&2, A.Ag>, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +c: U32,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32}) ->
  {Hp.Chs.cells.go(as, s2, c) == Hp.Chs.cells.go(as, s1, c) : List<&2, U32>}:
  match as:
    case Nil{}:
      {==}
    case Con{_, rest}:
      +m1 = Lg.St.cells(s1)
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), m1, ec) :
        {Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(_, c), s2), Hp.Chs.cells.go(rest, s2, Hp.Fd(1n, _, c)))} ==
         Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), s1), Hp.Chs.cells.go(rest, s1, Hp.Fd(1n, m1, c)))} : List<&2, U32>}
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), s2), Hp.V.cells.ptrs(Hp.Ptrs(m1, c), s1),
        st.cells_ptrs_eq(Hp.Ptrs(m1, c), s1, s2, ec, en)) :
        {Con{c, List.append(&2, U32, _, Hp.Chs.cells.go(rest, s2, Hp.Fd(1n, m1, c)))} ==
         Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), s1), Hp.Chs.cells.go(rest, s1, Hp.Fd(1n, m1, c)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>,
        z => Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), s1), z)},
        Hp.Chs.cells.go(rest, s2, Hp.Fd(1n, m1, c)), Hp.Chs.cells.go(rest, s1, Hp.Fd(1n, m1, c)),
        st.chs_cells_go_eq(rest, s1, s2, Hp.Fd(1n, m1, c), ec, en))

def st.chs_cells_eq(chs: List<&2, Hp.Ch>, +s1: Cr.Cir.State, +s2: Cr.Cir.State,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32}) ->
  {Hp.Chs.cells(chs, s2) == Hp.Chs.cells(chs, s1) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, rest}:
      %Equal.sym(List<&2, U32>, Hp.Chs.cells.go(as, s2, c), Hp.Chs.cells.go(as, s1, c),
        st.chs_cells_go_eq(as, s1, s2, c, ec, en)) :
        {List.append(&2, U32, _, Hp.Chs.cells(rest, s2)) ==
         List.append(&2, U32, Hp.Chs.cells.go(as, s1, c), Hp.Chs.cells(rest, s1)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.cells.go(as, s1, c), z),
        Hp.Chs.cells(rest, s2), Hp.Chs.cells(rest, s1), st.chs_cells_eq(rest, s1, s2, ec, en))

def st.vheld_eq(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32}) ->
  {SS.V.held(s2, rs, sp, fs, chs) == SS.V.held(s1, rs, sp, fs, chs) : List<&2, U32>}:
  %Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, s2), Hp.Rts.cells(rs, s1), st.rts_cells_eq(rs, s1, s2, ec, en)) :
    {List.append(&2, U32, _, List.append(&2, U32, Hp.Frs.cells(fs, s2, sp), Hp.Chs.cells(chs, s2))) ==
     SS.V.held(s1, rs, sp, fs, chs) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, Hp.Frs.cells(fs, s2, sp), Hp.Frs.cells(fs, s1, sp), st.frs_cells_eq(fs, s1, s2, sp, ec, en)) :
    {List.append(&2, U32, Hp.Rts.cells(rs, s1), List.append(&2, U32, _, Hp.Chs.cells(chs, s2))) ==
     SS.V.held(s1, rs, sp, fs, chs) : List<&2, U32>}
  Equal.cong(List<&2, U32>, List<&2, U32>,
    z => List.append(&2, U32, Hp.Rts.cells(rs, s1), List.append(&2, U32, Hp.Frs.cells(fs, s1, sp), z)),
    Hp.Chs.cells(chs, s2), Hp.Chs.cells(chs, s1), st.chs_cells_eq(chs, s1, s2, ec, en))

def st.cov_eq(+x: Hp.Cx, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32}) ->
  {SS.Cov(x, s2, L, rs, sp, fs, chs) == SS.Cov(x, s1, L, rs, sp, fs, chs) : Bool}:
  +hs1 = SS.V.held(s1, rs, sp, fs, chs)
  %Equal.sym(List<&2, U32>, SS.V.held(s2, rs, sp, fs, chs), hs1, st.vheld_eq(s1, s2, rs, sp, fs, chs, ec, en)) :
    {(Hp.Cov.go(L, Lg.St.cells(s2), _) && Hp.V.all.in(_, x, s2, L) && Nat.is_le(Hp.V.stat(L, Lg.St.cells(s2)), 6144n)) ==
     SS.Cov(x, s1, L, rs, sp, fs, chs) : Bool}
  %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), ec) :
    {(Hp.Cov.go(L, _, hs1) && Hp.V.all.in(hs1, x, s2, L) && Nat.is_le(Hp.V.stat(L, _), 6144n)) ==
     SS.Cov(x, s1, L, rs, sp, fs, chs) : Bool}
  Equal.cong(Bool, Bool,
    z => Hp.Cov.go(L, Lg.St.cells(s1), hs1) && z && Nat.is_le(Hp.V.stat(L, Lg.St.cells(s1)), 6144n),
    Hp.V.all.in(hs1, x, s2, L), Hp.V.all.in(hs1, x, s1, L), st.all_in_eq(hs1, x, s1, s2, L, ec))

def st.cgh_with_regs(+x: Hp.Cx, +meta: Mc.Img.Trie, +n1: Nat, +n2: Nat, st: Cr.Cir.State,
  +regs2: List<&2, U32>, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hn2: {Nat.is_le(n2, List.length(&2, U32, regs2)) == True{} : Bool},
  +hh: {SS.CgH(x, meta, n1, st, L, rs, sp, fs, chs) == True{} : Bool}) ->
  {SS.CgH(x, meta, n2, st.with_regs(st, regs2), L, rs, sp, fs, chs) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s1 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      +s2 : Cr.Cir.State = Cr.Cir.State{regs2, cells, free, next, first, image, pages, limit, input, out, outn}
      +rm1 = SS.Room(x, meta, n1, s1, L)
      +rm2 = SS.Room(x, meta, n2, s2, L)
      +c2 = Hp.Cnt(cells, L, rs)
      +h6 = K.bool.and_l(rm1 && c2 && Hp.Clo(x, s1, L) && SS.Rts(rs, x, meta, s1) && SS.Frs(fs, x, meta, s1, sp) && SS.Chs(chs, x, meta, s1), SS.Cov(x, s1, L, rs, sp, fs, chs), hh)
      +hc7_1 = K.bool.and_r(rm1 && c2 && Hp.Clo(x, s1, L) && SS.Rts(rs, x, meta, s1) && SS.Frs(fs, x, meta, s1, sp) && SS.Chs(chs, x, meta, s1), SS.Cov(x, s1, L, rs, sp, fs, chs), hh)
      +h5 = K.bool.and_l(rm1 && c2 && Hp.Clo(x, s1, L) && SS.Rts(rs, x, meta, s1) && SS.Frs(fs, x, meta, s1, sp), SS.Chs(chs, x, meta, s1), h6)
      +hc6_1 = K.bool.and_r(rm1 && c2 && Hp.Clo(x, s1, L) && SS.Rts(rs, x, meta, s1) && SS.Frs(fs, x, meta, s1, sp), SS.Chs(chs, x, meta, s1), h6)
      +h4 = K.bool.and_l(rm1 && c2 && Hp.Clo(x, s1, L) && SS.Rts(rs, x, meta, s1), SS.Frs(fs, x, meta, s1, sp), h5)
      +hc5_1 = K.bool.and_r(rm1 && c2 && Hp.Clo(x, s1, L) && SS.Rts(rs, x, meta, s1), SS.Frs(fs, x, meta, s1, sp), h5)
      +h3 = K.bool.and_l(rm1 && c2 && Hp.Clo(x, s1, L), SS.Rts(rs, x, meta, s1), h4)
      +hc4_1 = K.bool.and_r(rm1 && c2 && Hp.Clo(x, s1, L), SS.Rts(rs, x, meta, s1), h4)
      +h2 = K.bool.and_l(rm1 && c2, Hp.Clo(x, s1, L), h3)
      +hc3_1 = K.bool.and_r(rm1 && c2, Hp.Clo(x, s1, L), h3)
      +hrm = K.bool.and_l(rm1, c2, h2)
      +hc2 = K.bool.and_r(rm1, c2, h2)
      +hpt1 = K.bool.and_l(Hp.Part(x, s1, L), SS.Fix(x, meta, n1, s1), hrm)
      +hfx = K.bool.and_r(Hp.Part(x, s1, L), SS.Fix(x, meta, n1, s1), hrm)
      +hpt2 = Equal.trans(Bool, Hp.Part(x, s2, L), Hp.Part(x, s1, L), True{},
        st.part_of_eq(Hp.Free.list(U32.to_nat(next), cells, free), x, s1, s2, L, {==}), hpt1)
      +hc3 = Equal.trans(Bool, Hp.Clo(x, s2, L), Hp.Clo(x, s1, L), True{},
        st.clo_eq(L, x, s1, s2, L, {==}), hc3_1)
      +hc4 = Equal.trans(Bool, SS.Rts(rs, x, meta, s2), SS.Rts(rs, x, meta, s1), True{},
        st.rts_eq(rs, x, meta, s1, s2, {==}, {==}, {==}, {==}), hc4_1)
      +hc5 = Equal.trans(Bool, SS.Frs(fs, x, meta, s2, sp), SS.Frs(fs, x, meta, s1, sp), True{},
        Equal.cong(Bool, Bool, z => z && Hp.V.nodup(Hp.Frs.nodes(fs, cells, sp)),
          SS.Frs.go(fs, x, meta, s2, sp), SS.Frs.go(fs, x, meta, s1, sp),
          st.frs_go_eq(fs, x, meta, s1, s2, sp, {==}, {==}, {==}, {==})), hc5_1)
      +hc6 = Equal.trans(Bool, SS.Chs(chs, x, meta, s2), SS.Chs(chs, x, meta, s1), True{},
        Equal.cong(Bool, Bool, z => z && Hp.V.nodup(Hp.Chs.nodes(chs, cells)),
          SS.Chs.all(chs, x, meta, s2), SS.Chs.all(chs, x, meta, s1),
          st.chs_all_eq(chs, x, meta, s1, s2, {==}, {==}, {==}, {==})), hc6_1)
      +hc7 = Equal.trans(Bool, SS.Cov(x, s2, L, rs, sp, fs, chs), SS.Cov(x, s1, L, rs, sp, fs, chs), True{},
        st.cov_eq(x, s1, s2, L, rs, sp, fs, chs, {==}, {==}), hc7_1)
      +hrm2 = K.bool.and_i(Hp.Part(x, s2, L), SS.Fix(x, meta, n2, s2), hpt2,
        st.fix_with_regs(x, meta, n1, n2, s1, regs2, hn2, hfx))
      K.bool.and_i(rm2 && c2 && Hp.Clo(x, s2, L) && SS.Rts(rs, x, meta, s2) && SS.Frs(fs, x, meta, s2, sp) && SS.Chs(chs, x, meta, s2), SS.Cov(x, s2, L, rs, sp, fs, chs),
        K.bool.and_i(rm2 && c2 && Hp.Clo(x, s2, L) && SS.Rts(rs, x, meta, s2) && SS.Frs(fs, x, meta, s2, sp), SS.Chs(chs, x, meta, s2),
          K.bool.and_i(rm2 && c2 && Hp.Clo(x, s2, L) && SS.Rts(rs, x, meta, s2), SS.Frs(fs, x, meta, s2, sp),
            K.bool.and_i(rm2 && c2 && Hp.Clo(x, s2, L), SS.Rts(rs, x, meta, s2),
              K.bool.and_i(rm2 && c2, Hp.Clo(x, s2, L),
                K.bool.and_i(rm2, c2, hrm2, hc2), hc3), hc4), hc5), hc6), hc7)

def st.cgh_nregs(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, chs) == True{} : Bool}) ->
  {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s1 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      +rm1 = SS.Room(x, meta, nregs, s1, L)
      +c2 = Hp.Cnt(cells, L, rs)
      +c3 = Hp.Clo(x, s1, L)
      +c4 = SS.Rts(rs, x, meta, s1)
      +c5 = SS.Frs(fs, x, meta, s1, sp)
      +c6 = SS.Chs(chs, x, meta, s1)
      +c7 = SS.Cov(x, s1, L, rs, sp, fs, chs)
      +h6 = K.bool.and_l(rm1 && c2 && c3 && c4 && c5 && c6, c7, hh)
      +h5 = K.bool.and_l(rm1 && c2 && c3 && c4 && c5, c6, h6)
      +h4 = K.bool.and_l(rm1 && c2 && c3 && c4, c5, h5)
      +h3 = K.bool.and_l(rm1 && c2 && c3, c4, h4)
      +h2 = K.bool.and_l(rm1 && c2, c3, h3)
      +hrm = K.bool.and_l(rm1, c2, h2)
      +hfx = K.bool.and_r(Hp.Part(x, s1, L), SS.Fix(x, meta, nregs, s1), hrm)
      +p1 = SS.ImgOK(x, meta, cells) && U32.is_eq(Hp.Cx.im(x), image) && U32.is_eq(Hp.Cx.fi(x), first) &&
            U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), next) && U32.is_le(next, 268435456)
      +q1 = U32.is_zero(outn)
      +q2 = Hp.V.no_out(out)
      +q3 = U32.is_zero(free) || Cr.Cir.is_cell(free, image, first, next)
      +ha = K.bool.and_l(p1 && Nat.is_le(nregs, List.length(&2, U32, regs)) && q1 && q2, q3, hfx)
      +hb = K.bool.and_l(p1 && Nat.is_le(nregs, List.length(&2, U32, regs)) && q1, q2, ha)
      +hc = K.bool.and_l(p1 && Nat.is_le(nregs, List.length(&2, U32, regs)), q1, hb)
      K.bool.and_r(p1, Nat.is_le(nregs, List.length(&2, U32, regs)), hc)

def st.cgh_set(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, st: Cr.Cir.State, +r: Nat, +v: U32,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, chs) == True{} : Bool}) ->
  {SS.CgH(x, meta, nregs, Lg.St.set(st, r, v), L, rs, sp, fs, chs) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s1 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      +hn = st.cgh_nregs(x, meta, nregs, s1, L, rs, sp, fs, chs, hh)
      +hn2 : {Nat.is_le(nregs, List.length(&2, U32, List.set(&2, U32, regs, r, v))) == True{} : Bool} =
        %Equal.sym(Nat, List.length(&2, U32, List.set(&2, U32, regs, r, v)), List.length(&2, U32, regs),
          st.regs_set_len(regs, r, v)) : {Nat.is_le(nregs, _) == True{} : Bool}
        hn
      st.cgh_with_regs(x, meta, nregs, nregs, s1, List.set(&2, U32, regs, r, v), L, rs, sp, fs, chs, hn2, hh)

def st.same_fixed_refl(+st: Cr.Cir.State) -> {SS.SameFixed(st, st) == True{} : Bool}:
  K.bool.and_i(U32.is_eq(Lg.St.limit(st), Lg.St.limit(st)) && Sd.Name.is_eq(Lg.St.input(st), Lg.St.input(st)) &&
    U32.is_eq(Lg.St.first(st), Lg.St.first(st)) && U32.is_eq(Lg.St.image(st), Lg.St.image(st)) &&
    U32.is_eq(Lg.St.outn(st), Lg.St.outn(st)), Sd.Name.is_eq(Lg.St.out(st), Lg.St.out(st)),
    K.bool.and_i(U32.is_eq(Lg.St.limit(st), Lg.St.limit(st)) && Sd.Name.is_eq(Lg.St.input(st), Lg.St.input(st)) &&
      U32.is_eq(Lg.St.first(st), Lg.St.first(st)) && U32.is_eq(Lg.St.image(st), Lg.St.image(st)),
      U32.is_eq(Lg.St.outn(st), Lg.St.outn(st)),
      K.bool.and_i(U32.is_eq(Lg.St.limit(st), Lg.St.limit(st)) && Sd.Name.is_eq(Lg.St.input(st), Lg.St.input(st)) &&
        U32.is_eq(Lg.St.first(st), Lg.St.first(st)), U32.is_eq(Lg.St.image(st), Lg.St.image(st)),
        K.bool.and_i(U32.is_eq(Lg.St.limit(st), Lg.St.limit(st)) && Sd.Name.is_eq(Lg.St.input(st), Lg.St.input(st)),
          U32.is_eq(Lg.St.first(st), Lg.St.first(st)),
          K.bool.and_i(U32.is_eq(Lg.St.limit(st), Lg.St.limit(st)), Sd.Name.is_eq(Lg.St.input(st), Lg.St.input(st)),
            st.u32_eq_refl(Lg.St.limit(st)), CP.canon.name.is_eq.refl(Lg.St.input(st))),
          st.u32_eq_refl(Lg.St.first(st))),
        st.u32_eq_refl(Lg.St.image(st))),
      st.u32_eq_refl(Lg.St.outn(st))),
    CP.canon.name.is_eq.refl(Lg.St.out(st)))

def st.same_fixed_trans(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +s3: Cr.Cir.State,
  +h12: {SS.SameFixed(s1, s2) == True{} : Bool}, +h23: {SS.SameFixed(s2, s3) == True{} : Bool}) ->
  {SS.SameFixed(s1, s3) == True{} : Bool}:
  +a12 = K.bool.and_l(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) &&
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) && U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)) &&
    U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), Sd.Name.is_eq(Lg.St.out(s2), Lg.St.out(s1)), h12)
  +f12 = K.bool.and_r(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) &&
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) && U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)) &&
    U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), Sd.Name.is_eq(Lg.St.out(s2), Lg.St.out(s1)), h12)
  +b12 = K.bool.and_l(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) &&
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) && U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)),
    U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), a12)
  +e12 = K.bool.and_r(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) &&
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) && U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)),
    U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), a12)
  +c12 = K.bool.and_l(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) &&
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), b12)
  +d12 = K.bool.and_r(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) &&
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), b12)
  +g12 = K.bool.and_l(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)),
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), c12)
  +h_fi12 = K.bool.and_r(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)),
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), c12)
  +h_lm12 = K.bool.and_l(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)), Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), g12)
  +h_in12 = K.bool.and_r(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)), Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), g12)
  +a23 = K.bool.and_l(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) &&
    U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)) && U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)) &&
    U32.is_eq(Lg.St.outn(s3), Lg.St.outn(s2)), Sd.Name.is_eq(Lg.St.out(s3), Lg.St.out(s2)), h23)
  +f23 = K.bool.and_r(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) &&
    U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)) && U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)) &&
    U32.is_eq(Lg.St.outn(s3), Lg.St.outn(s2)), Sd.Name.is_eq(Lg.St.out(s3), Lg.St.out(s2)), h23)
  +b23 = K.bool.and_l(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) &&
    U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)) && U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)),
    U32.is_eq(Lg.St.outn(s3), Lg.St.outn(s2)), a23)
  +e23 = K.bool.and_r(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) &&
    U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)) && U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)),
    U32.is_eq(Lg.St.outn(s3), Lg.St.outn(s2)), a23)
  +c23 = K.bool.and_l(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) &&
    U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)), U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)), b23)
  +d23 = K.bool.and_r(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) &&
    U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)), U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)), b23)
  +g23 = K.bool.and_l(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)),
    U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)), c23)
  +h_fi23 = K.bool.and_r(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)),
    U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)), c23)
  +h_lm23 = K.bool.and_l(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)), Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)), g23)
  +h_in23 = K.bool.and_r(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)), Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)), g23)
  K.bool.and_i(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s1)) &&
    U32.is_eq(Lg.St.first(s3), Lg.St.first(s1)) && U32.is_eq(Lg.St.image(s3), Lg.St.image(s1)) &&
    U32.is_eq(Lg.St.outn(s3), Lg.St.outn(s1)), Sd.Name.is_eq(Lg.St.out(s3), Lg.St.out(s1)),
    K.bool.and_i(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s1)) &&
      U32.is_eq(Lg.St.first(s3), Lg.St.first(s1)) && U32.is_eq(Lg.St.image(s3), Lg.St.image(s1)),
      U32.is_eq(Lg.St.outn(s3), Lg.St.outn(s1)),
      K.bool.and_i(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s1)) &&
        U32.is_eq(Lg.St.first(s3), Lg.St.first(s1)), U32.is_eq(Lg.St.image(s3), Lg.St.image(s1)),
        K.bool.and_i(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s1)),
          U32.is_eq(Lg.St.first(s3), Lg.St.first(s1)),
          K.bool.and_i(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s1)), Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s1)),
            st.u32_eq_trans(Lg.St.limit(s3), Lg.St.limit(s2), Lg.St.limit(s1), h_lm23, h_lm12),
            st.name_eq_trans(Lg.St.input(s3), Lg.St.input(s2), Lg.St.input(s1), h_in23, h_in12)),
          st.u32_eq_trans(Lg.St.first(s3), Lg.St.first(s2), Lg.St.first(s1), h_fi23, h_fi12)),
        st.u32_eq_trans(Lg.St.image(s3), Lg.St.image(s2), Lg.St.image(s1), d23, d12)),
      st.u32_eq_trans(Lg.St.outn(s3), Lg.St.outn(s2), Lg.St.outn(s1), e23, e12)),
    st.name_eq_trans(Lg.St.out(s3), Lg.St.out(s2), Lg.St.out(s1), f23, f12))

def st.same_fixed_lim(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +h: {SS.SameFixed(s1, s2) == True{} : Bool}) ->
  {Lg.Lim(s2) == Lg.Lim(s1) : Nat}:
  +a = K.bool.and_l(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) &&
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) && U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)) &&
    U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), Sd.Name.is_eq(Lg.St.out(s2), Lg.St.out(s1)), h)
  +b = K.bool.and_l(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) &&
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) && U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)),
    U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), a)
  +c = K.bool.and_l(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) &&
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), b)
  +g = K.bool.and_l(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)),
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), c)
  +el = st.u32_eq_ok(Lg.St.limit(s2), Lg.St.limit(s1),
    K.bool.and_l(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)), Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), g))
  +L2 = N.D(16n, U32.to_nat(Wa.Wasm.min(Lg.St.limit(s2), 65536)))
  +L1 = N.D(16n, U32.to_nat(Wa.Wasm.min(Lg.St.limit(s1), 65536)))
  Equal.trans(Nat, Lg.Lim(s2), L2, Lg.Lim(s1), Lg.Lim.unf(s2),
    Equal.trans(Nat, L2, L1, Lg.Lim(s1),
      Equal.cong(U32, Nat, z => N.D(16n, U32.to_nat(Wa.Wasm.min(z, 65536))), Lg.St.limit(s2), Lg.St.limit(s1), el),
      Equal.sym(Nat, Lg.Lim(s1), L1, Lg.Lim.unf(s1))))

def st.v_same_refl(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.same(m, m, c) == True{} : Bool}:
  K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
    K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
      st.u32_eq_refl(Hp.Fd(0n, m, c)), st.u32_eq_refl(Hp.Fd(2n, m, c))),
    st.u32_eq_refl(Hp.Fd(3n, m, c)))

def st.v_same_trans(+m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells, +c: U32,
  +h12: {Hp.V.same(m1, m2, c) == True{} : Bool}, +h23: {Hp.V.same(m2, m3, c) == True{} : Bool}) ->
  {Hp.V.same(m1, m3, c) == True{} : Bool}:
  +a12 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), h12)
  +f3_12 = K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), h12)
  +f0_12 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), a12)
  +f2_12 = K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), a12)
  +a23 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
    U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), h23)
  +f3_23 = K.bool.and_r(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
    U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), h23)
  +f0_23 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)), a23)
  +f2_23 = K.bool.and_r(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)), a23)
  K.bool.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
    U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)),
    K.bool.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
      st.u32_eq_trans(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), f0_23, f0_12),
      st.u32_eq_trans(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c), f2_23, f2_12)),
    st.u32_eq_trans(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c), f3_23, f3_12))

def st.img_agree_go_refl(n: Nat, +c: U32, +m: Cr.Cir.Cells) -> {I.ImgOK.agree.go(n, c, m, m) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      K.bool.and_i(Hp.V.same(m, m, c), I.ImgOK.agree.go(j, U32.inc(c), m, m),
        st.v_same_refl(m, c), st.img_agree_go_refl(j, U32.inc(c), m))

def st.img_agree_tbl_refl(n: Nat, +c: U32, +m: Cr.Cir.Cells) -> {I.ImgOK.agree.tbl(n, c, m, m) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)) &&
        U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m, m),
        K.bool.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
          U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
          K.bool.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
            st.u32_eq_refl(Hp.Fd(1n, m, c)), st.u32_eq_refl(Hp.Fd(2n, m, c))),
          st.u32_eq_refl(Hp.Fd(3n, m, c))),
        st.img_agree_tbl_refl(j, U32.inc(c), m))

def st.img_agree_refl(+x: Hp.Cx, +m: Cr.Cir.Cells) -> {I.ImgOK.agree(x, m, m) == True{} : Bool}:
  I.ImgOK.agree.fold(x, m, m, K.bool.or_r(U32.is_lt(Hp.Cx.im(x), 307),
    I.ImgOK.agree.go(282n, 1, m, m) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m) &&
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m),
    K.bool.and_i(I.ImgOK.agree.go(282n, 1, m, m) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m),
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m),
      K.bool.and_i(I.ImgOK.agree.go(282n, 1, m, m), I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m),
        st.img_agree_go_refl(282n, 1, m), st.img_agree_tbl_refl(25n, Mc.I.table(), m)),
      st.img_agree_go_refl(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m))))

def st.img_agree_go_trans(n: Nat, +c: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h12: {I.ImgOK.agree.go(n, c, m1, m2) == True{} : Bool}, +h23: {I.ImgOK.agree.go(n, c, m2, m3) == True{} : Bool}) ->
  {I.ImgOK.agree.go(n, c, m1, m3) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      K.bool.and_i(Hp.V.same(m1, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m3),
        st.v_same_trans(m1, m2, m3, c,
          K.bool.and_l(Hp.V.same(m1, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m2), h12),
          K.bool.and_l(Hp.V.same(m2, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m2, m3), h23)),
        st.img_agree_go_trans(j, U32.inc(c), m1, m2, m3,
          K.bool.and_r(Hp.V.same(m1, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m2), h12),
          K.bool.and_r(Hp.V.same(m2, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m2, m3), h23)))

def st.img_agree_tbl_trans(n: Nat, +c: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h12: {I.ImgOK.agree.tbl(n, c, m1, m2) == True{} : Bool}, +h23: {I.ImgOK.agree.tbl(n, c, m2, m3) == True{} : Bool}) ->
  {I.ImgOK.agree.tbl(n, c, m1, m3) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      +p12 = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)) &&
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m1, m2), h12)
      +r12 = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)) &&
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m1, m2), h12)
      +q12 = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), p12)
      +f3_12 = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), p12)
      +f1_12 = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), q12)
      +f2_12 = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), q12)
      +p23 = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)) &&
        U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m2, m3), h23)
      +r23 = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)) &&
        U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m2, m3), h23)
      +q23 = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
        U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), p23)
      +f3_23 = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
        U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), p23)
      +f1_23 = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)), q23)
      +f2_23 = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)), q23)
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)) &&
        U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m1, m3),
        K.bool.and_i(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
          U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)),
          K.bool.and_i(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
            st.u32_eq_trans(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c), f1_23, f1_12),
            st.u32_eq_trans(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c), f2_23, f2_12)),
          st.u32_eq_trans(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c), f3_23, f3_12)),
        st.img_agree_tbl_trans(j, U32.inc(c), m1, m2, m3, r12, r23))

def st.img_agree_trans(+x: Hp.Cx, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h12: {I.ImgOK.agree(x, m1, m2) == True{} : Bool}, +h23: {I.ImgOK.agree(x, m2, m3) == True{} : Bool}) ->
  {I.ImgOK.agree(x, m1, m3) == True{} : Bool}:
  K.bool.case(U32.is_lt(Hp.Cx.im(x), 307), {I.ImgOK.agree(x, m1, m3) == True{} : Bool},
    +ht => I.ImgOK.agree.fold(x, m1, m3, K.bool.or_l(U32.is_lt(Hp.Cx.im(x), 307),
      I.ImgOK.agree.go(282n, 1, m1, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3) &&
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m3), ht)),
    +hf =>
      +a12 : {I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2) &&
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2) == True{} : Bool} =
        (%hf : {(_ || (I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2) &&
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2))) == True{} : Bool}; I.ImgOK.agree.unf(x, m1, m2, h12))
      +a23 : {I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3) &&
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m2, m3) == True{} : Bool} =
        (%hf : {(_ || (I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3) &&
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m2, m3))) == True{} : Bool}; I.ImgOK.agree.unf(x, m2, m3, h23))
      +p12 = K.bool.and_l(I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2),
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2), a12)
      +g3_12 = K.bool.and_r(I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2),
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2), a12)
      +g1_12 = K.bool.and_l(I.ImgOK.agree.go(282n, 1, m1, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2), p12)
      +g2_12 = K.bool.and_r(I.ImgOK.agree.go(282n, 1, m1, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2), p12)
      +p23 = K.bool.and_l(I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3),
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m2, m3), a23)
      +g3_23 = K.bool.and_r(I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3),
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m2, m3), a23)
      +g1_23 = K.bool.and_l(I.ImgOK.agree.go(282n, 1, m2, m3), I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3), p23)
      +g2_23 = K.bool.and_r(I.ImgOK.agree.go(282n, 1, m2, m3), I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3), p23)
      I.ImgOK.agree.fold(x, m1, m3, K.bool.or_r(U32.is_lt(Hp.Cx.im(x), 307),
        I.ImgOK.agree.go(282n, 1, m1, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3) &&
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m3),
        K.bool.and_i(I.ImgOK.agree.go(282n, 1, m1, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3),
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m3),
          K.bool.and_i(I.ImgOK.agree.go(282n, 1, m1, m3), I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3),
            st.img_agree_go_trans(282n, 1, m1, m2, m3, g1_12, g1_23),
            st.img_agree_tbl_trans(25n, Mc.I.table(), m1, m2, m3, g2_12, g2_23)),
          st.img_agree_go_trans(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2, m3, g3_12, g3_23)))))

def st.memok_trans(+x: Hp.Cx, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +s3: Cr.Cir.State,
  +L2: List<&2, U32>, +L3: List<&2, U32>, bd: SS.Bound,
  +h12: {SS.MemOk(x, s1, s2, L2, bd) == True{} : Bool},
  +h23: {SS.MemOk(x, s2, s3, L3, bd) == True{} : Bool}) ->
  {SS.MemOk(x, s1, s3, L3, bd) == True{} : Bool}:
  match bd:
    case SS.Bound.any{}:
      st.nat_le_trans(R.Stat(s3), R.Stat(s2), R.Stat(s1), h23, h12)
    case SS.Bound.fin{_, _, +cap}:
      +p12 = K.bool.and_l(Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(s1, s2, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(s2), R.Stat(s1)), h12)
      +hs12 = K.bool.and_r(Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(s1, s2, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(s2), R.Stat(s1)), h12)
      +hw12 = K.bool.and_r(Nat.is_le(List.length(&2, U32, L2), cap), R.Hw(s1, s2, Hp.Cx.fi(x), cap), p12)
      +p23 = K.bool.and_l(Nat.is_le(List.length(&2, U32, L3), cap) && R.Hw(s2, s3, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(s3), R.Stat(s2)), h23)
      +hs23 = K.bool.and_r(Nat.is_le(List.length(&2, U32, L3), cap) && R.Hw(s2, s3, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(s3), R.Stat(s2)), h23)
      +hl3 = K.bool.and_l(Nat.is_le(List.length(&2, U32, L3), cap), R.Hw(s2, s3, Hp.Cx.fi(x), cap), p23)
      +hw23 = K.bool.and_r(Nat.is_le(List.length(&2, U32, L3), cap), R.Hw(s2, s3, Hp.Cx.fi(x), cap), p23)
      +fc = Nat.add(U32.to_nat(Hp.Cx.fi(x)), cap)
      +hw13 : {R.Hw(s1, s3, Hp.Cx.fi(x), cap) == True{} : Bool} =
        st.nat_le_trans(U32.to_nat(Lg.St.next(s3)), Nat.max(U32.to_nat(Lg.St.next(s2)), fc),
          Nat.max(U32.to_nat(Lg.St.next(s1)), fc), hw23,
          st.nat_max_lub(U32.to_nat(Lg.St.next(s2)), fc, Nat.max(U32.to_nat(Lg.St.next(s1)), fc),
            hw12, st.nat_max_le_r(U32.to_nat(Lg.St.next(s1)), fc)))
      K.bool.and_i(Nat.is_le(List.length(&2, U32, L3), cap) && R.Hw(s1, s3, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(s3), R.Stat(s1)),
        K.bool.and_i(Nat.is_le(List.length(&2, U32, L3), cap), R.Hw(s1, s3, Hp.Cx.fi(x), cap), hl3, hw13),
        st.nat_le_trans(R.Stat(s3), R.Stat(s2), R.Stat(s1), hs23, hs12))

def st.CapOk(L: List<&2, U32>, bd: SS.Bound) -> Data:
  match bd:
    case SS.Bound.any{}:
      Unit
    case SS.Bound.fin{_, _, +cap}:
      {Nat.is_le(List.length(&2, U32, L), cap) == True{} : Bool}

def st.memok_refl(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, bd: SS.Bound,
  +hcap: st.CapOk(L, bd)) ->
  {SS.MemOk(x, st, st, L, bd) == True{} : Bool}:
  match bd:
    case SS.Bound.any{}:
      st.nat_le_refl(R.Stat(st))
    case SS.Bound.fin{_, _, +cap}:
      K.bool.and_i(Nat.is_le(List.length(&2, U32, L), cap) && R.Hw(st, st, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(st), R.Stat(st)),
        K.bool.and_i(Nat.is_le(List.length(&2, U32, L), cap), R.Hw(st, st, Hp.Cx.fi(x), cap),
          hcap, st.nat_max_le_l(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), cap))),
        st.nat_le_refl(R.Stat(st)))

def st.nat_is_pos(z: Nat) -> Bool:
  match z:
    case 0n:
      False{}
    case 1n+_:
      True{}

def st.maybe_is_some(-A: Data, z: Maybe<&2, A>) -> Bool:
  match z:
    case None{}:
      False{}
    case Some{_}:
      True{}

def st.from_some0(-A: Data, m: Maybe<A>, d: A) -> A:
  match m:
    case None{}:
      d
    case Some{a}:
      a

def st.maybe_is_some0(-A: Data, z: Maybe<A>) -> Bool:
  match z:
    case None{}:
      False{}
    case Some{_}:
      True{}

def st.compiled_ar(c: Cg.Cg.Compiled) -> Nat:
  match c:
    case Cg.Cg.Compiled{_, a}:
      a

def st.nat_lt_irrefl(a: Nat) -> {Nat.is_lt(a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      st.nat_lt_irrefl(p)

def st.nat_eq_add3(a: Nat) -> {Nat.is_eq(3n+a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      st.nat_eq_add3(p)

def st.nat_eq_add3_r(a: Nat) -> {Nat.is_eq(a, 3n+a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      st.nat_eq_add3_r(p)

def st.nat_eq_3_2(a: Nat) -> {Nat.is_eq(3n+a, 2n+a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      st.nat_eq_3_2(p)

def st.or_elim(-A: Type, -B: Type, -C: Type, x: Or(A, B), fl: A -> C, fr: B -> C) -> C:
  match x:
    case Inl{a}:
      fl(a)
    case Inr{b}:
      fr(b)

# a case on an Or that passes the resource r to the branch taken
def st.or_elim_r(-A: Type, -B: Type, -R: Type, -C: Type, r: R, x: Or(A, B), fl: R -> A -> C, fr: R -> B -> C) -> C:
  match x:
    case Inl{a}:
      fl(r, a)
    case Inr{b}:
      fr(r, b)

def st.fst(-A: Type, -B: Type, p: A & B) -> A:
  (x, _) = p
  x

def st.snd(-A: Type, -B: Type, p: A & B) -> B:
  (_, y) = p
  y

def st.pair_elim(-A: Type, -B: Type, -C: Type, p: A & B, f: A -> B -> C) -> C:
  (x, y) = p
  f(x, y)

def st.sig_elim(-A: Data, -B: A -> Type, -C: Type, p: &x:A -> B(x), f: @+x:A -> B(x) -> C) -> C:
  (+x, y) = p
  f(x, y)

def st.st_set_nregs(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.nregs(Lg.St.set(st, r, v)) == Lg.St.nregs(st) : Nat}:
  match st:
    case Cr.Cir.State{regs, _, _, _, _, _, _, _, _, _, _}:
      st.regs_set_len(regs, r, v)

def st.same_fixed_set_r(+st0: Cr.Cir.State, s: Cr.Cir.State, +r: Nat, +v: U32,
  +h: {SS.SameFixed(st0, s) == True{} : Bool}) -> {SS.SameFixed(st0, Lg.St.set(s, r, v)) == True{} : Bool}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def st.img_agree_set_r(+x: Hp.Cx, +c0: Cr.Cir.Cells, s: Cr.Cir.State, +r: Nat, +v: U32,
  +h: {I.ImgOK.agree(x, c0, Lg.St.cells(s)) == True{} : Bool}) -> {I.ImgOK.agree(x, c0, Lg.St.cells(Lg.St.set(s, r, v))) == True{} : Bool}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def st.memok_set_r(+x: Hp.Cx, +st0: Cr.Cir.State, s: Cr.Cir.State, +r: Nat, +v: U32, +L: List<&2, U32>, bd: SS.Bound,
  +h: {SS.MemOk(x, st0, s, L, bd) == True{} : Bool}) -> {SS.MemOk(x, st0, Lg.St.set(s, r, v), L, bd) == True{} : Bool}:
  match s bd:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} SS.Bound.any{}:
      h
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} SS.Bound.fin{_, _, _}:
      h

def st.memok_set_l(+x: Hp.Cx, s: Cr.Cir.State, +r: Nat, +v: U32, +s3: Cr.Cir.State, +L: List<&2, U32>, bd: SS.Bound,
  +h: {SS.MemOk(x, Lg.St.set(s, r, v), s3, L, bd) == True{} : Bool}) -> {SS.MemOk(x, s, s3, L, bd) == True{} : Bool}:
  match s bd:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} SS.Bound.any{}:
      h
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} SS.Bound.fin{_, _, _}:
      h

def st.hfa_set2_l(+x: Hp.Cx, st: Cr.Cir.State, +r1: Nat, +v1: U32, +r2: Nat, +v2: U32, +st3: Cr.Cir.State,
  +h: {SS.SameFixed(Lg.St.set(Lg.St.set(st, r1, v1), r2, v2), st3) &&
    I.ImgOK.agree(x, Lg.St.cells(Lg.St.set(Lg.St.set(st, r1, v1), r2, v2)), Lg.St.cells(st3)) == True{} : Bool}) ->
  {SS.SameFixed(st, st3) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st3)) == True{} : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def st.nat_le_succ_to_lt(a: Nat, +b: Nat, +h: {Nat.is_le(1n+a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case _ 0n:
      K.bool.ff({Nat.is_lt(a, 0n) == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+ap 1n+bp:
      st.nat_le_succ_to_lt(ap, bp, h)

def st.and3_r(a: Bool, -b: Bool, -c: Bool, +h: {Bool.and(Bool.and(a, b), c) == True{} : Bool}) ->
  {Bool.and(a, Bool.and(b, c)) == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      h

def st.and3_l(a: Bool, -b: Bool, -c: Bool, +h: {Bool.and(a, Bool.and(b, c)) == True{} : Bool}) ->
  {Bool.and(Bool.and(a, b), c) == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      h

def st.nat_lt_le(+a: Nat, +b: Nat, +c: Nat,
  +h1: {Nat.is_le(1n+a, b) == True{} : Bool}, +h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_lt(a, c) == True{} : Bool}:
  st.nat_le_succ_to_lt(a, c, st.nat_le_trans(1n+a, b, c, h1, h2))

def st.param_rts_with_set(+st: Cr.Cir.State, +r: Nat, +v: U32, args: List<&2, El.Arg>, +i: Nat,
  +hr: {Nat.is_le(Nat.add(i, List.length(&2, El.Arg, args)), r) == True{} : Bool}) ->
  {SS.ParamRts.go(Lg.St.set(st, r, v), args, i) == SS.ParamRts.go(st, args, i) : List<&2, Hp.Rt>}:
  match args:
    case Nil{}:
      {==}
    case Con{El.Arg{_, +t}, +rest}:
      +hle : {Nat.is_le(1n+i, r) == True{} : Bool} =
        st.nat_le_trans(1n+i, Nat.add(i, 1n+List.length(&2, El.Arg, rest)), r,
          %Equal.sym(Nat, Nat.add(i, 1n+List.length(&2, El.Arg, rest)), 1n+Nat.add(i, List.length(&2, El.Arg, rest)),
            N.add_succ_r(i, List.length(&2, El.Arg, rest))) : {Nat.is_le(1n+i, _) == True{} : Bool}
          st.nat_le_add_r(i, List.length(&2, El.Arg, rest)), hr)
      +hlt = st.nat_le_succ_to_lt(i, r, hle)
      +hne : {Nat.is_eq(r, i) == False{} : Bool} =
        K.bool.case(Nat.is_eq(r, i), {Nat.is_eq(r, i) == False{} : Bool},
          +heq =>
            +er = K.nat.is_eq_ok(r, i, heq)
            +hself : {Nat.is_lt(i, i) == True{} : Bool} = (%er : {Nat.is_lt(i, _) == True{} : Bool}; hlt)
            K.bool.tf2({Nat.is_eq(r, i) == False{} : Bool}, Nat.is_lt(i, i), hself, st.nat_lt_irrefl(i)),
          +hn => hn)
      +eh = st.st_set_reg_miss(st, r, i, v, hne)
      +hr2 : {Nat.is_le(Nat.add(1n+i, List.length(&2, El.Arg, rest)), r) == True{} : Bool} =
        %N.add_succ_r(i, List.length(&2, El.Arg, rest)) : {Nat.is_le(_, r) == True{} : Bool}
        hr
      +et = st.param_rts_with_set(st, r, v, rest, 1n+i, hr2)
      %Equal.sym(U32, Lg.St.reg(Lg.St.set(st, r, v), i), Lg.St.reg(st, i), eh) :
        {Con{Hp.Rt{_, 0n, t}, SS.ParamRts.go(Lg.St.set(st, r, v), rest, 1n+i)} ==
          Con{Hp.Rt{Lg.St.reg(st, i), 0n, t}, SS.ParamRts.go(st, rest, 1n+i)} : List<&2, Hp.Rt>}
      Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{Lg.St.reg(st, i), 0n, t}, z},
        SS.ParamRts.go(Lg.St.set(st, r, v), rest, 1n+i), SS.ParamRts.go(st, rest, 1n+i), et)

# =============================================================================
# Section 1: Unified Exec Combinators (nop, set, seq, if, when, switch, while, call)
# =============================================================================

def st.safe_nop(fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State,
  -Q: Cr.Cir.State -> Type, q: Q(st)) ->
  SS.Safe.ok(Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.nop(), st), Q):
  match fuel:
    case 0n:
      q
    case 1n+_:
      q

def st.exec.nop(+x: Hp.Cx, bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State,
  -Q: Cr.Cir.State -> Type, q: Q(st)) -> SS.Exec(x, bd, funcs, Mc.M.nop(), st, Q):
  match bd:
    case SS.Bound.any{}:
      fuel => st.safe_nop(fuel, funcs, st, Q, q)
    case SS.Bound.fin{_, _, _}:
      (0n, q)

def st.safe_wk_out(o: Cr.Cir.Out, -Q1: Cr.Cir.State -> Type, -Q2: Cr.Cir.State -> Type,
  f: @s:Cr.Cir.State -> Q1(s) -> Q2(s), h: SS.Safe.ok(o, Q1)) -> SS.Safe.ok(o, Q2):
  match o:
    case Cr.Cir.Out.next{s}:
      f(s, h)
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      h
    case Cr.Cir.Out.halt{_, _}:
      h
    case Cr.Cir.Out.trap{}:
      h

def st.exec.wk(+x: Hp.Cx, bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt,
  +st: Cr.Cir.State, -Q1: Cr.Cir.State -> Type, -Q2: Cr.Cir.State -> Type,
  f: @s2:Cr.Cir.State -> Q1(s2) -> Q2(s2), h: SS.Exec(x, bd, funcs, s, st, Q1)) ->
  SS.Exec(x, bd, funcs, s, st, Q2):
  match bd:
    case SS.Bound.any{}:
      fuel => st.safe_wk_out(Cr.Cir.exec.go(fuel, funcs, True{}, s, st), Q1, Q2, f, h(fuel))
    case SS.Bound.fin{_, _, +cap}:
      Lg.tot.wk.go(funcs, True{}, s, st, I.Cells.bytes(Hp.Cx.fi(x), cap), I.Cells.bytes(Hp.Cx.fi(x), cap),
        Q1, Q2, Lg.No, Lg.No, st.nat_le_refl(I.Cells.bytes(Hp.Cx.fi(x), cap)), f, _ => _ => e => e, h)

def st.exec_set_ok(+r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +v: U32,
  +he: {Cr.Cir.eval.in(True{}, e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Cr.Cir.exec.set(r, Cr.Cir.eval.in(True{}, e, st), st) == Cr.Cir.Out.next{Lg.St.set(st, r, v)} : Cr.Cir.Out}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, e, s0), Some{v}, he) :
        {Cr.Cir.exec.set(r, _, s0) == Cr.Cir.Out.next{Lg.St.set(s0, r, v)} : Cr.Cir.Out}
      %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hr) :
        {Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, v), s0) == Cr.Cir.Out.next{Lg.St.set(s0, r, v)} : Cr.Cir.Out}
      {==}

def st.exec_set_fuel(fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.set{r, e}, st) == Cr.Cir.exec.set(r, Cr.Cir.eval.in(True{}, e, st), st) : Cr.Cir.Out}:
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

def st.exec.set(+x: Hp.Cx, bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr,
  +st: Cr.Cir.State, +v: U32, -Q: Cr.Cir.State -> Type,
  +he: {Cr.Cir.eval.in(True{}, e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  q: Q(Lg.St.set(st, r, v))) -> SS.Exec(x, bd, funcs, Cr.Cir.Stmt.set{r, e}, st, Q):
  match bd:
    case SS.Bound.any{}:
      +es = st.exec_set_ok(r, e, st, v, he, hr)
      fuel =>
        %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.set{r, e}, st),
          Cr.Cir.Out.next{Lg.St.set(st, r, v)},
          Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.set{r, e}, st),
            Cr.Cir.exec.set(r, Cr.Cir.eval.in(True{}, e, st), st), Cr.Cir.Out.next{Lg.St.set(st, r, v)},
            st.exec_set_fuel(fuel, funcs, r, e, st), es)) : SS.Safe.ok(_, Q)
        q
    case SS.Bound.fin{_, _, +cap}:
      +es = st.exec_set_ok(r, e, st, v, he, hr)
      (0n,
        %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.set(r, Cr.Cir.eval.in(True{}, e, st), st),
          Cr.Cir.Out.next{Lg.St.set(st, r, v)}, es) : Lg.Ok(_, Lg.Lim(st), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No)
        q)

def st.safe_seq_out(o: Cr.Cir.Out, +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +b: Cr.Cir.Stmt,
  -Q: Cr.Cir.State -> Type,
  h: SS.Safe.ok(o, s1 => @+f:Nat -> SS.Safe.ok(Cr.Cir.exec.go(f, funcs, True{}, b, s1), Q))) ->
  SS.Safe.ok(Cr.Cir.exec.then(o, s1 => Cr.Cir.exec.go(fuel, funcs, True{}, b, s1)), Q):
  match o:
    case Cr.Cir.Out.next{s1}:
      h(fuel)
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      h
    case Cr.Cir.Out.halt{_, _}:
      h
    case Cr.Cir.Out.trap{}:
      h

def st.exec_seq_fuel(fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +a: Cr.Cir.Stmt, +b: Cr.Cir.Stmt, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.seq{a, b}, st) ==
    Cr.Cir.exec.then(Cr.Cir.exec.go(fuel, funcs, True{}, a, st), s1 => Cr.Cir.exec.go(fuel, funcs, True{}, b, s1)) : Cr.Cir.Out}:
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

def st.exec.seq(+x: Hp.Cx, bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +a: Cr.Cir.Stmt, +b: Cr.Cir.Stmt,
  +st: Cr.Cir.State, -Q: Cr.Cir.State -> Type,
  h: SS.Exec(x, bd, funcs, a, st, s1 => SS.Exec(x, bd, funcs, b, s1, Q))) ->
  SS.Exec(x, bd, funcs, Cr.Cir.Stmt.seq{a, b}, st, Q):
  match bd:
    case SS.Bound.any{}:
      fuel =>
        %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.seq{a, b}, st),
          Cr.Cir.exec.then(Cr.Cir.exec.go(fuel, funcs, True{}, a, st), s1 => Cr.Cir.exec.go(fuel, funcs, True{}, b, s1)),
          st.exec_seq_fuel(fuel, funcs, a, b, st)) : SS.Safe.ok(_, Q)
        st.safe_seq_out(Cr.Cir.exec.go(fuel, funcs, True{}, a, st), fuel, funcs, b, Q, h(fuel))
    case SS.Bound.fin{_, _, +cap}:
      Lg.tot.seq.go(funcs, True{}, a, b, st, I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No, h)

def st.safe_no_br(o: Cr.Cir.Out, -Q: Cr.Cir.State -> Type, h: SS.Safe.ok(o, Q)) ->
  SS.Safe.ok(Cr.Cir.exec.no_br(o), Q):
  match o:
    case Cr.Cir.Out.next{_}:
      h
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      h
    case Cr.Cir.Out.halt{_, _}:
      h
    case Cr.Cir.Out.trap{}:
      h

def st.exec_if_fuel(fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt,
  +e: Cr.Cir.Stmt, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.if{c, t, e}, st) ==
    Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(True{}, c, st),
      _ => Cr.Cir.exec.go(fuel, funcs, True{}, t, st),
      _ => Cr.Cir.exec.go(fuel, funcs, True{}, e, st))) : Cr.Cir.Out}:
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

def st.safe_if_pick(z: Bool, +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt,
  +st: Cr.Cir.State, -Q: Cr.Cir.State -> Type,
  h: SS.Safe.ok(Cr.Cir.exec.go(fuel, funcs, True{}, Bool.pick(Cr.Cir.Stmt, z, e, t), st), Q)) ->
  SS.Safe.ok(Cr.Cir.exec.no_br(Cr.Cir.exec.if.of(z, _ => Cr.Cir.exec.go(fuel, funcs, True{}, t, st),
    _ => Cr.Cir.exec.go(fuel, funcs, True{}, e, st))), Q):
  match z:
    case True{}:
      st.safe_no_br(Cr.Cir.exec.go(fuel, funcs, True{}, e, st), Q, h)
    case False{}:
      st.safe_no_br(Cr.Cir.exec.go(fuel, funcs, True{}, t, st), Q, h)

def st.exec.if(+x: Hp.Cx, bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr,
  +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +st: Cr.Cir.State, +v: U32, -Q: Cr.Cir.State -> Type,
  +he: {Cr.Cir.eval.in(True{}, c, st) == Some{v} : Maybe<&2, U32>},
  h: SS.Exec(x, bd, funcs, Bool.pick(Cr.Cir.Stmt, U32.is_zero(v), e, t), st, Q)) ->
  SS.Exec(x, bd, funcs, Cr.Cir.Stmt.if{c, t, e}, st, Q):
  match bd:
    case SS.Bound.any{}:
      fuel =>
        %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.if{c, t, e}, st),
          Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(True{}, c, st),
            _ => Cr.Cir.exec.go(fuel, funcs, True{}, t, st),
            _ => Cr.Cir.exec.go(fuel, funcs, True{}, e, st))),
          st.exec_if_fuel(fuel, funcs, c, t, e, st)) : SS.Safe.ok(_, Q)
        %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, c, st), Some{v}, he) :
          SS.Safe.ok(Cr.Cir.exec.no_br(Cr.Cir.exec.if(_,
            _ => Cr.Cir.exec.go(fuel, funcs, True{}, t, st),
            _ => Cr.Cir.exec.go(fuel, funcs, True{}, e, st))), Q)
        st.safe_if_pick(U32.is_zero(v), fuel, funcs, t, e, st, Q, h(fuel))
    case SS.Bound.fin{_, _, +cap}:
      Lg.tot.if.go(funcs, True{}, c, t, e, st, I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No, v, he, h)

# Switch combinator
def st.switch_pick(cases: List<&2, Cr.Cir.Stmt>, d: Nat, other: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  match cases d:
    case Nil{} _:
      other
    case Con{s, _} 0n:
      s
    case Con{_, rest} 1n+p:
      st.switch_pick(rest, p, other)

def st.exec_arm_fuel(fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +inner: Cr.Cir.Stmt, +body: Cr.Cir.Stmt,
  +rem: Nat, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.arm{inner, body, rem}, st) ==
    Cr.Cir.exec.arm(Cr.Cir.exec.go(fuel, funcs, True{}, inner, st), rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, body, t)) : Cr.Cir.Out}:
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

def st.exec_sw_end_fuel(fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +inner: Cr.Cir.Stmt, +other: Cr.Cir.Stmt, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{inner, other}, st) ==
    Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, inner, st), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)) : Cr.Cir.Out}:
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

def st.exec_br_tbl_fuel(fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +e: Cr.Cir.Expr, +n: Nat, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.br_table{e, n}, st) ==
    Cr.Cir.exec.br_table(Cr.Cir.eval.in(True{}, e, st), n, st) : Cr.Cir.Out}:
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

def st.out_pass(o: Cr.Cir.Out) -> Bool:
  match o:
    case Cr.Cir.Out.out_of_memory{}:
      True{}
    case Cr.Cir.Out.not_done{}:
      True{}
    case Cr.Cir.Out.halt{_, _}:
      True{}
    case Cr.Cir.Out.trap{}:
      True{}
    case _:
      False{}

def st.out_not_br(o: Cr.Cir.Out) -> Bool:
  match o:
    case Cr.Cir.Out.br{_, _}:
      False{}
    case _:
      True{}

def st.arm_pass(o: Cr.Cir.Out, +rem: Nat, run_body: Cr.Cir.State -> Cr.Cir.Out,
  +hp: {st.out_pass(o) == True{} : Bool}) -> {Cr.Cir.exec.arm(o, rem, run_body) == o : Cr.Cir.Out}:
  match o:
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.next{s}:
      K.bool.ff({Cr.Cir.exec.arm(Cr.Cir.Out.next{s}, rem, run_body) == Cr.Cir.Out.next{s} : Cr.Cir.Out}, hp)
    case Cr.Cir.Out.br{k, s}:
      K.bool.ff({Cr.Cir.exec.arm(Cr.Cir.Out.br{k, s}, rem, run_body) == Cr.Cir.Out.br{k, s} : Cr.Cir.Out}, hp)

def st.wrap_pass(cases: List<&2, Cr.Cir.Stmt>, +inner: Cr.Cir.Stmt, +rem: Nat, +fuel: Nat,
  +funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.State, +o: Cr.Cir.Out,
  +hp: {st.out_pass(o) == True{} : Bool},
  +hi: {Cr.Cir.exec.go(fuel, funcs, True{}, inner, s) == o : Cr.Cir.Out}) ->
  {Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.switch.wrap(cases, inner, rem), s) == o : Cr.Cir.Out}:
  match cases:
    case Nil{}:
      hi
    case Con{+cs, +rest}:
      +ha : {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.arm{inner, cs, rem}, s) == o : Cr.Cir.Out} =
        Equal.trans(Cr.Cir.Out,
          Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.arm{inner, cs, rem}, s),
          Cr.Cir.exec.arm(o, rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, cs, t)), o,
          Equal.trans(Cr.Cir.Out,
            Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.arm{inner, cs, rem}, s),
            Cr.Cir.exec.arm(Cr.Cir.exec.go(fuel, funcs, True{}, inner, s), rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, cs, t)),
            Cr.Cir.exec.arm(o, rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, cs, t)),
            st.exec_arm_fuel(fuel, funcs, inner, cs, rem, s),
            Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm(z, rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, cs, t)),
              Cr.Cir.exec.go(fuel, funcs, True{}, inner, s), o, hi)),
          st.arm_pass(o, rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, cs, t), hp))
      st.wrap_pass(rest, Cr.Cir.Stmt.arm{inner, cs, rem}, Nat.sub(rem, 1n), fuel, funcs, s, o, hp, ha)

def st.wrap_bubble(cases: List<&2, Cr.Cir.Stmt>, +inner: Cr.Cir.Stmt, +rem: Nat, +fuel: Nat,
  +funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.State, +s2: Cr.Cir.State,
  +hi: {Cr.Cir.exec.go(fuel, funcs, True{}, inner, s) == Cr.Cir.Out.br{List.length(&2, Cr.Cir.Stmt, cases), s2} : Cr.Cir.Out}) ->
  {Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.switch.wrap(cases, inner, rem), s) == Cr.Cir.Out.br{0n, s2} : Cr.Cir.Out}:
  match cases:
    case Nil{}:
      hi
    case Con{+cs, +rest}:
      +ha : {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.arm{inner, cs, rem}, s) ==
          Cr.Cir.Out.br{List.length(&2, Cr.Cir.Stmt, rest), s2} : Cr.Cir.Out} =
        Equal.trans(Cr.Cir.Out,
          Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.arm{inner, cs, rem}, s),
          Cr.Cir.exec.arm(Cr.Cir.exec.go(fuel, funcs, True{}, inner, s), rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, cs, t)),
          Cr.Cir.Out.br{List.length(&2, Cr.Cir.Stmt, rest), s2},
          st.exec_arm_fuel(fuel, funcs, inner, cs, rem, s),
          (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, inner, s),
            Cr.Cir.Out.br{1n+List.length(&2, Cr.Cir.Stmt, rest), s2}, hi) :
            {Cr.Cir.exec.arm(_, rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, cs, t)) ==
              Cr.Cir.Out.br{List.length(&2, Cr.Cir.Stmt, rest), s2} : Cr.Cir.Out}; {==}))
      st.wrap_bubble(rest, Cr.Cir.Stmt.arm{inner, cs, rem}, Nat.sub(rem, 1n), fuel, funcs, s, s2, ha)

def st.exit_block_not_br(o: Cr.Cir.Out, +hn: {st.out_not_br(o) == True{} : Bool}) ->
  {Cr.Cir.exec.exit_block(o) == o : Cr.Cir.Out}:
  match o:
    case Cr.Cir.Out.next{_}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.br{k, s}:
      K.bool.ff({Cr.Cir.exec.exit_block(Cr.Cir.Out.br{k, s}) == Cr.Cir.Out.br{k, s} : Cr.Cir.Out}, hn)

def st.switch_arm0_go(o: Cr.Cir.Out, +rest: List<&2, Cr.Cir.Stmt>, +arm_st: Cr.Cir.Stmt, +other: Cr.Cir.Stmt,
  +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.State,
  +hn: {st.out_not_br(o) == True{} : Bool},
  +harm: {Cr.Cir.exec.go(fuel, funcs, True{}, arm_st, s) == Cr.Cir.exec.arm.after(o, 1n+List.length(&2, Cr.Cir.Stmt, rest)) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.go(fuel, funcs, True{},
    Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest)), other}, s) == o : Cr.Cir.Out}:
  match o:
    case Cr.Cir.Out.next{+s2}:
      +wrap_st = Mc.M.switch.wrap(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest))
      +hw = st.wrap_bubble(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest), fuel, funcs, s, s2, harm)
      Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{wrap_st, other}, s),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, s), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
        Cr.Cir.Out.next{s2},
        st.exec_sw_end_fuel(fuel, funcs, wrap_st, other, s),
        (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, s), Cr.Cir.Out.br{0n, s2}, hw) :
          {Cr.Cir.exec.switch_end(_, t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)) == Cr.Cir.Out.next{s2} : Cr.Cir.Out}; {==}))
    case Cr.Cir.Out.out_of_memory{}:
      +wrap_st = Mc.M.switch.wrap(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest))
      +hw = st.wrap_pass(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest), fuel, funcs, s, Cr.Cir.Out.out_of_memory{}, {==}, harm)
      Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{wrap_st, other}, s),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, s), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
        Cr.Cir.Out.out_of_memory{},
        st.exec_sw_end_fuel(fuel, funcs, wrap_st, other, s),
        (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, s), Cr.Cir.Out.out_of_memory{}, hw) :
          {Cr.Cir.exec.switch_end(_, t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}; {==}))
    case Cr.Cir.Out.not_done{}:
      +wrap_st = Mc.M.switch.wrap(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest))
      +hw = st.wrap_pass(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest), fuel, funcs, s, Cr.Cir.Out.not_done{}, {==}, harm)
      Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{wrap_st, other}, s),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, s), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
        Cr.Cir.Out.not_done{},
        st.exec_sw_end_fuel(fuel, funcs, wrap_st, other, s),
        (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, s), Cr.Cir.Out.not_done{}, hw) :
          {Cr.Cir.exec.switch_end(_, t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)) == Cr.Cir.Out.not_done{} : Cr.Cir.Out}; {==}))
    case Cr.Cir.Out.halt{+sc, +sh}:
      +wrap_st = Mc.M.switch.wrap(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest))
      +hw = st.wrap_pass(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest), fuel, funcs, s, Cr.Cir.Out.halt{sc, sh}, {==}, harm)
      Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{wrap_st, other}, s),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, s), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
        Cr.Cir.Out.halt{sc, sh},
        st.exec_sw_end_fuel(fuel, funcs, wrap_st, other, s),
        (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, s), Cr.Cir.Out.halt{sc, sh}, hw) :
          {Cr.Cir.exec.switch_end(_, t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)) == Cr.Cir.Out.halt{sc, sh} : Cr.Cir.Out}; {==}))
    case Cr.Cir.Out.trap{}:
      +wrap_st = Mc.M.switch.wrap(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest))
      +hw = st.wrap_pass(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest), fuel, funcs, s, Cr.Cir.Out.trap{}, {==}, harm)
      Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{wrap_st, other}, s),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, s), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
        Cr.Cir.Out.trap{},
        st.exec_sw_end_fuel(fuel, funcs, wrap_st, other, s),
        (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, s), Cr.Cir.Out.trap{}, hw) :
          {Cr.Cir.exec.switch_end(_, t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)) == Cr.Cir.Out.trap{} : Cr.Cir.Out}; {==}))
    case Cr.Cir.Out.br{+k, +sb}:
      +wrap_st = Mc.M.switch.wrap(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest))
      K.bool.ff({Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{wrap_st, other}, s) == Cr.Cir.Out.br{k, sb} : Cr.Cir.Out}, hn)

def st.switch_arm0_out(+o: Cr.Cir.Out, +cs: Cr.Cir.Stmt, +rest: List<&2, Cr.Cir.Stmt>, +inner: Cr.Cir.Stmt,
  +other: Cr.Cir.Stmt, +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.State,
  +hn: {st.out_not_br(o) == True{} : Bool},
  +hi: {Cr.Cir.exec.go(fuel, funcs, True{}, inner, s) == Cr.Cir.Out.next{s} : Cr.Cir.Out},
  +ho: {Cr.Cir.exec.go(fuel, funcs, True{}, cs, s) == o : Cr.Cir.Out}) ->
  {Cr.Cir.exec.go(fuel, funcs, True{},
    Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, cs, 1n+List.length(&2, Cr.Cir.Stmt, rest)}, List.length(&2, Cr.Cir.Stmt, rest)), other}, s) == o : Cr.Cir.Out}:
  +rem : Nat = 1n+List.length(&2, Cr.Cir.Stmt, rest)
  +arm_st : Cr.Cir.Stmt = Cr.Cir.Stmt.arm{inner, cs, rem}
  +harm : {Cr.Cir.exec.go(fuel, funcs, True{}, arm_st, s) == Cr.Cir.exec.arm.after(o, rem) : Cr.Cir.Out} =
    Equal.trans(Cr.Cir.Out,
      Cr.Cir.exec.go(fuel, funcs, True{}, arm_st, s),
      Cr.Cir.exec.arm(Cr.Cir.exec.go(fuel, funcs, True{}, inner, s), rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, cs, t)),
      Cr.Cir.exec.arm.after(o, rem),
      st.exec_arm_fuel(fuel, funcs, inner, cs, rem, s),
      (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, inner, s), Cr.Cir.Out.next{s}, hi) :
        {Cr.Cir.exec.arm(_, rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, cs, t)) == Cr.Cir.exec.arm.after(o, rem) : Cr.Cir.Out}
       Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm.after(z, rem), Cr.Cir.exec.go(fuel, funcs, True{}, cs, s), o, ho)))
  st.switch_arm0_go(o, rest, arm_st, other, fuel, funcs, s, hn, harm)

def st.arm_br_depth(dp: Nat, +rem: Nat, +s: Cr.Cir.State, f: Cr.Cir.State -> Cr.Cir.Out) ->
  {Cr.Cir.exec.arm(Cr.Cir.Out.br{dp, s}, rem, f) == Cr.Cir.exec.br_depth(dp, s) : Cr.Cir.Out}:
  match dp:
    case 0n:
      {==}
    case 1n+_:
      {==}

def st.switch_wrap_go(
  cases: List<&2, Cr.Cir.Stmt>, d: Nat, +inner: Cr.Cir.Stmt, +other: Cr.Cir.Stmt,
  +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.State,
  +hd: {Nat.is_le(d, List.length(&2, Cr.Cir.Stmt, cases)) == True{} : Bool},
  +hi: {Cr.Cir.exec.go(fuel, funcs, True{}, inner, s) == Cr.Cir.exec.br_depth(d, s) : Cr.Cir.Out},
  +hn: {st.out_not_br(Cr.Cir.exec.go(fuel, funcs, True{}, st.switch_pick(cases, d, other), s)) == True{} : Bool}
) -> {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(cases, inner, List.length(&2, Cr.Cir.Stmt, cases)), other}, s) ==
      Cr.Cir.exec.go(fuel, funcs, True{}, st.switch_pick(cases, d, other), s) : Cr.Cir.Out}:
  match cases d:
    case Nil{} 0n:
      Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{inner, other}, s),
        Cr.Cir.exec.exit_block(Cr.Cir.exec.go(fuel, funcs, True{}, other, s)),
        Cr.Cir.exec.go(fuel, funcs, True{}, other, s),
        Equal.trans(Cr.Cir.Out,
          Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{inner, other}, s),
          Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, inner, s), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
          Cr.Cir.exec.exit_block(Cr.Cir.exec.go(fuel, funcs, True{}, other, s)),
          st.exec_sw_end_fuel(fuel, funcs, inner, other, s),
          (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, inner, s), Cr.Cir.Out.next{s}, hi) :
            {Cr.Cir.exec.switch_end(_, t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)) ==
              Cr.Cir.exec.exit_block(Cr.Cir.exec.go(fuel, funcs, True{}, other, s)) : Cr.Cir.Out}; {==})),
        st.exit_block_not_br(Cr.Cir.exec.go(fuel, funcs, True{}, other, s), hn))
    case Nil{} 1n+_:
      K.bool.ff({Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{inner, other}, s) ==
        Cr.Cir.exec.go(fuel, funcs, True{}, other, s) : Cr.Cir.Out}, hd)
    case Con{+cs, +rest} 0n:
      %Equal.sym(Nat, Nat.sub(List.length(&2, Cr.Cir.Stmt, rest), 0n), List.length(&2, Cr.Cir.Stmt, rest),
        st.nat_sub_zero(List.length(&2, Cr.Cir.Stmt, rest))) :
        {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, cs, 1n+List.length(&2, Cr.Cir.Stmt, rest)}, _), other}, s) ==
         Cr.Cir.exec.go(fuel, funcs, True{}, cs, s) : Cr.Cir.Out}
      st.switch_arm0_out(Cr.Cir.exec.go(fuel, funcs, True{}, cs, s), cs, rest, inner, other, fuel, funcs, s, hn, hi, {==})
    case Con{+cs, +rest} 1n++dp:
      +rem : Nat = 1n+List.length(&2, Cr.Cir.Stmt, rest)
      +arm_st : Cr.Cir.Stmt = Cr.Cir.Stmt.arm{inner, cs, rem}
      +ha : {Cr.Cir.exec.go(fuel, funcs, True{}, arm_st, s) == Cr.Cir.exec.br_depth(dp, s) : Cr.Cir.Out} =
        Equal.trans(Cr.Cir.Out,
          Cr.Cir.exec.go(fuel, funcs, True{}, arm_st, s),
          Cr.Cir.exec.arm(Cr.Cir.exec.go(fuel, funcs, True{}, inner, s), rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, cs, t)),
          Cr.Cir.exec.br_depth(dp, s),
          st.exec_arm_fuel(fuel, funcs, inner, cs, rem, s),
          (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, inner, s), Cr.Cir.Out.br{dp, s}, hi) :
            {Cr.Cir.exec.arm(_, rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, cs, t)) == Cr.Cir.exec.br_depth(dp, s) : Cr.Cir.Out}
           st.arm_br_depth(dp, rem, s, t => Cr.Cir.exec.go(fuel, funcs, True{}, cs, t))))
      %Equal.sym(Nat, Nat.sub(List.length(&2, Cr.Cir.Stmt, rest), 0n), List.length(&2, Cr.Cir.Stmt, rest),
        st.nat_sub_zero(List.length(&2, Cr.Cir.Stmt, rest))) :
        {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, arm_st, _), other}, s) ==
         Cr.Cir.exec.go(fuel, funcs, True{}, st.switch_pick(rest, dp, other), s) : Cr.Cir.Out}
      st.switch_wrap_go(rest, dp, arm_st, other, fuel, funcs, s, hd, ha, hn)

def st.br_table_target_le(n: Nat, +v: U32, +acc: Nat) ->
  {Nat.is_le(Cr.Cir.br_table.target(n, v, acc), Nat.add(n, acc)) == True{} : Bool}:
  match n:
    case 0n:
      st.nat_le_refl(acc)
    case 1n++p:
      K.bool.case(U32.is_zero(v),
        {Nat.is_le(Bool.pick(Nat, U32.is_zero(v), acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)), 1n+Nat.add(p, acc)) == True{} : Bool},
        +hz =>
          %Equal.sym(Bool, U32.is_zero(v), True{}, hz) :
            {Nat.is_le(Bool.pick(Nat, _, acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)), 1n+Nat.add(p, acc)) == True{} : Bool}
          st.nat_le_succ_r(acc, Nat.add(p, acc), st.nat_le_add_l(p, acc)),
        +hnz =>
          %Equal.sym(Bool, U32.is_zero(v), False{}, hnz) :
            {Nat.is_le(Bool.pick(Nat, _, acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)), 1n+Nat.add(p, acc)) == True{} : Bool}
          %N.add_succ_r(p, acc) :
            {Nat.is_le(Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc), _) == True{} : Bool}
          st.br_table_target_le(p, U32.sub(v, 1), 1n+acc))

def st.safe_not_br_cont(o: Cr.Cir.Out, -Q: Cr.Cir.State -> Type, -R: Type,
  h: SS.Safe.ok(o, Q), f: {st.out_not_br(o) == True{} : Bool} -> SS.Safe.ok(o, Q) -> R) -> R:
  match o:
    case Cr.Cir.Out.next{_}:
      f({==}, h)
    case Cr.Cir.Out.out_of_memory{}:
      f({==}, h)
    case Cr.Cir.Out.not_done{}:
      f({==}, h)
    case Cr.Cir.Out.halt{_, _}:
      Empty.absurd(R, h)
    case Cr.Cir.Out.trap{}:
      Empty.absurd(R, h)
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(R, h)

def st.ok_not_br_cont(o: Cr.Cir.Out, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type, -R: Type,
  h: Lg.Ok(o, lim, b, Q, Lg.No), f: {st.out_not_br(o) == True{} : Bool} -> Lg.Ok(o, lim, b, Q, Lg.No) -> R) -> R:
  match o:
    case Cr.Cir.Out.next{_}:
      f({==}, h)
    case Cr.Cir.Out.out_of_memory{}:
      f({==}, h)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(R, h)
    case Cr.Cir.Out.halt{_, _}:
      Empty.absurd(R, h)
    case Cr.Cir.Out.trap{}:
      Empty.absurd(R, h)
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(R, h)

def st.exec.switch(
  +x: Hp.Cx, bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>,
  +e: Cr.Cir.Expr, +cases: List<&2, Cr.Cir.Stmt>, +other: Cr.Cir.Stmt,
  +s: Cr.Cir.State, +v: U32, -Q: Cr.Cir.State -> Type,
  +he: {Cr.Cir.eval.in(True{}, e, s) == Some{v} : Maybe<&2, U32>},
  h: SS.Exec(x, bd, funcs, st.switch_pick(cases, Cr.Cir.br_table.target(List.length(&2, Cr.Cir.Stmt, cases), v, 0n), other), s, Q)
) -> SS.Exec(x, bd, funcs, Mc.M.switch(e, cases, other), s, Q):
  match bd:
    case SS.Bound.any{}:
      +n = List.length(&2, Cr.Cir.Stmt, cases)
      +d = Cr.Cir.br_table.target(n, v, 0n)
      +hd : {Nat.is_le(d, n) == True{} : Bool} =
        %st.nat_add_zero(n) : {Nat.is_le(d, _) == True{} : Bool}
        st.br_table_target_le(n, v, 0n)
      fuel =>
        +hi : {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.br_table{e, n}, s) == Cr.Cir.exec.br_depth(d, s) : Cr.Cir.Out} =
          Equal.trans(Cr.Cir.Out,
            Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.br_table{e, n}, s),
            Cr.Cir.exec.br_table(Cr.Cir.eval.in(True{}, e, s), n, s),
            Cr.Cir.exec.br_depth(d, s),
            st.exec_br_tbl_fuel(fuel, funcs, e, n, s),
            (%Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, e, s), Some{v}, he) :
              {Cr.Cir.exec.br_table(_, n, s) == Cr.Cir.exec.br_depth(d, s) : Cr.Cir.Out}; {==}))
        st.safe_not_br_cont(Cr.Cir.exec.go(fuel, funcs, True{}, st.switch_pick(cases, d, other), s), Q,
          SS.Safe.ok(Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.switch(e, cases, other), s), Q),
          h(fuel),
          +hn => hf =>
            +esw = st.switch_wrap_go(cases, d, Cr.Cir.Stmt.br_table{e, n}, other, fuel, funcs, s, hd, hi, hn)
            %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.switch(e, cases, other), s),
              Cr.Cir.exec.go(fuel, funcs, True{}, st.switch_pick(cases, d, other), s), esw) : SS.Safe.ok(_, Q)
            hf)
    case SS.Bound.fin{_, _, +cap}:
      (+fuel, hf0) = h
      +n = List.length(&2, Cr.Cir.Stmt, cases)
      +d = Cr.Cir.br_table.target(n, v, 0n)
      +hd : {Nat.is_le(d, n) == True{} : Bool} =
        %st.nat_add_zero(n) : {Nat.is_le(d, _) == True{} : Bool}
        st.br_table_target_le(n, v, 0n)
      +hi : {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.br_table{e, n}, s) == Cr.Cir.exec.br_depth(d, s) : Cr.Cir.Out} =
        Equal.trans(Cr.Cir.Out,
          Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.br_table{e, n}, s),
          Cr.Cir.exec.br_table(Cr.Cir.eval.in(True{}, e, s), n, s),
          Cr.Cir.exec.br_depth(d, s),
          st.exec_br_tbl_fuel(fuel, funcs, e, n, s),
          (%Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, e, s), Some{v}, he) :
            {Cr.Cir.exec.br_table(_, n, s) == Cr.Cir.exec.br_depth(d, s) : Cr.Cir.Out}; {==}))
      st.ok_not_br_cont(Cr.Cir.exec.go(fuel, funcs, True{}, st.switch_pick(cases, d, other), s), Lg.Lim(s),
        I.Cells.bytes(Hp.Cx.fi(x), cap), Q,
        Lg.Tot.go(funcs, True{}, Mc.M.switch(e, cases, other), s, I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No),
        hf0,
        +hn => hf =>
          +esw = st.switch_wrap_go(cases, d, Cr.Cir.Stmt.br_table{e, n}, other, fuel, funcs, s, hd, hi, hn)
          (fuel,
            %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.switch(e, cases, other), s),
              Cr.Cir.exec.go(fuel, funcs, True{}, st.switch_pick(cases, d, other), s), esw) :
              Lg.Ok(_, Lg.Lim(s), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No)
            hf))

# While combinators (safe for Bound.any, strong-induction measure for Bound.fin)
def st.safe_then_out(o: Cr.Cir.Out, -k: Cr.Cir.State -> Cr.Cir.Out, -Q: Cr.Cir.State -> Type,
  h: SS.Safe.ok(o, s1 => SS.Safe.ok(k(s1), Q))) ->
  SS.Safe.ok(Cr.Cir.exec.then(o, k), Q):
  match o:
    case Cr.Cir.Out.next{s1}:
      h
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}
    case Cr.Cir.Out.halt{_, _}:
      Empty.absurd(Empty, h)
    case Cr.Cir.Out.trap{}:
      Empty.absurd(Empty, h)
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(Empty, h)

def st.safe_while_step(
  +fp: Nat, +funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +body: Cr.Cir.Stmt,
  -Inv: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, +s: Cr.Cir.State,
  res: &v:U32 -> {Cr.Cir.eval.in(True{}, c, s) == Some{v} : Maybe<&2, U32>} &
    (({U32.is_zero(v) == True{} : Bool} -> Q(s)) &
     ({U32.is_zero(v) == False{} : Bool} -> @+f:Nat -> SS.Safe.ok(Cr.Cir.exec.go(f, funcs, True{}, body, s), Inv))),
  rec: @t:Cr.Cir.State -> Inv(t) -> SS.Safe.ok(Cr.Cir.exec.go(fp, funcs, True{}, Cr.Cir.Stmt.while{c, body}, t), Q)
) -> SS.Safe.ok(Cr.Cir.exec.go(1n+fp, funcs, True{}, Cr.Cir.Stmt.while{c, body}, s), Q):
  match res:
    case Tuple{+v, Tuple{+hv, Tuple{hdone, hbody}}}:
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, c, s), Some{v}, hv) :
        SS.Safe.ok(Cr.Cir.exec.if(_,
          _ => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(fp, funcs, True{}, body, s)),
            t => Cr.Cir.exec.go(fp, funcs, True{}, Cr.Cir.Stmt.while{c, body}, t)),
          _ => Cr.Cir.Out.next{s}), Q)
      K.bool.case(U32.is_zero(v),
        SS.Safe.ok(Cr.Cir.exec.if.of(U32.is_zero(v),
          _ => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(fp, funcs, True{}, body, s)),
            t => Cr.Cir.exec.go(fp, funcs, True{}, Cr.Cir.Stmt.while{c, body}, t)),
          _ => Cr.Cir.Out.next{s}), Q),
        +hz =>
          %Equal.sym(Bool, U32.is_zero(v), True{}, hz) :
            SS.Safe.ok(Cr.Cir.exec.if.of(_,
              _ => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(fp, funcs, True{}, body, s)),
                t => Cr.Cir.exec.go(fp, funcs, True{}, Cr.Cir.Stmt.while{c, body}, t)),
              _ => Cr.Cir.Out.next{s}), Q)
          hdone(hz),
        +hnz =>
          %Equal.sym(Bool, U32.is_zero(v), False{}, hnz) :
            SS.Safe.ok(Cr.Cir.exec.if.of(_,
              _ => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(fp, funcs, True{}, body, s)),
                t => Cr.Cir.exec.go(fp, funcs, True{}, Cr.Cir.Stmt.while{c, body}, t)),
              _ => Cr.Cir.Out.next{s}), Q)
          st.safe_then_out(Cr.Cir.exec.no_br(Cr.Cir.exec.go(fp, funcs, True{}, body, s)),
            t => Cr.Cir.exec.go(fp, funcs, True{}, Cr.Cir.Stmt.while{c, body}, t), Q,
            st.safe_no_br(Cr.Cir.exec.go(fp, funcs, True{}, body, s),
              t => SS.Safe.ok(Cr.Cir.exec.go(fp, funcs, True{}, Cr.Cir.Stmt.while{c, body}, t), Q),
              st.safe_wk_out(Cr.Cir.exec.go(fp, funcs, True{}, body, s), Inv,
                t => SS.Safe.ok(Cr.Cir.exec.go(fp, funcs, True{}, Cr.Cir.Stmt.while{c, body}, t), Q),
                rec, hbody(hnz, fp)))))

# Additive choice (only one side is ever built)
def st.With(b: Bool, A: Type, B: Type) -> Type:
  match b:
    case True{}:
      A
    case False{}:
      B

# a value of A or of B, by z (additive: only one side is ever built)
def st.with_of(+z: Bool, -A: Type, -B: Type, -R: Type, r: R,
  fa: R -> @+h:{z == True{} : Bool} -> A, fb: R -> @+h:{z == False{} : Bool} -> B) -> st.With(z, A, B):
  match z:
    case True{}:
      fa(r, {==})
    case False{}:
      fb(r, {==})

# a case on z that passes the resource r to the branch taken
def st.bool_case_r(+z: Bool, -R: Type, r: R, -G: Type,
  ft: R -> @+h:{z == True{} : Bool} -> G, ff: R -> @+h:{z == False{} : Bool} -> G) -> G:
  match z:
    case True{}:
      ft(r, {==})
    case False{}:
      ff(r, {==})

def st.lt_zero_absurd(k: Nat, +k2: Nat, +hle: {Nat.is_le(k, 0n) == True{} : Bool}, +hlt: {Nat.is_lt(k2, k) == True{} : Bool}) ->
  Empty:
  match k:
    case 0n:
      match k2:
        case 0n:
          K.bool.ff(Empty, hlt)
        case 1n+_:
          K.bool.ff(Empty, hlt)
    case 1n+_:
      K.bool.ff(Empty, hle)

def st.nat_lt_to_succ_le(a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_le(1n+a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.bool.ff({Nat.is_le(1n, 0n) == True{} : Bool}, h)
    case 1n+ap 0n:
      K.bool.ff({Nat.is_le(2n+ap, 0n) == True{} : Bool}, h)
    case 0n 1n+bp:
      st.nat_le_0(bp)
    case 1n+ap 1n+bp:
      st.nat_lt_to_succ_le(ap, bp, h)

def st.tot_while_step0(
  +k: Nat, +funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +body: Cr.Cir.Stmt, +b: Nat,
  -Inv: Nat -> Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, +s: Cr.Cir.State,
  +hle: {Nat.is_le(k, 0n) == True{} : Bool},
  res: &v:U32 -> {Cr.Cir.eval.in(True{}, c, s) == Some{v} : Maybe<&2, U32>} &
    (({U32.is_zero(v) == True{} : Bool} -> Q(s)) &
     ({U32.is_zero(v) == False{} : Bool} ->
       Lg.Tot.go(funcs, True{}, body, s, b, t => &k2:Nat -> {Nat.is_lt(k2, k) == True{} : Bool} & Inv(k2, t), Lg.No)))
) -> Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.while{c, body}, s, b, Q, Lg.No):
  match res:
    case Tuple{+v, Tuple{+hv, Tuple{hdone, hbody}}}:
      K.bool.case(U32.is_zero(v), Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.while{c, body}, s, b, Q, Lg.No),
        +hz => Lg.tot.while.done.go(funcs, True{}, c, body, s, b, Q, Lg.No, v, hv, hz, hdone(hz)),
        +hnz =>
          Lg.tot.while.step.go(funcs, True{}, c, body, s, b, Q, Lg.No, v, hv, hnz,
            Lg.tot.wk.go(funcs, True{}, body, s, b, b,
              t => &k2:Nat -> {Nat.is_lt(k2, k) == True{} : Bool} & Inv(k2, t),
              t => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.while{c, body}, t, b, Q, Lg.No),
              Lg.No, Lg.No, st.nat_le_refl(b),
              t => p =>
                st.sig_elim(Nat, k2 => {Nat.is_lt(k2, k) == True{} : Bool} & Inv(k2, t),
                  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.while{c, body}, t, b, Q, Lg.No), p,
                  k2 => q2 =>
                    st.pair_elim({Nat.is_lt(k2, k) == True{} : Bool}, Inv(k2, t),
                      Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.while{c, body}, t, b, Q, Lg.No), q2,
                      hlt => ik2 =>
                        Empty.absurd(Inv(k2, t) -> Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.while{c, body}, t, b, Q, Lg.No),
                          st.lt_zero_absurd(k, k2, hle, hlt))(ik2))),
              _ => _ => e => e, hbody(hnz))))

def st.tot_while_step_s(
  +lp: Nat, +k: Nat, +funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +body: Cr.Cir.Stmt, +b: Nat,
  -Inv: Nat -> Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, +s: Cr.Cir.State,
  +hle: {Nat.is_le(k, 1n+lp) == True{} : Bool},
  res: &v:U32 -> {Cr.Cir.eval.in(True{}, c, s) == Some{v} : Maybe<&2, U32>} &
    (({U32.is_zero(v) == True{} : Bool} -> Q(s)) &
     ({U32.is_zero(v) == False{} : Bool} ->
       Lg.Tot.go(funcs, True{}, body, s, b, t => &k2:Nat -> {Nat.is_lt(k2, k) == True{} : Bool} & Inv(k2, t), Lg.No))),
  rec: @+k2:Nat -> @+t:Cr.Cir.State -> {Nat.is_le(k2, lp) == True{} : Bool} -> Inv(k2, t) ->
    Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.while{c, body}, t, b, Q, Lg.No)
) -> Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.while{c, body}, s, b, Q, Lg.No):
  match res:
    case Tuple{+v, Tuple{+hv, Tuple{hdone, hbody}}}:
      K.bool.case(U32.is_zero(v), Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.while{c, body}, s, b, Q, Lg.No),
        +hz => Lg.tot.while.done.go(funcs, True{}, c, body, s, b, Q, Lg.No, v, hv, hz, hdone(hz)),
        +hnz =>
          Lg.tot.while.step.go(funcs, True{}, c, body, s, b, Q, Lg.No, v, hv, hnz,
            Lg.tot.wk.go(funcs, True{}, body, s, b, b,
              t => &k2:Nat -> {Nat.is_lt(k2, k) == True{} : Bool} & Inv(k2, t),
              t => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.while{c, body}, t, b, Q, Lg.No),
              Lg.No, Lg.No, st.nat_le_refl(b),
              t => p =>
                st.sig_elim(Nat, k2 => {Nat.is_lt(k2, k) == True{} : Bool} & Inv(k2, t),
                  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.while{c, body}, t, b, Q, Lg.No), p,
                  k2 => q2 =>
                    st.pair_elim({Nat.is_lt(k2, k) == True{} : Bool}, Inv(k2, t),
                      Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.while{c, body}, t, b, Q, Lg.No), q2,
                      hlt => ik2 => rec(k2, t, st.nat_le_trans(1n+k2, k, 1n+lp, st.nat_lt_to_succ_le(k2, k, hlt), hle), ik2))),
              _ => _ => e => e, hbody(hnz))))

# Call combinator for 2-result compiled Cir.Funcs with oom_zero = True, oom = [0, 0]
def st.call_ret_eq(
  +ar: Nat, +dst0: Nat, +dst1: Nat, +caller_regs: List<&2, U32>, st2: Cr.Cir.State,
  +hc0: {Nat.is_lt(dst0, List.length(&2, U32, caller_regs)) == True{} : Bool},
  +hc1: {Nat.is_lt(dst1, List.length(&2, U32, caller_regs)) == True{} : Bool},
  +hn2: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st2)) == True{} : Bool}
) -> {Cr.Cir.exec.call.ret(
        Cr.Cir.eval.many(True{}, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], st2),
        caller_regs, [dst0, dst1], True{}, st2) ==
      Cr.Cir.exec.call.oom_check(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))),
        st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, caller_regs, dst1, Lg.St.reg(st2, Cg.Cg.r.res(ar))), dst0, Lg.St.reg(st2, Cg.Cg.r.st(ar))))) : Cr.Cir.Out}:
  match st2:
    case Cr.Cir.State{regs2, cells, free, next, first, image, pages, limit, input, out, outn}:
      +s2 : Cr.Cir.State = Cr.Cir.State{regs2, cells, free, next, first, image, pages, limit, input, out, outn}
      +v0 = Lg.St.reg(s2, Cg.Cg.r.st(ar))
      +v1 = Lg.St.reg(s2, Cg.Cg.r.res(ar))
      +h_st_lt : {Nat.is_lt(Cg.Cg.r.st(ar), Lg.St.nregs(s2)) == True{} : Bool} =
        st.nat_lt_le(ar, 7n+ar, Lg.St.nregs(s2), st.nat_le_add_l(6n, 1n+ar), hn2)
      +h_res_lt : {Nat.is_lt(Cg.Cg.r.res(ar), Lg.St.nregs(s2)) == True{} : Bool} =
        st.nat_lt_le(1n+ar, 7n+ar, Lg.St.nregs(s2), st.nat_le_add_l(5n, 2n+ar), hn2)
      +er0 = st.reg_some(s2, Cg.Cg.r.st(ar), h_st_lt)
      +er1 = st.reg_some(s2, Cg.Cg.r.res(ar), h_res_lt)
      +em : {Cr.Cir.eval.many(True{}, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], s2) == Some{[v0, v1]} : Maybe<&2, List<&2, U32>>} =
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(s2, Cg.Cg.r.st(ar)), Some{v0}, er0) :
          {Cr.Cir.eval.many.cons(_, Cr.Cir.eval.many.cons(Lg.Reg(s2, Cg.Cg.r.res(ar)), Some{Nil{}})) == Some{[v0, v1]} : Maybe<&2, List<&2, U32>>}
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(s2, Cg.Cg.r.res(ar)), Some{v1}, er1) :
          {Cr.Cir.eval.many.cons(Some{v0}, Cr.Cir.eval.many.cons(_, Some{Nil{}})) == Some{[v0, v1]} : Maybe<&2, List<&2, U32>>}
        {==}
      +r1 = List.set(&2, U32, caller_regs, dst1, v1)
      +hc0p : {Nat.is_lt(dst0, List.length(&2, U32, r1)) == True{} : Bool} =
        %Equal.sym(Nat, List.length(&2, U32, r1), List.length(&2, U32, caller_regs), st.regs_set_len(caller_regs, dst1, v1)) :
          {Nat.is_lt(dst0, _) == True{} : Bool}
        hc0
      +r2 = List.set(&2, U32, r1, dst0, v0)
      +eset : {Cr.Cir.regs.set_many(caller_regs, [dst0, dst1], [v0, v1]) == Some{r2} : Maybe<&2, List<&2, U32>>} =
        %Equal.sym(Bool, Nat.is_lt(dst1, List.length(&2, U32, caller_regs)), True{}, hc1) :
          {Cr.Cir.regs.set_many.then(Cr.Cir.regs.set.if(_, caller_regs, dst1, v1), dst0, v0) == Some{r2} : Maybe<&2, List<&2, U32>>}
        %Equal.sym(Bool, Nat.is_lt(dst0, List.length(&2, U32, r1)), True{}, hc0p) :
          {Cr.Cir.regs.set.if(_, r1, dst0, v0) == Some{r2} : Maybe<&2, List<&2, U32>>}
        {==}
      %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.eval.many(True{}, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], s2), Some{[v0, v1]}, em) :
        {Cr.Cir.exec.call.ret(_, caller_regs, [dst0, dst1], True{}, s2) == Cr.Cir.exec.call.oom_check(U32.is_zero(v0), st.with_regs(s2, r2)) : Cr.Cir.Out}
      %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.regs.set_many(caller_regs, [dst0, dst1], [v0, v1]), Some{r2}, eset) :
        {Cr.Cir.exec.call.store(_, True{}, [v0, v1], s2) == Cr.Cir.exec.call.oom_check(U32.is_zero(v0), st.with_regs(s2, r2)) : Cr.Cir.Out}
      {==}

def st.OutOk(x: Hp.Cx, bd: SS.Bound, s0: Cr.Cir.State, out: Cr.Cir.Out, Q: Cr.Cir.State -> Type) -> Type:
  match bd:
    case SS.Bound.any{}:
      SS.Safe.ok(out, Q)
    case SS.Bound.fin{_, _, +cap}:
      Lg.Ok(out, Lg.Lim(s0), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No)

def st.call_ret_step(
  +x: Hp.Cx, bd: SS.Bound, +ar: Nat, +dst0: Nat, +dst1: Nat,
  +caller_regs: List<&2, U32>, +s_cal: Cr.Cir.State, +st2: Cr.Cir.State,
  -Q: Cr.Cir.State -> Type,
  +hc0: {Nat.is_lt(dst0, List.length(&2, U32, caller_regs)) == True{} : Bool},
  +hc1: {Nat.is_lt(dst1, List.length(&2, U32, caller_regs)) == True{} : Bool},
  +hn2: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st2)) == True{} : Bool},
  hw: st.With(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))), SS.OomOk(x, s_cal, bd), Q(st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, caller_regs, dst1, Lg.St.reg(st2, Cg.Cg.r.res(ar))), dst0, Lg.St.reg(st2, Cg.Cg.r.st(ar))))))
) -> st.OutOk(x, bd, s_cal, Cr.Cir.exec.call.ret(
       Cr.Cir.eval.many(True{}, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], st2),
       caller_regs, [dst0, dst1], True{}, st2), Q):
  match bd:
    case SS.Bound.any{}:
      +v0 = Lg.St.reg(st2, Cg.Cg.r.st(ar))
      +v1 = Lg.St.reg(st2, Cg.Cg.r.res(ar))
      +r2 = List.set(&2, U32, List.set(&2, U32, caller_regs, dst1, v1), dst0, v0)
      +ecall = st.call_ret_eq(ar, dst0, dst1, caller_regs, st2, hc0, hc1, hn2)
      %Equal.sym(Cr.Cir.Out,
        Cr.Cir.exec.call.ret(Cr.Cir.eval.many(True{}, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], st2), caller_regs, [dst0, dst1], True{}, st2),
        Cr.Cir.exec.call.oom_check(U32.is_zero(v0), st.with_regs(st2, r2)), ecall) : SS.Safe.ok(_, Q)
      K.bool.case(U32.is_zero(v0), SS.Safe.ok(Cr.Cir.exec.call.oom_check(U32.is_zero(v0), st.with_regs(st2, r2)), Q),
        +hz =>
          %Equal.sym(Bool, U32.is_zero(v0), True{}, hz) : SS.Safe.ok(Cr.Cir.exec.call.oom_check(_, st.with_regs(st2, r2)), Q)
          Unit{},
        +hnz =>
          %Equal.sym(Bool, U32.is_zero(v0), False{}, hnz) : SS.Safe.ok(Cr.Cir.exec.call.oom_check(_, st.with_regs(st2, r2)), Q)
          (%hnz : st.With(_, SS.OomOk(x, s_cal, SS.Bound.any{}), Q(st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, caller_regs, dst1, Lg.St.reg(st2, Cg.Cg.r.res(ar))), dst0, Lg.St.reg(st2, Cg.Cg.r.st(ar)))))); hw))
    case SS.Bound.fin{+n0, +s0, +cap}:
      +v0 = Lg.St.reg(st2, Cg.Cg.r.st(ar))
      +v1 = Lg.St.reg(st2, Cg.Cg.r.res(ar))
      +r2 = List.set(&2, U32, List.set(&2, U32, caller_regs, dst1, v1), dst0, v0)
      +ecall = st.call_ret_eq(ar, dst0, dst1, caller_regs, st2, hc0, hc1, hn2)
      %Equal.sym(Cr.Cir.Out,
        Cr.Cir.exec.call.ret(Cr.Cir.eval.many(True{}, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], st2), caller_regs, [dst0, dst1], True{}, st2),
        Cr.Cir.exec.call.oom_check(U32.is_zero(v0), st.with_regs(st2, r2)), ecall) :
        Lg.Ok(_, Lg.Lim(s_cal), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No)
      st.bool_case_r(U32.is_zero(v0), st.With(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))), SS.OomOk(x, s_cal, SS.Bound.fin{n0, s0, cap}), Q(st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, caller_regs, dst1, Lg.St.reg(st2, Cg.Cg.r.res(ar))), dst0, Lg.St.reg(st2, Cg.Cg.r.st(ar)))))), hw,
        Lg.Ok(Cr.Cir.exec.call.oom_check(U32.is_zero(v0), st.with_regs(st2, r2)), Lg.Lim(s_cal), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No),
        hw => hz =>
          %Equal.sym(Bool, U32.is_zero(v0), True{}, hz) :
            Lg.Ok(Cr.Cir.exec.call.oom_check(_, st.with_regs(st2, r2)), Lg.Lim(s_cal), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No)
          (%hz : st.With(_, SS.OomOk(x, s_cal, SS.Bound.fin{n0, s0, cap}), Q(st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, caller_regs, dst1, Lg.St.reg(st2, Cg.Cg.r.res(ar))), dst0, Lg.St.reg(st2, Cg.Cg.r.st(ar)))))); hw),
        hw => hnz =>
          %Equal.sym(Bool, U32.is_zero(v0), False{}, hnz) :
            Lg.Ok(Cr.Cir.exec.call.oom_check(_, st.with_regs(st2, r2)), Lg.Lim(s_cal), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No)
          (%hnz : st.With(_, SS.OomOk(x, s_cal, SS.Bound.fin{n0, s0, cap}), Q(st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, caller_regs, dst1, Lg.St.reg(st2, Cg.Cg.r.res(ar))), dst0, Lg.St.reg(st2, Cg.Cg.r.st(ar)))))); hw))

def st.call_done_safe(
  o: Cr.Cir.Out, +x: Hp.Cx, +ar: Nat, +dst0: Nat, +dst1: Nat,
  +caller_regs: List<&2, U32>, +s_cal: Cr.Cir.State, +ws: List<&2, Nat>, +no_em: Bool,
  -Qcal: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type,
  +hc0: {Nat.is_lt(dst0, List.length(&2, U32, caller_regs)) == True{} : Bool},
  +hc1: {Nat.is_lt(dst1, List.length(&2, U32, caller_regs)) == True{} : Bool},
  +hn_cal: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s_cal)) == True{} : Bool},
  hfr: LgP.lg.out.st(o, st2 => LgP.lg.Frame(s_cal, st2, ws, no_em)),
  ho: SS.Safe.ok(o, Qcal),
  hpost: @+st2:Cr.Cir.State -> Qcal(st2) ->
    {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) == False{} : Bool} ->
    Q(st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, caller_regs, dst1, Lg.St.reg(st2, Cg.Cg.r.res(ar))), dst0, Lg.St.reg(st2, Cg.Cg.r.st(ar)))))
) -> SS.Safe.ok(Cr.Cir.exec.call.done(o, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0], caller_regs, [dst0, dst1], True{}), Q):
  match o:
    case Cr.Cir.Out.next{+st2}:
      +hn2 : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st2)) == True{} : Bool} =
        %Equal.sym(Nat, Lg.St.nregs(st2), Lg.St.nregs(s_cal), st.frame_nregs(s_cal, st2, ws, no_em, hfr)) :
          {Nat.is_le(Cg.Cg.r.first(ar), _) == True{} : Bool}
        hn_cal
      st.call_ret_step(x, SS.Bound.any{}, ar, dst0, dst1, caller_regs, s_cal, st2, Q, hc0, hc1, hn2,
        st.with_of(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))), SS.OomOk(x, s_cal, SS.Bound.any{}), Q(st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, caller_regs, dst1, Lg.St.reg(st2, Cg.Cg.r.res(ar))), dst0, Lg.St.reg(st2, Cg.Cg.r.st(ar))))),
          {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) == False{} : Bool} -> Q(st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, caller_regs, dst1, Lg.St.reg(st2, Cg.Cg.r.res(ar))), dst0, Lg.St.reg(st2, Cg.Cg.r.st(ar))))), hpost(st2, ho), _ => _ => Unit{}, r => h => r(h)))
    case Cr.Cir.Out.out_of_memory{}:
      %Equal.sym(Bool, Nat.is_lt(dst0, List.length(&2, U32, caller_regs)), True{}, hc0) :
        SS.Safe.ok(Cr.Cir.exec.call.oom_ok(_ && (Nat.is_lt(dst1, List.length(&2, U32, caller_regs)) && True{})), Q)
      %Equal.sym(Bool, Nat.is_lt(dst1, List.length(&2, U32, caller_regs)), True{}, hc1) :
        SS.Safe.ok(Cr.Cir.exec.call.oom_ok(_ && True{}), Q)
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}
    case Cr.Cir.Out.halt{_, _}:
      ho
    case Cr.Cir.Out.br{_, _}:
      ho
    case Cr.Cir.Out.trap{}:
      ho

def st.call_done_ok_pair(
  +x: Hp.Cx, +n: Nat, +sz: Nat, +cap: Nat, +ar: Nat, +dst0: Nat, +dst1: Nat,
  +caller_regs: List<&2, U32>, +s_cal: Cr.Cir.State, +st2: Cr.Cir.State,
  -Q: Cr.Cir.State -> Type,
  +hc0: {Nat.is_lt(dst0, List.length(&2, U32, caller_regs)) == True{} : Bool},
  +hc1: {Nat.is_lt(dst1, List.length(&2, U32, caller_regs)) == True{} : Bool},
  +hn2: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st2)) == True{} : Bool},
  p: st.With(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))), SS.OomOk(x, s_cal, SS.Bound.fin{n, sz, cap}), Q(st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, caller_regs, dst1, Lg.St.reg(st2, Cg.Cg.r.res(ar))), dst0, Lg.St.reg(st2, Cg.Cg.r.st(ar))))))
) -> Lg.Ok(Cr.Cir.exec.call.ret(
       Cr.Cir.eval.many(True{}, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], st2),
       caller_regs, [dst0, dst1], True{}, st2),
       Lg.Lim(s_cal), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No):
  st.call_ret_step(x, SS.Bound.fin{n, sz, cap}, ar, dst0, dst1, caller_regs, s_cal, st2, Q, hc0, hc1, hn2, p)

def st.call_done_ok(
  o: Cr.Cir.Out, +x: Hp.Cx, +n: Nat, +sz: Nat, +cap: Nat, +ar: Nat, +dst0: Nat, +dst1: Nat,
  +caller_regs: List<&2, U32>, +s_cal: Cr.Cir.State, +ws: List<&2, Nat>, +no_em: Bool,
  -Qcal: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type,
  +hc0: {Nat.is_lt(dst0, List.length(&2, U32, caller_regs)) == True{} : Bool},
  +hc1: {Nat.is_lt(dst1, List.length(&2, U32, caller_regs)) == True{} : Bool},
  +hn_cal: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s_cal)) == True{} : Bool},
  hfr: LgP.lg.out.st(o, st2 => LgP.lg.Frame(s_cal, st2, ws, no_em)),
  ho: Lg.Ok(o, Lg.Lim(s_cal), I.Cells.bytes(Hp.Cx.fi(x), cap), Qcal, Lg.No),
  hpost: @+st2:Cr.Cir.State -> Qcal(st2) ->
    st.With(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))), SS.OomOk(x, s_cal, SS.Bound.fin{n, sz, cap}), Q(st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, caller_regs, dst1, Lg.St.reg(st2, Cg.Cg.r.res(ar))), dst0, Lg.St.reg(st2, Cg.Cg.r.st(ar))))))
) -> Lg.Ok(Cr.Cir.exec.call.done(o, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0], caller_regs, [dst0, dst1], True{}),
       Lg.Lim(s_cal), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No):
  match o:
    case Cr.Cir.Out.next{+st2}:
      +hn2 : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st2)) == True{} : Bool} =
        %Equal.sym(Nat, Lg.St.nregs(st2), Lg.St.nregs(s_cal), st.frame_nregs(s_cal, st2, ws, no_em, hfr)) :
          {Nat.is_le(Cg.Cg.r.first(ar), _) == True{} : Bool}
        hn_cal
      st.call_done_ok_pair(x, n, sz, cap, ar, dst0, dst1, caller_regs, s_cal, st2, Q, hc0, hc1, hn2, hpost(st2, ho))
    case Cr.Cir.Out.out_of_memory{}:
      %Equal.sym(Bool, Nat.is_lt(dst0, List.length(&2, U32, caller_regs)), True{}, hc0) :
        Lg.Ok(Cr.Cir.exec.call.oom_ok(_ && (Nat.is_lt(dst1, List.length(&2, U32, caller_regs)) && True{})),
          Lg.Lim(s_cal), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No)
      %Equal.sym(Bool, Nat.is_lt(dst1, List.length(&2, U32, caller_regs)), True{}, hc1) :
        Lg.Ok(Cr.Cir.exec.call.oom_ok(_ && True{}), Lg.Lim(s_cal), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No)
      ho
    case Cr.Cir.Out.not_done{}:
      ho
    case Cr.Cir.Out.halt{_, _}:
      ho
    case Cr.Cir.Out.br{_, _}:
      ho
    case Cr.Cir.Out.trap{}:
      ho

def st.cal_regs_len(+vals: List<&2, U32>, +ar: Nat, +nregs: Nat,
  +hlen: {Nat.is_eq(List.length(&2, U32, vals), ar) == True{} : Bool},
  +hreg: {Nat.is_le(ar, nregs) == True{} : Bool}) ->
  {List.length(&2, U32, List.append(&2, U32, vals, List.replicate(U32, Nat.sub(nregs, ar), 0))) == nregs : Nat}:
  Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, vals, List.replicate(U32, Nat.sub(nregs, ar), 0))),
    Nat.add(List.length(&2, U32, vals), Nat.sub(nregs, ar)), nregs,
    Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, vals, List.replicate(U32, Nat.sub(nregs, ar), 0))),
      Nat.add(List.length(&2, U32, vals), List.length(&2, U32, List.replicate(U32, Nat.sub(nregs, ar), 0))),
      Nat.add(List.length(&2, U32, vals), Nat.sub(nregs, ar)),
      st.list_len_app(U32, vals, List.replicate(U32, Nat.sub(nregs, ar), 0)),
      Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, U32, vals), z),
        List.length(&2, U32, List.replicate(U32, Nat.sub(nregs, ar), 0)), Nat.sub(nregs, ar),
        st.list_len_rep(U32, Nat.sub(nregs, ar), 0))),
    Equal.trans(Nat, Nat.add(List.length(&2, U32, vals), Nat.sub(nregs, ar)), Nat.add(ar, Nat.sub(nregs, ar)), nregs,
      Equal.cong(Nat, Nat, z => Nat.add(z, Nat.sub(nregs, ar)), List.length(&2, U32, vals), ar,
        K.nat.is_eq_ok(List.length(&2, U32, vals), ar, hlen)),
      st.nat_sub_add(ar, nregs, hreg)))

def st.exec_call_safe_fuel(
  +fuel: Nat, st: Cr.Cir.State, +x: Hp.Cx, +funcs: List<&2, Cr.Cir.Func>, +fn_idx: U32, +args: List<&2, Cr.Cir.Expr>,
  +dst0: Nat, +dst1: Nat, +ar: Nat, +nregs: Nat, +body: Cr.Cir.Stmt,
  +vals: List<&2, U32>, -Qcal: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type,
  +hget: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn_idx)) == Some{Cr.Cir.Func{ar, nregs, body, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}} : Maybe<&2, Cr.Cir.Func>},
  +heval: {Cr.Cir.eval.many(True{}, args, st) == Some{vals} : Maybe<&2, List<&2, U32>>},
  +hlen: {Nat.is_eq(List.length(&2, U32, vals), ar) == True{} : Bool},
  +hreg: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hc0: {Nat.is_lt(dst0, Lg.St.nregs(st)) == True{} : Bool},
  +hc1: {Nat.is_lt(dst1, Lg.St.nregs(st)) == True{} : Bool},
  hbody: @+f:Nat -> SS.Safe.ok(Cr.Cir.exec.go(f, funcs, True{}, body,
    st.with_regs(st, List.append(&2, U32, vals, List.replicate(U32, Nat.sub(nregs, ar), 0)))), Qcal),
  hpost: @+st2:Cr.Cir.State -> Qcal(st2) ->
    {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) == False{} : Bool} ->
    Q(st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, Lg.St.regs(st), dst1, Lg.St.reg(st2, Cg.Cg.r.res(ar))), dst0, Lg.St.reg(st2, Cg.Cg.r.st(ar)))))
) -> SS.Safe.ok(Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.call{fn_idx, args, [dst0, dst1], True{}}, st), Q):
  match fuel st:
    case 0n _:
      Unit{}
    case 1n+fp Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      +har_le = st.nat_le_trans(ar, Cg.Cg.r.first(ar), nregs, st.nat_le_add_l(7n, ar), hreg)
      %Equal.sym(Maybe<&2, Cr.Cir.Func>, List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn_idx)),
        Some{Cr.Cir.Func{ar, nregs, body, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}}, hget) :
        SS.Safe.ok(Cr.Cir.exec.call.of(_, Cr.Cir.eval.many(True{}, args, s0), [dst0, dst1], True{}, s0,
          b => sc => Cr.Cir.exec.go(fp, funcs, True{}, b, sc)), Q)
      %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.eval.many(True{}, args, s0), Some{vals}, heval) :
        SS.Safe.ok(Cr.Cir.exec.call.of(Some{Cr.Cir.Func{ar, nregs, body, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}},
          _, [dst0, dst1], True{}, s0, b => sc => Cr.Cir.exec.go(fp, funcs, True{}, b, sc)), Q)
      %Equal.sym(Bool, Nat.is_eq(List.length(&2, U32, vals), ar), True{}, hlen) :
        SS.Safe.ok(Cr.Cir.exec.call.run(_ && Nat.is_le(ar, nregs) && True{}, ar, nregs, body,
          [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0], vals, [dst0, dst1], True{}, s0,
          b => sc => Cr.Cir.exec.go(fp, funcs, True{}, b, sc)), Q)
      %Equal.sym(Bool, Nat.is_le(ar, nregs), True{}, har_le) :
        SS.Safe.ok(Cr.Cir.exec.call.run(_ && True{}, ar, nregs, body,
          [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0], vals, [dst0, dst1], True{}, s0,
          b => sc => Cr.Cir.exec.go(fp, funcs, True{}, b, sc)), Q)
      +cregs = List.append(&2, U32, vals, List.replicate(U32, Nat.sub(nregs, ar), 0))
      +s_cal : Cr.Cir.State = Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn}
      +hn_cal : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s_cal)) == True{} : Bool} =
        %Equal.sym(Nat, List.length(&2, U32, cregs), nregs, st.cal_regs_len(vals, ar, nregs, hlen, har_le)) :
          {Nat.is_le(Cg.Cg.r.first(ar), _) == True{} : Bool}
        hreg
      st.call_done_safe(Cr.Cir.exec.go(fp, funcs, True{}, body, s_cal), x, ar, dst0, dst1,
        regs, s_cal, Lg.Cir.writes(body), Bool.not(Lg.Cir.emits(body)) || True{}, Qcal, Q, hc0, hc1, hn_cal,
        LgP.lg.frame.go(fp, funcs, True{}, body, s_cal), hbody(fp), hpost)

def st.exec.call(
  +x: Hp.Cx, bd: SS.Bound, st: Cr.Cir.State, +funcs: List<&2, Cr.Cir.Func>, +fn_idx: U32, +args: List<&2, Cr.Cir.Expr>,
  +dst0: Nat, +dst1: Nat, +ar: Nat, +nregs: Nat, +body: Cr.Cir.Stmt,
  +vals: List<&2, U32>, -Qcal: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type,
  +hget: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn_idx)) == Some{Cr.Cir.Func{ar, nregs, body, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}} : Maybe<&2, Cr.Cir.Func>},
  +heval: {Cr.Cir.eval.many(True{}, args, st) == Some{vals} : Maybe<&2, List<&2, U32>>},
  +hlen: {Nat.is_eq(List.length(&2, U32, vals), ar) == True{} : Bool},
  +hreg: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hc0: {Nat.is_lt(dst0, Lg.St.nregs(st)) == True{} : Bool},
  +hc1: {Nat.is_lt(dst1, Lg.St.nregs(st)) == True{} : Bool},
  hbody: SS.Exec(x, bd, funcs, body,
    st.with_regs(st, List.append(&2, U32, vals, List.replicate(U32, Nat.sub(nregs, ar), 0))), Qcal),
  hpost: @+st2:Cr.Cir.State -> Qcal(st2) ->
    st.With(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))), SS.OomOk(x, st.with_regs(st, List.append(&2, U32, vals, List.replicate(U32, Nat.sub(nregs, ar), 0))), bd),
      Q(st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, Lg.St.regs(st), dst1, Lg.St.reg(st2, Cg.Cg.r.res(ar))), dst0, Lg.St.reg(st2, Cg.Cg.r.st(ar))))))
) -> SS.Exec(x, bd, funcs, Cr.Cir.Stmt.call{fn_idx, args, [dst0, dst1], True{}}, st, Q):
  match bd st:
    case SS.Bound.any{} _:
      fuel =>
        st.exec_call_safe_fuel(fuel, st, x, funcs, fn_idx, args, dst0, dst1, ar, nregs, body, vals, Qcal, Q,
          hget, heval, hlen, hreg, hc0, hc1, hbody,
          st2 => q => hzf =>
            (%hzf : st.With(_, SS.OomOk(x, st.with_regs(st, List.append(&2, U32, vals, List.replicate(U32, Nat.sub(nregs, ar), 0))), SS.Bound.any{}),
              Q(st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, Lg.St.regs(st), dst1, Lg.St.reg(st2, Cg.Cg.r.res(ar))), dst0, Lg.St.reg(st2, Cg.Cg.r.st(ar)))))); hpost(st2, q)))
    case SS.Bound.fin{+n, +sz, +cap} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      (+fp, hfp) = hbody
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      +har_le = st.nat_le_trans(ar, Cg.Cg.r.first(ar), nregs, st.nat_le_add_l(7n, ar), hreg)
      +cregs = List.append(&2, U32, vals, List.replicate(U32, Nat.sub(nregs, ar), 0))
      +s_cal : Cr.Cir.State = Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn}
      +hn_cal : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s_cal)) == True{} : Bool} =
        %Equal.sym(Nat, List.length(&2, U32, cregs), nregs, st.cal_regs_len(vals, ar, nregs, hlen, har_le)) :
          {Nat.is_le(Cg.Cg.r.first(ar), _) == True{} : Bool}
        hreg
      (1n+fp,
        %Equal.sym(Maybe<&2, Cr.Cir.Func>, List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn_idx)),
          Some{Cr.Cir.Func{ar, nregs, body, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}}, hget) :
          Lg.Ok(Cr.Cir.exec.call.of(_, Cr.Cir.eval.many(True{}, args, s0), [dst0, dst1], True{}, s0,
            b => sc => Cr.Cir.exec.go(fp, funcs, True{}, b, sc)), Lg.Lim(s0), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No)
        %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.eval.many(True{}, args, s0), Some{vals}, heval) :
          Lg.Ok(Cr.Cir.exec.call.of(Some{Cr.Cir.Func{ar, nregs, body, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}},
            _, [dst0, dst1], True{}, s0, b => sc => Cr.Cir.exec.go(fp, funcs, True{}, b, sc)),
            Lg.Lim(s0), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No)
        %Equal.sym(Bool, Nat.is_eq(List.length(&2, U32, vals), ar), True{}, hlen) :
          Lg.Ok(Cr.Cir.exec.call.run(_ && Nat.is_le(ar, nregs) && True{}, ar, nregs, body,
            [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0], vals, [dst0, dst1], True{}, s0,
            b => sc => Cr.Cir.exec.go(fp, funcs, True{}, b, sc)), Lg.Lim(s0), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No)
        %Equal.sym(Bool, Nat.is_le(ar, nregs), True{}, har_le) :
          Lg.Ok(Cr.Cir.exec.call.run(_ && True{}, ar, nregs, body,
            [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0], vals, [dst0, dst1], True{}, s0,
            b => sc => Cr.Cir.exec.go(fp, funcs, True{}, b, sc)), Lg.Lim(s0), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No)
        st.call_done_ok(Cr.Cir.exec.go(fp, funcs, True{}, body, s_cal), x, n, sz, cap, ar, dst0, dst1,
          regs, s_cal, Lg.Cir.writes(body), Bool.not(Lg.Cir.emits(body)) || True{}, Qcal, Q, hc0, hc1, hn_cal,
          LgP.lg.frame.go(fp, funcs, True{}, body, s_cal), hfp, hpost))

# =============================================================================
# Section 2: Eval / Eval.peak / Steps1B / TermBound / Eval.stuck & TreePost
# =============================================================================

# Eval.vals(ds, t, False) == True implies Eval.step(ds, t) == None
def st.sm_ne(+t: Bk.Term, e: {Some{t} == None{} : Maybe<Bk.Term>}) -> Empty:
  K.bool.tf(Empty, Equal.cong(Maybe<Bk.Term>, Bool, z => st.maybe_is_some0(Bk.Term, z), Some{t}, None{}, e))

def st.waits_if(ok: Bool, -r: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Maybe<Bk.Term>>,
  +h: {El.Eval.waits(El.Eval.walk.if(ok, r)) == False{} : Bool},
  f: {El.Eval.waits(r) == False{} : Bool} -> {El.Eval.waits(r2) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk.if(ok, r2)) == False{} : Bool}:
  match ok:
    case True{}:
      f(h)
    case False{}:
      {==}

def st.waits_pick(b: Bool, -a1: Maybe<Maybe<Bk.Term>>, -b1: Maybe<Maybe<Bk.Term>>,
  -a2: Maybe<Maybe<Bk.Term>>, -b2: Maybe<Maybe<Bk.Term>>,
  +h: {El.Eval.waits(El.Eval.walk.pick(b, a1, b1)) == False{} : Bool},
  fa: {El.Eval.waits(a1) == False{} : Bool} -> {El.Eval.waits(a2) == False{} : Bool},
  fb: {El.Eval.waits(b1) == False{} : Bool} -> {El.Eval.waits(b2) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk.pick(b, a2, b2)) == False{} : Bool}:
  match b:
    case True{}:
      fa(h)
    case False{}:
      fb(h)

def st.waits_app(node: Bool, -r: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Maybe<Bk.Term>>, -u: Bk.Term, -u2: Bk.Term,
  +h: {El.Eval.waits(El.Eval.walk.app(node, r, u)) == False{} : Bool},
  f: {El.Eval.waits(r) == False{} : Bool} -> {El.Eval.waits(r2) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk.app(node, r2, u2)) == False{} : Bool}:
  match node:
    case True{}:
      f(h)
    case False{}:
      {==}

def st.walk_more(t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>,
  +h: {El.Eval.waits(El.Eval.walk(t, e, xs)) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk(t, e, List.append(&2, El.Arg, xs, ys))) == False{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{+p, +body}:
      match xs:
        case Nil{}:
          K.bool.tf({El.Eval.waits(El.Eval.walk(Bk.Term.Lam{p, body}, e, ys)) == False{} : Bool}, h)
        case Con{El.Arg{+q, +x}, +rest}:
          st.waits_if(El.Quan.binds(p, q, x), El.Eval.walk(body, Con{x, e}, rest),
            El.Eval.walk(body, Con{x, e}, List.append(&2, El.Arg, rest, ys)), h,
            hr => st.walk_more(body, Con{x, e}, rest, ys, hr))
    case Bk.Term.App{+q, +f, +x}:
      match x:
        case Bk.Term.Var{+v}:
          st.waits_app(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, xs}),
            El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, List.append(&2, El.Arg, xs, ys)}),
            El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n)),
            El.Term.spine(List.append(&2, El.Arg, xs, ys), El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n)),
            h, hr => st.walk_more(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, xs}, ys, hr))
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
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{+body}:
      match xs:
        case Nil{}:
          K.bool.tf({El.Eval.waits(El.Eval.walk(Bk.Term.Prj{body}, e, ys)) == False{} : Bool}, h)
        case Con{El.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Tup{+r, +a, +b}:
              st.waits_if(El.Quan.live(q),
                El.Eval.walk(body, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}),
                El.Eval.walk(body, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, List.append(&2, El.Arg, rest, ys)}}),
                h, hr => st.walk_more(body, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}, ys, hr))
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
            case Bk.Term.Prj{_}: {==}
            case Bk.Term.Enu{_}: {==}
            case Bk.Term.Lab{_}: {==}
            case Bk.Term.Mat{_, _, _}: {==}
            case Bk.Term.Efq{}: {==}
            case Bk.Term.Eql{_, _, _}: {==}
            case Bk.Term.Rfl{}: {==}
            case Bk.Term.Rwt{_, _, _}: {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+l, +hit, +miss}:
      match xs:
        case Nil{}:
          K.bool.tf({El.Eval.waits(El.Eval.walk(Bk.Term.Mat{l, hit, miss}, e, ys)) == False{} : Bool}, h)
        case Con{El.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Lab{+k}:
              st.waits_if(El.Quan.live(q),
                El.Eval.walk.pick(Sd.Name.is_eq(k, l), El.Eval.walk(hit, e, rest), El.Eval.walk(miss, e, Con{El.Arg{q, Bk.Term.Lab{k}}, rest})),
                El.Eval.walk.pick(Sd.Name.is_eq(k, l), El.Eval.walk(hit, e, List.append(&2, El.Arg, rest, ys)),
                  El.Eval.walk(miss, e, Con{El.Arg{q, Bk.Term.Lab{k}}, List.append(&2, El.Arg, rest, ys)})),
                h, hr => st.waits_pick(Sd.Name.is_eq(k, l),
                  El.Eval.walk(hit, e, rest), El.Eval.walk(miss, e, Con{El.Arg{q, Bk.Term.Lab{k}}, rest}),
                  El.Eval.walk(hit, e, List.append(&2, El.Arg, rest, ys)),
                  El.Eval.walk(miss, e, Con{El.Arg{q, Bk.Term.Lab{k}}, List.append(&2, El.Arg, rest, ys)}),
                  hr, a1 => st.walk_more(hit, e, rest, ys, a1),
                  a2 => st.walk_more(miss, e, Con{El.Arg{q, Bk.Term.Lab{k}}, rest}, ys, a2)))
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
            case Bk.Term.Mat{_, _, _}: {==}
            case Bk.Term.Efq{}: {==}
            case Bk.Term.Eql{_, _, _}: {==}
            case Bk.Term.Rfl{}: {==}
            case Bk.Term.Rwt{_, _, _}: {==}
    case Bk.Term.Efq{}:
      match xs:
        case Nil{}:
          K.bool.tf({El.Eval.waits(El.Eval.walk(Bk.Term.Efq{}, e, ys)) == False{} : Bool}, h)
        case Con{_, _}:
          {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def st.cwd_more(mb: Maybe<Bk.Def>, xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>,
  +h: {El.Eval.waits(El.Eval.callWalk.def(mb, xs)) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.callWalk.def(mb, List.append(&2, El.Arg, xs, ys))) == False{} : Bool}:
  match mb:
    case None{}:
      {==}
    case Some{Bk.Def{_, _, v, _}}:
      st.walk_more(v, Nil{}, xs, ys, h)

def st.cwh_more(+ds: List<&2, Bk.Def>, hd: Bk.Term, xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>,
  +h: {El.Eval.waits(El.Eval.callWalk.head(ds, hd, xs)) == False{} : Bool}) ->
  {El.Eval.waits(El.Eval.callWalk.head(ds, hd, List.append(&2, El.Arg, xs, ys))) == False{} : Bool}:
  match hd:
    case Bk.Term.Ref{k}:
      st.cwd_more(El.Book.get(ds, k), xs, ys, h)
    case Bk.Term.Var{_}: {==}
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

def st.args_app(t: Bk.Term, xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>) ->
  {El.Term.args(t, List.append(&2, El.Arg, xs, ys)) == List.append(&2, El.Arg, El.Term.args(t, xs), ys) : List<&2, El.Arg>}:
  match t:
    case Bk.Term.App{q, f, x}:
      st.args_app(f, Con{El.Arg{q, x}, xs}, ys)
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ref{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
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

def st.cw_back(+ds: List<&2, Bk.Def>, +f: Bk.Term, +acc: List<&2, El.Arg>,
  +hw: {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), El.Term.args(f, acc))) == True{} : Bool}) ->
  {El.Eval.waits(El.Eval.callWalk(ds, f)) == True{} : Bool}:
  +hw2 : {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), List.append(&2, El.Arg, El.Term.args(f, Nil{}), acc))) == True{} : Bool} =
    %st.args_app(f, Nil{}, acc) : {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), _)) == True{} : Bool}
    hw
  K.bool.case(El.Eval.waits(El.Eval.callWalk(ds, f)), {El.Eval.waits(El.Eval.callWalk(ds, f)) == True{} : Bool},
    +ht => ht,
    +hf => K.bool.tf2({El.Eval.waits(El.Eval.callWalk(ds, f)) == True{} : Bool},
      El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), List.append(&2, El.Arg, El.Term.args(f, Nil{}), acc))),
      hw2, st.cwh_more(ds, El.Term.head(f), El.Term.args(f, Nil{}), acc, hf)))

def st.call_none(ok: Bool, r: Maybe<Maybe<Bk.Term>>, +h: {El.Eval.waits(r) == True{} : Bool}) ->
  {El.Eval.call.if(ok, r) == None{} : Maybe<Bk.Term>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      match r:
        case None{}:
          K.bool.ff({El.Eval.call.if(True{}, None{}) == None{} : Maybe<Bk.Term>}, h)
        case Some{+s}:
          match s:
            case None{}:
              {==}
            case Some{+u}:
              K.bool.ff({El.Eval.call.if(True{}, Some{Some{u}}) == None{} : Maybe<Bk.Term>}, h)

def st.redex_call(+ds: List<&2, Bk.Def>, g: Bk.Term, +q: Bk.Quan, +x: Bk.Term,
  +ht: {El.Eval.vals(ds, g, True{}) == True{} : Bool}) ->
  {El.Eval.redex(ds, q, g, x) == El.Eval.call(ds, Bk.Term.App{q, g, x}) : Maybe<Bk.Term>}:
  match g:
    case Bk.Term.Ref{_}: {==}
    case Bk.Term.App{_, _, _}: {==}
    case Bk.Term.Var{+z}: K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Var{z}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Var{z}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Ann{+a, +b}: K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Ann{a, b}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Ann{a, b}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Let{+a, +b, +c}: K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Let{a, b, c}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Let{a, b, c}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Typ{+a}: K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Typ{a}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Typ{a}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Min{+a, +b}: K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Min{a, b}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Min{a, b}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.All{+a, +b, +c}: K.bool.ff({El.Eval.redex(ds, q, Bk.Term.All{a, b, c}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.All{a, b, c}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Lam{+a, +b}: K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Lam{a, b}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Lam{a, b}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Sig{+a, +b, +c}: K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Sig{a, b, c}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Sig{a, b, c}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Tup{+a, +b, +c}: K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Tup{a, b, c}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Tup{a, b, c}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Prj{+a}: K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Prj{a}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Prj{a}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Enu{+a}: K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Enu{a}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Enu{a}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Lab{+a}: K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Lab{a}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Lab{a}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Mat{+a, +b, +c}: K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Mat{a, b, c}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Mat{a, b, c}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Efq{}: K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Efq{}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Efq{}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Eql{+a, +b, +c}: K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Eql{a, b, c}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Eql{a, b, c}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Rfl{}: K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Rfl{}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Rfl{}, x}) : Maybe<Bk.Term>}, ht)
    case Bk.Term.Rwt{+a, +b, +c}: K.bool.ff({El.Eval.redex(ds, q, Bk.Term.Rwt{a, b, c}, x) == El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Rwt{a, b, c}, x}) : Maybe<Bk.Term>}, ht)

def st.app_none(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, sf: Maybe<Bk.Term>, vf: Bool, live: Bool,
  sx: Maybe<Bk.Term>, vx: Bool, -r: Maybe<Bk.Term>,
  esf: {sf == None{} : Maybe<Bk.Term>}, +hx: {Bool.or(Bool.not(live), vx) == True{} : Bool},
  esx: {vx == True{} : Bool} -> {sx == None{} : Maybe<Bk.Term>}, er: {r == None{} : Maybe<Bk.Term>}) ->
  {El.Eval.step.app(q, f, x, sf, vf, live, sx, vx, r) == None{} : Maybe<Bk.Term>}:
  match sf:
    case Some{+f2}:
      Empty.absurd({El.Eval.step.app(q, f, x, Some{f2}, vf, live, sx, vx, r) == None{} : Maybe<Bk.Term>}, st.sm_ne(f2, esf))
    case None{}:
      match vf:
        case False{}: {==}
        case True{}:
          match live:
            case False{}: er
            case True{}:
              match sx:
                case Some{+x2}:
                  Empty.absurd({El.Eval.step.app(q, f, x, None{}, True{}, True{}, Some{x2}, vx, r) == None{} : Maybe<Bk.Term>}, st.sm_ne(x2, esx(hx)))
                case None{}:
                  match vx:
                    case True{}: er
                    case False{}: {==}

def st.tup_none(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, live: Bool, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>,
  +hx: {Bool.or(Bool.not(live), va) == True{} : Bool},
  esa: {va == True{} : Bool} -> {sa == None{} : Maybe<Bk.Term>}, esb: {sb == None{} : Maybe<Bk.Term>}) ->
  {El.Eval.step.tup(q, a, b, live, sa, va, sb) == None{} : Maybe<Bk.Term>}:
  match live:
    case False{}:
      %Equal.sym(Maybe<Bk.Term>, sb, None{}, esb) : {El.Eval.step.tup_b(q, a, _) == None{} : Maybe<Bk.Term>}
      {==}
    case True{}:
      match sa:
        case Some{+a2}:
          Empty.absurd({El.Eval.step.tup(q, a, b, True{}, Some{a2}, va, sb) == None{} : Maybe<Bk.Term>}, st.sm_ne(a2, esa(hx)))
        case None{}:
          match va:
            case True{}:
              %Equal.sym(Maybe<Bk.Term>, sb, None{}, esb) : {El.Eval.step.tup_b(q, a, _) == None{} : Maybe<Bk.Term>}
              {==}
            case False{}: {==}

def st.SH(a: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, +acc: List<&2, El.Arg>) -> Type:
  match a:
    case False{}:
      {El.Eval.vals(ds, t, False{}) == True{} : Bool}
    case True{}:
      {El.Eval.vals(ds, t, True{}) == True{} : Bool} &
      {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(t), El.Term.args(t, acc))) == True{} : Bool}

def st.stops(t: Bk.Term, a: Bool, +ds: List<&2, Bk.Def>, +acc: List<&2, El.Arg>, h: st.SH(a, ds, t, acc)) ->
  {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Ref{+z0}:
      match a:
        case False{}:
          st.call_none(True{}, El.Eval.callWalk(ds, Bk.Term.Ref{z0}), h)
        case True{}:
          (_, +hw) = h
          st.call_none(True{}, El.Eval.callWalk(ds, Bk.Term.Ref{z0}), st.cw_back(ds, Bk.Term.Ref{z0}, acc, hw))
    case Bk.Term.App{+z0, +z1, +z2}:
      match a:
        case False{}:
          +h : {El.Eval.vals(ds, Bk.Term.App{z0, z1, z2}, False{}) == True{} : Bool} = h
          +ok = K.bool.and_l(Bool.and(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{}))),
            El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2})), h)
          +hw = K.bool.and_r(Bool.and(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{}))),
            El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2})), h)
          +hg = K.bool.and_l(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{})), ok)
          +hx = K.bool.and_r(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{})), ok)
          +er = Equal.trans(Maybe<Bk.Term>, El.Eval.redex(ds, z0, z1, z2), El.Eval.call(ds, Bk.Term.App{z0, z1, z2}), None{},
            st.redex_call(ds, z1, z0, z2, hg),
            st.call_none(El.Eval.vals(ds, Bk.Term.App{z0, z1, z2}, True{}), El.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2}), hw))
          st.app_none(z0, z1, z2, El.Eval.step(ds, z1), El.Eval.vals(ds, z1, False{}), El.Quan.live(z0), El.Eval.step(ds, z2),
            El.Eval.vals(ds, z2, False{}), El.Eval.redex(ds, z0, z1, z2), st.stops(z1, True{}, ds, [El.Arg{z0, z2}], (hg, hw)),
            hx, e => st.stops(z2, False{}, ds, Nil{}, e), er)
        case True{}:
          (+ht, +hw) = h
          +hg = K.bool.and_l(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{})), ht)
          +hx = K.bool.and_r(El.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z2, False{})), ht)
          +er = Equal.trans(Maybe<Bk.Term>, El.Eval.redex(ds, z0, z1, z2), El.Eval.call(ds, Bk.Term.App{z0, z1, z2}), None{},
            st.redex_call(ds, z1, z0, z2, hg),
            st.call_none(El.Eval.vals(ds, Bk.Term.App{z0, z1, z2}, True{}), El.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2}),
              st.cw_back(ds, Bk.Term.App{z0, z1, z2}, acc, hw)))
          st.app_none(z0, z1, z2, El.Eval.step(ds, z1), El.Eval.vals(ds, z1, False{}), El.Quan.live(z0), El.Eval.step(ds, z2),
            El.Eval.vals(ds, z2, False{}), El.Eval.redex(ds, z0, z1, z2), st.stops(z1, True{}, ds, Con{El.Arg{z0, z2}, acc}, (hg, hw)),
            hx, e => st.stops(z2, False{}, ds, Nil{}, e), er)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      match a:
        case False{}:
          +h : {El.Eval.vals(ds, Bk.Term.Tup{z0, z1, z2}, False{}) == True{} : Bool} = h
          +hx = K.bool.and_l(Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z1, False{})), El.Eval.vals(ds, z2, False{}), h)
          +hb = K.bool.and_r(Bool.or(Bool.not(El.Quan.live(z0)), El.Eval.vals(ds, z1, False{})), El.Eval.vals(ds, z2, False{}), h)
          st.tup_none(z0, z1, z2, El.Quan.live(z0), El.Eval.step(ds, z1), El.Eval.vals(ds, z1, False{}), El.Eval.step(ds, z2),
            hx, e => st.stops(z1, False{}, ds, Nil{}, e), st.stops(z2, False{}, ds, Nil{}, hb))
        case True{}:
          (+ht, _) = h
          K.bool.ff({El.Eval.step(ds, Bk.Term.Tup{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Var{+z0}:
      match a:
        case False{}: {==}
        case True{}: (+ht, _) = h; K.bool.ff({El.Eval.step(ds, Bk.Term.Var{z0}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Ann{+z0, +z1}:
      match a:
        case False{}: K.bool.ff({El.Eval.step(ds, Bk.Term.Ann{z0, z1}) == None{} : Maybe<Bk.Term>}, h)
        case True{}: (+ht, _) = h; K.bool.ff({El.Eval.step(ds, Bk.Term.Ann{z0, z1}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Let{+z0, +z1, +z2}:
      match a:
        case False{}: K.bool.ff({El.Eval.step(ds, Bk.Term.Let{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, h)
        case True{}: (+ht, _) = h; K.bool.ff({El.Eval.step(ds, Bk.Term.Let{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Typ{+z0}:
      match a:
        case False{}: {==}
        case True{}: (+ht, _) = h; K.bool.ff({El.Eval.step(ds, Bk.Term.Typ{z0}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Min{+z0, +z1}:
      match a:
        case False{}: K.bool.ff({El.Eval.step(ds, Bk.Term.Min{z0, z1}) == None{} : Maybe<Bk.Term>}, h)
        case True{}: (+ht, _) = h; K.bool.ff({El.Eval.step(ds, Bk.Term.Min{z0, z1}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.All{+z0, +z1, +z2}:
      match a:
        case False{}: {==}
        case True{}: (+ht, _) = h; K.bool.ff({El.Eval.step(ds, Bk.Term.All{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Lam{+z0, +z1}:
      match a:
        case False{}: {==}
        case True{}: (+ht, _) = h; K.bool.ff({El.Eval.step(ds, Bk.Term.Lam{z0, z1}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      match a:
        case False{}: {==}
        case True{}: (+ht, _) = h; K.bool.ff({El.Eval.step(ds, Bk.Term.Sig{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Prj{+z0}:
      match a:
        case False{}: {==}
        case True{}: (+ht, _) = h; K.bool.ff({El.Eval.step(ds, Bk.Term.Prj{z0}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Enu{+z0}:
      match a:
        case False{}: {==}
        case True{}: (+ht, _) = h; K.bool.ff({El.Eval.step(ds, Bk.Term.Enu{z0}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Lab{+z0}:
      match a:
        case False{}: {==}
        case True{}: (+ht, _) = h; K.bool.ff({El.Eval.step(ds, Bk.Term.Lab{z0}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      match a:
        case False{}: {==}
        case True{}: (+ht, _) = h; K.bool.ff({El.Eval.step(ds, Bk.Term.Mat{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Efq{}:
      match a:
        case False{}: {==}
        case True{}: (+ht, _) = h; K.bool.ff({El.Eval.step(ds, Bk.Term.Efq{}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      match a:
        case False{}: {==}
        case True{}: (+ht, _) = h; K.bool.ff({El.Eval.step(ds, Bk.Term.Eql{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Rfl{}:
      match a:
        case False{}: {==}
        case True{}: (+ht, _) = h; K.bool.ff({El.Eval.step(ds, Bk.Term.Rfl{}) == None{} : Maybe<Bk.Term>}, ht)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      match a:
        case False{}: K.bool.ff({El.Eval.step(ds, Bk.Term.Rwt{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, h)
        case True{}: (+ht, _) = h; K.bool.ff({El.Eval.step(ds, Bk.Term.Rwt{z0, z1, z2}) == None{} : Maybe<Bk.Term>}, ht)

def st.vals_no_step(+ds: List<&2, Bk.Def>, +t: Bk.Term, +h: {El.Eval.vals(ds, t, False{}) == True{} : Bool}) ->
  {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}:
  st.stops(t, False{}, ds, Nil{}, h)

def st.eval_run_add(m: Nat, +n: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>, +u: Bk.Term,
  +h: {El.Eval.run(m, ds, r) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.run(Nat.add(m, n), ds, r) == El.Eval.steps(n, ds, u) : Maybe<Bk.Term>}:
  match m r:
    case 0n None{}:
      K.bool.ff({El.Eval.run(n, ds, None{}) == El.Eval.steps(n, ds, u) : Maybe<Bk.Term>},
        Equal.cong(Maybe<Bk.Term>, Bool, z => st.maybe_is_some0(Bk.Term, z), None{}, Some{u}, h))
    case 0n Some{+t}:
      +et : {t == u : Bk.Term} = Equal.cong(Maybe<Bk.Term>, Bk.Term, z => st.from_some0(Bk.Term, z, u), Some{t}, Some{u}, h)
      %Equal.sym(Bk.Term, t, u, et) : {El.Eval.run(n, ds, Some{_}) == El.Eval.run(n, ds, Some{u}) : Maybe<Bk.Term>}
      {==}
    case 1n+_ None{}:
      K.bool.ff({None{} == El.Eval.steps(n, ds, u) : Maybe<Bk.Term>},
        Equal.cong(Maybe<Bk.Term>, Bool, z => st.maybe_is_some0(Bk.Term, z), None{}, Some{u}, h))
    case 1n+p Some{+t}:
      st.eval_run_add(p, n, ds, El.Eval.step(ds, t), u, h)

def st.eval_steps_add(+m: Nat, +n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +v: Bk.Term,
  +h1: {El.Eval.steps(m, ds, t) == Some{u} : Maybe<Bk.Term>},
  +h2: {El.Eval.steps(n, ds, u) == Some{v} : Maybe<Bk.Term>}) ->
  {El.Eval.steps(Nat.add(m, n), ds, t) == Some{v} : Maybe<Bk.Term>}:
  Equal.trans(Maybe<Bk.Term>, El.Eval.run(Nat.add(m, n), ds, Some{t}), El.Eval.steps(n, ds, u), Some{v},
    st.eval_run_add(m, n, ds, Some{t}, u, h1), h2)

def st.eval_peak_steps_go(m: Maybe<Bk.Term>, +p: Nat, +ds: List<&2, Bk.Def>, +u: Bk.Term, +s: Nat,
  +h: {SS.Eval.peak.step(m, t2 => SS.Eval.peak(ds, p, t2, u, s)) == True{} : Bool},
  rec: @+t2:Bk.Term -> {SS.Eval.peak(ds, p, t2, u, s) == True{} : Bool} -> {El.Eval.steps(p, ds, t2) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.run(p, ds, m) == Some{u} : Maybe<Bk.Term>}:
  match m:
    case None{}:
      K.bool.ff({El.Eval.run(p, ds, None{}) == Some{u} : Maybe<Bk.Term>}, h)
    case Some{t2}:
      rec(t2, h)

def st.eval_peak_steps(+n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +s: Nat,
  +h: {SS.Eval.peak(ds, n, t, u, s) == True{} : Bool}) ->
  {El.Eval.steps(n, ds, t) == Some{u} : Maybe<Bk.Term>}:
  match n:
    case 0n:
      +eq = C.term.is_eq_ok(t, u, K.bool.and_r(Nat.is_le(Pg.Term.size(t), s), C.Term.is_eq(t, u), h))
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z}, t, u, eq)
    case 1n+p:
      +hs = K.bool.and_r(Nat.is_le(Pg.Term.size(t), s),
        SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, p, t2, u, s)), h)
      st.eval_peak_steps_go(El.Eval.step(ds, t), p, ds, u, s, hs, t2 => ht2 => st.eval_peak_steps(p, ds, t2, u, s, ht2))

def st.eval_peak_trans_go(m: Maybe<Bk.Term>, +p: Nat, +n2: Nat, +ds: List<&2, Bk.Def>, +u: Bk.Term, +v: Bk.Term, +s: Nat,
  +hr: {SS.Eval.peak.step(m, t2 => SS.Eval.peak(ds, p, t2, u, s)) == True{} : Bool},
  rec: @+t2:Bk.Term -> {SS.Eval.peak(ds, p, t2, u, s) == True{} : Bool} -> {SS.Eval.peak(ds, Nat.add(p, n2), t2, v, s) == True{} : Bool}) ->
  {SS.Eval.peak.step(m, t2 => SS.Eval.peak(ds, Nat.add(p, n2), t2, v, s)) == True{} : Bool}:
  match m:
    case None{}:
      hr
    case Some{t2}:
      rec(t2, hr)

def st.eval_peak_trans(+n1: Nat, +n2: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +v: Bk.Term, +s: Nat,
  +h1: {SS.Eval.peak(ds, n1, t, u, s) == True{} : Bool},
  +h2: {SS.Eval.peak(ds, n2, u, v, s) == True{} : Bool}) ->
  {SS.Eval.peak(ds, Nat.add(n1, n2), t, v, s) == True{} : Bool}:
  match n1:
    case 0n:
      +eq = C.term.is_eq_ok(t, u, K.bool.and_r(Nat.is_le(Pg.Term.size(t), s), C.Term.is_eq(t, u), h1))
      %Equal.sym(Bk.Term, t, u, eq) : {SS.Eval.peak(ds, n2, _, v, s) == True{} : Bool}
      h2
    case 1n+p:
      +hsz = K.bool.and_l(Nat.is_le(Pg.Term.size(t), s), SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, p, t2, u, s)), h1)
      +hr = K.bool.and_r(Nat.is_le(Pg.Term.size(t), s), SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, p, t2, u, s)), h1)
      K.bool.and_i(Nat.is_le(Pg.Term.size(t), s), SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, Nat.add(p, n2), t2, v, s)),
        hsz, st.eval_peak_trans_go(El.Eval.step(ds, t), p, n2, ds, u, v, s, hr, t2 => ht2 => st.eval_peak_trans(p, n2, ds, t2, u, v, s, ht2, h2)))

def st.eval_nf_no_step(m: Maybe<Bk.Term>, +h: {SS.Eval.is_nf.of(m) == True{} : Bool}) -> {m == None{} : Maybe<Bk.Term>}:
  match m:
    case None{}:
      {==}
    case Some{x}:
      K.bool.ff({Some{x} == None{} : Maybe<Bk.Term>}, h)

def st.eval_peak_drop_go(m: Maybe<Bk.Term>, +kp: Nat, +np: Nat, +ds: List<&2, Bk.Def>, +t2: Bk.Term, +nf: Bk.Term, +s: Nat,
  +hr: {SS.Eval.peak.step(m, x => SS.Eval.peak(ds, np, x, nf, s)) == True{} : Bool},
  +hs: {El.Eval.run(kp, ds, m) == Some{t2} : Maybe<Bk.Term>},
  rec: @+x:Bk.Term -> {SS.Eval.peak(ds, np, x, nf, s) == True{} : Bool} -> {El.Eval.steps(kp, ds, x) == Some{t2} : Maybe<Bk.Term>} ->
    {Nat.is_le(kp, np) && SS.Eval.peak(ds, Nat.sub(np, kp), t2, nf, s) == True{} : Bool}) ->
  {Nat.is_le(kp, np) && SS.Eval.peak(ds, Nat.sub(np, kp), t2, nf, s) == True{} : Bool}:
  match m:
    case None{}:
      K.bool.ff({Nat.is_le(kp, np) && SS.Eval.peak(ds, Nat.sub(np, kp), t2, nf, s) == True{} : Bool}, hr)
    case Some{x}:
      rec(x, hr, hs)

def st.eval_run_none(k: Nat, +ds: List<&2, Bk.Def>) -> {El.Eval.run(k, ds, None{}) == None{} : Maybe<Bk.Term>}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def st.peak_head_sz(k: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +nf: Bk.Term, +s: Nat,
  +hpk: {SS.Eval.peak(ds, k, t, nf, s) == True{} : Bool}) -> {Nat.is_le(Pg.Term.size(t), s) == True{} : Bool}:
  match k:
    case 0n:
      K.bool.and_l(Nat.is_le(Pg.Term.size(t), s), C.Term.is_eq(t, nf), hpk)
    case 1n+kp:
      K.bool.and_l(Nat.is_le(Pg.Term.size(t), s), SS.Eval.peak.step(El.Eval.step(ds, t), z => SS.Eval.peak(ds, kp, z, nf, s)), hpk)

def st.eval_peak_drop(+k: Nat, +n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, +nf: Bk.Term, +s: Nat,
  +hnf: {El.Eval.step(ds, nf) == None{} : Maybe<Bk.Term>},
  +hp: {SS.Eval.peak(ds, n, t, nf, s) == True{} : Bool},
  +hs: {El.Eval.steps(k, ds, t) == Some{t2} : Maybe<Bk.Term>}) ->
  {Nat.is_le(k, n) && SS.Eval.peak(ds, Nat.sub(n, k), t2, nf, s) == True{} : Bool}:
  match k n:
    case 0n _:
      +et : {t == t2 : Bk.Term} = Equal.cong(Maybe<Bk.Term>, Bk.Term, z => st.from_some0(Bk.Term, z, t2), Some{t}, Some{t2}, hs)
      K.bool.and_i(Nat.is_le(0n, n), SS.Eval.peak(ds, Nat.sub(n, 0n), t2, nf, s), st.nat_le_0(n),
        %et : {SS.Eval.peak(ds, Nat.sub(n, 0n), _, nf, s) == True{} : Bool}
        %Equal.sym(Nat, Nat.sub(n, 0n), n, st.nat_sub_zero(n)) : {SS.Eval.peak(ds, _, t, nf, s) == True{} : Bool}
        hp)
    case 1n+kp 0n:
      +eq = C.term.is_eq_ok(t, nf, K.bool.and_r(Nat.is_le(Pg.Term.size(t), s), C.Term.is_eq(t, nf), hp))
      +ens : {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>} =
        %Equal.sym(Bk.Term, t, nf, eq) : {El.Eval.step(ds, _) == None{} : Maybe<Bk.Term>}
        hnf
      +hbad : {El.Eval.run(kp, ds, None{}) == Some{t2} : Maybe<Bk.Term>} =
        (%ens : {El.Eval.run(kp, ds, _) == Some{t2} : Maybe<Bk.Term>}; hs)
      +hnone : {El.Eval.run(kp, ds, None{}) == None{} : Maybe<Bk.Term>} = st.eval_run_none(kp, ds)
      K.bool.ff({False{} && SS.Eval.peak(ds, 0n, t2, nf, s) == True{} : Bool},
        Equal.cong(Maybe<Bk.Term>, Bool, z => st.maybe_is_some0(Bk.Term, z), None{}, Some{t2},
          Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(kp, ds, None{}), Some{t2},
            Equal.sym(Maybe<Bk.Term>, El.Eval.run(kp, ds, None{}), None{}, hnone), hbad)))
    case 1n+kp 1n+np:
      +hr = K.bool.and_r(Nat.is_le(Pg.Term.size(t), s), SS.Eval.peak.step(El.Eval.step(ds, t), x => SS.Eval.peak(ds, np, x, nf, s)), hp)
      st.eval_peak_drop_go(El.Eval.step(ds, t), kp, np, ds, t2, nf, s, hr, hs,
        x => hrx => hsx => st.eval_peak_drop(kp, np, ds, x, t2, nf, s, hnf, hrx, hsx))

def st.steps1_of_step(+ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, bd: SS.Bound,
  +hst: {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>},
  tb: SS.TermBound(ds, t, bd)) -> SS.Steps1B(ds, t, t2, bd):
  match bd:
    case SS.Bound.any{}:
      (0n,
        %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{t2}, hst) : {El.Eval.run(0n, ds, _) == Some{t2} : Maybe<Bk.Term>}
        {==})
    case SS.Bound.fin{+n, +s, _}:
      (+k, p1) = tb
      (+nf, hp0) = p1
      +hpr = st.and3_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), hp0)
      +hkn = K.bool.and_l(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s) && El.Eval.vals(ds, nf, False{}), hpr)
      +h2 = K.bool.and_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s) && El.Eval.vals(ds, nf, False{}), hpr)
      +hpk = K.bool.and_l(SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), h2)
      +hval = K.bool.and_r(SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), h2)
      +es1 : {El.Eval.steps(1n, ds, t) == Some{t2} : Maybe<Bk.Term>} =
        %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{t2}, hst) : {El.Eval.run(0n, ds, _) == Some{t2} : Maybe<Bk.Term>}
        {==}
      +hdr = st.eval_peak_drop(1n, k, ds, t, t2, nf, s, st.vals_no_step(ds, nf, hval), hpk, es1)
      +h1k = K.bool.and_l(Nat.is_le(1n, k), SS.Eval.peak(ds, Nat.sub(k, 1n), t2, nf, s), hdr)
      +hpk2 = K.bool.and_r(Nat.is_le(1n, k), SS.Eval.peak(ds, Nat.sub(k, 1n), t2, nf, s), hdr)
      +hsz1 = st.peak_head_sz(k, ds, t, nf, s, hpk)
      +hsz2 = st.peak_head_sz(Nat.sub(k, 1n), ds, t2, nf, s, hpk2)
      +hpeak1 : {SS.Eval.peak(ds, 1n, t, t2, s) == True{} : Bool} =
        K.bool.and_i(Nat.is_le(Pg.Term.size(t), s), SS.Eval.peak.step(El.Eval.step(ds, t), z => SS.Eval.peak(ds, 0n, z, t2, s)),
          hsz1,
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{t2}, hst) : {SS.Eval.peak.step(_, z => SS.Eval.peak(ds, 0n, z, t2, s)) == True{} : Bool}
          K.bool.and_i(Nat.is_le(Pg.Term.size(t2), s), C.Term.is_eq(t2, t2), hsz2, C.term.is_eq_refl(t2)))
      (0n, K.bool.and_i(Nat.is_le(1n, n), SS.Eval.peak(ds, 1n, t, t2, s), st.nat_le_trans(1n, k, n, h1k, hkn), hpeak1))

# Advance TermBound across 1+j steps: strictly decreases n in Bound.fin!
def st.termbound_step1(+ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, +n: Nat, +s: Nat, +cap: Nat,
  tb: SS.TermBound(ds, t, SS.Bound.fin{n, s, cap}),
  h1: SS.Steps1B(ds, t, t2, SS.Bound.fin{n, s, cap})) ->
  &m:Nat -> {Nat.is_lt(m, n) == True{} : Bool} & SS.TermBound(ds, t2, SS.Bound.fin{m, s, cap}):
  (+k, p1) = tb
  (+nf, hp0) = p1
  (+j, hj) = h1
  +hpr = st.and3_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), hp0)
  +hkn = K.bool.and_l(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s) && El.Eval.vals(ds, nf, False{}), hpr)
  +h2 = K.bool.and_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s) && El.Eval.vals(ds, nf, False{}), hpr)
  +hpk = K.bool.and_l(SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), h2)
  +hval = K.bool.and_r(SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), h2)
  +hjpk = K.bool.and_r(Nat.is_le(1n+j, n), SS.Eval.peak(ds, 1n+j, t, t2, s), hj)
  +es = st.eval_peak_steps(1n+j, ds, t, t2, s, hjpk)
  +hdr = st.eval_peak_drop(1n+j, k, ds, t, t2, nf, s, st.vals_no_step(ds, nf, hval), hpk, es)
  +hjk = K.bool.and_l(Nat.is_le(1n+j, k), SS.Eval.peak(ds, Nat.sub(k, 1n+j), t2, nf, s), hdr)
  +hpk2 = K.bool.and_r(Nat.is_le(1n+j, k), SS.Eval.peak(ds, Nat.sub(k, 1n+j), t2, nf, s), hdr)
  +m = Nat.sub(k, 1n+j)
  +hlt_k : {Nat.is_le(1n+m, k) == True{} : Bool} =
    %st.nat_sub_add(1n+j, k, hjk) : {Nat.is_le(1n+m, _) == True{} : Bool}
    st.nat_le_add_l(j, m)
  +hlt : {Nat.is_lt(m, n) == True{} : Bool} = st.nat_lt_le(m, k, n, hlt_k, hkn)
  (m, (hlt, (m, (nf, st.and3_l(Nat.is_le(m, m), SS.Eval.peak(ds, m, t2, nf, s), El.Eval.vals(ds, nf, False{}),
    K.bool.and_i(Nat.is_le(m, m), SS.Eval.peak(ds, m, t2, nf, s) && El.Eval.vals(ds, nf, False{}),
    st.nat_le_refl(m), K.bool.and_i(SS.Eval.peak(ds, m, t2, nf, s), El.Eval.vals(ds, nf, False{}), hpk2, hval)))))))

def st.steps1_trans_any(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +v: Bk.Term,
  h1: SS.Steps1B(ds, t, u, SS.Bound.any{}), h2: SS.Steps1B(ds, u, v, SS.Bound.any{})) ->
  SS.Steps1B(ds, t, v, SS.Bound.any{}):
  (+k1, e1) = h1
  (+k2, e2) = h2
  (Nat.add(k1, 1n+k2), st.eval_steps_add(1n+k1, 1n+k2, ds, t, u, v, e1, e2))

def st.steps1_trans_fin(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +v: Bk.Term,
  +n: Nat, +m: Nat, +s: Nat, +cap: Nat,
  tb: SS.TermBound(ds, t, SS.Bound.fin{n, s, cap}),
  h1: SS.Steps1B(ds, t, u, SS.Bound.fin{n, s, cap}),
  h2: SS.Steps1B(ds, u, v, SS.Bound.fin{m, s, cap})) ->
  SS.Steps1B(ds, t, v, SS.Bound.fin{n, s, cap}):
  (+k, p1) = tb
  (+nf, hp0) = p1
  (+j1, hj1) = h1
  (+j2, hj2) = h2
  +hpr = st.and3_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), hp0)
  +hkn = K.bool.and_l(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s) && El.Eval.vals(ds, nf, False{}), hpr)
  +h2p = K.bool.and_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s) && El.Eval.vals(ds, nf, False{}), hpr)
  +hpk = K.bool.and_l(SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), h2p)
  +hval = K.bool.and_r(SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), h2p)
  +hpk1 = K.bool.and_r(Nat.is_le(1n+j1, n), SS.Eval.peak(ds, 1n+j1, t, u, s), hj1)
  +hpk2 = K.bool.and_r(Nat.is_le(1n+j2, m), SS.Eval.peak(ds, 1n+j2, u, v, s), hj2)
  +hpk12 : {SS.Eval.peak(ds, Nat.add(1n+j1, 1n+j2), t, v, s) == True{} : Bool} =
    st.eval_peak_trans(1n+j1, 1n+j2, ds, t, u, v, s, hpk1, hpk2)
  +es12 = st.eval_peak_steps(Nat.add(1n+j1, 1n+j2), ds, t, v, s, hpk12)
  +hdr = st.eval_peak_drop(Nat.add(1n+j1, 1n+j2), k, ds, t, v, nf, s, st.vals_no_step(ds, nf, hval), hpk, es12)
  +hle_k = K.bool.and_l(Nat.is_le(Nat.add(1n+j1, 1n+j2), k), SS.Eval.peak(ds, Nat.sub(k, Nat.add(1n+j1, 1n+j2)), v, nf, s), hdr)
  (Nat.add(j1, 1n+j2), K.bool.and_i(Nat.is_le(1n+Nat.add(j1, 1n+j2), n),
    SS.Eval.peak(ds, 1n+Nat.add(j1, 1n+j2), t, v, s), st.nat_le_trans(1n+Nat.add(j1, 1n+j2), k, n, hle_k, hkn), hpk12))

def st.stuck_of_steps1(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, bd: SS.Bound,
  h1: SS.Steps1B(ds, t, u, bd), hs: SS.Eval.stuck(ds, u)) -> SS.Eval.stuck(ds, t):
  match bd:
    case SS.Bound.any{}:
      (+k1, es1) = h1
      (+k2, p1) = hs
      (+w, p2) = p1
      (+es2, p3) = p2
      (Nat.add(1n+k1, k2), (w, (st.eval_steps_add(1n+k1, k2, ds, t, u, w, es1, es2), p3)))
    case SS.Bound.fin{+n, +s, _}:
      (+k1, hk1) = h1
      (+k2, p1) = hs
      (+w, p2) = p1
      (+es2, p3) = p2
      +es1 = st.eval_peak_steps(1n+k1, ds, t, u, s, K.bool.and_r(Nat.is_le(1n+k1, n), SS.Eval.peak(ds, 1n+k1, t, u, s), hk1))
      (Nat.add(1n+k1, k2), (w, (st.eval_steps_add(1n+k1, k2, ds, t, u, w, es1, es2), p3)))

def st.steps1_of_10(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +v: Bk.Term, bd: SS.Bound,
  tb: SS.TermBound(ds, t, bd), h1: SS.Steps1B(ds, t, u, bd), h0: SS.Steps0B(ds, u, v, bd)) ->
  SS.Steps1B(ds, t, v, bd):
  match bd:
    case SS.Bound.any{}:
      (+k1, e1) = h1
      (+k0, e0) = h0
      (Nat.add(k1, k0), st.eval_steps_add(1n+k1, k0, ds, t, u, v, e1, e0))
    case SS.Bound.fin{+n, +s, _}:
      (+k, p1) = tb
      (+nf, hp0) = p1
      (+j1, hj1) = h1
      (+j0, hj0) = h0
      +hpr = st.and3_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), hp0)
      +hkn = K.bool.and_l(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s) && El.Eval.vals(ds, nf, False{}), hpr)
      +h2p = K.bool.and_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s) && El.Eval.vals(ds, nf, False{}), hpr)
      +hpk = K.bool.and_l(SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), h2p)
      +hval = K.bool.and_r(SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), h2p)
      +hpk1 = K.bool.and_r(Nat.is_le(1n+j1, n), SS.Eval.peak(ds, 1n+j1, t, u, s), hj1)
      +hpk0 = K.bool.and_r(Nat.is_le(j0, n), SS.Eval.peak(ds, j0, u, v, s), hj0)
      +hpk10 = st.eval_peak_trans(1n+j1, j0, ds, t, u, v, s, hpk1, hpk0)
      +es10 = st.eval_peak_steps(Nat.add(1n+j1, j0), ds, t, v, s, hpk10)
      +hdr = st.eval_peak_drop(Nat.add(1n+j1, j0), k, ds, t, v, nf, s, st.vals_no_step(ds, nf, hval), hpk, es10)
      +hle_k = K.bool.and_l(Nat.is_le(Nat.add(1n+j1, j0), k), SS.Eval.peak(ds, Nat.sub(k, Nat.add(1n+j1, j0)), v, nf, s), hdr)
      (Nat.add(j1, j0), K.bool.and_i(Nat.is_le(1n+Nat.add(j1, j0), n),
        SS.Eval.peak(ds, 1n+Nat.add(j1, j0), t, v, s), st.nat_le_trans(1n+Nat.add(j1, j0), k, n, hle_k, hkn), hpk10))

# a term with no step that peaks at nf is nf
def st.peak_nostep_eq(+p: Nat, +ds: List<&2, Bk.Def>, +w: Bk.Term, +nf: Bk.Term, +s: Nat,
  +hsw: {El.Eval.step(ds, w) == None{} : Maybe<Bk.Term>},
  +h: {SS.Eval.peak(ds, p, w, nf, s) == True{} : Bool}) -> {w == nf : Bk.Term}:
  match p:
    case 0n:
      C.term.is_eq_ok(w, nf, K.bool.and_r(Nat.is_le(Pg.Term.size(w), s), C.Term.is_eq(w, nf), h))
    case 1n+q:
      +hr = K.bool.and_r(Nat.is_le(Pg.Term.size(w), s), SS.Eval.peak.step(El.Eval.step(ds, w), z => SS.Eval.peak(ds, q, z, nf, s)), h)
      +hbad : {SS.Eval.peak.step(None{}, z => SS.Eval.peak(ds, q, z, nf, s)) == True{} : Bool} =
        (%hsw : {SS.Eval.peak.step(_, z => SS.Eval.peak(ds, q, z, nf, s)) == True{} : Bool}; hr)
      K.bool.ff({w == nf : Bk.Term}, hbad)

# a term with no step reaches only itself
def st.steps_nostep_eq(+d: Nat, +ds: List<&2, Bk.Def>, +w: Bk.Term, +v: Bk.Term,
  +hsw: {El.Eval.step(ds, w) == None{} : Maybe<Bk.Term>},
  +h: {El.Eval.steps(d, ds, w) == Some{v} : Maybe<Bk.Term>}) -> {w == v : Bk.Term}:
  match d:
    case 0n:
      Equal.cong(Maybe<Bk.Term>, Bk.Term, z => st.from_some0(Bk.Term, z, v), Some{w}, Some{v}, h)
    case 1n+dp:
      +h2 : {El.Eval.run(dp, ds, None{}) == Some{v} : Maybe<Bk.Term>} =
        (%hsw : {El.Eval.run(dp, ds, _) == Some{v} : Maybe<Bk.Term>}; h)
      +h3 : {None{} == Some{v} : Maybe<Bk.Term>} =
        Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(dp, ds, None{}), Some{v},
          Equal.sym(Maybe<Bk.Term>, El.Eval.run(dp, ds, None{}), None{}, st.eval_run_none(dp, ds)), h2)
      K.bool.ff({w == v : Bk.Term}, Equal.cong(Maybe<Bk.Term>, Bool, z => st.maybe_is_some0(Bk.Term, z), None{}, Some{v}, h3))

# two runs from r, one ending at w with no step: the other end u reaches w
def st.run_drop(n: Nat, +m: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>, +u: Bk.Term, +w: Bk.Term,
  +hsw: {El.Eval.step(ds, w) == None{} : Maybe<Bk.Term>},
  +hm: {El.Eval.run(m, ds, r) == Some{w} : Maybe<Bk.Term>},
  +hn: {El.Eval.run(n, ds, r) == Some{u} : Maybe<Bk.Term>}) ->
  &d:Nat -> {El.Eval.steps(d, ds, u) == Some{w} : Maybe<Bk.Term>}:
  match n:
    case 0n:
      (m, (%hn : {El.Eval.run(m, ds, _) == Some{w} : Maybe<Bk.Term>}; hm))
    case 1n+np:
      match m r:
        case 0n _:
          +h1 : {El.Eval.run(1n+np, ds, Some{w}) == Some{u} : Maybe<Bk.Term>} =
            (%hm : {El.Eval.run(1n+np, ds, _) == Some{u} : Maybe<Bk.Term>}; hn)
          +h2 : {El.Eval.run(np, ds, None{}) == Some{u} : Maybe<Bk.Term>} =
            (%hsw : {El.Eval.run(np, ds, _) == Some{u} : Maybe<Bk.Term>}; h1)
          +h3 : {None{} == Some{u} : Maybe<Bk.Term>} =
            Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(np, ds, None{}), Some{u},
              Equal.sym(Maybe<Bk.Term>, El.Eval.run(np, ds, None{}), None{}, st.eval_run_none(np, ds)), h2)
          K.bool.ff(&d:Nat -> {El.Eval.steps(d, ds, u) == Some{w} : Maybe<Bk.Term>},
            Equal.cong(Maybe<Bk.Term>, Bool, z => st.maybe_is_some0(Bk.Term, z), None{}, Some{u}, h3))
        case 1n+_ None{}:
          K.bool.ff(&d:Nat -> {El.Eval.steps(d, ds, u) == Some{w} : Maybe<Bk.Term>},
            Equal.cong(Maybe<Bk.Term>, Bool, z => st.maybe_is_some0(Bk.Term, z), None{}, Some{w}, hm))
        case 1n+mp Some{x}:
          st.run_drop(np, mp, ds, El.Eval.step(ds, x), u, w, hsw, hm, hn)

# Case-tree postcondition: identical to SS.TailPost but with Steps1B relative to CallTerm(self_k, p_args)
def Rel1(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +bd: SS.Bound) -> Type:
  Or(SS.Steps1B(ds, t, u, bd), SS.Eval.stuck(ds, t) & SS.Eval.stuck(ds, u))

def st.termbound_not_stuck(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +s: Nat, +cap: Nat,
  tb: SS.TermBound(ds, t, SS.Bound.fin{n, s, cap}), hstk: SS.Eval.stuck(ds, t)) -> Empty:
  (+k, p1) = tb
  (+nf, hp0) = p1
  (+k2, q1) = hstk
  (+w, q2) = q1
  (es2, q3) = q2
  (hvw, hsw) = q3
  +hpr = st.and3_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), hp0)
  +h2 = K.bool.and_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s) && El.Eval.vals(ds, nf, False{}), hpr)
  +hpk = K.bool.and_l(SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), h2)
  +hval = K.bool.and_r(SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), h2)
  +hdr = st.eval_peak_drop(k2, k, ds, t, w, nf, s, st.vals_no_step(ds, nf, hval), hpk, es2)
  +hpw = K.bool.and_r(Nat.is_le(k2, k), SS.Eval.peak(ds, Nat.sub(k, k2), w, nf, s), hdr)
  +ew = st.peak_nostep_eq(Nat.sub(k, k2), ds, w, nf, s, hsw, hpw)
  +hbad : {El.Eval.vals(ds, nf, False{}) == False{} : Bool} = (%ew : {El.Eval.vals(ds, _, False{}) == False{} : Bool}; hvw)
  K.bool.ff(Empty, Equal.trans(Bool, False{}, El.Eval.vals(ds, nf, False{}), True{},
    Equal.sym(Bool, El.Eval.vals(ds, nf, False{}), False{}, hbad), hval))

def st.rel1_fin_steps(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +n: Nat, +s: Nat, +cap: Nat,
  tb: SS.TermBound(ds, t, SS.Bound.fin{n, s, cap}), hrel: Rel1(ds, t, u, SS.Bound.fin{n, s, cap})) ->
  SS.Steps1B(ds, t, u, SS.Bound.fin{n, s, cap}):
  match hrel:
    case Inl{hs}:
      hs
    case Inr{Tuple{hstk, _}}:
      Empty.absurd(SS.Steps1B(ds, t, u, SS.Bound.fin{n, s, cap}), st.termbound_not_stuck(ds, t, n, s, cap, tb, hstk))

def st.stuck_of_steps1_r(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term,
  h1: SS.Steps1B(ds, t, u, SS.Bound.any{}), hstk: SS.Eval.stuck(ds, t)) -> SS.Eval.stuck(ds, u):
  (+j, e1) = h1
  (+k, q1) = hstk
  (+w, q2) = q1
  (es, q3) = q2
  (hv, hs0) = q3
  +hs : {El.Eval.step(ds, w) == None{} : Maybe<Bk.Term>} = hs0
  st.sig_elim(Nat, d => {El.Eval.steps(d, ds, u) == Some{w} : Maybe<Bk.Term>}, SS.Eval.stuck(ds, u),
    st.run_drop(1n+j, k, ds, Some{t}, u, w, hs, es, e1),
    d => ed => (d, (w, (ed, (hv, hs)))))

def st.rel1_trans_any(+ds: List<&2, Bk.Def>, +t0: Bk.Term, +t1: Bk.Term, +t2: Bk.Term,
  h01: Rel1(ds, t0, t1, SS.Bound.any{}), h12: Rel1(ds, t1, t2, SS.Bound.any{})) ->
  Rel1(ds, t0, t2, SS.Bound.any{}):
  match h01 h12:
    case Inl{s01} Inl{s12}:
      Inl{st.steps1_trans_any(ds, t0, t1, t2, s01, s12)}
    case Inl{s01} Inr{Tuple{hs1, hs2}}:
      Inr{(st.stuck_of_steps1(ds, t0, t1, SS.Bound.any{}, s01, hs1), hs2)}
    case Inr{Tuple{hs0, hs1}} Inl{s12}:
      Inr{(hs0, st.stuck_of_steps1_r(ds, t1, t2, s12, hs1))}
    case Inr{Tuple{hs0, _}} Inr{Tuple{_, hs2}}:
      Inr{(hs0, hs2)}

# a stuck run never reaches a value
def st.stuck_not_val(+ds: List<&2, Bk.Def>, +t1: Bk.Term, +v: Bk.Term,
  h1v: SS.Steps1B(ds, t1, v, SS.Bound.any{}), +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hs1: SS.Eval.stuck(ds, t1)) -> Empty:
  (+j, e1v) = h1v
  (+k, q1) = hs1
  (+w, q2) = q1
  (es, q3) = q2
  (hvw, hsw) = q3
  st.sig_elim(Nat, d => {El.Eval.steps(d, ds, w) == Some{v} : Maybe<Bk.Term>}, Empty,
    st.run_drop(k, 1n+j, ds, Some{t1}, w, v, st.vals_no_step(ds, v, hv), e1v, es),
    d => ed =>
      +ewv = st.steps_nostep_eq(d, ds, w, v, hsw, ed)
      +hbad : {El.Eval.vals(ds, v, False{}) == False{} : Bool} = (%ewv : {El.Eval.vals(ds, _, False{}) == False{} : Bool}; hvw)
      K.bool.ff(Empty, Equal.trans(Bool, False{}, El.Eval.vals(ds, v, False{}), True{},
        Equal.sym(Bool, El.Eval.vals(ds, v, False{}), False{}, hbad), hv)))

def st.rel1_steps_val_any(+ds: List<&2, Bk.Def>, +t0: Bk.Term, +t1: Bk.Term, +v: Bk.Term,
  h01: Rel1(ds, t0, t1, SS.Bound.any{}), h1v: SS.Steps1B(ds, t1, v, SS.Bound.any{}),
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool}) -> SS.Steps1B(ds, t0, v, SS.Bound.any{}):
  match h01:
    case Inl{s01}:
      st.steps1_trans_any(ds, t0, t1, v, s01, h1v)
    case Inr{Tuple{_, hs1}}:
      Empty.absurd(SS.Steps1B(ds, t0, v, SS.Bound.any{}), st.stuck_not_val(ds, t1, v, h1v, hv, hs1))

def st.rel1_stuck_any(+ds: List<&2, Bk.Def>, +t0: Bk.Term, +t1: Bk.Term,
  h01: Rel1(ds, t0, t1, SS.Bound.any{}), hs1: SS.Eval.stuck(ds, t1)) -> SS.Eval.stuck(ds, t0):
  match h01:
    case Inl{s01}:
      st.stuck_of_steps1(ds, t0, t1, SS.Bound.any{}, s01, hs1)
    case Inr{Tuple{hs0, _}}:
      hs0

def st.rel1_compose_any(+ds: List<&2, Bk.Def>, +t0: Bk.Term, +t1: Bk.Term, +t2: Bk.Term,
  hist: Or({t1 == t0 : Bk.Term}, Rel1(ds, t0, t1, SS.Bound.any{})),
  step: Rel1(ds, t1, t2, SS.Bound.any{})) -> Rel1(ds, t0, t2, SS.Bound.any{}):
  match hist:
    case Inl{e10}:
      %e10 : Rel1(ds, _, t2, SS.Bound.any{})
      step
    case Inr{h01}:
      st.rel1_trans_any(ds, t0, t1, t2, h01, step)

def st.val_compose_any(+ds: List<&2, Bk.Def>, +t0: Bk.Term, +t1: Bk.Term, +v: Bk.Term,
  hist: Or({t1 == t0 : Bk.Term}, Rel1(ds, t0, t1, SS.Bound.any{})),
  step: SS.Steps1B(ds, t1, v, SS.Bound.any{}),
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool}) -> SS.Steps1B(ds, t0, v, SS.Bound.any{}):
  match hist:
    case Inl{e10}:
      %e10 : SS.Steps1B(ds, _, v, SS.Bound.any{})
      step
    case Inr{h01}:
      st.rel1_steps_val_any(ds, t0, t1, v, h01, step, hv)

def st.stuck_compose_any(+ds: List<&2, Bk.Def>, +t0: Bk.Term, +t1: Bk.Term,
  hist: Or({t1 == t0 : Bk.Term}, Rel1(ds, t0, t1, SS.Bound.any{})),
  hs1: SS.Eval.stuck(ds, t1)) -> SS.Eval.stuck(ds, t0):
  match hist:
    case Inl{e10}:
      %e10 : SS.Eval.stuck(ds, _)
      hs1
    case Inr{h01}:
      st.rel1_stuck_any(ds, t0, t1, h01, hs1)

def TreePost.of(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +uses_loop: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +st2: Cr.Cir.State
) -> Type:
  match code_n:
    case 0n:
      &L2:List<&2, U32> -> &p_args2:List<&2, El.Arg> ->
        {uses_loop && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) &&
          SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), p_args2) &&
          SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args2) &&
          SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, p_args2), rs_caller), sp, fs, []) &&
          SS.MemOk(x, st, st2, L2, bd) && SS.Kept(st, st2, rs_caller) == True{} : Bool} &
        Rel1(Hp.Cx.ds(x), SS.CallTerm(self_k, p_args), SS.CallTerm(self_k, p_args2), bd)
    case 1n:
      &L2:List<&2, U32> -> &v:Bk.Term ->
        {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
          El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, st, st2, L2, bd) && SS.Kept(st, st2, rs_caller) == True{} : Bool} &
        SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(self_k, p_args), v, bd)
    case 2n:
      &L2:List<&2, U32> -> &u:Bk.Term ->
        {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []) &&
          SS.MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        Or(Or(SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(self_k, p_args), u, bd),
              SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(self_k, p_args)) & SS.Eval.stuck(Hp.Cx.ds(x), u)),
           {loop_in && C.Term.is_eq(u, SS.CallTerm(self_k, p_args)) == True{} : Bool})
    case 3n:
      &L2:List<&2, U32> ->
        {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []) &&
          SS.MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(self_k, p_args))
    case 4n:
      &L2:List<&2, U32> ->
        {Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) &&
          SS.MemOk(x, st, st2, L2, bd) == True{} : Bool}
    case _:
      Empty

def TreePost(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +uses_loop: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +st2: Cr.Cir.State
) -> Type:
  {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
  TreePost.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, qm,
    uses_loop, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)

# Lift SS.TailPost (for a leaf target stepped from CallTerm in >= 1 step) into TreePost
def st.tail_to_tree_post(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +uses_loop: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State,
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(self_k, p_args), bd),
  h1: SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(self_k, p_args), target, bd),
  ht: SS.TailPost.of(code_n, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)
) -> TreePost.of(code_n, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, p_args, rs_caller, sp, fs, bd, st2):
  match code_n:
    case 0n:
      (+L2, p1) = ht
      (+pa2, p2) = p1
      (+hb, hor) = p2
      match hor:
        case Inl{h0}:
          (L2, (pa2, (hb, Inl{st.steps1_of_10(Hp.Cx.ds(x), SS.CallTerm(self_k, p_args), target, SS.CallTerm(self_k, pa2), bd, tb, h1, h0)})))
        case Inr{Tuple{s1, s2}}:
          (L2, (pa2, (hb, Inr{(st.stuck_of_steps1(Hp.Cx.ds(x), SS.CallTerm(self_k, p_args), target, bd, h1, s1), s2)})))
    case 1n:
      (+L2, p1) = ht
      (+v, p2) = p1
      (+hb, h0) = p2
      (L2, (v, (hb, st.steps1_of_10(Hp.Cx.ds(x), SS.CallTerm(self_k, p_args), target, v, bd, tb, h1, h0))))
    case 2n:
      (+L2, p1) = ht
      (+u, p2) = p1
      (+hb, hor) = p2
      match hor:
        case Inl{Inl{h0}}:
          (L2, (u, (hb, Inl{Inl{st.steps1_of_10(Hp.Cx.ds(x), SS.CallTerm(self_k, p_args), target, u, bd, tb, h1, h0)}})))
        case Inl{Inr{Tuple{s1, s2}}}:
          (L2, (u, (hb, Inl{Inr{(st.stuck_of_steps1(Hp.Cx.ds(x), SS.CallTerm(self_k, p_args), target, bd, h1, s1), s2)}})))
        case Inr{hlp}:
          (L2, (u, (hb, Inr{hlp})))
    case 3n:
      (+L2, p1) = ht
      (+hb, hstk) = p1
      (L2, (hb, st.stuck_of_steps1(Hp.Cx.ds(x), SS.CallTerm(self_k, p_args), target, bd, h1, hstk)))
    case 4n:
      ht
    case 5n+_:
      ht

# =============================================================================
# Section 3: Cg.wrap_body -> SS.FuncOk (non-looping & self-tail-recursive!)
# =============================================================================

# Body contract expected by Cg.wrap_body(ar, ul, body)
# no n with 1 + n <= n
def st.nat_succ_le_self(n: Nat, +h: {Nat.is_le(1n+n, n) == True{} : Bool}) -> Empty:
  match n:
    case 0n:
      K.bool.ff(Empty, h)
    case 1n+p:
      st.nat_succ_le_self(p, h)

def st.u32_lt_le_ff(+a: U32, +b: U32, +hlt: {U32.is_lt(a, b) == True{} : Bool}, +hle: {U32.is_le(b, a) == True{} : Bool}) -> Empty:
  +haa = VM.vm.u32_lt_le(a, b, a, hlt, hle)
  +hn = VM.vm.u32_le_to_nat(U32.inc(a), a, VM.vm.u32_inc_le_lt(a, a, haa))
  +e = VM.vm.u32_inc_nat_lt(a, a, haa)
  +h2 : {Nat.is_le(1n+U32.to_nat(a), U32.to_nat(a)) == True{} : Bool} = (%e : {Nat.is_le(_, U32.to_nat(a)) == True{} : Bool}; hn)
  st.nat_succ_le_self(U32.to_nat(a), h2)

def st.or_ff(a: Bool, -b: Bool, +hf: {a == False{} : Bool}, +h: {Bool.or(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      K.bool.tf({b == True{} : Bool}, hf)
    case False{}:
      h

# 307 <= im, from RefMetaOk
def st.im307(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +rm: {VM.RefMetaOkB(x, meta, m) == True{} : Bool}) ->
  {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool}:
  K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)), SS.TblF3Low(25n, Mc.I.table(), m),
    K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && SS.TblF3Low(25n, Mc.I.table(), m), SS.RefMetaOk.go(Hp.Cx.img(x), x, meta, m, 0n), rm))

# Hp.ImgOK.cg moves along I.ImgOK.agree (as se.hic.agree of sem_expr)
def st.cg_agree(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hic: {Hp.ImgOK.cg(x, m) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, m, m2) == True{} : Bool}) ->
  {Hp.ImgOK.cg(x, m2) == True{} : Bool}:
  K.bool.case(U32.is_lt(Hp.Cx.im(x), 307), {Hp.ImgOK.cg(x, m2) == True{} : Bool},
    hlt => Empty.absurd({Hp.ImgOK.cg(x, m2) == True{} : Bool}, st.u32_lt_le_ff(Hp.Cx.im(x), 307, hlt, h307)),
    hf => (
      +ha = st.or_ff(U32.is_lt(Hp.Cx.im(x), 307),
        I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) && I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2),
        hf, {(%I.ImgOK.agree.eq(x, m, m2) : {_ == True{} : Bool}; hag) :
          {U32.is_lt(Hp.Cx.im(x), 307) || (I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) &&
            I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2)) == True{} : Bool}})
      +ha12 = K.bool.and_l(I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2), I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2), ha)
      +ha3 = K.bool.and_r(I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2), I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2), ha)
      +ha1 = K.bool.and_l(I.ImgOK.agree.go(282n, 1, m, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2), ha12)
      {(%Equal.sym(Bool, Hp.ImgOK.cg(x, m2), Hp.ImgOK.cgw(x, Hp.CgMeta(Hp.Cx.ds(x)), m2), Hp.ImgOK.cg.eq(x, m2)) : {_ == True{} : Bool};
        IP.img.cg.wframe(x, Hp.CgMeta(Hp.Cx.ds(x)), m, m2, ha1, ha3,
          {(%Hp.ImgOK.cg.eq(x, m) : {_ == True{} : Bool}; hic) : {Hp.ImgOK.cgw(x, Hp.CgMeta(Hp.Cx.ds(x)), m) == True{} : Bool}})) :
        {Hp.ImgOK.cg(x, m2) == True{} : Bool}}))

# sx.VmF (sem_expr_main) moves along I.ImgOK.agree (as sx.vm.frame; its proof needs se.hic.agree_w of sem_expr)
def st.vmf_keep(+x: Hp.Cx, +meta: Mc.Img.Trie, +st0: Cr.Cir.State, +s: Cr.Cir.State,
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(s)) == True{} : Bool},
  +h: {VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st0)) && Hp.ImgOK.cg(x, Lg.St.cells(st0)) == True{} : Bool}) -> {VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(s)) && Hp.ImgOK.cg(x, Lg.St.cells(s)) == True{} : Bool}:
  +hmr = K.bool.and_l(VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st0)), Hp.ImgOK.cg(x, Lg.St.cells(st0)), h)
  +hmp = K.bool.and_l(VM.MetaPrimOkB(x, meta), VM.RefMetaOkB(x, meta, Lg.St.cells(st0)), hmr)
  +rm0 = K.bool.and_r(VM.MetaPrimOkB(x, meta), VM.RefMetaOkB(x, meta, Lg.St.cells(st0)), hmr)
  +ic0 = K.bool.and_r(VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st0)), Hp.ImgOK.cg(x, Lg.St.cells(st0)), h)
  +rm1 = VM.vm.ref_meta.agree(x, meta, Lg.St.cells(st0), Lg.St.cells(s), rm0, hag)
  K.bool.and_i(VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(s)), Hp.ImgOK.cg(x, Lg.St.cells(s)),
    K.bool.and_i(VM.MetaPrimOkB(x, meta), VM.RefMetaOkB(x, meta, Lg.St.cells(s)), hmp, rm1),
    st.cg_agree(x, Lg.St.cells(st0), Lg.St.cells(s), st.im307(x, meta, Lg.St.cells(st0), rm0), ic0, hag))

# BodyOk's Room premise: FRoom gives no caller roots
def st.funcok_room(+x: Hp.Cx, +nregs: Nat, +ar: Nat, +rs_caller: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, bd: SS.Bound,
  hfr: SS.FRoom(x, rs_caller, fs, bd), +hn: {Nat.is_le(nregs, 64n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, Nil{}), ar), List.length(&2, Hp.Rt, rs_caller)), nregs), Nat.add(64n, Cg.Cg.r.first(ar))) == True{} : Bool}:
  SS.FRoom.room(x, ar, rs_caller, fs, bd, nregs, hfr, hn)

# VmF only reads the cells, which st.with_regs keeps
def st.vmf_with_regs(+x: Hp.Cx, +meta: Mc.Img.Trie, st: Cr.Cir.State, +regs2: List<&2, U32>,
  +h: {SS.MetaPrimOkB(x, meta) && SS.RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) -> {SS.MetaPrimOkB(x, meta) && SS.RefMetaOkB(x, meta, Lg.St.cells(st.with_regs(st, regs2))) && Hp.ImgOK.cg(x, Lg.St.cells(st.with_regs(st, regs2))) == True{} : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def BodyOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +ul: Bool, +body: Cr.Cir.Stmt
) -> Type:
  @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+p_args:List<&2, El.Arg> ->
  @+rs_caller:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> -> @+bd:SS.Bound ->
  {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool} ->
  {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) == True{} : Bool} ->
  {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool} ->
  {Bool.not(U32.is_ne(Lg.St.reg(st, Cg.Cg.r.loop(ar)), 0)) || ul == True{} : Bool} ->
  {SS.LoopOk(U32.is_ne(Lg.St.reg(st, Cg.Cg.r.loop(ar)), 0), Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) == True{} : Bool} ->
  SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), bd) ->
  SS.FRoom(x, rs_caller, fs, bd) ->
  {Nat.is_le(Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, Nil{}), ar), List.length(&2, Hp.Rt, rs_caller)), nregs), Nat.add(64n, Cg.Cg.r.first(ar))) == True{} : Bool} ->
  {VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool} ->
  SS.Exec(x, bd, R.Funcs(extra), body, st,
    st2 => TreePost(x, meta, nregs, sk, ar, qm, ul, U32.is_ne(Lg.St.reg(st, Cg.Cg.r.loop(ar)), 0),
      st, p_args, rs_caller, sp, fs, bd, st2))

# Convert TreePost(ul = False, loop_in = False) directly to SS.FuncPost.of
def st.tree_to_func_noloop(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +st0: Cr.Cir.State, +st1: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +st2: Cr.Cir.State,
  +epr: {SS.ParamRts(st1, p_args) == SS.ParamRts(st0, p_args) : List<&2, Hp.Rt>},
  emem: @+L2:List<&2, U32> -> {SS.MemOk(x, st1, st2, L2, bd) == True{} : Bool} -> {SS.MemOk(x, st0, st2, L2, bd) == True{} : Bool},
  ekept: {SS.Kept(st1, st2, rs_caller) == True{} : Bool} -> {SS.Kept(st0, st2, rs_caller) == True{} : Bool},
  ht: TreePost.of(code_n, x, meta, nregs, sk, ar, qm, False{}, False{}, st1, p_args, rs_caller, sp, fs, bd, st2)
) -> SS.FuncPost.of(code_n, x, meta, nregs, sk, Lg.St.reg(st2, Cg.Cg.r.res(ar)), st0, p_args, rs_caller, sp, fs, bd, st2):
  match code_n:
    case 0n:
      (+L2, p1) = ht
      (+pa2, p2) = p1
      (hb, _) = p2
      K.bool.ff(SS.OomOk(x, st0, bd), hb)
    case 1n:
      (+L2, (+v, (+hbk, h1))) = ht
      +hb = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, st1, st2, L2, bd), SS.Kept(st1, st2, rs_caller), hbk)
      +hk = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, st1, st2, L2, bd), SS.Kept(st1, st2, rs_caller), hbk)
      +p1 = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st1, st2, L2, bd), hb)
      +hm = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st1, st2, L2, bd), hb)
      +p2 = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []),
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), p1)
      +hv = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []),
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), p1)
      +hh = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []), p2)
      (L2, (v, (K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, st0, st2, L2, bd), SS.Kept(st0, st2, rs_caller),
        K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st0, st2, L2, bd),
        K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []),
          El.Eval.vals(Hp.Cx.ds(x), v, False{}), hh, hv), emem(L2, hm)), ekept(hk)), h1)))
    case 2n:
      (+L2, (+u, (+hb, hor))) = ht
      +p1 = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      +hm = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      +hh = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []), p1)
      st.or_elim(Or(SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), u, bd),
        SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(sk, p_args)) & SS.Eval.stuck(Hp.Cx.ds(x), u)),
        {False{} && C.Term.is_eq(u, SS.CallTerm(sk, p_args)) == True{} : Bool},
        SS.FuncPost.of(2n, x, meta, nregs, sk, Lg.St.reg(st2, Cg.Cg.r.res(ar)), st0, p_args, rs_caller, sp, fs, bd, st2),
        hor,
        h12 => (L2, (u, (K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
          SS.MemOk(x, st0, st2, L2, bd), hh, emem(L2, hm)), h12))),
        +hf => K.bool.ff(SS.FuncPost.of(2n, x, meta, nregs, sk, Lg.St.reg(st2, Cg.Cg.r.res(ar)), st0, p_args, rs_caller, sp, fs, bd, st2), hf))
    case 3n:
      (+L2, (+hb, hstk)) = ht
      +p1 = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      +hm = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      +hh = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), p1)
      (L2, (K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st0, st2, L2, bd), hh, emem(L2, hm)), hstk))
    case 4n:
      (+L2, hb0) = ht
      +hb : {Bool.not(False{}) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller), sp, fs, []) &&
        SS.MemOk(x, st1, st2, L2, bd) == True{} : Bool} = hb0
      +p1 = K.bool.and_l(True{} && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller), sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      +hm = K.bool.and_r(True{} && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller), sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      +hh1 = K.bool.and_r(True{} && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller), sp, fs, []), p1)
      +hh0 : {SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st0, p_args), rs_caller), sp, fs, []) == True{} : Bool} =
        %epr : {SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) == True{} : Bool}
        hh1
      (L2, K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st0, p_args), rs_caller), sp, fs, []),
        SS.MemOk(x, st0, st2, L2, bd), hh0, emem(L2, hm)))
    case 5n+_:
      ht

# the loop register 0 gives LoopOk at loop_in = (reg != 0)
def st.loop_ok_z(+v: U32, +pa: List<&2, El.Arg>, +hz: {U32.is_zero(v) == True{} : Bool}) ->
  {SS.LoopOk(U32.is_ne(v, 0), v, pa) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_zero(v), True{}, hz) : {SS.LoopOk(Bool.not(_), v, pa) == True{} : Bool}
  hz

# LoopOk after a self tail call gives LoopOk at loop_in = (reg != 0)
def st.loop_ok_nz(+v: U32, +pa: List<&2, El.Arg>, +h: {SS.LoopOk(True{}, v, pa) == True{} : Bool}) ->
  {SS.LoopOk(U32.is_ne(v, 0), v, pa) == True{} : Bool}:
  +hnz = K.bool.and_l(U32.is_ne(v, 0), SS.LoopBits(pa, v), h)
  %Equal.sym(Bool, U32.is_ne(v, 0), True{}, hnz) : {SS.LoopOk(_, v, pa) == True{} : Bool}
  h

# Self-tail-recursion loop invariant (for ul = True)
# the roots of a loop's caller are empty, so they read at any state
def st.rts_nil(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State,
  +hem: {List.is_empty(&2, Hp.Rt, rs) == True{} : Bool}) -> {SS.Rts(rs, x, meta, st) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+a, +b}:
      K.bool.ff({SS.Rts(Con{a, b}, x, meta, st) == True{} : Bool}, hem)

# Kept reads only the cells and next of its second state
def st.kept_set_r(+st: Cr.Cir.State, s: Cr.Cir.State, +r: Nat, +v: U32, +rs: List<&2, Hp.Rt>,
  +hk: {SS.Kept(st, s, rs) == True{} : Bool}) -> {SS.Kept(st, Lg.St.set(s, r, v), rs) == True{} : Bool}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      hk

def LoopCont(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +st0: Cr.Cir.State, +p_args0: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd0: SS.Bound, +bd_cur: SS.Bound, +s: Cr.Cir.State
) -> Type:
  &L1:List<&2, U32> -> &pa1:List<&2, El.Arg> ->
    {SS.SameFixed(st0, s) && I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(s)) &&
      SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa1) &&
      SS.CgH(x, meta, nregs, s, L1, List.append(&2, Hp.Rt, SS.ParamRts(s, pa1), rs_caller), sp, fs, []) &&
      SS.MemOk(x, st0, s, L1, bd0) && SS.Kept(st0, s, rs_caller) == True{} : Bool} &
    {SS.LoopOk(U32.is_ne(Lg.St.reg(s, Cg.Cg.r.loop(ar)), 0), Lg.St.reg(s, Cg.Cg.r.loop(ar)), pa1) == True{} : Bool} &
    SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, pa1), bd_cur) &
    Or({U32.is_zero(Lg.St.reg(s, Cg.Cg.r.loop(ar))) == True{} : Bool} &
         {pa1 == p_args0 : List<&2, El.Arg>} &
         {SS.ParamRts(s, pa1) == SS.ParamRts(st0, p_args0) : List<&2, Hp.Rt>},
       {U32.is_ne(Lg.St.reg(s, Cg.Cg.r.loop(ar)), 0) == True{} : Bool} &
         Rel1(Hp.Cx.ds(x), SS.CallTerm(sk, p_args0), SS.CallTerm(sk, pa1), bd0))

def LoopInv(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +st0: Cr.Cir.State, +p_args0: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd0: SS.Bound, +bd_cur: SS.Bound, +s: Cr.Cir.State
) -> Type:
  {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s)) == True{} : Bool} &
  Or({U32.is_zero(Lg.St.reg(s, Cg.Cg.r.cont(ar))) == True{} : Bool} &
       SS.FuncPost(x, meta, nregs, sk, ar, st0, p_args0, rs_caller, sp, fs, bd0, s),
     {U32.is_ne(Lg.St.reg(s, Cg.Cg.r.cont(ar)), 0) == True{} : Bool} &
       LoopCont(x, meta, nregs, sk, ar, qm, st0, p_args0, rs_caller, sp, fs, bd0, bd_cur, s))

def st.to_u32_pick(b: Bool) -> {Bool.to_u32(b) == Bool.pick(U32, b, 1, 0) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def st.eval_ne0(+st: Cr.Cir.State, +r: Nat, +h: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.ne(Mc.M.g(r), Mc.M.c(0)), st) ==
    Some{Bool.pick(U32, U32.is_ne(Lg.St.reg(st, r), 0), 1, 0)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, r), Some{Lg.St.reg(st, r)}, st.reg_some(st, r, h)) :
    {Cr.Cir.eval.op(Cr.Cir.Op.ne{}, _, Some{0}) == Some{Bool.pick(U32, U32.is_ne(Lg.St.reg(st, r), 0), 1, 0)} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Bool.to_u32(U32.is_ne(Lg.St.reg(st, r), 0)),
    Bool.pick(U32, U32.is_ne(Lg.St.reg(st, r), 0), 1, 0), st.to_u32_pick(U32.is_ne(Lg.St.reg(st, r), 0)))

def st.steps1_rebound(+ds: List<&2, Bk.Def>, +t1: Bk.Term, +t2: Bk.Term, +n0: Nat, +n_cur: Nat, +s: Nat, +cap: Nat,
  tb1: SS.TermBound(ds, t1, SS.Bound.fin{n0, s, cap}),
  step: SS.Steps1B(ds, t1, t2, SS.Bound.fin{n_cur, s, cap})) ->
  SS.Steps1B(ds, t1, t2, SS.Bound.fin{n0, s, cap}):
  (+k, p1) = tb1
  (+nf, hp0) = p1
  (+j, hj) = step
  +hpr = st.and3_r(Nat.is_le(k, n0), SS.Eval.peak(ds, k, t1, nf, s), El.Eval.vals(ds, nf, False{}), hp0)
  +hkn = K.bool.and_l(Nat.is_le(k, n0), SS.Eval.peak(ds, k, t1, nf, s) && El.Eval.vals(ds, nf, False{}), hpr)
  +h2p = K.bool.and_r(Nat.is_le(k, n0), SS.Eval.peak(ds, k, t1, nf, s) && El.Eval.vals(ds, nf, False{}), hpr)
  +hpk = K.bool.and_l(SS.Eval.peak(ds, k, t1, nf, s), El.Eval.vals(ds, nf, False{}), h2p)
  +hval = K.bool.and_r(SS.Eval.peak(ds, k, t1, nf, s), El.Eval.vals(ds, nf, False{}), h2p)
  +hpj = K.bool.and_r(Nat.is_le(1n+j, n_cur), SS.Eval.peak(ds, 1n+j, t1, t2, s), hj)
  +esj = st.eval_peak_steps(1n+j, ds, t1, t2, s, hpj)
  +hdr = st.eval_peak_drop(1n+j, k, ds, t1, t2, nf, s, st.vals_no_step(ds, nf, hval), hpk, esj)
  +hjk = K.bool.and_l(Nat.is_le(1n+j, k), SS.Eval.peak(ds, Nat.sub(k, 1n+j), t2, nf, s), hdr)
  (j, K.bool.and_i(Nat.is_le(1n+j, n0), SS.Eval.peak(ds, 1n+j, t1, t2, s), st.nat_le_trans(1n+j, k, n0, hjk, hkn), hpj))

def st.BoundAt(bd0: SS.Bound, n_cur: Nat) -> SS.Bound:
  match bd0:
    case SS.Bound.any{}:
      SS.Bound.any{}
    case SS.Bound.fin{_, s, cap}:
      SS.Bound.fin{n_cur, s, cap}

def st.steps1_compose_iter(
  +ds: List<&2, Bk.Def>, +t0: Bk.Term, +t1: Bk.Term, +t2: Bk.Term,
  bd0: SS.Bound, +n_cur: Nat,
  tb0: SS.TermBound(ds, t0, bd0),
  hist: Or({t1 == t0 : Bk.Term}, SS.Steps1B(ds, t0, t1, bd0)),
  step: SS.Steps1B(ds, t1, t2, st.BoundAt(bd0, n_cur))
) -> SS.Steps1B(ds, t0, t2, bd0):
  match bd0:
    case SS.Bound.any{}:
      match hist:
        case Inl{e10}:
          %e10 : SS.Steps1B(ds, _, t2, SS.Bound.any{})
          step
        case Inr{h01}:
          st.steps1_trans_any(ds, t0, t1, t2, h01, step)
    case SS.Bound.fin{+n0, +s, +cap}:
      match hist:
        case Inl{+e10}:
          tb1 : SS.TermBound(ds, t1, SS.Bound.fin{n0, s, cap}) =
            (%Equal.sym(Bk.Term, t1, t0, e10) : SS.TermBound(ds, _, SS.Bound.fin{n0, s, cap}); tb0)
          %e10 : SS.Steps1B(ds, _, t2, SS.Bound.fin{n0, s, cap})
          st.steps1_rebound(ds, t1, t2, n0, n_cur, s, cap, tb1, step)
        case Inr{h01}:
          st.steps1_trans_fin(ds, t0, t1, t2, n0, n_cur, s, cap, tb0, h01, step)

def st.stuck_compose_iter(
  +ds: List<&2, Bk.Def>, +t0: Bk.Term, +t1: Bk.Term, +bd0: SS.Bound,
  hist: Or({t1 == t0 : Bk.Term}, SS.Steps1B(ds, t0, t1, bd0)),
  hstk: SS.Eval.stuck(ds, t1)
) -> SS.Eval.stuck(ds, t0):
  match hist:
    case Inl{e10}:
      %e10 : SS.Eval.stuck(ds, _)
      hstk
    case Inr{h01}:
      st.stuck_of_steps1(ds, t0, t1, bd0, h01, hstk)

# Post-step transition of one iteration of while(cont != 0) { st = 0; body }
def LoopNext(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +st0: Cr.Cir.State, +p_args0: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, bd0: SS.Bound, +j: Nat, +st2: Cr.Cir.State
) -> Type:
  match bd0:
    case SS.Bound.any{}:
      LoopInv(x, meta, nregs, sk, ar, qm, st0, p_args0, rs_caller, sp, fs, SS.Bound.any{}, SS.Bound.any{}, st2)
    case SS.Bound.fin{n0, sz, cap}:
      &k2:Nat -> {Nat.is_lt(k2, 1n+j) == True{} : Bool} &
        LoopInv(x, meta, nregs, sk, ar, qm, st0, p_args0, rs_caller, sp, fs,
          SS.Bound.fin{n0, sz, cap}, SS.Bound.fin{Nat.sub(k2, 1n), sz, cap}, st2)

def st.loop_next_done(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +st0: Cr.Cir.State, +p_args0: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, bd0: SS.Bound, +j: Nat, +st2: Cr.Cir.State,
  +hn2: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st2)) == True{} : Bool},
  +hcz: {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) == True{} : Bool},
  hfp: SS.FuncPost(x, meta, nregs, sk, ar, st0, p_args0, rs_caller, sp, fs, bd0, st2)
) -> LoopNext(x, meta, nregs, sk, ar, qm, st0, p_args0, rs_caller, sp, fs, bd0, j, st2):
  match bd0:
    case SS.Bound.any{}:
      (hn2, Inl{(hcz, hfp)})
    case SS.Bound.fin{_, _, _}:
      (0n, ({==}, (hn2, Inl{(hcz, hfp)})))

def st.bd_cur(bd0: SS.Bound, +j: Nat) -> SS.Bound:
  match bd0:
    case SS.Bound.any{}:
      SS.Bound.any{}
    case SS.Bound.fin{_, sz, cap}:
      SS.Bound.fin{j, sz, cap}

def st.memok_bd_cur(+x: Hp.Cx, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +L2: List<&2, U32>,
  bd0: SS.Bound, +j: Nat, +h: {SS.MemOk(x, s1, s2, L2, st.bd_cur(bd0, j)) == True{} : Bool}) ->
  {SS.MemOk(x, s1, s2, L2, bd0) == True{} : Bool}:
  match bd0:
    case SS.Bound.any{}:
      h
    case SS.Bound.fin{_, _, _}:
      h

def st.hist_to_term(+sk: List<&2, Word(8n)>, +ar: Nat, +s1: Cr.Cir.State, +pa1: List<&2, El.Arg>,
  +st0: Cr.Cir.State, +p_args0: List<&2, El.Arg>, +ds: List<&2, Bk.Def>,
  hist: Or({U32.is_zero(Lg.St.reg(s1, Cg.Cg.r.loop(ar))) == True{} : Bool} &
             {pa1 == p_args0 : List<&2, El.Arg>} &
             {SS.ParamRts(s1, pa1) == SS.ParamRts(st0, p_args0) : List<&2, Hp.Rt>},
           {U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0) == True{} : Bool} &
             Rel1(ds, SS.CallTerm(sk, p_args0), SS.CallTerm(sk, pa1), SS.Bound.any{}))) ->
  Or({SS.CallTerm(sk, pa1) == SS.CallTerm(sk, p_args0) : Bk.Term},
     Rel1(ds, SS.CallTerm(sk, p_args0), SS.CallTerm(sk, pa1), SS.Bound.any{})):
  match hist:
    case Inl{Tuple{_, Tuple{+epa, _}}}:
      Inl{Equal.cong(List<&2, El.Arg>, Bk.Term, a => SS.CallTerm(sk, a), pa1, p_args0, epa)}
    case Inr{Tuple{_, h01}}:
      Inr{h01}

def st.hist_bail_any(+sk: List<&2, Word(8n)>, +ar: Nat, +s1: Cr.Cir.State, +pa1: List<&2, El.Arg>,
  +st0: Cr.Cir.State, +p_args0: List<&2, El.Arg>, +u: Bk.Term, +ds: List<&2, Bk.Def>,
  +hbail: {U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0) && C.Term.is_eq(u, SS.CallTerm(sk, pa1)) == True{} : Bool},
  hist: Or({U32.is_zero(Lg.St.reg(s1, Cg.Cg.r.loop(ar))) == True{} : Bool} &
             {pa1 == p_args0 : List<&2, El.Arg>} &
             {SS.ParamRts(s1, pa1) == SS.ParamRts(st0, p_args0) : List<&2, Hp.Rt>},
           {U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0) == True{} : Bool} &
             Rel1(ds, SS.CallTerm(sk, p_args0), SS.CallTerm(sk, pa1), SS.Bound.any{}))) ->
  Rel1(ds, SS.CallTerm(sk, p_args0), u, SS.Bound.any{}):
  match hist:
    case Inl{Tuple{+hlz, _}}:
      +hlnz = K.bool.and_l(U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0), C.Term.is_eq(u, SS.CallTerm(sk, pa1)), hbail)
      K.bool.tf2(Rel1(ds, SS.CallTerm(sk, p_args0), u, SS.Bound.any{}),
        U32.is_zero(Lg.St.reg(s1, Cg.Cg.r.loop(ar))), hlz, K.bool.not_t(U32.is_zero(Lg.St.reg(s1, Cg.Cg.r.loop(ar))), hlnz))
    case Inr{Tuple{_, h01}}:
      +eu = C.term.is_eq_ok(u, SS.CallTerm(sk, pa1),
        K.bool.and_r(U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0), C.Term.is_eq(u, SS.CallTerm(sk, pa1)), hbail))
      %Equal.sym(Bk.Term, u, SS.CallTerm(sk, pa1), eu) : Rel1(ds, SS.CallTerm(sk, p_args0), _, SS.Bound.any{})
      h01

def st.hist_prts_any(+sk: List<&2, Word(8n)>, +ar: Nat, +s1: Cr.Cir.State, +pa1: List<&2, El.Arg>,
  +st0: Cr.Cir.State, +p_args0: List<&2, El.Arg>, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat,
  +st2: Cr.Cir.State, +L2: List<&2, U32>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hnl: {Bool.not(U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0)) == True{} : Bool},
  +hh2: {SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(s1, pa1), rs_caller), sp, fs, []) == True{} : Bool},
  hist: Or({U32.is_zero(Lg.St.reg(s1, Cg.Cg.r.loop(ar))) == True{} : Bool} &
             {pa1 == p_args0 : List<&2, El.Arg>} &
             {SS.ParamRts(s1, pa1) == SS.ParamRts(st0, p_args0) : List<&2, Hp.Rt>},
           {U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0) == True{} : Bool} &
             Rel1(Hp.Cx.ds(x), SS.CallTerm(sk, p_args0), SS.CallTerm(sk, pa1), SS.Bound.any{}))) ->
  {SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st0, p_args0), rs_caller), sp, fs, []) == True{} : Bool}:
  match hist:
    case Inl{Tuple{_, q}}:
      st.pair_elim({pa1 == p_args0 : List<&2, El.Arg>}, {SS.ParamRts(s1, pa1) == SS.ParamRts(st0, p_args0) : List<&2, Hp.Rt>},
        {SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st0, p_args0), rs_caller), sp, fs, []) == True{} : Bool}, q,
        _ => epr =>
          %epr : {SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) == True{} : Bool}
          hh2)
    case Inr{Tuple{+hlnz, _}}:
      K.bool.tf2({SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st0, p_args0), rs_caller), sp, fs, []) == True{} : Bool},
        U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0), hlnz, K.bool.not_t(U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0), hnl))

def st.loop_body_step_any(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +st0: Cr.Cir.State, +p_args0: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>,
  +s1: Cr.Cir.State, +L1: List<&2, U32>, +pa1: List<&2, El.Arg>, +st2: Cr.Cir.State,
  +ecd: {U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))) == code_n : Nat},
  +hf01: {SS.SameFixed(st0, s1) == True{} : Bool},
  +ha01: {I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(s1)) == True{} : Bool},
  +hm01: {SS.MemOk(x, st0, s1, L1, SS.Bound.any{}) == True{} : Bool},
  +hfa12: {SS.SameFixed(s1, st2) && I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(st2)) == True{} : Bool},
  +hnregs: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  hist: Or({U32.is_zero(Lg.St.reg(s1, Cg.Cg.r.loop(ar))) == True{} : Bool} &
             {pa1 == p_args0 : List<&2, El.Arg>} &
             {SS.ParamRts(s1, pa1) == SS.ParamRts(st0, p_args0) : List<&2, Hp.Rt>},
           {U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0) == True{} : Bool} &
             Rel1(Hp.Cx.ds(x), SS.CallTerm(sk, p_args0), SS.CallTerm(sk, pa1), SS.Bound.any{})),
  +hk01: {SS.Kept(st0, s1, rs_caller) == True{} : Bool},
  +hr0: {SS.Rts(rs_caller, x, meta, st0) == True{} : Bool},
  ht: TreePost.of(code_n, x, meta, nregs, sk, ar, qm, True{}, U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0),
    s1, pa1, rs_caller, sp, fs, SS.Bound.any{}, st2)
) -> LoopInv(x, meta, nregs, sk, ar, qm, st0, p_args0, rs_caller, sp, fs, SS.Bound.any{}, SS.Bound.any{}, st2):
  match code_n:
    case 0n:
      (+L2, (+pa2, (+hbk, h12))) = ht
      +hb = K.bool.and_l(True{} && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) && SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) && SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []) && SS.MemOk(x, s1, st2, L2, SS.Bound.any{}), SS.Kept(s1, st2, rs_caller), hbk)
      +hk12 = K.bool.and_r(True{} && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) && SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) && SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []) && SS.MemOk(x, s1, st2, L2, SS.Bound.any{}), SS.Kept(s1, st2, rs_caller), hbk)
      +hk02 = SE.se.kept.trans_r(x, meta, st0, s1, st2, rs_caller, hr0, hk01, hk12)
      +hf12 = K.bool.and_l(SS.SameFixed(s1, st2), I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(st2)), hfa12)
      +ha12 = K.bool.and_r(SS.SameFixed(s1, st2), I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(st2)), hfa12)
      +hfa02 = K.bool.and_i(SS.SameFixed(st0, st2), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st2)),
        st.same_fixed_trans(st0, s1, st2, hf01, hf12), st.img_agree_trans(x, Lg.St.cells(st0), Lg.St.cells(s1), Lg.St.cells(st2), ha01, ha12))
      +p5 = K.bool.and_l(True{} && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) &&
        SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []),
        SS.MemOk(x, s1, st2, L2, SS.Bound.any{}), hb)
      +hm12 = K.bool.and_r(True{} && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) &&
        SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []),
        SS.MemOk(x, s1, st2, L2, SS.Bound.any{}), hb)
      +p4 = K.bool.and_l(True{} && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) &&
        SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2),
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []), p5)
      +hh2 = K.bool.and_r(True{} && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) &&
        SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2),
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []), p5)
      +p3 = K.bool.and_l(True{} && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) &&
        SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2), p4)
      +hpa2 = K.bool.and_r(True{} && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) &&
        SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2), p4)
      +hc1 = K.bool.and_l(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1), SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2), p3)
      +hl1 = K.bool.and_r(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1), SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2), p3)
      +hcnz : {U32.is_ne(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 0) == True{} : Bool} =
        %Equal.sym(U32, Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1, st.u32_eq_ok(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1, hc1)) : {U32.is_ne(_, 0) == True{} : Bool}; {==}
      +hlnz : {U32.is_ne(Lg.St.reg(st2, Cg.Cg.r.loop(ar)), 0) == True{} : Bool} =
        K.bool.and_l(U32.is_ne(Lg.St.reg(st2, Cg.Cg.r.loop(ar)), 0), SS.LoopBits(pa2, Lg.St.reg(st2, Cg.Cg.r.loop(ar))), hl1)
      +hn2 = st.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st2), hnregs,
        st.cgh_nregs(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, [], hh2))
      +hm02 = st.memok_trans(x, st0, s1, st2, L1, L2, SS.Bound.any{}, hm01, hm12)
      h02 = st.rel1_compose_any(Hp.Cx.ds(x), SS.CallTerm(sk, p_args0), SS.CallTerm(sk, pa1), SS.CallTerm(sk, pa2),
        st.hist_to_term(sk, ar, s1, pa1, st0, p_args0, Hp.Cx.ds(x), hist), h12)
      +hbool2 = K.bool.and_i(SS.SameFixed(st0, st2) && I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st2)) &&
        SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []) && SS.MemOk(x, st0, st2, L2, SS.Bound.any{}), SS.Kept(st0, st2, rs_caller), K.bool.and_i(SS.SameFixed(st0, st2) && I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st2)) &&
        SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []),
        SS.MemOk(x, st0, st2, L2, SS.Bound.any{}),
        K.bool.and_i(SS.SameFixed(st0, st2) && I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st2)) &&
          SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2),
          SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []),
          K.bool.and_i(SS.SameFixed(st0, st2) && I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st2)),
            SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2), hfa02, hpa2), hh2), hm02), hk02)
      (hn2, Inr{(hcnz, (L2, (pa2, (hbool2, (st.loop_ok_nz(Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2, hl1), (Unit{}, Inr{(hlnz, h02)}))))))})
    case 1n:
      (+L2, (+v, (+hbk, h12))) = ht
      +hb = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) && El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, s1, st2, L2, SS.Bound.any{}), SS.Kept(s1, st2, rs_caller), hbk)
      +hk12 = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) && El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, s1, st2, L2, SS.Bound.any{}), SS.Kept(s1, st2, rs_caller), hbk)
      +hk02 = SE.se.kept.trans_r(x, meta, st0, s1, st2, rs_caller, hr0, hk01, hk12)
      +hf12 = K.bool.and_l(SS.SameFixed(s1, st2), I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(st2)), hfa12)
      +ha12 = K.bool.and_r(SS.SameFixed(s1, st2), I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(st2)), hfa12)
      +hfa02 = K.bool.and_i(SS.SameFixed(st0, st2), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st2)),
        st.same_fixed_trans(st0, s1, st2, hf01, hf12), st.img_agree_trans(x, Lg.St.cells(st0), Lg.St.cells(s1), Lg.St.cells(st2), ha01, ha12))
      +p2 = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, s1, st2, L2, SS.Bound.any{}), hb)
      +hm12 = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, s1, st2, L2, SS.Bound.any{}), hb)
      +p1 = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []),
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), p2)
      +hv = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []),
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), p2)
      +hcz = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []), p1)
      +hh2 = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []), p1)
      +hn2 = st.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st2), hnregs,
        st.cgh_nregs(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, [], hh2))
      +hm02 = st.memok_trans(x, st0, s1, st2, L1, L2, SS.Bound.any{}, hm01, hm12)
      h02 = st.val_compose_any(Hp.Cx.ds(x), SS.CallTerm(sk, p_args0), SS.CallTerm(sk, pa1), v,
        st.hist_to_term(sk, ar, s1, pa1, st0, p_args0, Hp.Cx.ds(x), hist), h12, hv)
      hfpo : SS.FuncPost.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, sk,
        Lg.St.reg(st2, Cg.Cg.r.res(ar)), st0, p_args0, rs_caller, sp, fs, SS.Bound.any{}, st2) =
        %Equal.sym(Nat, U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), 1n, ecd) :
          SS.FuncPost.of(_, x, meta, nregs, sk, Lg.St.reg(st2, Cg.Cg.r.res(ar)), st0, p_args0, rs_caller, sp, fs, SS.Bound.any{}, st2)
        (L2, (v, (K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) && El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, st0, st2, L2, SS.Bound.any{}), SS.Kept(st0, st2, rs_caller), K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
          El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st0, st2, L2, SS.Bound.any{}),
          K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []),
            El.Eval.vals(Hp.Cx.ds(x), v, False{}), hh2, hv), hm02), hk02), h02)))
      (hn2, Inl{(hcz, (hfa02, hfpo))})
    case 2n:
      (+L2, (+u, (+hb, hor))) = ht
      +hf12 = K.bool.and_l(SS.SameFixed(s1, st2), I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(st2)), hfa12)
      +ha12 = K.bool.and_r(SS.SameFixed(s1, st2), I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(st2)), hfa12)
      +hfa02 = K.bool.and_i(SS.SameFixed(st0, st2), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st2)),
        st.same_fixed_trans(st0, s1, st2, hf01, hf12), st.img_agree_trans(x, Lg.St.cells(st0), Lg.St.cells(s1), Lg.St.cells(st2), ha01, ha12))
      +p1 = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, s1, st2, L2, SS.Bound.any{}), hb)
      +hm12 = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, s1, st2, L2, SS.Bound.any{}), hb)
      +hcz = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []), p1)
      +hh2 = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []), p1)
      +hn2 = st.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st2), hnregs,
        st.cgh_nregs(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, [], hh2))
      +hm02 = st.memok_trans(x, st0, s1, st2, L1, L2, SS.Bound.any{}, hm01, hm12)
      h02 : Rel1(Hp.Cx.ds(x), SS.CallTerm(sk, p_args0), u, SS.Bound.any{}) =
        st.or_elim_r(Rel1(Hp.Cx.ds(x), SS.CallTerm(sk, pa1), u, SS.Bound.any{}),
          {U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0) && C.Term.is_eq(u, SS.CallTerm(sk, pa1)) == True{} : Bool},
          Or({U32.is_zero(Lg.St.reg(s1, Cg.Cg.r.loop(ar))) == True{} : Bool} &
               {pa1 == p_args0 : List<&2, El.Arg>} &
               {SS.ParamRts(s1, pa1) == SS.ParamRts(st0, p_args0) : List<&2, Hp.Rt>},
             {U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0) == True{} : Bool} &
               Rel1(Hp.Cx.ds(x), SS.CallTerm(sk, p_args0), SS.CallTerm(sk, pa1), SS.Bound.any{})),
          Rel1(Hp.Cx.ds(x), SS.CallTerm(sk, p_args0), u, SS.Bound.any{}),
          hist, hor,
          h => hor2 => st.rel1_compose_any(Hp.Cx.ds(x), SS.CallTerm(sk, p_args0), SS.CallTerm(sk, pa1), u,
            st.hist_to_term(sk, ar, s1, pa1, st0, p_args0, Hp.Cx.ds(x), h), hor2),
          h => +hbail => st.hist_bail_any(sk, ar, s1, pa1, st0, p_args0, u, Hp.Cx.ds(x), hbail, h))
      hfpo : SS.FuncPost.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, sk,
        Lg.St.reg(st2, Cg.Cg.r.res(ar)), st0, p_args0, rs_caller, sp, fs, SS.Bound.any{}, st2) =
        %Equal.sym(Nat, U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), 2n, ecd) :
          SS.FuncPost.of(_, x, meta, nregs, sk, Lg.St.reg(st2, Cg.Cg.r.res(ar)), st0, p_args0, rs_caller, sp, fs, SS.Bound.any{}, st2)
        (L2, (u, (K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
          SS.MemOk(x, st0, st2, L2, SS.Bound.any{}), hh2, hm02), h02)))
      (hn2, Inl{(hcz, (hfa02, hfpo))})
    case 3n:
      (+L2, (+hb, hstk)) = ht
      +hf12 = K.bool.and_l(SS.SameFixed(s1, st2), I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(st2)), hfa12)
      +ha12 = K.bool.and_r(SS.SameFixed(s1, st2), I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(st2)), hfa12)
      +hfa02 = K.bool.and_i(SS.SameFixed(st0, st2), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st2)),
        st.same_fixed_trans(st0, s1, st2, hf01, hf12), st.img_agree_trans(x, Lg.St.cells(st0), Lg.St.cells(s1), Lg.St.cells(st2), ha01, ha12))
      +p1 = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []),
        SS.MemOk(x, s1, st2, L2, SS.Bound.any{}), hb)
      +hm12 = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []),
        SS.MemOk(x, s1, st2, L2, SS.Bound.any{}), hb)
      +hcz = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), p1)
      +hh2 = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), p1)
      +hn2 = st.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st2), hnregs,
        st.cgh_nregs(x, meta, nregs, st2, L2, rs_caller, sp, fs, [], hh2))
      +hm02 = st.memok_trans(x, st0, s1, st2, L1, L2, SS.Bound.any{}, hm01, hm12)
      hstk0 = st.stuck_compose_any(Hp.Cx.ds(x), SS.CallTerm(sk, p_args0), SS.CallTerm(sk, pa1),
        st.hist_to_term(sk, ar, s1, pa1, st0, p_args0, Hp.Cx.ds(x), hist), hstk)
      hfpo : SS.FuncPost.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, sk,
        Lg.St.reg(st2, Cg.Cg.r.res(ar)), st0, p_args0, rs_caller, sp, fs, SS.Bound.any{}, st2) =
        %Equal.sym(Nat, U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), 3n, ecd) :
          SS.FuncPost.of(_, x, meta, nregs, sk, Lg.St.reg(st2, Cg.Cg.r.res(ar)), st0, p_args0, rs_caller, sp, fs, SS.Bound.any{}, st2)
        (L2, (K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st0, st2, L2, SS.Bound.any{}), hh2, hm02), hstk0))
      (hn2, Inl{(hcz, (hfa02, hfpo))})
    case 4n:
      (+L2, hb0) = ht
      +hb : {Bool.not(U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0)) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(s1, pa1), rs_caller), sp, fs, []) &&
        SS.MemOk(x, s1, st2, L2, SS.Bound.any{}) == True{} : Bool} = hb0
      +hf12 = K.bool.and_l(SS.SameFixed(s1, st2), I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(st2)), hfa12)
      +ha12 = K.bool.and_r(SS.SameFixed(s1, st2), I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(st2)), hfa12)
      +hfa02 = K.bool.and_i(SS.SameFixed(st0, st2), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st2)),
        st.same_fixed_trans(st0, s1, st2, hf01, hf12), st.img_agree_trans(x, Lg.St.cells(st0), Lg.St.cells(s1), Lg.St.cells(st2), ha01, ha12))
      +p2 = K.bool.and_l(Bool.not(U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0)) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(s1, pa1), rs_caller), sp, fs, []),
        SS.MemOk(x, s1, st2, L2, SS.Bound.any{}), hb)
      +hm12 = K.bool.and_r(Bool.not(U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0)) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(s1, pa1), rs_caller), sp, fs, []),
        SS.MemOk(x, s1, st2, L2, SS.Bound.any{}), hb)
      +p1 = K.bool.and_l(Bool.not(U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0)) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(s1, pa1), rs_caller), sp, fs, []), p2)
      +hh2 = K.bool.and_r(Bool.not(U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0)) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(s1, pa1), rs_caller), sp, fs, []), p2)
      +hnl = K.bool.and_l(Bool.not(U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0)), U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), p1)
      +hcz = K.bool.and_r(Bool.not(U32.is_ne(Lg.St.reg(s1, Cg.Cg.r.loop(ar)), 0)), U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), p1)
      +hn2 = st.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st2), hnregs,
        st.cgh_nregs(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(s1, pa1), rs_caller), sp, fs, [], hh2))
      +hm02 = st.memok_trans(x, st0, s1, st2, L1, L2, SS.Bound.any{}, hm01, hm12)
      +hh0 = st.hist_prts_any(sk, ar, s1, pa1, st0, p_args0, x, meta, nregs, st2, L2, rs_caller, sp, fs, hnl, hh2, hist)
      hfpo : SS.FuncPost.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, sk,
        Lg.St.reg(st2, Cg.Cg.r.res(ar)), st0, p_args0, rs_caller, sp, fs, SS.Bound.any{}, st2) =
        %Equal.sym(Nat, U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), 4n, ecd) :
          SS.FuncPost.of(_, x, meta, nregs, sk, Lg.St.reg(st2, Cg.Cg.r.res(ar)), st0, p_args0, rs_caller, sp, fs, SS.Bound.any{}, st2)
        (L2, K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st0, p_args0), rs_caller), sp, fs, []),
          SS.MemOk(x, st0, st2, L2, SS.Bound.any{}), hh0, hm02))
      (hn2, Inl{(hcz, (hfa02, hfpo))})
    case 5n+_:
      Empty.absurd(LoopInv(x, meta, nregs, sk, ar, qm, st0, p_args0, rs_caller, sp, fs, SS.Bound.any{}, SS.Bound.any{}, st2), ht)

def st.memok_set2_id(+x: Hp.Cx, st: Cr.Cir.State, +r1: Nat, +v1: U32, +r2: Nat, +v2: U32,
  +s3: Cr.Cir.State, +L3: List<&2, U32>, +bd: SS.Bound,
  +hm: {SS.MemOk(x, Lg.St.set(Lg.St.set(st, r1, v1), r2, v2), s3, L3, bd) == True{} : Bool}) ->
  {SS.MemOk(x, st, s3, L3, bd) == True{} : Bool}:
  match st bd:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} SS.Bound.any{}:
      hm
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} SS.Bound.fin{_, _, _}:
      hm

def st.vcells_set(st: Cr.Cir.State, +r: Nat, +v: U32, +c: U32) ->
  {Hp.V.cells(U32.to_nat(Lg.St.next(Lg.St.set(st, r, v))), Lg.St.cells(Lg.St.set(st, r, v)), c) ==
   Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def st.rts_cells_set(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +r: Nat, +v: U32) ->
  {Hp.Rts.cells(rs, Lg.St.set(st, r, v)) == Hp.Rts.cells(rs, st) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, _, _}, +rest}:
      %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(Lg.St.set(st, r, v))), Lg.St.cells(Lg.St.set(st, r, v)), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), st.vcells_set(st, r, v, c)) :
        {List.append(&2, U32, _, Hp.Rts.cells(rest, Lg.St.set(st, r, v))) ==
          List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rest, st)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), z),
        Hp.Rts.cells(rest, Lg.St.set(st, r, v)), Hp.Rts.cells(rest, st), st.rts_cells_set(rest, st, r, v))

# Kept reads only the cells and next of its first state, so a register write there does not change it
def st.kept_set_id(st: Cr.Cir.State, +r: Nat, +v: U32, +s3: Cr.Cir.State, +rs: List<&2, Hp.Rt>,
  +hk: {SS.Kept(Lg.St.set(st, r, v), s3, rs) == True{} : Bool}) -> {SS.Kept(st, s3, rs) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+g0, +g1, +g2, +g3, +g4, +g5, +g6, +g7, +g8, +g9, +g10}:
      %st.rts_cells_set(rs, Cr.Cir.State{g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10}, r, v) :
        {Hp.Agree(_, SS.KCells(g1), SS.KCells(Lg.St.cells(s3))) && U32.is_le(g3, Lg.St.next(s3)) == True{} : Bool}
      hk

def st.kept_set2_id(+st: Cr.Cir.State, +r1: Nat, +v1: U32, +r2: Nat, +v2: U32,
  +s3: Cr.Cir.State, +rs: List<&2, Hp.Rt>,
  +hk: {SS.Kept(Lg.St.set(Lg.St.set(st, r1, v1), r2, v2), s3, rs) == True{} : Bool}) ->
  {SS.Kept(st, s3, rs) == True{} : Bool}:
  st.kept_set_id(st, r1, v1, s3, rs, st.kept_set_id(Lg.St.set(st, r1, v1), r2, v2, s3, rs, hk))

def st.wrap_body_noloop(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +body: Cr.Cir.Stmt,
  +hnregs: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  hbok: BodyOk(x, meta, extra, nregs, sk, ar, qm, False{}, body),
  +st: Cr.Cir.State, +L: List<&2, U32>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) == True{} : Bool},
  tb0: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +hroom: {Nat.is_le(Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, Nil{}), ar), List.length(&2, Hp.Rt, rs_caller)), nregs), Nat.add(64n, Cg.Cg.r.first(ar))) == True{} : Bool},
  +hvmf: {VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.wrap_body(ar, False{}, body), st,
       st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st3)):
  +hn0 = st.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st), hnregs,
    st.cgh_nregs(x, meta, nregs, st, L, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, [], hh0))
  +hlen_p = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar,
    K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, qm, 0n), hpar))
  +hst_lt : {Nat.is_lt(Cg.Cg.r.st(ar), Lg.St.nregs(st)) == True{} : Bool} =
    st.nat_lt_le(ar, 7n+ar, Lg.St.nregs(st), st.nat_le_add_l(6n, 1n+ar), hn0)
  +hlp_lt : {Nat.is_lt(Cg.Cg.r.loop(ar), Lg.St.nregs(st)) == True{} : Bool} =
    st.nat_lt_le(3n+ar, 7n+ar, Lg.St.nregs(st), st.nat_le_add_l(3n, 4n+ar), hn0)
  +s1 = Lg.St.set(st, Cg.Cg.r.st(ar), 0)
  +s2 = Lg.St.set(s1, Cg.Cg.r.loop(ar), 0)
  +hn1 : {Lg.St.nregs(s1) == Lg.St.nregs(st) : Nat} = st.st_set_nregs(st, Cg.Cg.r.st(ar), 0)
  +hlp_lt1 : {Nat.is_lt(Cg.Cg.r.loop(ar), Lg.St.nregs(s1)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), hn1) : {Nat.is_lt(Cg.Cg.r.loop(ar), _) == True{} : Bool}
    hlp_lt
  +epr1 : {SS.ParamRts(s1, p_args) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>} =
    st.param_rts_with_set(st, Cg.Cg.r.st(ar), 0, p_args, 0n,
      %Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, hlen_p) : {Nat.is_le(_, ar) == True{} : Bool}; st.nat_le_refl(ar))
  +epr2 : {SS.ParamRts(s2, p_args) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>} =
    Equal.trans(List<&2, Hp.Rt>, SS.ParamRts(s2, p_args), SS.ParamRts(s1, p_args), SS.ParamRts(st, p_args),
      st.param_rts_with_set(s1, Cg.Cg.r.loop(ar), 0, p_args, 0n,
        %Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, hlen_p) : {Nat.is_le(_, 3n+ar) == True{} : Bool}; st.nat_le_add_l(3n, ar)),
      epr1)
  +hh2 : {SS.CgH(x, meta, nregs, s2, L, List.append(&2, Hp.Rt, SS.ParamRts(s2, p_args), rs_caller), sp, fs, []) == True{} : Bool} =
    %Equal.sym(List<&2, Hp.Rt>, SS.ParamRts(s2, p_args), SS.ParamRts(st, p_args), epr2) :
      {SS.CgH(x, meta, nregs, s2, L, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) == True{} : Bool}
    st.cgh_set(x, meta, nregs, s1, Cg.Cg.r.loop(ar), 0, L, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, [],
      st.cgh_set(x, meta, nregs, st, Cg.Cg.r.st(ar), 0, L, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, [], hh0))
  +hne_sl : {Nat.is_eq(Cg.Cg.r.loop(ar), Cg.Cg.r.st(ar)) == False{} : Bool} = st.nat_eq_add3(ar)
  +hst2 : {Lg.St.reg(s2, Cg.Cg.r.st(ar)) == 0 : U32} =
    Equal.trans(U32, Lg.St.reg(s2, Cg.Cg.r.st(ar)), Lg.St.reg(s1, Cg.Cg.r.st(ar)), 0,
      st.st_set_reg_miss(s1, Cg.Cg.r.loop(ar), Cg.Cg.r.st(ar), 0, hne_sl),
      st.st_set_reg_hit(st, Cg.Cg.r.st(ar), 0, hst_lt))
  +hlp2 : {Lg.St.reg(s2, Cg.Cg.r.loop(ar)) == 0 : U32} = st.st_set_reg_hit(s1, Cg.Cg.r.loop(ar), 0, hlp_lt1)
  +hst2z : {U32.is_zero(Lg.St.reg(s2, Cg.Cg.r.st(ar))) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(s2, Cg.Cg.r.st(ar)), 0, hst2) : {U32.is_zero(_) == True{} : Bool}; {==}
  +hlp2f : {U32.is_ne(Lg.St.reg(s2, Cg.Cg.r.loop(ar)), 0) == False{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(s2, Cg.Cg.r.loop(ar)), 0, hlp2) : {U32.is_ne(_, 0) == False{} : Bool}; {==}
  +hlp2ok : {Bool.not(U32.is_ne(Lg.St.reg(s2, Cg.Cg.r.loop(ar)), 0)) || False{} == True{} : Bool} =
    %Equal.sym(Bool, U32.is_ne(Lg.St.reg(s2, Cg.Cg.r.loop(ar)), 0), False{}, hlp2f) : {Bool.not(_) || False{} == True{} : Bool}; {==}
  hrun = hbok(s2, L, p_args, rs_caller, sp, fs, bd, hpar, hh2, hst2z, hlp2ok,
    st.loop_ok_z(Lg.St.reg(s2, Cg.Cg.r.loop(ar)), p_args,
      %Equal.sym(U32, Lg.St.reg(s2, Cg.Cg.r.loop(ar)), 0, hlp2) : {U32.is_zero(_) == True{} : Bool}; {==}), tb0, hfr,
    hroom, st.vmf_keep(x, meta, st, s2, st.img_agree_set_r(x, Lg.St.cells(st), s1, Cg.Cg.r.loop(ar), 0, st.img_agree_set_r(x, Lg.St.cells(st), st, Cg.Cg.r.st(ar), 0, VM.vm.imgok_agree_refl(x, Lg.St.cells(st)))), hvmf))
  hrun2 = st.exec.wk(x, bd, R.Funcs(extra), body, s2,
    st3 => TreePost(x, meta, nregs, sk, ar, qm, False{}, U32.is_ne(Lg.St.reg(s2, Cg.Cg.r.loop(ar)), 0),
      s2, p_args, rs_caller, sp, fs, bd, st3),
    st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st3),
    st3_ => p =>
      +st3 : Cr.Cir.State = st3_
      st.pair_elim({SS.SameFixed(s2, st3) && I.ImgOK.agree(x, Lg.St.cells(s2), Lg.St.cells(st3)) == True{} : Bool},
        TreePost.of(U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))), x, meta, nregs, sk, ar, qm, False{},
          U32.is_ne(Lg.St.reg(s2, Cg.Cg.r.loop(ar)), 0), s2, p_args, rs_caller, sp, fs, bd, st3),
        SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st3), p,
        hfa => htp =>
          htp0 : TreePost.of(U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))), x, meta, nregs, sk, ar, qm, False{}, False{},
            s2, p_args, rs_caller, sp, fs, bd, st3) =
            (%hlp2f : TreePost.of(U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))), x, meta, nregs, sk, ar, qm, False{}, _,
              s2, p_args, rs_caller, sp, fs, bd, st3); htp)
          +hfa0 : {SS.SameFixed(st, st3) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st3)) == True{} : Bool} =
            st.hfa_set2_l(x, st, Cg.Cg.r.st(ar), 0, Cg.Cg.r.loop(ar), 0, st3, hfa)
          emem : @+L2:List<&2, U32> -> {SS.MemOk(x, s2, st3, L2, bd) == True{} : Bool} -> {SS.MemOk(x, st, st3, L2, bd) == True{} : Bool} =
            L2 => hm => st.memok_set2_id(x, st, Cg.Cg.r.st(ar), 0, Cg.Cg.r.loop(ar), 0, st3, L2, bd, hm)
          (hfa0, st.tree_to_func_noloop(U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))), x, meta, nregs, sk, ar, qm,
            st, s2, p_args, rs_caller, sp, fs, bd, st3, epr2, emem,
            hk => st.kept_set2_id(st, Cg.Cg.r.st(ar), 0, Cg.Cg.r.loop(ar), 0, st3, rs_caller, hk), htp0))),
    hrun)
  st.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)),
    Cr.Cir.Stmt.seq{Mc.M.set(Cg.Cg.r.loop(ar), Mc.M.c(0)), Cr.Cir.Stmt.seq{body, Mc.M.nop()}}, st,
    st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st3),
    st.exec.set(x, bd, R.Funcs(extra), Cg.Cg.r.st(ar), Mc.M.c(0), st, 0,
      s => SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.set(Cg.Cg.r.loop(ar), Mc.M.c(0)), Cr.Cir.Stmt.seq{body, Mc.M.nop()}}, s,
        st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st3)),
      {==}, hst_lt,
      st.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(Cg.Cg.r.loop(ar), Mc.M.c(0)), Cr.Cir.Stmt.seq{body, Mc.M.nop()}, s1,
        st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st3),
        st.exec.set(x, bd, R.Funcs(extra), Cg.Cg.r.loop(ar), Mc.M.c(0), s1, 0,
          s => SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.seq{body, Mc.M.nop()}, s,
            st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st3)),
          {==}, hlp_lt1,
          st.exec.seq(x, bd, R.Funcs(extra), body, Mc.M.nop(), s2,
            st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st3),
            st.exec.wk(x, bd, R.Funcs(extra), body, s2,
              st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st3),
              st3 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), st3,
                st4 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st4)),
              st3 => q => st.exec.nop(x, bd, R.Funcs(extra), st3,
                st4 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st4), q),
              hrun2))))))

def st.hfa_init_set2(+x: Hp.Cx, st: Cr.Cir.State, +r1: Nat, +v1: U32, +r2: Nat, +v2: U32) ->
  {SS.SameFixed(st, Lg.St.set(Lg.St.set(st, r1, v1), r2, v2)) &&
   I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(Lg.St.set(Lg.St.set(st, r1, v1), r2, v2))) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      K.bool.and_i(SS.SameFixed(s0, Lg.St.set(Lg.St.set(s0, r1, v1), r2, v2)),
        I.ImgOK.agree(x, cells, cells), st.same_fixed_refl(s0), st.img_agree_refl(x, cells))

def st.stat_set2_refl(st: Cr.Cir.State, +r1: Nat, +v1: U32, +r2: Nat, +v2: U32) ->
  {Nat.is_le(R.Stat(Lg.St.set(Lg.St.set(st, r1, v1), r2, v2)), R.Stat(st)) == True{} : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      st.nat_le_refl(R.Stat(st))

def LoopContF(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +n0: Nat, +sz: Nat, +cap: Nat, +j0: Nat, +s: Cr.Cir.State
) -> Type:
  &L1:List<&2, U32> -> &pa1:List<&2, El.Arg> ->
    {SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) &&
      SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa1) &&
      SS.CgH(x, meta, nregs, s, L1, List.append(&2, Hp.Rt, SS.ParamRts(s, pa1), rs_caller), sp, fs, []) &&
      SS.Kept(st, s, rs_caller) == True{} : Bool} &
    {SS.LoopOk(U32.is_ne(Lg.St.reg(s, Cg.Cg.r.loop(ar)), 0), Lg.St.reg(s, Cg.Cg.r.loop(ar)), pa1) == True{} : Bool} &
    SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, pa1), SS.Bound.fin{j0, sz, cap}) &
    Or({U32.is_zero(Lg.St.reg(s, Cg.Cg.r.loop(ar))) == True{} : Bool} &
         {pa1 == p_args : List<&2, El.Arg>} &
         {SS.ParamRts(s, pa1) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>} &
         (@+s3:Cr.Cir.State -> @+L3:List<&2, U32> ->
           {SS.MemOk(x, s, s3, L3, SS.Bound.fin{n0, sz, cap}) == True{} : Bool} ->
           {SS.MemOk(x, st, s3, L3, SS.Bound.fin{n0, sz, cap}) == True{} : Bool}),
       {U32.is_ne(Lg.St.reg(s, Cg.Cg.r.loop(ar)), 0) == True{} : Bool} &
         {SS.MemOk(x, st, s, L1, SS.Bound.fin{n0, sz, cap}) == True{} : Bool} &
         SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.CallTerm(sk, pa1), SS.Bound.fin{n0, sz, cap}))

def LoopInvF(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +n0: Nat, +sz: Nat, +cap: Nat, +m: Nat, +s: Cr.Cir.State
) -> Type:
  {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s)) == True{} : Bool} &
  Or({U32.is_zero(Lg.St.reg(s, Cg.Cg.r.cont(ar))) == True{} : Bool} &
       SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, sz, cap}, s),
     {U32.is_ne(Lg.St.reg(s, Cg.Cg.r.cont(ar)), 0) == True{} : Bool} &
       {Nat.is_le(1n, m) == True{} : Bool} &
       LoopContF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, Nat.sub(m, 1n), s))

# The loop history of LoopContF, split into the four facts that one iteration uses (each once)
def HistF(
  +x: Hp.Cx, +sk: List<&2, Word(8n)>, +ar: Nat, +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +n0: Nat, +sz: Nat, +cap: Nat, +s: Cr.Cir.State, +L1: List<&2, U32>, +pa1: List<&2, El.Arg>
) -> Type:
  Or({U32.is_zero(Lg.St.reg(s, Cg.Cg.r.loop(ar))) == True{} : Bool} &
       {pa1 == p_args : List<&2, El.Arg>} &
       {SS.ParamRts(s, pa1) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>} &
       (@+s3:Cr.Cir.State -> @+L3:List<&2, U32> ->
         {SS.MemOk(x, s, s3, L3, SS.Bound.fin{n0, sz, cap}) == True{} : Bool} ->
         {SS.MemOk(x, st, s3, L3, SS.Bound.fin{n0, sz, cap}) == True{} : Bool}),
     {U32.is_ne(Lg.St.reg(s, Cg.Cg.r.loop(ar)), 0) == True{} : Bool} &
       {SS.MemOk(x, st, s, L1, SS.Bound.fin{n0, sz, cap}) == True{} : Bool} &
       SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.CallTerm(sk, pa1), SS.Bound.fin{n0, sz, cap}))

def HistPackF(
  +x: Hp.Cx, +sk: List<&2, Word(8n)>, +ar: Nat, +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +n0: Nat, +sz: Nat, +cap: Nat, +j: Nat, +s_z: Cr.Cir.State, +pa1: List<&2, El.Arg>
) -> Type:
  (@+s3:Cr.Cir.State -> @+L3:List<&2, U32> ->
    {SS.MemOk(x, s_z, s3, L3, SS.Bound.fin{j, sz, cap}) == True{} : Bool} ->
    {SS.MemOk(x, st, s3, L3, SS.Bound.fin{n0, sz, cap}) == True{} : Bool}) &
  Or({SS.CallTerm(sk, pa1) == SS.CallTerm(sk, p_args) : Bk.Term},
     SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.CallTerm(sk, pa1), SS.Bound.fin{n0, sz, cap})) &
  ({U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0) == True{} : Bool} ->
    SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.CallTerm(sk, pa1), SS.Bound.fin{n0, sz, cap})) &
  ({Bool.not(U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0)) == True{} : Bool} ->
    {SS.ParamRts(s_z, pa1) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>})

def st.hist_fin_pack_r(
  +x: Hp.Cx, +sk: List<&2, Word(8n)>, +ar: Nat, +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +n0: Nat, +sz: Nat, +cap: Nat, +j: Nat, +s: Cr.Cir.State, +L1: List<&2, U32>, +pa1: List<&2, El.Arg>,
  +elp_z: {Lg.St.reg(Lg.St.set(s, Cg.Cg.r.st(ar), 0), Cg.Cg.r.loop(ar)) == Lg.St.reg(s, Cg.Cg.r.loop(ar)) : U32},
  +hlnz: {U32.is_ne(Lg.St.reg(s, Cg.Cg.r.loop(ar)), 0) == True{} : Bool},
  +hm01: {SS.MemOk(x, st, s, L1, SS.Bound.fin{n0, sz, cap}) == True{} : Bool},
  h01: SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.CallTerm(sk, pa1), SS.Bound.fin{n0, sz, cap})
) -> HistPackF(x, sk, ar, st, p_args, n0, sz, cap, j, Lg.St.set(s, Cg.Cg.r.st(ar), 0), pa1):
  (+k, ek0) = h01
  +ek : {Nat.is_le(1n+k, n0) && SS.Eval.peak(Hp.Cx.ds(x), 1n+k, SS.CallTerm(sk, p_args), SS.CallTerm(sk, pa1), sz) == True{} : Bool} = ek0
  +s_z = Lg.St.set(s, Cg.Cg.r.st(ar), 0)
  +hlnz_z : {U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), Lg.St.reg(s, Cg.Cg.r.loop(ar)), elp_z) : {U32.is_ne(_, 0) == True{} : Bool}
    hlnz
  (s3 => L3 => hm =>
     st.memok_trans(x, st, s, s3, L1, L3, SS.Bound.fin{n0, sz, cap}, hm01,
       st.memok_set_l(x, s, Cg.Cg.r.st(ar), 0, s3, L3, SS.Bound.fin{n0, sz, cap}, hm)),
   (Inr{(k, ek)},
    (_ => (k, ek),
     +hnl => K.bool.tf2({SS.ParamRts(s_z, pa1) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>},
       U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0), hlnz_z, K.bool.not_t(U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0), hnl)))))

def st.hist_fin_pack(
  +x: Hp.Cx, +sk: List<&2, Word(8n)>, +ar: Nat, +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +n0: Nat, +sz: Nat, +cap: Nat, +j: Nat, +s: Cr.Cir.State, +L1: List<&2, U32>, +pa1: List<&2, El.Arg>,
  +elp_z: {Lg.St.reg(Lg.St.set(s, Cg.Cg.r.st(ar), 0), Cg.Cg.r.loop(ar)) == Lg.St.reg(s, Cg.Cg.r.loop(ar)) : U32},
  +epr_z: {SS.ParamRts(Lg.St.set(s, Cg.Cg.r.st(ar), 0), pa1) == SS.ParamRts(s, pa1) : List<&2, Hp.Rt>},
  hist: HistF(x, sk, ar, st, p_args, n0, sz, cap, s, L1, pa1)
) -> HistPackF(x, sk, ar, st, p_args, n0, sz, cap, j, Lg.St.set(s, Cg.Cg.r.st(ar), 0), pa1):
  match hist:
    case Inl{Tuple{+hlz, q}}:
      st.pair_elim({pa1 == p_args : List<&2, El.Arg>},
        {SS.ParamRts(s, pa1) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>} &
          (@+s3:Cr.Cir.State -> @+L3:List<&2, U32> ->
            {SS.MemOk(x, s, s3, L3, SS.Bound.fin{n0, sz, cap}) == True{} : Bool} ->
            {SS.MemOk(x, st, s3, L3, SS.Bound.fin{n0, sz, cap}) == True{} : Bool}),
        HistPackF(x, sk, ar, st, p_args, n0, sz, cap, j, Lg.St.set(s, Cg.Cg.r.st(ar), 0), pa1), q,
        epa => q2 =>
          st.pair_elim({SS.ParamRts(s, pa1) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>},
            (@+s3:Cr.Cir.State -> @+L3:List<&2, U32> ->
              {SS.MemOk(x, s, s3, L3, SS.Bound.fin{n0, sz, cap}) == True{} : Bool} ->
              {SS.MemOk(x, st, s3, L3, SS.Bound.fin{n0, sz, cap}) == True{} : Bool}),
            HistPackF(x, sk, ar, st, p_args, n0, sz, cap, j, Lg.St.set(s, Cg.Cg.r.st(ar), 0), pa1), q2,
            epr => fmem =>
              (s3 => L3 => hm => fmem(s3, L3, st.memok_set_l(x, s, Cg.Cg.r.st(ar), 0, s3, L3, SS.Bound.fin{n0, sz, cap}, hm)),
               (Inl{Equal.cong(List<&2, El.Arg>, Bk.Term, a => SS.CallTerm(sk, a), pa1, p_args, epa)},
                (+hne => K.bool.tf2(SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.CallTerm(sk, pa1), SS.Bound.fin{n0, sz, cap}),
                   U32.is_zero(Lg.St.reg(s, Cg.Cg.r.loop(ar))), hlz,
                   K.bool.not_t(U32.is_zero(Lg.St.reg(s, Cg.Cg.r.loop(ar))),
                     (%elp_z : {U32.is_ne(_, 0) == True{} : Bool}; hne))),
                 _ => Equal.trans(List<&2, Hp.Rt>, SS.ParamRts(Lg.St.set(s, Cg.Cg.r.st(ar), 0), pa1), SS.ParamRts(s, pa1),
                   SS.ParamRts(st, p_args), epr_z, epr))))))
    case Inr{Tuple{+hlnz, q}}:
      st.pair_elim({SS.MemOk(x, st, s, L1, SS.Bound.fin{n0, sz, cap}) == True{} : Bool},
        SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.CallTerm(sk, pa1), SS.Bound.fin{n0, sz, cap}),
        HistPackF(x, sk, ar, st, p_args, n0, sz, cap, j, Lg.St.set(s, Cg.Cg.r.st(ar), 0), pa1), q,
        hm01 => h01 => st.hist_fin_pack_r(x, sk, ar, st, p_args, n0, sz, cap, j, s, L1, pa1, elp_z, hlnz, hm01, h01))

def st.tb_fin_dup(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +s: Nat, +cap: Nat,
  tb: SS.TermBound(ds, t, SS.Bound.fin{n, s, cap})) ->
  SS.TermBound(ds, t, SS.Bound.fin{n, s, cap}) & SS.TermBound(ds, t, SS.Bound.fin{n, s, cap}):
  (+k, q) = tb
  (+u, e0) = q
  +e : {Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, u, s) && El.Eval.vals(ds, u, False{}) == True{} : Bool} = e0
  ((k, (u, e)), (k, (u, e)))

def st.steps1b_fin_dup(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +n: Nat, +s: Nat, +cap: Nat,
  h: SS.Steps1B(ds, t, u, SS.Bound.fin{n, s, cap})) ->
  SS.Steps1B(ds, t, u, SS.Bound.fin{n, s, cap}) & SS.Steps1B(ds, t, u, SS.Bound.fin{n, s, cap}):
  (+k, e0) = h
  +e : {Nat.is_le(1n+k, n) && SS.Eval.peak(ds, 1n+k, t, u, s) == True{} : Bool} = e0
  ((k, e), (k, e))

def st.loop_body_step_fin(
  cd: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +n0: Nat, +sz: Nat, +cap: Nat, +j: Nat,
  +s: Cr.Cir.State, +s_z: Cr.Cir.State, +L1: List<&2, U32>, +pa1: List<&2, El.Arg>, +st3: Cr.Cir.State,
  +ecd: {U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))) == cd : Nat},
  +hnregs: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hfa02: {SS.SameFixed(st, st3) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st3)) == True{} : Bool},
  +elp_z: {Lg.St.reg(s_z, Cg.Cg.r.loop(ar)) == Lg.St.reg(s, Cg.Cg.r.loop(ar)) : U32},
  +epr_z: {SS.ParamRts(s_z, pa1) == SS.ParamRts(s, pa1) : List<&2, Hp.Rt>},
  tb0: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.Bound.fin{n0, sz, cap}),
  tb1: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, pa1), SS.Bound.fin{j, sz, cap}),
  pack: HistPackF(x, sk, ar, st, p_args, n0, sz, cap, j, s_z, pa1),
  +hk01: {SS.Kept(st, s_z, rs_caller) == True{} : Bool},
  +hr0: {SS.Rts(rs_caller, x, meta, st) == True{} : Bool},
  ht: TreePost.of(cd, x, meta, nregs, sk, ar, qm, True{}, U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0),
        s_z, pa1, rs_caller, sp, fs, SS.Bound.fin{j, sz, cap}, st3)
) -> &k2:Nat -> {Nat.is_lt(k2, 1n+j) == True{} : Bool} & LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, st3):
  match cd:
    case 0n:
      (emem_z, pk1) = pack
      (hist_t, pk2) = pk1
      (hbailf, hprtf) = pk2
      (+L2, (+pa2, (+hbk, h12r))) = ht
      +hb = K.bool.and_l(True{} && U32.is_eq(Lg.St.reg(st3, Cg.Cg.r.cont(ar)), 1) && SS.LoopOk(True{}, Lg.St.reg(st3, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) && SS.CgH(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, SS.ParamRts(st3, pa2), rs_caller), sp, fs, []) && SS.MemOk(x, s_z, st3, L2, SS.Bound.fin{j, sz, cap}), SS.Kept(s_z, st3, rs_caller), hbk)
      +hk12 = K.bool.and_r(True{} && U32.is_eq(Lg.St.reg(st3, Cg.Cg.r.cont(ar)), 1) && SS.LoopOk(True{}, Lg.St.reg(st3, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) && SS.CgH(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, SS.ParamRts(st3, pa2), rs_caller), sp, fs, []) && SS.MemOk(x, s_z, st3, L2, SS.Bound.fin{j, sz, cap}), SS.Kept(s_z, st3, rs_caller), hbk)
      +hk02 = SE.se.kept.trans_r(x, meta, st, s_z, st3, rs_caller, hr0, hk01, hk12)
      st.pair_elim(SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, pa1), SS.Bound.fin{j, sz, cap}), SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, pa1), SS.Bound.fin{j, sz, cap}),
        &k2:Nat -> {Nat.is_lt(k2, 1n+j) == True{} : Bool} & LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, st3),
        st.tb_fin_dup(Hp.Cx.ds(x), SS.CallTerm(sk, pa1), j, sz, cap, tb1), tb1 => tb1c =>
        h12 = st.rel1_fin_steps(Hp.Cx.ds(x), SS.CallTerm(sk, pa1), SS.CallTerm(sk, pa2), j, sz, cap, tb1, h12r)
        +p5 = K.bool.and_l(True{} && U32.is_eq(Lg.St.reg(st3, Cg.Cg.r.cont(ar)), 1) &&
          SS.LoopOk(True{}, Lg.St.reg(st3, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) &&
          SS.CgH(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, SS.ParamRts(st3, pa2), rs_caller), sp, fs, []),
          SS.MemOk(x, s_z, st3, L2, SS.Bound.fin{j, sz, cap}), hb)
        +hm12 = K.bool.and_r(True{} && U32.is_eq(Lg.St.reg(st3, Cg.Cg.r.cont(ar)), 1) &&
          SS.LoopOk(True{}, Lg.St.reg(st3, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) &&
          SS.CgH(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, SS.ParamRts(st3, pa2), rs_caller), sp, fs, []),
          SS.MemOk(x, s_z, st3, L2, SS.Bound.fin{j, sz, cap}), hb)
        +p4 = K.bool.and_l(True{} && U32.is_eq(Lg.St.reg(st3, Cg.Cg.r.cont(ar)), 1) &&
          SS.LoopOk(True{}, Lg.St.reg(st3, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2),
          SS.CgH(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, SS.ParamRts(st3, pa2), rs_caller), sp, fs, []), p5)
        +hh2 = K.bool.and_r(True{} && U32.is_eq(Lg.St.reg(st3, Cg.Cg.r.cont(ar)), 1) &&
          SS.LoopOk(True{}, Lg.St.reg(st3, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2),
          SS.CgH(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, SS.ParamRts(st3, pa2), rs_caller), sp, fs, []), p5)
        +p3 = K.bool.and_l(True{} && U32.is_eq(Lg.St.reg(st3, Cg.Cg.r.cont(ar)), 1) &&
          SS.LoopOk(True{}, Lg.St.reg(st3, Cg.Cg.r.loop(ar)), pa2), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2), p4)
        +hpa2 = K.bool.and_r(True{} && U32.is_eq(Lg.St.reg(st3, Cg.Cg.r.cont(ar)), 1) &&
          SS.LoopOk(True{}, Lg.St.reg(st3, Cg.Cg.r.loop(ar)), pa2), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2), p4)
        +hc1 = K.bool.and_l(U32.is_eq(Lg.St.reg(st3, Cg.Cg.r.cont(ar)), 1), SS.LoopOk(True{}, Lg.St.reg(st3, Cg.Cg.r.loop(ar)), pa2), p3)
        +hl1 = K.bool.and_r(U32.is_eq(Lg.St.reg(st3, Cg.Cg.r.cont(ar)), 1), SS.LoopOk(True{}, Lg.St.reg(st3, Cg.Cg.r.loop(ar)), pa2), p3)
        +hcnz : {U32.is_ne(Lg.St.reg(st3, Cg.Cg.r.cont(ar)), 0) == True{} : Bool} =
          %Equal.sym(U32, Lg.St.reg(st3, Cg.Cg.r.cont(ar)), 1, st.u32_eq_ok(Lg.St.reg(st3, Cg.Cg.r.cont(ar)), 1, hc1)) : {U32.is_ne(_, 0) == True{} : Bool}; {==}
        +hlnz : {U32.is_ne(Lg.St.reg(st3, Cg.Cg.r.loop(ar)), 0) == True{} : Bool} =
          K.bool.and_l(U32.is_ne(Lg.St.reg(st3, Cg.Cg.r.loop(ar)), 0), SS.LoopBits(pa2, Lg.St.reg(st3, Cg.Cg.r.loop(ar))), hl1)
        +hn3 = st.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st3), hnregs,
          st.cgh_nregs(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, SS.ParamRts(st3, pa2), rs_caller), sp, fs, [], hh2))
        +hm02 = emem_z(st3, L2, hm12)
        st.pair_elim(SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(sk, pa1), SS.CallTerm(sk, pa2), SS.Bound.fin{j, sz, cap}), SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(sk, pa1), SS.CallTerm(sk, pa2), SS.Bound.fin{j, sz, cap}),
          &k2:Nat -> {Nat.is_lt(k2, 1n+j) == True{} : Bool} & LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, st3),
          st.steps1b_fin_dup(Hp.Cx.ds(x), SS.CallTerm(sk, pa1), SS.CallTerm(sk, pa2), j, sz, cap, h12), h12 => h12c =>
          h02 = st.steps1_compose_iter(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.CallTerm(sk, pa1), SS.CallTerm(sk, pa2),
            SS.Bound.fin{n0, sz, cap}, j, tb0, hist_t, h12)
          tb_res = st.termbound_step1(Hp.Cx.ds(x), SS.CallTerm(sk, pa1), SS.CallTerm(sk, pa2), j, sz, cap, tb1c, h12c)
          st.sig_elim(Nat, j2 => {Nat.is_lt(j2, j) == True{} : Bool} & SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, pa2), SS.Bound.fin{j2, sz, cap}),
            &k2:Nat -> {Nat.is_lt(k2, 1n+j) == True{} : Bool} & LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, st3),
            tb_res, j2 => p_tb =>
              st.pair_elim({Nat.is_lt(j2, j) == True{} : Bool}, SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, pa2), SS.Bound.fin{j2, sz, cap}),
                &k2:Nat -> {Nat.is_lt(k2, 1n+j) == True{} : Bool} & LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, st3),
                p_tb, hlt => tb2 =>
                  (1n+j2, (hlt, (hn3, Inr{(hcnz, (st.nat_le_0(j2), (L2, (pa2, (
                    K.bool.and_i(SS.SameFixed(st, st3) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st3)) &&
                      SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) &&
                      SS.CgH(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, SS.ParamRts(st3, pa2), rs_caller), sp, fs, []),
                    SS.Kept(st, st3, rs_caller),
                    K.bool.and_i(SS.SameFixed(st, st3) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st3)) &&
                      SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2),
                      SS.CgH(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, SS.ParamRts(st3, pa2), rs_caller), sp, fs, []),
                      K.bool.and_i(SS.SameFixed(st, st3) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st3)),
                        SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2), hfa02, hpa2), hh2), hk02),
                    (st.loop_ok_nz(Lg.St.reg(st3, Cg.Cg.r.loop(ar)), pa2, hl1),
                    (%Equal.sym(Nat, Nat.sub(j2, 0n), j2, st.nat_sub_zero(j2)) :
                       SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, pa2), SS.Bound.fin{_, sz, cap})
                     tb2, Inr{(hlnz, (hm02, h02))})))))))})))) )))
    case 1n:
      (emem_z, pk1) = pack
      (hist_t, pk2) = pk1
      (hbailf, hprtf) = pk2
      (+L2, (+v, (+hbk, h12))) = ht
      +hb = K.bool.and_l(U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) && El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, s_z, st3, L2, SS.Bound.fin{j, sz, cap}), SS.Kept(s_z, st3, rs_caller), hbk)
      +hk12 = K.bool.and_r(U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) && El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, s_z, st3, L2, SS.Bound.fin{j, sz, cap}), SS.Kept(s_z, st3, rs_caller), hbk)
      +hk02 = SE.se.kept.trans_r(x, meta, st, s_z, st3, rs_caller, hr0, hk01, hk12)
      +p2 = K.bool.and_l(U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, s_z, st3, L2, SS.Bound.fin{j, sz, cap}), hb)
      +hm12 = K.bool.and_r(U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, s_z, st3, L2, SS.Bound.fin{j, sz, cap}), hb)
      +p1 = K.bool.and_l(U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []),
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), p2)
      +hv = K.bool.and_r(U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []),
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), p2)
      +hcz = K.bool.and_l(U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []), p1)
      +hh2 = K.bool.and_r(U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []), p1)
      +hn3 = st.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st3), hnregs,
        st.cgh_nregs(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, [], hh2))
      +hm02 = emem_z(st3, L2, hm12)
      h02 = st.steps1_compose_iter(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.CallTerm(sk, pa1), v,
        SS.Bound.fin{n0, sz, cap}, j, tb0, hist_t, h12)
      hfpo : SS.FuncPost.of(U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))), x, meta, nregs, sk,
        Lg.St.reg(st3, Cg.Cg.r.res(ar)), st, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, sz, cap}, st3) =
        %Equal.sym(Nat, U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))), 1n, ecd) :
          SS.FuncPost.of(_, x, meta, nregs, sk, Lg.St.reg(st3, Cg.Cg.r.res(ar)), st, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, sz, cap}, st3)
        (L2, (v, (K.bool.and_i(SS.CgH(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) && El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, st, st3, L2, SS.Bound.fin{n0, sz, cap}), SS.Kept(st, st3, rs_caller), K.bool.and_i(SS.CgH(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
          El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st, st3, L2, SS.Bound.fin{n0, sz, cap}),
          K.bool.and_i(SS.CgH(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []),
            El.Eval.vals(Hp.Cx.ds(x), v, False{}), hh2, hv), hm02), hk02), h02)))
      (0n, ({==}, (hn3, Inl{(hcz, (hfa02, hfpo))})))
    case 2n:
      (emem_z, pk1) = pack
      (hist_t, pk2) = pk1
      (hbailf, hprtf) = pk2
      (+L2, (+u, (+hb, hor2))) = ht
      +p1 = K.bool.and_l(U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, s_z, st3, L2, SS.Bound.fin{j, sz, cap}), hb)
      +hm12 = K.bool.and_r(U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, s_z, st3, L2, SS.Bound.fin{j, sz, cap}), hb)
      +hcz = K.bool.and_l(U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []), p1)
      +hh2 = K.bool.and_r(U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []), p1)
      +hn3 = st.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st3), hnregs,
        st.cgh_nregs(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, [], hh2))
      +hm02 = emem_z(st3, L2, hm12)
      -R2 = Rel1(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), u, SS.Bound.fin{n0, sz, cap})
      h02 : R2 =
        st.or_elim(Rel1(Hp.Cx.ds(x), SS.CallTerm(sk, pa1), u, SS.Bound.fin{j, sz, cap}),
          {U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0) && C.Term.is_eq(u, SS.CallTerm(sk, pa1)) == True{} : Bool}, R2,
          hor2,
          hor3 =>
            h12 = st.rel1_fin_steps(Hp.Cx.ds(x), SS.CallTerm(sk, pa1), u, j, sz, cap, tb1, hor3)
            Inl{st.steps1_compose_iter(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.CallTerm(sk, pa1), u,
              SS.Bound.fin{n0, sz, cap}, j, tb0, hist_t, h12)},
          +hbail =>
            +hlnz_z = K.bool.and_l(U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0), C.Term.is_eq(u, SS.CallTerm(sk, pa1)), hbail)
            +eu = C.term.is_eq_ok(u, SS.CallTerm(sk, pa1),
              K.bool.and_r(U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0), C.Term.is_eq(u, SS.CallTerm(sk, pa1)), hbail))
            Inl{%Equal.sym(Bk.Term, u, SS.CallTerm(sk, pa1), eu) : SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), _, SS.Bound.fin{n0, sz, cap})
              hbailf(hlnz_z)})
      hfpo : SS.FuncPost.of(U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))), x, meta, nregs, sk,
        Lg.St.reg(st3, Cg.Cg.r.res(ar)), st, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, sz, cap}, st3) =
        %Equal.sym(Nat, U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))), 2n, ecd) :
          SS.FuncPost.of(_, x, meta, nregs, sk, Lg.St.reg(st3, Cg.Cg.r.res(ar)), st, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, sz, cap}, st3)
        (L2, (u, (K.bool.and_i(SS.CgH(x, meta, nregs, st3, L2, Con{Hp.Rt{Lg.St.reg(st3, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
          SS.MemOk(x, st, st3, L2, SS.Bound.fin{n0, sz, cap}), hh2, hm02), h02)))
      (0n, ({==}, (hn3, Inl{(hcz, (hfa02, hfpo))})))
    case 3n:
      (emem_z, pk1) = pack
      (hist_t, pk2) = pk1
      (hbailf, hprtf) = pk2
      (+L2, (+hb, hstk)) = ht
      +p1 = K.bool.and_l(U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st3, L2, rs_caller, sp, fs, []),
        SS.MemOk(x, s_z, st3, L2, SS.Bound.fin{j, sz, cap}), hb)
      +hm12 = K.bool.and_r(U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st3, L2, rs_caller, sp, fs, []),
        SS.MemOk(x, s_z, st3, L2, SS.Bound.fin{j, sz, cap}), hb)
      +hcz = K.bool.and_l(U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))), SS.CgH(x, meta, nregs, st3, L2, rs_caller, sp, fs, []), p1)
      +hh2 = K.bool.and_r(U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))), SS.CgH(x, meta, nregs, st3, L2, rs_caller, sp, fs, []), p1)
      +hn3 = st.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st3), hnregs,
        st.cgh_nregs(x, meta, nregs, st3, L2, rs_caller, sp, fs, [], hh2))
      +hm02 = emem_z(st3, L2, hm12)
      hstk0 = st.stuck_compose_iter(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.CallTerm(sk, pa1), SS.Bound.fin{n0, sz, cap}, hist_t, hstk)
      hfpo : SS.FuncPost.of(U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))), x, meta, nregs, sk,
        Lg.St.reg(st3, Cg.Cg.r.res(ar)), st, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, sz, cap}, st3) =
        %Equal.sym(Nat, U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))), 3n, ecd) :
          SS.FuncPost.of(_, x, meta, nregs, sk, Lg.St.reg(st3, Cg.Cg.r.res(ar)), st, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, sz, cap}, st3)
        (L2, (K.bool.and_i(SS.CgH(x, meta, nregs, st3, L2, rs_caller, sp, fs, []), SS.MemOk(x, st, st3, L2, SS.Bound.fin{n0, sz, cap}), hh2, hm02), hstk0))
      (0n, ({==}, (hn3, Inl{(hcz, (hfa02, hfpo))})))
    case 4n:
      (emem_z, pk1) = pack
      (hist_t, pk2) = pk1
      (hbailf, hprtf) = pk2
      (+L2, hb0) = ht
      +hb : {Bool.not(U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0)) && U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, SS.ParamRts(s_z, pa1), rs_caller), sp, fs, []) &&
        SS.MemOk(x, s_z, st3, L2, SS.Bound.fin{j, sz, cap}) == True{} : Bool} = hb0
      +p2 = K.bool.and_l(Bool.not(U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0)) && U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, SS.ParamRts(s_z, pa1), rs_caller), sp, fs, []),
        SS.MemOk(x, s_z, st3, L2, SS.Bound.fin{j, sz, cap}), hb)
      +hm12 = K.bool.and_r(Bool.not(U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0)) && U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, SS.ParamRts(s_z, pa1), rs_caller), sp, fs, []),
        SS.MemOk(x, s_z, st3, L2, SS.Bound.fin{j, sz, cap}), hb)
      +p1 = K.bool.and_l(Bool.not(U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0)) && U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, SS.ParamRts(s_z, pa1), rs_caller), sp, fs, []), p2)
      +hh2 = K.bool.and_r(Bool.not(U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0)) && U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, SS.ParamRts(s_z, pa1), rs_caller), sp, fs, []), p2)
      +hnl = K.bool.and_l(Bool.not(U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0)), U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))), p1)
      +hcz = K.bool.and_r(Bool.not(U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0)), U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.cont(ar))), p1)
      +hn3 = st.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st3), hnregs,
        st.cgh_nregs(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, SS.ParamRts(s_z, pa1), rs_caller), sp, fs, [], hh2))
      +hm02 = emem_z(st3, L2, hm12)
      -G4 = {SS.CgH(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) == True{} : Bool}
      +epr0 : {SS.ParamRts(s_z, pa1) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>} = hprtf(hnl)
      +hh0 : G4 =
        %epr0 : {SS.CgH(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) == True{} : Bool}
        hh2
      hfpo : SS.FuncPost.of(U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))), x, meta, nregs, sk,
        Lg.St.reg(st3, Cg.Cg.r.res(ar)), st, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, sz, cap}, st3) =
        %Equal.sym(Nat, U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))), 4n, ecd) :
          SS.FuncPost.of(_, x, meta, nregs, sk, Lg.St.reg(st3, Cg.Cg.r.res(ar)), st, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, sz, cap}, st3)
        (L2, K.bool.and_i(SS.CgH(x, meta, nregs, st3, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
          SS.MemOk(x, st, st3, L2, SS.Bound.fin{n0, sz, cap}), hh0, hm02))
      (0n, ({==}, (hn3, Inl{(hcz, (hfa02, hfpo))})))
    case 5n+_:
      Empty.absurd(&k2:Nat -> {Nat.is_lt(k2, 1n+j) == True{} : Bool} & LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, st3), ht)

def st.hist_z_any(+sk: List<&2, Word(8n)>, +ar: Nat, +s: Cr.Cir.State, +s_z: Cr.Cir.State,
  +st0: Cr.Cir.State, +pa1: List<&2, El.Arg>, +p_args0: List<&2, El.Arg>, +ds: List<&2, Bk.Def>,
  +elp_z: {Lg.St.reg(s_z, Cg.Cg.r.loop(ar)) == Lg.St.reg(s, Cg.Cg.r.loop(ar)) : U32},
  +epr_z: {SS.ParamRts(s_z, pa1) == SS.ParamRts(s, pa1) : List<&2, Hp.Rt>},
  hist: Or({U32.is_zero(Lg.St.reg(s, Cg.Cg.r.loop(ar))) == True{} : Bool} &
             {pa1 == p_args0 : List<&2, El.Arg>} &
             {SS.ParamRts(s, pa1) == SS.ParamRts(st0, p_args0) : List<&2, Hp.Rt>},
           {U32.is_ne(Lg.St.reg(s, Cg.Cg.r.loop(ar)), 0) == True{} : Bool} &
             Rel1(ds, SS.CallTerm(sk, p_args0), SS.CallTerm(sk, pa1), SS.Bound.any{}))) ->
  Or({U32.is_zero(Lg.St.reg(s_z, Cg.Cg.r.loop(ar))) == True{} : Bool} &
       {pa1 == p_args0 : List<&2, El.Arg>} &
       {SS.ParamRts(s_z, pa1) == SS.ParamRts(st0, p_args0) : List<&2, Hp.Rt>},
     {U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0) == True{} : Bool} &
       Rel1(ds, SS.CallTerm(sk, p_args0), SS.CallTerm(sk, pa1), SS.Bound.any{})):
  match hist:
    case Inl{Tuple{+hlz, q}}:
      st.pair_elim({pa1 == p_args0 : List<&2, El.Arg>}, {SS.ParamRts(s, pa1) == SS.ParamRts(st0, p_args0) : List<&2, Hp.Rt>},
        Or({U32.is_zero(Lg.St.reg(s_z, Cg.Cg.r.loop(ar))) == True{} : Bool} &
             {pa1 == p_args0 : List<&2, El.Arg>} &
             {SS.ParamRts(s_z, pa1) == SS.ParamRts(st0, p_args0) : List<&2, Hp.Rt>},
           {U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0) == True{} : Bool} &
             Rel1(ds, SS.CallTerm(sk, p_args0), SS.CallTerm(sk, pa1), SS.Bound.any{})), q,
        epa => epr =>
          Inl{(%Equal.sym(U32, Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), Lg.St.reg(s, Cg.Cg.r.loop(ar)), elp_z) :
                 {U32.is_zero(_) == True{} : Bool}; hlz,
               (epa, Equal.trans(List<&2, Hp.Rt>, SS.ParamRts(s_z, pa1), SS.ParamRts(s, pa1), SS.ParamRts(st0, p_args0), epr_z, epr)))})
    case Inr{Tuple{+hlnz, h01}}:
      Inr{(%Equal.sym(U32, Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), Lg.St.reg(s, Cg.Cg.r.loop(ar)), elp_z) :
             {U32.is_ne(_, 0) == True{} : Bool}; hlnz, h01)}

def st.wrap_while_step_any(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +body: Cr.Cir.Stmt,
  +hnregs: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  hbok: BodyOk(x, meta, extra, nregs, sk, ar, qm, True{}, body),
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +s: Cr.Cir.State,
  inv: LoopInv(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, SS.Bound.any{}, s),
  +hroom: {Nat.is_le(Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, Nil{}), ar), List.length(&2, Hp.Rt, rs_caller)), nregs), Nat.add(64n, Cg.Cg.r.first(ar))) == True{} : Bool},
  +hvmf: {VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hem: {List.is_empty(&2, Hp.Rt, rs_caller) == True{} : Bool}
) -> &v:U32 -> {Cr.Cir.eval.in(True{}, Mc.M.ne(Mc.M.g(Cg.Cg.r.cont(ar)), Mc.M.c(0)), s) == Some{v} : Maybe<&2, U32>} &
       (({U32.is_zero(v) == True{} : Bool} -> SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, s)) &
        ({U32.is_zero(v) == False{} : Bool} ->
          SS.Exec(x, SS.Bound.any{}, R.Funcs(extra), Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)), body]), s,
            s3 => LoopInv(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, SS.Bound.any{}, s3)))):
  match inv:
    case Tuple{+hns, Inl{Tuple{+hcz, hfp}}}:
      +hclt : {Nat.is_lt(Cg.Cg.r.cont(ar), Lg.St.nregs(s)) == True{} : Bool} =
        st.nat_lt_le(2n+ar, 7n+ar, Lg.St.nregs(s), st.nat_le_add_l(4n, 3n+ar), hns)
      +v = Bool.pick(U32, U32.is_ne(Lg.St.reg(s, Cg.Cg.r.cont(ar)), 0), 1, 0)
      +wbody = Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)), body])
      +hcf : {U32.is_ne(Lg.St.reg(s, Cg.Cg.r.cont(ar)), 0) == False{} : Bool} =
        %Equal.sym(Bool, U32.is_zero(Lg.St.reg(s, Cg.Cg.r.cont(ar))), True{}, hcz) : {Bool.not(_) == False{} : Bool}; {==}
      (v, (st.eval_ne0(s, Cg.Cg.r.cont(ar), hclt),
        (_ => hfp,
         hnz => f => K.bool.tf(SS.Safe.ok(Cr.Cir.exec.go(f, R.Funcs(extra), True{}, wbody, s),
           s3 => LoopInv(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, SS.Bound.any{}, s3)),
           (%hcf :
             {U32.is_zero(Bool.pick(U32, _, 1, 0)) == False{} : Bool}; hnz)))))
    case Tuple{+hns, Inr{Tuple{+hcnz, Tuple{+L1, Tuple{+pa1, Tuple{+hb1k, Tuple{+hlk, Tuple{tb1, hist}}}}}}}}:
      +hb1 = K.bool.and_l(SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa1) && SS.CgH(x, meta, nregs, s, L1, List.append(&2, Hp.Rt, SS.ParamRts(s, pa1), rs_caller), sp, fs, []) && SS.MemOk(x, st, s, L1, SS.Bound.any{}), SS.Kept(st, s, rs_caller), hb1k)
      +hk01 = K.bool.and_r(SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa1) && SS.CgH(x, meta, nregs, s, L1, List.append(&2, Hp.Rt, SS.ParamRts(s, pa1), rs_caller), sp, fs, []) && SS.MemOk(x, st, s, L1, SS.Bound.any{}), SS.Kept(st, s, rs_caller), hb1k)
      +hclt : {Nat.is_lt(Cg.Cg.r.cont(ar), Lg.St.nregs(s)) == True{} : Bool} =
        st.nat_lt_le(2n+ar, 7n+ar, Lg.St.nregs(s), st.nat_le_add_l(4n, 3n+ar), hns)
      +v = Bool.pick(U32, U32.is_ne(Lg.St.reg(s, Cg.Cg.r.cont(ar)), 0), 1, 0)
      +p4 = K.bool.and_l(SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) &&
        SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa1) &&
        SS.CgH(x, meta, nregs, s, L1, List.append(&2, Hp.Rt, SS.ParamRts(s, pa1), rs_caller), sp, fs, []),
        SS.MemOk(x, st, s, L1, SS.Bound.any{}), hb1)
      +hm01 = K.bool.and_r(SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) &&
        SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa1) &&
        SS.CgH(x, meta, nregs, s, L1, List.append(&2, Hp.Rt, SS.ParamRts(s, pa1), rs_caller), sp, fs, []),
        SS.MemOk(x, st, s, L1, SS.Bound.any{}), hb1)
      +p3 = K.bool.and_l(SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) &&
        SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa1),
        SS.CgH(x, meta, nregs, s, L1, List.append(&2, Hp.Rt, SS.ParamRts(s, pa1), rs_caller), sp, fs, []), p4)
      +hh1 = K.bool.and_r(SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) &&
        SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa1),
        SS.CgH(x, meta, nregs, s, L1, List.append(&2, Hp.Rt, SS.ParamRts(s, pa1), rs_caller), sp, fs, []), p4)
      +p2 = K.bool.and_l(SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)),
        SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa1), p3)
      +hpa1 = K.bool.and_r(SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)),
        SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa1), p3)
      +hf01 = K.bool.and_l(SS.SameFixed(st, s), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)), p2)
      +ha01 = K.bool.and_r(SS.SameFixed(st, s), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)), p2)
      +s_z = Lg.St.set(s, Cg.Cg.r.st(ar), 0)
      +hst_s : {Nat.is_lt(Cg.Cg.r.st(ar), Lg.St.nregs(s)) == True{} : Bool} =
        st.nat_lt_le(ar, 7n+ar, Lg.St.nregs(s), st.nat_le_add_l(6n, 1n+ar), hns)
      +hlen_p1 = K.nat.is_eq_ok(List.length(&2, El.Arg, pa1), ar,
        K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, pa1), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), pa1, qm, 0n), hpa1))
      +epr_z : {SS.ParamRts(s_z, pa1) == SS.ParamRts(s, pa1) : List<&2, Hp.Rt>} =
        st.param_rts_with_set(s, Cg.Cg.r.st(ar), 0, pa1, 0n,
          %Equal.sym(Nat, List.length(&2, El.Arg, pa1), ar, hlen_p1) : {Nat.is_le(_, ar) == True{} : Bool}; st.nat_le_refl(ar))
      +hh_z : {SS.CgH(x, meta, nregs, s_z, L1, List.append(&2, Hp.Rt, SS.ParamRts(s_z, pa1), rs_caller), sp, fs, []) == True{} : Bool} =
        %Equal.sym(List<&2, Hp.Rt>, SS.ParamRts(s_z, pa1), SS.ParamRts(s, pa1), epr_z) :
          {SS.CgH(x, meta, nregs, s_z, L1, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) == True{} : Bool}
        st.cgh_set(x, meta, nregs, s, Cg.Cg.r.st(ar), 0, L1, List.append(&2, Hp.Rt, SS.ParamRts(s, pa1), rs_caller), sp, fs, [], hh1)
      +hst_z : {U32.is_zero(Lg.St.reg(s_z, Cg.Cg.r.st(ar))) == True{} : Bool} =
        %Equal.sym(U32, Lg.St.reg(s_z, Cg.Cg.r.st(ar)), 0, st.st_set_reg_hit(s, Cg.Cg.r.st(ar), 0, hst_s)) : {U32.is_zero(_) == True{} : Bool}; {==}
      +hne_ls : {Nat.is_eq(Cg.Cg.r.st(ar), Cg.Cg.r.loop(ar)) == False{} : Bool} = st.nat_eq_add3_r(ar)
      +elp_z : {Lg.St.reg(s_z, Cg.Cg.r.loop(ar)) == Lg.St.reg(s, Cg.Cg.r.loop(ar)) : U32} =
        st.st_set_reg_miss(s, Cg.Cg.r.st(ar), Cg.Cg.r.loop(ar), 0, hne_ls)
      hist_z = st.hist_z_any(sk, ar, s, s_z, st, pa1, p_args, Hp.Cx.ds(x), elp_z, epr_z, hist)
      +hf01_z = st.same_fixed_set_r(st, s, Cg.Cg.r.st(ar), 0, hf01)
      +ha01_z = st.img_agree_set_r(x, Lg.St.cells(st), s, Cg.Cg.r.st(ar), 0, ha01)
      +hm01_z = st.memok_set_r(x, st, s, Cg.Cg.r.st(ar), 0, L1, SS.Bound.any{}, hm01)
      hrun = hbok(s_z, L1, pa1, rs_caller, sp, fs, SS.Bound.any{}, hpa1, hh_z, hst_z,
        K.bool.or_r(Bool.not(U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0)), True{}, {==}),
        (%Equal.sym(U32, Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), Lg.St.reg(s, Cg.Cg.r.loop(ar)), elp_z) :
          {SS.LoopOk(U32.is_ne(_, 0), _, pa1) == True{} : Bool}; hlk), tb1, hem,
        hroom, st.vmf_keep(x, meta, st, s_z, ha01_z, hvmf))
      hrun2 = st.exec.wk(x, SS.Bound.any{}, R.Funcs(extra), body, s_z,
        st3 => TreePost(x, meta, nregs, sk, ar, qm, True{}, U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0),
          s_z, pa1, rs_caller, sp, fs, SS.Bound.any{}, st3),
        st3 => LoopInv(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, SS.Bound.any{}, st3),
        st3_ => p =>
          +st3 : Cr.Cir.State = st3_
          st.pair_elim({SS.SameFixed(s_z, st3) && I.ImgOK.agree(x, Lg.St.cells(s_z), Lg.St.cells(st3)) == True{} : Bool},
            TreePost.of(U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))), x, meta, nregs, sk, ar, qm, True{},
              U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0), s_z, pa1, rs_caller, sp, fs, SS.Bound.any{}, st3),
            LoopInv(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, SS.Bound.any{}, st3), p,
            hfa12 => htp =>
              st.loop_body_step_any(U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))), x, meta, nregs, sk, ar, qm,
                st, p_args, rs_caller, sp, fs, s_z, L1, pa1, st3, {==},
                hf01_z, ha01_z, hm01_z, hfa12, hnregs, hist_z,
                st.kept_set_r(st, s, Cg.Cg.r.st(ar), 0, rs_caller, hk01), st.rts_nil(rs_caller, x, meta, st, hem), htp)),
        hrun)
      (v, (st.eval_ne0(s, Cg.Cg.r.cont(ar), hclt),
        (hz =>
          K.bool.ff(SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, s),
            (%hcnz :
              {U32.is_zero(Bool.pick(U32, _, 1, 0)) == True{} : Bool}; hz)),
         _ =>
          st.exec.seq(x, SS.Bound.any{}, R.Funcs(extra), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)),
            Cr.Cir.Stmt.seq{body, Mc.M.nop()}, s,
            st3 => LoopInv(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, SS.Bound.any{}, st3),
            st.exec.set(x, SS.Bound.any{}, R.Funcs(extra), Cg.Cg.r.st(ar), Mc.M.c(0), s, 0,
              sz0 => SS.Exec(x, SS.Bound.any{}, R.Funcs(extra), Cr.Cir.Stmt.seq{body, Mc.M.nop()}, sz0,
                st3 => LoopInv(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, SS.Bound.any{}, st3)),
              {==}, hst_s,
              st.exec.seq(x, SS.Bound.any{}, R.Funcs(extra), body, Mc.M.nop(), s_z,
                st3 => LoopInv(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, SS.Bound.any{}, st3),
                st.exec.wk(x, SS.Bound.any{}, R.Funcs(extra), body, s_z,
                  st3 => LoopInv(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, SS.Bound.any{}, st3),
                  st3 => SS.Exec(x, SS.Bound.any{}, R.Funcs(extra), Mc.M.nop(), st3,
                    st4 => LoopInv(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, SS.Bound.any{}, st4)),
                  st3 => q => st.exec.nop(x, SS.Bound.any{}, R.Funcs(extra), st3,
                    st4 => LoopInv(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, SS.Bound.any{}, st4), q),
                  hrun2)))))))

def st.wrap_while_step_fin(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +body: Cr.Cir.Stmt,
  +hnregs: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  hbok: BodyOk(x, meta, extra, nregs, sk, ar, qm, True{}, body),
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +n0: Nat, +sz: Nat, +cap: Nat,
  tb0: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.Bound.fin{n0, sz, cap}),
  +hfr: {Nat.is_le(Nat.add(Nat.mul(2n, Nat.add(6144n, SS.CgNeed(Hp.Cx.ds(x)))), Nat.mul(3n, Nat.add(Nat.add(SS.RtsSize(rs_caller), SS.FrsSize(fs)), sz))), Nat.mul(2n, cap)) == True{} : Bool},
  +m: Nat, +s: Cr.Cir.State,
  inv: LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, m, s),
  +hroom: {Nat.is_le(Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, Nil{}), ar), List.length(&2, Hp.Rt, rs_caller)), nregs), Nat.add(64n, Cg.Cg.r.first(ar))) == True{} : Bool},
  +hvmf: {VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hem: {List.is_empty(&2, Hp.Rt, rs_caller) == True{} : Bool}
) -> &v:U32 -> {Cr.Cir.eval.in(True{}, Mc.M.ne(Mc.M.g(Cg.Cg.r.cont(ar)), Mc.M.c(0)), s) == Some{v} : Maybe<&2, U32>} &
       (({U32.is_zero(v) == True{} : Bool} -> SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, sz, cap}, s)) &
        ({U32.is_zero(v) == False{} : Bool} ->
          Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)), body]), s,
            I.Cells.bytes(Hp.Cx.fi(x), cap),
            t => &k2:Nat -> {Nat.is_lt(k2, m) == True{} : Bool} &
              LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, t), Lg.No))):
  match inv:
    case Tuple{+hns, Inl{Tuple{+hcz, hfp}}}:
      +hclt : {Nat.is_lt(Cg.Cg.r.cont(ar), Lg.St.nregs(s)) == True{} : Bool} =
        st.nat_lt_le(2n+ar, 7n+ar, Lg.St.nregs(s), st.nat_le_add_l(4n, 3n+ar), hns)
      +v = Bool.pick(U32, U32.is_ne(Lg.St.reg(s, Cg.Cg.r.cont(ar)), 0), 1, 0)
      +wbody = Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)), body])
      +bcap = I.Cells.bytes(Hp.Cx.fi(x), cap)
      +hcf : {U32.is_ne(Lg.St.reg(s, Cg.Cg.r.cont(ar)), 0) == False{} : Bool} =
        %Equal.sym(Bool, U32.is_zero(Lg.St.reg(s, Cg.Cg.r.cont(ar))), True{}, hcz) : {Bool.not(_) == False{} : Bool}; {==}
      (v, (st.eval_ne0(s, Cg.Cg.r.cont(ar), hclt),
        (_ => hfp,
         hnz => K.bool.tf(Lg.Tot.go(R.Funcs(extra), True{}, wbody, s, bcap,
           t => &k2:Nat -> {Nat.is_lt(k2, m) == True{} : Bool} &
             LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, t), Lg.No),
           (%hcf :
             {U32.is_zero(Bool.pick(U32, _, 1, 0)) == False{} : Bool}; hnz)))))
    case Tuple{+hns, Inr{Tuple{+hcnz, Tuple{+hm1, Tuple{+L1, Tuple{+pa1, Tuple{+hb1k, Tuple{+hlk, Tuple{tb1, hist}}}}}}}}}:
      +hb1 = K.bool.and_l(SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa1) && SS.CgH(x, meta, nregs, s, L1, List.append(&2, Hp.Rt, SS.ParamRts(s, pa1), rs_caller), sp, fs, []), SS.Kept(st, s, rs_caller), hb1k)
      +hk01 = K.bool.and_r(SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa1) && SS.CgH(x, meta, nregs, s, L1, List.append(&2, Hp.Rt, SS.ParamRts(s, pa1), rs_caller), sp, fs, []), SS.Kept(st, s, rs_caller), hb1k)
      +hclt : {Nat.is_lt(Cg.Cg.r.cont(ar), Lg.St.nregs(s)) == True{} : Bool} =
        st.nat_lt_le(2n+ar, 7n+ar, Lg.St.nregs(s), st.nat_le_add_l(4n, 3n+ar), hns)
      +v = Bool.pick(U32, U32.is_ne(Lg.St.reg(s, Cg.Cg.r.cont(ar)), 0), 1, 0)
      +bcap = I.Cells.bytes(Hp.Cx.fi(x), cap)
      +j = Nat.sub(m, 1n)
      +em : {1n+j == m : Nat} = st.nat_sub_add(1n, m, hm1)
      +p3 = K.bool.and_l(SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) &&
        SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa1),
        SS.CgH(x, meta, nregs, s, L1, List.append(&2, Hp.Rt, SS.ParamRts(s, pa1), rs_caller), sp, fs, []), hb1)
      +hh1 = K.bool.and_r(SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) &&
        SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa1),
        SS.CgH(x, meta, nregs, s, L1, List.append(&2, Hp.Rt, SS.ParamRts(s, pa1), rs_caller), sp, fs, []), hb1)
      +p2 = K.bool.and_l(SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)),
        SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa1), p3)
      +hpa1 = K.bool.and_r(SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)),
        SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa1), p3)
      +hf01 = K.bool.and_l(SS.SameFixed(st, s), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)), p2)
      +ha01 = K.bool.and_r(SS.SameFixed(st, s), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)), p2)
      +s_z = Lg.St.set(s, Cg.Cg.r.st(ar), 0)
      +hst_s : {Nat.is_lt(Cg.Cg.r.st(ar), Lg.St.nregs(s)) == True{} : Bool} =
        st.nat_lt_le(ar, 7n+ar, Lg.St.nregs(s), st.nat_le_add_l(6n, 1n+ar), hns)
      +hlen_p1 = K.nat.is_eq_ok(List.length(&2, El.Arg, pa1), ar,
        K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, pa1), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), pa1, qm, 0n), hpa1))
      +epr_z : {SS.ParamRts(s_z, pa1) == SS.ParamRts(s, pa1) : List<&2, Hp.Rt>} =
        st.param_rts_with_set(s, Cg.Cg.r.st(ar), 0, pa1, 0n,
          %Equal.sym(Nat, List.length(&2, El.Arg, pa1), ar, hlen_p1) : {Nat.is_le(_, ar) == True{} : Bool}; st.nat_le_refl(ar))
      +hh_z : {SS.CgH(x, meta, nregs, s_z, L1, List.append(&2, Hp.Rt, SS.ParamRts(s_z, pa1), rs_caller), sp, fs, []) == True{} : Bool} =
        %Equal.sym(List<&2, Hp.Rt>, SS.ParamRts(s_z, pa1), SS.ParamRts(s, pa1), epr_z) :
          {SS.CgH(x, meta, nregs, s_z, L1, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) == True{} : Bool}
        st.cgh_set(x, meta, nregs, s, Cg.Cg.r.st(ar), 0, L1, List.append(&2, Hp.Rt, SS.ParamRts(s, pa1), rs_caller), sp, fs, [], hh1)
      +hst_z : {U32.is_zero(Lg.St.reg(s_z, Cg.Cg.r.st(ar))) == True{} : Bool} =
        %Equal.sym(U32, Lg.St.reg(s_z, Cg.Cg.r.st(ar)), 0, st.st_set_reg_hit(s, Cg.Cg.r.st(ar), 0, hst_s)) : {U32.is_zero(_) == True{} : Bool}; {==}
      +hne_ls : {Nat.is_eq(Cg.Cg.r.st(ar), Cg.Cg.r.loop(ar)) == False{} : Bool} = st.nat_eq_add3_r(ar)
      +elp_z : {Lg.St.reg(s_z, Cg.Cg.r.loop(ar)) == Lg.St.reg(s, Cg.Cg.r.loop(ar)) : U32} =
        st.st_set_reg_miss(s, Cg.Cg.r.st(ar), Cg.Cg.r.loop(ar), 0, hne_ls)
      +hf01_z = st.same_fixed_set_r(st, s, Cg.Cg.r.st(ar), 0, hf01)
      +ha01_z = st.img_agree_set_r(x, Lg.St.cells(st), s, Cg.Cg.r.st(ar), 0, ha01)
      pack = st.hist_fin_pack(x, sk, ar, st, p_args, n0, sz, cap, j, s, L1, pa1, elp_z, epr_z, hist)
      st.pair_elim(SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, pa1), SS.Bound.fin{Nat.sub(m, 1n), sz, cap}), SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, pa1), SS.Bound.fin{Nat.sub(m, 1n), sz, cap}),
        &v:U32 -> {Cr.Cir.eval.in(True{}, Mc.M.ne(Mc.M.g(Cg.Cg.r.cont(ar)), Mc.M.c(0)), s) == Some{v} : Maybe<&2, U32>} &
       (({U32.is_zero(v) == True{} : Bool} -> SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, sz, cap}, s)) &
        ({U32.is_zero(v) == False{} : Bool} ->
          Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)), body]), s,
            I.Cells.bytes(Hp.Cx.fi(x), cap),
            t => &k2:Nat -> {Nat.is_lt(k2, m) == True{} : Bool} &
              LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, t), Lg.No))),
        st.tb_fin_dup(Hp.Cx.ds(x), SS.CallTerm(sk, pa1), Nat.sub(m, 1n), sz, cap, tb1), tb1 => tb1c =>
        hrun = hbok(s_z, L1, pa1, rs_caller, sp, fs, SS.Bound.fin{j, sz, cap}, hpa1, hh_z, hst_z,
          K.bool.or_r(Bool.not(U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0)), True{}, {==}),
        (%Equal.sym(U32, Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), Lg.St.reg(s, Cg.Cg.r.loop(ar)), elp_z) :
          {SS.LoopOk(U32.is_ne(_, 0), _, pa1) == True{} : Bool}; hlk), tb1, SS.FRoom.mk(x, rs_caller, fs, Nat.sub(m, 1n), sz, cap, hem, hfr),
          hroom, st.vmf_keep(x, meta, st, s_z, ha01_z, hvmf))
        hrun2 = Lg.tot.wk.go(R.Funcs(extra), True{}, body, s_z, bcap, bcap,
          st3 => TreePost(x, meta, nregs, sk, ar, qm, True{}, U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0),
            s_z, pa1, rs_caller, sp, fs, SS.Bound.fin{j, sz, cap}, st3),
          st3 => &k2:Nat -> {Nat.is_lt(k2, m) == True{} : Bool} &
            LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, st3),
          Lg.No, Lg.No, st.nat_le_refl(bcap),
          st3_ => p =>
            +st3 : Cr.Cir.State = st3_
            st.pair_elim({SS.SameFixed(s_z, st3) && I.ImgOK.agree(x, Lg.St.cells(s_z), Lg.St.cells(st3)) == True{} : Bool},
              TreePost.of(U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))), x, meta, nregs, sk, ar, qm, True{},
                U32.is_ne(Lg.St.reg(s_z, Cg.Cg.r.loop(ar)), 0), s_z, pa1, rs_caller, sp, fs, SS.Bound.fin{j, sz, cap}, st3),
              &k2:Nat -> {Nat.is_lt(k2, m) == True{} : Bool} &
                LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, st3), p,
              hfa12_ => htp =>
                +hfa12 : {SS.SameFixed(s_z, st3) && I.ImgOK.agree(x, Lg.St.cells(s_z), Lg.St.cells(st3)) == True{} : Bool} = hfa12_
                +hf12 = K.bool.and_l(SS.SameFixed(s_z, st3), I.ImgOK.agree(x, Lg.St.cells(s_z), Lg.St.cells(st3)), hfa12)
                +ha12 = K.bool.and_r(SS.SameFixed(s_z, st3), I.ImgOK.agree(x, Lg.St.cells(s_z), Lg.St.cells(st3)), hfa12)
                +hf02 = st.same_fixed_trans(st, s_z, st3, hf01_z, hf12)
                +ha02 = st.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(s_z), Lg.St.cells(st3), ha01_z, ha12)
                +hfa02 = K.bool.and_i(SS.SameFixed(st, st3), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st3)), hf02, ha02)
                fin_res = st.loop_body_step_fin(U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))), x, meta, nregs, sk, ar, qm,
                  st, p_args, rs_caller, sp, fs, n0, sz, cap, j, s, s_z, L1, pa1, st3,
                  {==}, hnregs, hfa02, elp_z, epr_z, tb0, tb1c, pack,
                  st.kept_set_r(st, s, Cg.Cg.r.st(ar), 0, rs_caller, hk01), st.rts_nil(rs_caller, x, meta, st, hem), htp)
                st.sig_elim(Nat, k2 => {Nat.is_lt(k2, 1n+j) == True{} : Bool} &
                    LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, st3),
                  &k2:Nat -> {Nat.is_lt(k2, m) == True{} : Bool} &
                    LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, st3), fin_res,
                  k2 => p_fin =>
                    st.pair_elim({Nat.is_lt(k2, 1n+j) == True{} : Bool},
                      LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, st3),
                      &k3:Nat -> {Nat.is_lt(k3, m) == True{} : Bool} &
                        LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k3, st3), p_fin,
                      hlt2 => ik2 => (k2, (%em : {Nat.is_lt(k2, _) == True{} : Bool}; hlt2, ik2))))),
          _ => _ => e => e, hrun)
        (v, (st.eval_ne0(s, Cg.Cg.r.cont(ar), hclt),
          (hz =>
            K.bool.ff(SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, sz, cap}, s),
              (%hcnz :
                {U32.is_zero(Bool.pick(U32, _, 1, 0)) == True{} : Bool}; hz)),
           _ =>
            Lg.tot.seq.go(R.Funcs(extra), True{}, Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)),
              Cr.Cir.Stmt.seq{body, Mc.M.nop()}, s, bcap,
              t => &k2:Nat -> {Nat.is_lt(k2, m) == True{} : Bool} &
                LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, t), Lg.No,
              st.exec.set(x, SS.Bound.fin{n0, sz, cap}, R.Funcs(extra), Cg.Cg.r.st(ar), Mc.M.c(0), s, 0,
                sz0 => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{body, Mc.M.nop()}, sz0, bcap,
                  t => &k2:Nat -> {Nat.is_lt(k2, m) == True{} : Bool} &
                    LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, t), Lg.No),
                {==}, hst_s,
                Lg.tot.seq.go(R.Funcs(extra), True{}, body, Mc.M.nop(), s_z, bcap,
                  t => &k2:Nat -> {Nat.is_lt(k2, m) == True{} : Bool} &
                    LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, t), Lg.No,
                  Lg.tot.wk.go(R.Funcs(extra), True{}, body, s_z, bcap, bcap,
                    t => &k2:Nat -> {Nat.is_lt(k2, m) == True{} : Bool} &
                      LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, t),
                    t => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.nop(), t, bcap,
                      t2 => &k2:Nat -> {Nat.is_lt(k2, m) == True{} : Bool} &
                        LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k2, t2), Lg.No),
                    Lg.No, Lg.No, st.nat_le_refl(bcap), t => q => (0n, q), _ => _ => e => e, hrun2))))))))

# n copies of a proof (one for each loop iteration)
def st.Copies(-A: Type, n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      A & st.Copies(A, p)

def st.copies_one(-A: Type, c: st.Copies(A, 1n)) -> A:
  match c:
    case Tuple{a, Unit{}}:
      a

# while(cont != 0) { st = 0; body } under Bound.any: induction on the fuel, one body proof per iteration
def st.wrap_while_any_go(
  +fuel: Nat,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +body: Cr.Cir.Stmt,
  +hnregs: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +s: Cr.Cir.State,
  inv: LoopInv(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, SS.Bound.any{}, s),
  hboks: st.Copies(BodyOk(x, meta, extra, nregs, sk, ar, qm, True{}, body), fuel),
  +hroom: {Nat.is_le(Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, Nil{}), ar), List.length(&2, Hp.Rt, rs_caller)), nregs), Nat.add(64n, Cg.Cg.r.first(ar))) == True{} : Bool},
  +hvmf: {VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hem: {List.is_empty(&2, Hp.Rt, rs_caller) == True{} : Bool}
) -> SS.Safe.ok(Cr.Cir.exec.go(fuel, R.Funcs(extra), True{}, Cr.Cir.Stmt.while{Mc.M.ne(Mc.M.g(Cg.Cg.r.cont(ar)), Mc.M.c(0)), Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)), body])}, s),
       st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, st3)):
  match fuel hboks:
    case 0n _:
      Unit{}
    case 1n+fp Tuple{hbok, rest}:
      st.safe_while_step(fp, R.Funcs(extra), Mc.M.ne(Mc.M.g(Cg.Cg.r.cont(ar)), Mc.M.c(0)), Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)), body]),
        s3 => LoopInv(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, SS.Bound.any{}, s3),
        st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, st3), s,
        st.wrap_while_step_any(x, meta, extra, nregs, sk, ar, qm, body, hnregs, hbok, st, p_args, rs_caller, sp, fs, s, inv, hroom, hvmf, hem),
        t => it => st.wrap_while_any_go(fp, x, meta, extra, nregs, sk, ar, qm, body, hnregs, st, p_args, rs_caller, sp, fs, t, it, rest, hroom, hvmf, hem))

# the same under Bound.fin: strong induction on the measure k <= lp, one body proof per iteration
def st.wrap_while_fin_go(
  +lp: Nat,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +body: Cr.Cir.Stmt,
  +hnregs: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +n0: Nat, +sz: Nat, +cap: Nat,
  tb0: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.Bound.fin{n0, sz, cap}),
  +hfr: {Nat.is_le(Nat.add(Nat.mul(2n, Nat.add(6144n, SS.CgNeed(Hp.Cx.ds(x)))), Nat.mul(3n, Nat.add(Nat.add(SS.RtsSize(rs_caller), SS.FrsSize(fs)), sz))), Nat.mul(2n, cap)) == True{} : Bool},
  +k: Nat, +s: Cr.Cir.State,
  +hle: {Nat.is_le(k, lp) == True{} : Bool},
  inv: LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, k, s),
  hboks: st.Copies(BodyOk(x, meta, extra, nregs, sk, ar, qm, True{}, body), 1n+lp),
  +hroom: {Nat.is_le(Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, Nil{}), ar), List.length(&2, Hp.Rt, rs_caller)), nregs), Nat.add(64n, Cg.Cg.r.first(ar))) == True{} : Bool},
  +hvmf: {VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hem: {List.is_empty(&2, Hp.Rt, rs_caller) == True{} : Bool}
) -> Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.while{Mc.M.ne(Mc.M.g(Cg.Cg.r.cont(ar)), Mc.M.c(0)), Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)), body])}, s, I.Cells.bytes(Hp.Cx.fi(x), cap),
       st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, sz, cap}, st3), Lg.No):
  match lp hboks:
    case 0n Tuple{hbok, _}:
      st.tot_while_step0(k, R.Funcs(extra), Mc.M.ne(Mc.M.g(Cg.Cg.r.cont(ar)), Mc.M.c(0)), Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)), body]), I.Cells.bytes(Hp.Cx.fi(x), cap),
        m => s3 => LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, m, s3),
        st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, sz, cap}, st3), s, hle,
        st.wrap_while_step_fin(x, meta, extra, nregs, sk, ar, qm, body, hnregs, hbok, st, p_args, rs_caller, sp, fs,
          n0, sz, cap, tb0, hfr, k, s, inv, hroom, hvmf, hem))
    case 1n+lq Tuple{hbok, rest}:
      st.pair_elim(SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.Bound.fin{n0, sz, cap}), SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.Bound.fin{n0, sz, cap}),
        Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.while{Mc.M.ne(Mc.M.g(Cg.Cg.r.cont(ar)), Mc.M.c(0)), Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)), body])}, s, I.Cells.bytes(Hp.Cx.fi(x), cap),
          st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, sz, cap}, st3), Lg.No),
        st.tb_fin_dup(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), n0, sz, cap, tb0), tba => tbb =>
          st.tot_while_step_s(lq, k, R.Funcs(extra), Mc.M.ne(Mc.M.g(Cg.Cg.r.cont(ar)), Mc.M.c(0)), Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)), body]), I.Cells.bytes(Hp.Cx.fi(x), cap),
            m => s3 => LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, m, s3),
            st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, sz, cap}, st3), s, hle,
            st.wrap_while_step_fin(x, meta, extra, nregs, sk, ar, qm, body, hnregs, hbok, st, p_args, rs_caller, sp, fs,
              n0, sz, cap, tba, hfr, k, s, inv, hroom, hvmf, hem),
            k2 => t => hle2 => inv2 =>
              st.wrap_while_fin_go(lq, x, meta, extra, nregs, sk, ar, qm, body, hnregs, st, p_args, rs_caller, sp, fs,
                n0, sz, cap, tbb, hfr, k2, t, hle2, inv2, rest, hroom, hvmf, hem)))

def st.wrap_body_while(
  bd: SS.Bound, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +body: Cr.Cir.Stmt,
  +hnregs: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  hboks: @+n:Nat -> st.Copies(BodyOk(x, meta, extra, nregs, sk, ar, qm, True{}, body), n),
  +st: Cr.Cir.State, +L: List<&2, U32>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool},
  +hn2: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(Lg.St.set(Lg.St.set(st, Cg.Cg.r.cont(ar), 1), Cg.Cg.r.loop(ar), 0))) == True{} : Bool},
  +epr2: {SS.ParamRts(Lg.St.set(Lg.St.set(st, Cg.Cg.r.cont(ar), 1), Cg.Cg.r.loop(ar), 0), p_args) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>},
  +hh2: {SS.CgH(x, meta, nregs, Lg.St.set(Lg.St.set(st, Cg.Cg.r.cont(ar), 1), Cg.Cg.r.loop(ar), 0), L,
    List.append(&2, Hp.Rt, SS.ParamRts(Lg.St.set(Lg.St.set(st, Cg.Cg.r.cont(ar), 1), Cg.Cg.r.loop(ar), 0), p_args), rs_caller), sp, fs, []) == True{} : Bool},
  +hcnt2_nz: {U32.is_ne(Lg.St.reg(Lg.St.set(Lg.St.set(st, Cg.Cg.r.cont(ar), 1), Cg.Cg.r.loop(ar), 0), Cg.Cg.r.cont(ar)), 0) == True{} : Bool},
  +hlp2_z: {U32.is_zero(Lg.St.reg(Lg.St.set(Lg.St.set(st, Cg.Cg.r.cont(ar), 1), Cg.Cg.r.loop(ar), 0), Cg.Cg.r.loop(ar))) == True{} : Bool},
  +hfa_init: {SS.SameFixed(st, Lg.St.set(Lg.St.set(st, Cg.Cg.r.cont(ar), 1), Cg.Cg.r.loop(ar), 0)) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(Lg.St.set(Lg.St.set(st, Cg.Cg.r.cont(ar), 1), Cg.Cg.r.loop(ar), 0))) == True{} : Bool},
  tb0: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +hroom: {Nat.is_le(Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, Nil{}), ar), List.length(&2, Hp.Rt, rs_caller)), nregs), Nat.add(64n, Cg.Cg.r.first(ar))) == True{} : Bool},
  +hvmf: {VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra),
       Cr.Cir.Stmt.while{Mc.M.ne(Mc.M.g(Cg.Cg.r.cont(ar)), Mc.M.c(0)), Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)), body])},
       Lg.St.set(Lg.St.set(st, Cg.Cg.r.cont(ar), 1), Cg.Cg.r.loop(ar), 0),
       st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st3)):
  match bd:
    case SS.Bound.any{}:
      +s2 = Lg.St.set(Lg.St.set(st, Cg.Cg.r.cont(ar), 1), Cg.Cg.r.loop(ar), 0)
      +wcond = Mc.M.ne(Mc.M.g(Cg.Cg.r.cont(ar)), Mc.M.c(0))
      +wbody = Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)), body])
      inv0 : LoopInv(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, SS.Bound.any{}, SS.Bound.any{}, s2) =
        (hn2, Inr{(hcnt2_nz, (L, (p_args, (
          K.bool.and_i(SS.SameFixed(st, s2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.CgH(x, meta, nregs, s2, L, List.append(&2, Hp.Rt, SS.ParamRts(s2, p_args), rs_caller), sp, fs, []) && SS.MemOk(x, st, s2, L, SS.Bound.any{}), SS.Kept(st, s2, rs_caller), K.bool.and_i(SS.SameFixed(st, s2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) &&
            SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) &&
            SS.CgH(x, meta, nregs, s2, L, List.append(&2, Hp.Rt, SS.ParamRts(s2, p_args), rs_caller), sp, fs, []),
            SS.MemOk(x, st, s2, L, SS.Bound.any{}),
            K.bool.and_i(SS.SameFixed(st, s2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) &&
              SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args),
              SS.CgH(x, meta, nregs, s2, L, List.append(&2, Hp.Rt, SS.ParamRts(s2, p_args), rs_caller), sp, fs, []),
              K.bool.and_i(SS.SameFixed(st, s2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)),
                SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), hfa_init, hpar), hh2),
            st.stat_set2_refl(st, Cg.Cg.r.cont(ar), 1, Cg.Cg.r.loop(ar), 0)), st.kept_set_r(st, Lg.St.set(st, Cg.Cg.r.cont(ar), 1), Cg.Cg.r.loop(ar), 0, rs_caller, st.kept_set_r(st, st, Cg.Cg.r.cont(ar), 1, rs_caller, SE.se.kept.refl(st, rs_caller)))),
          (st.loop_ok_z(Lg.St.reg(s2, Cg.Cg.r.loop(ar)), p_args, hlp2_z),
          (Unit{}, Inl{(hlp2_z, ({==}, epr2))}))))))})
      fuel =>
        st.wrap_while_any_go(fuel, x, meta, extra, nregs, sk, ar, qm, body, hnregs, st, p_args, rs_caller, sp, fs, s2, inv0, hboks(fuel), hroom, hvmf, hfr)
    case SS.Bound.fin{+n0, +sz, +cap}:
      st.pair_elim(SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.Bound.fin{n0, sz, cap}), SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.Bound.fin{n0, sz, cap}),
        SS.Exec(x, SS.Bound.fin{n0, sz, cap}, R.Funcs(extra), Cr.Cir.Stmt.while{Mc.M.ne(Mc.M.g(Cg.Cg.r.cont(ar)), Mc.M.c(0)), Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)), body])}, Lg.St.set(Lg.St.set(st, Cg.Cg.r.cont(ar), 1), Cg.Cg.r.loop(ar), 0),
          st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, sz, cap}, st3)),
        st.tb_fin_dup(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), n0, sz, cap, tb0), tba => tbb =>
          +s2 = Lg.St.set(Lg.St.set(st, Cg.Cg.r.cont(ar), 1), Cg.Cg.r.loop(ar), 0)
          +wcond = Mc.M.ne(Mc.M.g(Cg.Cg.r.cont(ar)), Mc.M.c(0))
          +wbody = Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)), body])
          +bcap = I.Cells.bytes(Hp.Cx.fi(x), cap)
          inv0 : LoopInvF(x, meta, nregs, sk, ar, qm, st, p_args, rs_caller, sp, fs, n0, sz, cap, 1n+n0, s2) =
            (hn2, Inr{(hcnt2_nz, (st.nat_le_0(n0), (L, (p_args, (
              K.bool.and_i(SS.SameFixed(st, s2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.CgH(x, meta, nregs, s2, L, List.append(&2, Hp.Rt, SS.ParamRts(s2, p_args), rs_caller), sp, fs, []), SS.Kept(st, s2, rs_caller), K.bool.and_i(SS.SameFixed(st, s2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) &&
                SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args),
                SS.CgH(x, meta, nregs, s2, L, List.append(&2, Hp.Rt, SS.ParamRts(s2, p_args), rs_caller), sp, fs, []),
                K.bool.and_i(SS.SameFixed(st, s2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)),
                  SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), hfa_init, hpar), hh2), st.kept_set_r(st, Lg.St.set(st, Cg.Cg.r.cont(ar), 1), Cg.Cg.r.loop(ar), 0, rs_caller, st.kept_set_r(st, st, Cg.Cg.r.cont(ar), 1, rs_caller, SE.se.kept.refl(st, rs_caller)))),
              (st.loop_ok_z(Lg.St.reg(s2, Cg.Cg.r.loop(ar)), p_args, hlp2_z),
              (%Equal.sym(Nat, Nat.sub(n0, 0n), n0, st.nat_sub_zero(n0)) :
                  SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), SS.Bound.fin{_, sz, cap})
                tba, Inl{(hlp2_z, ({==}, (epr2, s3 => L3 => hm =>
                st.memok_set2_id(x, st, Cg.Cg.r.cont(ar), 1, Cg.Cg.r.loop(ar), 0, s3, L3, SS.Bound.fin{n0, sz, cap}, hm))))})))))))})
          +hfrd : {List.is_empty(&2, Hp.Rt, rs_caller) && Nat.is_le(Nat.add(Nat.mul(2n, Nat.add(6144n, SS.CgNeed(Hp.Cx.ds(x)))), Nat.mul(3n, Nat.add(Nat.add(SS.RtsSize(rs_caller), SS.FrsSize(fs)), sz))), Nat.mul(2n, cap)) == True{} : Bool} = hfr
          +hfr2 = K.bool.and_r(List.is_empty(&2, Hp.Rt, rs_caller), Nat.is_le(Nat.add(Nat.mul(2n, Nat.add(6144n, SS.CgNeed(Hp.Cx.ds(x)))), Nat.mul(3n, Nat.add(Nat.add(SS.RtsSize(rs_caller), SS.FrsSize(fs)), sz))), Nat.mul(2n, cap)), hfrd)
          +hem = K.bool.and_l(List.is_empty(&2, Hp.Rt, rs_caller), Nat.is_le(Nat.add(Nat.mul(2n, Nat.add(6144n, SS.CgNeed(Hp.Cx.ds(x)))), Nat.mul(3n, Nat.add(Nat.add(SS.RtsSize(rs_caller), SS.FrsSize(fs)), sz))), Nat.mul(2n, cap)), hfrd)
          st.wrap_while_fin_go(1n+n0, x, meta, extra, nregs, sk, ar, qm, body, hnregs, st, p_args, rs_caller, sp, fs,
            n0, sz, cap, tbb, hfr2, 1n+n0, s2, st.nat_le_refl(1n+n0), inv0, hboks(2n+n0), hroom, hvmf, hem))

def st.wrap_body_loop(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +body: Cr.Cir.Stmt,
  +hnregs: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  hboks: @+n:Nat -> st.Copies(BodyOk(x, meta, extra, nregs, sk, ar, qm, True{}, body), n),
  +st: Cr.Cir.State, +L: List<&2, U32>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) == True{} : Bool},
  tb0: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +hroom: {Nat.is_le(Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, Nil{}), ar), List.length(&2, Hp.Rt, rs_caller)), nregs), Nat.add(64n, Cg.Cg.r.first(ar))) == True{} : Bool},
  +hvmf: {VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.wrap_body(ar, True{}, body), st,
       st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st3)):
  +hn0 = st.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st), hnregs,
    st.cgh_nregs(x, meta, nregs, st, L, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, [], hh0))
  +hlen_p = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar,
    K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, qm, 0n), hpar))
  +hcnt_lt : {Nat.is_lt(Cg.Cg.r.cont(ar), Lg.St.nregs(st)) == True{} : Bool} =
    st.nat_lt_le(2n+ar, 7n+ar, Lg.St.nregs(st), st.nat_le_add_l(4n, 3n+ar), hn0)
  +hlp_lt : {Nat.is_lt(Cg.Cg.r.loop(ar), Lg.St.nregs(st)) == True{} : Bool} =
    st.nat_lt_le(3n+ar, 7n+ar, Lg.St.nregs(st), st.nat_le_add_l(3n, 4n+ar), hn0)
  +s1 = Lg.St.set(st, Cg.Cg.r.cont(ar), 1)
  +s2 = Lg.St.set(s1, Cg.Cg.r.loop(ar), 0)
  +hn1 : {Lg.St.nregs(s1) == Lg.St.nregs(st) : Nat} = st.st_set_nregs(st, Cg.Cg.r.cont(ar), 1)
  +hn2_eq : {Lg.St.nregs(s2) == Lg.St.nregs(st) : Nat} =
    Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Lg.St.nregs(st),
      st.st_set_nregs(s1, Cg.Cg.r.loop(ar), 0), hn1)
  +hlp_lt1 : {Nat.is_lt(Cg.Cg.r.loop(ar), Lg.St.nregs(s1)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), hn1) : {Nat.is_lt(Cg.Cg.r.loop(ar), _) == True{} : Bool}
    hlp_lt
  +hn2 : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s2)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s2), Lg.St.nregs(st), hn2_eq) : {Nat.is_le(Cg.Cg.r.first(ar), _) == True{} : Bool}
    hn0
  +epr1 : {SS.ParamRts(s1, p_args) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>} =
    st.param_rts_with_set(st, Cg.Cg.r.cont(ar), 1, p_args, 0n,
      %Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, hlen_p) : {Nat.is_le(_, 2n+ar) == True{} : Bool}; st.nat_le_add_l(2n, ar))
  +epr2 : {SS.ParamRts(s2, p_args) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>} =
    Equal.trans(List<&2, Hp.Rt>, SS.ParamRts(s2, p_args), SS.ParamRts(s1, p_args), SS.ParamRts(st, p_args),
      st.param_rts_with_set(s1, Cg.Cg.r.loop(ar), 0, p_args, 0n,
        %Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, hlen_p) : {Nat.is_le(_, 3n+ar) == True{} : Bool}; st.nat_le_add_l(3n, ar)),
      epr1)
  +hh2 : {SS.CgH(x, meta, nregs, s2, L, List.append(&2, Hp.Rt, SS.ParamRts(s2, p_args), rs_caller), sp, fs, []) == True{} : Bool} =
    %Equal.sym(List<&2, Hp.Rt>, SS.ParamRts(s2, p_args), SS.ParamRts(st, p_args), epr2) :
      {SS.CgH(x, meta, nregs, s2, L, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) == True{} : Bool}
    st.cgh_set(x, meta, nregs, s1, Cg.Cg.r.loop(ar), 0, L, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, [],
      st.cgh_set(x, meta, nregs, st, Cg.Cg.r.cont(ar), 1, L, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, [], hh0))
  +hne_cl : {Nat.is_eq(Cg.Cg.r.loop(ar), Cg.Cg.r.cont(ar)) == False{} : Bool} = st.nat_eq_3_2(ar)
  +hcnt2 : {Lg.St.reg(s2, Cg.Cg.r.cont(ar)) == 1 : U32} =
    Equal.trans(U32, Lg.St.reg(s2, Cg.Cg.r.cont(ar)), Lg.St.reg(s1, Cg.Cg.r.cont(ar)), 1,
      st.st_set_reg_miss(s1, Cg.Cg.r.loop(ar), Cg.Cg.r.cont(ar), 0, hne_cl),
      st.st_set_reg_hit(st, Cg.Cg.r.cont(ar), 1, hcnt_lt))
  +hlp2 : {Lg.St.reg(s2, Cg.Cg.r.loop(ar)) == 0 : U32} = st.st_set_reg_hit(s1, Cg.Cg.r.loop(ar), 0, hlp_lt1)
  +hcnt2_nz : {U32.is_ne(Lg.St.reg(s2, Cg.Cg.r.cont(ar)), 0) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(s2, Cg.Cg.r.cont(ar)), 1, hcnt2) : {U32.is_ne(_, 0) == True{} : Bool}; {==}
  +hlp2_z : {U32.is_zero(Lg.St.reg(s2, Cg.Cg.r.loop(ar))) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(s2, Cg.Cg.r.loop(ar)), 0, hlp2) : {U32.is_zero(_) == True{} : Bool}; {==}
  +hfa_init = st.hfa_init_set2(x, st, Cg.Cg.r.cont(ar), 1, Cg.Cg.r.loop(ar), 0)
  +wcond = Mc.M.ne(Mc.M.g(Cg.Cg.r.cont(ar)), Mc.M.c(0))
  +wbody = Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(0)), body])
  hwhile = st.wrap_body_while(bd, x, meta, extra, nregs, sk, ar, qm, body, hnregs, hboks, st, L, p_args,
    rs_caller, sp, fs, hpar, hn2, epr2, hh2, hcnt2_nz, hlp2_z, hfa_init, tb0, hfr, hroom, hvmf)
  st.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(1)),
    Cr.Cir.Stmt.seq{Mc.M.set(Cg.Cg.r.loop(ar), Mc.M.c(0)), Cr.Cir.Stmt.seq{Cr.Cir.Stmt.while{wcond, wbody}, Mc.M.nop()}}, st,
    st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st3),
    st.exec.set(x, bd, R.Funcs(extra), Cg.Cg.r.cont(ar), Mc.M.c(1), st, 1,
      s => SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.set(Cg.Cg.r.loop(ar), Mc.M.c(0)),
        Cr.Cir.Stmt.seq{Cr.Cir.Stmt.while{wcond, wbody}, Mc.M.nop()}}, s,
        st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st3)),
      {==}, hcnt_lt,
      st.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(Cg.Cg.r.loop(ar), Mc.M.c(0)),
        Cr.Cir.Stmt.seq{Cr.Cir.Stmt.while{wcond, wbody}, Mc.M.nop()}, s1,
        st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st3),
        st.exec.set(x, bd, R.Funcs(extra), Cg.Cg.r.loop(ar), Mc.M.c(0), s1, 0,
          s => SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.seq{Cr.Cir.Stmt.while{wcond, wbody}, Mc.M.nop()}, s,
            st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st3)),
          {==}, hlp_lt1,
          st.exec.seq(x, bd, R.Funcs(extra), Cr.Cir.Stmt.while{wcond, wbody}, Mc.M.nop(), s2,
            st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st3),
            st.exec.wk(x, bd, R.Funcs(extra), Cr.Cir.Stmt.while{wcond, wbody}, s2,
              st3 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st3),
              st3 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), st3,
                st4 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st4)),
              st3 => q => st.exec.nop(x, bd, R.Funcs(extra), st3,
                st4 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st4), q),
              hwhile))))))

def st.wrap_body_ok(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, ul: Bool, +body: Cr.Cir.Stmt,
  +hnregs: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hn64: {Nat.is_le(nregs, 64n) == True{} : Bool},
  hboks: @+n:Nat -> st.Copies(BodyOk(x, meta, extra, nregs, sk, ar, qm, ul, body), n)
) -> SS.FuncOk(x, meta, extra,
       Cr.Cir.Func{ar, nregs, Cg.Cg.wrap_body(ar, ul, body), [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]},
       sk, ar, qm):
  match ul:
    case False{}:
      +hhead : {Nat.is_eq(ar, ar) && Nat.is_le(Cg.Cg.r.first(ar), nregs) && Nat.is_eq(2n, 2n) && True{} == True{} : Bool} =
        K.bool.and_i(Nat.is_eq(ar, ar) && Nat.is_le(Cg.Cg.r.first(ar), nregs) && True{}, True{},
          K.bool.and_i(Nat.is_eq(ar, ar) && Nat.is_le(Cg.Cg.r.first(ar), nregs), True{},
            K.bool.and_i(Nat.is_eq(ar, ar), Nat.is_le(Cg.Cg.r.first(ar), nregs), K.nat.is_eq_refl(ar), hnregs), {==}), {==})
      (hhead, ({==}, ({==},
        st => L => p_args => rs_caller => sp => fs => bd => hpar => hh0 => tb0 => hfr0 => hvmf =>
          SS.FRoom.dup(x, rs_caller, fs, bd, hfr0,
            SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.wrap_body(ar, False{}, body), st,
              st2 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st2)),
            hfr => hfr2 =>
          st.wrap_body_noloop(x, meta, extra, nregs, sk, ar, qm, body, hnregs,
            st.copies_one(BodyOk(x, meta, extra, nregs, sk, ar, qm, False{}, body), hboks(1n)), st, L, p_args, rs_caller, sp, fs, bd, hpar, hh0, tb0, hfr,
            st.funcok_room(x, nregs, ar, rs_caller, fs, bd, hfr2, hn64), hvmf)))))
    case True{}:
      +hhead : {Nat.is_eq(ar, ar) && Nat.is_le(Cg.Cg.r.first(ar), nregs) && Nat.is_eq(2n, 2n) && True{} == True{} : Bool} =
        K.bool.and_i(Nat.is_eq(ar, ar) && Nat.is_le(Cg.Cg.r.first(ar), nregs) && True{}, True{},
          K.bool.and_i(Nat.is_eq(ar, ar) && Nat.is_le(Cg.Cg.r.first(ar), nregs), True{},
            K.bool.and_i(Nat.is_eq(ar, ar), Nat.is_le(Cg.Cg.r.first(ar), nregs), K.nat.is_eq_refl(ar), hnregs), {==}), {==})
      (hhead, ({==}, ({==},
        st => L => p_args => rs_caller => sp => fs => bd => hpar => hh0 => tb0 => hfr0 => hvmf =>
          SS.FRoom.dup(x, rs_caller, fs, bd, hfr0,
            SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.wrap_body(ar, True{}, body), st,
              st2 => SS.FuncPost(x, meta, nregs, sk, ar, st, p_args, rs_caller, sp, fs, bd, st2)),
            hfr => hfr2 =>
          st.wrap_body_loop(x, meta, extra, nregs, sk, ar, qm, body, hnregs, hboks, st, L, p_args, rs_caller, sp, fs, bd, hpar, hh0, tb0, hfr,
            st.funcok_room(x, nregs, ar, rs_caller, fs, bd, hfr2, hn64), hvmf)))))

# =============================================================================
# Section 4: Cg.make_dispatch -> SS.DispatchSpec & SS.DispatchOk
# =============================================================================

# Every compiled entry in fs has valid arity 1..4 and matches its cg entry
def DispatchMapOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +cg: Mc.Img.Trie, +fs: List<&2, Cg.Cg.Compiled>
) -> Type:
  @+k:List<&2, Word(8n)> -> @+cid:U32 -> @+ar:Nat -> @+qm:U32 ->
  {U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(cg, k))) &&
    Nat.is_eq(ar, Cg.Cg.info.arity(Mc.Img.trie.find(cg, k))) &&
    U32.is_eq(qm, Cg.Cg.info.qmask(Mc.Img.trie.find(cg, k))) == True{} : Bool} ->
  &fn:Cr.Cir.Func ->
    {Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) == True{} : Bool} &
    {List.get(&2, Cg.Cg.Compiled, fs, U32.to_nat(U32.sub(cid, 1))) == Some{Cg.Cg.Compiled{fn, ar}} : Maybe<&2, Cg.Cg.Compiled>} &
    {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) == Some{fn} : Maybe<&2, Cr.Cir.Func>} &
    {U32.to_nat(U32.add(7, cid)) == 8n+U32.to_nat(U32.sub(cid, 1)) : Nat} &
    SS.FuncOk(x, meta, extra, fn, k, ar, qm)

def st.word_adc_sub_id(n: Nat, w: Word(n)) -> {Word.adc(n, w, N.ones(n, 0n), True{}, True{}) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, +t}:
      %st.word_adc_sub_id(p, t) : {WCon{False{}, Word.adc(p, t, N.ones(p, 0n), True{}, True{})} == WCon{False{}, _} : Word(1n+p)}
      {==}
    case 1n+p WCon{True{}, +t}:
      %st.word_adc_sub_id(p, t) : {WCon{True{}, Word.adc(p, t, N.ones(p, 0n), True{}, True{})} == WCon{True{}, _} : Word(1n+p)}
      {==}

def st.word_sub_bit0(n: Nat, w: Word(1n+n)) ->
  {Word.adc(1n+n, w, N.bit(1n+n, 0n), True{}, True{}) == Word.adc(1n+n, w, N.ones(1n+n, 0n), True{}, False{}) : Word(1n+n)}:
  match w:
    case WCon{False{}, +t}:
      {==}
    case WCon{True{}, +t}:
      {==}

def st.pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def st.nat_double_succ_inv(a: Nat, +k: Nat, +e: {Nat.double(a) == 1n+k : Nat}) ->
  &q:Nat -> {a == 1n+q : Nat} & {k == 1n+Nat.double(q) : Nat}:
  match a:
    case 0n:
      K.bool.ff(&q:Nat -> {0n == 1n+q : Nat} & {k == 1n+Nat.double(q) : Nat},
        Equal.cong(Nat, Bool, st.nat_is_pos, 0n, 1n+k, e))
    case 1n+q:
      +ek : {1n+Nat.double(q) == k : Nat} =
        Equal.cong(Nat, Nat, z => st.pred(z), 1n+(1n+Nat.double(q)), 1n+k, e)
      (q, ({==}, Equal.sym(Nat, 1n+Nat.double(q), k, ek)))

def st.word_dec_step(+p: Nat, +t: Word(p), +k: Nat,
  inv: &q:Nat -> {Word.to_nat(p, t) == 1n+q : Nat} & {k == 1n+Nat.double(q) : Nat},
  rec: @+q:Nat -> {Word.to_nat(p, t) == 1n+q : Nat} -> {Word.to_nat(p, Word.adc(p, t, N.ones(p, 0n), True{}, False{})) == q : Nat}) ->
  {1n+Nat.double(Word.to_nat(p, Word.adc(p, t, N.ones(p, 0n), True{}, False{}))) == k : Nat}:
  match inv:
    case Tuple{+q, Tuple{+et, +ek}}:
      +ih = rec(q, et)
      Equal.trans(Nat, 1n+Nat.double(Word.to_nat(p, Word.adc(p, t, N.ones(p, 0n), True{}, False{}))), 1n+Nat.double(q), k,
        Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(p, Word.adc(p, t, N.ones(p, 0n), True{}, False{})), q, ih),
        Equal.sym(Nat, k, 1n+Nat.double(q), ek))

def st.word_dec_to_nat(+n: Nat, w: Word(n), +k: Nat, +e: {Word.to_nat(n, w) == 1n+k : Nat}) ->
  {Word.to_nat(n, Word.adc(n, w, N.ones(n, 0n), True{}, False{})) == k : Nat}:
  match n w:
    case 0n WNil{}:
      K.bool.ff({0n == k : Nat},
        Equal.cong(Nat, Bool, st.nat_is_pos, 0n, 1n+k, e))
    case 1n+p WCon{True{}, +t}:
      +ek : {Nat.double(Word.to_nat(p, t)) == k : Nat} =
        Equal.cong(Nat, Nat, z => st.pred(z), 1n+Nat.double(Word.to_nat(p, t)), 1n+k, e)
      %Equal.sym(Word(p), Word.adc(p, t, N.ones(p, 0n), True{}, True{}), t, st.word_adc_sub_id(p, t)) :
        {Nat.double(Word.to_nat(p, _)) == k : Nat}
      ek
    case 1n+p WCon{False{}, +t}:
      st.word_dec_step(p, t, k, st.nat_double_succ_inv(Word.to_nat(p, t), k, e),
        q => et => st.word_dec_to_nat(p, t, q, et))

def st.u32_sub1_to_nat(v: U32, +k: Nat, +e: {U32.to_nat(v) == 1n+k : Nat}) ->
  {U32.to_nat(U32.sub(v, 1)) == k : Nat}:
  match v:
    case U32{+w}:
      %Equal.sym(Word(32n), Word.adc(32n, w, N.bit(32n, 0n), True{}, True{}),
        Word.adc(32n, w, N.ones(32n, 0n), True{}, False{}), st.word_sub_bit0(31n, w)) :
        {Word.to_nat(32n, _) == k : Nat}
      st.word_dec_to_nat(32n, w, k, e)

def st.le_1_0_absurd(h: N.Le(1n, 0n)) -> Empty:
  h

def st.u32_rel_zero_ok(c: Cmp, +v: U32, r: N.Rel(c, U32.to_nat(v), 0n),
  +e: {U32.to_nat(v) == 0n : Nat}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, %e : N.Le(1n+_, 0n); r)
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, %e : N.Le(1n, _); r)

def st.u32_to_nat_zero_ok(+v: U32, +e: {U32.to_nat(v) == 0n : Nat}) -> {U32.is_zero(v) == True{} : Bool}:
  st.u32_rel_zero_ok(U32.cmp(v, 0), v, N.U32.rel(v, 0), e)

def st.u32_to_nat_succ_nz(+v: U32, +k: Nat, +e: {U32.to_nat(v) == 1n+k : Nat}) -> {U32.is_zero(v) == False{} : Bool}:
  K.bool.case(U32.is_zero(v), {U32.is_zero(v) == False{} : Bool},
    +hz =>
      +ev0 = K.u32.is_zero_t(v, hz)
      +e0 : {0n == 1n+k : Nat} = (%ev0 : {U32.to_nat(_) == 1n+k : Nat}; e)
      K.bool.ff({U32.is_zero(v) == False{} : Bool},
        Equal.cong(Nat, Bool, st.nat_is_pos, 0n, 1n+k, e0)),
    +hnz => hnz)

def st.br_table_target_hit(n: Nat, +v: U32, +acc: Nat, +idx: Nat,
  +hv: {U32.to_nat(v) == idx : Nat}, +hlt: {Nat.is_lt(idx, n) == True{} : Bool}) ->
  {Cr.Cir.br_table.target(n, v, acc) == Nat.add(idx, acc) : Nat}:
  match n idx:
    case 0n 0n:
      K.bool.ff({acc == Nat.add(0n, acc) : Nat}, hlt)
    case 0n 1n+ip:
      K.bool.ff({acc == Nat.add(1n+ip, acc) : Nat}, hlt)
    case 1n+p 0n:
      +ez = st.u32_to_nat_zero_ok(v, hv)
      %Equal.sym(Bool, U32.is_zero(v), True{}, ez) :
        {Bool.pick(Nat, _, acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)) == acc : Nat}
      {==}
    case 1n+p 1n+ip:
      +hnz = st.u32_to_nat_succ_nz(v, ip, hv)
      %Equal.sym(Bool, U32.is_zero(v), False{}, hnz) :
        {Bool.pick(Nat, _, acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)) == 1n+Nat.add(ip, acc) : Nat}
      Equal.trans(Nat, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc), Nat.add(ip, 1n+acc), 1n+Nat.add(ip, acc),
        st.br_table_target_hit(p, U32.sub(v, 1), 1n+acc, ip, st.u32_sub1_to_nat(v, ip, hv), hlt),
        N.add_succ_r(ip, acc))

def st.d_double(n: Nat, +x: Nat) -> {N.D(n, Nat.double(x)) == Nat.double(N.D(n, x)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => Nat.double(z), N.D(p, Nat.double(x)), Nat.double(N.D(p, x)), st.d_double(p, x))

def st.nat_lt_double_l(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.bool.ff({False{} == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      K.bool.ff({False{} == True{} : Bool}, h)
    case 1n+ap 1n+bp:
      st.nat_lt_double_l(ap, bp, h)

def st.nat_lt_double_s(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(1n+Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.bool.ff({False{} == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      K.bool.ff({False{} == True{} : Bool}, h)
    case 1n+ap 1n+bp:
      st.nat_lt_double_s(ap, bp, h)

def st.nat_lt_double_inv(a: Nat, b: Nat, +h: {Nat.is_lt(Nat.double(a), Nat.double(b)) == True{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      h
    case 1n+ap 1n+bp:
      st.nat_lt_double_inv(ap, bp, h)

def st.word_to_nat_lt(+n: Nat, w: Word(n)) -> {Nat.is_lt(Word.to_nat(n, w), N.D(n, 1n)) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, +t}:
      st.nat_lt_double_l(Word.to_nat(p, t), N.D(p, 1n), st.word_to_nat_lt(p, t))
    case 1n+p WCon{True{}, +t}:
      st.nat_lt_double_s(Word.to_nat(p, t), N.D(p, 1n), st.word_to_nat_lt(p, t))

def st.word_inc_exact(+n: Nat, w: Word(n), +h: {Nat.is_lt(1n+Word.to_nat(n, w), N.D(n, 1n)) == True{} : Bool}) ->
  {Word.to_nat(n, Word.inc(n, w)) == 1n+Word.to_nat(n, w) : Nat}:
  match n w:
    case 0n WNil{}:
      K.bool.ff({0n == 1n : Nat}, h)
    case 1n+p WCon{False{}, +t}:
      {==}
    case 1n+p WCon{True{}, +t}:
      +h2 : {Nat.is_lt(Nat.double(1n+Word.to_nat(p, t)), Nat.double(N.D(p, 1n))) == True{} : Bool} =
        h
      +hp = st.nat_lt_double_inv(1n+Word.to_nat(p, t), N.D(p, 1n), h2)
      Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(p, Word.inc(p, t)), 1n+Word.to_nat(p, t),
        st.word_inc_exact(p, t, hp))

def st.u32_to_nat_lt(v: U32) -> {Nat.is_lt(U32.to_nat(v), N.D(32n, 1n)) == True{} : Bool}:
  match v:
    case U32{+w}:
      %Equal.sym(Nat, U32.to_nat(U32{w}), Word.to_nat(32n, w), N.u32_to_nat(w)) :
        {Nat.is_lt(_, N.D(32n, 1n)) == True{} : Bool}
      st.word_to_nat_lt(32n, w)

def st.u32_inc_exact(v: U32, +h: {Nat.is_lt(1n+U32.to_nat(v), N.D(32n, 1n)) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(v)) == 1n+U32.to_nat(v) : Nat}:
  match v:
    case U32{+w}:
      +h2 : {Nat.is_lt(1n+Word.to_nat(32n, w), N.D(32n, 1n)) == True{} : Bool} =
        (%N.u32_to_nat(w) : {Nat.is_lt(1n+_, N.D(32n, 1n)) == True{} : Bool}; h)
      %Equal.sym(Nat, U32.to_nat(U32{w}), Word.to_nat(32n, w), N.u32_to_nat(w)) :
        {U32.to_nat(U32{Word.inc(32n, w)}) == 1n+_ : Nat}
      %Equal.sym(Nat, U32.to_nat(U32{Word.inc(32n, w)}), Word.to_nat(32n, Word.inc(32n, w)), N.u32_to_nat(Word.inc(32n, w))) :
        {_ == 1n+Word.to_nat(32n, w) : Nat}
      st.word_inc_exact(32n, w, h2)

def st.list_get_lt(A: Data, xs: List<&2, A>, idx: Nat, +x: A,
  +h: {List.get(&2, A, xs, idx) == Some{x} : Maybe<&2, A>}) ->
  {Nat.is_lt(idx, List.length(&2, A, xs)) == True{} : Bool}:
  match xs idx:
    case Nil{} 0n:
      K.bool.ff({False{} == True{} : Bool},
        Equal.cong(Maybe<&2, A>, Bool, z => st.maybe_is_some(A, z), None{}, Some{x}, h))
    case Nil{} 1n+_:
      K.bool.ff({False{} == True{} : Bool},
        Equal.cong(Maybe<&2, A>, Bool, z => st.maybe_is_some(A, z), None{}, Some{x}, h))
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+ip:
      st.list_get_lt(A, rest, ip, x, h)

def st.dispatch_cases_len(cfs: List<&2, Cg.Cg.Compiled>, +base: U32) ->
  {List.length(&2, Cr.Cir.Stmt, Cg.Cg.dispatch_cases(cfs, base)) == List.length(&2, Cg.Cg.Compiled, cfs) : Nat}:
  match cfs:
    case Nil{}:
      {==}
    case Con{Cg.Cg.Compiled{_, _}, rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Stmt, Cg.Cg.dispatch_cases(rest, U32.inc(base))),
        List.length(&2, Cg.Cg.Compiled, rest), st.dispatch_cases_len(rest, U32.inc(base)))

def st.dispatch_cases_pick_step(
  +rest: List<&2, Cg.Cg.Compiled>, +ip: Nat, +base: U32, +other: Cr.Cir.Stmt, +ar: Nat,
  +eadd: {Nat.add(U32.to_nat(U32.inc(base)), ip) == Nat.add(U32.to_nat(base), 1n+ip) : Nat},
  rec: &fidx:U32 ->
         {U32.to_nat(fidx) == Nat.add(U32.to_nat(U32.inc(base)), ip) : Nat} &
         {st.switch_pick(Cg.Cg.dispatch_cases(rest, U32.inc(base)), ip, other) ==
           Mc.M.fn_call(fidx, Cg.Cg.dispatch_args(ar), [5n, 6n], True{}) : Cr.Cir.Stmt}
) -> &fidx:U32 ->
       {U32.to_nat(fidx) == Nat.add(U32.to_nat(base), 1n+ip) : Nat} &
       {st.switch_pick(Cg.Cg.dispatch_cases(rest, U32.inc(base)), ip, other) ==
         Mc.M.fn_call(fidx, Cg.Cg.dispatch_args(ar), [5n, 6n], True{}) : Cr.Cir.Stmt}:
  match rec:
    case Tuple{+fidx, Tuple{+ef, +ep}}:
      (fidx, (Equal.trans(Nat, U32.to_nat(fidx), Nat.add(U32.to_nat(U32.inc(base)), ip), Nat.add(U32.to_nat(base), 1n+ip), ef, eadd), ep))

def st.dispatch_cases_pick(
  +cfs: List<&2, Cg.Cg.Compiled>, +idx: Nat, +base: U32, +other: Cr.Cir.Stmt, +fn: Cr.Cir.Func, +ar: Nat,
  +hget: {List.get(&2, Cg.Cg.Compiled, cfs, idx) == Some{Cg.Cg.Compiled{fn, ar}} : Maybe<&2, Cg.Cg.Compiled>},
  +hlt: {Nat.is_lt(Nat.add(U32.to_nat(base), idx), N.D(32n, 1n)) == True{} : Bool}
) -> &fidx:U32 ->
       {U32.to_nat(fidx) == Nat.add(U32.to_nat(base), idx) : Nat} &
       {st.switch_pick(Cg.Cg.dispatch_cases(cfs, base), idx, other) ==
         Mc.M.fn_call(fidx, Cg.Cg.dispatch_args(ar), [5n, 6n], True{}) : Cr.Cir.Stmt}:
  match cfs idx:
    case Nil{} _:
      K.bool.ff(&fidx:U32 -> {U32.to_nat(fidx) == Nat.add(U32.to_nat(base), idx) : Nat} &
        {st.switch_pick(Nil{}, idx, other) == Mc.M.fn_call(fidx, Cg.Cg.dispatch_args(ar), [5n, 6n], True{}) : Cr.Cir.Stmt},
        Equal.cong(Maybe<&2, Cg.Cg.Compiled>, Bool, z => st.maybe_is_some(Cg.Cg.Compiled, z),
          None{}, Some{Cg.Cg.Compiled{fn, ar}}, hget))
    case Con{Cg.Cg.Compiled{+f0, +ar0}, rest} 0n:
      +ec : {Cg.Cg.Compiled{f0, ar0} == Cg.Cg.Compiled{fn, ar} : Cg.Cg.Compiled} =
        Equal.cong(Maybe<&2, Cg.Cg.Compiled>, Cg.Cg.Compiled,
          z => Maybe.default(&2, Cg.Cg.Compiled, z, Cg.Cg.Compiled{fn, ar}),
          Some{Cg.Cg.Compiled{f0, ar0}}, Some{Cg.Cg.Compiled{fn, ar}}, hget)
      +ear : {ar0 == ar : Nat} =
        Equal.cong(Cg.Cg.Compiled, Nat, st.compiled_ar,
          Cg.Cg.Compiled{f0, ar0}, Cg.Cg.Compiled{fn, ar}, ec)
      (base, (Equal.sym(Nat, Nat.add(U32.to_nat(base), 0n), U32.to_nat(base), st.nat_add_zero(U32.to_nat(base))),
        %ear : {Mc.M.fn_call(base, Cg.Cg.dispatch_args(ar0), [5n, 6n], True{}) ==
          Mc.M.fn_call(base, Cg.Cg.dispatch_args(_), [5n, 6n], True{}) : Cr.Cir.Stmt}
        {==}))
    case Con{Cg.Cg.Compiled{_, _}, rest} 1n+ip:
      +hlt_b : {Nat.is_lt(1n+U32.to_nat(base), N.D(32n, 1n)) == True{} : Bool} =
        st.nat_lt_le(1n+U32.to_nat(base), 1n+Nat.add(U32.to_nat(base), 1n+ip), N.D(32n, 1n),
          %Equal.sym(Nat, Nat.add(U32.to_nat(base), 1n+ip), 1n+Nat.add(U32.to_nat(base), ip), N.add_succ_r(U32.to_nat(base), ip)) :
            {Nat.is_le(2n+U32.to_nat(base), 1n+_) == True{} : Bool}
          st.nat_le_add_r(U32.to_nat(base), ip),
          st.nat_lt_to_succ_le(Nat.add(U32.to_nat(base), 1n+ip), N.D(32n, 1n), hlt))
      +einc = st.u32_inc_exact(base, hlt_b)
      +eadd : {Nat.add(U32.to_nat(U32.inc(base)), ip) == Nat.add(U32.to_nat(base), 1n+ip) : Nat} =
        Equal.trans(Nat, Nat.add(U32.to_nat(U32.inc(base)), ip), 1n+Nat.add(U32.to_nat(base), ip), Nat.add(U32.to_nat(base), 1n+ip),
          Equal.cong(Nat, Nat, z => Nat.add(z, ip), U32.to_nat(U32.inc(base)), 1n+U32.to_nat(base), einc),
          Equal.sym(Nat, Nat.add(U32.to_nat(base), 1n+ip), 1n+Nat.add(U32.to_nat(base), ip), N.add_succ_r(U32.to_nat(base), ip)))
      +hlt2 : {Nat.is_lt(Nat.add(U32.to_nat(U32.inc(base)), ip), N.D(32n, 1n)) == True{} : Bool} =
        %Equal.sym(Nat, Nat.add(U32.to_nat(U32.inc(base)), ip), Nat.add(U32.to_nat(base), 1n+ip), eadd) :
          {Nat.is_lt(_, N.D(32n, 1n)) == True{} : Bool}
        hlt
      st.dispatch_cases_pick_step(rest, ip, base, other, ar, eadd,
        st.dispatch_cases_pick(rest, ip, U32.inc(base), other, fn, ar, hget, hlt2))

def st.eval_sub1(+st: Cr.Cir.State, +cid: U32,
  +hn: {Nat.is_le(7n, Lg.St.nregs(st)) == True{} : Bool},
  +hr0: {Lg.St.reg(st, 0n) == cid : U32}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.sub(Mc.M.g(0n), Mc.M.c(1)), st) == Some{U32.sub(cid, 1)} : Maybe<&2, U32>}:
  +h0lt : {Nat.is_lt(0n, Lg.St.nregs(st)) == True{} : Bool} = st.nat_lt_le(0n, 7n, Lg.St.nregs(st), {==}, hn)
  +er0 : {Lg.Reg(st, 0n) == Some{cid} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Lg.Reg(st, 0n), Some{Lg.St.reg(st, 0n)}, Some{cid},
      st.reg_some(st, 0n, h0lt), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Lg.St.reg(st, 0n), cid, hr0))
  %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, 0n), Some{cid}, er0) :
    {Cr.Cir.eval.op(Cr.Cir.Op.sub{}, _, Some{1}) == Some{U32.sub(cid, 1)} : Maybe<&2, U32>}
  {==}

def st.prts_1.go(st: Cr.Cir.State, +a1: El.Arg, +tail: List<&2, U32>) ->
  {SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), tail}), Con{a1, Nil{}}) == SS.ParamRts.go(st, Con{a1, Nil{}}, 1n) : List<&2, Hp.Rt>}:
  match st a1:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} El.Arg{_, _}:
      {==}

def st.prts_1(st: Cr.Cir.State, p_args: List<&2, El.Arg>, +tail: List<&2, U32>,
  +hlen: {List.length(&2, El.Arg, p_args) == 1n : Nat}) ->
  {SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), tail}), p_args) == SS.ParamRts.go(st, p_args, 1n) : List<&2, Hp.Rt>}:
  match p_args:
    case Nil{}:
      K.bool.ff({SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), tail}), Nil{}) == SS.ParamRts.go(st, Nil{}, 1n) : List<&2, Hp.Rt>},
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, 1n), 0n, 1n, hlen))
    case Con{+a1, +p1}:
      match p1:
        case Nil{}:
          st.prts_1.go(st, a1, tail)
        case Con{+b, +r}:
          K.bool.ff({SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), tail}), Con{a1, Con{b, r}}) == SS.ParamRts.go(st, Con{a1, Con{b, r}}, 1n) : List<&2, Hp.Rt>},
            Equal.cong(Nat, Bool, z => Nat.is_eq(z, 1n), 2n+List.length(&2, El.Arg, r), 1n, hlen))

def st.prts_2.go(st: Cr.Cir.State, +a1: El.Arg, +a2: El.Arg, +tail: List<&2, U32>) ->
  {SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), tail}}), Con{a1, Con{a2, Nil{}}}) == SS.ParamRts.go(st, Con{a1, Con{a2, Nil{}}}, 1n) : List<&2, Hp.Rt>}:
  match st a1 a2:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} El.Arg{_, _} El.Arg{_, _}:
      {==}

def st.prts_2(st: Cr.Cir.State, p_args: List<&2, El.Arg>, +tail: List<&2, U32>,
  +hlen: {List.length(&2, El.Arg, p_args) == 2n : Nat}) ->
  {SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), tail}}), p_args) == SS.ParamRts.go(st, p_args, 1n) : List<&2, Hp.Rt>}:
  match p_args:
    case Nil{}:
      K.bool.ff({SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), tail}}), Nil{}) == SS.ParamRts.go(st, Nil{}, 1n) : List<&2, Hp.Rt>},
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, 2n), 0n, 2n, hlen))
    case Con{+a1, +p1}:
      match p1:
        case Nil{}:
          K.bool.ff({SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), tail}}), Con{a1, Nil{}}) == SS.ParamRts.go(st, Con{a1, Nil{}}, 1n) : List<&2, Hp.Rt>},
            Equal.cong(Nat, Bool, z => Nat.is_eq(z, 2n), 1n, 2n, hlen))
        case Con{+a2, +p2}:
          match p2:
            case Nil{}:
              st.prts_2.go(st, a1, a2, tail)
            case Con{+b, +r}:
              K.bool.ff({SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), tail}}), Con{a1, Con{a2, Con{b, r}}}) == SS.ParamRts.go(st, Con{a1, Con{a2, Con{b, r}}}, 1n) : List<&2, Hp.Rt>},
                Equal.cong(Nat, Bool, z => Nat.is_eq(z, 2n), 3n+List.length(&2, El.Arg, r), 2n, hlen))

def st.prts_3.go(st: Cr.Cir.State, +a1: El.Arg, +a2: El.Arg, +a3: El.Arg, +tail: List<&2, U32>) ->
  {SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), Con{Lg.St.reg(st, 3n), tail}}}), Con{a1, Con{a2, Con{a3, Nil{}}}}) == SS.ParamRts.go(st, Con{a1, Con{a2, Con{a3, Nil{}}}}, 1n) : List<&2, Hp.Rt>}:
  match st a1 a2 a3:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} El.Arg{_, _} El.Arg{_, _} El.Arg{_, _}:
      {==}

def st.prts_3(st: Cr.Cir.State, p_args: List<&2, El.Arg>, +tail: List<&2, U32>,
  +hlen: {List.length(&2, El.Arg, p_args) == 3n : Nat}) ->
  {SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), Con{Lg.St.reg(st, 3n), tail}}}), p_args) == SS.ParamRts.go(st, p_args, 1n) : List<&2, Hp.Rt>}:
  match p_args:
    case Nil{}:
      K.bool.ff({SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), Con{Lg.St.reg(st, 3n), tail}}}), Nil{}) == SS.ParamRts.go(st, Nil{}, 1n) : List<&2, Hp.Rt>},
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, 3n), 0n, 3n, hlen))
    case Con{+a1, +p1}:
      match p1:
        case Nil{}:
          K.bool.ff({SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), Con{Lg.St.reg(st, 3n), tail}}}), Con{a1, Nil{}}) == SS.ParamRts.go(st, Con{a1, Nil{}}, 1n) : List<&2, Hp.Rt>},
            Equal.cong(Nat, Bool, z => Nat.is_eq(z, 3n), 1n, 3n, hlen))
        case Con{+a2, +p2}:
          match p2:
            case Nil{}:
              K.bool.ff({SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), Con{Lg.St.reg(st, 3n), tail}}}), Con{a1, Con{a2, Nil{}}}) == SS.ParamRts.go(st, Con{a1, Con{a2, Nil{}}}, 1n) : List<&2, Hp.Rt>},
                Equal.cong(Nat, Bool, z => Nat.is_eq(z, 3n), 2n, 3n, hlen))
            case Con{+a3, +p3}:
              match p3:
                case Nil{}:
                  st.prts_3.go(st, a1, a2, a3, tail)
                case Con{+b, +r}:
                  K.bool.ff({SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), Con{Lg.St.reg(st, 3n), tail}}}), Con{a1, Con{a2, Con{a3, Con{b, r}}}}) == SS.ParamRts.go(st, Con{a1, Con{a2, Con{a3, Con{b, r}}}}, 1n) : List<&2, Hp.Rt>},
                    Equal.cong(Nat, Bool, z => Nat.is_eq(z, 3n), 4n+List.length(&2, El.Arg, r), 3n, hlen))

def st.prts_4.go(st: Cr.Cir.State, +a1: El.Arg, +a2: El.Arg, +a3: El.Arg, +a4: El.Arg, +tail: List<&2, U32>) ->
  {SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), Con{Lg.St.reg(st, 3n), Con{Lg.St.reg(st, 4n), tail}}}}), Con{a1, Con{a2, Con{a3, Con{a4, Nil{}}}}}) == SS.ParamRts.go(st, Con{a1, Con{a2, Con{a3, Con{a4, Nil{}}}}}, 1n) : List<&2, Hp.Rt>}:
  match st a1 a2 a3 a4:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} El.Arg{_, _} El.Arg{_, _} El.Arg{_, _} El.Arg{_, _}:
      {==}

def st.prts_4(st: Cr.Cir.State, p_args: List<&2, El.Arg>, +tail: List<&2, U32>,
  +hlen: {List.length(&2, El.Arg, p_args) == 4n : Nat}) ->
  {SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), Con{Lg.St.reg(st, 3n), Con{Lg.St.reg(st, 4n), tail}}}}), p_args) == SS.ParamRts.go(st, p_args, 1n) : List<&2, Hp.Rt>}:
  match p_args:
    case Nil{}:
      K.bool.ff({SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), Con{Lg.St.reg(st, 3n), Con{Lg.St.reg(st, 4n), tail}}}}), Nil{}) == SS.ParamRts.go(st, Nil{}, 1n) : List<&2, Hp.Rt>},
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, 4n), 0n, 4n, hlen))
    case Con{+a1, +p1}:
      match p1:
        case Nil{}:
          K.bool.ff({SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), Con{Lg.St.reg(st, 3n), Con{Lg.St.reg(st, 4n), tail}}}}), Con{a1, Nil{}}) == SS.ParamRts.go(st, Con{a1, Nil{}}, 1n) : List<&2, Hp.Rt>},
            Equal.cong(Nat, Bool, z => Nat.is_eq(z, 4n), 1n, 4n, hlen))
        case Con{+a2, +p2}:
          match p2:
            case Nil{}:
              K.bool.ff({SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), Con{Lg.St.reg(st, 3n), Con{Lg.St.reg(st, 4n), tail}}}}), Con{a1, Con{a2, Nil{}}}) == SS.ParamRts.go(st, Con{a1, Con{a2, Nil{}}}, 1n) : List<&2, Hp.Rt>},
                Equal.cong(Nat, Bool, z => Nat.is_eq(z, 4n), 2n, 4n, hlen))
            case Con{+a3, +p3}:
              match p3:
                case Nil{}:
                  K.bool.ff({SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), Con{Lg.St.reg(st, 3n), Con{Lg.St.reg(st, 4n), tail}}}}), Con{a1, Con{a2, Con{a3, Nil{}}}}) == SS.ParamRts.go(st, Con{a1, Con{a2, Con{a3, Nil{}}}}, 1n) : List<&2, Hp.Rt>},
                    Equal.cong(Nat, Bool, z => Nat.is_eq(z, 4n), 3n, 4n, hlen))
                case Con{+a4, +p4}:
                  match p4:
                    case Nil{}:
                      st.prts_4.go(st, a1, a2, a3, a4, tail)
                    case Con{+b, +r}:
                      K.bool.ff({SS.ParamRts(st.with_regs(st, Con{Lg.St.reg(st, 1n), Con{Lg.St.reg(st, 2n), Con{Lg.St.reg(st, 3n), Con{Lg.St.reg(st, 4n), tail}}}}), Con{a1, Con{a2, Con{a3, Con{a4, Con{b, r}}}}}) == SS.ParamRts.go(st, Con{a1, Con{a2, Con{a3, Con{a4, Con{b, r}}}}}, 1n) : List<&2, Hp.Rt>},
                        Equal.cong(Nat, Bool, z => Nat.is_eq(z, 4n), 5n+List.length(&2, El.Arg, r), 4n, hlen))

def st.dispatch_args_ok(
  +st: Cr.Cir.State, ar: Nat, +nregs: Nat, +p_args: List<&2, El.Arg>,
  +har_lo: {Nat.is_ge(ar, 1n) == True{} : Bool},
  +har_hi: {Nat.is_le(ar, 4n) == True{} : Bool},
  +hlen: {List.length(&2, El.Arg, p_args) == ar : Nat},
  +hn7: {Nat.is_le(7n, Lg.St.nregs(st)) == True{} : Bool}
) -> &vals:List<&2, U32> ->
       {Cr.Cir.eval.many(True{}, Cg.Cg.dispatch_args(ar), st) == Some{vals} : Maybe<&2, List<&2, U32>>} &
       {Nat.is_eq(List.length(&2, U32, vals), ar) == True{} : Bool} &
       {SS.ParamRts(st.with_regs(st, List.append(&2, U32, vals, List.replicate(U32, Nat.sub(nregs, ar), 0))), p_args) ==
         SS.ParamRts.go(st, p_args, 1n) : List<&2, Hp.Rt>}:
  match ar:
    case 0n:
      K.bool.ff(&vals:List<&2, U32> ->
        {Cr.Cir.eval.many(True{}, Cg.Cg.dispatch_args(0n), st) == Some{vals} : Maybe<&2, List<&2, U32>>} &
        {Nat.is_eq(List.length(&2, U32, vals), 0n) == True{} : Bool} &
        {SS.ParamRts(st.with_regs(st, List.append(&2, U32, vals, List.replicate(U32, Nat.sub(nregs, 0n), 0))), p_args) ==
          SS.ParamRts.go(st, p_args, 1n) : List<&2, Hp.Rt>}, har_lo)
    case 1n:
      +e1 = st.reg_some(st, 1n, st.nat_lt_le(1n, 7n, Lg.St.nregs(st), {==}, hn7))
      +v1 = Lg.St.reg(st, 1n)
      +em : {Cr.Cir.eval.many(True{}, [Mc.M.g(1n)], st) == Some{[v1]} : Maybe<&2, List<&2, U32>>} =
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, 1n), Some{v1}, e1) :
          {Cr.Cir.eval.many.cons(_, Some{Nil{}}) == Some{[v1]} : Maybe<&2, List<&2, U32>>}
        {==}
      ([v1], (em, ({==}, st.prts_1(st, p_args, List.replicate(U32, Nat.sub(nregs, 1n), 0), hlen))))
    case 2n:
      +e1 = st.reg_some(st, 1n, st.nat_lt_le(1n, 7n, Lg.St.nregs(st), {==}, hn7))
      +e2 = st.reg_some(st, 2n, st.nat_lt_le(2n, 7n, Lg.St.nregs(st), {==}, hn7))
      +v1 = Lg.St.reg(st, 1n)
      +v2 = Lg.St.reg(st, 2n)
      +em : {Cr.Cir.eval.many(True{}, [Mc.M.g(1n), Mc.M.g(2n)], st) == Some{[v1, v2]} : Maybe<&2, List<&2, U32>>} =
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, 1n), Some{v1}, e1) :
          {Cr.Cir.eval.many.cons(_, Cr.Cir.eval.many.cons(Lg.Reg(st, 2n), Some{Nil{}})) == Some{[v1, v2]} : Maybe<&2, List<&2, U32>>}
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, 2n), Some{v2}, e2) :
          {Cr.Cir.eval.many.cons(Some{v1}, Cr.Cir.eval.many.cons(_, Some{Nil{}})) == Some{[v1, v2]} : Maybe<&2, List<&2, U32>>}
        {==}
      ([v1, v2], (em, ({==}, st.prts_2(st, p_args, List.replicate(U32, Nat.sub(nregs, 2n), 0), hlen))))
    case 3n:
      +e1 = st.reg_some(st, 1n, st.nat_lt_le(1n, 7n, Lg.St.nregs(st), {==}, hn7))
      +e2 = st.reg_some(st, 2n, st.nat_lt_le(2n, 7n, Lg.St.nregs(st), {==}, hn7))
      +e3 = st.reg_some(st, 3n, st.nat_lt_le(3n, 7n, Lg.St.nregs(st), {==}, hn7))
      +v1 = Lg.St.reg(st, 1n)
      +v2 = Lg.St.reg(st, 2n)
      +v3 = Lg.St.reg(st, 3n)
      +em : {Cr.Cir.eval.many(True{}, [Mc.M.g(1n), Mc.M.g(2n), Mc.M.g(3n)], st) == Some{[v1, v2, v3]} : Maybe<&2, List<&2, U32>>} =
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, 1n), Some{v1}, e1) :
          {Cr.Cir.eval.many.cons(_, Cr.Cir.eval.many.cons(Lg.Reg(st, 2n), Cr.Cir.eval.many.cons(Lg.Reg(st, 3n), Some{Nil{}}))) == Some{[v1, v2, v3]} : Maybe<&2, List<&2, U32>>}
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, 2n), Some{v2}, e2) :
          {Cr.Cir.eval.many.cons(Some{v1}, Cr.Cir.eval.many.cons(_, Cr.Cir.eval.many.cons(Lg.Reg(st, 3n), Some{Nil{}}))) == Some{[v1, v2, v3]} : Maybe<&2, List<&2, U32>>}
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, 3n), Some{v3}, e3) :
          {Cr.Cir.eval.many.cons(Some{v1}, Cr.Cir.eval.many.cons(Some{v2}, Cr.Cir.eval.many.cons(_, Some{Nil{}}))) == Some{[v1, v2, v3]} : Maybe<&2, List<&2, U32>>}
        {==}
      ([v1, v2, v3], (em, ({==}, st.prts_3(st, p_args, List.replicate(U32, Nat.sub(nregs, 3n), 0), hlen))))
    case 4n:
      +e1 = st.reg_some(st, 1n, st.nat_lt_le(1n, 7n, Lg.St.nregs(st), {==}, hn7))
      +e2 = st.reg_some(st, 2n, st.nat_lt_le(2n, 7n, Lg.St.nregs(st), {==}, hn7))
      +e3 = st.reg_some(st, 3n, st.nat_lt_le(3n, 7n, Lg.St.nregs(st), {==}, hn7))
      +e4 = st.reg_some(st, 4n, st.nat_lt_le(4n, 7n, Lg.St.nregs(st), {==}, hn7))
      +v1 = Lg.St.reg(st, 1n)
      +v2 = Lg.St.reg(st, 2n)
      +v3 = Lg.St.reg(st, 3n)
      +v4 = Lg.St.reg(st, 4n)
      +em : {Cr.Cir.eval.many(True{}, [Mc.M.g(1n), Mc.M.g(2n), Mc.M.g(3n), Mc.M.g(4n)], st) == Some{[v1, v2, v3, v4]} : Maybe<&2, List<&2, U32>>} =
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, 1n), Some{v1}, e1) :
          {Cr.Cir.eval.many.cons(_, Cr.Cir.eval.many.cons(Lg.Reg(st, 2n), Cr.Cir.eval.many.cons(Lg.Reg(st, 3n), Cr.Cir.eval.many.cons(Lg.Reg(st, 4n), Some{Nil{}})))) == Some{[v1, v2, v3, v4]} : Maybe<&2, List<&2, U32>>}
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, 2n), Some{v2}, e2) :
          {Cr.Cir.eval.many.cons(Some{v1}, Cr.Cir.eval.many.cons(_, Cr.Cir.eval.many.cons(Lg.Reg(st, 3n), Cr.Cir.eval.many.cons(Lg.Reg(st, 4n), Some{Nil{}})))) == Some{[v1, v2, v3, v4]} : Maybe<&2, List<&2, U32>>}
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, 3n), Some{v3}, e3) :
          {Cr.Cir.eval.many.cons(Some{v1}, Cr.Cir.eval.many.cons(Some{v2}, Cr.Cir.eval.many.cons(_, Cr.Cir.eval.many.cons(Lg.Reg(st, 4n), Some{Nil{}})))) == Some{[v1, v2, v3, v4]} : Maybe<&2, List<&2, U32>>}
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, 4n), Some{v4}, e4) :
          {Cr.Cir.eval.many.cons(Some{v1}, Cr.Cir.eval.many.cons(Some{v2}, Cr.Cir.eval.many.cons(Some{v3}, Cr.Cir.eval.many.cons(_, Some{Nil{}})))) == Some{[v1, v2, v3, v4]} : Maybe<&2, List<&2, U32>>}
        {==}
      ([v1, v2, v3, v4], (em, ({==}, st.prts_4(st, p_args, List.replicate(U32, Nat.sub(nregs, 4n), 0), hlen))))
    case 5n+p:
      K.bool.ff(&vals:List<&2, U32> ->
        {Cr.Cir.eval.many(True{}, Cg.Cg.dispatch_args(5n+p), st) == Some{vals} : Maybe<&2, List<&2, U32>>} &
        {Nat.is_eq(List.length(&2, U32, vals), 5n+p) == True{} : Bool} &
        {SS.ParamRts(st.with_regs(st, List.append(&2, U32, vals, List.replicate(U32, Nat.sub(nregs, 5n+p), 0))), p_args) ==
          SS.ParamRts.go(st, p_args, 1n) : List<&2, Hp.Rt>}, har_hi)

def st.func_to_dispatch_post(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +fn_nregs: Nat, +k: List<&2, Word(8n)>, +ar: Nat,
  +st: Cr.Cir.State, +s_cal: Cr.Cir.State, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +st2: Cr.Cir.State, +regs_out: List<&2, U32>,
  +hn_out: {Nat.is_le(7n, List.length(&2, U32, regs_out)) == True{} : Bool},
  +epr: {SS.ParamRts(s_cal, p_args) == SS.ParamRts.go(st, p_args, 1n) : List<&2, Hp.Rt>},
  emem: @+L2:List<&2, U32> -> {SS.MemOk(x, s_cal, st2, L2, bd) == True{} : Bool} ->
    {SS.MemOk(x, st, st.with_regs(st2, regs_out), L2, bd) == True{} : Bool},
  +hnz: {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) == False{} : Bool},
  +ecd: {U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))) == code_n : Nat},
  hf: SS.FuncPost.of(code_n, x, meta, fn_nregs, k, Lg.St.reg(st2, Cg.Cg.r.res(ar)), s_cal, p_args, rs_caller, sp, fs, bd, st2)
) -> SS.DispatchPost.of(code_n, x, meta, 7n, k, Lg.St.reg(st2, Cg.Cg.r.res(ar)), st, p_args, rs_caller, sp, fs, bd, st.with_regs(st2, regs_out)):
  match code_n:
    case 0n:
      +hz = st.u32_to_nat_zero_ok(Lg.St.reg(st2, Cg.Cg.r.st(ar)), ecd)
      K.bool.tf2(SS.OomOk(x, st, bd), U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))), hz, hnz)
    case 1n:
      (+L2, (+v, (+hbk, h1))) = hf
      +hb = K.bool.and_l(SS.CgH(x, meta, fn_nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) && El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, s_cal, st2, L2, bd), SS.Kept(s_cal, st2, rs_caller), hbk)
      +st_out = st.with_regs(st2, regs_out)
      +p1 = K.bool.and_l(SS.CgH(x, meta, fn_nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, s_cal, st2, L2, bd), hb)
      +hm = K.bool.and_r(SS.CgH(x, meta, fn_nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, s_cal, st2, L2, bd), hb)
      +hh = K.bool.and_l(SS.CgH(x, meta, fn_nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []),
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), p1)
      +hv = K.bool.and_r(SS.CgH(x, meta, fn_nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []),
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), p1)
      +hh_out = st.cgh_with_regs(x, meta, fn_nregs, 7n, st2, regs_out, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, [], hn_out, hh)
      (L2, (v, (K.bool.and_i(SS.CgH(x, meta, 7n, st_out, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st, st_out, L2, bd),
        K.bool.and_i(SS.CgH(x, meta, 7n, st_out, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []),
          El.Eval.vals(Hp.Cx.ds(x), v, False{}), hh_out, hv), emem(L2, hm)), h1)))
    case 2n:
      (+L2, (+u, (+hb, hor))) = hf
      +st_out = st.with_regs(st2, regs_out)
      +hh = K.bool.and_l(SS.CgH(x, meta, fn_nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, s_cal, st2, L2, bd), hb)
      +hm = K.bool.and_r(SS.CgH(x, meta, fn_nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, s_cal, st2, L2, bd), hb)
      +hh_out = st.cgh_with_regs(x, meta, fn_nregs, 7n, st2, regs_out, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, [], hn_out, hh)
      (L2, (u, (K.bool.and_i(SS.CgH(x, meta, 7n, st_out, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, st, st_out, L2, bd), hh_out, emem(L2, hm)), hor)))
    case 3n:
      (+L2, (+hb, hstk)) = hf
      +st_out = st.with_regs(st2, regs_out)
      +hh = K.bool.and_l(SS.CgH(x, meta, fn_nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, s_cal, st2, L2, bd), hb)
      +hm = K.bool.and_r(SS.CgH(x, meta, fn_nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, s_cal, st2, L2, bd), hb)
      +hh_out = st.cgh_with_regs(x, meta, fn_nregs, 7n, st2, regs_out, L2, rs_caller, sp, fs, [], hn_out, hh)
      (L2, (K.bool.and_i(SS.CgH(x, meta, 7n, st_out, L2, rs_caller, sp, fs, []), SS.MemOk(x, st, st_out, L2, bd), hh_out, emem(L2, hm)), hstk))
    case 4n:
      (+L2, hb0) = hf
      +hb : {SS.CgH(x, meta, fn_nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(s_cal, p_args), rs_caller), sp, fs, []) &&
        SS.MemOk(x, s_cal, st2, L2, bd) == True{} : Bool} = hb0
      +st_out = st.with_regs(st2, regs_out)
      +hh = K.bool.and_l(SS.CgH(x, meta, fn_nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(s_cal, p_args), rs_caller), sp, fs, []),
        SS.MemOk(x, s_cal, st2, L2, bd), hb)
      +hm = K.bool.and_r(SS.CgH(x, meta, fn_nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(s_cal, p_args), rs_caller), sp, fs, []),
        SS.MemOk(x, s_cal, st2, L2, bd), hb)
      +hh_out = st.cgh_with_regs(x, meta, fn_nregs, 7n, st2, regs_out, L2, List.append(&2, Hp.Rt, SS.ParamRts.go(st, p_args, 1n), rs_caller), sp, fs, [], hn_out,
        %epr : {SS.CgH(x, meta, fn_nregs, st2, L2, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) == True{} : Bool}; hh)
      (L2, K.bool.and_i(SS.CgH(x, meta, 7n, st_out, L2, List.append(&2, Hp.Rt, SS.ParamRts.go(st, p_args, 1n), rs_caller), sp, fs, []),
        SS.MemOk(x, st, st_out, L2, bd), hh_out, emem(L2, hm)))
    case 5n+_:
      hf

def st.same_fixed_with_regs(+x: Hp.Cx, st: Cr.Cir.State, st2: Cr.Cir.State, +r1: List<&2, U32>, +r2: List<&2, U32>,
  +h: {SS.SameFixed(st.with_regs(st, r1), st2) && I.ImgOK.agree(x, Lg.St.cells(st.with_regs(st, r1)), Lg.St.cells(st2)) == True{} : Bool}) ->
  {SS.SameFixed(st, st.with_regs(st2, r2)) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st.with_regs(st2, r2))) == True{} : Bool}:
  match st st2:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def st.memok_with_regs(+x: Hp.Cx, st: Cr.Cir.State, st2: Cr.Cir.State, +r1: List<&2, U32>, +r2: List<&2, U32>,
  +L2: List<&2, U32>, +bd: SS.Bound,
  +h: {SS.MemOk(x, st.with_regs(st, r1), st2, L2, bd) == True{} : Bool}) ->
  {SS.MemOk(x, st, st.with_regs(st2, r2), L2, bd) == True{} : Bool}:
  match st st2 bd:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} SS.Bound.any{}:
      h
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} SS.Bound.fin{_, _, _}:
      h

def st.reg_with_regs(st2: Cr.Cir.State, +r: List<&2, U32>, +i: Nat) ->
  {Lg.St.reg(st.with_regs(st2, r), i) == Maybe.default(&2, U32, List.get(&2, U32, r, i), 0) : U32}:
  match st2:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def st.dispatch_call_fn_go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +fidx: U32, +st: Cr.Cir.State, +L: List<&2, U32>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +fnregs: Nat, +fbody: Cr.Cir.Stmt,
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, 7n, st, L, List.append(&2, Hp.Rt, SS.ParamRts.go(st, p_args, 1n), rs_caller), sp, fs, []) == True{} : Bool},
  +hn7: {Nat.is_le(7n, Lg.St.nregs(st)) == True{} : Bool},
  +hfnr: {Nat.is_le(Cg.Cg.r.first(ar), fnregs) == True{} : Bool},
  +hfnr_ar: {Nat.is_le(ar, fnregs) == True{} : Bool},
  +hget_f3: {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(fidx)) ==
    Some{Cr.Cir.Func{ar, fnregs, fbody, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}} : Maybe<&2, Cr.Cir.Func>},
  fexec: @+st0:Cr.Cir.State -> @+L0:List<&2, U32> -> @+pa0:List<&2, El.Arg> ->
    @+rc0:List<&2, Hp.Rt> -> @+sp0:U32 -> @+fs0:List<&2, A.AF> -> @+bd0:SS.Bound ->
    {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa0) == True{} : Bool} ->
    {SS.CgH(x, meta, fnregs, st0, L0, List.append(&2, Hp.Rt, SS.ParamRts(st0, pa0), rc0), sp0, fs0, []) == True{} : Bool} ->
    SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(k, pa0), bd0) ->
    SS.FRoom(x, rc0, fs0, bd0) ->
    {SS.MetaPrimOkB(x, meta) && SS.RefMetaOkB(x, meta, Lg.St.cells(st0)) && Hp.ImgOK.cg(x, Lg.St.cells(st0)) == True{} : Bool} ->
    SS.Exec(x, bd0, R.Funcs(extra), fbody, st0, st2 => SS.FuncPost(x, meta, fnregs, k, ar, st0, pa0, rc0, sp0, fs0, bd0, st2)),
  tb0: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(k, p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +hvmf: {SS.MetaPrimOkB(x, meta) && SS.RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  da: &vals:List<&2, U32> ->
        {Cr.Cir.eval.many(True{}, Cg.Cg.dispatch_args(ar), st) == Some{vals} : Maybe<&2, List<&2, U32>>} &
        {Nat.is_eq(List.length(&2, U32, vals), ar) == True{} : Bool} &
        {SS.ParamRts(st.with_regs(st, List.append(&2, U32, vals, List.replicate(U32, Nat.sub(fnregs, ar), 0))), p_args) ==
          SS.ParamRts.go(st, p_args, 1n) : List<&2, Hp.Rt>}
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.fn_call(fidx, Cg.Cg.dispatch_args(ar), [5n, 6n], True{}), st,
       st2 => {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
         SS.DispatchPost.of(U32.to_nat(Lg.St.reg(st2, 5n)), x, meta, 7n, k, Lg.St.reg(st2, 6n), st, p_args, rs_caller, sp, fs, bd, st2)):
  (+vals, d1) = da
  (heval0, d2) = d1
  (hlen_v0, epr_cal0) = d2
  +heval : {Cr.Cir.eval.many(True{}, Cg.Cg.dispatch_args(ar), st) == Some{vals} : Maybe<&2, List<&2, U32>>} = heval0
  +hlen_v : {Nat.is_eq(List.length(&2, U32, vals), ar) == True{} : Bool} = hlen_v0
  +epr_cal : {SS.ParamRts(st.with_regs(st, List.append(&2, U32, vals, List.replicate(U32, Nat.sub(fnregs, ar), 0))), p_args) ==
    SS.ParamRts.go(st, p_args, 1n) : List<&2, Hp.Rt>} = epr_cal0
  +cal_regs = List.append(&2, U32, vals, List.replicate(U32, Nat.sub(fnregs, ar), 0))
  +s_cal = st.with_regs(st, cal_regs)
  +hcal_len : {Nat.is_le(fnregs, List.length(&2, U32, cal_regs)) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, U32, cal_regs), fnregs, st.cal_regs_len(vals, ar, fnregs, hlen_v, hfnr_ar)) :
      {Nat.is_le(fnregs, _) == True{} : Bool}
    st.nat_le_refl(fnregs)
  +hh_cal : {SS.CgH(x, meta, fnregs, s_cal, L, List.append(&2, Hp.Rt, SS.ParamRts(s_cal, p_args), rs_caller), sp, fs, []) == True{} : Bool} =
    %Equal.sym(List<&2, Hp.Rt>, SS.ParamRts(s_cal, p_args), SS.ParamRts.go(st, p_args, 1n), epr_cal) :
      {SS.CgH(x, meta, fnregs, s_cal, L, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) == True{} : Bool}
    st.cgh_with_regs(x, meta, 7n, fnregs, st, cal_regs, L, List.append(&2, Hp.Rt, SS.ParamRts.go(st, p_args, 1n), rs_caller), sp, fs, [], hcal_len, hh0)
  +hc5 : {Nat.is_lt(5n, Lg.St.nregs(st)) == True{} : Bool} = st.nat_lt_le(5n, 7n, Lg.St.nregs(st), {==}, hn7)
  +hc6 : {Nat.is_lt(6n, Lg.St.nregs(st)) == True{} : Bool} = st.nat_lt_le(6n, 7n, Lg.St.nregs(st), {==}, hn7)
  Q_disp : Cr.Cir.State -> Type = st2 =>
    {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
    SS.DispatchPost.of(U32.to_nat(Lg.St.reg(st2, 5n)), x, meta, 7n, k, Lg.St.reg(st2, 6n), st, p_args, rs_caller, sp, fs, bd, st2)
  st.exec.call(x, bd, st, R.Funcs(extra), fidx, Cg.Cg.dispatch_args(ar), 5n, 6n, ar, fnregs, fbody, vals,
    st2 => SS.FuncPost(x, meta, fnregs, k, ar, s_cal, p_args, rs_caller, sp, fs, bd, st2), Q_disp,
    hget_f3, heval, hlen_v, hfnr, hc5, hc6,
    fexec(s_cal, L, p_args, rs_caller, sp, fs, bd, hpar, hh_cal, tb0, hfr, st.vmf_with_regs(x, meta, st, cal_regs, hvmf)),
    st2 => fp2 =>
      st.pair_elim({SS.SameFixed(s_cal, st2) && I.ImgOK.agree(x, Lg.St.cells(s_cal), Lg.St.cells(st2)) == True{} : Bool},
        SS.FuncPost.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, fnregs, k, Lg.St.reg(st2, Cg.Cg.r.res(ar)), s_cal, p_args, rs_caller, sp, fs, bd, st2),
        st.With(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))), SS.OomOk(x, st.with_regs(st, List.append(&2, U32, vals, List.replicate(U32, Nat.sub(fnregs, ar), 0))), bd),
          Q_disp(st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, Lg.St.regs(st), 6n, Lg.St.reg(st2, Cg.Cg.r.res(ar))), 5n, Lg.St.reg(st2, Cg.Cg.r.st(ar)))))), fp2,
      hfa2 => hfpo0 =>
      st.with_of(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))), SS.OomOk(x, st.with_regs(st, List.append(&2, U32, vals, List.replicate(U32, Nat.sub(fnregs, ar), 0))), bd),
        Q_disp(st.with_regs(st2, List.set(&2, U32, List.set(&2, U32, Lg.St.regs(st), 6n, Lg.St.reg(st2, Cg.Cg.r.res(ar))), 5n, Lg.St.reg(st2, Cg.Cg.r.st(ar))))), SS.FuncPost.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, fnregs, k, Lg.St.reg(st2, Cg.Cg.r.res(ar)), s_cal, p_args, rs_caller, sp, fs, bd, st2), hfpo0,
      hfpo => hz =>
        +ez0 : {U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))) == 0n : Nat} =
          %Equal.sym(U32, Lg.St.reg(st2, Cg.Cg.r.st(ar)), 0, K.u32.is_zero_t(Lg.St.reg(st2, Cg.Cg.r.st(ar)), hz)) :
            {U32.to_nat(_) == 0n : Nat}
          {==}
        %ez0 : SS.FuncPost.of(_, x, meta, fnregs, k, Lg.St.reg(st2, Cg.Cg.r.res(ar)), s_cal, p_args, rs_caller, sp, fs, bd, st2)
        hfpo,
      hfpo => hnz =>
        +v0 = Lg.St.reg(st2, Cg.Cg.r.st(ar))
        +v1 = Lg.St.reg(st2, Cg.Cg.r.res(ar))
        +r1 = List.set(&2, U32, Lg.St.regs(st), 6n, v1)
        +r2 = List.set(&2, U32, r1, 5n, v0)
        +er1_len : {List.length(&2, U32, r1) == Lg.St.nregs(st) : Nat} = st.regs_set_len(Lg.St.regs(st), 6n, v1)
        +er2_len : {List.length(&2, U32, r2) == Lg.St.nregs(st) : Nat} =
          Equal.trans(Nat, List.length(&2, U32, r2), List.length(&2, U32, r1), Lg.St.nregs(st),
            st.regs_set_len(r1, 5n, v0), er1_len)
        +hn_out : {Nat.is_le(7n, List.length(&2, U32, r2)) == True{} : Bool} =
          %Equal.sym(Nat, List.length(&2, U32, r2), Lg.St.nregs(st), er2_len) : {Nat.is_le(7n, _) == True{} : Bool}
          hn7
        +h5_r1 : {Nat.is_lt(5n, List.length(&2, U32, r1)) == True{} : Bool} =
          %Equal.sym(Nat, List.length(&2, U32, r1), Lg.St.nregs(st), er1_len) : {Nat.is_lt(5n, _) == True{} : Bool}
          hc5
        +st_out = st.with_regs(st2, r2)
        +ereg5 : {Lg.St.reg(st_out, 5n) == v0 : U32} =
          Equal.trans(U32, Lg.St.reg(st_out, 5n), Maybe.default(&2, U32, List.get(&2, U32, r2, 5n), 0), v0,
            st.reg_with_regs(st2, r2, 5n),
            Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0),
              List.get(&2, U32, r2, 5n), Some{v0}, st.regs_set_hit(r1, 5n, v0, h5_r1)))
        +em6 : {List.get(&2, U32, r2, 6n) == Some{v1} : Maybe<&2, U32>} =
          Equal.trans(Maybe<&2, U32>, List.get(&2, U32, r2, 6n), List.get(&2, U32, r1, 6n), Some{v1},
            st.regs_set_miss(r1, 5n, 6n, v0, {==}), st.regs_set_hit(Lg.St.regs(st), 6n, v1, hc6))
        +ereg6 : {Lg.St.reg(st_out, 6n) == v1 : U32} =
          Equal.trans(U32, Lg.St.reg(st_out, 6n), Maybe.default(&2, U32, List.get(&2, U32, r2, 6n), 0), v1,
            st.reg_with_regs(st2, r2, 6n),
            Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), List.get(&2, U32, r2, 6n), Some{v1}, em6))
        +hfa_out = st.same_fixed_with_regs(x, st, st2, cal_regs, r2, hfa2)
        emem : @+L2:List<&2, U32> -> {SS.MemOk(x, s_cal, st2, L2, bd) == True{} : Bool} ->
          {SS.MemOk(x, st, st_out, L2, bd) == True{} : Bool} =
          L2 => hm => st.memok_with_regs(x, st, st2, cal_regs, r2, L2, bd, hm)
        (hfa_out,
          %Equal.sym(U32, Lg.St.reg(st_out, 5n), v0, ereg5) :
            SS.DispatchPost.of(U32.to_nat(_), x, meta, 7n, k, Lg.St.reg(st_out, 6n), st, p_args, rs_caller, sp, fs, bd, st_out)
          %Equal.sym(U32, Lg.St.reg(st_out, 6n), v1, ereg6) :
            SS.DispatchPost.of(U32.to_nat(v0), x, meta, 7n, k, _, st, p_args, rs_caller, sp, fs, bd, st_out)
          st.func_to_dispatch_post(U32.to_nat(v0), x, meta, fnregs, k, ar, st, s_cal, p_args, rs_caller, sp, fs, bd, st2, r2,
            hn_out, epr_cal, emem, hnz, {==}, hfpo)))))

def st.dispatch_call_fn(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +fidx: U32, +st: Cr.Cir.State, +L: List<&2, U32>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, fn: Cr.Cir.Func,
  +har_lo: {Nat.is_ge(ar, 1n) == True{} : Bool},
  +har_hi: {Nat.is_le(ar, 4n) == True{} : Bool},
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, 7n, st, L, List.append(&2, Hp.Rt, SS.ParamRts.go(st, p_args, 1n), rs_caller), sp, fs, []) == True{} : Bool},
  +hn7: {Nat.is_le(7n, Lg.St.nregs(st)) == True{} : Bool},
  +hget_f2: {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(fidx)) == Some{fn} : Maybe<&2, Cr.Cir.Func>},
  hfok: SS.FuncOk(x, meta, extra, fn, k, ar, qm),
  tb0: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(k, p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +hvmf: {SS.MetaPrimOkB(x, meta) && SS.RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.fn_call(fidx, Cg.Cg.dispatch_args(ar), [5n, 6n], True{}), st,
       st2 => {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
         SS.DispatchPost.of(U32.to_nat(Lg.St.reg(st2, 5n)), x, meta, 7n, k, Lg.St.reg(st2, 6n), st, p_args, rs_caller, sp, fs, bd, st2)):
  match fn:
    case Cr.Cir.Func{+fp, +fnregs, +fbody, +fret, +foom}:
      (+fh1, (+efret, (+efoom, fexec))) = hfok
      +fh2 = K.bool.and_l(Nat.is_eq(fp, ar) && Nat.is_le(Cg.Cg.r.first(ar), fnregs) && Nat.is_eq(List.length(&2, Cr.Cir.Expr, fret), 2n),
        Bool.not(List.is_empty(&2, U32, foom)), fh1)
      +fh3 = K.bool.and_l(Nat.is_eq(fp, ar) && Nat.is_le(Cg.Cg.r.first(ar), fnregs), Nat.is_eq(List.length(&2, Cr.Cir.Expr, fret), 2n), fh2)
      +efp = K.nat.is_eq_ok(fp, ar, K.bool.and_l(Nat.is_eq(fp, ar), Nat.is_le(Cg.Cg.r.first(ar), fnregs), fh3))
      +hfnr = K.bool.and_r(Nat.is_eq(fp, ar), Nat.is_le(Cg.Cg.r.first(ar), fnregs), fh3)
      +hfnr_ar : {Nat.is_le(ar, fnregs) == True{} : Bool} =
        st.nat_le_trans(ar, Cg.Cg.r.first(ar), fnregs, st.nat_le_add_l(7n, ar), hfnr)
      +hget_f3 : {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(fidx)) ==
        Some{Cr.Cir.Func{ar, fnregs, fbody, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}} : Maybe<&2, Cr.Cir.Func>} =
        %efp : {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(fidx)) ==
          Some{Cr.Cir.Func{_, fnregs, fbody, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}} : Maybe<&2, Cr.Cir.Func>}
        %efret : {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(fidx)) ==
          Some{Cr.Cir.Func{fp, fnregs, fbody, _, [0, 0]}} : Maybe<&2, Cr.Cir.Func>}
        %efoom : {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(fidx)) ==
          Some{Cr.Cir.Func{fp, fnregs, fbody, fret, _}} : Maybe<&2, Cr.Cir.Func>}
        hget_f2
      +hlen_p = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar,
        K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, qm, 0n), hpar))
      st.dispatch_call_fn_go(x, meta, extra, k, ar, qm, fidx, st, L, p_args, rs_caller, sp, fs, bd, fnregs, fbody,
        hpar, hh0, hn7, hfnr, hfnr_ar, hget_f3, fexec, tb0, hfr, hvmf,
        st.dispatch_args_ok(st, ar, fnregs, p_args, har_lo, har_hi, hlen_p, hn7))

def st.make_dispatch_nil_body(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +st: Cr.Cir.State, +k: List<&2, Word(8n)>, +cid: U32, +ar: Nat, +qm: U32,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  mres: &fn:Cr.Cir.Func ->
    {Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) == True{} : Bool} &
    {List.get(&2, Cg.Cg.Compiled, Nil{}, U32.to_nat(U32.sub(cid, 1))) == Some{Cg.Cg.Compiled{fn, ar}} : Maybe<&2, Cg.Cg.Compiled>} &
    {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) == Some{fn} : Maybe<&2, Cr.Cir.Func>} &
    {U32.to_nat(U32.add(7, cid)) == 8n+U32.to_nat(U32.sub(cid, 1)) : Nat} &
    SS.FuncOk(x, meta, extra, fn, k, ar, qm)
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(5n, Mc.M.c(4)), st,
       st2 => {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
         SS.DispatchPost.of(U32.to_nat(Lg.St.reg(st2, 5n)), x, meta, 7n, k, Lg.St.reg(st2, 6n), st, p_args, rs_caller, sp, fs, bd, st2)):
  (+fn, (_, (+hget, _))) = mres
  K.bool.ff(SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(5n, Mc.M.c(4)), st,
    st2 => {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
      SS.DispatchPost.of(U32.to_nat(Lg.St.reg(st2, 5n)), x, meta, 7n, k, Lg.St.reg(st2, 6n), st, p_args, rs_caller, sp, fs, bd, st2)),
    Equal.cong(Maybe<&2, Cg.Cg.Compiled>, Bool, z => st.maybe_is_some(Cg.Cg.Compiled, z),
      None{}, Some{Cg.Cg.Compiled{fn, ar}}, hget))

def st.make_dispatch_con_pick(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +cfs1: List<&2, Cg.Cg.Compiled>, +sw_cases: List<&2, Cr.Cir.Stmt>,
  +st: Cr.Cir.State, +L: List<&2, U32>, +k: List<&2, Word(8n)>, +cid: U32, +ar: Nat, +qm: U32,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +fn: Cr.Cir.Func, +idx: Nat,
  +har_lo: {Nat.is_ge(ar, 1n) == True{} : Bool},
  +har_hi: {Nat.is_le(ar, 4n) == True{} : Bool},
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, 7n, st, L, List.append(&2, Hp.Rt, SS.ParamRts.go(st, p_args, 1n), rs_caller), sp, fs, []) == True{} : Bool},
  +hn7: {Nat.is_le(7n, Lg.St.nregs(st)) == True{} : Bool},
  +hr0: {Lg.St.reg(st, 0n) == cid : U32},
  +hget_f: {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) == Some{fn} : Maybe<&2, Cr.Cir.Func>},
  +eidx_add: {U32.to_nat(U32.add(7, cid)) == 8n+idx : Nat},
  +hbr_eq: {Cr.Cir.br_table.target(List.length(&2, Cr.Cir.Stmt, sw_cases), U32.sub(cid, 1), 0n) == idx : Nat},
  hfok: SS.FuncOk(x, meta, extra, fn, k, ar, qm),
  tb0: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(k, p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +hvmf: {SS.MetaPrimOkB(x, meta) && SS.RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  pk: &fidx:U32 ->
        {U32.to_nat(fidx) == 8n+idx : Nat} &
        {st.switch_pick(sw_cases, idx, Mc.M.set(5n, Mc.M.c(4))) ==
          Mc.M.fn_call(fidx, Cg.Cg.dispatch_args(ar), [5n, 6n], True{}) : Cr.Cir.Stmt}
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.switch(Mc.M.sub(Mc.M.g(0n), Mc.M.c(1)), sw_cases, Mc.M.set(5n, Mc.M.c(4))), st,
       st2 => {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
         SS.DispatchPost.of(U32.to_nat(Lg.St.reg(st2, 5n)), x, meta, 7n, k, Lg.St.reg(st2, 6n), st, p_args, rs_caller, sp, fs, bd, st2)):
  (+fidx, (+efidx, +epick)) = pk
  +efidx_eq : {U32.to_nat(fidx) == U32.to_nat(U32.add(7, cid)) : Nat} =
    Equal.trans(Nat, U32.to_nat(fidx), 8n+idx, U32.to_nat(U32.add(7, cid)), efidx,
      Equal.sym(Nat, U32.to_nat(U32.add(7, cid)), 8n+idx, eidx_add))
  +hget_f2 : {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(fidx)) == Some{fn} : Maybe<&2, Cr.Cir.Func>} =
    %Equal.sym(Nat, U32.to_nat(fidx), U32.to_nat(U32.add(7, cid)), efidx_eq) :
      {List.get(&2, Cr.Cir.Func, R.Funcs(extra), _) == Some{fn} : Maybe<&2, Cr.Cir.Func>}
    hget_f
  Q_disp : Cr.Cir.State -> Type = st2 =>
    {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
    SS.DispatchPost.of(U32.to_nat(Lg.St.reg(st2, 5n)), x, meta, 7n, k, Lg.St.reg(st2, 6n), st, p_args, rs_caller, sp, fs, bd, st2)
  hcall = st.dispatch_call_fn(x, meta, extra, k, ar, qm, fidx, st, L, p_args, rs_caller, sp, fs, bd, fn,
    har_lo, har_hi, hpar, hh0, hn7, hget_f2, hfok, tb0, hfr, hvmf)
  st.exec.switch(x, bd, R.Funcs(extra), Mc.M.sub(Mc.M.g(0n), Mc.M.c(1)), sw_cases, Mc.M.set(5n, Mc.M.c(4)),
    st, U32.sub(cid, 1), Q_disp, st.eval_sub1(st, cid, hn7, hr0),
    %Equal.sym(Nat, Cr.Cir.br_table.target(List.length(&2, Cr.Cir.Stmt, sw_cases), U32.sub(cid, 1), 0n), idx, hbr_eq) :
      SS.Exec(x, bd, R.Funcs(extra), st.switch_pick(sw_cases, _, Mc.M.set(5n, Mc.M.c(4))), st, Q_disp)
    %Equal.sym(Cr.Cir.Stmt, st.switch_pick(sw_cases, idx, Mc.M.set(5n, Mc.M.c(4))),
      Mc.M.fn_call(fidx, Cg.Cg.dispatch_args(ar), [5n, 6n], True{}), epick) :
      SS.Exec(x, bd, R.Funcs(extra), _, st, Q_disp)
    hcall)

def st.make_dispatch_con_body(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +cfs1: List<&2, Cg.Cg.Compiled>,
  +st: Cr.Cir.State, +L: List<&2, U32>, +k: List<&2, Word(8n)>, +cid: U32, +ar: Nat, +qm: U32,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, 7n, st, L, List.append(&2, Hp.Rt, SS.ParamRts.go(st, p_args, 1n), rs_caller), sp, fs, []) == True{} : Bool},
  +hr0: {Lg.St.reg(st, 0n) == cid : U32},
  tb0: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(k, p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +hvmf: {SS.MetaPrimOkB(x, meta) && SS.RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  mres: &fn:Cr.Cir.Func ->
    {Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) == True{} : Bool} &
    {List.get(&2, Cg.Cg.Compiled, cfs1, U32.to_nat(U32.sub(cid, 1))) == Some{Cg.Cg.Compiled{fn, ar}} : Maybe<&2, Cg.Cg.Compiled>} &
    {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) == Some{fn} : Maybe<&2, Cr.Cir.Func>} &
    {U32.to_nat(U32.add(7, cid)) == 8n+U32.to_nat(U32.sub(cid, 1)) : Nat} &
    SS.FuncOk(x, meta, extra, fn, k, ar, qm)
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.switch(Mc.M.sub(Mc.M.g(0n), Mc.M.c(1)), Cg.Cg.dispatch_cases(cfs1, 8), Mc.M.set(5n, Mc.M.c(4))), st,
       st2 => {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
         SS.DispatchPost.of(U32.to_nat(Lg.St.reg(st2, 5n)), x, meta, 7n, k, Lg.St.reg(st2, 6n), st, p_args, rs_caller, sp, fs, bd, st2)):
  (+fn, m1) = mres
  (har0, m2) = m1
  (hget_c0, m3) = m2
  (hget_f0, m4) = m3
  (eidx_add0, hfok) = m4
  +har : {Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) == True{} : Bool} = har0
  +hget_c : {List.get(&2, Cg.Cg.Compiled, cfs1, U32.to_nat(U32.sub(cid, 1))) == Some{Cg.Cg.Compiled{fn, ar}} : Maybe<&2, Cg.Cg.Compiled>} = hget_c0
  +hget_f : {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(U32.add(7, cid))) == Some{fn} : Maybe<&2, Cr.Cir.Func>} = hget_f0
  +eidx_add : {U32.to_nat(U32.add(7, cid)) == 8n+U32.to_nat(U32.sub(cid, 1)) : Nat} = eidx_add0
  +sw_cases = Cg.Cg.dispatch_cases(cfs1, 8)
  +har_lo = K.bool.and_l(Nat.is_ge(ar, 1n), Nat.is_le(ar, 4n), har)
  +har_hi = K.bool.and_r(Nat.is_ge(ar, 1n), Nat.is_le(ar, 4n), har)
  +hn7 = st.cgh_nregs(x, meta, 7n, st, L, List.append(&2, Hp.Rt, SS.ParamRts.go(st, p_args, 1n), rs_caller), sp, fs, [], hh0)
  +idx = U32.to_nat(U32.sub(cid, 1))
  +hidx_lt_c = st.list_get_lt(Cg.Cg.Compiled, cfs1, idx, Cg.Cg.Compiled{fn, ar}, hget_c)
  +hidx_lt_sw : {Nat.is_lt(idx, List.length(&2, Cr.Cir.Stmt, sw_cases)) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, Cr.Cir.Stmt, sw_cases), List.length(&2, Cg.Cg.Compiled, cfs1),
      st.dispatch_cases_len(cfs1, 8)) : {Nat.is_lt(idx, _) == True{} : Bool}
    hidx_lt_c
  +hbr_eq : {Cr.Cir.br_table.target(List.length(&2, Cr.Cir.Stmt, sw_cases), U32.sub(cid, 1), 0n) == idx : Nat} =
    Equal.trans(Nat, Cr.Cir.br_table.target(List.length(&2, Cr.Cir.Stmt, sw_cases), U32.sub(cid, 1), 0n),
      Nat.add(idx, 0n), idx,
      st.br_table_target_hit(List.length(&2, Cr.Cir.Stmt, sw_cases), U32.sub(cid, 1), 0n, idx, {==}, hidx_lt_sw),
      st.nat_add_zero(idx))
  +h8lt : {Nat.is_lt(8n+idx, N.D(32n, 1n)) == True{} : Bool} =
    %eidx_add : {Nat.is_lt(_, N.D(32n, 1n)) == True{} : Bool}
    st.u32_to_nat_lt(U32.add(7, cid))
  +e8 : {8n+idx == Nat.add(U32.to_nat(8), idx) : Nat} = {==}
  +h8lt2 : {Nat.is_lt(Nat.add(U32.to_nat(8), idx), N.D(32n, 1n)) == True{} : Bool} =
    %e8 : {Nat.is_lt(_, N.D(32n, 1n)) == True{} : Bool}
    h8lt
  st.make_dispatch_con_pick(x, meta, extra, cfs1, sw_cases, st, L, k, cid, ar, qm, p_args, rs_caller, sp, fs, bd, fn, idx,
    har_lo, har_hi, hpar, hh0, hn7, hr0, hget_f, eidx_add, hbr_eq, hfok, tb0, hfr, hvmf,
    st.dispatch_cases_pick(cfs1, idx, 8, Mc.M.set(5n, Mc.M.c(4)), fn, ar, hget_c, h8lt2))

def st.make_dispatch_spec(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +cg: Mc.Img.Trie,
  cfs: List<&2, Cg.Cg.Compiled>,
  hmap: DispatchMapOk(x, meta, extra, cg, cfs)
) -> SS.DispatchSpec(x, meta, extra, cg, Cg.Cg.make_dispatch(cfs)):
  match cfs:
    case Nil{}:
      ({==}, ({==}, ({==},
        st => L => k => cid => ar => qm => p_args => rs_caller => sp => fs => bd => hpre => hh0 => tb0 => hfr => hvmf =>
          +p1 = K.bool.and_l(U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(cg, k))) &&
            Nat.is_eq(ar, Cg.Cg.info.arity(Mc.Img.trie.find(cg, k))) && U32.is_eq(qm, Cg.Cg.info.qmask(Mc.Img.trie.find(cg, k))) &&
            U32.is_eq(Lg.St.reg(st, 0n), cid), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), hpre)
          +hkey = K.bool.and_l(U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(cg, k))) &&
            Nat.is_eq(ar, Cg.Cg.info.arity(Mc.Img.trie.find(cg, k))) && U32.is_eq(qm, Cg.Cg.info.qmask(Mc.Img.trie.find(cg, k))),
            U32.is_eq(Lg.St.reg(st, 0n), cid), p1)
          st.make_dispatch_nil_body(x, meta, extra, st, k, cid, ar, qm, p_args, rs_caller, sp, fs, bd,
            hmap(k, cid, ar, qm, hkey)))))
    case Con{+c0, +crest}:
      +cfs1 : List<&2, Cg.Cg.Compiled> = Con{c0, crest}
      ({==}, ({==}, ({==},
        st => L => k => cid => ar => qm => p_args => rs_caller => sp => fs => bd => hpre => hh0 => tb0 => hfr => hvmf =>
          +hp : {U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(cg, k))) &&
            Nat.is_eq(ar, Cg.Cg.info.arity(Mc.Img.trie.find(cg, k))) && U32.is_eq(qm, Cg.Cg.info.qmask(Mc.Img.trie.find(cg, k))) &&
            U32.is_eq(Lg.St.reg(st, 0n), cid) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool} = hpre
          +p1 = K.bool.and_l(U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(cg, k))) &&
            Nat.is_eq(ar, Cg.Cg.info.arity(Mc.Img.trie.find(cg, k))) && U32.is_eq(qm, Cg.Cg.info.qmask(Mc.Img.trie.find(cg, k))) &&
            U32.is_eq(Lg.St.reg(st, 0n), cid), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), hp)
          +hpar = K.bool.and_r(U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(cg, k))) &&
            Nat.is_eq(ar, Cg.Cg.info.arity(Mc.Img.trie.find(cg, k))) && U32.is_eq(qm, Cg.Cg.info.qmask(Mc.Img.trie.find(cg, k))) &&
            U32.is_eq(Lg.St.reg(st, 0n), cid), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), hp)
          +hkey = K.bool.and_l(U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(cg, k))) &&
            Nat.is_eq(ar, Cg.Cg.info.arity(Mc.Img.trie.find(cg, k))) && U32.is_eq(qm, Cg.Cg.info.qmask(Mc.Img.trie.find(cg, k))),
            U32.is_eq(Lg.St.reg(st, 0n), cid), p1)
          +hr0 = st.u32_eq_ok(Lg.St.reg(st, 0n), cid,
            K.bool.and_r(U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(cg, k))) &&
              Nat.is_eq(ar, Cg.Cg.info.arity(Mc.Img.trie.find(cg, k))) && U32.is_eq(qm, Cg.Cg.info.qmask(Mc.Img.trie.find(cg, k))),
              U32.is_eq(Lg.St.reg(st, 0n), cid), p1))
          st.make_dispatch_con_body(x, meta, extra, cfs1, st, L, k, cid, ar, qm, p_args, rs_caller, sp, fs, bd,
            hpar, hh0, hr0, tb0, hfr, hvmf, hmap(k, cid, ar, qm, hkey)))))

def st.make_dispatch_ok(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie, +cfs: List<&2, Cg.Cg.Compiled>,
  hmap: DispatchMapOk(x, meta, Con{Cg.Cg.make_dispatch(cfs), Cg.Cg.extract_funcs(cfs)}, cg, cfs)
) -> SS.DispatchOk(x, meta, Con{Cg.Cg.make_dispatch(cfs), Cg.Cg.extract_funcs(cfs)}, cg):
  (Cg.Cg.make_dispatch(cfs), ({==},
    st.make_dispatch_spec(x, meta, Con{Cg.Cg.make_dispatch(cfs), Cg.Cg.extract_funcs(cfs)}, cg, cfs, hmap)))

