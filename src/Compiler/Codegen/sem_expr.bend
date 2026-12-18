# compiler: semantic simulation of Codegen expressions (Cg.expr)
# ==============================================================
#
# Proves:
#   1. Unified Exec combinators (safe + total/memory-bounded) for nop, set,
#      seq, if, when, seq_if, switch, call, and while.
#   2. Eval / Eval.peak / Steps0B / Steps1B / TermBound / Eval.stuck meta-theory
#      (transitivity, determinism, prefix-dropping, evaluation contexts).
#   3. Codegen-aware heap & frame helpers (StripMeta bridge to Machine/routines
#      and Codegen/sem_prims).
#   4. Main simulation theorems for Cg.expr (ETask.expr and ETask.args).

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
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
import ../Machine/am/impl.bend as AP
import ../Machine/heap/spec.bend as Hp
import ../Machine/heap/count.bend as HpC
import ../Machine/image/spec.bend as I
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./spec.bend as CS
import ./sem_spec.bend as SS
import ./sem_image.bend as Img
import ../Machine/routines/prims.bend as RP
import ./sem_vm.bend as VM
import ./sem_bridge.bend as SBr
import ./sem_vm_make.bend as VMK
import ./sem_unit_root.bend as UR
import ./sem_bit_root.bend as SBR

# =============================================================================
# Section 0: Small Bool & Nat Utilities
# =============================================================================

def se.nat_le_zero(a: Nat) -> {Nat.is_le(0n, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def se.nat_le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      se.nat_le_refl(p)

def se.nat_le_trans(a: Nat, +b: Nat, +c: Nat,
  +h1: {Nat.is_le(a, b) == True{} : Bool}, +h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ _:
      se.nat_le_zero(c)
    case 1n+ap 0n _:
      K.bool.ff({Nat.is_le(1n+ap, c) == True{} : Bool}, h1)
    case 1n+_ 1n+_ 0n:
      K.bool.ff({False{} == True{} : Bool}, h2)
    case 1n+ap 1n+bp 1n+cp:
      se.nat_le_trans(ap, bp, cp, h1, h2)

def se.nat_lt_of_succ_le(a: Nat, b: Nat, +h: {Nat.is_le(1n+a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      h
    case 1n+ap 1n+bp:
      se.nat_lt_of_succ_le(ap, bp, h)

def se.nat_succ_le_of_lt(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_le(1n+a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+bp:
      se.nat_le_zero(bp)
    case 1n+_ 0n:
      h
    case 1n+ap 1n+bp:
      se.nat_succ_le_of_lt(ap, bp, h)

def se.nat_le_add_r(a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      se.nat_le_zero(b)
    case 1n+p:
      se.nat_le_add_r(p, b)

def se.nat_add_le_l(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_le(Nat.add(a, b), c) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  se.nat_le_trans(a, Nat.add(a, b), c, se.nat_le_add_r(a, b), h)

def se.nat_le_succ_r(a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+ap 0n:
      K.bool.ff({Nat.is_le(1n+ap, 1n) == True{} : Bool}, h)
    case 1n+ap 1n+bp:
      se.nat_le_succ_r(ap, bp, h)

def se.nat_le_add_l(a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      se.nat_le_refl(b)
    case 1n+p:
      +q = p
      se.nat_le_succ_r(b, Nat.add(q, b), se.nat_le_add_l(q, b))

def se.nat_le_add_both(a: Nat, +b: Nat, +c: Nat, +d: Nat,
  +h1: {Nat.is_le(a, b) == True{} : Bool}, +h2: {Nat.is_le(c, d) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      h2
    case 0n 1n+bp:
      se.nat_le_succ_r(c, Nat.add(bp, d), se.nat_le_add_both(0n, bp, c, d, se.nat_le_zero(bp), h2))
    case 1n+ap 0n:
      K.bool.ff({Nat.is_le(1n+Nat.add(ap, c), d) == True{} : Bool}, h1)
    case 1n+ap 1n+bp:
      se.nat_le_add_both(ap, bp, c, d, h1, h2)

def se.nat_sub_add(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+ap 0n:
      K.bool.ff({1n+Nat.add(ap, 0n) == 0n : Nat}, h)
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(ap, Nat.sub(bp, ap)), bp, se.nat_sub_add(ap, bp, h))

def se.nat_sub_zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def se.nat_sub_mono_l(a: Nat, b: Nat, c: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(a, c), Nat.sub(b, c)) == True{} : Bool}:
  match a b c:
    case +a0 +b0 0n:
      %Equal.sym(Nat, Nat.sub(a0, 0n), a0, se.nat_sub_zero(a0)) : {Nat.is_le(_, Nat.sub(b0, 0n)) == True{} : Bool}
      %Equal.sym(Nat, Nat.sub(b0, 0n), b0, se.nat_sub_zero(b0)) : {Nat.is_le(a0, _) == True{} : Bool}
      h
    case 0n +b0 1n+cp:
      se.nat_le_zero(Nat.sub(b0, 1n+cp))
    case 1n+ap 0n 1n+cp:
      K.bool.ff({Nat.is_le(Nat.sub(1n+ap, 1n+cp), 0n) == True{} : Bool}, h)
    case 1n+ap 1n+bp 1n+cp:
      se.nat_sub_mono_l(ap, bp, cp, h)

def se.nat_add_assoc(a: Nat, +b: Nat, +c: Nat) ->
  {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), se.nat_add_assoc(p, b, c))

def se.nat_add_zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 0n), p, se.nat_add_zero(p))

def se.nat_sub_add_cancel(a: Nat, b: Nat) -> {Nat.sub(Nat.add(a, b), a) == b : Nat}:
  match a:
    case 0n:
      se.nat_sub_zero(b)
    case 1n+p:
      se.nat_sub_add_cancel(p, b)

# =============================================================================
# Section 1: Unified Exec Combinators (Bound.any{} & Bound.fin{n, s, cap})
# =============================================================================

# Budget-compatibility predicate for lifting Lg.Tot.go into SS.Exec
def BdLe(+x: Hp.Cx, +b0: Nat, bd: SS.Bound) -> Type:
  match bd:
    case SS.Bound.any{}:
      Unit
    case SS.Bound.fin{_, _, +cap}:
      {Nat.is_le(b0, I.Cells.bytes(Hp.Cx.fi(x), cap)) == True{} : Bool}

def se.safe.of_ok(o: Cr.Cir.Out, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type,
  ok: Lg.Ok(o, lim, b, Q, Lg.No)) -> SS.Safe.ok(o, Q):
  match o:
    case Cr.Cir.Out.next{_}:
      ok
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      ok
    case Cr.Cir.Out.halt{_, _}:
      ok
    case Cr.Cir.Out.trap{}:
      ok

def se.safe.of_or(+o: Cr.Cir.Out, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type,
  h: Or({o == Cr.Cir.Out.not_done{} : Cr.Cir.Out}, Lg.Ok(o, lim, b, Q, Lg.No))) -> SS.Safe.ok(o, Q):
  match h:
    case Inl{end}:
      %Equal.sym(Cr.Cir.Out, o, Cr.Cir.Out.not_done{}, end) : SS.Safe.ok(_, Q)
      Unit{}
    case Inr{ok}:
      se.safe.of_ok(o, lim, b, Q, ok)

def se.safe.of_tot(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, t: Lg.Tot.go(funcs, True{}, s, st, b, Q, Lg.No), +fuel: Nat) ->
  SS.Safe.ok(Cr.Cir.exec.go(fuel, funcs, True{}, s, st), Q):
  se.safe.of_or(Cr.Cir.exec.go(fuel, funcs, True{}, s, st), Lg.Lim(st), b, Q,
    Lg.tot.any.go(funcs, True{}, s, st, b, Q, Lg.No, t, fuel))

def se.exec.of_tot(+x: Hp.Cx, bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b0: Nat, -Q: Cr.Cir.State -> Type,
  hb: BdLe(x, b0, bd), t: Lg.Tot.go(funcs, True{}, s, st, b0, Q, Lg.No)) ->
  SS.Exec(x, bd, funcs, s, st, Q):
  match bd:
    case SS.Bound.any{}:
      fuel => se.safe.of_tot(funcs, s, st, b0, Q, t, fuel)
    case SS.Bound.fin{_, _, +cap}:
      Lg.tot.wk.go(funcs, True{}, s, st, b0, I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Q, Lg.No, Lg.No,
        hb, _ => q => q, _ => _ => e => e, t)

def se.safe.wk_out(o: Cr.Cir.Out, -Q1: Cr.Cir.State -> Type, -Q2: Cr.Cir.State -> Type,
  f: @st:Cr.Cir.State -> Q1(st) -> Q2(st), h: SS.Safe.ok(o, Q1)) -> SS.Safe.ok(o, Q2):
  match o:
    case Cr.Cir.Out.next{st}:
      f(st, h)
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

def se.exec.wk(+x: Hp.Cx, bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt,
  +st: Cr.Cir.State, -Q1: Cr.Cir.State -> Type, -Q2: Cr.Cir.State -> Type,
  f: @st2:Cr.Cir.State -> Q1(st2) -> Q2(st2), h: SS.Exec(x, bd, funcs, s, st, Q1)) ->
  SS.Exec(x, bd, funcs, s, st, Q2):
  match bd:
    case SS.Bound.any{}:
      fuel => se.safe.wk_out(Cr.Cir.exec.go(fuel, funcs, True{}, s, st), Q1, Q2, f, h(fuel))
    case SS.Bound.fin{_, _, +cap}:
      Lg.tot.wk.go(funcs, True{}, s, st, I.Cells.bytes(Hp.Cx.fi(x), cap), I.Cells.bytes(Hp.Cx.fi(x), cap),
        Q1, Q2, Lg.No, Lg.No, se.nat_le_refl(I.Cells.bytes(Hp.Cx.fi(x), cap)), f, _ => _ => e => e, h)

def se.exec.nop.fuel(fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.nop(), st) == Cr.Cir.Out.next{st} : Cr.Cir.Out}:
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

def se.exec.nop(+x: Hp.Cx, bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State,
  -Q: Cr.Cir.State -> Type, q: Q(st)) -> SS.Exec(x, bd, funcs, Mc.M.nop(), st, Q):
  match bd:
    case SS.Bound.any{}:
      fuel =>
        %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.nop(), st),
          Cr.Cir.Out.next{st}, se.exec.nop.fuel(fuel, funcs, st)) : SS.Safe.ok(_, Q)
        q
    case SS.Bound.fin{_, _, _}:
      (0n, q)

def se.exec.set.ok(+r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +v: U32,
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

def se.exec.set.fuel(fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.set{r, e}, st) == Cr.Cir.exec.set(r, Cr.Cir.eval.in(True{}, e, st), st) : Cr.Cir.Out}:
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

def se.exec.set(+x: Hp.Cx, bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr,
  +st: Cr.Cir.State, +v: U32, -Q: Cr.Cir.State -> Type,
  +he: {Cr.Cir.eval.in(True{}, e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  q: Q(Lg.St.set(st, r, v))) -> SS.Exec(x, bd, funcs, Cr.Cir.Stmt.set{r, e}, st, Q):
  match bd:
    case SS.Bound.any{}:
      +es = se.exec.set.ok(r, e, st, v, he, hr)
      fuel =>
        %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.set{r, e}, st),
          Cr.Cir.Out.next{Lg.St.set(st, r, v)},
          Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.set{r, e}, st),
            Cr.Cir.exec.set(r, Cr.Cir.eval.in(True{}, e, st), st), Cr.Cir.Out.next{Lg.St.set(st, r, v)},
            se.exec.set.fuel(fuel, funcs, r, e, st), es)) : SS.Safe.ok(_, Q)
        q
    case SS.Bound.fin{_, _, +cap}:
      +es = se.exec.set.ok(r, e, st, v, he, hr)
      (0n,
        %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.set(r, Cr.Cir.eval.in(True{}, e, st), st),
          Cr.Cir.Out.next{Lg.St.set(st, r, v)}, es) : Lg.Ok(_, Lg.Lim(st), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No)
        q)

def se.safe.seq_out(o: Cr.Cir.Out, +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +b: Cr.Cir.Stmt,
  -Q: Cr.Cir.State -> Type,
  h: SS.Safe.ok(o, st1 => @+f:Nat -> SS.Safe.ok(Cr.Cir.exec.go(f, funcs, True{}, b, st1), Q))) ->
  SS.Safe.ok(Cr.Cir.exec.then(o, st1 => Cr.Cir.exec.go(fuel, funcs, True{}, b, st1)), Q):
  match o:
    case Cr.Cir.Out.next{st1}:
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

def se.exec.seq_fuel(fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +a: Cr.Cir.Stmt, +b: Cr.Cir.Stmt, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.seq{a, b}, st) ==
    Cr.Cir.exec.then(Cr.Cir.exec.go(fuel, funcs, True{}, a, st), st1 => Cr.Cir.exec.go(fuel, funcs, True{}, b, st1)) : Cr.Cir.Out}:
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

def se.exec.seq(+x: Hp.Cx, bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +a: Cr.Cir.Stmt, +b: Cr.Cir.Stmt,
  +st: Cr.Cir.State, -Q: Cr.Cir.State -> Type,
  h: SS.Exec(x, bd, funcs, a, st, st1 => SS.Exec(x, bd, funcs, b, st1, Q))) ->
  SS.Exec(x, bd, funcs, Cr.Cir.Stmt.seq{a, b}, st, Q):
  match bd:
    case SS.Bound.any{}:
      fuel =>
        %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.seq{a, b}, st),
          Cr.Cir.exec.then(Cr.Cir.exec.go(fuel, funcs, True{}, a, st), st1 => Cr.Cir.exec.go(fuel, funcs, True{}, b, st1)),
          se.exec.seq_fuel(fuel, funcs, a, b, st)) : SS.Safe.ok(_, Q)
        se.safe.seq_out(Cr.Cir.exec.go(fuel, funcs, True{}, a, st), fuel, funcs, b, Q, h(fuel))
    case SS.Bound.fin{_, _, +cap}:
      Lg.tot.seq.go(funcs, True{}, a, b, st, I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No, h)

def se.safe.no_br(o: Cr.Cir.Out, -Q: Cr.Cir.State -> Type, h: SS.Safe.ok(o, Q)) ->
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

def se.exec.if_fuel(fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt,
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

def se.safe.if_pick(z: Bool, +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt,
  +st: Cr.Cir.State, -Q: Cr.Cir.State -> Type,
  h: SS.Safe.ok(Cr.Cir.exec.go(fuel, funcs, True{}, Bool.pick(Cr.Cir.Stmt, z, e, t), st), Q)) ->
  SS.Safe.ok(Cr.Cir.exec.no_br(Cr.Cir.exec.if.of(z, _ => Cr.Cir.exec.go(fuel, funcs, True{}, t, st),
    _ => Cr.Cir.exec.go(fuel, funcs, True{}, e, st))), Q):
  match z:
    case True{}:
      se.safe.no_br(Cr.Cir.exec.go(fuel, funcs, True{}, e, st), Q, h)
    case False{}:
      se.safe.no_br(Cr.Cir.exec.go(fuel, funcs, True{}, t, st), Q, h)

def se.exec.if(+x: Hp.Cx, bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr,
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
          se.exec.if_fuel(fuel, funcs, c, t, e, st)) : SS.Safe.ok(_, Q)
        %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, c, st), Some{v}, he) :
          SS.Safe.ok(Cr.Cir.exec.no_br(Cr.Cir.exec.if(_,
            _ => Cr.Cir.exec.go(fuel, funcs, True{}, t, st),
            _ => Cr.Cir.exec.go(fuel, funcs, True{}, e, st))), Q)
        se.safe.if_pick(U32.is_zero(v), fuel, funcs, t, e, st, Q, h(fuel))
    case SS.Bound.fin{_, _, +cap}:
      Lg.tot.if.go(funcs, True{}, c, t, e, st, I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No, v, he, h)

def se.exec.when.pick(b: Bool, +x: Hp.Cx, +bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>,
  +body: Cr.Cir.Stmt, +st: Cr.Cir.State, -Q: Cr.Cir.State -> Type) ->
  Bool.pick(Type, b, Q(st), SS.Exec(x, bd, funcs, body, st, Q)) ->
  SS.Exec(x, bd, funcs, Bool.pick(Cr.Cir.Stmt, b, Mc.M.nop(), body), st, Q):
  match b:
    case True{}:
      h => se.exec.nop(x, bd, funcs, st, Q, h)
    case False{}:
      h => h

def se.exec.when(+x: Hp.Cx, +bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr,
  +body: Cr.Cir.Stmt, +st: Cr.Cir.State, +v: U32, -Q: Cr.Cir.State -> Type,
  +he: {Cr.Cir.eval.in(True{}, c, st) == Some{v} : Maybe<&2, U32>},
  h: Bool.pick(Type, U32.is_zero(v), Q(st), SS.Exec(x, bd, funcs, body, st, Q))) ->
  SS.Exec(x, bd, funcs, Mc.M.when(c, body), st, Q):
  se.exec.if(x, bd, funcs, c, body, Mc.M.nop(), st, v, Q, he,
    se.exec.when.pick(U32.is_zero(v), x, bd, funcs, body, st, Q, h))

def se.eval_eq0(+st: Cr.Cir.State, +r: Nat, +v: U32,
  +hr: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.g(r), Mc.M.c(0)), st) == Some{Bool.to_u32(U32.is_eq(v, 0))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, r), Some{v}, hr) :
    {Cr.Cir.eval.op(Cr.Cir.Op.eq{}, _, Some{0}) == Some{Bool.to_u32(U32.is_eq(v, 0))} : Maybe<&2, U32>}
  {==}

def se.exec.seq_if.pick(b: Bool, +x: Hp.Cx, +bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>,
  +s2: Cr.Cir.Stmt, +st1: Cr.Cir.State, -Q2: Cr.Cir.State -> Type) ->
  Bool.pick(Type, b, SS.Exec(x, bd, funcs, s2, st1, Q2), Q2(st1)) ->
  Bool.pick(Type, U32.is_zero(Bool.to_u32(b)), Q2(st1), SS.Exec(x, bd, funcs, s2, st1, Q2)):
  match b:
    case True{}:
      h => h
    case False{}:
      h => h

def se.exec.seq_if.when(+x: Hp.Cx, +bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +k: Nat,
  +s2: Cr.Cir.Stmt, +st1: Cr.Cir.State, -Q2: Cr.Cir.State -> Type,
  res: &v:U32 -> {Lg.Reg(st1, Cg.Cg.r.st(k)) == Some{v} : Maybe<&2, U32>} &
    Bool.pick(Type, U32.is_zero(v), SS.Exec(x, bd, funcs, s2, st1, Q2), Q2(st1))) ->
  SS.Exec(x, bd, funcs, Mc.M.when(Mc.M.eq(Mc.M.g(Cg.Cg.r.st(k)), Mc.M.c(0)), s2), st1, Q2):
  (+v, p1) = res
  (+hv, h) = p1
  se.exec.when(x, bd, funcs, Mc.M.eq(Mc.M.g(Cg.Cg.r.st(k)), Mc.M.c(0)), s2, st1,
    Bool.to_u32(U32.is_eq(v, 0)), Q2, se.eval_eq0(st1, Cg.Cg.r.st(k), v, hv),
    se.exec.seq_if.pick(U32.is_zero(v), x, bd, funcs, s2, st1, Q2, h))

def se.exec.seq_if(can_fail: Bool, +x: Hp.Cx, +bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +k: Nat,
  +s1: Cr.Cir.Stmt, +s2: Cr.Cir.Stmt, +st: Cr.Cir.State,
  -Q1: Cr.Cir.State -> Type, -Q2: Cr.Cir.State -> Type,
  t1: SS.Exec(x, bd, funcs, s1, st, Q1),
  cont: @st1:Cr.Cir.State -> Q1(st1) ->
    Bool.pick(Type, can_fail,
      &v:U32 -> {Lg.Reg(st1, Cg.Cg.r.st(k)) == Some{v} : Maybe<&2, U32>} &
        Bool.pick(Type, U32.is_zero(v), SS.Exec(x, bd, funcs, s2, st1, Q2), Q2(st1)),
      SS.Exec(x, bd, funcs, s2, st1, Q2))) ->
  SS.Exec(x, bd, funcs, Cg.Cg.seq_if(can_fail, k, s1, s2), st, Q2):
  match can_fail:
    case False{}:
      se.exec.seq(x, bd, funcs, s1, s2, st, Q2, se.exec.wk(x, bd, funcs, s1, st, Q1, st1 => SS.Exec(x, bd, funcs, s2, st1, Q2), cont, t1))
    case True{}:
      se.exec.seq(x, bd, funcs, s1, Mc.M.when(Mc.M.eq(Mc.M.g(Cg.Cg.r.st(k)), Mc.M.c(0)), s2), st, Q2,
        se.exec.wk(x, bd, funcs, s1, st, Q1,
          st1 => SS.Exec(x, bd, funcs, Mc.M.when(Mc.M.eq(Mc.M.g(Cg.Cg.r.st(k)), Mc.M.c(0)), s2), st1, Q2),
          +st1 => q1 => se.exec.seq_if.when(x, bd, funcs, k, s2, st1, Q2, cont(st1, q1)),
          t1))

# =============================================================================
# Section 2: Eval / Eval.peak / Steps0B / Steps1B / TermBound / Eval.stuck
# =============================================================================

def se.is_some_term(m: Maybe<Bk.Term>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def se.eval_run.add(m: Nat, +n: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>, +u: Bk.Term,
  +h: {El.Eval.run(m, ds, r) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.run(Nat.add(m, n), ds, r) == El.Eval.steps(n, ds, u) : Maybe<Bk.Term>}:
  match m r:
    case 0n None{}:
      K.bool.ff({El.Eval.run(n, ds, None{}) == El.Eval.steps(n, ds, u) : Maybe<Bk.Term>},
        Equal.cong(Maybe<Bk.Term>, Bool, z => se.is_some_term(z), None{}, Some{u}, h))
    case 0n Some{+t}:
      +et : {t == u : Bk.Term} = Equal.cong(Maybe<Bk.Term>, Bk.Term, z => Maybe.default(&1, Bk.Term, z, u), Some{t}, Some{u}, h)
      %Equal.sym(Bk.Term, t, u, et) : {El.Eval.run(n, ds, Some{_}) == El.Eval.run(n, ds, Some{u}) : Maybe<Bk.Term>}
      {==}
    case 1n+_ None{}:
      K.bool.ff({None{} == El.Eval.steps(n, ds, u) : Maybe<Bk.Term>},
        Equal.cong(Maybe<Bk.Term>, Bool, z => se.is_some_term(z), None{}, Some{u}, h))
    case 1n+p Some{+t}:
      se.eval_run.add(p, n, ds, El.Eval.step(ds, t), u, h)

def se.eval_steps.add(+m: Nat, +n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +v: Bk.Term,
  +h1: {El.Eval.steps(m, ds, t) == Some{u} : Maybe<Bk.Term>},
  +h2: {El.Eval.steps(n, ds, u) == Some{v} : Maybe<Bk.Term>}) ->
  {El.Eval.steps(Nat.add(m, n), ds, t) == Some{v} : Maybe<Bk.Term>}:
  Equal.trans(Maybe<Bk.Term>, El.Eval.run(Nat.add(m, n), ds, Some{t}), El.Eval.steps(n, ds, u), Some{v},
    se.eval_run.add(m, n, ds, Some{t}, u, h1), h2)

def se.eval_peak.head_size(n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +s: Nat,
  +h: {SS.Eval.peak(ds, n, t, u, s) == True{} : Bool}) ->
  {Nat.is_le(Pg.Term.size(t), s) == True{} : Bool}:
  match n:
    case 0n:
      K.bool.and_l(Nat.is_le(Pg.Term.size(t), s), C.Term.is_eq(t, u), h)
    case 1n+p:
      K.bool.and_l(Nat.is_le(Pg.Term.size(t), s), SS.Eval.peak.step(El.Eval.step(ds, t), x => SS.Eval.peak(ds, p, x, u, s)), h)

def se.eval_peak.steps.go(m: Maybe<Bk.Term>, +p: Nat, +ds: List<&2, Bk.Def>, +u: Bk.Term, +s: Nat,
  +h: {SS.Eval.peak.step(m, t2 => SS.Eval.peak(ds, p, t2, u, s)) == True{} : Bool},
  rec: @+t2:Bk.Term -> {SS.Eval.peak(ds, p, t2, u, s) == True{} : Bool} -> {El.Eval.steps(p, ds, t2) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.run(p, ds, m) == Some{u} : Maybe<Bk.Term>}:
  match m:
    case None{}:
      K.bool.ff({El.Eval.run(p, ds, None{}) == Some{u} : Maybe<Bk.Term>}, h)
    case Some{t2}:
      rec(t2, h)

def se.eval_peak.steps(n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +s: Nat,
  +h: {SS.Eval.peak(ds, n, t, u, s) == True{} : Bool}) ->
  {El.Eval.steps(n, ds, t) == Some{u} : Maybe<Bk.Term>}:
  match n:
    case 0n:
      +eq = C.term.is_eq_ok(t, u, K.bool.and_r(Nat.is_le(Pg.Term.size(t), s), C.Term.is_eq(t, u), h))
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z}, t, u, eq)
    case 1n++p:
      +hs = K.bool.and_r(Nat.is_le(Pg.Term.size(t), s),
        SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, p, t2, u, s)), h)
      se.eval_peak.steps.go(El.Eval.step(ds, t), p, ds, u, s, hs, t2 => ht2 => se.eval_peak.steps(p, ds, t2, u, s, ht2))

def se.eval_peak.mono.go(m: Maybe<Bk.Term>, +p: Nat, +ds: List<&2, Bk.Def>, +u: Bk.Term, +s1: Nat, +s2: Nat,
  +h: {SS.Eval.peak.step(m, t2 => SS.Eval.peak(ds, p, t2, u, s1)) == True{} : Bool},
  rec: @+t2:Bk.Term -> {SS.Eval.peak(ds, p, t2, u, s1) == True{} : Bool} -> {SS.Eval.peak(ds, p, t2, u, s2) == True{} : Bool}) ->
  {SS.Eval.peak.step(m, t2 => SS.Eval.peak(ds, p, t2, u, s2)) == True{} : Bool}:
  match m:
    case None{}:
      h
    case Some{t2}:
      rec(t2, h)

def se.eval_peak.mono(n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +s1: Nat, +s2: Nat,
  +hs: {Nat.is_le(s1, s2) == True{} : Bool}, +h: {SS.Eval.peak(ds, n, t, u, s1) == True{} : Bool}) ->
  {SS.Eval.peak(ds, n, t, u, s2) == True{} : Bool}:
  match n:
    case 0n:
      K.bool.and_i(Nat.is_le(Pg.Term.size(t), s2), C.Term.is_eq(t, u),
        se.nat_le_trans(Pg.Term.size(t), s1, s2, K.bool.and_l(Nat.is_le(Pg.Term.size(t), s1), C.Term.is_eq(t, u), h), hs),
        K.bool.and_r(Nat.is_le(Pg.Term.size(t), s1), C.Term.is_eq(t, u), h))
    case 1n++p:
      +hsz = se.nat_le_trans(Pg.Term.size(t), s1, s2,
        K.bool.and_l(Nat.is_le(Pg.Term.size(t), s1), SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, p, t2, u, s1)), h), hs)
      +hr = K.bool.and_r(Nat.is_le(Pg.Term.size(t), s1), SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, p, t2, u, s1)), h)
      K.bool.and_i(Nat.is_le(Pg.Term.size(t), s2), SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, p, t2, u, s2)),
        hsz, se.eval_peak.mono.go(El.Eval.step(ds, t), p, ds, u, s1, s2, hr, t2 => ht2 => se.eval_peak.mono(p, ds, t2, u, s1, s2, hs, ht2)))

def se.eval_peak.trans.go(m: Maybe<Bk.Term>, +p: Nat, +n2: Nat, +ds: List<&2, Bk.Def>, +u: Bk.Term, +v: Bk.Term, +s: Nat,
  +hr: {SS.Eval.peak.step(m, t2 => SS.Eval.peak(ds, p, t2, u, s)) == True{} : Bool},
  rec: @+t2:Bk.Term -> {SS.Eval.peak(ds, p, t2, u, s) == True{} : Bool} -> {SS.Eval.peak(ds, Nat.add(p, n2), t2, v, s) == True{} : Bool}) ->
  {SS.Eval.peak.step(m, t2 => SS.Eval.peak(ds, Nat.add(p, n2), t2, v, s)) == True{} : Bool}:
  match m:
    case None{}:
      hr
    case Some{t2}:
      rec(t2, hr)

def se.eval_peak.trans(n1: Nat, +n2: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +v: Bk.Term, +s: Nat,
  +h1: {SS.Eval.peak(ds, n1, t, u, s) == True{} : Bool},
  +h2: {SS.Eval.peak(ds, n2, u, v, s) == True{} : Bool}) ->
  {SS.Eval.peak(ds, Nat.add(n1, n2), t, v, s) == True{} : Bool}:
  match n1:
    case 0n:
      +eq = C.term.is_eq_ok(t, u, K.bool.and_r(Nat.is_le(Pg.Term.size(t), s), C.Term.is_eq(t, u), h1))
      %Equal.sym(Bk.Term, t, u, eq) : {SS.Eval.peak(ds, n2, _, v, s) == True{} : Bool}
      h2
    case 1n++p:
      +hsz = K.bool.and_l(Nat.is_le(Pg.Term.size(t), s), SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, p, t2, u, s)), h1)
      +hr = K.bool.and_r(Nat.is_le(Pg.Term.size(t), s), SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, p, t2, u, s)), h1)
      K.bool.and_i(Nat.is_le(Pg.Term.size(t), s), SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, Nat.add(p, n2), t2, v, s)),
        hsz, se.eval_peak.trans.go(El.Eval.step(ds, t), p, n2, ds, u, v, s, hr, t2 => ht2 => se.eval_peak.trans(p, n2, ds, t2, u, v, s, ht2, h2)))

def se.eval_nf.no_step(m: Maybe<Bk.Term>, +h: {SS.Eval.is_nf.of(m) == True{} : Bool}) -> {m == None{} : Maybe<Bk.Term>}:
  match m:
    case None{}:
      {==}
    case Some{x}:
      K.bool.ff({Some{x} == None{} : Maybe<Bk.Term>}, h)

def se.eval_peak.drop.go(m: Maybe<Bk.Term>, +kp: Nat, +np: Nat, +ds: List<&2, Bk.Def>, +t2: Bk.Term, +nf: Bk.Term, +s: Nat,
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

def se.eval_run.none(kp: Nat, +ds: List<&2, Bk.Def>) -> {El.Eval.run(kp, ds, None{}) == None{} : Maybe<Bk.Term>}:
  match kp:
    case 0n:
      {==}
    case 1n+_:
      {==}

def se.eval_val.is_nf(+ds: List<&2, Bk.Def>, +t: Bk.Term,
  +hv: {El.Eval.vals(ds, t, False{}) == True{} : Bool}) -> {SS.Eval.is_nf(ds, t) == True{} : Bool}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, AP.am.ev.stops(ds, t, hv)) :
    {SS.Eval.is_nf.of(_) == True{} : Bool}
  {==}

# If t reaches normal form nf in n steps (peak <= s) and t steps in k steps to t2,
# then k <= n and t2 reaches nf in (n - k) steps (peak <= s).
def se.eval_peak.drop(k: Nat, +n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, +nf: Bk.Term, +s: Nat,
  +hnf: {SS.Eval.is_nf(ds, nf) == True{} : Bool},
  +hp: {SS.Eval.peak(ds, n, t, nf, s) == True{} : Bool},
  +hs: {El.Eval.steps(k, ds, t) == Some{t2} : Maybe<Bk.Term>}) ->
  {Nat.is_le(k, n) && SS.Eval.peak(ds, Nat.sub(n, k), t2, nf, s) == True{} : Bool}:
  match k n:
    case 0n _:
      +et : {t == t2 : Bk.Term} = Equal.cong(Maybe<Bk.Term>, Bk.Term, z => Maybe.default(&1, Bk.Term, z, t2), Some{t}, Some{t2}, hs)
      K.bool.and_i(Nat.is_le(0n, n), SS.Eval.peak(ds, Nat.sub(n, 0n), t2, nf, s), se.nat_le_zero(n),
        %et : {SS.Eval.peak(ds, Nat.sub(n, 0n), _, nf, s) == True{} : Bool}
        %Equal.sym(Nat, Nat.sub(n, 0n), n, se.nat_sub_zero(n)) : {SS.Eval.peak(ds, _, t, nf, s) == True{} : Bool}
        hp)
    case 1n++kp 0n:
      +eq = C.term.is_eq_ok(t, nf, K.bool.and_r(Nat.is_le(Pg.Term.size(t), s), C.Term.is_eq(t, nf), hp))
      +ens : {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>} =
        %Equal.sym(Bk.Term, t, nf, eq) : {El.Eval.step(ds, _) == None{} : Maybe<Bk.Term>}
        se.eval_nf.no_step(El.Eval.step(ds, nf), hnf)
      +hbad : {El.Eval.run(kp, ds, None{}) == Some{t2} : Maybe<Bk.Term>} =
        (%ens : {El.Eval.run(kp, ds, _) == Some{t2} : Maybe<Bk.Term>}; hs)
      +hnone = se.eval_run.none(kp, ds)
      K.bool.ff({False{} && SS.Eval.peak(ds, 0n, t2, nf, s) == True{} : Bool},
        Equal.cong(Maybe<Bk.Term>, Bool, z => se.is_some_term(z), None{}, Some{t2},
          Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(kp, ds, None{}), Some{t2},
            Equal.sym(Maybe<Bk.Term>, El.Eval.run(kp, ds, None{}), None{}, hnone), hbad)))
    case 1n++kp 1n++np:
      +hr = K.bool.and_r(Nat.is_le(Pg.Term.size(t), s), SS.Eval.peak.step(El.Eval.step(ds, t), x => SS.Eval.peak(ds, np, x, nf, s)), hp)
      se.eval_peak.drop.go(El.Eval.step(ds, t), kp, np, ds, t2, nf, s, hr, hs,
        x => hrx => hsx => se.eval_peak.drop(kp, np, ds, x, t2, nf, s, hnf, hrx, hsx))

# Steps0B / Steps1B / TermBound combinators
def se.steps0.refl(+ds: List<&2, Bk.Def>, +t: Bk.Term, bd: SS.Bound,
  tb: SS.TermBound(ds, t, bd)) -> SS.Steps0B(ds, t, t, bd):
  match bd tb:
    case SS.Bound.any{} _:
      (0n, {==})
    case SS.Bound.fin{+n, +s, _} tb1:
      (+k, p1) = tb1
      (+u, hp) = p1
      +hpk = K.bool.and_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, u, s),
        K.bool.and_l(Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, u, s), El.Eval.vals(ds, u, False{}), hp))
      +hsz = se.eval_peak.head_size(k, ds, t, u, s, hpk)
      (0n, K.bool.and_i(Nat.is_le(0n, n), SS.Eval.peak(ds, 0n, t, t, s), se.nat_le_zero(n),
        K.bool.and_i(Nat.is_le(Pg.Term.size(t), s), C.Term.is_eq(t, t), hsz, C.term.is_eq_refl(t))))

def se.steps0.of_1(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, bd: SS.Bound,
  h: SS.Steps1B(ds, t, u, bd)) -> SS.Steps0B(ds, t, u, bd):
  match bd h:
    case SS.Bound.any{} Tuple{+k, ek}:
      (1n+k, ek)
    case SS.Bound.fin{_, _, _} Tuple{+k, hk}:
      (1n+k, hk)

def se.steps1.of_step(+ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, bd: SS.Bound,
  +hst: {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>},
  tb: SS.TermBound(ds, t, bd)) -> SS.Steps1B(ds, t, t2, bd):
  match bd tb:
    case SS.Bound.any{} _:
      (0n,
        %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{t2}, hst) : {El.Eval.run(0n, ds, _) == Some{t2} : Maybe<Bk.Term>}
        {==})
    case SS.Bound.fin{+n, +s, _} tb1:
      (+k, p1) = tb1
      (+nf, hp) = p1
      +hp2 : {Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, nf, s) && El.Eval.vals(ds, nf, False{}) == True{} : Bool} = hp
      +h12 = K.bool.and_l(Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), hp2)
      +hkn = K.bool.and_l(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s), h12)
      +hpk = K.bool.and_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s), h12)
      +hv = K.bool.and_r(Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), hp2)
      +hnf = se.eval_val.is_nf(ds, nf, hv)
      +es1 : {El.Eval.steps(1n, ds, t) == Some{t2} : Maybe<Bk.Term>} =
        %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{t2}, hst) : {El.Eval.run(0n, ds, _) == Some{t2} : Maybe<Bk.Term>}
        {==}
      +hdr = se.eval_peak.drop(1n, k, ds, t, t2, nf, s, hnf, hpk, es1)
      +h1k = K.bool.and_l(Nat.is_le(1n, k), SS.Eval.peak(ds, Nat.sub(k, 1n), t2, nf, s), hdr)
      +hpk2 = K.bool.and_r(Nat.is_le(1n, k), SS.Eval.peak(ds, Nat.sub(k, 1n), t2, nf, s), hdr)
      +hsz1 = se.eval_peak.head_size(k, ds, t, nf, s, hpk)
      +hsz2 = se.eval_peak.head_size(Nat.sub(k, 1n), ds, t2, nf, s, hpk2)
      +hpeak1 : {SS.Eval.peak(ds, 1n, t, t2, s) == True{} : Bool} =
        K.bool.and_i(Nat.is_le(Pg.Term.size(t), s), SS.Eval.peak.step(El.Eval.step(ds, t), x => SS.Eval.peak(ds, 0n, x, t2, s)),
          hsz1,
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{t2}, hst) : {SS.Eval.peak.step(_, x => SS.Eval.peak(ds, 0n, x, t2, s)) == True{} : Bool}
          K.bool.and_i(Nat.is_le(Pg.Term.size(t2), s), C.Term.is_eq(t2, t2), hsz2, C.term.is_eq_refl(t2)))
      (0n, K.bool.and_i(Nat.is_le(1n, n), SS.Eval.peak(ds, 1n, t, t2, s), se.nat_le_trans(1n, k, n, h1k, hkn), hpeak1))

# Advance TermBound across 1+m steps: strictly decreases n in Bound.fin!
def se.termbound.step1(+ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, +n: Nat, +s: Nat, +cap: Nat,
  tb: SS.TermBound(ds, t, SS.Bound.fin{n, s, cap}),
  h1: SS.Steps1B(ds, t, t2, SS.Bound.fin{n, s, cap})) ->
  &m:Nat -> {Nat.is_lt(m, n) == True{} : Bool} & SS.TermBound(ds, t2, SS.Bound.fin{m, s, cap}):
  (+k, p1) = tb
  (+nf, hp) = p1
  (+j, hj) = h1
  +hp2 : {Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, nf, s) && El.Eval.vals(ds, nf, False{}) == True{} : Bool} = hp
  +h12 = K.bool.and_l(Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), hp2)
  +hkn = K.bool.and_l(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s), h12)
  +hpk = K.bool.and_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s), h12)
  +hv = K.bool.and_r(Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), hp2)
  +hnf = se.eval_val.is_nf(ds, nf, hv)
  +hjpk = K.bool.and_r(Nat.is_le(1n+j, n), SS.Eval.peak(ds, 1n+j, t, t2, s), hj)
  +es = se.eval_peak.steps(1n+j, ds, t, t2, s, hjpk)
  +hdr = se.eval_peak.drop(1n+j, k, ds, t, t2, nf, s, hnf, hpk, es)
  +hjk = K.bool.and_l(Nat.is_le(1n+j, k), SS.Eval.peak(ds, Nat.sub(k, 1n+j), t2, nf, s), hdr)
  +hpk2 = K.bool.and_r(Nat.is_le(1n+j, k), SS.Eval.peak(ds, Nat.sub(k, 1n+j), t2, nf, s), hdr)
  +m = Nat.sub(k, 1n+j)
  +hlt_k : {Nat.is_le(1n+m, k) == True{} : Bool} =
    %se.nat_sub_add(1n+j, k, hjk) : {Nat.is_le(1n+m, _) == True{} : Bool}
    se.nat_le_add_l(j, m)
  +hlt : {Nat.is_lt(m, n) == True{} : Bool} = se.nat_lt_of_succ_le(m, n, se.nat_le_trans(1n+m, k, n, hlt_k, hkn))
  (m, (hlt, (m, (nf, K.bool.and_i(Nat.is_le(m, m) && SS.Eval.peak(ds, m, t2, nf, s), El.Eval.vals(ds, nf, False{}),
    K.bool.and_i(Nat.is_le(m, m), SS.Eval.peak(ds, m, t2, nf, s), se.nat_le_refl(m), hpk2), hv)))))

# =============================================================================
# Section 1b: Switch, Call, and While Combinators for Exec
# =============================================================================

def se.switch.pick(cases: List<&2, Cr.Cir.Stmt>, d: Nat, other: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  match cases d:
    case Nil{} _:
      other
    case Con{s, _} 0n:
      s
    case Con{_, rest} 1n+p:
      se.switch.pick(rest, p, other)

def se.exec.arm_fuel(fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +inner: Cr.Cir.Stmt, +body: Cr.Cir.Stmt,
  +rem: Nat, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.arm{inner, body, rem}, st) ==
    Cr.Cir.exec.arm(Cr.Cir.exec.go(fuel, funcs, True{}, inner, st), rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, body, t)) : Cr.Cir.Out}:
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

def se.exec.switch_end_fuel(fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +inner: Cr.Cir.Stmt, +other: Cr.Cir.Stmt, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{inner, other}, st) ==
    Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, inner, st), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)) : Cr.Cir.Out}:
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

def se.exec.br_table_fuel(fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +e: Cr.Cir.Expr, +n: Nat, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.br_table{e, n}, st) ==
    Cr.Cir.exec.br_table(Cr.Cir.eval.in(True{}, e, st), n, st) : Cr.Cir.Out}:
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

# Pass-through of a non-next, non-br outcome through M.switch.wrap
def se.out.pass(o: Cr.Cir.Out) -> Bool:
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

def se.arm_pass(o: Cr.Cir.Out, +rem: Nat, run_body: Cr.Cir.State -> Cr.Cir.Out,
  +hp: {se.out.pass(o) == True{} : Bool}) -> {Cr.Cir.exec.arm(o, rem, run_body) == o : Cr.Cir.Out}:
  match o:
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.next{+st}:
      K.bool.ff({Cr.Cir.exec.arm(Cr.Cir.Out.next{st}, rem, run_body) == Cr.Cir.Out.next{st} : Cr.Cir.Out}, hp)
    case Cr.Cir.Out.br{+k, +st}:
      K.bool.ff({Cr.Cir.exec.arm(Cr.Cir.Out.br{k, st}, rem, run_body) == Cr.Cir.Out.br{k, st} : Cr.Cir.Out}, hp)

def se.wrap_pass(cases: List<&2, Cr.Cir.Stmt>, +inner: Cr.Cir.Stmt, +rem: Nat, +fuel: Nat,
  +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State, +o: Cr.Cir.Out,
  +hp: {se.out.pass(o) == True{} : Bool},
  +hi: {Cr.Cir.exec.go(fuel, funcs, True{}, inner, st) == o : Cr.Cir.Out}) ->
  {Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.switch.wrap(cases, inner, rem), st) == o : Cr.Cir.Out}:
  match cases:
    case Nil{}:
      hi
    case Con{+s, +rest}:
      +ha : {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.arm{inner, s, rem}, st) == o : Cr.Cir.Out} =
        Equal.trans(Cr.Cir.Out,
          Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.arm{inner, s, rem}, st),
          Cr.Cir.exec.arm(o, rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, s, t)), o,
          Equal.trans(Cr.Cir.Out,
            Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.arm{inner, s, rem}, st),
            Cr.Cir.exec.arm(Cr.Cir.exec.go(fuel, funcs, True{}, inner, st), rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, s, t)),
            Cr.Cir.exec.arm(o, rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, s, t)),
            se.exec.arm_fuel(fuel, funcs, inner, s, rem, st),
            Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm(z, rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, s, t)),
              Cr.Cir.exec.go(fuel, funcs, True{}, inner, st), o, hi)),
          se.arm_pass(o, rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, s, t), hp))
      se.wrap_pass(rest, Cr.Cir.Stmt.arm{inner, s, rem}, Nat.sub(rem, 1n), fuel, funcs, st, o, hp, ha)

# Bubbling br{len(cases), st2} through M.switch.wrap(cases, ...) gives br{0n, st2}
def se.wrap_bubble(cases: List<&2, Cr.Cir.Stmt>, +inner: Cr.Cir.Stmt, +rem: Nat, +fuel: Nat,
  +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +hi: {Cr.Cir.exec.go(fuel, funcs, True{}, inner, st) == Cr.Cir.Out.br{List.length(&2, Cr.Cir.Stmt, cases), st2} : Cr.Cir.Out}) ->
  {Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.switch.wrap(cases, inner, rem), st) == Cr.Cir.Out.br{0n, st2} : Cr.Cir.Out}:
  match cases:
    case Nil{}:
      hi
    case Con{+s, +rest}:
      +ha : {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.arm{inner, s, rem}, st) ==
          Cr.Cir.Out.br{List.length(&2, Cr.Cir.Stmt, rest), st2} : Cr.Cir.Out} =
        Equal.trans(Cr.Cir.Out,
          Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.arm{inner, s, rem}, st),
          Cr.Cir.exec.arm(Cr.Cir.exec.go(fuel, funcs, True{}, inner, st), rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, s, t)),
          Cr.Cir.Out.br{List.length(&2, Cr.Cir.Stmt, rest), st2},
          se.exec.arm_fuel(fuel, funcs, inner, s, rem, st),
          (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, inner, st),
            Cr.Cir.Out.br{1n+List.length(&2, Cr.Cir.Stmt, rest), st2}, hi) :
            {Cr.Cir.exec.arm(_, rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, s, t)) ==
              Cr.Cir.Out.br{List.length(&2, Cr.Cir.Stmt, rest), st2} : Cr.Cir.Out}; {==}))
      se.wrap_bubble(rest, Cr.Cir.Stmt.arm{inner, s, rem}, Nat.sub(rem, 1n), fuel, funcs, st, st2, ha)

def se.out.not_br(o: Cr.Cir.Out) -> Bool:
  match o:
    case Cr.Cir.Out.br{_, _}:
      False{}
    case _:
      True{}

def se.switch_end_pass(o: Cr.Cir.Out, run_other: Cr.Cir.State -> Cr.Cir.Out,
  +hp: {se.out.pass(o) == True{} : Bool}) -> {Cr.Cir.exec.switch_end(o, run_other) == o : Cr.Cir.Out}:
  match o:
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.next{+st}:
      K.bool.ff({Cr.Cir.exec.switch_end(Cr.Cir.Out.next{st}, run_other) == Cr.Cir.Out.next{st} : Cr.Cir.Out}, hp)
    case Cr.Cir.Out.br{+k, +st}:
      K.bool.ff({Cr.Cir.exec.switch_end(Cr.Cir.Out.br{k, st}, run_other) == Cr.Cir.Out.br{k, st} : Cr.Cir.Out}, hp)

def se.exit_block_not_br(o: Cr.Cir.Out, +hn: {se.out.not_br(o) == True{} : Bool}) ->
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
    case Cr.Cir.Out.br{+k, +st}:
      K.bool.ff({Cr.Cir.exec.exit_block(Cr.Cir.Out.br{k, st}) == Cr.Cir.Out.br{k, st} : Cr.Cir.Out}, hn)

def se.switch_arm0_out.go(o: Cr.Cir.Out, +s: Cr.Cir.Stmt, +rest: List<&2, Cr.Cir.Stmt>, +inner: Cr.Cir.Stmt,
  +other: Cr.Cir.Stmt, +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State,
  +hn: {se.out.not_br(o) == True{} : Bool},
  +harm: {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)}, st) ==
    Cr.Cir.exec.arm.after(o, 1n+List.length(&2, Cr.Cir.Stmt, rest)) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.go(fuel, funcs, True{},
    Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)}, List.length(&2, Cr.Cir.Stmt, rest)), other}, st) == o : Cr.Cir.Out}:
  match o:
    case Cr.Cir.Out.next{+st2}:
      +arm_st : Cr.Cir.Stmt = Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)}
      +wrap_st = Mc.M.switch.wrap(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest))
      +hw = se.wrap_bubble(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest), fuel, funcs, st, st2, harm)
      Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{wrap_st, other}, st),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, st), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
        Cr.Cir.Out.next{st2},
        se.exec.switch_end_fuel(fuel, funcs, wrap_st, other, st),
        (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, st), Cr.Cir.Out.br{0n, st2}, hw) :
          {Cr.Cir.exec.switch_end(_, t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}; {==}))
    case Cr.Cir.Out.out_of_memory{}:
      +arm_st : Cr.Cir.Stmt = Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)}
      +wrap_st = Mc.M.switch.wrap(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest))
      +hw = se.wrap_pass(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest), fuel, funcs, st, Cr.Cir.Out.out_of_memory{}, {==}, harm)
      Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{wrap_st, other}, st),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, st), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
        Cr.Cir.Out.out_of_memory{},
        se.exec.switch_end_fuel(fuel, funcs, wrap_st, other, st),
        Equal.trans(Cr.Cir.Out,
          Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, st), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
          Cr.Cir.exec.switch_end(Cr.Cir.Out.out_of_memory{}, t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
          Cr.Cir.Out.out_of_memory{},
          Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.switch_end(z, t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
            Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, st), Cr.Cir.Out.out_of_memory{}, hw),
          {==}))
    case Cr.Cir.Out.not_done{}:
      +arm_st : Cr.Cir.Stmt = Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)}
      +wrap_st = Mc.M.switch.wrap(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest))
      +hw = se.wrap_pass(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest), fuel, funcs, st, Cr.Cir.Out.not_done{}, {==}, harm)
      Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{wrap_st, other}, st),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, st), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
        Cr.Cir.Out.not_done{},
        se.exec.switch_end_fuel(fuel, funcs, wrap_st, other, st),
        Equal.trans(Cr.Cir.Out,
          Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, st), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
          Cr.Cir.exec.switch_end(Cr.Cir.Out.not_done{}, t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
          Cr.Cir.Out.not_done{},
          Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.switch_end(z, t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
            Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, st), Cr.Cir.Out.not_done{}, hw),
          {==}))
    case Cr.Cir.Out.halt{+sc, +sh}:
      +arm_st : Cr.Cir.Stmt = Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)}
      +wrap_st = Mc.M.switch.wrap(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest))
      +hw = se.wrap_pass(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest), fuel, funcs, st, Cr.Cir.Out.halt{sc, sh}, {==}, harm)
      Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{wrap_st, other}, st),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, st), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
        Cr.Cir.Out.halt{sc, sh},
        se.exec.switch_end_fuel(fuel, funcs, wrap_st, other, st),
        Equal.trans(Cr.Cir.Out,
          Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, st), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
          Cr.Cir.exec.switch_end(Cr.Cir.Out.halt{sc, sh}, t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
          Cr.Cir.Out.halt{sc, sh},
          Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.switch_end(z, t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
            Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, st), Cr.Cir.Out.halt{sc, sh}, hw),
          {==}))
    case Cr.Cir.Out.trap{}:
      +arm_st : Cr.Cir.Stmt = Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)}
      +wrap_st = Mc.M.switch.wrap(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest))
      +hw = se.wrap_pass(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest), fuel, funcs, st, Cr.Cir.Out.trap{}, {==}, harm)
      Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{wrap_st, other}, st),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, st), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
        Cr.Cir.Out.trap{},
        se.exec.switch_end_fuel(fuel, funcs, wrap_st, other, st),
        Equal.trans(Cr.Cir.Out,
          Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, st), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
          Cr.Cir.exec.switch_end(Cr.Cir.Out.trap{}, t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
          Cr.Cir.Out.trap{},
          Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.switch_end(z, t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
            Cr.Cir.exec.go(fuel, funcs, True{}, wrap_st, st), Cr.Cir.Out.trap{}, hw),
          {==}))
    case Cr.Cir.Out.br{+k, +sb}:
      +arm_st : Cr.Cir.Stmt = Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)}
      +wrap_st = Mc.M.switch.wrap(rest, arm_st, List.length(&2, Cr.Cir.Stmt, rest))
      K.bool.ff({Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{wrap_st, other}, st) == Cr.Cir.Out.br{k, sb} : Cr.Cir.Out}, hn)

def se.switch_arm0_out(o: Cr.Cir.Out, +s: Cr.Cir.Stmt, +rest: List<&2, Cr.Cir.Stmt>, +inner: Cr.Cir.Stmt,
  +other: Cr.Cir.Stmt, +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State,
  +hn: {se.out.not_br(o) == True{} : Bool},
  +hi: {Cr.Cir.exec.go(fuel, funcs, True{}, inner, st) == Cr.Cir.Out.next{st} : Cr.Cir.Out},
  +ho: {Cr.Cir.exec.go(fuel, funcs, True{}, s, st) == o : Cr.Cir.Out}) ->
  {Cr.Cir.exec.go(fuel, funcs, True{},
    Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)}, List.length(&2, Cr.Cir.Stmt, rest)), other}, st) == o : Cr.Cir.Out}:
  +rem : Nat = 1n+List.length(&2, Cr.Cir.Stmt, rest)
  +arm_st : Cr.Cir.Stmt = Cr.Cir.Stmt.arm{inner, s, rem}
  +harm : {Cr.Cir.exec.go(fuel, funcs, True{}, arm_st, st) == Cr.Cir.exec.arm.after(o, rem) : Cr.Cir.Out} =
    Equal.trans(Cr.Cir.Out,
      Cr.Cir.exec.go(fuel, funcs, True{}, arm_st, st),
      Cr.Cir.exec.arm(Cr.Cir.exec.go(fuel, funcs, True{}, inner, st), rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, s, t)),
      Cr.Cir.exec.arm.after(o, rem),
      se.exec.arm_fuel(fuel, funcs, inner, s, rem, st),
      (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, inner, st), Cr.Cir.Out.next{st}, hi) :
        {Cr.Cir.exec.arm(_, rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, s, t)) == Cr.Cir.exec.arm.after(o, rem) : Cr.Cir.Out}
       Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm.after(z, rem), Cr.Cir.exec.go(fuel, funcs, True{}, s, st), o, ho)))
  se.switch_arm0_out.go(o, s, rest, inner, other, fuel, funcs, st, hn, harm)

# General M.switch.wrap execution: br_depth(d, st) selects se.switch.pick(cases, d, other)
def se.exec_arm_br(dp: Nat, +rem: Nat, f: Cr.Cir.State -> Cr.Cir.Out, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.arm(Cr.Cir.Out.br{dp, st}, rem, f) == Cr.Cir.exec.br_depth(dp, st) : Cr.Cir.Out}:
  match dp:
    case 0n:
      {==}
    case 1n+_:
      {==}

def se.switch_wrap_go(
  cases: List<&2, Cr.Cir.Stmt>, d: Nat, +inner: Cr.Cir.Stmt, +other: Cr.Cir.Stmt,
  +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State,
  +hd: {Nat.is_le(d, List.length(&2, Cr.Cir.Stmt, cases)) == True{} : Bool},
  +hi: {Cr.Cir.exec.go(fuel, funcs, True{}, inner, st) == Cr.Cir.exec.br_depth(d, st) : Cr.Cir.Out},
  +hn: {se.out.not_br(Cr.Cir.exec.go(fuel, funcs, True{}, se.switch.pick(cases, d, other), st)) == True{} : Bool}
) -> {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(cases, inner, List.length(&2, Cr.Cir.Stmt, cases)), other}, st) ==
      Cr.Cir.exec.go(fuel, funcs, True{}, se.switch.pick(cases, d, other), st) : Cr.Cir.Out}:
  match cases d:
    case Nil{} 0n:
      Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{inner, other}, st),
        Cr.Cir.exec.exit_block(Cr.Cir.exec.go(fuel, funcs, True{}, other, st)),
        Cr.Cir.exec.go(fuel, funcs, True{}, other, st),
        Equal.trans(Cr.Cir.Out,
          Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{inner, other}, st),
          Cr.Cir.exec.switch_end(Cr.Cir.exec.go(fuel, funcs, True{}, inner, st), t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)),
          Cr.Cir.exec.exit_block(Cr.Cir.exec.go(fuel, funcs, True{}, other, st)),
          se.exec.switch_end_fuel(fuel, funcs, inner, other, st),
          (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, inner, st), Cr.Cir.Out.next{st}, hi) :
            {Cr.Cir.exec.switch_end(_, t => Cr.Cir.exec.go(fuel, funcs, True{}, other, t)) ==
              Cr.Cir.exec.exit_block(Cr.Cir.exec.go(fuel, funcs, True{}, other, st)) : Cr.Cir.Out}; {==})),
        se.exit_block_not_br(Cr.Cir.exec.go(fuel, funcs, True{}, other, st), hn))
    case Nil{} 1n+_:
      K.bool.ff({Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{inner, other}, st) ==
        Cr.Cir.exec.go(fuel, funcs, True{}, other, st) : Cr.Cir.Out}, hd)
    case Con{+s, +rest} 0n:
      %Equal.sym(Nat, Nat.sub(List.length(&2, Cr.Cir.Stmt, rest), 0n), List.length(&2, Cr.Cir.Stmt, rest),
        se.nat_sub_zero(List.length(&2, Cr.Cir.Stmt, rest))) :
        {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest,
          Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)}, _), other}, st) ==
          Cr.Cir.exec.go(fuel, funcs, True{}, s, st) : Cr.Cir.Out}
      se.switch_arm0_out(Cr.Cir.exec.go(fuel, funcs, True{}, s, st), s, rest, inner, other, fuel, funcs, st, hn, hi, {==})
    case Con{+s, +rest} 1n++dp:
      +rem : Nat = 1n+List.length(&2, Cr.Cir.Stmt, rest)
      +arm_st : Cr.Cir.Stmt = Cr.Cir.Stmt.arm{inner, s, rem}
      +ha : {Cr.Cir.exec.go(fuel, funcs, True{}, arm_st, st) == Cr.Cir.exec.br_depth(dp, st) : Cr.Cir.Out} =
        Equal.trans(Cr.Cir.Out,
          Cr.Cir.exec.go(fuel, funcs, True{}, arm_st, st),
          Cr.Cir.exec.arm(Cr.Cir.exec.go(fuel, funcs, True{}, inner, st), rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, s, t)),
          Cr.Cir.exec.br_depth(dp, st),
          se.exec.arm_fuel(fuel, funcs, inner, s, rem, st),
          (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, inner, st), Cr.Cir.Out.br{dp, st}, hi) :
            {Cr.Cir.exec.arm(_, rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, s, t)) == Cr.Cir.exec.br_depth(dp, st) : Cr.Cir.Out};
            se.exec_arm_br(dp, rem, t => Cr.Cir.exec.go(fuel, funcs, True{}, s, t), st)))
      %Equal.sym(Nat, Nat.sub(List.length(&2, Cr.Cir.Stmt, rest), 0n), List.length(&2, Cr.Cir.Stmt, rest),
        se.nat_sub_zero(List.length(&2, Cr.Cir.Stmt, rest))) :
        {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, arm_st, _), other}, st) ==
          Cr.Cir.exec.go(fuel, funcs, True{}, se.switch.pick(rest, dp, other), st) : Cr.Cir.Out}
      se.switch_wrap_go(rest, dp, arm_st, other, fuel, funcs, st, hd, ha, hn)

def se.br_table_target_le(n: Nat, +v: U32, +acc: Nat) ->
  {Nat.is_le(Cr.Cir.br_table.target(n, v, acc), Nat.add(n, acc)) == True{} : Bool}:
  match n:
    case 0n:
      se.nat_le_refl(acc)
    case 1n++p:
      K.bool.case(U32.is_zero(v),
        {Nat.is_le(Bool.pick(Nat, U32.is_zero(v), acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)), 1n+Nat.add(p, acc)) == True{} : Bool},
        +hz =>
          %Equal.sym(Bool, U32.is_zero(v), True{}, hz) :
            {Nat.is_le(Bool.pick(Nat, _, acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)), 1n+Nat.add(p, acc)) == True{} : Bool}
          se.nat_le_succ_r(acc, Nat.add(p, acc), se.nat_le_add_l(p, acc)),
        +hnz =>
          %Equal.sym(Bool, U32.is_zero(v), False{}, hnz) :
            {Nat.is_le(Bool.pick(Nat, _, acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)), 1n+Nat.add(p, acc)) == True{} : Bool}
          %N.add_succ_r(p, acc) :
            {Nat.is_le(Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc), _) == True{} : Bool}
          se.br_table_target_le(p, U32.sub(v, 1), 1n+acc))

def se.safe_not_br(o: Cr.Cir.Out, -Q: Cr.Cir.State -> Type, -R: Type,
  h: SS.Safe.ok(o, Q), k: {se.out.not_br(o) == True{} : Bool} -> SS.Safe.ok(o, Q) -> R) -> R:
  match o:
    case Cr.Cir.Out.next{_}:
      k({==}, h)
    case Cr.Cir.Out.out_of_memory{}:
      k({==}, h)
    case Cr.Cir.Out.not_done{}:
      k({==}, h)
    case Cr.Cir.Out.halt{_, _}:
      k({==}, h)
    case Cr.Cir.Out.trap{}:
      k({==}, h)
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(R, h)

def se.ok_not_br(o: Cr.Cir.Out, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type, -R: Type,
  h: Lg.Ok(o, lim, b, Q, Lg.No), k: {se.out.not_br(o) == True{} : Bool} -> Lg.Ok(o, lim, b, Q, Lg.No) -> R) -> R:
  match o:
    case Cr.Cir.Out.next{_}:
      k({==}, h)
    case Cr.Cir.Out.out_of_memory{}:
      k({==}, h)
    case Cr.Cir.Out.not_done{}:
      k({==}, h)
    case Cr.Cir.Out.halt{_, _}:
      k({==}, h)
    case Cr.Cir.Out.trap{}:
      k({==}, h)
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(R, h)

# General M.switch rule for SS.Exec (works for ref_call.direct, nat_sw, make_dispatch!)
def se.exec.switch(
  +x: Hp.Cx, bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>,
  +e: Cr.Cir.Expr, +cases: List<&2, Cr.Cir.Stmt>, +other: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +v: U32, -Q: Cr.Cir.State -> Type,
  +he: {Cr.Cir.eval.in(True{}, e, st) == Some{v} : Maybe<&2, U32>},
  h: SS.Exec(x, bd, funcs, se.switch.pick(cases, Cr.Cir.br_table.target(List.length(&2, Cr.Cir.Stmt, cases), v, 0n), other), st, Q)
) -> SS.Exec(x, bd, funcs, Mc.M.switch(e, cases, other), st, Q):
  match bd h:
    case SS.Bound.any{} hs:
      +n = List.length(&2, Cr.Cir.Stmt, cases)
      +d = Cr.Cir.br_table.target(n, v, 0n)
      +hd : {Nat.is_le(d, n) == True{} : Bool} =
        %se.nat_add_zero(n) : {Nat.is_le(d, _) == True{} : Bool}
        se.br_table_target_le(n, v, 0n)
      fuel =>
        +hi : {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.br_table{e, n}, st) == Cr.Cir.exec.br_depth(d, st) : Cr.Cir.Out} =
          Equal.trans(Cr.Cir.Out,
            Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.br_table{e, n}, st),
            Cr.Cir.exec.br_table(Cr.Cir.eval.in(True{}, e, st), n, st),
            Cr.Cir.exec.br_depth(d, st),
            se.exec.br_table_fuel(fuel, funcs, e, n, st),
            (%Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, e, st), Some{v}, he) :
              {Cr.Cir.exec.br_table(_, n, st) == Cr.Cir.exec.br_depth(d, st) : Cr.Cir.Out}; {==}))
        se.safe_not_br(Cr.Cir.exec.go(fuel, funcs, True{}, se.switch.pick(cases, d, other), st), Q,
          SS.Safe.ok(Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.switch(e, cases, other), st), Q), hs(fuel),
          hn => hf2 =>
            +esw = se.switch_wrap_go(cases, d, Cr.Cir.Stmt.br_table{e, n}, other, fuel, funcs, st, hd, hi, hn)
            %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.switch(e, cases, other), st),
              Cr.Cir.exec.go(fuel, funcs, True{}, se.switch.pick(cases, d, other), st), esw) : SS.Safe.ok(_, Q)
            hf2)
    case SS.Bound.fin{_, _, +cap} Tuple{+fuel, hf}:
      +n = List.length(&2, Cr.Cir.Stmt, cases)
      +d = Cr.Cir.br_table.target(n, v, 0n)
      +hd : {Nat.is_le(d, n) == True{} : Bool} =
        %se.nat_add_zero(n) : {Nat.is_le(d, _) == True{} : Bool}
        se.br_table_target_le(n, v, 0n)
      +hi : {Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.br_table{e, n}, st) == Cr.Cir.exec.br_depth(d, st) : Cr.Cir.Out} =
        Equal.trans(Cr.Cir.Out,
          Cr.Cir.exec.go(fuel, funcs, True{}, Cr.Cir.Stmt.br_table{e, n}, st),
          Cr.Cir.exec.br_table(Cr.Cir.eval.in(True{}, e, st), n, st),
          Cr.Cir.exec.br_depth(d, st),
          se.exec.br_table_fuel(fuel, funcs, e, n, st),
          (%Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, e, st), Some{v}, he) :
            {Cr.Cir.exec.br_table(_, n, st) == Cr.Cir.exec.br_depth(d, st) : Cr.Cir.Out}; {==}))
      (fuel,
        se.ok_not_br(Cr.Cir.exec.go(fuel, funcs, True{}, se.switch.pick(cases, d, other), st), Lg.Lim(st),
          I.Cells.bytes(Hp.Cx.fi(x), cap), Q,
          Lg.Ok(Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.switch(e, cases, other), st), Lg.Lim(st), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No),
          hf,
          hn => hf2 =>
            +esw = se.switch_wrap_go(cases, d, Cr.Cir.Stmt.br_table{e, n}, other, fuel, funcs, st, hd, hi, hn)
            %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.switch(e, cases, other), st),
              Cr.Cir.exec.go(fuel, funcs, True{}, se.switch.pick(cases, d, other), st), esw) :
              Lg.Ok(_, Lg.Lim(st), I.Cells.bytes(Hp.Cx.fi(x), cap), Q, Lg.No)
            hf2))

# =============================================================================
# Section 2b: Eval Prefix, Context Congruences, Stuck, and Spine Lemmas
# =============================================================================

def se.eval_peak.prefix.go(m: Maybe<Bk.Term>, +kp: Nat, +np: Nat, +ds: List<&2, Bk.Def>, +t2: Bk.Term, +nf: Bk.Term, +s: Nat,
  +hr: {SS.Eval.peak.step(m, x => SS.Eval.peak(ds, np, x, nf, s)) == True{} : Bool},
  +hs: {El.Eval.run(kp, ds, m) == Some{t2} : Maybe<Bk.Term>},
  rec: @+x:Bk.Term -> {SS.Eval.peak(ds, np, x, nf, s) == True{} : Bool} -> {El.Eval.steps(kp, ds, x) == Some{t2} : Maybe<Bk.Term>} ->
    {SS.Eval.peak(ds, kp, x, t2, s) == True{} : Bool}) ->
  {SS.Eval.peak.step(m, x => SS.Eval.peak(ds, kp, x, t2, s)) == True{} : Bool}:
  match m:
    case None{}:
      K.bool.ff({False{} == True{} : Bool}, hr)
    case Some{x}:
      rec(x, hr, hs)

# Any prefix of an Eval.peak path to a normal form satisfies Eval.peak with the same peak bound s
def se.eval_peak.prefix(k: Nat, +n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, +nf: Bk.Term, +s: Nat,
  +hnf: {SS.Eval.is_nf(ds, nf) == True{} : Bool},
  +hp: {SS.Eval.peak(ds, n, t, nf, s) == True{} : Bool},
  +hs: {El.Eval.steps(k, ds, t) == Some{t2} : Maybe<Bk.Term>}) ->
  {SS.Eval.peak(ds, k, t, t2, s) == True{} : Bool}:
  match k n:
    case 0n _:
      +et : {t == t2 : Bk.Term} = Equal.cong(Maybe<Bk.Term>, Bk.Term, z => Maybe.default(&1, Bk.Term, z, t2), Some{t}, Some{t2}, hs)
      +hsz = se.eval_peak.head_size(n, ds, t, nf, s, hp)
      K.bool.and_i(Nat.is_le(Pg.Term.size(t), s), C.Term.is_eq(t, t2), hsz,
        %Equal.sym(Bk.Term, t, t2, et) : {C.Term.is_eq(_, t2) == True{} : Bool}
        C.term.is_eq_refl(t2))
    case 1n++kp 0n:
      +eq = C.term.is_eq_ok(t, nf, K.bool.and_r(Nat.is_le(Pg.Term.size(t), s), C.Term.is_eq(t, nf), hp))
      +ens : {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>} =
        %Equal.sym(Bk.Term, t, nf, eq) : {El.Eval.step(ds, _) == None{} : Maybe<Bk.Term>}
        se.eval_nf.no_step(El.Eval.step(ds, nf), hnf)
      +hbad : {El.Eval.run(kp, ds, None{}) == Some{t2} : Maybe<Bk.Term>} =
        (%ens : {El.Eval.run(kp, ds, _) == Some{t2} : Maybe<Bk.Term>}; hs)
      +hnone = se.eval_run.none(kp, ds)
      K.bool.ff({SS.Eval.peak(ds, 1n+kp, t, t2, s) == True{} : Bool},
        Equal.cong(Maybe<Bk.Term>, Bool, z => se.is_some_term(z), None{}, Some{t2},
          Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(kp, ds, None{}), Some{t2},
            Equal.sym(Maybe<Bk.Term>, El.Eval.run(kp, ds, None{}), None{}, hnone), hbad)))
    case 1n++kp 1n++np:
      +hsz = K.bool.and_l(Nat.is_le(Pg.Term.size(t), s), SS.Eval.peak.step(El.Eval.step(ds, t), x => SS.Eval.peak(ds, np, x, nf, s)), hp)
      +hr = K.bool.and_r(Nat.is_le(Pg.Term.size(t), s), SS.Eval.peak.step(El.Eval.step(ds, t), x => SS.Eval.peak(ds, np, x, nf, s)), hp)
      K.bool.and_i(Nat.is_le(Pg.Term.size(t), s), SS.Eval.peak.step(El.Eval.step(ds, t), x => SS.Eval.peak(ds, kp, x, t2, s)),
        hsz,
        se.eval_peak.prefix.go(El.Eval.step(ds, t), kp, np, ds, t2, nf, s, hr, hs,
          x => hrx => hsx => se.eval_peak.prefix(kp, np, ds, x, t2, nf, s, hnf, hrx, hsx)))

def se.steps0.to_steps(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, bd: SS.Bound,
  h: SS.Steps0B(ds, t, u, bd)) -> Pr.Steps0(ds, t, u):
  match bd h:
    case SS.Bound.any{} hs:
      hs
    case SS.Bound.fin{+n, +s, _} Tuple{+k, hk}:
      (k, se.eval_peak.steps(k, ds, t, u, s, K.bool.and_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, u, s), hk)))

def se.steps1.to_steps(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, bd: SS.Bound,
  h: SS.Steps1B(ds, t, u, bd)) -> Pr.Steps(ds, t, u):
  match bd h:
    case SS.Bound.any{} hs:
      hs
    case SS.Bound.fin{+n, +s, _} Tuple{+k, hk}:
      (k, se.eval_peak.steps(1n+k, ds, t, u, s, K.bool.and_r(Nat.is_le(1n+k, n), SS.Eval.peak(ds, 1n+k, t, u, s), hk)))

def se.steps0.of_steps(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, bd: SS.Bound,
  hs: Pr.Steps0(ds, t, u), tb: SS.TermBound(ds, t, bd)) -> SS.Steps0B(ds, t, u, bd):
  match bd hs tb:
    case SS.Bound.any{} h _:
      h
    case SS.Bound.fin{+n, +s, _} hs1 tb1:
      (+j, hj) = hs1
      (+k, p1) = tb1
      (+nf, hp) = p1
      +hp2 : {Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, nf, s) && El.Eval.vals(ds, nf, False{}) == True{} : Bool} = hp
      +h12 = K.bool.and_l(Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), hp2)
      +hkn = K.bool.and_l(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s), h12)
      +hpk = K.bool.and_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s), h12)
      +hv = K.bool.and_r(Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), hp2)
      +hnf = se.eval_val.is_nf(ds, nf, hv)
      +hj2 : {El.Eval.steps(j, ds, t) == Some{u} : Maybe<Bk.Term>} = hj
      +hdr = se.eval_peak.drop(j, k, ds, t, u, nf, s, hnf, hpk, hj2)
      +hjk = K.bool.and_l(Nat.is_le(j, k), SS.Eval.peak(ds, Nat.sub(k, j), u, nf, s), hdr)
      +hpre = se.eval_peak.prefix(j, k, ds, t, u, nf, s, hnf, hpk, hj2)
      (j, K.bool.and_i(Nat.is_le(j, n), SS.Eval.peak(ds, j, t, u, s), se.nat_le_trans(j, k, n, hjk, hkn), hpre))

def se.steps1.of_steps(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, bd: SS.Bound,
  hs: Pr.Steps(ds, t, u), tb: SS.TermBound(ds, t, bd)) -> SS.Steps1B(ds, t, u, bd):
  match bd hs tb:
    case SS.Bound.any{} h _:
      h
    case SS.Bound.fin{+n, +s, _} hs1 tb1:
      (+j, hj) = hs1
      (+k, p1) = tb1
      (+nf, hp) = p1
      +hp2 : {Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, nf, s) && El.Eval.vals(ds, nf, False{}) == True{} : Bool} = hp
      +h12 = K.bool.and_l(Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), hp2)
      +hkn = K.bool.and_l(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s), h12)
      +hpk = K.bool.and_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s), h12)
      +hv = K.bool.and_r(Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), hp2)
      +hnf = se.eval_val.is_nf(ds, nf, hv)
      +hj2 : {El.Eval.steps(1n+j, ds, t) == Some{u} : Maybe<Bk.Term>} = hj
      +hdr = se.eval_peak.drop(1n+j, k, ds, t, u, nf, s, hnf, hpk, hj2)
      +hjk = K.bool.and_l(Nat.is_le(1n+j, k), SS.Eval.peak(ds, Nat.sub(k, 1n+j), u, nf, s), hdr)
      +hpre = se.eval_peak.prefix(1n+j, k, ds, t, u, nf, s, hnf, hpk, hj2)
      (j, K.bool.and_i(Nat.is_le(1n+j, n), SS.Eval.peak(ds, 1n+j, t, u, s), se.nat_le_trans(1n+j, k, n, hjk, hkn), hpre))

def se.steps0.trans.go(+ds: List<&2, Bk.Def>, +t1: Bk.Term, +t2: Bk.Term, +t3: Bk.Term, +bd: SS.Bound,
  s1: Pr.Steps0(ds, t1, t2), s2: Pr.Steps0(ds, t2, t3), tb: SS.TermBound(ds, t1, bd)) ->
  SS.Steps0B(ds, t1, t3, bd):
  (+m, hm) = s1
  (+n, hn) = s2
  se.steps0.of_steps(ds, t1, t3, bd, (Nat.add(m, n), se.eval_steps.add(m, n, ds, t1, t2, t3, hm, hn)), tb)

def se.steps0.trans(+ds: List<&2, Bk.Def>, +t1: Bk.Term, +t2: Bk.Term, +t3: Bk.Term, +bd: SS.Bound,
  h1: SS.Steps0B(ds, t1, t2, bd), h2: SS.Steps0B(ds, t2, t3, bd), tb: SS.TermBound(ds, t1, bd)) ->
  SS.Steps0B(ds, t1, t3, bd):
  se.steps0.trans.go(ds, t1, t2, t3, bd,
    se.steps0.to_steps(ds, t1, t2, bd, h1), se.steps0.to_steps(ds, t2, t3, bd, h2), tb)

def se.steps1.of_0_1.go(+ds: List<&2, Bk.Def>, +t1: Bk.Term, +t2: Bk.Term, +t3: Bk.Term, +bd: SS.Bound,
  s1: Pr.Steps0(ds, t1, t2), s2: Pr.Steps(ds, t2, t3), tb: SS.TermBound(ds, t1, bd)) ->
  SS.Steps1B(ds, t1, t3, bd):
  (+m, hm) = s1
  (+n, hn) = s2
  +e1 : {El.Eval.steps(Nat.add(m, 1n+n), ds, t1) == Some{t3} : Maybe<Bk.Term>} =
    se.eval_steps.add(m, 1n+n, ds, t1, t2, t3, hm, hn)
  +e2 : {El.Eval.steps(1n+Nat.add(m, n), ds, t1) == Some{t3} : Maybe<Bk.Term>} =
    %N.add_succ_r(m, n) : {El.Eval.steps(_, ds, t1) == Some{t3} : Maybe<Bk.Term>}
    e1
  se.steps1.of_steps(ds, t1, t3, bd, (Nat.add(m, n), e2), tb)

def se.steps1.of_0_1(+ds: List<&2, Bk.Def>, +t1: Bk.Term, +t2: Bk.Term, +t3: Bk.Term, +bd: SS.Bound,
  h1: SS.Steps0B(ds, t1, t2, bd), h2: SS.Steps1B(ds, t2, t3, bd), tb: SS.TermBound(ds, t1, bd)) ->
  SS.Steps1B(ds, t1, t3, bd):
  se.steps1.of_0_1.go(ds, t1, t2, t3, bd,
    se.steps0.to_steps(ds, t1, t2, bd, h1), se.steps1.to_steps(ds, t2, t3, bd, h2), tb)

def se.steps1.of_1_0.go(+ds: List<&2, Bk.Def>, +t1: Bk.Term, +t2: Bk.Term, +t3: Bk.Term, +bd: SS.Bound,
  s1: Pr.Steps(ds, t1, t2), s2: Pr.Steps0(ds, t2, t3), tb: SS.TermBound(ds, t1, bd)) ->
  SS.Steps1B(ds, t1, t3, bd):
  (+m, hm) = s1
  (+n, hn) = s2
  se.steps1.of_steps(ds, t1, t3, bd, (Nat.add(m, n), se.eval_steps.add(1n+m, n, ds, t1, t2, t3, hm, hn)), tb)

def se.steps1.of_1_0(+ds: List<&2, Bk.Def>, +t1: Bk.Term, +t2: Bk.Term, +t3: Bk.Term, +bd: SS.Bound,
  h1: SS.Steps1B(ds, t1, t2, bd), h2: SS.Steps0B(ds, t2, t3, bd), tb: SS.TermBound(ds, t1, bd)) ->
  SS.Steps1B(ds, t1, t3, bd):
  se.steps1.of_1_0.go(ds, t1, t2, t3, bd,
    se.steps1.to_steps(ds, t1, t2, bd, h1), se.steps0.to_steps(ds, t2, t3, bd, h2), tb)

def se.termbound.step0(+ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, bd: SS.Bound,
  tb: SS.TermBound(ds, t, bd), h0: SS.Steps0B(ds, t, t2, bd)) -> SS.TermBound(ds, t2, bd):
  match bd tb h0:
    case SS.Bound.any{} _ _:
      Unit{}
    case SS.Bound.fin{+n, +s, _} tb1 hs1:
      (+k, p1) = tb1
      (+nf, hp) = p1
      (+j, hj) = hs1
      +hp2 : {Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, nf, s) && El.Eval.vals(ds, nf, False{}) == True{} : Bool} = hp
      +h12 = K.bool.and_l(Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), hp2)
      +hkn = K.bool.and_l(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s), h12)
      +hpk = K.bool.and_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, nf, s), h12)
      +hv = K.bool.and_r(Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, nf, s), El.Eval.vals(ds, nf, False{}), hp2)
      +hnf = se.eval_val.is_nf(ds, nf, hv)
      +es = se.eval_peak.steps(j, ds, t, t2, s, K.bool.and_r(Nat.is_le(j, n), SS.Eval.peak(ds, j, t, t2, s), hj))
      +hdr = se.eval_peak.drop(j, k, ds, t, t2, nf, s, hnf, hpk, es)
      +hjk = K.bool.and_l(Nat.is_le(j, k), SS.Eval.peak(ds, Nat.sub(k, j), t2, nf, s), hdr)
      +hpk2 = K.bool.and_r(Nat.is_le(j, k), SS.Eval.peak(ds, Nat.sub(k, j), t2, nf, s), hdr)
      +m = Nat.sub(k, j)
      +hmk : {Nat.is_le(m, k) == True{} : Bool} =
        %se.nat_sub_add(j, k, hjk) : {Nat.is_le(m, _) == True{} : Bool}
        se.nat_le_add_l(j, m)
      (m, (nf, K.bool.and_i(Nat.is_le(m, n) && SS.Eval.peak(ds, m, t2, nf, s), El.Eval.vals(ds, nf, False{}),
        K.bool.and_i(Nat.is_le(m, n), SS.Eval.peak(ds, m, t2, nf, s), se.nat_le_trans(m, k, n, hmk, hkn), hpk2), hv)))

def se.eval_stuck.of_steps0(+ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term,
  h0: Pr.Steps0(ds, t, t2), hs: SS.Eval.stuck(ds, t2)) -> SS.Eval.stuck(ds, t):
  (+m, hm) = h0
  (+k, p1) = hs
  (+u, p2) = p1
  (+hk, p3) = p2
  (hnv, hns) = p3
  (Nat.add(m, k), (u, (se.eval_steps.add(m, k, ds, t, t2, u, hm, hk), (hnv, hns))))

def se.eval_nf.unique.go(m: Maybe<Bk.Term>, +kp: Nat, +jp: Nat, +ds: List<&2, Bk.Def>, +u1: Bk.Term, +u2: Bk.Term,
  +h1: {El.Eval.run(kp, ds, m) == Some{u1} : Maybe<Bk.Term>},
  +h2: {El.Eval.run(jp, ds, m) == Some{u2} : Maybe<Bk.Term>},
  rec: @+x:Bk.Term -> {El.Eval.steps(kp, ds, x) == Some{u1} : Maybe<Bk.Term>} -> {El.Eval.steps(jp, ds, x) == Some{u2} : Maybe<Bk.Term>} ->
    {u1 == u2 : Bk.Term}) -> {u1 == u2 : Bk.Term}:
  match m:
    case None{}:
      +hnone = se.eval_run.none(kp, ds)
      K.bool.ff({u1 == u2 : Bk.Term},
        Equal.cong(Maybe<Bk.Term>, Bool, z => se.is_some_term(z), None{}, Some{u1},
          Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(kp, ds, None{}), Some{u1},
            Equal.sym(Maybe<Bk.Term>, El.Eval.run(kp, ds, None{}), None{}, hnone), h1)))
    case Some{x}:
      rec(x, h1, h2)

# Uniqueness of normal forms under Eval.steps
def se.eval_nf.unique(k: Nat, j: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u1: Bk.Term, +u2: Bk.Term,
  +h1: {El.Eval.steps(k, ds, t) == Some{u1} : Maybe<Bk.Term>},
  +h2: {El.Eval.steps(j, ds, t) == Some{u2} : Maybe<Bk.Term>},
  +ns1: {El.Eval.step(ds, u1) == None{} : Maybe<Bk.Term>},
  +ns2: {El.Eval.step(ds, u2) == None{} : Maybe<Bk.Term>}) -> {u1 == u2 : Bk.Term}:
  match k j:
    case 0n 0n:
      +e1 : {t == u1 : Bk.Term} = Equal.cong(Maybe<Bk.Term>, Bk.Term, z => Maybe.default(&1, Bk.Term, z, u1), Some{t}, Some{u1}, h1)
      +e2 : {t == u2 : Bk.Term} = Equal.cong(Maybe<Bk.Term>, Bk.Term, z => Maybe.default(&1, Bk.Term, z, u2), Some{t}, Some{u2}, h2)
      Equal.trans(Bk.Term, u1, t, u2, Equal.sym(Bk.Term, t, u1, e1), e2)
    case 0n 1n++jp:
      +e1 : {t == u1 : Bk.Term} = Equal.cong(Maybe<Bk.Term>, Bk.Term, z => Maybe.default(&1, Bk.Term, z, u1), Some{t}, Some{u1}, h1)
      +ens : {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>} =
        %Equal.sym(Bk.Term, t, u1, e1) : {El.Eval.step(ds, _) == None{} : Maybe<Bk.Term>}
        ns1
      +hbad : {El.Eval.run(jp, ds, None{}) == Some{u2} : Maybe<Bk.Term>} =
        (%ens : {El.Eval.run(jp, ds, _) == Some{u2} : Maybe<Bk.Term>}; h2)
      +hnone = se.eval_run.none(jp, ds)
      K.bool.ff({u1 == u2 : Bk.Term},
        Equal.cong(Maybe<Bk.Term>, Bool, z => se.is_some_term(z), None{}, Some{u2},
          Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(jp, ds, None{}), Some{u2},
            Equal.sym(Maybe<Bk.Term>, El.Eval.run(jp, ds, None{}), None{}, hnone), hbad)))
    case 1n++kp 0n:
      +e2 : {t == u2 : Bk.Term} = Equal.cong(Maybe<Bk.Term>, Bk.Term, z => Maybe.default(&1, Bk.Term, z, u2), Some{t}, Some{u2}, h2)
      +ens : {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>} =
        %Equal.sym(Bk.Term, t, u2, e2) : {El.Eval.step(ds, _) == None{} : Maybe<Bk.Term>}
        ns2
      +hbad : {El.Eval.run(kp, ds, None{}) == Some{u1} : Maybe<Bk.Term>} =
        (%ens : {El.Eval.run(kp, ds, _) == Some{u1} : Maybe<Bk.Term>}; h1)
      +hnone = se.eval_run.none(kp, ds)
      K.bool.ff({u1 == u2 : Bk.Term},
        Equal.cong(Maybe<Bk.Term>, Bool, z => se.is_some_term(z), None{}, Some{u1},
          Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(kp, ds, None{}), Some{u1},
            Equal.sym(Maybe<Bk.Term>, El.Eval.run(kp, ds, None{}), None{}, hnone), hbad)))
    case 1n++kp 1n++jp:
      se.eval_nf.unique.go(El.Eval.step(ds, t), kp, jp, ds, u1, u2, h1, h2,
        x => hx1 => hx2 => se.eval_nf.unique(kp, jp, ds, x, u1, u2, hx1, hx2, ns1, ns2))

# A stuck term cannot satisfy TermBound(Bound.fin{...}) (which reaches a value!)
def se.eval_stuck.contra_val(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +s: Nat, +cap: Nat,
  hs: SS.Eval.stuck(ds, t), tb: SS.TermBound(ds, t, SS.Bound.fin{n, s, cap})) -> Empty:
  (+k1, p1) = hs
  (+u1, p2) = p1
  (+hk1, p3) = p2
  (hnv1, hns1) = p3
  (+k2, q1) = tb
  (+u2, hp2_raw) = q1
  +hp2 : {Nat.is_le(k2, n) && SS.Eval.peak(ds, k2, t, u2, s) && El.Eval.vals(ds, u2, False{}) == True{} : Bool} = hp2_raw
  +h12 = K.bool.and_l(Nat.is_le(k2, n) && SS.Eval.peak(ds, k2, t, u2, s), El.Eval.vals(ds, u2, False{}), hp2)
  +hpk2 = K.bool.and_r(Nat.is_le(k2, n), SS.Eval.peak(ds, k2, t, u2, s), h12)
  +hv2 = K.bool.and_r(Nat.is_le(k2, n) && SS.Eval.peak(ds, k2, t, u2, s), El.Eval.vals(ds, u2, False{}), hp2)
  +hk2 = se.eval_peak.steps(k2, ds, t, u2, s, hpk2)
  +hns2 = AP.am.ev.stops(ds, u2, hv2)
  +eu = se.eval_nf.unique(k1, k2, ds, t, u1, u2, hk1, hk2, hns1, hns2)
  +hv1 : {El.Eval.vals(ds, u1, False{}) == True{} : Bool} =
    %Equal.sym(Bk.Term, u1, u2, eu) : {El.Eval.vals(ds, _, False{}) == True{} : Bool}
    hv2
  K.bool.tf(Empty, Equal.trans(Bool, True{}, El.Eval.vals(ds, u1, False{}), False{},
    Equal.sym(Bool, El.Eval.vals(ds, u1, False{}), True{}, hv1), hnv1))

# =============================================================================
# Section 2c: Concrete Evaluation Contexts (Let, Tup, App, Spine) & Substitution
# =============================================================================

# --- Context 1: Let{q, [], f} with live q ---

def se.step.let_v(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +v: Bk.Term, +v2: Bk.Term, +f: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hs: {El.Eval.step(ds, v) == Some{v2} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, Bk.Term.Let{q, v, f}) == Some{Bk.Term.Let{q, v2, f}} : Maybe<Bk.Term>}:
  %Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
    {El.Eval.step.let(q, v, f, _, El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{Bk.Term.Let{q, v2, f}} : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), Some{v2}, hs) :
    {El.Eval.step.let(q, v, f, True{}, _, El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{Bk.Term.Let{q, v2, f}} : Maybe<Bk.Term>}
  {==}

def se.let_v.step_val(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +a: Bk.Term, +b: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hns: {El.Eval.step(ds, a) == None{} : Maybe<Bk.Term>},
  +hs: {El.Eval.step(ds, Bk.Term.Let{q, a, f}) == Some{b} : Maybe<Bk.Term>}) ->
  {El.Eval.vals(ds, a, False{}) == True{} : Bool}:
  K.bool.case(El.Eval.vals(ds, a, False{}), {El.Eval.vals(ds, a, False{}) == True{} : Bool},
    +ht => ht,
    +hf =>
      +hn : {El.Eval.step(ds, Bk.Term.Let{q, a, f}) == None{} : Maybe<Bk.Term>} =
        %Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
          {El.Eval.step.let(q, a, f, _, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Quan.fits(q, a)) == None{} : Maybe<Bk.Term>}
        %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, hns) :
          {El.Eval.step.let(q, a, f, True{}, _, El.Eval.vals(ds, a, False{}), El.Quan.fits(q, a)) == None{} : Maybe<Bk.Term>}
        %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), False{}, hf) :
          {El.Eval.step.let(q, a, f, True{}, None{}, _, El.Quan.fits(q, a)) == None{} : Maybe<Bk.Term>}
        {==}
      K.bool.ff({El.Eval.vals(ds, a, False{}) == True{} : Bool},
        Equal.cong(Maybe<Bk.Term>, Bool, z => se.is_some_term(z), None{}, Some{b},
          Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.step(ds, Bk.Term.Let{q, a, f}), Some{b},
            Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.Let{q, a, f}), None{}, hn), hs))))

def se.step.let_beta(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  +hf: {El.Quan.fits(q, v) == True{} : Bool}) ->
  {El.Eval.step(ds, Bk.Term.Let{q, v, f}) == Some{El.Term.inst(f, v)} : Maybe<Bk.Term>}:
  +hns = AP.am.ev.stops(ds, v, hv)
  %Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
    {El.Eval.step.let(q, v, f, _, El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{El.Term.inst(f, v)} : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, hns) :
    {El.Eval.step.let(q, v, f, True{}, _, El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{El.Term.inst(f, v)} : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, hv) :
    {El.Eval.step.let(q, v, f, True{}, None{}, _, El.Quan.fits(q, v)) == Some{El.Term.inst(f, v)} : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Quan.fits(q, v), True{}, hf) :
    {El.Eval.step.unlet(_, f, v) == Some{El.Term.inst(f, v)} : Maybe<Bk.Term>}
  {==}

def se.stuck.let_nofit(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  +hf: {El.Quan.fits(q, v) == False{} : Bool}) -> SS.Eval.stuck(ds, Bk.Term.Let{q, v, f}):
  +hns = AP.am.ev.stops(ds, v, hv)
  +hstep : {El.Eval.step(ds, Bk.Term.Let{q, v, f}) == None{} : Maybe<Bk.Term>} =
    %Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
      {El.Eval.step.let(q, v, f, _, El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == None{} : Maybe<Bk.Term>}
    %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, hns) :
      {El.Eval.step.let(q, v, f, True{}, _, El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == None{} : Maybe<Bk.Term>}
    %Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, hv) :
      {El.Eval.step.let(q, v, f, True{}, None{}, _, El.Quan.fits(q, v)) == None{} : Maybe<Bk.Term>}
    %Equal.sym(Bool, El.Quan.fits(q, v), False{}, hf) :
      {El.Eval.step.unlet(_, f, v) == None{} : Maybe<Bk.Term>}
    {==}
  (0n, (Bk.Term.Let{q, v, f}, ({==}, ({==}, hstep))))

# --- Context 2: Tup{q, [], b} with live q ---

def se.step.tup_a(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hs: {El.Eval.step(ds, a) == Some{a2} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, Bk.Term.Tup{q, a, b}) == Some{Bk.Term.Tup{q, a2, b}} : Maybe<Bk.Term>}:
  %Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
    {El.Eval.step.tup(q, a, b, _, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == Some{Bk.Term.Tup{q, a2, b}} : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), Some{a2}, hs) :
    {El.Eval.step.tup(q, a, b, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == Some{Bk.Term.Tup{q, a2, b}} : Maybe<Bk.Term>}
  {==}

def se.tup_a.val(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hv: {El.Eval.vals(ds, Bk.Term.Tup{q, a, b}, False{}) == True{} : Bool}) ->
  {El.Eval.vals(ds, a, False{}) == True{} : Bool}:
  +h1 = K.bool.and_l(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), hv)
  %hl : {Bool.or(Bool.not(_), El.Eval.vals(ds, a, False{})) == True{} : Bool}
  h1

def se.tup_a.step_val(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +b: Bk.Term, +a: Bk.Term, +r: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hns: {El.Eval.step(ds, a) == None{} : Maybe<Bk.Term>},
  +hs: {El.Eval.step(ds, Bk.Term.Tup{q, a, b}) == Some{r} : Maybe<Bk.Term>}) ->
  {El.Eval.vals(ds, a, False{}) == True{} : Bool}:
  K.bool.case(El.Eval.vals(ds, a, False{}), {El.Eval.vals(ds, a, False{}) == True{} : Bool},
    +ht => ht,
    +hf =>
      +hn : {El.Eval.step(ds, Bk.Term.Tup{q, a, b}) == None{} : Maybe<Bk.Term>} =
        %Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
          {El.Eval.step.tup(q, a, b, _, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
        %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, hns) :
          {El.Eval.step.tup(q, a, b, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
        %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), False{}, hf) :
          {El.Eval.step.tup(q, a, b, True{}, None{}, _, El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
        {==}
      K.bool.ff({El.Eval.vals(ds, a, False{}) == True{} : Bool},
        Equal.cong(Maybe<Bk.Term>, Bool, z => se.is_some_term(z), None{}, Some{r},
          Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.step(ds, Bk.Term.Tup{q, a, b}), Some{r},
            Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.Tup{q, a, b}), None{}, hn), hs))))

# --- Context 3: Tup{q, va, []} with va a value ---

def se.step.tup_b(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +va: Bk.Term, +b: Bk.Term, +b2: Bk.Term,
  +hva: {El.Eval.vals(ds, va, False{}) == True{} : Bool},
  +hs: {El.Eval.step(ds, b) == Some{b2} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, Bk.Term.Tup{q, va, b}) == Some{Bk.Term.Tup{q, va, b2}} : Maybe<Bk.Term>}:
  +hns = AP.am.ev.stops(ds, va, hva)
  K.bool.case(El.Quan.live(q),
    {El.Eval.step.tup(q, va, b, El.Quan.live(q), El.Eval.step(ds, va), El.Eval.vals(ds, va, False{}), El.Eval.step(ds, b)) == Some{Bk.Term.Tup{q, va, b2}} : Maybe<Bk.Term>},
    +ht =>
      %Equal.sym(Bool, El.Quan.live(q), True{}, ht) :
        {El.Eval.step.tup(q, va, b, _, El.Eval.step(ds, va), El.Eval.vals(ds, va, False{}), El.Eval.step(ds, b)) == Some{Bk.Term.Tup{q, va, b2}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, va), None{}, hns) :
        {El.Eval.step.tup(q, va, b, True{}, _, El.Eval.vals(ds, va, False{}), El.Eval.step(ds, b)) == Some{Bk.Term.Tup{q, va, b2}} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, va, False{}), True{}, hva) :
        {El.Eval.step.tup(q, va, b, True{}, None{}, _, El.Eval.step(ds, b)) == Some{Bk.Term.Tup{q, va, b2}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), Some{b2}, hs) :
        {El.Eval.step.tup_b(q, va, _) == Some{Bk.Term.Tup{q, va, b2}} : Maybe<Bk.Term>}
      {==},
    +hf =>
      %Equal.sym(Bool, El.Quan.live(q), False{}, hf) :
        {El.Eval.step.tup(q, va, b, _, El.Eval.step(ds, va), El.Eval.vals(ds, va, False{}), El.Eval.step(ds, b)) == Some{Bk.Term.Tup{q, va, b2}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), Some{b2}, hs) :
        {El.Eval.step.tup_b(q, va, _) == Some{Bk.Term.Tup{q, va, b2}} : Maybe<Bk.Term>}
      {==})

def se.tup_b.none(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +va: Bk.Term, +b: Bk.Term,
  +hva: {El.Eval.vals(ds, va, False{}) == True{} : Bool},
  +hnsb: {El.Eval.step(ds, b) == None{} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, Bk.Term.Tup{q, va, b}) == None{} : Maybe<Bk.Term>}:
  +hnsa = AP.am.ev.stops(ds, va, hva)
  K.bool.case(El.Quan.live(q),
    {El.Eval.step.tup(q, va, b, El.Quan.live(q), El.Eval.step(ds, va), El.Eval.vals(ds, va, False{}), El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>},
    +ht =>
      %Equal.sym(Bool, El.Quan.live(q), True{}, ht) :
        {El.Eval.step.tup(q, va, b, _, El.Eval.step(ds, va), El.Eval.vals(ds, va, False{}), El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, va), None{}, hnsa) :
        {El.Eval.step.tup(q, va, b, True{}, _, El.Eval.vals(ds, va, False{}), El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, va, False{}), True{}, hva) :
        {El.Eval.step.tup(q, va, b, True{}, None{}, _, El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, hnsb) :
        {El.Eval.step.tup_b(q, va, _) == None{} : Maybe<Bk.Term>}
      {==},
    +hf =>
      %Equal.sym(Bool, El.Quan.live(q), False{}, hf) :
        {El.Eval.step.tup(q, va, b, _, El.Eval.step(ds, va), El.Eval.vals(ds, va, False{}), El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, hnsb) :
        {El.Eval.step.tup_b(q, va, _) == None{} : Maybe<Bk.Term>}
      {==})

def se.bool_and_false_r(a: Bool) -> {Bool.and(a, False{}) == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

def se.vals.tup(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +va: Bk.Term, +vb: Bk.Term,
  +hva: {El.Eval.vals(ds, va, False{}) == True{} : Bool},
  +hvb: {El.Eval.vals(ds, vb, False{}) == True{} : Bool}) ->
  {El.Eval.vals(ds, Bk.Term.Tup{q, va, vb}, False{}) == True{} : Bool}:
  K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, va, False{}), El.Eval.vals(ds, vb, False{}),
    K.bool.or_r(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, va, False{}), hva), hvb)

# --- Context 4: App{q, [], x} ---

def se.step.app_f(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term,
  +hs: {El.Eval.step(ds, f) == Some{f2} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, Bk.Term.App{q, f, x}) == Some{Bk.Term.App{q, f2, x}} : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), Some{f2}, hs) :
    {El.Eval.step.app(q, f, x, _, El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{Bk.Term.App{q, f2, x}} : Maybe<Bk.Term>}
  {==}

def se.app_f.val.go(f: Bk.Term, +ds: List<&2, Bk.Def>,
  +hft: {El.Eval.vals(ds, f, True{}) == True{} : Bool},
  +hwf: {El.Eval.waits(El.Eval.callWalk(ds, f)) == True{} : Bool}) ->
  {El.Eval.vals(ds, f, False{}) == True{} : Bool}:
  match f:
    case Bk.Term.Ref{_}:
      hwf
    case Bk.Term.App{+qf, +ff, +xf}:
      K.bool.and_i(El.Eval.vals(ds, ff, True{}) && (Bool.not(El.Quan.live(qf)) || El.Eval.vals(ds, xf, False{})),
        El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{qf, ff, xf})), hft, hwf)
    case Bk.Term.Var{z0}:
      K.bool.ff({El.Eval.vals(ds, Bk.Term.Var{z0}, False{}) == True{} : Bool}, hft)
    case Bk.Term.Ann{z0, z1}:
      K.bool.ff({El.Eval.vals(ds, Bk.Term.Ann{z0, z1}, False{}) == True{} : Bool}, hft)
    case Bk.Term.Let{z0, z1, z2}:
      K.bool.ff({El.Eval.vals(ds, Bk.Term.Let{z0, z1, z2}, False{}) == True{} : Bool}, hft)
    case Bk.Term.Typ{z0}:
      K.bool.ff({El.Eval.vals(ds, Bk.Term.Typ{z0}, False{}) == True{} : Bool}, hft)
    case Bk.Term.Min{z0, z1}:
      K.bool.ff({El.Eval.vals(ds, Bk.Term.Min{z0, z1}, False{}) == True{} : Bool}, hft)
    case Bk.Term.All{z0, z1, z2}:
      K.bool.ff({El.Eval.vals(ds, Bk.Term.All{z0, z1, z2}, False{}) == True{} : Bool}, hft)
    case Bk.Term.Lam{z0, z1}:
      K.bool.ff({El.Eval.vals(ds, Bk.Term.Lam{z0, z1}, False{}) == True{} : Bool}, hft)
    case Bk.Term.Sig{z0, z1, z2}:
      K.bool.ff({El.Eval.vals(ds, Bk.Term.Sig{z0, z1, z2}, False{}) == True{} : Bool}, hft)
    case Bk.Term.Tup{z0, z1, z2}:
      K.bool.ff({El.Eval.vals(ds, Bk.Term.Tup{z0, z1, z2}, False{}) == True{} : Bool}, hft)
    case Bk.Term.Prj{z0}:
      K.bool.ff({El.Eval.vals(ds, Bk.Term.Prj{z0}, False{}) == True{} : Bool}, hft)
    case Bk.Term.Enu{z0}:
      K.bool.ff({El.Eval.vals(ds, Bk.Term.Enu{z0}, False{}) == True{} : Bool}, hft)
    case Bk.Term.Lab{z0}:
      K.bool.ff({El.Eval.vals(ds, Bk.Term.Lab{z0}, False{}) == True{} : Bool}, hft)
    case Bk.Term.Mat{z0, z1, z2}:
      K.bool.ff({El.Eval.vals(ds, Bk.Term.Mat{z0, z1, z2}, False{}) == True{} : Bool}, hft)
    case Bk.Term.Efq{}:
      K.bool.ff({El.Eval.vals(ds, Bk.Term.Efq{}, False{}) == True{} : Bool}, hft)
    case Bk.Term.Eql{z0, z1, z2}:
      K.bool.ff({El.Eval.vals(ds, Bk.Term.Eql{z0, z1, z2}, False{}) == True{} : Bool}, hft)
    case Bk.Term.Rfl{}:
      K.bool.ff({El.Eval.vals(ds, Bk.Term.Rfl{}, False{}) == True{} : Bool}, hft)
    case Bk.Term.Rwt{z0, z1, z2}:
      K.bool.ff({El.Eval.vals(ds, Bk.Term.Rwt{z0, z1, z2}, False{}) == True{} : Bool}, hft)

def se.app_f.val(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  +hv: {El.Eval.vals(ds, Bk.Term.App{q, f, x}, False{}) == True{} : Bool}) ->
  {El.Eval.vals(ds, f, False{}) == True{} : Bool}:
  +h1 = K.bool.and_l(El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{})),
    El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x})), hv)
  +hft = K.bool.and_l(El.Eval.vals(ds, f, True{}), Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}), h1)
  +hw = K.bool.and_r(El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{})),
    El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x})), hv)
  +hwf = AP.am.cw.back(ds, f, Con{El.Arg{q, x}, Nil{}}, hw)
  se.app_f.val.go(f, ds, hft, hwf)

def se.app_f.step_val(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +x: Bk.Term, +f: Bk.Term, +r: Bk.Term,
  +hns: {El.Eval.step(ds, f) == None{} : Maybe<Bk.Term>},
  +hs: {El.Eval.step(ds, Bk.Term.App{q, f, x}) == Some{r} : Maybe<Bk.Term>}) ->
  {El.Eval.vals(ds, f, False{}) == True{} : Bool}:
  K.bool.case(El.Eval.vals(ds, f, False{}), {El.Eval.vals(ds, f, False{}) == True{} : Bool},
    +ht => ht,
    +hf =>
      +hn : {El.Eval.step(ds, Bk.Term.App{q, f, x}) == None{} : Maybe<Bk.Term>} =
        %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, hns) :
          {El.Eval.step.app(q, f, x, _, El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == None{} : Maybe<Bk.Term>}
        %Equal.sym(Bool, El.Eval.vals(ds, f, False{}), False{}, hf) :
          {El.Eval.step.app(q, f, x, None{}, _, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == None{} : Maybe<Bk.Term>}
        {==}
      K.bool.ff({El.Eval.vals(ds, f, False{}) == True{} : Bool},
        Equal.cong(Maybe<Bk.Term>, Bool, z => se.is_some_term(z), None{}, Some{r},
          Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.step(ds, Bk.Term.App{q, f, x}), Some{r},
            Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, f, x}), None{}, hn), hs))))

# --- Context 5: App{q, vf, []} with vf a value and live q ---

def se.step.app_x(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +vf: Bk.Term, +x: Bk.Term, +x2: Bk.Term,
  +hvf: {El.Eval.vals(ds, vf, False{}) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hs: {El.Eval.step(ds, x) == Some{x2} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, Bk.Term.App{q, vf, x}) == Some{Bk.Term.App{q, vf, x2}} : Maybe<Bk.Term>}:
  +hnsf = AP.am.ev.stops(ds, vf, hvf)
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, vf), None{}, hnsf) :
    {El.Eval.step.app(q, vf, x, _, El.Eval.vals(ds, vf, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, vf, x)) == Some{Bk.Term.App{q, vf, x2}} : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(ds, vf, False{}), True{}, hvf) :
    {El.Eval.step.app(q, vf, x, None{}, _, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, vf, x)) == Some{Bk.Term.App{q, vf, x2}} : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
    {El.Eval.step.app(q, vf, x, None{}, True{}, _, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, vf, x)) == Some{Bk.Term.App{q, vf, x2}} : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), Some{x2}, hs) :
    {El.Eval.step.app(q, vf, x, None{}, True{}, True{}, _, El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, vf, x)) == Some{Bk.Term.App{q, vf, x2}} : Maybe<Bk.Term>}
  {==}

def se.app_x.val(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +vf: Bk.Term, +x: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hv: {El.Eval.vals(ds, Bk.Term.App{q, vf, x}, False{}) == True{} : Bool}) ->
  {El.Eval.vals(ds, x, False{}) == True{} : Bool}:
  +h1 = K.bool.and_l(El.Eval.vals(ds, vf, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{})),
    El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, vf, x})), hv)
  +h2 = K.bool.and_r(El.Eval.vals(ds, vf, True{}), Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}), h1)
  %hl : {Bool.or(Bool.not(_), El.Eval.vals(ds, x, False{})) == True{} : Bool}
  h2

def se.app_x.step_val(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +vf: Bk.Term, +x: Bk.Term, +r: Bk.Term,
  +hvf: {El.Eval.vals(ds, vf, False{}) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hns: {El.Eval.step(ds, x) == None{} : Maybe<Bk.Term>},
  +hs: {El.Eval.step(ds, Bk.Term.App{q, vf, x}) == Some{r} : Maybe<Bk.Term>}) ->
  {El.Eval.vals(ds, x, False{}) == True{} : Bool}:
  +hnsf = AP.am.ev.stops(ds, vf, hvf)
  K.bool.case(El.Eval.vals(ds, x, False{}), {El.Eval.vals(ds, x, False{}) == True{} : Bool},
    +ht => ht,
    +hf =>
      +hn : {El.Eval.step(ds, Bk.Term.App{q, vf, x}) == None{} : Maybe<Bk.Term>} =
        %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, vf), None{}, hnsf) :
          {El.Eval.step.app(q, vf, x, _, El.Eval.vals(ds, vf, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, vf, x)) == None{} : Maybe<Bk.Term>}
        %Equal.sym(Bool, El.Eval.vals(ds, vf, False{}), True{}, hvf) :
          {El.Eval.step.app(q, vf, x, None{}, _, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, vf, x)) == None{} : Maybe<Bk.Term>}
        %Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
          {El.Eval.step.app(q, vf, x, None{}, True{}, _, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, vf, x)) == None{} : Maybe<Bk.Term>}
        %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), None{}, hns) :
          {El.Eval.step.app(q, vf, x, None{}, True{}, True{}, _, El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, vf, x)) == None{} : Maybe<Bk.Term>}
        %Equal.sym(Bool, El.Eval.vals(ds, x, False{}), False{}, hf) :
          {El.Eval.step.app(q, vf, x, None{}, True{}, True{}, None{}, _, El.Eval.redex(ds, q, vf, x)) == None{} : Maybe<Bk.Term>}
        {==}
      K.bool.ff({El.Eval.vals(ds, x, False{}) == True{} : Bool},
        Equal.cong(Maybe<Bk.Term>, Bool, z => se.is_some_term(z), None{}, Some{r},
          Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.step(ds, Bk.Term.App{q, vf, x}), Some{r},
            Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, vf, x}), None{}, hn), hs))))

# --- First-order Context Engine (CtxKind : Data -> 100% linear!) ---

type CtxKind is Data:
  CtxKind.let_v{q: Bk.Quan, f: Bk.Term}
  CtxKind.tup_a{q: Bk.Quan, b: Bk.Term}
  CtxKind.tup_b{q: Bk.Quan, va: Bk.Term}
  CtxKind.app_f{q: Bk.Quan, x: Bk.Term}
  CtxKind.app_x{q: Bk.Quan, vf: Bk.Term}

def Ctx.apply(ck: CtxKind, a: Bk.Term) -> Bk.Term:
  match ck:
    case CtxKind.let_v{q, f}:
      Bk.Term.Let{q, a, f}
    case CtxKind.tup_a{q, b}:
      Bk.Term.Tup{q, a, b}
    case CtxKind.tup_b{q, va}:
      Bk.Term.Tup{q, va, a}
    case CtxKind.app_f{q, x}:
      Bk.Term.App{q, a, x}
    case CtxKind.app_x{q, vf}:
      Bk.Term.App{q, vf, a}

def Ctx.ok(+ds: List<&2, Bk.Def>, ck: CtxKind) -> Bool:
  match ck:
    case CtxKind.let_v{q, _}:
      El.Quan.live(q)
    case CtxKind.tup_a{q, _}:
      El.Quan.live(q)
    case CtxKind.tup_b{_, va}:
      El.Eval.vals(ds, va, False{})
    case CtxKind.app_f{_, _}:
      True{}
    case CtxKind.app_x{q, vf}:
      El.Eval.vals(ds, vf, False{}) && El.Quan.live(q)

def se.ctx.sz(ck: CtxKind, +a: Bk.Term) -> {Nat.is_le(Pg.Term.size(a), Pg.Term.size(Ctx.apply(ck, a))) == True{} : Bool}:
  match ck:
    case CtxKind.let_v{_, +f}:
      se.nat_le_succ_r(Pg.Term.size(a), Nat.add(Pg.Term.size(a), Pg.Term.size(f)), se.nat_le_add_r(Pg.Term.size(a), Pg.Term.size(f)))
    case CtxKind.tup_a{_, +b}:
      se.nat_le_succ_r(Pg.Term.size(a), Nat.add(Pg.Term.size(a), Pg.Term.size(b)), se.nat_le_add_r(Pg.Term.size(a), Pg.Term.size(b)))
    case CtxKind.tup_b{_, +va}:
      se.nat_le_succ_r(Pg.Term.size(a), Nat.add(Pg.Term.size(va), Pg.Term.size(a)), se.nat_le_add_l(Pg.Term.size(va), Pg.Term.size(a)))
    case CtxKind.app_f{_, +x}:
      se.nat_le_succ_r(Pg.Term.size(a), Nat.add(Pg.Term.size(a), Pg.Term.size(x)), se.nat_le_add_r(Pg.Term.size(a), Pg.Term.size(x)))
    case CtxKind.app_x{_, +vf}:
      se.nat_le_succ_r(Pg.Term.size(a), Nat.add(Pg.Term.size(vf), Pg.Term.size(a)), se.nat_le_add_l(Pg.Term.size(vf), Pg.Term.size(a)))

def se.ctx.lift(ck: CtxKind, +ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term,
  +hok: {Ctx.ok(ds, ck) == True{} : Bool},
  +hs: {El.Eval.step(ds, a) == Some{b} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, Ctx.apply(ck, a)) == Some{Ctx.apply(ck, b)} : Maybe<Bk.Term>}:
  match ck:
    case CtxKind.let_v{+q, +f}:
      se.step.let_v(ds, q, a, b, f, hok, hs)
    case CtxKind.tup_a{+q, +tb}:
      se.step.tup_a(ds, q, a, b, tb, hok, hs)
    case CtxKind.tup_b{+q, +va}:
      se.step.tup_b(ds, q, va, a, b, hok, hs)
    case CtxKind.app_f{+q, +x}:
      se.step.app_f(ds, q, a, b, x, hs)
    case CtxKind.app_x{+q, +vf}:
      se.step.app_x(ds, q, vf, a, b,
        K.bool.and_l(El.Eval.vals(ds, vf, False{}), El.Quan.live(q), hok),
        K.bool.and_r(El.Eval.vals(ds, vf, False{}), El.Quan.live(q), hok), hs)

def se.ctx.val(ck: CtxKind, +ds: List<&2, Bk.Def>, +a: Bk.Term,
  +hok: {Ctx.ok(ds, ck) == True{} : Bool},
  +hv: {El.Eval.vals(ds, Ctx.apply(ck, a), False{}) == True{} : Bool}) ->
  {El.Eval.vals(ds, a, False{}) == True{} : Bool}:
  match ck:
    case CtxKind.let_v{_, _}:
      K.bool.ff({El.Eval.vals(ds, a, False{}) == True{} : Bool}, hv)
    case CtxKind.tup_a{+q, +b}:
      se.tup_a.val(ds, q, a, b, hok, hv)
    case CtxKind.tup_b{+q, +va}:
      K.bool.and_r(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, va, False{}), El.Eval.vals(ds, a, False{}), hv)
    case CtxKind.app_f{+q, +x}:
      se.app_f.val(ds, q, a, x, hv)
    case CtxKind.app_x{+q, +vf}:
      se.app_x.val(ds, q, vf, a, K.bool.and_r(El.Eval.vals(ds, vf, False{}), El.Quan.live(q), hok), hv)

def se.ctx.step_val(ck: CtxKind, +ds: List<&2, Bk.Def>, +a: Bk.Term, +r: Bk.Term,
  +hok: {Ctx.ok(ds, ck) == True{} : Bool},
  +hns: {El.Eval.step(ds, a) == None{} : Maybe<Bk.Term>},
  +hs: {El.Eval.step(ds, Ctx.apply(ck, a)) == Some{r} : Maybe<Bk.Term>}) ->
  {El.Eval.vals(ds, a, False{}) == True{} : Bool}:
  match ck:
    case CtxKind.let_v{+q, +f}:
      se.let_v.step_val(ds, q, f, a, r, hok, hns, hs)
    case CtxKind.tup_a{+q, +b}:
      se.tup_a.step_val(ds, q, b, a, r, hok, hns, hs)
    case CtxKind.tup_b{+q, +va}:
      K.bool.ff({El.Eval.vals(ds, a, False{}) == True{} : Bool},
        Equal.cong(Maybe<Bk.Term>, Bool, z => se.is_some_term(z), None{}, Some{r},
          Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.step(ds, Bk.Term.Tup{q, va, a}), Some{r},
            Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.Tup{q, va, a}), None{}, se.tup_b.none(ds, q, va, a, hok, hns)), hs)))
    case CtxKind.app_f{+q, +x}:
      se.app_f.step_val(ds, q, x, a, r, hns, hs)
    case CtxKind.app_x{+q, +vf}:
      se.app_x.step_val(ds, q, vf, a, r,
        K.bool.and_l(El.Eval.vals(ds, vf, False{}), El.Quan.live(q), hok),
        K.bool.and_r(El.Eval.vals(ds, vf, False{}), El.Quan.live(q), hok), hns, hs)

def se.ctx.nv(+ck: CtxKind, +ds: List<&2, Bk.Def>, +a: Bk.Term,
  +hok: {Ctx.ok(ds, ck) == True{} : Bool},
  +hnv: {El.Eval.vals(ds, a, False{}) == False{} : Bool}) ->
  {El.Eval.vals(ds, Ctx.apply(ck, a), False{}) == False{} : Bool}:
  K.bool.case(El.Eval.vals(ds, Ctx.apply(ck, a), False{}), {El.Eval.vals(ds, Ctx.apply(ck, a), False{}) == False{} : Bool},
    +ht => K.bool.tf({El.Eval.vals(ds, Ctx.apply(ck, a), False{}) == False{} : Bool},
      Equal.trans(Bool, True{}, El.Eval.vals(ds, a, False{}), False{},
        Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, se.ctx.val(ck, ds, a, hok, ht)), hnv)),
    +hf => hf)

def se.ctx.ns(ck: CtxKind, +ds: List<&2, Bk.Def>, +a: Bk.Term,
  +hok: {Ctx.ok(ds, ck) == True{} : Bool},
  +hnv: {El.Eval.vals(ds, a, False{}) == False{} : Bool},
  +hns: {El.Eval.step(ds, a) == None{} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, Ctx.apply(ck, a)) == None{} : Maybe<Bk.Term>}:
  match ck:
    case CtxKind.let_v{+q, +f}:
      %Equal.sym(Bool, El.Quan.live(q), True{}, hok) :
        {El.Eval.step.let(q, a, f, _, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Quan.fits(q, a)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, hns) :
        {El.Eval.step.let(q, a, f, True{}, _, El.Eval.vals(ds, a, False{}), El.Quan.fits(q, a)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), False{}, hnv) :
        {El.Eval.step.let(q, a, f, True{}, None{}, _, El.Quan.fits(q, a)) == None{} : Maybe<Bk.Term>}
      {==}
    case CtxKind.tup_a{+q, +b}:
      %Equal.sym(Bool, El.Quan.live(q), True{}, hok) :
        {El.Eval.step.tup(q, a, b, _, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, hns) :
        {El.Eval.step.tup(q, a, b, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), False{}, hnv) :
        {El.Eval.step.tup(q, a, b, True{}, None{}, _, El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
      {==}
    case CtxKind.tup_b{+q, +va}:
      se.tup_b.none(ds, q, va, a, hok, hns)
    case CtxKind.app_f{+q, +x}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, hns) :
        {El.Eval.step.app(q, a, x, _, El.Eval.vals(ds, a, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, a, x)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), False{}, hnv) :
        {El.Eval.step.app(q, a, x, None{}, _, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, a, x)) == None{} : Maybe<Bk.Term>}
      {==}
    case CtxKind.app_x{+q, +vf}:
      +hvf = K.bool.and_l(El.Eval.vals(ds, vf, False{}), El.Quan.live(q), hok)
      +hl = K.bool.and_r(El.Eval.vals(ds, vf, False{}), El.Quan.live(q), hok)
      +hnsf = AP.am.ev.stops(ds, vf, hvf)
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, vf), None{}, hnsf) :
        {El.Eval.step.app(q, vf, a, _, El.Eval.vals(ds, vf, False{}), El.Quan.live(q), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.redex(ds, q, vf, a)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, vf, False{}), True{}, hvf) :
        {El.Eval.step.app(q, vf, a, None{}, _, El.Quan.live(q), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.redex(ds, q, vf, a)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
        {El.Eval.step.app(q, vf, a, None{}, True{}, _, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.redex(ds, q, vf, a)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, hns) :
        {El.Eval.step.app(q, vf, a, None{}, True{}, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.redex(ds, q, vf, a)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), False{}, hnv) :
        {El.Eval.step.app(q, vf, a, None{}, True{}, True{}, None{}, _, El.Eval.redex(ds, q, vf, a)) == None{} : Maybe<Bk.Term>}
      {==}

def se.tb_proj.cons(
  +kp: Nat, +ds: List<&2, Bk.Def>, +e: Bk.Term, +e1: Bk.Term, +s: Nat,
  +hsze: {Nat.is_le(Pg.Term.size(e), s) == True{} : Bool},
  +ese: {El.Eval.step(ds, e) == Some{e1} : Maybe<Bk.Term>},
  res: &j:Nat -> &v:Bk.Term -> {Nat.is_le(j, kp) && SS.Eval.peak(ds, j, e1, v, s) && El.Eval.vals(ds, v, False{}) == True{} : Bool}
) -> &j:Nat -> &v:Bk.Term ->
  {Nat.is_le(j, 1n+kp) && SS.Eval.peak(ds, j, e, v, s) && El.Eval.vals(ds, v, False{}) == True{} : Bool}:
  (+j, p1) = res
  (+v, hj_raw) = p1
  +hj : {Nat.is_le(j, kp) && SS.Eval.peak(ds, j, e1, v, s) && El.Eval.vals(ds, v, False{}) == True{} : Bool} = hj_raw
  +h12 = K.bool.and_l(Nat.is_le(j, kp) && SS.Eval.peak(ds, j, e1, v, s), El.Eval.vals(ds, v, False{}), hj)
  +hjle = K.bool.and_l(Nat.is_le(j, kp), SS.Eval.peak(ds, j, e1, v, s), h12)
  +hjpk = K.bool.and_r(Nat.is_le(j, kp), SS.Eval.peak(ds, j, e1, v, s), h12)
  +hjv = K.bool.and_r(Nat.is_le(j, kp) && SS.Eval.peak(ds, j, e1, v, s), El.Eval.vals(ds, v, False{}), hj)
  +hpk_e : {SS.Eval.peak(ds, 1n+j, e, v, s) == True{} : Bool} =
    K.bool.and_i(Nat.is_le(Pg.Term.size(e), s),
      SS.Eval.peak.step(El.Eval.step(ds, e), x => SS.Eval.peak(ds, j, x, v, s)), hsze,
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, e), Some{e1}, ese) :
        {SS.Eval.peak.step(_, x => SS.Eval.peak(ds, j, x, v, s)) == True{} : Bool}
      hjpk)
  (1n+j, (v, K.bool.and_i(Nat.is_le(1n+j, 1n+kp) && SS.Eval.peak(ds, 1n+j, e, v, s), El.Eval.vals(ds, v, False{}),
    K.bool.and_i(Nat.is_le(1n+j, 1n+kp), SS.Eval.peak(ds, 1n+j, e, v, s), hjle, hpk_e), hjv)))

def se.tb_proj.step(
  se_opt: Maybe<Bk.Term>, sc_opt: Maybe<Bk.Term>, +kp: Nat, +ds: List<&2, Bk.Def>,
  +ck: CtxKind, +e: Bk.Term, +u: Bk.Term, +s: Nat,
  +hok: {Ctx.ok(ds, ck) == True{} : Bool},
  +hsze: {Nat.is_le(Pg.Term.size(e), s) == True{} : Bool},
  +hrc: {SS.Eval.peak.step(sc_opt, x => SS.Eval.peak(ds, kp, x, u, s)) == True{} : Bool},
  +ese: {El.Eval.step(ds, e) == se_opt : Maybe<Bk.Term>},
  +esc: {El.Eval.step(ds, Ctx.apply(ck, e)) == sc_opt : Maybe<Bk.Term>},
  rec: @+e1:Bk.Term -> {SS.Eval.peak(ds, kp, Ctx.apply(ck, e1), u, s) == True{} : Bool} ->
    &j:Nat -> &v:Bk.Term -> {Nat.is_le(j, kp) && SS.Eval.peak(ds, j, e1, v, s) && El.Eval.vals(ds, v, False{}) == True{} : Bool}
) -> &j:Nat -> &v:Bk.Term ->
  {Nat.is_le(j, 1n+kp) && SS.Eval.peak(ds, j, e, v, s) && El.Eval.vals(ds, v, False{}) == True{} : Bool}:
  match se_opt sc_opt:
    case None{} None{}:
      K.bool.ff(&j:Nat -> &v:Bk.Term ->
        {Nat.is_le(j, 1n+kp) && SS.Eval.peak(ds, j, e, v, s) && El.Eval.vals(ds, v, False{}) == True{} : Bool}, hrc)
    case None{} Some{+b}:
      +hve = se.ctx.step_val(ck, ds, e, b, hok, ese, esc)
      (0n, (e, K.bool.and_i(True{} && SS.Eval.peak(ds, 0n, e, e, s), El.Eval.vals(ds, e, False{}),
        K.bool.and_i(True{}, SS.Eval.peak(ds, 0n, e, e, s), {==},
          K.bool.and_i(Nat.is_le(Pg.Term.size(e), s), C.Term.is_eq(e, e), hsze, C.term.is_eq_refl(e))), hve)))
    case Some{+e1} None{}:
      K.bool.ff(&j:Nat -> &v:Bk.Term ->
        {Nat.is_le(j, 1n+kp) && SS.Eval.peak(ds, j, e, v, s) && El.Eval.vals(ds, v, False{}) == True{} : Bool}, hrc)
    case Some{+e1} Some{+b}:
      +ec : {Some{Ctx.apply(ck, e1)} == Some{b} : Maybe<Bk.Term>} =
        Equal.trans(Maybe<Bk.Term>, Some{Ctx.apply(ck, e1)}, El.Eval.step(ds, Ctx.apply(ck, e)), Some{b},
          Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, Ctx.apply(ck, e)), Some{Ctx.apply(ck, e1)}, se.ctx.lift(ck, ds, e, e1, hok, ese)), esc)
      +eb : {Ctx.apply(ck, e1) == b : Bk.Term} =
        Equal.cong(Maybe<Bk.Term>, Bk.Term, z => Maybe.default(&1, Bk.Term, z, b), Some{Ctx.apply(ck, e1)}, Some{b}, ec)
      +hpk1 : {SS.Eval.peak(ds, kp, Ctx.apply(ck, e1), u, s) == True{} : Bool} =
        %Equal.sym(Bk.Term, Ctx.apply(ck, e1), b, eb) : {SS.Eval.peak(ds, kp, _, u, s) == True{} : Bool}
        hrc
      se.tb_proj.cons(kp, ds, e, e1, s, hsze, ese, rec(e1, hpk1))

def se.tb_proj.go(
  k: Nat, +ds: List<&2, Bk.Def>, +ck: CtxKind, +e: Bk.Term, +u: Bk.Term, +s: Nat,
  +hok: {Ctx.ok(ds, ck) == True{} : Bool},
  +hp: {SS.Eval.peak(ds, k, Ctx.apply(ck, e), u, s) == True{} : Bool},
  +hvu: {El.Eval.vals(ds, u, False{}) == True{} : Bool}
) -> &j:Nat -> &v:Bk.Term ->
  {Nat.is_le(j, k) && SS.Eval.peak(ds, j, e, v, s) && El.Eval.vals(ds, v, False{}) == True{} : Bool}:
  match k:
    case 0n:
      +hsz_c = K.bool.and_l(Nat.is_le(Pg.Term.size(Ctx.apply(ck, e)), s), C.Term.is_eq(Ctx.apply(ck, e), u), hp)
      +eq = C.term.is_eq_ok(Ctx.apply(ck, e), u, K.bool.and_r(Nat.is_le(Pg.Term.size(Ctx.apply(ck, e)), s), C.Term.is_eq(Ctx.apply(ck, e), u), hp))
      +hvc : {El.Eval.vals(ds, Ctx.apply(ck, e), False{}) == True{} : Bool} =
        %Equal.sym(Bk.Term, Ctx.apply(ck, e), u, eq) : {El.Eval.vals(ds, _, False{}) == True{} : Bool}
        hvu
      +hve = se.ctx.val(ck, ds, e, hok, hvc)
      +hsze = se.nat_le_trans(Pg.Term.size(e), Pg.Term.size(Ctx.apply(ck, e)), s, se.ctx.sz(ck, e), hsz_c)
      (0n, (e, K.bool.and_i(True{} && SS.Eval.peak(ds, 0n, e, e, s), El.Eval.vals(ds, e, False{}),
        K.bool.and_i(True{}, SS.Eval.peak(ds, 0n, e, e, s), {==},
          K.bool.and_i(Nat.is_le(Pg.Term.size(e), s), C.Term.is_eq(e, e), hsze, C.term.is_eq_refl(e))), hve)))
    case 1n++kp:
      +hsz_c = K.bool.and_l(Nat.is_le(Pg.Term.size(Ctx.apply(ck, e)), s),
        SS.Eval.peak.step(El.Eval.step(ds, Ctx.apply(ck, e)), x => SS.Eval.peak(ds, kp, x, u, s)), hp)
      +hrc = K.bool.and_r(Nat.is_le(Pg.Term.size(Ctx.apply(ck, e)), s),
        SS.Eval.peak.step(El.Eval.step(ds, Ctx.apply(ck, e)), x => SS.Eval.peak(ds, kp, x, u, s)), hp)
      +hsze = se.nat_le_trans(Pg.Term.size(e), Pg.Term.size(Ctx.apply(ck, e)), s, se.ctx.sz(ck, e), hsz_c)
      se.tb_proj.step(El.Eval.step(ds, e), El.Eval.step(ds, Ctx.apply(ck, e)), kp, ds, ck, e, u, s,
        hok, hsze, hrc, {==}, {==},
        e1 => hpk1 => se.tb_proj.go(kp, ds, ck, e1, u, s, hok, hpk1, hvu))

def se.tb_proj.fin(
  +k: Nat, +n: Nat, +s: Nat, +cap: Nat, +ds: List<&2, Bk.Def>, +e: Bk.Term,
  +hkn: {Nat.is_le(k, n) == True{} : Bool},
  res: &j:Nat -> &v:Bk.Term -> {Nat.is_le(j, k) && SS.Eval.peak(ds, j, e, v, s) && El.Eval.vals(ds, v, False{}) == True{} : Bool}
) -> SS.TermBound(ds, e, SS.Bound.fin{n, s, cap}):
  (+j, p1) = res
  (+v, hj_raw) = p1
  +hj : {Nat.is_le(j, k) && SS.Eval.peak(ds, j, e, v, s) && El.Eval.vals(ds, v, False{}) == True{} : Bool} = hj_raw
  +h12 = K.bool.and_l(Nat.is_le(j, k) && SS.Eval.peak(ds, j, e, v, s), El.Eval.vals(ds, v, False{}), hj)
  +hjk = K.bool.and_l(Nat.is_le(j, k), SS.Eval.peak(ds, j, e, v, s), h12)
  +hjpk = K.bool.and_r(Nat.is_le(j, k), SS.Eval.peak(ds, j, e, v, s), h12)
  +hjv = K.bool.and_r(Nat.is_le(j, k) && SS.Eval.peak(ds, j, e, v, s), El.Eval.vals(ds, v, False{}), hj)
  (j, (v, K.bool.and_i(Nat.is_le(j, n) && SS.Eval.peak(ds, j, e, v, s), El.Eval.vals(ds, v, False{}),
    K.bool.and_i(Nat.is_le(j, n), SS.Eval.peak(ds, j, e, v, s), se.nat_le_trans(j, k, n, hjk, hkn), hjpk), hjv)))

def se.tb_proj(
  +ds: List<&2, Bk.Def>, +ck: CtxKind, +e: Bk.Term, bd: SS.Bound,
  +hok: {Ctx.ok(ds, ck) == True{} : Bool},
  tb: SS.TermBound(ds, Ctx.apply(ck, e), bd)
) -> SS.TermBound(ds, e, bd):
  match bd tb:
    case SS.Bound.any{} _:
      Unit{}
    case SS.Bound.fin{+n, +s, +cap} tb1:
      (+k, p1) = tb1
      (+u, hp_raw) = p1
      +hp : {Nat.is_le(k, n) && SS.Eval.peak(ds, k, Ctx.apply(ck, e), u, s) && El.Eval.vals(ds, u, False{}) == True{} : Bool} = hp_raw
      +h12 = K.bool.and_l(Nat.is_le(k, n) && SS.Eval.peak(ds, k, Ctx.apply(ck, e), u, s), El.Eval.vals(ds, u, False{}), hp)
      +hkn = K.bool.and_l(Nat.is_le(k, n), SS.Eval.peak(ds, k, Ctx.apply(ck, e), u, s), h12)
      +hpk = K.bool.and_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, Ctx.apply(ck, e), u, s), h12)
      +hvu = K.bool.and_r(Nat.is_le(k, n) && SS.Eval.peak(ds, k, Ctx.apply(ck, e), u, s), El.Eval.vals(ds, u, False{}), hp)
      se.tb_proj.fin(k, n, s, cap, ds, e, hkn, se.tb_proj.go(k, ds, ck, e, u, s, hok, hpk, hvu))

def se.steps_lift.go(
  m: Maybe<Bk.Term>, +kp: Nat, +ds: List<&2, Bk.Def>, +ck: CtxKind, +a: Bk.Term, +b: Bk.Term,
  +hok: {Ctx.ok(ds, ck) == True{} : Bool},
  +hs: {El.Eval.run(kp, ds, El.Eval.step(ds, a)) == Some{b} : Maybe<Bk.Term>},
  +em: {El.Eval.step(ds, a) == m : Maybe<Bk.Term>},
  rec: @+x:Bk.Term -> {El.Eval.steps(kp, ds, x) == Some{b} : Maybe<Bk.Term>} ->
    {El.Eval.steps(kp, ds, Ctx.apply(ck, x)) == Some{Ctx.apply(ck, b)} : Maybe<Bk.Term>}
) -> {El.Eval.run(kp, ds, El.Eval.step(ds, Ctx.apply(ck, a))) == Some{Ctx.apply(ck, b)} : Maybe<Bk.Term>}:
  match m:
    case None{}:
      +hbad : {El.Eval.run(kp, ds, None{}) == Some{b} : Maybe<Bk.Term>} =
        (%em : {El.Eval.run(kp, ds, _) == Some{b} : Maybe<Bk.Term>}; hs)
      +hnone = se.eval_run.none(kp, ds)
      K.bool.ff({El.Eval.run(kp, ds, El.Eval.step(ds, Ctx.apply(ck, a))) == Some{Ctx.apply(ck, b)} : Maybe<Bk.Term>},
        Equal.cong(Maybe<Bk.Term>, Bool, z => se.is_some_term(z), None{}, Some{b},
          Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(kp, ds, None{}), Some{b},
            Equal.sym(Maybe<Bk.Term>, El.Eval.run(kp, ds, None{}), None{}, hnone), hbad)))
    case Some{+x}:
      +ec = se.ctx.lift(ck, ds, a, x, hok, em)
      +hsx : {El.Eval.steps(kp, ds, x) == Some{b} : Maybe<Bk.Term>} =
        (%em : {El.Eval.run(kp, ds, _) == Some{b} : Maybe<Bk.Term>}; hs)
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, Ctx.apply(ck, a)), Some{Ctx.apply(ck, x)}, ec) :
        {El.Eval.run(kp, ds, _) == Some{Ctx.apply(ck, b)} : Maybe<Bk.Term>}
      rec(x, hsx)

def se.steps_lift(
  k: Nat, +ds: List<&2, Bk.Def>, +ck: CtxKind, +a: Bk.Term, +b: Bk.Term,
  +hok: {Ctx.ok(ds, ck) == True{} : Bool},
  +hs: {El.Eval.steps(k, ds, a) == Some{b} : Maybe<Bk.Term>}
) -> {El.Eval.steps(k, ds, Ctx.apply(ck, a)) == Some{Ctx.apply(ck, b)} : Maybe<Bk.Term>}:
  match k:
    case 0n:
      +eq : {a == b : Bk.Term} = Equal.cong(Maybe<Bk.Term>, Bk.Term, z => Maybe.default(&1, Bk.Term, z, b), Some{a}, Some{b}, hs)
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{Ctx.apply(ck, z)}, a, b, eq)
    case 1n++kp:
      se.steps_lift.go(El.Eval.step(ds, a), kp, ds, ck, a, b, hok, hs, {==},
        x => hsx => se.steps_lift(kp, ds, ck, x, b, hok, hsx))

def se.stuck_lift(
  +ds: List<&2, Bk.Def>, +ck: CtxKind, +a: Bk.Term,
  +hok: {Ctx.ok(ds, ck) == True{} : Bool},
  hs: SS.Eval.stuck(ds, a)
) -> SS.Eval.stuck(ds, Ctx.apply(ck, a)):
  (+k, p1) = hs
  (+u, p2) = p1
  (+hk, p3) = p2
  (hnvu_raw, hnsu) = p3
  +hnvu : {El.Eval.vals(ds, u, False{}) == False{} : Bool} = hnvu_raw
  (k, (Ctx.apply(ck, u), (se.steps_lift(k, ds, ck, a, u, hok, hk),
    (se.ctx.nv(ck, ds, u, hok, hnvu), se.ctx.ns(ck, ds, u, hok, hnvu, hnsu)))))

# Concrete wrappers for all 5 contexts + Spine
def se.tb.let_v(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, +bd: SS.Bound,
  +hl: {El.Quan.live(q) == True{} : Bool},
  tb: SS.TermBound(ds, Bk.Term.Let{q, v, f}, bd)) -> SS.TermBound(ds, v, bd):
  se.tb_proj(ds, CtxKind.let_v{q, f}, v, bd, hl, tb)

def se.steps.let_v(+k: Nat, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +v: Bk.Term, +v2: Bk.Term, +f: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hs: {El.Eval.steps(k, ds, v) == Some{v2} : Maybe<Bk.Term>}) ->
  {El.Eval.steps(k, ds, Bk.Term.Let{q, v, f}) == Some{Bk.Term.Let{q, v2, f}} : Maybe<Bk.Term>}:
  se.steps_lift(k, ds, CtxKind.let_v{q, f}, v, v2, hl, hs)

def se.stuck.let_v(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool},
  hs: SS.Eval.stuck(ds, v)) -> SS.Eval.stuck(ds, Bk.Term.Let{q, v, f}):
  se.stuck_lift(ds, CtxKind.let_v{q, f}, v, hl, hs)

def se.tb.tup_a(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +bd: SS.Bound,
  +hl: {El.Quan.live(q) == True{} : Bool},
  tb: SS.TermBound(ds, Bk.Term.Tup{q, a, b}, bd)) -> SS.TermBound(ds, a, bd):
  se.tb_proj(ds, CtxKind.tup_a{q, b}, a, bd, hl, tb)

def se.steps.tup_a(+k: Nat, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hs: {El.Eval.steps(k, ds, a) == Some{a2} : Maybe<Bk.Term>}) ->
  {El.Eval.steps(k, ds, Bk.Term.Tup{q, a, b}) == Some{Bk.Term.Tup{q, a2, b}} : Maybe<Bk.Term>}:
  se.steps_lift(k, ds, CtxKind.tup_a{q, b}, a, a2, hl, hs)

def se.stuck.tup_a(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool},
  hs: SS.Eval.stuck(ds, a)) -> SS.Eval.stuck(ds, Bk.Term.Tup{q, a, b}):
  se.stuck_lift(ds, CtxKind.tup_a{q, b}, a, hl, hs)

def se.tb.tup_b(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +va: Bk.Term, +b: Bk.Term, +bd: SS.Bound,
  +hva: {El.Eval.vals(ds, va, False{}) == True{} : Bool},
  tb: SS.TermBound(ds, Bk.Term.Tup{q, va, b}, bd)) -> SS.TermBound(ds, b, bd):
  se.tb_proj(ds, CtxKind.tup_b{q, va}, b, bd, hva, tb)

def se.steps.tup_b(+k: Nat, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +va: Bk.Term, +b: Bk.Term, +b2: Bk.Term,
  +hva: {El.Eval.vals(ds, va, False{}) == True{} : Bool},
  +hs: {El.Eval.steps(k, ds, b) == Some{b2} : Maybe<Bk.Term>}) ->
  {El.Eval.steps(k, ds, Bk.Term.Tup{q, va, b}) == Some{Bk.Term.Tup{q, va, b2}} : Maybe<Bk.Term>}:
  se.steps_lift(k, ds, CtxKind.tup_b{q, va}, b, b2, hva, hs)

def se.stuck.tup_b(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +va: Bk.Term, +b: Bk.Term,
  +hva: {El.Eval.vals(ds, va, False{}) == True{} : Bool},
  hs: SS.Eval.stuck(ds, b)) -> SS.Eval.stuck(ds, Bk.Term.Tup{q, va, b}):
  se.stuck_lift(ds, CtxKind.tup_b{q, va}, b, hva, hs)

def se.tb.app_f(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +bd: SS.Bound,
  tb: SS.TermBound(ds, Bk.Term.App{q, f, x}, bd)) -> SS.TermBound(ds, f, bd):
  se.tb_proj(ds, CtxKind.app_f{q, x}, f, bd, {==}, tb)

def se.steps.app_f(+k: Nat, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term,
  +hs: {El.Eval.steps(k, ds, f) == Some{f2} : Maybe<Bk.Term>}) ->
  {El.Eval.steps(k, ds, Bk.Term.App{q, f, x}) == Some{Bk.Term.App{q, f2, x}} : Maybe<Bk.Term>}:
  se.steps_lift(k, ds, CtxKind.app_f{q, x}, f, f2, {==}, hs)

def se.stuck.app_f(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  hs: SS.Eval.stuck(ds, f)) -> SS.Eval.stuck(ds, Bk.Term.App{q, f, x}):
  se.stuck_lift(ds, CtxKind.app_f{q, x}, f, {==}, hs)

def se.tb.app_x(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +vf: Bk.Term, +x: Bk.Term, +bd: SS.Bound,
  +hvf: {El.Eval.vals(ds, vf, False{}) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool},
  tb: SS.TermBound(ds, Bk.Term.App{q, vf, x}, bd)) -> SS.TermBound(ds, x, bd):
  se.tb_proj(ds, CtxKind.app_x{q, vf}, x, bd, K.bool.and_i(El.Eval.vals(ds, vf, False{}), El.Quan.live(q), hvf, hl), tb)

def se.steps.app_x(+k: Nat, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +vf: Bk.Term, +x: Bk.Term, +x2: Bk.Term,
  +hvf: {El.Eval.vals(ds, vf, False{}) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hs: {El.Eval.steps(k, ds, x) == Some{x2} : Maybe<Bk.Term>}) ->
  {El.Eval.steps(k, ds, Bk.Term.App{q, vf, x}) == Some{Bk.Term.App{q, vf, x2}} : Maybe<Bk.Term>}:
  se.steps_lift(k, ds, CtxKind.app_x{q, vf}, x, x2, K.bool.and_i(El.Eval.vals(ds, vf, False{}), El.Quan.live(q), hvf, hl), hs)

def se.stuck.app_x(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +vf: Bk.Term, +x: Bk.Term,
  +hvf: {El.Eval.vals(ds, vf, False{}) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool},
  hs: SS.Eval.stuck(ds, x)) -> SS.Eval.stuck(ds, Bk.Term.App{q, vf, x}):
  se.stuck_lift(ds, CtxKind.app_x{q, vf}, x, K.bool.and_i(El.Eval.vals(ds, vf, False{}), El.Quan.live(q), hvf, hl), hs)

# --- Spine lifting (El.Term.spine(args, head)) ---

def se.step.spine_head(args: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +h: Bk.Term, +h2: Bk.Term,
  +hs: {El.Eval.step(ds, h) == Some{h2} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, El.Term.spine(args, h)) == Some{El.Term.spine(args, h2)} : Maybe<Bk.Term>}:
  match args:
    case Nil{}:
      hs
    case Con{El.Arg{+q, +x}, rest}:
      se.step.spine_head(rest, ds, Bk.Term.App{q, h, x}, Bk.Term.App{q, h2, x}, se.step.app_f(ds, q, h, h2, x, hs))

def se.steps.spine_head(+k: Nat, args: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +h: Bk.Term, +h2: Bk.Term,
  +hs: {El.Eval.steps(k, ds, h) == Some{h2} : Maybe<Bk.Term>}) ->
  {El.Eval.steps(k, ds, El.Term.spine(args, h)) == Some{El.Term.spine(args, h2)} : Maybe<Bk.Term>}:
  match args:
    case Nil{}:
      hs
    case Con{El.Arg{+q, +x}, rest}:
      se.steps.spine_head(k, rest, ds, Bk.Term.App{q, h, x}, Bk.Term.App{q, h2, x}, se.steps.app_f(k, ds, q, h, h2, x, hs))

def se.tb.spine_head(args: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +h: Bk.Term, +bd: SS.Bound,
  tb: SS.TermBound(ds, El.Term.spine(args, h), bd)) -> SS.TermBound(ds, h, bd):
  match args:
    case Nil{}:
      tb
    case Con{El.Arg{+q, +x}, rest}:
      se.tb.app_f(ds, q, h, x, bd, se.tb.spine_head(rest, ds, Bk.Term.App{q, h, x}, bd, tb))

def se.stuck.spine_head(args: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +h: Bk.Term,
  hs: SS.Eval.stuck(ds, h)) -> SS.Eval.stuck(ds, El.Term.spine(args, h)):
  match args:
    case Nil{}:
      hs
    case Con{El.Arg{+q, +x}, rest}:
      se.stuck.spine_head(rest, ds, Bk.Term.App{q, h, x}, se.stuck.app_f(ds, q, h, x, hs))

# --- Substitution & Spine identities ---

def se.spine_term(sp: Cg.Cg.Spine, +env_ts: List<&2, Bk.Term>) -> Bk.Term:
  match sp:
    case Cg.Cg.Spine{h, as}:
      El.Term.spine(SS.ArgsToEl(as, env_ts), El.Term.subst(h, env_ts, 0n))

def se.subst_spine_go(t: Bk.Term, acc: List<&2, Cg.Cg.Arg>, +env_ts: List<&2, Bk.Term>) ->
  {El.Term.spine(SS.ArgsToEl(acc, env_ts), El.Term.subst(t, env_ts, 0n)) ==
    se.spine_term(Cg.Cg.spine.go(t, acc), env_ts) : Bk.Term}:
  match t:
    case Bk.Term.App{q, f, x}:
      se.subst_spine_go(f, Con{Cg.Cg.Arg{q, x}, acc}, env_ts)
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
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

# --- Unconditional substitution / instantiation identity (se.subst.inst) ---

def se.nat_add_comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, se.nat_add_zero(b))
    case 1n++p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, b), Nat.add(b, p), se.nat_add_comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), N.add_succ_r(b, p)))

def se.nat_lt_false_to_le(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == False{} : Bool}) ->
  {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case _ 0n:
      se.nat_le_zero(a)
    case 0n 1n+_:
      K.bool.tf({False{} == True{} : Bool}, h)
    case 1n+ap 1n+bp:
      se.nat_lt_false_to_le(ap, bp, h)

def se.nat_lt_to_succ_r(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  se.nat_lt_of_succ_le(a, 1n+b, se.nat_le_succ_r(1n+a, b, se.nat_succ_le_of_lt(a, b, h)))

def se.nat_lt_add_same(+a: Nat, +b: Nat, c: Nat) ->
  {Nat.is_lt(Nat.add(a, c), Nat.add(b, c)) == Nat.is_lt(a, b) : Bool}:
  match c:
    case 0n:
      %Equal.sym(Nat, Nat.add(a, 0n), a, se.nat_add_zero(a)) : {Nat.is_lt(_, Nat.add(b, 0n)) == Nat.is_lt(a, b) : Bool}
      %Equal.sym(Nat, Nat.add(b, 0n), b, se.nat_add_zero(b)) : {Nat.is_lt(a, _) == Nat.is_lt(a, b) : Bool}
      {==}
    case 1n++cp:
      %Equal.sym(Nat, Nat.add(a, 1n+cp), 1n+Nat.add(a, cp), N.add_succ_r(a, cp)) :
        {Nat.is_lt(_, Nat.add(b, 1n+cp)) == Nat.is_lt(a, b) : Bool}
      %Equal.sym(Nat, Nat.add(b, 1n+cp), 1n+Nat.add(b, cp), N.add_succ_r(b, cp)) :
        {Nat.is_lt(1n+Nat.add(a, cp), _) == Nat.is_lt(a, b) : Bool}
      se.nat_lt_add_same(a, b, cp)

def se.nat_lt_succ_false(i: Nat, d: Nat, +h: {Nat.is_lt(i, d) == False{} : Bool}) ->
  {Nat.is_lt(Nat.add(i, 1n), d) == False{} : Bool}:
  match i d:
    case _ 0n:
      {==}
    case 0n 1n+dp:
      K.bool.tf({Nat.is_lt(0n, dp) == False{} : Bool}, h)
    case 1n+ip 1n+dp:
      se.nat_lt_succ_false(ip, dp, h)

def se.nat_sub_add1(i: Nat, d: Nat, +h: {Nat.is_le(d, i) == True{} : Bool}) ->
  {Nat.sub(Nat.add(i, 1n), d) == 1n+Nat.sub(i, d) : Nat}:
  match i d:
    case +i0 0n:
      Equal.trans(Nat, Nat.sub(Nat.add(i0, 1n), 0n), Nat.add(i0, 1n), 1n+Nat.sub(i0, 0n),
        se.nat_sub_zero(Nat.add(i0, 1n)),
        Equal.trans(Nat, Nat.add(i0, 1n), 1n+i0, 1n+Nat.sub(i0, 0n),
          se.nat_add_comm(i0, 1n),
          Equal.cong(Nat, Nat, z => 1n+z, i0, Nat.sub(i0, 0n), Equal.sym(Nat, Nat.sub(i0, 0n), i0, se.nat_sub_zero(i0)))))
    case 0n 1n+dp:
      K.bool.ff({Nat.sub(1n, 1n+dp) == 1n : Nat}, h)
    case 1n+ip 1n+dp:
      se.nat_sub_add1(ip, dp, h)

def se.shift_succ_var(lt: Bool, +i: Nat, +d: Nat, +c: Nat, +elt: {Nat.is_lt(i, c) == lt : Bool}) ->
  {El.Term.shift(Bk.Term.Var{El.Term.shift.at(lt, i, d)}, 1n, Nat.add(c, d)) ==
    Bk.Term.Var{El.Term.shift.at(lt, i, 1n+d)} : Bk.Term}:
  match lt:
    case True{}:
      +hlt : {Nat.is_lt(i, Nat.add(c, d)) == True{} : Bool} =
        se.nat_lt_of_succ_le(i, Nat.add(c, d), se.nat_le_trans(1n+i, c, Nat.add(c, d), se.nat_succ_le_of_lt(i, c, elt), se.nat_le_add_r(c, d)))
      %Equal.sym(Bool, Nat.is_lt(i, Nat.add(c, d)), True{}, hlt) :
        {Bk.Term.Var{El.Term.shift.at(_, i, 1n)} == Bk.Term.Var{i} : Bk.Term}
      {==}
    case False{}:
      +hf : {Nat.is_lt(Nat.add(i, d), Nat.add(c, d)) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(Nat.add(i, d), Nat.add(c, d)), Nat.is_lt(i, c), False{},
          se.nat_lt_add_same(i, c, d), elt)
      %Equal.sym(Bool, Nat.is_lt(Nat.add(i, d), Nat.add(c, d)), False{}, hf) :
        {Bk.Term.Var{El.Term.shift.at(_, Nat.add(i, d), 1n)} == Bk.Term.Var{Nat.add(i, 1n+d)} : Bk.Term}
      +ea : {Nat.add(Nat.add(i, d), 1n) == Nat.add(i, 1n+d) : Nat} =
        Equal.trans(Nat, Nat.add(Nat.add(i, d), 1n), Nat.add(i, Nat.add(d, 1n)), Nat.add(i, 1n+d),
          se.nat_add_assoc(i, d, 1n),
          Equal.cong(Nat, Nat, z => Nat.add(i, z), Nat.add(d, 1n), 1n+d, se.nat_add_comm(d, 1n)))
      Equal.cong(Nat, Bk.Term, z => Bk.Term.Var{z}, Nat.add(Nat.add(i, d), 1n), Nat.add(i, 1n+d), ea)

def se.shift_succ(t: Bk.Term, +d: Nat, +c: Nat) ->
  {El.Term.shift(El.Term.shift(t, d, c), 1n, Nat.add(c, d)) == El.Term.shift(t, 1n+d, c) : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      se.shift_succ_var(Nat.is_lt(i, c), i, d, c, {==})
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      %se.shift_succ(x, d, c) :
        {Bk.Term.Ann{El.Term.shift(El.Term.shift(x, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(T, d, c), 1n, Nat.add(c, d))} ==
         Bk.Term.Ann{_, El.Term.shift(T, 1n+d, c)} : Bk.Term}
      %se.shift_succ(T, d, c) :
        {Bk.Term.Ann{El.Term.shift(El.Term.shift(x, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(T, d, c), 1n, Nat.add(c, d))} ==
         Bk.Term.Ann{El.Term.shift(El.Term.shift(x, d, c), 1n, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      %se.shift_succ(v, d, c) :
        {Bk.Term.Let{q, El.Term.shift(El.Term.shift(v, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(f, d, 1n+c), 1n, 1n+Nat.add(c, d))} ==
         Bk.Term.Let{q, _, El.Term.shift(f, 1n+d, 1n+c)} : Bk.Term}
      %se.shift_succ(f, d, 1n+c) :
        {Bk.Term.Let{q, El.Term.shift(El.Term.shift(v, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(f, d, 1n+c), 1n, 1n+Nat.add(c, d))} ==
         Bk.Term.Let{q, El.Term.shift(El.Term.shift(v, d, c), 1n, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{+q}:
      %se.shift_succ(q, d, c) : {Bk.Term.Typ{El.Term.shift(El.Term.shift(q, d, c), 1n, Nat.add(c, d))} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{+a, +b}:
      %se.shift_succ(a, d, c) :
        {Bk.Term.Min{El.Term.shift(El.Term.shift(a, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(b, d, c), 1n, Nat.add(c, d))} ==
         Bk.Term.Min{_, El.Term.shift(b, 1n+d, c)} : Bk.Term}
      %se.shift_succ(b, d, c) :
        {Bk.Term.Min{El.Term.shift(El.Term.shift(a, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(b, d, c), 1n, Nat.add(c, d))} ==
         Bk.Term.Min{El.Term.shift(El.Term.shift(a, d, c), 1n, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.All{+q, +A, +B}:
      %se.shift_succ(A, d, c) :
        {Bk.Term.All{q, El.Term.shift(El.Term.shift(A, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(B, d, 1n+c), 1n, 1n+Nat.add(c, d))} ==
         Bk.Term.All{q, _, El.Term.shift(B, 1n+d, 1n+c)} : Bk.Term}
      %se.shift_succ(B, d, 1n+c) :
        {Bk.Term.All{q, El.Term.shift(El.Term.shift(A, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(B, d, 1n+c), 1n, 1n+Nat.add(c, d))} ==
         Bk.Term.All{q, El.Term.shift(El.Term.shift(A, d, c), 1n, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{+q, +f}:
      %se.shift_succ(f, d, 1n+c) :
        {Bk.Term.Lam{q, El.Term.shift(El.Term.shift(f, d, 1n+c), 1n, 1n+Nat.add(c, d))} == Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{+q, +f, +x}:
      %se.shift_succ(f, d, c) :
        {Bk.Term.App{q, El.Term.shift(El.Term.shift(f, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(x, d, c), 1n, Nat.add(c, d))} ==
         Bk.Term.App{q, _, El.Term.shift(x, 1n+d, c)} : Bk.Term}
      %se.shift_succ(x, d, c) :
        {Bk.Term.App{q, El.Term.shift(El.Term.shift(f, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(x, d, c), 1n, Nat.add(c, d))} ==
         Bk.Term.App{q, El.Term.shift(El.Term.shift(f, d, c), 1n, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{+q, +A, +B}:
      %se.shift_succ(A, d, c) :
        {Bk.Term.Sig{q, El.Term.shift(El.Term.shift(A, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(B, d, 1n+c), 1n, 1n+Nat.add(c, d))} ==
         Bk.Term.Sig{q, _, El.Term.shift(B, 1n+d, 1n+c)} : Bk.Term}
      %se.shift_succ(B, d, 1n+c) :
        {Bk.Term.Sig{q, El.Term.shift(El.Term.shift(A, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(B, d, 1n+c), 1n, 1n+Nat.add(c, d))} ==
         Bk.Term.Sig{q, El.Term.shift(El.Term.shift(A, d, c), 1n, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      %se.shift_succ(a, d, c) :
        {Bk.Term.Tup{q, El.Term.shift(El.Term.shift(a, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(b, d, c), 1n, Nat.add(c, d))} ==
         Bk.Term.Tup{q, _, El.Term.shift(b, 1n+d, c)} : Bk.Term}
      %se.shift_succ(b, d, c) :
        {Bk.Term.Tup{q, El.Term.shift(El.Term.shift(a, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(b, d, c), 1n, Nat.add(c, d))} ==
         Bk.Term.Tup{q, El.Term.shift(El.Term.shift(a, d, c), 1n, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{+h}:
      %se.shift_succ(h, d, c) : {Bk.Term.Prj{El.Term.shift(El.Term.shift(h, d, c), 1n, Nat.add(c, d))} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %se.shift_succ(h, d, c) :
        {Bk.Term.Mat{k, El.Term.shift(El.Term.shift(h, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(m, d, c), 1n, Nat.add(c, d))} ==
         Bk.Term.Mat{k, _, El.Term.shift(m, 1n+d, c)} : Bk.Term}
      %se.shift_succ(m, d, c) :
        {Bk.Term.Mat{k, El.Term.shift(El.Term.shift(h, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(m, d, c), 1n, Nat.add(c, d))} ==
         Bk.Term.Mat{k, El.Term.shift(El.Term.shift(h, d, c), 1n, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      %se.shift_succ(a, d, c) :
        {Bk.Term.Eql{El.Term.shift(El.Term.shift(a, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(b, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(T, d, c), 1n, Nat.add(c, d))} ==
         Bk.Term.Eql{_, El.Term.shift(b, 1n+d, c), El.Term.shift(T, 1n+d, c)} : Bk.Term}
      %se.shift_succ(b, d, c) :
        {Bk.Term.Eql{El.Term.shift(El.Term.shift(a, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(b, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(T, d, c), 1n, Nat.add(c, d))} ==
         Bk.Term.Eql{El.Term.shift(El.Term.shift(a, d, c), 1n, Nat.add(c, d)), _, El.Term.shift(T, 1n+d, c)} : Bk.Term}
      %se.shift_succ(T, d, c) :
        {Bk.Term.Eql{El.Term.shift(El.Term.shift(a, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(b, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(T, d, c), 1n, Nat.add(c, d))} ==
         Bk.Term.Eql{El.Term.shift(El.Term.shift(a, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(b, d, c), 1n, Nat.add(c, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %se.shift_succ(e, d, c) :
        {Bk.Term.Rwt{El.Term.shift(El.Term.shift(e, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(P, d, 2n+c), 1n, 2n+Nat.add(c, d)), El.Term.shift(El.Term.shift(f, d, c), 1n, Nat.add(c, d))} ==
         Bk.Term.Rwt{_, El.Term.shift(P, 1n+d, 2n+c), El.Term.shift(f, 1n+d, c)} : Bk.Term}
      %se.shift_succ(P, d, 2n+c) :
        {Bk.Term.Rwt{El.Term.shift(El.Term.shift(e, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(P, d, 2n+c), 1n, 2n+Nat.add(c, d)), El.Term.shift(El.Term.shift(f, d, c), 1n, Nat.add(c, d))} ==
         Bk.Term.Rwt{El.Term.shift(El.Term.shift(e, d, c), 1n, Nat.add(c, d)), _, El.Term.shift(f, 1n+d, c)} : Bk.Term}
      %se.shift_succ(f, d, c) :
        {Bk.Term.Rwt{El.Term.shift(El.Term.shift(e, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(P, d, 2n+c), 1n, 2n+Nat.add(c, d)), El.Term.shift(El.Term.shift(f, d, c), 1n, Nat.add(c, d))} ==
         Bk.Term.Rwt{El.Term.shift(El.Term.shift(e, d, c), 1n, Nat.add(c, d)), El.Term.shift(El.Term.shift(P, d, 2n+c), 1n, 2n+Nat.add(c, d)), _} : Bk.Term}
      {==}

def se.nat_lt_zero_false(i: Nat) -> {Nat.is_lt(i, 0n) == False{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+_:
      {==}

def se.subst_shift1_var(lt: Bool, +i: Nat, +v: Bk.Term, d: Nat, +elt: {Nat.is_lt(i, d) == lt : Bool}) ->
  {El.Term.lift(Con{v, Nil{}}, d, El.Term.shift.at(lt, i, 1n)) == Bk.Term.Var{i} : Bk.Term}:
  match lt d:
    case True{} 0n:
      K.bool.ff({El.Env.sub(Con{v, Nil{}}, i) == Bk.Term.Var{i} : Bk.Term},
        Equal.trans(Bool, False{}, Nat.is_lt(i, 0n), True{},
          Equal.sym(Bool, Nat.is_lt(i, 0n), False{}, se.nat_lt_zero_false(i)), elt))
    case True{} 1n++dp:
      %Equal.sym(Bool, Nat.is_lt(i, 1n+dp), True{}, elt) :
        {El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(Con{v, Nil{}}, Nat.sub(i, 1n+dp)), 1n+dp, 0n)) == Bk.Term.Var{i} : Bk.Term}
      {==}
    case False{} 0n:
      +es = se.nat_add_comm(i, 1n)
      %Equal.sym(Nat, Nat.add(i, 1n), 1n+i, es) : {El.Env.sub(Con{v, Nil{}}, _) == Bk.Term.Var{i} : Bk.Term}
      {==}
    case False{} 1n+dp:
      +d0 : Nat = 1n+dp
      +hle = se.nat_lt_false_to_le(i, d0, elt)
      +hnlt = se.nat_lt_succ_false(i, d0, elt)
      +esub = se.nat_sub_add1(i, d0, hle)
      +eadd = Equal.trans(Nat, Nat.add(Nat.sub(i, d0), d0), Nat.add(d0, Nat.sub(i, d0)), i,
        se.nat_add_comm(Nat.sub(i, d0), d0), se.nat_sub_add(d0, i, hle))
      %Equal.sym(Bool, Nat.is_lt(Nat.add(i, 1n), d0), False{}, hnlt) :
        {El.Term.lift.at(_, Nat.add(i, 1n), El.Term.shift(El.Env.sub(Con{v, Nil{}}, Nat.sub(Nat.add(i, 1n), d0)), d0, 0n)) == Bk.Term.Var{i} : Bk.Term}
      %Equal.sym(Nat, Nat.sub(Nat.add(i, 1n), d0), 1n+Nat.sub(i, d0), esub) :
        {El.Term.shift(El.Env.sub(Con{v, Nil{}}, _), d0, 0n) == Bk.Term.Var{i} : Bk.Term}
      %Equal.sym(Bool, Nat.is_lt(Nat.sub(i, d0), 0n), False{}, se.nat_lt_zero_false(Nat.sub(i, d0))) :
        {Bk.Term.Var{El.Term.shift.at(_, Nat.sub(i, d0), d0)} == Bk.Term.Var{i} : Bk.Term}
      Equal.cong(Nat, Bk.Term, z => Bk.Term.Var{z}, Nat.add(Nat.sub(i, d0), d0), i, eadd)

def se.subst_shift1(t: Bk.Term, +v: Bk.Term, +d: Nat) ->
  {El.Term.subst(El.Term.shift(t, 1n, d), Con{v, Nil{}}, d) == t : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      se.subst_shift1_var(Nat.is_lt(i, d), i, v, d, {==})
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      %se.subst_shift1(x, v, d) :
        {Bk.Term.Ann{El.Term.subst(El.Term.shift(x, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(T, 1n, d), Con{v, Nil{}}, d)} ==
         Bk.Term.Ann{_, T} : Bk.Term}
      %se.subst_shift1(T, v, d) :
        {Bk.Term.Ann{El.Term.subst(El.Term.shift(x, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(T, 1n, d), Con{v, Nil{}}, d)} ==
         Bk.Term.Ann{El.Term.subst(El.Term.shift(x, 1n, d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Let{+q, +a, +f}:
      %se.subst_shift1(a, v, d) :
        {Bk.Term.Let{q, El.Term.subst(El.Term.shift(a, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(f, 1n, 1n+d), Con{v, Nil{}}, 1n+d)} ==
         Bk.Term.Let{q, _, f} : Bk.Term}
      %se.subst_shift1(f, v, 1n+d) :
        {Bk.Term.Let{q, El.Term.subst(El.Term.shift(a, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(f, 1n, 1n+d), Con{v, Nil{}}, 1n+d)} ==
         Bk.Term.Let{q, El.Term.subst(El.Term.shift(a, 1n, d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{+q}:
      %se.subst_shift1(q, v, d) : {Bk.Term.Typ{El.Term.subst(El.Term.shift(q, 1n, d), Con{v, Nil{}}, d)} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{+a, +b}:
      %se.subst_shift1(a, v, d) :
        {Bk.Term.Min{El.Term.subst(El.Term.shift(a, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(b, 1n, d), Con{v, Nil{}}, d)} ==
         Bk.Term.Min{_, b} : Bk.Term}
      %se.subst_shift1(b, v, d) :
        {Bk.Term.Min{El.Term.subst(El.Term.shift(a, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(b, 1n, d), Con{v, Nil{}}, d)} ==
         Bk.Term.Min{El.Term.subst(El.Term.shift(a, 1n, d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.All{+q, +A, +B}:
      %se.subst_shift1(A, v, d) :
        {Bk.Term.All{q, El.Term.subst(El.Term.shift(A, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(B, 1n, 1n+d), Con{v, Nil{}}, 1n+d)} ==
         Bk.Term.All{q, _, B} : Bk.Term}
      %se.subst_shift1(B, v, 1n+d) :
        {Bk.Term.All{q, El.Term.subst(El.Term.shift(A, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(B, 1n, 1n+d), Con{v, Nil{}}, 1n+d)} ==
         Bk.Term.All{q, El.Term.subst(El.Term.shift(A, 1n, d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{+q, +f}:
      %se.subst_shift1(f, v, 1n+d) : {Bk.Term.Lam{q, El.Term.subst(El.Term.shift(f, 1n, 1n+d), Con{v, Nil{}}, 1n+d)} == Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{+q, +f, +x}:
      %se.subst_shift1(f, v, d) :
        {Bk.Term.App{q, El.Term.subst(El.Term.shift(f, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(x, 1n, d), Con{v, Nil{}}, d)} ==
         Bk.Term.App{q, _, x} : Bk.Term}
      %se.subst_shift1(x, v, d) :
        {Bk.Term.App{q, El.Term.subst(El.Term.shift(f, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(x, 1n, d), Con{v, Nil{}}, d)} ==
         Bk.Term.App{q, El.Term.subst(El.Term.shift(f, 1n, d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{+q, +A, +B}:
      %se.subst_shift1(A, v, d) :
        {Bk.Term.Sig{q, El.Term.subst(El.Term.shift(A, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(B, 1n, 1n+d), Con{v, Nil{}}, 1n+d)} ==
         Bk.Term.Sig{q, _, B} : Bk.Term}
      %se.subst_shift1(B, v, 1n+d) :
        {Bk.Term.Sig{q, El.Term.subst(El.Term.shift(A, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(B, 1n, 1n+d), Con{v, Nil{}}, 1n+d)} ==
         Bk.Term.Sig{q, El.Term.subst(El.Term.shift(A, 1n, d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      %se.subst_shift1(a, v, d) :
        {Bk.Term.Tup{q, El.Term.subst(El.Term.shift(a, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(b, 1n, d), Con{v, Nil{}}, d)} ==
         Bk.Term.Tup{q, _, b} : Bk.Term}
      %se.subst_shift1(b, v, d) :
        {Bk.Term.Tup{q, El.Term.subst(El.Term.shift(a, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(b, 1n, d), Con{v, Nil{}}, d)} ==
         Bk.Term.Tup{q, El.Term.subst(El.Term.shift(a, 1n, d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{+h}:
      %se.subst_shift1(h, v, d) : {Bk.Term.Prj{El.Term.subst(El.Term.shift(h, 1n, d), Con{v, Nil{}}, d)} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %se.subst_shift1(h, v, d) :
        {Bk.Term.Mat{k, El.Term.subst(El.Term.shift(h, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(m, 1n, d), Con{v, Nil{}}, d)} ==
         Bk.Term.Mat{k, _, m} : Bk.Term}
      %se.subst_shift1(m, v, d) :
        {Bk.Term.Mat{k, El.Term.subst(El.Term.shift(h, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(m, 1n, d), Con{v, Nil{}}, d)} ==
         Bk.Term.Mat{k, El.Term.subst(El.Term.shift(h, 1n, d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      %se.subst_shift1(a, v, d) :
        {Bk.Term.Eql{El.Term.subst(El.Term.shift(a, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(b, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(T, 1n, d), Con{v, Nil{}}, d)} ==
         Bk.Term.Eql{_, b, T} : Bk.Term}
      %se.subst_shift1(b, v, d) :
        {Bk.Term.Eql{El.Term.subst(El.Term.shift(a, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(b, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(T, 1n, d), Con{v, Nil{}}, d)} ==
         Bk.Term.Eql{El.Term.subst(El.Term.shift(a, 1n, d), Con{v, Nil{}}, d), _, T} : Bk.Term}
      %se.subst_shift1(T, v, d) :
        {Bk.Term.Eql{El.Term.subst(El.Term.shift(a, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(b, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(T, 1n, d), Con{v, Nil{}}, d)} ==
         Bk.Term.Eql{El.Term.subst(El.Term.shift(a, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(b, 1n, d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %se.subst_shift1(e, v, d) :
        {Bk.Term.Rwt{El.Term.subst(El.Term.shift(e, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(P, 1n, 2n+d), Con{v, Nil{}}, 2n+d), El.Term.subst(El.Term.shift(f, 1n, d), Con{v, Nil{}}, d)} ==
         Bk.Term.Rwt{_, P, f} : Bk.Term}
      %se.subst_shift1(P, v, 2n+d) :
        {Bk.Term.Rwt{El.Term.subst(El.Term.shift(e, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(P, 1n, 2n+d), Con{v, Nil{}}, 2n+d), El.Term.subst(El.Term.shift(f, 1n, d), Con{v, Nil{}}, d)} ==
         Bk.Term.Rwt{El.Term.subst(El.Term.shift(e, 1n, d), Con{v, Nil{}}, d), _, f} : Bk.Term}
      %se.subst_shift1(f, v, d) :
        {Bk.Term.Rwt{El.Term.subst(El.Term.shift(e, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(P, 1n, 2n+d), Con{v, Nil{}}, 2n+d), El.Term.subst(El.Term.shift(f, 1n, d), Con{v, Nil{}}, d)} ==
         Bk.Term.Rwt{El.Term.subst(El.Term.shift(e, 1n, d), Con{v, Nil{}}, d), El.Term.subst(El.Term.shift(P, 1n, 2n+d), Con{v, Nil{}}, 2n+d), _} : Bk.Term}
      {==}

def se.shift_zero(t: Bk.Term, +c: Nat) -> {El.Term.shift(t, 0n, c) == t : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      K.bool.case(Nat.is_lt(i, c), {Bk.Term.Var{El.Term.shift.at(Nat.is_lt(i, c), i, 0n)} == Bk.Term.Var{i} : Bk.Term},
        +ht => (%Equal.sym(Bool, Nat.is_lt(i, c), True{}, ht) : {Bk.Term.Var{El.Term.shift.at(_, i, 0n)} == Bk.Term.Var{i} : Bk.Term}; {==}),
        +hf => (%Equal.sym(Bool, Nat.is_lt(i, c), False{}, hf) : {Bk.Term.Var{El.Term.shift.at(_, i, 0n)} == Bk.Term.Var{i} : Bk.Term};
          Equal.cong(Nat, Bk.Term, z => Bk.Term.Var{z}, Nat.add(i, 0n), i, se.nat_add_zero(i))))
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      %se.shift_zero(x, c) : {Bk.Term.Ann{El.Term.shift(x, 0n, c), El.Term.shift(T, 0n, c)} == Bk.Term.Ann{_, T} : Bk.Term}
      %se.shift_zero(T, c) : {Bk.Term.Ann{El.Term.shift(x, 0n, c), El.Term.shift(T, 0n, c)} == Bk.Term.Ann{El.Term.shift(x, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Let{+q, +a, +f}:
      %se.shift_zero(a, c) : {Bk.Term.Let{q, El.Term.shift(a, 0n, c), El.Term.shift(f, 0n, 1n+c)} == Bk.Term.Let{q, _, f} : Bk.Term}
      %se.shift_zero(f, 1n+c) : {Bk.Term.Let{q, El.Term.shift(a, 0n, c), El.Term.shift(f, 0n, 1n+c)} == Bk.Term.Let{q, El.Term.shift(a, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{+q}:
      %se.shift_zero(q, c) : {Bk.Term.Typ{El.Term.shift(q, 0n, c)} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{+a, +b}:
      %se.shift_zero(a, c) : {Bk.Term.Min{El.Term.shift(a, 0n, c), El.Term.shift(b, 0n, c)} == Bk.Term.Min{_, b} : Bk.Term}
      %se.shift_zero(b, c) : {Bk.Term.Min{El.Term.shift(a, 0n, c), El.Term.shift(b, 0n, c)} == Bk.Term.Min{El.Term.shift(a, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.All{+q, +A, +B}:
      %se.shift_zero(A, c) : {Bk.Term.All{q, El.Term.shift(A, 0n, c), El.Term.shift(B, 0n, 1n+c)} == Bk.Term.All{q, _, B} : Bk.Term}
      %se.shift_zero(B, 1n+c) : {Bk.Term.All{q, El.Term.shift(A, 0n, c), El.Term.shift(B, 0n, 1n+c)} == Bk.Term.All{q, El.Term.shift(A, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{+q, +f}:
      %se.shift_zero(f, 1n+c) : {Bk.Term.Lam{q, El.Term.shift(f, 0n, 1n+c)} == Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{+q, +f, +x}:
      %se.shift_zero(f, c) : {Bk.Term.App{q, El.Term.shift(f, 0n, c), El.Term.shift(x, 0n, c)} == Bk.Term.App{q, _, x} : Bk.Term}
      %se.shift_zero(x, c) : {Bk.Term.App{q, El.Term.shift(f, 0n, c), El.Term.shift(x, 0n, c)} == Bk.Term.App{q, El.Term.shift(f, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{+q, +A, +B}:
      %se.shift_zero(A, c) : {Bk.Term.Sig{q, El.Term.shift(A, 0n, c), El.Term.shift(B, 0n, 1n+c)} == Bk.Term.Sig{q, _, B} : Bk.Term}
      %se.shift_zero(B, 1n+c) : {Bk.Term.Sig{q, El.Term.shift(A, 0n, c), El.Term.shift(B, 0n, 1n+c)} == Bk.Term.Sig{q, El.Term.shift(A, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      %se.shift_zero(a, c) : {Bk.Term.Tup{q, El.Term.shift(a, 0n, c), El.Term.shift(b, 0n, c)} == Bk.Term.Tup{q, _, b} : Bk.Term}
      %se.shift_zero(b, c) : {Bk.Term.Tup{q, El.Term.shift(a, 0n, c), El.Term.shift(b, 0n, c)} == Bk.Term.Tup{q, El.Term.shift(a, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{+h}:
      %se.shift_zero(h, c) : {Bk.Term.Prj{El.Term.shift(h, 0n, c)} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %se.shift_zero(h, c) : {Bk.Term.Mat{k, El.Term.shift(h, 0n, c), El.Term.shift(m, 0n, c)} == Bk.Term.Mat{k, _, m} : Bk.Term}
      %se.shift_zero(m, c) : {Bk.Term.Mat{k, El.Term.shift(h, 0n, c), El.Term.shift(m, 0n, c)} == Bk.Term.Mat{k, El.Term.shift(h, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      %se.shift_zero(a, c) : {Bk.Term.Eql{El.Term.shift(a, 0n, c), El.Term.shift(b, 0n, c), El.Term.shift(T, 0n, c)} == Bk.Term.Eql{_, b, T} : Bk.Term}
      %se.shift_zero(b, c) : {Bk.Term.Eql{El.Term.shift(a, 0n, c), El.Term.shift(b, 0n, c), El.Term.shift(T, 0n, c)} == Bk.Term.Eql{El.Term.shift(a, 0n, c), _, T} : Bk.Term}
      %se.shift_zero(T, c) : {Bk.Term.Eql{El.Term.shift(a, 0n, c), El.Term.shift(b, 0n, c), El.Term.shift(T, 0n, c)} == Bk.Term.Eql{El.Term.shift(a, 0n, c), El.Term.shift(b, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %se.shift_zero(e, c) : {Bk.Term.Rwt{El.Term.shift(e, 0n, c), El.Term.shift(P, 0n, 2n+c), El.Term.shift(f, 0n, c)} == Bk.Term.Rwt{_, P, f} : Bk.Term}
      %se.shift_zero(P, 2n+c) : {Bk.Term.Rwt{El.Term.shift(e, 0n, c), El.Term.shift(P, 0n, 2n+c), El.Term.shift(f, 0n, c)} == Bk.Term.Rwt{El.Term.shift(e, 0n, c), _, f} : Bk.Term}
      %se.shift_zero(f, c) : {Bk.Term.Rwt{El.Term.shift(e, 0n, c), El.Term.shift(P, 0n, 2n+c), El.Term.shift(f, 0n, c)} == Bk.Term.Rwt{El.Term.shift(e, 0n, c), El.Term.shift(P, 0n, 2n+c), _} : Bk.Term}
      {==}

def se.nat_sub_succ_ge(i: Nat, d: Nat, +h: {Nat.is_lt(i, 1n+d) == False{} : Bool}) ->
  {Nat.sub(i, d) == 1n+Nat.sub(i, 1n+d) : Nat}:
  match i d:
    case 0n _:
      K.bool.tf({0n == 1n : Nat}, h)
    case 1n++ip 0n:
      Equal.cong(Nat, Nat, z => 1n+z, ip, Nat.sub(ip, 0n), Equal.sym(Nat, Nat.sub(ip, 0n), ip, se.nat_sub_zero(ip)))
    case 1n+ip 1n+dp:
      se.nat_sub_succ_ge(ip, dp, h)

def se.nat_lt_of_ge_succ(i: Nat, d: Nat, +h: {Nat.is_lt(i, 1n+d) == False{} : Bool}) ->
  {Nat.is_lt(i, d) == False{} : Bool}:
  match i d:
    case 0n _:
      K.bool.tf({Nat.is_lt(0n, d) == False{} : Bool}, h)
    case 1n+_ 0n:
      {==}
    case 1n+ip 1n+dp:
      se.nat_lt_of_ge_succ(ip, dp, h)

def se.nat_eq_sub_zero(i: Nat, d: Nat, +h1: {Nat.is_lt(i, 1n+d) == True{} : Bool},
  +h2: {Nat.is_lt(i, d) == False{} : Bool}) -> {Nat.sub(i, d) == 0n : Nat}:
  match i d:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      K.bool.tf({0n == 0n : Nat}, h2)
    case 1n++ip 0n:
      K.bool.ff({1n+ip == 0n : Nat},
        Equal.trans(Bool, False{}, Nat.is_lt(ip, 0n), True{},
          Equal.sym(Bool, Nat.is_lt(ip, 0n), False{}, se.nat_lt_zero_false(ip)), h1))
    case 1n+ip 1n+dp:
      se.nat_eq_sub_zero(ip, dp, h1, h2)

def se.nat_lt_1_zero(i: Nat, +h: {Nat.is_lt(i, 1n) == True{} : Bool}) -> {i == 0n : Nat}:
  match i:
    case 0n:
      {==}
    case 1n++ip:
      K.bool.ff({1n+ip == 0n : Nat},
        Equal.trans(Bool, False{}, Nat.is_lt(ip, 0n), True{},
          Equal.sym(Bool, Nat.is_lt(ip, 0n), False{}, se.nat_lt_zero_false(ip)), h))

def se.subst_cons_var(lt1: Bool, +i: Nat, +env_ts: List<&2, Bk.Term>, +v: Bk.Term, d: Nat,
  +elt1: {Nat.is_lt(i, 1n+d) == lt1 : Bool}) ->
  {El.Term.subst(El.Term.lift.at(lt1, i, El.Term.shift(El.Env.sub(env_ts, Nat.sub(i, 1n+d)), 1n+d, 0n)), Con{v, Nil{}}, d) ==
    El.Term.lift(Con{v, env_ts}, d, i) : Bk.Term}:
  match lt1 d:
    case True{} 0n:
      +ez = se.nat_lt_1_zero(i, elt1)
      %Equal.sym(Nat, i, 0n, ez) : {El.Env.sub(Con{v, Nil{}}, _) == El.Env.sub(Con{v, env_ts}, _) : Bk.Term}
      {==}
    case True{} 1n++dp:
      +d0 : Nat = 1n+dp
      K.bool.case(Nat.is_lt(i, d0),
        {El.Term.lift.at(Nat.is_lt(i, d0), i, El.Term.shift(El.Env.sub(Con{v, Nil{}}, Nat.sub(i, d0)), d0, 0n)) ==
          El.Term.lift.at(Nat.is_lt(i, d0), i, El.Term.shift(El.Env.sub(Con{v, env_ts}, Nat.sub(i, d0)), d0, 0n)) : Bk.Term},
        +ht =>
          %Equal.sym(Bool, Nat.is_lt(i, d0), True{}, ht) :
            {El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(Con{v, Nil{}}, Nat.sub(i, d0)), d0, 0n)) ==
             El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(Con{v, env_ts}, Nat.sub(i, d0)), d0, 0n)) : Bk.Term}
          {==},
        +hf =>
          +ez = se.nat_eq_sub_zero(i, d0, elt1, hf)
          %Equal.sym(Bool, Nat.is_lt(i, d0), False{}, hf) :
            {El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(Con{v, Nil{}}, Nat.sub(i, d0)), d0, 0n)) ==
             El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(Con{v, env_ts}, Nat.sub(i, d0)), d0, 0n)) : Bk.Term}
          %Equal.sym(Nat, Nat.sub(i, d0), 0n, ez) :
            {El.Term.shift(El.Env.sub(Con{v, Nil{}}, _), d0, 0n) == El.Term.shift(El.Env.sub(Con{v, env_ts}, _), d0, 0n) : Bk.Term}
          {==})
    case False{} 0n:
      +t0 = El.Env.sub(env_ts, Nat.sub(i, 1n))
      +e1 : {El.Term.subst(El.Term.shift(t0, 1n, 0n), Con{v, Nil{}}, 0n) == t0 : Bk.Term} = se.subst_shift1(t0, v, 0n)
      +esub : {i == 1n+Nat.sub(i, 1n) : Nat} =
        Equal.trans(Nat, i, Nat.sub(i, 0n), 1n+Nat.sub(i, 1n),
          Equal.sym(Nat, Nat.sub(i, 0n), i, se.nat_sub_zero(i)),
          se.nat_sub_succ_ge(i, 0n, elt1))
      %Equal.sym(Nat, i, 1n+Nat.sub(i, 1n), esub) :
        {El.Term.subst(El.Term.shift(t0, 1n, 0n), Con{v, Nil{}}, 0n) == El.Env.sub(Con{v, env_ts}, _) : Bk.Term}
      e1
    case False{} 1n+dp:
      +d0 : Nat = 1n+dp
      +t0 = El.Env.sub(env_ts, Nat.sub(i, 1n+d0))
      +hf = se.nat_lt_of_ge_succ(i, d0, elt1)
      +esub = se.nat_sub_succ_ge(i, d0, elt1)
      +esh = Equal.sym(Bk.Term, El.Term.shift(El.Term.shift(t0, d0, 0n), 1n, d0), El.Term.shift(t0, 1n+d0, 0n), se.shift_succ(t0, d0, 0n))
      +e1 : {El.Term.subst(El.Term.shift(t0, 1n+d0, 0n), Con{v, Nil{}}, d0) == El.Term.shift(t0, d0, 0n) : Bk.Term} =
        %Equal.sym(Bk.Term, El.Term.shift(t0, 1n+d0, 0n), El.Term.shift(El.Term.shift(t0, d0, 0n), 1n, d0), esh) :
          {El.Term.subst(_, Con{v, Nil{}}, d0) == El.Term.shift(t0, d0, 0n) : Bk.Term}
        se.subst_shift1(El.Term.shift(t0, d0, 0n), v, d0)
      %Equal.sym(Bool, Nat.is_lt(i, d0), False{}, hf) :
        {El.Term.subst(El.Term.shift(t0, 1n+d0, 0n), Con{v, Nil{}}, d0) ==
         El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(Con{v, env_ts}, Nat.sub(i, d0)), d0, 0n)) : Bk.Term}
      %Equal.sym(Nat, Nat.sub(i, d0), 1n+Nat.sub(i, 1n+d0), esub) :
        {El.Term.subst(El.Term.shift(t0, 1n+d0, 0n), Con{v, Nil{}}, d0) ==
         El.Term.shift(El.Env.sub(Con{v, env_ts}, _), d0, 0n) : Bk.Term}
      e1

def se.subst_cons(body: Bk.Term, +env_ts: List<&2, Bk.Term>, +v: Bk.Term, +d: Nat) ->
  {El.Term.subst(El.Term.subst(body, env_ts, 1n+d), Con{v, Nil{}}, d) == El.Term.subst(body, Con{v, env_ts}, d) : Bk.Term}:
  match body:
    case Bk.Term.Var{+i}:
      se.subst_cons_var(Nat.is_lt(i, 1n+d), i, env_ts, v, d, {==})
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      %se.subst_cons(x, env_ts, v, d) :
        {Bk.Term.Ann{El.Term.subst(El.Term.subst(x, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(T, env_ts, 1n+d), Con{v, Nil{}}, d)} ==
         Bk.Term.Ann{_, El.Term.subst(T, Con{v, env_ts}, d)} : Bk.Term}
      %se.subst_cons(T, env_ts, v, d) :
        {Bk.Term.Ann{El.Term.subst(El.Term.subst(x, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(T, env_ts, 1n+d), Con{v, Nil{}}, d)} ==
         Bk.Term.Ann{El.Term.subst(El.Term.subst(x, env_ts, 1n+d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Let{+q, +a, +f}:
      %se.subst_cons(a, env_ts, v, d) :
        {Bk.Term.Let{q, El.Term.subst(El.Term.subst(a, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(f, env_ts, 2n+d), Con{v, Nil{}}, 1n+d)} ==
         Bk.Term.Let{q, _, El.Term.subst(f, Con{v, env_ts}, 1n+d)} : Bk.Term}
      %se.subst_cons(f, env_ts, v, 1n+d) :
        {Bk.Term.Let{q, El.Term.subst(El.Term.subst(a, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(f, env_ts, 2n+d), Con{v, Nil{}}, 1n+d)} ==
         Bk.Term.Let{q, El.Term.subst(El.Term.subst(a, env_ts, 1n+d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{+q}:
      %se.subst_cons(q, env_ts, v, d) : {Bk.Term.Typ{El.Term.subst(El.Term.subst(q, env_ts, 1n+d), Con{v, Nil{}}, d)} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{+a, +b}:
      %se.subst_cons(a, env_ts, v, d) :
        {Bk.Term.Min{El.Term.subst(El.Term.subst(a, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(b, env_ts, 1n+d), Con{v, Nil{}}, d)} ==
         Bk.Term.Min{_, El.Term.subst(b, Con{v, env_ts}, d)} : Bk.Term}
      %se.subst_cons(b, env_ts, v, d) :
        {Bk.Term.Min{El.Term.subst(El.Term.subst(a, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(b, env_ts, 1n+d), Con{v, Nil{}}, d)} ==
         Bk.Term.Min{El.Term.subst(El.Term.subst(a, env_ts, 1n+d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.All{+q, +A, +B}:
      %se.subst_cons(A, env_ts, v, d) :
        {Bk.Term.All{q, El.Term.subst(El.Term.subst(A, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(B, env_ts, 2n+d), Con{v, Nil{}}, 1n+d)} ==
         Bk.Term.All{q, _, El.Term.subst(B, Con{v, env_ts}, 1n+d)} : Bk.Term}
      %se.subst_cons(B, env_ts, v, 1n+d) :
        {Bk.Term.All{q, El.Term.subst(El.Term.subst(A, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(B, env_ts, 2n+d), Con{v, Nil{}}, 1n+d)} ==
         Bk.Term.All{q, El.Term.subst(El.Term.subst(A, env_ts, 1n+d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{+q, +f}:
      %se.subst_cons(f, env_ts, v, 1n+d) : {Bk.Term.Lam{q, El.Term.subst(El.Term.subst(f, env_ts, 2n+d), Con{v, Nil{}}, 1n+d)} == Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{+q, +f, +x}:
      %se.subst_cons(f, env_ts, v, d) :
        {Bk.Term.App{q, El.Term.subst(El.Term.subst(f, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(x, env_ts, 1n+d), Con{v, Nil{}}, d)} ==
         Bk.Term.App{q, _, El.Term.subst(x, Con{v, env_ts}, d)} : Bk.Term}
      %se.subst_cons(x, env_ts, v, d) :
        {Bk.Term.App{q, El.Term.subst(El.Term.subst(f, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(x, env_ts, 1n+d), Con{v, Nil{}}, d)} ==
         Bk.Term.App{q, El.Term.subst(El.Term.subst(f, env_ts, 1n+d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{+q, +A, +B}:
      %se.subst_cons(A, env_ts, v, d) :
        {Bk.Term.Sig{q, El.Term.subst(El.Term.subst(A, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(B, env_ts, 2n+d), Con{v, Nil{}}, 1n+d)} ==
         Bk.Term.Sig{q, _, El.Term.subst(B, Con{v, env_ts}, 1n+d)} : Bk.Term}
      %se.subst_cons(B, env_ts, v, 1n+d) :
        {Bk.Term.Sig{q, El.Term.subst(El.Term.subst(A, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(B, env_ts, 2n+d), Con{v, Nil{}}, 1n+d)} ==
         Bk.Term.Sig{q, El.Term.subst(El.Term.subst(A, env_ts, 1n+d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      %se.subst_cons(a, env_ts, v, d) :
        {Bk.Term.Tup{q, El.Term.subst(El.Term.subst(a, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(b, env_ts, 1n+d), Con{v, Nil{}}, d)} ==
         Bk.Term.Tup{q, _, El.Term.subst(b, Con{v, env_ts}, d)} : Bk.Term}
      %se.subst_cons(b, env_ts, v, d) :
        {Bk.Term.Tup{q, El.Term.subst(El.Term.subst(a, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(b, env_ts, 1n+d), Con{v, Nil{}}, d)} ==
         Bk.Term.Tup{q, El.Term.subst(El.Term.subst(a, env_ts, 1n+d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{+h}:
      %se.subst_cons(h, env_ts, v, d) : {Bk.Term.Prj{El.Term.subst(El.Term.subst(h, env_ts, 1n+d), Con{v, Nil{}}, d)} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %se.subst_cons(h, env_ts, v, d) :
        {Bk.Term.Mat{k, El.Term.subst(El.Term.subst(h, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(m, env_ts, 1n+d), Con{v, Nil{}}, d)} ==
         Bk.Term.Mat{k, _, El.Term.subst(m, Con{v, env_ts}, d)} : Bk.Term}
      %se.subst_cons(m, env_ts, v, d) :
        {Bk.Term.Mat{k, El.Term.subst(El.Term.subst(h, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(m, env_ts, 1n+d), Con{v, Nil{}}, d)} ==
         Bk.Term.Mat{k, El.Term.subst(El.Term.subst(h, env_ts, 1n+d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      %se.subst_cons(a, env_ts, v, d) :
        {Bk.Term.Eql{El.Term.subst(El.Term.subst(a, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(b, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(T, env_ts, 1n+d), Con{v, Nil{}}, d)} ==
         Bk.Term.Eql{_, El.Term.subst(b, Con{v, env_ts}, d), El.Term.subst(T, Con{v, env_ts}, d)} : Bk.Term}
      %se.subst_cons(b, env_ts, v, d) :
        {Bk.Term.Eql{El.Term.subst(El.Term.subst(a, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(b, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(T, env_ts, 1n+d), Con{v, Nil{}}, d)} ==
         Bk.Term.Eql{El.Term.subst(El.Term.subst(a, env_ts, 1n+d), Con{v, Nil{}}, d), _, El.Term.subst(T, Con{v, env_ts}, d)} : Bk.Term}
      %se.subst_cons(T, env_ts, v, d) :
        {Bk.Term.Eql{El.Term.subst(El.Term.subst(a, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(b, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(T, env_ts, 1n+d), Con{v, Nil{}}, d)} ==
         Bk.Term.Eql{El.Term.subst(El.Term.subst(a, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(b, env_ts, 1n+d), Con{v, Nil{}}, d), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %se.subst_cons(e, env_ts, v, d) :
        {Bk.Term.Rwt{El.Term.subst(El.Term.subst(e, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(P, env_ts, 3n+d), Con{v, Nil{}}, 2n+d), El.Term.subst(El.Term.subst(f, env_ts, 1n+d), Con{v, Nil{}}, d)} ==
         Bk.Term.Rwt{_, El.Term.subst(P, Con{v, env_ts}, 2n+d), El.Term.subst(f, Con{v, env_ts}, d)} : Bk.Term}
      %se.subst_cons(P, env_ts, v, 2n+d) :
        {Bk.Term.Rwt{El.Term.subst(El.Term.subst(e, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(P, env_ts, 3n+d), Con{v, Nil{}}, 2n+d), El.Term.subst(El.Term.subst(f, env_ts, 1n+d), Con{v, Nil{}}, d)} ==
         Bk.Term.Rwt{El.Term.subst(El.Term.subst(e, env_ts, 1n+d), Con{v, Nil{}}, d), _, El.Term.subst(f, Con{v, env_ts}, d)} : Bk.Term}
      %se.subst_cons(f, env_ts, v, d) :
        {Bk.Term.Rwt{El.Term.subst(El.Term.subst(e, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(P, env_ts, 3n+d), Con{v, Nil{}}, 2n+d), El.Term.subst(El.Term.subst(f, env_ts, 1n+d), Con{v, Nil{}}, d)} ==
         Bk.Term.Rwt{El.Term.subst(El.Term.subst(e, env_ts, 1n+d), Con{v, Nil{}}, d), El.Term.subst(El.Term.subst(P, env_ts, 3n+d), Con{v, Nil{}}, 2n+d), _} : Bk.Term}
      {==}

def se.subst.inst(body: Bk.Term, +env_ts: List<&2, Bk.Term>, +v: Bk.Term) ->
  {El.Term.inst(El.Term.subst(body, env_ts, 1n), v) == El.Term.subst(body, Con{v, env_ts}, 0n) : Bk.Term}:
  se.subst_cons(body, env_ts, v, 0n)

# --- Spine argument-evaluation lifting (HeadOk + PrefixNoStep -> se.spine.eval_args) ---

def se.termbound.with_dup(+ds: List<&2, Bk.Def>, +t: Bk.Term, bd: SS.Bound,
  tb: SS.TermBound(ds, t, bd), -R: Type,
  k: SS.TermBound(ds, t, bd) -> SS.TermBound(ds, t, bd) -> R) -> R:
  match bd tb:
    case SS.Bound.any{} _:
      k(Unit{}, Unit{})
    case SS.Bound.fin{+n, +s, _} h:
      (+kn, p1) = h
      (+v, hp_raw) = p1
      +hp : {Nat.is_le(kn, n) && SS.Eval.peak(ds, kn, t, v, s) && El.Eval.vals(ds, v, False{}) == True{} : Bool} = hp_raw
      k((kn, (v, hp)), (kn, (v, hp)))

def se.steps0.with_dup(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, bd: SS.Bound,
  hs: SS.Steps0B(ds, t, u, bd), -R: Type,
  k: SS.Steps0B(ds, t, u, bd) -> SS.Steps0B(ds, t, u, bd) -> R) -> R:
  match bd hs:
    case SS.Bound.any{} h:
      (+n, hp_raw) = h
      +hp : {El.Eval.steps(n, ds, t) == Some{u} : Maybe<Bk.Term>} = hp_raw
      k((n, hp), (n, hp))
    case SS.Bound.fin{+n, +s, _} h:
      (+kn, hp_raw) = h
      +hp : {Nat.is_le(kn, n) && SS.Eval.peak(ds, kn, t, u, s) == True{} : Bool} = hp_raw
      k((kn, hp), (kn, hp))

def se.steps0.with_steps(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, bd: SS.Bound,
  hs: SS.Steps0B(ds, t, u, bd), -R: Type,
  k: @+kt:Nat -> {El.Eval.steps(kt, ds, t) == Some{u} : Maybe<Bk.Term>} -> R) -> R:
  match bd hs:
    case SS.Bound.any{} h:
      (+kt, hkt_raw) = h
      +hkt : {El.Eval.steps(kt, ds, t) == Some{u} : Maybe<Bk.Term>} = hkt_raw
      k(kt, hkt)
    case SS.Bound.fin{+n, +s, _} h:
      (+kt, hpt_raw) = h
      +hpt : {Nat.is_le(kt, n) && SS.Eval.peak(ds, kt, t, u, s) == True{} : Bool} = hpt_raw
      k(kt, se.eval_peak.steps(kt, ds, t, u, s, K.bool.and_r(Nat.is_le(kt, n), SS.Eval.peak(ds, kt, t, u, s), hpt)))

def se.is_nf_none(m: Maybe<Bk.Term>, +h: {SS.Eval.is_nf.of(m) == True{} : Bool}) ->
  {m == None{} : Maybe<Bk.Term>}:
  match m:
    case None{}:
      {==}
    case Some{+u}:
      K.bool.ff({Some{u} == None{} : Maybe<Bk.Term>}, h)

# Either head_t is a value, or head_t is already stuck
def HeadOk(+ds: List<&2, Bk.Def>, +head_t: Bk.Term) -> Type:
  Or({El.Eval.vals(ds, head_t, False{}) == True{} : Bool}, SS.Eval.stuck(ds, head_t))

# Every non-empty strict prefix of applying vargs to head_t cannot step (is_nf)
def PrefixNoStep(+ds: List<&2, Bk.Def>, vargs: List<&2, El.Arg>, +head_t: Bk.Term) -> Bool:
  match vargs:
    case Nil{}:
      True{}
    case Con{_, Nil{}}:
      True{}
    case Con{El.Arg{+q, +v}, Con{+a2, +r}}:
      +h1 : Bk.Term = Bk.Term.App{q, head_t, v}
      SS.Eval.is_nf(ds, h1) && PrefixNoStep(ds, Con{a2, r}, h1)

def se.spine.head_ok_next(+ds: List<&2, Bk.Def>, +h1: Bk.Term,
  +hns: {SS.Eval.is_nf(ds, h1) == True{} : Bool}) -> HeadOk(ds, h1):
  K.bool.case(El.Eval.vals(ds, h1, False{}), HeadOk(ds, h1),
    +ht => Inl{ht},
    +hf => Inr{(0n, (h1, ({==}, (hf, se.is_nf_none(El.Eval.step(ds, h1), hns)))))})

def se.quan_is_eq_ok(q1: Bk.Quan, q2: Bk.Quan, +h: {C.Quan.is_eq(q1, q2) == True{} : Bool}) ->
  {q1 == q2 : Bk.Quan}:
  match q1 q2:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.bool.ff({Bk.Quan.Q0{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.bool.ff({Bk.Quan.Q0{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.bool.ff({Bk.Quan.Q1{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.bool.ff({Bk.Quan.Q1{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.bool.ff({Bk.Quan.Q2{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.bool.ff({Bk.Quan.Q2{} == Bk.Quan.Q1{} : Bk.Quan}, h)

def se.spine.combine_live(
  +ds: List<&2, Bk.Def>, +t0: Bk.Term, +t1: Bk.Term, +t2: Bk.Term, +bd: SS.Bound,
  hs01: SS.Steps0B(ds, t0, t1, bd),
  tb0: SS.TermBound(ds, t0, bd),
  hres: Or(SS.Steps0B(ds, t1, t2, bd), SS.Eval.stuck(ds, t1) & SS.Eval.stuck(ds, t2))
) -> Or(SS.Steps0B(ds, t0, t2, bd), SS.Eval.stuck(ds, t0) & SS.Eval.stuck(ds, t2)):
  match hres:
    case Inl{hs12}:
      Inl{se.steps0.trans(ds, t0, t1, t2, bd, hs01, hs12, tb0)}
    case Inr{hpair}:
      (hst1, hst2) = hpair
      Inr{(se.eval_stuck.of_steps0(ds, t0, t1, se.steps0.to_steps(ds, t0, t1, bd, hs01), hst1), hst2)}

def se.args_steps.cons_nil(a: Cg.Cg.Arg, -r: List<&2, Cg.Cg.Arg>, +ds: List<&2, Bk.Def>, +env_ts: List<&2, Bk.Term>,
  +bd: SS.Bound, -G: Type, h: SS.ArgsSteps(ds, env_ts, Con{a, r}, Nil{}, bd)) -> G:
  match a:
    case Cg.Cg.Arg{Bk.Quan.Q0{}, _}:
      Empty.absurd(G, h)
    case Cg.Cg.Arg{Bk.Quan.Q1{}, _}:
      Empty.absurd(G, h)
    case Cg.Cg.Arg{Bk.Quan.Q2{}, _}:
      Empty.absurd(G, h)

def se.spine.eval_args(
  +ds: List<&2, Bk.Def>, +env_ts: List<&2, Bk.Term>, args: List<&2, Cg.Cg.Arg>,
  vargs: List<&2, El.Arg>, +head_t: Bk.Term, +bd: SS.Bound,
  +hpre: {PrefixNoStep(ds, vargs, head_t) == True{} : Bool},
  hh: HeadOk(ds, head_t),
  hsteps: SS.ArgsSteps(ds, env_ts, args, vargs, bd),
  tb: SS.TermBound(ds, El.Term.spine(SS.ArgsToEl(args, env_ts), head_t), bd)
) -> Or(SS.Steps0B(ds, El.Term.spine(SS.ArgsToEl(args, env_ts), head_t), El.Term.spine(vargs, head_t), bd),
        SS.Eval.stuck(ds, El.Term.spine(SS.ArgsToEl(args, env_ts), head_t)) &
        SS.Eval.stuck(ds, El.Term.spine(vargs, head_t))):
  match args vargs hh hsteps:
    case Nil{} Nil{} _ _:
      Inl{se.steps0.refl(ds, head_t, bd, tb)}
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, Nil{}} Con{El.Arg{Bk.Quan.Q0{}, +v}, Nil{}} _ hpair:
      (+eqv, _) = hpair
      +ev : {v == El.Term.subst(t, env_ts, 0n) : Bk.Term} = C.term.is_eq_ok(v, El.Term.subst(t, env_ts, 0n), eqv)
      +es1 : {Bk.Term.App{Bk.Quan.Q0{}, head_t, El.Term.subst(t, env_ts, 0n)} ==
              Bk.Term.App{Bk.Quan.Q0{}, head_t, v} : Bk.Term} =
        Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{Bk.Quan.Q0{}, head_t, z},
          El.Term.subst(t, env_ts, 0n), v, Equal.sym(Bk.Term, v, El.Term.subst(t, env_ts, 0n), ev))
      %es1 :
        Or(SS.Steps0B(ds, Bk.Term.App{Bk.Quan.Q0{}, head_t, El.Term.subst(t, env_ts, 0n)}, _, bd),
           SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q0{}, head_t, El.Term.subst(t, env_ts, 0n)}) & SS.Eval.stuck(ds, _))
      Inl{se.steps0.refl(ds, Bk.Term.App{Bk.Quan.Q0{}, head_t, El.Term.subst(t, env_ts, 0n)}, bd, tb)}
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, Con{+a1, +rr1}} Con{El.Arg{Bk.Quan.Q0{}, +v}, Con{+v1, +rr2}} _ hpair:
      (+eqv, hrest) = hpair
      +ev : {v == El.Term.subst(t, env_ts, 0n) : Bk.Term} = C.term.is_eq_ok(v, El.Term.subst(t, env_ts, 0n), eqv)
      +h1 : Bk.Term = Bk.Term.App{Bk.Quan.Q0{}, head_t, v}
      +es1 : {El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), Bk.Term.App{Bk.Quan.Q0{}, head_t, El.Term.subst(t, env_ts, 0n)}) ==
              El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), h1) : Bk.Term} =
        Equal.cong(Bk.Term, Bk.Term, z => El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), Bk.Term.App{Bk.Quan.Q0{}, head_t, z}),
          El.Term.subst(t, env_ts, 0n), v, Equal.sym(Bk.Term, v, El.Term.subst(t, env_ts, 0n), ev))
      tb1 : SS.TermBound(ds, El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), h1), bd) =
        %es1 : SS.TermBound(ds, _, bd)
        tb
      +hns = K.bool.and_l(SS.Eval.is_nf(ds, h1), PrefixNoStep(ds, Con{v1, rr2}, h1), hpre)
      +hpre1 = K.bool.and_r(SS.Eval.is_nf(ds, h1), PrefixNoStep(ds, Con{v1, rr2}, h1), hpre)
      %Equal.sym(Bk.Term, El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), Bk.Term.App{Bk.Quan.Q0{}, head_t, El.Term.subst(t, env_ts, 0n)}),
          El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), h1), es1) :
        Or(SS.Steps0B(ds, _, El.Term.spine(Con{v1, rr2}, h1), bd), SS.Eval.stuck(ds, _) & SS.Eval.stuck(ds, El.Term.spine(Con{v1, rr2}, h1)))
      se.spine.eval_args(ds, env_ts, Con{a1, rr1}, Con{v1, rr2}, h1, bd,
        hpre1, se.spine.head_ok_next(ds, h1, hns), hrest, tb1)
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, Nil{}} Con{El.Arg{Bk.Quan.Q0{}, +v}, Con{+a2, +rr2}} _ hpair:
      (_, hr) = hpair
      Empty.absurd(Or(SS.Steps0B(ds, Bk.Term.App{Bk.Quan.Q0{}, head_t, El.Term.subst(t, env_ts, 0n)},
          El.Term.spine(Con{a2, rr2}, Bk.Term.App{Bk.Quan.Q0{}, head_t, v}), bd),
        SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q0{}, head_t, El.Term.subst(t, env_ts, 0n)}) &
        SS.Eval.stuck(ds, El.Term.spine(Con{a2, rr2}, Bk.Term.App{Bk.Quan.Q0{}, head_t, v}))), hr)
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, Con{+a1, +rr1}} Con{El.Arg{Bk.Quan.Q0{}, +v}, Nil{}} _ hpair:
      (_, hr) = hpair
      se.args_steps.cons_nil(a1, rr1, ds, env_ts, bd, Or(SS.Steps0B(ds, El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), Bk.Term.App{Bk.Quan.Q0{}, head_t, El.Term.subst(t, env_ts, 0n)}),
          Bk.Term.App{Bk.Quan.Q0{}, head_t, v}, bd),
        SS.Eval.stuck(ds, El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), Bk.Term.App{Bk.Quan.Q0{}, head_t, El.Term.subst(t, env_ts, 0n)})) &
        SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q0{}, head_t, v})), hr)
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, +rr1} Con{El.Arg{Bk.Quan.Q1{}, +v}, +rr2} _ hst_all:
      (+hq, _) = hst_all
      K.bool.ff(Or(SS.Steps0B(ds, El.Term.spine(SS.ArgsToEl(Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t}, rr1}, env_ts), head_t),
          El.Term.spine(Con{El.Arg{Bk.Quan.Q1{}, v}, rr2}, head_t), bd),
        SS.Eval.stuck(ds, El.Term.spine(SS.ArgsToEl(Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t}, rr1}, env_ts), head_t)) &
        SS.Eval.stuck(ds, El.Term.spine(Con{El.Arg{Bk.Quan.Q1{}, v}, rr2}, head_t))), hq)
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, +rr1} Con{El.Arg{Bk.Quan.Q2{}, +v}, +rr2} _ hst_all:
      (+hq, _) = hst_all
      K.bool.ff(Or(SS.Steps0B(ds, El.Term.spine(SS.ArgsToEl(Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t}, rr1}, env_ts), head_t),
          El.Term.spine(Con{El.Arg{Bk.Quan.Q2{}, v}, rr2}, head_t), bd),
        SS.Eval.stuck(ds, El.Term.spine(SS.ArgsToEl(Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t}, rr1}, env_ts), head_t)) &
        SS.Eval.stuck(ds, El.Term.spine(Con{El.Arg{Bk.Quan.Q2{}, v}, rr2}, head_t))), hq)
    case Con{Cg.Cg.Arg{+q1, +t}, Nil{}} Con{El.Arg{+q2, +v}, Nil{}} Inr{hst_h} _:
      (+ks, q_1) = hst_h
      (+us, q_2) = q_1
      (+hk_s, q_3) = q_2
      (+hnv_s, hns_raw) = q_3
      +hns_s : {El.Eval.step(ds, us) == None{} : Maybe<Bk.Term>} = hns_raw
      Inr{(se.stuck.spine_head(Con{El.Arg{q1, El.Term.subst(t, env_ts, 0n)}, Nil{}}, ds, head_t, {(ks, (us, (hk_s, (hnv_s, hns_s)))) : SS.Eval.stuck(ds, head_t)}),
           se.stuck.spine_head(Con{El.Arg{q2, v}, Nil{}}, ds, head_t, {(ks, (us, (hk_s, (hnv_s, hns_s)))) : SS.Eval.stuck(ds, head_t)}))}
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, Nil{}} Con{El.Arg{+q2, +v}, Nil{}} Inl{+hvh} hst_all:
      (+hqv, p1) = hst_all
      (hst_t, _) = p1
      +h12 = K.bool.and_l(C.Quan.is_eq(Bk.Quan.Q1{}, q2) && El.Quan.live(Bk.Quan.Q1{}), El.Eval.vals(ds, v, False{}), hqv)
      +hq12 = K.bool.and_l(C.Quan.is_eq(Bk.Quan.Q1{}, q2), El.Quan.live(Bk.Quan.Q1{}), h12)
      +hl1 = K.bool.and_r(C.Quan.is_eq(Bk.Quan.Q1{}, q2), El.Quan.live(Bk.Quan.Q1{}), h12)
      +eq12 = se.quan_is_eq_ok(Bk.Quan.Q1{}, q2, hq12)
      %eq12 :
        Or(SS.Steps0B(ds, Bk.Term.App{Bk.Quan.Q1{}, head_t, El.Term.subst(t, env_ts, 0n)}, Bk.Term.App{_, head_t, v}, bd),
           SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q1{}, head_t, El.Term.subst(t, env_ts, 0n)}) & SS.Eval.stuck(ds, Bk.Term.App{_, head_t, v}))
      se.steps0.with_steps(ds, El.Term.subst(t, env_ts, 0n), v, bd, hst_t,
        Or(SS.Steps0B(ds, Bk.Term.App{Bk.Quan.Q1{}, head_t, El.Term.subst(t, env_ts, 0n)}, Bk.Term.App{Bk.Quan.Q1{}, head_t, v}, bd),
           SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q1{}, head_t, El.Term.subst(t, env_ts, 0n)}) & SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q1{}, head_t, v})),
        +kt => +hkt =>
          +es01 = se.steps.app_x(kt, ds, Bk.Quan.Q1{}, head_t, El.Term.subst(t, env_ts, 0n), v, hvh, hl1, hkt)
          Inl{se.steps0.of_steps(ds, Bk.Term.App{Bk.Quan.Q1{}, head_t, El.Term.subst(t, env_ts, 0n)}, Bk.Term.App{Bk.Quan.Q1{}, head_t, v}, bd, (kt, es01), tb)})
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, Nil{}} Con{El.Arg{+q2, +v}, Nil{}} Inl{+hvh} hst_all:
      (+hqv, p1) = hst_all
      (hst_t, _) = p1
      +h12 = K.bool.and_l(C.Quan.is_eq(Bk.Quan.Q2{}, q2) && El.Quan.live(Bk.Quan.Q2{}), El.Eval.vals(ds, v, False{}), hqv)
      +hq12 = K.bool.and_l(C.Quan.is_eq(Bk.Quan.Q2{}, q2), El.Quan.live(Bk.Quan.Q2{}), h12)
      +hl1 = K.bool.and_r(C.Quan.is_eq(Bk.Quan.Q2{}, q2), El.Quan.live(Bk.Quan.Q2{}), h12)
      +eq12 = se.quan_is_eq_ok(Bk.Quan.Q2{}, q2, hq12)
      %eq12 :
        Or(SS.Steps0B(ds, Bk.Term.App{Bk.Quan.Q2{}, head_t, El.Term.subst(t, env_ts, 0n)}, Bk.Term.App{_, head_t, v}, bd),
           SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q2{}, head_t, El.Term.subst(t, env_ts, 0n)}) & SS.Eval.stuck(ds, Bk.Term.App{_, head_t, v}))
      se.steps0.with_steps(ds, El.Term.subst(t, env_ts, 0n), v, bd, hst_t,
        Or(SS.Steps0B(ds, Bk.Term.App{Bk.Quan.Q2{}, head_t, El.Term.subst(t, env_ts, 0n)}, Bk.Term.App{Bk.Quan.Q2{}, head_t, v}, bd),
           SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q2{}, head_t, El.Term.subst(t, env_ts, 0n)}) & SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q2{}, head_t, v})),
        +kt => +hkt =>
          +es01 = se.steps.app_x(kt, ds, Bk.Quan.Q2{}, head_t, El.Term.subst(t, env_ts, 0n), v, hvh, hl1, hkt)
          Inl{se.steps0.of_steps(ds, Bk.Term.App{Bk.Quan.Q2{}, head_t, El.Term.subst(t, env_ts, 0n)}, Bk.Term.App{Bk.Quan.Q2{}, head_t, v}, bd, (kt, es01), tb)})
    case Con{Cg.Cg.Arg{+q1, +t}, Con{+a1, +rr1}} Con{El.Arg{+q2, +v}, Con{+v1, +rr2}} Inr{hst_h} _:
      (+ks, q_1) = hst_h
      (+us, q_2) = q_1
      (+hk_s, q_3) = q_2
      (+hnv_s, hns_raw) = q_3
      +hns_s : {El.Eval.step(ds, us) == None{} : Maybe<Bk.Term>} = hns_raw
      Inr{(se.stuck.spine_head(Con{El.Arg{q1, El.Term.subst(t, env_ts, 0n)}, SS.ArgsToEl(Con{a1, rr1}, env_ts)}, ds, head_t, {(ks, (us, (hk_s, (hnv_s, hns_s)))) : SS.Eval.stuck(ds, head_t)}),
           se.stuck.spine_head(Con{El.Arg{q2, v}, Con{v1, rr2}}, ds, head_t, {(ks, (us, (hk_s, (hnv_s, hns_s)))) : SS.Eval.stuck(ds, head_t)}))}
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, Con{+a1, +rr1}} Con{El.Arg{+q2, +v}, Con{+v1, +rr2}} Inl{+hvh} hst_all:
      (+hqv, p1) = hst_all
      (hst_t, hrest) = p1
      +h12 = K.bool.and_l(C.Quan.is_eq(Bk.Quan.Q1{}, q2) && El.Quan.live(Bk.Quan.Q1{}), El.Eval.vals(ds, v, False{}), hqv)
      +hq12 = K.bool.and_l(C.Quan.is_eq(Bk.Quan.Q1{}, q2), El.Quan.live(Bk.Quan.Q1{}), h12)
      +hl1 = K.bool.and_r(C.Quan.is_eq(Bk.Quan.Q1{}, q2), El.Quan.live(Bk.Quan.Q1{}), h12)
      +eq12 = se.quan_is_eq_ok(Bk.Quan.Q1{}, q2, hq12)
      %eq12 :
        Or(SS.Steps0B(ds, El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), Bk.Term.App{Bk.Quan.Q1{}, head_t, El.Term.subst(t, env_ts, 0n)}),
          El.Term.spine(Con{v1, rr2}, Bk.Term.App{_, head_t, v}), bd),
          SS.Eval.stuck(ds, El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), Bk.Term.App{Bk.Quan.Q1{}, head_t, El.Term.subst(t, env_ts, 0n)})) &
          SS.Eval.stuck(ds, El.Term.spine(Con{v1, rr2}, Bk.Term.App{_, head_t, v})))
      +h1 : Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, head_t, v}
      +t0 : Bk.Term = El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), Bk.Term.App{Bk.Quan.Q1{}, head_t, El.Term.subst(t, env_ts, 0n)})
      +t1 : Bk.Term = El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), h1)
      +t2 : Bk.Term = El.Term.spine(Con{v1, rr2}, h1)
      +hpre_q : {PrefixNoStep(ds, Con{El.Arg{Bk.Quan.Q1{}, v}, Con{v1, rr2}}, head_t) == True{} : Bool} =
        %Equal.sym(Bk.Quan, Bk.Quan.Q1{}, q2, eq12) : {PrefixNoStep(ds, Con{El.Arg{_, v}, Con{v1, rr2}}, head_t) == True{} : Bool}
        hpre
      +hns = K.bool.and_l(SS.Eval.is_nf(ds, h1), PrefixNoStep(ds, Con{v1, rr2}, h1), hpre_q)
      +hpre1 = K.bool.and_r(SS.Eval.is_nf(ds, h1), PrefixNoStep(ds, Con{v1, rr2}, h1), hpre_q)
      se.steps0.with_steps(ds, El.Term.subst(t, env_ts, 0n), v, bd, hst_t,
        Or(SS.Steps0B(ds, t0, t2, bd), SS.Eval.stuck(ds, t0) & SS.Eval.stuck(ds, t2)),
        +kt => +hkt =>
          +es01 = se.steps.spine_head(kt, SS.ArgsToEl(Con{a1, rr1}, env_ts), ds,
            Bk.Term.App{Bk.Quan.Q1{}, head_t, El.Term.subst(t, env_ts, 0n)}, h1,
            se.steps.app_x(kt, ds, Bk.Quan.Q1{}, head_t, El.Term.subst(t, env_ts, 0n), v, hvh, hl1, hkt))
          se.termbound.with_dup(ds, t0, bd, tb,
            Or(SS.Steps0B(ds, t0, t2, bd), SS.Eval.stuck(ds, t0) & SS.Eval.stuck(ds, t2)),
            tb_a => tb_bc =>
              se.termbound.with_dup(ds, t0, bd, tb_bc,
                Or(SS.Steps0B(ds, t0, t2, bd), SS.Eval.stuck(ds, t0) & SS.Eval.stuck(ds, t2)),
                tb_b => tb_c =>
                  se.steps0.with_dup(ds, t0, t1, bd, se.steps0.of_steps(ds, t0, t1, bd, (kt, es01), tb_a),
                    Or(SS.Steps0B(ds, t0, t2, bd), SS.Eval.stuck(ds, t0) & SS.Eval.stuck(ds, t2)),
                    hs01_a => hs01_b =>
                      se.spine.combine_live(ds, t0, t1, t2, bd, hs01_b, tb_c,
                        se.spine.eval_args(ds, env_ts, Con{a1, rr1}, Con{v1, rr2}, h1, bd,
                          hpre1, se.spine.head_ok_next(ds, h1, hns), hrest,
                          se.termbound.step0(ds, t0, t1, bd, tb_b, hs01_a)))))))
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, Nil{}} Con{El.Arg{+q2, +v}, Con{+a2, +rr2}} _ hst_all:
      (_, p1) = hst_all
      (_, hr) = p1
      Empty.absurd(Or(SS.Steps0B(ds, Bk.Term.App{Bk.Quan.Q1{}, head_t, El.Term.subst(t, env_ts, 0n)},
          El.Term.spine(Con{a2, rr2}, Bk.Term.App{q2, head_t, v}), bd),
        SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q1{}, head_t, El.Term.subst(t, env_ts, 0n)}) &
        SS.Eval.stuck(ds, El.Term.spine(Con{a2, rr2}, Bk.Term.App{q2, head_t, v}))), hr)
    case Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, Con{+a1, +rr1}} Con{El.Arg{+q2, +v}, Nil{}} _ hst_all:
      (_, p1) = hst_all
      (_, hr) = p1
      se.args_steps.cons_nil(a1, rr1, ds, env_ts, bd, Or(SS.Steps0B(ds, El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), Bk.Term.App{Bk.Quan.Q1{}, head_t, El.Term.subst(t, env_ts, 0n)}),
          Bk.Term.App{q2, head_t, v}, bd),
        SS.Eval.stuck(ds, El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), Bk.Term.App{Bk.Quan.Q1{}, head_t, El.Term.subst(t, env_ts, 0n)})) &
        SS.Eval.stuck(ds, Bk.Term.App{q2, head_t, v})), hr)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, Con{+a1, +rr1}} Con{El.Arg{+q2, +v}, Con{+v1, +rr2}} Inl{+hvh} hst_all:
      (+hqv, p1) = hst_all
      (hst_t, hrest) = p1
      +h12 = K.bool.and_l(C.Quan.is_eq(Bk.Quan.Q2{}, q2) && El.Quan.live(Bk.Quan.Q2{}), El.Eval.vals(ds, v, False{}), hqv)
      +hq12 = K.bool.and_l(C.Quan.is_eq(Bk.Quan.Q2{}, q2), El.Quan.live(Bk.Quan.Q2{}), h12)
      +hl1 = K.bool.and_r(C.Quan.is_eq(Bk.Quan.Q2{}, q2), El.Quan.live(Bk.Quan.Q2{}), h12)
      +eq12 = se.quan_is_eq_ok(Bk.Quan.Q2{}, q2, hq12)
      %eq12 :
        Or(SS.Steps0B(ds, El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), Bk.Term.App{Bk.Quan.Q2{}, head_t, El.Term.subst(t, env_ts, 0n)}),
          El.Term.spine(Con{v1, rr2}, Bk.Term.App{_, head_t, v}), bd),
          SS.Eval.stuck(ds, El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), Bk.Term.App{Bk.Quan.Q2{}, head_t, El.Term.subst(t, env_ts, 0n)})) &
          SS.Eval.stuck(ds, El.Term.spine(Con{v1, rr2}, Bk.Term.App{_, head_t, v})))
      +h1 : Bk.Term = Bk.Term.App{Bk.Quan.Q2{}, head_t, v}
      +t0 : Bk.Term = El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), Bk.Term.App{Bk.Quan.Q2{}, head_t, El.Term.subst(t, env_ts, 0n)})
      +t1 : Bk.Term = El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), h1)
      +t2 : Bk.Term = El.Term.spine(Con{v1, rr2}, h1)
      +hpre_q : {PrefixNoStep(ds, Con{El.Arg{Bk.Quan.Q2{}, v}, Con{v1, rr2}}, head_t) == True{} : Bool} =
        %Equal.sym(Bk.Quan, Bk.Quan.Q2{}, q2, eq12) : {PrefixNoStep(ds, Con{El.Arg{_, v}, Con{v1, rr2}}, head_t) == True{} : Bool}
        hpre
      +hns = K.bool.and_l(SS.Eval.is_nf(ds, h1), PrefixNoStep(ds, Con{v1, rr2}, h1), hpre_q)
      +hpre1 = K.bool.and_r(SS.Eval.is_nf(ds, h1), PrefixNoStep(ds, Con{v1, rr2}, h1), hpre_q)
      se.steps0.with_steps(ds, El.Term.subst(t, env_ts, 0n), v, bd, hst_t,
        Or(SS.Steps0B(ds, t0, t2, bd), SS.Eval.stuck(ds, t0) & SS.Eval.stuck(ds, t2)),
        +kt => +hkt =>
          +es01 = se.steps.spine_head(kt, SS.ArgsToEl(Con{a1, rr1}, env_ts), ds,
            Bk.Term.App{Bk.Quan.Q2{}, head_t, El.Term.subst(t, env_ts, 0n)}, h1,
            se.steps.app_x(kt, ds, Bk.Quan.Q2{}, head_t, El.Term.subst(t, env_ts, 0n), v, hvh, hl1, hkt))
          se.termbound.with_dup(ds, t0, bd, tb,
            Or(SS.Steps0B(ds, t0, t2, bd), SS.Eval.stuck(ds, t0) & SS.Eval.stuck(ds, t2)),
            tb_a => tb_bc =>
              se.termbound.with_dup(ds, t0, bd, tb_bc,
                Or(SS.Steps0B(ds, t0, t2, bd), SS.Eval.stuck(ds, t0) & SS.Eval.stuck(ds, t2)),
                tb_b => tb_c =>
                  se.steps0.with_dup(ds, t0, t1, bd, se.steps0.of_steps(ds, t0, t1, bd, (kt, es01), tb_a),
                    Or(SS.Steps0B(ds, t0, t2, bd), SS.Eval.stuck(ds, t0) & SS.Eval.stuck(ds, t2)),
                    hs01_a => hs01_b =>
                      se.spine.combine_live(ds, t0, t1, t2, bd, hs01_b, tb_c,
                        se.spine.eval_args(ds, env_ts, Con{a1, rr1}, Con{v1, rr2}, h1, bd,
                          hpre1, se.spine.head_ok_next(ds, h1, hns), hrest,
                          se.termbound.step0(ds, t0, t1, bd, tb_b, hs01_a)))))))
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, Nil{}} Con{El.Arg{+q2, +v}, Con{+a2, +rr2}} _ hst_all:
      (_, p1) = hst_all
      (_, hr) = p1
      Empty.absurd(Or(SS.Steps0B(ds, Bk.Term.App{Bk.Quan.Q2{}, head_t, El.Term.subst(t, env_ts, 0n)},
          El.Term.spine(Con{a2, rr2}, Bk.Term.App{q2, head_t, v}), bd),
        SS.Eval.stuck(ds, Bk.Term.App{Bk.Quan.Q2{}, head_t, El.Term.subst(t, env_ts, 0n)}) &
        SS.Eval.stuck(ds, El.Term.spine(Con{a2, rr2}, Bk.Term.App{q2, head_t, v}))), hr)
    case Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, Con{+a1, +rr1}} Con{El.Arg{+q2, +v}, Nil{}} _ hst_all:
      (_, p1) = hst_all
      (_, hr) = p1
      se.args_steps.cons_nil(a1, rr1, ds, env_ts, bd, Or(SS.Steps0B(ds, El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), Bk.Term.App{Bk.Quan.Q2{}, head_t, El.Term.subst(t, env_ts, 0n)}),
          Bk.Term.App{q2, head_t, v}, bd),
        SS.Eval.stuck(ds, El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), Bk.Term.App{Bk.Quan.Q2{}, head_t, El.Term.subst(t, env_ts, 0n)})) &
        SS.Eval.stuck(ds, Bk.Term.App{q2, head_t, v})), hr)
    case Nil{} Con{+a2, +rr2} _ h:
      Empty.absurd(Or(SS.Steps0B(ds, head_t, El.Term.spine(Con{a2, rr2}, head_t), bd),
        SS.Eval.stuck(ds, head_t) & SS.Eval.stuck(ds, El.Term.spine(Con{a2, rr2}, head_t))), h)
    case Con{+a1, +rr1} Nil{} _ h:
      Empty.absurd(Or(SS.Steps0B(ds, El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), head_t), head_t, bd),
        SS.Eval.stuck(ds, El.Term.spine(SS.ArgsToEl(Con{a1, rr1}, env_ts), head_t)) & SS.Eval.stuck(ds, head_t)), h)


# =============================================================================
# Section 3: Frame, Environment, LiveVars, MemOk, and CgH Micro-Op Interface
# =============================================================================

def MaybeNameEq(m: Maybe<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{j}:
      Sd.Name.is_eq(j, k)

def LabOk(+ks: List<&2, List<&2, Word(8n)>>, +lk: List<&2, Word(8n)>) -> Bool:
  +lid = Mc.Img.id(ks, lk, 0)
  U32.is_eq(Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), lk), lid) &&
    MaybeNameEq(Hp.V.name(ks, lid), lk)

def ExprNamesOk(+ks: List<&2, List<&2, Word(8n)>>, t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{lk}:
      LabOk(ks, lk)
    case Bk.Term.Ann{x, _}:
      ExprNamesOk(ks, x)
    case Bk.Term.Let{_, v, b}:
      ExprNamesOk(ks, v) && ExprNamesOk(ks, b)
    case Bk.Term.Tup{_, a, b}:
      ExprNamesOk(ks, a) && ExprNamesOk(ks, b)
    case Bk.Term.App{_, f, x}:
      ExprNamesOk(ks, f) && ExprNamesOk(ks, x)
    case _:
      True{}

def ArgsNamesOk(+ks: List<&2, List<&2, Word(8n)>>, args: List<&2, Cg.Cg.Arg>) -> Bool:
  match args:
    case Nil{}:
      True{}
    case Con{Cg.Cg.Arg{_, t}, rest}:
      ExprNamesOk(ks, t) && ArgsNamesOk(ks, rest)

def ArgsLiveVarsOk(+es: List<&2, SS.EnvItem>, args: List<&2, Cg.Cg.Arg>) -> Bool:
  match args:
    case Nil{}:
      True{}
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, _}, rest}:
      ArgsLiveVarsOk(es, rest)
    case Con{Cg.Cg.Arg{_, t}, rest}:
      SS.LiveVarsOk(es, t, 0n) && ArgsLiveVarsOk(es, rest)

# Unified postcondition for Cg.ETask.expr (tail = False -> NonTailPost, tail = True -> TailPost)
def ExprPost(
  tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +nr: Nat, +dst: Nat, +can_fail: Bool, +uses_loop: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State
) -> Type:
  match tail:
    case False{}:
      SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, can_fail, loop_in,
        st, os, p_args, rs_caller, sp, fs, target, bd, st2)
    case True{}:
      SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in,
        st, p_args, rs_caller, sp, fs, target, bd, st2)

# Precondition bundle for Cg.ETask.expr / Cg.ETask.args
def ExprPre(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>
) -> Bool:
  match ctx:
    case Cg.Cg.Ctx{_, _, _, +ar, +qm, _, _, _, _, _, _}:
      Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) &&
        U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) &&
        SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) &&
        SS.LoopRefOk(loop_in, ctx) &&
        SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) &&
        SS.OwnedOk(ar, nr, os) &&
        SS.EnvOk(x, meta, ar, nr, st, L, es) &&
        SS.CgH(x, meta, nregs, st, L,
          List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)),
          sp, fs, [])

def DstFresh(+ar: Nat, +nr: Nat, +dst: Nat, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>) -> Bool:
  Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nr) &&
    Bool.not(K.Has(SS.OwnItems.regs(os), dst)) && Bool.not(K.Has(SS.EnvItems.regs(es), dst))

def se.ctx.self_k(ctx: Cg.Cg.Ctx) -> List<&2, Word(8n)>:
  match ctx:
    case Cg.Cg.Ctx{sk, _, _, _, _, _, _, _, _, _, _}:
      sk

def se.ctx.qmask(ctx: Cg.Cg.Ctx) -> U32:
  match ctx:
    case Cg.Cg.Ctx{_, _, _, _, qm, _, _, _, _, _, _}:
      qm

def se.ctx.cg(ctx: Cg.Cg.Ctx) -> Mc.Img.Trie:
  match ctx:
    case Cg.Cg.Ctx{_, _, _, _, _, _, _, _, _, _, cg}:
      cg

# Small Bool/U32/List/State helpers
def se.u32_eq_refl(a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{+w}:
      CP.canon.word.cmp.refl(32n, w)

def se.u32_eq_ok(a: U32, b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Word(32n), U32, w => U32{w}, wa, wb, CP.canon.word.cmp.ok(32n, wa, wb, h))

def se.u32_eq_trans(+a: U32, +b: U32, +c: U32,
  +h1: {U32.is_eq(a, b) == True{} : Bool}, +h2: {U32.is_eq(b, c) == True{} : Bool}) ->
  {U32.is_eq(a, c) == True{} : Bool}:
  +e1 = se.u32_eq_ok(a, b, h1)
  +e2 = se.u32_eq_ok(b, c, h2)
  %Equal.sym(U32, a, c, Equal.trans(U32, a, b, c, e1, e2)) : {U32.is_eq(_, c) == True{} : Bool}
  se.u32_eq_refl(c)

def se.name_eq_refl(+a: List<&2, Word(8n)>) -> {Sd.Name.is_eq(a, a) == True{} : Bool}:
  CP.canon.name.is_eq.refl(a)

def se.name_eq_ok(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +h: {Sd.Name.is_eq(a, b) == True{} : Bool}) ->
  {a == b : List<&2, Word(8n)>}:
  CP.canon.name.is_eq.ok(a, b, h)

def se.name_eq_trans(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +c: List<&2, Word(8n)>,
  +h1: {Sd.Name.is_eq(a, b) == True{} : Bool}, +h2: {Sd.Name.is_eq(b, c) == True{} : Bool}) ->
  {Sd.Name.is_eq(a, c) == True{} : Bool}:
  +e1 = se.name_eq_ok(a, b, h1)
  +e2 = se.name_eq_ok(b, c, h2)
  %Equal.sym(List<&2, Word(8n)>, a, c, Equal.trans(List<&2, Word(8n)>, a, b, c, e1, e2)) : {Sd.Name.is_eq(_, c) == True{} : Bool}
  se.name_eq_refl(c)

def se.same_fixed.refl(+st: Cr.Cir.State) -> {SS.SameFixed(st, st) == True{} : Bool}:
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
            se.u32_eq_refl(Lg.St.limit(st)), se.name_eq_refl(Lg.St.input(st))),
          se.u32_eq_refl(Lg.St.first(st))),
        se.u32_eq_refl(Lg.St.image(st))),
      se.u32_eq_refl(Lg.St.outn(st))),
    se.name_eq_refl(Lg.St.out(st)))

def se.same_fixed.trans(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +s3: Cr.Cir.State,
  +h12: {SS.SameFixed(s1, s2) == True{} : Bool}, +h23: {SS.SameFixed(s2, s3) == True{} : Bool}) ->
  {SS.SameFixed(s1, s3) == True{} : Bool}:
  +a5 = K.bool.and_l(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) &&
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) && U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)) &&
    U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), Sd.Name.is_eq(Lg.St.out(s2), Lg.St.out(s1)), h12)
  +a_ou = K.bool.and_r(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) &&
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) && U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)) &&
    U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), Sd.Name.is_eq(Lg.St.out(s2), Lg.St.out(s1)), h12)
  +a4 = K.bool.and_l(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) &&
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) && U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)),
    U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), a5)
  +a_on = K.bool.and_r(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) &&
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) && U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)),
    U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), a5)
  +a3 = K.bool.and_l(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) &&
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), a4)
  +a_im = K.bool.and_r(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) &&
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), a4)
  +a2 = K.bool.and_l(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)),
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), a3)
  +a_fi = K.bool.and_r(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) && Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)),
    U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), a3)
  +a_lm = K.bool.and_l(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)), Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), a2)
  +a_in = K.bool.and_r(U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)), Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), a2)
  +b5 = K.bool.and_l(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) &&
    U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)) && U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)) &&
    U32.is_eq(Lg.St.outn(s3), Lg.St.outn(s2)), Sd.Name.is_eq(Lg.St.out(s3), Lg.St.out(s2)), h23)
  +b_ou = K.bool.and_r(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) &&
    U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)) && U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)) &&
    U32.is_eq(Lg.St.outn(s3), Lg.St.outn(s2)), Sd.Name.is_eq(Lg.St.out(s3), Lg.St.out(s2)), h23)
  +b4 = K.bool.and_l(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) &&
    U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)) && U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)),
    U32.is_eq(Lg.St.outn(s3), Lg.St.outn(s2)), b5)
  +b_on = K.bool.and_r(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) &&
    U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)) && U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)),
    U32.is_eq(Lg.St.outn(s3), Lg.St.outn(s2)), b5)
  +b3 = K.bool.and_l(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) &&
    U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)), U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)), b4)
  +b_im = K.bool.and_r(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) &&
    U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)), U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)), b4)
  +b2 = K.bool.and_l(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)),
    U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)), b3)
  +b_fi = K.bool.and_r(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) && Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)),
    U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)), b3)
  +b_lm = K.bool.and_l(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)), Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)), b2)
  +b_in = K.bool.and_r(U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)), Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)), b2)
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
            se.u32_eq_trans(Lg.St.limit(s3), Lg.St.limit(s2), Lg.St.limit(s1), b_lm, a_lm),
            se.name_eq_trans(Lg.St.input(s3), Lg.St.input(s2), Lg.St.input(s1), b_in, a_in)),
          se.u32_eq_trans(Lg.St.first(s3), Lg.St.first(s2), Lg.St.first(s1), b_fi, a_fi)),
        se.u32_eq_trans(Lg.St.image(s3), Lg.St.image(s2), Lg.St.image(s1), b_im, a_im)),
      se.u32_eq_trans(Lg.St.outn(s3), Lg.St.outn(s2), Lg.St.outn(s1), b_on, a_on)),
    se.name_eq_trans(Lg.St.out(s3), Lg.St.out(s2), Lg.St.out(s1), b_ou, a_ou))

def se.regs_kept.refl(rs: List<&2, U32>, +nr: Nat, +ws: List<&2, Nat>, +i: Nat) ->
  {SS.RegsKeptBelow(rs, rs, nr, ws, i) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.and_i(Nat.is_ge(i, nr) || K.Has(ws, i) || U32.is_eq(a, a), SS.RegsKeptBelow(rest, rest, nr, ws, 1n+i),
        K.bool.or_r(Nat.is_ge(i, nr) || K.Has(ws, i), U32.is_eq(a, a), se.u32_eq_refl(a)),
        se.regs_kept.refl(rest, nr, ws, 1n+i))

def se.frame_below.refl(+st: Cr.Cir.State, +nr: Nat, +ws: List<&2, Nat>) ->
  {SS.FrameBelow(st, st, nr, ws) == True{} : Bool}:
  K.bool.and_i(SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(st), nr, ws, 0n), SS.SameFixed(st, st),
    se.regs_kept.refl(Lg.St.regs(st), nr, ws, 0n), se.same_fixed.refl(st))

# Helper: Nat.is_lt(i, nr) && Nat.is_ge(i, nr) -> False
def se.nat_ge_is_le(a: Nat, b: Nat) -> {Nat.is_ge(a, b) == Nat.is_le(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+ap 1n+bp:
      se.nat_ge_is_le(ap, bp)

def se.nat_lt_irrefl_of(a: Nat, b: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_le(b, a) == True{} : Bool}) ->
  {False{} == True{} : Bool}:
  match a b:
    case 0n 0n:
      h1
    case 0n 1n+_:
      h2
    case 1n+_ 0n:
      h1
    case 1n+ap 1n+bp:
      se.nat_lt_irrefl_of(ap, bp, h1, h2)

def se.regs_kept.get(r1: List<&2, U32>, r2: List<&2, U32>, +nr: Nat, +ws: List<&2, Nat>, +i: Nat, j: Nat,
  +hk: {SS.RegsKeptBelow(r1, r2, nr, ws, i) == True{} : Bool},
  +hlt: {Nat.is_lt(Nat.add(i, j), nr) == True{} : Bool},
  +hnh: {K.Has(ws, Nat.add(i, j)) == False{} : Bool}) ->
  {Maybe.default(&2, U32, List.get(&2, U32, r1, j), 0) == Maybe.default(&2, U32, List.get(&2, U32, r2, j), 0) : U32}:
  match r1 r2 j:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{b, br} _:
      K.bool.ff({0 == Maybe.default(&2, U32, List.get(&2, U32, Con{b, br}, j), 0) : U32}, hk)
    case Con{a, ar} Nil{} _:
      K.bool.ff({Maybe.default(&2, U32, List.get(&2, U32, Con{a, ar}, j), 0) == 0 : U32}, hk)
    case Con{+a, ar} Con{+b, br} 0n:
      +h0 = K.bool.and_l(Nat.is_ge(i, nr) || K.Has(ws, i) || U32.is_eq(a, b), SS.RegsKeptBelow(ar, br, nr, ws, 1n+i), hk)
      +hlt0 : {Nat.is_lt(i, nr) == True{} : Bool} = %se.nat_add_zero(i) : {Nat.is_lt(_, nr) == True{} : Bool}; hlt
      +hnh0 : {K.Has(ws, i) == False{} : Bool} = %se.nat_add_zero(i) : {K.Has(ws, _) == False{} : Bool}; hnh
      +hnge : {Nat.is_ge(i, nr) == False{} : Bool} =
        K.bool.case(Nat.is_ge(i, nr), {Nat.is_ge(i, nr) == False{} : Bool},
          +ht => K.bool.ff({Nat.is_ge(i, nr) == False{} : Bool}, se.nat_lt_irrefl_of(i, nr, hlt0, Equal.trans(Bool, Nat.is_le(nr, i), Nat.is_ge(i, nr), True{}, Equal.sym(Bool, Nat.is_ge(i, nr), Nat.is_le(nr, i), se.nat_ge_is_le(i, nr)), ht))),
          +hf => hf)
      +heq : {U32.is_eq(a, b) == True{} : Bool} =
        (%hnh0 : {Bool.or(Bool.or(False{}, _), U32.is_eq(a, b)) == True{} : Bool};
         %hnge : {Bool.or(Bool.or(_, K.Has(ws, i)), U32.is_eq(a, b)) == True{} : Bool}; h0)
      se.u32_eq_ok(a, b, heq)
    case Con{+a, +ar} Con{+b, +br} 1n++jp:
      +hr = K.bool.and_r(Nat.is_ge(i, nr) || K.Has(ws, i) || U32.is_eq(a, b), SS.RegsKeptBelow(ar, br, nr, ws, 1n+i), hk)
      +hlt1 : {Nat.is_lt(1n+Nat.add(i, jp), nr) == True{} : Bool} =
        %N.add_succ_r(i, jp) : {Nat.is_lt(_, nr) == True{} : Bool}; hlt
      +hnh1 : {K.Has(ws, 1n+Nat.add(i, jp)) == False{} : Bool} =
        %N.add_succ_r(i, jp) : {K.Has(ws, _) == False{} : Bool}; hnh
      se.regs_kept.get(ar, br, nr, ws, 1n+i, jp, hr, hlt1, hnh1)

def se.st_reg.regs(st: Cr.Cir.State, +r: Nat) ->
  {Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(st), r), 0) == Lg.St.reg(st, r) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def se.frame_below.reg(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +nr: Nat, +ws: List<&2, Nat>, +r: Nat,
  +hf: {SS.FrameBelow(st1, st2, nr, ws) == True{} : Bool},
  +hlt: {Nat.is_lt(r, nr) == True{} : Bool},
  +hnh: {K.Has(ws, r) == False{} : Bool}) ->
  {Lg.St.reg(st2, r) == Lg.St.reg(st1, r) : U32}:
  +hk = K.bool.and_l(SS.RegsKeptBelow(Lg.St.regs(st1), Lg.St.regs(st2), nr, ws, 0n), SS.SameFixed(st1, st2), hf)
  +D1 : U32 = Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(st1), r), 0)
  +D2 : U32 = Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(st2), r), 0)
  Equal.trans(U32, Lg.St.reg(st2, r), D2, Lg.St.reg(st1, r),
    Equal.sym(U32, D2, Lg.St.reg(st2, r), se.st_reg.regs(st2, r)),
    Equal.trans(U32, D2, D1, Lg.St.reg(st1, r),
      Equal.sym(U32, D1, D2, se.regs_kept.get(Lg.St.regs(st1), Lg.St.regs(st2), nr, ws, 0n, r, hk, hlt, hnh)),
      se.st_reg.regs(st1, r)))

def se.disj_range(n: Nat, +i: Nat, +ws: List<&2, Nat>) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Bool.not(K.Has(ws, i)) && se.disj_range(p, 1n+i, ws)

def se.disj_list(rs: List<&2, Nat>, +ws: List<&2, Nat>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{r, rest}:
      Bool.not(K.Has(ws, r)) && se.disj_list(rest, ws)

def se.subset_below(ws: List<&2, Nat>, +nr: Nat, +ws3: List<&2, Nat>) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{+r, +rest}:
      (Nat.is_ge(r, nr) || K.Has(ws3, r)) && se.subset_below(rest, nr, ws3)

def se.bool_not_t(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.bool.ff({True{} == False{} : Bool}, h)

# =============================================================================
# Section 3b: Clean CgH Micro-Op Interface (wired to sem_vm.bend & sem_prims.bend)
# =============================================================================

# Note: each law below mirrors a single CgH-lifted micro-operation proved in
# Codegen/sem_vm.bend and Codegen/sem_prims.bend. Keeping them as typed laws
# here lets sem_expr.bend prove ALL of Cg.expr's control flow, contexts, and
# recursion cleanly without duplicating the StripMeta / VM routine proofs.

law se.op.img_agree_refl:
  for +x: Hp.Cx
  for +m: Cr.Cir.Cells
  {I.ImgOK.agree(x, m, m) == True{} : Bool}

law se.op.img_agree_trans:
  for +x: Hp.Cx
  for +m1: Cr.Cir.Cells
  for +m2: Cr.Cir.Cells
  for +m3: Cr.Cir.Cells
  for +h1: {I.ImgOK.agree(x, m1, m2) == True{} : Bool}
  for +h2: {I.ImgOK.agree(x, m2, m3) == True{} : Bool}
  {I.ImgOK.agree(x, m1, m3) == True{} : Bool}

law se.op.mem_ok_trans:
  for +x: Hp.Cx
  for +s1: Cr.Cir.State
  for +s2: Cr.Cir.State
  for +s3: Cr.Cir.State
  for +L2: List<&2, U32>
  for +L3: List<&2, U32>
  for +bd: SS.Bound
  for +h12: {SS.MemOk(x, s1, s2, L2, bd) == True{} : Bool}
  for +h23: {SS.MemOk(x, s2, s3, L3, bd) == True{} : Bool}
  {SS.MemOk(x, s1, s3, L3, bd) == True{} : Bool}

law se.op.frame_below_trans:
  for +s1: Cr.Cir.State
  for +s2: Cr.Cir.State
  for +s3: Cr.Cir.State
  for +nr1: Nat
  for +nr2: Nat
  for +ws1: List<&2, Nat>
  for +ws2: List<&2, Nat>
  for +ws3: List<&2, Nat>
  for +hnr: {Nat.is_le(nr1, nr2) == True{} : Bool}
  for +hsub: {se.subset_below(ws1, nr1, ws3) && se.subset_below(ws2, nr1, ws3) == True{} : Bool}
  for +h12: {SS.FrameBelow(s1, s2, nr1, ws1) == True{} : Bool}
  for +h23: {SS.FrameBelow(s2, s3, nr2, ws2) == True{} : Bool}
  {SS.FrameBelow(s1, s3, nr1, ws3) == True{} : Bool}

law se.op.ctx_ok_frame:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +m1: Cr.Cir.Cells
  for +m2: Cr.Cir.Cells
  for +ctx: Cg.Cg.Ctx
  for +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool}
  for +hag: {I.ImgOK.agree(x, m1, m2) == True{} : Bool}
  for hctx: SS.CtxOk(x, meta, extra, m1, ctx)
  SS.CtxOk(x, meta, extra, m2, ctx)

law se.op.env_ok_frame:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +nregs: Nat
  for +ar: Nat
  for +nr1: Nat
  for +nr2: Nat
  for +ws: List<&2, Nat>
  for +st1: Cr.Cir.State
  for +st2: Cr.Cir.State
  for +L1: List<&2, U32>
  for +L2: List<&2, U32>
  for +es: List<&2, SS.EnvItem>
  for +rs2: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +hnr: {Nat.is_le(nr1, nr2) == True{} : Bool}
  for +he1: {SS.EnvOk(x, meta, ar, nr1, st1, L1, es) == True{} : Bool}
  for +hfb: {SS.FrameBelow(st1, st2, nr1, ws) == True{} : Bool}
  for +hag: {I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool}
  for +hh2: {SS.CgH(x, meta, nregs, st2, L2, rs2, sp, fs, []) == True{} : Bool}
  for +hdisj: {se.disj_list(SS.EnvItems.regs(es), ws) == True{} : Bool}
  for hroot: se.EnvRooted(es, st2, rs2, x, meta)
  {SS.EnvOk(x, meta, ar, nr2, st2, L2, es) == True{} : Bool}

law se.op.env_ok_cons:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +nregs: Nat
  for +ar: Nat
  for +nr: Nat
  for +r: Nat
  for +live: Bool
  for +t: Bk.Term
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +es: List<&2, SS.EnvItem>
  for +rs: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +hr: {SS.EnvRegValid(ar, nr, r) == True{} : Bool}
  for +hv: {Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool}
  for +he: {SS.EnvOk(x, meta, ar, nr, st, L, es) == True{} : Bool}
  for +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, rs}, sp, fs, []) == True{} : Bool}
  {SS.EnvOk(x, meta, ar, nr, st, L, Con{SS.EnvItem{r, live, t}, es}) == True{} : Bool}

law se.op.cgh_nregs:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +nregs: Nat
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +rs: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}
  {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool}

# The CgH-level form of R.inc.spec that sem_expr takes as a premise. The VM
# lift (sem_vm.bend, CgIncOk) must be brought to this form at the top level.
def IncSS(+extra: List<&2, Cr.Cir.Func>) -> Type:
  SBr.IncSSB(extra)

# The CgH-level form of R.dec.spec that sem_expr takes as a premise: the root
# Rt{c, d, t} at the head of the roots goes; the other roots stay, on some L2
def DecB(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +s1: Cr.Cir.State, +L2: List<&2, U32>) -> Bool:
  SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) && Nat.is_le(R.Stat(s1), R.Stat(st)) && SS.Kept(st, s1, rs)

def se.DecPost(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +s1: Cr.Cir.State) -> Type:
  &L2:List<&2, U32> -> {DecB(x, meta, nregs, st, L, rs, sp, fs, s1, L2) == True{} : Bool} &
    {Lg.St.regs(s1) == Lg.St.regs(st) : List<&2, U32>}

def DecSS(+extra: List<&2, Cr.Cir.Func>) -> Type:
  SBr.DecSSB(extra)

# n copies of DecSS (a premise can be used once)
def DecSSs(n: Nat, +extra: List<&2, Cr.Cir.Func>) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      DecSS(extra) & DecSSs(p, extra)

# The CgH-level form of R.make.spec (a new term node over ps, written into dst)
def MakeB(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +dst: Nat, +hv: U32, +av: U32, +bv: U32,
  +t: Bk.Term, +A: U32, +s1: Cr.Cir.State) -> Bool:
  SS.CgH(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{A, 0n, t}, rs}, sp, fs, []) && SS.SameFixed(st, s1) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) &&
    Lg.St.kept(st, s1, [dst]) && U32.is_eq(Lg.St.reg(s1, dst), A) &&
    Nat.is_le(R.Stat(s1), R.Stat(st)) && R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) &&
    SS.Kept(st, s1, rs)

def MakePost(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +dst: Nat, +hv: U32, +av: U32, +bv: U32,
  +t: Bk.Term, +A: U32, +s1: Cr.Cir.State) -> Type:
  {MakeB(x, meta, nregs, st, L, rs, sp, fs, dst, hv, av, bv, t, A, s1) == True{} : Bool}

def MakeSS(+extra: List<&2, Cr.Cir.Func>) -> Type:
  VMK.MakeSSB(extra)

# room for n new cells under the bound bd (the run's live-cell cap)
def BdRoom(+x: Hp.Cx, +n: Nat, +L: List<&2, U32>, bd: SS.Bound) -> Type:
  match bd:
    case SS.Bound.any{}:
      Unit
    case SS.Bound.fin{_, _, +cap}:
      {Nat.is_le(Nat.add(n, List.length(&2, U32, L)), cap) == True{} : Bool}

law se.op.var:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +ctx: Cg.Cg.Ctx
  for +nr: Nat
  for +dst: Nat
  for +r: Nat
  for +t: Bk.Term
  for +loop_in: Bool
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +es: List<&2, SS.EnvItem>
  for +os: List<&2, SS.OwnItem>
  for +p_args: List<&2, El.Arg>
  for +rs_caller: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for +hpre: {ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}
  for +hdst: {DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool}
  for +hr: {SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, r) == True{} : Bool}
  for +hvt: {SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) &&
    El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool}
  for tb: SS.TermBound(Hp.Cx.ds(x), t, bd)
  for +hb: {Nat.is_le(List.length(&2, Hp.Rt, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))), 64n) == True{} : Bool}
  for hinc: IncSS(extra)
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  for +mp: VM.MetaPrimOk(x, meta)
  for +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st))
  for +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(dst, Mc.M.g(r)), Mc.M.inc(dst)]), st,
    st2 => SS.NonTailPost(x, meta, nregs, se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, t, bd, st2))

law se.op.q0_var:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +ctx: Cg.Cg.Ctx
  for +nr: Nat
  for +dst: Nat
  for +r: Nat
  for +t: Bk.Term
  for +loop_in: Bool
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +es: List<&2, SS.EnvItem>
  for +os: List<&2, SS.OwnItem>
  for +p_args: List<&2, El.Arg>
  for +rs_caller: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for +hpre: {ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}
  for +hdst: {DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool}
  for +hr: {SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, r) == True{} : Bool}
  for +hvt: {SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) == True{} : Bool}
  for +hb: {Nat.is_le(List.length(&2, Hp.Rt, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))), 64n) == True{} : Bool}
  for hinc: IncSS(extra)
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  for +mp: VM.MetaPrimOk(x, meta)
  for +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st))
  for +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(dst, Mc.M.g(r)), Mc.M.inc(dst)]), st,
    st2 =>
      {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
      (&L2:List<&2, U32> ->
        {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) &&
          SS.CgH(x, meta, nregs, st2, L2,
            Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, t},
              List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
            sp, fs, []) &&
          SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) &&
          SS.MemOk(x, st, st2, L2, bd) && SS.Kept(st, st2, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool}))

law se.op.static_root:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +ctx: Cg.Cg.Ctx
  for +nr: Nat
  for +dst: Nat
  for +c: U32
  for +target: Bk.Term
  for +v: Bk.Term
  for +loop_in: Bool
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +es: List<&2, SS.EnvItem>
  for +os: List<&2, SS.OwnItem>
  for +p_args: List<&2, El.Arg>
  for +rs_caller: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for +hpre: {ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}
  for +hdst: {DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool}
  for +himg: {Hp.V.img(x, Lg.St.cells(st), c) && SS.V.held.at(x, meta, st, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) &&
    El.Eval.vals(Hp.Cx.ds(x), v, False{}) == True{} : Bool}
  for hs: SS.Steps0B(Hp.Cx.ds(x), target, v, bd)
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.c(c)), st,
    st2 => SS.NonTailPost(x, meta, nregs, se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st2))

law se.op.lab:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +ctx: Cg.Cg.Ctx
  for +nr: Nat
  for +dst: Nat
  for +lk: List<&2, Word(8n)>
  for +loop_in: Bool
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +es: List<&2, SS.EnvItem>
  for +os: List<&2, SS.OwnItem>
  for +p_args: List<&2, El.Arg>
  for +rs_caller: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for +hpre: {ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}
  for +hdst: {DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool}
  for +hnm: {LabOk(Hp.Cx.ks(x), lk) == True{} : Bool}
  for hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), ctx)
  for tb: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Lab{lk}, bd)
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  for hmk: MakeSS(extra)
  for hroom: BdRoom(x, 1n, L, bd)
  for +mp: VM.MetaPrimOk(x, meta)
  for +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st))
  for +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra),
    Bool.pick(Cr.Cir.Stmt, U32.is_le(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk), 16),
      Mc.M.set(dst, Mc.M.c(Mc.I.lab(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)))),
      Mc.M.make(dst, Mc.M.c(525), Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)), Mc.M.c(0))),
    st,
    st2 => SS.NonTailPost(x, meta, nregs, se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, Bk.Term.Lab{lk}, bd, st2))

law se.op.rfl:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +ctx: Cg.Cg.Ctx
  for +nr: Nat
  for +dst: Nat
  for +loop_in: Bool
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +es: List<&2, SS.EnvItem>
  for +os: List<&2, SS.OwnItem>
  for +p_args: List<&2, El.Arg>
  for +rs_caller: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for +hpre: {ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}
  for +hdst: {DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool}
  for tb: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Rfl{}, bd)
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  for hmk: MakeSS(extra)
  for hroom: BdRoom(x, 1n, L, bd)
  for +mp: VM.MetaPrimOk(x, meta)
  for +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st))
  for +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.make(dst, Mc.M.c(U32.or(Mc.T.rfl(), Mc.F.data())), Mc.M.c(0), Mc.M.c(0)), st,
    st2 => SS.NonTailPost(x, meta, nregs, se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, Bk.Term.Rfl{}, bd, st2))

law se.op.expr_fold:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +ctx: Cg.Cg.Ctx
  for +nr: Nat
  for +dst: Nat
  for +e: Bk.Term
  for +env_ts: List<&2, Bk.Term>
  for +f0: U32
  for +f1: U32
  for +f2: U32
  for +f3: U32
  for +loop_in: Bool
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +es: List<&2, SS.EnvItem>
  for +os: List<&2, SS.OwnItem>
  for +p_args: List<&2, El.Arg>
  for +rs_caller: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for +hpre: {ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}
  for +hdst: {DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool}
  for +hfold: {Mc.Img.fold(e) == Some{Cr.Cir.Cell{f0, f1, f2, f3}} : Maybe<&2, Cr.Cir.Cell>}
  for tb: SS.TermBound(Hp.Cx.ds(x), El.Term.subst(e, env_ts, 0n), bd)
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  for hmk: MakeSS(extra)
  for hroom: BdRoom(x, 1n, L, bd)
  for +mp: VM.MetaPrimOk(x, meta)
  for +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st))
  for +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra),
    Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1877) && U32.is_eq(f2, 0),
      Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
      Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 0),
        Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 8),
          Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
          Mc.M.make(dst, Mc.M.c(U32.sub(f0, 1024)), Mc.M.c(f2), Mc.M.c(f3))))),
    st,
    st2 => SS.NonTailPost(x, meta, nregs, se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env_ts, 0n), bd, st2))

law se.op.ret_val:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +self_k: List<&2, Word(8n)>
  for +ar: Nat
  for +qm: U32
  for +uses_loop: Bool
  for +loop_in: Bool
  for +dst: Nat
  for +v: Bk.Term
  for +target: Bk.Term
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +os: List<&2, SS.OwnItem>
  for +p_args: List<&2, El.Arg>
  for +rs_caller: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for +hdst: {Nat.is_lt(dst, nregs) == True{} : Bool}
  for +har: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool}
  for +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool}
  for +hos: {SS.OwnedOk(ar, nregs, os) == True{} : Bool}
  for +hv: {El.Eval.vals(Hp.Cx.ds(x), v, False{}) == True{} : Bool}
  for +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, dst), 0n, v},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []) == True{} : Bool}
  for hs: SS.Steps0B(Hp.Cx.ds(x), target, v, bd)
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  for hdo: DecSSs(List.length(&2, SS.OwnItem, os), extra)
  for hdp: DecSSs(ar, extra)
  for +mp: VM.MetaPrimOk(x, meta)
  for +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st))
  for +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.ret_val(ar, SS.OwnItems.regs(os), dst), st,
    st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2))

law se.op.ret_eval:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +self_k: List<&2, Word(8n)>
  for +ar: Nat
  for +qm: U32
  for +uses_loop: Bool
  for +loop_in: Bool
  for +dst: Nat
  for +u: Bk.Term
  for +target: Bk.Term
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +os: List<&2, SS.OwnItem>
  for +p_args: List<&2, El.Arg>
  for +rs_caller: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for +hdst: {Nat.is_lt(dst, nregs) == True{} : Bool}
  for +har: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool}
  for +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool}
  for +hos: {SS.OwnedOk(ar, nregs, os) == True{} : Bool}
  for +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, dst), 0n, u},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []) == True{} : Bool}
  for hs: Or(SS.Steps0B(Hp.Cx.ds(x), target, u, bd), SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), u))
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  for hdo: DecSSs(List.length(&2, SS.OwnItem, os), extra)
  for hdp: DecSSs(ar, extra)
  for +mp: VM.MetaPrimOk(x, meta)
  for +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st))
  for +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.ret_eval(ar, SS.OwnItems.regs(os), dst), st,
    st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2))

law se.op.dec_one:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +nr: Nat
  for +rv: Nat
  for +tv: Bk.Term
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +rs: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for +hrv: {Nat.is_lt(rv, nregs) == True{} : Bool}
  for +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{Lg.St.reg(st, rv), 0n, tv}, rs}, sp, fs, []) == True{} : Bool}
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  for hdec: DecSS(extra)
  for +mp: VM.MetaPrimOk(x, meta)
  for +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st))
  for +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.dec(rv), st,
    st2 =>
      {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
      (&L2:List<&2, U32> ->
        {SS.CgH(x, meta, nregs, st2, L2, rs, sp, fs, []) &&
          SS.FrameBelow(st, st2, nr, []) && SS.MemOk(x, st, st2, L2, bd) && SS.Kept(st, st2, rs) == True{} : Bool}))

law se.op.check_q2:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +ar: Nat
  for +nr: Nat
  for +rv: Nat
  for +vv: Bk.Term
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +os: List<&2, SS.OwnItem>
  for +p_args: List<&2, El.Arg>
  for +rs_caller: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for +hrv: {Nat.is_lt(rv, nregs) == True{} : Bool}
  for +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool}
  for +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, rv), 0n, vv},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []) == True{} : Bool}
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  for +har: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool}
  for +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool}
  for +hos: {SS.OwnedOk(ar, nregs, os) == True{} : Bool}
  for hdo: DecSSs(1n+List.length(&2, SS.OwnItem, os), extra)
  for hdp: DecSSs(ar, extra)
  for +mp: VM.MetaPrimOk(x, meta)
  for +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st))
  for +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(rv), Mc.F.data())), Cg.Cg.stuck(ar, Con{rv, SS.OwnItems.regs(os)})), st,
    st2 =>
      {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
      Or({U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(vv) &&
           SS.CgH(x, meta, nregs, st2, L,
             Con{Hp.Rt{Lg.St.reg(st2, rv), 0n, vv},
               List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
             sp, fs, []) &&
           SS.FrameBelow(st, st2, nr, []) && SS.MemOk(x, st, st2, L, bd) &&
           SS.Kept(st, st2, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
         &L2:List<&2, U32> ->
           {U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
             Bool.not(El.Term.is_data(vv)) &&
             SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []) &&
             SS.MemOk(x, st, st2, L2, bd) == True{} : Bool}))

law se.op.make_con:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +self_k: List<&2, Word(8n)>
  for +ar: Nat
  for +nr: Nat
  for +rh: Nat
  for +rt: Nat
  for +dst: Nat
  for +vh: Bk.Term
  for +vt: Bk.Term
  for +target: Bk.Term
  for +loop_in: Bool
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +os: List<&2, SS.OwnItem>
  for +p_args: List<&2, El.Arg>
  for +rs_caller: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for +hr: {Nat.is_lt(dst, nr) && Nat.is_le(nr, rh) && Nat.is_lt(rh, rt) && Nat.is_lt(rt, nregs) == True{} : Bool}
  for +hd1: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool}
  for +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool}
  for +hv: {El.Eval.vals(Hp.Cx.ds(x), vh, False{}) && El.Eval.vals(Hp.Cx.ds(x), vt, False{}) == True{} : Bool}
  for +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, rt), 0n, vt}, Con{Hp.Rt{Lg.St.reg(st, rh), 0n, vh},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}},
    sp, fs, []) == True{} : Bool}
  for hs: SS.Steps0B(Hp.Cx.ds(x), target, Hp.V.con(vh, vt), bd)
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  for hmk: MakeSS(extra)
  for hroom: BdRoom(x, 1n, L, bd)
  for +mp: VM.MetaPrimOk(x, meta)
  for +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st))
  for +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.con(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
      Mc.M.data.of(Mc.M.g(rh), Mc.M.g(rt), Mc.M.c(1))),
      Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(rh)), Mc.M.fv(Mc.M.g(rt))), Mc.M.c(13))),
      Mc.M.g(rh), Mc.M.g(rt)), st,
    st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st2))

law se.op.make_succ:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +self_k: List<&2, Word(8n)>
  for +ar: Nat
  for +nr: Nat
  for +rn: Nat
  for +dst: Nat
  for +vn: Bk.Term
  for +target: Bk.Term
  for +loop_in: Bool
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +os: List<&2, SS.OwnItem>
  for +p_args: List<&2, El.Arg>
  for +rs_caller: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for +hr: {Nat.is_lt(dst, nr) && Nat.is_le(nr, rn) && Nat.is_lt(rn, nregs) == True{} : Bool}
  for +hd1: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool}
  for +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool}
  for +hv: {El.Eval.vals(Hp.Cx.ds(x), vn, False{}) == True{} : Bool}
  for +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, rn), 0n, vn},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []) == True{} : Bool}
  for hs: SS.Steps0B(Hp.Cx.ds(x), target,
    Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()},
      Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}}, bd)
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  for +hlu: {Hp.V.img(x, Lg.St.cells(st), Mc.I.lab(Mc.N.unit())) && SS.V.held.at(x, meta, st, Mc.I.lab(Mc.N.unit()), 0n, Bk.Term.Lab{Pg.Program.name.unit()}) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Mc.I.lab(Mc.N.unit())), x, st, L) == True{} : Bool}
  for +hls: {Hp.V.img(x, Lg.St.cells(st), Mc.I.lab(Mc.N.succ())) && SS.V.held.at(x, meta, st, Mc.I.lab(Mc.N.succ()), 0n, Bk.Term.Lab{Mc.Img.name.succ()}) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Mc.I.lab(Mc.N.succ())), x, st, L) == True{} : Bool}
  for hmk: MakeSS(extra)
  for hmk2: MakeSS(extra)
  for hdc: DecSS(extra)
  for hroom: BdRoom(x, 2n, L, bd)
  for +mp: VM.MetaPrimOk(x, meta)
  for +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st))
  for +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(rn)), Mc.M.c(Mc.T.nat())),
      Mc.M.lt(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(4294967295))),
      Mc.M.do([
        Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(1)), Mc.M.c(0)),
        Mc.M.dec(rn)]),
      Mc.M.do([
        Mc.M.make(Cg.Cg.r.ta(ar), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
          Mc.M.and(Mc.M.f(0n, Mc.M.g(rn)), Mc.M.c(Mc.F.data()))),
          Mc.M.shl(Mc.M.fv(Mc.M.g(rn)), Mc.M.c(13))), Mc.M.g(rn), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
        Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
          Mc.M.and(Mc.M.f(0n, Mc.M.g(Cg.Cg.r.ta(ar))), Mc.M.c(Mc.F.data()))),
          Mc.M.shl(Mc.M.fv(Mc.M.g(Cg.Cg.r.ta(ar))), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(Cg.Cg.r.ta(ar)))])),
    st,
    st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st2))

law se.op.make_tup:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +self_k: List<&2, Word(8n)>
  for +ar: Nat
  for +nr: Nat
  for +q: Bk.Quan
  for +ra: Nat
  for +rb: Nat
  for +dst: Nat
  for +va: Bk.Term
  for +vb: Bk.Term
  for +target: Bk.Term
  for +loop_in: Bool
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +os: List<&2, SS.OwnItem>
  for +p_args: List<&2, El.Arg>
  for +rs_caller: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for +hr: {Nat.is_lt(dst, nr) && Nat.is_le(nr, ra) && Nat.is_lt(ra, rb) && Nat.is_lt(rb, nregs) == True{} : Bool}
  for +hd1: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool}
  for +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool}
  for +hv: {El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}) == True{} : Bool}
  for +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, rb), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st, ra), 0n, va},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}},
    sp, fs, []) == True{} : Bool}
  for hs: SS.Steps0B(Hp.Cx.ds(x), target, Bk.Term.Tup{q, va, vb}, bd)
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  for hmk: MakeSS(extra)
  for hroom: BdRoom(x, 1n, L, bd)
  for +mp: VM.MetaPrimOk(x, meta)
  for +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st))
  for +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(Mc.Img.quan(q)), Mc.M.c(Mc.F.value())),
      Mc.M.data.of(Mc.M.g(ra), Mc.M.g(rb), Mc.M.c(Mc.Img.quan(q)))),
      Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(ra)), Mc.M.fv(Mc.M.g(rb))), Mc.M.c(13))),
      Mc.M.g(ra), Mc.M.g(rb)), st,
    st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st2))

law se.op.self_call:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +self_k: List<&2, Word(8n)>
  for +ar: Nat
  for +qm: U32
  for +loop_in: Bool
  for +rs: List<&2, Nat>
  for +vargs: List<&2, El.Arg>
  for +lv: U32
  for +target: Bk.Term
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +os: List<&2, SS.OwnItem>
  for +p_args: List<&2, El.Arg>
  for +rs_caller: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool}
  for +hp2: {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, vargs) && Nat.is_eq(List.length(&2, Nat, rs), ar) == True{} : Bool}
  for +hlv: {SS.LoopOk(True{}, lv, vargs) == True{} : Bool}
  for +hh: {SS.CgH(x, meta, nregs, st, L,
    List.append(&2, Hp.Rt, SS.ArgsRts(st, rs, vargs),
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))),
    sp, fs, []) == True{} : Bool}
  for hs: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(self_k, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(self_k, vargs)))
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  for +har: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool}
  for +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool}
  for +hos: {SS.OwnedOk(ar, nregs, os) == True{} : Bool}
  for +hrs: {SS.RegsInRange(rs, Cg.Cg.r.first(ar), nregs) == True{} : Bool}
  for hdo: DecSSs(List.length(&2, SS.OwnItem, os), extra)
  for hdp: DecSSs(ar, extra)
  for +mp: VM.MetaPrimOk(x, meta)
  for +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st))
  for +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Cg.Cg.dec_list(SS.OwnItems.regs(os)), Cg.Cg.dec_params(ar), Cg.Cg.assign_params(rs, 0n),
      Mc.M.set(Cg.Cg.r.loop(ar), Mc.M.c(lv)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(1))]), st,
    st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, True{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2))

law se.op.emit_prim1:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +ctx: Cg.Cg.Ctx
  for +nr: Nat
  for +dst: Nat
  for +r0: Nat
  for +hk: List<&2, Word(8n)>
  for +pid: U32
  for +v0: Bk.Term
  for +target: Bk.Term
  for +loop_in: Bool
  for +s_prim: Cr.Cir.Stmt
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +os: List<&2, SS.OwnItem>
  for +p_args: List<&2, El.Arg>
  for +rs_caller: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) &&
    SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) &&
    SS.LoopRefOk(loop_in, ctx) == True{} : Bool}
  for +hep: {Cg.Cg.emit_prim1(ctx, SS.OwnItems.regs(os), pid, r0, dst) == Some{s_prim} : Maybe<&2, Cr.Cir.Stmt>}
  for hp: Pr.PrimOk(Hp.Cx.ds(x), hk, pid)
  for +hv0: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) == True{} : Bool}
  for +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []) == True{} : Bool}
  for hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}])))
  for tb: SS.TermBound(Hp.Cx.ds(x), target, bd)
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  for hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), ctx)
  for +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), se.ctx.qmask(ctx), p_args) && SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool}
  for +hregs: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) == True{} : Bool}
  for hmk: MakeSS(extra)
  for hdo: DecSSs(1n+List.length(&2, SS.OwnItem, os), extra)
  for hroom: BdRoom(x, Cg.Cg.ctx.arity(ctx), L, bd)
  for hroom1: BdRoom(x, 1n, L, bd)
  for +mp: VM.MetaPrimOk(x, meta)
  for +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st))
  for +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra), s_prim, st,
    st2 => SS.NonTailPost(x, meta, nregs, se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st2))

law se.op.emit_prim2:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +ctx: Cg.Cg.Ctx
  for +nr: Nat
  for +dst: Nat
  for +r0: Nat
  for +r1: Nat
  for +hk: List<&2, Word(8n)>
  for +pid: U32
  for +v0: Bk.Term
  for +v1: Bk.Term
  for +target: Bk.Term
  for +loop_in: Bool
  for +s_prim: Cr.Cir.Stmt
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +os: List<&2, SS.OwnItem>
  for +p_args: List<&2, El.Arg>
  for +rs_caller: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) &&
    SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) &&
    SS.LoopRefOk(loop_in, ctx) == True{} : Bool}
  for +hep: {Cg.Cg.emit_prim2(ctx, SS.OwnItems.regs(os), pid, r0, r1, dst) == Some{s_prim} : Maybe<&2, Cr.Cir.Stmt>}
  for hp: Pr.PrimOk(Hp.Cx.ds(x), hk, pid)
  for +hv: {El.Eval.vals(Hp.Cx.ds(x), v0, False{}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool}
  for +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}},
    sp, fs, []) == True{} : Bool}
  for hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}, El.Arg{Bk.Quan.Q1{}, v1}])))
  for tb: SS.TermBound(Hp.Cx.ds(x), target, bd)
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  for hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), ctx)
  for +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), se.ctx.qmask(ctx), p_args) && SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool}
  for +hregs: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool}
  for hmk: MakeSS(extra)
  for hdo: DecSSs(2n+List.length(&2, SS.OwnItem, os), extra)
  for hroom: BdRoom(x, Cg.Cg.ctx.arity(ctx), L, bd)
  for hroom1: BdRoom(x, 1n, L, bd)
  for +mp: VM.MetaPrimOk(x, meta)
  for +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st))
  for +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra), s_prim, st,
    st2 => SS.NonTailPost(x, meta, nregs, se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st2))

law se.op.build_apps_ret:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +self_k: List<&2, Word(8n)>
  for +ar: Nat
  for +qm: U32
  for +uses_loop: Bool
  for +loop_in: Bool
  for +dst: Nat
  for +head_e: Cr.Cir.Expr
  for +head_t: Bk.Term
  for +args: List<&2, Cg.Cg.Arg>
  for +rs: List<&2, Nat>
  for +vargs: List<&2, El.Arg>
  for +target: Bk.Term
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +os: List<&2, SS.OwnItem>
  for +p_args: List<&2, El.Arg>
  for +rs_caller: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for hhead: &hc:U32 -> {Cr.Cir.eval.in(True{}, head_e, st) == Some{hc} : Maybe<&2, U32>} &
    {SS.CgH(x, meta, nregs, st, L,
      Con{Hp.Rt{hc, 0n, head_t},
        List.append(&2, Hp.Rt, SS.ArgsRts(st, rs, vargs),
          List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)))},
      sp, fs, []) == True{} : Bool}
  for hs: Or(SS.Steps0B(Hp.Cx.ds(x), target, El.Term.spine(vargs, head_t), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(vargs, head_t)))
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  for +hone: {Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && Nat.is_eq(List.length(&2, Nat, rs), 1n) &&
    SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool}
  for +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nregs) &&
    SS.RegsInRange(rs, Cg.Cg.r.first(ar), nregs) == True{} : Bool}
  for +hdst_os: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool}
  for +hdst_rs: {K.Has(rs, dst) == False{} : Bool}
  for +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool}
  for +hos: {SS.OwnedOk(ar, nregs, os) == True{} : Bool}
  for hroom: BdRoom(x, 1n, L, bd)
  for hdo: DecSSs(List.length(&2, SS.OwnItem, os), extra)
  for hdp: DecSSs(ar, extra)
  for +mp: VM.MetaPrimOk(x, meta)
  for +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st))
  for +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Mc.M.set(dst, head_e), Cg.Cg.build_apps_regs(args, rs, dst), Cg.Cg.ret_eval(ar, SS.OwnItems.regs(os), dst)]), st,
    st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2))

law se.op.ref_call_direct_tail:
  for +x: Hp.Cx
  for +meta: Mc.Img.Trie
  for +extra: List<&2, Cr.Cir.Func>
  for +nregs: Nat
  for +ctx: Cg.Cg.Ctx
  for +nr: Nat
  for +dst: Nat
  for +hk: List<&2, Word(8n)>
  for +rat: U32
  for +cid: U32
  for +cdp: U32
  for +cpure: Bool
  for +chnt: Bool
  for +args: List<&2, Cg.Cg.Arg>
  for +rs: List<&2, Nat>
  for +vargs: List<&2, El.Arg>
  for +target: Bk.Term
  for +loop_in: Bool
  for +st: Cr.Cir.State
  for +L: List<&2, U32>
  for +os: List<&2, SS.OwnItem>
  for +p_args: List<&2, El.Arg>
  for +rs_caller: List<&2, Hp.Rt>
  for +sp: U32
  for +fs: List<&2, A.AF>
  for +bd: SS.Bound
  for +hinfo: {U32.is_ne(cid, 0) && U32.is_eq(cid, Cg.Cg.info.id(Mc.Img.trie.find(se.ctx.cg(ctx), hk))) &&
    SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.info.arity(Mc.Img.trie.find(se.ctx.cg(ctx), hk)),
      Cg.Cg.info.qmask(Mc.Img.trie.find(se.ctx.cg(ctx), hk)), vargs) &&
    U32.is_ne(rat, 0) && U32.is_eq(rat, Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), hk)) == True{} : Bool}
  for hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), ctx)
  for +hh: {SS.CgH(x, meta, nregs, st, L,
    List.append(&2, Hp.Rt, SS.ArgsRts(st, rs, vargs),
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))),
    sp, fs, []) == True{} : Bool}
  for hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, vargs)))
  for tb: SS.TermBound(Hp.Cx.ds(x), target, bd)
  for hfr: SS.FRoom(x, rs_caller, fs, bd)
  for +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}
  for +hregs: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nregs) &&
    SS.RegsInRange(rs, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool}
  for +hdst_rs: {K.Has(rs, dst) == False{} : Bool}
  for +hval: {Nat.is_eq(List.length(&2, Nat, rs), List.length(&2, El.Arg, vargs)) &&
    SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool}
  for +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool}
  for +hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os) == True{} : Bool}
  for hdo: DecSSs(List.length(&2, SS.OwnItem, os), extra)
  for hdp: DecSSs(Cg.Cg.ctx.arity(ctx), extra)
  for +mp: VM.MetaPrimOk(x, meta)
  for +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st))
  for +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([
      Cg.Cg.dec_list(SS.OwnItems.regs(os)),
      Cg.Cg.dec_params(Cg.Cg.ctx.arity(ctx)),
      Mc.M.fn_call(U32.add(7, cid), Cg.Cg.expr_list(rs), [Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), dst], True{}),
      Mc.M.switch(Mc.M.sub(Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))), Mc.M.c(1)), [
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx)), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx)), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0))]),
        Mc.M.do([
          Mc.M.set(dst, Mc.M.c(rat)),
          Cg.Cg.build_apps_regs(args, rs, dst),
          Mc.M.set(Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx)), Mc.M.g(dst)),
          Mc.M.set(Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Mc.M.c(2)),
          Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0))])],
        Mc.M.set(Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)), Mc.M.c(0)))]),
    st,
    st2 => SS.TailPost(x, meta, nregs, se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), se.ctx.qmask(ctx),
      False{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2))

def se.dc.or_elim(a: Bool, b: Bool, -G: Type, +h: {Bool.or(a, b) == True{} : Bool},
  fa: @+ha: {a == True{} : Bool} -> G, fb: @+hb: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      fa({==})
    case False{}:
      fb(h)

def se.dc.v_same_refl(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.same(m, m, c) == True{} : Bool}:
  +e0 = se.u32_eq_refl(Hp.Fd(0n, m, c))
  +e2 = se.u32_eq_refl(Hp.Fd(2n, m, c))
  +e3 = se.u32_eq_refl(Hp.Fd(3n, m, c))
  +h2 = K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)), e0, e2)
  K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)), h2, e3)

def se.dc.v_same_fd0(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}:
  +h2 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h)
  se.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c),
    K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), h2))

def se.dc.v_same_fd2(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32}:
  +h2 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h)
  se.u32_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), h2))

def se.dc.v_same_fd3(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}:
  se.u32_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h))

def se.dc.v_same_trans(+m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells, +c: U32,
  +h1: {Hp.V.same(m1, m2, c) == True{} : Bool}, +h2: {Hp.V.same(m2, m3, c) == True{} : Bool}) ->
  {Hp.V.same(m1, m3, c) == True{} : Bool}:
  +e0 = Equal.trans(U32, Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), se.dc.v_same_fd0(m2, m3, c, h2), se.dc.v_same_fd0(m1, m2, c, h1))
  +e2 = Equal.trans(U32, Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c), se.dc.v_same_fd2(m2, m3, c, h2), se.dc.v_same_fd2(m1, m2, c, h1))
  +e3 = Equal.trans(U32, Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c), se.dc.v_same_fd3(m2, m3, c, h2), se.dc.v_same_fd3(m1, m2, c, h1))
  +q0 = Equal.trans(Bool, U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(0n, m1, c), Hp.Fd(0n, m1, c)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(0n, m1, c)), Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c), e0), se.u32_eq_refl(Hp.Fd(0n, m1, c)))
  +q2 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)), U32.is_eq(Hp.Fd(2n, m1, c), Hp.Fd(2n, m1, c)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(2n, m1, c)), Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c), e2), se.u32_eq_refl(Hp.Fd(2n, m1, c)))
  +q3 = Equal.trans(Bool, U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)), U32.is_eq(Hp.Fd(3n, m1, c), Hp.Fd(3n, m1, c)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(3n, m1, c)), Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c), e3), se.u32_eq_refl(Hp.Fd(3n, m1, c)))
  +c2 = K.bool.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)), q0, q2)
  K.bool.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
    U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)), c2, q3)
def se.dc.img_agree_go_refl(n: Nat, +c: U32, +m: Cr.Cir.Cells) ->
  {I.ImgOK.agree.go(n, c, m, m) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      K.bool.and_i(Hp.V.same(m, m, c), I.ImgOK.agree.go(j, U32.inc(c), m, m),
        se.dc.v_same_refl(m, c), se.dc.img_agree_go_refl(j, U32.inc(c), m))

def se.dc.img_agree_tbl_refl(n: Nat, +c: U32, +m: Cr.Cir.Cells) ->
  {I.ImgOK.agree.tbl(n, c, m, m) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      +e1 = se.u32_eq_refl(Hp.Fd(1n, m, c))
      +e2 = se.u32_eq_refl(Hp.Fd(2n, m, c))
      +e3 = se.u32_eq_refl(Hp.Fd(3n, m, c))
      +h2 = K.bool.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)), e1, e2)
      +h3 = K.bool.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
        U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)), h2, e3)
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)) &&
        U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m, m),
        h3, se.dc.img_agree_tbl_refl(j, U32.inc(c), m))

def se.op.img_agree_refl(x, m):
  +g1 = I.ImgOK.agree.go(282n, 1, m, m)
  +gt = I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m)
  +g2 = I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m)
  I.ImgOK.agree.fold(x, m, m, K.bool.or_r(U32.is_lt(Hp.Cx.im(x), 307), g1 && gt && g2,
    K.bool.and_i(g1 && gt, g2,
      K.bool.and_i(g1, gt, se.dc.img_agree_go_refl(282n, 1, m), se.dc.img_agree_tbl_refl(25n, Mc.I.table(), m)),
      se.dc.img_agree_go_refl(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m))))

def se.dc.img_agree_go_trans(n: Nat, +c: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h1: {I.ImgOK.agree.go(n, c, m1, m2) == True{} : Bool},
  +h2: {I.ImgOK.agree.go(n, c, m2, m3) == True{} : Bool}) ->
  {I.ImgOK.agree.go(n, c, m1, m3) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      K.bool.and_i(Hp.V.same(m1, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m3),
        se.dc.v_same_trans(m1, m2, m3, c,
          K.bool.and_l(Hp.V.same(m1, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m2), h1),
          K.bool.and_l(Hp.V.same(m2, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m2, m3), h2)),
        se.dc.img_agree_go_trans(j, U32.inc(c), m1, m2, m3,
          K.bool.and_r(Hp.V.same(m1, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m2), h1),
          K.bool.and_r(Hp.V.same(m2, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m2, m3), h2)))

def se.dc.img_agree_tbl_trans(n: Nat, +c: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h1: {I.ImgOK.agree.tbl(n, c, m1, m2) == True{} : Bool},
  +h2: {I.ImgOK.agree.tbl(n, c, m2, m3) == True{} : Bool}) ->
  {I.ImgOK.agree.tbl(n, c, m1, m3) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      +a1 = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)) &&
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m1, m2), h1)
      +r1 = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)) &&
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m1, m2), h1)
      +a2 = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)) &&
        U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m2, m3), h2)
      +r2 = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)) &&
        U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m2, m3), h2)
      +a1_12 = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), a1)
      +a2_12 = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
        U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), a2)
      +e1 = Equal.trans(U32, Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c),
        se.u32_eq_ok(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c), K.bool.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)), a2_12)),
        se.u32_eq_ok(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c), K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), a1_12)))
      +e2 = Equal.trans(U32, Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c),
        se.u32_eq_ok(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c), K.bool.and_r(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)), a2_12)),
        se.u32_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c), K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), a1_12)))
      +e3 = Equal.trans(U32, Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c),
        se.u32_eq_ok(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c), K.bool.and_r(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
          U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), a2)),
        se.u32_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c), K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
          U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), a1)))
      +q1 = Equal.trans(Bool, U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(1n, m1, c), Hp.Fd(1n, m1, c)), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(1n, m1, c)), Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c), e1), se.u32_eq_refl(Hp.Fd(1n, m1, c)))
      +q2 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)), U32.is_eq(Hp.Fd(2n, m1, c), Hp.Fd(2n, m1, c)), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(2n, m1, c)), Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c), e2), se.u32_eq_refl(Hp.Fd(2n, m1, c)))
      +q3 = Equal.trans(Bool, U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)), U32.is_eq(Hp.Fd(3n, m1, c), Hp.Fd(3n, m1, c)), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(3n, m1, c)), Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c), e3), se.u32_eq_refl(Hp.Fd(3n, m1, c)))
      +c2 = K.bool.and_i(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)), q1, q2)
      +c3 = K.bool.and_i(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
        U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)), c2, q3)
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)) &&
        U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)), I.ImgOK.agree.tbl(j, U32.inc(c), m1, m3),
        c3, se.dc.img_agree_tbl_trans(j, U32.inc(c), m1, m2, m3, r1, r2))

def se.op.img_agree_trans(x, m1, m2, m3, h1, h2):
  +n2 = Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)
  +p12 = I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2) && I.ImgOK.agree.go(n2, Mc.I.book(), m1, m2)
  +p23 = I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3) && I.ImgOK.agree.go(n2, Mc.I.book(), m2, m3)
  +p13 = I.ImgOK.agree.go(282n, 1, m1, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3) && I.ImgOK.agree.go(n2, Mc.I.book(), m1, m3)
  se.dc.or_elim(U32.is_lt(Hp.Cx.im(x), 307), p12, {I.ImgOK.agree(x, m1, m3) == True{} : Bool}, I.ImgOK.agree.unf(x, m1, m2, h1),
    hlt => I.ImgOK.agree.fold(x, m1, m3, K.bool.or_l(U32.is_lt(Hp.Cx.im(x), 307), p13, hlt)),
    ha1 => se.dc.or_elim(U32.is_lt(Hp.Cx.im(x), 307), p23, {I.ImgOK.agree(x, m1, m3) == True{} : Bool}, I.ImgOK.agree.unf(x, m2, m3, h2),
      hlt => I.ImgOK.agree.fold(x, m1, m3, K.bool.or_l(U32.is_lt(Hp.Cx.im(x), 307), p13, hlt)),
      ha2 => (
        +ha1_12 = K.bool.and_l(I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2), I.ImgOK.agree.go(n2, Mc.I.book(), m1, m2), ha1)
        +ha2_12 = K.bool.and_l(I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3), I.ImgOK.agree.go(n2, Mc.I.book(), m2, m3), ha2)
        I.ImgOK.agree.fold(x, m1, m3, K.bool.or_r(U32.is_lt(Hp.Cx.im(x), 307), p13,
          K.bool.and_i(I.ImgOK.agree.go(282n, 1, m1, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3), I.ImgOK.agree.go(n2, Mc.I.book(), m1, m3),
            K.bool.and_i(I.ImgOK.agree.go(282n, 1, m1, m3), I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3),
              se.dc.img_agree_go_trans(282n, 1, m1, m2, m3,
                K.bool.and_l(I.ImgOK.agree.go(282n, 1, m1, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2), ha1_12),
                K.bool.and_l(I.ImgOK.agree.go(282n, 1, m2, m3), I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3), ha2_12)),
              se.dc.img_agree_tbl_trans(25n, Mc.I.table(), m1, m2, m3,
                K.bool.and_r(I.ImgOK.agree.go(282n, 1, m1, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2), ha1_12),
                K.bool.and_r(I.ImgOK.agree.go(282n, 1, m2, m3), I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3), ha2_12))),
            se.dc.img_agree_go_trans(n2, Mc.I.book(), m1, m2, m3,
              K.bool.and_r(I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2), I.ImgOK.agree.go(n2, Mc.I.book(), m1, m2), ha1),
              K.bool.and_r(I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3), I.ImgOK.agree.go(n2, Mc.I.book(), m2, m3), ha2))))))))

def se.le_max_r(+a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n _:
      se.nat_le_refl(b)
    case 1n+p 0n:
      se.nat_le_zero(1n+p)
    case 1n+p 1n+q:
      se.le_max_r(p, q)

def se.max_le(a: Nat, b: Nat, c: Nat, +ha: {Nat.is_le(a, c) == True{} : Bool}, +hb: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(Nat.max(a, b), c) == True{} : Bool}:
  match a b:
    case 0n _:
      hb
    case 1n+p 0n:
      ha
    case 1n+p 1n+q:
      match c:
        case 0n:
          K.bool.ff({Nat.is_le(1n+Nat.max(p, q), 0n) == True{} : Bool}, ha)
        case 1n+r:
          se.max_le(p, q, r, ha, hb)

def se.hw_trans(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +s3: Cr.Cir.State, +fi: U32, +n: Nat,
  +h1: {R.Hw(s1, s2, fi, n) == True{} : Bool}, +h2: {R.Hw(s2, s3, fi, n) == True{} : Bool}) ->
  {R.Hw(s1, s3, fi, n) == True{} : Bool}:
  +f = Nat.add(U32.to_nat(fi), n)
  +a1 = U32.to_nat(Lg.St.next(s1))
  +a2 = U32.to_nat(Lg.St.next(s2))
  +a3 = U32.to_nat(Lg.St.next(s3))
  se.nat_le_trans(a3, Nat.max(a2, f), Nat.max(a1, f), h2, se.max_le(a2, f, Nat.max(a1, f), h1, se.le_max_r(a1, f)))

def se.op.mem_ok_trans(x, s1, s2, s3, L2, L3, bd, h12, h23):
  match bd:
    case SS.Bound.any{}:
      se.nat_le_trans(R.Stat(s3), R.Stat(s2), R.Stat(s1), h23, h12)
    case SS.Bound.fin{_, _, +cap}:
      +p12 = K.bool.and_l(Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(s1, s2, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(s2), R.Stat(s1)), h12)
      +st12 = K.bool.and_r(Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(s1, s2, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(s2), R.Stat(s1)), h12)
      +hw12 = K.bool.and_r(Nat.is_le(List.length(&2, U32, L2), cap), R.Hw(s1, s2, Hp.Cx.fi(x), cap), p12)
      +p23 = K.bool.and_l(Nat.is_le(List.length(&2, U32, L3), cap) && R.Hw(s2, s3, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(s3), R.Stat(s2)), h23)
      +st23 = K.bool.and_r(Nat.is_le(List.length(&2, U32, L3), cap) && R.Hw(s2, s3, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(s3), R.Stat(s2)), h23)
      +len3 = K.bool.and_l(Nat.is_le(List.length(&2, U32, L3), cap), R.Hw(s2, s3, Hp.Cx.fi(x), cap), p23)
      +hw23 = K.bool.and_r(Nat.is_le(List.length(&2, U32, L3), cap), R.Hw(s2, s3, Hp.Cx.fi(x), cap), p23)
      K.bool.and_i(Nat.is_le(List.length(&2, U32, L3), cap) && R.Hw(s1, s3, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(s3), R.Stat(s1)),
        K.bool.and_i(Nat.is_le(List.length(&2, U32, L3), cap), R.Hw(s1, s3, Hp.Cx.fi(x), cap),
          len3, se.hw_trans(s1, s2, s3, Hp.Cx.fi(x), cap, hw12, hw23)),
        se.nat_le_trans(R.Stat(s3), R.Stat(s2), R.Stat(s1), st23, st12))

def se.le_max_l(+a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n _:
      se.nat_le_zero(Nat.max(0n, b))
    case 1n+p 0n:
      se.nat_le_refl(1n+p)
    case 1n+p 1n+q:
      se.le_max_l(p, q)

# a MemOk from st to st1 gives the MemOk of st1 to itself, with the same L1
def se.mem_ok_self(+x: Hp.Cx, +st: Cr.Cir.State, +st1: Cr.Cir.State, +L1: List<&2, U32>, bd: SS.Bound,
  +h: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool}) -> {SS.MemOk(x, st1, st1, L1, bd) == True{} : Bool}:
  match bd:
    case SS.Bound.any{}:
      se.nat_le_refl(R.Stat(st1))
    case SS.Bound.fin{_, _, +cap}:
      +p = K.bool.and_l(Nat.is_le(List.length(&2, U32, L1), cap) && R.Hw(st, st1, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(st1), R.Stat(st)), h)
      +hl = K.bool.and_l(Nat.is_le(List.length(&2, U32, L1), cap), R.Hw(st, st1, Hp.Cx.fi(x), cap), p)
      K.bool.and_i(Nat.is_le(List.length(&2, U32, L1), cap) && R.Hw(st1, st1, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(st1), R.Stat(st1)),
        K.bool.and_i(Nat.is_le(List.length(&2, U32, L1), cap), R.Hw(st1, st1, Hp.Cx.fi(x), cap), hl,
          se.le_max_l(U32.to_nat(Lg.St.next(st1)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), cap))),
        se.nat_le_refl(R.Stat(st1)))

def se.list_app_assoc(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) ->
  {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z},
        List.append(&2, A, List.append(&2, A, rest, ys), zs),
        List.append(&2, A, rest, List.append(&2, A, ys, zs)),
        se.list_app_assoc(A, rest, ys, zs))

# CgH: swapping two adjacent roots
# --------------------------------

def se.cov_go.rts_swap(cs: List<&2, U32>, +m: Cr.Cir.Cells, +st: Cr.Cir.State, +pre: List<&2, Hp.Rt>, +a: Hp.Rt, +b: Hp.Rt,
  +rs: List<&2, Hp.Rt>, +tl: List<&2, U32>,
  +hg: {Hp.Cov.go(cs, m, List.append(&2, U32, Hp.Rts.cells(List.append(&2, Hp.Rt, pre, Con{a, Con{b, rs}}), st), tl)) == True{} : Bool}) ->
  {Hp.Cov.go(cs, m, List.append(&2, U32, Hp.Rts.cells(List.append(&2, Hp.Rt, pre, Con{b, Con{a, rs}}), st), tl)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +rs1 = List.append(&2, Hp.Rt, pre, Con{a, Con{b, rs}})
      +rs2 = List.append(&2, Hp.Rt, pre, Con{b, Con{a, rs}})
      +h1 = List.append(&2, U32, Hp.Rts.cells(rs1, st), tl)
      +h2 = List.append(&2, U32, Hp.Rts.cells(rs2, st), tl)
      +h123 = K.bool.and_l(
        Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(h1, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, h1), hg)
      +hr = K.bool.and_r(
        Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(h1, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, h1), hg)
      K.bool.and_i(
        Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(h2, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, h2),
        HpC.cnt.cov_go.step(m, h1, h2, c, h123, +hm =>
          +e1 = HpC.cnt.mem.append(Hp.Rts.cells(rs1, st), tl, c)
          +e2 = HpC.cnt.mem.append(Hp.Rts.cells(rs2, st), tl, c)
          +hm1 = {(%e1 : {_ == True{} : Bool}; hm) : {Bool.or(K.Mem(Hp.Rts.cells(rs1, st), c), K.Mem(tl, c)) == True{} : Bool}}
          +hm2 = {(%Equal.sym(Bool, K.Mem(Hp.Rts.cells(rs2, st), c), K.Mem(Hp.Rts.cells(rs1, st), c),
            HpC.cnt.rts_cells.mem_swap(pre, a, b, rs, st, c)) : {Bool.or(_, K.Mem(tl, c)) == True{} : Bool}; hm1) :
            {Bool.or(K.Mem(Hp.Rts.cells(rs2, st), c), K.Mem(tl, c)) == True{} : Bool}}
          (%Equal.sym(Bool, K.Mem(h2, c), Bool.or(K.Mem(Hp.Rts.cells(rs2, st), c), K.Mem(tl, c)), e2) : {_ == True{} : Bool}; hm2)),
        se.cov_go.rts_swap(rest, m, st, pre, a, b, rs, tl, hr))

def se.ss_rts_swap(pre: List<&2, Hp.Rt>, +a: Hp.Rt, +b: Hp.Rt, +rs: List<&2, Hp.Rt>,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State) ->
  {SS.Rts(List.append(&2, Hp.Rt, pre, Con{b, Con{a, rs}}), x, meta, st) ==
    SS.Rts(List.append(&2, Hp.Rt, pre, Con{a, Con{b, rs}}), x, meta, st) : Bool}:
  match pre:
    case Nil{}:
      match a b:
        case Hp.Rt{+ca, +da, +ta} Hp.Rt{+cb, +db, +tb}:
          HpC.cnt.bool.and_swap3(
            (Hp.V.own(x, st, cb) || Hp.V.img(x, Lg.St.cells(st), cb)) &&
              Cr.Cir.is_cell(cb, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && SS.V.held.at(x, meta, st, cb, db, tb),
            (Hp.V.own(x, st, ca) || Hp.V.img(x, Lg.St.cells(st), ca)) &&
              Cr.Cir.is_cell(ca, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && SS.V.held.at(x, meta, st, ca, da, ta),
            SS.Rts(rs, x, meta, st))
    case Con{Hp.Rt{+c, +d, +t}, rest}:
      Equal.cong(Bool, Bool,
        z => (Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) &&
          Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && SS.V.held.at(x, meta, st, c, d, t) && z,
        SS.Rts(List.append(&2, Hp.Rt, rest, Con{b, Con{a, rs}}), x, meta, st),
        SS.Rts(List.append(&2, Hp.Rt, rest, Con{a, Con{b, rs}}), x, meta, st),
        se.ss_rts_swap(rest, a, b, rs, x, meta, st))

def se.cgh_rts_swap(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +pre: List<&2, Hp.Rt>, +a: Hp.Rt, +b: Hp.Rt, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, pre, Con{a, Con{b, rs}}), sp, fs, chs) == True{} : Bool}) ->
  {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, pre, Con{b, Con{a, rs}}), sp, fs, chs) == True{} : Bool}:
  +rs1 = List.append(&2, Hp.Rt, pre, Con{a, Con{b, rs}})
  +rs2 = List.append(&2, Hp.Rt, pre, Con{b, Con{a, rs}})
  +m = Lg.St.cells(st)
  +p1 = SS.Room(x, meta, nregs, st, L)
  +p2 = Hp.Cnt(m, L, rs1)
  +p3 = Hp.Clo(x, st, L)
  +p4 = SS.Rts(rs1, x, meta, st)
  +p5 = SS.Frs(fs, x, meta, st, sp)
  +p6 = SS.Chs(chs, x, meta, st)
  +p7 = SS.Cov(x, st, L, rs1, sp, fs, chs)
  +q2 = Hp.Cnt(m, L, rs2)
  +q4 = SS.Rts(rs2, x, meta, st)
  +q7 = SS.Cov(x, st, L, rs2, sp, fs, chs)
  +h6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h)
  +g7 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, h)
  +h5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
  +g6 = K.bool.and_r(p1 && p2 && p3 && p4 && p5, p6, h6)
  +h4 = K.bool.and_l(p1 && p2 && p3 && p4, p5, h5)
  +g5 = K.bool.and_r(p1 && p2 && p3 && p4, p5, h5)
  +h3 = K.bool.and_l(p1 && p2 && p3, p4, h4)
  +g4 = K.bool.and_r(p1 && p2 && p3, p4, h4)
  +h2 = K.bool.and_l(p1 && p2, p3, h3)
  +g3 = K.bool.and_r(p1 && p2, p3, h3)
  +g1 = K.bool.and_l(p1, p2, h2)
  +g2 = K.bool.and_r(p1, p2, h2)
  +k2 : {q2 == True{} : Bool} =
    (%Equal.sym(Bool, q2, p2, HpC.cnt.cnt_go.rts_swap(L, m, L, pre, a, b, rs)) : {_ == True{} : Bool}; g2)
  +k4 : {q4 == True{} : Bool} =
    (%Equal.sym(Bool, q4, p4, se.ss_rts_swap(pre, a, b, rs, x, meta, st)) : {_ == True{} : Bool}; g4)
  +tl = List.append(&2, U32, Hp.Frs.cells(fs, st, sp), Hp.Chs.cells(chs, st))
  +c1 = Hp.Cov.go(L, m, SS.V.held(st, rs1, sp, fs, chs))
  +i1 = Hp.V.all.in(SS.V.held(st, rs1, sp, fs, chs), x, st, L)
  +c2 = Hp.Cov.go(L, m, SS.V.held(st, rs2, sp, fs, chs))
  +i2 = Hp.V.all.in(SS.V.held(st, rs2, sp, fs, chs), x, st, L)
  +ss = Nat.is_le(Hp.V.stat(L, m), 6144n)
  +g7a = K.bool.and_l(c1 && i1, ss, g7)
  +g7s = K.bool.and_r(c1 && i1, ss, g7)
  +g7c = K.bool.and_l(c1, i1, g7a)
  +g7i = K.bool.and_r(c1, i1, g7a)
  +k7c = se.cov_go.rts_swap(L, m, st, pre, a, b, rs, tl, g7c)
  +e1 = HpC.cnt.all_in.append(Hp.Rts.cells(rs1, st), tl, x, st, L)
  +e2 = HpC.cnt.all_in.append(Hp.Rts.cells(rs2, st), tl, x, st, L)
  +in1 = {(%e1 : {_ == True{} : Bool}; g7i) :
    {Bool.and(Hp.V.all.in(Hp.Rts.cells(rs1, st), x, st, L), Hp.V.all.in(tl, x, st, L)) == True{} : Bool}}
  +in2 = {(%Equal.sym(Bool, Hp.V.all.in(Hp.Rts.cells(rs2, st), x, st, L), Hp.V.all.in(Hp.Rts.cells(rs1, st), x, st, L),
    HpC.cnt.rts_cells.all_in_swap(pre, a, b, rs, x, st, L)) :
    {Bool.and(_, Hp.V.all.in(tl, x, st, L)) == True{} : Bool}; in1) :
    {Bool.and(Hp.V.all.in(Hp.Rts.cells(rs2, st), x, st, L), Hp.V.all.in(tl, x, st, L)) == True{} : Bool}}
  +k7i : {i2 == True{} : Bool} =
    (%Equal.sym(Bool, i2, Bool.and(Hp.V.all.in(Hp.Rts.cells(rs2, st), x, st, L), Hp.V.all.in(tl, x, st, L)), e2) : {_ == True{} : Bool}; in2)
  +k7 = K.bool.and_i(c2 && i2, ss, K.bool.and_i(c2, i2, k7c, k7i), g7s)
  +r2 = K.bool.and_i(p1, q2, g1, k2)
  +r3 = K.bool.and_i(p1 && q2, p3, r2, g3)
  +r4 = K.bool.and_i(p1 && q2 && p3, q4, r3, k4)
  +r5 = K.bool.and_i(p1 && q2 && p3 && q4, p5, r4, g5)
  +r6 = K.bool.and_i(p1 && q2 && p3 && q4 && p5, p6, r5, g6)
  K.bool.and_i(p1 && q2 && p3 && q4 && p5 && p6, q7, r6, k7)

# the root a, after the roots xs, moves to the front of them
def se.cgh_pull_mid(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  xs: List<&2, Hp.Rt>, +pre: List<&2, Hp.Rt>, +a: Hp.Rt, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, pre, List.append(&2, Hp.Rt, xs, Con{a, rs})), sp, fs, chs) == True{} : Bool}) ->
  {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, pre, Con{a, List.append(&2, Hp.Rt, xs, rs)}), sp, fs, chs) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+b, +xr}:
      +e1 = se.list_app_assoc(Hp.Rt, pre, [b], List.append(&2, Hp.Rt, xr, Con{a, rs}))
      +h1 : {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, pre, [b]), List.append(&2, Hp.Rt, xr, Con{a, rs})), sp, fs, chs) == True{} : Bool} =
        (%Equal.sym(List<&2, Hp.Rt>, List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, pre, [b]), List.append(&2, Hp.Rt, xr, Con{a, rs})),
          List.append(&2, Hp.Rt, pre, Con{b, List.append(&2, Hp.Rt, xr, Con{a, rs})}), e1) :
          {SS.CgH(x, meta, nregs, st, L, _, sp, fs, chs) == True{} : Bool}; h)
      +h2 = se.cgh_pull_mid(x, meta, nregs, st, L, xr, List.append(&2, Hp.Rt, pre, [b]), a, rs, sp, fs, chs, h1)
      +e2 = se.list_app_assoc(Hp.Rt, pre, [b], Con{a, List.append(&2, Hp.Rt, xr, rs)})
      +h3 : {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, pre, Con{b, Con{a, List.append(&2, Hp.Rt, xr, rs)}}), sp, fs, chs) == True{} : Bool} =
        (%e2 : {SS.CgH(x, meta, nregs, st, L, _, sp, fs, chs) == True{} : Bool}; h2)
      se.cgh_rts_swap(x, meta, nregs, st, L, pre, b, a, List.append(&2, Hp.Rt, xr, rs), sp, fs, chs, h3)

# CgH: a static image root, and register writes
# ---------------------------------------------

def se.regs_kept.set(rs: List<&2, U32>, j: Nat, +v: U32, +nr: Nat, +ws: List<&2, Nat>, +i: Nat,
  +h: {K.Has(ws, Nat.add(i, j)) == True{} : Bool}) ->
  {SS.RegsKeptBelow(rs, List.set(&2, U32, rs, j, v), nr, ws, i) == True{} : Bool}:
  match rs j:
    case Nil{} _:
      {==}
    case Con{+a, +rest} 0n:
      +hi : {K.Has(ws, i) == True{} : Bool} = (%N.add_zero(i) : {K.Has(ws, _) == True{} : Bool}; h)
      K.bool.and_i(Nat.is_ge(i, nr) || K.Has(ws, i) || U32.is_eq(a, v), SS.RegsKeptBelow(rest, rest, nr, ws, 1n+i),
        K.bool.or_l(Nat.is_ge(i, nr) || K.Has(ws, i), U32.is_eq(a, v), K.bool.or_r(Nat.is_ge(i, nr), K.Has(ws, i), hi)),
        se.regs_kept.refl(rest, nr, ws, 1n+i))
    case Con{+a, +rest} 1n++p:
      +h1 : {K.Has(ws, 1n+Nat.add(i, p)) == True{} : Bool} = (%N.add_succ_r(i, p) : {K.Has(ws, _) == True{} : Bool}; h)
      K.bool.and_i(Nat.is_ge(i, nr) || K.Has(ws, i) || U32.is_eq(a, a),
        SS.RegsKeptBelow(rest, List.set(&2, U32, rest, p, v), nr, ws, 1n+i),
        K.bool.or_r(Nat.is_ge(i, nr) || K.Has(ws, i), U32.is_eq(a, a), se.u32_eq_refl(a)),
        se.regs_kept.set(rest, p, v, nr, ws, 1n+i, h1))

def se.frame_below.set(st: Cr.Cir.State, +r: Nat, +v: U32, +nr: Nat, +ws: List<&2, Nat>,
  +h: {K.Has(ws, r) == True{} : Bool}) -> {SS.FrameBelow(st, Lg.St.set(st, r, v), nr, ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      K.bool.and_i(SS.RegsKeptBelow(regs, List.set(&2, U32, regs, r, v), nr, ws, 0n), SS.SameFixed(s0, s0),
        se.regs_kept.set(regs, r, v, nr, ws, 0n, h), se.same_fixed.refl(s0))

def se.cov_go.static_rt(cs: List<&2, U32>, +m: Cr.Cir.Cells, +vc: List<&2, U32>, +rc: List<&2, U32>, +tl: List<&2, U32>,
  +hg: {Hp.Cov.go(cs, m, List.append(&2, U32, rc, tl)) == True{} : Bool}) ->
  {Hp.Cov.go(cs, m, List.append(&2, U32, List.append(&2, U32, vc, rc), tl)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, rest}:
      +h1 = List.append(&2, U32, rc, tl)
      +h2 = List.append(&2, U32, List.append(&2, U32, vc, rc), tl)
      +h123 = K.bool.and_l(
        Bool.not(Hp.Fl(m, u, Mc.F.build())) && (Hp.Fl(m, u, Mc.F.static()) || K.Mem(h1, u)) && Hp.V.st.ok(m, u),
        Hp.Cov.go(rest, m, h1), hg)
      +hr = K.bool.and_r(
        Bool.not(Hp.Fl(m, u, Mc.F.build())) && (Hp.Fl(m, u, Mc.F.static()) || K.Mem(h1, u)) && Hp.V.st.ok(m, u),
        Hp.Cov.go(rest, m, h1), hg)
      K.bool.and_i(
        Bool.not(Hp.Fl(m, u, Mc.F.build())) && (Hp.Fl(m, u, Mc.F.static()) || K.Mem(h2, u)) && Hp.V.st.ok(m, u),
        Hp.Cov.go(rest, m, h2),
        HpC.cnt.cov_go.step(m, h1, h2, u, h123, +hm =>
          +hm1 = {(%HpC.cnt.mem.append(rc, tl, u) : {_ == True{} : Bool}; hm) : {Bool.or(K.Mem(rc, u), K.Mem(tl, u)) == True{} : Bool}}
          +hm2 = K.bool.or_r(K.Mem(vc, u), Bool.or(K.Mem(rc, u), K.Mem(tl, u)), hm1)
          +hm3 = {(%Equal.sym(Bool, Bool.or(Bool.or(K.Mem(vc, u), K.Mem(rc, u)), K.Mem(tl, u)),
            Bool.or(K.Mem(vc, u), Bool.or(K.Mem(rc, u), K.Mem(tl, u))), HpC.cnt.bool.or_assoc(K.Mem(vc, u), K.Mem(rc, u), K.Mem(tl, u))) :
            {_ == True{} : Bool}; hm2) : {Bool.or(Bool.or(K.Mem(vc, u), K.Mem(rc, u)), K.Mem(tl, u)) == True{} : Bool}}
          +hm4 = {(%Equal.sym(Bool, K.Mem(List.append(&2, U32, vc, rc), u), Bool.or(K.Mem(vc, u), K.Mem(rc, u)), HpC.cnt.mem.append(vc, rc, u)) :
            {Bool.or(_, K.Mem(tl, u)) == True{} : Bool}; hm3) :
            {Bool.or(K.Mem(List.append(&2, U32, vc, rc), u), K.Mem(tl, u)) == True{} : Bool}}
          (%Equal.sym(Bool, K.Mem(h2, u),
            Bool.or(K.Mem(List.append(&2, U32, vc, rc), u), K.Mem(tl, u)), HpC.cnt.mem.append(List.append(&2, U32, vc, rc), tl, u)) :
            {_ == True{} : Bool}; hm4)),
        se.cov_go.static_rt(rest, m, vc, rc, tl, hr))

def se.fix_im(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State,
  +h: {SS.Fix(x, meta, nregs, st) == True{} : Bool}) -> {Hp.Cx.im(x) == Lg.St.image(st) : U32}:
  +f1 = SS.ImgOK(x, meta, Lg.St.cells(st))
  +f2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +f3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +f4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +f5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +f6 = U32.is_le(Lg.St.next(st), 268435456)
  +f7 = Nat.is_le(nregs, Lg.St.nregs(st))
  +f8 = U32.is_zero(Lg.St.outn(st))
  +f9 = Hp.V.no_out(Lg.St.out(st))
  +f10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +g9 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, h)
  +g8 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9, g9)
  +g7 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8, g8)
  +g6 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6, f7, g7)
  +g5 = K.bool.and_l(f1 && f2 && f3 && f4 && f5, f6, g6)
  +g4 = K.bool.and_l(f1 && f2 && f3 && f4, f5, g5)
  +g3 = K.bool.and_l(f1 && f2 && f3, f4, g4)
  +g2 = K.bool.and_l(f1 && f2, f3, g3)
  se.u32_eq_ok(Hp.Cx.im(x), Lg.St.image(st), K.bool.and_r(f1, f2, g2))

# a root on an image cell joins the roots
def se.cgh_static_root(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, chs) == True{} : Bool},
  +hc: {Hp.V.img(x, Lg.St.cells(st), c) && SS.V.held.at(x, meta, st, c, d, t) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c, d, t}, rs}, sp, fs, chs) == True{} : Bool}:
  +rs2 = {Con{Hp.Rt{c, d, t}, rs} : List<&2, Hp.Rt>}
  +m = Lg.St.cells(st)
  +p1 = SS.Room(x, meta, nregs, st, L)
  +p2 = Hp.Cnt(m, L, rs)
  +p3 = Hp.Clo(x, st, L)
  +p4 = SS.Rts(rs, x, meta, st)
  +p5 = SS.Frs(fs, x, meta, st, sp)
  +p6 = SS.Chs(chs, x, meta, st)
  +p7 = SS.Cov(x, st, L, rs, sp, fs, chs)
  +q2 = Hp.Cnt(m, L, rs2)
  +q4 = SS.Rts(rs2, x, meta, st)
  +q7 = SS.Cov(x, st, L, rs2, sp, fs, chs)
  +h6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h)
  +g7 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, h)
  +h5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
  +g6 = K.bool.and_r(p1 && p2 && p3 && p4 && p5, p6, h6)
  +h4 = K.bool.and_l(p1 && p2 && p3 && p4, p5, h5)
  +g5 = K.bool.and_r(p1 && p2 && p3 && p4, p5, h5)
  +h3 = K.bool.and_l(p1 && p2 && p3, p4, h4)
  +g4 = K.bool.and_r(p1 && p2 && p3, p4, h4)
  +h2 = K.bool.and_l(p1 && p2, p3, h3)
  +g3 = K.bool.and_r(p1 && p2, p3, h3)
  +g1 = K.bool.and_l(p1, p2, h2)
  +g2 = K.bool.and_r(p1, p2, h2)
  +vc = Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c)
  +himg = K.bool.and_l(Hp.V.img(x, m, c) && SS.V.held.at(x, meta, st, c, d, t), Hp.V.all.in(vc, x, st, L), hc)
  +hvc = K.bool.and_r(Hp.V.img(x, m, c) && SS.V.held.at(x, meta, st, c, d, t), Hp.V.all.in(vc, x, st, L), hc)
  +hi = K.bool.and_l(Hp.V.img(x, m, c), SS.V.held.at(x, meta, st, c, d, t), himg)
  +hheld = K.bool.and_r(Hp.V.img(x, m, c), SS.V.held.at(x, meta, st, c, d, t), himg)
  +hst = K.bool.and_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), hi)
  +hi12 = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), hi)
  +hroom = K.bool.and_r(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), g1)
  +eim = se.fix_im(x, meta, nregs, st, hroom)
  +hcl : {Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)) == True{} : Bool} =
    (%eim : {Bool.not(U32.is_zero(c)) && U32.is_le(c, _) == True{} : Bool}; hi12)
  +hcell = K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
    U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)), hcl)
  +k2 : {q2 == True{} : Bool} = HpC.cnt.cnt_go.static_rt(L, m, L, rs, c, d, t, hst, g2)
  +k4 : {q4 == True{} : Bool} =
    K.bool.and_i((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) &&
      Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && SS.V.held.at(x, meta, st, c, d, t),
      p4,
      K.bool.and_i((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        SS.V.held.at(x, meta, st, c, d, t),
        K.bool.and_i(Hp.V.own(x, st, c) || Hp.V.img(x, m, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
          K.bool.or_r(Hp.V.own(x, st, c), Hp.V.img(x, m, c), hi), hcell),
        hheld),
      g4)
  +rc = Hp.Rts.cells(rs, st)
  +tl = List.append(&2, U32, Hp.Frs.cells(fs, st, sp), Hp.Chs.cells(chs, st))
  +c1 = Hp.Cov.go(L, m, List.append(&2, U32, rc, tl))
  +i1 = Hp.V.all.in(List.append(&2, U32, rc, tl), x, st, L)
  +c2 = Hp.Cov.go(L, m, List.append(&2, U32, List.append(&2, U32, vc, rc), tl))
  +i2 = Hp.V.all.in(List.append(&2, U32, List.append(&2, U32, vc, rc), tl), x, st, L)
  +ss = Nat.is_le(Hp.V.stat(L, m), 6144n)
  +g7a = K.bool.and_l(c1 && i1, ss, g7)
  +g7s = K.bool.and_r(c1 && i1, ss, g7)
  +g7c = K.bool.and_l(c1, i1, g7a)
  +g7i = K.bool.and_r(c1, i1, g7a)
  +k7c = se.cov_go.static_rt(L, m, vc, rc, tl, g7c)
  +in1 = {(%HpC.cnt.all_in.append(rc, tl, x, st, L) : {_ == True{} : Bool}; g7i) :
    {Bool.and(Hp.V.all.in(rc, x, st, L), Hp.V.all.in(tl, x, st, L)) == True{} : Bool}}
  +hrc = K.bool.and_l(Hp.V.all.in(rc, x, st, L), Hp.V.all.in(tl, x, st, L), in1)
  +htl = K.bool.and_r(Hp.V.all.in(rc, x, st, L), Hp.V.all.in(tl, x, st, L), in1)
  +in2 : {Hp.V.all.in(List.append(&2, U32, vc, rc), x, st, L) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, vc, rc), x, st, L),
      Bool.and(Hp.V.all.in(vc, x, st, L), Hp.V.all.in(rc, x, st, L)), HpC.cnt.all_in.append(vc, rc, x, st, L)) : {_ == True{} : Bool};
     K.bool.and_i(Hp.V.all.in(vc, x, st, L), Hp.V.all.in(rc, x, st, L), hvc, hrc))
  +k7i : {i2 == True{} : Bool} =
    (%Equal.sym(Bool, i2, Bool.and(Hp.V.all.in(List.append(&2, U32, vc, rc), x, st, L), Hp.V.all.in(tl, x, st, L)),
      HpC.cnt.all_in.append(List.append(&2, U32, vc, rc), tl, x, st, L)) : {_ == True{} : Bool};
     K.bool.and_i(Hp.V.all.in(List.append(&2, U32, vc, rc), x, st, L), Hp.V.all.in(tl, x, st, L), in2, htl))
  +k7 = K.bool.and_i(c2 && i2, ss, K.bool.and_i(c2, i2, k7c, k7i), g7s)
  +r2 = K.bool.and_i(p1, q2, g1, k2)
  +r3 = K.bool.and_i(p1 && q2, p3, r2, g3)
  +r4 = K.bool.and_i(p1 && q2 && p3, q4, r3, k4)
  +r5 = K.bool.and_i(p1 && q2 && p3 && q4, p5, r4, g5)
  +r6 = K.bool.and_i(p1 && q2 && p3 && q4 && p5, p6, r5, g6)
  K.bool.and_i(p1 && q2 && p3 && q4 && p5 && p6, q7, r6, k7)

def se.nat_lt_add7(a: Nat) -> {Nat.is_lt(a, 7n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      se.nat_lt_add7(p)

def se.subset_below.has(ws: List<&2, Nat>, +nr: Nat, +ws3: List<&2, Nat>, +r: Nat,
  +hs: {se.subset_below(ws, nr, ws3) == True{} : Bool},
  +hh: {K.Has(ws, r) == True{} : Bool}) -> {Nat.is_ge(r, nr) || K.Has(ws3, r) == True{} : Bool}:
  match ws:
    case Nil{}:
      K.bool.ff({Nat.is_ge(r, nr) || K.Has(ws3, r) == True{} : Bool}, hh)
    case Con{+x, +rest}:
      +h1 = K.bool.and_l(Nat.is_ge(x, nr) || K.Has(ws3, x), se.subset_below(rest, nr, ws3), hs)
      +h2 = K.bool.and_r(Nat.is_ge(x, nr) || K.Has(ws3, x), se.subset_below(rest, nr, ws3), hs)
      K.bool.case(Nat.is_eq(x, r), {Nat.is_ge(r, nr) || K.Has(ws3, r) == True{} : Bool},
        +eq => (%K.nat.is_eq_ok(x, r, eq) : {Nat.is_ge(_, nr) || K.Has(ws3, _) == True{} : Bool}; h1),
        +ne => se.subset_below.has(rest, nr, ws3, r, h2, (%ne : {Bool.or(_, K.Has(rest, r)) == True{} : Bool}; hh)))

def se.regs_kept.head(+i: Nat, +nr1: Nat, +nr2: Nat, +ws1: List<&2, Nat>, +ws2: List<&2, Nat>, +ws3: List<&2, Nat>,
  +x: U32, +y: U32, +z: U32,
  +hnr: {Nat.is_le(nr1, nr2) == True{} : Bool},
  +hs1: {se.subset_below(ws1, nr1, ws3) == True{} : Bool},
  +hs2: {se.subset_below(ws2, nr1, ws3) == True{} : Bool},
  +h1a: {Nat.is_ge(i, nr1) || K.Has(ws1, i) || U32.is_eq(x, y) == True{} : Bool},
  +h2a: {Nat.is_ge(i, nr2) || K.Has(ws2, i) || U32.is_eq(y, z) == True{} : Bool}) ->
  {Nat.is_ge(i, nr1) || K.Has(ws3, i) || U32.is_eq(x, z) == True{} : Bool}:
  K.bool.case(Nat.is_ge(i, nr1), {Nat.is_ge(i, nr1) || K.Has(ws3, i) || U32.is_eq(x, z) == True{} : Bool},
    +hg => K.bool.or_l(Nat.is_ge(i, nr1) || K.Has(ws3, i), U32.is_eq(x, z), K.bool.or_l(Nat.is_ge(i, nr1), K.Has(ws3, i), hg)),
    +hng =>
      K.bool.case(K.Has(ws1, i), {Nat.is_ge(i, nr1) || K.Has(ws3, i) || U32.is_eq(x, z) == True{} : Bool},
        +hw1 => K.bool.or_l(Nat.is_ge(i, nr1) || K.Has(ws3, i), U32.is_eq(x, z), se.subset_below.has(ws1, nr1, ws3, i, hs1, hw1)),
        +hnw1 =>
          +exy : {U32.is_eq(x, y) == True{} : Bool} =
            (%hnw1 : {Bool.or(Bool.or(False{}, _), U32.is_eq(x, y)) == True{} : Bool};
             %hng : {Bool.or(Bool.or(_, K.Has(ws1, i)), U32.is_eq(x, y)) == True{} : Bool}; h1a)
          K.bool.case(Nat.is_ge(i, nr2), {Nat.is_ge(i, nr1) || K.Has(ws3, i) || U32.is_eq(x, z) == True{} : Bool},
            +hg2 =>
              +le2 : {Nat.is_le(nr2, i) == True{} : Bool} =
                Equal.trans(Bool, Nat.is_le(nr2, i), Nat.is_ge(i, nr2), True{},
                  Equal.sym(Bool, Nat.is_ge(i, nr2), Nat.is_le(nr2, i), se.nat_ge_is_le(i, nr2)), hg2)
              +g1 : {Nat.is_ge(i, nr1) == True{} : Bool} =
                Equal.trans(Bool, Nat.is_ge(i, nr1), Nat.is_le(nr1, i), True{},
                  se.nat_ge_is_le(i, nr1), se.nat_le_trans(nr1, nr2, i, hnr, le2))
              K.bool.ff({Nat.is_ge(i, nr1) || K.Has(ws3, i) || U32.is_eq(x, z) == True{} : Bool},
                Equal.trans(Bool, False{}, Nat.is_ge(i, nr1), True{}, Equal.sym(Bool, Nat.is_ge(i, nr1), False{}, hng), g1)),
            +hng2 =>
              K.bool.case(K.Has(ws2, i), {Nat.is_ge(i, nr1) || K.Has(ws3, i) || U32.is_eq(x, z) == True{} : Bool},
                +hw2 => K.bool.or_l(Nat.is_ge(i, nr1) || K.Has(ws3, i), U32.is_eq(x, z), se.subset_below.has(ws2, nr1, ws3, i, hs2, hw2)),
                +hnw2 =>
                  +eyz : {U32.is_eq(y, z) == True{} : Bool} =
                    (%hnw2 : {Bool.or(Bool.or(False{}, _), U32.is_eq(y, z)) == True{} : Bool};
                     %hng2 : {Bool.or(Bool.or(_, K.Has(ws2, i)), U32.is_eq(y, z)) == True{} : Bool}; h2a)
                  K.bool.or_r(Nat.is_ge(i, nr1) || K.Has(ws3, i), U32.is_eq(x, z), se.u32_eq_trans(x, y, z, exy, eyz))))))

def se.regs_kept.trans(r1: List<&2, U32>, r2: List<&2, U32>, r3: List<&2, U32>,
  +nr1: Nat, +nr2: Nat, +ws1: List<&2, Nat>, +ws2: List<&2, Nat>, +ws3: List<&2, Nat>, +i: Nat,
  +hnr: {Nat.is_le(nr1, nr2) == True{} : Bool},
  +hs1: {se.subset_below(ws1, nr1, ws3) == True{} : Bool},
  +hs2: {se.subset_below(ws2, nr1, ws3) == True{} : Bool},
  +hk1: {SS.RegsKeptBelow(r1, r2, nr1, ws1, i) == True{} : Bool},
  +hk2: {SS.RegsKeptBelow(r2, r3, nr2, ws2, i) == True{} : Bool}) ->
  {SS.RegsKeptBelow(r1, r3, nr1, ws3, i) == True{} : Bool}:
  match r1 r2 r3:
    case Nil{} Nil{} Nil{}:
      {==}
    case Con{+x, +xr} Con{+y, +yr} Con{+z, +zr}:
      +h1a = K.bool.and_l(Nat.is_ge(i, nr1) || K.Has(ws1, i) || U32.is_eq(x, y), SS.RegsKeptBelow(xr, yr, nr1, ws1, 1n+i), hk1)
      +h1r = K.bool.and_r(Nat.is_ge(i, nr1) || K.Has(ws1, i) || U32.is_eq(x, y), SS.RegsKeptBelow(xr, yr, nr1, ws1, 1n+i), hk1)
      +h2a = K.bool.and_l(Nat.is_ge(i, nr2) || K.Has(ws2, i) || U32.is_eq(y, z), SS.RegsKeptBelow(yr, zr, nr2, ws2, 1n+i), hk2)
      +h2r = K.bool.and_r(Nat.is_ge(i, nr2) || K.Has(ws2, i) || U32.is_eq(y, z), SS.RegsKeptBelow(yr, zr, nr2, ws2, 1n+i), hk2)
      K.bool.and_i(Nat.is_ge(i, nr1) || K.Has(ws3, i) || U32.is_eq(x, z), SS.RegsKeptBelow(xr, zr, nr1, ws3, 1n+i),
        se.regs_kept.head(i, nr1, nr2, ws1, ws2, ws3, x, y, z, hnr, hs1, hs2, h1a, h2a),
        se.regs_kept.trans(xr, yr, zr, nr1, nr2, ws1, ws2, ws3, 1n+i, hnr, hs1, hs2, h1r, h2r))
    case Nil{} Con{_, _} _:
      K.bool.ff({SS.RegsKeptBelow(Nil{}, r3, nr1, ws3, i) == True{} : Bool}, hk1)
    case Con{_, _} Nil{} _:
      K.bool.ff({SS.RegsKeptBelow(r1, r3, nr1, ws3, i) == True{} : Bool}, hk1)
    case Nil{} Nil{} Con{_, _}:
      K.bool.ff({SS.RegsKeptBelow(Nil{}, r3, nr1, ws3, i) == True{} : Bool}, hk2)
    case Con{_, _} Con{_, _} Nil{}:
      K.bool.ff({SS.RegsKeptBelow(r1, Nil{}, nr1, ws3, i) == True{} : Bool}, hk2)

def se.op.frame_below_trans(s1, s2, s3, nr1, nr2, ws1, ws2, ws3, hnr, hsub, h12, h23):
  +hs1 = K.bool.and_l(se.subset_below(ws1, nr1, ws3), se.subset_below(ws2, nr1, ws3), hsub)
  +hs2 = K.bool.and_r(se.subset_below(ws1, nr1, ws3), se.subset_below(ws2, nr1, ws3), hsub)
  +k12 = K.bool.and_l(SS.RegsKeptBelow(Lg.St.regs(s1), Lg.St.regs(s2), nr1, ws1, 0n), SS.SameFixed(s1, s2), h12)
  +f12 = K.bool.and_r(SS.RegsKeptBelow(Lg.St.regs(s1), Lg.St.regs(s2), nr1, ws1, 0n), SS.SameFixed(s1, s2), h12)
  +k23 = K.bool.and_l(SS.RegsKeptBelow(Lg.St.regs(s2), Lg.St.regs(s3), nr2, ws2, 0n), SS.SameFixed(s2, s3), h23)
  +f23 = K.bool.and_r(SS.RegsKeptBelow(Lg.St.regs(s2), Lg.St.regs(s3), nr2, ws2, 0n), SS.SameFixed(s2, s3), h23)
  K.bool.and_i(SS.RegsKeptBelow(Lg.St.regs(s1), Lg.St.regs(s3), nr1, ws3, 0n), SS.SameFixed(s1, s3),
    se.regs_kept.trans(Lg.St.regs(s1), Lg.St.regs(s2), Lg.St.regs(s3), nr1, nr2, ws1, ws2, ws3, 0n, hnr, hs1, hs2, k12, k23),
    se.same_fixed.trans(s1, s2, s3, f12, f23))

def se.op.cgh_nregs(x, meta, nregs, st, L, rs, sp, fs, hh):
  +room = SS.Room(x, meta, nregs, st, L)
  +cnt = Hp.Cnt(Lg.St.cells(st), L, rs)
  +clo = Hp.Clo(x, st, L)
  +rts = SS.Rts(rs, x, meta, st)
  +frs = SS.Frs(fs, x, meta, st, sp)
  +chs = SS.Chs([], x, meta, st)
  +cov = SS.Cov(x, st, L, rs, sp, fs, [])
  +h1 = K.bool.and_l(room && cnt && clo && rts && frs && chs, cov, hh)
  +h2 = K.bool.and_l(room && cnt && clo && rts && frs, chs, h1)
  +h3 = K.bool.and_l(room && cnt && clo && rts, frs, h2)
  +h4 = K.bool.and_l(room && cnt && clo, rts, h3)
  +h5 = K.bool.and_l(room && cnt, clo, h4)
  +h6 = K.bool.and_l(room, cnt, h5)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), h6)
  +fa = SS.ImgOK(x, meta, Lg.St.cells(st))
  +fb = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +fc = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +fd = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +fe = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +ff = U32.is_le(Lg.St.next(st), 268435456)
  +fg = Nat.is_le(nregs, Lg.St.nregs(st))
  +fh = U32.is_zero(Lg.St.outn(st))
  +fi = Hp.V.no_out(Lg.St.out(st))
  +fj = U32.is_zero(Lg.St.free(st)) ||
    Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +g1 = K.bool.and_l(fa && fb && fc && fd && fe && ff && fg && fh && fi, fj, hfix)
  +g2 = K.bool.and_l(fa && fb && fc && fd && fe && ff && fg && fh, fi, g1)
  +g3 = K.bool.and_l(fa && fb && fc && fd && fe && ff && fg, fh, g2)
  K.bool.and_r(fa && fb && fc && fd && fe && ff, fg, g3)

def se.all_in_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(xs, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L),
        K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h),
        se.all_in_app_l(rest, ys, x, st, L,
          K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h)))

def se.cmp_lt_ge(c: Cmp, +h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_ge(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.bool.ff({Cmp.is_ge(EQ{}) == False{} : Bool}, h)
    case GT{}:
      K.bool.ff({Cmp.is_ge(GT{}) == False{} : Bool}, h)

def se.vin_of_cells(g: Nat, +a: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  hle: N.Le(1n+a, g),
  +hall: {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.in(x, st, L, c) == True{} : Bool}:
  match g:
    case 0n:
      Empty.absurd({Hp.V.in(x, st, L, c) == True{} : Bool}, hle)
    case 1n+f:
      K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(Hp.V.app(U32.and(Hp.V.mask(Lg.St.cells(st), c), 1), Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)),
          Hp.V.app(U32.and(Hp.V.mask(Lg.St.cells(st), c), 2), Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), [])), x, st, L),
        hall)

def se.const_frame(is_c: Bool, is_t: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +k: List<&2, Word(8n)>, +cat: U32,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, m1, m2) == True{} : Bool},
  h: SS.ConstsOk.of(is_c, is_t, x, meta, m1, k, cat)) ->
  SS.ConstsOk.of(is_c, is_t, x, meta, m2, k, cat):
  match is_c is_t:
    case True{} _:
      (+v, rest) = h
      (hd, +hv) = rest
      +cl = Cg.Cg.is_closed_val(v)
      +at1 = SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m1, cat, v)
      +at2 = SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m2, cat, v)
      +val = El.Eval.vals(Hp.Cx.ds(x), v, False{})
      +ha = K.bool.and_l(cl && at1, val, hv)
      +hb = Img.SI.img_ok.at.frame(x, meta, m1, m2, cat, v, h307, hag, K.bool.and_r(cl, at1, ha))
      (v, (hd, K.bool.and_i(cl && at2, val,
        K.bool.and_i(cl, at2, K.bool.and_l(cl, at1, ha), hb), K.bool.and_r(cl && at1, val, hv))))
    case False{} True{}:
      h
    case False{} False{}:
      h

def se.op.ctx_ok_frame(x, meta, extra, m1, m2, ctx, h307, hag, hctx):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, _, +ar, +qm, _, _, +rc, _, +consts, _}:
      (+body, p1) = hctx
      (hd, p2) = p1
      (+hb, p3) = p2
      (hsig, p4) = p3
      (hids, p5) = p4
      (hrefs, p6) = p5
      (hrc, p7) = p6
      (hc, rest) = p7
      +ok = Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) && U32.is_lt(qm, 16) &&
        Cg.Cg.takes_term(body) && U32.is_eq(sat, Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), sk))
      +at1 = SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m1, sat, body)
      +at2 = SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m2, sat, body)
      +ha = Img.SI.img_ok.at.frame(x, meta, m1, m2, sat, body, h307, hag, K.bool.and_r(ok, at1, hb))
      +hb2 = K.bool.and_i(ok, at2, K.bool.and_l(ok, at1, hb), ha)
      hrc2 = Img.SI.ref_cells.frame(x, meta, m1, m2, rc, h307, hag, hrc)
      hc2 : SS.ConstsOk(x, meta, m2, consts) =
        +k =>
          +cat = Mc.Img.trie.find(consts, k)
          se.const_frame(U32.is_ge(cat, 2), U32.is_eq(cat, 1), x, meta, m1, m2, k, cat, h307, hag, hc(k))
      (body, (hd, (hb2, (hsig, (hids, (hrefs, (hrc2, (hc2, rest))))))))

def se.op.env_ok_cons(x, meta, nregs, ar, nr, r, live, t, st, L, es, rs, sp, fs, hr, hv, he, hh):
  +c = Lg.St.reg(st, r)
  +rs0 : List<&2, Hp.Rt> = Con{Hp.Rt{c, 0n, t}, rs}
  +room = SS.Room(x, meta, nregs, st, L)
  +cnt = Hp.Cnt(Lg.St.cells(st), L, rs0)
  +clo = Hp.Clo(x, st, L)
  +rts = SS.Rts(rs0, x, meta, st)
  +frs = SS.Frs(fs, x, meta, st, sp)
  +chs = SS.Chs([], x, meta, st)
  +cov = SS.Cov(x, st, L, rs0, sp, fs, [])
  +h1 = K.bool.and_l(room && cnt && clo && rts && frs && chs, cov, hh)
  +hcov = K.bool.and_r(room && cnt && clo && rts && frs && chs, cov, hh)
  +h2 = K.bool.and_l(room && cnt && clo && rts && frs, chs, h1)
  +h3 = K.bool.and_l(room && cnt && clo && rts, frs, h2)
  +hrts = K.bool.and_r(room && cnt && clo, rts, h3)
  +oi = Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)
  +isc = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +held = SS.V.held.at(x, meta, st, c, 0n, t)
  +ra = K.bool.and_l(oi && isc && held, SS.Rts(rs, x, meta, st), hrts)
  +hheld = K.bool.and_r(oi && isc, held, ra)
  +hoi = K.bool.and_l(oi, isc, K.bool.and_l(oi && isc, held, ra))
  +hs = SS.V.held(st, rs0, sp, fs, [])
  +hallh = K.bool.and_r(Hp.Cov.go(L, Lg.St.cells(st), hs), Hp.V.all.in(hs, x, st, L),
    K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), hs) && Hp.V.all.in(hs, x, st, L),
      Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov))
  +cs = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c)
  +hrc = se.all_in_app_l(Hp.Rts.cells(rs0, st),
    List.append(&2, U32, Hp.Frs.cells(fs, st, sp), Hp.Chs.cells([], st)), x, st, L, hallh)
  +hall = se.all_in_app_l(cs, Hp.Rts.cells(rs, st), x, st, L, hrc)
  +hin : {Hp.V.in(x, st, L, c) == True{} : Bool} =
    se.dc.or_elim(Hp.V.own(x, st, c), Hp.V.img(x, Lg.St.cells(st), c), {Hp.V.in(x, st, L, c) == True{} : Bool}, hoi,
      hown =>
        +hlt = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown)
        se.vin_of_cells(U32.to_nat(Lg.St.next(st)), U32.to_nat(c), x, st, L, c,
          LgP.lg.u32.rel_lt(c, Lg.St.next(st), se.cmp_lt_ge(U32.cmp(c, Lg.St.next(st)), hlt)), hall),
      himg => K.bool.or_r(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), himg))
  +ea = SS.EnvRegValid(ar, nr, r)
  +eb = Hp.V.in(x, st, L, c)
  +ed = Hp.V.all.in(cs, x, st, L)
  +ee = Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  K.bool.and_i(ea && eb && held && ed && ee, SS.EnvOk(x, meta, ar, nr, st, L, es),
    K.bool.and_i(ea && eb && held && ed, ee,
      K.bool.and_i(ea && eb && held, ed,
        K.bool.and_i(ea && eb, held, K.bool.and_i(ea, eb, hr, hin), hheld),
        hall),
      hv),
    he)

# env_ok_frame: an env item whose (cell, term) is a root of the frame's roots
# ------------------------------------------------------------------

def se.Sub(xs: List<&2, U32>, +ys: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+c, rest}:
      K.Mem(ys, c) && se.Sub(rest, ys)

# c's cells (its whole read) lie inside the cells of some root of rs
def se.RtIn(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32) -> Type:
  match rs:
    case Nil{}:
      Empty
    case Con{Hp.Rt{+c0, _, _}, rest}:
      Or({se.Sub(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c0)) == True{} : Bool}, se.RtIn(rest, st, c))

# an env cell is under a root, or it is the static unit image cell (which never changes)
def se.RtU(+c: U32, +t: Bk.Term) -> Type:
  {c == Mc.I.lab(Mc.N.unit()) : U32} & {t == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}

# or a cell under a static bit image cell (I.true / I.false: the virtual roots sbr.Rts)
def se.RtB(+st: Cr.Cir.State, +c: U32) -> Type:
  se.RtIn(SBR.sbr.Rts(), st, c)

def se.RtOr(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, +t: Bk.Term) -> Type:
  Or(se.RtIn(rs, st, c), Or(se.RtU(c, t), se.RtB(st, c)))

def se.EnvRooted(es: List<&2, SS.EnvItem>, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie) -> Type:
  match es:
    case Nil{}:
      Unit
    case Con{SS.EnvItem{+r, _, +t}, rest}:
      se.RtOr(rs, st, Lg.St.reg(st, r), t) &
        ({SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) == True{} : Bool} & se.EnvRooted(rest, st, rs, x, meta))

def se.sub.mem_in(ys: List<&2, U32>, +p: U32, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hm: {K.Mem(ys, p) == True{} : Bool},
  +ha: {Hp.V.all.in(ys, x, st, L) == True{} : Bool}) -> {Hp.V.in(x, st, L, p) == True{} : Bool}:
  match ys:
    case Nil{}:
      K.bool.ff({Hp.V.in(x, st, L, p) == True{} : Bool}, hm)
    case Con{+y, +rest}:
      se.dc.or_elim(U32.is_eq(y, p), K.Mem(rest, p), {Hp.V.in(x, st, L, p) == True{} : Bool}, hm,
        he => (%se.u32_eq_ok(y, p, he) : {Hp.V.in(x, st, L, _) == True{} : Bool};
          K.bool.and_l(Hp.V.in(x, st, L, y), Hp.V.all.in(rest, x, st, L), ha)),
        hr => se.sub.mem_in(rest, p, x, st, L, hr, K.bool.and_r(Hp.V.in(x, st, L, y), Hp.V.all.in(rest, x, st, L), ha)))

def se.sub.all_in(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hs: {se.Sub(xs, ys) == True{} : Bool},
  +ha: {Hp.V.all.in(ys, x, st, L) == True{} : Bool}) -> {Hp.V.all.in(xs, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L),
        se.sub.mem_in(ys, c, x, st, L, K.bool.and_l(K.Mem(ys, c), se.Sub(rest, ys), hs), ha),
        se.sub.all_in(rest, ys, x, st, L, K.bool.and_r(K.Mem(ys, c), se.Sub(rest, ys), hs), ha))

def se.sub.cons_r(xs: List<&2, U32>, +ys: List<&2, U32>, +y: U32, +hs: {se.Sub(xs, ys) == True{} : Bool}) ->
  {se.Sub(xs, Con{y, ys}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(K.Mem(Con{y, ys}, c), se.Sub(rest, Con{y, ys}),
        K.bool.or_r(U32.is_eq(y, c), K.Mem(ys, c), K.bool.and_l(K.Mem(ys, c), se.Sub(rest, ys), hs)),
        se.sub.cons_r(rest, ys, y, K.bool.and_r(K.Mem(ys, c), se.Sub(rest, ys), hs)))

def se.sub.refl(xs: List<&2, U32>) -> {se.Sub(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(K.Mem(Con{c, rest}, c), se.Sub(rest, Con{c, rest}),
        K.bool.or_l(U32.is_eq(c, c), K.Mem(rest, c), se.u32_eq_refl(c)),
        se.sub.cons_r(rest, rest, c, se.sub.refl(rest)))

def se.sub.mem(ys: List<&2, U32>, +zs: List<&2, U32>, +p: U32, +hm: {K.Mem(ys, p) == True{} : Bool},
  +hs: {se.Sub(ys, zs) == True{} : Bool}) -> {K.Mem(zs, p) == True{} : Bool}:
  match ys:
    case Nil{}:
      K.bool.ff({K.Mem(zs, p) == True{} : Bool}, hm)
    case Con{+y, +rest}:
      se.dc.or_elim(U32.is_eq(y, p), K.Mem(rest, p), {K.Mem(zs, p) == True{} : Bool}, hm,
        he => (%se.u32_eq_ok(y, p, he) : {K.Mem(zs, _) == True{} : Bool};
          K.bool.and_l(K.Mem(zs, y), se.Sub(rest, zs), hs)),
        hr => se.sub.mem(rest, zs, p, hr, K.bool.and_r(K.Mem(zs, y), se.Sub(rest, zs), hs)))

def se.sub.trans(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +h1: {se.Sub(xs, ys) == True{} : Bool}, +h2: {se.Sub(ys, zs) == True{} : Bool}) -> {se.Sub(xs, zs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(K.Mem(zs, c), se.Sub(rest, zs),
        se.sub.mem(ys, zs, c, K.bool.and_l(K.Mem(ys, c), se.Sub(rest, ys), h1), h2),
        se.sub.trans(rest, ys, zs, K.bool.and_r(K.Mem(ys, c), se.Sub(rest, ys), h1), h2))

def se.sub.app_l(xs: List<&2, U32>, +ys: List<&2, U32>) -> {se.Sub(xs, List.append(&2, U32, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(K.Mem(Con{c, List.append(&2, U32, rest, ys)}, c), se.Sub(rest, Con{c, List.append(&2, U32, rest, ys)}),
        K.bool.or_l(U32.is_eq(c, c), K.Mem(List.append(&2, U32, rest, ys), c), se.u32_eq_refl(c)),
        se.sub.cons_r(rest, List.append(&2, U32, rest, ys), c, se.sub.app_l(rest, ys)))

def se.sub.app_r(xs: List<&2, U32>, +ys: List<&2, U32>) -> {se.Sub(ys, List.append(&2, U32, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      se.sub.refl(ys)
    case Con{+c, +rest}:
      se.sub.cons_r(ys, List.append(&2, U32, rest, ys), c, se.sub.app_r(rest, ys))

def se.sub.vapp_l(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +hb: {U32.is_zero(b) == False{} : Bool}) ->
  {se.Sub(xs, Hp.V.app(b, xs, rest)) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_zero(b), False{}, hb) :
    {se.Sub(xs, Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest))) == True{} : Bool}
  se.sub.app_l(xs, rest)

def se.sub.vapp_r(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>) ->
  {se.Sub(rest, Hp.V.app(b, xs, rest)) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {se.Sub(rest, Hp.V.app(b, xs, rest)) == True{} : Bool},
    +ht => (%Equal.sym(Bool, U32.is_zero(b), True{}, ht) :
      {se.Sub(rest, Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest))) == True{} : Bool};
      se.sub.refl(rest)),
    +hf => (%Equal.sym(Bool, U32.is_zero(b), False{}, hf) :
      {se.Sub(rest, Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest))) == True{} : Bool};
      se.sub.app_r(xs, rest)))

# the cells of field k of p lie inside the cells of p, one level up
def se.sub.kid(+f: Nat, +m: Cr.Cir.Cells, +p: U32, +k: Nat,
  +hbit: {U32.is_zero(U32.and(Hp.V.mask(m, p), Hp.V.bit(k))) == False{} : Bool}) ->
  {se.Sub(Hp.V.cells(f, m, Hp.Fd(k, m, p)), Hp.V.cells(1n+f, m, p)) == True{} : Bool}:
  match k:
    case 2n:
      +mk = Hp.V.mask(m, p)
      +X2 = Hp.V.cells(f, m, Hp.Fd(2n, m, p))
      +R = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, p)), [])
      se.sub.cons_r(X2, Hp.V.app(U32.and(mk, 1), X2, R), p, se.sub.vapp_l(U32.and(mk, 1), X2, R, hbit))
    case 3n:
      +mk = Hp.V.mask(m, p)
      +X2 = Hp.V.cells(f, m, Hp.Fd(2n, m, p))
      +X3 = Hp.V.cells(f, m, Hp.Fd(3n, m, p))
      +R3 = Hp.V.app(U32.and(mk, 2), X3, [])
      se.sub.cons_r(X3, Hp.V.app(U32.and(mk, 1), X2, R3), p,
        se.sub.trans(X3, R3, Hp.V.app(U32.and(mk, 1), X2, R3), se.sub.vapp_l(U32.and(mk, 2), X3, [], hbit),
          se.sub.vapp_r(U32.and(mk, 1), X2, R3)))
    case 0n:
      +mk = Hp.V.mask(m, p)
      +hz0 = {(%Hs.mask.and_zero(mk) : {U32.is_zero(_) == False{} : Bool}; hbit) : {True{} == False{} : Bool}}
      K.bool.tf({se.Sub(Hp.V.cells(f, m, Hp.Fd(0n, m, p)), Hp.V.cells(1n+f, m, p)) == True{} : Bool}, hz0)
    case 1n:
      +mk = Hp.V.mask(m, p)
      +hz1 = {(%Hs.mask.and_zero(mk) : {U32.is_zero(_) == False{} : Bool}; hbit) : {True{} == False{} : Bool}}
      K.bool.tf({se.Sub(Hp.V.cells(f, m, Hp.Fd(1n, m, p)), Hp.V.cells(1n+f, m, p)) == True{} : Bool}, hz1)
    case 4n+q:
      +mk = Hp.V.mask(m, p)
      +hz4 = {(%Hs.mask.and_zero(mk) : {U32.is_zero(_) == False{} : Bool}; hbit) : {True{} == False{} : Bool}}
      K.bool.tf({se.Sub(Hp.V.cells(f, m, Hp.Fd(4n+q, m, p)), Hp.V.cells(1n+f, m, p)) == True{} : Bool}, hz4)

# a cell of tag 0 (Var) counts no pointer
def se.mask_tag0(+m: Cr.Cir.Cells, +c: U32, +hz: {U32.is_zero(Hp.Tg(m, c)) == True{} : Bool}) ->
  {Hp.V.mask(m, c) == 0 : U32}:
  +et = se.u32_eq_ok(Hp.Tg(m, c), 0, hz)
  +Y = U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))
  %Equal.sym(U32, Hp.Tg(m, c), 0, et) :
    {Bool.pick(U32, Hp.Fl(m, c, Mc.F.build()), U32.and(Hs.Tbl.mask(_), Y), Hs.Tbl.mask(_)) == 0 : U32}
  K.bool.case(Hp.Fl(m, c, Mc.F.build()), {Bool.pick(U32, Hp.Fl(m, c, Mc.F.build()), U32.and(Hs.Tbl.mask(0), Y), Hs.Tbl.mask(0)) == 0 : U32},
    +hb => (%Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), True{}, hb) :
      {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(0), Y), Hs.Tbl.mask(0)) == 0 : U32};
      Hs.mask.zero_and(Y)),
    +hb => (%Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hb) :
      {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(0), Y), Hs.Tbl.mask(0)) == 0 : U32};
      {==}))

def se.cells_m0(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +hm0: {Hp.V.mask(m, c) == 0 : U32}) ->
  {Hp.V.cells(1n+f, m, c) == [c] : List<&2, U32>}:
  +mk = Hp.V.mask(m, c)
  Equal.cong(U32, List<&2, U32>,
    z => Con{c, Hp.V.app(U32.and(z, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(z, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))},
    mk, 0, hm0)

# the rc of field k of a non-Var cell, one level down
def se.kid_rc(+g: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat,
  +htgnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
  +hbit: {U32.is_zero(U32.and(Hp.V.mask(m, c), Hp.V.bit(k))) == False{} : Bool},
  +hrc: {Hp.V.rc(1n+g, m, c, d) == True{} : Bool}) ->
  {Hp.V.rc(g, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == True{} : Bool}:
  match k:
    case 2n:
      +mk = Hp.V.mask(m, c)
      +R2 = Hp.V.rc(g, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))
      +p2 = Hp.V.rc.kid(U32.and(mk, 1), R2)
      +p3 = Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(g, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))
      +hbody = {(%htgnz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d), p2 && p3) == True{} : Bool}; hrc) :
        {p2 && p3 == True{} : Bool}}
      +hp2 = K.bool.and_l(p2, p3, hbody)
      {(%hbit : {Bool.or(_, R2) == True{} : Bool}; hp2) : {R2 == True{} : Bool}}
    case 3n:
      +mk = Hp.V.mask(m, c)
      +R3 = Hp.V.rc(g, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))
      +p2 = Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(g, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))))
      +p3 = Hp.V.rc.kid(U32.and(mk, 2), R3)
      +hbody = {(%htgnz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d), p2 && p3) == True{} : Bool}; hrc) :
        {p2 && p3 == True{} : Bool}}
      +hp3 = K.bool.and_r(p2, p3, hbody)
      {(%hbit : {Bool.or(_, R3) == True{} : Bool}; hp3) : {R3 == True{} : Bool}}
    case 0n:
      +mk = Hp.V.mask(m, c)
      +hz0 = {(%Hs.mask.and_zero(mk) : {U32.is_zero(_) == False{} : Bool}; hbit) : {True{} == False{} : Bool}}
      K.bool.tf({Hp.V.rc(g, m, Hp.Fd(0n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 0n))) == True{} : Bool}, hz0)
    case 1n:
      +mk = Hp.V.mask(m, c)
      +hz1 = {(%Hs.mask.and_zero(mk) : {U32.is_zero(_) == False{} : Bool}; hbit) : {True{} == False{} : Bool}}
      K.bool.tf({Hp.V.rc(g, m, Hp.Fd(1n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 1n))) == True{} : Bool}, hz1)
    case 4n+q:
      +mk = Hp.V.mask(m, c)
      +hz4 = {(%Hs.mask.and_zero(mk) : {U32.is_zero(_) == False{} : Bool}; hbit) : {True{} == False{} : Bool}}
      K.bool.tf({Hp.V.rc(g, m, Hp.Fd(4n+q, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n+q))) == True{} : Bool}, hz4)

def se.vapp_cong(+b: U32, +xs1: List<&2, U32>, +xs2: List<&2, U32>, +r1: List<&2, U32>, +r2: List<&2, U32>,
  hx: @+hb: {U32.is_zero(b) == False{} : Bool} -> {xs1 == xs2 : List<&2, U32>},
  +hr: {r1 == r2 : List<&2, U32>}) -> {Hp.V.app(b, xs1, r1) == Hp.V.app(b, xs2, r2) : List<&2, U32>}:
  K.bool.case(U32.is_zero(b), {Hp.V.app(b, xs1, r1) == Hp.V.app(b, xs2, r2) : List<&2, U32>},
    ht => (%Equal.sym(Bool, U32.is_zero(b), True{}, ht) :
      {Bool.pick(List<&2, U32>, _, r1, List.append(&2, U32, xs1, r1)) ==
        Bool.pick(List<&2, U32>, _, r2, List.append(&2, U32, xs2, r2)) : List<&2, U32>}; hr),
    hf => (%Equal.sym(Bool, U32.is_zero(b), False{}, hf) :
      {Bool.pick(List<&2, U32>, _, r1, List.append(&2, U32, xs1, r1)) ==
        Bool.pick(List<&2, U32>, _, r2, List.append(&2, U32, xs2, r2)) : List<&2, U32>};
      %hx(hf) : {List.append(&2, U32, xs1, r1) == List.append(&2, U32, _, r2) : List<&2, U32>};
      %hr : {List.append(&2, U32, xs1, r1) == List.append(&2, U32, xs1, _) : List<&2, U32>}; {==}))

# a read that closes within g levels has the same cells with one more level
def se.cells_sat(g: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +hrc: {Hp.V.rc(g, m, c, d) == True{} : Bool}) ->
  {Hp.V.cells(1n+g, m, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      K.bool.ff({Hp.V.cells(1n, m, c) == Hp.V.cells(0n, m, c) : List<&2, U32>}, hrc)
    case 1n+(+f):
      K.bool.case(U32.is_zero(Hp.Tg(m, c)), {Hp.V.cells(2n+f, m, c) == Hp.V.cells(1n+f, m, c) : List<&2, U32>},
        +hz => (
          +hm0 = se.mask_tag0(m, c, hz)
          Equal.trans(List<&2, U32>, Hp.V.cells(2n+f, m, c), [c], Hp.V.cells(1n+f, m, c),
            se.cells_m0(1n+f, m, c, hm0), Equal.sym(List<&2, U32>, Hp.V.cells(1n+f, m, c), [c], se.cells_m0(f, m, c, hm0)))),
        +hnz => (
          +mk = Hp.V.mask(m, c)
          +e3 = se.vapp_cong(U32.and(mk, 2), Hp.V.cells(1n+f, m, Hp.Fd(3n, m, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [], [],
            hb => se.cells_sat(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)),
              se.kid_rc(f, m, c, d, 3n, hnz, hb, hrc)), {==})
          +e2 = se.vapp_cong(U32.and(mk, 1), Hp.V.cells(1n+f, m, Hp.Fd(2n, m, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f, m, Hp.Fd(3n, m, c)), []),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []),
            hb => se.cells_sat(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)),
              se.kid_rc(f, m, c, d, 2n, hnz, hb, hrc)), e3)
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
            Hp.V.app(U32.and(mk, 1), Hp.V.cells(1n+f, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f, m, Hp.Fd(3n, m, c)), [])),
            Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), e2)))

# field k of a cell p whose cells lie in ys (and whose read closes): its cells lie in ys too
def se.sub.field(g: Nat, +m: Cr.Cir.Cells, +p: U32, +d: Nat, +k: Nat, +ys: List<&2, U32>,
  +hrc: {Hp.V.rc(g, m, p, d) == True{} : Bool},
  +hbit: {U32.is_zero(U32.and(Hp.V.mask(m, p), Hp.V.bit(k))) == False{} : Bool},
  +hs: {se.Sub(Hp.V.cells(g, m, p), ys) == True{} : Bool}) ->
  {se.Sub(Hp.V.cells(g, m, Hp.Fd(k, m, p)), ys) == True{} : Bool}:
  match g:
    case 0n:
      K.bool.ff({se.Sub(Hp.V.cells(0n, m, Hp.Fd(k, m, p)), ys) == True{} : Bool}, hrc)
    case 1n+(+f):
      K.bool.case(U32.is_zero(Hp.Tg(m, p)), {se.Sub(Hp.V.cells(1n+f, m, Hp.Fd(k, m, p)), ys) == True{} : Bool},
        +hz => (
          +h0 = {(%se.mask_tag0(m, p, hz) : {U32.is_zero(U32.and(_, Hp.V.bit(k))) == False{} : Bool}; hbit) :
            {U32.is_zero(U32.and(0, Hp.V.bit(k))) == False{} : Bool}}
          +h1 = {(%Hs.mask.zero_and(Hp.V.bit(k)) : {U32.is_zero(_) == False{} : Bool}; h0) : {True{} == False{} : Bool}}
          K.bool.tf({se.Sub(Hp.V.cells(1n+f, m, Hp.Fd(k, m, p)), ys) == True{} : Bool}, h1)),
        +hnz => (
          +dk = Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), k))
          +esat = se.cells_sat(f, m, Hp.Fd(k, m, p), dk, se.kid_rc(f, m, p, d, k, hnz, hbit, hrc))
          %Equal.sym(List<&2, U32>, Hp.V.cells(1n+f, m, Hp.Fd(k, m, p)), Hp.V.cells(f, m, Hp.Fd(k, m, p)), esat) :
            {se.Sub(_, ys) == True{} : Bool}
          se.sub.trans(Hp.V.cells(f, m, Hp.Fd(k, m, p)), Hp.V.cells(1n+f, m, p), ys, se.sub.kid(f, m, p, k, hbit), hs)))

def se.vin_head(g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +d: Nat,
  +hrc: {Hp.V.rc(g, Lg.St.cells(st), c, d) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.in(x, st, L, c) == True{} : Bool}:
  match g:
    case 0n:
      K.bool.ff({Hp.V.in(x, st, L, c) == True{} : Bool}, hrc)
    case 1n+f:
      K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(Hp.V.app(U32.and(Hp.V.mask(Lg.St.cells(st), c), 1), Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)),
          Hp.V.app(U32.and(Hp.V.mask(Lg.St.cells(st), c), 2), Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), [])), x, st, L),
        hall)

# an exact root is in
def se.rtin.here(+c: U32, +d: Nat, +t: Bk.Term, +rest: List<&2, Hp.Rt>, +st: Cr.Cir.State) ->
  se.RtIn(Con{Hp.Rt{c, d, t}, rest}, st, c):
  Inl{se.sub.refl(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c))}

def se.rtin.cons(rt: Hp.Rt, +rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, h: se.RtIn(rs, st, c)) ->
  se.RtIn(Con{rt, rs}, st, c):
  match rt:
    case Hp.Rt{+c0, +d0, +t0}:
      Inr{h}

# field k of a reachable cell p (p's read closes at the depth d) is reachable
def se.rtin.field(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +p: U32, +d: Nat, +k: Nat,
  +hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p, d) == True{} : Bool},
  +hbit: {U32.is_zero(U32.and(Hp.V.mask(Lg.St.cells(st), p), Hp.V.bit(k))) == False{} : Bool},
  h: se.RtIn(rs, st, p)) -> se.RtIn(rs, st, Hp.Fd(k, Lg.St.cells(st), p)):
  match rs:
    case Nil{}:
      Empty.absurd(se.RtIn(Nil{}, st, Hp.Fd(k, Lg.St.cells(st), p)), h)
    case Con{Hp.Rt{+c0, +d0, +t0}, +rest}:
      match h:
        case Inl{e}:
          Inl{se.sub.field(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p, d, k,
            Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c0), hrc, hbit, e)}
        case Inr{h2}:
          Inr{se.rtin.field(rest, st, p, d, k, hrc, hbit, h2)}

# same cells and next: RtIn and held.at carry over
def se.rtin.move(rs: List<&2, Hp.Rt>, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32,
  +hc: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells},
  +hn: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  h: se.RtIn(rs, st1, c)) -> se.RtIn(rs, st2, c):
  match rs:
    case Nil{}:
      Empty.absurd(se.RtIn(Nil{}, st2, c), h)
    case Con{Hp.Rt{+c0, +d0, +t0}, +rest}:
      match h:
        case Inl{e}:
          +e2 : {se.Sub(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), c),
              Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), c0)) == True{} : Bool} =
            %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st1), hc) :
              {se.Sub(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), _, c), Hp.V.cells(U32.to_nat(Lg.St.next(st2)), _, c0)) == True{} : Bool}
            %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st1), hn) :
              {se.Sub(Hp.V.cells(U32.to_nat(_), Lg.St.cells(st1), c), Hp.V.cells(U32.to_nat(_), Lg.St.cells(st1), c0)) == True{} : Bool}
            e
          Inl{e2}
        case Inr{h2}:
          Inr{se.rtin.move(rest, st1, st2, c, hc, hn, h2)}

def se.held.move(+x: Hp.Cx, +meta: Mc.Img.Trie, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  +hc: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells},
  +hn: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +h: {SS.V.held.at(x, meta, st1, c, d, t) == True{} : Bool}) -> {SS.V.held.at(x, meta, st2, c, d, t) == True{} : Bool}:
  %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st1), hc) :
    {Hp.V.is(SS.V.tm(U32.to_nat(Lg.St.next(st2)), x, meta, _, c, d), t) && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), _, c, d) == True{} : Bool}
  %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st1), hn) :
    {Hp.V.is(SS.V.tm(U32.to_nat(_), x, meta, Lg.St.cells(st1), c, d), t) && Hp.V.rc(U32.to_nat(_), Lg.St.cells(st1), c, d) == True{} : Bool}
  h

def se.rt.facts(rt: Hp.Rt, +x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State) -> Bool:
  match rt:
    case Hp.Rt{+c, +d, +t}:
      (Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) &&
        Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
        SS.V.held.at(x, meta, st, c, d, t)

def se.rt.cells(rt: Hp.Rt, +st: Cr.Cir.State) -> List<&2, U32>:
  match rt:
    case Hp.Rt{+c, _, _}:
      Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c)

def se.all_in_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(ys, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      se.all_in_app_r(rest, ys, x, st, L,
        K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h))

# V.in of a held cell: it is owned (so in its own subtree) or an image cell
def se.vin_of_held(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hoi: {Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.in(x, st, L, c) == True{} : Bool}:
  se.dc.or_elim(Hp.V.own(x, st, c), Hp.V.img(x, Lg.St.cells(st), c), {Hp.V.in(x, st, L, c) == True{} : Bool}, hoi,
    hown =>
      +hlt = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown)
      se.vin_of_cells(U32.to_nat(Lg.St.next(st)), U32.to_nat(c), x, st, L, c,
        LgP.lg.u32.rel_lt(c, Lg.St.next(st), se.cmp_lt_ge(U32.cmp(c, Lg.St.next(st)), hlt)), hall),
    himg => K.bool.or_r(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), himg))

def se.erv.weaken(+k: Nat, +nr1: Nat, +nr2: Nat, +r: Nat,
  +hnr: {Nat.is_le(nr1, nr2) == True{} : Bool},
  +hv: {SS.EnvRegValid(k, nr1, r) == True{} : Bool}) -> {SS.EnvRegValid(k, nr2, r) == True{} : Bool}:
  K.bool.case(Nat.is_lt(r, k), {SS.EnvRegValid(k, nr2, r) == True{} : Bool},
    +ht => K.bool.or_l(Nat.is_lt(r, k), Nat.is_le(Cg.Cg.r.first(k), r) && Nat.is_lt(r, nr2), ht),
    +hf =>
      +hx : {Nat.is_le(Cg.Cg.r.first(k), r) && Nat.is_lt(r, nr1) == True{} : Bool} =
        (%hf : {Bool.or(_, Nat.is_le(Cg.Cg.r.first(k), r) && Nat.is_lt(r, nr1)) == True{} : Bool}; hv)
      +hlt = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(k), r), Nat.is_lt(r, nr1), hx)
      K.bool.or_r(Nat.is_lt(r, k), Nat.is_le(Cg.Cg.r.first(k), r) && Nat.is_lt(r, nr2),
        K.bool.and_i(Nat.is_le(Cg.Cg.r.first(k), r), Nat.is_lt(r, nr2),
          K.bool.and_l(Nat.is_le(Cg.Cg.r.first(k), r), Nat.is_lt(r, nr1), hx),
          se.nat_lt_of_succ_le(r, nr2, se.nat_le_trans(1n+r, nr1, nr2, se.nat_succ_le_of_lt(r, nr1, hlt), hnr)))))

# RtIn facts
def se.rtin.all_in(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, +x: Hp.Cx, +L: List<&2, U32>,
  +hA: {Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L) == True{} : Bool}, hin: se.RtIn(rs, st, c)) ->
  {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}:
  match rs:
    case Nil{}:
      Empty.absurd({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}, hin)
    case Con{Hp.Rt{+c1, +d1, +t1}, +rest}:
      match hin:
        case Inl{e}:
          se.sub.all_in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c1), x, st, L, e,
            se.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c1), Hp.Rts.cells(rest, st), x, st, L, hA))
        case Inr{h2}:
          se.rtin.all_in(rest, st, c, x, L, se.all_in_app_r(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c1), Hp.Rts.cells(rest, st), x, st, L, hA), h2)

def se.rtor.all_in(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, +t: Bk.Term, +x: Hp.Cx, +L: List<&2, U32>,
  +hA: {Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L) == True{} : Bool},
  +hU: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Mc.I.lab(Mc.N.unit())), x, st, L) == True{} : Bool},
  +hB: {Hp.V.all.in(Hp.Rts.cells(SBR.sbr.Rts(), st), x, st, L) == True{} : Bool},
  hin: se.RtOr(rs, st, c, t)) ->
  {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}:
  match hin:
    case Inl{a}:
      se.rtin.all_in(rs, st, c, x, L, hA, a)
    case Inr{bu}:
      match bu:
        case Inl{b}:
          (+ec, _) = b
          +ec2 = Equal.sym(U32, c, Mc.I.lab(Mc.N.unit()), ec)
          %ec2 : {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), _), x, st, L) == True{} : Bool};
          hU
        case Inr{bb}:
          se.rtin.all_in(SBR.sbr.Rts(), st, c, x, L, hB, bb)

def se.rtor.cons(rt: Hp.Rt, +rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, +t: Bk.Term,
  h: se.RtOr(rs, st, c, t)) -> se.RtOr(Con{rt, rs}, st, c, t):
  match h:
    case Inl{a}:
      Inl{se.rtin.cons(rt, rs, st, c, a)}
    case Inr{b}:
      Inr{b}

def se.rtor.move(rs: List<&2, Hp.Rt>, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32, +t: Bk.Term,
  +hc: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells},
  +hn: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  h: se.RtOr(rs, st1, c, t)) -> se.RtOr(rs, st2, c, t):
  match h:
    case Inl{a}:
      Inl{se.rtin.move(rs, st1, st2, c, hc, hn, a)}
    case Inr{bu}:
      match bu:
        case Inl{b}:
          Inr{Inl{b}}
        case Inr{bb}:
          Inr{Inr{se.rtin.move(SBR.sbr.Rts(), st1, st2, c, hc, hn, bb)}}

def se.efr.go(es: List<&2, SS.EnvItem>, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr1: Nat, +nr2: Nat,
  +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L1: List<&2, U32>, +L2: List<&2, U32>, +rs2: List<&2, Hp.Rt>,
  +hnr: {Nat.is_le(nr1, nr2) == True{} : Bool},
  +hA: {Hp.V.all.in(Hp.Rts.cells(rs2, st2), x, st2, L2) == True{} : Bool},
  +hU: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Mc.I.lab(Mc.N.unit())), x, st2, L2) == True{} : Bool},
  +hB: {Hp.V.all.in(Hp.Rts.cells(SBR.sbr.Rts(), st2), x, st2, L2) == True{} : Bool},
  +he1: {SS.EnvOk(x, meta, ar, nr1, st1, L1, es) == True{} : Bool},
  hroot: se.EnvRooted(es, st2, rs2, x, meta)) ->
  {SS.EnvOk(x, meta, ar, nr2, st2, L2, es) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{+r, +live, +t}, +rest}:
      (hin, hp) = hroot
      (+hheld, hrest) = hp
      +c1 = Lg.St.reg(st1, r)
      +a1 = SS.EnvRegValid(ar, nr1, r)
      +b1 = Hp.V.in(x, st1, L1, c1)
      +h1 = SS.V.held.at(x, meta, st1, c1, 0n, t)
      +d1 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c1), x, st1, L1)
      +ee = Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
      +r1 = SS.EnvOk(x, meta, ar, nr1, st1, L1, rest)
      +g5 = K.bool.and_l(a1 && b1 && h1 && d1 && ee, r1, he1)
      +hrest1 = K.bool.and_r(a1 && b1 && h1 && d1 && ee, r1, he1)
      +hee = K.bool.and_r(a1 && b1 && h1 && d1, ee, g5)
      +ha1 = K.bool.and_l(a1, b1, K.bool.and_l(a1 && b1, h1, K.bool.and_l(a1 && b1 && h1, d1, K.bool.and_l(a1 && b1 && h1 && d1, ee, g5))))
      +c = Lg.St.reg(st2, r)
      +N = U32.to_nat(Lg.St.next(st2))
      +held = SS.V.held.at(x, meta, st2, c, 0n, t)
      +hall = se.rtor.all_in(rs2, st2, c, t, x, L2, hA, hU, hB, hin)
      +hrc = K.bool.and_r(Hp.V.is(SS.V.at(x, meta, st2, c, 0n), t), Hp.V.rc(N, Lg.St.cells(st2), c, 0n), hheld)
      +ea = SS.EnvRegValid(ar, nr2, r)
      +eb = Hp.V.in(x, st2, L2, c)
      +ed = Hp.V.all.in(Hp.V.cells(N, Lg.St.cells(st2), c), x, st2, L2)
      K.bool.and_i(ea && eb && held && ed && ee, SS.EnvOk(x, meta, ar, nr2, st2, L2, rest),
        K.bool.and_i(ea && eb && held && ed, ee,
          K.bool.and_i(ea && eb && held, ed,
            K.bool.and_i(ea && eb, held, K.bool.and_i(ea, eb, se.erv.weaken(ar, nr1, nr2, r, hnr, ha1),
              se.vin_head(N, x, st2, L2, c, 0n, hrc, hall)), hheld),
            hall),
          hee),
        se.efr.go(rest, x, meta, ar, nr1, nr2, st1, st2, L1, L2, rs2, hnr, hA, hU, hB, hrest1, hrest))

def se.op.env_ok_frame(x, meta, nregs, ar, nr1, nr2, ws, st1, st2, L1, L2, es, rs2, sp, fs, hnr, he1, hfb, hag, hh2, hdisj, hroot):
  +room = SS.Room(x, meta, nregs, st2, L2)
  +cnt = Hp.Cnt(Lg.St.cells(st2), L2, rs2)
  +clo = Hp.Clo(x, st2, L2)
  +rts = SS.Rts(rs2, x, meta, st2)
  +frs = SS.Frs(fs, x, meta, st2, sp)
  +chs = SS.Chs([], x, meta, st2)
  +cov = SS.Cov(x, st2, L2, rs2, sp, fs, [])
  +hcov = K.bool.and_r(room && cnt && clo && rts && frs && chs, cov, hh2)
  +hs = SS.V.held(st2, rs2, sp, fs, [])
  +hallh = K.bool.and_r(Hp.Cov.go(L2, Lg.St.cells(st2), hs), Hp.V.all.in(hs, x, st2, L2),
    K.bool.and_l(Hp.Cov.go(L2, Lg.St.cells(st2), hs) && Hp.V.all.in(hs, x, st2, L2),
      Nat.is_le(Hp.V.stat(L2, Lg.St.cells(st2)), 6144n), hcov))
  +hA = se.all_in_app_l(Hp.Rts.cells(rs2, st2),
    List.append(&2, U32, Hp.Frs.cells(fs, st2, sp), Hp.Chs.cells([], st2)), x, st2, L2, hallh)
  +U = UR.ur.unit(x, meta, nregs, st2, L2, rs2, sp, fs, hh2)
  +hU = K.bool.and_r(Hp.V.img(x, Lg.St.cells(st2), Mc.I.lab(Mc.N.unit())) && SS.V.held.at(x, meta, st2, Mc.I.lab(Mc.N.unit()), 0n, Bk.Term.Lab{Pg.Program.name.unit()}),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Mc.I.lab(Mc.N.unit())), x, st2, L2), U)
  +hB = SBR.sbr.all_in(x, meta, nregs, st2, L2, rs2, sp, fs, hh2)
  se.efr.go(es, x, meta, ar, nr1, nr2, st1, st2, L1, L2, rs2, hnr, hA, hU, hB, he1, hroot)

def se.regs_lt(rs: List<&2, Nat>, +n: Nat) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{+r, rest}:
      Nat.is_lt(r, n) && se.regs_lt(rest, n)

# Register-write lemmas (copied from sem_tree.bend, renamed se.tr.*)
# ------------------------------------------------------------------

# moving EnvRooted: new roots go in front; a register-only move (same cells and next) keeps it
def se.env_rooted.cons(es: List<&2, SS.EnvItem>, +st: Cr.Cir.State, +rt: Hp.Rt, +rs: List<&2, Hp.Rt>,
  +x: Hp.Cx, +meta: Mc.Img.Trie,
  h: se.EnvRooted(es, st, rs, x, meta)) -> se.EnvRooted(es, st, Con{rt, rs}, x, meta):
  match es:
    case Nil{}:
      Unit{}
    case Con{SS.EnvItem{+r, _, +t}, +rest}:
      (hin, hp) = h
      (hh, hr) = hp
      (se.rtor.cons(rt, rs, st, Lg.St.reg(st, r), t, hin), (hh, se.env_rooted.cons(rest, st, rt, rs, x, meta, hr)))

def se.env_rooted.frame(es: List<&2, SS.EnvItem>, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +nr: Nat,
  +ws: List<&2, Nat>, +rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +hfb: {SS.FrameBelow(st1, st2, nr, ws) == True{} : Bool},
  +hdisj: {se.disj_list(SS.EnvItems.regs(es), ws) == True{} : Bool},
  +hlt: {se.regs_lt(SS.EnvItems.regs(es), nr) == True{} : Bool},
  +hc: {Lg.St.cells(st2) == Lg.St.cells(st1) : Cr.Cir.Cells},
  +hn: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  h: se.EnvRooted(es, st1, rs, x, meta)) -> se.EnvRooted(es, st2, rs, x, meta):
  match es:
    case Nil{}:
      Unit{}
    case Con{SS.EnvItem{+r, _, +t}, +rest}:
      (hin, hp) = h
      (hh, hr) = hp
      +E = se.frame_below.reg(st1, st2, nr, ws, r, hfb,
        K.bool.and_l(Nat.is_lt(r, nr), se.regs_lt(SS.EnvItems.regs(rest), nr), hlt),
        K.bool.not_t(K.Has(ws, r), K.bool.and_l(Bool.not(K.Has(ws, r)), se.disj_list(SS.EnvItems.regs(rest), ws), hdisj)))
      +E1 = Equal.sym(U32, Lg.St.reg(st2, r), Lg.St.reg(st1, r), E)
      ((%E1 : se.RtOr(rs, st2, _, t); se.rtor.move(rs, st1, st2, Lg.St.reg(st1, r), t, hc, hn, hin)),
        ((%E1 : {SS.V.held.at(x, meta, st2, _, 0n, t) == True{} : Bool};
          se.held.move(x, meta, st1, st2, Lg.St.reg(st1, r), 0n, t, hc, hn, hh)),
        se.env_rooted.frame(rest, st1, st2, nr, ws, rs, x, meta, hfb,
          K.bool.and_r(Bool.not(K.Has(ws, r)), se.disj_list(SS.EnvItems.regs(rest), ws), hdisj),
          K.bool.and_r(Nat.is_lt(r, nr), se.regs_lt(SS.EnvItems.regs(rest), nr), hlt), hc, hn, hr)))

# kept (AGENT kept): the env stays rooted across a child, whose post gives SS.Kept on the roots
def se.kept.refl(+st: Cr.Cir.State, +rs: List<&2, Hp.Rt>) -> {SS.Kept(st, st, rs) == True{} : Bool}:
  K.bool.and_i(Hp.Agree(Hp.Rts.cells(rs, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st))),
    U32.is_le(Lg.St.next(st), Lg.St.next(st)),
    Hp.agree.refl(Hp.Rts.cells(rs, st), SS.KCells(Lg.St.cells(st))), LgP.lg.u32.le_refl(Lg.St.next(st)))

def se.kept.same(+st: Cr.Cir.State, +st2: Cr.Cir.State, +rs: List<&2, Hp.Rt>,
  +hc: {Lg.St.cells(st2) == Lg.St.cells(st) : Cr.Cir.Cells},
  +hn: {Lg.St.next(st2) == Lg.St.next(st) : U32}) -> {SS.Kept(st, st2, rs) == True{} : Bool}:
  %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st), hc) :
    {Hp.Agree(Hp.Rts.cells(rs, st), SS.KCells(Lg.St.cells(st)), SS.KCells(_)) && U32.is_le(Lg.St.next(st), Lg.St.next(st2)) == True{} : Bool}
  %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), hn) :
    {Hp.Agree(Hp.Rts.cells(rs, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st))) && U32.is_le(Lg.St.next(st), _) == True{} : Bool}
  se.kept.refl(st, rs)

def se.kept.set(st: Cr.Cir.State, +r: Nat, +v: U32, +rs: List<&2, Hp.Rt>) -> {SS.Kept(st, Lg.St.set(st, r, v), rs) == True{} : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      se.kept.refl(st, rs)

def se.agree.app_l(cs1: List<&2, U32>, +cs2: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(List.append(&2, U32, cs1, cs2), m, m2) == True{} : Bool}) -> {Hp.Agree(cs1, m, m2) == True{} : Bool}:
  match cs1:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2),
        K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, cs2), m, m2), h),
        se.agree.app_l(rest, cs2, m, m2, K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, cs2), m, m2), h)))

def se.agree.app_r(cs1: List<&2, U32>, +cs2: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(List.append(&2, U32, cs1, cs2), m, m2) == True{} : Bool}) -> {Hp.Agree(cs2, m, m2) == True{} : Bool}:
  match cs1:
    case Nil{}:
      h
    case Con{+c, +rest}:
      se.agree.app_r(rest, cs2, m, m2, K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, cs2), m, m2), h))

def se.kept.append_assoc(-A: Data, xs: List<&2, A>, ys: List<&2, A>, zs: List<&2, A>) ->
  {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z},
        List.append(&2, A, List.append(&2, A, rest, ys), zs), List.append(&2, A, rest, List.append(&2, A, ys, zs)),
        se.kept.append_assoc(A, rest, ys, zs))

def se.rts_cells.app(rs1: List<&2, Hp.Rt>, +rs2: List<&2, Hp.Rt>, +st: Cr.Cir.State) ->
  {Hp.Rts.cells(List.append(&2, Hp.Rt, rs1, rs2), st) == List.append(&2, U32, Hp.Rts.cells(rs1, st), Hp.Rts.cells(rs2, st)) : List<&2, U32>}:
  match rs1:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, _, _}, +rest}:
      +A = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c)
      Equal.trans(List<&2, U32>, List.append(&2, U32, A, Hp.Rts.cells(List.append(&2, Hp.Rt, rest, rs2), st)),
        List.append(&2, U32, A, List.append(&2, U32, Hp.Rts.cells(rest, st), Hp.Rts.cells(rs2, st))),
        List.append(&2, U32, List.append(&2, U32, A, Hp.Rts.cells(rest, st)), Hp.Rts.cells(rs2, st)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, A, z),
          Hp.Rts.cells(List.append(&2, Hp.Rt, rest, rs2), st), List.append(&2, U32, Hp.Rts.cells(rest, st), Hp.Rts.cells(rs2, st)),
          se.rts_cells.app(rest, rs2, st)),
      Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, A, Hp.Rts.cells(rest, st)), Hp.Rts.cells(rs2, st)),
        List.append(&2, U32, A, List.append(&2, U32, Hp.Rts.cells(rest, st), Hp.Rts.cells(rs2, st))),
        se.kept.append_assoc(U32, A, Hp.Rts.cells(rest, st), Hp.Rts.cells(rs2, st))))

def se.kept.app_r(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +rs1: List<&2, Hp.Rt>, +rs2: List<&2, Hp.Rt>,
  +h: {SS.Kept(st1, st2, List.append(&2, Hp.Rt, rs1, rs2)) == True{} : Bool}) -> {SS.Kept(st1, st2, rs2) == True{} : Bool}:
  +m1 = SS.KCells(Lg.St.cells(st1))
  +m2 = SS.KCells(Lg.St.cells(st2))
  +ha = K.bool.and_l(Hp.Agree(Hp.Rts.cells(List.append(&2, Hp.Rt, rs1, rs2), st1), m1, m2), U32.is_le(Lg.St.next(st1), Lg.St.next(st2)), h)
  +hn = K.bool.and_r(Hp.Agree(Hp.Rts.cells(List.append(&2, Hp.Rt, rs1, rs2), st1), m1, m2), U32.is_le(Lg.St.next(st1), Lg.St.next(st2)), h)
  +ha2 : {Hp.Agree(List.append(&2, U32, Hp.Rts.cells(rs1, st1), Hp.Rts.cells(rs2, st1)), m1, m2) == True{} : Bool} =
    (%se.rts_cells.app(rs1, rs2, st1) : {Hp.Agree(_, m1, m2) == True{} : Bool}; ha)
  K.bool.and_i(Hp.Agree(Hp.Rts.cells(rs2, st1), m1, m2), U32.is_le(Lg.St.next(st1), Lg.St.next(st2)),
    se.agree.app_r(Hp.Rts.cells(rs1, st1), Hp.Rts.cells(rs2, st1), m1, m2, ha2), hn)

def se.kept.tail(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +rt: Hp.Rt, +rs: List<&2, Hp.Rt>,
  +h: {SS.Kept(st1, st2, Con{rt, rs}) == True{} : Bool}) -> {SS.Kept(st1, st2, rs) == True{} : Bool}:
  se.kept.app_r(st1, st2, [rt], rs, h)


# kept (AGENT kept): heap facts behind SS.Kept
def se.ofT(b: Bool, h: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, h)

def se.kcells_eq(m: Cr.Cir.Cells) -> {SS.KCells(m) == VM.StripCells(m) : Cr.Cir.Cells}:
  match m:
    case Cr.Cir.Cells.none{}:
      {==}
    case Cr.Cir.Cells.one{c}:
      match c:
        case Cr.Cir.Cell{_, _, _, _}:
          {==}
    case Cr.Cir.Cells.node{lo, hi}:
      %Equal.sym(Cr.Cir.Cells, SS.KCells(lo), VM.StripCells(lo), se.kcells_eq(lo)) :
        {Cr.Cir.Cells.node{_, SS.KCells(hi)} == Cr.Cir.Cells.node{VM.StripCells(lo), VM.StripCells(hi)} : Cr.Cir.Cells}
      %Equal.sym(Cr.Cir.Cells, SS.KCells(hi), VM.StripCells(hi), se.kcells_eq(hi)) :
        {Cr.Cir.Cells.node{VM.StripCells(lo), _} == Cr.Cir.Cells.node{VM.StripCells(lo), VM.StripCells(hi)} : Cr.Cir.Cells}
      {==}

def se.kv_cells(+g: Nat, +m: Cr.Cir.Cells, +c: U32) ->
  {Hp.V.cells(g, SS.KCells(m), c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  %Equal.sym(Cr.Cir.Cells, SS.KCells(m), VM.StripCells(m), se.kcells_eq(m)) :
    {Hp.V.cells(g, _, c) == Hp.V.cells(g, m, c) : List<&2, U32>}
  VM.vm.strip_v_cells(g, m, c)

def se.kv_rc(+g: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat) ->
  {Hp.V.rc(g, SS.KCells(m), c, d) == Hp.V.rc(g, m, c, d) : Bool}:
  %Equal.sym(Cr.Cir.Cells, SS.KCells(m), VM.StripCells(m), se.kcells_eq(m)) :
    {Hp.V.rc(g, _, c, d) == Hp.V.rc(g, m, c, d) : Bool}
  VM.vm.strip_v_rc(g, m, c, d)

def se.cells_more(h: Nat, +g: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +hrc: {Hp.V.rc(g, m, c, d) == True{} : Bool}) ->
  {Hp.V.cells(Nat.add(g, h), m, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match h:
    case 0n:
      %Equal.sym(Nat, Nat.add(g, 0n), g, N.add_zero(g)) : {Hp.V.cells(_, m, c) == Hp.V.cells(g, m, c) : List<&2, U32>}
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(g, 1n+p), 1n+Nat.add(g, p), N.add_succ_r(g, p)) :
        {Hp.V.cells(_, m, c) == Hp.V.cells(g, m, c) : List<&2, U32>}
      Equal.trans(List<&2, U32>, Hp.V.cells(1n+Nat.add(g, p), m, c), Hp.V.cells(Nat.add(g, p), m, c), Hp.V.cells(g, m, c),
        se.cells_sat(Nat.add(g, p), m, c, d, Hp.view.rc_more(g, p, m, c, d, hrc)),
        se.cells_more(p, g, m, c, d, hrc))

def se.cells_le(+g: Nat, +g2: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +hle: {Nat.is_le(g, g2) == True{} : Bool},
  +hrc: {Hp.V.rc(g, m, c, d) == True{} : Bool}) ->
  {Hp.V.cells(g2, m, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  %se.nat_sub_add(g, g2, hle) : {Hp.V.cells(_, m, c) == Hp.V.cells(g, m, c) : List<&2, U32>}
  se.cells_more(Nat.sub(g2, g), g, m, c, d, hrc)

def se.rc_le(+g: Nat, +g2: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +hle: {Nat.is_le(g, g2) == True{} : Bool},
  +hrc: {Hp.V.rc(g, m, c, d) == True{} : Bool}) ->
  {Hp.V.rc(g2, m, c, d) == True{} : Bool}:
  %se.nat_sub_add(g, g2, hle) : {Hp.V.rc(_, m, c, d) == True{} : Bool}
  Hp.view.rc_more(g, Nat.sub(g2, g), m, c, d, hrc)

def se.vis_le(+g: Nat, +g2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hle: {Nat.is_le(g, g2) == True{} : Bool},
  r: Maybe<&2, Bk.Term>, +e: {Hp.V.tm(g, x, m, c, d) == r : Maybe<&2, Bk.Term>},
  +hv: {Hp.V.is(r, t) == True{} : Bool}) ->
  {Hp.V.is(Hp.V.tm(g2, x, m, c, d), t) == True{} : Bool}:
  match r:
    case Some{u}:
      %se.nat_sub_add(g, g2, hle) : {Hp.V.is(Hp.V.tm(_, x, m, c, d), t) == True{} : Bool}
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(Nat.add(g, Nat.sub(g2, g)), x, m, c, d), Some{u},
        Hp.view.more(g, Nat.sub(g2, g), x, m, c, d, u, e)) : {Hp.V.is(_, t) == True{} : Bool}
      hv
    case None{}:
      K.bool.ff({Hp.V.is(Hp.V.tm(g2, x, m, c, d), t) == True{} : Bool}, hv)

def se.agree.mem(ys: List<&2, U32>, +p: U32, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hm: {K.Mem(ys, p) == True{} : Bool},
  +ha: {Hp.Agree(ys, m, m2) == True{} : Bool}) -> {Hp.V.same(m, m2, p) == True{} : Bool}:
  match ys:
    case Nil{}:
      K.bool.ff({Hp.V.same(m, m2, p) == True{} : Bool}, hm)
    case Con{+y, +rest}:
      se.dc.or_elim(U32.is_eq(y, p), K.Mem(rest, p), {Hp.V.same(m, m2, p) == True{} : Bool}, hm,
        he => (%se.u32_eq_ok(y, p, he) : {Hp.V.same(m, m2, _) == True{} : Bool};
          K.bool.and_l(Hp.V.same(m, m2, y), Hp.Agree(rest, m, m2), ha)),
        hr => se.agree.mem(rest, p, m, m2, hr, K.bool.and_r(Hp.V.same(m, m2, y), Hp.Agree(rest, m, m2), ha)))

def se.agree.sub(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hs: {se.Sub(xs, ys) == True{} : Bool},
  +ha: {Hp.Agree(ys, m, m2) == True{} : Bool}) -> {Hp.Agree(xs, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2),
        se.agree.mem(ys, c, m, m2, K.bool.and_l(K.Mem(ys, c), se.Sub(rest, ys), hs), ha),
        se.agree.sub(rest, ys, m, m2, K.bool.and_r(K.Mem(ys, c), se.Sub(rest, ys), hs), ha))

# the Agree on c's cells, moved to the KCells view
def se.kept.agk(+g: Nat, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {Hp.Agree(Hp.V.cells(g, m1, c), SS.KCells(m1), SS.KCells(m2)) == True{} : Bool}) ->
  {Hp.Agree(Hp.V.cells(g, SS.KCells(m1), c), SS.KCells(m1), SS.KCells(m2)) == True{} : Bool}:
  %Equal.sym(List<&2, U32>, Hp.V.cells(g, SS.KCells(m1), c), Hp.V.cells(g, m1, c), se.kv_cells(g, m1, c)) :
    {Hp.Agree(_, SS.KCells(m1), SS.KCells(m2)) == True{} : Bool}
  ha

def se.kept.rc2(+g: Nat, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +d: Nat,
  +ha: {Hp.Agree(Hp.V.cells(g, m1, c), SS.KCells(m1), SS.KCells(m2)) == True{} : Bool},
  +hrc: {Hp.V.rc(g, m1, c, d) == True{} : Bool}) -> {Hp.V.rc(g, m2, c, d) == True{} : Bool}:
  +k1 = SS.KCells(m1)
  +k2 = SS.KCells(m2)
  %se.kv_rc(g, m2, c, d) : {_ == True{} : Bool}
  %Equal.sym(Bool, Hp.V.rc(g, k2, c, d), Hp.V.rc(g, k1, c, d), Hp.view.rc_frame(g, k1, k2, c, d, se.kept.agk(g, m1, m2, c, ha))) : {_ == True{} : Bool}
  %Equal.sym(Bool, Hp.V.rc(g, k1, c, d), Hp.V.rc(g, m1, c, d), se.kv_rc(g, m1, c, d)) : {_ == True{} : Bool}
  hrc

def se.kept.cells1(+g: Nat, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {Hp.Agree(Hp.V.cells(g, m1, c), SS.KCells(m1), SS.KCells(m2)) == True{} : Bool}) ->
  {Hp.V.cells(g, m2, c) == Hp.V.cells(g, m1, c) : List<&2, U32>}:
  +k1 = SS.KCells(m1)
  +k2 = SS.KCells(m2)
  Equal.trans(List<&2, U32>, Hp.V.cells(g, m2, c), Hp.V.cells(g, k2, c), Hp.V.cells(g, m1, c),
    Equal.sym(List<&2, U32>, Hp.V.cells(g, k2, c), Hp.V.cells(g, m2, c), se.kv_cells(g, m2, c)),
    Equal.trans(List<&2, U32>, Hp.V.cells(g, k2, c), Hp.V.cells(g, k1, c), Hp.V.cells(g, m1, c),
      RP.pr.vcells_frame(g, k1, k2, c, se.kept.agk(g, m1, m2, c, ha)),
      se.kv_cells(g, m1, c)))

def se.kept.cells(+g: Nat, +g2: Nat, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +d: Nat,
  +hle: {Nat.is_le(g, g2) == True{} : Bool},
  +ha: {Hp.Agree(Hp.V.cells(g, m1, c), SS.KCells(m1), SS.KCells(m2)) == True{} : Bool},
  +hrc: {Hp.V.rc(g, m1, c, d) == True{} : Bool}) ->
  {Hp.V.cells(g2, m2, c) == Hp.V.cells(g, m1, c) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Hp.V.cells(g2, m2, c), Hp.V.cells(g, m2, c), Hp.V.cells(g, m1, c),
    se.cells_le(g, g2, m2, c, d, hle, se.kept.rc2(g, m1, m2, c, d, ha, hrc)),
    se.kept.cells1(g, m1, m2, c, ha))

# c read at st1 (meta form) reads the same at st2
def se.kept.held(+x: Hp.Cx, +meta: Mc.Img.Trie, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta), +rm2: VM.RefMetaOk(x, meta, Lg.St.cells(st2)),
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st1)), U32.to_nat(Lg.St.next(st2))) == True{} : Bool},
  +ha: {Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), SS.KCells(Lg.St.cells(st1)), SS.KCells(Lg.St.cells(st2))) == True{} : Bool},
  +hh: {SS.V.held.at(x, meta, st1, c, d, t) == True{} : Bool}) ->
  {SS.V.held.at(x, meta, st2, c, d, t) == True{} : Bool}:
  +g = U32.to_nat(Lg.St.next(st1))
  +g2 = U32.to_nat(Lg.St.next(st2))
  +m1 = Lg.St.cells(st1)
  +m2 = Lg.St.cells(st2)
  +k1 = SS.KCells(m1)
  +k2 = SS.KCells(m2)
  +hv1 = K.bool.and_l(Hp.V.is(SS.V.tm(g, x, meta, m1, c, d), t), Hp.V.rc(g, m1, c, d), hh)
  +hrc = K.bool.and_r(Hp.V.is(SS.V.tm(g, x, meta, m1, c, d), t), Hp.V.rc(g, m1, c, d), hh)
  +hs1 = VM.vm.v_tm.to_strip_is(g, x, meta, m1, c, d, t, mp, hv1)
  +hk1 : {Hp.V.is(Hp.V.tm(g, x, k1, c, d), t) == True{} : Bool} =
    (%Equal.sym(Cr.Cir.Cells, k1, VM.StripCells(m1), se.kcells_eq(m1)) : {Hp.V.is(Hp.V.tm(g, x, _, c, d), t) == True{} : Bool}; hs1)
  +hk2 : {Hp.V.is(Hp.V.tm(g, x, k2, c, d), t) == True{} : Bool} =
    (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, k2, c, d), Hp.V.tm(g, x, k1, c, d),
      Hp.view.frame(g, x, k1, k2, c, d, se.kept.agk(g, m1, m2, c, ha))) : {Hp.V.is(_, t) == True{} : Bool}; hk1)
  +hk3 = se.vis_le(g, g2, x, k2, c, d, t, hle, Hp.V.tm(g, x, k2, c, d), {==}, hk2)
  +hs3 : {Hp.V.is(Hp.V.tm(g2, x, VM.StripCells(m2), c, d), t) == True{} : Bool} =
    (%se.kcells_eq(m2) : {Hp.V.is(Hp.V.tm(g2, x, _, c, d), t) == True{} : Bool}; hk3)
  K.bool.and_i(Hp.V.is(SS.V.tm(g2, x, meta, m2, c, d), t), Hp.V.rc(g2, m2, c, d),
    VM.vm.v_tm.from_strip_is(g2, x, meta, m2, c, d, t, rm2, hs3),
    se.rc_le(g, g2, m2, c, d, hle, se.kept.rc2(g, m1, m2, c, d, ha, hrc)))

def se.rtin.kept.inr(+rt: Hp.Rt, +rest: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, -A: Type,
  p: se.RtIn(rest, st, c) & A) -> se.RtIn(Con{rt, rest}, st, c) & A:
  match rt:
    case Hp.Rt{_, _, _}:
      (a, b) = p
      (Inr{a}, b)

def se.rtin.kept.inl(+rest: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32, +d: Nat,
  +c0: U32, +d0: Nat, +t0: Bk.Term,
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st1)), U32.to_nat(Lg.St.next(st2))) == True{} : Bool},
  +hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c, d) == True{} : Bool},
  +hk: {Hp.Agree(Hp.Rts.cells(Con{Hp.Rt{c0, d0, t0}, rest}, st1), SS.KCells(Lg.St.cells(st1)), SS.KCells(Lg.St.cells(st2))) == True{} : Bool},
  +hrts: {SS.Rts(Con{Hp.Rt{c0, d0, t0}, rest}, x, meta, st1) == True{} : Bool},
  +hs: {se.Sub(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c0)) == True{} : Bool}) ->
  se.RtIn(Con{Hp.Rt{c0, d0, t0}, rest}, st2, c) & {Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), SS.KCells(Lg.St.cells(st1)), SS.KCells(Lg.St.cells(st2))) == True{} : Bool}:
  +g = U32.to_nat(Lg.St.next(st1))
  +g2 = U32.to_nat(Lg.St.next(st2))
  +m1 = Lg.St.cells(st1)
  +m2 = Lg.St.cells(st2)
  +k1 = SS.KCells(m1)
  +k2 = SS.KCells(m2)
  +A0 = Hp.V.cells(g, m1, c0)
  +hk0 = se.agree.app_l(A0, Hp.Rts.cells(rest, st1), k1, k2, hk)
  +P1 = Hp.V.own(x, st1, c0) || Hp.V.img(x, m1, c0)
  +P2 = Cr.Cir.is_cell(c0, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1))
  +P3 = SS.V.held.at(x, meta, st1, c0, d0, t0)
  +P4 = SS.Rts(rest, x, meta, st1)
  +hh0 = K.bool.and_r(P1 && P2, P3, K.bool.and_l(P1 && P2 && P3, P4, hrts))
  +hrc0 = K.bool.and_r(Hp.V.is(SS.V.at(x, meta, st1, c0, d0), t0), Hp.V.rc(g, m1, c0, d0), hh0)
  +hagc = se.agree.sub(Hp.V.cells(g, m1, c), A0, k1, k2, hs, hk0)
  +Ec = se.kept.cells(g, g2, m1, m2, c, d, hle, hagc, hrc)
  +Ec0 = se.kept.cells(g, g2, m1, m2, c0, d0, hle, hk0, hrc0)
  +hs2 : {se.Sub(Hp.V.cells(g2, m2, c), Hp.V.cells(g2, m2, c0)) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, Hp.V.cells(g2, m2, c), Hp.V.cells(g, m1, c), Ec) :
      {se.Sub(_, Hp.V.cells(g2, m2, c0)) == True{} : Bool};
     %Equal.sym(List<&2, U32>, Hp.V.cells(g2, m2, c0), Hp.V.cells(g, m1, c0), Ec0) :
      {se.Sub(Hp.V.cells(g, m1, c), _) == True{} : Bool};
     hs)
  (Inl{hs2}, hagc)


# an item inside a root of rs at st1 is inside it at st2, and its cells agree
def se.rtin.kept(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32, +d: Nat,
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st1)), U32.to_nat(Lg.St.next(st2))) == True{} : Bool},
  +hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c, d) == True{} : Bool},
  +hk: {Hp.Agree(Hp.Rts.cells(rs, st1), SS.KCells(Lg.St.cells(st1)), SS.KCells(Lg.St.cells(st2))) == True{} : Bool},
  +hrts: {SS.Rts(rs, x, meta, st1) == True{} : Bool},
  h: se.RtIn(rs, st1, c)) ->
  se.RtIn(rs, st2, c) & {Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), SS.KCells(Lg.St.cells(st1)), SS.KCells(Lg.St.cells(st2))) == True{} : Bool}:
  match rs:
    case Nil{}:
      Empty.absurd(se.RtIn(Nil{}, st2, c) & {Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), SS.KCells(Lg.St.cells(st1)), SS.KCells(Lg.St.cells(st2))) == True{} : Bool}, h)
    case Con{Hp.Rt{+c0, +d0, +t0}, +rest}:
      match h:
        case Inl{+hs}:
          se.rtin.kept.inl(rest, x, meta, st1, st2, c, d, c0, d0, t0, hle, hrc, hk, hrts, hs)
        case Inr{hr}:
          +A0 = Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c0)
          +k1 = SS.KCells(Lg.St.cells(st1))
          +k2 = SS.KCells(Lg.St.cells(st2))
          +P1 = Hp.V.own(x, st1, c0) || Hp.V.img(x, Lg.St.cells(st1), c0)
          +P2 = Cr.Cir.is_cell(c0, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1))
          +P3 = SS.V.held.at(x, meta, st1, c0, d0, t0)
          +P4 = SS.Rts(rest, x, meta, st1)
          se.rtin.kept.inr(Hp.Rt{c0, d0, t0}, rest, st2, c,
            {Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), k1, k2) == True{} : Bool},
            se.rtin.kept(rest, x, meta, st1, st2, c, d, hle, hrc,
              se.agree.app_r(A0, Hp.Rts.cells(rest, st1), k1, k2, hk), K.bool.and_r(P1 && P2 && P3, P4, hrts), hr))

# the roots' cells are the same at st2
def se.rts_cells.kept(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st1)), U32.to_nat(Lg.St.next(st2))) == True{} : Bool},
  +hk: {Hp.Agree(Hp.Rts.cells(rs, st1), SS.KCells(Lg.St.cells(st1)), SS.KCells(Lg.St.cells(st2))) == True{} : Bool},
  +hrts: {SS.Rts(rs, x, meta, st1) == True{} : Bool}) ->
  {Hp.Rts.cells(rs, st2) == Hp.Rts.cells(rs, st1) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c0, +d0, +t0}, +rest}:
      +g = U32.to_nat(Lg.St.next(st1))
      +g2 = U32.to_nat(Lg.St.next(st2))
      +m1 = Lg.St.cells(st1)
      +m2 = Lg.St.cells(st2)
      +k1 = SS.KCells(m1)
      +k2 = SS.KCells(m2)
      +A0 = Hp.V.cells(g, m1, c0)
      +hk0 = se.agree.app_l(A0, Hp.Rts.cells(rest, st1), k1, k2, hk)
      +hkr = se.agree.app_r(A0, Hp.Rts.cells(rest, st1), k1, k2, hk)
      +P1 = Hp.V.own(x, st1, c0) || Hp.V.img(x, m1, c0)
      +P2 = Cr.Cir.is_cell(c0, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1))
      +P3 = SS.V.held.at(x, meta, st1, c0, d0, t0)
      +P4 = SS.Rts(rest, x, meta, st1)
      +hrest = K.bool.and_r(P1 && P2 && P3, P4, hrts)
      +hh0 = K.bool.and_r(P1 && P2, P3, K.bool.and_l(P1 && P2 && P3, P4, hrts))
      +hrc0 = K.bool.and_r(Hp.V.is(SS.V.at(x, meta, st1, c0, d0), t0), Hp.V.rc(g, m1, c0, d0), hh0)
      +Ec0 = se.kept.cells(g, g2, m1, m2, c0, d0, hle, hk0, hrc0)
      +Er = se.rts_cells.kept(rest, x, meta, st1, st2, hle, hkr, hrest)
      %Equal.sym(List<&2, U32>, Hp.V.cells(g2, m2, c0), A0, Ec0) :
        {List.append(&2, U32, _, Hp.Rts.cells(rest, st2)) == List.append(&2, U32, A0, Hp.Rts.cells(rest, st1)) : List<&2, U32>}
      %Equal.sym(List<&2, U32>, Hp.Rts.cells(rest, st2), Hp.Rts.cells(rest, st1), Er) :
        {List.append(&2, U32, A0, _) == List.append(&2, U32, A0, Hp.Rts.cells(rest, st1)) : List<&2, U32>}
      {==}

def se.cgh.rts(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, chs) == True{} : Bool}) -> {SS.Rts(rs, x, meta, st) == True{} : Bool}:
  +Q1 = SS.Room(x, meta, nregs, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L)
  +Q2 = SS.Rts(rs, x, meta, st)
  +Q3 = SS.Frs(fs, x, meta, st, sp)
  +Q4 = SS.Chs(chs, x, meta, st)
  +Q5 = SS.Cov(x, st, L, rs, sp, fs, chs)
  K.bool.and_r(Q1, Q2, K.bool.and_l(Q1 && Q2, Q3, K.bool.and_l(Q1 && Q2 && Q3, Q4, K.bool.and_l(Q1 && Q2 && Q3 && Q4, Q5, h))))

def se.kept.hle(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +rs: List<&2, Hp.Rt>,
  +hk: {SS.Kept(st1, st2, rs) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(Lg.St.next(st1)), U32.to_nat(Lg.St.next(st2))) == True{} : Bool}:
  se.ofT(Nat.is_le(U32.to_nat(Lg.St.next(st1)), U32.to_nat(Lg.St.next(st2))),
    LgP.lg.u32.le_to_nat(Lg.St.next(st1), Lg.St.next(st2),
      K.bool.and_r(Hp.Agree(Hp.Rts.cells(rs, st1), SS.KCells(Lg.St.cells(st1)), SS.KCells(Lg.St.cells(st2))),
        U32.is_le(Lg.St.next(st1), Lg.St.next(st2)), hk)))

def se.rtor.kept.inl(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32, +t: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta), +rm2: VM.RefMetaOk(x, meta, Lg.St.cells(st2)),
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st1)), U32.to_nat(Lg.St.next(st2))) == True{} : Bool},
  +hh: {SS.V.held.at(x, meta, st1, c, 0n, t) == True{} : Bool},
  p: se.RtIn(rs, st2, c) &
    {Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), SS.KCells(Lg.St.cells(st1)), SS.KCells(Lg.St.cells(st2))) == True{} : Bool}) ->
  se.RtOr(rs, st2, c, t) & {SS.V.held.at(x, meta, st2, c, 0n, t) == True{} : Bool}:
  (hin2, +hagc) = p
  (Inl{hin2}, se.kept.held(x, meta, st1, st2, c, 0n, t, mp, rm2, hle, hagc, hh))

def se.rtor.kept.inb(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32, +t: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta), +rm2: VM.RefMetaOk(x, meta, Lg.St.cells(st2)),
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st1)), U32.to_nat(Lg.St.next(st2))) == True{} : Bool},
  +hh: {SS.V.held.at(x, meta, st1, c, 0n, t) == True{} : Bool},
  p: se.RtIn(SBR.sbr.Rts(), st2, c) &
    {Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), SS.KCells(Lg.St.cells(st1)), SS.KCells(Lg.St.cells(st2))) == True{} : Bool}) ->
  se.RtOr(rs, st2, c, t) & {SS.V.held.at(x, meta, st2, c, 0n, t) == True{} : Bool}:
  (hin2, +hagc) = p
  (Inr{Inr{hin2}}, se.kept.held(x, meta, st1, st2, c, 0n, t, mp, rm2, hle, hagc, hh))

def se.rtor.kept(+rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32, +t: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta), +rm2: VM.RefMetaOk(x, meta, Lg.St.cells(st2)),
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st1)), U32.to_nat(Lg.St.next(st2))) == True{} : Bool},
  +hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c, 0n) == True{} : Bool},
  +hk: {Hp.Agree(Hp.Rts.cells(rs, st1), SS.KCells(Lg.St.cells(st1)), SS.KCells(Lg.St.cells(st2))) == True{} : Bool},
  +hrts: {SS.Rts(rs, x, meta, st1) == True{} : Bool},
  +hh: {SS.V.held.at(x, meta, st1, c, 0n, t) == True{} : Bool},
  +hU: {SS.V.held.at(x, meta, st2, Mc.I.lab(Mc.N.unit()), 0n, Bk.Term.Lab{Pg.Program.name.unit()}) == True{} : Bool},
  +hkB: {Hp.Agree(Hp.Rts.cells(SBR.sbr.Rts(), st1), SS.KCells(Lg.St.cells(st1)), SS.KCells(Lg.St.cells(st2))) == True{} : Bool},
  +hrB: {SS.Rts(SBR.sbr.Rts(), x, meta, st1) == True{} : Bool},
  h: se.RtOr(rs, st1, c, t)) ->
  se.RtOr(rs, st2, c, t) & {SS.V.held.at(x, meta, st2, c, 0n, t) == True{} : Bool}:
  match h:
    case Inl{a}:
      se.rtor.kept.inl(rs, x, meta, st1, st2, c, t, mp, rm2, hle, hh,
        se.rtin.kept(rs, x, meta, st1, st2, c, 0n, hle, hrc, hk, hrts, a))
    case Inr{bu}:
      match bu:
        case Inl{b}:
          (+ec, et) = b
          +ec2 = Equal.sym(U32, c, Mc.I.lab(Mc.N.unit()), ec)
          %Equal.sym(Bk.Term, t, Bk.Term.Lab{Pg.Program.name.unit()}, et) : se.RtOr(rs, st2, c, _) & {SS.V.held.at(x, meta, st2, c, 0n, _) == True{} : Bool};
          q : se.RtU(c, Bk.Term.Lab{Pg.Program.name.unit()}) = (ec, {==})
          (Inr{Inl{q}}, (%ec2 : {SS.V.held.at(x, meta, st2, _, 0n, Bk.Term.Lab{Pg.Program.name.unit()}) == True{} : Bool}; hU))
        case Inr{bb}:
          se.rtor.kept.inb(rs, x, meta, st1, st2, c, t, mp, rm2, hle, hh,
            se.rtin.kept(SBR.sbr.Rts(), x, meta, st1, st2, c, 0n, hle, hrc, hkB, hrB, bb))

def se.env_rooted.kept.item(+x: Hp.Cx, +meta: Mc.Img.Trie, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +r: Nat, +t: Bk.Term,
  +rs: List<&2, Hp.Rt>,
  +E1: {Lg.St.reg(st1, r) == Lg.St.reg(st2, r) : U32},
  p: se.RtOr(rs, st2, Lg.St.reg(st1, r), t) & {SS.V.held.at(x, meta, st2, Lg.St.reg(st1, r), 0n, t) == True{} : Bool},
  -B: Type, q: B) ->
  se.RtOr(rs, st2, Lg.St.reg(st2, r), t) & ({SS.V.held.at(x, meta, st2, Lg.St.reg(st2, r), 0n, t) == True{} : Bool} & B):
  (hin2, +hh2) = p
  ((%E1 : se.RtOr(rs, st2, _, t); hin2),
    ((%E1 : {SS.V.held.at(x, meta, st2, _, 0n, t) == True{} : Bool}; hh2), q))

def se.env_rooted.kept(es: List<&2, SS.EnvItem>, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat,
  +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L1: List<&2, U32>, +nr: Nat, +ws: List<&2, Nat>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +mp: VM.MetaPrimOk(x, meta), +rm2: VM.RefMetaOk(x, meta, Lg.St.cells(st2)),
  +hh1: {SS.CgH(x, meta, nregs, st1, L1, rs, sp, fs, []) == True{} : Bool},
  +hfb: {SS.FrameBelow(st1, st2, nr, ws) == True{} : Bool},
  +hdisj: {se.disj_list(SS.EnvItems.regs(es), ws) == True{} : Bool},
  +hlt: {se.regs_lt(SS.EnvItems.regs(es), nr) == True{} : Bool},
  +hk: {SS.Kept(st1, st2, rs) == True{} : Bool},
  +hU: {SS.V.held.at(x, meta, st2, Mc.I.lab(Mc.N.unit()), 0n, Bk.Term.Lab{Pg.Program.name.unit()}) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  h: se.EnvRooted(es, st1, rs, x, meta)) -> se.EnvRooted(es, st2, rs, x, meta):
  match es:
    case Nil{}:
      Unit{}
    case Con{SS.EnvItem{+r, _, +t}, +rest}:
      (hin, hp) = h
      (+hh, hr) = hp
      +hrts = se.cgh.rts(x, meta, nregs, st1, L1, rs, sp, fs, [], hh1)
      +hle = se.kept.hle(st1, st2, rs, hk)
      +hka = K.bool.and_l(Hp.Agree(Hp.Rts.cells(rs, st1), SS.KCells(Lg.St.cells(st1)), SS.KCells(Lg.St.cells(st2))),
        U32.is_le(Lg.St.next(st1), Lg.St.next(st2)), hk)
      +E = se.frame_below.reg(st1, st2, nr, ws, r, hfb,
        K.bool.and_l(Nat.is_lt(r, nr), se.regs_lt(SS.EnvItems.regs(rest), nr), hlt),
        K.bool.not_t(K.Has(ws, r), K.bool.and_l(Bool.not(K.Has(ws, r)), se.disj_list(SS.EnvItems.regs(rest), ws), hdisj)))
      +E1 = Equal.sym(U32, Lg.St.reg(st2, r), Lg.St.reg(st1, r), E)
      +c = Lg.St.reg(st1, r)
      +hrc = K.bool.and_r(Hp.V.is(SS.V.at(x, meta, st1, c, 0n), t), Hp.V.rc(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c, 0n), hh)
      se.env_rooted.kept.item(x, meta, st1, st2, r, t, rs, E1,
        se.rtor.kept(rs, x, meta, st1, st2, c, t, mp, rm2, hle, hrc, hka, hrts, hh, hU,
          SBR.sbr.kept(x, meta, nregs, st1, st2, L1, rs, sp, fs, hh1, hag), SBR.sbr.rts(x, meta, nregs, st1, L1, rs, sp, fs, hh1), hin),
        se.EnvRooted(rest, st2, rs, x, meta),
        se.env_rooted.kept(rest, x, meta, nregs, st1, st2, L1, nr, ws, rs, sp, fs, mp, rm2, hh1, hfb,
          K.bool.and_r(Bool.not(K.Has(ws, r)), se.disj_list(SS.EnvItems.regs(rest), ws), hdisj),
          K.bool.and_r(Nat.is_lt(r, nr), se.regs_lt(SS.EnvItems.regs(rest), nr), hlt), hk, hU, hag, hr))

def se.kept.trans(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +st3: Cr.Cir.State,
  +L1: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh1: {SS.CgH(x, meta, nregs, st1, L1, rs, sp, fs, []) == True{} : Bool},
  +h12: {SS.Kept(st1, st2, rs) == True{} : Bool},
  +h23: {SS.Kept(st2, st3, rs) == True{} : Bool}) -> {SS.Kept(st1, st3, rs) == True{} : Bool}:
  +hrts = se.cgh.rts(x, meta, nregs, st1, L1, rs, sp, fs, [], hh1)
  +hle = se.kept.hle(st1, st2, rs, h12)
  +k1 = SS.KCells(Lg.St.cells(st1))
  +k2 = SS.KCells(Lg.St.cells(st2))
  +k3 = SS.KCells(Lg.St.cells(st3))
  +n1 = Lg.St.next(st1)
  +n2 = Lg.St.next(st2)
  +n3 = Lg.St.next(st3)
  +a12 = K.bool.and_l(Hp.Agree(Hp.Rts.cells(rs, st1), k1, k2), U32.is_le(n1, n2), h12)
  +l12 = K.bool.and_r(Hp.Agree(Hp.Rts.cells(rs, st1), k1, k2), U32.is_le(n1, n2), h12)
  +a23 = K.bool.and_l(Hp.Agree(Hp.Rts.cells(rs, st2), k2, k3), U32.is_le(n2, n3), h23)
  +l23 = K.bool.and_r(Hp.Agree(Hp.Rts.cells(rs, st2), k2, k3), U32.is_le(n2, n3), h23)
  +Er = se.rts_cells.kept(rs, x, meta, st1, st2, hle, a12, hrts)
  +a23b : {Hp.Agree(Hp.Rts.cells(rs, st1), k2, k3) == True{} : Bool} =
    (%Er : {Hp.Agree(_, k2, k3) == True{} : Bool}; a23)
  K.bool.and_i(Hp.Agree(Hp.Rts.cells(rs, st1), k1, k3), U32.is_le(n1, n3),
    Hp.agree.trans(Hp.Rts.cells(rs, st1), k1, k2, k3, a12, a23b), LgP.lg.u32.le_trans(n1, n2, n3, l12, l23))

# kept.trans with the Rts of the roots at st1 given directly
def se.kept.trans_r(+x: Hp.Cx, +meta: Mc.Img.Trie, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +st3: Cr.Cir.State,
  +rs: List<&2, Hp.Rt>,
  +hrts: {SS.Rts(rs, x, meta, st1) == True{} : Bool},
  +h12: {SS.Kept(st1, st2, rs) == True{} : Bool},
  +h23: {SS.Kept(st2, st3, rs) == True{} : Bool}) -> {SS.Kept(st1, st3, rs) == True{} : Bool}:
  +hle = se.kept.hle(st1, st2, rs, h12)
  +k1 = SS.KCells(Lg.St.cells(st1))
  +k2 = SS.KCells(Lg.St.cells(st2))
  +k3 = SS.KCells(Lg.St.cells(st3))
  +n1 = Lg.St.next(st1)
  +n2 = Lg.St.next(st2)
  +n3 = Lg.St.next(st3)
  +a12 = K.bool.and_l(Hp.Agree(Hp.Rts.cells(rs, st1), k1, k2), U32.is_le(n1, n2), h12)
  +l12 = K.bool.and_r(Hp.Agree(Hp.Rts.cells(rs, st1), k1, k2), U32.is_le(n1, n2), h12)
  +a23 = K.bool.and_l(Hp.Agree(Hp.Rts.cells(rs, st2), k2, k3), U32.is_le(n2, n3), h23)
  +l23 = K.bool.and_r(Hp.Agree(Hp.Rts.cells(rs, st2), k2, k3), U32.is_le(n2, n3), h23)
  +Er = se.rts_cells.kept(rs, x, meta, st1, st2, hle, a12, hrts)
  +a23b : {Hp.Agree(Hp.Rts.cells(rs, st1), k2, k3) == True{} : Bool} =
    (%Er : {Hp.Agree(_, k2, k3) == True{} : Bool}; a23)
  K.bool.and_i(Hp.Agree(Hp.Rts.cells(rs, st1), k1, k3), U32.is_le(n1, n3),
    Hp.agree.trans(Hp.Rts.cells(rs, st1), k1, k2, k3, a12, a23b), LgP.lg.u32.le_trans(n1, n2, n3, l12, l23))

# the Rts of the tail of the roots
def se.rts.tail(rt: Hp.Rt, +rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State,
  +h: {SS.Rts(Con{rt, rs}, x, meta, st) == True{} : Bool}) -> {SS.Rts(rs, x, meta, st) == True{} : Bool}:
  match rt:
    case Hp.Rt{+c, +d, +t}:
      K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) &&
        Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && SS.V.held.at(x, meta, st, c, d, t),
        SS.Rts(rs, x, meta, st), h)

def se.tr.regs_set_len(+rs: List<&2, U32>, +i: Nat, +v: U32) ->
  {List.length(&2, U32, List.set(&2, U32, rs, i, v)) == List.length(&2, U32, rs) : Nat}:
  match rs i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.set(&2, U32, rest, p, v)),
        List.length(&2, U32, rest), se.tr.regs_set_len(rest, p, v))

def se.tr.regs_set_hit(rs: List<&2, U32>, i: Nat, +v: U32,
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
      se.tr.regs_set_hit(rest, p, v, h)

def se.tr.regs_set_miss(rs: List<&2, U32>, i: Nat, j: Nat, +v: U32,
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
      se.tr.regs_set_miss(rest, ip, jp, v, hne)

def se.tr.st_set_reg_hit(+st: Cr.Cir.State, +i: Nat, +v: U32,
  +h: {Nat.is_lt(i, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.St.reg(Lg.St.set(st, i, v), i) == v : U32}:
  match st:
    case Cr.Cir.State{regs, _, _, _, _, _, _, _, _, _, _}:
      Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0),
        List.get(&2, U32, List.set(&2, U32, regs, i, v), i), Some{v}, se.tr.regs_set_hit(regs, i, v, h))

def se.tr.st_set_reg_miss(+st: Cr.Cir.State, +i: Nat, +j: Nat, +v: U32,
  +hne: {Nat.is_eq(i, j) == False{} : Bool}) ->
  {Lg.St.reg(Lg.St.set(st, i, v), j) == Lg.St.reg(st, j) : U32}:
  match st:
    case Cr.Cir.State{regs, _, _, _, _, _, _, _, _, _, _}:
      Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0),
        List.get(&2, U32, List.set(&2, U32, regs, i, v), j), List.get(&2, U32, regs, j),
        se.tr.regs_set_miss(regs, i, j, v, hne))

def se.tr.with_regs(st: Cr.Cir.State, regs2: List<&2, U32>) -> Cr.Cir.State:
  match st:
    case Cr.Cir.State{_, cells, free, next, first, image, pages, limit, input, out, outn}:
      Cr.Cir.State{regs2, cells, free, next, first, image, pages, limit, input, out, outn}

def se.tr.fix_with_regs(+x: Hp.Cx, +meta: Mc.Img.Trie, +n1: Nat, +n2: Nat, st: Cr.Cir.State,
  +regs2: List<&2, U32>, +hn2: {Nat.is_le(n2, List.length(&2, U32, regs2)) == True{} : Bool},
  +hf: {SS.Fix(x, meta, n1, st) == True{} : Bool}) ->
  {SS.Fix(x, meta, n2, se.tr.with_regs(st, regs2)) == True{} : Bool}:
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

def se.tr.all_own_eq(cs: List<&2, U32>, +x: Hp.Cx, +s1: Cr.Cir.State, +s2: Cr.Cir.State,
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
        Hp.V.all.own(rest, x, s2), Hp.V.all.own(rest, x, s1), se.tr.all_own_eq(rest, x, s1, s2, en))

def se.tr.part_of_eq(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +L: List<&2, U32>,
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
        Hp.V.all.own(all, x, s2), Hp.V.all.own(all, x, s1), se.tr.all_own_eq(all, x, s1, s2, en))

def se.tr.all_in_eq(ps: List<&2, U32>, +x: Hp.Cx, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +L: List<&2, U32>,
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
        Hp.V.all.in(rest, x, s2, L), Hp.V.all.in(rest, x, s1, L), se.tr.all_in_eq(rest, x, s1, s2, L, ec))

def se.tr.clo_eq(cs: List<&2, U32>, +x: Hp.Cx, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +L: List<&2, U32>,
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
        se.tr.all_in_eq(Hp.Ptrs(Lg.St.cells(s1), c), x, s1, s2, L, ec)) :
        {(_ && Hp.Clo.go(rest, x, s2, L)) ==
         (Hp.V.all.in(Hp.Ptrs(Lg.St.cells(s1), c), x, s1, L) && Hp.Clo.go(rest, x, s1, L)) : Bool}
      Equal.cong(Bool, Bool, z => Hp.V.all.in(Hp.Ptrs(Lg.St.cells(s1), c), x, s1, L) && z,
        Hp.Clo.go(rest, x, s2, L), Hp.Clo.go(rest, x, s1, L), se.tr.clo_eq(rest, x, s1, s2, L, ec))

def se.tr.held_at_eq(+x: Hp.Cx, +meta: Mc.Img.Trie, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32}) ->
  {SS.V.held.at(x, meta, s2, c, d, t) == SS.V.held.at(x, meta, s1, c, d, t) : Bool}:
  %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), ec) :
    {(Hp.V.is(SS.V.tm(U32.to_nat(Lg.St.next(s2)), x, meta, _, c, d), t) && Hp.V.rc(U32.to_nat(Lg.St.next(s2)), _, c, d)) ==
     SS.V.held.at(x, meta, s1, c, d, t) : Bool}
  %Equal.sym(U32, Lg.St.next(s2), Lg.St.next(s1), en) :
    {(Hp.V.is(SS.V.tm(U32.to_nat(_), x, meta, Lg.St.cells(s1), c, d), t) && Hp.V.rc(U32.to_nat(_), Lg.St.cells(s1), c, d)) ==
     SS.V.held.at(x, meta, s1, c, d, t) : Bool}
  {==}

def se.tr.rts_eq(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, +s1: Cr.Cir.State, +s2: Cr.Cir.State,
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
        se.tr.held_at_eq(x, meta, s1, s2, c, d, t, ec, en)) :
        {(((U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, Lg.St.next(s1))) || Hp.V.img(x, Lg.St.cells(s1), c)) &&
          Cr.Cir.is_cell(c, Lg.St.image(s1), Lg.St.first(s1), Lg.St.next(s1)) &&
          _ && SS.Rts(rest, x, meta, s2)) ==
         SS.Rts(Con{Hp.Rt{c, d, t}, rest}, x, meta, s1) : Bool}
      Equal.cong(Bool, Bool,
        z => (Hp.V.own(x, s1, c) || Hp.V.img(x, Lg.St.cells(s1), c)) &&
             Cr.Cir.is_cell(c, Lg.St.image(s1), Lg.St.first(s1), Lg.St.next(s1)) &&
             SS.V.held.at(x, meta, s1, c, d, t) && z,
        SS.Rts(rest, x, meta, s2), SS.Rts(rest, x, meta, s1), se.tr.rts_eq(rest, x, meta, s1, s2, ec, en, eim, efi))

def se.tr.frame_b_eq(k: A.FK, +x: Hp.Cx, +meta: Mc.Img.Trie, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +c: U32, +b: Bk.Term,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32}) ->
  {SS.V.frame.b(k, x, meta, s2, c, b) == SS.V.frame.b(k, x, meta, s1, c, b) : Bool}:
  match k:
    case A.FK.rwt{}:
      se.tr.held_at_eq(x, meta, s1, s2, c, 0n, b, ec, en)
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

def se.tr.frame_eq(+x: Hp.Cx, +meta: Mc.Img.Trie, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +c: U32, fr: A.AF,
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
        se.tr.held_at_eq(x, meta, s1, s2, Hp.Fd(2n, m1, c), Hp.V.FK.depth(kind), a, ec, en)) :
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
        se.tr.frame_b_eq(kind, x, meta, s1, s2, Hp.Fd(3n, m1, c), b, ec, en))

def se.tr.frs_go_eq(fs: List<&2, A.AF>, +x: Hp.Cx, +meta: Mc.Img.Trie, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +c: U32,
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
        se.tr.frame_eq(x, meta, s1, s2, c, fr, ec, en)) :
        {(Hp.V.own(x, s1, c) && Cr.Cir.is_cell(c, Lg.St.image(s1), Lg.St.first(s1), Lg.St.next(s1)) &&
          _ && SS.Frs.go(rest, x, meta, s2, Hp.Fd(1n, m1, c))) ==
         SS.Frs.go(Con{fr, rest}, x, meta, s1, c) : Bool}
      Equal.cong(Bool, Bool,
        z => Hp.V.own(x, s1, c) && Cr.Cir.is_cell(c, Lg.St.image(s1), Lg.St.first(s1), Lg.St.next(s1)) &&
             SS.V.frame(x, meta, s1, c, fr) && z,
        SS.Frs.go(rest, x, meta, s2, Hp.Fd(1n, m1, c)),
        SS.Frs.go(rest, x, meta, s1, Hp.Fd(1n, m1, c)),
        se.tr.frs_go_eq(rest, x, meta, s1, s2, Hp.Fd(1n, m1, c), ec, en, eim, efi))

def se.tr.chs_go_eq(as: List<&2, A.Ag>, +x: Hp.Cx, +meta: Mc.Img.Trie, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +c: U32,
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
        se.tr.held_at_eq(x, meta, s1, s2, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag), ec, en)) :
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
        se.tr.chs_go_eq(rest, x, meta, s1, s2, Hp.Fd(1n, m1, c), ec, en, eim, efi))

def se.tr.chs_all_eq(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +meta: Mc.Img.Trie, +s1: Cr.Cir.State, +s2: Cr.Cir.State,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32},
  +eim: {Lg.St.image(s2) == Lg.St.image(s1) : U32}, +efi: {Lg.St.first(s2) == Lg.St.first(s1) : U32}) ->
  {SS.Chs.all(chs, x, meta, s2) == SS.Chs.all(chs, x, meta, s1) : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, rest}:
      %Equal.sym(Bool, SS.Chs.go(as, x, meta, s2, c), SS.Chs.go(as, x, meta, s1, c),
        se.tr.chs_go_eq(as, x, meta, s1, s2, c, ec, en, eim, efi)) :
        {(_ && SS.Chs.all(rest, x, meta, s2)) == (SS.Chs.go(as, x, meta, s1, c) && SS.Chs.all(rest, x, meta, s1)) : Bool}
      Equal.cong(Bool, Bool, z => SS.Chs.go(as, x, meta, s1, c) && z,
        SS.Chs.all(rest, x, meta, s2), SS.Chs.all(rest, x, meta, s1),
        se.tr.chs_all_eq(rest, x, meta, s1, s2, ec, en, eim, efi))

def se.tr.cells_ptrs_eq(ps: List<&2, U32>, +s1: Cr.Cir.State, +s2: Cr.Cir.State,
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
        Hp.V.cells.ptrs(rest, s2), Hp.V.cells.ptrs(rest, s1), se.tr.cells_ptrs_eq(rest, s1, s2, ec, en))

def se.tr.rts_cells_eq(rs: List<&2, Hp.Rt>, +s1: Cr.Cir.State, +s2: Cr.Cir.State,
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
        Hp.Rts.cells(rest, s2), Hp.Rts.cells(rest, s1), se.tr.rts_cells_eq(rest, s1, s2, ec, en))

def se.tr.frs_cells_eq(fs: List<&2, A.AF>, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +c: U32,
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
        se.tr.cells_ptrs_eq(Hp.Ptrs(m1, c), s1, s2, ec, en)) :
        {Con{c, List.append(&2, U32, _, Hp.Frs.cells(rest, s2, Hp.Fd(1n, m1, c)))} ==
         Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), s1), Hp.Frs.cells(rest, s1, Hp.Fd(1n, m1, c)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>,
        z => Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), s1), z)},
        Hp.Frs.cells(rest, s2, Hp.Fd(1n, m1, c)), Hp.Frs.cells(rest, s1, Hp.Fd(1n, m1, c)),
        se.tr.frs_cells_eq(rest, s1, s2, Hp.Fd(1n, m1, c), ec, en))

def se.tr.chs_cells_go_eq(as: List<&2, A.Ag>, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +c: U32,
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
        se.tr.cells_ptrs_eq(Hp.Ptrs(m1, c), s1, s2, ec, en)) :
        {Con{c, List.append(&2, U32, _, Hp.Chs.cells.go(rest, s2, Hp.Fd(1n, m1, c)))} ==
         Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), s1), Hp.Chs.cells.go(rest, s1, Hp.Fd(1n, m1, c)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>,
        z => Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), s1), z)},
        Hp.Chs.cells.go(rest, s2, Hp.Fd(1n, m1, c)), Hp.Chs.cells.go(rest, s1, Hp.Fd(1n, m1, c)),
        se.tr.chs_cells_go_eq(rest, s1, s2, Hp.Fd(1n, m1, c), ec, en))

def se.tr.chs_cells_eq(chs: List<&2, Hp.Ch>, +s1: Cr.Cir.State, +s2: Cr.Cir.State,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32}) ->
  {Hp.Chs.cells(chs, s2) == Hp.Chs.cells(chs, s1) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, rest}:
      %Equal.sym(List<&2, U32>, Hp.Chs.cells.go(as, s2, c), Hp.Chs.cells.go(as, s1, c),
        se.tr.chs_cells_go_eq(as, s1, s2, c, ec, en)) :
        {List.append(&2, U32, _, Hp.Chs.cells(rest, s2)) ==
         List.append(&2, U32, Hp.Chs.cells.go(as, s1, c), Hp.Chs.cells(rest, s1)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.cells.go(as, s1, c), z),
        Hp.Chs.cells(rest, s2), Hp.Chs.cells(rest, s1), se.tr.chs_cells_eq(rest, s1, s2, ec, en))

def se.tr.vheld_eq(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32}) ->
  {SS.V.held(s2, rs, sp, fs, chs) == SS.V.held(s1, rs, sp, fs, chs) : List<&2, U32>}:
  %Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, s2), Hp.Rts.cells(rs, s1), se.tr.rts_cells_eq(rs, s1, s2, ec, en)) :
    {List.append(&2, U32, _, List.append(&2, U32, Hp.Frs.cells(fs, s2, sp), Hp.Chs.cells(chs, s2))) ==
     SS.V.held(s1, rs, sp, fs, chs) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, Hp.Frs.cells(fs, s2, sp), Hp.Frs.cells(fs, s1, sp), se.tr.frs_cells_eq(fs, s1, s2, sp, ec, en)) :
    {List.append(&2, U32, Hp.Rts.cells(rs, s1), List.append(&2, U32, _, Hp.Chs.cells(chs, s2))) ==
     SS.V.held(s1, rs, sp, fs, chs) : List<&2, U32>}
  Equal.cong(List<&2, U32>, List<&2, U32>,
    z => List.append(&2, U32, Hp.Rts.cells(rs, s1), List.append(&2, U32, Hp.Frs.cells(fs, s1, sp), z)),
    Hp.Chs.cells(chs, s2), Hp.Chs.cells(chs, s1), se.tr.chs_cells_eq(chs, s1, s2, ec, en))

def se.tr.cov_eq(+x: Hp.Cx, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ec: {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}, +en: {Lg.St.next(s2) == Lg.St.next(s1) : U32}) ->
  {SS.Cov(x, s2, L, rs, sp, fs, chs) == SS.Cov(x, s1, L, rs, sp, fs, chs) : Bool}:
  +hs1 = SS.V.held(s1, rs, sp, fs, chs)
  %Equal.sym(List<&2, U32>, SS.V.held(s2, rs, sp, fs, chs), hs1, se.tr.vheld_eq(s1, s2, rs, sp, fs, chs, ec, en)) :
    {(Hp.Cov.go(L, Lg.St.cells(s2), _) && Hp.V.all.in(_, x, s2, L) && Nat.is_le(Hp.V.stat(L, Lg.St.cells(s2)), 6144n)) ==
     SS.Cov(x, s1, L, rs, sp, fs, chs) : Bool}
  %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), ec) :
    {(Hp.Cov.go(L, _, hs1) && Hp.V.all.in(hs1, x, s2, L) && Nat.is_le(Hp.V.stat(L, _), 6144n)) ==
     SS.Cov(x, s1, L, rs, sp, fs, chs) : Bool}
  Equal.cong(Bool, Bool,
    z => Hp.Cov.go(L, Lg.St.cells(s1), hs1) && z && Nat.is_le(Hp.V.stat(L, Lg.St.cells(s1)), 6144n),
    Hp.V.all.in(hs1, x, s2, L), Hp.V.all.in(hs1, x, s1, L), se.tr.all_in_eq(hs1, x, s1, s2, L, ec))

def se.tr.cgh_with_regs(+x: Hp.Cx, +meta: Mc.Img.Trie, +n1: Nat, +n2: Nat, st: Cr.Cir.State,
  +regs2: List<&2, U32>, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hn2: {Nat.is_le(n2, List.length(&2, U32, regs2)) == True{} : Bool},
  +hh: {SS.CgH(x, meta, n1, st, L, rs, sp, fs, chs) == True{} : Bool}) ->
  {SS.CgH(x, meta, n2, se.tr.with_regs(st, regs2), L, rs, sp, fs, chs) == True{} : Bool}:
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
        se.tr.part_of_eq(Hp.Free.list(U32.to_nat(next), cells, free), x, s1, s2, L, {==}), hpt1)
      +hc3 = Equal.trans(Bool, Hp.Clo(x, s2, L), Hp.Clo(x, s1, L), True{},
        se.tr.clo_eq(L, x, s1, s2, L, {==}), hc3_1)
      +hc4 = Equal.trans(Bool, SS.Rts(rs, x, meta, s2), SS.Rts(rs, x, meta, s1), True{},
        se.tr.rts_eq(rs, x, meta, s1, s2, {==}, {==}, {==}, {==}), hc4_1)
      +hc5 = Equal.trans(Bool, SS.Frs(fs, x, meta, s2, sp), SS.Frs(fs, x, meta, s1, sp), True{},
        Equal.cong(Bool, Bool, z => z && Hp.V.nodup(Hp.Frs.nodes(fs, cells, sp)),
          SS.Frs.go(fs, x, meta, s2, sp), SS.Frs.go(fs, x, meta, s1, sp),
          se.tr.frs_go_eq(fs, x, meta, s1, s2, sp, {==}, {==}, {==}, {==})), hc5_1)
      +hc6 = Equal.trans(Bool, SS.Chs(chs, x, meta, s2), SS.Chs(chs, x, meta, s1), True{},
        Equal.cong(Bool, Bool, z => z && Hp.V.nodup(Hp.Chs.nodes(chs, cells)),
          SS.Chs.all(chs, x, meta, s2), SS.Chs.all(chs, x, meta, s1),
          se.tr.chs_all_eq(chs, x, meta, s1, s2, {==}, {==}, {==}, {==})), hc6_1)
      +hc7 = Equal.trans(Bool, SS.Cov(x, s2, L, rs, sp, fs, chs), SS.Cov(x, s1, L, rs, sp, fs, chs), True{},
        se.tr.cov_eq(x, s1, s2, L, rs, sp, fs, chs, {==}, {==}), hc7_1)
      +hrm2 = K.bool.and_i(Hp.Part(x, s2, L), SS.Fix(x, meta, n2, s2), hpt2,
        se.tr.fix_with_regs(x, meta, n1, n2, s1, regs2, hn2, hfx))
      K.bool.and_i(rm2 && c2 && Hp.Clo(x, s2, L) && SS.Rts(rs, x, meta, s2) && SS.Frs(fs, x, meta, s2, sp) && SS.Chs(chs, x, meta, s2), SS.Cov(x, s2, L, rs, sp, fs, chs),
        K.bool.and_i(rm2 && c2 && Hp.Clo(x, s2, L) && SS.Rts(rs, x, meta, s2) && SS.Frs(fs, x, meta, s2, sp), SS.Chs(chs, x, meta, s2),
          K.bool.and_i(rm2 && c2 && Hp.Clo(x, s2, L) && SS.Rts(rs, x, meta, s2), SS.Frs(fs, x, meta, s2, sp),
            K.bool.and_i(rm2 && c2 && Hp.Clo(x, s2, L), SS.Rts(rs, x, meta, s2),
              K.bool.and_i(rm2 && c2, Hp.Clo(x, s2, L),
                K.bool.and_i(rm2, c2, hrm2, hc2), hc3), hc4), hc5), hc6), hc7)

def se.tr.cgh_nregs(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, st: Cr.Cir.State, +L: List<&2, U32>,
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

def se.tr.cgh_set(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, st: Cr.Cir.State, +r: Nat, +v: U32,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, chs) == True{} : Bool}) ->
  {SS.CgH(x, meta, nregs, Lg.St.set(st, r, v), L, rs, sp, fs, chs) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s1 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      +hn = se.tr.cgh_nregs(x, meta, nregs, s1, L, rs, sp, fs, chs, hh)
      +hn2 : {Nat.is_le(nregs, List.length(&2, U32, List.set(&2, U32, regs, r, v))) == True{} : Bool} =
        %Equal.sym(Nat, List.length(&2, U32, List.set(&2, U32, regs, r, v)), List.length(&2, U32, regs),
          se.tr.regs_set_len(regs, r, v)) : {Nat.is_le(nregs, _) == True{} : Bool}
        hn
      se.tr.cgh_with_regs(x, meta, nregs, nregs, s1, List.set(&2, U32, regs, r, v), L, rs, sp, fs, chs, hn2, hh)

def se.tr.same_fixed_set_r(+st0: Cr.Cir.State, s: Cr.Cir.State, +r: Nat, +v: U32,
  +h: {SS.SameFixed(st0, s) == True{} : Bool}) -> {SS.SameFixed(st0, Lg.St.set(s, r, v)) == True{} : Bool}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def se.tr.img_agree_set_r(+x: Hp.Cx, +c0: Cr.Cir.Cells, s: Cr.Cir.State, +r: Nat, +v: U32,
  +h: {I.ImgOK.agree(x, c0, Lg.St.cells(s)) == True{} : Bool}) -> {I.ImgOK.agree(x, c0, Lg.St.cells(Lg.St.set(s, r, v))) == True{} : Bool}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def se.tr.memok_set_r(+x: Hp.Cx, +st0: Cr.Cir.State, s: Cr.Cir.State, +r: Nat, +v: U32, +L: List<&2, U32>, bd: SS.Bound,
  +h: {SS.MemOk(x, st0, s, L, bd) == True{} : Bool}) -> {SS.MemOk(x, st0, Lg.St.set(s, r, v), L, bd) == True{} : Bool}:
  match s bd:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} SS.Bound.any{}:
      h
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} SS.Bound.fin{_, _, _}:
      h

# =============================================================================
# Section 3c: DecSS / ret_val helpers
# =============================================================================

def se.bdle_zero(+x: Hp.Cx, bd: SS.Bound) -> BdLe(x, 0n, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      se.nat_le_zero(I.Cells.bytes(Hp.Cx.fi(x), cap))

# =============================================================================
# Section 8: the image facts that the routine premises take (MetaPrimOk,
# RefMetaOk, Hp.ImgOK.cg), moved along ImgOK.agree
# =============================================================================

def se.hic.cellf(+rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +c: U32, +a0: U32, +a2: U32, +a3: U32) -> Bool:
  U32.is_eq(a0, Hp.Fd(0n, m0, c)) && U32.is_eq(a2, Hp.Fd(2n, m0, c)) &&
    Hp.ImgOK.snap.f3(U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m0, c), Mc.K.free()), rq && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()),
      meta, a3, Hp.Fd(3n, m0, c), Hp.V.img.at(Hp.Cx.img(x), c))

def se.hic.cell(+rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +hs: {Hp.ImgOK.snap.cell(rq, x, meta, m0, m, c) == True{} : Bool},
  +ha: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.ImgOK.snap.cell(rq, x, meta, m0, m2, c) == True{} : Bool}:
  +a01 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), ha)
  +q3 = K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), ha)
  +q0 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), a01)
  +q2 = K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), a01)
  +e0 = Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), se.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), q0))
  +e2 = Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), se.u32_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), q2))
  +e3 = Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), se.u32_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), q3))
  %e0 : {se.hic.cellf(rq, x, meta, m0, c, _, Hp.Fd(2n, m2, c), Hp.Fd(3n, m2, c)) == True{} : Bool}
  %e2 : {se.hic.cellf(rq, x, meta, m0, c, Hp.Fd(0n, m, c), _, Hp.Fd(3n, m2, c)) == True{} : Bool}
  %e3 : {se.hic.cellf(rq, x, meta, m0, c, Hp.Fd(0n, m, c), Hp.Fd(2n, m, c), _) == True{} : Bool}
  hs

def se.hic.go(n: Nat, +c: U32, +rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hs: {Hp.ImgOK.snap.go(n, c, rq, x, meta, m0, m) == True{} : Bool},
  +ha: {I.ImgOK.agree.go(n, c, m, m2) == True{} : Bool}) ->
  {Hp.ImgOK.snap.go(n, c, rq, x, meta, m0, m2) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+j):
      K.bool.and_i(Hp.ImgOK.snap.cell(rq, x, meta, m0, m2, c), Hp.ImgOK.snap.go(j, U32.inc(c), rq, x, meta, m0, m2),
        se.hic.cell(rq, x, meta, m0, m, m2, c,
          K.bool.and_l(Hp.ImgOK.snap.cell(rq, x, meta, m0, m, c), Hp.ImgOK.snap.go(j, U32.inc(c), rq, x, meta, m0, m), hs),
          K.bool.and_l(Hp.V.same(m, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m, m2), ha)),
        se.hic.go(j, U32.inc(c), rq, x, meta, m0, m, m2,
          K.bool.and_r(Hp.ImgOK.snap.cell(rq, x, meta, m0, m, c), Hp.ImgOK.snap.go(j, U32.inc(c), rq, x, meta, m0, m), hs),
          K.bool.and_r(Hp.V.same(m, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m, m2), ha)))

# 307 <= im, from RefMetaOk
def se.hic.im307(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +rm: VM.RefMetaOk(x, meta, m)) ->
  {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool}:
  K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)), VM.TblF3Low(25n, Mc.I.table(), m),
    K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && VM.TblF3Low(25n, Mc.I.table(), m), VM.RefMetaOk.go(Hp.Cx.img(x), x, meta, m, 0n), rm))

def se.hic.agree_w(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hic: {Hp.ImgOK.cgw(x, meta, m) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, m, m2) == True{} : Bool}) ->
  {Hp.ImgOK.cgw(x, meta, m2) == True{} : Bool}:
  +m0 = Hp.ImgOK.img0(x)
  +n2 = Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)
  +p = I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) && I.ImgOK.agree.go(n2, Mc.I.book(), m, m2)
  +hag2 = {(%I.ImgOK.agree.eq(x, m, m2) : {_ == True{} : Bool}; hag) : {U32.is_lt(Hp.Cx.im(x), 307) || p == True{} : Bool}}
  +hic2 = {(%Hp.ImgOK.cgw.eq(x, meta, m) : {_ == True{} : Bool}; hic) :
    {Hp.ImgOK.snap.go(282n, 1, True{}, x, meta, m0, m) && Hp.ImgOK.snap.go(n2, Mc.I.book(), True{}, x, meta, m0, m) == True{} : Bool}}
  se.dc.or_elim(U32.is_lt(Hp.Cx.im(x), 307), p, {Hp.ImgOK.cgw(x, meta, m2) == True{} : Bool}, hag2,
    hlt => K.bool.ff({Hp.ImgOK.cgw(x, meta, m2) == True{} : Bool},
      Equal.trans(Bool, False{}, U32.is_le(307, Hp.Cx.im(x)), True{},
        Equal.sym(Bool, U32.is_le(307, Hp.Cx.im(x)), False{}, RP.pr.u32_lt_not_le(Hp.Cx.im(x), 307, hlt)), h307)),
    ha => (
      +ha12 = K.bool.and_l(I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2), I.ImgOK.agree.go(n2, Mc.I.book(), m, m2), ha)
      +ha3 = K.bool.and_r(I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2), I.ImgOK.agree.go(n2, Mc.I.book(), m, m2), ha)
      +ha1 = K.bool.and_l(I.ImgOK.agree.go(282n, 1, m, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2), ha12)
      +s1 = K.bool.and_l(Hp.ImgOK.snap.go(282n, 1, True{}, x, meta, m0, m), Hp.ImgOK.snap.go(n2, Mc.I.book(), True{}, x, meta, m0, m), hic2)
      +s2 = K.bool.and_r(Hp.ImgOK.snap.go(282n, 1, True{}, x, meta, m0, m), Hp.ImgOK.snap.go(n2, Mc.I.book(), True{}, x, meta, m0, m), hic2)
      {(%Equal.sym(Bool, Hp.ImgOK.cgw(x, meta, m2),
          Hp.ImgOK.snap.go(282n, 1, True{}, x, meta, m0, m2) && Hp.ImgOK.snap.go(n2, Mc.I.book(), True{}, x, meta, m0, m2),
          Hp.ImgOK.cgw.eq(x, meta, m2)) : {_ == True{} : Bool};
        K.bool.and_i(Hp.ImgOK.snap.go(282n, 1, True{}, x, meta, m0, m2), Hp.ImgOK.snap.go(n2, Mc.I.book(), True{}, x, meta, m0, m2),
          se.hic.go(282n, 1, True{}, x, meta, m0, m, m2, s1, ha1),
          se.hic.go(n2, Mc.I.book(), True{}, x, meta, m0, m, m2, s2, ha3))) : {Hp.ImgOK.cgw(x, meta, m2) == True{} : Bool}}))

def se.hic.agree(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hic: {Hp.ImgOK.cg(x, m) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, m, m2) == True{} : Bool}) ->
  {Hp.ImgOK.cg(x, m2) == True{} : Bool}:
  %Equal.sym(Bool, Hp.ImgOK.cg(x, m2), Hp.ImgOK.cgw(x, Hp.CgMeta(Hp.Cx.ds(x)), m2), Hp.ImgOK.cg.eq(x, m2)) : {_ == True{} : Bool}
  se.hic.agree_w(x, Hp.CgMeta(Hp.Cx.ds(x)), m, m2, h307,
    {(%Hp.ImgOK.cg.eq(x, m) : {_ == True{} : Bool}; hic) : {Hp.ImgOK.cgw(x, Hp.CgMeta(Hp.Cx.ds(x)), m) == True{} : Bool}}, hag)

# the three facts, moved from m to m2
def se.g.move(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +rm: VM.RefMetaOk(x, meta, m),
  +hic: {Hp.ImgOK.cg(x, m) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, m, m2) == True{} : Bool},
  -G: Type,
  k: @+rm2:VM.RefMetaOk(x, meta, m2) -> @+hic2:{Hp.ImgOK.cg(x, m2) == True{} : Bool} -> G) -> G:
  k(VM.vm.ref_meta.agree(x, meta, m, m2, rm, hag), se.hic.agree(x, m, m2, se.hic.im307(x, meta, m, rm), hic, hag))

def se.g.agree(+x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State,
  +hsa: {SS.SameFixed(st0, st) && I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)) == True{} : Bool}) ->
  {I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)) == True{} : Bool}:
  K.bool.and_r(SS.SameFixed(st0, st), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)), hsa)

def se.g.rm(+x: Hp.Cx, +meta: Mc.Img.Trie, +st0: Cr.Cir.State, +st: Cr.Cir.State,
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(st0)),
  +hsa: {SS.SameFixed(st0, st) && I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)) == True{} : Bool}) ->
  VM.RefMetaOk(x, meta, Lg.St.cells(st)):
  VM.vm.ref_meta.agree(x, meta, Lg.St.cells(st0), Lg.St.cells(st), rm0, se.g.agree(x, st0, st, hsa))

def se.g.ic(+x: Hp.Cx, +meta: Mc.Img.Trie, +st0: Cr.Cir.State, +st: Cr.Cir.State,
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(st0)),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(st0)) == True{} : Bool},
  +hsa: {SS.SameFixed(st0, st) && I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)) == True{} : Bool}) ->
  {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}:
  se.hic.agree(x, Lg.St.cells(st0), Lg.St.cells(st), se.hic.im307(x, meta, Lg.St.cells(st0), rm0), hic0, se.g.agree(x, st0, st, hsa))


def se.dec.exec(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +r: Nat, +c: U32, +d: Nat, +t: Bk.Term, +bd: SS.Bound,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c, d, t}, rs}, sp, fs, []) == True{} : Bool},
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hdec: DecSS(extra),
  -Q: Cr.Cir.State -> Type,
  k: @+s1:Cr.Cir.State -> se.DecPost(x, meta, nregs, st, L, rs, sp, fs, s1) -> Q(s1)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.dec(r), st, Q):
  t0 = hdec(x, meta, nregs, st, L, rs, sp, fs, r, c, d, t, mp, rm, hic, hh, hr)
  ex = se.exec.of_tot(x, bd, R.Funcs(extra), Mc.M.dec(r), st, 0n,
    s1 => se.DecPost(x, meta, nregs, st, L, rs, sp, fs, s1), se.bdle_zero(x, bd), t0)
  se.exec.wk(x, bd, R.Funcs(extra), Mc.M.dec(r), st,
    s1 => se.DecPost(x, meta, nregs, st, L, rs, sp, fs, s1),
    Q,
    +s1 => q1 => k(s1, q1),
    ex)

def se.decb.cgh(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +s1: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h7: {DecB(x, meta, nregs, st, L, rs, sp, fs, s1, L2) == True{} : Bool}) ->
  {SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) == True{} : Bool}:
  +h = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) && Nat.is_le(R.Stat(s1), R.Stat(st)),
    SS.Kept(st, s1, rs), h7)
  +p0 = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(s1), Lg.St.next(st)),
    Nat.is_le(R.Stat(s1), R.Stat(st)), h)
  +p1 = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L),
    U32.is_eq(Lg.St.next(s1), Lg.St.next(st)), p0)
  +p2 = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)),
    R.Shrunk(L2, L), p1)
  +p3 = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1),
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)), p2)
  K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []), SS.SameFixed(st, s1), p3)

def se.decb.samefixed(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +s1: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h7: {DecB(x, meta, nregs, st, L, rs, sp, fs, s1, L2) == True{} : Bool}) ->
  {SS.SameFixed(st, s1) == True{} : Bool}:
  +h = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) && Nat.is_le(R.Stat(s1), R.Stat(st)),
    SS.Kept(st, s1, rs), h7)
  +p0 = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(s1), Lg.St.next(st)),
    Nat.is_le(R.Stat(s1), R.Stat(st)), h)
  +p1 = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L),
    U32.is_eq(Lg.St.next(s1), Lg.St.next(st)), p0)
  +p2 = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)),
    R.Shrunk(L2, L), p1)
  +p3 = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1),
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)), p2)
  K.bool.and_r(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []), SS.SameFixed(st, s1), p3)

def se.decb.img(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +s1: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h7: {DecB(x, meta, nregs, st, L, rs, sp, fs, s1, L2) == True{} : Bool}) ->
  {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool}:
  +h = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) && Nat.is_le(R.Stat(s1), R.Stat(st)),
    SS.Kept(st, s1, rs), h7)
  +p0 = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(s1), Lg.St.next(st)),
    Nat.is_le(R.Stat(s1), R.Stat(st)), h)
  +p1 = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L),
    U32.is_eq(Lg.St.next(s1), Lg.St.next(st)), p0)
  +p2 = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)),
    R.Shrunk(L2, L), p1)
  K.bool.and_r(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)), p2)

def se.decb.shrunk(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +s1: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h7: {DecB(x, meta, nregs, st, L, rs, sp, fs, s1, L2) == True{} : Bool}) ->
  {R.Shrunk(L2, L) == True{} : Bool}:
  +h = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) && Nat.is_le(R.Stat(s1), R.Stat(st)),
    SS.Kept(st, s1, rs), h7)
  +p0 = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(s1), Lg.St.next(st)),
    Nat.is_le(R.Stat(s1), R.Stat(st)), h)
  +p1 = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L),
    U32.is_eq(Lg.St.next(s1), Lg.St.next(st)), p0)
  K.bool.and_r(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)), R.Shrunk(L2, L), p1)

def se.decb.next(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +s1: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h7: {DecB(x, meta, nregs, st, L, rs, sp, fs, s1, L2) == True{} : Bool}) ->
  {U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) == True{} : Bool}:
  +h = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) && Nat.is_le(R.Stat(s1), R.Stat(st)),
    SS.Kept(st, s1, rs), h7)
  +p0 = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(s1), Lg.St.next(st)),
    Nat.is_le(R.Stat(s1), R.Stat(st)), h)
  K.bool.and_r(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L), U32.is_eq(Lg.St.next(s1), Lg.St.next(st)), p0)

def se.decb.stat(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +s1: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h7: {DecB(x, meta, nregs, st, L, rs, sp, fs, s1, L2) == True{} : Bool}) ->
  {Nat.is_le(R.Stat(s1), R.Stat(st)) == True{} : Bool}:
  +h = K.bool.and_l(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) && Nat.is_le(R.Stat(s1), R.Stat(st)),
    SS.Kept(st, s1, rs), h7)

  K.bool.and_r(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(s1), Lg.St.next(st)),
    Nat.is_le(R.Stat(s1), R.Stat(st)), h)

def se.mem_ok.dec_step(+x: Hp.Cx, +st0: Cr.Cir.State, +st: Cr.Cir.State, +s1: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, bd: SS.Bound,
  +hm: {SS.MemOk(x, st0, st, L, bd) == True{} : Bool},
  +hshr: {R.Shrunk(L2, L) == True{} : Bool},
  +hnx: {U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) == True{} : Bool},
  +hstat: {Nat.is_le(R.Stat(s1), R.Stat(st)) == True{} : Bool}) ->
  {SS.MemOk(x, st0, s1, L2, bd) == True{} : Bool}:
  match bd:
    case SS.Bound.any{}:
      se.nat_le_trans(R.Stat(s1), R.Stat(st), R.Stat(st0), hstat, hm)
    case SS.Bound.fin{_, _, +cap}:
      +p = K.bool.and_l(Nat.is_le(List.length(&2, U32, L), cap) && R.Hw(st0, st, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(st), R.Stat(st0)), hm)
      +hst = K.bool.and_r(Nat.is_le(List.length(&2, U32, L), cap) && R.Hw(st0, st, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(st), R.Stat(st0)), hm)
      +hl = K.bool.and_l(Nat.is_le(List.length(&2, U32, L), cap), R.Hw(st0, st, Hp.Cx.fi(x), cap), p)
      +hw = K.bool.and_r(Nat.is_le(List.length(&2, U32, L), cap), R.Hw(st0, st, Hp.Cx.fi(x), cap), p)
      +hsl = K.bool.and_r(R.Live.sub(L2, L), Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)), hshr)
      +hlen : {Nat.is_le(List.length(&2, U32, L2), cap) == True{} : Bool} =
        se.nat_le_trans(List.length(&2, U32, L2), List.length(&2, U32, L), cap, hsl, hl)
      +en = se.u32_eq_ok(Lg.St.next(s1), Lg.St.next(st), hnx)
      +hw2 : {R.Hw(st0, s1, Hp.Cx.fi(x), cap) == True{} : Bool} =
        (%Equal.sym(U32, Lg.St.next(s1), Lg.St.next(st), en) :
          {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st0)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), cap))) == True{} : Bool}; hw)
      K.bool.and_i(Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(st0, s1, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(s1), R.Stat(st0)),
        K.bool.and_i(Nat.is_le(List.length(&2, U32, L2), cap), R.Hw(st0, s1, Hp.Cx.fi(x), cap), hlen, hw2),
        se.nat_le_trans(R.Stat(s1), R.Stat(st), R.Stat(st0), hstat, hst))

def se.append_cong(-A: Data, xs1: List<&2, A>, xs2: List<&2, A>, ys1: List<&2, A>, ys2: List<&2, A>,
  +ex: {xs1 == xs2 : List<&2, A>}, +ey: {ys1 == ys2 : List<&2, A>}) ->
  {List.append(&2, A, xs1, ys1) == List.append(&2, A, xs2, ys2) : List<&2, A>}:
  Equal.trans(List<&2, A>, List.append(&2, A, xs1, ys1), List.append(&2, A, xs2, ys1),
    List.append(&2, A, xs2, ys2),
    Equal.cong(List<&2, A>, List<&2, A>, z => List.append(&2, A, z, ys1), xs1, xs2, ex),
    Equal.cong(List<&2, A>, List<&2, A>, z => List.append(&2, A, xs2, z), ys1, ys2, ey))

def se.Snoc(args: List<&2, El.Arg>) -> Type:
  match args:
    case Nil{}:
      Unit
    case Con{+a, +rest}:
      &pre:List<&2, El.Arg> -> &last:El.Arg ->
        {Con{a, rest} == List.append(&2, El.Arg, pre, [last]) : List<&2, El.Arg>}

def se.snoc.step(a: El.Arg, b: El.Arg, r: List<&2, El.Arg>, h: se.Snoc(Con{b, r})) ->
  se.Snoc(Con{a, Con{b, r}}):
  (+pre, (+last, eq)) = h
  +eq2 : {Con{a, Con{b, r}} == List.append(&2, El.Arg, Con{a, pre}, [last]) : List<&2, El.Arg>} =
    Equal.cong(List<&2, El.Arg>, List<&2, El.Arg>, z => Con{a, z},
      Con{b, r}, List.append(&2, El.Arg, pre, [last]), eq)
  (Con{a, pre}, (last, eq2))

def se.snoc.go(args: List<&2, El.Arg>) -> se.Snoc(args):
  match args:
    case Nil{}:
      Unit{}
    case Con{+a, +rest}:
      match rest:
        case Nil{}:
          (Nil{}, (a, {==}))
        case Con{+b, +r}:
          se.snoc.step(a, b, r, se.snoc.go(rest))

def se.snoc.pre(a: El.Arg, rest: List<&2, El.Arg>, h: se.Snoc(Con{a, rest})) -> List<&2, El.Arg>:
  (+pre, _) = h
  pre

def se.snoc.last(a: El.Arg, rest: List<&2, El.Arg>, h: se.Snoc(Con{a, rest})) -> El.Arg:
  (+_, (+last, _)) = h
  last

def se.snoc.eq(a: El.Arg, rest: List<&2, El.Arg>, h: se.Snoc(Con{a, rest})) ->
  {Con{a, rest} == List.append(&2, El.Arg, se.snoc.pre(a, rest, h), [se.snoc.last(a, rest, h)]) : List<&2, El.Arg>}:
  (+_, (+_, eq)) = h
  eq

def se.len.snoc(pre: List<&2, El.Arg>, other: El.Arg) ->
  {List.length(&2, El.Arg, List.append(&2, El.Arg, pre, [other])) == 1n+List.length(&2, El.Arg, pre) : Nat}:
  match pre:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z,
        List.length(&2, El.Arg, List.append(&2, El.Arg, rest, [other])),
        1n+List.length(&2, El.Arg, rest), se.len.snoc(rest, other))

def se.arg.term(last: El.Arg) -> Bk.Term:
  match last:
    case El.Arg{_, +t}:
      t

def se.prts.append_last(last: El.Arg, +pre: List<&2, El.Arg>, +st: Cr.Cir.State, +i: Nat) ->
  {SS.ParamRts.go(st, List.append(&2, El.Arg, pre, [last]), i) ==
    List.append(&2, Hp.Rt, SS.ParamRts.go(st, pre, i),
      [Hp.Rt{Lg.St.reg(st, Nat.add(i, List.length(&2, El.Arg, pre))), 0n, se.arg.term(last)}]) : List<&2, Hp.Rt>}:
  match last:
    case El.Arg{+q, +t}:
      match pre:
        case Nil{}:
          +eidx : {Nat.add(i, 0n) == i : Nat} = N.add_zero(i)
          +er : {Lg.St.reg(st, Nat.add(i, 0n)) == Lg.St.reg(st, i) : U32} =
            Equal.cong(Nat, U32, z => Lg.St.reg(st, z), Nat.add(i, 0n), i, eidx)
          +ert : {Hp.Rt{Lg.St.reg(st, i), 0n, t} == Hp.Rt{Lg.St.reg(st, Nat.add(i, 0n)), 0n, t} : Hp.Rt} =
            Equal.cong(U32, Hp.Rt, z => Hp.Rt{z, 0n, t}, Lg.St.reg(st, i), Lg.St.reg(st, Nat.add(i, 0n)), Equal.sym(U32, Lg.St.reg(st, Nat.add(i, 0n)), Lg.St.reg(st, i), er))
          Equal.cong(Hp.Rt, List<&2, Hp.Rt>, z => Con{z, Nil{}},
            Hp.Rt{Lg.St.reg(st, i), 0n, t}, Hp.Rt{Lg.St.reg(st, Nat.add(i, 0n)), 0n, t}, ert)
        case Con{El.Arg{+qa, +ta}, +rest}:
          +ih = se.prts.append_last(El.Arg{q, t}, rest, st, 1n+i)
          +eidx0 : {Nat.add(i, 1n+List.length(&2, El.Arg, rest)) == Nat.add(1n+i, List.length(&2, El.Arg, rest)) : Nat} =
            Equal.trans(Nat, Nat.add(i, 1n+List.length(&2, El.Arg, rest)), 1n+Nat.add(i, List.length(&2, El.Arg, rest)),
              Nat.add(1n+i, List.length(&2, El.Arg, rest)), N.add_succ_r(i, List.length(&2, El.Arg, rest)), {==})
          +er : {Lg.St.reg(st, Nat.add(i, 1n+List.length(&2, El.Arg, rest))) ==
                 Lg.St.reg(st, Nat.add(1n+i, List.length(&2, El.Arg, rest))) : U32} =
            Equal.cong(Nat, U32, z => Lg.St.reg(st, z),
              Nat.add(i, 1n+List.length(&2, El.Arg, rest)), Nat.add(1n+i, List.length(&2, El.Arg, rest)), eidx0)
          +ert : {Hp.Rt{Lg.St.reg(st, Nat.add(1n+i, List.length(&2, El.Arg, rest))), 0n, t} ==
                  Hp.Rt{Lg.St.reg(st, Nat.add(i, 1n+List.length(&2, El.Arg, rest))), 0n, t} : Hp.Rt} =
            Equal.cong(U32, Hp.Rt, z => Hp.Rt{z, 0n, t},
              Lg.St.reg(st, Nat.add(1n+i, List.length(&2, El.Arg, rest))),
              Lg.St.reg(st, Nat.add(i, 1n+List.length(&2, El.Arg, rest))),
              Equal.sym(U32, Lg.St.reg(st, Nat.add(i, 1n+List.length(&2, El.Arg, rest))),
                Lg.St.reg(st, Nat.add(1n+i, List.length(&2, El.Arg, rest))), er))
          +etail : {SS.ParamRts.go(st, List.append(&2, El.Arg, rest, [El.Arg{q, t}]), 1n+i) ==
                    List.append(&2, Hp.Rt, SS.ParamRts.go(st, rest, 1n+i),
                      [Hp.Rt{Lg.St.reg(st, Nat.add(i, 1n+List.length(&2, El.Arg, rest))), 0n, t}]) : List<&2, Hp.Rt>} =
            Equal.trans(List<&2, Hp.Rt>, SS.ParamRts.go(st, List.append(&2, El.Arg, rest, [El.Arg{q, t}]), 1n+i),
              List.append(&2, Hp.Rt, SS.ParamRts.go(st, rest, 1n+i),
                [Hp.Rt{Lg.St.reg(st, Nat.add(1n+i, List.length(&2, El.Arg, rest))), 0n, t}]),
              List.append(&2, Hp.Rt, SS.ParamRts.go(st, rest, 1n+i),
                [Hp.Rt{Lg.St.reg(st, Nat.add(i, 1n+List.length(&2, El.Arg, rest))), 0n, t}]),
              ih,
              Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>,
                z => List.append(&2, Hp.Rt, SS.ParamRts.go(st, rest, 1n+i), z),
                [Hp.Rt{Lg.St.reg(st, Nat.add(1n+i, List.length(&2, El.Arg, rest))), 0n, t}],
                [Hp.Rt{Lg.St.reg(st, Nat.add(i, 1n+List.length(&2, El.Arg, rest))), 0n, t}],
                Equal.cong(Hp.Rt, List<&2, Hp.Rt>, z => Con{z, Nil{}},
                  Hp.Rt{Lg.St.reg(st, Nat.add(1n+i, List.length(&2, El.Arg, rest))), 0n, t},
                  Hp.Rt{Lg.St.reg(st, Nat.add(i, 1n+List.length(&2, El.Arg, rest))), 0n, t}, ert)))
          Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>,
            z => Con{Hp.Rt{Lg.St.reg(st, i), 0n, ta}, z},
            SS.ParamRts.go(st, List.append(&2, El.Arg, rest, [El.Arg{q, t}]), 1n+i),
            List.append(&2, Hp.Rt, SS.ParamRts.go(st, rest, 1n+i),
              [Hp.Rt{Lg.St.reg(st, Nat.add(i, 1n+List.length(&2, El.Arg, rest))), 0n, t}]),
            etail)

def se.nat_lt_via(+i: Nat, +a: Nat, +M: Nat, +hi: {Nat.is_lt(i, a) == True{} : Bool},
  +hle: {Nat.is_le(a, M) == True{} : Bool}) -> {Nat.is_lt(i, M) == True{} : Bool}:
  se.nat_lt_of_succ_le(i, M, se.nat_le_trans(1n+i, a, M, se.nat_succ_le_of_lt(i, a, hi), hle))

def se.nat_lt_res(+a: Nat) -> {Nat.is_lt(1n+a, 7n+a) == True{} : Bool}:
  se.nat_lt_of_succ_le(1n+a, 7n+a, se.nat_le_add_l(5n, 2n+a))

def se.nat_lt_cont(+a: Nat) -> {Nat.is_lt(2n+a, 7n+a) == True{} : Bool}:
  se.nat_lt_of_succ_le(2n+a, 7n+a, se.nat_le_add_l(4n, 3n+a))

def se.nat_ne_of_lt(+a: Nat, +b: Nat, +hlt: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_eq(a, b) == False{} : Bool}:
  K.bool.case(Nat.is_eq(a, b), {Nat.is_eq(a, b) == False{} : Bool},
    +eq =>
      +ele : {Nat.is_le(a, a) == Nat.is_le(b, a) : Bool} =
        Equal.cong(Nat, Bool, z => Nat.is_le(z, a), a, b, K.nat.is_eq_ok(a, b, eq))
      K.bool.ff({Nat.is_eq(a, b) == False{} : Bool},
        se.nat_lt_irrefl_of(a, b, hlt,
          Equal.trans(Bool, Nat.is_le(b, a), Nat.is_le(a, a), True{},
            Equal.sym(Bool, Nat.is_le(a, a), Nat.is_le(b, a), ele), se.nat_le_refl(a)))),
    +hf => hf)

def se.nat_ne_gt(+a: Nat, +b: Nat, +hlt: {Nat.is_lt(b, a) == True{} : Bool}) ->
  {Nat.is_eq(a, b) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(a, b), Nat.is_eq(b, a), False{}, K.nat.is_eq_sym(a, b), se.nat_ne_of_lt(b, a, hlt))

def se.nat_ne_succ_l(a: Nat) -> {Nat.is_eq(1n+a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      se.nat_ne_succ_l(p)

def se.nat_ne_succ_r(a: Nat) -> {Nat.is_eq(a, 1n+a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      se.nat_ne_succ_r(p)

def se.rv.st_set_nregs(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.nregs(Lg.St.set(st, r, v)) == Lg.St.nregs(st) : Nat}:
  match st:
    case Cr.Cir.State{+regs, _, _, _, _, _, _, _, _, _, _}:
      se.tr.regs_set_len(regs, r, v)

def se.rv.img_agree_set_r(+x: Hp.Cx, +c0: Cr.Cir.Cells, s: Cr.Cir.State, +r: Nat, +v: U32,
  +h: {I.ImgOK.agree(x, c0, Lg.St.cells(s)) == True{} : Bool}) -> {I.ImgOK.agree(x, c0, Lg.St.cells(Lg.St.set(s, r, v))) == True{} : Bool}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def se.rv.same_fixed_set_r(+st0: Cr.Cir.State, s: Cr.Cir.State, +r: Nat, +v: U32,
  +h: {SS.SameFixed(st0, s) == True{} : Bool}) -> {SS.SameFixed(st0, Lg.St.set(s, r, v)) == True{} : Bool}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def se.rv.memok_set_r(+x: Hp.Cx, +st0: Cr.Cir.State, s: Cr.Cir.State, +r: Nat, +v: U32, +L: List<&2, U32>, bd: SS.Bound,
  +h: {SS.MemOk(x, st0, s, L, bd) == True{} : Bool}) -> {SS.MemOk(x, st0, Lg.St.set(s, r, v), L, bd) == True{} : Bool}:
  match s bd:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} SS.Bound.any{}:
      h
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} SS.Bound.fin{_, _, _}:
      h

def se.rv.reg_of_regs(+s2: Cr.Cir.State, +s1: Cr.Cir.State, +i: Nat,
  +he: {Lg.St.regs(s2) == Lg.St.regs(s1) : List<&2, U32>}) -> {Lg.St.reg(s2, i) == Lg.St.reg(s1, i) : U32}:
  Equal.trans(U32, Lg.St.reg(s2, i), Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s2), i), 0), Lg.St.reg(s1, i),
    Equal.sym(U32, Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s2), i), 0), Lg.St.reg(s2, i), se.st_reg.regs(s2, i)),
    Equal.trans(U32, Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s2), i), 0),
      Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s1), i), 0), Lg.St.reg(s1, i),
      Equal.cong(List<&2, U32>, U32, z => Maybe.default(&2, U32, List.get(&2, U32, z, i), 0), Lg.St.regs(s2), Lg.St.regs(s1), he),
      se.st_reg.regs(s1, i)))

def se.own_rts.regs_eq(os: List<&2, SS.OwnItem>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +he: {Lg.St.regs(st2) == Lg.St.regs(st) : List<&2, U32>}) ->
  {SS.OwnItems.rts(st2, os) == SS.OwnItems.rts(st, os) : List<&2, Hp.Rt>}:
  match os:
    case Nil{}:
      {==}
    case Con{SS.OwnItem{+r, +t}, +rest}:
      +er = se.rv.reg_of_regs(st2, st, r, he)
      +ert : {Hp.Rt{Lg.St.reg(st2, r), 0n, t} == Hp.Rt{Lg.St.reg(st, r), 0n, t} : Hp.Rt} =
        Equal.cong(U32, Hp.Rt, z => Hp.Rt{z, 0n, t}, Lg.St.reg(st2, r), Lg.St.reg(st, r), er)
      +erl = se.own_rts.regs_eq(rest, st, st2, he)
      Equal.trans(List<&2, Hp.Rt>, Con{Hp.Rt{Lg.St.reg(st2, r), 0n, t}, SS.OwnItems.rts(st2, rest)},
        Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, SS.OwnItems.rts(st2, rest)},
        Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, SS.OwnItems.rts(st, rest)},
        Equal.cong(Hp.Rt, List<&2, Hp.Rt>, z => Con{z, SS.OwnItems.rts(st2, rest)},
          Hp.Rt{Lg.St.reg(st2, r), 0n, t}, Hp.Rt{Lg.St.reg(st, r), 0n, t}, ert),
        Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, z},
          SS.OwnItems.rts(st2, rest), SS.OwnItems.rts(st, rest), erl))

def se.prts.regs_eq(args: List<&2, El.Arg>, +i: Nat, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +he: {Lg.St.regs(st2) == Lg.St.regs(st) : List<&2, U32>}) ->
  {SS.ParamRts.go(st2, args, i) == SS.ParamRts.go(st, args, i) : List<&2, Hp.Rt>}:
  match args:
    case Nil{}:
      {==}
    case Con{El.Arg{_, +t}, +rest}:
      +er = se.rv.reg_of_regs(st2, st, i, he)
      +ert : {Hp.Rt{Lg.St.reg(st2, i), 0n, t} == Hp.Rt{Lg.St.reg(st, i), 0n, t} : Hp.Rt} =
        Equal.cong(U32, Hp.Rt, z => Hp.Rt{z, 0n, t}, Lg.St.reg(st2, i), Lg.St.reg(st, i), er)
      +erl = se.prts.regs_eq(rest, 1n+i, st, st2, he)
      Equal.trans(List<&2, Hp.Rt>, Con{Hp.Rt{Lg.St.reg(st2, i), 0n, t}, SS.ParamRts.go(st2, rest, 1n+i)},
        Con{Hp.Rt{Lg.St.reg(st, i), 0n, t}, SS.ParamRts.go(st2, rest, 1n+i)},
        Con{Hp.Rt{Lg.St.reg(st, i), 0n, t}, SS.ParamRts.go(st, rest, 1n+i)},
        Equal.cong(Hp.Rt, List<&2, Hp.Rt>, z => Con{z, SS.ParamRts.go(st2, rest, 1n+i)},
          Hp.Rt{Lg.St.reg(st2, i), 0n, t}, Hp.Rt{Lg.St.reg(st, i), 0n, t}, ert),
        Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{Lg.St.reg(st, i), 0n, t}, z},
          SS.ParamRts.go(st2, rest, 1n+i), SS.ParamRts.go(st, rest, 1n+i), erl))

def se.own_rts.set_miss(os: List<&2, SS.OwnItem>, +lo: Nat, +resr: Nat, +v: U32, +st: Cr.Cir.State,
  +nregs: Nat, +hres_lt_lo: {Nat.is_lt(resr, lo) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), lo, nregs) == True{} : Bool}) ->
  {SS.OwnItems.rts(Lg.St.set(st, resr, v), os) == SS.OwnItems.rts(st, os) : List<&2, Hp.Rt>}:
  match os:
    case Nil{}:
      {==}
    case Con{SS.OwnItem{+r, +t}, +rest}:
      +h1 = K.bool.and_l(Nat.is_le(lo, r) && Nat.is_lt(r, nregs), SS.RegsInRange(SS.OwnItems.regs(rest), lo, nregs), hin)
      +h2 = K.bool.and_r(Nat.is_le(lo, r) && Nat.is_lt(r, nregs), SS.RegsInRange(SS.OwnItems.regs(rest), lo, nregs), hin)
      +hle = K.bool.and_l(Nat.is_le(lo, r), Nat.is_lt(r, nregs), h1)
      +hlt_res = se.nat_lt_via(resr, lo, r, hres_lt_lo, hle)
      +hne = se.nat_ne_of_lt(resr, r, hlt_res)
      +er = se.tr.st_set_reg_miss(st, resr, r, v, hne)
      +ert : {Hp.Rt{Lg.St.reg(Lg.St.set(st, resr, v), r), 0n, t} == Hp.Rt{Lg.St.reg(st, r), 0n, t} : Hp.Rt} =
        Equal.cong(U32, Hp.Rt, z => Hp.Rt{z, 0n, t}, Lg.St.reg(Lg.St.set(st, resr, v), r), Lg.St.reg(st, r), er)
      +erl = se.own_rts.set_miss(rest, lo, resr, v, st, nregs, hres_lt_lo, h2)
      Equal.trans(List<&2, Hp.Rt>,
        Con{Hp.Rt{Lg.St.reg(Lg.St.set(st, resr, v), r), 0n, t}, SS.OwnItems.rts(Lg.St.set(st, resr, v), rest)},
        Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, SS.OwnItems.rts(Lg.St.set(st, resr, v), rest)},
        Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, SS.OwnItems.rts(st, rest)},
        Equal.cong(Hp.Rt, List<&2, Hp.Rt>, z => Con{z, SS.OwnItems.rts(Lg.St.set(st, resr, v), rest)},
          Hp.Rt{Lg.St.reg(Lg.St.set(st, resr, v), r), 0n, t}, Hp.Rt{Lg.St.reg(st, r), 0n, t}, ert),
        Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, z},
          SS.OwnItems.rts(Lg.St.set(st, resr, v), rest), SS.OwnItems.rts(st, rest), erl))

def se.prts.set_miss(args: List<&2, El.Arg>, +i: Nat, +resr: Nat, +v: U32, +st: Cr.Cir.State,
  +hle: {Nat.is_le(Nat.add(i, List.length(&2, El.Arg, args)), resr) == True{} : Bool}) ->
  {SS.ParamRts.go(Lg.St.set(st, resr, v), args, i) == SS.ParamRts.go(st, args, i) : List<&2, Hp.Rt>}:
  match args:
    case Nil{}:
      {==}
    case Con{El.Arg{_, +t}, +rest}:
      +hi_le : {Nat.is_le(i, Nat.add(i, List.length(&2, El.Arg, rest))) == True{} : Bool} =
        se.nat_le_add_r(i, List.length(&2, El.Arg, rest))
      +hi_b : {Nat.is_le(1n+i, 1n+Nat.add(i, List.length(&2, El.Arg, rest))) == True{} : Bool} =
        se.nat_le_add_both(1n, 1n, i, Nat.add(i, List.length(&2, El.Arg, rest)), se.nat_le_refl(1n), hi_le)
      +hi_tmp : {Nat.is_lt(i, 1n+Nat.add(i, List.length(&2, El.Arg, rest))) == True{} : Bool} =
        se.nat_lt_of_succ_le(i, 1n+Nat.add(i, List.length(&2, El.Arg, rest)), hi_b)
      +hi_tmp2 : {Nat.is_lt(i, Nat.add(i, 1n+List.length(&2, El.Arg, rest))) == True{} : Bool} =
        %Equal.sym(Nat, Nat.add(i, 1n+List.length(&2, El.Arg, rest)), 1n+Nat.add(i, List.length(&2, El.Arg, rest)),
          N.add_succ_r(i, List.length(&2, El.Arg, rest))) :
          {Nat.is_lt(i, _) == True{} : Bool}
        hi_tmp
      +hlt_i : {Nat.is_lt(i, resr) == True{} : Bool} =
        se.nat_lt_via(i, Nat.add(i, 1n+List.length(&2, El.Arg, rest)), resr, hi_tmp2, hle)
      +hne = se.nat_ne_gt(resr, i, hlt_i)
      +er = se.tr.st_set_reg_miss(st, resr, i, v, hne)
      +ert : {Hp.Rt{Lg.St.reg(Lg.St.set(st, resr, v), i), 0n, t} == Hp.Rt{Lg.St.reg(st, i), 0n, t} : Hp.Rt} =
        Equal.cong(U32, Hp.Rt, z => Hp.Rt{z, 0n, t}, Lg.St.reg(Lg.St.set(st, resr, v), i), Lg.St.reg(st, i), er)
      +hle_rest : {Nat.is_le(Nat.add(1n+i, List.length(&2, El.Arg, rest)), resr) == True{} : Bool} =
        %N.add_succ_r(i, List.length(&2, El.Arg, rest)) :
          {Nat.is_le(_, resr) == True{} : Bool}
        hle
      +erl = se.prts.set_miss(rest, 1n+i, resr, v, st, hle_rest)
      Equal.trans(List<&2, Hp.Rt>,
        Con{Hp.Rt{Lg.St.reg(Lg.St.set(st, resr, v), i), 0n, t}, SS.ParamRts.go(Lg.St.set(st, resr, v), rest, 1n+i)},
        Con{Hp.Rt{Lg.St.reg(st, i), 0n, t}, SS.ParamRts.go(Lg.St.set(st, resr, v), rest, 1n+i)},
        Con{Hp.Rt{Lg.St.reg(st, i), 0n, t}, SS.ParamRts.go(st, rest, 1n+i)},
        Equal.cong(Hp.Rt, List<&2, Hp.Rt>, z => Con{z, SS.ParamRts.go(Lg.St.set(st, resr, v), rest, 1n+i)},
          Hp.Rt{Lg.St.reg(Lg.St.set(st, resr, v), i), 0n, t}, Hp.Rt{Lg.St.reg(st, i), 0n, t}, ert),
        Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{Lg.St.reg(st, i), 0n, t}, z},
          SS.ParamRts.go(Lg.St.set(st, resr, v), rest, 1n+i), SS.ParamRts.go(st, rest, 1n+i), erl))

def se.DecAcc(+x: Hp.Cx, +meta: Mc.Img.Trie, +st0: Cr.Cir.State, +st: Cr.Cir.State,
  +L: List<&2, U32>, +bd: SS.Bound) -> Type:
  {SS.SameFixed(st0, st) && I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)) == True{} : Bool} &
    {SS.MemOk(x, st0, st, L, bd) == True{} : Bool}

def se.dec_acc.set(+x: Hp.Cx, +meta: Mc.Img.Trie, +st0: Cr.Cir.State, +r: Nat, +v: U32,
  +L: List<&2, U32>, +bd: SS.Bound,
  +hmem: {SS.MemOk(x, st0, st0, L, bd) == True{} : Bool}) ->
  se.DecAcc(x, meta, st0, Lg.St.set(st0, r, v), L, bd):
  +hsf = se.tr.same_fixed_set_r(st0, st0, r, v, se.same_fixed.refl(st0))
  +hag = se.tr.img_agree_set_r(x, Lg.St.cells(st0), st0, r, v, se.op.img_agree_refl(x, Lg.St.cells(st0)))
  +hm = se.tr.memok_set_r(x, st0, st0, r, v, L, bd, hmem)
  (K.bool.and_i(SS.SameFixed(st0, Lg.St.set(st0, r, v)),
    I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(Lg.St.set(st0, r, v))), hsf, hag), hm)

def se.dec_acc.step(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st0: Cr.Cir.State,
  +st: Cr.Cir.State, +s1: Cr.Cir.State, +L: List<&2, U32>, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  hacc: se.DecAcc(x, meta, st0, st, L, bd),
  +hdb: {DecB(x, meta, nregs, st, L, rs, sp, fs, s1, L2) == True{} : Bool}) ->
  se.DecAcc(x, meta, st0, s1, L2, bd):
  (+hacc0, hmem0) = hacc
  +hsf0 = K.bool.and_l(SS.SameFixed(st0, st), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)), hacc0)
  +hag0 = K.bool.and_r(SS.SameFixed(st0, st), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)), hacc0)
  +hsf1 = se.decb.samefixed(x, meta, nregs, st, s1, L, L2, rs, sp, fs, hdb)
  +hag1 = se.decb.img(x, meta, nregs, st, s1, L, L2, rs, sp, fs, hdb)
  +hsf = se.same_fixed.trans(st0, st, s1, hsf0, hsf1)
  +hag = se.op.img_agree_trans(x, Lg.St.cells(st0), Lg.St.cells(st), Lg.St.cells(s1), hag0, hag1)
  +hshr = se.decb.shrunk(x, meta, nregs, st, s1, L, L2, rs, sp, fs, hdb)
  +hnx = se.decb.next(x, meta, nregs, st, s1, L, L2, rs, sp, fs, hdb)
  +hstat = se.decb.stat(x, meta, nregs, st, s1, L, L2, rs, sp, fs, hdb)
  +hmem = se.mem_ok.dec_step(x, st0, st, s1, L, L2, bd, hmem0, hshr, hnx, hstat)
  (K.bool.and_i(SS.SameFixed(st0, s1), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(s1)), hsf, hag), hmem)

def se.cgh.roots_eq(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +r1: List<&2, Hp.Rt>, +r2: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SS.CgH(x, meta, nregs, st, L, r1, sp, fs, []) == True{} : Bool},
  +e: {r1 == r2 : List<&2, Hp.Rt>}) ->
  {SS.CgH(x, meta, nregs, st, L, r2, sp, fs, []) == True{} : Bool}:
  Equal.trans(Bool, SS.CgH(x, meta, nregs, st, L, r2, sp, fs, []),
    SS.CgH(x, meta, nregs, st, L, r1, sp, fs, []), True{},
    Equal.cong(List<&2, Hp.Rt>, Bool, z => SS.CgH(x, meta, nregs, st, L, z, sp, fs, []), r2, r1, Equal.sym(List<&2, Hp.Rt>, r1, r2, e)),
    h)

def se.nat_le_of_lt(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_le(a, b) == True{} : Bool}:
  se.nat_le_trans(a, 1n+a, b, se.nat_le_add_l(1n, a), se.nat_succ_le_of_lt(a, b, h))

def se.exec.decp_cast(+x: Hp.Cx, +bd: SS.Bound, +extra: List<&2, Cr.Cir.Func>,
  +st: Cr.Cir.State, +k: Nat, -Q: Cr.Cir.State -> Type, +n1: Nat, +n2: Nat,
  +e: {n1 == n2 : Nat},
  h: SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Cg.Cg.dec_params(n1), Mc.M.set(Cg.Cg.r.st(k), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(k), Mc.M.c(0))]), st, Q)) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Cg.Cg.dec_params(n2), Mc.M.set(Cg.Cg.r.st(k), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(k), Mc.M.c(0))]), st, Q):
  %e : SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Cg.Cg.dec_params(_), Mc.M.set(Cg.Cg.r.st(k), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(k), Mc.M.c(0))]), st, Q)
  h

def se.ret.Finish(+code: U32, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +uses_loop: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +v: Bk.Term, +target: Bk.Term, +bd: SS.Bound) -> Type:
  @+s: Cr.Cir.State -> @+L: List<&2, U32> ->
  @+hc: {U32.is_zero(Lg.St.reg(s, Cg.Cg.r.cont(ar))) == True{} : Bool} ->
  @+hh: {SS.CgH(x, meta, nregs, s, L, Con{Hp.Rt{Lg.St.reg(s, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) == True{} : Bool} ->
  @+hm: {SS.MemOk(x, st, s, L, bd) == True{} : Bool} ->
  SS.TailPost.of(U32.to_nat(code), x, meta, nregs, self_k, ar, qm, uses_loop, loop_in,
    st, p_args, rs_caller, sp, fs, target, bd, s)

def se.ret.sets.exec(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +uses_loop: Bool, +loop_in: Bool, +dst: Nat,
  +v: Bk.Term, +target: Bk.Term, +st0: Cr.Cir.State, +st: Cr.Cir.State,
  +p_args0: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +cres: U32, +L: List<&2, U32>,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{cres, 0n, v}, rs_caller}, sp, fs, []) == True{} : Bool},
  hacc: se.DecAcc(x, meta, st0, st, L, bd),
  +hres: {Lg.St.reg(st, Cg.Cg.r.res(ar)) == cres : U32},
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st)) == True{} : Bool},
  +code: U32,
  finish: se.ret.Finish(code, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args0, rs_caller, sp, fs, v, target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), st,
    s2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args0, rs_caller, sp, fs, target, bd, s2)):
  (+hacc0, hmem0) = hacc
  +st_r = Cg.Cg.r.st(ar)
  +st_c = Cg.Cg.r.cont(ar)
  +st_res = Cg.Cg.r.res(ar)
  +hlt_s = se.nat_lt_via(ar, 7n+ar, Lg.St.nregs(st), se.nat_lt_add7(ar), h7)
  +hlt_c = se.nat_lt_via(2n+ar, 7n+ar, Lg.St.nregs(st), se.nat_lt_cont(ar), h7)
  +sA = Lg.St.set(st, st_r, code)
  +hlt_cA : {Nat.is_lt(st_c, Lg.St.nregs(sA)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(sA), Lg.St.nregs(st), se.rv.st_set_nregs(st, st_r, code)) :
      {Nat.is_lt(st_c, _) == True{} : Bool}
    hlt_c
  +hhA = se.tr.cgh_set(x, meta, nregs, st, st_r, code, L, Con{Hp.Rt{cres, 0n, v}, rs_caller}, sp, fs, [], hh)
  +sB = Lg.St.set(sA, st_c, 0)
  +hhB = se.tr.cgh_set(x, meta, nregs, sA, st_c, 0, L, Con{Hp.Rt{cres, 0n, v}, rs_caller}, sp, fs, [], hhA)
  +ereg_rA = se.tr.st_set_reg_hit(st, st_r, code, hlt_s)
  +ereg_cB = se.tr.st_set_reg_hit(sA, st_c, 0, hlt_cA)
  +hl_ar_2 : {Nat.is_lt(ar, 2n+ar) == True{} : Bool} =
    se.nat_lt_of_succ_le(ar, 2n+ar, se.nat_le_add_l(1n, 1n+ar))
  +hne_ar_2 : {Nat.is_eq(ar, 2n+ar) == False{} : Bool} = se.nat_ne_of_lt(ar, 2n+ar, hl_ar_2)
  +hne_cs : {Nat.is_eq(st_c, st_r) == False{} : Bool} =
    Equal.trans(Bool, Nat.is_eq(2n+ar, ar), Nat.is_eq(ar, 2n+ar), False{}, K.nat.is_eq_sym(2n+ar, ar), hne_ar_2)
  +hne_rs : {Nat.is_eq(ar, 1n+ar) == False{} : Bool} =
    se.nat_ne_of_lt(ar, 1n+ar, se.nat_lt_of_succ_le(ar, 1n+ar, se.nat_le_refl(1n+ar)))
  +hne_cres : {Nat.is_eq(2n+ar, 1n+ar) == False{} : Bool} =
    se.nat_ne_succ_l(1n+ar)
  +ereg_sB : {Lg.St.reg(sB, st_r) == code : U32} =
    Equal.trans(U32, Lg.St.reg(sB, st_r), Lg.St.reg(sA, st_r), code,
      se.tr.st_set_reg_miss(sA, st_c, st_r, 0, hne_cs), ereg_rA)
  +ereg_cB0 : {U32.is_zero(Lg.St.reg(sB, st_c)) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(sB, st_c), 0, ereg_cB) : {U32.is_zero(_) == True{} : Bool}
    {==}
  +eresA0 : {Lg.St.reg(sA, st_res) == Lg.St.reg(st, st_res) : U32} =
    se.tr.st_set_reg_miss(st, st_r, st_res, code, hne_rs)
  +eresB0 : {Lg.St.reg(sB, st_res) == Lg.St.reg(sA, st_res) : U32} =
    se.tr.st_set_reg_miss(sA, st_c, st_res, 0, hne_cres)
  +eresB : {Lg.St.reg(sB, st_res) == cres : U32} =
    Equal.trans(U32, Lg.St.reg(sB, st_res), Lg.St.reg(sA, st_res), cres,
      eresB0, Equal.trans(U32, Lg.St.reg(sA, st_res), Lg.St.reg(st, st_res), cres, eresA0, hres))
  +hsf0 = K.bool.and_l(SS.SameFixed(st0, st), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)), hacc0)
  +hag0 = K.bool.and_r(SS.SameFixed(st0, st), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)), hacc0)
  +hsfA = se.rv.same_fixed_set_r(st0, st, st_r, code, hsf0)
  +hagA = se.rv.img_agree_set_r(x, Lg.St.cells(st0), st, st_r, code, hag0)
  +hmemA = se.rv.memok_set_r(x, st0, st, st_r, code, L, bd, hmem0)
  +hsfB = se.rv.same_fixed_set_r(st0, sA, st_c, 0, hsfA)
  +hagB = se.rv.img_agree_set_r(x, Lg.St.cells(st0), sA, st_c, 0, hagA)
  +hmemB = se.rv.memok_set_r(x, st0, sA, st_c, 0, L, bd, hmemA)
  +haccB0 = K.bool.and_i(SS.SameFixed(st0, sB),
    I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(sB)), hsfB, hagB)
  +hcgB : {SS.CgH(x, meta, nregs, sB, L, Con{Hp.Rt{Lg.St.reg(sB, st_res), 0n, v}, rs_caller}, sp, fs, []) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(sB, st_res), cres, eresB) :
      {SS.CgH(x, meta, nregs, sB, L, Con{Hp.Rt{_, 0n, v}, rs_caller}, sp, fs, []) == True{} : Bool}
    hhB
  tpofB = finish(sB, L, ereg_cB0, hcgB, hmemB)
  tpofB2 : SS.TailPost.of(U32.to_nat(Lg.St.reg(sB, st_r)), x, meta, nregs, self_k, ar, qm, uses_loop, loop_in,
      st0, p_args0, rs_caller, sp, fs, target, bd, sB) =
    %Equal.sym(Nat, U32.to_nat(Lg.St.reg(sB, st_r)), U32.to_nat(code), Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.reg(sB, st_r), code, ereg_sB)) :
      SS.TailPost.of(_, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in,
        st0, p_args0, rs_caller, sp, fs, target, bd, sB)
    tpofB
  tpB : SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args0, rs_caller, sp, fs, target, bd, sB) =
    (haccB0, tpofB2)
  exB : SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.set(st_c, Mc.M.c(0)), Mc.M.nop()}, sA,
    s2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args0, rs_caller, sp, fs, target, bd, s2)) =
    se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(st_c, Mc.M.c(0)), Mc.M.nop(), sA,
      s2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args0, rs_caller, sp, fs, target, bd, s2),
      se.exec.set(x, bd, R.Funcs(extra), st_c, Mc.M.c(0), sA, 0,
        s2 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s2,
          s3 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args0, rs_caller, sp, fs, target, bd, s3)),
        {==}, hlt_cA,
        se.exec.nop(x, bd, R.Funcs(extra), sB,
          s2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args0, rs_caller, sp, fs, target, bd, s2),
          tpB)))
  exA : SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.set(st_r, Mc.M.c(code)), Cr.Cir.Stmt.seq{Mc.M.set(st_c, Mc.M.c(0)), Mc.M.nop()}}, st,
    s2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args0, rs_caller, sp, fs, target, bd, s2)) =
    se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(st_r, Mc.M.c(code)),
      Cr.Cir.Stmt.seq{Mc.M.set(st_c, Mc.M.c(0)), Mc.M.nop()}, st,
      s2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args0, rs_caller, sp, fs, target, bd, s2),
      se.exec.set(x, bd, R.Funcs(extra), st_r, Mc.M.c(code), st, code,
        s2 => SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.set(st_c, Mc.M.c(0)), Mc.M.nop()}, s2,
          s3 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args0, rs_caller, sp, fs, target, bd, s3)),
        {==}, hlt_s, exB))
  exA

def se.ret.params.step(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat,
  +st0: Cr.Cir.State, +st: Cr.Cir.State, +s1: Cr.Cir.State, +L: List<&2, U32>,
  +rs_pass: List<&2, Hp.Rt>, +pre: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +cres: U32, +v: Bk.Term,
  hacc: se.DecAcc(x, meta, st0, st, L, bd),
  +hres: {Lg.St.reg(st, Cg.Cg.r.res(ar)) == cres : U32},
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st)) == True{} : Bool},
  +hpre_nregs: {Nat.is_lt(List.length(&2, El.Arg, pre), Lg.St.nregs(st)) == True{} : Bool},
  +hrs_def: {rs_pass == Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.ParamRts.go(st, pre, 0n), rs_caller)} : List<&2, Hp.Rt>},
  q1: se.DecPost(x, meta, nregs, st, L, rs_pass, sp, fs, s1),
  -R: Type,
  k: @+L2:List<&2, U32> ->
    @+hcg:{SS.CgH(x, meta, nregs, s1, L2,
      Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.ParamRts.go(s1, pre, 0n), rs_caller)},
      sp, fs, []) == True{} : Bool} ->
    @hacc2:se.DecAcc(x, meta, st0, s1, L2, bd) ->
    @+hres2:{Lg.St.reg(s1, Cg.Cg.r.res(ar)) == cres : U32} ->
    @+h7_s1:{Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s1)) == True{} : Bool} ->
    @+hlen_s1:{Nat.is_lt(List.length(&2, El.Arg, pre), Lg.St.nregs(s1)) == True{} : Bool} -> R) -> R:
  (+L2, (+hdb, +hregs1)) = q1
  +hcg_raw = se.decb.cgh(x, meta, nregs, st, s1, L, L2, rs_pass, sp, fs, hdb)
  +e_pr_regs = se.prts.regs_eq(pre, 0n, st, s1, hregs1)
  +e_tail_st_s1 : {List.append(&2, Hp.Rt, SS.ParamRts.go(st, pre, 0n), rs_caller) ==
                   List.append(&2, Hp.Rt, SS.ParamRts.go(s1, pre, 0n), rs_caller) : List<&2, Hp.Rt>} =
    se.append_cong(Hp.Rt, SS.ParamRts.go(st, pre, 0n), SS.ParamRts.go(s1, pre, 0n),
      rs_caller, rs_caller, Equal.sym(List<&2, Hp.Rt>, SS.ParamRts.go(s1, pre, 0n), SS.ParamRts.go(st, pre, 0n), e_pr_regs), {==})
  +e_roots_st_s1 : {Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.ParamRts.go(st, pre, 0n), rs_caller)} ==
                    Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.ParamRts.go(s1, pre, 0n), rs_caller)} : List<&2, Hp.Rt>} =
    Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{cres, 0n, v}, z},
      List.append(&2, Hp.Rt, SS.ParamRts.go(st, pre, 0n), rs_caller),
      List.append(&2, Hp.Rt, SS.ParamRts.go(s1, pre, 0n), rs_caller), e_tail_st_s1)
  +e_roots1 : {rs_pass == Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.ParamRts.go(s1, pre, 0n), rs_caller)} : List<&2, Hp.Rt>} =
    Equal.trans(List<&2, Hp.Rt>, rs_pass,
      Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.ParamRts.go(st, pre, 0n), rs_caller)},
      Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.ParamRts.go(s1, pre, 0n), rs_caller)}, hrs_def, e_roots_st_s1)
  +hcg_new = se.cgh.roots_eq(x, meta, nregs, s1, L2,
    rs_pass,
    Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.ParamRts.go(s1, pre, 0n), rs_caller)},
    sp, fs, hcg_raw, e_roots1)
  hacc2 = se.dec_acc.step(x, meta, nregs, st0, st, s1, L, L2, rs_pass, sp, fs, bd, hacc, hdb)
  +hres2 : {Lg.St.reg(s1, Cg.Cg.r.res(ar)) == cres : U32} =
    Equal.trans(U32, Lg.St.reg(s1, Cg.Cg.r.res(ar)), Lg.St.reg(st, Cg.Cg.r.res(ar)), cres,
      se.rv.reg_of_regs(s1, st, Cg.Cg.r.res(ar), hregs1), hres)
  +enregs1 : {Lg.St.nregs(s1) == Lg.St.nregs(st) : Nat} =
    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z),
      Lg.St.regs(s1), Lg.St.regs(st), hregs1)
  +h7_s1 : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s1)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), enregs1) :
      {Nat.is_le(Cg.Cg.r.first(ar), _) == True{} : Bool}
    h7
  +hlen_s1 : {Nat.is_lt(List.length(&2, El.Arg, pre), Lg.St.nregs(s1)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), enregs1) :
      {Nat.is_lt(List.length(&2, El.Arg, pre), _) == True{} : Bool}
    hpre_nregs
  k(L2, hcg_new, hacc2, hres2, h7_s1, hlen_s1)

def se.nat_pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def se.nat_succ_inj(+a: Nat, +b: Nat, +e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, n => se.nat_pred(n), 1n+a, 1n+b, e)

def se.nat_succ_ne_zero(+p: Nat, +e: {1n+p == 0n : Nat}) -> Empty:
  K.bool.ff(Empty, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+p, 0n, e))

def se.decss.cast(+extra: List<&2, Cr.Cir.Func>, +n1: Nat, +n2: Nat,
  +e: {n1 == n2 : Nat}, d: DecSSs(n1, extra)) -> DecSSs(n2, extra):
  %e : DecSSs(_, extra)
  d


def se.ret.params.go(+n: Nat,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +uses_loop: Bool, +loop_in: Bool, +dst: Nat,
  +v: Bk.Term, +target: Bk.Term, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L: List<&2, U32>,
  +p_args_cur: List<&2, El.Arg>, +hlen_n: {n == List.length(&2, El.Arg, p_args_cur) : Nat}, +p_args_law: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +cres: U32,
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.ParamRts.go(st, p_args_cur, 0n), rs_caller)},
    sp, fs, []) == True{} : Bool},
  hacc: se.DecAcc(x, meta, st0, st, L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(st0)),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(st0)) == True{} : Bool},
  +hres: {Lg.St.reg(st, Cg.Cg.r.res(ar)) == cres : U32},
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st)) == True{} : Bool},
  +hlen_st: {Nat.is_lt(List.length(&2, El.Arg, p_args_cur), Lg.St.nregs(st)) == True{} : Bool},
  +code: U32,
  finish: se.ret.Finish(code, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args_law, rs_caller, sp, fs, v, target, bd),
  hdec: DecSSs(List.length(&2, El.Arg, p_args_cur), extra)) ->
  SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_params(List.length(&2, El.Arg, p_args_cur)), st,
    s1 => SS.Exec(x, bd, R.Funcs(extra),
      Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s1,
      s2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args_law,
        rs_caller, sp, fs, target, bd, s2))):
  match n:
    case 0n:
      match p_args_cur:
        case Nil{}:
          se.exec.nop(x, bd, R.Funcs(extra), st,
            s1 => SS.Exec(x, bd, R.Funcs(extra),
              Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s1,
              s2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args_law,
                rs_caller, sp, fs, target, bd, s2)),
            se.ret.sets.exec(x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, v, target,
              st0, st, p_args_law, rs_caller, sp, fs, bd, cres, L,
              se.cgh.roots_eq(x, meta, nregs, st, L,
                Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.ParamRts.go(st, Nil{}, 0n), rs_caller)},
                Con{Hp.Rt{cres, 0n, v}, rs_caller}, sp, fs, hh, {==}),
              hacc, hres, h7, code, finish))
        case Con{El.Arg{+qa, +ta}, +rest}:
          Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_params(List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rest})), st,
            s1 => SS.Exec(x, bd, R.Funcs(extra),
              Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s1,
              s2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args_law,
                rs_caller, sp, fs, target, bd, s2))),
            se.nat_succ_ne_zero(List.length(&2, El.Arg, rest),
              Equal.sym(Nat, 0n, 1n+List.length(&2, El.Arg, rest), hlen_n)))
    case 1n+p:
      match p_args_cur:
        case Nil{}:
          Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_params(List.length(&2, El.Arg, Nil{})), st,
            s1 => SS.Exec(x, bd, R.Funcs(extra),
              Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s1,
              s2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args_law,
                rs_caller, sp, fs, target, bd, s2))), se.nat_succ_ne_zero(p, hlen_n))
        case Con{El.Arg{+qa, +ta}, +rest}:
          (+hsa0, +hmem0) = hacc
          (hdec1, hdecr) = hdec
          +pre = se.snoc.pre(El.Arg{qa, ta}, rest, se.snoc.go(Con{El.Arg{qa, ta}, rest}))
          +last = se.snoc.last(El.Arg{qa, ta}, rest, se.snoc.go(Con{El.Arg{qa, ta}, rest}))
          +eq_args = se.snoc.eq(El.Arg{qa, ta}, rest, se.snoc.go(Con{El.Arg{qa, ta}, rest}))
          +eargs : {List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rest}) == 1n+List.length(&2, El.Arg, pre) : Nat} =
            Equal.trans(Nat,
              List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rest}),
              List.length(&2, El.Arg, List.append(&2, El.Arg, pre, [last])),
              1n+List.length(&2, El.Arg, pre),
              Equal.cong(List<&2, El.Arg>, Nat, z => List.length(&2, El.Arg, z),
                Con{El.Arg{qa, ta}, rest}, List.append(&2, El.Arg, pre, [last]), eq_args),
              se.len.snoc(pre, last))
          +en_eq : {1n+p == 1n+List.length(&2, El.Arg, pre) : Nat} =
            Equal.trans(Nat, 1n+p, List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rest}),
              1n+List.length(&2, El.Arg, pre), hlen_n, eargs)
          +hp_eq : {p == List.length(&2, El.Arg, pre) : Nat} =
            se.nat_succ_inj(p, List.length(&2, El.Arg, pre), en_eq)
          +h_lens_eq : {1n+List.length(&2, El.Arg, rest) == 1n+List.length(&2, El.Arg, pre) : Nat} =
            Equal.trans(Nat, 1n+List.length(&2, El.Arg, rest),
              List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rest}), 1n+List.length(&2, El.Arg, pre),
              Equal.sym(Nat, List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rest}), 1n+List.length(&2, El.Arg, rest), {==}), eargs)
          +h_rest_pre : {List.length(&2, El.Arg, rest) == List.length(&2, El.Arg, pre) : Nat} =
            se.nat_succ_inj(List.length(&2, El.Arg, rest), List.length(&2, El.Arg, pre), h_lens_eq)
          hdecr_pre : DecSSs(List.length(&2, El.Arg, pre), extra) =
            se.decss.cast(extra, List.length(&2, El.Arg, rest), List.length(&2, El.Arg, pre), h_rest_pre, hdecr)
          +e_pr_args : {SS.ParamRts.go(st, Con{El.Arg{qa, ta}, rest}, 0n) ==
                        SS.ParamRts.go(st, List.append(&2, El.Arg, pre, [last]), 0n) : List<&2, Hp.Rt>} =
            Equal.cong(List<&2, El.Arg>, List<&2, Hp.Rt>, z => SS.ParamRts.go(st, z, 0n),
              Con{El.Arg{qa, ta}, rest}, List.append(&2, El.Arg, pre, [last]), eq_args)
          +e_pr_split : {SS.ParamRts.go(st, List.append(&2, El.Arg, pre, [last]), 0n) ==
                         List.append(&2, Hp.Rt, SS.ParamRts.go(st, pre, 0n),
                           [Hp.Rt{Lg.St.reg(st, List.length(&2, El.Arg, pre)), 0n, se.arg.term(last)}]) : List<&2, Hp.Rt>} =
            se.prts.append_last(last, pre, st, 0n)
          +e_pr : {SS.ParamRts.go(st, Con{El.Arg{qa, ta}, rest}, 0n) ==
                   List.append(&2, Hp.Rt, SS.ParamRts.go(st, pre, 0n),
                     [Hp.Rt{Lg.St.reg(st, List.length(&2, El.Arg, pre)), 0n, se.arg.term(last)}]) : List<&2, Hp.Rt>} =
            Equal.trans(List<&2, Hp.Rt>, SS.ParamRts.go(st, Con{El.Arg{qa, ta}, rest}, 0n),
              SS.ParamRts.go(st, List.append(&2, El.Arg, pre, [last]), 0n),
              List.append(&2, Hp.Rt, SS.ParamRts.go(st, pre, 0n),
                [Hp.Rt{Lg.St.reg(st, List.length(&2, El.Arg, pre)), 0n, se.arg.term(last)}]),
              e_pr_args, e_pr_split)
          +e_tail1 : {List.append(&2, Hp.Rt, SS.ParamRts.go(st, Con{El.Arg{qa, ta}, rest}, 0n), rs_caller) ==
                      List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, SS.ParamRts.go(st, pre, 0n),
                        [Hp.Rt{Lg.St.reg(st, List.length(&2, El.Arg, pre)), 0n, se.arg.term(last)}]), rs_caller) : List<&2, Hp.Rt>} =
            se.append_cong(Hp.Rt, SS.ParamRts.go(st, Con{El.Arg{qa, ta}, rest}, 0n),
              List.append(&2, Hp.Rt, SS.ParamRts.go(st, pre, 0n),
                [Hp.Rt{Lg.St.reg(st, List.length(&2, El.Arg, pre)), 0n, se.arg.term(last)}]),
              rs_caller, rs_caller, e_pr, {==})
          +e_assoc = se.list_app_assoc(Hp.Rt, SS.ParamRts.go(st, pre, 0n),
            [Hp.Rt{Lg.St.reg(st, List.length(&2, El.Arg, pre)), 0n, se.arg.term(last)}], rs_caller)
          +e_old_target : {List.append(&2, Hp.Rt, SS.ParamRts.go(st, Con{El.Arg{qa, ta}, rest}, 0n), rs_caller) ==
                           List.append(&2, Hp.Rt, SS.ParamRts.go(st, pre, 0n),
                             Con{Hp.Rt{Lg.St.reg(st, List.length(&2, El.Arg, pre)), 0n, se.arg.term(last)}, rs_caller}) : List<&2, Hp.Rt>} =
            Equal.trans(List<&2, Hp.Rt>,
              List.append(&2, Hp.Rt, SS.ParamRts.go(st, Con{El.Arg{qa, ta}, rest}, 0n), rs_caller),
              List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, SS.ParamRts.go(st, pre, 0n),
                [Hp.Rt{Lg.St.reg(st, List.length(&2, El.Arg, pre)), 0n, se.arg.term(last)}]), rs_caller),
              List.append(&2, Hp.Rt, SS.ParamRts.go(st, pre, 0n),
                Con{Hp.Rt{Lg.St.reg(st, List.length(&2, El.Arg, pre)), 0n, se.arg.term(last)}, rs_caller}),
              e_tail1, e_assoc)
          +e_roots : {Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.ParamRts.go(st, Con{El.Arg{qa, ta}, rest}, 0n), rs_caller)} ==
                      List.append(&2, Hp.Rt, Con{Hp.Rt{cres, 0n, v}, SS.ParamRts.go(st, pre, 0n)},
                        Con{Hp.Rt{Lg.St.reg(st, List.length(&2, El.Arg, pre)), 0n, se.arg.term(last)}, rs_caller}) : List<&2, Hp.Rt>} =
            Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{cres, 0n, v}, z},
              List.append(&2, Hp.Rt, SS.ParamRts.go(st, Con{El.Arg{qa, ta}, rest}, 0n), rs_caller),
              List.append(&2, Hp.Rt, SS.ParamRts.go(st, pre, 0n),
                Con{Hp.Rt{Lg.St.reg(st, List.length(&2, El.Arg, pre)), 0n, se.arg.term(last)}, rs_caller}),
              e_old_target)
          +hh_pull : {SS.CgH(x, meta, nregs, st, L,
            List.append(&2, Hp.Rt, Con{Hp.Rt{cres, 0n, v}, SS.ParamRts.go(st, pre, 0n)},
              Con{Hp.Rt{Lg.St.reg(st, List.length(&2, El.Arg, pre)), 0n, se.arg.term(last)}, rs_caller}),
            sp, fs, []) == True{} : Bool} =
            se.cgh.roots_eq(x, meta, nregs, st, L,
              Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.ParamRts.go(st, Con{El.Arg{qa, ta}, rest}, 0n), rs_caller)},
              List.append(&2, Hp.Rt, Con{Hp.Rt{cres, 0n, v}, SS.ParamRts.go(st, pre, 0n)},
                Con{Hp.Rt{Lg.St.reg(st, List.length(&2, El.Arg, pre)), 0n, se.arg.term(last)}, rs_caller}),
              sp, fs, hh, e_roots)
          +lastroot : Hp.Rt = Hp.Rt{Lg.St.reg(st, List.length(&2, El.Arg, pre)), 0n, se.arg.term(last)}
          +xs : List<&2, Hp.Rt> = Con{Hp.Rt{cres, 0n, v}, SS.ParamRts.go(st, pre, 0n)}
          +hpull = se.cgh_pull_mid(x, meta, nregs, st, L, xs, [], lastroot, rs_caller, sp, fs, [], hh_pull)
          +rs_pass : List<&2, Hp.Rt> = Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.ParamRts.go(st, pre, 0n), rs_caller)}
          +cprev : U32 = Lg.St.reg(st, List.length(&2, El.Arg, pre))
          +hpre_lt_len : {Nat.is_lt(List.length(&2, El.Arg, pre), List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rest})) == True{} : Bool} =
            se.nat_lt_of_succ_le(List.length(&2, El.Arg, pre), List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rest}),
              %Equal.sym(Nat, List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rest}), 1n+List.length(&2, El.Arg, pre), eargs) :
                {Nat.is_le(1n+List.length(&2, El.Arg, pre), _) == True{} : Bool}
              se.nat_le_refl(1n+List.length(&2, El.Arg, pre)))
          +hpre_nregs : {Nat.is_lt(List.length(&2, El.Arg, pre), Lg.St.nregs(st)) == True{} : Bool} =
            se.nat_lt_of_succ_le(List.length(&2, El.Arg, pre), Lg.St.nregs(st),
              se.nat_le_trans(1n+List.length(&2, El.Arg, pre), List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rest}), Lg.St.nregs(st),
                %Equal.sym(Nat, List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rest}), 1n+List.length(&2, El.Arg, pre), eargs) :
                  {Nat.is_le(1n+List.length(&2, El.Arg, pre), _) == True{} : Bool}
                se.nat_le_refl(1n+List.length(&2, El.Arg, pre)),
                se.nat_le_of_lt(List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rest}), Lg.St.nregs(st), hlen_st)))
          +hlt_idx = Lg.reg.some(st, List.length(&2, El.Arg, pre), hpre_nregs)
          Q2 : Cr.Cir.State -> Type =
            s1 => SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_params(List.length(&2, El.Arg, pre)), s1,
              s2 => SS.Exec(x, bd, R.Funcs(extra),
                Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s2,
                s3 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args_law,
                  rs_caller, sp, fs, target, bd, s3)))
          decEx = se.dec.exec(x, meta, extra, nregs, st, L, rs_pass, sp, fs,
            List.length(&2, El.Arg, pre), cprev, 0n, se.arg.term(last), bd, hpull, hlt_idx,
            mp, se.g.rm(x, meta, st0, st, rm0, hsa0), se.g.ic(x, meta, st0, st, rm0, hic0, hsa0), hdec1, Q2,
            +s1 => q1 =>
              se.ret.params.step(x, meta, nregs, ar, st0, st, s1, L, rs_pass, pre, rs_caller, sp, fs, bd,
                cres, v, (hsa0, hmem0), hres, h7, hpre_nregs, {==}, q1, Q2(s1),
                +L2 => +hcg_new => hacc2 => +hres2 => +h7_s1 => +hlen_s1 =>
                  se.ret.params.go(p, x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, v, target,
                    st0, s1, L2, pre, hp_eq, p_args_law, rs_caller, sp, fs, bd, cres, hcg_new, hacc2, mp, rm0, hic0, hres2,
                    h7_s1, hlen_s1, code, finish, hdecr_pre)))
          seqEx = se.exec.seq(x, bd, R.Funcs(extra), Mc.M.dec(List.length(&2, El.Arg, pre)),
            Cg.Cg.dec_params(List.length(&2, El.Arg, pre)), st,
            s2 => SS.Exec(x, bd, R.Funcs(extra),
              Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s2,
              s3 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args_law,
                rs_caller, sp, fs, target, bd, s3)),
            decEx)
          %Equal.sym(Nat, List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rest}), 1n+List.length(&2, El.Arg, pre), eargs) :
            SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_params(_), st,
              s2 => SS.Exec(x, bd, R.Funcs(extra),
                Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s2,
                s3 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args_law,
                  rs_caller, sp, fs, target, bd, s3)))
          seqEx

def se.exec.decparams_cast(+x: Hp.Cx, +bd: SS.Bound, +extra: List<&2, Cr.Cir.Func>,
  +st: Cr.Cir.State, +n1: Nat, +n2: Nat, +e: {n1 == n2 : Nat},
  -Q: Cr.Cir.State -> Type,
  h: SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_params(n1), st, Q)) ->
  SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_params(n2), st, Q):
  %e : SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_params(_), st, Q)
  h

def se.ret.own.step(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat,
  +st0: Cr.Cir.State, +st: Cr.Cir.State, +s1: Cr.Cir.State, +L: List<&2, U32>,
  +rs_pass: List<&2, Hp.Rt>, +rest: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +cres: U32, +v: Bk.Term,
  hacc: se.DecAcc(x, meta, st0, st, L, bd),
  +hres: {Lg.St.reg(st, Cg.Cg.r.res(ar)) == cres : U32},
  +hnregs0: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st)) == True{} : Bool},
  +hlen_p: {Nat.is_lt(List.length(&2, El.Arg, p_args), Lg.St.nregs(st)) == True{} : Bool},
  +hrs_def: {rs_pass == Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, rest),
      List.append(&2, Hp.Rt, SS.ParamRts.go(st, p_args, 0n), rs_caller))} : List<&2, Hp.Rt>},
  q1: se.DecPost(x, meta, nregs, st, L, rs_pass, sp, fs, s1),
  -R: Type,
  k: @+L2:List<&2, U32> ->
    @+hcg:{SS.CgH(x, meta, nregs, s1, L2,
      Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.OwnItems.rts(s1, rest),
        List.append(&2, Hp.Rt, SS.ParamRts(s1, p_args), rs_caller))}, sp, fs, []) == True{} : Bool} ->
    @hacc2:se.DecAcc(x, meta, st0, s1, L2, bd) ->
    @+hres2:{Lg.St.reg(s1, Cg.Cg.r.res(ar)) == cres : U32} ->
    @+hnregs_s1:{Nat.is_le(nregs, Lg.St.nregs(s1)) == True{} : Bool} ->
    @+h7_s1:{Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s1)) == True{} : Bool} ->
    @+hlen_s1:{Nat.is_lt(List.length(&2, El.Arg, p_args), Lg.St.nregs(s1)) == True{} : Bool} -> R) -> R:
  (+L2, (+hdb, +hregs1)) = q1
  +hcg_raw = se.decb.cgh(x, meta, nregs, st, s1, L, L2, rs_pass, sp, fs, hdb)
  +e_own = se.own_rts.regs_eq(rest, st, s1, hregs1)
  +e_pr = se.prts.regs_eq(p_args, 0n, st, s1, hregs1)
  +e_rr_st : {List.append(&2, Hp.Rt, SS.ParamRts.go(s1, p_args, 0n), rs_caller) ==
              List.append(&2, Hp.Rt, SS.ParamRts.go(st, p_args, 0n), rs_caller) : List<&2, Hp.Rt>} =
    se.append_cong(Hp.Rt, SS.ParamRts.go(s1, p_args, 0n), SS.ParamRts.go(st, p_args, 0n), rs_caller, rs_caller, e_pr, {==})
  +tail_new : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.OwnItems.rts(s1, rest),
    List.append(&2, Hp.Rt, SS.ParamRts.go(s1, p_args, 0n), rs_caller))
  +tail_old : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, rest),
    List.append(&2, Hp.Rt, SS.ParamRts.go(st, p_args, 0n), rs_caller))
  +e_tail : {tail_new == tail_old : List<&2, Hp.Rt>} =
    se.append_cong(Hp.Rt, SS.OwnItems.rts(s1, rest), SS.OwnItems.rts(st, rest),
      List.append(&2, Hp.Rt, SS.ParamRts.go(s1, p_args, 0n), rs_caller),
      List.append(&2, Hp.Rt, SS.ParamRts.go(st, p_args, 0n), rs_caller), e_own, e_rr_st)
  +e_roots_old_new : {Con{Hp.Rt{cres, 0n, v}, tail_old} == Con{Hp.Rt{cres, 0n, v}, tail_new} : List<&2, Hp.Rt>} =
    Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{cres, 0n, v}, z},
      tail_old, tail_new, Equal.sym(List<&2, Hp.Rt>, tail_new, tail_old, e_tail))
  +e_roots1 : {rs_pass == Con{Hp.Rt{cres, 0n, v}, tail_new} : List<&2, Hp.Rt>} =
    Equal.trans(List<&2, Hp.Rt>, rs_pass, Con{Hp.Rt{cres, 0n, v}, tail_old},
      Con{Hp.Rt{cres, 0n, v}, tail_new}, hrs_def, e_roots_old_new)
  +hcg_new = se.cgh.roots_eq(x, meta, nregs, s1, L2, rs_pass,
    Con{Hp.Rt{cres, 0n, v}, tail_new}, sp, fs, hcg_raw, e_roots1)
  hacc2 = se.dec_acc.step(x, meta, nregs, st0, st, s1, L, L2, rs_pass, sp, fs, bd, hacc, hdb)
  +hres2 : {Lg.St.reg(s1, Cg.Cg.r.res(ar)) == cres : U32} =
    Equal.trans(U32, Lg.St.reg(s1, Cg.Cg.r.res(ar)), Lg.St.reg(st, Cg.Cg.r.res(ar)), cres,
      se.rv.reg_of_regs(s1, st, Cg.Cg.r.res(ar), hregs1), hres)
  +enregs1 : {Lg.St.nregs(s1) == Lg.St.nregs(st) : Nat} =
    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), Lg.St.regs(s1), Lg.St.regs(st), hregs1)
  +hnregs_s1 : {Nat.is_le(nregs, Lg.St.nregs(s1)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), enregs1) :
      {Nat.is_le(nregs, _) == True{} : Bool}
    hnregs0
  +h7_s1 : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s1)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), enregs1) :
      {Nat.is_le(Cg.Cg.r.first(ar), _) == True{} : Bool}
    h7
  +hlen_s1 : {Nat.is_lt(List.length(&2, El.Arg, p_args), Lg.St.nregs(s1)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), enregs1) :
      {Nat.is_lt(List.length(&2, El.Arg, p_args), _) == True{} : Bool}
    hlen_p
  k(L2, hcg_new, hacc2, hres2, hnregs_s1, h7_s1, hlen_s1)

def se.ret.own.go(+os: List<&2, SS.OwnItem>, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +uses_loop: Bool, +loop_in: Bool, +dst: Nat,
  +v: Bk.Term, +target: Bk.Term, +st0: Cr.Cir.State, +st: Cr.Cir.State, +L: List<&2, U32>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +cres: U32,
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os),
      List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  hacc: se.DecAcc(x, meta, st0, st, L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(st0)),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(st0)) == True{} : Bool},
  +hres: {Lg.St.reg(st, Cg.Cg.r.res(ar)) == cres : U32},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +h7: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st)) == True{} : Bool},
  +hin_os: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hlen_p: {Nat.is_lt(List.length(&2, El.Arg, p_args), Lg.St.nregs(st)) == True{} : Bool},
  +epar: {List.length(&2, El.Arg, p_args) == ar : Nat},
  +code: U32,
  finish: se.ret.Finish(code, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args, rs_caller, sp, fs, v, target, bd),
  hdecs: DecSSs(List.length(&2, SS.OwnItem, os), extra),
  hdp: DecSSs(ar, extra)) ->
  SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_list(SS.OwnItems.regs(os)), st,
    s1 => SS.Exec(x, bd, R.Funcs(extra),
      Mc.M.do([Cg.Cg.dec_params(ar), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s1,
      s2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args,
        rs_caller, sp, fs, target, bd, s2))):
  match os:
    case Nil{}:
      pb = se.ret.params.go(List.length(&2, El.Arg, p_args),
        x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, v, target,
        st0, st, L, p_args, {==}, p_args, rs_caller, sp, fs, bd, cres,
        se.cgh.roots_eq(x, meta, nregs, st, L,
          Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, Nil{}),
            List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
          Con{Hp.Rt{cres, 0n, v}, List.append(&2, Hp.Rt, SS.ParamRts.go(st, p_args, 0n), rs_caller)},
          sp, fs, hh, {==}),
        hacc, mp, rm0, hic0, hres, h7, hlen_p, code, finish,
        se.decss.cast(extra, ar, List.length(&2, El.Arg, p_args),
          Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, epar), hdp))
      +setsStmt : Cr.Cir.Stmt = Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])
      pb2 = se.exec.decparams_cast(x, bd, extra, st, List.length(&2, El.Arg, p_args), ar, epar,
        s1 => SS.Exec(x, bd, R.Funcs(extra), setsStmt, s1,
          s2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args,
            rs_caller, sp, fs, target, bd, s2)), pb)
      tailEx : SS.Exec(x, bd, R.Funcs(extra),
        Mc.M.do([Cg.Cg.dec_params(ar), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), st,
        s2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args,
          rs_caller, sp, fs, target, bd, s2)) =
        se.exec.seq(x, bd, R.Funcs(extra), Cg.Cg.dec_params(ar), setsStmt, st,
          s2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args,
            rs_caller, sp, fs, target, bd, s2), pb2)
      se.exec.nop(x, bd, R.Funcs(extra), st,
        s1 => SS.Exec(x, bd, R.Funcs(extra),
          Mc.M.do([Cg.Cg.dec_params(ar), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s1,
          s2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args,
            rs_caller, sp, fs, target, bd, s2)), tailEx)
    case Con{SS.OwnItem{+rr, +tt}, +rest}:
      (+hsa0, +hmem0) = hacc
      (hdec1, hdecr) = hdecs
      +h1 = K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), rr) && Nat.is_lt(rr, nregs),
        SS.RegsInRange(SS.OwnItems.regs(rest), Cg.Cg.r.first(ar), nregs), hin_os)
      +h2 = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), rr) && Nat.is_lt(rr, nregs),
        SS.RegsInRange(SS.OwnItems.regs(rest), Cg.Cg.r.first(ar), nregs), hin_os)
      +hlt_r_n : {Nat.is_lt(rr, nregs) == True{} : Bool} = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), rr), Nat.is_lt(rr, nregs), h1)
      +hlt_r_st : {Nat.is_lt(rr, Lg.St.nregs(st)) == True{} : Bool} = se.nat_lt_via(rr, nregs, Lg.St.nregs(st), hlt_r_n, hnregs)
      +hr = Lg.reg.some(st, rr, hlt_r_st)
      +cc = Lg.St.reg(st, rr)
      +resRt : Hp.Rt = Hp.Rt{cres, 0n, v}
      +rrt : Hp.Rt = Hp.Rt{cc, 0n, tt}
      +tail0 : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, rest),
        List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
      +hpull = se.cgh_pull_mid(x, meta, nregs, st, L, [resRt], [], rrt, tail0, sp, fs, [], hh)
      +rs_pass : List<&2, Hp.Rt> = Con{resRt, tail0}
      Q2 : Cr.Cir.State -> Type =
        s1 => SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_list(SS.OwnItems.regs(rest)), s1,
          s2 => SS.Exec(x, bd, R.Funcs(extra),
            Mc.M.do([Cg.Cg.dec_params(ar), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s2,
            s3 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args,
              rs_caller, sp, fs, target, bd, s3)))
      decEx = se.dec.exec(x, meta, extra, nregs, st, L, rs_pass, sp, fs, rr, cc, 0n, tt, bd, hpull, hr,
        mp, se.g.rm(x, meta, st0, st, rm0, hsa0), se.g.ic(x, meta, st0, st, rm0, hic0, hsa0), hdec1, Q2,
        +s1 => q1 =>
          se.ret.own.step(x, meta, nregs, ar, st0, st, s1, L, rs_pass, rest, p_args, rs_caller, sp, fs, bd,
            cres, v, (hsa0, hmem0), hres, hnregs, h7, hlen_p, {==}, q1, Q2(s1),
            +L2 => +hcg_new => hacc2 => +hres2 => +hnregs_s1 => +h7_s1 => +hlen_s1 =>
              se.ret.own.go(rest, x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, v, target,
                st0, s1, L2, p_args, rs_caller, sp, fs, bd, cres, hcg_new, hacc2, mp, rm0, hic0, hres2,
                hnregs_s1, h7_s1, h2, hlen_s1, epar, code, finish, hdecr, hdp)))
      se.exec.seq(x, bd, R.Funcs(extra), Mc.M.dec(rr), Cg.Cg.dec_list(SS.OwnItems.regs(rest)), st,
        s2 => SS.Exec(x, bd, R.Funcs(extra),
          Mc.M.do([Cg.Cg.dec_params(ar), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s2,
          s3 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st0, p_args,
            rs_caller, sp, fs, target, bd, s3)),
        decEx)

def se.ret.exec(
  +x: Hp.Cx,
  +meta: Mc.Img.Trie,
  +extra: List<&2, Cr.Cir.Func>,
  +nregs: Nat,
  +self_k: List<&2, Word(8n)>,
  +ar: Nat,
  +qm: U32,
  +uses_loop: Bool,
  +loop_in: Bool,
  +dst: Nat,
  +v: Bk.Term,
  +target: Bk.Term,
  +st: Cr.Cir.State,
  +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>,
  +sp: U32,
  +fs: List<&2, A.AF>,
  +bd: SS.Bound,
  +hdst: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nregs, os) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, dst), 0n, v},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  hdo: DecSSs(List.length(&2, SS.OwnItem, os), extra),
  hdp: DecSSs(ar, extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +code: U32,
  finish: se.ret.Finish(code, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, p_args, rs_caller, sp, fs, v, target, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)), Cg.Cg.dec_list(SS.OwnItems.regs(os)), Cg.Cg.dec_params(ar),
      Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), st,
    st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)):
  +R : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os),
    List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +hnregs : {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool} =
    se.op.cgh_nregs(x, meta, nregs, st, L, Con{Hp.Rt{Lg.St.reg(st, dst), 0n, v}, R}, sp, fs, hh)
  +hdst_lt : {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool} =
    se.nat_lt_via(dst, nregs, Lg.St.nregs(st), hdst, hnregs)
  +h7_st : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st)) == True{} : Bool} =
    se.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st), har, hnregs)
  +epar : {List.length(&2, El.Arg, p_args) == ar : Nat} =
    K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar, hpar_len)
  +h_ar_lt_nregs : {Nat.is_lt(ar, nregs) == True{} : Bool} =
    se.nat_lt_via(ar, Cg.Cg.r.first(ar), nregs, se.nat_lt_add7(ar), har)
  +h_len_lt_nregs : {Nat.is_lt(List.length(&2, El.Arg, p_args), nregs) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_lt(List.length(&2, El.Arg, p_args), nregs), Nat.is_lt(ar, nregs), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, nregs), List.length(&2, El.Arg, p_args), ar, epar),
      h_ar_lt_nregs)
  +hlen_p_st : {Nat.is_lt(List.length(&2, El.Arg, p_args), Lg.St.nregs(st)) == True{} : Bool} =
    se.nat_lt_via(List.length(&2, El.Arg, p_args), nregs, Lg.St.nregs(st), h_len_lt_nregs, hnregs)
  +hin_os : {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nregs) == True{} : Bool} =
    K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)),
      SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nregs), hos)
  +cres : U32 = Lg.St.reg(st, dst)
  +hlt_res : {Nat.is_lt(Cg.Cg.r.res(ar), Lg.St.nregs(st)) == True{} : Bool} =
    se.nat_lt_via(Cg.Cg.r.res(ar), Cg.Cg.r.first(ar), Lg.St.nregs(st), se.nat_lt_res(ar), h7_st)
  +s_set : Cr.Cir.State = Lg.St.set(st, Cg.Cg.r.res(ar), cres)
  +hres_set : {Lg.St.reg(s_set, Cg.Cg.r.res(ar)) == cres : U32} =
    se.tr.st_set_reg_hit(st, Cg.Cg.r.res(ar), cres, hlt_res)
  +en_set : {Lg.St.nregs(s_set) == Lg.St.nregs(st) : Nat} =
    se.rv.st_set_nregs(st, Cg.Cg.r.res(ar), cres)
  +hnregs_set : {Nat.is_le(nregs, Lg.St.nregs(s_set)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s_set), Lg.St.nregs(st), en_set) :
      {Nat.is_le(nregs, _) == True{} : Bool}
    hnregs
  +h7_set : {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(s_set)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s_set), Lg.St.nregs(st), en_set) :
      {Nat.is_le(Cg.Cg.r.first(ar), _) == True{} : Bool}
    h7_st
  +hlen_p_set : {Nat.is_lt(List.length(&2, El.Arg, p_args), Lg.St.nregs(s_set)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s_set), Lg.St.nregs(st), en_set) :
      {Nat.is_lt(List.length(&2, El.Arg, p_args), _) == True{} : Bool}
    hlen_p_st
  +hh_set_raw = se.tr.cgh_set(x, meta, nregs, st, Cg.Cg.r.res(ar), cres, L,
    Con{Hp.Rt{cres, 0n, v}, R}, sp, fs, [], hh)
  +hres_lt_lo : {Nat.is_lt(Cg.Cg.r.res(ar), Cg.Cg.r.first(ar)) == True{} : Bool} =
    se.nat_lt_res(ar)
  +e_own_set = se.own_rts.set_miss(os, Cg.Cg.r.first(ar), Cg.Cg.r.res(ar), cres, st, nregs, hres_lt_lo, hin_os)
  +hle_ar_succ : {Nat.is_le(ar, 1n+ar) == True{} : Bool} =
    se.nat_le_of_lt(ar, 1n+ar, se.nat_lt_of_succ_le(ar, 1n+ar, se.nat_le_refl(1n+ar)))
  +hle_pr : {Nat.is_le(Nat.add(0n, List.length(&2, El.Arg, p_args)), Cg.Cg.r.res(ar)) == True{} : Bool} =
    Equal.trans(Bool, Nat.is_le(List.length(&2, El.Arg, p_args), 1n+ar), Nat.is_le(ar, 1n+ar), True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(z, 1n+ar), List.length(&2, El.Arg, p_args), ar, epar), hle_ar_succ)
  +e_pr_set = se.prts.set_miss(p_args, 0n, Cg.Cg.r.res(ar), cres, st, hle_pr)
  +e_own_oldnew : {SS.OwnItems.rts(st, os) == SS.OwnItems.rts(s_set, os) : List<&2, Hp.Rt>} =
    Equal.sym(List<&2, Hp.Rt>, SS.OwnItems.rts(s_set, os), SS.OwnItems.rts(st, os), e_own_set)
  +e_pr_oldnew : {SS.ParamRts.go(st, p_args, 0n) == SS.ParamRts.go(s_set, p_args, 0n) : List<&2, Hp.Rt>} =
    Equal.sym(List<&2, Hp.Rt>, SS.ParamRts.go(s_set, p_args, 0n), SS.ParamRts.go(st, p_args, 0n), e_pr_set)
  +e_rr_oldnew : {List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller) ==
                  List.append(&2, Hp.Rt, SS.ParamRts.go(s_set, p_args, 0n), rs_caller) : List<&2, Hp.Rt>} =
    se.append_cong(Hp.Rt, SS.ParamRts.go(st, p_args, 0n), SS.ParamRts.go(s_set, p_args, 0n),
      rs_caller, rs_caller, e_pr_oldnew, {==})
  +e_tail_oldnew : {R == List.append(&2, Hp.Rt, SS.OwnItems.rts(s_set, os),
      List.append(&2, Hp.Rt, SS.ParamRts.go(s_set, p_args, 0n), rs_caller)) : List<&2, Hp.Rt>} =
    se.append_cong(Hp.Rt, SS.OwnItems.rts(st, os), SS.OwnItems.rts(s_set, os),
      List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller),
      List.append(&2, Hp.Rt, SS.ParamRts.go(s_set, p_args, 0n), rs_caller), e_own_oldnew, e_rr_oldnew)
  +hnew_tail : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.OwnItems.rts(s_set, os),
    List.append(&2, Hp.Rt, SS.ParamRts.go(s_set, p_args, 0n), rs_caller))
  +e_roots_oldnew : {Con{Hp.Rt{cres, 0n, v}, R} == Con{Hp.Rt{cres, 0n, v}, hnew_tail} : List<&2, Hp.Rt>} =
    Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{cres, 0n, v}, z}, R, hnew_tail, e_tail_oldnew)
  +hh_set = se.cgh.roots_eq(x, meta, nregs, s_set, L,
    Con{Hp.Rt{cres, 0n, v}, R}, Con{Hp.Rt{cres, 0n, v}, hnew_tail}, sp, fs, hh_set_raw, e_roots_oldnew)
  hacc_set = se.dec_acc.set(x, meta, st, Cg.Cg.r.res(ar), cres, L, bd, hmem)
  ownEx = se.ret.own.go(os, x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, v, target,
    st, s_set, L, p_args, rs_caller, sp, fs, bd, cres, hh_set, hacc_set, mp, rm, hic, hres_set,
    hnregs_set, h7_set, hin_os, hlen_p_set, epar, code, finish, hdo, hdp)
  +decList : Cr.Cir.Stmt = Cg.Cg.dec_list(SS.OwnItems.regs(os))
  +decPars : Cr.Cir.Stmt = Cg.Cg.dec_params(ar)
  +setSt : Cr.Cir.Stmt = Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(code))
  +setCt : Cr.Cir.Stmt = Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))
  +tail2 : Cr.Cir.Stmt = Mc.M.do([decPars, setSt, setCt])
  TailQ : Cr.Cir.State -> Type =
    s2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, p_args,
      rs_caller, sp, fs, target, bd, s2)
  tailEx = se.exec.seq(x, bd, R.Funcs(extra), decList, tail2, s_set, TailQ, ownEx)
  Qset : Cr.Cir.State -> Type =
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([decList, decPars, setSt, setCt]), s1, TailQ)
  setEx = se.exec.set(x, bd, R.Funcs(extra), Cg.Cg.r.res(ar), Mc.M.g(dst), st, cres, Qset,
    Lg.reg.some(st, dst, hdst_lt), hlt_res, tailEx)
  se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(Cg.Cg.r.res(ar), Mc.M.g(dst)),
    Mc.M.do([decList, decPars, setSt, setCt]), st, TailQ, setEx)

def se.op.ret_val(x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, v, target,
  st, L, os, p_args, rs_caller, sp, fs, bd, hdst, har, hpar_len, hos, hv, hh, hs, hmem, hdo, hdp, mp, rm, hic):
  se.ret.exec(x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, v, target,
    st, L, os, p_args, rs_caller, sp, fs, bd, hdst, har, hpar_len, hos, hh, hmem, hdo, hdp, mp, rm, hic, 1,
    +s => +L2 => +hc => +hcg => +hm =>
      +c = U32.is_zero(Lg.St.reg(s, Cg.Cg.r.cont(ar)))
      +g = SS.CgH(x, meta, nregs, s, L2, Con{Hp.Rt{Lg.St.reg(s, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, [])
      +m = SS.MemOk(x, st, s, L2, bd)
      +h = K.bool.and_i(c, g, hc, hcg)
      +a = El.Eval.vals(Hp.Cx.ds(x), v, False{})
      (L2, (v, (K.bool.and_i(c && g && a, m, K.bool.and_i(c && g, a, h, hv), hm), hs))))

def se.op.ret_eval(x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, v, target,
  st, L, os, p_args, rs_caller, sp, fs, bd, hdst, har, hpar_len, hos, hh, hs, hmem, hdo, hdp, mp, rm, hic):
  se.ret.exec(x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, v, target,
    st, L, os, p_args, rs_caller, sp, fs, bd, hdst, har, hpar_len, hos, hh, hmem, hdo, hdp, mp, rm, hic, 2,
    +s => +L2 => +hc => +hcg => +hm =>
      +c = U32.is_zero(Lg.St.reg(s, Cg.Cg.r.cont(ar)))
      +g = SS.CgH(x, meta, nregs, s, L2, Con{Hp.Rt{Lg.St.reg(s, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, [])
      +m = SS.MemOk(x, st, s, L2, bd)
      +h = K.bool.and_i(c, g, hc, hcg)
      (L2, (v, (K.bool.and_i(c && g, m, h, hm), Inl{hs}))))

# =============================================================================
# Section 4: Cg.expr Combinators (finish_val, join_let, join_con/succ/tup, calls)
# =============================================================================

def se.out.stmt(o: Cg.Cg.Out) -> Cr.Cir.Stmt:
  match o:
    case Cg.Cg.Out{s, _, _, _, _, _, _}:
      s

def se.out.mr(o: Cg.Cg.Out) -> Nat:
  match o:
    case Cg.Cg.Out{_, mr, _, _, _, _, _}:
      mr

def se.out.cf(o: Cg.Cg.Out) -> Bool:
  match o:
    case Cg.Cg.Out{_, _, _, cf, _, _, _}:
      cf

def se.out.ul(o: Cg.Cg.Out) -> Bool:
  match o:
    case Cg.Cg.Out{_, _, _, _, _, ul, _}:
      ul

def se.ao.stmt(ao: Cg.Cg.ArgsOut) -> Cr.Cir.Stmt:
  match ao:
    case Cg.Cg.ArgsOut{s, _, _, _, _, _, _}:
      s

def se.ao.regs(ao: Cg.Cg.ArgsOut) -> List<&2, Nat>:
  match ao:
    case Cg.Cg.ArgsOut{_, rs, _, _, _, _, _}:
      rs

def se.ao.nr(ao: Cg.Cg.ArgsOut) -> Nat:
  match ao:
    case Cg.Cg.ArgsOut{_, _, nr, _, _, _, _}:
      nr

def se.ao.mr(ao: Cg.Cg.ArgsOut) -> Nat:
  match ao:
    case Cg.Cg.ArgsOut{_, _, _, mr, _, _, _}:
      mr

def se.ao.cf(ao: Cg.Cg.ArgsOut) -> Bool:
  match ao:
    case Cg.Cg.ArgsOut{_, _, _, _, _, cf, _}:
      cf

def se.nat_max_le_l(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_le(Cg.Cg.nat_max(a, b), c) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  K.bool.case(Nat.is_ge(a, b), {Nat.is_le(a, c) == True{} : Bool},
    +ht =>
      %ht : {Nat.is_le(Bool.pick(Nat, _, a, b), c) == True{} : Bool}
      h,
    +hf =>
      +hbc : {Nat.is_le(b, c) == True{} : Bool} =
        (%hf : {Nat.is_le(Bool.pick(Nat, _, a, b), c) == True{} : Bool}; h)
      +hab : {Nat.is_le(a, b) == True{} : Bool} =
        se.nat_lt_false_to_le(b, a,
          K.bool.case(Nat.is_lt(b, a), {Nat.is_lt(b, a) == False{} : Bool},
            +ht2 => K.bool.tf({Nat.is_lt(b, a) == False{} : Bool},
              Equal.trans(Bool, True{}, Nat.is_le(b, a), False{},
                Equal.sym(Bool, Nat.is_le(b, a), True{}, se.nat_le_trans(b, 1n+b, a, se.nat_le_succ_r(b, b, se.nat_le_refl(b)), se.nat_succ_le_of_lt(b, a, ht2))), Equal.trans(Bool, Nat.is_le(b, a), Nat.is_ge(a, b), False{}, Equal.sym(Bool, Nat.is_ge(a, b), Nat.is_le(b, a), se.nat_ge_is_le(a, b)), hf))),
            +hf2 => hf2))
      se.nat_le_trans(a, b, c, hab, hbc))

def se.nat_max_le_r(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_le(Cg.Cg.nat_max(a, b), c) == True{} : Bool}) ->
  {Nat.is_le(b, c) == True{} : Bool}:
  K.bool.case(Nat.is_ge(a, b), {Nat.is_le(b, c) == True{} : Bool},
    +ht =>
      +hac : {Nat.is_le(a, c) == True{} : Bool} =
        (%ht : {Nat.is_le(Bool.pick(Nat, _, a, b), c) == True{} : Bool}; h)
      se.nat_le_trans(b, a, c, Equal.trans(Bool, Nat.is_le(b, a), Nat.is_ge(a, b), True{}, Equal.sym(Bool, Nat.is_ge(a, b), Nat.is_le(b, a), se.nat_ge_is_le(a, b)), ht), hac),
    +hf =>
      %hf : {Nat.is_le(Bool.pick(Nat, _, a, b), c) == True{} : Bool}
      h)

def se.u32_to_nat_zero(+v: U32, +hz: {U32.is_zero(v) == True{} : Bool}) -> {U32.to_nat(v) == 0n : Nat}:
  +ez : {v == 0 : U32} = se.u32_eq_ok(v, 0, hz)
  %Equal.sym(U32, v, 0, ez) : {U32.to_nat(_) == 0n : Nat}
  {==}

def se.nat_double_zero(a: Nat, +h: {Nat.double(a) == 0n : Nat}) -> {a == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      K.bool.ff({1n+p == 0n : Nat}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 2n+Nat.double(p), 0n, h))

def se.word_to_nat_zero(n: Nat, w: Word(n)) ->
  {Word.to_nat(n, w) == 0n : Nat} -> {w == K.word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      h => {==}
    case 1n++p WCon{False{}, +t}:
      h =>
        +et : {Word.to_nat(p, t) == 0n : Nat} =
          se.nat_double_zero(Word.to_nat(p, t), h)
        Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, t, K.word.zero(p), se.word_to_nat_zero(p, t, et))
    case 1n++p WCon{True{}, +t}:
      h =>
        K.bool.ff({WCon{True{}, t} == WCon{False{}, K.word.zero(p)} : Word(1n+p)},
          Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+Nat.double(Word.to_nat(p, t)), 0n, h))

def se.u32_to_nat_zero_eq(v: U32) -> {U32.to_nat(v) == 0n : Nat} -> {v == 0 : U32}:
  match v:
    case U32{+w}:
      en => Equal.cong(Word(32n), U32, z => U32{z}, w, K.word.zero(32n), se.word_to_nat_zero(32n, w, en))

def se.u32_to_nat_ne_zero(+v: U32, +hnz: {U32.is_zero(v) == False{} : Bool}) ->
  {Nat.is_eq(U32.to_nat(v), 0n) == False{} : Bool}:
  K.bool.case(Nat.is_eq(U32.to_nat(v), 0n), {Nat.is_eq(U32.to_nat(v), 0n) == False{} : Bool},
    +ht =>
      +ev0 = se.u32_to_nat_zero_eq(v, K.nat.is_eq_ok(U32.to_nat(v), 0n, ht))
      +hz : {U32.is_zero(v) == True{} : Bool} =
        %Equal.sym(U32, v, 0, ev0) : {U32.is_zero(_) == True{} : Bool}
        {==}
      K.bool.tf({Nat.is_eq(U32.to_nat(v), 0n) == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_zero(v), False{},
        Equal.sym(Bool, U32.is_zero(v), True{}, hz), hnz)),
    +hf => hf)

# Helper: extract nregs <= Lg.St.nregs(st2) linearly from NonTailPost.of
def se.nontail_with_nregs(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +dst: Nat, +can_fail: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State,
  h: SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, can_fail, loop_in,
       st, os, p_args, rs_caller, sp, fs, target, bd, st2)
) -> {Nat.is_le(nregs, Lg.St.nregs(st2)) == True{} : Bool} &
     SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, can_fail, loop_in,
       st, os, p_args, rs_caller, sp, fs, target, bd, st2):
  match code_n h:
    case 0n h0:
      (+L2, p1) = h0
      (+v, p2) = p1
      (+hb, hst) = p2
      +h1 = K.bool.and_l(SS.CgH(x, meta, nregs, st2, L2,
        Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v},
          List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
        sp, fs, []) && SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(ar)}) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st, st2, L2, bd), hb)
      +h2 = K.bool.and_l(SS.CgH(x, meta, nregs, st2, L2,
        Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v},
          List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
        sp, fs, []) && SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(ar)}), El.Eval.vals(Hp.Cx.ds(x), v, False{}), h1)
      (se.op.cgh_nregs(x, meta, nregs, st2, L2,
        Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v},
          List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
        sp, fs, K.bool.and_l(SS.CgH(x, meta, nregs, st2, L2,
          Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v},
            List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
          sp, fs, []), SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(ar)}), h2)),
       (L2, (v, (hb, hst))))
    case 1n he:
      Empty.absurd({Nat.is_le(nregs, Lg.St.nregs(st2)) == True{} : Bool} &
        SS.NonTailPost.of(1n, x, meta, nregs, self_k, ar, nr, dst, can_fail, loop_in,
          st, os, p_args, rs_caller, sp, fs, target, bd, st2), he)
    case 2n Tuple{+L2, hb_raw}:
      +hb : {can_fail && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []) &&
        SS.MemOk(x, st, st2, L2, bd) == True{} : Bool} = hb_raw
      +h1 = K.bool.and_l(can_fail && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []),
        SS.MemOk(x, st, st2, L2, bd), hb)
      (se.op.cgh_nregs(x, meta, nregs, st2, L2,
        Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs,
        K.bool.and_r(can_fail && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
          SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []), h1)),
       (L2, hb))
    case 3n h3:
      (+L2, p1) = h3
      (+hb, hstk) = p1
      +h1 = K.bool.and_l(can_fail && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st, st2, L2, bd), hb)
      (se.op.cgh_nregs(x, meta, nregs, st2, L2, rs_caller, sp, fs,
        K.bool.and_r(can_fail && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
          SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), h1)),
       (L2, (hb, hstk)))
    case 4n Tuple{+L2, hb_raw}:
      +hb : {can_fail && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) &&
        SS.MemOk(x, st, st2, L2, bd) == True{} : Bool} = hb_raw
      +h1 = K.bool.and_l(can_fail && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
        SS.MemOk(x, st, st2, L2, bd), hb)
      (se.op.cgh_nregs(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs,
        K.bool.and_r(can_fail && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
          SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []), h1)),
       (L2, hb))
    case 5n+p he:
      Empty.absurd({Nat.is_le(nregs, Lg.St.nregs(st2)) == True{} : Bool} &
        SS.NonTailPost.of(5n+p, x, meta, nregs, self_k, ar, nr, dst, can_fail, loop_in,
          st, os, p_args, rs_caller, sp, fs, target, bd, st2), he)

# Convert a failing NonTailPost (st != 0) into TailPost (code 2/3/4)
def se.nontail_fail_to_tail(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +nr: Nat, +dst: Nat, +can_fail: Bool, +uses_loop: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State,
  +hne0: {Nat.is_eq(code_n, 0n) == False{} : Bool},
  h: SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, can_fail, loop_in,
       st, os, p_args, rs_caller, sp, fs, target, bd, st2)
) -> SS.TailPost.of(code_n, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in,
       st, p_args, rs_caller, sp, fs, target, bd, st2):
  match code_n h:
    case 0n _:
      K.bool.tf(SS.TailPost.of(0n, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in,
        st, p_args, rs_caller, sp, fs, target, bd, st2), hne0)
    case 1n he:
      Empty.absurd(SS.TailPost.of(1n, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in,
        st, p_args, rs_caller, sp, fs, target, bd, st2), he)
    case 2n Tuple{+L2, hb_raw}:
      +hb : {can_fail && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []) &&
        SS.MemOk(x, st, st2, L2, bd) == True{} : Bool} = hb_raw
      +p1 = K.bool.and_l(can_fail && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []),
        SS.MemOk(x, st, st2, L2, bd), hb)
      +hm = K.bool.and_r(can_fail && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []),
        SS.MemOk(x, st, st2, L2, bd), hb)
      +p2 = K.bool.and_l(can_fail && loop_in, U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
        K.bool.and_l(can_fail && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
          SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []), p1))
      +hli = K.bool.and_r(can_fail, loop_in, p2)
      +hcz = K.bool.and_r(can_fail && loop_in, U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
        K.bool.and_l(can_fail && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
          SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []), p1))
      +hh = K.bool.and_r(can_fail && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []), p1)
      (L2, (SS.CallTerm(self_k, p_args),
        (K.bool.and_i(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []),
          SS.MemOk(x, st, st2, L2, bd),
          K.bool.and_i(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
            SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []), hcz, hh), hm),
         Inr{K.bool.and_i(loop_in, C.Term.is_eq(SS.CallTerm(self_k, p_args), SS.CallTerm(self_k, p_args)),
           hli, C.term.is_eq_refl(SS.CallTerm(self_k, p_args)))})))
    case 3n h3:
      (+L2, p1) = h3
      (+hb, hstk) = p1
      +p1 = K.bool.and_l(can_fail && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st, st2, L2, bd), hb)
      +hm = K.bool.and_r(can_fail && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st, st2, L2, bd), hb)
      +hcz = K.bool.and_r(can_fail, U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
        K.bool.and_l(can_fail && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
          SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), p1))
      +hh = K.bool.and_r(can_fail && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), p1)
      (L2, (K.bool.and_i(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st, st2, L2, bd),
        K.bool.and_i(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
          SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), hcz, hh), hm), hstk))
    case 4n Tuple{+L2, hb_raw}:
      +hb : {can_fail && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) &&
        SS.MemOk(x, st, st2, L2, bd) == True{} : Bool} = hb_raw
      +p1 = K.bool.and_l(can_fail && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
        SS.MemOk(x, st, st2, L2, bd), hb)
      +hm = K.bool.and_r(can_fail && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
        SS.MemOk(x, st, st2, L2, bd), hb)
      +p2 = K.bool.and_l(can_fail && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []), p1)
      +hnli = K.bool.and_r(can_fail, Bool.not(loop_in), K.bool.and_l(can_fail && Bool.not(loop_in), U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), p2))
      +hcz = K.bool.and_r(can_fail && Bool.not(loop_in), U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), p2)
      +hh = K.bool.and_r(can_fail && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []), p1)
      (L2, K.bool.and_i(Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
        SS.MemOk(x, st, st2, L2, bd),
        K.bool.and_i(Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))),
          SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
          K.bool.and_i(Bool.not(loop_in), U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), hnli, hcz), hh), hm))
    case 5n+_ he:
      he

# Compose TailPost from st1 -> st2 back to st0 (when st0 -> st1 preserved SameFixed, ImgOK.agree, MemOk, ParamRts)
def se.tail_post.compose(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +uses_loop: Bool, +loop_in: Bool,
  +st0: Cr.Cir.State, +st1: Cr.Cir.State, +L1: List<&2, U32>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State,
  +hm01: {SS.MemOk(x, st0, st1, L1, bd) == True{} : Bool},
  +ep01: {SS.ParamRts(st1, p_args) == SS.ParamRts(st0, p_args) : List<&2, Hp.Rt>},
  h: SS.TailPost.of(code_n, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in,
       st1, p_args, rs_caller, sp, fs, target, bd, st2)
) -> SS.TailPost.of(code_n, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in,
       st0, p_args, rs_caller, sp, fs, target, bd, st2):
  match code_n h:
    case 0n h0:
      (+L2, p1) = h0
      (+pa2, p2) = p1
      (+hb, hst) = p2
      +p1 = K.bool.and_l(uses_loop && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) &&
        SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      +hm12 = K.bool.and_r(uses_loop && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) &&
        SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      (L2, (pa2, (K.bool.and_i(uses_loop && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) &&
        SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, []),
        SS.MemOk(x, st0, st2, L2, bd), p1, se.op.mem_ok_trans(x, st0, st1, st2, L1, L2, bd, hm01, hm12)), hst)))
    case 1n h1:
      (+L2, p1) = h1
      (+v, p2) = p1
      (+hb, hst) = p2
      +p1 = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st1, st2, L2, bd), hb)
      +hm12 = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st1, st2, L2, bd), hb)
      (L2, (v, (K.bool.and_i(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, v}, rs_caller}, sp, fs, []) &&
        El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st0, st2, L2, bd), p1,
        se.op.mem_ok_trans(x, st0, st1, st2, L1, L2, bd, hm01, hm12)), hst)))
    case 2n h2:
      (+L2, p1) = h2
      (+u, p2) = p1
      (+hb, hst) = p2
      +p1 = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      +hm12 = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      (L2, (u, (K.bool.and_i(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []),
        SS.MemOk(x, st0, st2, L2, bd), p1, se.op.mem_ok_trans(x, st0, st1, st2, L1, L2, bd, hm01, hm12)), hst)))
    case 3n h3:
      (+L2, p1) = h3
      (+hb, hst) = p1
      +p1 = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st1, st2, L2, bd), hb)
      +hm12 = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st1, st2, L2, bd), hb)
      (L2, (K.bool.and_i(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st0, st2, L2, bd),
        p1, se.op.mem_ok_trans(x, st0, st1, st2, L1, L2, bd, hm01, hm12)), hst))
    case 4n Tuple{+L2, hb_raw}:
      +hb : {Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller), sp, fs, []) &&
        SS.MemOk(x, st1, st2, L2, bd) == True{} : Bool} = hb_raw
      +p1 = K.bool.and_l(Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller), sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      +hm12 = K.bool.and_r(Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller), sp, fs, []),
        SS.MemOk(x, st1, st2, L2, bd), hb)
      +p1b : {Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st0, p_args), rs_caller), sp, fs, []) == True{} : Bool} =
        %ep01 :
          {Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
            SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) == True{} : Bool}
        p1
      (L2, K.bool.and_i(Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st0, p_args), rs_caller), sp, fs, []),
        SS.MemOk(x, st0, st2, L2, bd), p1b, se.op.mem_ok_trans(x, st0, st1, st2, L1, L2, bd, hm01, hm12)))
    case 5n+_ he:
      he

# ParamRts / OwnItems.rts preserved under FrameBelow (boolean disjointness predicates!)
def se.param_rts.frame.go(args: List<&2, El.Arg>, +i: Nat, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +nr: Nat, +ws: List<&2, Nat>,
  +hf: {SS.FrameBelow(st1, st2, nr, ws) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(i, List.length(&2, El.Arg, args)), nr) == True{} : Bool},
  +hdisj: {se.disj_range(List.length(&2, El.Arg, args), i, ws) == True{} : Bool}) ->
  {SS.ParamRts.go(st2, args, i) == SS.ParamRts.go(st1, args, i) : List<&2, Hp.Rt>}:
  match args:
    case Nil{}:
      {==}
    case Con{El.Arg{_, +t}, +rest}:
      +hlt_i : {Nat.is_lt(i, nr) == True{} : Bool} =
        se.nat_lt_of_succ_le(i, nr, se.nat_le_trans(1n+i, Nat.add(i, 1n+List.length(&2, El.Arg, rest)), nr,
          %Equal.sym(Nat, Nat.add(i, 1n+List.length(&2, El.Arg, rest)), 1n+Nat.add(i, List.length(&2, El.Arg, rest)),
            N.add_succ_r(i, List.length(&2, El.Arg, rest))) : {Nat.is_le(1n+i, _) == True{} : Bool}
          se.nat_le_add_r(i, List.length(&2, El.Arg, rest)), hle))
      +hnh_i : {K.Has(ws, i) == False{} : Bool} =
        se.bool_not_t(K.Has(ws, i),
          K.bool.and_l(Bool.not(K.Has(ws, i)), se.disj_range(List.length(&2, El.Arg, rest), 1n+i, ws), hdisj))
      +hdisj_r : {se.disj_range(List.length(&2, El.Arg, rest), 1n+i, ws) == True{} : Bool} =
        K.bool.and_r(Bool.not(K.Has(ws, i)), se.disj_range(List.length(&2, El.Arg, rest), 1n+i, ws), hdisj)
      +ei = se.frame_below.reg(st1, st2, nr, ws, i, hf, hlt_i, hnh_i)
      +hle_r : {Nat.is_le(Nat.add(1n+i, List.length(&2, El.Arg, rest)), nr) == True{} : Bool} =
        %N.add_succ_r(i, List.length(&2, El.Arg, rest)) : {Nat.is_le(_, nr) == True{} : Bool}
        hle
      +er = se.param_rts.frame.go(rest, 1n+i, st1, st2, nr, ws, hf, hle_r, hdisj_r)
      %Equal.sym(U32, Lg.St.reg(st2, i), Lg.St.reg(st1, i), ei) :
        {Con{Hp.Rt{_, 0n, t}, SS.ParamRts.go(st2, rest, 1n+i)} == Con{Hp.Rt{Lg.St.reg(st1, i), 0n, t}, SS.ParamRts.go(st1, rest, 1n+i)} : List<&2, Hp.Rt>}
      Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{Lg.St.reg(st1, i), 0n, t}, z},
        SS.ParamRts.go(st2, rest, 1n+i), SS.ParamRts.go(st1, rest, 1n+i), er)

def se.own_rts.frame(os: List<&2, SS.OwnItem>, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +ar: Nat, +nr: Nat, +ws: List<&2, Nat>,
  +hf: {SS.FrameBelow(st1, st2, nr, ws) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdisj: {se.disj_list(SS.OwnItems.regs(os), ws) == True{} : Bool}) ->
  {SS.OwnItems.rts(st2, os) == SS.OwnItems.rts(st1, os) : List<&2, Hp.Rt>}:
  match os:
    case Nil{}:
      {==}
    case Con{SS.OwnItem{+r, +t}, +rest}:
      +h1 = K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), r) && Nat.is_lt(r, nr),
        SS.RegsInRange(SS.OwnItems.regs(rest), Cg.Cg.r.first(ar), nr), hin)
      +h2 = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), r) && Nat.is_lt(r, nr),
        SS.RegsInRange(SS.OwnItems.regs(rest), Cg.Cg.r.first(ar), nr), hin)
      +hlt = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), r), Nat.is_lt(r, nr), h1)
      +hnh = se.bool_not_t(K.Has(ws, r),
        K.bool.and_l(Bool.not(K.Has(ws, r)), se.disj_list(SS.OwnItems.regs(rest), ws), hdisj))
      +hdisj_r = K.bool.and_r(Bool.not(K.Has(ws, r)), se.disj_list(SS.OwnItems.regs(rest), ws), hdisj)
      +er1 = se.frame_below.reg(st1, st2, nr, ws, r, hf, hlt, hnh)
      +er2 = se.own_rts.frame(rest, st1, st2, ar, nr, ws, hf, h2, hdisj_r)
      %Equal.sym(U32, Lg.St.reg(st2, r), Lg.St.reg(st1, r), er1) :
        {Con{Hp.Rt{_, 0n, t}, SS.OwnItems.rts(st2, rest)} == Con{Hp.Rt{Lg.St.reg(st1, r), 0n, t}, SS.OwnItems.rts(st1, rest)} : List<&2, Hp.Rt>}
      Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{Lg.St.reg(st1, r), 0n, t}, z},
        SS.OwnItems.rts(st2, rest), SS.OwnItems.rts(st1, rest), er2)

def se.scratch_not_lt(+ar: Nat, +r: Nat, +hlt: {Nat.is_lt(r, ar) == True{} : Bool},
  +hh: {K.Has(SS.Scratch(ar), r) == True{} : Bool}) -> {False{} == True{} : Bool}:
  +hsl = se.nat_succ_le_of_lt(r, ar, hlt)
  +h4 : {Nat.is_lt(r, 4n+ar) == True{} : Bool} = se.nat_lt_of_succ_le(r, 4n+ar, se.nat_le_trans(1n+r, ar, 4n+ar, hsl, se.nat_le_add_l(4n, ar)))
  +h5 : {Nat.is_lt(r, 5n+ar) == True{} : Bool} = se.nat_lt_of_succ_le(r, 5n+ar, se.nat_le_trans(1n+r, ar, 5n+ar, hsl, se.nat_le_add_l(5n, ar)))
  +h6 : {Nat.is_lt(r, 6n+ar) == True{} : Bool} = se.nat_lt_of_succ_le(r, 6n+ar, se.nat_le_trans(1n+r, ar, 6n+ar, hsl, se.nat_le_add_l(6n, ar)))
  K.bool.case(Nat.is_eq(4n+ar, r), {False{} == True{} : Bool},
    +e4 => se.nat_lt_irrefl_of(r, 4n+ar, h4, %Equal.sym(Nat, 4n+ar, r, K.nat.is_eq_ok(4n+ar, r, e4)) : {Nat.is_le(_, r) == True{} : Bool}; se.nat_le_refl(r)),
    +ne4 =>
      +hh2 : {Nat.is_eq(5n+ar, r) || (Nat.is_eq(6n+ar, r) || False{}) == True{} : Bool} =
        (%ne4 : {Bool.or(_, Nat.is_eq(5n+ar, r) || (Nat.is_eq(6n+ar, r) || False{})) == True{} : Bool}; hh)
      K.bool.case(Nat.is_eq(5n+ar, r), {False{} == True{} : Bool},
        +e5 => se.nat_lt_irrefl_of(r, 5n+ar, h5, %Equal.sym(Nat, 5n+ar, r, K.nat.is_eq_ok(5n+ar, r, e5)) : {Nat.is_le(_, r) == True{} : Bool}; se.nat_le_refl(r)),
        +ne5 =>
          +hh3 : {Nat.is_eq(6n+ar, r) || False{} == True{} : Bool} =
            (%ne5 : {Bool.or(_, Nat.is_eq(6n+ar, r) || False{}) == True{} : Bool}; hh2)
          K.bool.case(Nat.is_eq(6n+ar, r), {False{} == True{} : Bool},
            +e6 => se.nat_lt_irrefl_of(r, 6n+ar, h6, %Equal.sym(Nat, 6n+ar, r, K.nat.is_eq_ok(6n+ar, r, e6)) : {Nat.is_le(_, r) == True{} : Bool}; se.nat_le_refl(r)),
            +ne6 => %ne6 : {Bool.or(_, False{}) == True{} : Bool}; hh3)))

def se.scratch_not_ge(+ar: Nat, +r: Nat, +hge: {Nat.is_le(7n+ar, r) == True{} : Bool},
  +hh: {K.Has(SS.Scratch(ar), r) == True{} : Bool}) -> {False{} == True{} : Bool}:
  K.bool.case(Nat.is_eq(4n+ar, r), {False{} == True{} : Bool},
    +e4 => se.nat_lt_irrefl_of(4n+ar, 7n+ar, se.nat_lt_of_succ_le(4n+ar, 7n+ar, se.nat_le_add_l(2n, 5n+ar)),
      %Equal.sym(Nat, 4n+ar, r, K.nat.is_eq_ok(4n+ar, r, e4)) : {Nat.is_le(7n+ar, _) == True{} : Bool}; hge),
    +ne4 =>
      +hh2 : {Nat.is_eq(5n+ar, r) || (Nat.is_eq(6n+ar, r) || False{}) == True{} : Bool} =
        (%ne4 : {Bool.or(_, Nat.is_eq(5n+ar, r) || (Nat.is_eq(6n+ar, r) || False{})) == True{} : Bool}; hh)
      K.bool.case(Nat.is_eq(5n+ar, r), {False{} == True{} : Bool},
        +e5 => se.nat_lt_irrefl_of(5n+ar, 7n+ar, se.nat_lt_of_succ_le(5n+ar, 7n+ar, se.nat_le_add_l(1n, 6n+ar)),
          %Equal.sym(Nat, 5n+ar, r, K.nat.is_eq_ok(5n+ar, r, e5)) : {Nat.is_le(7n+ar, _) == True{} : Bool}; hge),
        +ne5 =>
          +hh3 : {Nat.is_eq(6n+ar, r) || False{} == True{} : Bool} =
            (%ne5 : {Bool.or(_, Nat.is_eq(6n+ar, r) || False{}) == True{} : Bool}; hh2)
          K.bool.case(Nat.is_eq(6n+ar, r), {False{} == True{} : Bool},
            +e6 => se.nat_lt_irrefl_of(6n+ar, 7n+ar, se.nat_lt_of_succ_le(6n+ar, 7n+ar, se.nat_le_refl(7n+ar)),
              %Equal.sym(Nat, 6n+ar, r, K.nat.is_eq_ok(6n+ar, r, e6)) : {Nat.is_le(7n+ar, _) == True{} : Bool}; hge),
            +ne6 => %ne6 : {Bool.or(_, False{}) == True{} : Bool}; hh3)))

def se.has_scratch_false(+ar: Nat, +r: Nat, +h: {Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r) == True{} : Bool}) ->
  {K.Has(SS.Scratch(ar), r) == False{} : Bool}:
  K.bool.case(K.Has(SS.Scratch(ar), r), {K.Has(SS.Scratch(ar), r) == False{} : Bool},
    +ht =>
      +hbad : {False{} == True{} : Bool} =
        K.bool.case(Nat.is_lt(r, ar), {False{} == True{} : Bool},
          +hlt => se.scratch_not_lt(ar, r, hlt, ht),
          +hnlt =>
            +hge : {Nat.is_le(Cg.Cg.r.first(ar), r) == True{} : Bool} =
              (%hnlt : {Bool.or(_, Nat.is_le(Cg.Cg.r.first(ar), r)) == True{} : Bool}; h)
            se.scratch_not_ge(ar, r, hge, ht))
      K.bool.ff({K.Has(SS.Scratch(ar), r) == False{} : Bool}, hbad),
    +hf => hf)

def se.regs_in_range_ge(rs: List<&2, Nat>, +lo: Nat, +hi: Nat, +r: Nat,
  +hin: {SS.RegsInRange(rs, lo, hi) == True{} : Bool},
  +hh: {K.Has(rs, r) == True{} : Bool}) -> {Nat.is_le(lo, r) == True{} : Bool}:
  match rs:
    case Nil{}:
      K.bool.ff({Nat.is_le(lo, r) == True{} : Bool}, hh)
    case Con{+x, +rest}:
      +h1 = K.bool.and_l(Nat.is_le(lo, x) && Nat.is_lt(x, hi), SS.RegsInRange(rest, lo, hi), hin)
      +h2 = K.bool.and_r(Nat.is_le(lo, x) && Nat.is_lt(x, hi), SS.RegsInRange(rest, lo, hi), hin)
      K.bool.case(Nat.is_eq(x, r), {Nat.is_le(lo, r) == True{} : Bool},
        +eq =>
          %K.nat.is_eq_ok(x, r, eq) : {Nat.is_le(lo, _) == True{} : Bool}
          K.bool.and_l(Nat.is_le(lo, x), Nat.is_lt(x, hi), h1),
        +ne =>
          se.regs_in_range_ge(rest, lo, hi, r, h2,
            (%ne : {Bool.or(_, K.Has(rest, r)) == True{} : Bool}; hh)))

def se.regs_in_range_weaken(rs: List<&2, Nat>, +lo: Nat, +hi1: Nat, +hi2: Nat,
  +hle: {Nat.is_le(hi1, hi2) == True{} : Bool},
  +hin: {SS.RegsInRange(rs, lo, hi1) == True{} : Bool}) -> {SS.RegsInRange(rs, lo, hi2) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +h1 = K.bool.and_l(Nat.is_le(lo, x) && Nat.is_lt(x, hi1), SS.RegsInRange(rest, lo, hi1), hin)
      +h2 = K.bool.and_r(Nat.is_le(lo, x) && Nat.is_lt(x, hi1), SS.RegsInRange(rest, lo, hi1), hin)
      K.bool.and_i(Nat.is_le(lo, x) && Nat.is_lt(x, hi2), SS.RegsInRange(rest, lo, hi2),
        K.bool.and_i(Nat.is_le(lo, x), Nat.is_lt(x, hi2),
          K.bool.and_l(Nat.is_le(lo, x), Nat.is_lt(x, hi1), h1),
          se.nat_lt_of_succ_le(x, hi2, se.nat_le_trans(1n+x, hi1, hi2, se.nat_succ_le_of_lt(x, hi1, K.bool.and_r(Nat.is_le(lo, x), Nat.is_lt(x, hi1), h1)), hle))),
        se.regs_in_range_weaken(rest, lo, hi1, hi2, hle, h2))

def se.owned_ok.weaken(+ar: Nat, +nr1: Nat, +nr2: Nat, +os: List<&2, SS.OwnItem>,
  +hle: {Nat.is_le(nr1, nr2) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nr1, os) == True{} : Bool}) -> {SS.OwnedOk(ar, nr2, os) == True{} : Bool}:
  +hnd = K.bool.and_l(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr1), hos)
  +hir = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr1), hos)
  K.bool.and_i(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr2),
    hnd, se.regs_in_range_weaken(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr1, nr2, hle, hir))

def se.disj_range_of_dst(+ar: Nat, +dst: Nat, n: Nat, +i: Nat,
  +hle: {Nat.is_le(Nat.add(i, n), ar) == True{} : Bool},
  +hdst_ne: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool}) ->
  {se.disj_range(n, i, Con{dst, SS.Scratch(ar)}) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      +hiar : {Nat.is_lt(i, ar) == True{} : Bool} =
        se.nat_lt_of_succ_le(i, ar, se.nat_le_trans(1n+i, Nat.add(i, 1n+p), ar,
          %Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), N.add_succ_r(i, p)) : {Nat.is_le(1n+i, _) == True{} : Bool}
          se.nat_le_add_r(i, p), hle))
      +hne_d : {Nat.is_eq(dst, i) == False{} : Bool} =
        K.bool.case(Nat.is_eq(dst, i), {Nat.is_eq(dst, i) == False{} : Bool},
          +eq => K.bool.ff({Nat.is_eq(dst, i) == False{} : Bool},
            se.nat_lt_irrefl_of(i, ar, hiar, se.nat_le_trans(ar, Cg.Cg.r.first(ar), i, se.nat_le_add_l(7n, ar),
              %K.nat.is_eq_ok(dst, i, eq) : {Nat.is_le(Cg.Cg.r.first(ar), _) == True{} : Bool}; hdst_ne))),
          +hf => hf)
      +hhf : {K.Has(Con{dst, SS.Scratch(ar)}, i) == False{} : Bool} =
        K.bool.or_f(Nat.is_eq(dst, i), K.Has(SS.Scratch(ar), i), hne_d,
          se.has_scratch_false(ar, i, K.bool.or_l(Nat.is_lt(i, ar), Nat.is_le(Cg.Cg.r.first(ar), i), hiar)))
      +hnot : {Bool.not(K.Has(Con{dst, SS.Scratch(ar)}, i)) == True{} : Bool} =
        %Equal.sym(Bool, K.Has(Con{dst, SS.Scratch(ar)}, i), False{}, hhf) : {Bool.not(_) == True{} : Bool}
        {==}
      +hle_r : {Nat.is_le(Nat.add(1n+i, p), ar) == True{} : Bool} =
        %N.add_succ_r(i, p) : {Nat.is_le(_, ar) == True{} : Bool}
        hle
      K.bool.and_i(Bool.not(K.Has(Con{dst, SS.Scratch(ar)}, i)), se.disj_range(p, 1n+i, Con{dst, SS.Scratch(ar)}),
        hnot, se.disj_range_of_dst(ar, dst, p, 1n+i, hle_r, hdst_ne))

def se.disj_list_of_dst(rs: List<&2, Nat>, +ar: Nat, +nr: Nat, +dst: Nat,
  +hin: {SS.RegsInRange(rs, Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdst_rs: {K.Has(rs, dst) == False{} : Bool}) ->
  {se.disj_list(rs, Con{dst, SS.Scratch(ar)}) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +h1 = K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), r) && Nat.is_lt(r, nr), SS.RegsInRange(rest, Cg.Cg.r.first(ar), nr), hin)
      +h2 = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), r) && Nat.is_lt(r, nr), SS.RegsInRange(rest, Cg.Cg.r.first(ar), nr), hin)
      +hge_r = K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), r), Nat.is_lt(r, nr), h1)
      +hne_rd : {Nat.is_eq(r, dst) == False{} : Bool} =
        K.bool.case(Nat.is_eq(r, dst), {Nat.is_eq(r, dst) == False{} : Bool},
          +eq => K.bool.tf({Nat.is_eq(r, dst) == False{} : Bool},
            (%eq : {Bool.or(_, K.Has(rest, dst)) == False{} : Bool}; hdst_rs)),
          +hf => hf)
      +hne_dr : {Nat.is_eq(dst, r) == False{} : Bool} =
        K.bool.case(Nat.is_eq(dst, r), {Nat.is_eq(dst, r) == False{} : Bool},
          +eq => K.bool.tf({Nat.is_eq(dst, r) == False{} : Bool},
            Equal.trans(Bool, True{}, Nat.is_eq(r, dst), False{},
              Equal.sym(Bool, Nat.is_eq(r, dst), True{},
                %K.nat.is_eq_ok(dst, r, eq) : {Nat.is_eq(_, dst) == True{} : Bool}; K.nat.is_eq_refl(dst)), hne_rd)),
          +hf => hf)
      +hrest_f : {K.Has(rest, dst) == False{} : Bool} =
        %hne_rd : {Bool.or(_, K.Has(rest, dst)) == False{} : Bool}
        hdst_rs
      +hhf : {K.Has(Con{dst, SS.Scratch(ar)}, r) == False{} : Bool} =
        K.bool.or_f(Nat.is_eq(dst, r), K.Has(SS.Scratch(ar), r), hne_dr,
          se.has_scratch_false(ar, r, K.bool.or_r(Nat.is_lt(r, ar), Nat.is_le(Cg.Cg.r.first(ar), r), hge_r)))
      +hnot : {Bool.not(K.Has(Con{dst, SS.Scratch(ar)}, r)) == True{} : Bool} =
        %Equal.sym(Bool, K.Has(Con{dst, SS.Scratch(ar)}, r), False{}, hhf) : {Bool.not(_) == True{} : Bool}
        {==}
      K.bool.and_i(Bool.not(K.Has(Con{dst, SS.Scratch(ar)}, r)), se.disj_list(rest, Con{dst, SS.Scratch(ar)}),
        hnot, se.disj_list_of_dst(rest, ar, nr, dst, h2, hrest_f))

def se.finish_val.tail_compose(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +ul: Bool, +loop_in: Bool, +st: Cr.Cir.State, +st1: Cr.Cir.State, +L1: List<&2, U32>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +hfa1: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hm01: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +ep01: {SS.ParamRts(st1, p_args) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>},
  +st2: Cr.Cir.State,
  tp2: SS.TailPost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st1, p_args, rs_caller, sp, fs, target, bd, st2)
) -> SS.TailPost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2):
  (+hfa2, htp2) = tp2
  +hfa02 : {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} =
    K.bool.and_i(SS.SameFixed(st, st2), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)),
      se.same_fixed.trans(st, st1, st2,
        K.bool.and_l(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa1),
        K.bool.and_l(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa2)),
      se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(st1), Lg.St.cells(st2),
        K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa1),
        K.bool.and_r(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa2)))
  (hfa02, se.tail_post.compose(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, qm, ul, loop_in,
    st, st1, L1, p_args, rs_caller, sp, fs, target, bd, st2, hm01, ep01, htp2))

# 4.1: Cg.finish_val -> ExprPost (both tail = False and tail = True!)
def se.finish_val.tail_zero(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +dst: Nat,
  +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +st1: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +hdst: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nr, os) == True{} : Bool},
  +hnr_le: {Nat.is_le(nr, nregs) == True{} : Bool},
  +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har_nr: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdst_ne: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool},
  +hdst_os: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +hfa1: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  h0: &L1:List<&2, U32> -> &v:Bk.Term ->
    {SS.CgH(x, meta, nregs, st1, L1,
      Con{Hp.Rt{Lg.St.reg(st1, dst), 0n, v},
        List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
      sp, fs, []) &&
      SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(ar)}) &&
      El.Eval.vals(Hp.Cx.ds(x), v, False{}) && SS.MemOk(x, st, st1, L1, bd) == True{} : Bool} &
    (SS.Steps0B(Hp.Cx.ds(x), target, v, bd) &
      {SS.Kept(st, st1, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool}),
  hdo: DecSSs(List.length(&2, SS.OwnItem, os), extra),
  hdp: DecSSs(ar, extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.ret_val(ar, SS.OwnItems.regs(os), dst), st1,
       st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)):
  (+L1, p1) = h0
  (+v, p2) = p1
  (+hb, p3) = p2
  (hst0, _) = p3
  +h3 = K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1,
    Con{Hp.Rt{Lg.St.reg(st1, dst), 0n, v},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(ar)}) &&
    El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st, st1, L1, bd), hb)
  +hm01 = K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1,
    Con{Hp.Rt{Lg.St.reg(st1, dst), 0n, v},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(ar)}) &&
    El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st, st1, L1, bd), hb)
  +h2 = K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1,
    Con{Hp.Rt{Lg.St.reg(st1, dst), 0n, v},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(ar)}), El.Eval.vals(Hp.Cx.ds(x), v, False{}), h3)
  +hv = K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1,
    Con{Hp.Rt{Lg.St.reg(st1, dst), 0n, v},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(ar)}), El.Eval.vals(Hp.Cx.ds(x), v, False{}), h3)
  +hh1 = K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1,
    Con{Hp.Rt{Lg.St.reg(st1, dst), 0n, v},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []), SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(ar)}), h2)
  +hfb1 = K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1,
    Con{Hp.Rt{Lg.St.reg(st1, dst), 0n, v},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []), SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(ar)}), h2)
  +har_le_nr : {Nat.is_le(ar, nr) == True{} : Bool} =
    se.nat_le_trans(ar, Cg.Cg.r.first(ar), nr, se.nat_le_add_l(7n, ar), har_nr)
  +epar_eq = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar, hpar_len)
  +ep01 : {SS.ParamRts(st1, p_args) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>} =
    se.param_rts.frame.go(p_args, 0n, st, st1, nr, Con{dst, SS.Scratch(ar)}, hfb1,
      (%Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, epar_eq) : {Nat.is_le(_, nr) == True{} : Bool}; har_le_nr),
      se.disj_range_of_dst(ar, dst, List.length(&2, El.Arg, p_args), 0n,
        (%Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, epar_eq) : {Nat.is_le(_, ar) == True{} : Bool}; se.nat_le_refl(ar)),
        hdst_ne))
  +hin_os = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), hos)
  +eo01 : {SS.OwnItems.rts(st1, os) == SS.OwnItems.rts(st, os) : List<&2, Hp.Rt>} =
    se.own_rts.frame(os, st, st1, ar, nr, Con{dst, SS.Scratch(ar)}, hfb1, hin_os,
      se.disj_list_of_dst(SS.OwnItems.regs(os), ar, nr, dst, hin_os, hdst_os))
  +hh1b : {SS.CgH(x, meta, nregs, st1, L1,
    Con{Hp.Rt{Lg.St.reg(st1, dst), 0n, v},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st1, os), List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller))},
    sp, fs, []) == True{} : Bool} =
    %Equal.sym(List<&2, Hp.Rt>, SS.OwnItems.rts(st1, os), SS.OwnItems.rts(st, os), eo01) : {SS.CgH(x, meta, nregs, st1, L1,
      Con{Hp.Rt{Lg.St.reg(st1, dst), 0n, v},
        List.append(&2, Hp.Rt, _, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller))}, sp, fs, []) == True{} : Bool}
    %Equal.sym(List<&2, Hp.Rt>, SS.ParamRts(st1, p_args), SS.ParamRts(st, p_args), ep01) : {SS.CgH(x, meta, nregs, st1, L1,
      Con{Hp.Rt{Lg.St.reg(st1, dst), 0n, v},
        List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, _, rs_caller))}, sp, fs, []) == True{} : Bool}
    hh1
  +hos_nr : {SS.OwnedOk(ar, nregs, os) == True{} : Bool} = se.owned_ok.weaken(ar, nr, nregs, os, hnr_le, hos)
  se.exec.wk(x, bd, R.Funcs(extra), Cg.Cg.ret_val(ar, SS.OwnItems.regs(os), dst), st1,
    st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st1, p_args, rs_caller, sp, fs, target, bd, st2),
    st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2),
    +st2 => tp2 => se.finish_val.tail_compose(x, meta, nregs, self_k, ar, qm, ul, loop_in, st, st1, L1,
      p_args, rs_caller, sp, fs, target, bd, hfa1, hm01, ep01, st2, tp2),
    se.op.ret_val(x, meta, extra, nregs, self_k, ar, qm, ul, loop_in, dst, v, target, st1, L1, os, p_args, rs_caller, sp, fs, bd,
      hdst, se.nat_le_trans(Cg.Cg.r.first(ar), nr, nregs, har_nr, hnr_le), hpar_len, hos_nr, hv, hh1b, hst0,
      se.mem_ok_self(x, st, st1, L1, bd, hm01), hdo, hdp,
      mp, se.g.rm(x, meta, st, st1, rm, hfa1), se.g.ic(x, meta, st, st1, rm, hic, hfa1)))

def se.finish_val.tail_step(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +dst: Nat,
  +cf: Bool, +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +st1: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +hdst: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nr, os) == True{} : Bool},
  +hnr_le: {Nat.is_le(nr, nregs) == True{} : Bool},
  +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har_nr: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdst_ne: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool},
  +hdst_os: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +hfa1: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  hnt1: SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst, cf, loop_in,
    st, os, p_args, rs_caller, sp, fs, target, bd, st1),
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool},
  hdo: DecSSs(List.length(&2, SS.OwnItem, os), extra),
  hdp: DecSSs(ar, extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.ret_val(ar, SS.OwnItems.regs(os), dst), st1,
       st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)):
  +ez = se.u32_to_nat_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar)), hz)
  h0 : SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st1) =
    %ez : SS.NonTailPost.of(_, x, meta, nregs, self_k, ar, nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st1)
    hnt1
  se.finish_val.tail_zero(x, meta, extra, nregs, self_k, ar, qm, nr, dst, ul, loop_in,
    st, st1, os, p_args, rs_caller, sp, fs, target, bd, hdst, hos, hnr_le, hpar_len, har_nr, hdst_ne, hdst_os, hfa1, h0, hdo, hdp, mp, rm, hic)

def se.finish_val.tail_pick(
  b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +dst: Nat,
  +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +st1: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +hdst: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nr, os) == True{} : Bool},
  +hnr_le: {Nat.is_le(nr, nregs) == True{} : Bool},
  +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har_nr: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdst_ne: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool},
  +hdst_os: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +hfa1: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  hnt1: SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in,
    st, os, p_args, rs_caller, sp, fs, target, bd, st1),
  hdo: DecSSs(List.length(&2, SS.OwnItem, os), extra),
  hdp: DecSSs(ar, extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
) -> {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == b : Bool} ->
     Bool.pick(Type, b,
       SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.ret_val(ar, SS.OwnItems.regs(os), dst), st1,
         st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)),
       SS.TailPost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st1)):
  match b:
    case True{}:
      hz => se.finish_val.tail_step(x, meta, extra, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in,
        st, st1, os, p_args, rs_caller, sp, fs, target, bd, hdst, hos, hnr_le, hpar_len, har_nr, hdst_ne, hdst_os, hfa1, hnt1, hz, hdo, hdp, mp, rm, hic)
    case False{}:
      hnz =>
        (hfa1, se.nontail_fail_to_tail(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in,
          st, os, p_args, rs_caller, sp, fs, target, bd, st1, se.u32_to_nat_ne_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar)), hnz), hnt1))

def se.finish_val.no_fail_to_zero(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +st1: Cr.Cir.State,
  h: SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
       st, os, p_args, rs_caller, sp, fs, target, bd, st1)
) -> SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
       st, os, p_args, rs_caller, sp, fs, target, bd, st1):
  match code_n h:
    case 0n h0:
      h0
    case 1n he:
      Empty.absurd(SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, target, bd, st1), he)
    case 2n Tuple{+L1, hb}:
      K.bool.ff(SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, target, bd, st1),
        K.bool.and_l(False{}, loop_in,
          K.bool.and_l(False{} && loop_in, U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(ar))),
            K.bool.and_l(False{} && loop_in && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(ar))),
              SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []),
              K.bool.and_l(False{} && loop_in && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(ar))) &&
                SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []),
                SS.MemOk(x, st, st1, L1, bd), hb)))))
    case 3n h3:
      (+L1, p1) = h3
      (+hb, _) = p1
      K.bool.ff(SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, target, bd, st1),
        K.bool.and_l(False{}, U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(ar))),
          K.bool.and_l(False{} && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(ar))),
            SS.CgH(x, meta, nregs, st1, L1, rs_caller, sp, fs, []),
            K.bool.and_l(False{} && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(ar))) &&
              SS.CgH(x, meta, nregs, st1, L1, rs_caller, sp, fs, []), SS.MemOk(x, st, st1, L1, bd), hb))))
    case 4n Tuple{+L1, hb}:
      K.bool.ff(SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, target, bd, st1),
        K.bool.and_l(False{}, Bool.not(loop_in),
          K.bool.and_l(False{} && Bool.not(loop_in), U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(ar))),
            K.bool.and_l(False{} && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(ar))),
              SS.CgH(x, meta, nregs, st1, L1, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
              K.bool.and_l(False{} && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(ar))) &&
                SS.CgH(x, meta, nregs, st1, L1, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []),
                SS.MemOk(x, st, st1, L1, bd), hb)))))
    case 5n+p he:
      Empty.absurd(SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, target, bd, st1), he)

def se.finish_val.tail_cont_f(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +dst: Nat,
  +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +hdst: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nr, os) == True{} : Bool},
  +hnr_le: {Nat.is_le(nr, nregs) == True{} : Bool},
  +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har_nr: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdst_ne: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool},
  +hdst_os: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +st1: Cr.Cir.State,
  q1: SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, target, bd, st1),
  hdo: DecSSs(List.length(&2, SS.OwnItem, os), extra),
  hdp: DecSSs(ar, extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.ret_val(ar, SS.OwnItems.regs(os), dst), st1,
       st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)):
  (+hfa1, hnt1) = q1
  se.finish_val.tail_zero(x, meta, extra, nregs, self_k, ar, qm, nr, dst, ul, loop_in,
    st, st1, os, p_args, rs_caller, sp, fs, target, bd, hdst, hos, hnr_le, hpar_len, har_nr, hdst_ne, hdst_os, hfa1,
    se.finish_val.no_fail_to_zero(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st1, hnt1), hdo, hdp, mp, rm, hic)

def se.finish_val.tail_cont_t.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +dst: Nat,
  +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +hdst: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nr, os) == True{} : Bool},
  +hnr_le: {Nat.is_le(nr, nregs) == True{} : Bool},
  +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har_nr: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdst_ne: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool},
  +hdst_os: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +st1: Cr.Cir.State,
  +hfa1: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  pair: {Nat.is_le(nregs, Lg.St.nregs(st1)) == True{} : Bool} &
    SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st1),
  hdo: DecSSs(List.length(&2, SS.OwnItem, os), extra),
  hdp: DecSSs(ar, extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
) -> &v:U32 -> {Lg.Reg(st1, Cg.Cg.r.st(ar)) == Some{v} : Maybe<&2, U32>} &
       Bool.pick(Type, U32.is_zero(v),
         SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.ret_val(ar, SS.OwnItems.regs(os), dst), st1,
           st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)),
         SS.TailPost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st1)):
  (+hn1, hnt1b) = pair
  +hr_st : {Nat.is_lt(Cg.Cg.r.st(ar), Lg.St.nregs(st1)) == True{} : Bool} =
    se.nat_lt_of_succ_le(ar, Lg.St.nregs(st1), se.nat_le_trans(1n+ar, nregs, Lg.St.nregs(st1),
      se.nat_le_trans(1n+ar, nr, nregs, se.nat_le_trans(1n+ar, Cg.Cg.r.first(ar), nr, se.nat_le_add_l(6n, 1n+ar), har_nr), hnr_le), hn1))
  (Lg.St.reg(st1, Cg.Cg.r.st(ar)),
    (Lg.reg.some(st1, Cg.Cg.r.st(ar), hr_st),
      se.finish_val.tail_pick(U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, extra, nregs, self_k, ar, qm, nr, dst, ul, loop_in,
        st, st1, os, p_args, rs_caller, sp, fs, target, bd, hdst, hos, hnr_le, hpar_len, har_nr, hdst_ne, hdst_os, hfa1, hnt1b, hdo, hdp, mp, rm, hic, {==})))

def se.finish_val.tail_cont_t(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +dst: Nat,
  +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +hdst: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nr, os) == True{} : Bool},
  +hnr_le: {Nat.is_le(nr, nregs) == True{} : Bool},
  +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har_nr: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdst_ne: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool},
  +hdst_os: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +st1: Cr.Cir.State,
  q1: SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, target, bd, st1),
  hdo: DecSSs(List.length(&2, SS.OwnItem, os), extra),
  hdp: DecSSs(ar, extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
) -> &v:U32 -> {Lg.Reg(st1, Cg.Cg.r.st(ar)) == Some{v} : Maybe<&2, U32>} &
       Bool.pick(Type, U32.is_zero(v),
         SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.ret_val(ar, SS.OwnItems.regs(os), dst), st1,
           st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)),
         SS.TailPost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st1)):
  (+hfa1, hnt1) = q1
  se.finish_val.tail_cont_t.go(x, meta, extra, nregs, self_k, ar, qm, nr, dst, ul, loop_in,
    st, os, p_args, rs_caller, sp, fs, target, bd, hdst, hos, hnr_le, hpar_len, har_nr, hdst_ne, hdst_os, st1, hfa1,
    se.nontail_with_nregs(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st1, hnt1), hdo, hdp, mp, rm, hic)

def se.finish_val.tail(
  cf: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +dst: Nat,
  +s: Cr.Cir.Stmt, +ul: Bool,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +hdst: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nr, os) == True{} : Bool},
  +hnr_le: {Nat.is_le(nr, nregs) == True{} : Bool},
  +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har_nr: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdst_ne: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool},
  +hdst_os: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  hdo: DecSSs(List.length(&2, SS.OwnItem, os), extra),
  hdp: DecSSs(ar, extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), s, st,
       st1 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, cf, loop_in,
         st, os, p_args, rs_caller, sp, fs, target, bd, st1)) ->
     SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf, ar, s, Cg.Cg.ret_val(ar, SS.OwnItems.regs(os), dst)), st,
       st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)):
  match cf:
    case False{}:
      hs =>
        se.exec.seq_if(False{}, x, bd, R.Funcs(extra), ar, s, Cg.Cg.ret_val(ar, SS.OwnItems.regs(os), dst), st,
          st1 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
            st, os, p_args, rs_caller, sp, fs, target, bd, st1),
          st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2),
          hs,
          +st1 => q1 => se.finish_val.tail_cont_f(x, meta, extra, nregs, self_k, ar, qm, nr, dst, ul, loop_in,
            st, os, p_args, rs_caller, sp, fs, target, bd, hdst, hos, hnr_le, hpar_len, har_nr, hdst_ne, hdst_os, st1, q1, hdo, hdp, mp, rm, hic))
    case True{}:
      hs =>
        se.exec.seq_if(True{}, x, bd, R.Funcs(extra), ar, s, Cg.Cg.ret_val(ar, SS.OwnItems.regs(os), dst), st,
          st1 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in,
            st, os, p_args, rs_caller, sp, fs, target, bd, st1),
          st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2),
          hs,
          +st1 => q1 => se.finish_val.tail_cont_t(x, meta, extra, nregs, self_k, ar, qm, nr, dst, ul, loop_in,
            st, os, p_args, rs_caller, sp, fs, target, bd, hdst, hos, hnr_le, hpar_len, har_nr, hdst_ne, hdst_os, st1, q1, hdo, hdp, mp, rm, hic))

def se.finish_val(
  tail: Bool, +cf: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +dst: Nat,
  +s: Cr.Cir.Stmt, +ul: Bool,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +hdst: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nr, os) == True{} : Bool},
  +hnr_le: {Nat.is_le(nr, nregs) == True{} : Bool},
  +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har_nr: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdst_ne: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool},
  +hdst_os: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  hdo: DecSSs(List.length(&2, SS.OwnItem, os), extra),
  hdp: DecSSs(ar, extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hs: SS.Exec(x, bd, R.Funcs(extra), s, st,
        st1 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, cf, loop_in,
          st, os, p_args, rs_caller, sp, fs, target, bd, st1))
) -> SS.Exec(x, bd, R.Funcs(extra),
       Bool.pick(Cr.Cir.Stmt, tail, Cg.Cg.seq_if(cf, ar, s, Cg.Cg.ret_val(ar, SS.OwnItems.regs(os), dst)), s), st,
       st2 => ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, cf, ul, loop_in,
         st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  match tail:
    case False{}:
      hs
    case True{}:
      se.finish_val.tail(cf, x, meta, extra, nregs, self_k, ar, qm, nr, dst, s, ul, loop_in,
        st, os, p_args, rs_caller, sp, fs, target, bd, hdst, hos, hnr_le, hpar_len, har_nr, hdst_ne, hdst_os, hdo, hdp, mp, rm, hic, hs)

# se.op.static_root, with the context's fields given
def se.static_root.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +c: U32, +target: Bk.Term, +v: Bk.Term, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hnr: {Nat.is_le(nr, nregs) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)),
    sp, fs, []) == True{} : Bool},
  +hd1: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool},
  +hd2: {Nat.is_lt(dst, nr) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(st), c) && SS.V.held.at(x, meta, st, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) &&
    El.Eval.vals(Hp.Cx.ds(x), v, False{}) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), target, v, bd),
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.c(c)), st,
    st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +R = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +st2 = Lg.St.set(st, dst, c)
  +hnregs = se.op.cgh_nregs(x, meta, nregs, st, L, R, sp, fs, hh)
  +hlt : {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool} =
    se.nat_lt_of_succ_le(dst, Lg.St.nregs(st),
      se.nat_le_trans(1n+dst, nr, Lg.St.nregs(st), se.nat_succ_le_of_lt(dst, nr, hd2),
        se.nat_le_trans(nr, nregs, Lg.St.nregs(st), hnr, hnregs)))
  +hne : {Nat.is_eq(dst, ar) == False{} : Bool} =
    K.bool.case(Nat.is_eq(dst, ar), {Nat.is_eq(dst, ar) == False{} : Bool},
      +eq => K.bool.ff({Nat.is_eq(dst, ar) == False{} : Bool},
        se.nat_lt_irrefl_of(ar, 7n+ar, se.nat_lt_add7(ar),
          (%K.nat.is_eq_ok(dst, ar, eq) : {Nat.is_le(7n+ar, _) == True{} : Bool}; hd1))),
      +hf => hf)
  +ers : {Lg.St.reg(st2, ar) == Lg.St.reg(st, ar) : U32} = se.tr.st_set_reg_miss(st, dst, ar, c, hne)
  +ecode : {U32.to_nat(Lg.St.reg(st2, ar)) == 0n : Nat} =
    (%Equal.sym(U32, Lg.St.reg(st2, ar), Lg.St.reg(st, ar), ers) : {U32.to_nat(_) == 0n : Nat}; se.u32_to_nat_zero(Lg.St.reg(st, ar), hz))
  +erd : {Lg.St.reg(st2, dst) == c : U32} = se.tr.st_set_reg_hit(st, dst, c, hlt)
  +hi3 = K.bool.and_l(Hp.V.img(x, Lg.St.cells(st), c) && SS.V.held.at(x, meta, st, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L), El.Eval.vals(Hp.Cx.ds(x), v, False{}), himg)
  +hv = K.bool.and_r(Hp.V.img(x, Lg.St.cells(st), c) && SS.V.held.at(x, meta, st, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L), El.Eval.vals(Hp.Cx.ds(x), v, False{}), himg)
  +hc0 = se.cgh_static_root(x, meta, nregs, st, L, R, sp, fs, [], c, 0n, v, hh, hi3)
  +hc1 = se.tr.cgh_set(x, meta, nregs, st, dst, c, L, Con{Hp.Rt{c, 0n, v}, R}, sp, fs, [], hc0)
  +hc2 : {SS.CgH(x, meta, nregs, st2, L, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, R}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(st2, dst), c, erd) :
      {SS.CgH(x, meta, nregs, st2, L, Con{Hp.Rt{_, 0n, v}, R}, sp, fs, []) == True{} : Bool}; hc1)
  +hfb = se.frame_below.set(st, dst, c, nr, Con{dst, SS.Scratch(ar)},
    K.bool.or_l(Nat.is_eq(dst, dst), K.Has(SS.Scratch(ar), dst), K.nat.is_eq_refl(dst)))
  +hm2 = se.tr.memok_set_r(x, st, st, dst, c, L, bd, hmem)
  post0 : SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st2) =
    (L, (v, (K.bool.and_i(
      SS.CgH(x, meta, nregs, st2, L, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, R}, sp, fs, []) &&
        SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v, False{}),
      SS.MemOk(x, st, st2, L, bd),
      K.bool.and_i(
        SS.CgH(x, meta, nregs, st2, L, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, R}, sp, fs, []) &&
          SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(ar)}),
        El.Eval.vals(Hp.Cx.ds(x), v, False{}),
        K.bool.and_i(SS.CgH(x, meta, nregs, st2, L, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, R}, sp, fs, []),
          SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(ar)}), hc2, hfb),
        hv),
      hm2), (hs, se.kept.set(st, dst, c, R)))))
  post : SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st2) =
    (%Equal.sym(Nat, U32.to_nat(Lg.St.reg(st2, ar)), 0n, ecode) :
      SS.NonTailPost.of(_, x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, target, bd, st2); post0)
  +hsf = se.tr.same_fixed_set_r(st, st, dst, c, se.same_fixed.refl(st))
  +hag = se.tr.img_agree_set_r(x, Lg.St.cells(st), st, dst, c, se.op.img_agree_refl(x, Lg.St.cells(st)))
  se.exec.set(x, bd, R.Funcs(extra), dst, Mc.M.c(c), st, c,
    s2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, s2),
    {==}, hlt,
    (K.bool.and_i(SS.SameFixed(st, st2), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), hsf, hag), post))

def se.op.static_root(x, meta, extra, nregs, ctx, nr, dst, c, target, v, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
  hpre, hdst, himg, hs, hmem):
  match ctx:
    case Cg.Cg.Ctx{+k0, +k1, +k2, +ar, +qm, +k5, +k6, +k7, +k8, +k9, +k10}:
      +cx : Cg.Cg.Ctx = Cg.Cg.Ctx{k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10}
      +a1 = Nat.is_le(Cg.Cg.r.first(ar), nr)
      +a2 = Nat.is_le(nr, nregs)
      +a3 = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
      +a4 = SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args)
      +a5 = SS.LoopRefOk(loop_in, cx)
      +a6 = SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args)
      +a7 = SS.OwnedOk(ar, nr, os)
      +a8 = SS.EnvOk(x, meta, ar, nr, st, L, es)
      +a9 = SS.CgH(x, meta, nregs, st, L,
        List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, [])
      +b8 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8, a9, hpre)
      +hh = K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8, a9, hpre)
      +b7 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8, b8)
      +b6 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, b7)
      +b5 = K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6, b6)
      +b4 = K.bool.and_l(a1 && a2 && a3 && a4, a5, b5)
      +b3 = K.bool.and_l(a1 && a2 && a3, a4, b4)
      +hz = K.bool.and_r(a1 && a2, a3, b3)
      +b2 = K.bool.and_l(a1 && a2, a3, b3)
      +hnr = K.bool.and_r(a1, a2, b2)
      +d1 = Nat.is_le(Cg.Cg.r.first(ar), dst)
      +d2 = Nat.is_lt(dst, nr)
      +d3 = Bool.not(K.Has(SS.OwnItems.regs(os), dst))
      +d4 = Bool.not(K.Has(SS.EnvItems.regs(es), dst))
      +e3 = K.bool.and_l(d1 && d2 && d3, d4, hdst)
      +e2 = K.bool.and_l(d1 && d2, d3, e3)
      se.static_root.go(x, meta, extra, nregs, k0, ar, nr, dst, c, target, v, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd,
        hnr, hz, hh, K.bool.and_l(d1, d2, e2), K.bool.and_r(d1, d2, e2), himg, hs, hmem)

# The var / q0_var copy: set dst from r, then M.inc(dst)
# -----------------------------------------------------

def se.bdle0(+x: Hp.Cx, bd: SS.Bound) -> BdLe(x, 0n, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      se.nat_le_zero(I.Cells.bytes(Hp.Cx.fi(x), cap))

def se.tr.st_set_nregs(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.nregs(Lg.St.set(st, r, v)) == Lg.St.nregs(st) : Nat}:
  match st:
    case Cr.Cir.State{regs, _, _, _, _, _, _, _, _, _, _}:
      se.tr.regs_set_len(regs, r, v)

def se.reg_of_regs(+s2: Cr.Cir.State, +s1: Cr.Cir.State, +i: Nat,
  +he: {Lg.St.regs(s2) == Lg.St.regs(s1) : List<&2, U32>}) -> {Lg.St.reg(s2, i) == Lg.St.reg(s1, i) : U32}:
  Equal.trans(U32, Lg.St.reg(s2, i), Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s2), i), 0), Lg.St.reg(s1, i),
    Equal.sym(U32, Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s2), i), 0), Lg.St.reg(s2, i), se.st_reg.regs(s2, i)),
    Equal.trans(U32, Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s2), i), 0),
      Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s1), i), 0), Lg.St.reg(s1, i),
      Equal.cong(List<&2, U32>, U32, z => Maybe.default(&2, U32, List.get(&2, U32, z, i), 0), Lg.St.regs(s2), Lg.St.regs(s1), he),
      se.st_reg.regs(s1, i)))

def se.mem_ok_step(+x: Hp.Cx, +st: Cr.Cir.State, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +L: List<&2, U32>, bd: SS.Bound,
  +hm: {SS.MemOk(x, st, s1, L, bd) == True{} : Bool},
  +hn: {U32.is_eq(Lg.St.next(s2), Lg.St.next(s1)) == True{} : Bool},
  +hs: {Nat.is_le(R.Stat(s2), R.Stat(s1)) == True{} : Bool}) -> {SS.MemOk(x, st, s2, L, bd) == True{} : Bool}:
  match bd:
    case SS.Bound.any{}:
      se.nat_le_trans(R.Stat(s2), R.Stat(s1), R.Stat(st), hs, hm)
    case SS.Bound.fin{_, _, +cap}:
      +p = K.bool.and_l(Nat.is_le(List.length(&2, U32, L), cap) && R.Hw(st, s1, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(s1), R.Stat(st)), hm)
      +h1s = K.bool.and_r(Nat.is_le(List.length(&2, U32, L), cap) && R.Hw(st, s1, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(s1), R.Stat(st)), hm)
      +hl = K.bool.and_l(Nat.is_le(List.length(&2, U32, L), cap), R.Hw(st, s1, Hp.Cx.fi(x), cap), p)
      +hw = K.bool.and_r(Nat.is_le(List.length(&2, U32, L), cap), R.Hw(st, s1, Hp.Cx.fi(x), cap), p)
      +en = se.u32_eq_ok(Lg.St.next(s2), Lg.St.next(s1), hn)
      +hw2 : {R.Hw(st, s2, Hp.Cx.fi(x), cap) == True{} : Bool} =
        (%Equal.sym(U32, Lg.St.next(s2), Lg.St.next(s1), en) :
          {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), cap))) == True{} : Bool}; hw)
      K.bool.and_i(Nat.is_le(List.length(&2, U32, L), cap) && R.Hw(st, s2, Hp.Cx.fi(x), cap), Nat.is_le(R.Stat(s2), R.Stat(st)),
        K.bool.and_i(Nat.is_le(List.length(&2, U32, L), cap), R.Hw(st, s2, Hp.Cx.fi(x), cap), hl, hw2),
        se.nat_le_trans(R.Stat(s2), R.Stat(s1), R.Stat(st), hs, h1s))

def se.inc_b(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +L: List<&2, U32>, +R: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +c: U32, +t: Bk.Term, +s1: Cr.Cir.State, +s2: Cr.Cir.State) -> Bool:
  SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{c, 0n, t}, R}, sp, fs, []) && SS.SameFixed(s1, s2) &&
    I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(s2)) && U32.is_eq(Lg.St.next(s2), Lg.St.next(s1)) &&
    Nat.is_le(R.Stat(s2), R.Stat(s1)) && SS.Kept(s1, s2, R)

def se.var.core.k(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +dst: Nat, +r: Nat, +t: Bk.Term,
  +st: Cr.Cir.State, +L: List<&2, U32>, +R: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L, R, sp, fs, []) == True{} : Bool},
  +hk1: {SS.Kept(st, Lg.St.set(st, dst, Lg.St.reg(st, r)), R) == True{} : Bool},
  -Q: Cr.Cir.State -> Type,
  k: @+s2:Cr.Cir.State ->
    {SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, R}, sp, fs, []) && SS.SameFixed(st, s2) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) && SS.MemOk(x, st, s2, L, bd) == True{} : Bool} ->
    {Lg.St.regs(s2) == Lg.St.regs(Lg.St.set(st, dst, Lg.St.reg(st, r))) : List<&2, U32>} ->
    {SS.Kept(st, s2, R) == True{} : Bool} -> Q(s2),
  +s2: Cr.Cir.State,
  pq: {se.inc_b(x, meta, nregs, L, R, sp, fs, Lg.St.reg(st, r), t, Lg.St.set(st, dst, Lg.St.reg(st, r)), s2) == True{} : Bool} &
    {Lg.St.regs(s2) == Lg.St.regs(Lg.St.set(st, dst, Lg.St.reg(st, r))) : List<&2, U32>}) ->
  SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.nop{}, s2, Q):
  (+hb2, +hrg) = pq
  +cr = Lg.St.reg(st, r)
  +s1 = Lg.St.set(st, dst, cr)
  +c1 = SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{cr, 0n, t}, R}, sp, fs, [])
  +c2 = SS.SameFixed(s1, s2)
  +c3 = I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(s2))
  +c4 = U32.is_eq(Lg.St.next(s2), Lg.St.next(s1))
  +c5 = Nat.is_le(R.Stat(s2), R.Stat(s1))
  +c6 = SS.Kept(s1, s2, R)
  +q5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, hb2)
  +hk2 = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, hb2)
  +q4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, q5)
  +hst = K.bool.and_r(c1 && c2 && c3 && c4, c5, q5)
  +q3 = K.bool.and_l(c1 && c2 && c3, c4, q4)
  +hnx = K.bool.and_r(c1 && c2 && c3, c4, q4)
  +q2 = K.bool.and_l(c1 && c2, c3, q3)
  +hag = K.bool.and_r(c1 && c2, c3, q3)
  +hcg = K.bool.and_l(c1, c2, q2)
  +hsf = K.bool.and_r(c1, c2, q2)
  +hsf0 = se.same_fixed.trans(st, s1, s2, se.tr.same_fixed_set_r(st, st, dst, cr, se.same_fixed.refl(st)), hsf)
  +hag0 = se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(s1), Lg.St.cells(s2),
    se.tr.img_agree_set_r(x, Lg.St.cells(st), st, dst, cr, se.op.img_agree_refl(x, Lg.St.cells(st))), hag)
  +hm2 = se.mem_ok_step(x, st, s1, s2, L, bd, se.tr.memok_set_r(x, st, st, dst, cr, L, bd, hmem), hnx, hst)
  +d2 = SS.SameFixed(st, s2)
  +d3 = I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2))
  se.exec.nop(x, bd, R.Funcs(extra), s2, Q,
    k(s2, K.bool.and_i(c1 && d2 && d3, SS.MemOk(x, st, s2, L, bd),
      K.bool.and_i(c1 && d2, d3, K.bool.and_i(c1, d2, hcg, hsf0), hag0), hm2), hrg,
      se.kept.trans(x, meta, nregs, st, s1, s2, L, R, sp, fs, hh, hk1, hk2)))

def se.var.core(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +dst: Nat, +r: Nat, +t: Bk.Term,
  st: Cr.Cir.State, +L: List<&2, U32>, +R: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  hinc: IncSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hlt: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hrlt: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L, R, sp, fs, []) == True{} : Bool},
  +hv: {SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, R), 64n) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  -Q: Cr.Cir.State -> Type,
  k: @+s2:Cr.Cir.State ->
    {SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, R}, sp, fs, []) && SS.SameFixed(st, s2) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) && SS.MemOk(x, st, s2, L, bd) == True{} : Bool} ->
    {Lg.St.regs(s2) == Lg.St.regs(Lg.St.set(st, dst, Lg.St.reg(st, r))) : List<&2, U32>} ->
    {SS.Kept(st, s2, R) == True{} : Bool} -> Q(s2)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(dst, Mc.M.g(r)), Mc.M.inc(dst)]), st, Q):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      +cr = Lg.St.reg(s0, r)
      +s1 = Lg.St.set(s0, dst, cr)
      +F = R.Funcs(extra)
      +hh1 = se.tr.cgh_set(x, meta, nregs, s0, dst, cr, L, R, sp, fs, [], hh)
      +hlt1 : {Nat.is_lt(dst, Lg.St.nregs(s1)) == True{} : Bool} =
        (%Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(s0), se.tr.st_set_nregs(s0, dst, cr)) : {Nat.is_lt(dst, _) == True{} : Bool}; hlt)
      +hreg1 : {Lg.Reg(s1, dst) == Some{cr} : Maybe<&2, U32>} =
        (%se.tr.st_set_reg_hit(s0, dst, cr, hlt) : {Lg.Reg(s1, dst) == Some{_} : Maybe<&2, U32>}; Lg.reg.some(s1, dst, hlt1))
      +vc = Hp.V.cells(U32.to_nat(Lg.St.next(s0)), Lg.St.cells(s0), cr)
      +hvab = K.bool.and_l(SS.V.held.at(x, meta, s0, cr, 0n, t) && Hp.V.in(x, s0, L, cr), Hp.V.all.in(vc, x, s0, L), hv)
      +hvc = K.bool.and_r(SS.V.held.at(x, meta, s0, cr, 0n, t) && Hp.V.in(x, s0, L, cr), Hp.V.all.in(vc, x, s0, L), hv)
      +hvc1 : {Hp.V.all.in(vc, x, s1, L) == True{} : Bool} =
        (%se.tr.all_in_eq(vc, x, s1, s0, L, {==}) : {_ == True{} : Bool}; hvc)
      +hv1 = K.bool.and_i(SS.V.held.at(x, meta, s1, cr, 0n, t) && Hp.V.in(x, s1, L, cr), Hp.V.all.in(vc, x, s1, L), hvab, hvc1)
      td = hinc(x, meta, nregs, s1, L, R, sp, fs, dst, cr, 0n, t, mp, rm, hic, hh1, hreg1, hv1, hb)
      ex1 = se.exec.of_tot(x, bd, F, Mc.M.inc(dst), s1, 0n,
        s2 => {se.inc_b(x, meta, nregs, L, R, sp, fs, cr, t, s1, s2) == True{} : Bool} & {Lg.St.regs(s2) == Lg.St.regs(s1) : List<&2, U32>}, se.bdle0(x, bd), td)
      ex2 = se.exec.wk(x, bd, F, Mc.M.inc(dst), s1,
        s2 => {se.inc_b(x, meta, nregs, L, R, sp, fs, cr, t, s1, s2) == True{} : Bool} & {Lg.St.regs(s2) == Lg.St.regs(s1) : List<&2, U32>},
        s2 => SS.Exec(x, bd, F, Cr.Cir.Stmt.nop{}, s2, Q),
        +s2 => pq => se.var.core.k(x, meta, extra, nregs, dst, r, t, s0, L, R, sp, fs, bd, hmem, hh, se.kept.refl(s0, R), Q, k, s2, pq),
        ex1)
      se.exec.seq(x, bd, F, Mc.M.set(dst, Mc.M.g(r)), Mc.M.do([Mc.M.inc(dst)]), s0, Q,
        se.exec.set(x, bd, F, dst, Mc.M.g(r), s0, cr, s => SS.Exec(x, bd, F, Mc.M.do([Mc.M.inc(dst)]), s, Q),
          Lg.reg.some(s0, r, hrlt), hlt,
          se.exec.seq(x, bd, F, Mc.M.inc(dst), Cr.Cir.Stmt.nop{}, s1, Q, ex2)))

def se.env_reg_lt(+ar: Nat, +nr: Nat, +r: Nat, +h: {SS.EnvRegValid(ar, nr, r) == True{} : Bool},
  +ha: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool}) -> {Nat.is_lt(r, nr) == True{} : Bool}:
  se.dc.or_elim(Nat.is_lt(r, ar), Nat.is_le(Cg.Cg.r.first(ar), r) && Nat.is_lt(r, nr), {Nat.is_lt(r, nr) == True{} : Bool}, h,
    +h1 => se.nat_lt_of_succ_le(r, nr, se.nat_le_trans(1n+r, ar, nr, se.nat_succ_le_of_lt(r, ar, h1),
      se.nat_le_trans(ar, 7n+ar, nr, se.nat_le_add_l(7n, ar), ha))),
    +h2 => K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), r), Nat.is_lt(r, nr), h2))

# What se.var.core gives, read back on st (shared by var and q0_var)
def se.var.facts(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +dst: Nat, +r: Nat, +t: Bk.Term,
  +st: Cr.Cir.State, +L: List<&2, U32>, +R: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hlt: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +s2: Cr.Cir.State,
  +h2: {SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, R}, sp, fs, []) && SS.SameFixed(st, s2) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) && SS.MemOk(x, st, s2, L, bd) == True{} : Bool},
  +he: {Lg.St.regs(s2) == Lg.St.regs(Lg.St.set(st, dst, Lg.St.reg(st, r))) : List<&2, U32>}) ->
  {Lg.St.reg(s2, ar) == Lg.St.reg(st, ar) : U32} &
  {(SS.SameFixed(st, s2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2))) &&
    (SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, R}, sp, fs, []) &&
      SS.FrameBelow(st, s2, nr, Con{dst, SS.Scratch(ar)}) && SS.MemOk(x, st, s2, L, bd)) == True{} : Bool}:
  +cr = Lg.St.reg(st, r)
  +s1 = Lg.St.set(st, dst, cr)
  +c1 = SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{cr, 0n, t}, R}, sp, fs, [])
  +d2 = SS.SameFixed(st, s2)
  +d3 = I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2))
  +d4 = SS.MemOk(x, st, s2, L, bd)
  +q3 = K.bool.and_l(c1 && d2 && d3, d4, h2)
  +hm = K.bool.and_r(c1 && d2 && d3, d4, h2)
  +q2 = K.bool.and_l(c1 && d2, d3, q3)
  +hag = K.bool.and_r(c1 && d2, d3, q3)
  +hcg = K.bool.and_l(c1, d2, q2)
  +hsf = K.bool.and_r(c1, d2, q2)
  +erd : {Lg.St.reg(s2, dst) == cr : U32} =
    Equal.trans(U32, Lg.St.reg(s2, dst), Lg.St.reg(s1, dst), cr, se.reg_of_regs(s2, s1, dst, he), se.tr.st_set_reg_hit(st, dst, cr, hlt))
  +era : {Lg.St.reg(s2, ar) == Lg.St.reg(st, ar) : U32} =
    Equal.trans(U32, Lg.St.reg(s2, ar), Lg.St.reg(s1, ar), Lg.St.reg(st, ar), se.reg_of_regs(s2, s1, ar, he),
      se.tr.st_set_reg_miss(st, dst, ar, cr, hne))
  +hc2 : {SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, R}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s2, dst), cr, erd) :
      {SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{_, 0n, t}, R}, sp, fs, []) == True{} : Bool}; hcg)
  +ws : List<&2, Nat> = Con{dst, SS.Scratch(ar)}
  +hfb1 = se.frame_below.set(st, dst, cr, nr, ws, K.bool.or_l(Nat.is_eq(dst, dst), K.Has(SS.Scratch(ar), dst), K.nat.is_eq_refl(dst)))
  +rk1 = K.bool.and_l(SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s1), nr, ws, 0n), SS.SameFixed(st, s1), hfb1)
  +rk2 : {SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s2), nr, ws, 0n) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, Lg.St.regs(s2), Lg.St.regs(s1), he) :
      {SS.RegsKeptBelow(Lg.St.regs(st), _, nr, ws, 0n) == True{} : Bool}; rk1)
  +hfb = K.bool.and_i(SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s2), nr, ws, 0n), SS.SameFixed(st, s2), rk2, hsf)
  (era,
   K.bool.and_i(d2 && d3,
     SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, R}, sp, fs, []) && SS.FrameBelow(st, s2, nr, ws) && d4,
     K.bool.and_i(d2, d3, hsf, hag),
     K.bool.and_i(SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, R}, sp, fs, []) &&
       SS.FrameBelow(st, s2, nr, ws), d4,
       K.bool.and_i(SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, R}, sp, fs, []),
         SS.FrameBelow(st, s2, nr, ws), hc2, hfb), hm)))

def se.var.post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +r: Nat, +t: Bk.Term, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hlt: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hvv: {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), t, bd),
  +s2: Cr.Cir.State,
  +hkp: {SS.Kept(st, s2, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  fx:
    {Lg.St.reg(s2, ar) == Lg.St.reg(st, ar) : U32} &
    {(SS.SameFixed(st, s2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2))) &&
      (SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) &&
        SS.FrameBelow(st, s2, nr, Con{dst, SS.Scratch(ar)}) && SS.MemOk(x, st, s2, L, bd)) == True{} : Bool}) ->
  SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, t, bd, s2):
  (+era, +hall) = fx
  +hsa = K.bool.and_l(SS.SameFixed(st, s2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)),
    SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) &&
      SS.FrameBelow(st, s2, nr, Con{dst, SS.Scratch(ar)}) && SS.MemOk(x, st, s2, L, bd), hall)
  +hb3 = K.bool.and_r(SS.SameFixed(st, s2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)),
    SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) &&
      SS.FrameBelow(st, s2, nr, Con{dst, SS.Scratch(ar)}) && SS.MemOk(x, st, s2, L, bd), hall)
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +ecode : {U32.to_nat(Lg.St.reg(s2, ar)) == 0n : Nat} =
    (%Equal.sym(U32, Lg.St.reg(s2, ar), Lg.St.reg(st, ar), era) : {U32.to_nat(_) == 0n : Nat}; se.u32_to_nat_zero(Lg.St.reg(st, ar), hz))
  +g1 = SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, RR}, sp, fs, [])
  +g2 = SS.FrameBelow(st, s2, nr, Con{dst, SS.Scratch(ar)})
  +g3 = SS.MemOk(x, st, s2, L, bd)
  +q = K.bool.and_l(g1 && g2, g3, hb3)
  +hm = K.bool.and_r(g1 && g2, g3, hb3)
  post0 : SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, t, bd, s2) =
    (L, (t, (K.bool.and_i(g1 && g2 && El.Eval.vals(Hp.Cx.ds(x), t, False{}), g3,
      K.bool.and_i(g1 && g2, El.Eval.vals(Hp.Cx.ds(x), t, False{}), q, hvv), hm),
      (se.steps0.refl(Hp.Cx.ds(x), t, bd, tb), hkp))))
  (hsa,
    (%Equal.sym(Nat, U32.to_nat(Lg.St.reg(s2, ar)), 0n, ecode) :
      SS.NonTailPost.of(_, x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, t, bd, s2); post0))

def se.q0_var.post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +dst: Nat,
  +r: Nat, +t: Bk.Term,
  +st: Cr.Cir.State, +L: List<&2, U32>, +R: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hlt: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +s2: Cr.Cir.State,
  +hkp: {SS.Kept(st, s2, R) == True{} : Bool},
  fx:
    {Lg.St.reg(s2, ar) == Lg.St.reg(st, ar) : U32} &
    {(SS.SameFixed(st, s2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2))) &&
      (SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, R}, sp, fs, []) &&
        SS.FrameBelow(st, s2, nr, Con{dst, SS.Scratch(ar)}) && SS.MemOk(x, st, s2, L, bd)) == True{} : Bool}) ->
  {SS.SameFixed(st, s2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) == True{} : Bool} &
  (&L2:List<&2, U32> ->
    {U32.is_zero(Lg.St.reg(s2, Cg.Cg.r.st(ar))) &&
      SS.CgH(x, meta, nregs, s2, L2, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, R}, sp, fs, []) &&
      SS.FrameBelow(st, s2, nr, Con{dst, SS.Scratch(ar)}) &&
      SS.MemOk(x, st, s2, L2, bd) && SS.Kept(st, s2, R) == True{} : Bool}):
  (+era, +hall) = fx
  +hsa = K.bool.and_l(SS.SameFixed(st, s2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)),
    SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, R}, sp, fs, []) &&
      SS.FrameBelow(st, s2, nr, Con{dst, SS.Scratch(ar)}) && SS.MemOk(x, st, s2, L, bd), hall)
  +hb3 = K.bool.and_r(SS.SameFixed(st, s2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)),
    SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, R}, sp, fs, []) &&
      SS.FrameBelow(st, s2, nr, Con{dst, SS.Scratch(ar)}) && SS.MemOk(x, st, s2, L, bd), hall)
  +hz2 : {U32.is_zero(Lg.St.reg(s2, ar)) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s2, ar), Lg.St.reg(st, ar), era) : {U32.is_zero(_) == True{} : Bool}; hz)
  +g1 = SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, R}, sp, fs, [])
  +g2 = SS.FrameBelow(st, s2, nr, Con{dst, SS.Scratch(ar)})
  +g3 = SS.MemOk(x, st, s2, L, bd)
  +q = K.bool.and_l(g1 && g2, g3, hb3)
  +hm = K.bool.and_r(g1 && g2, g3, hb3)
  +q1 = K.bool.and_l(g1, g2, q)
  +q2 = K.bool.and_r(g1, g2, q)
  (hsa, (L, K.bool.and_i(U32.is_zero(Lg.St.reg(s2, ar)) && g1 && g2 && g3, SS.Kept(st, s2, R),
    K.bool.and_i(U32.is_zero(Lg.St.reg(s2, ar)) && g1 && g2, g3,
    K.bool.and_i(U32.is_zero(Lg.St.reg(s2, ar)) && g1, g2, K.bool.and_i(U32.is_zero(Lg.St.reg(s2, ar)), g1, hz2, q1), q2), hm), hkp)))

# the context's facts that var and q0_var use
def se.var.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ar: Nat, +nr: Nat,
  +dst: Nat, +r: Nat, +t: Bk.Term, +st: Cr.Cir.State, +L: List<&2, U32>, +R: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, hinc: IncSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +ha1: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hnr: {Nat.is_le(nr, nregs) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L, R, sp, fs, []) == True{} : Bool},
  +hd1: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool},
  +hd2: {Nat.is_lt(dst, nr) == True{} : Bool},
  +hr: {SS.EnvRegValid(ar, nr, r) == True{} : Bool},
  +hv: {SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, R), 64n) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  -Q: Cr.Cir.State -> Type,
  k: @+hlt:{Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool} -> @+hne:{Nat.is_eq(dst, ar) == False{} : Bool} ->
    @+s2:Cr.Cir.State ->
    {SS.CgH(x, meta, nregs, s2, L, Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, R}, sp, fs, []) && SS.SameFixed(st, s2) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) && SS.MemOk(x, st, s2, L, bd) == True{} : Bool} ->
    {Lg.St.regs(s2) == Lg.St.regs(Lg.St.set(st, dst, Lg.St.reg(st, r))) : List<&2, U32>} ->
    {SS.Kept(st, s2, R) == True{} : Bool} -> Q(s2)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(dst, Mc.M.g(r)), Mc.M.inc(dst)]), st, Q):
  +hnregs = se.op.cgh_nregs(x, meta, nregs, st, L, R, sp, fs, hh)
  +hnn = se.nat_le_trans(nr, nregs, Lg.St.nregs(st), hnr, hnregs)
  +hlt : {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool} =
    se.nat_lt_of_succ_le(dst, Lg.St.nregs(st), se.nat_le_trans(1n+dst, nr, Lg.St.nregs(st), se.nat_succ_le_of_lt(dst, nr, hd2), hnn))
  +hrlt : {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool} =
    se.nat_lt_of_succ_le(r, Lg.St.nregs(st), se.nat_le_trans(1n+r, nr, Lg.St.nregs(st),
      se.nat_succ_le_of_lt(r, nr, se.env_reg_lt(ar, nr, r, hr, ha1)), hnn))
  +hne : {Nat.is_eq(dst, ar) == False{} : Bool} =
    K.bool.case(Nat.is_eq(dst, ar), {Nat.is_eq(dst, ar) == False{} : Bool},
      +eq => K.bool.ff({Nat.is_eq(dst, ar) == False{} : Bool},
        se.nat_lt_irrefl_of(ar, 7n+ar, se.nat_lt_add7(ar),
          (%K.nat.is_eq_ok(dst, ar, eq) : {Nat.is_le(7n+ar, _) == True{} : Bool}; hd1))),
      +hf => hf)
  se.var.core(x, meta, extra, nregs, dst, r, t, st, L, R, sp, fs, bd, hinc, mp, rm, hic, hlt, hrlt, hh, hv, hb, hmem, Q, k(hlt, hne))

def se.op.var(x, meta, extra, nregs, ctx, nr, dst, r, t, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
  hpre, hdst, hr, hvt, tb, hb, hinc, hmem, mp, rm, hic):
  match ctx:
    case Cg.Cg.Ctx{+k0, +k1, +k2, +ar, +qm, +k5, +k6, +k7, +k8, +k9, +k10}:
      +cx : Cg.Cg.Ctx = Cg.Cg.Ctx{k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10}
      +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
      +a1 = Nat.is_le(Cg.Cg.r.first(ar), nr)
      +a2 = Nat.is_le(nr, nregs)
      +a3 = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
      +a4 = SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args)
      +a5 = SS.LoopRefOk(loop_in, cx)
      +a6 = SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args)
      +a7 = SS.OwnedOk(ar, nr, os)
      +a8 = SS.EnvOk(x, meta, ar, nr, st, L, es)
      +a9 = SS.CgH(x, meta, nregs, st, L, RR, sp, fs, [])
      +b8 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8, a9, hpre)
      +hh = K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8, a9, hpre)
      +b7 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8, b8)
      +b6 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, b7)
      +b5 = K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6, b6)
      +b4 = K.bool.and_l(a1 && a2 && a3 && a4, a5, b5)
      +b3 = K.bool.and_l(a1 && a2 && a3, a4, b4)
      +hz = K.bool.and_r(a1 && a2, a3, b3)
      +b2 = K.bool.and_l(a1 && a2, a3, b3)
      +ha1 = K.bool.and_l(a1, a2, b2)
      +hnr = K.bool.and_r(a1, a2, b2)
      +d1 = Nat.is_le(Cg.Cg.r.first(ar), dst)
      +d2 = Nat.is_lt(dst, nr)
      +d3 = Bool.not(K.Has(SS.OwnItems.regs(os), dst))
      +d4 = Bool.not(K.Has(SS.EnvItems.regs(es), dst))
      +e3 = K.bool.and_l(d1 && d2 && d3, d4, hdst)
      +e2 = K.bool.and_l(d1 && d2, d3, e3)
      +v3 = SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) &&
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L)
      +hv = K.bool.and_l(v3, El.Eval.vals(Hp.Cx.ds(x), t, False{}), hvt)
      +hvv = K.bool.and_r(v3, El.Eval.vals(Hp.Cx.ds(x), t, False{}), hvt)
      se.var.go(x, meta, extra, nregs, ar, nr, dst, r, t, st, L, RR, sp, fs, bd, hinc, mp, rm, hic, ha1, hnr, hh,
        K.bool.and_l(d1, d2, e2), K.bool.and_r(d1, d2, e2), hr, hv, hb, hmem,
        s2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, t, bd, s2),
        +hlt => +hne => +s2 => +h2 => +he => +hkp =>
          se.var.post(x, meta, nregs, k0, ar, nr, dst, r, t, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd,
            hlt, hne, hz, hvv, tb, s2, hkp, se.var.facts(x, meta, nregs, ar, nr, dst, r, t, st, L, RR, sp, fs, bd, hlt, hne, s2, h2, he)))

def se.op.q0_var(x, meta, extra, nregs, ctx, nr, dst, r, t, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
  hpre, hdst, hr, hvt, hb, hinc, hmem, mp, rm, hic):
  match ctx:
    case Cg.Cg.Ctx{+k0, +k1, +k2, +ar, +qm, +k5, +k6, +k7, +k8, +k9, +k10}:
      +cx : Cg.Cg.Ctx = Cg.Cg.Ctx{k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10}
      +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
      +a1 = Nat.is_le(Cg.Cg.r.first(ar), nr)
      +a2 = Nat.is_le(nr, nregs)
      +a3 = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
      +a4 = SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args)
      +a5 = SS.LoopRefOk(loop_in, cx)
      +a6 = SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args)
      +a7 = SS.OwnedOk(ar, nr, os)
      +a8 = SS.EnvOk(x, meta, ar, nr, st, L, es)
      +a9 = SS.CgH(x, meta, nregs, st, L, RR, sp, fs, [])
      +b8 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8, a9, hpre)
      +hh = K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8, a9, hpre)
      +b7 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8, b8)
      +b6 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, b7)
      +b5 = K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6, b6)
      +b4 = K.bool.and_l(a1 && a2 && a3 && a4, a5, b5)
      +b3 = K.bool.and_l(a1 && a2 && a3, a4, b4)
      +hz = K.bool.and_r(a1 && a2, a3, b3)
      +b2 = K.bool.and_l(a1 && a2, a3, b3)
      +ha1 = K.bool.and_l(a1, a2, b2)
      +hnr = K.bool.and_r(a1, a2, b2)
      +d1 = Nat.is_le(Cg.Cg.r.first(ar), dst)
      +d2 = Nat.is_lt(dst, nr)
      +d3 = Bool.not(K.Has(SS.OwnItems.regs(os), dst))
      +d4 = Bool.not(K.Has(SS.EnvItems.regs(es), dst))
      +e3 = K.bool.and_l(d1 && d2 && d3, d4, hdst)
      +e2 = K.bool.and_l(d1 && d2, d3, e3)
      se.var.go(x, meta, extra, nregs, ar, nr, dst, r, t, st, L, RR, sp, fs, bd, hinc, mp, rm, hic, ha1, hnr, hh,
        K.bool.and_l(d1, d2, e2), K.bool.and_r(d1, d2, e2), hr, hvt, hb, hmem,
        s2 => {SS.SameFixed(st, s2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) == True{} : Bool} &
          (&L2:List<&2, U32> ->
            {U32.is_zero(Lg.St.reg(s2, Cg.Cg.r.st(ar))) &&
              SS.CgH(x, meta, nregs, s2, L2, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, RR}, sp, fs, []) &&
              SS.FrameBelow(st, s2, nr, Con{dst, SS.Scratch(ar)}) &&
              SS.MemOk(x, st, s2, L2, bd) && SS.Kept(st, s2, RR) == True{} : Bool}),
        +hlt => +hne => +s2 => +h2 => +he => +hkp =>
          se.q0_var.post(x, meta, nregs, ar, nr, dst, r, t, st, L, RR, sp, fs, bd, hlt, hne, hz, s2, hkp,
            se.var.facts(x, meta, nregs, ar, nr, dst, r, t, st, L, RR, sp, fs, bd, hlt, hne, s2, h2, he)))


# dec_one: M.dec(rv) of an owned root, through DecSS
# --------------------------------------------------

# equal registers and SameFixed give FrameBelow for any nr and ws
def se.frame_below.of_regs(+st: Cr.Cir.State, +s1: Cr.Cir.State, +nr: Nat, +ws: List<&2, Nat>,
  +he: {Lg.St.regs(s1) == Lg.St.regs(st) : List<&2, U32>},
  +hsf: {SS.SameFixed(st, s1) == True{} : Bool}) -> {SS.FrameBelow(st, s1, nr, ws) == True{} : Bool}:
  +hk : {SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s1), nr, ws, 0n) == True{} : Bool} =
    %Equal.sym(List<&2, U32>, Lg.St.regs(s1), Lg.St.regs(st), he) :
      {SS.RegsKeptBelow(Lg.St.regs(st), _, nr, ws, 0n) == True{} : Bool}
    se.regs_kept.refl(Lg.St.regs(st), nr, ws, 0n)
  K.bool.and_i(SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s1), nr, ws, 0n), SS.SameFixed(st, s1), hk, hsf)

def se.dec_acc.refl(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +L: List<&2, U32>, +bd: SS.Bound,
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}) -> se.DecAcc(x, meta, st, st, L, bd):
  (K.bool.and_i(SS.SameFixed(st, st), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)),
    se.same_fixed.refl(st), se.op.img_agree_refl(x, Lg.St.cells(st))), hmem)

# dec keeps the cells of the other roots (the last part of DecB)
def se.gap.dec_kept(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +s1: Cr.Cir.State,
  +h: {DecB(x, meta, nregs, st, L, rs, sp, fs, s1, L2) == True{} : Bool}) -> {SS.Kept(st, s1, rs) == True{} : Bool}:
  K.bool.and_r(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) && Nat.is_le(R.Stat(s1), R.Stat(st)),
    SS.Kept(st, s1, rs), h)

def se.dec_one.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +s1: Cr.Cir.State,
  hacc: se.DecAcc(x, meta, st, s1, L2, bd),
  +hcg: {SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) == True{} : Bool},
  +hregs1: {Lg.St.regs(s1) == Lg.St.regs(st) : List<&2, U32>},
  +hk: {SS.Kept(st, s1, rs) == True{} : Bool}) ->
  {SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool} &
    (&L2:List<&2, U32> ->
      {SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) &&
        SS.FrameBelow(st, s1, nr, []) && SS.MemOk(x, st, s1, L2, bd) && SS.Kept(st, s1, rs) == True{} : Bool}):
  (+hfa, +hm) = hacc
  +hfb = se.frame_below.of_regs(st, s1, nr, [], hregs1,
    K.bool.and_l(SS.SameFixed(st, s1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)), hfa))
  (hfa, (L2, K.bool.and_i(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.FrameBelow(st, s1, nr, []) && SS.MemOk(x, st, s1, L2, bd),
    SS.Kept(st, s1, rs),
    K.bool.and_i(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) && SS.FrameBelow(st, s1, nr, []),
      SS.MemOk(x, st, s1, L2, bd),
      K.bool.and_i(SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []), SS.FrameBelow(st, s1, nr, []), hcg, hfb), hm), hk)))

def se.dec_one.post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +s1: Cr.Cir.State, q1: se.DecPost(x, meta, nregs, st, L, rs, sp, fs, s1)) ->
  {SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool} &
    (&L2:List<&2, U32> ->
      {SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) &&
        SS.FrameBelow(st, s1, nr, []) && SS.MemOk(x, st, s1, L2, bd) && SS.Kept(st, s1, rs) == True{} : Bool}):
  (+L2, (+hdb, +hregs1)) = q1
  se.dec_one.fin(x, meta, nregs, nr, st, L, L2, rs, sp, fs, bd, s1,
    se.dec_acc.step(x, meta, nregs, st, st, s1, L, L2, rs, sp, fs, bd,
      se.dec_acc.refl(x, meta, st, L, bd, hmem), hdb),
    se.decb.cgh(x, meta, nregs, st, s1, L, L2, rs, sp, fs, hdb), hregs1,
    se.gap.dec_kept(x, meta, nregs, st, L, L2, rs, sp, fs, s1, hdb))

def se.op.dec_one(x, meta, extra, nregs, nr, rv, tv, st, L, rs, sp, fs, bd, hrv, hh, hmem, hdec, mp, rm, hic):
  +hnregs = se.op.cgh_nregs(x, meta, nregs, st, L, Con{Hp.Rt{Lg.St.reg(st, rv), 0n, tv}, rs}, sp, fs, hh)
  +hlt = se.nat_lt_via(rv, nregs, Lg.St.nregs(st), hrv, hnregs)
  se.dec.exec(x, meta, extra, nregs, st, L, rs, sp, fs, rv, Lg.St.reg(st, rv), 0n, tv, bd, hh,
    Lg.reg.some(st, rv, hlt), mp, rm, hic, hdec,
    s1 => {SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool} &
      (&L2:List<&2, U32> ->
        {SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) &&
          SS.FrameBelow(st, s1, nr, []) && SS.MemOk(x, st, s1, L2, bd) && SS.Kept(st, s1, rs) == True{} : Bool}),
    +s1 => q1 => se.dec_one.post(x, meta, nregs, nr, st, L, rs, sp, fs, bd, hmem, s1, q1))

# =============================================================================
# Section 5: Make-based micro-ops (one new term cell: rfl, lab, ...)
# =============================================================================

def se.mk.nat_mul_mono_r(k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(k, a), Nat.mul(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      se.nat_le_add_both(a, b, Nat.mul(p, a), Nat.mul(p, b), h, se.mk.nat_mul_mono_r(p, a, b, h))

def se.mk.bytes_mono(+fi: U32, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(I.Cells.bytes(fi, a), I.Cells.bytes(fi, b)) == True{} : Bool}:
  se.mk.nat_mul_mono_r(16n, Nat.add(U32.to_nat(fi), a), Nat.add(U32.to_nat(fi), b),
    se.nat_le_add_both(U32.to_nat(fi), U32.to_nat(fi), a, b, se.nat_le_refl(U32.to_nat(fi)), h))

# the room of one new cell lets the make's budget run under bd
def se.mk.bdle(+x: Hp.Cx, +L: List<&2, U32>, bd: SS.Bound, hr: BdRoom(x, 1n, L, bd)) ->
  BdLe(x, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      se.mk.bytes_mono(Hp.Cx.fi(x), 1n+List.length(&2, U32, L), cap, hr)

def se.mk.room(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {SS.Fix(x, meta, nregs, st) == True{} : Bool}:
  +c1 = SS.Room(x, meta, nregs, st, L)
  +c2 = Hp.Cnt(Lg.St.cells(st), L, rs)
  +c3 = Hp.Clo(x, st, L)
  +c4 = SS.Rts(rs, x, meta, st)
  +c5 = SS.Frs(fs, x, meta, st, sp)
  +c6 = SS.Chs([], x, meta, st)
  +c7 = SS.Cov(x, st, L, rs, sp, fs, [])
  +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hh)
  +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
  +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
  +g3 = K.bool.and_l(c1 && c2 && c3, c4, g4)
  +g2 = K.bool.and_l(c1 && c2, c3, g3)
  +g1 = K.bool.and_l(c1, c2, g2)
  K.bool.and_r(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), g1)

# the parts of SS.Fix that a new cell needs: im < fi <= next <= cap
def se.mk.fix_parts(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State,
  +h: {SS.Fix(x, meta, nregs, st) == True{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) &&
    U32.is_le(Lg.St.next(st), 268435456) == True{} : Bool}:
  +f1 = SS.ImgOK(x, meta, Lg.St.cells(st))
  +f2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +f3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +f4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +f5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +f6 = U32.is_le(Lg.St.next(st), 268435456)
  +f7 = Nat.is_le(nregs, Lg.St.nregs(st))
  +f8 = U32.is_zero(Lg.St.outn(st))
  +f9 = Hp.V.no_out(Lg.St.out(st))
  +f10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +g9 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, h)
  +g8 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9, g9)
  +g7 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8, g8)
  +g6 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6, f7, g7)
  +g5 = K.bool.and_l(f1 && f2 && f3 && f4 && f5, f6, g6)
  +g4 = K.bool.and_l(f1 && f2 && f3 && f4, f5, g5)
  +g3 = K.bool.and_l(f1 && f2 && f3, f4, g4)
  K.bool.and_i(f4 && f5, f6, K.bool.and_i(f4, f5, K.bool.and_r(f1 && f2 && f3, f4, g4), K.bool.and_r(f1 && f2 && f3 && f4, f5, g5)),
    K.bool.and_r(f1 && f2 && f3 && f4 && f5, f6, g6))

def se.mk.next_pos(+x: Hp.Cx, +st: Cr.Cir.State,
  +h: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) &&
    U32.is_le(Lg.St.next(st), 268435456) == True{} : Bool}) -> N.Le(1n, U32.to_nat(Lg.St.next(st))):
  +h45 = K.bool.and_l(U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)),
    U32.is_le(Lg.St.next(st), 268435456), h)
  +h1 = RP.pr.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), K.bool.and_l(U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), h45))
  +h2 = RP.pr.u32_le_nat(Hp.Cx.fi(x), Lg.St.next(st), K.bool.and_r(U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), h45))
  N.le_trans(1n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st)),
    N.le_zero(U32.to_nat(Hp.Cx.im(x))),
    N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)), h1, h2))

def se.mk.alloc_nz(+x: Hp.Cx, +st: Cr.Cir.State,
  +h: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) &&
    U32.is_le(Lg.St.next(st), 268435456) == True{} : Bool}) -> {U32.is_zero(R.Alloc.cell(st)) == False{} : Bool}:
  K.bool.case(U32.is_zero(Lg.St.free(st)), {U32.is_zero(R.Alloc.cell(st)) == False{} : Bool},
    +hz => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.free(st)), True{}, hz) :
        {U32.is_zero(Bool.pick(U32, _, Lg.St.next(st), Lg.St.free(st))) == False{} : Bool}
      RP.pr.u32_nonzero_of_pos(Lg.St.next(st), se.mk.next_pos(x, st, h))),
    +hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.free(st)), False{}, hf) :
        {U32.is_zero(Bool.pick(U32, _, Lg.St.next(st), Lg.St.free(st))) == False{} : Bool}
      hf))

def se.mk.next_make_pos(+x: Hp.Cx, +st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell,
  +h: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) &&
    U32.is_le(Lg.St.next(st), 268435456) == True{} : Bool}) -> N.Le(1n, U32.to_nat(Lg.St.next(R.Make.st(st, r, v)))):
  +enext = RP.pr.make_next(st, r, v)
  +hpos = se.mk.next_pos(x, st, h)
  +hcap = K.bool.and_r(U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)),
    U32.is_le(Lg.St.next(st), 268435456), h)
  K.bool.case(U32.is_zero(Lg.St.free(st)), N.Le(1n, U32.to_nat(Lg.St.next(R.Make.st(st, r, v)))),
    +hz => (
      +en2 : {Lg.St.next(R.Make.st(st, r, v)) == U32.inc(Lg.St.next(st)) : U32} =
        (%hz :
          {Lg.St.next(R.Make.st(st, r, v)) == Bool.pick(U32, _, U32.inc(Lg.St.next(st)), Lg.St.next(st)) : U32}; enext)
      +hlt = RP.pr.u32_lt_nat(Lg.St.next(st), U32.inc(Lg.St.next(st)), RP.pr.u32_lt_inc_of_le_cap(Lg.St.next(st), hcap))
      (%Equal.sym(U32, Lg.St.next(R.Make.st(st, r, v)), U32.inc(Lg.St.next(st)), en2) : N.Le(1n, U32.to_nat(_));
        N.le_trans(1n, 1n+U32.to_nat(Lg.St.next(st)), U32.to_nat(U32.inc(Lg.St.next(st))),
          N.le_zero(U32.to_nat(Lg.St.next(st))), hlt))),
    +hf => (
      +en2 : {Lg.St.next(R.Make.st(st, r, v)) == Lg.St.next(st) : U32} =
        (%hf :
          {Lg.St.next(R.Make.st(st, r, v)) == Bool.pick(U32, _, U32.inc(Lg.St.next(st)), Lg.St.next(st)) : U32}; enext)
      (%Equal.sym(U32, Lg.St.next(R.Make.st(st, r, v)), Lg.St.next(st), en2) : N.Le(1n, U32.to_nat(_)); hpos)))

def se.mk.cell_at(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(st, r, v)), R.Alloc.cell(st)) == v : Cr.Cir.Cell}:
  (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(R.Make.st(st, r, v)), Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v),
      RP.pr.put_alloc_cells(st, r, v)) :
    {Cr.Cir.Cells.get(_, R.Alloc.cell(st)) == v : Cr.Cir.Cell};
    RP.pr.cells_get_set_same(Lg.St.cells(st), R.Alloc.cell(st), v))

def se.mk.nat_pred_succ(n: Nat, h: N.Le(1n, n)) -> {1n+Nat.sub(n, 1n) == n : Nat}:
  match n:
    case 0n:
      Empty.absurd({1n == 0n : Nat}, h)
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(p, 0n), p, se.nat_sub_zero(p))

def se.mk.v_is_of(+r: Maybe<&2, Bk.Term>, +t: Bk.Term, +e: {r == Some{t} : Maybe<&2, Bk.Term>}) -> {Hp.V.is(r, t) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, e) : {Hp.V.is(_, t) == True{} : Bool}
  C.term.is_eq_refl(t)

def se.mk.v_rc_leaf(g: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +htg: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
  +hmk: {Hp.V.mask(m, c) == 0 : U32}) -> {Hp.V.rc(1n+g, m, c, d) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, htg) :
    {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(g, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(g, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}
  %Equal.sym(U32, Hp.V.mask(m, c), 0, hmk) :
    {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(g, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
     Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(g, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}
  {==}

# A new Rfl cell (header Rfl|DATA, fields 0) reads as Rfl and counts no pointer
def se.mk.node_rfl.tm(+p: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +n: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +h0: {Hp.Fd(0n, m, n) == 529 : U32},
  +hchk: {Hp.V.chk(x, m, n, 0n, Bk.Term.Rfl{}) == True{} : Bool}) ->
  {Hp.V.tm(1n+p, x, m, n, 0n) == Some{Bk.Term.Rfl{}} : Maybe<&2, Bk.Term>}:
  match p:
    case 0n:
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{Bk.Term.Rfl{}} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), 529, h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{Bk.Term.Rfl{}} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, Bk.Term.Rfl{}), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Bk.Term.Rfl{}}, None{}) == Some{Bk.Term.Rfl{}} : Maybe<&2, Bk.Term>}
      {==}
    case 1n+f2:
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{Bk.Term.Rfl{}} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), 529, h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{Bk.Term.Rfl{}} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, Bk.Term.Rfl{}), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Bk.Term.Rfl{}}, None{}) == Some{Bk.Term.Rfl{}} : Maybe<&2, Bk.Term>}
      {==}

def se.mk.node_rfl(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{529, 1, 0, 0} : Cr.Cir.Cell}) ->
  {R.Node.ok(x, st2, n, [], Bk.Term.Rfl{}) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +epred = se.mk.nat_pred_succ(U32.to_nat(Lg.St.next(st2)), hnpos)
  +p = Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n)
  +h0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{529, 1, 0, 0}, hc)
  +hfv = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 529, h0) :
      {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
        U32.is_zero(U32.shrn(_, 13n)) || U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.var(Hp.Fd(2n, m, n))),
        U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.kids(m, n))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(0n, m, n), 529, h0) :
      {U32.is_eq(0, U32.max(
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 1)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, n)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 2n)))),
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 2)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, n)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 3n)))))) == True{} : Bool}
    {==}) : {Hp.V.fv.ok(m, n) == True{} : Bool}}
  +hst = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 529, h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
        (Hp.V.all.static(Hp.Ptrs(m, n), m) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))))) == True{} : Bool};
    {==}) : {Hp.V.st.ok(m, n) == True{} : Bool}}
  +hchk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 529, h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), El.Term.is_data(Bk.Term.Rfl{})) &&
       (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Rfl{}, False{})) &&
       (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.con())) || U32.is_ne(U32.and(_, Mc.F.value()), 0)) &&
       Hp.V.q.ok(U32.and(U32.shrn(_, 6n), 3), Bk.Term.Rfl{}) &&
       Hp.V.leaf.ok(x, U32.is_zero(U32.shrn(_, 13n)), Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, Bk.Term.Rfl{}) &&
       Hp.V.fv.ok(m, n) && Hp.V.st.ok(m, n) == True{} : Bool}
    K.bool.and_i(Hp.V.fv.ok(m, n), Hp.V.st.ok(m, n), hfv, hst)) : {Hp.V.chk(x, m, n, 0n, Bk.Term.Rfl{}) == True{} : Bool}}
  +htm = se.mk.node_rfl.tm(p, x, m, n, hn0, h0, hchk)
  +hmk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 529, h0) :
      {Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))),
        Hs.Tbl.mask(U32.and(_, 63))) == 0 : U32}; {==}) : {Hp.V.mask(m, n) == 0 : U32}}
  +htg0 = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 529, h0) : {U32.is_zero(U32.and(_, 63)) == False{} : Bool}; {==}) :
    {U32.is_zero(Hp.Tg(m, n)) == False{} : Bool}}
  +hptrs = {(%Equal.sym(U32, Hp.V.mask(m, n), 0, hmk) :
      {R.Cells.is_eq([], Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, n), []))) == True{} : Bool};
    {==}) : {R.Cells.is_eq([], Hp.Ptrs(m, n)) == True{} : Bool}}
  +hheld = {(%epred : {Hp.V.is(Hp.V.tm(_, x, m, n, 0n), Bk.Term.Rfl{}) && Hp.V.rc(_, m, n, 0n) == True{} : Bool}
    K.bool.and_i(Hp.V.is(Hp.V.tm(1n+p, x, m, n, 0n), Bk.Term.Rfl{}), Hp.V.rc(1n+p, m, n, 0n),
      se.mk.v_is_of(Hp.V.tm(1n+p, x, m, n, 0n), Bk.Term.Rfl{}, htm), se.mk.v_rc_leaf(p, m, n, 0n, htg0, hmk))) :
    {Hp.V.held.at(x, st2, n, 0n, Bk.Term.Rfl{}) == True{} : Bool}}
  K.bool.and_i(Hp.V.held.at(x, st2, n, 0n, Bk.Term.Rfl{}), R.Cells.is_eq([], Hp.Ptrs(m, n)), hheld, hptrs)

# A new Rfl cell (header Rfl|DATA, fields 0) reads as Rfl and counts no pointer
def se.mk.node_rfl_ss.tm(+p: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +n: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +h0: {Hp.Fd(0n, m, n) == 529 : U32},
  +hchk: {SS.V.chk(x, meta, m, n, 0n, Bk.Term.Rfl{}) == True{} : Bool}) ->
  {SS.V.tm(1n+p, x, meta, m, n, 0n) == Some{Bk.Term.Rfl{}} : Maybe<&2, Bk.Term>}:
  match p:
    case 0n:
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {SS.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, meta, m, n, 0n) == Some{Bk.Term.Rfl{}} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), 529, h0) :
        {SS.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, meta, m, n, 0n) == Some{Bk.Term.Rfl{}} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, SS.V.chk(x, meta, m, n, 0n, Bk.Term.Rfl{}), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Bk.Term.Rfl{}}, None{}) == Some{Bk.Term.Rfl{}} : Maybe<&2, Bk.Term>}
      {==}
    case 1n+(+f2):
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {SS.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
          e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, n), e), e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, meta, m, n, 0n) == Some{Bk.Term.Rfl{}} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), 529, h0) :
        {SS.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)),
          e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, n), e), e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, meta, m, n, 0n) == Some{Bk.Term.Rfl{}} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, SS.V.chk(x, meta, m, n, 0n, Bk.Term.Rfl{}), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Bk.Term.Rfl{}}, None{}) == Some{Bk.Term.Rfl{}} : Maybe<&2, Bk.Term>}
      {==}

def se.mk.node_rfl_ss(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +n: U32, +p: Nat,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hc: {Cr.Cir.Cells.get(m, n) == Cr.Cir.Cell{529, 1, 0, 0} : Cr.Cir.Cell}) ->
  {Hp.V.is(SS.V.tm(1n+p, x, meta, m, n, 0n), Bk.Term.Rfl{}) && Hp.V.rc(1n+p, m, n, 0n) &&
    R.Cells.is_eq(R.Rts.cs([]), Hp.Ptrs(m, n)) == True{} : Bool}:
  +h0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{529, 1, 0, 0}, hc)
  +hfv = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 529, h0) :
      {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
        U32.is_zero(U32.shrn(_, 13n)) || U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.var(Hp.Fd(2n, m, n))),
        U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.kids(m, n))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(0n, m, n), 529, h0) :
      {U32.is_eq(0, U32.max(
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 1)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, n)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 2n)))),
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 2)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, n)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 3n)))))) == True{} : Bool}
    {==}) : {Hp.V.fv.ok(m, n) == True{} : Bool}}
  +hst = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 529, h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
        (Hp.V.all.static(Hp.Ptrs(m, n), m) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))))) == True{} : Bool};
    {==}) : {Hp.V.st.ok(m, n) == True{} : Bool}}
  +hchk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 529, h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), El.Term.is_data(Bk.Term.Rfl{})) &&
       (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Rfl{}, False{})) &&
       (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.con())) || U32.is_ne(U32.and(_, Mc.F.value()), 0)) &&
       Hp.V.q.ok(U32.and(U32.shrn(_, 6n), 3), Bk.Term.Rfl{}) &&
       SS.V.leaf.ok(x, meta, U32.is_zero(U32.shrn(_, 13n)), Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, Bk.Term.Rfl{}) &&
       Hp.V.fv.ok(m, n) && Hp.V.st.ok(m, n) == True{} : Bool}
    K.bool.and_i(Hp.V.fv.ok(m, n), Hp.V.st.ok(m, n), hfv, hst)) : {SS.V.chk(x, meta, m, n, 0n, Bk.Term.Rfl{}) == True{} : Bool}}
  +htm = se.mk.node_rfl_ss.tm(p, x, meta, m, n, hn0, h0, hchk)
  +hmk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 529, h0) :
      {Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))),
        Hs.Tbl.mask(U32.and(_, 63))) == 0 : U32}; {==}) : {Hp.V.mask(m, n) == 0 : U32}}
  +htg0 = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 529, h0) : {U32.is_zero(U32.and(_, 63)) == False{} : Bool}; {==}) :
    {U32.is_zero(Hp.Tg(m, n)) == False{} : Bool}}
  +hptrs = {(%Equal.sym(U32, Hp.V.mask(m, n), 0, hmk) :
      {R.Cells.is_eq([], Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, n), []))) == True{} : Bool};
    {==}) : {R.Cells.is_eq([], Hp.Ptrs(m, n)) == True{} : Bool}}
  K.bool.and_i(Hp.V.is(SS.V.tm(1n+p, x, meta, m, n, 0n), Bk.Term.Rfl{}) && Hp.V.rc(1n+p, m, n, 0n), R.Cells.is_eq([], Hp.Ptrs(m, n)),
    K.bool.and_i(Hp.V.is(SS.V.tm(1n+p, x, meta, m, n, 0n), Bk.Term.Rfl{}), Hp.V.rc(1n+p, m, n, 0n),
      se.mk.v_is_of(SS.V.tm(1n+p, x, meta, m, n, 0n), Bk.Term.Rfl{}, htm), se.mk.v_rc_leaf(p, m, n, 0n, htg0, hmk)),
    hptrs)

# =============================================================================
# Section 5b: a make into dst, read as NonTailPost (code 0)
# =============================================================================

def se.mk.le_max_l(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n +b0:
      se.nat_le_zero(b0)
    case 1n+p 0n:
      se.nat_le_refl(p)
    case 1n+p 1n+q:
      se.mk.le_max_l(p, q)

def se.mk.le_max_r(a: Nat, b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n +b0:
      se.nat_le_refl(b0)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      se.mk.le_max_r(p, q)

def se.mk.max_le(a: Nat, b: Nat, c: Nat, +ha: {Nat.is_le(a, c) == True{} : Bool}, +hb: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(Nat.max(a, b), c) == True{} : Bool}:
  match a b:
    case 0n _:
      hb
    case 1n+p 0n:
      ha
    case 1n+p 1n+q:
      match c:
        case 0n:
          K.bool.ff({Nat.is_le(1n+Nat.max(p, q), 0n) == True{} : Bool}, ha)
        case 1n+r:
          se.mk.max_le(p, q, r, ha, hb)

def se.mk.max_mono(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +h1: {Nat.is_le(a, c) == True{} : Bool}, +h2: {Nat.is_le(b, d) == True{} : Bool}) ->
  {Nat.is_le(Nat.max(a, b), Nat.max(c, d)) == True{} : Bool}:
  se.mk.max_le(a, b, Nat.max(c, d),
    se.nat_le_trans(a, c, Nat.max(c, d), h1, se.mk.le_max_l(c, d)),
    se.nat_le_trans(b, d, Nat.max(c, d), h2, se.mk.le_max_r(c, d)))

def se.mk.hw_wk(+st: Cr.Cir.State, +s1: Cr.Cir.State, +fi: U32, +n: Nat, +cap: Nat,
  +h: {R.Hw(st, s1, fi, n) == True{} : Bool}, +hn: {Nat.is_le(n, cap) == True{} : Bool}) ->
  {R.Hw(st, s1, fi, cap) == True{} : Bool}:
  +a = U32.to_nat(Lg.St.next(st))
  +f = U32.to_nat(fi)
  se.nat_le_trans(U32.to_nat(Lg.St.next(s1)), Nat.max(a, Nat.add(f, n)), Nat.max(a, Nat.add(f, cap)), h,
    se.mk.max_mono(a, Nat.add(f, n), a, Nat.add(f, cap), se.nat_le_refl(a),
      se.nat_le_add_both(f, f, n, cap, se.nat_le_refl(f), hn)))

def se.mk.dupb(+b: Bool, +h: {b == True{} : Bool}) -> {b == True{} : Bool} & {b == True{} : Bool}:
  (h, h)

def se.mk.rkb(r1: List<&2, U32>, r2: List<&2, U32>, +nr: Nat, +dst: Nat, +S: List<&2, Nat>, +i: Nat,
  +hk: {Lg.Regs.kept(r1, r2, [dst], i) == True{} : Bool}) ->
  {SS.RegsKeptBelow(r1, r2, nr, Con{dst, S}, i) == True{} : Bool}:
  match r1 r2:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +ar} Con{+b, +br}:
      +hd = K.bool.and_l(K.Has([dst], i) || U32.is_eq(a, b), Lg.Regs.kept(ar, br, [dst], 1n+i), hk)
      +tl = K.bool.and_r(K.Has([dst], i) || U32.is_eq(a, b), Lg.Regs.kept(ar, br, [dst], 1n+i), hk)
      +g1 : {Nat.is_ge(i, nr) || K.Has(Con{dst, S}, i) || U32.is_eq(a, b) == True{} : Bool} =
        se.dc.or_elim(K.Has([dst], i), U32.is_eq(a, b),
          {Nat.is_ge(i, nr) || K.Has(Con{dst, S}, i) || U32.is_eq(a, b) == True{} : Bool}, hd,
          +ha => se.dc.or_elim(Nat.is_eq(dst, i), K.Has([], i),
            {Nat.is_ge(i, nr) || K.Has(Con{dst, S}, i) || U32.is_eq(a, b) == True{} : Bool}, ha,
            +h1 => K.bool.or_l(Nat.is_ge(i, nr) || K.Has(Con{dst, S}, i), U32.is_eq(a, b),
              K.bool.or_r(Nat.is_ge(i, nr), K.Has(Con{dst, S}, i), K.bool.or_l(Nat.is_eq(dst, i), K.Has(S, i), h1))),
            +h2 => K.bool.ff({Nat.is_ge(i, nr) || K.Has(Con{dst, S}, i) || U32.is_eq(a, b) == True{} : Bool}, h2)),
          +hb => K.bool.or_r(Nat.is_ge(i, nr) || K.Has(Con{dst, S}, i), U32.is_eq(a, b), hb))
      K.bool.and_i(Nat.is_ge(i, nr) || K.Has(Con{dst, S}, i) || U32.is_eq(a, b), SS.RegsKeptBelow(ar, br, nr, Con{dst, S}, 1n+i),
        g1, se.mk.rkb(ar, br, nr, dst, S, 1n+i, tl))
    case Nil{} Con{_, _}:
      K.bool.ff({SS.RegsKeptBelow(r1, r2, nr, Con{dst, S}, i) == True{} : Bool}, hk)
    case Con{_, _} Nil{}:
      K.bool.ff({SS.RegsKeptBelow(r1, r2, nr, Con{dst, S}, i) == True{} : Bool}, hk)

def se.mk.kept_reg(+st: Cr.Cir.State, +s1: Cr.Cir.State, +dst: Nat, +j: Nat,
  +hk: {Lg.St.kept(st, s1, [dst]) == True{} : Bool},
  +hne: {Nat.is_eq(dst, j) == False{} : Bool}) -> {Lg.St.reg(s1, j) == Lg.St.reg(st, j) : U32}:
  +hr = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(s1), [dst], 0n), U32.is_le(Lg.St.next(st), Lg.St.next(s1)), hk)
  +hw : {K.Has([dst], Nat.add(0n, j)) == False{} : Bool} =
    (%Equal.sym(Bool, Nat.is_eq(dst, j), False{}, hne) : {Bool.or(_, False{}) == False{} : Bool}; {==})
  +eg = LgP.lg.regs.kept_get(Lg.St.regs(st), Lg.St.regs(s1), [dst], 0n, j, hr, hw)
  +D1 : U32 = Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s1), j), 0)
  +D0 : U32 = Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(st), j), 0)
  Equal.trans(U32, Lg.St.reg(s1, j), D1, Lg.St.reg(st, j),
    Equal.sym(U32, D1, Lg.St.reg(s1, j), se.st_reg.regs(s1, j)),
    Equal.trans(U32, D1, D0, Lg.St.reg(st, j),
      Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0),
        List.get(&2, U32, Lg.St.regs(s1), j), List.get(&2, U32, Lg.St.regs(st), j), eg),
      se.st_reg.regs(st, j)))

def se.mk.memok_fin(+x: Hp.Cx, +st: Cr.Cir.State, +s1: Cr.Cir.State, +L: List<&2, U32>, +cap: Nat,
  +hr: {Nat.is_le(1n+List.length(&2, U32, L), cap) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(s1), R.Stat(st)) == True{} : Bool},
  +hw: {R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool}) ->
  {Nat.is_le(1n+List.length(&2, U32, L), cap) && R.Hw(st, s1, Hp.Cx.fi(x), cap) && Nat.is_le(R.Stat(s1), R.Stat(st)) == True{} : Bool}:
  K.bool.and_i(Nat.is_le(1n+List.length(&2, U32, L), cap) && R.Hw(st, s1, Hp.Cx.fi(x), cap), Nat.is_le(R.Stat(s1), R.Stat(st)),
    K.bool.and_i(Nat.is_le(1n+List.length(&2, U32, L), cap), R.Hw(st, s1, Hp.Cx.fi(x), cap), hr,
      se.mk.hw_wk(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L), cap, hw, hr)),
    hst)

def se.mk.memok(+x: Hp.Cx, +st: Cr.Cir.State, +s1: Cr.Cir.State, +L: List<&2, U32>, +A: U32, bd: SS.Bound,
  hr: BdRoom(x, 1n, L, bd),
  +hst: {Nat.is_le(R.Stat(s1), R.Stat(st)) == True{} : Bool},
  +hw: {R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool}) ->
  {SS.MemOk(x, st, s1, Con{A, L}, bd) == True{} : Bool}:
  match bd:
    case SS.Bound.any{}:
      hst
    case SS.Bound.fin{_, _, +cap}:
      se.mk.memok_fin(x, st, s1, L, cap, hr, hst, hw)

def se.mk.tt_k(+b: Bool, +h: {b == True{} : Bool}, -G: Type, k: {b == True{} : Bool} -> {b == True{} : Bool} -> G) -> G:
  k(h, h)

def se.mk.room2_k(+x: Hp.Cx, +n: Nat, +L: List<&2, U32>, bd: SS.Bound, hr: BdRoom(x, n, L, bd), -G: Type,
  k: BdRoom(x, n, L, bd) -> BdRoom(x, n, L, bd) -> G) -> G:
  match bd:
    case SS.Bound.any{}:
      k(Unit{}, Unit{})
    case SS.Bound.fin{_, _, +cap}:
      se.mk.tt_k(Nat.is_le(Nat.add(n, List.length(&2, U32, L)), cap), hr, G, k)

# the Kept conjunct of MakeB
def se.gap.make_kept(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +dst: Nat, +hv: U32, +av: U32, +bv: U32,
  +t: Bk.Term, +s1: Cr.Cir.State,
  +h: {MakeB(x, meta, nregs, st, L, rs, sp, fs, dst, hv, av, bv, t, R.Alloc.cell(st), s1) == True{} : Bool}) ->
  {SS.Kept(st, s1, rs) == True{} : Bool}:
  +A = R.Alloc.cell(st)
  K.bool.and_r(SS.CgH(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{A, 0n, t}, rs}, sp, fs, []) && SS.SameFixed(st, s1) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) &&
      Lg.St.kept(st, s1, [dst]) && U32.is_eq(Lg.St.reg(s1, dst), A) &&
      Nat.is_le(R.Stat(s1), R.Stat(st)) && R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    SS.Kept(st, s1, rs), h)

# MakeB of a make into dst (roots RR after the new one) gives NonTailPost
def se.mk.post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hv: U32, +av: U32, +bv: U32, +t: Bk.Term, +target: Bk.Term,
  hroom: BdRoom(x, 1n, L, bd),
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), target, t, bd),
  +s1: Cr.Cir.State,
  +hkp: {SS.Kept(st, s1, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  +mp: {MakeB(x, meta, nregs, st, L,
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)),
    sp, fs, dst, hv, av, bv, t, R.Alloc.cell(st), s1) == True{} : Bool}) ->
  SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s1):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +A = R.Alloc.cell(st)
  +c1 = SS.CgH(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{A, 0n, t}, RR}, sp, fs, [])
  +c2 = SS.SameFixed(st, s1)
  +c3 = I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1))
  +c4 = Lg.St.kept(st, s1, [dst])
  +c5 = U32.is_eq(Lg.St.reg(s1, dst), A)
  +c6 = Nat.is_le(R.Stat(s1), R.Stat(st))
  +c7 = R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
  +ck8 = SS.Kept(st, s1, RR)
  +mp_k = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, ck8, mp)
  +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, mp_k)
  +hw = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, mp_k)
  +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
  +hst = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, g6)
  +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
  +hrd = K.bool.and_r(c1 && c2 && c3 && c4, c5, g5)
  +g3 = K.bool.and_l(c1 && c2 && c3, c4, g4)
  +hk = K.bool.and_r(c1 && c2 && c3, c4, g4)
  +g2 = K.bool.and_l(c1 && c2, c3, g3)
  +hag = K.bool.and_r(c1 && c2, c3, g3)
  +hcg = K.bool.and_l(c1, c2, g2)
  +hsf = K.bool.and_r(c1, c2, g2)
  +erd = se.u32_eq_ok(Lg.St.reg(s1, dst), A, hrd)
  +hc2 : {SS.CgH(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, t}, RR}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s1, dst), A, erd) :
      {SS.CgH(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{_, 0n, t}, RR}, sp, fs, []) == True{} : Bool}; hcg)
  +era = se.mk.kept_reg(st, s1, dst, ar, hk, hne)
  +ecode : {U32.to_nat(Lg.St.reg(s1, ar)) == 0n : Nat} =
    (%Equal.sym(U32, Lg.St.reg(s1, ar), Lg.St.reg(st, ar), era) : {U32.to_nat(_) == 0n : Nat};
      se.u32_to_nat_zero(Lg.St.reg(st, ar), hz))
  +hkr = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(s1), [dst], 0n), U32.is_le(Lg.St.next(st), Lg.St.next(s1)), hk)
  +ws : List<&2, Nat> = Con{dst, SS.Scratch(ar)}
  +hfb = K.bool.and_i(SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s1), nr, ws, 0n), SS.SameFixed(st, s1),
    se.mk.rkb(Lg.St.regs(st), Lg.St.regs(s1), nr, dst, SS.Scratch(ar), 0n, hkr), hsf)
  +hm = se.mk.memok(x, st, s1, L, A, bd, hroom, hst, hw)
  +g1 = SS.CgH(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, t}, RR}, sp, fs, [])
  +gf = SS.FrameBelow(st, s1, nr, ws)
  +gm = SS.MemOk(x, st, s1, Con{A, L}, bd)
  post0 : SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, s1) =
    (Con{A, L}, (t, (K.bool.and_i(g1 && gf && El.Eval.vals(Hp.Cx.ds(x), t, False{}), gm,
      K.bool.and_i(g1 && gf, El.Eval.vals(Hp.Cx.ds(x), t, False{}), K.bool.and_i(g1, gf, hc2, hfb), hvt), hm), (hs, hkp))))
  (K.bool.and_i(c2, c3, hsf, hag),
    (%Equal.sym(Nat, U32.to_nat(Lg.St.reg(s1, ar)), 0n, ecode) :
      SS.NonTailPost.of(_, x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, target, bd, s1); post0))

def se.mk.exec2(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +ps: List<&2, Hp.Rt>, +h: Cr.Cir.Expr, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr,
  +hv: U32, +av: U32, +bv: U32, +t: Bk.Term, +target: Bk.Term,
  hmk: MakeSS(extra), hr1: BdRoom(x, 1n, L, bd), hr2: BdRoom(x, 1n, L, bd),
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), target, t, bd),
  +hh: {SS.CgH(x, meta, nregs, st, L,
    List.append(&2, Hp.Rt, ps,
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))),
    sp, fs, []) == True{} : Bool},
  +he: {Cr.Cir.eval.in(True{}, h, st) == Some{hv} : Maybe<&2, U32>},
  +hea: {Cr.Cir.eval.in(True{}, a, st) == Some{av} : Maybe<&2, U32>},
  +heb: {Cr.Cir.eval.in(True{}, b, st) == Some{bv} : Maybe<&2, U32>},
  +htr: {U32.is_eq(U32.and(hv, 63), Mc.T.ref()) == False{} : Bool},
  +htf: {U32.is_eq(U32.and(hv, 63), Mc.K.free()) == False{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnode: {Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(st)) &&
    R.Node.ok(x, R.Make.st(st, 0n, Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(st), ps, t) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.make(dst, h, a, b), st,
    st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +F = R.Funcs(extra)
  +hnregs = se.op.cgh_nregs(x, meta, nregs, st, L, List.append(&2, Hp.Rt, ps, RR), sp, fs, hh)
  td = hmk(x, meta, nregs, st, L, RR, ps, sp, fs, dst, h, a, b, hv, av, bv, t, mp, rm, hic, hdst, hnregs, hh, he, hea, heb, htr, htf, hnode)
  ex1 = se.exec.of_tot(x, bd, F, Mc.M.make(dst, h, a, b), st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    s1 => MakePost(x, meta, nregs, st, L, RR, sp, fs, dst, hv, av, bv, t, R.Alloc.cell(st), s1),
    se.mk.bdle(x, L, bd, hr1), td)
  se.exec.wk(x, bd, F, Mc.M.make(dst, h, a, b), st,
    s1 => MakePost(x, meta, nregs, st, L, RR, sp, fs, dst, hv, av, bv, t, R.Alloc.cell(st), s1),
    s1 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s1),
    +s1 => mp0 => se.mk.tt_k(MakeB(x, meta, nregs, st, L, RR, sp, fs, dst, hv, av, bv, t, R.Alloc.cell(st), s1), mp0,
      SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s1),
      mp => mq => se.mk.post(x, meta, nregs, self_k, ar, nr, dst, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd,
        hv, av, bv, t, target, hr2, hne, hz, hvt, hs, s1,
        se.gap.make_kept(x, meta, nregs, st, L, RR, sp, fs, dst, hv, av, bv, t, s1, mq), mp)),
    ex1)

# a make into dst through MakeSS, read as NonTailPost
def se.mk.exec(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +ps: List<&2, Hp.Rt>, +h: Cr.Cir.Expr, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr,
  +hv: U32, +av: U32, +bv: U32, +t: Bk.Term, +target: Bk.Term,
  hmk: MakeSS(extra), hroom: BdRoom(x, 1n, L, bd),
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), target, t, bd),
  +hh: {SS.CgH(x, meta, nregs, st, L,
    List.append(&2, Hp.Rt, ps,
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))),
    sp, fs, []) == True{} : Bool},
  +he: {Cr.Cir.eval.in(True{}, h, st) == Some{hv} : Maybe<&2, U32>},
  +hea: {Cr.Cir.eval.in(True{}, a, st) == Some{av} : Maybe<&2, U32>},
  +heb: {Cr.Cir.eval.in(True{}, b, st) == Some{bv} : Maybe<&2, U32>},
  +htr: {U32.is_eq(U32.and(hv, 63), Mc.T.ref()) == False{} : Bool},
  +htf: {U32.is_eq(U32.and(hv, 63), Mc.K.free()) == False{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnode: {Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(st)) &&
    R.Node.ok(x, R.Make.st(st, 0n, Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(st), ps, t) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.make(dst, h, a, b), st,
    st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +F = R.Funcs(extra)
  se.mk.room2_k(x, 1n, L, bd, hroom,
    SS.Exec(x, bd, F, Mc.M.make(dst, h, a, b), st,
      st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
    hr1 => hr2 => se.mk.exec2(x, meta, extra, nregs, self_k, ar, nr, dst, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd,
      ps, h, a, b, hv, av, bv, t, target, hmk, hr1, hr2, hne, hz, hvt, hs, hh, he, hea, heb, htr, htf, mp, rm, hic, hdst, hnode))

# the context's facts that the make laws use, from ExprPre and DstFresh
def se.pre.k(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat,
  +k0: List<&2, Word(8n)>, +k1: U32, +k2: U32, +ar: Nat, +qm: U32, +k5: Mc.Img.Trie, +k6: Mc.Img.Trie, +k7: Mc.Img.Trie,
  +k8: Mc.Img.Trie, +k9: Mc.Img.Trie, +k10: Mc.Img.Trie,
  +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hpre: {ExprPre(x, meta, nregs, Cg.Cg.Ctx{k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10}, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hdst: {DstFresh(ar, nr, dst, es, os) == True{} : Bool},
  -G: Type,
  k: @+hz:{U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool} ->
    @+hh:{SS.CgH(x, meta, nregs, st, L,
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, []) == True{} : Bool} ->
    @+hne:{Nat.is_eq(dst, ar) == False{} : Bool} -> G) -> G:
  +cx : Cg.Cg.Ctx = Cg.Cg.Ctx{k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10}
  +a1 = Nat.is_le(Cg.Cg.r.first(ar), nr)
  +a2 = Nat.is_le(nr, nregs)
  +a3 = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
  +a4 = SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args)
  +a5 = SS.LoopRefOk(loop_in, cx)
  +a6 = SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args)
  +a7 = SS.OwnedOk(ar, nr, os)
  +a8 = SS.EnvOk(x, meta, ar, nr, st, L, es)
  +a9 = SS.CgH(x, meta, nregs, st, L,
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, [])
  +b8 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8, a9, hpre)
  +hh = K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8, a9, hpre)
  +b7 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8, b8)
  +b6 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, b7)
  +b5 = K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6, b6)
  +b4 = K.bool.and_l(a1 && a2 && a3 && a4, a5, b5)
  +b3 = K.bool.and_l(a1 && a2 && a3, a4, b4)
  +hz = K.bool.and_r(a1 && a2, a3, b3)
  +d1 = Nat.is_le(Cg.Cg.r.first(ar), dst)
  +d2 = Nat.is_lt(dst, nr)
  +d3 = Bool.not(K.Has(SS.OwnItems.regs(os), dst))
  +d4 = Bool.not(K.Has(SS.EnvItems.regs(es), dst))
  +e3 = K.bool.and_l(d1 && d2 && d3, d4, hdst)
  +e2 = K.bool.and_l(d1 && d2, d3, e3)
  +hd1 = K.bool.and_l(d1, d2, e2)
  +hne : {Nat.is_eq(dst, ar) == False{} : Bool} =
    K.bool.case(Nat.is_eq(dst, ar), {Nat.is_eq(dst, ar) == False{} : Bool},
      +eq => K.bool.ff({Nat.is_eq(dst, ar) == False{} : Bool},
        se.nat_lt_irrefl_of(ar, 7n+ar, se.nat_lt_add7(ar),
          (%K.nat.is_eq_ok(dst, ar, eq) : {Nat.is_le(7n+ar, _) == True{} : Bool}; hd1))),
      +hf => hf)
  k(hz, hh, hne)

# dst < nregs(st), from ExprPre and DstFresh
def se.rfl.dst_lt(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat,
  +k0: List<&2, Word(8n)>, +k1: U32, +k2: U32, +ar: Nat, +qm: U32, +k5: Mc.Img.Trie, +k6: Mc.Img.Trie, +k7: Mc.Img.Trie,
  +k8: Mc.Img.Trie, +k9: Mc.Img.Trie, +k10: Mc.Img.Trie,
  +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hpre: {ExprPre(x, meta, nregs, Cg.Cg.Ctx{k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10}, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hdst: {DstFresh(ar, nr, dst, es, os) == True{} : Bool}) ->
  {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool}:
  +cx : Cg.Cg.Ctx = Cg.Cg.Ctx{k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10}
  +a1 = Nat.is_le(Cg.Cg.r.first(ar), nr)
  +a2 = Nat.is_le(nr, nregs)
  +a3 = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
  +a4 = SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args)
  +a5 = SS.LoopRefOk(loop_in, cx)
  +a6 = SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args)
  +a7 = SS.OwnedOk(ar, nr, os)
  +a8 = SS.EnvOk(x, meta, ar, nr, st, L, es)
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +a9 = SS.CgH(x, meta, nregs, st, L, RR, sp, fs, [])
  +b8 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8, a9, hpre)
  +hh = K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8, a9, hpre)
  +b7 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8, b8)
  +b6 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, b7)
  +b5 = K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6, b6)
  +b4 = K.bool.and_l(a1 && a2 && a3 && a4, a5, b5)
  +b3 = K.bool.and_l(a1 && a2 && a3, a4, b4)
  +b2 = K.bool.and_l(a1 && a2, a3, b3)
  +hnr = K.bool.and_r(a1, a2, b2)
  +d1 = Nat.is_le(Cg.Cg.r.first(ar), dst)
  +d2 = Nat.is_lt(dst, nr)
  +d3 = Bool.not(K.Has(SS.OwnItems.regs(os), dst))
  +d4 = Bool.not(K.Has(SS.EnvItems.regs(es), dst))
  +e3 = K.bool.and_l(d1 && d2 && d3, d4, hdst)
  +e2 = K.bool.and_l(d1 && d2, d3, e3)
  +hd2 = K.bool.and_r(d1, d2, e2)
  +hn = se.op.cgh_nregs(x, meta, nregs, st, L, RR, sp, fs, hh)
  se.nat_lt_via(dst, nr, Lg.St.nregs(st), hd2, se.nat_le_trans(nr, nregs, Lg.St.nregs(st), hnr, hn))

def se.mk.counted_of(+m: Cr.Cir.Cells, +c: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32,
  +hc: {Cr.Cir.Cells.get(m, c) == Cr.Cir.Cell{v0, v1, v2, v3} : Cr.Cir.Cell},
  +h: {U32.is_lt(U32.and(v0, 63), 25) && Bool.not(U32.is_ne(U32.and(v0, Mc.F.static()), 0)) &&
    Bool.not(U32.is_ne(U32.and(v0, Mc.F.build()), 0)) == True{} : Bool}) -> {Hp.V.counted(m, c) == True{} : Bool}:
  %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m, c), Cr.Cir.Cell{v0, v1, v2, v3}, hc) :
    {U32.is_lt(U32.and(Cr.Cir.Cell.get(0n, _), 63), 25) && Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0)) &&
      Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.build()), 0)) == True{} : Bool}
  h

def se.op.rfl.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  tb: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Rfl{}, bd), hmk: MakeSS(extra), hroom: BdRoom(x, 1n, L, bd),
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, []) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.make(dst, Mc.M.c(U32.or(Mc.T.rfl(), Mc.F.data())), Mc.M.c(0), Mc.M.c(0)), st,
    st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, Bk.Term.Rfl{}, bd, st2)):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +cell : Cr.Cir.Cell = Cr.Cir.Cell{529, 1, 0, 0}
  +A = R.Alloc.cell(st)
  +fp = se.mk.fix_parts(x, meta, nregs, st, se.mk.room(x, meta, nregs, st, L, RR, sp, fs, hh))
  +hcnt = se.mk.counted_of(Cr.Cir.Cells.set(Lg.St.cells(st), A, cell), A, 529, 1, 0, 0,
    RP.pr.cells_get_set_same(Lg.St.cells(st), A, cell), {==})
  +hnd = se.mk.node_rfl(x, R.Make.st(st, 0n, cell), A, se.mk.alloc_nz(x, st, fp), se.mk.next_make_pos(x, st, 0n, cell, fp),
    se.mk.cell_at(st, 0n, cell))
  se.mk.exec(x, meta, extra, nregs, self_k, ar, nr, dst, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd,
    [], Mc.M.c(U32.or(Mc.T.rfl(), Mc.F.data())), Mc.M.c(0), Mc.M.c(0), 529, 0, 0, Bk.Term.Rfl{}, Bk.Term.Rfl{},
    hmk, hroom, hne, hz, {==}, se.steps0.refl(Hp.Cx.ds(x), Bk.Term.Rfl{}, bd, tb), hh, {==}, {==}, {==}, {==}, {==},
    mp, rm, hic, hdst,
    K.bool.and_i(Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), A, cell), A), R.Node.ok(x, R.Make.st(st, 0n, cell), A, [], Bk.Term.Rfl{}),
      hcnt, hnd))

def se.op.rfl(x, meta, extra, nregs, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpre, hdst, tb, hmem, hmk, hroom, mp, rm, hic):
  match ctx:
    case Cg.Cg.Ctx{+k0, +k1, +k2, +ar, +qm, +k5, +k6, +k7, +k8, +k9, +k10}:
      se.pre.k(x, meta, nregs, k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs,
        hpre, hdst,
        SS.Exec(x, bd, R.Funcs(extra), Mc.M.make(dst, Mc.M.c(U32.or(Mc.T.rfl(), Mc.F.data())), Mc.M.c(0), Mc.M.c(0)), st,
          st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
            st, os, p_args, rs_caller, sp, fs, Bk.Term.Rfl{}, bd, st2)),
        +hz => +hh => +hne => se.op.rfl.go(x, meta, extra, nregs, k0, ar, nr, dst, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd,
          tb, hmk, hroom, hz, hh, hne, mp, rm, hic,
          se.rfl.dst_lt(x, meta, nregs, k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hpre, hdst)))

# =============================================================================
# Section 6: dec-all (own items, then params) and se.op.check_q2
# =============================================================================

def se.RegsLt(rs: List<&2, Nat>, +n: Nat) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{+r, rest}:
      Nat.is_lt(r, n) && se.RegsLt(rest, n)

def se.da.lt_of_range(rs: List<&2, Nat>, +lo: Nat, +hi: Nat, +n: Nat,
  +h: {SS.RegsInRange(rs, lo, hi) == True{} : Bool},
  +hle: {Nat.is_le(hi, n) == True{} : Bool}) -> {se.RegsLt(rs, n) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +h1 = K.bool.and_l(Nat.is_le(lo, r) && Nat.is_lt(r, hi), SS.RegsInRange(rest, lo, hi), h)
      +h2 = K.bool.and_r(Nat.is_le(lo, r) && Nat.is_lt(r, hi), SS.RegsInRange(rest, lo, hi), h)
      +hlt = K.bool.and_r(Nat.is_le(lo, r), Nat.is_lt(r, hi), h1)
      K.bool.and_i(Nat.is_lt(r, n), se.RegsLt(rest, n), se.nat_lt_via(r, hi, n, hlt, hle),
        se.da.lt_of_range(rest, lo, hi, n, h2, hle))

def se.da.reg(+st: Cr.Cir.State, +st0: Cr.Cir.State, +r: Nat,
  +hreg: {Lg.St.regs(st) == Lg.St.regs(st0) : List<&2, U32>},
  +hlt: {Nat.is_lt(r, Lg.St.nregs(st0)) == True{} : Bool}) ->
  {Lg.Reg(st, r) == Some{Lg.St.reg(st0, r)} : Maybe<&2, U32>}:
  +en : {Lg.St.nregs(st) == Lg.St.nregs(st0) : Nat} =
    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), Lg.St.regs(st), Lg.St.regs(st0), hreg)
  +hlt_st : {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(st), Lg.St.nregs(st0), en) : {Nat.is_lt(r, _) == True{} : Bool}
    hlt
  Equal.trans(Maybe<&2, U32>, Lg.Reg(st, r), Some{Lg.St.reg(st, r)}, Some{Lg.St.reg(st0, r)},
    Lg.reg.some(st, r, hlt_st),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Lg.St.reg(st, r), Lg.St.reg(st0, r), se.rv.reg_of_regs(st, st0, r, hreg)))

def se.da.step(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st0: Cr.Cir.State, +st: Cr.Cir.State, +s1: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  hacc: se.DecAcc(x, meta, st0, st, L, bd),
  +hreg: {Lg.St.regs(st) == Lg.St.regs(st0) : List<&2, U32>},
  q1: se.DecPost(x, meta, nregs, st, L, rs, sp, fs, s1),
  -R: Type,
  k: @+L2:List<&2, U32> -> @+hcg:{SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) == True{} : Bool} ->
    @hacc2:se.DecAcc(x, meta, st0, s1, L2, bd) -> @+hreg2:{Lg.St.regs(s1) == Lg.St.regs(st0) : List<&2, U32>} -> R) -> R:
  (+L2, (+hdb, +hregs1)) = q1
  +hcg = se.decb.cgh(x, meta, nregs, st, s1, L, L2, rs, sp, fs, hdb)
  hacc2 = se.dec_acc.step(x, meta, nregs, st0, st, s1, L, L2, rs, sp, fs, bd, hacc, hdb)
  +hreg2 = Equal.trans(List<&2, U32>, Lg.St.regs(s1), Lg.St.regs(st), Lg.St.regs(st0), hregs1, hreg)
  k(L2, hcg, hacc2, hreg2)

def se.da.own(+os: List<&2, SS.OwnItem>, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +st0: Cr.Cir.State, +st: Cr.Cir.State, +L: List<&2, U32>, +tail: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hh: {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, SS.OwnItems.rts(st0, os), tail), sp, fs, []) == True{} : Bool},
  hacc: se.DecAcc(x, meta, st0, st, L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(st0)),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(st0)) == True{} : Bool},
  +hreg: {Lg.St.regs(st) == Lg.St.regs(st0) : List<&2, U32>},
  +hin: {se.RegsLt(SS.OwnItems.regs(os), Lg.St.nregs(st0)) == True{} : Bool},
  hdecs: DecSSs(List.length(&2, SS.OwnItem, os), extra),
  +nxt: Cr.Cir.Stmt, -Q: Cr.Cir.State -> Type,
  k: @+s:Cr.Cir.State -> @+L2:List<&2, U32> ->
    @+hcg:{SS.CgH(x, meta, nregs, s, L2, tail, sp, fs, []) == True{} : Bool} ->
    @hacc2:se.DecAcc(x, meta, st0, s, L2, bd) ->
    @+hreg2:{Lg.St.regs(s) == Lg.St.regs(st0) : List<&2, U32>} ->
    SS.Exec(x, bd, R.Funcs(extra), nxt, s, Q)) ->
  SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_list(SS.OwnItems.regs(os)), st,
    s1 => SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q)):
  match os:
    case Nil{}:
      se.exec.nop(x, bd, R.Funcs(extra), st, s1 => SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q),
        k(st, L, hh, hacc, hreg))
    case Con{SS.OwnItem{+rr, +tt}, +more}:
      (+hsa0, +hmem0) = hacc
      (hdec1, hdecr) = hdecs
      +hlt = K.bool.and_l(Nat.is_lt(rr, Lg.St.nregs(st0)), se.RegsLt(SS.OwnItems.regs(more), Lg.St.nregs(st0)), hin)
      +hin2 = K.bool.and_r(Nat.is_lt(rr, Lg.St.nregs(st0)), se.RegsLt(SS.OwnItems.regs(more), Lg.St.nregs(st0)), hin)
      +hr = se.da.reg(st, st0, rr, hreg, hlt)
      +rs_pass : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.OwnItems.rts(st0, more), tail)
      Q2 : Cr.Cir.State -> Type =
        s1 => SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_list(SS.OwnItems.regs(more)), s1,
          s2 => SS.Exec(x, bd, R.Funcs(extra), nxt, s2, Q))
      decEx = se.dec.exec(x, meta, extra, nregs, st, L, rs_pass, sp, fs, rr, Lg.St.reg(st0, rr), 0n, tt, bd, hh, hr, mp, se.g.rm(x, meta, st0, st, rm0, hsa0), se.g.ic(x, meta, st0, st, rm0, hic0, hsa0), hdec1, Q2,
        +s1 => q1 =>
          se.da.step(x, meta, nregs, st0, st, s1, L, rs_pass, sp, fs, bd, (hsa0, hmem0), hreg, q1, Q2(s1),
            +L2 => +hcg => hacc2 => +hreg2 =>
          se.da.own(more, x, meta, extra, nregs, st0, s1, L2, tail, sp, fs, bd, hcg, hacc2, mp, rm0, hic0, hreg2, hin2, hdecr, nxt, Q, k)))
      se.exec.seq(x, bd, R.Funcs(extra), Mc.M.dec(rr), Cg.Cg.dec_list(SS.OwnItems.regs(more)), st,
        s2 => SS.Exec(x, bd, R.Funcs(extra), nxt, s2, Q), decEx)

def se.da.params(+n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +st0: Cr.Cir.State, +st: Cr.Cir.State, +L: List<&2, U32>,
  +pre: List<&2, El.Arg>, +hlen_n: {n == List.length(&2, El.Arg, pre) : Nat},
  +tail: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hh: {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, SS.ParamRts.go(st0, pre, 0n), tail), sp, fs, []) == True{} : Bool},
  hacc: se.DecAcc(x, meta, st0, st, L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(st0)),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(st0)) == True{} : Bool},
  +hreg: {Lg.St.regs(st) == Lg.St.regs(st0) : List<&2, U32>},
  +hlen_st: {Nat.is_le(List.length(&2, El.Arg, pre), Lg.St.nregs(st0)) == True{} : Bool},
  hdec: DecSSs(List.length(&2, El.Arg, pre), extra),
  +nxt: Cr.Cir.Stmt, -Q: Cr.Cir.State -> Type,
  k: @+s:Cr.Cir.State -> @+L2:List<&2, U32> ->
    @+hcg:{SS.CgH(x, meta, nregs, s, L2, tail, sp, fs, []) == True{} : Bool} ->
    @hacc2:se.DecAcc(x, meta, st0, s, L2, bd) ->
    @+hreg2:{Lg.St.regs(s) == Lg.St.regs(st0) : List<&2, U32>} ->
    SS.Exec(x, bd, R.Funcs(extra), nxt, s, Q)) ->
  SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_params(List.length(&2, El.Arg, pre)), st,
    s1 => SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q)):
  match n:
    case 0n:
      match pre:
        case Nil{}:
          se.exec.nop(x, bd, R.Funcs(extra), st, s1 => SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q),
            k(st, L, hh, hacc, hreg))
        case Con{El.Arg{+qa, +ta}, +rs}:
          Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_params(List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rs})), st,
            s1 => SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q)),
            se.nat_succ_ne_zero(List.length(&2, El.Arg, rs),
              Equal.sym(Nat, 0n, 1n+List.length(&2, El.Arg, rs), hlen_n)))
    case 1n+p:
      match pre:
        case Nil{}:
          Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_params(List.length(&2, El.Arg, Nil{})), st,
            s1 => SS.Exec(x, bd, R.Funcs(extra), nxt, s1, Q)), se.nat_succ_ne_zero(p, hlen_n))
        case Con{El.Arg{+qa, +ta}, +rs}:
          (+hsa0, +hmem0) = hacc
          (hdec1, hdecr) = hdec
          +pre2 = se.snoc.pre(El.Arg{qa, ta}, rs, se.snoc.go(Con{El.Arg{qa, ta}, rs}))
          +last = se.snoc.last(El.Arg{qa, ta}, rs, se.snoc.go(Con{El.Arg{qa, ta}, rs}))
          +eq_args = se.snoc.eq(El.Arg{qa, ta}, rs, se.snoc.go(Con{El.Arg{qa, ta}, rs}))
          +eargs : {List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rs}) == 1n+List.length(&2, El.Arg, pre2) : Nat} =
            Equal.trans(Nat,
              List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rs}),
              List.length(&2, El.Arg, List.append(&2, El.Arg, pre2, [last])),
              1n+List.length(&2, El.Arg, pre2),
              Equal.cong(List<&2, El.Arg>, Nat, z => List.length(&2, El.Arg, z),
                Con{El.Arg{qa, ta}, rs}, List.append(&2, El.Arg, pre2, [last]), eq_args),
              se.len.snoc(pre2, last))
          +en_eq : {1n+p == 1n+List.length(&2, El.Arg, pre2) : Nat} =
            Equal.trans(Nat, 1n+p, List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rs}),
              1n+List.length(&2, El.Arg, pre2), hlen_n, eargs)
          +hp_eq : {p == List.length(&2, El.Arg, pre2) : Nat} =
            se.nat_succ_inj(p, List.length(&2, El.Arg, pre2), en_eq)
          +h_rest_pre : {List.length(&2, El.Arg, rs) == List.length(&2, El.Arg, pre2) : Nat} =
            se.nat_succ_inj(List.length(&2, El.Arg, rs), List.length(&2, El.Arg, pre2), eargs)
          hdecr_pre : DecSSs(List.length(&2, El.Arg, pre2), extra) =
            se.decss.cast(extra, List.length(&2, El.Arg, rs), List.length(&2, El.Arg, pre2), h_rest_pre, hdecr)
          +lastRt : Hp.Rt = Hp.Rt{Lg.St.reg(st0, List.length(&2, El.Arg, pre2)), 0n, se.arg.term(last)}
          +e_pr_args : {SS.ParamRts.go(st0, Con{El.Arg{qa, ta}, rs}, 0n) ==
                        SS.ParamRts.go(st0, List.append(&2, El.Arg, pre2, [last]), 0n) : List<&2, Hp.Rt>} =
            Equal.cong(List<&2, El.Arg>, List<&2, Hp.Rt>, z => SS.ParamRts.go(st0, z, 0n),
              Con{El.Arg{qa, ta}, rs}, List.append(&2, El.Arg, pre2, [last]), eq_args)
          +e_pr : {SS.ParamRts.go(st0, Con{El.Arg{qa, ta}, rs}, 0n) ==
                   List.append(&2, Hp.Rt, SS.ParamRts.go(st0, pre2, 0n), [lastRt]) : List<&2, Hp.Rt>} =
            Equal.trans(List<&2, Hp.Rt>, SS.ParamRts.go(st0, Con{El.Arg{qa, ta}, rs}, 0n),
              SS.ParamRts.go(st0, List.append(&2, El.Arg, pre2, [last]), 0n),
              List.append(&2, Hp.Rt, SS.ParamRts.go(st0, pre2, 0n), [lastRt]),
              e_pr_args, se.prts.append_last(last, pre2, st0, 0n))
          +e_tail1 : {List.append(&2, Hp.Rt, SS.ParamRts.go(st0, Con{El.Arg{qa, ta}, rs}, 0n), tail) ==
                      List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, SS.ParamRts.go(st0, pre2, 0n), [lastRt]), tail) : List<&2, Hp.Rt>} =
            se.append_cong(Hp.Rt, SS.ParamRts.go(st0, Con{El.Arg{qa, ta}, rs}, 0n),
              List.append(&2, Hp.Rt, SS.ParamRts.go(st0, pre2, 0n), [lastRt]), tail, tail, e_pr, {==})
          +e_assoc = se.list_app_assoc(Hp.Rt, SS.ParamRts.go(st0, pre2, 0n), [lastRt], tail)
          +e_roots : {List.append(&2, Hp.Rt, SS.ParamRts.go(st0, Con{El.Arg{qa, ta}, rs}, 0n), tail) ==
                      List.append(&2, Hp.Rt, SS.ParamRts.go(st0, pre2, 0n), Con{lastRt, tail}) : List<&2, Hp.Rt>} =
            Equal.trans(List<&2, Hp.Rt>,
              List.append(&2, Hp.Rt, SS.ParamRts.go(st0, Con{El.Arg{qa, ta}, rs}, 0n), tail),
              List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, SS.ParamRts.go(st0, pre2, 0n), [lastRt]), tail),
              List.append(&2, Hp.Rt, SS.ParamRts.go(st0, pre2, 0n), Con{lastRt, tail}),
              e_tail1, e_assoc)
          +hh_pull = se.cgh.roots_eq(x, meta, nregs, st, L,
            List.append(&2, Hp.Rt, SS.ParamRts.go(st0, Con{El.Arg{qa, ta}, rs}, 0n), tail),
            List.append(&2, Hp.Rt, SS.ParamRts.go(st0, pre2, 0n), Con{lastRt, tail}), sp, fs, hh, e_roots)
          +hpull = se.cgh_pull_mid(x, meta, nregs, st, L, SS.ParamRts.go(st0, pre2, 0n), [], lastRt, tail, sp, fs, [], hh_pull)
          +rs_pass : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.ParamRts.go(st0, pre2, 0n), tail)
          +hle_succ : {Nat.is_le(1n+List.length(&2, El.Arg, pre2), Lg.St.nregs(st0)) == True{} : Bool} =
            %eargs : {Nat.is_le(_, Lg.St.nregs(st0)) == True{} : Bool}
            hlen_st
          +hpre_lt : {Nat.is_lt(List.length(&2, El.Arg, pre2), Lg.St.nregs(st0)) == True{} : Bool} =
            se.nat_lt_of_succ_le(List.length(&2, El.Arg, pre2), Lg.St.nregs(st0), hle_succ)
          +hpre_le = se.nat_le_of_lt(List.length(&2, El.Arg, pre2), Lg.St.nregs(st0), hpre_lt)
          +hr = se.da.reg(st, st0, List.length(&2, El.Arg, pre2), hreg, hpre_lt)
          Q2 : Cr.Cir.State -> Type =
            s1 => SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_params(List.length(&2, El.Arg, pre2)), s1,
              s2 => SS.Exec(x, bd, R.Funcs(extra), nxt, s2, Q))
          decEx = se.dec.exec(x, meta, extra, nregs, st, L, rs_pass, sp, fs,
            List.length(&2, El.Arg, pre2), Lg.St.reg(st0, List.length(&2, El.Arg, pre2)), 0n, se.arg.term(last), bd,
            hpull, hr, mp, se.g.rm(x, meta, st0, st, rm0, hsa0), se.g.ic(x, meta, st0, st, rm0, hic0, hsa0), hdec1, Q2,
            +s1 => q1 =>
              se.da.step(x, meta, nregs, st0, st, s1, L, rs_pass, sp, fs, bd, (hsa0, hmem0), hreg, q1, Q2(s1),
                +L2 => +hcg => hacc2 => +hreg2 =>
              se.da.params(p, x, meta, extra, nregs, st0, s1, L2, pre2, hp_eq, tail, sp, fs, bd, hcg, hacc2, mp, rm0, hic0, hreg2,
                hpre_le, hdecr_pre, nxt, Q, k)))
          seqEx = se.exec.seq(x, bd, R.Funcs(extra), Mc.M.dec(List.length(&2, El.Arg, pre2)),
            Cg.Cg.dec_params(List.length(&2, El.Arg, pre2)), st,
            s2 => SS.Exec(x, bd, R.Funcs(extra), nxt, s2, Q), decEx)
          %Equal.sym(Nat, List.length(&2, El.Arg, Con{El.Arg{qa, ta}, rs}), 1n+List.length(&2, El.Arg, pre2), eargs) :
            SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.dec_params(_), st, s2 => SS.Exec(x, bd, R.Funcs(extra), nxt, s2, Q))
          seqEx

def se.cq.mb_some(m: Maybe<&2, Bk.Term>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def se.cq.is_some(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +h: {Hp.V.is(r, t) == True{} : Bool}) ->
  {r == Some{t} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+u}:
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, w => Some{w}, u, t, C.term.is_eq_ok(u, t, h))
    case None{}:
      K.bool.ff({None{} == Some{t} : Maybe<&2, Bk.Term>}, h)

def se.cq.none_ne(+t: Bk.Term, +h: {None{} == Some{t} : Maybe<&2, Bk.Term>}) -> Empty:
  K.bool.ff(Empty, Equal.cong(Maybe<&2, Bk.Term>, Bool, z => se.cq.mb_some(z), None{}, Some{t}, h))

def se.cq.tm_chk(g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {SS.V.tm(g, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}:
  match g:
    case 0n:
      Empty.absurd({SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}, se.cq.none_ne(t, e))
    case 1n+g1:
      match g1:
        case 0n:
          Img.si.vkeep_cg.inv(U32.is_zero(c),
            Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e2 => None{}, e3 => None{}, tg => d1 => d2 => k => None{}),
            x, meta, m, c, d, t, e, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool},
            +hz => +hr => +hc => hc)
        case 1n+(+f2):
          Img.si.vkeep_cg.inv(U32.is_zero(c),
            Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e2 => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e2),
              e3 => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(3n, m, c), e3),
              tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
                SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)),
            x, meta, m, c, d, t, e, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool},
            +hz => +hr => +hc => hc)

def se.cq.beq_ok(a: Bool, b: Bool, +h: {Hp.V.beq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.bool.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)

def se.cq.data_of_chk(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hc0: {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}) ->
  {Hp.Fl(m, c, Mc.F.data()) == El.Term.is_data(t) : Bool}:
  +p1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +p2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +p3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +p4 = Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())
  +p5 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +p6 = SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +p7 = Hp.V.fv.ok(m, c)
  +p8 = Hp.V.st.ok(m, c)
  +c7 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, hc0)
  +c6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, c7)
  +c5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, c6)
  +c4 = K.bool.and_l(p1 && p2 && p3 && p4, p5, c5)
  +c3 = K.bool.and_l(p1 && p2 && p3, p4, c4)
  +c2 = K.bool.and_l(p1 && p2, p3, c3)
  +h2 = K.bool.and_r(p1, p2, c2)
  se.cq.beq_ok(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t), h2)

def se.cq.data_of_held(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {SS.V.held.at(x, meta, st, c, d, t) == True{} : Bool}) ->
  {Hp.Fl(Lg.St.cells(st), c, Mc.F.data()) == El.Term.is_data(t) : Bool}:
  +h1 = K.bool.and_l(Hp.V.is(SS.V.at(x, meta, st, c, d), t),
    Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d), h)
  +e = se.cq.is_some(SS.V.at(x, meta, st, c, d), t, h1)
  se.cq.data_of_chk(x, meta, Lg.St.cells(st), c, d, t,
    se.cq.tm_chk(U32.to_nat(Lg.St.next(st)), x, meta, Lg.St.cells(st), c, d, t, e))

def se.cq.eval_flag(+st: Cr.Cir.State, +rv: Nat, +c: U32,
  +hr: {Lg.Reg(st, rv) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.not(Mc.M.flag(Mc.M.g(rv), Mc.F.data())), st) ==
    Some{Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(Lg.St.cells(st), c, Mc.F.data()))))} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      %Equal.sym(Maybe<&2, U32>, Lg.Reg(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, rv), Some{c}, hr) :
        {Cr.Cir.eval.eqz(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Cr.Cir.eval.op(Cr.Cir.Op.and{},
          Cr.Cir.eval.field(0n, _, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}),
          Some{Mc.F.data()}), Some{0})) ==
          Some{Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(cells, c, Mc.F.data()))))} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(c, image, first, next), True{}, hi) :
        {Cr.Cir.eval.eqz(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Cr.Cir.eval.op(Cr.Cir.Op.and{},
          Cr.Cir.eval.field.if(_, 0n, cells, c), Some{Mc.F.data()}), Some{0})) ==
          Some{Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(cells, c, Mc.F.data()))))} : Maybe<&2, U32>}
      {==}

def se.cq.Post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +rv: Nat, +vv: Bk.Term,
  +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +st2: Cr.Cir.State) -> Type:
  {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
  Or({U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(vv) &&
       SS.CgH(x, meta, nregs, st2, L,
         Con{Hp.Rt{Lg.St.reg(st2, rv), 0n, vv},
           List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
         sp, fs, []) &&
       SS.FrameBelow(st, st2, nr, []) && SS.MemOk(x, st, st2, L, bd) &&
       SS.Kept(st, st2, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
     &L2:List<&2, U32> ->
       {U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
         Bool.not(El.Term.is_data(vv)) &&
         SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []) &&
         SS.MemOk(x, st, st2, L2, bd) == True{} : Bool})

def se.cq.sets(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ar: Nat, +nr: Nat,
  +rv: Nat, +vv: Bk.Term, +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +s3: Cr.Cir.State, +L3: List<&2, U32>,
  +hcg3: {SS.CgH(x, meta, nregs, s3, L3, rs_caller, sp, fs, []) == True{} : Bool},
  hacc3: se.DecAcc(x, meta, st, s3, L3, bd),
  +hreg3: {Lg.St.regs(s3) == Lg.St.regs(st) : List<&2, U32>},
  +har_st: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st)) == True{} : Bool},
  +hd: {El.Term.is_data(vv) == False{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s3,
    st2 => se.cq.Post(x, meta, nregs, ar, nr, rv, vv, st, L, os, p_args, rs_caller, sp, fs, bd, st2)):
  (+hsa, +hm) = hacc3
  +hsf = K.bool.and_l(SS.SameFixed(st, s3), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s3)), hsa)
  +hag = K.bool.and_r(SS.SameFixed(st, s3), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s3)), hsa)
  +en3 : {Lg.St.nregs(s3) == Lg.St.nregs(st) : Nat} =
    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), Lg.St.regs(s3), Lg.St.regs(st), hreg3)
  +hst_lt0 : {Nat.is_lt(Cg.Cg.r.st(ar), Lg.St.nregs(st)) == True{} : Bool} =
    se.nat_lt_via(ar, Cg.Cg.r.first(ar), Lg.St.nregs(st), se.nat_lt_add7(ar), har_st)
  +hct_lt0 : {Nat.is_lt(Cg.Cg.r.cont(ar), Lg.St.nregs(st)) == True{} : Bool} =
    se.nat_lt_via(Cg.Cg.r.cont(ar), Cg.Cg.r.first(ar), Lg.St.nregs(st), se.nat_lt_cont(ar), har_st)
  +hst_lt : {Nat.is_lt(Cg.Cg.r.st(ar), Lg.St.nregs(s3)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s3), Lg.St.nregs(st), en3) : {Nat.is_lt(Cg.Cg.r.st(ar), _) == True{} : Bool}
    hst_lt0
  +hct_lt3 : {Nat.is_lt(Cg.Cg.r.cont(ar), Lg.St.nregs(s3)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s3), Lg.St.nregs(st), en3) : {Nat.is_lt(Cg.Cg.r.cont(ar), _) == True{} : Bool}
    hct_lt0
  +s4 : Cr.Cir.State = Lg.St.set(s3, Cg.Cg.r.st(ar), 3)
  +en4 : {Lg.St.nregs(s4) == Lg.St.nregs(s3) : Nat} = se.rv.st_set_nregs(s3, Cg.Cg.r.st(ar), 3)
  +hct_lt4 : {Nat.is_lt(Cg.Cg.r.cont(ar), Lg.St.nregs(s4)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s4), Lg.St.nregs(s3), en4) : {Nat.is_lt(Cg.Cg.r.cont(ar), _) == True{} : Bool}
    hct_lt3
  +s5 : Cr.Cir.State = Lg.St.set(s4, Cg.Cg.r.cont(ar), 0)
  +hlt_a2 : {Nat.is_lt(ar, 2n+ar) == True{} : Bool} = se.nat_lt_of_succ_le(ar, 2n+ar, se.nat_le_add_l(1n, 1n+ar))
  +hne : {Nat.is_eq(Cg.Cg.r.cont(ar), Cg.Cg.r.st(ar)) == False{} : Bool} = se.nat_ne_gt(2n+ar, ar, hlt_a2)
  +e_st5 : {Lg.St.reg(s5, Cg.Cg.r.st(ar)) == 3 : U32} =
    Equal.trans(U32, Lg.St.reg(s5, Cg.Cg.r.st(ar)), Lg.St.reg(s4, Cg.Cg.r.st(ar)), 3,
      se.tr.st_set_reg_miss(s4, Cg.Cg.r.cont(ar), Cg.Cg.r.st(ar), 0, hne),
      se.tr.st_set_reg_hit(s3, Cg.Cg.r.st(ar), 3, hst_lt))
  +e_ct5 : {Lg.St.reg(s5, Cg.Cg.r.cont(ar)) == 0 : U32} = se.tr.st_set_reg_hit(s4, Cg.Cg.r.cont(ar), 0, hct_lt4)
  +g1 : {U32.is_eq(Lg.St.reg(s5, Cg.Cg.r.st(ar)), 3) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(s5, Cg.Cg.r.st(ar)), 3, e_st5) : {U32.is_eq(_, 3) == True{} : Bool}
    {==}
  +g2 : {U32.is_zero(Lg.St.reg(s5, Cg.Cg.r.cont(ar))) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(s5, Cg.Cg.r.cont(ar)), 0, e_ct5) : {U32.is_zero(_) == True{} : Bool}
    {==}
  +g3 : {Bool.not(El.Term.is_data(vv)) == True{} : Bool} =
    %Equal.sym(Bool, El.Term.is_data(vv), False{}, hd) : {Bool.not(_) == True{} : Bool}
    {==}
  +g4 : {SS.CgH(x, meta, nregs, s5, L3, rs_caller, sp, fs, []) == True{} : Bool} =
    se.tr.cgh_set(x, meta, nregs, s4, Cg.Cg.r.cont(ar), 0, L3, rs_caller, sp, fs, [],
      se.tr.cgh_set(x, meta, nregs, s3, Cg.Cg.r.st(ar), 3, L3, rs_caller, sp, fs, [], hcg3))
  +g5 : {SS.MemOk(x, st, s5, L3, bd) == True{} : Bool} =
    se.tr.memok_set_r(x, st, s4, Cg.Cg.r.cont(ar), 0, L3, bd, se.tr.memok_set_r(x, st, s3, Cg.Cg.r.st(ar), 3, L3, bd, hm))
  +sfa = K.bool.and_i(SS.SameFixed(st, s5), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s5)),
    se.tr.same_fixed_set_r(st, s4, Cg.Cg.r.cont(ar), 0, se.tr.same_fixed_set_r(st, s3, Cg.Cg.r.st(ar), 3, hsf)),
    se.tr.img_agree_set_r(x, Lg.St.cells(st), s4, Cg.Cg.r.cont(ar), 0,
      se.tr.img_agree_set_r(x, Lg.St.cells(st), s3, Cg.Cg.r.st(ar), 3, hag)))
  +bA = U32.is_eq(Lg.St.reg(s5, Cg.Cg.r.st(ar)), 3)
  +bB = U32.is_zero(Lg.St.reg(s5, Cg.Cg.r.cont(ar)))
  +bC = Bool.not(El.Term.is_data(vv))
  +bD = SS.CgH(x, meta, nregs, s5, L3, rs_caller, sp, fs, [])
  +bE = SS.MemOk(x, st, s5, L3, bd)
  +right = K.bool.and_i(bA && bB && bC && bD, bE,
    K.bool.and_i(bA && bB && bC, bD, K.bool.and_i(bA && bB, bC, K.bool.and_i(bA, bB, g1, g2), g3), g4), g5)
  Qp : Cr.Cir.State -> Type = st2 => se.cq.Post(x, meta, nregs, ar, nr, rv, vv, st, L, os, p_args, rs_caller, sp, fs, bd, st2)
  q5 : Qp(s5) = (sfa, Inr{(L3, right)})
  exNop = se.exec.nop(x, bd, R.Funcs(extra), s5, Qp, q5)
  exCt = se.exec.set(x, bd, R.Funcs(extra), Cg.Cg.r.cont(ar), Mc.M.c(0), s4, 0,
    s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s, Qp), {==}, hct_lt4, exNop)
  exCtS = se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0)), Mc.M.do([]), s4, Qp, exCt)
  exSt = se.exec.set(x, bd, R.Funcs(extra), Cg.Cg.r.st(ar), Mc.M.c(3), s3, 3,
    s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s, Qp), {==}, hst_lt, exCtS)
  se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)),
    Mc.M.do([Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s3, Qp, exSt)

def se.cq.go(b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ar: Nat, +nr: Nat,
  +rv: Nat, +vv: Bk.Term, +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +he: {Cr.Cir.eval.in(True{}, Mc.M.not(Mc.M.flag(Mc.M.g(rv), Mc.F.data())), st) ==
    Some{Bool.to_u32(U32.is_zero(Bool.to_u32(b)))} : Maybe<&2, U32>},
  +hd: {El.Term.is_data(vv) == b : Bool},
  +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, rv), 0n, vv},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +har_st: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st)) == True{} : Bool},
  +hpl: {List.length(&2, El.Arg, p_args) == ar : Nat},
  +hin_os: {se.RegsLt(SS.OwnItems.regs(os), Lg.St.nregs(st)) == True{} : Bool},
  +hrv_st: {Nat.is_lt(rv, Lg.St.nregs(st)) == True{} : Bool},
  hdo: DecSSs(1n+List.length(&2, SS.OwnItem, os), extra),
  hdp: DecSSs(ar, extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(rv), Mc.F.data())), Cg.Cg.stuck(ar, Con{rv, SS.OwnItems.regs(os)})), st,
    st2 => se.cq.Post(x, meta, nregs, ar, nr, rv, vv, st, L, os, p_args, rs_caller, sp, fs, bd, st2)):
  match b:
    case True{}:
      Qp : Cr.Cir.State -> Type = st2 => se.cq.Post(x, meta, nregs, ar, nr, rv, vv, st, L, os, p_args, rs_caller, sp, fs, bd, st2)
      +cond : Cr.Cir.Expr = Mc.M.not(Mc.M.flag(Mc.M.g(rv), Mc.F.data()))
      +body : Cr.Cir.Stmt = Cg.Cg.stuck(ar, Con{rv, SS.OwnItems.regs(os)})
      +hsa = K.bool.and_i(SS.SameFixed(st, st), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)),
        se.same_fixed.refl(st), se.op.img_agree_refl(x, Lg.St.cells(st)))
      +bA = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
      +bB = El.Term.is_data(vv)
      +bC = SS.CgH(x, meta, nregs, st, L,
        Con{Hp.Rt{Lg.St.reg(st, rv), 0n, vv},
          List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
        sp, fs, [])
      +bD = SS.FrameBelow(st, st, nr, [])
      +bE = SS.MemOk(x, st, st, L, bd)
      +RRk : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
      +left = K.bool.and_i(bA && bB && bC && bD && bE, SS.Kept(st, st, RRk),
        K.bool.and_i(bA && bB && bC && bD, bE,
          K.bool.and_i(bA && bB && bC, bD, K.bool.and_i(bA && bB, bC, K.bool.and_i(bA, bB, h0, hd), hh),
            se.frame_below.refl(st, nr, [])), hmem), se.kept.refl(st, RRk))
      q0 : Qp(st) = (hsa, Inl{left})
      se.exec.when(x, bd, R.Funcs(extra), cond, body, st, Bool.to_u32(U32.is_zero(Bool.to_u32(True{}))), Qp, he, q0)
    case False{}:
      Qp : Cr.Cir.State -> Type = st2 => se.cq.Post(x, meta, nregs, ar, nr, rv, vv, st, L, os, p_args, rs_caller, sp, fs, bd, st2)
      +cond : Cr.Cir.Expr = Mc.M.not(Mc.M.flag(Mc.M.g(rv), Mc.F.data()))
      +body : Cr.Cir.Stmt = Cg.Cg.stuck(ar, Con{rv, SS.OwnItems.regs(os)})
      +hsa = K.bool.and_i(SS.SameFixed(st, st), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)),
        se.same_fixed.refl(st), se.op.img_agree_refl(x, Lg.St.cells(st)))
      +tail : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)
      +os2 : List<&2, SS.OwnItem> = Con{SS.OwnItem{rv, vv}, os}
      +hin2 = K.bool.and_i(Nat.is_lt(rv, Lg.St.nregs(st)), se.RegsLt(SS.OwnItems.regs(os), Lg.St.nregs(st)), hrv_st, hin_os)
      hacc0 : se.DecAcc(x, meta, st, st, L, bd) = (hsa, hmem)
      +rest2 : Cr.Cir.Stmt = Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])
      +rest1 : Cr.Cir.Stmt = Mc.M.do([Cg.Cg.dec_params(ar), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])
      +hst_lt0 : {Nat.is_lt(ar, Lg.St.nregs(st)) == True{} : Bool} =
        se.nat_lt_via(ar, Cg.Cg.r.first(ar), Lg.St.nregs(st), se.nat_lt_add7(ar), har_st)
      +hlen_le : {Nat.is_le(List.length(&2, El.Arg, p_args), Lg.St.nregs(st)) == True{} : Bool} =
        %Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, hpl) : {Nat.is_le(_, Lg.St.nregs(st)) == True{} : Bool}
        se.nat_le_of_lt(ar, Lg.St.nregs(st), hst_lt0)
      hdp2 : DecSSs(List.length(&2, El.Arg, p_args), extra) =
        se.decss.cast(extra, ar, List.length(&2, El.Arg, p_args), Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, hpl), hdp)
      ownEx = se.da.own(os2, x, meta, extra, nregs, st, st, L, tail, sp, fs, bd, hh, hacc0, mp, rm, hic, {==}, hin2, hdo, rest1, Qp,
        +s => +L2 => +hcg => hacc2 => +hreg2 =>
          paramsEx = se.da.params(List.length(&2, El.Arg, p_args), x, meta, extra, nregs, st, s, L2, p_args, {==},
            rs_caller, sp, fs, bd, hcg, hacc2, mp, rm, hic, hreg2, hlen_le, hdp2, rest2, Qp,
            +s3 => +L3 => +hcg3 => hacc3 => +hreg3 =>
              se.cq.sets(x, meta, extra, nregs, ar, nr, rv, vv, st, L, os, p_args, rs_caller, sp, fs, bd,
                s3, L3, hcg3, hacc3, hreg3, har_st, hd))
          castEx = se.exec.decparams_cast(x, bd, extra, s, List.length(&2, El.Arg, p_args), ar, hpl,
            s1 => SS.Exec(x, bd, R.Funcs(extra), rest2, s1, Qp), paramsEx)
          se.exec.seq(x, bd, R.Funcs(extra), Cg.Cg.dec_params(ar), rest2, s, Qp, castEx))
      bodyEx = se.exec.seq(x, bd, R.Funcs(extra), Cg.Cg.dec_list(Con{rv, SS.OwnItems.regs(os)}), rest1, st, Qp, ownEx)
      se.exec.when(x, bd, R.Funcs(extra), cond, body, st, Bool.to_u32(U32.is_zero(Bool.to_u32(False{}))), Qp, he, bodyEx)

def se.op.check_q2(x, meta, extra, nregs, ar, nr, rv, vv, st, L, os, p_args, rs_caller, sp, fs, bd, hrv, h0, hh, hmem,
  har, hpar_len, hos, hdo, hdp, mp, rm, hic):
  +c = Lg.St.reg(st, rv)
  +R : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +rs0 : List<&2, Hp.Rt> = Con{Hp.Rt{c, 0n, vv}, R}
  +hn = se.op.cgh_nregs(x, meta, nregs, st, L, rs0, sp, fs, hh)
  +hrv_st = se.nat_lt_via(rv, nregs, Lg.St.nregs(st), hrv, hn)
  +har_st = se.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st), har, hn)
  +hin_os = se.da.lt_of_range(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st),
    K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nregs), hos), hn)
  +hpl = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar, hpar_len)
  +room = SS.Room(x, meta, nregs, st, L)
  +cnt = Hp.Cnt(Lg.St.cells(st), L, rs0)
  +clo = Hp.Clo(x, st, L)
  +rts = SS.Rts(rs0, x, meta, st)
  +frs = SS.Frs(fs, x, meta, st, sp)
  +chs = SS.Chs([], x, meta, st)
  +cov = SS.Cov(x, st, L, rs0, sp, fs, [])
  +h1 = K.bool.and_l(room && cnt && clo && rts && frs && chs, cov, hh)
  +h2 = K.bool.and_l(room && cnt && clo && rts && frs, chs, h1)
  +h3 = K.bool.and_l(room && cnt && clo && rts, frs, h2)
  +hrts = K.bool.and_r(room && cnt && clo, rts, h3)
  +oi = Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)
  +isc = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +held = SS.V.held.at(x, meta, st, c, 0n, vv)
  +ra = K.bool.and_l(oi && isc && held, SS.Rts(R, x, meta, st), hrts)
  +hheld = K.bool.and_r(oi && isc, held, ra)
  +hisc = K.bool.and_r(oi, isc, K.bool.and_l(oi && isc, held, ra))
  +hcr = Lg.reg.some(st, rv, hrv_st)
  +hfd = se.cq.data_of_held(x, meta, st, c, 0n, vv, hheld)
  +he = se.cq.eval_flag(st, rv, c, hcr, hisc)
  se.cq.go(Hp.Fl(Lg.St.cells(st), c, Mc.F.data()), x, meta, extra, nregs, ar, nr, rv, vv, st, L, os, p_args, rs_caller, sp, fs, bd,
    he, Equal.sym(Bool, Hp.Fl(Lg.St.cells(st), c, Mc.F.data()), El.Term.is_data(vv), hfd),
    h0, hh, hmem, har_st, hpl, hin_os, hrv_st, hdo, hdp, mp, rm, hic)

# =============================================================================
# Section 7: assign_params (se.ap.*), root rotation, and se.op.self_call
# =============================================================================

def se.ap.st(rs: List<&2, Nat>, +i: Nat, +s: Cr.Cir.State) -> Cr.Cir.State:
  match rs:
    case Nil{}:
      s
    case Con{+r, rest}:
      se.ap.st(rest, 1n+i, Lg.St.set(s, i, Lg.St.reg(s, r)))

def se.ap.ok(rs: List<&2, Nat>, +i: Nat, +lo: Nat, +N: Nat) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{+r, rest}:
      Nat.is_le(lo, r) && Nat.is_lt(r, N) && Nat.is_lt(i, lo) && se.ap.ok(rest, 1n+i, lo, N)

def se.ap.nregs(rs: List<&2, Nat>, +i: Nat, +s: Cr.Cir.State) ->
  {Lg.St.nregs(se.ap.st(rs, i, s)) == Lg.St.nregs(s) : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +s1 = Lg.St.set(s, i, Lg.St.reg(s, r))
      Equal.trans(Nat, Lg.St.nregs(se.ap.st(rest, 1n+i, s1)), Lg.St.nregs(s1), Lg.St.nregs(s),
        se.ap.nregs(rest, 1n+i, s1), se.rv.st_set_nregs(s, i, Lg.St.reg(s, r)))

def se.ap.cgh(rs: List<&2, Nat>, +i: Nat, +s: Cr.Cir.State, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat,
  +L: List<&2, U32>, +roots: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SS.CgH(x, meta, nregs, s, L, roots, sp, fs, []) == True{} : Bool}) ->
  {SS.CgH(x, meta, nregs, se.ap.st(rs, i, s), L, roots, sp, fs, []) == True{} : Bool}:
  match rs:
    case Nil{}:
      h
    case Con{+r, +rest}:
      se.ap.cgh(rest, 1n+i, Lg.St.set(s, i, Lg.St.reg(s, r)), x, meta, nregs, L, roots, sp, fs,
        se.tr.cgh_set(x, meta, nregs, s, i, Lg.St.reg(s, r), L, roots, sp, fs, [], h))

def se.ap.sfa(rs: List<&2, Nat>, +i: Nat, +s: Cr.Cir.State, +x: Hp.Cx, +st0: Cr.Cir.State,
  +h: {SS.SameFixed(st0, s) && I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(s)) == True{} : Bool}) ->
  {SS.SameFixed(st0, se.ap.st(rs, i, s)) && I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(se.ap.st(rs, i, s))) == True{} : Bool}:
  match rs:
    case Nil{}:
      h
    case Con{+r, +rest}:
      +v = Lg.St.reg(s, r)
      +s1 = Lg.St.set(s, i, v)
      +h1 = K.bool.and_i(SS.SameFixed(st0, s1), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(s1)),
        se.tr.same_fixed_set_r(st0, s, i, v, K.bool.and_l(SS.SameFixed(st0, s), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(s)), h)),
        se.tr.img_agree_set_r(x, Lg.St.cells(st0), s, i, v, K.bool.and_r(SS.SameFixed(st0, s), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(s)), h)))
      se.ap.sfa(rest, 1n+i, s1, x, st0, h1)

def se.ap.mem(rs: List<&2, Nat>, +i: Nat, +s: Cr.Cir.State, +x: Hp.Cx, +st0: Cr.Cir.State, +L: List<&2, U32>, +bd: SS.Bound,
  +h: {SS.MemOk(x, st0, s, L, bd) == True{} : Bool}) ->
  {SS.MemOk(x, st0, se.ap.st(rs, i, s), L, bd) == True{} : Bool}:
  match rs:
    case Nil{}:
      h
    case Con{+r, +rest}:
      se.ap.mem(rest, 1n+i, Lg.St.set(s, i, Lg.St.reg(s, r)), x, st0, L, bd,
        se.tr.memok_set_r(x, st0, s, i, Lg.St.reg(s, r), L, bd, h))

def se.ap.lt_of_add(+i: Nat, +m: Nat, +k: Nat,
  +hle: {Nat.is_le(Nat.add(i, 1n+m), k) == True{} : Bool}) -> {Nat.is_lt(i, k) == True{} : Bool}:
  +hi_le : {Nat.is_le(i, Nat.add(i, m)) == True{} : Bool} = se.nat_le_add_r(i, m)
  +hi_b : {Nat.is_le(1n+i, 1n+Nat.add(i, m)) == True{} : Bool} =
    se.nat_le_add_both(1n, 1n, i, Nat.add(i, m), se.nat_le_refl(1n), hi_le)
  +hi_tmp : {Nat.is_lt(i, 1n+Nat.add(i, m)) == True{} : Bool} = se.nat_lt_of_succ_le(i, 1n+Nat.add(i, m), hi_b)
  +hi_tmp2 : {Nat.is_lt(i, Nat.add(i, 1n+m)) == True{} : Bool} =
    %Equal.sym(Nat, Nat.add(i, 1n+m), 1n+Nat.add(i, m), N.add_succ_r(i, m)) : {Nat.is_lt(i, _) == True{} : Bool}
    hi_tmp
  se.nat_lt_via(i, Nat.add(i, 1n+m), k, hi_tmp2, hle)

def se.ap.le_rest(+i: Nat, +m: Nat, +k: Nat,
  +hle: {Nat.is_le(Nat.add(i, 1n+m), k) == True{} : Bool}) -> {Nat.is_le(Nat.add(1n+i, m), k) == True{} : Bool}:
  %N.add_succ_r(i, m) : {Nat.is_le(_, k) == True{} : Bool}
  hle

def se.ap.reg_above(rs: List<&2, Nat>, +j0: Nat, +s: Cr.Cir.State, +k: Nat,
  +hk: {Nat.is_le(Nat.add(j0, List.length(&2, Nat, rs)), k) == True{} : Bool}) ->
  {Lg.St.reg(se.ap.st(rs, j0, s), k) == Lg.St.reg(s, k) : U32}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +v = Lg.St.reg(s, r)
      +s1 = Lg.St.set(s, j0, v)
      +hlt = se.ap.lt_of_add(j0, List.length(&2, Nat, rest), k, hk)
      +hrest = se.ap.le_rest(j0, List.length(&2, Nat, rest), k, hk)
      Equal.trans(U32, Lg.St.reg(se.ap.st(rest, 1n+j0, s1), k), Lg.St.reg(s1, k), Lg.St.reg(s, k),
        se.ap.reg_above(rest, 1n+j0, s1, k, hrest),
        se.tr.st_set_reg_miss(s, j0, k, v, se.nat_ne_of_lt(j0, k, hlt)))

def se.ap.reg_below(rs: List<&2, Nat>, +j0: Nat, +s: Cr.Cir.State, +k: Nat,
  +hk: {Nat.is_lt(k, j0) == True{} : Bool}) ->
  {Lg.St.reg(se.ap.st(rs, j0, s), k) == Lg.St.reg(s, k) : U32}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +v = Lg.St.reg(s, r)
      +s1 = Lg.St.set(s, j0, v)
      +hk1 = se.nat_lt_via(k, j0, 1n+j0, hk, se.nat_le_add_l(1n, j0))
      Equal.trans(U32, Lg.St.reg(se.ap.st(rest, 1n+j0, s1), k), Lg.St.reg(s1, k), Lg.St.reg(s, k),
        se.ap.reg_below(rest, 1n+j0, s1, k, hk1),
        se.tr.st_set_reg_miss(s, j0, k, v, se.nat_ne_gt(j0, k, hk)))

def se.ap.args_set_miss(rs: List<&2, Nat>, vargs: List<&2, El.Arg>, +s: Cr.Cir.State, +i: Nat, +v: U32,
  +lo: Nat, +j: Nat, +N: Nat,
  +hok: {se.ap.ok(rs, j, lo, N) == True{} : Bool},
  +hi: {Nat.is_lt(i, lo) == True{} : Bool}) ->
  {SS.ArgsRts(Lg.St.set(s, i, v), rs, vargs) == SS.ArgsRts(s, rs, vargs) : List<&2, Hp.Rt>}:
  match rs vargs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+r, +rest} Con{El.Arg{_, +t}, +vrest}:
      +a1 = Nat.is_le(lo, r)
      +a2 = Nat.is_lt(r, N)
      +a3 = Nat.is_lt(j, lo)
      +a4 = se.ap.ok(rest, 1n+j, lo, N)
      +q3 = K.bool.and_l(a1 && a2 && a3, a4, hok)
      +hok2 = K.bool.and_r(a1 && a2 && a3, a4, hok)
      +hlo = K.bool.and_l(a1, a2, K.bool.and_l(a1 && a2, a3, q3))
      +hir = se.nat_lt_via(i, lo, r, hi, hlo)
      +er = se.tr.st_set_reg_miss(s, i, r, v, se.nat_ne_of_lt(i, r, hir))
      +erl = se.ap.args_set_miss(rest, vrest, s, i, v, lo, 1n+j, N, hok2, hi)
      Equal.trans(List<&2, Hp.Rt>,
        Con{Hp.Rt{Lg.St.reg(Lg.St.set(s, i, v), r), 0n, t}, SS.ArgsRts(Lg.St.set(s, i, v), rest, vrest)},
        Con{Hp.Rt{Lg.St.reg(s, r), 0n, t}, SS.ArgsRts(Lg.St.set(s, i, v), rest, vrest)},
        Con{Hp.Rt{Lg.St.reg(s, r), 0n, t}, SS.ArgsRts(s, rest, vrest)},
        Equal.cong(U32, List<&2, Hp.Rt>, z => Con{Hp.Rt{z, 0n, t}, SS.ArgsRts(Lg.St.set(s, i, v), rest, vrest)},
          Lg.St.reg(Lg.St.set(s, i, v), r), Lg.St.reg(s, r), er),
        Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{Lg.St.reg(s, r), 0n, t}, z},
          SS.ArgsRts(Lg.St.set(s, i, v), rest, vrest), SS.ArgsRts(s, rest, vrest), erl))

def se.ap.args_regs_eq(rs: List<&2, Nat>, vargs: List<&2, El.Arg>, +s: Cr.Cir.State, +s2: Cr.Cir.State,
  +hreg: {Lg.St.regs(s) == Lg.St.regs(s2) : List<&2, U32>}) ->
  {SS.ArgsRts(s, rs, vargs) == SS.ArgsRts(s2, rs, vargs) : List<&2, Hp.Rt>}:
  match rs vargs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+r, +rest} Con{El.Arg{_, +t}, +vrest}:
      Equal.trans(List<&2, Hp.Rt>,
        Con{Hp.Rt{Lg.St.reg(s, r), 0n, t}, SS.ArgsRts(s, rest, vrest)},
        Con{Hp.Rt{Lg.St.reg(s2, r), 0n, t}, SS.ArgsRts(s, rest, vrest)},
        Con{Hp.Rt{Lg.St.reg(s2, r), 0n, t}, SS.ArgsRts(s2, rest, vrest)},
        Equal.cong(U32, List<&2, Hp.Rt>, z => Con{Hp.Rt{z, 0n, t}, SS.ArgsRts(s, rest, vrest)},
          Lg.St.reg(s, r), Lg.St.reg(s2, r), se.rv.reg_of_regs(s, s2, r, hreg)),
        Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{Lg.St.reg(s2, r), 0n, t}, z},
          SS.ArgsRts(s, rest, vrest), SS.ArgsRts(s2, rest, vrest), se.ap.args_regs_eq(rest, vrest, s, s2, hreg)))

def se.ap.prts(rs: List<&2, Nat>, vargs: List<&2, El.Arg>, +i: Nat, +lo: Nat, +N: Nat, +s: Cr.Cir.State,
  +hok: {se.ap.ok(rs, i, lo, N) == True{} : Bool},
  +hN: {Nat.is_le(N, Lg.St.nregs(s)) == True{} : Bool},
  +hlen: {List.length(&2, Nat, rs) == List.length(&2, El.Arg, vargs) : Nat}) ->
  {SS.ParamRts.go(se.ap.st(rs, i, s), vargs, i) == SS.ArgsRts(s, rs, vargs) : List<&2, Hp.Rt>}:
  match rs vargs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{El.Arg{+q, +t}, +vrest}:
      Empty.absurd({SS.ParamRts.go(s, Con{El.Arg{q, t}, vrest}, i) == SS.ArgsRts(s, Nil{}, Con{El.Arg{q, t}, vrest}) : List<&2, Hp.Rt>},
        se.nat_succ_ne_zero(List.length(&2, El.Arg, vrest), Equal.sym(Nat, 0n, 1n+List.length(&2, El.Arg, vrest), hlen)))
    case Con{+r, +rest} Nil{}:
      Empty.absurd({SS.ParamRts.go(se.ap.st(Con{r, rest}, i, s), Nil{}, i) == SS.ArgsRts(s, Con{r, rest}, Nil{}) : List<&2, Hp.Rt>},
        se.nat_succ_ne_zero(List.length(&2, Nat, rest), hlen))
    case Con{+r, +rest} Con{El.Arg{+q, +t}, +vrest}:
      +a1 = Nat.is_le(lo, r)
      +a2 = Nat.is_lt(r, N)
      +a3 = Nat.is_lt(i, lo)
      +a4 = se.ap.ok(rest, 1n+i, lo, N)
      +q3 = K.bool.and_l(a1 && a2 && a3, a4, hok)
      +hok2 = K.bool.and_r(a1 && a2 && a3, a4, hok)
      +hilo = K.bool.and_r(a1 && a2, a3, q3)
      +q2 = K.bool.and_l(a1 && a2, a3, q3)
      +hlo = K.bool.and_l(a1, a2, q2)
      +hrN = K.bool.and_r(a1, a2, q2)
      +hir = se.nat_lt_via(i, lo, r, hilo, hlo)
      +hiN = se.nat_lt_via(i, r, N, hir, se.nat_le_of_lt(r, N, hrN))
      +his = se.nat_lt_via(i, N, Lg.St.nregs(s), hiN, hN)
      +v = Lg.St.reg(s, r)
      +s1 = Lg.St.set(s, i, v)
      +F = se.ap.st(rest, 1n+i, s1)
      +hN1 : {Nat.is_le(N, Lg.St.nregs(s1)) == True{} : Bool} =
        %Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(s), se.rv.st_set_nregs(s, i, v)) : {Nat.is_le(N, _) == True{} : Bool}
        hN
      +hlen2 = se.nat_succ_inj(List.length(&2, Nat, rest), List.length(&2, El.Arg, vrest), hlen)
      +e1 : {Lg.St.reg(F, i) == v : U32} =
        Equal.trans(U32, Lg.St.reg(F, i), Lg.St.reg(s1, i), v,
          se.ap.reg_below(rest, 1n+i, s1, i, se.nat_lt_of_succ_le(i, 1n+i, se.nat_le_refl(1n+i))),
          se.tr.st_set_reg_hit(s, i, v, his))
      +eIH = se.ap.prts(rest, vrest, 1n+i, lo, N, s1, hok2, hN1, hlen2)
      +e3 = se.ap.args_set_miss(rest, vrest, s, i, v, lo, 1n+i, N, hok2, hilo)
      +eT : {SS.ParamRts.go(F, vrest, 1n+i) == SS.ArgsRts(s, rest, vrest) : List<&2, Hp.Rt>} =
        Equal.trans(List<&2, Hp.Rt>, SS.ParamRts.go(F, vrest, 1n+i), SS.ArgsRts(s1, rest, vrest), SS.ArgsRts(s, rest, vrest), eIH, e3)
      Equal.trans(List<&2, Hp.Rt>,
        Con{Hp.Rt{Lg.St.reg(F, i), 0n, t}, SS.ParamRts.go(F, vrest, 1n+i)},
        Con{Hp.Rt{v, 0n, t}, SS.ParamRts.go(F, vrest, 1n+i)},
        Con{Hp.Rt{v, 0n, t}, SS.ArgsRts(s, rest, vrest)},
        Equal.cong(U32, List<&2, Hp.Rt>, z => Con{Hp.Rt{z, 0n, t}, SS.ParamRts.go(F, vrest, 1n+i)}, Lg.St.reg(F, i), v, e1),
        Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{v, 0n, t}, z},
          SS.ParamRts.go(F, vrest, 1n+i), SS.ArgsRts(s, rest, vrest), eT))

def se.ap.exec(rs: List<&2, Nat>, +i: Nat, +lo: Nat, +N: Nat, +x: Hp.Cx, +bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>,
  +s: Cr.Cir.State, -Q: Cr.Cir.State -> Type,
  +hok: {se.ap.ok(rs, i, lo, N) == True{} : Bool},
  +hN: {Nat.is_le(N, Lg.St.nregs(s)) == True{} : Bool},
  q: Q(se.ap.st(rs, i, s))) ->
  SS.Exec(x, bd, funcs, Cg.Cg.assign_params(rs, i), s, Q):
  match rs:
    case Nil{}:
      se.exec.nop(x, bd, funcs, s, Q, q)
    case Con{+r, +rest}:
      +a1 = Nat.is_le(lo, r)
      +a2 = Nat.is_lt(r, N)
      +a3 = Nat.is_lt(i, lo)
      +a4 = se.ap.ok(rest, 1n+i, lo, N)
      +q3 = K.bool.and_l(a1 && a2 && a3, a4, hok)
      +hok2 = K.bool.and_r(a1 && a2 && a3, a4, hok)
      +hilo = K.bool.and_r(a1 && a2, a3, q3)
      +q2 = K.bool.and_l(a1 && a2, a3, q3)
      +hlo = K.bool.and_l(a1, a2, q2)
      +hrN = K.bool.and_r(a1, a2, q2)
      +hir = se.nat_lt_via(i, lo, r, hilo, hlo)
      +hiN = se.nat_lt_via(i, r, N, hir, se.nat_le_of_lt(r, N, hrN))
      +his = se.nat_lt_via(i, N, Lg.St.nregs(s), hiN, hN)
      +hrs = se.nat_lt_via(r, N, Lg.St.nregs(s), hrN, hN)
      +v = Lg.St.reg(s, r)
      +s1 = Lg.St.set(s, i, v)
      +hN1 : {Nat.is_le(N, Lg.St.nregs(s1)) == True{} : Bool} =
        %Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(s), se.rv.st_set_nregs(s, i, v)) : {Nat.is_le(N, _) == True{} : Bool}
        hN
      exRest = se.ap.exec(rest, 1n+i, lo, N, x, bd, funcs, s1, Q, hok2, hN1, q)
      exSet = se.exec.set(x, bd, funcs, i, Mc.M.g(r), s, v,
        s2 => SS.Exec(x, bd, funcs, Cg.Cg.assign_params(rest, 1n+i), s2, Q), Lg.reg.some(s, r, hrs), his, exRest)
      se.exec.seq(x, bd, funcs, Mc.M.set(i, Mc.M.g(r)), Cg.Cg.assign_params(rest, 1n+i), s, Q, exSet)

def se.ap.ok_of(rs: List<&2, Nat>, +i: Nat, +lo: Nat, +N: Nat,
  +hin: {SS.RegsInRange(rs, lo, N) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(i, List.length(&2, Nat, rs)), lo) == True{} : Bool}) ->
  {se.ap.ok(rs, i, lo, N) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +h1 = K.bool.and_l(Nat.is_le(lo, r) && Nat.is_lt(r, N), SS.RegsInRange(rest, lo, N), hin)
      +h2 = K.bool.and_r(Nat.is_le(lo, r) && Nat.is_lt(r, N), SS.RegsInRange(rest, lo, N), hin)
      +hilo = se.ap.lt_of_add(i, List.length(&2, Nat, rest), lo, hle)
      +hrest = se.ap.le_rest(i, List.length(&2, Nat, rest), lo, hle)
      K.bool.and_i(Nat.is_le(lo, r) && Nat.is_lt(r, N) && Nat.is_lt(i, lo), se.ap.ok(rest, 1n+i, lo, N),
        K.bool.and_i(Nat.is_le(lo, r) && Nat.is_lt(r, N), Nat.is_lt(i, lo), h1, hilo),
        se.ap.ok_of(rest, 1n+i, lo, N, h2, hrest))

def se.da.rot(B: List<&2, Hp.Rt>, +pre: List<&2, Hp.Rt>, +A: List<&2, Hp.Rt>, +C: List<&2, Hp.Rt>,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, pre, List.append(&2, Hp.Rt, A, List.append(&2, Hp.Rt, B, C))), sp, fs, []) == True{} : Bool}) ->
  {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, pre, List.append(&2, Hp.Rt, B, List.append(&2, Hp.Rt, A, C))), sp, fs, []) == True{} : Bool}:
  match B:
    case Nil{}:
      h
    case Con{+b, +B2}:
      +h1 = se.cgh_pull_mid(x, meta, nregs, st, L, A, pre, b, List.append(&2, Hp.Rt, B2, C), sp, fs, [], h)
      +X = List.append(&2, Hp.Rt, A, List.append(&2, Hp.Rt, B2, C))
      +h2 = se.cgh.roots_eq(x, meta, nregs, st, L, List.append(&2, Hp.Rt, pre, Con{b, X}),
        List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, pre, [b]), X), sp, fs, h1,
        Equal.sym(List<&2, Hp.Rt>, List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, pre, [b]), X),
          List.append(&2, Hp.Rt, pre, Con{b, X}), se.list_app_assoc(Hp.Rt, pre, [b], X)))
      +h3 = se.da.rot(B2, List.append(&2, Hp.Rt, pre, [b]), A, C, x, meta, nregs, st, L, sp, fs, h2)
      +Y = List.append(&2, Hp.Rt, B2, List.append(&2, Hp.Rt, A, C))
      se.cgh.roots_eq(x, meta, nregs, st, L, List.append(&2, Hp.Rt, List.append(&2, Hp.Rt, pre, [b]), Y),
        List.append(&2, Hp.Rt, pre, Con{b, Y}), sp, fs, h3, se.list_app_assoc(Hp.Rt, pre, [b], Y))

def se.sc.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +loop_in: Bool, +rs: List<&2, Nat>, +vargs: List<&2, El.Arg>, +lv: U32,
  +target: Bk.Term, +st: Cr.Cir.State, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +s3: Cr.Cir.State, +L3: List<&2, U32>,
  +hcg3: {SS.CgH(x, meta, nregs, s3, L3, List.append(&2, Hp.Rt, SS.ArgsRts(st, rs, vargs), rs_caller), sp, fs, []) == True{} : Bool},
  hacc3: se.DecAcc(x, meta, st, s3, L3, bd),
  +hreg3: {Lg.St.regs(s3) == Lg.St.regs(st) : List<&2, U32>},
  +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hp2: {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, vargs) && Nat.is_eq(List.length(&2, Nat, rs), ar) == True{} : Bool},
  +hlpv: {SS.LoopOk(True{}, lv, vargs) == True{} : Bool},
  +hn: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hrs: {SS.RegsInRange(rs, Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  hs: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(self_k, vargs), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(self_k, vargs)))) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Cg.Cg.assign_params(rs, 0n), Mc.M.set(Cg.Cg.r.loop(ar), Mc.M.c(lv)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(1))]), s3,
    st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, True{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)):
  (+hsa, +hm) = hacc3
  Q : Cr.Cir.State -> Type = st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, True{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)
  +hpok = K.bool.and_l(SS.ParamsOk(Hp.Cx.ds(x), ar, qm, vargs), Nat.is_eq(List.length(&2, Nat, rs), ar), hp2)
  +hlr = K.nat.is_eq_ok(List.length(&2, Nat, rs), ar,
    K.bool.and_r(SS.ParamsOk(Hp.Cx.ds(x), ar, qm, vargs), Nat.is_eq(List.length(&2, Nat, rs), ar), hp2))
  +hlv = K.nat.is_eq_ok(List.length(&2, El.Arg, vargs), ar,
    K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, vargs), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), vargs, qm, 0n), hpok))
  +hlen : {List.length(&2, Nat, rs) == List.length(&2, El.Arg, vargs) : Nat} =
    Equal.trans(Nat, List.length(&2, Nat, rs), ar, List.length(&2, El.Arg, vargs), hlr, Equal.sym(Nat, List.length(&2, El.Arg, vargs), ar, hlv))
  +en3 : {Lg.St.nregs(s3) == Lg.St.nregs(st) : Nat} =
    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), Lg.St.regs(s3), Lg.St.regs(st), hreg3)
  +hN : {Nat.is_le(nregs, Lg.St.nregs(s3)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s3), Lg.St.nregs(st), en3) : {Nat.is_le(nregs, _) == True{} : Bool}
    hn
  +hle_lo : {Nat.is_le(Nat.add(0n, List.length(&2, Nat, rs)), Cg.Cg.r.first(ar)) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, Nat, rs), ar, hlr) : {Nat.is_le(_, Cg.Cg.r.first(ar)) == True{} : Bool}
    se.nat_le_add_l(7n, ar)
  +hok = se.ap.ok_of(rs, 0n, Cg.Cg.r.first(ar), nregs, hrs, hle_lo)
  +s4 = se.ap.st(rs, 0n, s3)
  +en4 : {Lg.St.nregs(s4) == Lg.St.nregs(s3) : Nat} = se.ap.nregs(rs, 0n, s3)
  +hlp_n : {Nat.is_lt(Cg.Cg.r.loop(ar), nregs) == True{} : Bool} =
    se.nat_lt_via(3n+ar, 7n+ar, nregs, se.nat_lt_of_succ_le(3n+ar, 7n+ar, se.nat_le_add_l(3n, 4n+ar)), har)
  +hct_n : {Nat.is_lt(Cg.Cg.r.cont(ar), nregs) == True{} : Bool} =
    se.nat_lt_via(2n+ar, 7n+ar, nregs, se.nat_lt_cont(ar), har)
  +hlp4 : {Nat.is_lt(Cg.Cg.r.loop(ar), Lg.St.nregs(s4)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s4), Lg.St.nregs(s3), en4) : {Nat.is_lt(Cg.Cg.r.loop(ar), _) == True{} : Bool}
    se.nat_lt_via(Cg.Cg.r.loop(ar), nregs, Lg.St.nregs(s3), hlp_n, hN)
  +s5 = Lg.St.set(s4, Cg.Cg.r.loop(ar), lv)
  +en5 : {Lg.St.nregs(s5) == Lg.St.nregs(s4) : Nat} = se.rv.st_set_nregs(s4, Cg.Cg.r.loop(ar), lv)
  +hct5 : {Nat.is_lt(Cg.Cg.r.cont(ar), Lg.St.nregs(s5)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s5), Lg.St.nregs(s4), en5) : {Nat.is_lt(Cg.Cg.r.cont(ar), _) == True{} : Bool}
    %Equal.sym(Nat, Lg.St.nregs(s4), Lg.St.nregs(s3), en4) : {Nat.is_lt(Cg.Cg.r.cont(ar), _) == True{} : Bool}
    se.nat_lt_via(Cg.Cg.r.cont(ar), nregs, Lg.St.nregs(s3), hct_n, hN)
  +s6 = Lg.St.set(s5, Cg.Cg.r.cont(ar), 1)
  +hne_ca : {Nat.is_eq(Cg.Cg.r.cont(ar), ar) == False{} : Bool} =
    se.nat_ne_gt(2n+ar, ar, se.nat_lt_of_succ_le(ar, 2n+ar, se.nat_le_add_l(1n, 1n+ar)))
  +hne_la : {Nat.is_eq(Cg.Cg.r.loop(ar), ar) == False{} : Bool} =
    se.nat_ne_gt(3n+ar, ar, se.nat_lt_of_succ_le(ar, 3n+ar, se.nat_le_add_l(2n, 1n+ar)))
  +hne_cl : {Nat.is_eq(Cg.Cg.r.cont(ar), Cg.Cg.r.loop(ar)) == False{} : Bool} = se.nat_ne_succ_r(2n+ar)
  +hle_ar : {Nat.is_le(Nat.add(0n, List.length(&2, Nat, rs)), ar) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, Nat, rs), ar, hlr) : {Nat.is_le(_, ar) == True{} : Bool}
    se.nat_le_refl(ar)
  +e_st6 : {Lg.St.reg(s6, Cg.Cg.r.st(ar)) == Lg.St.reg(st, Cg.Cg.r.st(ar)) : U32} =
    Equal.trans(U32, Lg.St.reg(s6, ar), Lg.St.reg(s5, ar), Lg.St.reg(st, ar),
      se.tr.st_set_reg_miss(s5, Cg.Cg.r.cont(ar), ar, 1, hne_ca),
      Equal.trans(U32, Lg.St.reg(s5, ar), Lg.St.reg(s4, ar), Lg.St.reg(st, ar),
        se.tr.st_set_reg_miss(s4, Cg.Cg.r.loop(ar), ar, lv, hne_la),
        Equal.trans(U32, Lg.St.reg(s4, ar), Lg.St.reg(s3, ar), Lg.St.reg(st, ar),
          se.ap.reg_above(rs, 0n, s3, ar, hle_ar), se.rv.reg_of_regs(s3, st, ar, hreg3))))
  +hz6 : {U32.is_zero(Lg.St.reg(s6, Cg.Cg.r.st(ar))) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(s6, Cg.Cg.r.st(ar)), Lg.St.reg(st, Cg.Cg.r.st(ar)), e_st6) : {U32.is_zero(_) == True{} : Bool}
    h0
  +e0 = se.u32_to_nat_zero(Lg.St.reg(s6, Cg.Cg.r.st(ar)), hz6)
  +e_ct6 : {Lg.St.reg(s6, Cg.Cg.r.cont(ar)) == 1 : U32} = se.tr.st_set_reg_hit(s5, Cg.Cg.r.cont(ar), 1, hct5)
  +e_lp6 : {Lg.St.reg(s6, Cg.Cg.r.loop(ar)) == lv : U32} =
    Equal.trans(U32, Lg.St.reg(s6, Cg.Cg.r.loop(ar)), Lg.St.reg(s5, Cg.Cg.r.loop(ar)), lv,
      se.tr.st_set_reg_miss(s5, Cg.Cg.r.cont(ar), Cg.Cg.r.loop(ar), 1, hne_cl),
      se.tr.st_set_reg_hit(s4, Cg.Cg.r.loop(ar), lv, hlp4))
  +g1 : {U32.is_eq(Lg.St.reg(s6, Cg.Cg.r.cont(ar)), 1) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(s6, Cg.Cg.r.cont(ar)), 1, e_ct6) : {U32.is_eq(_, 1) == True{} : Bool}
    {==}
  +g2 : {SS.LoopOk(True{}, Lg.St.reg(s6, Cg.Cg.r.loop(ar)), vargs) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(s6, Cg.Cg.r.loop(ar)), lv, e_lp6) : {SS.LoopOk(True{}, _, vargs) == True{} : Bool}
    hlpv
  +AR : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.ArgsRts(st, rs, vargs), rs_caller)
  +c4 = se.ap.cgh(rs, 0n, s3, x, meta, nregs, L3, AR, sp, fs, hcg3)
  +c6 = se.tr.cgh_set(x, meta, nregs, s5, Cg.Cg.r.cont(ar), 1, L3, AR, sp, fs, [],
    se.tr.cgh_set(x, meta, nregs, s4, Cg.Cg.r.loop(ar), lv, L3, AR, sp, fs, [], c4))
  +hlv_le_c : {Nat.is_le(Nat.add(0n, List.length(&2, El.Arg, vargs)), Cg.Cg.r.cont(ar)) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, El.Arg, vargs), ar, hlv) : {Nat.is_le(_, Cg.Cg.r.cont(ar)) == True{} : Bool}
    se.nat_le_add_l(2n, ar)
  +hlv_le_l : {Nat.is_le(Nat.add(0n, List.length(&2, El.Arg, vargs)), Cg.Cg.r.loop(ar)) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, El.Arg, vargs), ar, hlv) : {Nat.is_le(_, Cg.Cg.r.loop(ar)) == True{} : Bool}
    se.nat_le_add_l(3n, ar)
  +ePR : {SS.ParamRts.go(s6, vargs, 0n) == SS.ArgsRts(st, rs, vargs) : List<&2, Hp.Rt>} =
    Equal.trans(List<&2, Hp.Rt>, SS.ParamRts.go(s6, vargs, 0n), SS.ParamRts.go(s5, vargs, 0n), SS.ArgsRts(st, rs, vargs),
      se.prts.set_miss(vargs, 0n, Cg.Cg.r.cont(ar), 1, s5, hlv_le_c),
      Equal.trans(List<&2, Hp.Rt>, SS.ParamRts.go(s5, vargs, 0n), SS.ParamRts.go(s4, vargs, 0n), SS.ArgsRts(st, rs, vargs),
        se.prts.set_miss(vargs, 0n, Cg.Cg.r.loop(ar), lv, s4, hlv_le_l),
        Equal.trans(List<&2, Hp.Rt>, SS.ParamRts.go(s4, vargs, 0n), SS.ArgsRts(s3, rs, vargs), SS.ArgsRts(st, rs, vargs),
          se.ap.prts(rs, vargs, 0n, Cg.Cg.r.first(ar), nregs, s3, hok, hN, hlen),
          se.ap.args_regs_eq(rs, vargs, s3, st, hreg3))))
  +g4 : {SS.CgH(x, meta, nregs, s6, L3, List.append(&2, Hp.Rt, SS.ParamRts(s6, vargs), rs_caller), sp, fs, []) == True{} : Bool} =
    se.cgh.roots_eq(x, meta, nregs, s6, L3, AR, List.append(&2, Hp.Rt, SS.ParamRts(s6, vargs), rs_caller), sp, fs, c6,
      se.append_cong(Hp.Rt, SS.ArgsRts(st, rs, vargs), SS.ParamRts.go(s6, vargs, 0n), rs_caller, rs_caller,
        Equal.sym(List<&2, Hp.Rt>, SS.ParamRts.go(s6, vargs, 0n), SS.ArgsRts(st, rs, vargs), ePR), {==}))
  +g5 : {SS.MemOk(x, st, s6, L3, bd) == True{} : Bool} =
    se.tr.memok_set_r(x, st, s5, Cg.Cg.r.cont(ar), 1, L3, bd,
      se.tr.memok_set_r(x, st, s4, Cg.Cg.r.loop(ar), lv, L3, bd, se.ap.mem(rs, 0n, s3, x, st, L3, bd, hm)))
  +sfa4 = se.ap.sfa(rs, 0n, s3, x, st, hsa)
  +sfa = K.bool.and_i(SS.SameFixed(st, s6), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s6)),
    se.tr.same_fixed_set_r(st, s5, Cg.Cg.r.cont(ar), 1, se.tr.same_fixed_set_r(st, s4, Cg.Cg.r.loop(ar), lv,
      K.bool.and_l(SS.SameFixed(st, s4), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s4)), sfa4))),
    se.tr.img_agree_set_r(x, Lg.St.cells(st), s5, Cg.Cg.r.cont(ar), 1,
      se.tr.img_agree_set_r(x, Lg.St.cells(st), s4, Cg.Cg.r.loop(ar), lv,
        K.bool.and_r(SS.SameFixed(st, s4), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s4)), sfa4))))
  +bA = U32.is_eq(Lg.St.reg(s6, Cg.Cg.r.cont(ar)), 1)
  +bB = SS.LoopOk(True{}, Lg.St.reg(s6, Cg.Cg.r.loop(ar)), vargs)
  +bC = SS.ParamsOk(Hp.Cx.ds(x), ar, qm, vargs)
  +bD = SS.CgH(x, meta, nregs, s6, L3, List.append(&2, Hp.Rt, SS.ParamRts(s6, vargs), rs_caller), sp, fs, [])
  +bE = SS.MemOk(x, st, s6, L3, bd)
  +bl = K.bool.and_i(True{} && bA && bB && bC && bD, bE,
    K.bool.and_i(True{} && bA && bB && bC, bD,
      K.bool.and_i(True{} && bA && bB, bC, K.bool.and_i(True{} && bA, bB, K.bool.and_i(True{}, bA, {==}, g1), g2), hpok),
      g4), g5)
  tp0 : SS.TailPost.of(0n, x, meta, nregs, self_k, ar, qm, True{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s6) =
    (L3, (vargs, (bl, hs)))
  tp : SS.TailPost.of(U32.to_nat(Lg.St.reg(s6, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, qm, True{}, loop_in, st, p_args,
    rs_caller, sp, fs, target, bd, s6) =
    %Equal.sym(Nat, U32.to_nat(Lg.St.reg(s6, Cg.Cg.r.st(ar))), 0n, e0) :
      SS.TailPost.of(_, x, meta, nregs, self_k, ar, qm, True{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, s6)
    tp0
  q6 : Q(s6) = (sfa, tp)
  exNop = se.exec.nop(x, bd, R.Funcs(extra), s6, Q, q6)
  exCt = se.exec.set(x, bd, R.Funcs(extra), Cg.Cg.r.cont(ar), Mc.M.c(1), s5, 1,
    s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s, Q), {==}, hct5, exNop)
  exCtS = se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(1)), Mc.M.do([]), s5, Q, exCt)
  exLp = se.exec.set(x, bd, R.Funcs(extra), Cg.Cg.r.loop(ar), Mc.M.c(lv), s4, lv,
    s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(1))]), s, Q), {==}, hlp4, exCtS)
  +rest3 : Cr.Cir.Stmt = Mc.M.do([Mc.M.set(Cg.Cg.r.loop(ar), Mc.M.c(lv)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(1))])
  exLpS = se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(Cg.Cg.r.loop(ar), Mc.M.c(lv)),
    Mc.M.do([Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(1))]), s4, Q, exLp)
  exAp = se.ap.exec(rs, 0n, Cg.Cg.r.first(ar), nregs, x, bd, R.Funcs(extra), s3,
    s => SS.Exec(x, bd, R.Funcs(extra), rest3, s, Q), hok, hN, exLpS)
  se.exec.seq(x, bd, R.Funcs(extra), Cg.Cg.assign_params(rs, 0n), rest3, s3, Q, exAp)

def se.op.self_call(x, meta, extra, nregs, self_k, ar, qm, loop_in, rs, vargs, lv, target, st, L, os, p_args, rs_caller, sp, fs, bd,
  h0, hp2, hlv, hh, hs, hmem, har, hpar_len, hos, hrs, hdo, hdp, mp, rm, hic):
  Q : Cr.Cir.State -> Type = st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, True{}, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)
  +ARS : List<&2, Hp.Rt> = SS.ArgsRts(st, rs, vargs)
  +OWN : List<&2, Hp.Rt> = SS.OwnItems.rts(st, os)
  +PR : List<&2, Hp.Rt> = SS.ParamRts(st, p_args)
  +hn = se.op.cgh_nregs(x, meta, nregs, st, L,
    List.append(&2, Hp.Rt, ARS, List.append(&2, Hp.Rt, OWN, List.append(&2, Hp.Rt, PR, rs_caller))), sp, fs, hh)
  +har_st = se.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st), har, hn)
  +hin_os = se.da.lt_of_range(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st),
    K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nregs), hos), hn)
  +hpl = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar, hpar_len)
  +hst_lt0 : {Nat.is_lt(ar, Lg.St.nregs(st)) == True{} : Bool} =
    se.nat_lt_via(ar, Cg.Cg.r.first(ar), Lg.St.nregs(st), se.nat_lt_add7(ar), har_st)
  +hlen_le : {Nat.is_le(List.length(&2, El.Arg, p_args), Lg.St.nregs(st)) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, hpl) : {Nat.is_le(_, Lg.St.nregs(st)) == True{} : Bool}
    se.nat_le_of_lt(ar, Lg.St.nregs(st), hst_lt0)
  hdp2 : DecSSs(List.length(&2, El.Arg, p_args), extra) =
    se.decss.cast(extra, ar, List.length(&2, El.Arg, p_args), Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, hpl), hdp)
  +hsa = K.bool.and_i(SS.SameFixed(st, st), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)),
    se.same_fixed.refl(st), se.op.img_agree_refl(x, Lg.St.cells(st)))
  hacc0 : se.DecAcc(x, meta, st, st, L, bd) = (hsa, hmem)
  +hh0 = se.da.rot(OWN, [], ARS, List.append(&2, Hp.Rt, PR, rs_caller), x, meta, nregs, st, L, sp, fs, hh)
  +rest2 : Cr.Cir.Stmt = Mc.M.do([Cg.Cg.assign_params(rs, 0n), Mc.M.set(Cg.Cg.r.loop(ar), Mc.M.c(lv)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(1))])
  +rest1 : Cr.Cir.Stmt = Mc.M.do([Cg.Cg.dec_params(ar), Cg.Cg.assign_params(rs, 0n),
    Mc.M.set(Cg.Cg.r.loop(ar), Mc.M.c(lv)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(1))])
  ownEx = se.da.own(os, x, meta, extra, nregs, st, st, L,
    List.append(&2, Hp.Rt, ARS, List.append(&2, Hp.Rt, PR, rs_caller)), sp, fs, bd, hh0, hacc0, mp, rm, hic, {==}, hin_os, hdo, rest1, Q,
    +s => +L2 => +hcg => hacc2 => +hreg2 =>
      +hcgR = se.da.rot(SS.ParamRts.go(st, p_args, 0n), [], ARS, rs_caller, x, meta, nregs, s, L2, sp, fs, hcg)
      paramsEx = se.da.params(List.length(&2, El.Arg, p_args), x, meta, extra, nregs, st, s, L2, p_args, {==},
        List.append(&2, Hp.Rt, ARS, rs_caller), sp, fs, bd, hcgR, hacc2, mp, rm, hic, hreg2, hlen_le, hdp2, rest2, Q,
        +s3 => +L3 => +hcg3 => hacc3 => +hreg3 =>
          se.sc.fin(x, meta, extra, nregs, self_k, ar, qm, loop_in, rs, vargs, lv, target, st, p_args, rs_caller, sp, fs, bd,
            s3, L3, hcg3, hacc3, hreg3, h0, hp2, hlv, hn, har, hrs, hs))
      castEx = se.exec.decparams_cast(x, bd, extra, s, List.length(&2, El.Arg, p_args), ar, hpl,
        s1 => SS.Exec(x, bd, R.Funcs(extra), rest2, s1, Q), paramsEx)
      se.exec.seq(x, bd, R.Funcs(extra), Cg.Cg.dec_params(ar), rest2, s, Q, castEx))
  se.exec.seq(x, bd, R.Funcs(extra), Cg.Cg.dec_list(SS.OwnItems.regs(os)), rest1, st, Q, ownEx)

