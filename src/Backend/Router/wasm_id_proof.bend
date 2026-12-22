import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../../Wasm/i32/impl.bend as Old
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/shared/memory.bend as Mm
import ../../Wasm/shared/shared/num/int.bend as In
import ../../Wasm/shared/decode.bend as Dc
import ../../Wasm/shared/valid.bend as Vd
import ../../Wasm/shared/exec.bend as Ex
import ../../Wasm/impl.bend as Wn
import ../../Wasm/proofs/facts.bend as WF
import ../../Wasm/proofs/arith.bend as WA
import ../../Wasm/proofs/run_nat.bend as WNt
import ../../Wasm/proofs/run_bytes.bend as WBy
import ../../Wasm/proofs/run_write.bend as WWr
import ../../Wasm/proofs/simulation.bend as WSP
import ../Runtime/impl.bend as Rt
import ../Runtime/proof.bend as RP

# Backend.Router.wasm_id_proof
# ============================
#
# Formal end-to-end Wasm 3.0 execution proofs for the 64-bit native fast-path
# identity module `RP.RP.id_module_bytes()` under `Wn.Wasm.run`:
#   1. `RWP.id_sound`:
#      For all f, i, eng, o: if Wasm.run(f, id_module_bytes(), i, eng) == result{o}, then o == i.
#   2. `RWP.id_no_other_failure`:
#      For all i, m: exists f (concrete 120n) such that for all gs, a, cs, x,
#      Wasm.run(f, id_module_bytes(), i, Engine{m, gs, a, cs, x}) is one of
#      result{i}, out_of_memory{}, out_of_stack{}, or refused{}.
#   3. `RWP.id_in_subset`:
#      For all f, i, eng: Wasm.run(f, id_module_bytes(), i, eng) != unsupported{}.
#   4. `RWP.id_enough_memory` (plus `RWP.id_enough_memory_mem` and `RWP.id_enough_memory_gives`):
#      With sufficient memory (Program.need <= Program.memory(m)) and call stack
#      (Wasm.holds(cs, Program.frames()) == True{}), Wasm.run(120n, ...) == result{i}.

# Section 1: Basic Nat, Bool, Word, U32, and Host Helpers
# -------------------------------------------------------

def RWP.outcome_tag(o: Wn.Wasm.Outcome) -> Nat:
  match o:
    case Wn.Wasm.Outcome.result{_}: 0n
    case Wn.Wasm.Outcome.out_of_memory{}: 1n
    case Wn.Wasm.Outcome.out_of_stack{}: 2n
    case Wn.Wasm.Outcome.refused{}: 3n
    case Wn.Wasm.Outcome.no_result{}: 4n
    case Wn.Wasm.Outcome.unsupported{}: 5n
    case Wn.Wasm.Outcome.trap{}: 6n
    case Wn.Wasm.Outcome.not_done{}: 7n

def RWP.outcome_bytes(o: Wn.Wasm.Outcome, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match o:
    case Wn.Wasm.Outcome.result{bs}: bs
    case _: d

def RWP.result_inj(
  +a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>,
  h: {Wn.Wasm.Outcome.result{a} == Wn.Wasm.Outcome.result{b} : Wn.Wasm.Outcome}
) -> {a == b : List<&2, Word(8n)>}:
  Equal.cong(Wn.Wasm.Outcome, List<&2, Word(8n)>, o => RWP.outcome_bytes(o, a),
    Wn.Wasm.Outcome.result{a}, Wn.Wasm.Outcome.result{b}, h)

def RWP.outcome_disj(
  -G: Type, +a: Wn.Wasm.Outcome, +b: Wn.Wasm.Outcome,
  h: {a == b : Wn.Wasm.Outcome},
  hne: {Nat.is_eq(RWP.outcome_tag(a), RWP.outcome_tag(b)) == False{} : Bool}
) -> G:
  +heq : {Nat.is_eq(RWP.outcome_tag(a), RWP.outcome_tag(b)) == True{} : Bool} =
    (%Equal.sym(Wn.Wasm.Outcome, a, b, h) : {Nat.is_eq(RWP.outcome_tag(_), RWP.outcome_tag(b)) == True{} : Bool}
     %Equal.sym(Cmp, Nat.cmp(RWP.outcome_tag(b), RWP.outcome_tag(b)), EQ{}, WWr.cmp.refl(RWP.outcome_tag(b))) : {Cmp.is_eq(_) == True{} : Bool}
     {==})
  WF.ft(G, Equal.trans(Bool, False{}, Nat.is_eq(RWP.outcome_tag(a), RWP.outcome_tag(b)), True{},
    Equal.sym(Bool, Nat.is_eq(RWP.outcome_tag(a), RWP.outcome_tag(b)), False{}, hne), heq))

def RWP.sub_zero(f: Nat) -> {Nat.sub(f, 0n) == f : Nat}:
  match f:
    case 0n: {==}
    case 1n+_: {==}

def RWP.le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: RWP.le_refl(p)

def RWP.le_trans(a: Nat, b: Nat, c: Nat,
  h1: {Nat.is_le(a, b) == True{} : Bool},
  h2: {Nat.is_le(b, c) == True{} : Bool}
) -> {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ 0n: {==}
    case 0n _ 1n+_: {==}
    case 1n+_ 0n _: WF.ft({Nat.is_le(a, c) == True{} : Bool}, h1)
    case 1n+_ 1n+_ 0n: WF.ft({Nat.is_le(a, c) == True{} : Bool}, h2)
    case 1n+ap 1n+bp 1n+cp: RWP.le_trans(ap, bp, cp, h1, h2)

def RWP.le_succ_r(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n+_ 0n: WF.ft({Nat.is_le(a, 1n) == True{} : Bool}, h)
    case 1n+ap 1n+bp: RWP.le_succ_r(ap, bp, h)

def RWP.le_add_r(a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      match b:
        case 0n: {==}
        case 1n+_: {==}
    case 1n+ap:
      RWP.le_add_r(ap, b)

def RWP.le_add_l(+a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}:
  %WA.add.comm(b, a) : {Nat.is_le(b, _) == True{} : Bool}
  RWP.le_add_r(b, a)

def RWP.add_le_l(a: Nat, b: Nat, +c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}:
  match a b:
    case 0n _: RWP.le_add_l(b, c)
    case 1n+_ 0n: WF.ft({Nat.is_le(Nat.add(a, c), c) == True{} : Bool}, h)
    case 1n+ap 1n+bp: RWP.add_le_l(ap, bp, c, h)

def RWP.add_le_mono(+a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat,
  h1: {Nat.is_le(a1, a2) == True{} : Bool},
  h2: {Nat.is_le(b1, b2) == True{} : Bool}
) -> {Nat.is_le(Nat.add(a1, b1), Nat.add(a2, b2)) == True{} : Bool}:
  RWP.le_trans(Nat.add(a1, b1), Nat.add(a2, b1), Nat.add(a2, b2),
    RWP.add_le_l(a1, a2, b1, h1),
    (%Equal.sym(Bool, Nat.is_le(Nat.add(a2, b1), Nat.add(a2, b2)), Nat.is_le(b1, b2), WWr.add.le(a2, b1, b2)) : {_ == True{} : Bool}; h2))

def RWP.le_zero(x: Nat) -> {Nat.is_le(0n, x) == True{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+_: {==}

def RWP.sub_le_mono(c: Nat, a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(a, c), Nat.sub(b, c)) == True{} : Bool}:
  match c:
    case 0n:
      %Equal.sym(Nat, Nat.sub(a, 0n), a, RWP.sub_zero(a)) : {Nat.is_le(_, Nat.sub(b, 0n)) == True{} : Bool}
      %Equal.sym(Nat, Nat.sub(b, 0n), b, RWP.sub_zero(b)) : {Nat.is_le(a, _) == True{} : Bool}
      h
    case 1n+cp:
      match a b:
        case 0n _:
          RWP.le_zero(Nat.sub(b, 1n+cp))
        case 1n+_ 0n:
          WF.ft({Nat.is_le(Nat.sub(a, 1n+cp), Nat.sub(0n, 1n+cp)) == True{} : Bool}, h)
        case 1n+ap 1n+bp:
          RWP.sub_le_mono(cp, ap, bp, h)

def RWP.le_total_false(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) ->
  {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n: WF.tf({Nat.is_le(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+_: WF.tf({Nat.is_le(b, 0n) == True{} : Bool}, h)
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: RWP.le_total_false(ap, bp, h)

def RWP.lt_to_le(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case _ 0n: WF.ft({Nat.is_le(a, 0n) == True{} : Bool}, h)
    case 0n 1n+_: {==}
    case 1n+ap 1n+bp: RWP.lt_to_le(ap, bp, h)

def RWP.lt_le_trans(+a: Nat, +b: Nat, +c: Nat,
  h1: {Nat.is_lt(a, b) == True{} : Bool},
  h2: {Nat.is_le(b, c) == True{} : Bool}
) -> {Nat.is_lt(a, c) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_lt(a, c), Nat.is_le(1n+a, c), WWr.lt.le1(a, c)) : {_ == True{} : Bool}
  RWP.le_trans(1n+a, b, c,
    (%WWr.lt.le1(a, b) : {_ == True{} : Bool}; h1), h2)

def RWP.le_lt_trans(+a: Nat, +b: Nat, +c: Nat,
  h1: {Nat.is_le(a, b) == True{} : Bool},
  h2: {Nat.is_lt(b, c) == True{} : Bool}
) -> {Nat.is_lt(a, c) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_lt(a, c), Nat.is_le(1n+a, c), WWr.lt.le1(a, c)) : {_ == True{} : Bool}
  RWP.le_trans(1n+a, 1n+b, c, h1,
    (%WWr.lt.le1(b, c) : {_ == True{} : Bool}; h2))

def RWP.lt_ne_nat(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case _ 0n: WF.ft({Nat.is_eq(a, 0n) == False{} : Bool}, h)
    case 0n 1n+_: {==}
    case 1n+ap 1n+bp: RWP.lt_ne_nat(ap, bp, h)

def RWP.le_max_l(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+ap 0n: RWP.le_refl(ap)
    case 1n+ap 1n+bp: RWP.le_max_l(ap, bp)

# Wasm.holds implies Wasm.grants.call for any k <= n, and persists across drop
def RWP.holds_grants(cs: List<&2, Nat>, +n: Nat, +k: Nat,
  hh: {Wn.Wasm.holds(cs, n) == True{} : Bool},
  hk: {Nat.is_le(k, n) == True{} : Bool}
) -> {Wn.Wasm.grants.call(cs, k) == True{} : Bool}:
  match cs:
    case Nil{}: {==}
    case Con{+c, rest}:
      RWP.le_trans(k, n, c, hk, WF.and.l(Nat.is_le(n, c), Wn.Wasm.holds(rest, n), hh))

def RWP.drop_zero(xs: List<&2, Nat>) -> {List.drop(&2, Nat, xs, 0n) == xs : List<&2, Nat>}:
  match xs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def RWP.holds_drop1(cs: List<&2, Nat>, +n: Nat,
  hh: {Wn.Wasm.holds(cs, n) == True{} : Bool}
) -> {Wn.Wasm.holds(List.drop(&2, Nat, cs, 1n), n) == True{} : Bool}:
  match cs:
    case Nil{}: {==}
    case Con{+c, +rest}:
      %Equal.sym(List<&2, Nat>, List.drop(&2, Nat, rest, 0n), rest, RWP.drop_zero(rest)) : {Wn.Wasm.holds(_, n) == True{} : Bool}
      WF.and.r(Nat.is_le(n, c), Wn.Wasm.holds(rest, n), hh)

# Wasm.length32 soundness: if Wasm.length32(xs) == Some{k}, then List.length(xs) == U32.to_nat(k)
def RWP.len32_if_some(
  z: Bool, a: U32, +rest: List<&2, Word(8n)>, +k: U32,
  ez: {U32.is_eq(a, 4294967295) == z : Bool},
  h: {Wn.Wasm.length32.if(z, u => Wn.Wasm.length32.go(rest, U32.inc(a))) == Some{k} : Maybe<&2, U32>},
  ih: @+c: U32 -> {Wn.Wasm.length32.go(rest, c) == Some{k} : Maybe<&2, U32>} -> {Nat.add(U32.to_nat(c), List.length(&2, Word(8n), rest)) == U32.to_nat(k) : Nat}
) -> {Nat.add(U32.to_nat(a), 1n+List.length(&2, Word(8n), rest)) == U32.to_nat(k) : Nat}:
  match z:
    case True{}:
      WF.none.some(U32, {Nat.add(U32.to_nat(a), 1n+List.length(&2, Word(8n), rest)) == U32.to_nat(k) : Nat}, k, h)
    case False{}:
      match a:
        case U32{+aw}:
          +A = Word.to_nat(32n, aw)
          +L = List.length(&2, Word(8n), rest)
          +hinc = WWr.inc.nat(32n, aw, ez)
          +hnext = ih(U32.inc(U32{aw}), h)
          +h1 : {1n+Nat.add(A, L) == U32.to_nat(k) : Nat} =
            (%hinc : {Nat.add(_, L) == U32.to_nat(k) : Nat}; hnext)
          Equal.trans(Nat, Nat.add(A, 1n+L), 1n+Nat.add(A, L), U32.to_nat(k), WA.add.succ(A, L), h1)

def RWP.len32_go_some(
  xs: List<&2, Word(8n)>, +a: U32, +k: U32,
  h: {Wn.Wasm.length32.go(xs, a) == Some{k} : Maybe<&2, U32>}
) -> {Nat.add(U32.to_nat(a), List.length(&2, Word(8n), xs)) == U32.to_nat(k) : Nat}:
  match xs:
    case Nil{}:
      Equal.trans(Nat, Nat.add(U32.to_nat(a), 0n), U32.to_nat(a), U32.to_nat(k),
        WA.add.zero(U32.to_nat(a)),
        Equal.cong(U32, Nat, u => U32.to_nat(u), a, k, WWr.some.inj(U32, a, k, h)))
    case Con{_, +rest}:
      RWP.len32_if_some(U32.is_eq(a, 4294967295), a, rest, k, {==}, h,
        +c => hc => RWP.len32_go_some(rest, c, k, hc))

def RWP.len32_some(
  +xs: List<&2, Word(8n)>, +k: U32,
  h: {Wn.Wasm.length32(xs) == Some{k} : Maybe<&2, U32>}
) -> {List.length(&2, Word(8n), xs) == U32.to_nat(k) : Nat}:
  RWP.len32_go_some(xs, 0, k, h)

# U32.inc does not wrap when U32.to_nat(a) + 1 < 2^32
def RWP.not_ones(n: Nat) -> {Word.not(n, WWr.ones(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.not(p, WWr.ones(p)), Word.zero(p), RWP.not_ones(p))

def RWP.zero_nat(n: Nat) -> {Word.to_nat(n, Word.zero(n)) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(p, Word.zero(p)), 0n, RWP.zero_nat(p))

def RWP.ones_nat(+n: Nat) -> {1n+Word.to_nat(n, WWr.ones(n)) == WWr.dn(n, 1n) : Nat}:
  %RWP.zero_nat(n) : {1n+Nat.add(_, Word.to_nat(n, WWr.ones(n))) == WWr.dn(n, 1n) : Nat}
  %RWP.not_ones(n) : {1n+Nat.add(Word.to_nat(n, _), Word.to_nat(n, WWr.ones(n))) == WWr.dn(n, 1n) : Nat}
  WWr.not.nat(n, WWr.ones(n))

# Abstract T = 2^32 so the checker never unfolds 2^32 in unary
def RWP.with_two32(
  -G: Type,
  k: @+T: Nat ->
     @+h: {1n+Word.to_nat(32n, WWr.ones(32n)) == T : Nat} ->
     {WWr.dn(16n, U32.to_nat(65536)) == T : Nat} -> G
) -> G:
  k(WWr.dn(32n, 1n), RWP.ones_nat(32n), WWr.pages.max())

def RWP.u32_ne_ones_of_lt.if(
  eq: Bool, +aw: Word(32n), +T: Nat,
  hones: {1n+Word.to_nat(32n, WWr.ones(32n)) == T : Nat},
  heq: {U32.is_eq(U32{aw}, 4294967295) == eq : Bool},
  hlt: {Nat.is_lt(1n+Word.to_nat(32n, aw), T) == True{} : Bool}
) -> {eq == False{} : Bool}:
  match eq:
    case False{}: {==}
    case True{}:
      +h2 : {1n+Word.to_nat(32n, aw) == T : Nat} =
        Equal.trans(Nat, 1n+Word.to_nat(32n, aw), 1n+Word.to_nat(32n, WWr.ones(32n)), T,
          Equal.cong(Word(32n), Nat, w => 1n+Word.to_nat(32n, w), aw, WWr.ones(32n), WF.Word.cmp_eq(32n, aw, WWr.ones(32n), heq)),
          hones)
      +hlt2 : {Nat.is_lt(T, T) == True{} : Bool} =
        (%h2 : {Nat.is_lt(_, T) == True{} : Bool}; hlt)
      Empty.absurd({True{} == False{} : Bool}, WWr.lt.le.absurd(T, T, hlt2, RWP.le_refl(T)))

def RWP.u32_ne_ones_of_lt(
  a: U32, +T: Nat,
  hones: {1n+Word.to_nat(32n, WWr.ones(32n)) == T : Nat},
  hlt: {Nat.is_lt(1n+U32.to_nat(a), T) == True{} : Bool}
) -> {U32.is_eq(a, 4294967295) == False{} : Bool}:
  match a:
    case U32{+aw}:
      RWP.u32_ne_ones_of_lt.if(U32.is_eq(U32{aw}, 4294967295), aw, T, hones, {==}, hlt)

def RWP.u32_inc_nat(
  +a: U32, +T: Nat,
  hones: {1n+Word.to_nat(32n, WWr.ones(32n)) == T : Nat},
  hlt: {Nat.is_lt(1n+U32.to_nat(a), T) == True{} : Bool}
) -> {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a:
    case U32{+aw}:
      WWr.inc.nat(32n, aw, RWP.u32_ne_ones_of_lt(U32{aw}, T, hones, hlt))

# Section 2: Fuel Monotonicity for Wasm.call.go and Wasm.run (start == None)
# --------------------------------------------------------------------------

def RWP.call_pushed_mono(
  ok: Bool, frames: List<&2, Ex.Wasm.Frame>, s: Ex.Wasm.Store, cs: List<&2, Nat>,
  -m1: List<&2, Ex.Wasm.Frame> -> Ex.Wasm.Store -> List<&2, Nat> -> Wn.Wasm.Call,
  -m2: List<&2, Ex.Wasm.Frame> -> Ex.Wasm.Store -> List<&2, Nat> -> Wn.Wasm.Call,
  ih: @fs: List<&2, Ex.Wasm.Frame> -> @st: Ex.Wasm.Store -> @c: List<&2, Nat> ->
    Or({m1(fs, st, c) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
       {m1(fs, st, c) == m2(fs, st, c) : Wn.Wasm.Call})
) -> Or({Wn.Wasm.call.pushed(ok, frames, s, cs, m1) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
        {Wn.Wasm.call.pushed(ok, frames, s, cs, m1) == Wn.Wasm.call.pushed(ok, frames, s, cs, m2) : Wn.Wasm.Call}):
  match ok:
    case True{}: ih(frames, s, cs)
    case False{}: Inr{{==}}

def RWP.call_go_step_mono(
  st: Ex.Wasm.Step, +k1: Nat, +k2: Nat, +m: Nat, +fx: Ex.Wasm.Fixed, +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>,
  ih: @fs: List<&2, Ex.Wasm.Frame> -> @st2: Ex.Wasm.Store -> @cs2: List<&2, Nat> ->
    Or({Wn.Wasm.call.go(k1, m, fx, fs, st2, cs2) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
       {Wn.Wasm.call.go(k1, m, fx, fs, st2, cs2) == Wn.Wasm.call.go(k2, m, fx, fs, st2, cs2) : Wn.Wasm.Call})
) -> Or({Wn.Wasm.call.stepped(st, callers, cs, m, fs => st2 => c => Wn.Wasm.call.go(k1, m, fx, fs, st2, c)) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
        {Wn.Wasm.call.stepped(st, callers, cs, m, fs => st2 => c => Wn.Wasm.call.go(k1, m, fx, fs, st2, c)) ==
         Wn.Wasm.call.stepped(st, callers, cs, m, fs => st2 => c => Wn.Wasm.call.go(k2, m, fx, fs, st2, c)) : Wn.Wasm.Call}):
  match st:
    case Ex.Wasm.Step.next{fr2, s2}:
      ih(Con{fr2, callers}, s2, cs)
    case Ex.Wasm.Step.call{callee, caller, s2}:
      RWP.call_pushed_mono(
        Wn.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers)),
        Con{callee, Con{caller, callers}}, s2, List.drop(&2, Nat, cs, 1n),
        fs => st2 => c => Wn.Wasm.call.go(k1, m, fx, fs, st2, c),
        fs => st2 => c => Wn.Wasm.call.go(k2, m, fx, fs, st2, c),
        ih)
    case Ex.Wasm.Step.tail{callee, s2}:
      ih(Con{callee, callers}, s2, cs)
    case Ex.Wasm.Step.done{rs, s2}:
      match callers:
        case Nil{}: Inr{{==}}
        case Con{Ex.Wasm.Frame{code, labels, results, stack, locals}, rest}:
          ih(Con{Ex.Wasm.Frame{code, labels, results, List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, rs), stack), locals}, rest}, s2, cs)
    case Ex.Wasm.Step.trap{_}:
      Inr{{==}}
    case Ex.Wasm.Step.throw{a, s2}:
      match callers:
        case Nil{}: Inr{{==}}
        case Con{Ex.Wasm.Frame{code, labels, results, stack, locals}, rest}:
          ih(Con{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.throw_ref{}, code}, labels, results, Con{Sx.Wasm.Value.exn{a}, stack}, locals}, rest}, s2, cs)

def RWP.call_go_mono(
  f1: Nat, f2: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, frames: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.call.go(f1, n, fx, frames, s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
        {Wn.Wasm.call.go(f1, n, fx, frames, s, cs) == Wn.Wasm.call.go(f2, n, fx, frames, s, cs) : Wn.Wasm.Call}):
  match f1 f2:
    case 0n _:
      Inl{{==}}
    case 1n+_ 0n:
      WF.ft(Or({Wn.Wasm.call.go(f1, n, fx, frames, s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
               {Wn.Wasm.call.go(f1, n, fx, frames, s, cs) == Wn.Wasm.call.go(0n, n, fx, frames, s, cs) : Wn.Wasm.Call}), hle)
    case 1n+(+k1) 1n+(+k2):
      match frames:
        case Nil{}:
          Inr{{==}}
        case Con{fr, +callers}:
          RWP.call_go_step_mono(Ex.Wasm.step(fx, fr, s), k1, k2, 1n+n, fx, callers, cs,
            fs => st2 => cs2 => RWP.call_go_mono(k1, k2, 1n+n, fx, fs, st2, cs2, hle))

def RWP.call_mono(
  +f1: Nat, +f2: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, func: Sx.Wasm.Func, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.call(f1, fx, q, func, args, s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
        {Wn.Wasm.call(f1, fx, q, func, args, s, cs) == Wn.Wasm.call(f2, fx, q, func, args, s, cs) : Wn.Wasm.Call}):
  match func:
    case Sx.Wasm.Func{_, ls, body}:
      RWP.call_pushed_mono(
        Wn.Wasm.grants.call(cs, 1n),
        [Ex.Wasm.Frame{body, Nil{}, q, Nil{}, List.append(&2, Sx.Wasm.Value, args, Ex.Wasm.defaults(ls))}],
        s, List.drop(&2, Nat, cs, 1n),
        fs => st => c => Wn.Wasm.call.go(f1, 0n, fx, fs, st, c),
        fs => st => c => Wn.Wasm.call.go(f2, 0n, fx, fs, st, c),
        fs => st => c => RWP.call_go_mono(f1, f2, 0n, fx, fs, st, c, hle))

def RWP.invoked_mono(
  +fx: Ex.Wasm.Fixed, +c1: Wn.Wasm.Call, +c2: Wn.Wasm.Call,
  hm: Or({c1 == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call}, {c1 == c2 : Wn.Wasm.Call})
) -> Or({Wn.Wasm.invoked(c1, fx) == Wn.Wasm.Invoked.not_done{} : Wn.Wasm.Invoked},
        {Wn.Wasm.invoked(c1, fx) == Wn.Wasm.invoked(c2, fx) : Wn.Wasm.Invoked}):
  match hm:
    case Inl{hnd}:
      Inl{Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx), c1, Wn.Wasm.Call.not_done{}, hnd)}
    case Inr{heq}:
      Inr{Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx), c1, c2, heq)}

def RWP.invoke_arity_mono(
  ok: Bool, +f1: Nat, +f2: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +f: Sx.Wasm.Func, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.invoke.arity(ok, f1, fx, q, f, args, s, cs) == Wn.Wasm.Invoked.not_done{} : Wn.Wasm.Invoked},
        {Wn.Wasm.invoke.arity(ok, f1, fx, q, f, args, s, cs) == Wn.Wasm.invoke.arity(ok, f2, fx, q, f, args, s, cs) : Wn.Wasm.Invoked}):
  match ok:
    case False{}: Inr{{==}}
    case True{}:
      RWP.invoked_mono(fx, Wn.Wasm.call(f1, fx, q, f, args, s, cs), Wn.Wasm.call(f2, fx, q, f, args, s, cs),
        RWP.call_mono(f1, f2, fx, q, f, args, s, cs, hle))

def RWP.invoke_typed_mono(
  t: Maybe<&2, Sx.Wasm.Functype>, +f: Sx.Wasm.Func, +f1: Nat, +f2: Nat, +fx: Ex.Wasm.Fixed, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.invoke.typed(t, f, f1, fx, args, s, cs) == Wn.Wasm.Invoked.not_done{} : Wn.Wasm.Invoked},
        {Wn.Wasm.invoke.typed(t, f, f1, fx, args, s, cs) == Wn.Wasm.invoke.typed(t, f, f2, fx, args, s, cs) : Wn.Wasm.Invoked}):
  match t:
    case None{}: Inr{{==}}
    case Some{Sx.Wasm.Functype{ps, qs}}:
      RWP.invoke_arity_mono(Wn.Wasm.are_of(fx, args, ps), f1, f2, fx, List.length(&2, Sx.Wasm.Valtype, qs), f, args, s, cs, hle)

def RWP.invoke_func_mono(
  f: Maybe<&2, Sx.Wasm.Func>, +f1: Nat, +f2: Nat, +fx: Ex.Wasm.Fixed, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.invoke.func(f, f1, fx, args, s, cs) == Wn.Wasm.Invoked.not_done{} : Wn.Wasm.Invoked},
        {Wn.Wasm.invoke.func(f, f1, fx, args, s, cs) == Wn.Wasm.invoke.func(f, f2, fx, args, s, cs) : Wn.Wasm.Invoked}):
  match f:
    case None{}: Inr{{==}}
    case Some{Sx.Wasm.Func{+x, ls, body}}:
      RWP.invoke_typed_mono(Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), x), Sx.Wasm.Func{x, ls, body}, f1, f2, fx, args, s, cs, hle)

def RWP.invoke_found_mono(
  x: Maybe<&2, Sx.Wasm.Externidx>, +f1: Nat, +f2: Nat, +fx: Ex.Wasm.Fixed, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.invoke.found(x, f1, fx, args, s, cs) == Wn.Wasm.Invoked.not_done{} : Wn.Wasm.Invoked},
        {Wn.Wasm.invoke.found(x, f1, fx, args, s, cs) == Wn.Wasm.invoke.found(x, f2, fx, args, s, cs) : Wn.Wasm.Invoked}):
  match x:
    case None{}: Inr{{==}}
    case Some{Sx.Wasm.Externidx.func{idx}}:
      RWP.invoke_func_mono(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), idx), f1, f2, fx, args, s, cs, hle)
    case Some{Sx.Wasm.Externidx.table{_}}: Inr{{==}}
    case Some{Sx.Wasm.Externidx.memory{_}}: Inr{{==}}
    case Some{Sx.Wasm.Externidx.global{_}}: Inr{{==}}
    case Some{Sx.Wasm.Externidx.tag{_}}: Inr{{==}}

def RWP.invoke_mono(
  +f1: Nat, +f2: Nat, inst: Wn.Wasm.Instance, +name: List<&2, Word(8n)>, +args: List<&2, Sx.Wasm.Value>,
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.invoke(f1, inst, name, args) == Wn.Wasm.Invoked.not_done{} : Wn.Wasm.Invoked},
        {Wn.Wasm.invoke(f1, inst, name, args) == Wn.Wasm.invoke(f2, inst, name, args) : Wn.Wasm.Invoked}):
  match inst:
    case Wn.Wasm.Instance{+fx, +s, +cs}:
      RWP.invoke_found_mono(Wn.Wasm.export(Wn.Wasm.fixed.exports(fx), name), f1, f2, fx, args, s, cs, hle)

def RWP.run_ran_mono(
  +r1: Wn.Wasm.Invoked, +r2: Wn.Wasm.Invoked,
  hm: Or({r1 == Wn.Wasm.Invoked.not_done{} : Wn.Wasm.Invoked}, {r1 == r2 : Wn.Wasm.Invoked})
) -> Or({Wn.Wasm.run.ran(r1) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run.ran(r1) == Wn.Wasm.run.ran(r2) : Wn.Wasm.Outcome}):
  match hm:
    case Inl{hnd}:
      Inl{Equal.cong(Wn.Wasm.Invoked, Wn.Wasm.Outcome, r => Wn.Wasm.run.ran(r), r1, Wn.Wasm.Invoked.not_done{}, hnd)}
    case Inr{heq}:
      Inr{Equal.cong(Wn.Wasm.Invoked, Wn.Wasm.Outcome, r => Wn.Wasm.run.ran(r), r1, r2, heq)}

def RWP.run_written_mono(
  m: Maybe<&2, Mm.Wasm.Mem>, +f1: Nat, +f2: Nat, inst: Wn.Wasm.Instance, +a: U32, +n: U32,
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.run.written(m, f1, inst, a, n) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run.written(m, f1, inst, a, n) == Wn.Wasm.run.written(m, f2, inst, a, n) : Wn.Wasm.Outcome}):
  match m inst:
    case None{} _: Inr{{==}}
    case Some{mem} Wn.Wasm.Instance{+fx, s, cs}:
      +inst2 : Wn.Wasm.Instance = Wn.Wasm.Instance{fx, Ex.Wasm.Store.with_mem(s, Maybe.default(&2, U32, Wn.Wasm.host.index(fx), 0), mem), cs}
      RWP.run_ran_mono(
        Wn.Wasm.invoke(f1, inst2, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}]),
        Wn.Wasm.invoke(f2, inst2, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}]),
        RWP.invoke_mono(f1, f2, inst2, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], hle))

def RWP.run_written32_mono(
  ok: Bool, +f1: Nat, +f2: Nat, +inst: Wn.Wasm.Instance, +mem: Mm.Wasm.Mem, +a: U32, +n: U32,
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.run.written32(ok, f1, inst, mem, a, n) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run.written32(ok, f1, inst, mem, a, n) == Wn.Wasm.run.written32(ok, f2, inst, mem, a, n) : Wn.Wasm.Outcome}):
  match ok:
    case False{}: Inr{{==}}
    case True{}: RWP.run_written_mono(Some{mem}, f1, f2, inst, a, n, hle)

def RWP.run_input_of_mono(
  mm: Maybe<&2, Mm.Wasm.Mem>, +f1: Nat, +f2: Nat, +inst: Wn.Wasm.Instance, +a: U32, +n: U32, +i: List<&2, Word(8n)>,
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.run.input.of(mm, f1, inst, a, n, i) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run.input.of(mm, f1, inst, a, n, i) == Wn.Wasm.run.input.of(mm, f2, inst, a, n, i) : Wn.Wasm.Outcome}):
  match mm:
    case None{}: Inr{{==}}
    case Some{Mm.Wasm.Mem{False{}, +pages, max, bytes}}:
      RWP.run_written32_mono(Ex.Wasm.fits(Ex.Wasm.u32(pages), a, n), f1, f2, inst,
        Mm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, a, bytes)}, a, n, hle)
    case Some{Mm.Wasm.Mem{True{}, pages, max, bytes}}:
      RWP.run_written_mono(Mm.Wasm.Mem.write(Mm.Wasm.Mem{True{}, pages, max, bytes}, Ex.Wasm.w64(a), i), f1, f2, inst, a, n, hle)

def RWP.run_alloced_if_mono(
  full: Bool, +f1: Nat, +f2: Nat, +inst: Wn.Wasm.Instance, +a: U32, +n: U32, +i: List<&2, Word(8n)>,
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.run.alloced.if(full, f1, inst, a, n, i) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run.alloced.if(full, f1, inst, a, n, i) == Wn.Wasm.run.alloced.if(full, f2, inst, a, n, i) : Wn.Wasm.Outcome}):
  match full:
    case True{}: Inr{{==}}
    case False{}: RWP.run_input_of_mono(Wn.Wasm.run.mem(inst), f1, f2, inst, a, n, i, hle)

def RWP.run_alloced_eq_mono(
  r: Wn.Wasm.Invoked, +f1: Nat, +f2: Nat, +n: U32, +i: List<&2, Word(8n)>,
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.run.alloced(r, f1, n, i) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run.alloced(r, f1, n, i) == Wn.Wasm.run.alloced(r, f2, n, i) : Wn.Wasm.Outcome}):
  match r:
    case Wn.Wasm.Invoked.values{Nil{}, _, _}: Inr{{==}}
    case Wn.Wasm.Invoked.values{Con{v, _}, inst, +used}:
      match v:
        case Sx.Wasm.Value.i32{+a}:
          RWP.run_alloced_if_mono(U32.is_eq(a, 4294967295), Nat.sub(f1, used), Nat.sub(f2, used), inst, a, n, i, RWP.sub_le_mono(used, f1, f2, hle))
        case Sx.Wasm.Value.i64{_}: Inr{{==}}
        case Sx.Wasm.Value.f32{_}: Inr{{==}}
        case Sx.Wasm.Value.f64{_}: Inr{{==}}
        case Sx.Wasm.Value.v128{_}: Inr{{==}}
        case Sx.Wasm.Value.null{_}: Inr{{==}}
        case Sx.Wasm.Value.func{_}: Inr{{==}}
        case Sx.Wasm.Value.exn{_}: Inr{{==}}
        case Sx.Wasm.Value.extern{_}: Inr{{==}}
    case Wn.Wasm.Invoked.trap{_}: Inr{{==}}
    case Wn.Wasm.Invoked.exception{_}: Inr{{==}}
    case Wn.Wasm.Invoked.out_of_stack{_}: Inr{{==}}
    case Wn.Wasm.Invoked.not_done{}: Inr{{==}}
    case Wn.Wasm.Invoked.unsupported{}: Inr{{==}}

def RWP.run_alloced_pair_mono(
  +r1: Wn.Wasm.Invoked, +r2: Wn.Wasm.Invoked, +f1: Nat, +f2: Nat, +k: U32, +i: List<&2, Word(8n)>,
  hm: Or({r1 == Wn.Wasm.Invoked.not_done{} : Wn.Wasm.Invoked}, {r1 == r2 : Wn.Wasm.Invoked}),
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.run.alloced(r1, f1, k, i) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run.alloced(r1, f1, k, i) == Wn.Wasm.run.alloced(r2, f2, k, i) : Wn.Wasm.Outcome}):
  match hm:
    case Inl{hnd}:
      Inl{Equal.cong(Wn.Wasm.Invoked, Wn.Wasm.Outcome, r => Wn.Wasm.run.alloced(r, f1, k, i), r1, Wn.Wasm.Invoked.not_done{}, hnd)}
    case Inr{heq}:
      %heq :
        Or({Wn.Wasm.run.alloced(r1, f1, k, i) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
           {Wn.Wasm.run.alloced(r1, f1, k, i) == Wn.Wasm.run.alloced(_, f2, k, i) : Wn.Wasm.Outcome})
      RWP.run_alloced_eq_mono(r1, f1, f2, k, i, hle)

def RWP.run_sized_mono(
  ln: Maybe<&2, U32>, +f1: Nat, +f2: Nat, +inst: Wn.Wasm.Instance, +i: List<&2, Word(8n)>,
  +hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.run.sized(ln, f1, inst, i) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run.sized(ln, f1, inst, i) == Wn.Wasm.run.sized(ln, f2, inst, i) : Wn.Wasm.Outcome}):
  match ln:
    case None{}: Inr{{==}}
    case Some{+k}:
      RWP.run_alloced_pair_mono(
        Wn.Wasm.invoke(f1, inst, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]),
        Wn.Wasm.invoke(f2, inst, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]),
        f1, f2, k, i,
        RWP.invoke_mono(f1, f2, inst, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}], hle), hle)

def RWP.run_instance_mono(
  ok: Bool, +f1: Nat, +f2: Nat, +inst: Wn.Wasm.Instance, +i: List<&2, Word(8n)>,
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.run.instance(ok, f1, inst, i) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run.instance(ok, f1, inst, i) == Wn.Wasm.run.instance(ok, f2, inst, i) : Wn.Wasm.Outcome}):
  match ok:
    case False{}: Inr{{==}}
    case True{}: RWP.run_sized_mono(Wn.Wasm.length32(i), f1, f2, inst, i, hle)

def RWP.run_stored_mono(
  ms: Maybe<&2, Ex.Wasm.Store>, +f1: Nat, +f2: Nat, +fx: Ex.Wasm.Fixed, +st: Maybe<&2, U32>, +cs: List<&2, Nat>, +i: List<&2, Word(8n)>,
  hst: {st == None{} : Maybe<&2, U32>},
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.run.made(f1, Wn.Wasm.instantiate.stored(ms, f1, fx, st, cs), i) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run.made(f1, Wn.Wasm.instantiate.stored(ms, f1, fx, st, cs), i) == Wn.Wasm.run.made(f2, Wn.Wasm.instantiate.stored(ms, f2, fx, st, cs), i) : Wn.Wasm.Outcome}):
  match ms:
    case None{}: Inr{{==}}
    case Some{store}:
      %Equal.sym(Maybe<&2, U32>, st, None{}, hst) :
        Or({Wn.Wasm.run.made(f1, Wn.Wasm.instantiate.started(_, f1, fx, store, cs), i) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
           {Wn.Wasm.run.made(f1, Wn.Wasm.instantiate.started(_, f1, fx, store, cs), i) == Wn.Wasm.run.made(f2, Wn.Wasm.instantiate.started(_, f2, fx, store, cs), i) : Wn.Wasm.Outcome})
      +inst : Wn.Wasm.Instance = Wn.Wasm.Instance{fx, store, cs}
      RWP.run_instance_mono(Wn.Wasm.run.is_host(inst), Nat.sub(f1, 0n), Nat.sub(f2, 0n), inst, i, RWP.sub_le_mono(0n, f1, f2, hle))

def RWP.run_sized_mems_mono(
  ms: Maybe<&2, List<&2, Mm.Wasm.Mem>>, +f1: Nat, +f2: Nat, +m: Sx.Wasm.Module, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>,
  rb: Ex.Wasm.Relaxed & List<&2, Bool>, +i: List<&2, Word(8n)>,
  hst: {Wn.Wasm.module.start(m) == None{} : Maybe<&2, U32>},
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.run.made(f1, Wn.Wasm.instantiate.sized(ms, f1, m, pages, grows, cs, rb), i) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run.made(f1, Wn.Wasm.instantiate.sized(ms, f1, m, pages, grows, cs, rb), i) == Wn.Wasm.run.made(f2, Wn.Wasm.instantiate.sized(ms, f2, m, pages, grows, cs, rb), i) : Wn.Wasm.Outcome}):
  match ms:
    case None{}: Inr{{==}}
    case Some{mems}:
      (r, bits2) = rb
      RWP.run_stored_mono(Wn.Wasm.instantiate.store(m, mems, grows, bits2), f1, f2,
        Ex.Wasm.Fixed{m, Vd.Wasm.valid.canon(Wn.Wasm.module.types(m), Wn.Wasm.module.types(m), Nil{}, 0), pages, r},
        Wn.Wasm.module.start(m), cs, i, hst, hle)

def RWP.run_accepted_mono(
  ok: Bool, +f1: Nat, +f2: Nat, m: Sx.Wasm.Module, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>, +bits: List<&2, Bool>, +i: List<&2, Word(8n)>,
  hst: {Wn.Wasm.module.start(m) == None{} : Maybe<&2, U32>},
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.run.made(f1, Wn.Wasm.instantiate.accepted(ok, f1, m, pages, grows, cs, bits), i) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run.made(f1, Wn.Wasm.instantiate.accepted(ok, f1, m, pages, grows, cs, bits), i) == Wn.Wasm.run.made(f2, Wn.Wasm.instantiate.accepted(ok, f2, m, pages, grows, cs, bits), i) : Wn.Wasm.Outcome}):
  match ok:
    case False{}: Inr{{==}}
    case True{}:
      match m:
        case Sx.Wasm.Module{ts, fs, tables, +mems, globals, tags, elems, datas, start, exports}:
          RWP.run_sized_mems_mono(Wn.Wasm.mems(mems, pages), f1, f2,
            Sx.Wasm.Module{ts, fs, tables, mems, globals, tags, elems, datas, start, exports},
            pages, grows, cs, Wn.Wasm.relaxed(Ex.Wasm.bits(11n, bits)), i, hst, hle)

def RWP.run_valid_mono(
  ok: Bool, +f1: Nat, +f2: Nat, +m: Sx.Wasm.Module, eng: Wn.Wasm.Engine, +i: List<&2, Word(8n)>,
  hst: {Wn.Wasm.module.start(m) == None{} : Maybe<&2, U32>},
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.run.made(f1, Wn.Wasm.instantiate.valid(ok, f1, m, eng), i) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run.made(f1, Wn.Wasm.instantiate.valid(ok, f1, m, eng), i) == Wn.Wasm.run.made(f2, Wn.Wasm.instantiate.valid(ok, f2, m, eng), i) : Wn.Wasm.Outcome}):
  match ok:
    case False{}: Inr{{==}}
    case True{}:
      match eng:
        case Wn.Wasm.Engine{pages, grows, a, cs, bits}:
          RWP.run_accepted_mono(a, f1, f2, m, pages, grows, cs, bits, i, hst, hle)

def RWP.run_nostart_mono(
  +f1: Nat, +f2: Nat, +w: List<&2, Word(8n)>, +m: Sx.Wasm.Module, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine,
  hdec: {Dc.Wasm.decode.module(w) == Some{m} : Maybe<&2, Sx.Wasm.Module>},
  hst: {Wn.Wasm.module.start(m) == None{} : Maybe<&2, U32>},
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.run(f1, w, i, eng) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run(f1, w, i, eng) == Wn.Wasm.run(f2, w, i, eng) : Wn.Wasm.Outcome}):
  %Equal.sym(Maybe<&2, Sx.Wasm.Module>, Dc.Wasm.decode.module(w), Some{m}, hdec) :
    Or({Wn.Wasm.run.made(f1, Wn.Wasm.instantiate.decoded(f1, _, eng), i) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
       {Wn.Wasm.run.made(f1, Wn.Wasm.instantiate.decoded(f1, _, eng), i) == Wn.Wasm.run.made(f2, Wn.Wasm.instantiate.decoded(f2, _, eng), i) : Wn.Wasm.Outcome})
  RWP.run_valid_mono(Vd.Wasm.valid.module(m), f1, f2, m, eng, i, hst, hle)

# Section 3: Memory Trie (Mm.Wasm.Bytes / Ex.Wasm.Bytes) Round-Trip Lemmas
# ------------------------------------------------------------------------

def RWP.get_byte(n: Nat, w: Word(n), m: Mm.Wasm.Bytes) -> Word(8n):
  match n:
    case 0n:
      match m:
        case Mm.Wasm.Bytes.byte{b}: b
        case _: Word.zero(8n)
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          match m:
            case Mm.Wasm.Bytes.node{lo, _}: RWP.get_byte(p, t, lo)
            case _: Word.zero(8n)
        case WCon{True{}, t}:
          match m:
            case Mm.Wasm.Bytes.node{_, hi}: RWP.get_byte(p, t, hi)
            case _: Word.zero(8n)

def RWP.peek_eq(n: Nat, w: Word(n), m: Mm.Wasm.Bytes) ->
  {Ex.Wasm.Bytes.peek(n, w, m) == Ex.Wasm.Peek{RWP.get_byte(n, w, m), m} : Ex.Wasm.Peek<Word(8n)>}:
  match n:
    case 0n:
      match m:
        case Mm.Wasm.Bytes.byte{_}: {==}
        case Mm.Wasm.Bytes.zero{}: {==}
        case Mm.Wasm.Bytes.node{_, _}: {==}
    case 1n+(+p):
      match w:
        case WCon{False{}, +t}:
          match m:
            case Mm.Wasm.Bytes.node{+lo, +hi}:
              %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.Bytes.peek(p, t, lo), Ex.Wasm.Peek{RWP.get_byte(p, t, lo), lo}, RWP.peek_eq(p, t, lo)) :
                {Ex.Wasm.Bytes.peek.lo(_, hi) == Ex.Wasm.Peek{RWP.get_byte(p, t, lo), Mm.Wasm.Bytes.node{lo, hi}} : Ex.Wasm.Peek<Word(8n)>}
              {==}
            case Mm.Wasm.Bytes.zero{}: {==}
            case Mm.Wasm.Bytes.byte{_}: {==}
        case WCon{True{}, +t}:
          match m:
            case Mm.Wasm.Bytes.node{+lo, +hi}:
              %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.Bytes.peek(p, t, hi), Ex.Wasm.Peek{RWP.get_byte(p, t, hi), hi}, RWP.peek_eq(p, t, hi)) :
                {Ex.Wasm.Bytes.peek.hi(lo, _) == Ex.Wasm.Peek{RWP.get_byte(p, t, hi), Mm.Wasm.Bytes.node{lo, hi}} : Ex.Wasm.Peek<Word(8n)>}
              {==}
            case Mm.Wasm.Bytes.zero{}: {==}
            case Mm.Wasm.Bytes.byte{_}: {==}

def RWP.get_zero(n: Nat, w: Word(n)) -> {RWP.get_byte(n, w, Mm.Wasm.Bytes.zero{}) == Word.zero(8n) : Word(8n)}:
  match n:
    case 0n: {==}
    case 1n+p:
      match w:
        case WCon{False{}, _}: {==}
        case WCon{True{}, _}: {==}

def RWP.bool_eq(x: Bool, y: Bool) -> Bool:
  match x y:
    case True{} True{}: True{}
    case False{} False{}: True{}
    case _ _: False{}

def RWP.cmp_fin_eq_bool(x: Bool, y: Bool, c: Cmp) ->
  {Cmp.is_eq(Word.cmp.fin(x, y, c)) == Bool.and(RWP.bool_eq(x, y), Cmp.is_eq(c)) : Bool}:
  match x y c:
    case True{} True{} LT{}: {==}
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}
    case True{} False{} LT{}: {==}
    case True{} False{} EQ{}: {==}
    case True{} False{} GT{}: {==}
    case False{} True{} LT{}: {==}
    case False{} True{} EQ{}: {==}
    case False{} True{} GT{}: {==}
    case False{} False{} LT{}: {==}
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}

def RWP.get_set_zero(+p: Nat, +t1: Word(p), +t2: Word(p), +b: Word(8n),
  ih: {RWP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, Mm.Wasm.Bytes.zero{}, b)) ==
       Bool.pick(Word(8n), Cmp.is_eq(Word.cmp(p, t1, t2)), b, RWP.get_byte(p, t1, Mm.Wasm.Bytes.zero{})) : Word(8n)}
) -> {RWP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, Mm.Wasm.Bytes.zero{}, b)) ==
      Bool.pick(Word(8n), Cmp.is_eq(Word.cmp(p, t1, t2)), b, Word.zero(8n)) : Word(8n)}:
  Equal.trans(Word(8n), RWP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, Mm.Wasm.Bytes.zero{}, b)),
    Bool.pick(Word(8n), Cmp.is_eq(Word.cmp(p, t1, t2)), b, RWP.get_byte(p, t1, Mm.Wasm.Bytes.zero{})),
    Bool.pick(Word(8n), Cmp.is_eq(Word.cmp(p, t1, t2)), b, Word.zero(8n)),
    ih,
    Equal.cong(Word(8n), Word(8n), z => Bool.pick(Word(8n), Cmp.is_eq(Word.cmp(p, t1, t2)), b, z),
      RWP.get_byte(p, t1, Mm.Wasm.Bytes.zero{}), Word.zero(8n), RWP.get_zero(p, t1)))

def RWP.get_set(n: Nat, w1: Word(n), w2: Word(n), m: Mm.Wasm.Bytes, +b: Word(8n)) ->
  {RWP.get_byte(n, w1, Ex.Wasm.Bytes.set(n, w2, m, b)) ==
   Bool.pick(Word(8n), Cmp.is_eq(Word.cmp(n, w1, w2)), b, RWP.get_byte(n, w1, m)) : Word(8n)}:
  match n:
    case 0n:
      match w1 w2:
        case WNil{} WNil{}: {==}
    case 1n+(+p):
      match w1 w2 m:
        case WCon{False{}, +t1} WCon{False{}, +t2} Mm.Wasm.Bytes.node{lo, _}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, t1, t2))), Cmp.is_eq(Word.cmp(p, t1, t2)),
            RWP.cmp_fin_eq_bool(False{}, False{}, Word.cmp(p, t1, t2))) :
            {RWP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, lo, b)) == Bool.pick(Word(8n), _, b, RWP.get_byte(p, t1, lo)) : Word(8n)}
          RWP.get_set(p, t1, t2, lo, b)
        case WCon{False{}, +t1} WCon{False{}, +t2} Mm.Wasm.Bytes.zero{}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, t1, t2))), Cmp.is_eq(Word.cmp(p, t1, t2)),
            RWP.cmp_fin_eq_bool(False{}, False{}, Word.cmp(p, t1, t2))) :
            {RWP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, Mm.Wasm.Bytes.zero{}, b)) == Bool.pick(Word(8n), _, b, Word.zero(8n)) : Word(8n)}
          RWP.get_set_zero(p, t1, t2, b, RWP.get_set(p, t1, t2, Mm.Wasm.Bytes.zero{}, b))
        case WCon{False{}, +t1} WCon{False{}, +t2} Mm.Wasm.Bytes.byte{_}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, t1, t2))), Cmp.is_eq(Word.cmp(p, t1, t2)),
            RWP.cmp_fin_eq_bool(False{}, False{}, Word.cmp(p, t1, t2))) :
            {RWP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, Mm.Wasm.Bytes.zero{}, b)) == Bool.pick(Word(8n), _, b, Word.zero(8n)) : Word(8n)}
          RWP.get_set_zero(p, t1, t2, b, RWP.get_set(p, t1, t2, Mm.Wasm.Bytes.zero{}, b))
        case WCon{True{}, +t1} WCon{True{}, +t2} Mm.Wasm.Bytes.node{_, hi}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, t1, t2))), Cmp.is_eq(Word.cmp(p, t1, t2)),
            RWP.cmp_fin_eq_bool(True{}, True{}, Word.cmp(p, t1, t2))) :
            {RWP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, hi, b)) == Bool.pick(Word(8n), _, b, RWP.get_byte(p, t1, hi)) : Word(8n)}
          RWP.get_set(p, t1, t2, hi, b)
        case WCon{True{}, +t1} WCon{True{}, +t2} Mm.Wasm.Bytes.zero{}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, t1, t2))), Cmp.is_eq(Word.cmp(p, t1, t2)),
            RWP.cmp_fin_eq_bool(True{}, True{}, Word.cmp(p, t1, t2))) :
            {RWP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, Mm.Wasm.Bytes.zero{}, b)) == Bool.pick(Word(8n), _, b, Word.zero(8n)) : Word(8n)}
          RWP.get_set_zero(p, t1, t2, b, RWP.get_set(p, t1, t2, Mm.Wasm.Bytes.zero{}, b))
        case WCon{True{}, +t1} WCon{True{}, +t2} Mm.Wasm.Bytes.byte{_}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, t1, t2))), Cmp.is_eq(Word.cmp(p, t1, t2)),
            RWP.cmp_fin_eq_bool(True{}, True{}, Word.cmp(p, t1, t2))) :
            {RWP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, Mm.Wasm.Bytes.zero{}, b)) == Bool.pick(Word(8n), _, b, Word.zero(8n)) : Word(8n)}
          RWP.get_set_zero(p, t1, t2, b, RWP.get_set(p, t1, t2, Mm.Wasm.Bytes.zero{}, b))
        case WCon{False{}, +t1} WCon{True{}, +t2} Mm.Wasm.Bytes.node{lo, _}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, t1, t2))), False{},
            RWP.cmp_fin_eq_bool(False{}, True{}, Word.cmp(p, t1, t2))) :
            {RWP.get_byte(p, t1, lo) == Bool.pick(Word(8n), _, b, RWP.get_byte(p, t1, lo)) : Word(8n)}
          {==}
        case WCon{False{}, +t1} WCon{True{}, +t2} Mm.Wasm.Bytes.zero{}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, t1, t2))), False{},
            RWP.cmp_fin_eq_bool(False{}, True{}, Word.cmp(p, t1, t2))) :
            {RWP.get_byte(p, t1, Mm.Wasm.Bytes.zero{}) == Bool.pick(Word(8n), _, b, Word.zero(8n)) : Word(8n)}
          RWP.get_zero(p, t1)
        case WCon{False{}, +t1} WCon{True{}, +t2} Mm.Wasm.Bytes.byte{_}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, t1, t2))), False{},
            RWP.cmp_fin_eq_bool(False{}, True{}, Word.cmp(p, t1, t2))) :
            {RWP.get_byte(p, t1, Mm.Wasm.Bytes.zero{}) == Bool.pick(Word(8n), _, b, Word.zero(8n)) : Word(8n)}
          RWP.get_zero(p, t1)
        case WCon{True{}, +t1} WCon{False{}, +t2} Mm.Wasm.Bytes.node{_, hi}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, t1, t2))), False{},
            RWP.cmp_fin_eq_bool(True{}, False{}, Word.cmp(p, t1, t2))) :
            {RWP.get_byte(p, t1, hi) == Bool.pick(Word(8n), _, b, RWP.get_byte(p, t1, hi)) : Word(8n)}
          {==}
        case WCon{True{}, +t1} WCon{False{}, +t2} Mm.Wasm.Bytes.zero{}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, t1, t2))), False{},
            RWP.cmp_fin_eq_bool(True{}, False{}, Word.cmp(p, t1, t2))) :
            {RWP.get_byte(p, t1, Mm.Wasm.Bytes.zero{}) == Bool.pick(Word(8n), _, b, Word.zero(8n)) : Word(8n)}
          RWP.get_zero(p, t1)
        case WCon{True{}, +t1} WCon{False{}, +t2} Mm.Wasm.Bytes.byte{_}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, t1, t2))), False{},
            RWP.cmp_fin_eq_bool(True{}, False{}, Word.cmp(p, t1, t2))) :
            {RWP.get_byte(p, t1, Mm.Wasm.Bytes.zero{}) == Bool.pick(Word(8n), _, b, Word.zero(8n)) : Word(8n)}
          RWP.get_zero(p, t1)

def RWP.mm_set_eq_ex_set(d: Nat, +k: Nat, w: Word(Nat.add(d, k)), m: Mm.Wasm.Bytes, +b: Word(8n)) ->
  {Mm.Wasm.Bytes.set.go(d, k, w, m, b) == Ex.Wasm.Bytes.set(d, Sd.Word.low(d, k, w), m, b) : Mm.Wasm.Bytes}:
  match d:
    case 0n: {==}
    case 1n+(+p):
      match w:
        case WCon{False{}, +t}:
          match m:
            case Mm.Wasm.Bytes.node{lo, hi}:
              Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, x => Mm.Wasm.Bytes.node{x, hi},
                Mm.Wasm.Bytes.set.go(p, k, t, lo, b), Ex.Wasm.Bytes.set(p, Sd.Word.low(p, k, t), lo, b),
                RWP.mm_set_eq_ex_set(p, k, t, lo, b))
            case Mm.Wasm.Bytes.zero{}:
              Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, x => Mm.Wasm.Bytes.node{x, Mm.Wasm.Bytes.zero{}},
                Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b), Ex.Wasm.Bytes.set(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero{}, b),
                RWP.mm_set_eq_ex_set(p, k, t, Mm.Wasm.Bytes.zero{}, b))
            case Mm.Wasm.Bytes.byte{_}:
              Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, x => Mm.Wasm.Bytes.node{x, Mm.Wasm.Bytes.zero{}},
                Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b), Ex.Wasm.Bytes.set(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero{}, b),
                RWP.mm_set_eq_ex_set(p, k, t, Mm.Wasm.Bytes.zero{}, b))
        case WCon{True{}, +t}:
          match m:
            case Mm.Wasm.Bytes.node{lo, hi}:
              Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, x => Mm.Wasm.Bytes.node{lo, x},
                Mm.Wasm.Bytes.set.go(p, k, t, hi, b), Ex.Wasm.Bytes.set(p, Sd.Word.low(p, k, t), hi, b),
                RWP.mm_set_eq_ex_set(p, k, t, hi, b))
            case Mm.Wasm.Bytes.zero{}:
              Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, x => Mm.Wasm.Bytes.node{Mm.Wasm.Bytes.zero{}, x},
                Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b), Ex.Wasm.Bytes.set(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero{}, b),
                RWP.mm_set_eq_ex_set(p, k, t, Mm.Wasm.Bytes.zero{}, b))
            case Mm.Wasm.Bytes.byte{_}:
              Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, x => Mm.Wasm.Bytes.node{Mm.Wasm.Bytes.zero{}, x},
                Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b), Ex.Wasm.Bytes.set(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero{}, b),
                RWP.mm_set_eq_ex_set(p, k, t, Mm.Wasm.Bytes.zero{}, b))

def RWP.get_u32(m: Mm.Wasm.Bytes, a: U32) -> Word(8n):
  match a:
    case U32{w}: RWP.get_byte(32n, w, m)

def RWP.read8_eq(m: Mm.Wasm.Bytes, a: U32) ->
  {Ex.Wasm.read8(m, a) == Ex.Wasm.Peek{RWP.get_u32(m, a), m} : Ex.Wasm.Peek<Word(8n)>}:
  match a:
    case U32{w}: RWP.peek_eq(32n, w, m)

def RWP.get_write8(m: Mm.Wasm.Bytes, a1: U32, a2: U32, +b: Word(8n)) ->
  {RWP.get_u32(Ex.Wasm.write8(m, a2, b), a1) == Bool.pick(Word(8n), U32.is_eq(a1, a2), b, RWP.get_u32(m, a1)) : Word(8n)}:
  match a1 a2:
    case U32{w1} U32{w2}: RWP.get_set(32n, w1, w2, m, b)

def RWP.get_write8_same(m: Mm.Wasm.Bytes, +a: U32, +b: Word(8n)) ->
  {RWP.get_u32(Ex.Wasm.write8(m, a, b), a) == b : Word(8n)}:
  match a:
    case U32{+w}:
      +hrefl : {U32.is_eq(U32{w}, U32{w}) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_eq(U32{w}, U32{w}), Nat.is_eq(Word.to_nat(32n, w), Word.to_nat(32n, w)), WWr.u32.eq.nat(U32{w}, U32{w})) : {_ == True{} : Bool}
         %Equal.sym(Cmp, Nat.cmp(Word.to_nat(32n, w), Word.to_nat(32n, w)), EQ{}, WWr.cmp.refl(Word.to_nat(32n, w))) : {Cmp.is_eq(_) == True{} : Bool}
         {==})
      Equal.trans(Word(8n), RWP.get_u32(Ex.Wasm.write8(m, U32{w}, b), U32{w}),
        Bool.pick(Word(8n), U32.is_eq(U32{w}, U32{w}), b, RWP.get_u32(m, U32{w})), b,
        RWP.get_write8(m, U32{w}, U32{w}, b),
        (%Equal.sym(Bool, U32.is_eq(U32{w}, U32{w}), True{}, hrefl) : {Bool.pick(Word(8n), _, b, RWP.get_u32(m, U32{w})) == b : Word(8n)}; {==}))

def RWP.get_write8_other(m: Mm.Wasm.Bytes, +a1: U32, +a2: U32, +b: Word(8n),
  hne: {U32.is_eq(a1, a2) == False{} : Bool}
) -> {RWP.get_u32(Ex.Wasm.write8(m, a2, b), a1) == RWP.get_u32(m, a1) : Word(8n)}:
  Equal.trans(Word(8n), RWP.get_u32(Ex.Wasm.write8(m, a2, b), a1),
    Bool.pick(Word(8n), U32.is_eq(a1, a2), b, RWP.get_u32(m, a1)), RWP.get_u32(m, a1),
    RWP.get_write8(m, a1, a2, b),
    (%Equal.sym(Bool, U32.is_eq(a1, a2), False{}, hne) : {Bool.pick(Word(8n), _, b, RWP.get_u32(m, a1)) == RWP.get_u32(m, a1) : Word(8n)}; {==}))

def RWP.get_mm_set(+m: Mm.Wasm.Bytes, +a1: U32, +a2: Word(64n), +b: Word(8n)) ->
  {RWP.get_u32(Mm.Wasm.Bytes.set(False{}, a2, m, b), a1) ==
   Bool.pick(Word(8n), U32.is_eq(a1, Ex.Wasm.u32(a2)), b, RWP.get_u32(m, a1)) : Word(8n)}:
  %Equal.sym(Mm.Wasm.Bytes, Mm.Wasm.Bytes.set(False{}, a2, m, b), Ex.Wasm.write8(m, Ex.Wasm.u32(a2), b),
    RWP.mm_set_eq_ex_set(32n, 32n, a2, m, b)) :
    {RWP.get_u32(_, a1) == Bool.pick(Word(8n), U32.is_eq(a1, Ex.Wasm.u32(a2)), b, RWP.get_u32(m, a1)) : Word(8n)}
  RWP.get_write8(m, a1, Ex.Wasm.u32(a2), b)

# Writing 4 bytes with Mm.Wasm.Bytes.write at 0 (value 65544) and at 4 (value kw)
def RWP.store_header(m: Mm.Wasm.Bytes, kw: Word(32n)) -> Mm.Wasm.Bytes:
  Mm.Wasm.Bytes.write(4n, False{}, Rt.Rt.u64(4, 0),
    Mm.Wasm.Bytes.write(4n, False{}, Word.zero(64n), m, WA.bits(65544)), kw)

def RWP.or_false_r(b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def RWP.word_or_zero_r(n: Nat, w: Word(n)) -> {Word.or(n, w, Word.zero(n)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          %Equal.sym(Bool, Bool.or(b, False{}), b, RWP.or_false_r(b)) : {WCon{_, Word.or(p, t, Word.zero(p))} == WCon{b, t} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), r => WCon{b, r}, Word.or(p, t, Word.zero(p)), t, RWP.word_or_zero_r(p, t))

def RWP.word_or_zero_l(n: Nat, w: Word(n)) -> {Word.or(n, Word.zero(n), w) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{b, r}, Word.or(p, Word.zero(p), t), t, RWP.word_or_zero_l(p, t))

def RWP.word_or_cat(k: Nat, -m: Nat, a1: Word(k), b1: Word(k), a2: Word(m), b2: Word(m)) ->
  {Word.or(Nat.add(k, m), Sd.Word.cat(k, m, a1, a2), Sd.Word.cat(k, m, b1, b2)) ==
   Sd.Word.cat(k, m, Word.or(k, a1, b1), Word.or(m, a2, b2)) : Word(Nat.add(k, m))}:
  match k:
    case 0n:
      match a1 b1:
        case WNil{} WNil{}: {==}
    case 1n+p:
      match a1 b1:
        case WCon{x, at} WCon{y, bt}:
          Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{Bool.or(x, y), r},
            Word.or(Nat.add(p, m), Sd.Word.cat(p, m, at, a2), Sd.Word.cat(p, m, bt, b2)),
            Sd.Word.cat(p, m, Word.or(p, at, bt), Word.or(m, a2, b2)),
            RWP.word_or_cat(p, m, at, bt, a2, b2))

def RWP.word_or_pad_cat(+k: Nat, +m: Nat, +a: Word(k), +b: Word(m)) ->
  {Word.or(Nat.add(k, m), Sd.Word.pad(k, m, a), Sd.Word.cat(k, m, Word.zero(k), b)) == Sd.Word.cat(k, m, a, b) : Word(Nat.add(k, m))}:
  %Equal.sym(Word(Nat.add(k, m)), Sd.Word.pad(k, m, a), Sd.Word.cat(k, m, a, Word.zero(m)), RP.RP.word_pad_is_cat(k, m, a)) :
    {Word.or(Nat.add(k, m), _, Sd.Word.cat(k, m, Word.zero(k), b)) == Sd.Word.cat(k, m, a, b) : Word(Nat.add(k, m))}
  %Equal.sym(Word(Nat.add(k, m)), Word.or(Nat.add(k, m), Sd.Word.cat(k, m, a, Word.zero(m)), Sd.Word.cat(k, m, Word.zero(k), b)),
    Sd.Word.cat(k, m, Word.or(k, a, Word.zero(k)), Word.or(m, Word.zero(m), b)),
    RWP.word_or_cat(k, m, a, Word.zero(k), Word.zero(m), b)) :
    {_ == Sd.Word.cat(k, m, a, b) : Word(Nat.add(k, m))}
  %Equal.sym(Word(k), Word.or(k, a, Word.zero(k)), a, RWP.word_or_zero_r(k, a)) :
    {Sd.Word.cat(k, m, _, Word.or(m, Word.zero(m), b)) == Sd.Word.cat(k, m, a, b) : Word(Nat.add(k, m))}
  %Equal.sym(Word(m), Word.or(m, Word.zero(m), b), b, RWP.word_or_zero_l(m, b)) :
    {Sd.Word.cat(k, m, a, _) == Sd.Word.cat(k, m, a, b) : Word(Nat.add(k, m))}
  {==}

def RWP.u32_shln8(b: Word(8n)) ->
  {U32.shln(Sd.Byte.to_u32(b), 8n) == U32{Sd.Word.cat(8n, 24n, Word.zero(8n), Sd.Word.pad(8n, 16n, b))} : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def RWP.u32_shln16(b: Word(8n)) ->
  {U32.shln(Sd.Byte.to_u32(b), 16n) == U32{Sd.Word.cat(16n, 16n, Word.zero(16n), Sd.Word.pad(8n, 8n, b))} : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def RWP.u32_shln24(b: Word(8n)) ->
  {U32.shln(Sd.Byte.to_u32(b), 24n) == U32{Sd.Word.cat(24n, 8n, Word.zero(24n), b)} : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def RWP.cat8_pad16(b0: Word(8n), +b1: Word(8n)) ->
  {Sd.Word.cat(8n, 24n, b0, Sd.Word.pad(8n, 16n, b1)) == Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1)) : Word(32n)}:
  match b0:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      match b1:
        case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def RWP.cat16_pad8(b0: Word(8n), b1: Word(8n), +b2: Word(8n)) ->
  {Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1), Sd.Word.pad(8n, 8n, b2)) ==
   Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1, b2))) : Word(32n)}:
  match b0 b1 b2:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def RWP.cat24_assoc(b0: Word(8n), b1: Word(8n), b2: Word(8n), +b3: Word(8n)) ->
  {Sd.Word.cat(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1, b2)), b3) ==
   Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3))) : Word(32n)}:
  match b0 b1 b2:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def RWP.pack_bytes_word(
  +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n)
) -> {U32.or(U32.or(U32.or(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(b1), 8n)), U32.shln(Sd.Byte.to_u32(b2), 16n)), U32.shln(Sd.Byte.to_u32(b3), 24n)) ==
      U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}:
  %Equal.sym(U32, U32.shln(Sd.Byte.to_u32(b1), 8n), U32{Sd.Word.cat(8n, 24n, Word.zero(8n), Sd.Word.pad(8n, 16n, b1))}, RWP.u32_shln8(b1)) :
    {U32.or(U32.or(U32.or(Sd.Byte.to_u32(b0), _), U32.shln(Sd.Byte.to_u32(b2), 16n)), U32.shln(Sd.Byte.to_u32(b3), 24n)) ==
     U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}
  %Equal.sym(Word(32n), Word.or(32n, Sd.Word.pad(8n, 24n, b0), Sd.Word.cat(8n, 24n, Word.zero(8n), Sd.Word.pad(8n, 16n, b1))),
    Sd.Word.cat(8n, 24n, b0, Sd.Word.pad(8n, 16n, b1)),
    RWP.word_or_pad_cat(8n, 24n, b0, Sd.Word.pad(8n, 16n, b1))) :
    {U32.or(U32.or(U32{_}, U32.shln(Sd.Byte.to_u32(b2), 16n)), U32.shln(Sd.Byte.to_u32(b3), 24n)) ==
     U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}
  %Equal.sym(Word(32n), Sd.Word.cat(8n, 24n, b0, Sd.Word.pad(8n, 16n, b1)), Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1)),
    RWP.cat8_pad16(b0, b1)) :
    {U32.or(U32.or(U32{_}, U32.shln(Sd.Byte.to_u32(b2), 16n)), U32.shln(Sd.Byte.to_u32(b3), 24n)) ==
     U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}
  %Equal.sym(U32, U32.shln(Sd.Byte.to_u32(b2), 16n), U32{Sd.Word.cat(16n, 16n, Word.zero(16n), Sd.Word.pad(8n, 8n, b2))}, RWP.u32_shln16(b2)) :
    {U32.or(U32.or(U32{Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1))}, _), U32.shln(Sd.Byte.to_u32(b3), 24n)) ==
     U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}
  %Equal.sym(Word(32n), Word.or(32n, Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1)), Sd.Word.cat(16n, 16n, Word.zero(16n), Sd.Word.pad(8n, 8n, b2))),
    Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1), Sd.Word.pad(8n, 8n, b2)),
    RWP.word_or_pad_cat(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1), Sd.Word.pad(8n, 8n, b2))) :
    {U32.or(U32{_}, U32.shln(Sd.Byte.to_u32(b3), 24n)) ==
     U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}
  %Equal.sym(Word(32n), Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1), Sd.Word.pad(8n, 8n, b2)),
    Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1, b2))),
    RWP.cat16_pad8(b0, b1, b2)) :
    {U32.or(U32{_}, U32.shln(Sd.Byte.to_u32(b3), 24n)) ==
     U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}
  %Equal.sym(U32, U32.shln(Sd.Byte.to_u32(b3), 24n), U32{Sd.Word.cat(24n, 8n, Word.zero(24n), b3)}, RWP.u32_shln24(b3)) :
    {U32.or(U32{Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1, b2)))}, _) ==
     U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}
  %Equal.sym(Word(32n), Word.or(32n, Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1, b2))), Sd.Word.cat(24n, 8n, Word.zero(24n), b3)),
    Sd.Word.cat(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1, b2)), b3),
    RWP.word_or_pad_cat(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1, b2)), b3)) :
    {U32{_} == U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}
  Equal.cong(Word(32n), U32, w => U32{w},
    Sd.Word.cat(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1, b2)), b3),
    Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3))),
    RWP.cat24_assoc(b0, b1, b2, b3))

def RWP.read32_eq(+m: Mm.Wasm.Bytes, +a: U32) ->
  {Ex.Wasm.read32(m, a) ==
   Ex.Wasm.Peek{
     U32.or(U32.or(U32.or(Sd.Byte.to_u32(RWP.get_u32(m, a)),
       U32.shln(Sd.Byte.to_u32(RWP.get_u32(m, U32.add(a, 1))), 8n)),
       U32.shln(Sd.Byte.to_u32(RWP.get_u32(m, U32.add(a, 2))), 16n)),
       U32.shln(Sd.Byte.to_u32(RWP.get_u32(m, U32.add(a, 3))), 24n)), m} : Ex.Wasm.Peek<U32>}:
  +b0 = RWP.get_u32(m, a)
  +b1 = RWP.get_u32(m, U32.add(a, 1))
  +b2 = RWP.get_u32(m, U32.add(a, 2))
  +b3 = RWP.get_u32(m, U32.add(a, 3))
  +v1 = U32.or(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(b1), 8n))
  +v2 = U32.or(v1, U32.shln(Sd.Byte.to_u32(b2), 16n))
  +v3 = U32.or(v2, U32.shln(Sd.Byte.to_u32(b3), 24n))
  %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, a), Ex.Wasm.Peek{b0, m}, RWP.read8_eq(m, a)) :
    {Ex.Wasm.read32.b0(_, a) == Ex.Wasm.Peek{v3, m} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, U32.add(a, 1)), Ex.Wasm.Peek{b1, m}, RWP.read8_eq(m, U32.add(a, 1))) :
    {Ex.Wasm.read32.b1(Sd.Byte.to_u32(b0), _, a) == Ex.Wasm.Peek{v3, m} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, U32.add(a, 2)), Ex.Wasm.Peek{b2, m}, RWP.read8_eq(m, U32.add(a, 2))) :
    {Ex.Wasm.read32.b2(v1, _, a) == Ex.Wasm.Peek{v3, m} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, U32.add(a, 3)), Ex.Wasm.Peek{b3, m}, RWP.read8_eq(m, U32.add(a, 3))) :
    {Ex.Wasm.read32.b3(v2, _) == Ex.Wasm.Peek{v3, m} : Ex.Wasm.Peek<U32>}
  {==}

def RWP.mm_write_succ(
  +p: Nat, +a: Word(64n), m: Mm.Wasm.Bytes, v: Word(8n+Mm.Wasm.Bytes.bits(p))
) -> {Mm.Wasm.Bytes.write(1n+p, False{}, a, m, v) ==
      Mm.Wasm.Bytes.write(p, False{}, Word.inc(64n, a),
        Mm.Wasm.Bytes.set(False{}, a, m, Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), v)),
        Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), v)) : Mm.Wasm.Bytes}:
  match v:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}}}}: {==}

def RWP.mm_write_1(+a: Word(64n), m: Mm.Wasm.Bytes, v: Word(8n)) ->
  {Mm.Wasm.Bytes.write(1n, False{}, a, m, v) == Mm.Wasm.Bytes.set(False{}, a, m, v) : Mm.Wasm.Bytes}:
  match v:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def RWP.high8_high8(w: Word(32n)) ->
  {Sd.Word.high(8n, 16n, Sd.Word.high(8n, 24n, w)) == Sd.Word.high(16n, 16n, w) : Word(16n)}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}}}}: {==}

def RWP.high8_high16(w: Word(32n)) ->
  {Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, w)) == Sd.Word.high(24n, 8n, w) : Word(8n)}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}}}}}}}}}}}}: {==}

def RWP.get_mm_write4(+m: Mm.Wasm.Bytes, +a: U32, +base: Word(64n), +w: Word(32n)) ->
  {RWP.get_u32(Mm.Wasm.Bytes.write(4n, False{}, base, m, w), a) ==
   Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, base))))), Sd.Word.high(24n, 8n, w),
   Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, base)))), Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)),
   Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(Word.inc(64n, base))), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w)),
   Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(base)), Sd.Word.low(8n, 24n, w),
     RWP.get_u32(m, a))))) : Word(8n)}:
  +b0 = Sd.Word.low(8n, 24n, w)
  +h1 = Sd.Word.high(8n, 24n, w)
  +b1 = Sd.Word.low(8n, 16n, h1)
  +h2 = Sd.Word.high(16n, 16n, w)
  +b2 = Sd.Word.low(8n, 8n, h2)
  +b3 = Sd.Word.high(24n, 8n, w)
  +a1 = Word.inc(64n, base)
  +a2 = Word.inc(64n, a1)
  +a3 = Word.inc(64n, a2)
  +m1 = Mm.Wasm.Bytes.set(False{}, base, m, b0)
  +m2 = Mm.Wasm.Bytes.set(False{}, a1, m1, b1)
  +m3 = Mm.Wasm.Bytes.set(False{}, a2, m2, b2)
  +m4 = Mm.Wasm.Bytes.set(False{}, a3, m3, b3)
  +rhs = Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a3)), b3,
         Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a2)), b2,
         Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a1)), b1,
         Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(base)), b0,
           RWP.get_u32(m, a)))))
  %Equal.sym(Mm.Wasm.Bytes, Mm.Wasm.Bytes.write(4n, False{}, base, m, w), Mm.Wasm.Bytes.write(3n, False{}, a1, m1, h1),
    RWP.mm_write_succ(3n, base, m, w)) : {RWP.get_u32(_, a) == rhs : Word(8n)}
  %Equal.sym(Mm.Wasm.Bytes, Mm.Wasm.Bytes.write(3n, False{}, a1, m1, h1), Mm.Wasm.Bytes.write(2n, False{}, a2, m2, Sd.Word.high(8n, 16n, h1)),
    RWP.mm_write_succ(2n, a1, m1, h1)) : {RWP.get_u32(_, a) == rhs : Word(8n)}
  %Equal.sym(Word(16n), Sd.Word.high(8n, 16n, h1), h2, RWP.high8_high8(w)) :
    {RWP.get_u32(Mm.Wasm.Bytes.write(2n, False{}, a2, m2, _), a) == rhs : Word(8n)}
  %Equal.sym(Mm.Wasm.Bytes, Mm.Wasm.Bytes.write(2n, False{}, a2, m2, h2), Mm.Wasm.Bytes.write(1n, False{}, a3, m3, Sd.Word.high(8n, 8n, h2)),
    RWP.mm_write_succ(1n, a2, m2, h2)) : {RWP.get_u32(_, a) == rhs : Word(8n)}
  %Equal.sym(Word(8n), Sd.Word.high(8n, 8n, h2), b3, RWP.high8_high16(w)) :
    {RWP.get_u32(Mm.Wasm.Bytes.write(1n, False{}, a3, m3, _), a) == rhs : Word(8n)}
  %Equal.sym(Mm.Wasm.Bytes, Mm.Wasm.Bytes.write(1n, False{}, a3, m3, b3), m4,
    RWP.mm_write_1(a3, m3, b3)) : {RWP.get_u32(_, a) == rhs : Word(8n)}
  %Equal.sym(Word(8n), RWP.get_u32(m4, a), Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a3)), b3, RWP.get_u32(m3, a)),
    RWP.get_mm_set(m3, a, a3, b3)) : {_ == rhs : Word(8n)}
  %Equal.sym(Word(8n), RWP.get_u32(m3, a), Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a2)), b2, RWP.get_u32(m2, a)),
    RWP.get_mm_set(m2, a, a2, b2)) : {Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a3)), b3, _) == rhs : Word(8n)}
  %Equal.sym(Word(8n), RWP.get_u32(m2, a), Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a1)), b1, RWP.get_u32(m1, a)),
    RWP.get_mm_set(m1, a, a1, b1)) : {Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a3)), b3, Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a2)), b2, _)) == rhs : Word(8n)}
  %Equal.sym(Word(8n), RWP.get_u32(m1, a), Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(base)), b0, RWP.get_u32(m, a)),
    RWP.get_mm_set(m, a, base, b0)) : {Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a3)), b3, Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a2)), b2, Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a1)), b1, _))) == rhs : Word(8n)}
  {==}

def RWP.read32_store_header_0(+m: Mm.Wasm.Bytes, +kw: Word(32n)) ->
  {Ex.Wasm.read32(RWP.store_header(m, kw), 0) == Ex.Wasm.Peek{65544, RWP.store_header(m, kw)} : Ex.Wasm.Peek<U32>}:
  +m2 = Mm.Wasm.Bytes.write(4n, False{}, Word.zero(64n), m, WA.bits(65544))
  +m3 = RWP.store_header(m, kw)
  +g0 = Equal.trans(Word(8n), RWP.get_u32(m3, 0), RWP.get_u32(m2, 0), Sd.Word.low(8n, 24n, WA.bits(65544)),
    RWP.get_mm_write4(m2, 0, Rt.Rt.u64(4, 0), kw), RWP.get_mm_write4(m, 0, Word.zero(64n), WA.bits(65544)))
  +g1 = Equal.trans(Word(8n), RWP.get_u32(m3, 1), RWP.get_u32(m2, 1), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, WA.bits(65544))),
    RWP.get_mm_write4(m2, 1, Rt.Rt.u64(4, 0), kw), RWP.get_mm_write4(m, 1, Word.zero(64n), WA.bits(65544)))
  +g2 = Equal.trans(Word(8n), RWP.get_u32(m3, 2), RWP.get_u32(m2, 2), Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, WA.bits(65544))),
    RWP.get_mm_write4(m2, 2, Rt.Rt.u64(4, 0), kw), RWP.get_mm_write4(m, 2, Word.zero(64n), WA.bits(65544)))
  +g3 = Equal.trans(Word(8n), RWP.get_u32(m3, 3), RWP.get_u32(m2, 3), Sd.Word.high(24n, 8n, WA.bits(65544)),
    RWP.get_mm_write4(m2, 3, Rt.Rt.u64(4, 0), kw), RWP.get_mm_write4(m, 3, Word.zero(64n), WA.bits(65544)))
  %Equal.sym(Ex.Wasm.Peek<U32>, Ex.Wasm.read32(m3, 0),
    Ex.Wasm.Peek{U32.or(U32.or(U32.or(Sd.Byte.to_u32(RWP.get_u32(m3, 0)),
      U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 1)), 8n)),
      U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 2)), 16n)),
      U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 3)), 24n)), m3},
    RWP.read32_eq(m3, 0)) : {_ == Ex.Wasm.Peek{65544, m3} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Word(8n), RWP.get_u32(m3, 0), Sd.Word.low(8n, 24n, WA.bits(65544)), g0) :
    {Ex.Wasm.Peek{U32.or(U32.or(U32.or(Sd.Byte.to_u32(_), U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 1)), 8n)),
      U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 2)), 16n)), U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 3)), 24n)), m3} == Ex.Wasm.Peek{65544, m3} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Word(8n), RWP.get_u32(m3, 1), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, WA.bits(65544))), g1) :
    {Ex.Wasm.Peek{U32.or(U32.or(U32.or(Sd.Byte.to_u32(Sd.Word.low(8n, 24n, WA.bits(65544))), U32.shln(Sd.Byte.to_u32(_), 8n)),
      U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 2)), 16n)), U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 3)), 24n)), m3} == Ex.Wasm.Peek{65544, m3} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Word(8n), RWP.get_u32(m3, 2), Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, WA.bits(65544))), g2) :
    {Ex.Wasm.Peek{U32.or(U32.or(U32.or(Sd.Byte.to_u32(Sd.Word.low(8n, 24n, WA.bits(65544))), U32.shln(Sd.Byte.to_u32(Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, WA.bits(65544)))), 8n)),
      U32.shln(Sd.Byte.to_u32(_), 16n)), U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 3)), 24n)), m3} == Ex.Wasm.Peek{65544, m3} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Word(8n), RWP.get_u32(m3, 3), Sd.Word.high(24n, 8n, WA.bits(65544)), g3) :
    {Ex.Wasm.Peek{U32.or(U32.or(U32.or(Sd.Byte.to_u32(Sd.Word.low(8n, 24n, WA.bits(65544))), U32.shln(Sd.Byte.to_u32(Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, WA.bits(65544)))), 8n)),
      U32.shln(Sd.Byte.to_u32(Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, WA.bits(65544)))), 16n)), U32.shln(Sd.Byte.to_u32(_), 24n)), m3} == Ex.Wasm.Peek{65544, m3} : Ex.Wasm.Peek<U32>}
  {==}

def RWP.word32_split_bytes(+w: Word(32n)) ->
  {Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 24n, w),
   Sd.Word.cat(8n, 16n, Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w)),
   Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)),
     Sd.Word.high(24n, 8n, w)))) == w : Word(32n)}:
  +h2 : {Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)), Sd.Word.high(24n, 8n, w)) == Sd.Word.high(16n, 16n, w) : Word(16n)} =
    (%RWP.high8_high16(w) : {Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)), _) == Sd.Word.high(16n, 16n, w) : Word(16n)}
     RP.RP.word_split_cat(8n, 8n, Sd.Word.high(16n, 16n, w)))
  +h1 : {Sd.Word.cat(8n, 16n, Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w)),
           Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)), Sd.Word.high(24n, 8n, w))) == Sd.Word.high(8n, 24n, w) : Word(24n)} =
    Equal.trans(Word(24n),
      Sd.Word.cat(8n, 16n, Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w)),
        Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)), Sd.Word.high(24n, 8n, w))),
      Sd.Word.cat(8n, 16n, Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w)), Sd.Word.high(16n, 16n, w)),
      Sd.Word.high(8n, 24n, w),
      Equal.cong(Word(16n), Word(24n), r => Sd.Word.cat(8n, 16n, Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w)), r),
        Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)), Sd.Word.high(24n, 8n, w)),
        Sd.Word.high(16n, 16n, w), h2),
      (%RWP.high8_high8(w) : {Sd.Word.cat(8n, 16n, Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w)), _) == Sd.Word.high(8n, 24n, w) : Word(24n)}
       RP.RP.word_split_cat(8n, 16n, Sd.Word.high(8n, 24n, w))))
  Equal.trans(Word(32n),
    Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 24n, w),
      Sd.Word.cat(8n, 16n, Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w)),
      Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)), Sd.Word.high(24n, 8n, w)))),
    Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 24n, w), Sd.Word.high(8n, 24n, w)),
    w,
    Equal.cong(Word(24n), Word(32n), r => Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 24n, w), r),
      Sd.Word.cat(8n, 16n, Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w)),
        Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)), Sd.Word.high(24n, 8n, w))),
      Sd.Word.high(8n, 24n, w), h1),
    RP.RP.word_split_cat(8n, 24n, w))

def RWP.read32_store_header_4(+m: Mm.Wasm.Bytes, +kw: Word(32n)) ->
  {Ex.Wasm.read32(RWP.store_header(m, kw), 4) == Ex.Wasm.Peek{U32{kw}, RWP.store_header(m, kw)} : Ex.Wasm.Peek<U32>}:
  +m2 = Mm.Wasm.Bytes.write(4n, False{}, Word.zero(64n), m, WA.bits(65544))
  +m3 = RWP.store_header(m, kw)
  +b0 = Sd.Word.low(8n, 24n, kw)
  +b1 = Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, kw))
  +b2 = Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, kw))
  +b3 = Sd.Word.high(24n, 8n, kw)
  +g0 = RWP.get_mm_write4(m2, 4, Rt.Rt.u64(4, 0), kw)
  +g1 = RWP.get_mm_write4(m2, 5, Rt.Rt.u64(4, 0), kw)
  +g2 = RWP.get_mm_write4(m2, 6, Rt.Rt.u64(4, 0), kw)
  +g3 = RWP.get_mm_write4(m2, 7, Rt.Rt.u64(4, 0), kw)
  %Equal.sym(Ex.Wasm.Peek<U32>, Ex.Wasm.read32(m3, 4),
    Ex.Wasm.Peek{U32.or(U32.or(U32.or(Sd.Byte.to_u32(RWP.get_u32(m3, 4)),
      U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 5)), 8n)),
      U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 6)), 16n)),
      U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 7)), 24n)), m3},
    RWP.read32_eq(m3, 4)) : {_ == Ex.Wasm.Peek{U32{kw}, m3} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Word(8n), RWP.get_u32(m3, 4), b0, g0) :
    {Ex.Wasm.Peek{U32.or(U32.or(U32.or(Sd.Byte.to_u32(_), U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 5)), 8n)),
      U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 6)), 16n)), U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 7)), 24n)), m3} == Ex.Wasm.Peek{U32{kw}, m3} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Word(8n), RWP.get_u32(m3, 5), b1, g1) :
    {Ex.Wasm.Peek{U32.or(U32.or(U32.or(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(_), 8n)),
      U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 6)), 16n)), U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 7)), 24n)), m3} == Ex.Wasm.Peek{U32{kw}, m3} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Word(8n), RWP.get_u32(m3, 6), b2, g2) :
    {Ex.Wasm.Peek{U32.or(U32.or(U32.or(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(b1), 8n)),
      U32.shln(Sd.Byte.to_u32(_), 16n)), U32.shln(Sd.Byte.to_u32(RWP.get_u32(m3, 7)), 24n)), m3} == Ex.Wasm.Peek{U32{kw}, m3} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Word(8n), RWP.get_u32(m3, 7), b3, g3) :
    {Ex.Wasm.Peek{U32.or(U32.or(U32.or(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(b1), 8n)),
      U32.shln(Sd.Byte.to_u32(b2), 16n)), U32.shln(Sd.Byte.to_u32(_), 24n)), m3} == Ex.Wasm.Peek{U32{kw}, m3} : Ex.Wasm.Peek<U32>}
  %Equal.sym(U32, U32.or(U32.or(U32.or(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(b1), 8n)),
      U32.shln(Sd.Byte.to_u32(b2), 16n)), U32.shln(Sd.Byte.to_u32(b3), 24n)),
    U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))},
    RWP.pack_bytes_word(b0, b1, b2, b3)) : {Ex.Wasm.Peek{_, m3} == Ex.Wasm.Peek{U32{kw}, m3} : Ex.Wasm.Peek<U32>}
  Equal.cong(Word(32n), Ex.Wasm.Peek<U32>, w => Ex.Wasm.Peek{U32{w}, m3},
    Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3))), kw, RWP.word32_split_bytes(kw))

# Disjointness of addresses >= 8 from header [0..7]
def RWP.nat_ne_of_gt(a: Nat, b: Nat, hlt: {Nat.is_lt(b, a) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n: WF.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, hlt)
    case 0n 1n+_: WF.ft({Nat.is_eq(0n, b) == False{} : Bool}, hlt)
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: RWP.nat_ne_of_gt(ap, bp, hlt)

def RWP.u32_ne_of_lt_clean(+a: U32, +b: U32, hlt: {Nat.is_lt(U32.to_nat(b), U32.to_nat(a)) == True{} : Bool}) ->
  {U32.is_eq(a, b) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(a, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), False{},
    WWr.u32.eq.nat(a, b), RWP.nat_ne_of_gt(U32.to_nat(a), U32.to_nat(b), hlt))

def RWP.get_store_header_ge8(
  +m: Mm.Wasm.Bytes, +kw: Word(32n), +a: U32,
  +hge: {Nat.is_le(8n, U32.to_nat(a)) == True{} : Bool}
) -> {RWP.get_u32(RWP.store_header(m, kw), a) == RWP.get_u32(m, a) : Word(8n)}:
  +m2 = Mm.Wasm.Bytes.write(4n, False{}, Word.zero(64n), m, WA.bits(65544))
  +m3 = RWP.store_header(m, kw)
  +n0 = RWP.u32_ne_of_lt_clean(a, 0, RWP.lt_le_trans(0n, 8n, U32.to_nat(a), {==}, hge))
  +n1 = RWP.u32_ne_of_lt_clean(a, 1, RWP.lt_le_trans(1n, 8n, U32.to_nat(a), {==}, hge))
  +n2 = RWP.u32_ne_of_lt_clean(a, 2, RWP.lt_le_trans(2n, 8n, U32.to_nat(a), {==}, hge))
  +n3 = RWP.u32_ne_of_lt_clean(a, 3, RWP.lt_le_trans(3n, 8n, U32.to_nat(a), {==}, hge))
  +n4 = RWP.u32_ne_of_lt_clean(a, 4, RWP.lt_le_trans(4n, 8n, U32.to_nat(a), {==}, hge))
  +n5 = RWP.u32_ne_of_lt_clean(a, 5, RWP.lt_le_trans(5n, 8n, U32.to_nat(a), {==}, hge))
  +n6 = RWP.u32_ne_of_lt_clean(a, 6, RWP.lt_le_trans(6n, 8n, U32.to_nat(a), {==}, hge))
  +n7 = RWP.u32_ne_of_lt_clean(a, 7, RWP.lt_le_trans(7n, 8n, U32.to_nat(a), {==}, hge))
  +h_hi : {RWP.get_u32(m3, a) == RWP.get_u32(m2, a) : Word(8n)} =
    (%Equal.sym(Word(8n), RWP.get_u32(m3, a),
       Bool.pick(Word(8n), U32.is_eq(a, 7), Sd.Word.high(24n, 8n, kw),
       Bool.pick(Word(8n), U32.is_eq(a, 6), Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, kw)),
       Bool.pick(Word(8n), U32.is_eq(a, 5), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, kw)),
       Bool.pick(Word(8n), U32.is_eq(a, 4), Sd.Word.low(8n, 24n, kw), RWP.get_u32(m2, a))))),
       RWP.get_mm_write4(m2, a, Rt.Rt.u64(4, 0), kw)) : {_ == RWP.get_u32(m2, a) : Word(8n)}
     %Equal.sym(Bool, U32.is_eq(a, 7), False{}, n7) : {Bool.pick(Word(8n), _, Sd.Word.high(24n, 8n, kw), Bool.pick(Word(8n), U32.is_eq(a, 6), Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, kw)), Bool.pick(Word(8n), U32.is_eq(a, 5), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, kw)), Bool.pick(Word(8n), U32.is_eq(a, 4), Sd.Word.low(8n, 24n, kw), RWP.get_u32(m2, a))))) == RWP.get_u32(m2, a) : Word(8n)}
     %Equal.sym(Bool, U32.is_eq(a, 6), False{}, n6) : {Bool.pick(Word(8n), _, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, kw)), Bool.pick(Word(8n), U32.is_eq(a, 5), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, kw)), Bool.pick(Word(8n), U32.is_eq(a, 4), Sd.Word.low(8n, 24n, kw), RWP.get_u32(m2, a)))) == RWP.get_u32(m2, a) : Word(8n)}
     %Equal.sym(Bool, U32.is_eq(a, 5), False{}, n5) : {Bool.pick(Word(8n), _, Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, kw)), Bool.pick(Word(8n), U32.is_eq(a, 4), Sd.Word.low(8n, 24n, kw), RWP.get_u32(m2, a))) == RWP.get_u32(m2, a) : Word(8n)}
     %Equal.sym(Bool, U32.is_eq(a, 4), False{}, n4) : {Bool.pick(Word(8n), _, Sd.Word.low(8n, 24n, kw), RWP.get_u32(m2, a)) == RWP.get_u32(m2, a) : Word(8n)}
     {==})
  +h_lo : {RWP.get_u32(m2, a) == RWP.get_u32(m, a) : Word(8n)} =
    (%Equal.sym(Word(8n), RWP.get_u32(m2, a),
       Bool.pick(Word(8n), U32.is_eq(a, 3), Sd.Word.high(24n, 8n, WA.bits(65544)),
       Bool.pick(Word(8n), U32.is_eq(a, 2), Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, WA.bits(65544))),
       Bool.pick(Word(8n), U32.is_eq(a, 1), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, WA.bits(65544))),
       Bool.pick(Word(8n), U32.is_eq(a, 0), Sd.Word.low(8n, 24n, WA.bits(65544)), RWP.get_u32(m, a))))),
       RWP.get_mm_write4(m, a, Word.zero(64n), WA.bits(65544))) : {_ == RWP.get_u32(m, a) : Word(8n)}
     %Equal.sym(Bool, U32.is_eq(a, 3), False{}, n3) : {Bool.pick(Word(8n), _, Sd.Word.high(24n, 8n, WA.bits(65544)), Bool.pick(Word(8n), U32.is_eq(a, 2), Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, WA.bits(65544))), Bool.pick(Word(8n), U32.is_eq(a, 1), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, WA.bits(65544))), Bool.pick(Word(8n), U32.is_eq(a, 0), Sd.Word.low(8n, 24n, WA.bits(65544)), RWP.get_u32(m, a))))) == RWP.get_u32(m, a) : Word(8n)}
     %Equal.sym(Bool, U32.is_eq(a, 2), False{}, n2) : {Bool.pick(Word(8n), _, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, WA.bits(65544))), Bool.pick(Word(8n), U32.is_eq(a, 1), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, WA.bits(65544))), Bool.pick(Word(8n), U32.is_eq(a, 0), Sd.Word.low(8n, 24n, WA.bits(65544)), RWP.get_u32(m, a)))) == RWP.get_u32(m, a) : Word(8n)}
     %Equal.sym(Bool, U32.is_eq(a, 1), False{}, n1) : {Bool.pick(Word(8n), _, Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, WA.bits(65544))), Bool.pick(Word(8n), U32.is_eq(a, 0), Sd.Word.low(8n, 24n, WA.bits(65544)), RWP.get_u32(m, a))) == RWP.get_u32(m, a) : Word(8n)}
     %Equal.sym(Bool, U32.is_eq(a, 0), False{}, n0) : {Bool.pick(Word(8n), _, Sd.Word.low(8n, 24n, WA.bits(65544)), RWP.get_u32(m, a)) == RWP.get_u32(m, a) : Word(8n)}
     {==})
  Equal.trans(Word(8n), RWP.get_u32(m3, a), RWP.get_u32(m2, a), RWP.get_u32(m, a), h_hi, h_lo)

def RWP.le_add_2(+x: Nat, +y: Nat) -> {Nat.is_le(2n+x, Nat.add(x, 2n+y)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(x, 2n+y), Nat.add(2n+y, x), WA.add.comm(x, 2n+y)) : {Nat.is_le(2n+x, _) == True{} : Bool}
  RWP.le_add_l(y, x)

# Reading bytes from m after store_header equals reading from m when range >= 8 and no wrap (under abstract T = 2^32)
def RWP.read_bytes_store_header(
  n: Nat, +m: Mm.Wasm.Bytes, +kw: Word(32n), +a: U32, +T: Nat,
  +hones: {1n+Word.to_nat(32n, WWr.ones(32n)) == T : Nat},
  +hge: {Nat.is_le(8n, U32.to_nat(a)) == True{} : Bool},
  +hbd: {Nat.is_le(Nat.add(U32.to_nat(a), n), T) == True{} : Bool}
) -> {Ex.Wasm.read.bytes(n, RWP.store_header(m, kw), a) == Ex.Wasm.read.bytes(n, m, a) : List<&2, Word(8n)>}:
  match n:
    case 0n: {==}
    case 1n+0n:
      +m3 = RWP.store_header(m, kw)
      %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m3, a), Ex.Wasm.Peek{RWP.get_u32(m3, a), m3}, RWP.read8_eq(m3, a)) :
        {Ex.Wasm.read.bytes.of(_, m2 => Nil{}) == Ex.Wasm.read.bytes(1n, m, a) : List<&2, Word(8n)>}
      %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, a), Ex.Wasm.Peek{RWP.get_u32(m, a), m}, RWP.read8_eq(m, a)) :
        {Con{RWP.get_u32(m3, a), Nil{}} == Ex.Wasm.read.bytes.of(_, m2 => Nil{}) : List<&2, Word(8n)>}
      Equal.cong(Word(8n), List<&2, Word(8n)>, b => Con{b, Nil{}}, RWP.get_u32(m3, a), RWP.get_u32(m, a), RWP.get_store_header_ge8(m, kw, a, hge))
    case 1n+(1n+(+q)):
      +m3 = RWP.store_header(m, kw)
      %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m3, a), Ex.Wasm.Peek{RWP.get_u32(m3, a), m3}, RWP.read8_eq(m3, a)) :
        {Ex.Wasm.read.bytes.of(_, m2 => Ex.Wasm.read.bytes(1n+q, m2, U32.inc(a))) == Ex.Wasm.read.bytes(2n+q, m, a) : List<&2, Word(8n)>}
      %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, a), Ex.Wasm.Peek{RWP.get_u32(m, a), m}, RWP.read8_eq(m, a)) :
        {Con{RWP.get_u32(m3, a), Ex.Wasm.read.bytes(1n+q, m3, U32.inc(a))} == Ex.Wasm.read.bytes.of(_, m2 => Ex.Wasm.read.bytes(1n+q, m2, U32.inc(a))) : List<&2, Word(8n)>}
      %Equal.sym(Word(8n), RWP.get_u32(m3, a), RWP.get_u32(m, a), RWP.get_store_header_ge8(m, kw, a, hge)) :
        {Con{_, Ex.Wasm.read.bytes(1n+q, m3, U32.inc(a))} == Con{RWP.get_u32(m, a), Ex.Wasm.read.bytes(1n+q, m, U32.inc(a))} : List<&2, Word(8n)>}
      +hlt1 : {Nat.is_lt(1n+U32.to_nat(a), T) == True{} : Bool} =
        (%Equal.sym(Bool, Nat.is_lt(1n+U32.to_nat(a), T), Nat.is_le(2n+U32.to_nat(a), T), WWr.lt.le1(1n+U32.to_nat(a), T)) : {_ == True{} : Bool}
         RWP.le_trans(2n+U32.to_nat(a), Nat.add(U32.to_nat(a), 2n+q), T, RWP.le_add_2(U32.to_nat(a), q), hbd))
      +hinc = RWP.u32_inc_nat(a, T, hones, hlt1)
      +hge_next : {Nat.is_le(8n, U32.to_nat(U32.inc(a))) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), hinc) : {Nat.is_le(8n, _) == True{} : Bool}
         RWP.le_succ_r(8n, U32.to_nat(a), hge))
      +hbd_next : {Nat.is_le(Nat.add(U32.to_nat(U32.inc(a)), 1n+q), T) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), hinc) : {Nat.is_le(Nat.add(_, 1n+q), T) == True{} : Bool}
         %WA.add.succ(U32.to_nat(a), 1n+q) : {Nat.is_le(_, T) == True{} : Bool}
         hbd)
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, rest => Con{RWP.get_u32(m, a), rest},
        Ex.Wasm.read.bytes(1n+q, m3, U32.inc(a)), Ex.Wasm.read.bytes(1n+q, m, U32.inc(a)),
        RWP.read_bytes_store_header(1n+q, m, kw, U32.inc(a), T, hones, hge_next, hbd_next))

# Writing xs starting at start > a does not affect address a
def RWP.get_write_bytes_gt(
  xs: List<&2, Word(8n)>, +start: U32, +a: U32, +m: Mm.Wasm.Bytes, +T: Nat,
  +hones: {1n+Word.to_nat(32n, WWr.ones(32n)) == T : Nat},
  +hlt: {Nat.is_lt(U32.to_nat(a), U32.to_nat(start)) == True{} : Bool},
  +hbd: {Nat.is_le(Nat.add(U32.to_nat(start), List.length(&2, Word(8n), xs)), T) == True{} : Bool}
) -> {RWP.get_u32(Ex.Wasm.write.bytes(xs, start, m), a) == RWP.get_u32(m, a) : Word(8n)}:
  match xs:
    case Nil{}: {==}
    case Con{+x, Nil{}}:
      +hne : {U32.is_eq(a, start) == False{} : Bool} =
        Equal.trans(Bool, U32.is_eq(a, start), Nat.is_eq(U32.to_nat(a), U32.to_nat(start)), False{},
          WWr.u32.eq.nat(a, start), RWP.lt_ne_nat(U32.to_nat(a), U32.to_nat(start), hlt))
      RWP.get_write8_other(m, a, start, x, hne)
    case Con{+x, Con{+y, +rest2}}:
      +hne : {U32.is_eq(a, start) == False{} : Bool} =
        Equal.trans(Bool, U32.is_eq(a, start), Nat.is_eq(U32.to_nat(a), U32.to_nat(start)), False{},
          WWr.u32.eq.nat(a, start), RWP.lt_ne_nat(U32.to_nat(a), U32.to_nat(start), hlt))
      +m1 = Ex.Wasm.write8(m, start, x)
      +h1 = RWP.get_write8_other(m, a, start, x, hne)
      +hlt1 : {Nat.is_lt(1n+U32.to_nat(start), T) == True{} : Bool} =
        (%Equal.sym(Bool, Nat.is_lt(1n+U32.to_nat(start), T), Nat.is_le(2n+U32.to_nat(start), T), WWr.lt.le1(1n+U32.to_nat(start), T)) : {_ == True{} : Bool}
         RWP.le_trans(2n+U32.to_nat(start), Nat.add(U32.to_nat(start), 2n+List.length(&2, Word(8n), rest2)), T,
           RWP.le_add_2(U32.to_nat(start), List.length(&2, Word(8n), rest2)), hbd))
      +hinc = RWP.u32_inc_nat(start, T, hones, hlt1)
      +hlt_next : {Nat.is_lt(U32.to_nat(a), U32.to_nat(U32.inc(start))) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), hinc) : {Nat.is_lt(U32.to_nat(a), _) == True{} : Bool}
         %Equal.sym(Bool, Nat.is_lt(U32.to_nat(a), 1n+U32.to_nat(start)), Nat.is_le(1n+U32.to_nat(a), 1n+U32.to_nat(start)), WWr.lt.le1(U32.to_nat(a), 1n+U32.to_nat(start))) : {_ == True{} : Bool}
         RWP.le_succ_r(1n+U32.to_nat(a), U32.to_nat(start),
           (%WWr.lt.le1(U32.to_nat(a), U32.to_nat(start)) : {_ == True{} : Bool}; hlt)))
      +hbd_next : {Nat.is_le(Nat.add(U32.to_nat(U32.inc(start)), 1n+List.length(&2, Word(8n), rest2)), T) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), hinc) : {Nat.is_le(Nat.add(_, 1n+List.length(&2, Word(8n), rest2)), T) == True{} : Bool}
         %WA.add.succ(U32.to_nat(start), 1n+List.length(&2, Word(8n), rest2)) : {Nat.is_le(_, T) == True{} : Bool}
         hbd)
      Equal.trans(Word(8n),
        RWP.get_u32(Ex.Wasm.write.bytes(Con{y, rest2}, U32.inc(start), m1), a),
        RWP.get_u32(m1, a), RWP.get_u32(m, a),
        RWP.get_write_bytes_gt(Con{y, rest2}, U32.inc(start), a, m1, T, hones, hlt_next, hbd_next), h1)

# Round-trip: reading back write.bytes(xs, a, m) gives xs whenever a + len(xs) <= T = 2^32
def RWP.read_after_write_bytes(
  xs: List<&2, Word(8n)>, +a: U32, +m: Mm.Wasm.Bytes, +T: Nat,
  +hones: {1n+Word.to_nat(32n, WWr.ones(32n)) == T : Nat},
  +hbd: {Nat.is_le(Nat.add(U32.to_nat(a), List.length(&2, Word(8n), xs)), T) == True{} : Bool}
) -> {Ex.Wasm.read.bytes(List.length(&2, Word(8n), xs), Ex.Wasm.write.bytes(xs, a, m), a) == xs : List<&2, Word(8n)>}:
  match xs:
    case Nil{}: {==}
    case Con{+x, Nil{}}:
      +m1 = Ex.Wasm.write8(m, a, x)
      %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m1, a), Ex.Wasm.Peek{RWP.get_u32(m1, a), m1}, RWP.read8_eq(m1, a)) :
        {Ex.Wasm.read.bytes.of(_, m3 => Nil{}) == Con{x, Nil{}} : List<&2, Word(8n)>}
      Equal.cong(Word(8n), List<&2, Word(8n)>, b => Con{b, Nil{}}, RWP.get_u32(m1, a), x, RWP.get_write8_same(m, a, x))
    case Con{+x, Con{+y, +rest2}}:
      +m1 = Ex.Wasm.write8(m, a, x)
      +m2 = Ex.Wasm.write.bytes(Con{y, rest2}, U32.inc(a), m1)
      %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m2, a), Ex.Wasm.Peek{RWP.get_u32(m2, a), m2}, RWP.read8_eq(m2, a)) :
        {Ex.Wasm.read.bytes.of(_, m3 => Ex.Wasm.read.bytes(1n+List.length(&2, Word(8n), rest2), m3, U32.inc(a))) == Con{x, Con{y, rest2}} : List<&2, Word(8n)>}
      +hlt1 : {Nat.is_lt(1n+U32.to_nat(a), T) == True{} : Bool} =
        (%Equal.sym(Bool, Nat.is_lt(1n+U32.to_nat(a), T), Nat.is_le(2n+U32.to_nat(a), T), WWr.lt.le1(1n+U32.to_nat(a), T)) : {_ == True{} : Bool}
         RWP.le_trans(2n+U32.to_nat(a), Nat.add(U32.to_nat(a), 2n+List.length(&2, Word(8n), rest2)), T,
           RWP.le_add_2(U32.to_nat(a), List.length(&2, Word(8n), rest2)), hbd))
      +hinc = RWP.u32_inc_nat(a, T, hones, hlt1)
      +hlt_a : {Nat.is_lt(U32.to_nat(a), U32.to_nat(U32.inc(a))) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), hinc) : {Nat.is_lt(U32.to_nat(a), _) == True{} : Bool}
         %Equal.sym(Bool, Nat.is_lt(U32.to_nat(a), 1n+U32.to_nat(a)), Nat.is_le(1n+U32.to_nat(a), 1n+U32.to_nat(a)), WWr.lt.le1(U32.to_nat(a), 1n+U32.to_nat(a))) : {_ == True{} : Bool}
         RWP.le_refl(1n+U32.to_nat(a)))
      +hbd_next : {Nat.is_le(Nat.add(U32.to_nat(U32.inc(a)), 1n+List.length(&2, Word(8n), rest2)), T) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), hinc) : {Nat.is_le(Nat.add(_, 1n+List.length(&2, Word(8n), rest2)), T) == True{} : Bool}
         %WA.add.succ(U32.to_nat(a), 1n+List.length(&2, Word(8n), rest2)) : {Nat.is_le(_, T) == True{} : Bool}
         hbd)
      +hhead : {RWP.get_u32(m2, a) == x : Word(8n)} =
        Equal.trans(Word(8n), RWP.get_u32(m2, a), RWP.get_u32(m1, a), x,
          RWP.get_write_bytes_gt(Con{y, rest2}, U32.inc(a), a, m1, T, hones, hlt_a, hbd_next),
          RWP.get_write8_same(m, a, x))
      %Equal.sym(Word(8n), RWP.get_u32(m2, a), x, hhead) :
        {Con{_, Ex.Wasm.read.bytes(1n+List.length(&2, Word(8n), rest2), m2, U32.inc(a))} == Con{x, Con{y, rest2}} : List<&2, Word(8n)>}
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, r => Con{x, r},
        Ex.Wasm.read.bytes(1n+List.length(&2, Word(8n), rest2), m2, U32.inc(a)),
        Con{y, rest2},
        RWP.read_after_write_bytes(Con{y, rest2}, U32.inc(a), m1, T, hones, hbd_next))


# Section 4: Arithmetic of host_alloc, rt_alloc, grow32, Mem.fits, and Program.need
# ---------------------------------------------------------------------------------

# Nat multiplication and dn/hn identities
def RWP.add_self(x: Nat) -> {Nat.add(x, x) == Nat.double(x) : Nat}:
  match x:
    case 0n: {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), WA.add.succ(p, p)) : {1n+_ == Nat.double(1n+p) : Nat}
      Equal.cong(Nat, Nat, z => 2n+z, Nat.add(p, p), Nat.double(p), RWP.add_self(p))

def RWP.mul_add_l(a: Nat, +b: Nat, +y: Nat) -> {Nat.mul(Nat.add(a, b), y) == Nat.add(Nat.mul(a, y), Nat.mul(b, y)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+(+ap):
      %Equal.sym(Nat, Nat.mul(Nat.add(ap, b), y), Nat.add(Nat.mul(ap, y), Nat.mul(b, y)), RWP.mul_add_l(ap, b, y)) :
        {Nat.add(y, _) == Nat.add(Nat.add(y, Nat.mul(ap, y)), Nat.mul(b, y)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(y, Nat.mul(ap, y)), Nat.mul(b, y)), Nat.add(y, Nat.add(Nat.mul(ap, y), Nat.mul(b, y))),
        WA.add.assoc(y, Nat.mul(ap, y), Nat.mul(b, y)))

def RWP.mul_double_l(+x: Nat, +y: Nat) -> {Nat.mul(Nat.double(x), y) == Nat.double(Nat.mul(x, y)) : Nat}:
  %RWP.add_self(x) : {Nat.mul(_, y) == Nat.double(Nat.mul(x, y)) : Nat}
  %Equal.sym(Nat, Nat.mul(Nat.add(x, x), y), Nat.add(Nat.mul(x, y), Nat.mul(x, y)), RWP.mul_add_l(x, x, y)) :
    {_ == Nat.double(Nat.mul(x, y)) : Nat}
  RWP.add_self(Nat.mul(x, y))

def RWP.mul_dn(k: Nat, +y: Nat) -> {Nat.mul(WWr.dn(k, 1n), y) == WWr.dn(k, y) : Nat}:
  match k:
    case 0n: WA.add.zero(y)
    case 1n+(+kp):
      Equal.trans(Nat, Nat.mul(Nat.double(WWr.dn(kp, 1n)), y), Nat.double(Nat.mul(WWr.dn(kp, 1n), y)), Nat.double(WWr.dn(kp, y)),
        RWP.mul_double_l(WWr.dn(kp, 1n), y),
        Equal.cong(Nat, Nat, z => Nat.double(z), Nat.mul(WWr.dn(kp, 1n), y), WWr.dn(kp, y), RWP.mul_dn(kp, y)))

def RWP.dn_add(k: Nat, +a: Nat, +b: Nat) -> {WWr.dn(k, Nat.add(a, b)) == Nat.add(WWr.dn(k, a), WWr.dn(k, b)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+(+kp):
      Equal.trans(Nat, Nat.double(WWr.dn(kp, Nat.add(a, b))), Nat.double(Nat.add(WWr.dn(kp, a), WWr.dn(kp, b))),
        Nat.add(Nat.double(WWr.dn(kp, a)), Nat.double(WWr.dn(kp, b))),
        Equal.cong(Nat, Nat, z => Nat.double(z), WWr.dn(kp, Nat.add(a, b)), Nat.add(WWr.dn(kp, a), WWr.dn(kp, b)), RWP.dn_add(kp, a, b)),
        WA.double.add(WWr.dn(kp, a), WWr.dn(kp, b)))

def RWP.le_double(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: WF.ft({Nat.is_le(Nat.double(a), 0n) == True{} : Bool}, h)
    case 1n+ap 1n+bp: RWP.le_double(ap, bp, h)

def RWP.dn_le(k: Nat, +a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(WWr.dn(k, a), WWr.dn(k, b)) == True{} : Bool}:
  match k:
    case 0n: h
    case 1n+(+kp): RWP.le_double(WWr.dn(kp, a), WWr.dn(kp, b), RWP.dn_le(kp, a, b, h))

def RWP.double_half_le(x: Nat) -> {Nat.is_le(Nat.double(WWr.half(x)), x) == True{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+0n: {==}
    case 1n+(1n+q): RWP.double_half_le(q)

def RWP.dn_hn_le(k: Nat, +x: Nat) -> {Nat.is_le(WWr.dn(k, WWr.hn(k, x)), x) == True{} : Bool}:
  match k:
    case 0n: RWP.le_refl(x)
    case 1n+(+kp):
      RWP.le_trans(Nat.double(WWr.dn(kp, WWr.half(WWr.hn(kp, x)))), WWr.dn(kp, WWr.hn(kp, x)), x,
        (%WWr.dn.double(kp, WWr.half(WWr.hn(kp, x))) : {Nat.is_le(_, WWr.dn(kp, WWr.hn(kp, x))) == True{} : Bool}
         RWP.dn_le(kp, Nat.double(WWr.half(WWr.hn(kp, x))), WWr.hn(kp, x), RWP.double_half_le(WWr.hn(kp, x)))),
        RWP.dn_hn_le(kp, x))

def RWP.dn_hn_upper(+k: Nat, +x: Nat) -> {Nat.is_lt(x, WWr.dn(k, 1n+WWr.hn(k, x))) == True{} : Bool}:
  %WWr.hn.lt(k, x, 1n+WWr.hn(k, x)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(WWr.hn(k, x), 1n+WWr.hn(k, x)), Nat.is_le(1n+WWr.hn(k, x), 1n+WWr.hn(k, x)),
    WWr.lt.le1(WWr.hn(k, x), 1n+WWr.hn(k, x))) : {_ == True{} : Bool}
  RWP.le_refl(1n+WWr.hn(k, x))

def RWP.add_le_cancel(c: Nat, +x: Nat, +y: Nat, h: {Nat.is_le(Nat.add(c, x), Nat.add(c, y)) == True{} : Bool}) ->
  {Nat.is_le(x, y) == True{} : Bool}:
  %WWr.add.le(c, x, y) : {_ == True{} : Bool}
  h

# Rounding up to multiple of 2^k: x <= dn(k, hn(k, x + (2^k - 1)))
def RWP.round_up_ge(+k: Nat, +x: Nat, +mask: Nat, hpow: {1n+mask == WWr.dn(k, 1n) : Nat}) ->
  {Nat.is_le(x, WWr.dn(k, WWr.hn(k, Nat.add(x, mask)))) == True{} : Bool}:
  +y = Nat.add(x, mask)
  +hlt : {Nat.is_lt(y, WWr.dn(k, 1n+WWr.hn(k, y))) == True{} : Bool} = RWP.dn_hn_upper(k, y)
  +hle1 : {Nat.is_le(1n+y, WWr.dn(k, 1n+WWr.hn(k, y))) == True{} : Bool} =
    (%WWr.lt.le1(y, WWr.dn(k, 1n+WWr.hn(k, y))) : {_ == True{} : Bool}; hlt)
  +h_lhs : {Nat.add(WWr.dn(k, 1n), x) == 1n+y : Nat} =
    (%hpow : {Nat.add(_, x) == 1n+Nat.add(x, mask) : Nat}
     Equal.cong(Nat, Nat, z => 1n+z, Nat.add(mask, x), Nat.add(x, mask), WA.add.comm(mask, x)))
  +h_rhs : {WWr.dn(k, 1n+WWr.hn(k, y)) == Nat.add(WWr.dn(k, 1n), WWr.dn(k, WWr.hn(k, y))) : Nat} =
    RWP.dn_add(k, 1n, WWr.hn(k, y))
  RWP.add_le_cancel(WWr.dn(k, 1n), x, WWr.dn(k, WWr.hn(k, y)),
    (%Equal.sym(Nat, Nat.add(WWr.dn(k, 1n), x), 1n+y, h_lhs) : {Nat.is_le(_, Nat.add(WWr.dn(k, 1n), WWr.dn(k, WWr.hn(k, y)))) == True{} : Bool}
     %h_rhs : {Nat.is_le(1n+y, _) == True{} : Bool}
     hle1))

# If x <= dn(k, b) and 1 + mask = dn(k, 1), then hn(k, x + mask) <= b
def RWP.round_up_le(+k: Nat, +x: Nat, +b: Nat, +mask: Nat,
  hpow: {1n+mask == WWr.dn(k, 1n) : Nat},
  hle: {Nat.is_le(x, WWr.dn(k, b)) == True{} : Bool}
) -> {Nat.is_le(WWr.hn(k, Nat.add(x, mask)), b) == True{} : Bool}:
  +h1 : {Nat.is_le(1n+Nat.add(x, mask), WWr.dn(k, 1n+b)) == True{} : Bool} =
    (%Equal.sym(Nat, WWr.dn(k, 1n+b), Nat.add(WWr.dn(k, 1n), WWr.dn(k, b)), RWP.dn_add(k, 1n, b)) : {Nat.is_le(1n+Nat.add(x, mask), _) == True{} : Bool}
     %hpow : {Nat.is_le(1n+Nat.add(x, mask), Nat.add(_, WWr.dn(k, b))) == True{} : Bool}
     %Equal.sym(Nat, Nat.add(x, mask), Nat.add(mask, x), WA.add.comm(x, mask)) : {Nat.is_le(1n+_, 1n+Nat.add(mask, WWr.dn(k, b))) == True{} : Bool}
     %Equal.sym(Bool, Nat.is_le(Nat.add(mask, x), Nat.add(mask, WWr.dn(k, b))), Nat.is_le(x, WWr.dn(k, b)), WWr.add.le(mask, x, WWr.dn(k, b))) : {_ == True{} : Bool}
     hle)
  +h2 : {Nat.is_lt(Nat.add(x, mask), WWr.dn(k, 1n+b)) == True{} : Bool} =
    (%Equal.sym(Bool, Nat.is_lt(Nat.add(x, mask), WWr.dn(k, 1n+b)), Nat.is_le(1n+Nat.add(x, mask), WWr.dn(k, 1n+b)),
       WWr.lt.le1(Nat.add(x, mask), WWr.dn(k, 1n+b))) : {_ == True{} : Bool}; h1)
  +h3 : {Nat.is_lt(WWr.hn(k, Nat.add(x, mask)), 1n+b) == True{} : Bool} =
    (%Equal.sym(Bool, Nat.is_lt(WWr.hn(k, Nat.add(x, mask)), 1n+b), Nat.is_lt(Nat.add(x, mask), WWr.dn(k, 1n+b)),
       WWr.hn.lt(k, Nat.add(x, mask), 1n+b)) : {_ == True{} : Bool}; h2)
  %WWr.lt.le1(WWr.hn(k, Nat.add(x, mask)), 1n+b) : {_ == True{} : Bool}
  h3

# Bit-width predicate: fits_bits(k, n, w) holds iff bits >= k of w are all zero
def RWP.fits_bits(k: Nat, +n: Nat, w: Word(n)) -> Bool:
  match k n:
    case 0n _: Cmp.is_eq(Word.cmp(n, w, Word.zero(n)))
    case 1n+_ 0n: True{}
    case 1n+kp 1n+np:
      match w:
        case WCon{_, t}: RWP.fits_bits(kp, np, t)

def RWP.word_cmp_zero_refl(n: Nat) -> {Word.cmp(n, Word.zero(n), Word.zero(n)) == EQ{} : Cmp}:
  match n:
    case 0n: {==}
    case 1n+np:
      %Equal.sym(Cmp, Word.cmp(np, Word.zero(np), Word.zero(np)), EQ{}, RWP.word_cmp_zero_refl(np)) :
        {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
      {==}

def RWP.fits_zero(k: Nat, n: Nat) -> {RWP.fits_bits(k, n, Word.zero(n)) == True{} : Bool}:
  match k n:
    case 0n _:
      %Equal.sym(Cmp, Word.cmp(n, Word.zero(n), Word.zero(n)), EQ{}, RWP.word_cmp_zero_refl(n)) :
        {Cmp.is_eq(_) == True{} : Bool}
      {==}
    case 1n+_ 0n: {==}
    case 1n+kp 1n+np: RWP.fits_zero(kp, np)

def RWP.fits_pad(k: Nat, +m: Nat, w: Word(k)) -> {RWP.fits_bits(k, Nat.add(k, m), Sd.Word.pad(k, m, w)) == True{} : Bool}:
  match k:
    case 0n:
      match w:
        case WNil{}: RWP.fits_zero(0n, m)
    case 1n+kp:
      match w:
        case WCon{_, t}: RWP.fits_pad(kp, m, t)

def RWP.fits_to_pad(k: Nat, +m: Nat, w: Word(Nat.add(k, m)),
  h: {RWP.fits_bits(k, Nat.add(k, m), w) == True{} : Bool}
) -> {w == Sd.Word.pad(k, m, Sd.Word.low(k, m, w)) : Word(Nat.add(k, m))}:
  match k:
    case 0n: WF.Word.cmp_eq(m, w, Word.zero(m), h)
    case 1n+kp:
      match w:
        case WCon{b, t}:
          Equal.cong(Word(Nat.add(kp, m)), Word(1n+Nat.add(kp, m)), r => WCon{b, r},
            t, Sd.Word.pad(kp, m, Sd.Word.low(kp, m, t)), RWP.fits_to_pad(kp, m, t, h))

def RWP.word_tail(+n: Nat, w: Word(1n+n)) -> Word(n):
  match w:
    case WCon{_, t}: t

def RWP.fits_mono(k: Nat, n: Nat, w: Word(n), h: {RWP.fits_bits(k, n, w) == True{} : Bool}) ->
  {RWP.fits_bits(1n+k, n, w) == True{} : Bool}:
  match k n:
    case 0n 0n: {==}
    case 0n 1n+(+np):
      match w:
        case WCon{+b, +t}:
          +hw : {WCon{b, t} == Word.zero(1n+np) : Word(1n+np)} = WF.Word.cmp_eq(1n+np, WCon{b, t}, Word.zero(1n+np), h)
          +ht : {t == Word.zero(np) : Word(np)} =
            Equal.cong(Word(1n+np), Word(np), z => RWP.word_tail(np, z), WCon{b, t}, Word.zero(1n+np), hw)
          %Equal.sym(Word(np), t, Word.zero(np), ht) : {RWP.fits_bits(0n, np, _) == True{} : Bool}
          RWP.fits_zero(0n, np)
    case 1n+_ 0n: {==}
    case 1n+kp 1n+np:
      match w:
        case WCon{_, t}: RWP.fits_mono(kp, np, t, h)

def RWP.fits_add(d: Nat, +k: Nat, +n: Nat, +w: Word(n), h: {RWP.fits_bits(k, n, w) == True{} : Bool}) ->
  {RWP.fits_bits(Nat.add(d, k), n, w) == True{} : Bool}:
  match d:
    case 0n: h
    case 1n+(+dp): RWP.fits_mono(Nat.add(dp, k), n, w, RWP.fits_add(dp, k, n, w, h))

def RWP.adc_zero_zero(m: Nat) -> {Word.adc(m, Word.zero(m), Word.zero(m), False{}, False{}) == Word.zero(m) : Word(m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      Equal.cong(Word(mp), Word(1n+mp), r => WCon{False{}, r},
        Word.adc(mp, Word.zero(mp), Word.zero(mp), False{}, False{}), Word.zero(mp), RWP.adc_zero_zero(mp))

def RWP.cout_zero(m: Nat) -> {WA.cout(m, Word.zero(m), Word.zero(m), False{}) == False{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp: RWP.cout_zero(mp)

def RWP.fits_adc(k: Nat, n: Nat, a: Word(n), b: Word(n), +c: Bool,
  ha: {RWP.fits_bits(k, n, a) == True{} : Bool},
  hb: {RWP.fits_bits(k, n, b) == True{} : Bool}
) -> {RWP.fits_bits(1n+k, n, Word.adc(n, a, b, False{}, c)) == True{} : Bool}:
  match k n:
    case 0n 0n: {==}
    case 0n 1n+(+np):
      +ea = WF.Word.cmp_eq(1n+np, a, Word.zero(1n+np), ha)
      +eb = WF.Word.cmp_eq(1n+np, b, Word.zero(1n+np), hb)
      %Equal.sym(Word(1n+np), a, Word.zero(1n+np), ea) : {RWP.fits_bits(1n, 1n+np, Word.adc(1n+np, _, b, False{}, c)) == True{} : Bool}
      %Equal.sym(Word(1n+np), b, Word.zero(1n+np), eb) : {RWP.fits_bits(1n, 1n+np, Word.adc(1n+np, Word.zero(1n+np), _, False{}, c)) == True{} : Bool}
      %Equal.sym(Word(1n+np), Word.adc(1n+np, Word.zero(1n+np), Word.zero(1n+np), False{}, c),
        WCon{WA.sum(False{}, False{}, c), Word.adc(np, Word.zero(np), Word.zero(np), False{}, WA.carry(False{}, False{}, c))},
        WA.adc.eq(np, False{}, False{}, c, Word.zero(np), Word.zero(np))) : {RWP.fits_bits(1n, 1n+np, _) == True{} : Bool}
      %Equal.sym(Word(np), Word.adc(np, Word.zero(np), Word.zero(np), False{}, False{}), Word.zero(np), RWP.adc_zero_zero(np)) :
        {RWP.fits_bits(0n, np, _) == True{} : Bool}
      RWP.fits_zero(0n, np)
    case 1n+_ 0n: {==}
    case 1n+(+kp) 1n+(+np):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          %Equal.sym(Word(1n+np), Word.adc(1n+np, WCon{x, at}, WCon{y, bt}, False{}, c),
            WCon{WA.sum(x, y, c), Word.adc(np, at, bt, False{}, WA.carry(x, y, c))},
            WA.adc.eq(np, x, y, c, at, bt)) : {RWP.fits_bits(2n+kp, 1n+np, _) == True{} : Bool}
          RWP.fits_adc(kp, np, at, bt, WA.carry(x, y, c), ha, hb)

def RWP.fits_cout(k: Nat, n: Nat, a: Word(n), b: Word(n), +c: Bool,
  hlt: {Nat.is_lt(k, n) == True{} : Bool},
  ha: {RWP.fits_bits(k, n, a) == True{} : Bool},
  hb: {RWP.fits_bits(k, n, b) == True{} : Bool}
) -> {WA.cout(n, a, b, c) == False{} : Bool}:
  match k n:
    case 0n 0n: WF.ft({WA.cout(0n, a, b, c) == False{} : Bool}, hlt)
    case 0n 1n+(+np):
      +ea = WF.Word.cmp_eq(1n+np, a, Word.zero(1n+np), ha)
      +eb = WF.Word.cmp_eq(1n+np, b, Word.zero(1n+np), hb)
      %Equal.sym(Word(1n+np), a, Word.zero(1n+np), ea) : {WA.cout(1n+np, _, b, c) == False{} : Bool}
      %Equal.sym(Word(1n+np), b, Word.zero(1n+np), eb) : {WA.cout(1n+np, Word.zero(1n+np), _, c) == False{} : Bool}
      RWP.cout_zero(np)
    case 1n+_ 0n: WF.ft({WA.cout(0n, a, b, c) == False{} : Bool}, hlt)
    case 1n+kp 1n+np:
      match a b:
        case WCon{x, at} WCon{y, bt}:
          RWP.fits_cout(kp, np, at, bt, WA.carry(x, y, c), hlt, ha, hb)

def RWP.shl_put_zero(m: Nat) -> {Word.shl.put(m, False{}, Word.zero(m)) == Word.zero(m) : Word(m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      Equal.cong(Word(mp), Word(1n+mp), r => WCon{False{}, r}, Word.shl.put(mp, False{}, Word.zero(mp)), Word.zero(mp), RWP.shl_put_zero(mp))

def RWP.fits_shl_put(k: Nat, n: Nat, +c: Bool, w: Word(n),
  hw: {RWP.fits_bits(k, n, w) == True{} : Bool}
) -> {RWP.fits_bits(1n+k, n, Word.shl.put(n, c, w)) == True{} : Bool}:
  match k n:
    case 0n 0n: {==}
    case 0n 1n+(+np):
      +ew = WF.Word.cmp_eq(1n+np, w, Word.zero(1n+np), hw)
      %Equal.sym(Word(1n+np), w, Word.zero(1n+np), ew) : {RWP.fits_bits(1n, 1n+np, Word.shl.put(1n+np, c, _)) == True{} : Bool}
      %Equal.sym(Word(np), Word.shl.put(np, False{}, Word.zero(np)), Word.zero(np), RWP.shl_put_zero(np)) :
        {RWP.fits_bits(0n, np, _) == True{} : Bool}
      RWP.fits_zero(0n, np)
    case 1n+_ 0n: {==}
    case 1n+kp 1n+np:
      match w:
        case WCon{b, t}: RWP.fits_shl_put(kp, np, b, t, hw)

def RWP.fits_shl(+k: Nat, n: Nat, w: Word(n),
  hw: {RWP.fits_bits(k, n, w) == True{} : Bool}
) -> {RWP.fits_bits(1n+k, n, Word.shl(n, w)) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+np:
      match w:
        case WCon{b, t}: RWP.fits_shl_put(k, 1n+np, False{}, WCon{b, t}, hw)

def RWP.shl_put_nat(k: Nat, n: Nat, +c: Bool, w: Word(n),
  hlt: {Nat.is_lt(k, n) == True{} : Bool},
  hw: {RWP.fits_bits(k, n, w) == True{} : Bool}
) -> {Word.to_nat(n, Word.shl.put(n, c, w)) == WA.tn(c, Word.to_nat(n, w)) : Nat}:
  match k n:
    case 0n 0n: WF.ft({Word.to_nat(0n, Word.shl.put(0n, c, w)) == WA.tn(c, Word.to_nat(0n, w)) : Nat}, hlt)
    case 0n 1n+(+np):
      +ew = WF.Word.cmp_eq(1n+np, w, Word.zero(1n+np), hw)
      %Equal.sym(Word(1n+np), w, Word.zero(1n+np), ew) : {Word.to_nat(1n+np, Word.shl.put(1n+np, c, _)) == WA.tn(c, Word.to_nat(1n+np, _)) : Nat}
      %Equal.sym(Word(np), Word.shl.put(np, False{}, Word.zero(np)), Word.zero(np), RWP.shl_put_zero(np)) :
        {Word.to_nat(1n+np, WCon{c, _}) == WA.tn(c, Word.to_nat(1n+np, Word.zero(1n+np))) : Nat}
      %Equal.sym(Nat, Word.to_nat(1n+np, WCon{c, Word.zero(np)}), WA.tn(c, Word.to_nat(np, Word.zero(np))), WA.tn.eq(np, c, Word.zero(np))) :
        {_ == WA.tn(c, Word.to_nat(1n+np, Word.zero(1n+np))) : Nat}
      %Equal.sym(Nat, Word.to_nat(np, Word.zero(np)), 0n, RWP.zero_nat(np)) :
        {WA.tn(c, _) == WA.tn(c, Word.to_nat(1n+np, Word.zero(1n+np))) : Nat}
      %Equal.sym(Nat, Word.to_nat(1n+np, Word.zero(1n+np)), 0n, RWP.zero_nat(1n+np)) :
        {WA.tn(c, 0n) == WA.tn(c, _) : Nat}
      {==}
    case 1n+_ 0n: WF.ft({Word.to_nat(0n, Word.shl.put(0n, c, w)) == WA.tn(c, Word.to_nat(0n, w)) : Nat}, hlt)
    case 1n+(+kp) 1n+(+np):
      match w:
        case WCon{+b, +t}:
          Equal.trans(Nat, Word.to_nat(1n+np, WCon{c, Word.shl.put(np, b, t)}),
            WA.tn(c, Word.to_nat(np, Word.shl.put(np, b, t))),
            WA.tn(c, Word.to_nat(1n+np, WCon{b, t})),
            WA.tn.eq(np, c, Word.shl.put(np, b, t)),
            Equal.cong(Nat, Nat, z => WA.tn(c, z), Word.to_nat(np, Word.shl.put(np, b, t)), Word.to_nat(1n+np, WCon{b, t}),
              Equal.trans(Nat, Word.to_nat(np, Word.shl.put(np, b, t)), WA.tn(b, Word.to_nat(np, t)), Word.to_nat(1n+np, WCon{b, t}),
                RWP.shl_put_nat(kp, np, b, t, hlt, hw),
                Equal.sym(Nat, Word.to_nat(1n+np, WCon{b, t}), WA.tn(b, Word.to_nat(np, t)), WA.tn.eq(np, b, t)))))

def RWP.shl_nat(k: Nat, n: Nat, w: Word(n),
  hlt: {Nat.is_lt(k, n) == True{} : Bool},
  hw: {RWP.fits_bits(k, n, w) == True{} : Bool}
) -> {Word.to_nat(n, Word.shl(n, w)) == Nat.double(Word.to_nat(n, w)) : Nat}:
  match k n:
    case 0n 0n: WF.ft({Word.to_nat(0n, Word.shl(0n, w)) == Nat.double(Word.to_nat(0n, w)) : Nat}, hlt)
    case 1n+_ 0n: WF.ft({Word.to_nat(0n, Word.shl(0n, w)) == Nat.double(Word.to_nat(0n, w)) : Nat}, hlt)
    case _ 1n+np:
      match w:
        case WCon{b, t}: RWP.shl_put_nat(k, 1n+np, False{}, WCon{b, t}, hlt, hw)

def RWP.fits_shr_pad(k: Nat, +n: Nat, w: Word(n),
  hw: {RWP.fits_bits(k, n, w) == True{} : Bool}
) -> {RWP.fits_bits(k, 1n+n, Word.shr.pad(n, w)) == True{} : Bool}:
  match k n:
    case 0n _:
      +ew = WF.Word.cmp_eq(n, w, Word.zero(n), hw)
      %Equal.sym(Word(n), w, Word.zero(n), ew) : {RWP.fits_bits(0n, 1n+n, Word.shr.pad(n, _)) == True{} : Bool}
      %Equal.sym(Word(1n+n), Word.shr.pad(n, Word.zero(n)), Word.zero(1n+n), RP.RP.shr_pad_zero(n)) :
        {RWP.fits_bits(0n, 1n+n, _) == True{} : Bool}
      RWP.fits_zero(0n, 1n+n)
    case 1n+kp 0n:
      match w:
        case WNil{}: RWP.fits_zero(kp, 0n)
    case 1n+kp 1n+np:
      match w:
        case WCon{_, t}: RWP.fits_shr_pad(kp, np, t, hw)

def RWP.fits_shr(+k: Nat, n: Nat, w: Word(n),
  hw: {RWP.fits_bits(1n+k, n, w) == True{} : Bool}
) -> {RWP.fits_bits(k, n, Word.shr(n, w)) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}: RWP.fits_zero(k, 0n)
    case 1n+np:
      match w:
        case WCon{_, t}: RWP.fits_shr_pad(k, np, t, hw)

def RWP.fits_shr_by(s: Nat, +k: Nat, +n: Nat, +w: Word(n),
  hw: {RWP.fits_bits(Nat.add(s, k), n, w) == True{} : Bool}
) -> {RWP.fits_bits(k, n, Sd.Word.shr_by(n, s, w)) == True{} : Bool}:
  match s:
    case 0n: hw
    case 1n+(+sp): RWP.fits_shr_by(sp, k, n, Word.shr(n, w), RWP.fits_shr(Nat.add(sp, k), n, w, hw))

def RWP.word_shr_nat(n: Nat, w: Word(n)) -> {Word.to_nat(n, Word.shr(n, w)) == WWr.half(Word.to_nat(n, w)) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+(+p):
      match w:
        case WCon{+b, +t}:
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{b, t}), WA.tn(b, Word.to_nat(p, t)), WA.tn.eq(p, b, t)) :
            {Word.to_nat(1n+p, Word.shr.pad(p, t)) == WWr.half(_) : Nat}
          Equal.trans(Nat, Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), WWr.half(WA.tn(b, Word.to_nat(p, t))),
            WWr.shrpad.nat(p, t),
            Equal.sym(Nat, WWr.half(WA.tn(b, Word.to_nat(p, t))), Word.to_nat(p, t), WWr.half.tn(b, Word.to_nat(p, t))))

def RWP.hn_half_comm(k: Nat, +x: Nat) -> {WWr.hn(k, WWr.half(x)) == WWr.half(WWr.hn(k, x)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+kp:
      Equal.cong(Nat, Nat, z => WWr.half(z), WWr.hn(kp, WWr.half(x)), WWr.half(WWr.hn(kp, x)), RWP.hn_half_comm(kp, x))

def RWP.word_shr_by_nat(+n: Nat, k: Nat, +w: Word(n)) ->
  {Word.to_nat(n, Sd.Word.shr_by(n, k, w)) == WWr.hn(k, Word.to_nat(n, w)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+(+kp):
      Equal.trans(Nat, Word.to_nat(n, Sd.Word.shr_by(n, kp, Word.shr(n, w))),
        WWr.hn(kp, Word.to_nat(n, Word.shr(n, w))), WWr.half(WWr.hn(kp, Word.to_nat(n, w))),
        RWP.word_shr_by_nat(n, kp, Word.shr(n, w)),
        Equal.trans(Nat, WWr.hn(kp, Word.to_nat(n, Word.shr(n, w))), WWr.hn(kp, WWr.half(Word.to_nat(n, w))), WWr.half(WWr.hn(kp, Word.to_nat(n, w))),
          Equal.cong(Nat, Nat, z => WWr.hn(kp, z), Word.to_nat(n, Word.shr(n, w)), WWr.half(Word.to_nat(n, w)), RWP.word_shr_nat(n, w)),
          RWP.hn_half_comm(kp, Word.to_nat(n, w))))

def RWP.pad_nat(k: Nat, +m: Nat, w: Word(k)) ->
  {Word.to_nat(Nat.add(k, m), Sd.Word.pad(k, m, w)) == Word.to_nat(k, w) : Nat}:
  match k:
    case 0n:
      match w:
        case WNil{}: RWP.zero_nat(m)
    case 1n+(+kp):
      match w:
        case WCon{False{}, t}:
          Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(Nat.add(kp, m), Sd.Word.pad(kp, m, t)), Word.to_nat(kp, t), RWP.pad_nat(kp, m, t))
        case WCon{True{}, t}:
          Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(Nat.add(kp, m), Sd.Word.pad(kp, m, t)), Word.to_nat(kp, t), RWP.pad_nat(kp, m, t))

def RWP.low_zero(k: Nat, m: Nat) -> {Sd.Word.low(k, m, Word.zero(Nat.add(k, m))) == Word.zero(k) : Word(k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      Equal.cong(Word(kp), Word(1n+kp), r => WCon{False{}, r},
        Sd.Word.low(kp, m, Word.zero(Nat.add(kp, m))), Word.zero(kp), RWP.low_zero(kp, m))

def RWP.fits_low_nat(+k: Nat, +m: Nat, +w: Word(Nat.add(k, m)),
  h: {RWP.fits_bits(k, Nat.add(k, m), w) == True{} : Bool}
) -> {Word.to_nat(k, Sd.Word.low(k, m, w)) == Word.to_nat(Nat.add(k, m), w) : Nat}:
  +hp = RWP.fits_to_pad(k, m, w, h)
  Equal.trans(Nat, Word.to_nat(k, Sd.Word.low(k, m, w)),
    Word.to_nat(Nat.add(k, m), Sd.Word.pad(k, m, Sd.Word.low(k, m, w))), Word.to_nat(Nat.add(k, m), w),
    Equal.sym(Nat, Word.to_nat(Nat.add(k, m), Sd.Word.pad(k, m, Sd.Word.low(k, m, w))), Word.to_nat(k, Sd.Word.low(k, m, w)),
      RWP.pad_nat(k, m, Sd.Word.low(k, m, w))),
    Equal.cong(Word(Nat.add(k, m)), Nat, z => Word.to_nat(Nat.add(k, m), z),
      Sd.Word.pad(k, m, Sd.Word.low(k, m, w)), w,
      Equal.sym(Word(Nat.add(k, m)), w, Sd.Word.pad(k, m, Sd.Word.low(k, m, w)), hp)))

def RWP.fits_low_bits(k: Nat, +d: Nat, +m: Nat, w: Word(Nat.add(Nat.add(k, d), m)),
  h: {RWP.fits_bits(k, Nat.add(Nat.add(k, d), m), w) == True{} : Bool}
) -> {RWP.fits_bits(k, Nat.add(k, d), Sd.Word.low(Nat.add(k, d), m, w)) == True{} : Bool}:
  match k:
    case 0n:
      +ew = WF.Word.cmp_eq(Nat.add(d, m), w, Word.zero(Nat.add(d, m)), h)
      %Equal.sym(Word(Nat.add(d, m)), w, Word.zero(Nat.add(d, m)), ew) : {RWP.fits_bits(0n, d, Sd.Word.low(d, m, _)) == True{} : Bool}
      %Equal.sym(Word(d), Sd.Word.low(d, m, Word.zero(Nat.add(d, m))), Word.zero(d), RWP.low_zero(d, m)) :
        {RWP.fits_bits(0n, d, _) == True{} : Bool}
      RWP.fits_zero(0n, d)
    case 1n+kp:
      match w:
        case WCon{_, t}: RWP.fits_low_bits(kp, d, m, t, h)

# Bit-level subtraction on padded words when b <= a (carry-out True => high zero bits stay zero)
def RWP.sub_zero_zero(m: Nat) -> {Word.adc(m, Word.zero(m), Word.zero(m), True{}, True{}) == Word.zero(m) : Word(m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      Equal.cong(Word(mp), Word(1n+mp), r => WCon{False{}, r},
        Word.adc(mp, Word.zero(mp), Word.zero(mp), True{}, True{}), Word.zero(mp), RWP.sub_zero_zero(mp))

def RWP.sub_pad_c(k: Nat, +m: Nat, a: Word(k), b: Word(k), +c: Bool,
  hco: {WA.cout(k, a, Word.not(k, b), c) == True{} : Bool}
) -> {Word.adc(Nat.add(k, m), Sd.Word.pad(k, m, a), Sd.Word.pad(k, m, b), True{}, c) ==
      Sd.Word.pad(k, m, Word.adc(k, a, b, True{}, c)) : Word(Nat.add(k, m))}:
  match k:
    case 0n:
      match a b c:
        case WNil{} WNil{} False{}:
          WF.ft({Word.adc(m, Word.zero(m), Word.zero(m), True{}, False{}) == Word.zero(m) : Word(m)}, hco)
        case WNil{} WNil{} True{}:
          RWP.sub_zero_zero(m)
    case 1n+(+kp):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          +s = WA.sum(x, Bool.not(y), c)
          +nc = WA.carry(x, Bool.not(y), c)
          %Equal.sym(Word(1n+Nat.add(kp, m)),
            Word.adc(1n+Nat.add(kp, m), WCon{x, Sd.Word.pad(kp, m, at)}, WCon{y, Sd.Word.pad(kp, m, bt)}, True{}, c),
            Word.adc(1n+Nat.add(kp, m), WCon{x, Sd.Word.pad(kp, m, at)}, Word.not(1n+Nat.add(kp, m), WCon{y, Sd.Word.pad(kp, m, bt)}), False{}, c),
            WWr.adc.not(1n+Nat.add(kp, m), WCon{x, Sd.Word.pad(kp, m, at)}, WCon{y, Sd.Word.pad(kp, m, bt)}, c)) :
            {_ == Sd.Word.pad(1n+kp, m, Word.adc(1n+kp, WCon{x, at}, WCon{y, bt}, True{}, c)) : Word(1n+Nat.add(kp, m))}
          %Equal.sym(Word(1n+kp), Word.adc(1n+kp, WCon{x, at}, WCon{y, bt}, True{}, c),
            Word.adc(1n+kp, WCon{x, at}, Word.not(1n+kp, WCon{y, bt}), False{}, c),
            WWr.adc.not(1n+kp, WCon{x, at}, WCon{y, bt}, c)) :
            {Word.adc(1n+Nat.add(kp, m), WCon{x, Sd.Word.pad(kp, m, at)}, WCon{Bool.not(y), Word.not(Nat.add(kp, m), Sd.Word.pad(kp, m, bt))}, False{}, c) ==
             Sd.Word.pad(1n+kp, m, _) : Word(1n+Nat.add(kp, m))}
          %Equal.sym(Word(1n+Nat.add(kp, m)),
            Word.adc(1n+Nat.add(kp, m), WCon{x, Sd.Word.pad(kp, m, at)}, WCon{Bool.not(y), Word.not(Nat.add(kp, m), Sd.Word.pad(kp, m, bt))}, False{}, c),
            WCon{s, Word.adc(Nat.add(kp, m), Sd.Word.pad(kp, m, at), Word.not(Nat.add(kp, m), Sd.Word.pad(kp, m, bt)), False{}, nc)},
            WA.adc.eq(Nat.add(kp, m), x, Bool.not(y), c, Sd.Word.pad(kp, m, at), Word.not(Nat.add(kp, m), Sd.Word.pad(kp, m, bt)))) :
            {_ == Sd.Word.pad(1n+kp, m, Word.adc(1n+kp, WCon{x, at}, WCon{Bool.not(y), Word.not(kp, bt)}, False{}, c)) : Word(1n+Nat.add(kp, m))}
          %Equal.sym(Word(1n+kp),
            Word.adc(1n+kp, WCon{x, at}, WCon{Bool.not(y), Word.not(kp, bt)}, False{}, c),
            WCon{s, Word.adc(kp, at, Word.not(kp, bt), False{}, nc)},
            WA.adc.eq(kp, x, Bool.not(y), c, at, Word.not(kp, bt))) :
            {WCon{s, Word.adc(Nat.add(kp, m), Sd.Word.pad(kp, m, at), Word.not(Nat.add(kp, m), Sd.Word.pad(kp, m, bt)), False{}, nc)} ==
             Sd.Word.pad(1n+kp, m, _) : Word(1n+Nat.add(kp, m))}
          %WWr.adc.not(Nat.add(kp, m), Sd.Word.pad(kp, m, at), Sd.Word.pad(kp, m, bt), nc) :
            {WCon{s, _} == WCon{s, Sd.Word.pad(kp, m, Word.adc(kp, at, Word.not(kp, bt), False{}, nc))} : Word(1n+Nat.add(kp, m))}
          %WWr.adc.not(kp, at, bt, nc) :
            {WCon{s, Word.adc(Nat.add(kp, m), Sd.Word.pad(kp, m, at), Sd.Word.pad(kp, m, bt), True{}, nc)} ==
             WCon{s, Sd.Word.pad(kp, m, _)} : Word(1n+Nat.add(kp, m))}
          Equal.cong(Word(Nat.add(kp, m)), Word(1n+Nat.add(kp, m)), r => WCon{s, r},
            Word.adc(Nat.add(kp, m), Sd.Word.pad(kp, m, at), Sd.Word.pad(kp, m, bt), True{}, nc),
            Sd.Word.pad(kp, m, Word.adc(kp, at, bt, True{}, nc)),
            RWP.sub_pad_c(kp, m, at, bt, nc, hco))

def RWP.sub_cout_true.if(
  co: Bool, +k: Nat, +a: Word(k), +b: Word(k),
  eco: {WA.cout(k, a, Word.not(k, b), True{}) == co : Bool},
  hle: {Nat.is_le(Word.to_nat(k, b), Word.to_nat(k, a)) == True{} : Bool}
) -> {co == True{} : Bool}:
  match co:
    case True{}: {==}
    case False{}:
      +R = Word.to_nat(k, Word.adc(k, a, Word.not(k, b), False{}, True{}))
      +NB = Word.to_nat(k, Word.not(k, b))
      +Av = Word.to_nat(k, a)
      +Bv = Word.to_nat(k, b)
      Empty.absurd({False{} == True{} : Bool},
        WWr.sub.f(R, Av, NB, Bv, WWr.dn(k, 1n),
          (%WWr.dn.zero(k) : {Nat.add(R, _) == Nat.add(WA.B(True{}), Nat.add(Av, NB)) : Nat}
           %eco : {Nat.add(R, WWr.dn(k, WA.B(_))) == Nat.add(WA.B(True{}), Nat.add(Av, NB)) : Nat}
           WWr.adc.nat(k, a, Word.not(k, b), True{})),
          WWr.not.nat(k, b), WWr.lt.dn(k, Word.adc(k, a, Word.not(k, b), False{}, True{})), hle))

def RWP.sub_pad(+k: Nat, +m: Nat, +a: Word(k), +b: Word(k),
  hle: {Nat.is_le(Word.to_nat(k, b), Word.to_nat(k, a)) == True{} : Bool}
) -> {Word.sub(Nat.add(k, m), Sd.Word.pad(k, m, a), Sd.Word.pad(k, m, b)) == Sd.Word.pad(k, m, Word.sub(k, a, b)) : Word(Nat.add(k, m))}:
  RWP.sub_pad_c(k, m, a, b, True{}, RWP.sub_cout_true.if(WA.cout(k, a, Word.not(k, b), True{}), k, a, b, {==}, hle))

# Symbolic constants and O(64)-step Word.to_nat identities (avoids unary Nat blowup in Lean 4)
def RWP.C65536() -> Nat:
  WWr.dn(16n, 1n)

def RWP.C131072() -> Nat:
  WWr.dn(16n, 2n)

def RWP.C65535() -> Nat:
  Word.to_nat(16n, WWr.ones(16n))

def RWP.C65544() -> Nat:
  Nat.add(WWr.dn(16n, 1n), 8n)

def RWP.C65551() -> Nat:
  Nat.add(WWr.dn(16n, 1n), 15n)

def RWP.cat_zero_nat(k: Nat, +m: Nat, +w: Word(m)) ->
  {Word.to_nat(Nat.add(k, m), Sd.Word.cat(k, m, Word.zero(k), w)) == WWr.dn(k, Word.to_nat(m, w)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+(+kp):
      Equal.cong(Nat, Nat, z => Nat.double(z),
        Word.to_nat(Nat.add(kp, m), Sd.Word.cat(kp, m, Word.zero(kp), w)),
        WWr.dn(kp, Word.to_nat(m, w)),
        RWP.cat_zero_nat(kp, m, w))

def RWP.u64_65536_nat() -> {Word.to_nat(64n, Rt.Rt.u64(65536, 0)) == RWP.C65536() : Nat}:
  +h0 : {Rt.Rt.u64(65536, 0) == Sd.Word.cat(16n, 48n, Word.zero(16n), WCon{True{}, Word.zero(47n)}) : Word(64n)} = {==}
  Equal.trans(Nat, Word.to_nat(64n, Rt.Rt.u64(65536, 0)),
    Word.to_nat(64n, Sd.Word.cat(16n, 48n, Word.zero(16n), WCon{True{}, Word.zero(47n)})), RWP.C65536(),
    Equal.cong(Word(64n), Nat, w => Word.to_nat(64n, w), Rt.Rt.u64(65536, 0),
      Sd.Word.cat(16n, 48n, Word.zero(16n), WCon{True{}, Word.zero(47n)}), h0),
    Equal.trans(Nat, Word.to_nat(64n, Sd.Word.cat(16n, 48n, Word.zero(16n), WCon{True{}, Word.zero(47n)})),
      WWr.dn(16n, Word.to_nat(48n, WCon{True{}, Word.zero(47n)})), WWr.dn(16n, 1n),
      RWP.cat_zero_nat(16n, 48n, WCon{True{}, Word.zero(47n)}),
      Equal.cong(Nat, Nat, z => WWr.dn(16n, 1n+Nat.double(z)), Word.to_nat(47n, Word.zero(47n)), 0n, RWP.zero_nat(47n))))

def RWP.u64_131072_nat() -> {Word.to_nat(64n, Rt.Rt.u64(131072, 0)) == RWP.C131072() : Nat}:
  +h0 : {Rt.Rt.u64(131072, 0) == Sd.Word.cat(16n, 48n, Word.zero(16n), WCon{False{}, WCon{True{}, Word.zero(46n)}}) : Word(64n)} = {==}
  Equal.trans(Nat, Word.to_nat(64n, Rt.Rt.u64(131072, 0)),
    Word.to_nat(64n, Sd.Word.cat(16n, 48n, Word.zero(16n), WCon{False{}, WCon{True{}, Word.zero(46n)}})), RWP.C131072(),
    Equal.cong(Word(64n), Nat, w => Word.to_nat(64n, w), Rt.Rt.u64(131072, 0),
      Sd.Word.cat(16n, 48n, Word.zero(16n), WCon{False{}, WCon{True{}, Word.zero(46n)}}), h0),
    Equal.trans(Nat, Word.to_nat(64n, Sd.Word.cat(16n, 48n, Word.zero(16n), WCon{False{}, WCon{True{}, Word.zero(46n)}})),
      WWr.dn(16n, Word.to_nat(48n, WCon{False{}, WCon{True{}, Word.zero(46n)}})), WWr.dn(16n, 2n),
      RWP.cat_zero_nat(16n, 48n, WCon{False{}, WCon{True{}, Word.zero(46n)}}),
      Equal.cong(Nat, Nat, z => WWr.dn(16n, Nat.double(1n+Nat.double(z))), Word.to_nat(46n, Word.zero(46n)), 0n, RWP.zero_nat(46n))))

def RWP.c131_35_nat() -> {Word.to_nat(35n, Sd.Word.low(35n, 29n, Rt.Rt.u64(131072, 0))) == RWP.C131072() : Nat}:
  +h0 : {Sd.Word.low(35n, 29n, Rt.Rt.u64(131072, 0)) == Sd.Word.cat(16n, 19n, Word.zero(16n), WCon{False{}, WCon{True{}, Word.zero(17n)}}) : Word(35n)} = {==}
  Equal.trans(Nat, Word.to_nat(35n, Sd.Word.low(35n, 29n, Rt.Rt.u64(131072, 0))),
    Word.to_nat(35n, Sd.Word.cat(16n, 19n, Word.zero(16n), WCon{False{}, WCon{True{}, Word.zero(17n)}})), RWP.C131072(),
    Equal.cong(Word(35n), Nat, w => Word.to_nat(35n, w), Sd.Word.low(35n, 29n, Rt.Rt.u64(131072, 0)),
      Sd.Word.cat(16n, 19n, Word.zero(16n), WCon{False{}, WCon{True{}, Word.zero(17n)}}), h0),
    Equal.trans(Nat, Word.to_nat(35n, Sd.Word.cat(16n, 19n, Word.zero(16n), WCon{False{}, WCon{True{}, Word.zero(17n)}})),
      WWr.dn(16n, Word.to_nat(19n, WCon{False{}, WCon{True{}, Word.zero(17n)}})), WWr.dn(16n, 2n),
      RWP.cat_zero_nat(16n, 19n, WCon{False{}, WCon{True{}, Word.zero(17n)}}),
      Equal.cong(Nat, Nat, z => WWr.dn(16n, Nat.double(1n+Nat.double(z))), Word.to_nat(17n, Word.zero(17n)), 0n, RWP.zero_nat(17n))))

def RWP.u64_65535_nat() -> {Word.to_nat(64n, Rt.Rt.u64(65535, 0)) == RWP.C65535() : Nat}:
  +h0 : {Rt.Rt.u64(65535, 0) == Sd.Word.pad(16n, 48n, WWr.ones(16n)) : Word(64n)} = {==}
  Equal.trans(Nat, Word.to_nat(64n, Rt.Rt.u64(65535, 0)),
    Word.to_nat(64n, Sd.Word.pad(16n, 48n, WWr.ones(16n))), RWP.C65535(),
    Equal.cong(Word(64n), Nat, w => Word.to_nat(64n, w), Rt.Rt.u64(65535, 0), Sd.Word.pad(16n, 48n, WWr.ones(16n)), h0),
    RWP.pad_nat(16n, 48n, WWr.ones(16n)))

def RWP.u32_65536_nat() -> {Word.to_nat(32n, WA.bits(65536)) == RWP.C65536() : Nat}:
  +h0 : {WA.bits(65536) == Sd.Word.cat(16n, 16n, Word.zero(16n), WCon{True{}, Word.zero(15n)}) : Word(32n)} = {==}
  Equal.trans(Nat, Word.to_nat(32n, WA.bits(65536)),
    Word.to_nat(32n, Sd.Word.cat(16n, 16n, Word.zero(16n), WCon{True{}, Word.zero(15n)})), RWP.C65536(),
    Equal.cong(Word(32n), Nat, w => Word.to_nat(32n, w), WA.bits(65536),
      Sd.Word.cat(16n, 16n, Word.zero(16n), WCon{True{}, Word.zero(15n)}), h0),
    Equal.trans(Nat, Word.to_nat(32n, Sd.Word.cat(16n, 16n, Word.zero(16n), WCon{True{}, Word.zero(15n)})),
      WWr.dn(16n, Word.to_nat(16n, WCon{True{}, Word.zero(15n)})), WWr.dn(16n, 1n),
      RWP.cat_zero_nat(16n, 16n, WCon{True{}, Word.zero(15n)}),
      Equal.cong(Nat, Nat, z => WWr.dn(16n, 1n+Nat.double(z)), Word.to_nat(15n, Word.zero(15n)), 0n, RWP.zero_nat(15n))))

def RWP.u32_65544_nat() -> {U32.to_nat(65544) == RWP.C65544() : Nat}:
  +h0 : {WA.bits(65544) == Word.add(32n, WA.bits(65536), WA.bits(8)) : Word(32n)} = {==}
  Equal.trans(Nat, Word.to_nat(32n, WA.bits(65544)),
    Word.to_nat(32n, Word.add(32n, WA.bits(65536), WA.bits(8))), RWP.C65544(),
    Equal.cong(Word(32n), Nat, w => Word.to_nat(32n, w), WA.bits(65544), Word.add(32n, WA.bits(65536), WA.bits(8)), h0),
    Equal.trans(Nat, Word.to_nat(32n, Word.add(32n, WA.bits(65536), WA.bits(8))),
      Nat.add(Word.to_nat(32n, WA.bits(65536)), 8n), RWP.C65544(),
      WA.nc(32n, WA.bits(65536), WA.bits(8), False{}, {==}),
      Equal.cong(Nat, Nat, z => Nat.add(z, 8n), Word.to_nat(32n, WA.bits(65536)), RWP.C65536(), RWP.u32_65536_nat())))

def RWP.c65535_succ() -> {1n+RWP.C65535() == WWr.dn(16n, 1n) : Nat}:
  RWP.ones_nat(16n)

def RWP.le_double_r(+x: Nat) -> {Nat.is_le(x, Nat.double(x)) == True{} : Bool}:
  %RWP.add_self(x) : {Nat.is_le(x, _) == True{} : Bool}
  RWP.le_add_r(x, x)

def RWP.dn_mono_k(d: Nat, +k: Nat, +x: Nat) -> {Nat.is_le(WWr.dn(k, x), WWr.dn(Nat.add(d, k), x)) == True{} : Bool}:
  match d:
    case 0n: RWP.le_refl(WWr.dn(k, x))
    case 1n+(+dp):
      RWP.le_trans(WWr.dn(k, x), WWr.dn(Nat.add(dp, k), x), Nat.double(WWr.dn(Nat.add(dp, k), x)),
        RWP.dn_mono_k(dp, k, x), RWP.le_double_r(WWr.dn(Nat.add(dp, k), x)))

def RWP.c65551_le_c131072() -> {Nat.is_le(RWP.C65551(), RWP.C131072()) == True{} : Bool}:
  %Equal.sym(Nat, WWr.dn(16n, 2n), Nat.add(WWr.dn(16n, 1n), WWr.dn(16n, 1n)), RWP.dn_add(16n, 1n, 1n)) :
    {Nat.is_le(Nat.add(WWr.dn(16n, 1n), 15n), _) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_le(Nat.add(WWr.dn(16n, 1n), 15n), Nat.add(WWr.dn(16n, 1n), WWr.dn(16n, 1n))),
    Nat.is_le(15n, WWr.dn(16n, 1n)), WWr.add.le(WWr.dn(16n, 1n), 15n, WWr.dn(16n, 1n))) : {_ == True{} : Bool}
  RWP.le_trans(15n, WWr.dn(4n, 1n), WWr.dn(16n, 1n), {==}, RWP.dn_mono_k(12n, 4n, 1n))

def RWP.c65544_ge8() -> {Nat.is_le(8n, RWP.C65544()) == True{} : Bool}:
  RWP.le_add_l(WWr.dn(16n, 1n), 8n)

def RWP.c131072_ge1() -> {Nat.is_le(1n, RWP.C131072()) == True{} : Bool}:
  RWP.le_trans(1n, 2n, RWP.C131072(), {==}, RWP.dn_mono_k(16n, 0n, 2n))

def RWP.le_double_cancel(a: Nat, b: Nat, h: {Nat.is_le(Nat.double(a), Nat.double(b)) == True{} : Bool}) ->
  {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n _: RWP.le_zero(b)
    case 1n+_ 0n: WF.ft({Nat.is_le(a, 0n) == True{} : Bool}, h)
    case 1n+ap 1n+bp: RWP.le_double_cancel(ap, bp, h)

def RWP.dn_le_cancel(k: Nat, +a: Nat, +b: Nat, h: {Nat.is_le(WWr.dn(k, a), WWr.dn(k, b)) == True{} : Bool}) ->
  {Nat.is_le(a, b) == True{} : Bool}:
  match k:
    case 0n: h
    case 1n+(+kp): RWP.dn_le_cancel(kp, a, b, RWP.le_double_cancel(WWr.dn(kp, a), WWr.dn(kp, b), h))

def RWP.c131072_eq() -> {RWP.C131072() == 131072n : Nat}:
  {==}

# Linear-time shift count reduction (eliminates 2^64 call-by-name blowup in In.Int.mod_width)
def RWP.mod_width_zero(n: Nat, m: Nat) -> {In.Int.mod_width.go(1n+n, m, Word.zero(m)) == 0n : Nat}:
  match m:
    case 0n: {==}
    case 1n+p:
      %Equal.sym(Nat, In.Int.mod_width.go(1n+n, p, Word.zero(p)), 0n, RWP.mod_width_zero(n, p)) :
        {In.Int.mod_width.step(1n+n, Nat.double(_)) == 0n : Nat}
      {==}

def RWP.mod_width_go_bit0(+n: Nat, +m: Nat, +w: Word(m), +v: Nat, +r: Nat,
  h: {In.Int.mod_width.go(n, m, w) == v : Nat},
  hr: {In.Int.mod_width.step(n, Nat.double(v)) == r : Nat}
) -> {In.Int.mod_width.go(n, 1n+m, WCon{False{}, w}) == r : Nat}:
  Equal.trans(Nat, In.Int.mod_width.go(n, 1n+m, WCon{False{}, w}), In.Int.mod_width.step(n, Nat.double(v)), r,
    Equal.cong(Nat, Nat, z => In.Int.mod_width.step(n, Nat.double(z)), In.Int.mod_width.go(n, m, w), v, h), hr)

def RWP.mod_width_go_bit1(+n: Nat, +m: Nat, +w: Word(m), +v: Nat, +r: Nat,
  h: {In.Int.mod_width.go(n, m, w) == v : Nat},
  hr: {In.Int.mod_width.step(n, 1n+Nat.double(v)) == r : Nat}
) -> {In.Int.mod_width.go(n, 1n+m, WCon{True{}, w}) == r : Nat}:
  Equal.trans(Nat, In.Int.mod_width.go(n, 1n+m, WCon{True{}, w}), In.Int.mod_width.step(n, 1n+Nat.double(v)), r,
    Equal.cong(Nat, Nat, z => In.Int.mod_width.step(n, 1n+Nat.double(z)), In.Int.mod_width.go(n, m, w), v, h), hr)

def RWP.mod_width_eq(+n: Nat, +w: Word(n)) -> {In.Int.mod_width(n, w) == In.Int.mod_width.go(n, n, w) : Nat}:
  {==}

def RWP.mod_width_3() -> {In.Int.mod_width(64n, Rt.Rt.u64(3, 0)) == 3n : Nat}:
  +w62 : Word(62n) = Word.zero(62n)
  +h0 : {Rt.Rt.u64(3, 0) == WCon{True{}, WCon{True{}, w62}} : Word(64n)} = {==}
  +h1 = RWP.mod_width_go_bit1(64n, 62n, w62, 0n, 1n, RWP.mod_width_zero(63n, 62n), {==})
  +h2 = RWP.mod_width_go_bit1(64n, 63n, WCon{True{}, w62}, 1n, 3n, h1, {==})
  Equal.trans(Nat, In.Int.mod_width(64n, Rt.Rt.u64(3, 0)), In.Int.mod_width.go(64n, 64n, Rt.Rt.u64(3, 0)), 3n,
    RWP.mod_width_eq(64n, Rt.Rt.u64(3, 0)),
    Equal.trans(Nat, In.Int.mod_width.go(64n, 64n, Rt.Rt.u64(3, 0)), In.Int.mod_width.go(64n, 64n, WCon{True{}, WCon{True{}, w62}}), 3n,
      Equal.cong(Word(64n), Nat, w => In.Int.mod_width.go(64n, 64n, w), Rt.Rt.u64(3, 0), WCon{True{}, WCon{True{}, w62}}, h0), h2))

def RWP.mod_width_16() -> {In.Int.mod_width(64n, Rt.Rt.u64(16, 0)) == 16n : Nat}:
  +w59 : Word(59n) = Word.zero(59n)
  +h0 : {Rt.Rt.u64(16, 0) == WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w59}}}}} : Word(64n)} = {==}
  +h1 = RWP.mod_width_go_bit1(64n, 59n, w59, 0n, 1n, RWP.mod_width_zero(63n, 59n), {==})
  +h2 = RWP.mod_width_go_bit0(64n, 60n, WCon{True{}, w59}, 1n, 2n, h1, {==})
  +h3 = RWP.mod_width_go_bit0(64n, 61n, WCon{False{}, WCon{True{}, w59}}, 2n, 4n, h2, {==})
  +h4 = RWP.mod_width_go_bit0(64n, 62n, WCon{False{}, WCon{False{}, WCon{True{}, w59}}}, 4n, 8n, h3, {==})
  +h5 = RWP.mod_width_go_bit0(64n, 63n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w59}}}}, 8n, 16n, h4, {==})
  Equal.trans(Nat, In.Int.mod_width(64n, Rt.Rt.u64(16, 0)), In.Int.mod_width.go(64n, 64n, Rt.Rt.u64(16, 0)), 16n,
    RWP.mod_width_eq(64n, Rt.Rt.u64(16, 0)),
    Equal.trans(Nat, In.Int.mod_width.go(64n, 64n, Rt.Rt.u64(16, 0)),
      In.Int.mod_width.go(64n, 64n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w59}}}}}), 16n,
      Equal.cong(Word(64n), Nat, w => In.Int.mod_width.go(64n, 64n, w), Rt.Rt.u64(16, 0),
        WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w59}}}}}, h0), h5))

def RWP.shr_u_of_mod(+n: Nat, +a: Word(n), +b: Word(n), +k: Nat, h: {In.Int.mod_width(n, b) == k : Nat}) ->
  {In.Int.shr_u(n, a, b) == Sd.Word.shr_by(n, k, a) : Word(n)}:
  Equal.cong(Nat, Word(n), s => Sd.Word.shr_by(n, s, a), In.Int.mod_width(n, b), k, h)

def RWP.shl_of_mod(+n: Nat, +a: Word(n), +b: Word(n), +k: Nat, h: {In.Int.mod_width(n, b) == k : Nat}) ->
  {In.Int.shl(n, a, b) == Sd.Word.shl_by(n, k, a) : Word(n)}:
  Equal.cong(Nat, Word(n), s => Sd.Word.shl_by(n, s, a), In.Int.mod_width(n, b), k, h)

def RWP.shr_u_3(+a: Word(64n)) -> {In.Int.shr_u(64n, a, Rt.Rt.u64(3, 0)) == Sd.Word.shr_by(64n, 3n, a) : Word(64n)}:
  RWP.shr_u_of_mod(64n, a, Rt.Rt.u64(3, 0), 3n, RWP.mod_width_3())

def RWP.shl_3(+a: Word(64n)) -> {In.Int.shl(64n, a, Rt.Rt.u64(3, 0)) == Sd.Word.shl_by(64n, 3n, a) : Word(64n)}:
  RWP.shl_of_mod(64n, a, Rt.Rt.u64(3, 0), 3n, RWP.mod_width_3())

def RWP.shr_u_16(+a: Word(64n)) -> {In.Int.shr_u(64n, a, Rt.Rt.u64(16, 0)) == Sd.Word.shr_by(64n, 16n, a) : Word(64n)}:
  RWP.shr_u_of_mod(64n, a, Rt.Rt.u64(16, 0), 16n, RWP.mod_width_16())

def RWP.shl_16(+a: Word(64n)) -> {In.Int.shl(64n, a, Rt.Rt.u64(16, 0)) == Sd.Word.shl_by(64n, 16n, a) : Word(64n)}:
  RWP.shl_of_mod(64n, a, Rt.Rt.u64(16, 0), 16n, RWP.mod_width_16())

# Abbreviations for host_alloc + rt_alloc computed values on k = U32{kw}
def RWP.k64(kw: Word(32n)) -> Word(64n):
  Sd.Word.pad(32n, 32n, kw)

def RWP.k_plus_7(kw: Word(32n)) -> Word(64n):
  Word.add(64n, RWP.k64(kw), Rt.Rt.u64(7, 0))

def RWP.nwords(kw: Word(32n)) -> Word(64n):
  Sd.Word.shr_by(64n, 3n, RWP.k_plus_7(kw))

def RWP.alloc_size(kw: Word(32n)) -> Word(64n):
  Word.add(64n, Rt.Rt.u64(8, 0), Sd.Word.shl_by(64n, 3n, RWP.nwords(kw)))

def RWP.new_ptr(kw: Word(32n)) -> Word(64n):
  Word.add(64n, Rt.Rt.u64(65536, 0), RWP.alloc_size(kw))

def RWP.grow_delta64(kw: Word(32n)) -> Word(64n):
  Sd.Word.shr_by(64n, 16n, Word.add(64n, Word.sub(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)), Rt.Rt.u64(65535, 0)))

def RWP.grow_delta32(kw: Word(32n)) -> U32:
  U32{Sd.Word.low(32n, 32n, RWP.grow_delta64(kw))}

# Combined Nat + bit-width specification of new_ptr(kw) (split into small O(64) lemmas)
def RWP.alloc_size_spec(+kw: Word(32n)) ->
  Pair({RWP.fits_bits(34n, 64n, RWP.alloc_size(kw)) == True{} : Bool},
       {Word.to_nat(64n, RWP.alloc_size(kw)) == Nat.add(8n, WWr.dn(3n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)))) : Nat}):
  +hk64_f : {RWP.fits_bits(32n, 64n, RWP.k64(kw)) == True{} : Bool} = RWP.fits_pad(32n, 32n, kw)
  +hk7_f : {RWP.fits_bits(33n, 64n, RWP.k_plus_7(kw)) == True{} : Bool} =
    RWP.fits_adc(32n, 64n, RWP.k64(kw), Rt.Rt.u64(7, 0), False{}, hk64_f, {==})
  +hk7_nat : {Word.to_nat(64n, RWP.k_plus_7(kw)) == Nat.add(Word.to_nat(32n, kw), 7n) : Nat} =
    Equal.trans(Nat, Word.to_nat(64n, RWP.k_plus_7(kw)),
      Nat.add(Word.to_nat(64n, RWP.k64(kw)), 7n), Nat.add(Word.to_nat(32n, kw), 7n),
      WA.nc(64n, RWP.k64(kw), Rt.Rt.u64(7, 0), False{}, RWP.fits_cout(32n, 64n, RWP.k64(kw), Rt.Rt.u64(7, 0), False{}, {==}, hk64_f, {==})),
      Equal.cong(Nat, Nat, z => Nat.add(z, 7n), Word.to_nat(64n, RWP.k64(kw)), Word.to_nat(32n, kw), RWP.pad_nat(32n, 32n, kw)))
  +hnw_f : {RWP.fits_bits(30n, 64n, RWP.nwords(kw)) == True{} : Bool} =
    RWP.fits_shr_by(3n, 30n, 64n, RWP.k_plus_7(kw), hk7_f)
  +hnw_nat : {Word.to_nat(64n, RWP.nwords(kw)) == WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)) : Nat} =
    Equal.trans(Nat, Word.to_nat(64n, Sd.Word.shr_by(64n, 3n, RWP.k_plus_7(kw))),
      WWr.hn(3n, Word.to_nat(64n, RWP.k_plus_7(kw))), WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)),
      RWP.word_shr_by_nat(64n, 3n, RWP.k_plus_7(kw)),
      Equal.cong(Nat, Nat, z => WWr.hn(3n, z), Word.to_nat(64n, RWP.k_plus_7(kw)), Nat.add(Word.to_nat(32n, kw), 7n), hk7_nat))
  +s1 = Word.shl(64n, RWP.nwords(kw))
  +s2 = Word.shl(64n, s1)
  +s3 = Word.shl(64n, s2)
  +hs1_f = RWP.fits_shl(30n, 64n, RWP.nwords(kw), hnw_f)
  +hs2_f = RWP.fits_shl(31n, 64n, s1, hs1_f)
  +hs3_f = RWP.fits_shl(32n, 64n, s2, hs2_f)
  +hs3_nat : {Word.to_nat(64n, s3) == WWr.dn(3n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n))) : Nat} =
    Equal.trans(Nat, Word.to_nat(64n, s3), Nat.double(Word.to_nat(64n, s2)),
      WWr.dn(3n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n))),
      RWP.shl_nat(32n, 64n, s2, {==}, hs2_f),
      Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(64n, s2),
        WWr.dn(2n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n))),
        Equal.trans(Nat, Word.to_nat(64n, s2), Nat.double(Word.to_nat(64n, s1)),
          WWr.dn(2n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n))),
          RWP.shl_nat(31n, 64n, s1, {==}, hs1_f),
          Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(64n, s1),
            Nat.double(WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n))),
            Equal.trans(Nat, Word.to_nat(64n, s1), Nat.double(Word.to_nat(64n, RWP.nwords(kw))),
              Nat.double(WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n))),
              RWP.shl_nat(30n, 64n, RWP.nwords(kw), {==}, hnw_f),
              Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(64n, RWP.nwords(kw)),
                WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)), hnw_nat))))))
  +hsz_f : {RWP.fits_bits(34n, 64n, RWP.alloc_size(kw)) == True{} : Bool} =
    RWP.fits_adc(33n, 64n, Rt.Rt.u64(8, 0), s3, False{}, {==}, hs3_f)
  +hsz_nat : {Word.to_nat(64n, RWP.alloc_size(kw)) == Nat.add(8n, WWr.dn(3n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)))) : Nat} =
    Equal.trans(Nat, Word.to_nat(64n, RWP.alloc_size(kw)),
      Nat.add(8n, Word.to_nat(64n, s3)),
      Nat.add(8n, WWr.dn(3n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)))),
      WA.nc(64n, Rt.Rt.u64(8, 0), s3, False{}, RWP.fits_cout(33n, 64n, Rt.Rt.u64(8, 0), s3, False{}, {==}, {==}, hs3_f)),
      Equal.cong(Nat, Nat, z => Nat.add(8n, z), Word.to_nat(64n, s3),
        WWr.dn(3n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n))), hs3_nat))
  Tuple{hsz_f, hsz_nat}

def RWP.new_ptr_spec(+kw: Word(32n)) ->
  Pair({RWP.fits_bits(35n, 64n, RWP.new_ptr(kw)) == True{} : Bool},
       {Word.to_nat(64n, RWP.new_ptr(kw)) == Nat.add(RWP.C65544(), WWr.dn(3n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)))) : Nat}):
  +hsz_f = Pair.fst({RWP.fits_bits(34n, 64n, RWP.alloc_size(kw)) == True{} : Bool},
    {Word.to_nat(64n, RWP.alloc_size(kw)) == Nat.add(8n, WWr.dn(3n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)))) : Nat},
    RWP.alloc_size_spec(kw))
  +hsz_nat = Pair.snd({RWP.fits_bits(34n, 64n, RWP.alloc_size(kw)) == True{} : Bool},
    {Word.to_nat(64n, RWP.alloc_size(kw)) == Nat.add(8n, WWr.dn(3n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)))) : Nat},
    RWP.alloc_size_spec(kw))
  +hnp_f : {RWP.fits_bits(35n, 64n, RWP.new_ptr(kw)) == True{} : Bool} =
    RWP.fits_adc(34n, 64n, Rt.Rt.u64(65536, 0), RWP.alloc_size(kw), False{}, {==}, hsz_f)
  +rnd = WWr.dn(3n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)))
  +hnp_nat : {Word.to_nat(64n, RWP.new_ptr(kw)) == Nat.add(RWP.C65544(), rnd) : Nat} =
    Equal.trans(Nat, Word.to_nat(64n, RWP.new_ptr(kw)),
      Nat.add(Word.to_nat(64n, Rt.Rt.u64(65536, 0)), Word.to_nat(64n, RWP.alloc_size(kw))),
      Nat.add(RWP.C65544(), rnd),
      WA.nc(64n, Rt.Rt.u64(65536, 0), RWP.alloc_size(kw), False{},
        RWP.fits_cout(34n, 64n, Rt.Rt.u64(65536, 0), RWP.alloc_size(kw), False{}, {==}, {==}, hsz_f)),
      Equal.trans(Nat, Nat.add(Word.to_nat(64n, Rt.Rt.u64(65536, 0)), Word.to_nat(64n, RWP.alloc_size(kw))),
        Nat.add(RWP.C65536(), Word.to_nat(64n, RWP.alloc_size(kw))), Nat.add(RWP.C65544(), rnd),
        Equal.cong(Nat, Nat, z => Nat.add(z, Word.to_nat(64n, RWP.alloc_size(kw))),
          Word.to_nat(64n, Rt.Rt.u64(65536, 0)), RWP.C65536(), RWP.u64_65536_nat()),
        Equal.trans(Nat, Nat.add(RWP.C65536(), Word.to_nat(64n, RWP.alloc_size(kw))),
          Nat.add(RWP.C65536(), Nat.add(8n, rnd)), Nat.add(RWP.C65544(), rnd),
          Equal.cong(Nat, Nat, z => Nat.add(RWP.C65536(), z), Word.to_nat(64n, RWP.alloc_size(kw)), Nat.add(8n, rnd), hsz_nat),
          Equal.sym(Nat, Nat.add(RWP.C65544(), rnd), Nat.add(RWP.C65536(), Nat.add(8n, rnd)),
            WA.add.assoc(RWP.C65536(), 8n, rnd)))))
  Tuple{hnp_f, hnp_nat}

def RWP.new_ptr_ge(+kw: Word(32n)) ->
  {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), Word.to_nat(64n, RWP.new_ptr(kw))) == True{} : Bool}:
  +hnat = Pair.snd({RWP.fits_bits(35n, 64n, RWP.new_ptr(kw)) == True{} : Bool},
    {Word.to_nat(64n, RWP.new_ptr(kw)) == Nat.add(RWP.C65544(), WWr.dn(3n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)))) : Nat},
    RWP.new_ptr_spec(kw))
  %Equal.sym(Nat, Word.to_nat(64n, RWP.new_ptr(kw)), Nat.add(RWP.C65544(), WWr.dn(3n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)))), hnat) :
    {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), _) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), Nat.add(RWP.C65544(), WWr.dn(3n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n))))),
    Nat.is_le(Word.to_nat(32n, kw), WWr.dn(3n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)))),
    WWr.add.le(RWP.C65544(), Word.to_nat(32n, kw), WWr.dn(3n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n))))) : {_ == True{} : Bool}
  RWP.round_up_ge(3n, Word.to_nat(32n, kw), 7n, {==})

def RWP.new_ptr_le(+kw: Word(32n)) ->
  {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), Nat.add(Word.to_nat(32n, kw), RWP.C65551())) == True{} : Bool}:
  +hnat = Pair.snd({RWP.fits_bits(35n, 64n, RWP.new_ptr(kw)) == True{} : Bool},
    {Word.to_nat(64n, RWP.new_ptr(kw)) == Nat.add(RWP.C65544(), WWr.dn(3n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)))) : Nat},
    RWP.new_ptr_spec(kw))
  +K = Word.to_nat(32n, kw)
  %Equal.sym(Nat, Word.to_nat(64n, RWP.new_ptr(kw)), Nat.add(RWP.C65544(), WWr.dn(3n, WWr.hn(3n, Nat.add(K, 7n)))), hnat) :
    {Nat.is_le(_, Nat.add(K, RWP.C65551())) == True{} : Bool}
  +h1 : {Nat.is_le(Nat.add(RWP.C65544(), WWr.dn(3n, WWr.hn(3n, Nat.add(K, 7n)))), Nat.add(RWP.C65544(), Nat.add(K, 7n))) == True{} : Bool} =
    (%Equal.sym(Bool, Nat.is_le(Nat.add(RWP.C65544(), WWr.dn(3n, WWr.hn(3n, Nat.add(K, 7n)))), Nat.add(RWP.C65544(), Nat.add(K, 7n))),
       Nat.is_le(WWr.dn(3n, WWr.hn(3n, Nat.add(K, 7n))), Nat.add(K, 7n)),
       WWr.add.le(RWP.C65544(), WWr.dn(3n, WWr.hn(3n, Nat.add(K, 7n))), Nat.add(K, 7n))) : {_ == True{} : Bool}
     RWP.dn_hn_le(3n, Nat.add(K, 7n)))
  +h65551 : {Nat.add(7n, RWP.C65544()) == RWP.C65551() : Nat} =
    Equal.trans(Nat, Nat.add(7n, Nat.add(RWP.C65536(), 8n)), Nat.add(Nat.add(RWP.C65536(), 8n), 7n), RWP.C65551(),
      WA.add.comm(7n, RWP.C65544()), WA.add.assoc(RWP.C65536(), 8n, 7n))
  +h2 : {Nat.add(RWP.C65544(), Nat.add(K, 7n)) == Nat.add(K, RWP.C65551()) : Nat} =
    Equal.trans(Nat, Nat.add(RWP.C65544(), Nat.add(K, 7n)), Nat.add(Nat.add(K, 7n), RWP.C65544()), Nat.add(K, RWP.C65551()),
      WA.add.comm(RWP.C65544(), Nat.add(K, 7n)),
      Equal.trans(Nat, Nat.add(Nat.add(K, 7n), RWP.C65544()), Nat.add(K, Nat.add(7n, RWP.C65544())), Nat.add(K, RWP.C65551()),
        WA.add.assoc(K, 7n, RWP.C65544()),
        Equal.cong(Nat, Nat, z => Nat.add(K, z), Nat.add(7n, RWP.C65544()), RWP.C65551(), h65551)))
  %h2 : {Nat.is_le(Nat.add(RWP.C65544(), WWr.dn(3n, WWr.hn(3n, Nat.add(K, 7n)))), _) == True{} : Bool}
  h1

# Grow delta specification when new_ptr > 131072
def RWP.gt_to_ge_nat(a: Nat, b: Nat, h: {Cmp.is_gt(Nat.cmp(a, b)) == True{} : Bool}) ->
  {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n: WF.ft({Nat.is_le(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+_: WF.ft({Nat.is_le(b, 0n) == True{} : Bool}, h)
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: RWP.gt_to_ge_nat(ap, bp, h)

def RWP.gt_131_to_ge(+w: Word(64n), hgt: {In.Int.is_gt_u(64n, w, Rt.Rt.u64(131072, 0)) == True{} : Bool}) ->
  {Nat.is_le(RWP.C131072(), Word.to_nat(64n, w)) == True{} : Bool}:
  RWP.gt_to_ge_nat(Word.to_nat(64n, w), RWP.C131072(),
    (%Equal.sym(Nat, Word.to_nat(64n, Rt.Rt.u64(131072, 0)), RWP.C131072(), RWP.u64_131072_nat()) :
       {Cmp.is_gt(Nat.cmp(Word.to_nat(64n, w), _)) == True{} : Bool}
     %Equal.sym(Cmp, Nat.cmp(Word.to_nat(64n, w), Word.to_nat(64n, Rt.Rt.u64(131072, 0))),
        Word.cmp(64n, w, Rt.Rt.u64(131072, 0)), WA.cmp.nat(64n, w, Rt.Rt.u64(131072, 0))) : {Cmp.is_gt(_) == True{} : Bool}
     hgt))

def RWP.grow_delta_add_nat(
  +kw: Word(32n),
  +hgt: {In.Int.is_gt_u(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)) == True{} : Bool}
) -> {U32.to_nat(U32.add(2, RWP.grow_delta32(kw))) == Nat.add(2n, WWr.hn(16n, Nat.add(Word.to_nat(64n, Word.sub(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0))), RWP.C65535()))) : Nat}:
  +hnp_f = Pair.fst({RWP.fits_bits(35n, 64n, RWP.new_ptr(kw)) == True{} : Bool},
    {Word.to_nat(64n, RWP.new_ptr(kw)) == Nat.add(RWP.C65544(), WWr.dn(3n, WWr.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)))) : Nat},
    RWP.new_ptr_spec(kw))
  +hle131 : {Nat.is_le(RWP.C131072(), Word.to_nat(64n, RWP.new_ptr(kw))) == True{} : Bool} =
    RWP.gt_131_to_ge(RWP.new_ptr(kw), hgt)
  +diff = Word.sub(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0))
  +D = Word.to_nat(64n, diff)
  +w35 = Sd.Word.low(35n, 29n, RWP.new_ptr(kw))
  +hw35 : {RWP.new_ptr(kw) == Sd.Word.pad(35n, 29n, w35) : Word(64n)} = RWP.fits_to_pad(35n, 29n, RWP.new_ptr(kw), hnp_f)
  +c131_35 = Sd.Word.low(35n, 29n, Rt.Rt.u64(131072, 0))
  +hle35 : {Nat.is_le(Word.to_nat(35n, c131_35), Word.to_nat(35n, w35)) == True{} : Bool} =
    (%Equal.sym(Nat, Word.to_nat(35n, c131_35), RWP.C131072(), RWP.c131_35_nat()) :
       {Nat.is_le(_, Word.to_nat(35n, w35)) == True{} : Bool}
     %RWP.pad_nat(35n, 29n, w35) : {Nat.is_le(RWP.C131072(), _) == True{} : Bool}
     %hw35 : {Nat.is_le(RWP.C131072(), Word.to_nat(64n, _)) == True{} : Bool}
     hle131)
  +hdiff_pad : {diff == Sd.Word.pad(35n, 29n, Word.sub(35n, w35, c131_35)) : Word(64n)} =
    Equal.trans(Word(64n), diff, Word.sub(64n, Sd.Word.pad(35n, 29n, w35), Rt.Rt.u64(131072, 0)),
      Sd.Word.pad(35n, 29n, Word.sub(35n, w35, c131_35)),
      Equal.cong(Word(64n), Word(64n), z => Word.sub(64n, z, Rt.Rt.u64(131072, 0)), RWP.new_ptr(kw), Sd.Word.pad(35n, 29n, w35), hw35),
      RWP.sub_pad(35n, 29n, w35, c131_35, hle35))
  +hdiff_f : {RWP.fits_bits(35n, 64n, diff) == True{} : Bool} =
    (%Equal.sym(Word(64n), diff, Sd.Word.pad(35n, 29n, Word.sub(35n, w35, c131_35)), hdiff_pad) : {RWP.fits_bits(35n, 64n, _) == True{} : Bool}
     RWP.fits_pad(35n, 29n, Word.sub(35n, w35, c131_35)))
  +dp = Word.add(64n, diff, Rt.Rt.u64(65535, 0))
  +hdp_f : {RWP.fits_bits(36n, 64n, dp) == True{} : Bool} =
    RWP.fits_adc(35n, 64n, diff, Rt.Rt.u64(65535, 0), False{}, hdiff_f, {==})
  +hdp_nat : {Word.to_nat(64n, dp) == Nat.add(D, RWP.C65535()) : Nat} =
    Equal.trans(Nat, Word.to_nat(64n, dp), Nat.add(D, Word.to_nat(64n, Rt.Rt.u64(65535, 0))), Nat.add(D, RWP.C65535()),
      WA.nc(64n, diff, Rt.Rt.u64(65535, 0), False{}, RWP.fits_cout(35n, 64n, diff, Rt.Rt.u64(65535, 0), False{}, {==}, hdiff_f, {==})),
      Equal.cong(Nat, Nat, z => Nat.add(D, z), Word.to_nat(64n, Rt.Rt.u64(65535, 0)), RWP.C65535(), RWP.u64_65535_nat()))
  +hd64_f20 : {RWP.fits_bits(20n, 64n, RWP.grow_delta64(kw)) == True{} : Bool} =
    RWP.fits_shr_by(16n, 20n, 64n, dp, hdp_f)
  +hd64_f32 : {RWP.fits_bits(32n, 64n, RWP.grow_delta64(kw)) == True{} : Bool} =
    RWP.fits_add(12n, 20n, 64n, RWP.grow_delta64(kw), hd64_f20)
  +hd64_nat : {Word.to_nat(64n, RWP.grow_delta64(kw)) == WWr.hn(16n, Nat.add(D, RWP.C65535())) : Nat} =
    Equal.trans(Nat, Word.to_nat(64n, Sd.Word.shr_by(64n, 16n, dp)),
      WWr.hn(16n, Word.to_nat(64n, dp)), WWr.hn(16n, Nat.add(D, RWP.C65535())),
      RWP.word_shr_by_nat(64n, 16n, dp),
      Equal.cong(Nat, Nat, z => WWr.hn(16n, z), Word.to_nat(64n, dp), Nat.add(D, RWP.C65535()), hdp_nat))
  +hd32_f20 : {RWP.fits_bits(20n, 32n, Sd.Word.low(32n, 32n, RWP.grow_delta64(kw))) == True{} : Bool} =
    RWP.fits_low_bits(20n, 12n, 32n, RWP.grow_delta64(kw), hd64_f20)
  +hd32_nat : {U32.to_nat(RWP.grow_delta32(kw)) == WWr.hn(16n, Nat.add(D, RWP.C65535())) : Nat} =
    Equal.trans(Nat, Word.to_nat(32n, Sd.Word.low(32n, 32n, RWP.grow_delta64(kw))),
      Word.to_nat(64n, RWP.grow_delta64(kw)), WWr.hn(16n, Nat.add(D, RWP.C65535())),
      RWP.fits_low_nat(32n, 32n, RWP.grow_delta64(kw), hd64_f32), hd64_nat)
  +hadd_co : {WA.cout(32n, WA.bits(2), Sd.Word.low(32n, 32n, RWP.grow_delta64(kw)), False{}) == False{} : Bool} =
    RWP.fits_cout(20n, 32n, WA.bits(2), Sd.Word.low(32n, 32n, RWP.grow_delta64(kw)), False{}, {==}, {==}, hd32_f20)
  Equal.trans(Nat, U32.to_nat(U32.add(2, RWP.grow_delta32(kw))),
    Nat.add(2n, U32.to_nat(RWP.grow_delta32(kw))), Nat.add(2n, WWr.hn(16n, Nat.add(D, RWP.C65535()))),
    WA.nc(32n, WA.bits(2), Sd.Word.low(32n, 32n, RWP.grow_delta64(kw)), False{}, hadd_co),
    Equal.cong(Nat, Nat, z => Nat.add(2n, z), U32.to_nat(RWP.grow_delta32(kw)), WWr.hn(16n, Nat.add(D, RWP.C65535())), hd32_nat))

def RWP.grow_delta_spec(
  +kw: Word(32n),
  +hgt: {In.Int.is_gt_u(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)) == True{} : Bool}
) -> Pair({U32.to_nat(U32.add(2, RWP.grow_delta32(kw))) == Nat.add(2n, WWr.hn(16n, Nat.add(Word.to_nat(64n, Word.sub(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0))), RWP.C65535()))) : Nat},
          Pair({U32.is_ge(U32.add(2, RWP.grow_delta32(kw)), 2) == True{} : Bool},
               {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, U32.to_nat(U32.add(2, RWP.grow_delta32(kw))))) == True{} : Bool})):
  +diff = Word.sub(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0))
  +D = Word.to_nat(64n, diff)
  +hadd_nat = RWP.grow_delta_add_nat(kw, hgt)
  +hle131_raw : {Nat.is_le(Word.to_nat(64n, Rt.Rt.u64(131072, 0)), Word.to_nat(64n, RWP.new_ptr(kw))) == True{} : Bool} =
    (%Equal.sym(Nat, Word.to_nat(64n, Rt.Rt.u64(131072, 0)), RWP.C131072(), RWP.u64_131072_nat()) :
       {Nat.is_le(_, Word.to_nat(64n, RWP.new_ptr(kw))) == True{} : Bool}
     RWP.gt_131_to_ge(RWP.new_ptr(kw), hgt))
  +hdiff_nat : {Nat.add(D, RWP.C131072()) == Word.to_nat(64n, RWP.new_ptr(kw)) : Nat} =
    Equal.trans(Nat, Nat.add(D, RWP.C131072()), Nat.add(D, Word.to_nat(64n, Rt.Rt.u64(131072, 0))), Word.to_nat(64n, RWP.new_ptr(kw)),
      Equal.cong(Nat, Nat, z => Nat.add(D, z), RWP.C131072(), Word.to_nat(64n, Rt.Rt.u64(131072, 0)),
        Equal.sym(Nat, Word.to_nat(64n, Rt.Rt.u64(131072, 0)), RWP.C131072(), RWP.u64_131072_nat())),
      WWr.sub.nat(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), hle131_raw))
  +hge2 : {U32.is_ge(U32.add(2, RWP.grow_delta32(kw)), 2) == True{} : Bool} =
    (%WA.cmp.nat(32n, WA.bits(U32.add(2, RWP.grow_delta32(kw))), WA.bits(2)) : {Cmp.is_ge(_) == True{} : Bool}
     %Equal.sym(Nat, U32.to_nat(U32.add(2, RWP.grow_delta32(kw))), Nat.add(2n, WWr.hn(16n, Nat.add(D, RWP.C65535()))), hadd_nat) :
       {Cmp.is_ge(Nat.cmp(_, 2n)) == True{} : Bool}
     WA.ge.add(2n, WWr.hn(16n, Nat.add(D, RWP.C65535()))))
  +hcov : {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, U32.to_nat(U32.add(2, RWP.grow_delta32(kw))))) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(U32.add(2, RWP.grow_delta32(kw))), Nat.add(2n, WWr.hn(16n, Nat.add(D, RWP.C65535()))), hadd_nat) :
       {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, _)) == True{} : Bool}
     %Equal.sym(Nat, WWr.dn(16n, Nat.add(2n, WWr.hn(16n, Nat.add(D, RWP.C65535())))), Nat.add(RWP.C131072(), WWr.dn(16n, WWr.hn(16n, Nat.add(D, RWP.C65535())))),
        RWP.dn_add(16n, 2n, WWr.hn(16n, Nat.add(D, RWP.C65535())))) :
       {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), _) == True{} : Bool}
     %hdiff_nat : {Nat.is_le(_, Nat.add(RWP.C131072(), WWr.dn(16n, WWr.hn(16n, Nat.add(D, RWP.C65535()))))) == True{} : Bool}
     %WA.add.comm(RWP.C131072(), D) : {Nat.is_le(_, Nat.add(RWP.C131072(), WWr.dn(16n, WWr.hn(16n, Nat.add(D, RWP.C65535()))))) == True{} : Bool}
     %Equal.sym(Bool, Nat.is_le(Nat.add(RWP.C131072(), D), Nat.add(RWP.C131072(), WWr.dn(16n, WWr.hn(16n, Nat.add(D, RWP.C65535()))))),
        Nat.is_le(D, WWr.dn(16n, WWr.hn(16n, Nat.add(D, RWP.C65535())))),
        WWr.add.le(RWP.C131072(), D, WWr.dn(16n, WWr.hn(16n, Nat.add(D, RWP.C65535()))))) : {_ == True{} : Bool}
     RWP.round_up_ge(16n, D, RWP.C65535(), RWP.c65535_succ()))
  Tuple{hadd_nat, Tuple{hge2, hcov}}

def RWP.le_2_of_dn16(+p: Nat, h: {Nat.is_le(RWP.C131072(), WWr.dn(16n, p)) == True{} : Bool}) -> {Nat.is_le(2n, p) == True{} : Bool}:
  RWP.dn_le_cancel(16n, 2n, p, h)

def RWP.add_sub_cancel(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n _: RWP.sub_zero(b)
    case 1n+_ 0n: WF.ft({Nat.add(a, Nat.sub(0n, a)) == 0n : Nat}, h)
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(ap, Nat.sub(bp, ap)), bp, RWP.add_sub_cancel(ap, bp, h))

# When new_ptr <= dn(16n, U32.to_nat(lim)), 2 + grow_delta32 <= lim
def RWP.grow_delta_le_lim.go(
  +kw: Word(32n), +lim: U32,
  +hgt: {In.Int.is_gt_u(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)) == True{} : Bool},
  +hnp_le: {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, U32.to_nat(lim))) == True{} : Bool},
  hadd_nat: {U32.to_nat(U32.add(2, RWP.grow_delta32(kw))) == Nat.add(2n, WWr.hn(16n, Nat.add(Word.to_nat(64n, Word.sub(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0))), RWP.C65535()))) : Nat}
) -> {U32.is_le(U32.add(2, RWP.grow_delta32(kw)), lim) == True{} : Bool}:
  +diff = Word.sub(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0))
  +D = Word.to_nat(64n, diff)
  +hle131 : {Nat.is_le(RWP.C131072(), Word.to_nat(64n, RWP.new_ptr(kw))) == True{} : Bool} =
    RWP.gt_131_to_ge(RWP.new_ptr(kw), hgt)
  +hle131_raw : {Nat.is_le(Word.to_nat(64n, Rt.Rt.u64(131072, 0)), Word.to_nat(64n, RWP.new_ptr(kw))) == True{} : Bool} =
    (%Equal.sym(Nat, Word.to_nat(64n, Rt.Rt.u64(131072, 0)), RWP.C131072(), RWP.u64_131072_nat()) :
       {Nat.is_le(_, Word.to_nat(64n, RWP.new_ptr(kw))) == True{} : Bool}; hle131)
  +hdiff_nat : {Nat.add(D, RWP.C131072()) == Word.to_nat(64n, RWP.new_ptr(kw)) : Nat} =
    Equal.trans(Nat, Nat.add(D, RWP.C131072()), Nat.add(D, Word.to_nat(64n, Rt.Rt.u64(131072, 0))), Word.to_nat(64n, RWP.new_ptr(kw)),
      Equal.cong(Nat, Nat, z => Nat.add(D, z), RWP.C131072(), Word.to_nat(64n, Rt.Rt.u64(131072, 0)),
        Equal.sym(Nat, Word.to_nat(64n, Rt.Rt.u64(131072, 0)), RWP.C131072(), RWP.u64_131072_nat())),
      WWr.sub.nat(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), hle131_raw))
  +hL2 : {Nat.is_le(2n, U32.to_nat(lim)) == True{} : Bool} =
    RWP.le_2_of_dn16(U32.to_nat(lim), RWP.le_trans(RWP.C131072(), Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, U32.to_nat(lim)), hle131, hnp_le))
  +B = Nat.sub(U32.to_nat(lim), 2n)
  +hlim_eq : {Nat.add(2n, B) == U32.to_nat(lim) : Nat} = RWP.add_sub_cancel(2n, U32.to_nat(lim), hL2)
  +hD_le : {Nat.is_le(D, WWr.dn(16n, B)) == True{} : Bool} =
    RWP.add_le_cancel(RWP.C131072(), D, WWr.dn(16n, B),
      (%Equal.sym(Nat, Nat.add(RWP.C131072(), D), Nat.add(D, RWP.C131072()), WA.add.comm(RWP.C131072(), D)) : {Nat.is_le(_, Nat.add(RWP.C131072(), WWr.dn(16n, B))) == True{} : Bool}
       %Equal.sym(Nat, Nat.add(D, RWP.C131072()), Word.to_nat(64n, RWP.new_ptr(kw)), hdiff_nat) : {Nat.is_le(_, Nat.add(RWP.C131072(), WWr.dn(16n, B))) == True{} : Bool}
       %RWP.dn_add(16n, 2n, B) : {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), _) == True{} : Bool}
       %Equal.sym(Nat, Nat.add(2n, B), U32.to_nat(lim), hlim_eq) : {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, _)) == True{} : Bool}
       hnp_le))
  +hdelta_le : {Nat.is_le(WWr.hn(16n, Nat.add(D, RWP.C65535())), B) == True{} : Bool} =
    RWP.round_up_le(16n, D, B, RWP.C65535(), RWP.c65535_succ(), hD_le)
  %Equal.sym(Bool, U32.is_le(U32.add(2, RWP.grow_delta32(kw)), lim), Nat.is_le(U32.to_nat(U32.add(2, RWP.grow_delta32(kw))), U32.to_nat(lim)),
    WWr.u32.le(U32.add(2, RWP.grow_delta32(kw)), lim)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.add(2, RWP.grow_delta32(kw))), Nat.add(2n, WWr.hn(16n, Nat.add(D, RWP.C65535()))), hadd_nat) :
    {Nat.is_le(_, U32.to_nat(lim)) == True{} : Bool}
  %hlim_eq : {Nat.is_le(Nat.add(2n, WWr.hn(16n, Nat.add(D, RWP.C65535()))), _) == True{} : Bool}
  hdelta_le

def RWP.grow_delta_le_lim(
  +kw: Word(32n), +lim: U32,
  +hgt: {In.Int.is_gt_u(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)) == True{} : Bool},
  hnp_le: {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, U32.to_nat(lim))) == True{} : Bool}
) -> {U32.is_le(U32.add(2, RWP.grow_delta32(kw)), lim) == True{} : Bool}:
  RWP.grow_delta_le_lim.go(kw, lim, hgt, hnp_le, RWP.grow_delta_add_nat(kw, hgt))

# Memory bounds helpers (Mem.fits for [0..4), [4..8), Ex.Wasm.fits for [0..8) and [65544..65544+k))
def RWP.gt_or_eq_to_le(a: Nat, b: Nat, h: {Cmp.is_ge(Nat.cmp(a, b)) == True{} : Bool}) ->
  {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: WF.ft({Nat.is_le(b, 0n) == True{} : Bool}, h)
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: RWP.gt_or_eq_to_le(ap, bp, h)

def RWP.u32_ge_to_nat_le(a: U32, b: U32, h: {U32.is_ge(a, b) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(b), U32.to_nat(a)) == True{} : Bool}:
  match a b:
    case U32{+aw} U32{+bw}:
      RWP.gt_or_eq_to_le(Word.to_nat(32n, aw), Word.to_nat(32n, bw),
        (%Equal.sym(Cmp, Nat.cmp(Word.to_nat(32n, aw), Word.to_nat(32n, bw)), Word.cmp(32n, aw, bw), WA.cmp.nat(32n, aw, bw)) : {Cmp.is_ge(_) == True{} : Bool}; h))

def RWP.cmp_cat_lt(k: Nat, -m: Nat, a: Word(k), b: Word(k), +hi1: Word(m), +hi2: Word(m),
  hlt: {Word.cmp(m, hi1, hi2) == LT{} : Cmp}
) -> {Word.cmp(Nat.add(k, m), Sd.Word.cat(k, m, a, hi1), Sd.Word.cat(k, m, b, hi2)) == LT{} : Cmp}:
  match k:
    case 0n:
      match a b:
        case WNil{} WNil{}: hlt
    case 1n+kp:
      match a b:
        case WCon{x, at} WCon{y, bt}:
          %Equal.sym(Cmp, Word.cmp(Nat.add(kp, m), Sd.Word.cat(kp, m, at, hi1), Sd.Word.cat(kp, m, bt, hi2)), LT{},
            RWP.cmp_cat_lt(kp, m, at, bt, hi1, hi2, hlt)) : {Word.cmp.fin(x, y, _) == LT{} : Cmp}
          {==}

def RWP.cmp_is_lt_eq(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {c == LT{} : Cmp}:
  match c:
    case LT{}: {==}
    case EQ{}: WF.ft({EQ{} == LT{} : Cmp}, h)
    case GT{}: WF.ft({GT{} == LT{} : Cmp}, h)

def RWP.u32_gt0_of_ge2(p: U32, hge: {U32.is_ge(p, 2) == True{} : Bool}) ->
  {Word.cmp(64n, Word.zero(64n), Ex.Wasm.w64(p)) == LT{} : Cmp}:
  match p:
    case U32{+pw}:
      +hge_nat : {Nat.is_le(2n, Word.to_nat(32n, pw)) == True{} : Bool} =
        RWP.u32_ge_to_nat_le(U32{pw}, 2, hge)
      +hlt0 : {Nat.is_lt(0n, Word.to_nat(64n, Sd.Word.pad(32n, 32n, pw))) == True{} : Bool} =
        (%Equal.sym(Nat, Word.to_nat(64n, Sd.Word.pad(32n, 32n, pw)), Word.to_nat(32n, pw), RWP.pad_nat(32n, 32n, pw)) : {Nat.is_lt(0n, _) == True{} : Bool}
         RWP.lt_le_trans(0n, 2n, Word.to_nat(32n, pw), {==}, hge_nat))
      %WA.cmp.nat(64n, Word.zero(64n), Sd.Word.pad(32n, 32n, pw)) : {_ == LT{} : Cmp}
      RWP.cmp_is_lt_eq(Nat.cmp(0n, Word.to_nat(64n, Sd.Word.pad(32n, 32n, pw))), hlt0)

def RWP.mem_fits_0_4(+p: U32, hge: {U32.is_ge(p, 2) == True{} : Bool}) ->
  {Mm.Wasm.Mem.fits(Ex.Wasm.w64(p), Word.zero(80n), Rt.Rt.u64(4, 0)) == True{} : Bool}:
  +c4_16 = Sd.Word.low(16n, 64n, Mm.Wasm.Mem.wide(Rt.Rt.u64(4, 0)))
  %Equal.sym(Cmp, Word.cmp(80n, Sd.Word.cat(16n, 64n, c4_16, Word.zero(64n)), Mm.Wasm.Mem.size_bytes(Ex.Wasm.w64(p))), LT{},
    RWP.cmp_cat_lt(16n, 64n, c4_16, Word.zero(16n), Word.zero(64n), Ex.Wasm.w64(p), RWP.u32_gt0_of_ge2(p, hge))) :
    {Cmp.is_le(_) == True{} : Bool}
  {==}

def RWP.mem_fits_4_4(+p: U32, hge: {U32.is_ge(p, 2) == True{} : Bool}) ->
  {Mm.Wasm.Mem.fits(Ex.Wasm.w64(p), Mm.Wasm.Mem.wide(Rt.Rt.u64(4, 0)), Rt.Rt.u64(4, 0)) == True{} : Bool}:
  +c8_16 = Sd.Word.low(16n, 64n, Mm.Wasm.Mem.wide(Rt.Rt.u64(8, 0)))
  %Equal.sym(Cmp, Word.cmp(80n, Sd.Word.cat(16n, 64n, c8_16, Word.zero(64n)), Mm.Wasm.Mem.size_bytes(Ex.Wasm.w64(p))), LT{},
    RWP.cmp_cat_lt(16n, 64n, c8_16, Word.zero(16n), Word.zero(64n), Ex.Wasm.w64(p), RWP.u32_gt0_of_ge2(p, hge))) :
    {Cmp.is_le(_) == True{} : Bool}
  {==}

def RWP.ex_fits_0_8(+p: U32, hge: {U32.is_ge(p, 2) == True{} : Bool}) ->
  {Ex.Wasm.fits(p, 0, 8) == True{} : Bool}:
  +hlt : {Nat.is_lt(0n, U32.to_nat(p)) == True{} : Bool} =
    RWP.lt_le_trans(0n, 2n, U32.to_nat(p), {==}, RWP.u32_ge_to_nat_le(p, 2, hge))
  %Equal.sym(Bool, U32.is_lt(0, p), Nat.is_lt(0n, U32.to_nat(p)), WWr.u32.lt(0, p)) : {_ == True{} : Bool}
  hlt

def RWP.u32_w64_round(p: U32) -> {Ex.Wasm.u32(Ex.Wasm.w64(p)) == p : U32}:
  match p:
    case U32{pw}: Equal.cong(Word(32n), U32, w => U32{w}, Sd.Word.low(32n, 32n, Sd.Word.pad(32n, 32n, pw)), pw, WF.low_pad(32n, 32n, pw))

def RWP.w64_nat(p: U32) -> {Word.to_nat(64n, Ex.Wasm.w64(p)) == U32.to_nat(p) : Nat}:
  match p:
    case U32{pw}: RWP.pad_nat(32n, 32n, pw)

def RWP.ex_fits_65544(
  +p: U32, +k: U32,
  hp_le: {U32.is_le(p, 65536) == True{} : Bool},
  hcov: {Nat.is_le(Nat.add(RWP.C65544(), U32.to_nat(k)), WWr.dn(16n, U32.to_nat(p))) == True{} : Bool}
) -> {Ex.Wasm.fits(p, 65544, k) == True{} : Bool}:
  %Equal.sym(Bool, Ex.Wasm.fits(p, 65544, k), Old.Wasm.fits(p, 65544, k), WBy.fits.old(p, 65544, k)) : {_ == True{} : Bool}
  +hp64 = Ex.Wasm.w64(p)
  +hup = RWP.u32_w64_round(p)
  +h1 : {Ex.Wasm.w64(Ex.Wasm.u32(hp64)) == hp64 : Word(64n)} =
    Equal.cong(U32, Word(64n), u => Ex.Wasm.w64(u), Ex.Wasm.u32(hp64), p, hup)
  +hp_le2 : {U32.is_le(Ex.Wasm.u32(hp64), 65536) == True{} : Bool} =
    (%Equal.sym(U32, Ex.Wasm.u32(hp64), p, hup) : {U32.is_le(_, 65536) == True{} : Bool}; hp_le)
  +hfits = WWr.fits.nat(hp64, WA.bits(65544), k, h1, hp_le2)
  %hup : {Old.Wasm.fits(_, 65544, k) == True{} : Bool}
  %Equal.sym(Bool, Old.Wasm.fits(Ex.Wasm.u32(hp64), 65544, k),
    Nat.is_le(Nat.add(U32.to_nat(65544), U32.to_nat(k)), Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(hp64))), hfits) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(65544), RWP.C65544(), RWP.u32_65544_nat()) :
    {Nat.is_le(Nat.add(_, U32.to_nat(k)), Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(hp64))) == True{} : Bool}
  %Equal.sym(Nat, Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(hp64)), WWr.dn(16n, Word.to_nat(64n, hp64)), WWr.size.nat(hp64)) :
    {Nat.is_le(Nat.add(RWP.C65544(), U32.to_nat(k)), _) == True{} : Bool}
  %Equal.sym(Nat, Word.to_nat(64n, hp64), U32.to_nat(p), RWP.w64_nat(p)) :
    {Nat.is_le(Nat.add(RWP.C65544(), U32.to_nat(k)), WWr.dn(16n, _)) == True{} : Bool}
  hcov

# Ex.Wasm.limit32(m, None{}) vs Pg.Program.memory(m)
def RWP.limit32_le_65536.if(
  b: Bool, +m: Word(64n),
  +eb: {Cmp.is_le(Word.cmp(64n, m, Ex.Wasm.w64(65536))) == b : Bool}
) -> {U32.is_le(Bool.pick(U32, b, Ex.Wasm.u32(m), 65536), 65536) == True{} : Bool}:
  match b:
    case False{}: {==}
    case True{}:
      %WNt.le.pad(32n, 32n, m, WA.bits(65536), eb) : {Cmp.is_le(_) == True{} : Bool}
      eb

def RWP.limit32_le_65536(+m: Word(64n)) -> {U32.is_le(Ex.Wasm.limit32(m, None{}), 65536) == True{} : Bool}:
  RWP.limit32_le_65536.if(Cmp.is_le(Word.cmp(64n, m, Ex.Wasm.w64(65536))), m, {==})

def RWP.min_under(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.min(a, b) == a : Nat}:
  match a b:
    case 0n _: {==}
    case 1n+_ 0n: WF.ft({Nat.min(a, 0n) == a : Nat}, h)
    case 1n+ap 1n+bp: Equal.cong(Nat, Nat, z => 1n+z, Nat.min(ap, bp), ap, RWP.min_under(ap, bp, h))

def RWP.min_over(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> {Nat.min(a, b) == b : Nat}:
  match a b:
    case 0n 0n: WF.tf({Nat.min(0n, 0n) == 0n : Nat}, h)
    case 0n 1n+_: WF.tf({Nat.min(0n, b) == b : Nat}, h)
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: Equal.cong(Nat, Nat, z => 1n+z, Nat.min(ap, bp), bp, RWP.min_over(ap, bp, h))

def RWP.limit32_nat.if(
  b: Bool, +m: Word(64n),
  +eb: {Cmp.is_le(Word.cmp(64n, m, Ex.Wasm.w64(65536))) == b : Bool}
) -> {U32.to_nat(Bool.pick(U32, b, Ex.Wasm.u32(m), 65536)) == Nat.min(Word.to_nat(64n, m), 65536n) : Nat}:
  match b:
    case True{}:
      +hcmp : {Nat.is_le(Word.to_nat(64n, m), 65536n) == True{} : Bool} =
        (%Equal.sym(Cmp, Nat.cmp(Word.to_nat(64n, m), 65536n), Word.cmp(64n, m, Ex.Wasm.w64(65536)), WA.cmp.nat(64n, m, Ex.Wasm.w64(65536))) : {Cmp.is_le(_) == True{} : Bool}; eb)
      +hm_pad : {m == Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, m)) : Word(64n)} =
        WA.hz(32n, 32n, m, WA.bits(65536), eb)
      Equal.trans(Nat, Word.to_nat(32n, Sd.Word.low(32n, 32n, m)), Word.to_nat(64n, m), Nat.min(Word.to_nat(64n, m), 65536n),
        Equal.trans(Nat, Word.to_nat(32n, Sd.Word.low(32n, 32n, m)), Word.to_nat(64n, Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, m))), Word.to_nat(64n, m),
          Equal.sym(Nat, Word.to_nat(64n, Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, m))), Word.to_nat(32n, Sd.Word.low(32n, 32n, m)),
            RWP.pad_nat(32n, 32n, Sd.Word.low(32n, 32n, m))),
          Equal.cong(Word(64n), Nat, w => Word.to_nat(64n, w), Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, m)), m,
            Equal.sym(Word(64n), m, Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, m)), hm_pad))),
        Equal.sym(Nat, Nat.min(Word.to_nat(64n, m), 65536n), Word.to_nat(64n, m), RWP.min_under(Word.to_nat(64n, m), 65536n, hcmp)))
    case False{}:
      +hcmp : {Nat.is_le(Word.to_nat(64n, m), 65536n) == False{} : Bool} =
        (%Equal.sym(Cmp, Nat.cmp(Word.to_nat(64n, m), 65536n), Word.cmp(64n, m, Ex.Wasm.w64(65536)), WA.cmp.nat(64n, m, Ex.Wasm.w64(65536))) : {Cmp.is_le(_) == False{} : Bool}; eb)
      Equal.sym(Nat, Nat.min(Word.to_nat(64n, m), 65536n), 65536n, RWP.min_over(Word.to_nat(64n, m), 65536n, hcmp))

def RWP.limit32_nat(+m: Word(64n)) -> {U32.to_nat(Ex.Wasm.limit32(m, None{})) == Nat.min(Word.to_nat(64n, m), 65536n) : Nat}:
  RWP.limit32_nat.if(Cmp.is_le(Word.cmp(64n, m, Ex.Wasm.w64(65536))), m, {==})

def RWP.mul_65536_eq(+a: Nat, +b: Nat, +y: Nat, h: {a == b : Nat}) -> {Nat.mul(a, y) == Nat.mul(b, y) : Nat}:
  Equal.cong(Nat, Nat, x => Nat.mul(x, y), a, b, h)

def RWP.prog_mem_eq_dn(+m: Word(64n)) ->
  {Pg.Program.memory(m) == WWr.dn(16n, U32.to_nat(Ex.Wasm.limit32(m, None{}))) : Nat}:
  +y = Nat.min(Word.to_nat(64n, m), 65536n)
  Equal.trans(Nat, Nat.mul(65536n, y), Nat.mul(WWr.dn(16n, 1n), y), WWr.dn(16n, U32.to_nat(Ex.Wasm.limit32(m, None{}))),
    RWP.mul_65536_eq(65536n, WWr.dn(16n, 1n), y, {==}),
    Equal.trans(Nat, Nat.mul(WWr.dn(16n, 1n), y), WWr.dn(16n, y), WWr.dn(16n, U32.to_nat(Ex.Wasm.limit32(m, None{}))),
      RWP.mul_dn(16n, y),
      Equal.cong(Nat, Nat, z => WWr.dn(16n, z), y, U32.to_nat(Ex.Wasm.limit32(m, None{})),
        Equal.sym(Nat, U32.to_nat(Ex.Wasm.limit32(m, None{})), y, RWP.limit32_nat(m)))))

# Program.need -> len(i) + 131072 <= Program.memory(m) when Bk.Book.read(p) == Some{ds}
def RWP.bytes_size_ge_len(i: List<&2, Word(8n)>) ->
  {Nat.is_le(List.length(&2, Word(8n), i), Pg.Term.size(Pg.Program.bytes(i))) == True{} : Bool}:
  match i:
    case Nil{}: {==}
    case Con{+b, +rest}:
      +h = RWP.bytes_size_ge_len(rest)
      +h1 : {Nat.is_le(List.length(&2, Word(8n), rest), Nat.add(Pg.Term.size(Pg.Program.word(8n, b)), 1n+Nat.add(Pg.Term.size(Pg.Program.bytes(rest)), 1n))) == True{} : Bool} =
        RWP.le_trans(List.length(&2, Word(8n), rest), Pg.Term.size(Pg.Program.bytes(rest)),
          Nat.add(Pg.Term.size(Pg.Program.word(8n, b)), 1n+Nat.add(Pg.Term.size(Pg.Program.bytes(rest)), 1n)),
          h,
          RWP.le_trans(Pg.Term.size(Pg.Program.bytes(rest)), 1n+Nat.add(Pg.Term.size(Pg.Program.bytes(rest)), 1n),
            Nat.add(Pg.Term.size(Pg.Program.word(8n, b)), 1n+Nat.add(Pg.Term.size(Pg.Program.bytes(rest)), 1n)),
            RWP.le_succ_r(Pg.Term.size(Pg.Program.bytes(rest)), Nat.add(Pg.Term.size(Pg.Program.bytes(rest)), 1n),
              RWP.le_add_r(Pg.Term.size(Pg.Program.bytes(rest)), 1n)),
            RWP.le_add_l(Pg.Term.size(Pg.Program.word(8n, b)), 1n+Nat.add(Pg.Term.size(Pg.Program.bytes(rest)), 1n))))
      RWP.le_succ_r(List.length(&2, Word(8n), rest),
        1n+Nat.add(Pg.Term.size(Pg.Program.word(8n, b)), 1n+Nat.add(Pg.Term.size(Pg.Program.bytes(rest)), 1n)),
        RWP.le_succ_r(List.length(&2, Word(8n), rest),
          Nat.add(Pg.Term.size(Pg.Program.word(8n, b)), 1n+Nat.add(Pg.Term.size(Pg.Program.bytes(rest)), 1n)), h1))

def RWP.largest_go_ge_start(n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term) ->
  {Nat.is_le(Pg.Term.size(t), Pg.Program.largest.go(n, ds, t)) == True{} : Bool}:
  match n:
    case 0n: RWP.le_refl(Pg.Term.size(t))
    case 1n+m: RWP.le_max_l(Pg.Term.size(t), Pg.Program.largest.next(El.Eval.step(ds, t), u => Pg.Program.largest.go(m, ds, u)))

def RWP.need_to_mem_bound(
  +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +m: Word(64n), +ds: List<&2, Bk.Def>,
  hread: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}
) -> {Nat.is_le(Nat.add(List.length(&2, Word(8n), i), 131072n), Pg.Program.memory(m)) == True{} : Bool}:
  +hl_go : {Nat.is_le(List.length(&2, Word(8n), i), Pg.Program.largest.go(n, ds, Pg.Program.start(i))) == True{} : Bool} =
    RWP.le_trans(List.length(&2, Word(8n), i), Pg.Term.size(Pg.Program.start(i)), Pg.Program.largest.go(n, ds, Pg.Program.start(i)),
      RWP.le_succ_r(List.length(&2, Word(8n), i), 1n+Pg.Term.size(Pg.Program.bytes(i)),
        RWP.le_succ_r(List.length(&2, Word(8n), i), Pg.Term.size(Pg.Program.bytes(i)), RWP.bytes_size_ge_len(i))),
      RWP.largest_go_ge_start(n, ds, Pg.Program.start(i)))
  +hl : {Nat.is_le(List.length(&2, Word(8n), i), Pg.Program.largest(p, i, n)) == True{} : Bool} =
    (%Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, hread) :
       {Nat.is_le(List.length(&2, Word(8n), i), Pg.Program.largest.of(_, i, n)) == True{} : Bool}
     hl_go)
  +hsum : {Nat.is_le(List.length(&2, Word(8n), i), Nat.mul(64n, Nat.add(Pg.Program.size(p), Pg.Program.largest(p, i, n)))) == True{} : Bool} =
    RWP.le_trans(List.length(&2, Word(8n), i), Nat.add(Pg.Program.size(p), Pg.Program.largest(p, i, n)),
      Nat.mul(64n, Nat.add(Pg.Program.size(p), Pg.Program.largest(p, i, n))),
      RWP.le_trans(List.length(&2, Word(8n), i), Pg.Program.largest(p, i, n), Nat.add(Pg.Program.size(p), Pg.Program.largest(p, i, n)),
        hl, RWP.le_add_l(Pg.Program.size(p), Pg.Program.largest(p, i, n))),
      RWP.le_add_r(Nat.add(Pg.Program.size(p), Pg.Program.largest(p, i, n)), Nat.mul(63n, Nat.add(Pg.Program.size(p), Pg.Program.largest(p, i, n)))))
  +h131 : {Nat.is_le(131072n, 16777216n) == True{} : Bool} = {==}
  RWP.le_trans(Nat.add(List.length(&2, Word(8n), i), 131072n), Pg.Program.need(p, i, n), Pg.Program.memory(m),
    RWP.add_le_mono(List.length(&2, Word(8n), i), Nat.mul(64n, Nat.add(Pg.Program.size(p), Pg.Program.largest(p, i, n))), 131072n, 16777216n, hsum, h131),
    big)



# Section 5: Symbolic Execution of RP.id_module_bytes() at Fixed Fuel (120n)
# --------------------------------------------------------------------------

def RWP.code_body(c: Dc.Wasm.Code) -> List<&2, Sx.Wasm.Instr>:
  match c:
    case Dc.Wasm.Code{_, b}: b

def RWP.mod() -> Sx.Wasm.Module:
  RP.RP.linked_module(RP.RP.code.id_entry())

def RWP.canon() -> List<&2, U32>:
  Vd.Wasm.valid.canon(Wn.Wasm.module.types(RWP.mod()), Wn.Wasm.module.types(RWP.mod()), Nil{}, 0)

def RWP.fx(m: Word(64n), rel: Ex.Wasm.Relaxed) -> Ex.Wasm.Fixed:
  Ex.Wasm.Fixed{RWP.mod(), RWP.canon(), m, rel}

def RWP.mem0() -> Mm.Wasm.Mem:
  Mm.Wasm.Mem{False{}, Rt.Rt.u64(2, 0), None{}, Mm.Wasm.Bytes.zero{}}

def RWP.store(
  mem: Mm.Wasm.Mem, g0: Word(64n), g1: Word(64n), g2: Word(64n), g3: U32,
  gs: List<&2, Bool>, bits: List<&2, Bool>
) -> Ex.Wasm.Store:
  Ex.Wasm.Store{[], [mem],
    [Sx.Wasm.Value.i64{g0}, Sx.Wasm.Value.i64{g1}, Sx.Wasm.Value.i64{g2}, Sx.Wasm.Value.i32{g3}],
    [], [], [], gs, bits}

def RWP.store0(gs: List<&2, Bool>, bits: List<&2, Bool>) -> Ex.Wasm.Store:
  RWP.store(RWP.mem0(), Rt.Rt.u64(65536, 0), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits)

def RWP.Safe(o: Wn.Wasm.Outcome, i: List<&2, Word(8n)>) -> Type:
  Or({o == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome},
    Or({o == Wn.Wasm.Outcome.out_of_memory{} : Wn.Wasm.Outcome},
      Or({o == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome},
        {o == Wn.Wasm.Outcome.refused{} : Wn.Wasm.Outcome})))

# 5a. Output reading and host_run + id_entry execution

def RWP.output_ok(
  +p: U32, +kw: Word(32n), +mem0: Mm.Wasm.Bytes, +i: List<&2, Word(8n)>,
  hge2: {U32.is_ge(p, 2) == True{} : Bool},
  +hle65: {U32.is_le(p, 65536) == True{} : Bool},
  +hcov: {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), WWr.dn(16n, U32.to_nat(p))) == True{} : Bool},
  +hlen: {List.length(&2, Word(8n), i) == Word.to_nat(32n, kw) : Nat}
) -> {Wn.Wasm.run.output(Some{Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, RWP.store_header(Ex.Wasm.write.bytes(i, 65544, mem0), kw)}}) ==
      Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}:
  +mem1 = Ex.Wasm.write.bytes(i, 65544, mem0)
  +mem3 = RWP.store_header(mem1, kw)
  %Equal.sym(U32, Ex.Wasm.u32(Ex.Wasm.w64(p)), p, RWP.u32_w64_round(p)) :
    {Wn.Wasm.run.output.at(Ex.Wasm.fits(_, 0, 8), _, mem3) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}
  %Equal.sym(Bool, Ex.Wasm.fits(p, 0, 8), True{}, RWP.ex_fits_0_8(p, hge2)) :
    {Wn.Wasm.run.output.at(_, p, mem3) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}
  %Equal.sym(Ex.Wasm.Peek<U32>, Ex.Wasm.read32(mem3, 0), Ex.Wasm.Peek{65544, mem3}, RWP.read32_store_header_0(mem1, kw)) :
    {Wn.Wasm.run.output.a(p, _) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}
  %Equal.sym(Ex.Wasm.Peek<U32>, Ex.Wasm.read32(mem3, 4), Ex.Wasm.Peek{U32{kw}, mem3}, RWP.read32_store_header_4(mem1, kw)) :
    {Wn.Wasm.run.output.n(p, 65544, _) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}
  %Equal.sym(Bool, Ex.Wasm.fits(p, 65544, U32{kw}), True{}, RWP.ex_fits_65544(p, U32{kw}, hle65, hcov)) :
    {Wn.Wasm.run.output.if(_, mem3, 65544, U32{kw}) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}
  RWP.with_two32(
    {Wn.Wasm.Outcome.result{Ex.Wasm.read.bytes(Word.to_nat(32n, kw), mem3, 65544)} == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome},
    +T => +hones => hT =>
      +hp_nat : {Nat.is_le(U32.to_nat(p), U32.to_nat(65536)) == True{} : Bool} =
        (%WWr.u32.le(p, 65536) : {_ == True{} : Bool}; hle65)
      +hbd_c : {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), T) == True{} : Bool} =
        RWP.le_trans(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), WWr.dn(16n, U32.to_nat(p)), T, hcov,
          (%hT : {Nat.is_le(WWr.dn(16n, U32.to_nat(p)), _) == True{} : Bool}
           RWP.dn_le(16n, U32.to_nat(p), U32.to_nat(65536), hp_nat)))
      +hbd : {Nat.is_le(Nat.add(U32.to_nat(65544), Word.to_nat(32n, kw)), T) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(65544), RWP.C65544(), RWP.u32_65544_nat()) :
           {Nat.is_le(Nat.add(_, Word.to_nat(32n, kw)), T) == True{} : Bool}; hbd_c)
      +hbd_i : {Nat.is_le(Nat.add(U32.to_nat(65544), List.length(&2, Word(8n), i)), T) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, Word(8n), i), Word.to_nat(32n, kw), hlen) :
           {Nat.is_le(Nat.add(U32.to_nat(65544), _), T) == True{} : Bool}; hbd)
      +hge8 : {Nat.is_le(8n, U32.to_nat(65544)) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(65544), RWP.C65544(), RWP.u32_65544_nat()) :
           {Nat.is_le(8n, _) == True{} : Bool}; RWP.c65544_ge8())
      +hr1 : {Ex.Wasm.read.bytes(Word.to_nat(32n, kw), mem3, 65544) == Ex.Wasm.read.bytes(Word.to_nat(32n, kw), mem1, 65544) : List<&2, Word(8n)>} =
        RWP.read_bytes_store_header(Word.to_nat(32n, kw), mem1, kw, 65544, T, hones, hge8, hbd)
      +hr2 : {Ex.Wasm.read.bytes(Word.to_nat(32n, kw), mem1, 65544) == i : List<&2, Word(8n)>} =
        (%hlen : {Ex.Wasm.read.bytes(_, mem1, 65544) == i : List<&2, Word(8n)>}
         RWP.read_after_write_bytes(i, 65544, mem0, T, hones, hbd_i))
      Equal.cong(List<&2, Word(8n)>, Wn.Wasm.Outcome, bs => Wn.Wasm.Outcome.result{bs},
        Ex.Wasm.read.bytes(Word.to_nat(32n, kw), mem3, 65544), i,
        Equal.trans(List<&2, Word(8n)>, Ex.Wasm.read.bytes(Word.to_nat(32n, kw), mem3, 65544),
          Ex.Wasm.read.bytes(Word.to_nat(32n, kw), mem1, 65544), i, hr1, hr2)))

def RWP.host_run_ok(
  +f_extra: Nat, +m: Word(64n), +rel: Ex.Wasm.Relaxed, +p: U32, +mem1: Mm.Wasm.Bytes,
  +g0: Word(64n), +g1: Word(64n), +g2: Word(64n), +g3: U32,
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>, +kw: Word(32n),
  +hge2: {U32.is_ge(p, 2) == True{} : Bool},
  hg1: {Wn.Wasm.grants.call(cs2, 1n) == True{} : Bool},
  hg2: {Wn.Wasm.grants.call(List.drop(&2, Nat, cs2, 1n), 2n) == True{} : Bool}
) -> {Wn.Wasm.invoke(Nat.add(20n, f_extra),
        Wn.Wasm.Instance{RWP.fx(m, rel), RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem1}, g0, g1, g2, g3, gs, bits), cs2},
        Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{65544}, Sx.Wasm.Value.i32{U32{kw}}]) ==
      Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{0}],
        Wn.Wasm.Instance{RWP.fx(m, rel),
          RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, RWP.store_header(mem1, kw)}, g0, g1, g2, 0, gs, bits),
          List.drop(&2, Nat, List.drop(&2, Nat, cs2, 1n), 1n)},
        20n} : Wn.Wasm.Invoked}:
  +fx = RWP.fx(m, rel)
  +s_init = RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem1}, g0, g1, g2, g3, gs, bits)
  +cs3 = List.drop(&2, Nat, cs2, 1n)
  +cs4 = List.drop(&2, Nat, cs3, 1n)
  +rhs : Wn.Wasm.Invoked = Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{0}],
    Wn.Wasm.Instance{fx, RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, RWP.store_header(mem1, kw)}, g0, g1, g2, 0, gs, bits), cs4}, 20n}
  %Equal.sym(Bool, Wn.Wasm.grants.call(cs2, 1n), True{}, hg1) :
    {Wn.Wasm.invoked(Wn.Wasm.call.pushed(_,
       [Ex.Wasm.Frame{RWP.code_body(RP.RP.code.host_run(8)), Nil{}, 1n, Nil{}, [Sx.Wasm.Value.i32{65544}, Sx.Wasm.Value.i32{U32{kw}}]}],
       s_init, cs3, fs => st => c => Wn.Wasm.call.go(Nat.add(20n, f_extra), 0n, fx, fs, st, c)), fx) == rhs : Wn.Wasm.Invoked}
  %Equal.sym(Bool, Wn.Wasm.grants.call(cs3, 2n), True{}, hg2) :
    {Wn.Wasm.invoked(Wn.Wasm.call.pushed(_,
       [Ex.Wasm.Frame{RWP.code_body(RP.RP.code.id_entry()), Nil{}, 1n, Nil{}, [Sx.Wasm.Value.i64{Rt.Rt.u64(65544, 0)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, kw)}]},
        Ex.Wasm.Frame{[Sx.Wasm.Instr.drop{}, Sx.Wasm.Instr.global_get{3}], Nil{}, 1n, Nil{}, [Sx.Wasm.Value.i32{65544}, Sx.Wasm.Value.i32{U32{kw}}]}],
       RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem1}, g0, g1, g2, 0, gs, bits), cs4,
       fs => st => c => Wn.Wasm.call.go(Nat.add(13n, f_extra), 7n, fx, fs, st, c)), fx) == rhs : Wn.Wasm.Invoked}
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(Ex.Wasm.w64(p), Word.zero(80n), Rt.Rt.u64(4, 0)), True{}, RWP.mem_fits_0_4(p, hge2)) :
    {Wn.Wasm.invoked(Wn.Wasm.call.stepped(
       Ex.Wasm.step.plain(
         Ex.Wasm.stored(Mm.Wasm.Mem.store.if(_, 4n, False{}, Ex.Wasm.w64(p), None{}, mem1, Word.zero(64n), WA.bits(65544)),
           0, Nil{}, RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem1}, g0, g1, g2, 0, gs, bits)),
         [RP.RP.c64n(0), RP.RP.wrap(), Sx.Wasm.Instr.local_get{1}, RP.RP.store32(4), RP.RP.c64n(0), Sx.Wasm.Instr.return{}, RP.RP.c64n(0)],
         Nil{}, 1n, [Sx.Wasm.Value.i64{Rt.Rt.u64(65544, 0)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, kw)}]),
       [Ex.Wasm.Frame{[Sx.Wasm.Instr.drop{}, Sx.Wasm.Instr.global_get{3}], Nil{}, 1n, Nil{}, [Sx.Wasm.Value.i32{65544}, Sx.Wasm.Value.i32{U32{kw}}]}],
       cs4, 11n, fs => st => c => Wn.Wasm.call.go(Nat.add(9n, f_extra), 11n, fx, fs, st, c)), fx) == rhs : Wn.Wasm.Invoked}
  +mem2 = Mm.Wasm.Bytes.write(4n, False{}, Word.zero(64n), mem1, WA.bits(65544))
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(Ex.Wasm.w64(p), Mm.Wasm.Mem.wide(Rt.Rt.u64(4, 0)), Rt.Rt.u64(4, 0)), True{}, RWP.mem_fits_4_4(p, hge2)) :
    {Wn.Wasm.invoked(Wn.Wasm.call.stepped(
       Ex.Wasm.step.plain(
         Ex.Wasm.stored(Mm.Wasm.Mem.store.if(_, 4n, False{}, Ex.Wasm.w64(p), None{}, mem2, Rt.Rt.u64(4, 0), Sd.Word.low(32n, 32n, Sd.Word.pad(32n, 32n, kw))),
           0, Nil{}, RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem2}, g0, g1, g2, 0, gs, bits)),
         [RP.RP.c64n(0), Sx.Wasm.Instr.return{}, RP.RP.c64n(0)],
         Nil{}, 1n, [Sx.Wasm.Value.i64{Rt.Rt.u64(65544, 0)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, kw)}]),
       [Ex.Wasm.Frame{[Sx.Wasm.Instr.drop{}, Sx.Wasm.Instr.global_get{3}], Nil{}, 1n, Nil{}, [Sx.Wasm.Value.i32{65544}, Sx.Wasm.Value.i32{U32{kw}}]}],
       cs4, 15n, fs => st => c => Wn.Wasm.call.go(Nat.add(5n, f_extra), 15n, fx, fs, st, c)), fx) == rhs : Wn.Wasm.Invoked}
  %Equal.sym(Word(32n), Sd.Word.low(32n, 32n, Sd.Word.pad(32n, 32n, kw)), kw, WF.low_pad(32n, 32n, kw)) :
    {Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{0}],
       Wn.Wasm.Instance{fx, RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, Mm.Wasm.Bytes.write(4n, False{}, Rt.Rt.u64(4, 0), mem2, _)}, g0, g1, g2, 0, gs, bits), cs4}, 20n} == rhs : Wn.Wasm.Invoked}
  {==}

def RWP.host_run_oos1(
  +f_extra: Nat, +m: Word(64n), +rel: Ex.Wasm.Relaxed, +p: U32, +mem1: Mm.Wasm.Bytes,
  +g0: Word(64n), +g1: Word(64n), +g2: Word(64n), +g3: U32,
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>, +kw: Word(32n),
  hg1: {Wn.Wasm.grants.call(cs2, 1n) == False{} : Bool}
) -> {Wn.Wasm.run.ran(Wn.Wasm.invoke(Nat.add(20n, f_extra),
        Wn.Wasm.Instance{RWP.fx(m, rel), RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem1}, g0, g1, g2, g3, gs, bits), cs2},
        Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{65544}, Sx.Wasm.Value.i32{U32{kw}}])) ==
      Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome}:
  +fx = RWP.fx(m, rel)
  +s_init = RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem1}, g0, g1, g2, g3, gs, bits)
  +cs3 = List.drop(&2, Nat, cs2, 1n)
  %Equal.sym(Bool, Wn.Wasm.grants.call(cs2, 1n), False{}, hg1) :
    {Wn.Wasm.run.ran(Wn.Wasm.invoked(Wn.Wasm.call.pushed(_,
       [Ex.Wasm.Frame{RWP.code_body(RP.RP.code.host_run(8)), Nil{}, 1n, Nil{}, [Sx.Wasm.Value.i32{65544}, Sx.Wasm.Value.i32{U32{kw}}]}],
       s_init, cs3, fs => st => c => Wn.Wasm.call.go(Nat.add(20n, f_extra), 0n, fx, fs, st, c)), fx)) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome}
  {==}

def RWP.host_run_oos2(
  +f_extra: Nat, +m: Word(64n), +rel: Ex.Wasm.Relaxed, +p: U32, +mem1: Mm.Wasm.Bytes,
  +g0: Word(64n), +g1: Word(64n), +g2: Word(64n), +g3: U32,
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>, +kw: Word(32n),
  hg1: {Wn.Wasm.grants.call(cs2, 1n) == True{} : Bool},
  hg2: {Wn.Wasm.grants.call(List.drop(&2, Nat, cs2, 1n), 2n) == False{} : Bool}
) -> {Wn.Wasm.run.ran(Wn.Wasm.invoke(Nat.add(20n, f_extra),
        Wn.Wasm.Instance{RWP.fx(m, rel), RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem1}, g0, g1, g2, g3, gs, bits), cs2},
        Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{65544}, Sx.Wasm.Value.i32{U32{kw}}])) ==
      Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome}:
  +fx = RWP.fx(m, rel)
  +s_init = RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem1}, g0, g1, g2, g3, gs, bits)
  +cs3 = List.drop(&2, Nat, cs2, 1n)
  +cs4 = List.drop(&2, Nat, cs3, 1n)
  %Equal.sym(Bool, Wn.Wasm.grants.call(cs2, 1n), True{}, hg1) :
    {Wn.Wasm.run.ran(Wn.Wasm.invoked(Wn.Wasm.call.pushed(_,
       [Ex.Wasm.Frame{RWP.code_body(RP.RP.code.host_run(8)), Nil{}, 1n, Nil{}, [Sx.Wasm.Value.i32{65544}, Sx.Wasm.Value.i32{U32{kw}}]}],
       s_init, cs3, fs => st => c => Wn.Wasm.call.go(Nat.add(20n, f_extra), 0n, fx, fs, st, c)), fx)) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome}
  %Equal.sym(Bool, Wn.Wasm.grants.call(cs3, 2n), False{}, hg2) :
    {Wn.Wasm.run.ran(Wn.Wasm.invoked(Wn.Wasm.call.pushed(_,
       [Ex.Wasm.Frame{RWP.code_body(RP.RP.code.id_entry()), Nil{}, 1n, Nil{}, [Sx.Wasm.Value.i64{Rt.Rt.u64(65544, 0)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, kw)}]},
        Ex.Wasm.Frame{[Sx.Wasm.Instr.drop{}, Sx.Wasm.Instr.global_get{3}], Nil{}, 1n, Nil{}, [Sx.Wasm.Value.i32{65544}, Sx.Wasm.Value.i32{U32{kw}}]}],
       RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem1}, g0, g1, g2, 0, gs, bits), cs4,
       fs => st => c => Wn.Wasm.call.go(Nat.add(13n, f_extra), 7n, fx, fs, st, c)), fx)) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome}
  {==}

def RWP.after_alloc_ok(
  +f_extra: Nat, +m: Word(64n), +rel: Ex.Wasm.Relaxed, +p: U32, +mem0: Mm.Wasm.Bytes,
  +g0: Word(64n), +g1: Word(64n), +g2: Word(64n), +g3: U32,
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>, +kw: Word(32n), +i: List<&2, Word(8n)>,
  +hge2: {U32.is_ge(p, 2) == True{} : Bool},
  +hle65: {U32.is_le(p, 65536) == True{} : Bool},
  +hcov: {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), WWr.dn(16n, U32.to_nat(p))) == True{} : Bool},
  +hlen: {List.length(&2, Word(8n), i) == Word.to_nat(32n, kw) : Nat},
  hg1: {Wn.Wasm.grants.call(cs2, 1n) == True{} : Bool},
  hg2: {Wn.Wasm.grants.call(List.drop(&2, Nat, cs2, 1n), 2n) == True{} : Bool}
) -> {Wn.Wasm.run.input(Nat.add(20n, f_extra),
        Wn.Wasm.Instance{RWP.fx(m, rel), RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem0}, g0, g1, g2, g3, gs, bits), cs2},
        65544, U32{kw}, i) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}:
  +fx = RWP.fx(m, rel)
  +mem1 = Ex.Wasm.write.bytes(i, 65544, mem0)
  +inst0 : Wn.Wasm.Instance = Wn.Wasm.Instance{fx, RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem0}, g0, g1, g2, g3, gs, bits), cs2}
  %Equal.sym(U32, Ex.Wasm.u32(Ex.Wasm.w64(p)), p, RWP.u32_w64_round(p)) :
    {Wn.Wasm.run.written32(Ex.Wasm.fits(_, 65544, U32{kw}), Nat.add(20n, f_extra), inst0, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem1}, 65544, U32{kw}) ==
     Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}
  %Equal.sym(Bool, Ex.Wasm.fits(p, 65544, U32{kw}), True{}, RWP.ex_fits_65544(p, U32{kw}, hle65, hcov)) :
    {Wn.Wasm.run.written32(_, Nat.add(20n, f_extra), inst0, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem1}, 65544, U32{kw}) ==
     Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}
  %Equal.sym(Wn.Wasm.Invoked,
    Wn.Wasm.invoke(Nat.add(20n, f_extra),
      Wn.Wasm.Instance{fx, RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem1}, g0, g1, g2, g3, gs, bits), cs2},
      Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{65544}, Sx.Wasm.Value.i32{U32{kw}}]),
    Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{0}],
      Wn.Wasm.Instance{fx, RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, RWP.store_header(mem1, kw)}, g0, g1, g2, 0, gs, bits),
        List.drop(&2, Nat, List.drop(&2, Nat, cs2, 1n), 1n)}, 20n},
    RWP.host_run_ok(f_extra, m, rel, p, mem1, g0, g1, g2, g3, gs, bits, cs2, kw, hge2, hg1, hg2)) :
    {Wn.Wasm.run.ran(_) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}
  RWP.output_ok(p, kw, mem0, i, hge2, hle65, hcov, hlen)

def RWP.after_alloc_any.g2(
  g2b: Bool,
  +f_extra: Nat, +m: Word(64n), +rel: Ex.Wasm.Relaxed, +p: U32, +mem0: Mm.Wasm.Bytes,
  +g0: Word(64n), +g1: Word(64n), +g2: Word(64n), +g3: U32,
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>, +kw: Word(32n), +i: List<&2, Word(8n)>,
  +hge2: {U32.is_ge(p, 2) == True{} : Bool},
  +hle65: {U32.is_le(p, 65536) == True{} : Bool},
  +hcov: {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), WWr.dn(16n, U32.to_nat(p))) == True{} : Bool},
  +hlen: {List.length(&2, Word(8n), i) == Word.to_nat(32n, kw) : Nat},
  hg1: {Wn.Wasm.grants.call(cs2, 1n) == True{} : Bool},
  hg2: {Wn.Wasm.grants.call(List.drop(&2, Nat, cs2, 1n), 2n) == g2b : Bool}
) -> RWP.Safe(Wn.Wasm.run.input(Nat.add(20n, f_extra),
        Wn.Wasm.Instance{RWP.fx(m, rel), RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem0}, g0, g1, g2, g3, gs, bits), cs2},
        65544, U32{kw}, i), i):
  match g2b:
    case True{}:
      Inl{RWP.after_alloc_ok(f_extra, m, rel, p, mem0, g0, g1, g2, g3, gs, bits, cs2, kw, i, hge2, hle65, hcov, hlen, hg1, hg2)}
    case False{}:
      +fx = RWP.fx(m, rel)
      +mem1 = Ex.Wasm.write.bytes(i, 65544, mem0)
      +inst0 : Wn.Wasm.Instance = Wn.Wasm.Instance{fx, RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem0}, g0, g1, g2, g3, gs, bits), cs2}
      Inr{Inr{Inl{
        (%Equal.sym(U32, Ex.Wasm.u32(Ex.Wasm.w64(p)), p, RWP.u32_w64_round(p)) :
           {Wn.Wasm.run.written32(Ex.Wasm.fits(_, 65544, U32{kw}), Nat.add(20n, f_extra), inst0, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem1}, 65544, U32{kw}) ==
            Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome}
         %Equal.sym(Bool, Ex.Wasm.fits(p, 65544, U32{kw}), True{}, RWP.ex_fits_65544(p, U32{kw}, hle65, hcov)) :
           {Wn.Wasm.run.written32(_, Nat.add(20n, f_extra), inst0, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem1}, 65544, U32{kw}) ==
            Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome}
         RWP.host_run_oos2(f_extra, m, rel, p, mem1, g0, g1, g2, g3, gs, bits, cs2, kw, hg1, hg2))}}}

def RWP.after_alloc_any.g1(
  g1b: Bool,
  +f_extra: Nat, +m: Word(64n), +rel: Ex.Wasm.Relaxed, +p: U32, +mem0: Mm.Wasm.Bytes,
  +g0: Word(64n), +g1: Word(64n), +g2: Word(64n), +g3: U32,
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>, +kw: Word(32n), +i: List<&2, Word(8n)>,
  +hge2: {U32.is_ge(p, 2) == True{} : Bool},
  +hle65: {U32.is_le(p, 65536) == True{} : Bool},
  +hcov: {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), WWr.dn(16n, U32.to_nat(p))) == True{} : Bool},
  +hlen: {List.length(&2, Word(8n), i) == Word.to_nat(32n, kw) : Nat},
  hg1: {Wn.Wasm.grants.call(cs2, 1n) == g1b : Bool}
) -> RWP.Safe(Wn.Wasm.run.input(Nat.add(20n, f_extra),
        Wn.Wasm.Instance{RWP.fx(m, rel), RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem0}, g0, g1, g2, g3, gs, bits), cs2},
        65544, U32{kw}, i), i):
  match g1b:
    case True{}:
      RWP.after_alloc_any.g2(Wn.Wasm.grants.call(List.drop(&2, Nat, cs2, 1n), 2n),
        f_extra, m, rel, p, mem0, g0, g1, g2, g3, gs, bits, cs2, kw, i, hge2, hle65, hcov, hlen, hg1, {==})
    case False{}:
      +fx = RWP.fx(m, rel)
      +mem1 = Ex.Wasm.write.bytes(i, 65544, mem0)
      +inst0 : Wn.Wasm.Instance = Wn.Wasm.Instance{fx, RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem0}, g0, g1, g2, g3, gs, bits), cs2}
      Inr{Inr{Inl{
        (%Equal.sym(U32, Ex.Wasm.u32(Ex.Wasm.w64(p)), p, RWP.u32_w64_round(p)) :
           {Wn.Wasm.run.written32(Ex.Wasm.fits(_, 65544, U32{kw}), Nat.add(20n, f_extra), inst0, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem1}, 65544, U32{kw}) ==
            Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome}
         %Equal.sym(Bool, Ex.Wasm.fits(p, 65544, U32{kw}), True{}, RWP.ex_fits_65544(p, U32{kw}, hle65, hcov)) :
           {Wn.Wasm.run.written32(_, Nat.add(20n, f_extra), inst0, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem1}, 65544, U32{kw}) ==
            Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome}
         RWP.host_run_oos1(f_extra, m, rel, p, mem1, g0, g1, g2, g3, gs, bits, cs2, kw, hg1))}}}

def RWP.after_alloc_any(
  +f_extra: Nat, +m: Word(64n), +rel: Ex.Wasm.Relaxed, +p: U32, +mem0: Mm.Wasm.Bytes,
  +g0: Word(64n), +g1: Word(64n), +g2: Word(64n), +g3: U32,
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>, +kw: Word(32n), +i: List<&2, Word(8n)>,
  +hge2: {U32.is_ge(p, 2) == True{} : Bool},
  +hle65: {U32.is_le(p, 65536) == True{} : Bool},
  +hcov: {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), WWr.dn(16n, U32.to_nat(p))) == True{} : Bool},
  +hlen: {List.length(&2, Word(8n), i) == Word.to_nat(32n, kw) : Nat}
) -> RWP.Safe(Wn.Wasm.run.input(Nat.add(20n, f_extra),
        Wn.Wasm.Instance{RWP.fx(m, rel), RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, mem0}, g0, g1, g2, g3, gs, bits), cs2},
        65544, U32{kw}, i), i):
  RWP.after_alloc_any.g1(Wn.Wasm.grants.call(cs2, 1n),
    f_extra, m, rel, p, mem0, g0, g1, g2, g3, gs, bits, cs2, kw, i, hge2, hle65, hcov, hlen, {==})


# 5b. host_alloc + rt_alloc symbolic execution at fixed fuel 120n

def RWP.nat_cmp_refl(n: Nat) -> {Nat.cmp(n, n) == EQ{} : Cmp}:
  match n:
    case 0n: {==}
    case 1n+p: RWP.nat_cmp_refl(p)

def RWP.word_eq_of_nat_eq(+n: Nat, +a: Word(n), +b: Word(n),
  h: {Word.to_nat(n, a) == Word.to_nat(n, b) : Nat}
) -> {a == b : Word(n)}:
  WF.Word.cmp_eq(n, a, b,
    (%WA.cmp.nat(n, a, b) : {Cmp.is_eq(_) == True{} : Bool}
     %h : {Cmp.is_eq(Nat.cmp(Word.to_nat(n, a), _)) == True{} : Bool}
     %Equal.sym(Cmp, Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, a)), EQ{}, RWP.nat_cmp_refl(Word.to_nat(n, a))) :
       {Cmp.is_eq(_) == True{} : Bool}
     {==}))

def RWP.lt8_to_le7(+w: Word(64n),
  h: {In.Int.is_lt_u(64n, w, Rt.Rt.u64(8, 0)) == True{} : Bool}
) -> {Cmp.is_le(Word.cmp(64n, w, Rt.Rt.u64(7, 0))) == True{} : Bool}:
  +hlt : {Nat.is_lt(Word.to_nat(64n, w), 8n) == True{} : Bool} =
    (%Equal.sym(Cmp, Nat.cmp(Word.to_nat(64n, w), 8n), Word.cmp(64n, w, Rt.Rt.u64(8, 0)), WA.cmp.nat(64n, w, Rt.Rt.u64(8, 0))) :
       {Cmp.is_lt(_) == True{} : Bool}; h)
  +hle : {Nat.is_le(Word.to_nat(64n, w), 7n) == True{} : Bool} =
    (%WWr.lt.le1(Word.to_nat(64n, w), 8n) : {_ == True{} : Bool}; hlt)
  %WA.cmp.nat(64n, w, Rt.Rt.u64(7, 0)) : {Cmp.is_le(_) == True{} : Bool}
  hle

def RWP.ge1_of_lt8.go(
  v: Nat, +nw: Word(64n),
  ev: {Word.to_nat(64n, nw) == v : Nat},
  h: {In.Int.is_lt_u(64n, Word.sub(64n, nw, Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == True{} : Bool}
) -> {Nat.is_le(1n, Word.to_nat(64n, nw)) == True{} : Bool}:
  match v:
    case 0n:
      +hz : {nw == Word.zero(64n) : Word(64n)} = RWP.word_eq_of_nat_eq(64n, nw, Word.zero(64n), ev)
      +hbot : {False{} == True{} : Bool} =
        (%hz : {In.Int.is_lt_u(64n, Word.sub(64n, _, Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == True{} : Bool}; h)
      WF.ft({Nat.is_le(1n, Word.to_nat(64n, nw)) == True{} : Bool}, hbot)
    case 1n+q:
      %Equal.sym(Nat, Word.to_nat(64n, nw), 1n+q, ev) : {Nat.is_le(1n, _) == True{} : Bool}
      RWP.le_zero(q)

def RWP.nw_eq_succ_slot(
  +nw: Word(64n),
  +h: {In.Int.is_lt_u(64n, Word.sub(64n, nw, Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == True{} : Bool}
) -> {nw == Word.add(64n, Word.sub(64n, nw, Rt.Rt.u64(1, 0)), Rt.Rt.u64(1, 0)) : Word(64n)}:
  +slot = Word.sub(64n, nw, Rt.Rt.u64(1, 0))
  +hge1 : {Nat.is_le(1n, Word.to_nat(64n, nw)) == True{} : Bool} =
    RWP.ge1_of_lt8.go(Word.to_nat(64n, nw), nw, {==}, h)
  +hsub : {Nat.add(Word.to_nat(64n, slot), 1n) == Word.to_nat(64n, nw) : Nat} =
    WWr.sub.nat(64n, nw, Rt.Rt.u64(1, 0), hge1)
  +hpad : {slot == Sd.Word.pad(3n, 61n, Sd.Word.low(3n, 61n, slot)) : Word(64n)} =
    WA.hz(3n, 61n, slot, WWr.ones(3n), RWP.lt8_to_le7(slot, h))
  +hf : {RWP.fits_bits(3n, 64n, slot) == True{} : Bool} =
    (%Equal.sym(Word(64n), slot, Sd.Word.pad(3n, 61n, Sd.Word.low(3n, 61n, slot)), hpad) : {RWP.fits_bits(3n, 64n, _) == True{} : Bool}
     RWP.fits_pad(3n, 61n, Sd.Word.low(3n, 61n, slot)))
  +hadd : {Word.to_nat(64n, Word.add(64n, slot, Rt.Rt.u64(1, 0))) == Nat.add(Word.to_nat(64n, slot), 1n) : Nat} =
    WA.nc(64n, slot, Rt.Rt.u64(1, 0), False{}, RWP.fits_cout(3n, 64n, slot, Rt.Rt.u64(1, 0), False{}, {==}, hf, {==}))
  RWP.word_eq_of_nat_eq(64n, nw, Word.add(64n, slot, Rt.Rt.u64(1, 0)),
    Equal.sym(Nat, Word.to_nat(64n, Word.add(64n, slot, Rt.Rt.u64(1, 0))), Word.to_nat(64n, nw),
      Equal.trans(Nat, Word.to_nat(64n, Word.add(64n, slot, Rt.Rt.u64(1, 0))), Nat.add(Word.to_nat(64n, slot), 1n), Word.to_nat(64n, nw),
        hadd, hsub)))

def RWP.not_gt_to_le(a: Nat, b: Nat, h: {Cmp.is_gt(Nat.cmp(a, b)) == False{} : Bool}) ->
  {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: WF.tf({Nat.is_le(a, 0n) == True{} : Bool}, h)
    case 1n+ap 1n+bp: RWP.not_gt_to_le(ap, bp, h)

def RWP.and_fst(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: WF.ft({False{} == True{} : Bool}, h)

def RWP.and_snd(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: h
    case False{}: WF.ft({b == True{} : Bool}, h)

def RWP.u32_le_trans(+a: U32, +b: U32, +c: U32,
  h1: {U32.is_le(a, b) == True{} : Bool},
  h2: {U32.is_le(b, c) == True{} : Bool}
) -> {U32.is_le(a, c) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(a, c), Nat.is_le(U32.to_nat(a), U32.to_nat(c)), WWr.u32.le(a, c)) : {_ == True{} : Bool}
  RWP.le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
    (%WWr.u32.le(a, b) : {_ == True{} : Bool}; h1),
    (%WWr.u32.le(b, c) : {_ == True{} : Bool}; h2))

def RWP.not_gt_131_to_le(+w: Word(64n), hngt: {In.Int.is_gt_u(64n, w, Rt.Rt.u64(131072, 0)) == False{} : Bool}) ->
  {Nat.is_le(Word.to_nat(64n, w), RWP.C131072()) == True{} : Bool}:
  RWP.not_gt_to_le(Word.to_nat(64n, w), RWP.C131072(),
    (%Equal.sym(Nat, Word.to_nat(64n, Rt.Rt.u64(131072, 0)), RWP.C131072(), RWP.u64_131072_nat()) :
       {Cmp.is_gt(Nat.cmp(Word.to_nat(64n, w), _)) == False{} : Bool}
     %Equal.sym(Cmp, Nat.cmp(Word.to_nat(64n, w), Word.to_nat(64n, Rt.Rt.u64(131072, 0))),
        Word.cmp(64n, w, Rt.Rt.u64(131072, 0)), WA.cmp.nat(64n, w, Rt.Rt.u64(131072, 0))) : {Cmp.is_gt(_) == False{} : Bool}
     hngt))

# Single-step abstract shift lemmas (avoid 2^64 Int.mod_width reduction in Wasm.call.go)
def RWP.step_binop_shr3(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed,
  +code: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +res: Nat,
  +a: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>,
  +callers: List<&2, Ex.Wasm.Frame>, st: Ex.Wasm.Store, +cs: List<&2, Nat>
) -> {Wn.Wasm.call.go(1n+f, n, fx,
        Con{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}}, code},
          labels, res, Con{Sx.Wasm.Value.i64{Rt.Rt.u64(3, 0)}, Con{Sx.Wasm.Value.i64{a}, stack}}, locs}, callers}, st, cs) ==
      Wn.Wasm.call.go(f, 1n+n, fx,
        Con{Ex.Wasm.Frame{code, labels, res, Con{Sx.Wasm.Value.i64{Sd.Word.shr_by(64n, 3n, a)}, stack}, locs}, callers}, st, cs) : Wn.Wasm.Call}:
  match st:
    case Ex.Wasm.Store{+ts, +ms, +gls, +es, +ds, +as, +g, +bits}:
      Equal.cong(Word(64n), Wn.Wasm.Call,
        r => Wn.Wasm.call.go(f, 1n+n, fx,
          Con{Ex.Wasm.Frame{code, labels, res, Con{Sx.Wasm.Value.i64{r}, stack}, locs}, callers},
          Ex.Wasm.Store{ts, ms, gls, es, ds, as, g, bits}, cs),
        In.Int.shr_u(64n, a, Rt.Rt.u64(3, 0)), Sd.Word.shr_by(64n, 3n, a), RWP.shr_u_3(a))

def RWP.step_binop_shl3(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed,
  +code: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +res: Nat,
  +a: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>,
  +callers: List<&2, Ex.Wasm.Frame>, st: Ex.Wasm.Store, +cs: List<&2, Nat>
) -> {Wn.Wasm.call.go(1n+f, n, fx,
        Con{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, code},
          labels, res, Con{Sx.Wasm.Value.i64{Rt.Rt.u64(3, 0)}, Con{Sx.Wasm.Value.i64{a}, stack}}, locs}, callers}, st, cs) ==
      Wn.Wasm.call.go(f, 1n+n, fx,
        Con{Ex.Wasm.Frame{code, labels, res, Con{Sx.Wasm.Value.i64{Sd.Word.shl_by(64n, 3n, a)}, stack}, locs}, callers}, st, cs) : Wn.Wasm.Call}:
  match st:
    case Ex.Wasm.Store{+ts, +ms, +gls, +es, +ds, +as, +g, +bits}:
      Equal.cong(Word(64n), Wn.Wasm.Call,
        r => Wn.Wasm.call.go(f, 1n+n, fx,
          Con{Ex.Wasm.Frame{code, labels, res, Con{Sx.Wasm.Value.i64{r}, stack}, locs}, callers},
          Ex.Wasm.Store{ts, ms, gls, es, ds, as, g, bits}, cs),
        In.Int.shl(64n, a, Rt.Rt.u64(3, 0)), Sd.Word.shl_by(64n, 3n, a), RWP.shl_3(a))

def RWP.step_binop_shr16(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed,
  +code: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +res: Nat,
  +a: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>,
  +callers: List<&2, Ex.Wasm.Frame>, st: Ex.Wasm.Store, +cs: List<&2, Nat>
) -> {Wn.Wasm.call.go(1n+f, n, fx,
        Con{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}}, code},
          labels, res, Con{Sx.Wasm.Value.i64{Rt.Rt.u64(16, 0)}, Con{Sx.Wasm.Value.i64{a}, stack}}, locs}, callers}, st, cs) ==
      Wn.Wasm.call.go(f, 1n+n, fx,
        Con{Ex.Wasm.Frame{code, labels, res, Con{Sx.Wasm.Value.i64{Sd.Word.shr_by(64n, 16n, a)}, stack}, locs}, callers}, st, cs) : Wn.Wasm.Call}:
  match st:
    case Ex.Wasm.Store{+ts, +ms, +gls, +es, +ds, +as, +g, +bits}:
      Equal.cong(Word(64n), Wn.Wasm.Call,
        r => Wn.Wasm.call.go(f, 1n+n, fx,
          Con{Ex.Wasm.Frame{code, labels, res, Con{Sx.Wasm.Value.i64{r}, stack}, locs}, callers},
          Ex.Wasm.Store{ts, ms, gls, es, ds, as, g, bits}, cs),
        In.Int.shr_u(64n, a, Rt.Rt.u64(16, 0)), Sd.Word.shr_by(64n, 16n, a), RWP.shr_u_16(a))

def RWP.step_binop_shl16(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed,
  +code: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +res: Nat,
  +a: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>,
  +callers: List<&2, Ex.Wasm.Frame>, st: Ex.Wasm.Store, +cs: List<&2, Nat>
) -> {Wn.Wasm.call.go(1n+f, n, fx,
        Con{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, code},
          labels, res, Con{Sx.Wasm.Value.i64{Rt.Rt.u64(16, 0)}, Con{Sx.Wasm.Value.i64{a}, stack}}, locs}, callers}, st, cs) ==
      Wn.Wasm.call.go(f, 1n+n, fx,
        Con{Ex.Wasm.Frame{code, labels, res, Con{Sx.Wasm.Value.i64{Sd.Word.shl_by(64n, 16n, a)}, stack}, locs}, callers}, st, cs) : Wn.Wasm.Call}:
  match st:
    case Ex.Wasm.Store{+ts, +ms, +gls, +es, +ds, +as, +g, +bits}:
      Equal.cong(Word(64n), Wn.Wasm.Call,
        r => Wn.Wasm.call.go(f, 1n+n, fx,
          Con{Ex.Wasm.Frame{code, labels, res, Con{Sx.Wasm.Value.i64{r}, stack}, locs}, callers},
          Ex.Wasm.Store{ts, ms, gls, es, ds, as, g, bits}, cs),
        In.Int.shl(64n, a, Rt.Rt.u64(16, 0)), Sd.Word.shl_by(64n, 16n, a), RWP.shl_16(a))

# Code fragments and small chunked execution lemmas for rt_alloc and host_alloc
def RWP.host_alloc_rest_code() -> List<&2, Sx.Wasm.Instr>:
  [
    Sx.Wasm.Instr.local_tee{2},
    Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
    Sx.Wasm.Instr.if{
      Sx.Wasm.Blocktype.value{RP.RP.i32()},
      [RP.RP.c32(4294967295)],
      [
        Sx.Wasm.Instr.local_get{2},
        RP.RP.c64n(8),
        Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
        RP.RP.wrap()
      ]
    }
  ]

def RWP.host_alloc_after_shr3_code() -> List<&2, Sx.Wasm.Instr>:
  Con{Sx.Wasm.Instr.local_set{1},
  Con{Sx.Wasm.Instr.local_get{1},
  Con{Sx.Wasm.Instr.call{2}, RWP.host_alloc_rest_code()}}}

def RWP.rt_alloc_frames(kw: Word(32n), +nw: Word(64n)) -> List<&2, Ex.Wasm.Frame>:
  [
    Ex.Wasm.Frame{RWP.code_body(RP.RP.code.rt_alloc()), Nil{}, 1n, Nil{},
      [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)},
       Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
    Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
      [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}
  ]

def RWP.rt_alloc_fl_if() -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{},
    [RP.RP.c64n(64), Sx.Wasm.Instr.local_get{1}, RP.RP.c64n(3), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}},
     Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, Sx.Wasm.Instr.local_tee{1}, RP.RP.wrap(), RP.RP.load64(3, 0),
     Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}},
     Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{},
       [Sx.Wasm.Instr.local_get{1}, RP.RP.wrap(), Sx.Wasm.Instr.local_get{2}, RP.RP.wrap(), RP.RP.load64(3, 8), RP.RP.store64(3, 0),
        Sx.Wasm.Instr.local_get{2}, Sx.Wasm.Instr.return{}], []}], []}

def RWP.rt_alloc_fl_after_load_code() -> List<&2, Sx.Wasm.Instr>:
  [
    Sx.Wasm.Instr.local_tee{2},
    Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
    Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}},
    Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{},
      [Sx.Wasm.Instr.local_get{1}, RP.RP.wrap(), Sx.Wasm.Instr.local_get{2}, RP.RP.wrap(), RP.RP.load64(3, 8), RP.RP.store64(3, 0),
       Sx.Wasm.Instr.local_get{2}, Sx.Wasm.Instr.return{}], []}
  ]

def RWP.rt_alloc_fl_after_shl3_code() -> List<&2, Sx.Wasm.Instr>:
  Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
  Con{Sx.Wasm.Instr.local_tee{1},
  Con{RP.RP.wrap(),
  Con{RP.RP.load64(3, 0), RWP.rt_alloc_fl_after_load_code()}}}}

def RWP.grow_rest_code() -> List<&2, Sx.Wasm.Instr>:
  [
    RP.RP.c32(4294967295),
    Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.eq{}},
    Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, [RP.RP.c64n(0), Sx.Wasm.Instr.return{}], []},
    Sx.Wasm.Instr.global_get{1},
    Sx.Wasm.Instr.local_get{5},
    RP.RP.ext_u(),
    RP.RP.c64n(16),
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}},
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
    Sx.Wasm.Instr.global_set{1}
  ]

def RWP.rt_alloc_grow_if() -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.if{
    Sx.Wasm.Blocktype.empty{},
    Con{Sx.Wasm.Instr.local_get{4},
    Con{Sx.Wasm.Instr.global_get{1},
    Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.sub{}},
    Con{RP.RP.c64n(65535),
    Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
    Con{RP.RP.c64n(16),
    Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}},
    Con{RP.RP.wrap(),
    Con{Sx.Wasm.Instr.local_tee{5},
    Con{Sx.Wasm.Instr.memory_grow{0}, RWP.grow_rest_code()}}}}}}}}}},
    []
  }

def RWP.rt_alloc_tail_code() -> List<&2, Sx.Wasm.Instr>:
  [Sx.Wasm.Instr.local_get{4}, Sx.Wasm.Instr.global_set{0}, Sx.Wasm.Instr.local_get{2}]

def RWP.rt_alloc_after_sz_shl3_code() -> List<&2, Sx.Wasm.Instr>:
  [
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
    Sx.Wasm.Instr.local_set{3},
    Sx.Wasm.Instr.global_get{0},
    Sx.Wasm.Instr.local_tee{2},
    Sx.Wasm.Instr.local_get{3},
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
    Sx.Wasm.Instr.local_tee{4},
    Sx.Wasm.Instr.global_get{1},
    Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.gt{False{}}},
    RWP.rt_alloc_grow_if(),
    Sx.Wasm.Instr.local_get{4},
    Sx.Wasm.Instr.global_set{0},
    Sx.Wasm.Instr.local_get{2}
  ]

def RWP.rt_alloc_after_fl_code() -> List<&2, Sx.Wasm.Instr>:
  Con{RP.RP.c64n(8),
  Con{Sx.Wasm.Instr.local_get{0},
  Con{RP.RP.c64n(3),
  Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, RWP.rt_alloc_after_sz_shl3_code()}}}}

def RWP.grow_after_shr16_code() -> List<&2, Sx.Wasm.Instr>:
  Con{RP.RP.wrap(), Con{Sx.Wasm.Instr.local_tee{5}, Con{Sx.Wasm.Instr.memory_grow{0}, RWP.grow_rest_code()}}}

def RWP.grow_after_shl16_code() -> List<&2, Sx.Wasm.Instr>:
  [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, Sx.Wasm.Instr.global_set{1}]

def RWP.g1_after_grow(kw: Word(32n)) -> Word(64n):
  Word.add(64n, Rt.Rt.u64(131072, 0), Sd.Word.shl_by(64n, 16n, Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, RWP.grow_delta64(kw)))))

# Chunked Wasm.call.go helpers (literal k+f / k+n so Book.nil matches rigidly without unfolding call.go!)
def RWP.rt_alloc_to_fl_if(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +kw: Word(32n), +nw: Word(64n),
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>
) -> {Wn.Wasm.call.go(6n+f, n, fx, RWP.rt_alloc_frames(kw, nw), RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.call.go(f, 6n+n, fx,
        [Ex.Wasm.Frame{Con{RWP.rt_alloc_fl_if(), RWP.rt_alloc_after_fl_code()}, Nil{}, 1n,
           [Ex.Wasm.bool(In.Int.is_lt_u(64n, Word.sub(64n, nw, Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)))],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.sub(64n, nw, Rt.Rt.u64(1, 0))},
            Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) : Wn.Wasm.Call}:
  {==}

def RWP.lt8_fl_to_shl3(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +kw: Word(32n), +nw: Word(64n), +slot: Word(64n),
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>
) -> {Wn.Wasm.call.go(4n+f, n, fx,
        [Ex.Wasm.Frame{Con{RWP.rt_alloc_fl_if(), RWP.rt_alloc_after_fl_code()}, Nil{}, 1n, [Ex.Wasm.bool(True{})],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot},
            Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.call.go(f, 4n+n, fx,
        [Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, RWP.rt_alloc_fl_after_shl3_code()},
           [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_after_fl_code(), 0n, Nil{}}], 1n,
           [Sx.Wasm.Value.i64{Rt.Rt.u64(3, 0)}, Sx.Wasm.Value.i64{slot}, Sx.Wasm.Value.i64{Rt.Rt.u64(64, 0)}],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot},
            Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) : Wn.Wasm.Call}:
  {==}

def RWP.lt8_fl_to_load(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +kw: Word(32n), +nw: Word(64n), +slot: Word(64n), +sh: Word(64n),
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>
) -> {Wn.Wasm.call.go(3n+f, n, fx,
        [Ex.Wasm.Frame{RWP.rt_alloc_fl_after_shl3_code(),
           [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_after_fl_code(), 0n, Nil{}}], 1n,
           [Sx.Wasm.Value.i64{sh}, Sx.Wasm.Value.i64{Rt.Rt.u64(64, 0)}],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot},
            Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.call.go(f, 3n+n, fx,
        [Ex.Wasm.Frame{Con{RP.RP.load64(3, 0), RWP.rt_alloc_fl_after_load_code()},
           [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_after_fl_code(), 0n, Nil{}}], 1n,
           [Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, Word.add(64n, Rt.Rt.u64(64, 0), sh))}}],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.add(64n, Rt.Rt.u64(64, 0), sh)},
            Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) : Wn.Wasm.Call}:
  {==}

def RWP.step_load64_zero(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +addr: Word(32n),
  +code: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +res: Nat,
  +stack: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>,
  +callers: List<&2, Ex.Wasm.Frame>, +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs: List<&2, Nat>,
  hload: {Mm.Wasm.Mem.load(8n, RWP.mem0(), Sd.Word.pad(32n, 32n, addr), Word.zero(64n)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}
) -> {Wn.Wasm.call.go(1n+f, n, fx,
        Con{Ex.Wasm.Frame{Con{RP.RP.load64(3, 0), code}, labels, res, Con{Sx.Wasm.Value.i32{U32{addr}}, stack}, locs}, callers},
        RWP.store0(gs, bits), cs) ==
      Wn.Wasm.call.go(f, 1n+n, fx,
        Con{Ex.Wasm.Frame{code, labels, res, Con{Sx.Wasm.Value.i64{Word.zero(64n)}, stack}, locs}, callers},
        RWP.store0(gs, bits), cs) : Wn.Wasm.Call}:
  %Equal.sym(Maybe<&2, Word(64n)>, Mm.Wasm.Mem.load(8n, RWP.mem0(), Sd.Word.pad(32n, 32n, addr), Word.zero(64n)), Some{Word.zero(64n)}, hload) :
    {Wn.Wasm.call.stepped(
       Ex.Wasm.step.plain(
         Ex.Wasm.loaded(64n, _, w => Sx.Wasm.Value.i64{w}, stack, RWP.store0(gs, bits)),
         code, labels, res, locs),
       callers, cs, 1n+n, fs => st => c => Wn.Wasm.call.go(f, 1n+n, fx, fs, st, c)) ==
     Wn.Wasm.call.go(f, 1n+n, fx,
       Con{Ex.Wasm.Frame{code, labels, res, Con{Sx.Wasm.Value.i64{Word.zero(64n)}, stack}, locs}, callers},
       RWP.store0(gs, bits), cs) : Wn.Wasm.Call}
  {==}

def RWP.lt8_fl_finish(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +kw: Word(32n), +nw: Word(64n), +l1: Word(64n),
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>
) -> {Wn.Wasm.call.go(6n+f, n, fx,
        [Ex.Wasm.Frame{RWP.rt_alloc_fl_after_load_code(),
           [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_after_fl_code(), 0n, Nil{}}], 1n, [Sx.Wasm.Value.i64{Word.zero(64n)}],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1},
            Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.call.go(f, 6n+n, fx,
        [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1},
            Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) : Wn.Wasm.Call}:
  {==}

def RWP.rt_alloc_after_fl_to_shl3(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +kw: Word(32n), +nw: Word(64n), +l1: Word(64n),
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>
) -> {Wn.Wasm.call.go(3n+f, n, fx,
        [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1},
            Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.call.go(f, 3n+n, fx,
        [Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, RWP.rt_alloc_after_sz_shl3_code()}, Nil{}, 1n,
           [Sx.Wasm.Value.i64{Rt.Rt.u64(3, 0)}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Rt.Rt.u64(8, 0)}],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1},
            Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) : Wn.Wasm.Call}:
  {==}

def RWP.rt_alloc_after_sz_shl3_to_gt(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +kw: Word(32n), +nw: Word(64n), +l1: Word(64n), +sh: Word(64n),
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>
) -> {Wn.Wasm.call.go(9n+f, n, fx,
        [Ex.Wasm.Frame{RWP.rt_alloc_after_sz_shl3_code(), Nil{}, 1n,
           [Sx.Wasm.Value.i64{sh}, Sx.Wasm.Value.i64{Rt.Rt.u64(8, 0)}],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1},
            Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.call.go(f, 9n+n, fx,
        [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n,
           [Ex.Wasm.bool(In.Int.is_gt_u(64n, Word.add(64n, Rt.Rt.u64(65536, 0), Word.add(64n, Rt.Rt.u64(8, 0), sh)), Rt.Rt.u64(131072, 0)))],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1},
            Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)}, Sx.Wasm.Value.i64{Word.add(64n, Rt.Rt.u64(8, 0), sh)},
            Sx.Wasm.Value.i64{Word.add(64n, Rt.Rt.u64(65536, 0), Word.add(64n, Rt.Rt.u64(8, 0), sh))}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) : Wn.Wasm.Call}:
  {==}

def RWP.rt_alloc_after_fl_to_gt(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +kw: Word(32n), +nw: Word(64n), +l1: Word(64n),
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>
) -> {Wn.Wasm.call.go(13n+f, n, fx,
        [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1},
            Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.call.go(f, 13n+n, fx,
        [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n,
           [Ex.Wasm.bool(In.Int.is_gt_u(64n, Word.add(64n, Rt.Rt.u64(65536, 0), Word.add(64n, Rt.Rt.u64(8, 0), Sd.Word.shl_by(64n, 3n, nw))), Rt.Rt.u64(131072, 0)))],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1},
            Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)}, Sx.Wasm.Value.i64{Word.add(64n, Rt.Rt.u64(8, 0), Sd.Word.shl_by(64n, 3n, nw))},
            Sx.Wasm.Value.i64{Word.add(64n, Rt.Rt.u64(65536, 0), Word.add(64n, Rt.Rt.u64(8, 0), Sd.Word.shl_by(64n, 3n, nw)))}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) : Wn.Wasm.Call}:
  +s0 = RWP.store0(gs, bits)
  +caller : Ex.Wasm.Frame = Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
    [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}
  +locs1 : List<&2, Sx.Wasm.Value> =
    [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1},
     Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]
  +sh = Sd.Word.shl_by(64n, 3n, nw)
  +sz = Word.add(64n, Rt.Rt.u64(8, 0), sh)
  +np = Word.add(64n, Rt.Rt.u64(65536, 0), sz)
  +locs2 : List<&2, Sx.Wasm.Value> =
    [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)},
     Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{np}, Sx.Wasm.Value.i32{0}]
  Equal.trans(Wn.Wasm.Call,
    Wn.Wasm.call.go(13n+f, n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{}, locs1}, caller], s0, cs2),
    Wn.Wasm.call.go(10n+f, 3n+n, fx,
      [Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, RWP.rt_alloc_after_sz_shl3_code()}, Nil{}, 1n,
         [Sx.Wasm.Value.i64{Rt.Rt.u64(3, 0)}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Rt.Rt.u64(8, 0)}], locs1}, caller], s0, cs2),
    Wn.Wasm.call.go(f, 13n+n, fx,
      [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n,
         [Ex.Wasm.bool(In.Int.is_gt_u(64n, np, Rt.Rt.u64(131072, 0)))], locs2}, caller], s0, cs2),
    RWP.rt_alloc_after_fl_to_shl3(10n+f, n, fx, kw, nw, l1, gs, bits, cs2),
    Equal.trans(Wn.Wasm.Call,
      Wn.Wasm.call.go(10n+f, 3n+n, fx,
        [Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, RWP.rt_alloc_after_sz_shl3_code()}, Nil{}, 1n,
           [Sx.Wasm.Value.i64{Rt.Rt.u64(3, 0)}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Rt.Rt.u64(8, 0)}], locs1}, caller], s0, cs2),
      Wn.Wasm.call.go(9n+f, 4n+n, fx,
        [Ex.Wasm.Frame{RWP.rt_alloc_after_sz_shl3_code(), Nil{}, 1n,
           [Sx.Wasm.Value.i64{sh}, Sx.Wasm.Value.i64{Rt.Rt.u64(8, 0)}], locs1}, caller], s0, cs2),
      Wn.Wasm.call.go(f, 13n+n, fx,
        [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n,
           [Ex.Wasm.bool(In.Int.is_gt_u(64n, np, Rt.Rt.u64(131072, 0)))], locs2}, caller], s0, cs2),
      RWP.step_binop_shl3(9n+f, 3n+n, fx, RWP.rt_alloc_after_sz_shl3_code(), Nil{}, 1n,
        nw, [Sx.Wasm.Value.i64{Rt.Rt.u64(8, 0)}], locs1, [caller], s0, cs2),
      RWP.rt_alloc_after_sz_shl3_to_gt(f, 4n+n, fx, kw, nw, l1, sh, gs, bits, cs2)))

def RWP.host_alloc_return_ok(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +kw: Word(32n), +nw: Word(64n),
  +mem: Mm.Wasm.Mem, +g0: Word(64n), +g1: Word(64n), +g2: Word(64n), +g3: U32,
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>
) -> {Wn.Wasm.call.go(9n+f, n, fx,
        [Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, [Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)}],
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store(mem, g0, g1, g2, g3, gs, bits), cs2) ==
      Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
        RWP.store(mem, g0, g1, g2, g3, gs, bits), cs2, 9n+n} : Wn.Wasm.Call}:
  {==}

def RWP.rt_alloc_nogrow_to_ret(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +kw: Word(32n), +nw: Word(64n), +l1: Word(64n), +sz: Word(64n), +np: Word(64n),
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>
) -> {Wn.Wasm.call.go(6n+f, n, fx,
        [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n, [Ex.Wasm.bool(False{})],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)},
            Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{np}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.call.go(f, 6n+n, fx,
        [Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, [Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)}],
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store(RWP.mem0(), np, Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits), cs2) : Wn.Wasm.Call}:
  {==}

def RWP.rt_alloc_nogrow_finish(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +kw: Word(32n), +nw: Word(64n), +l1: Word(64n), +sz: Word(64n), +np: Word(64n),
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>
) -> {Wn.Wasm.call.go(15n+f, n, fx,
        [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n, [Ex.Wasm.bool(False{})],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)},
            Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{np}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
        RWP.store(RWP.mem0(), np, Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits), cs2, 15n+n} : Wn.Wasm.Call}:
  Equal.trans(Wn.Wasm.Call,
    Wn.Wasm.call.go(15n+f, n, fx,
      [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n, [Ex.Wasm.bool(False{})],
         [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)},
          Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{np}, Sx.Wasm.Value.i32{0}]},
       Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
         [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
      RWP.store0(gs, bits), cs2),
    Wn.Wasm.call.go(9n+f, 6n+n, fx,
      [Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, [Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)}],
         [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
      RWP.store(RWP.mem0(), np, Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits), cs2),
    Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
      RWP.store(RWP.mem0(), np, Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits), cs2, 15n+n},
    RWP.rt_alloc_nogrow_to_ret(9n+f, n, fx, kw, nw, l1, sz, np, gs, bits, cs2),
    RWP.host_alloc_return_ok(f, 6n+n, fx, kw, nw, RWP.mem0(), np, Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits, cs2))

# Branch A (slot < 8): single polymorphic proof for any c in {1..8} (zero Wasm.call.go in cases!)
def RWP.alloc_lt8.exec(
  +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n), +c: Word(64n),
  hfl: {In.Int.is_lt_u(64n, Word.sub(64n, c, Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == True{} : Bool},
  hload: {Mm.Wasm.Mem.load(8n, RWP.mem0(),
            Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Word.add(64n, Rt.Rt.u64(64, 0), Sd.Word.shl_by(64n, 3n, Word.sub(64n, c, Rt.Rt.u64(1, 0)))))),
            Word.zero(64n)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>},
  hngt: {In.Int.is_gt_u(64n, Word.add(64n, Rt.Rt.u64(65536, 0), Word.add(64n, Rt.Rt.u64(8, 0), Sd.Word.shl_by(64n, 3n, c))), Rt.Rt.u64(131072, 0)) == False{} : Bool}
) -> {Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, c), RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
        RWP.store(RWP.mem0(), Word.add(64n, Rt.Rt.u64(65536, 0), Word.add(64n, Rt.Rt.u64(8, 0), Sd.Word.shl_by(64n, 3n, c))),
          Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits), cs2, 58n} : Wn.Wasm.Call}:
  +fx = RWP.fx(m, rel)
  +s0 = RWP.store0(gs, bits)
  +slot = Word.sub(64n, c, Rt.Rt.u64(1, 0))
  +sh_fl = Sd.Word.shl_by(64n, 3n, slot)
  +fl_addr = Word.add(64n, Rt.Rt.u64(64, 0), sh_fl)
  +fl_a32 = Sd.Word.low(32n, 32n, fl_addr)
  +sz = Word.add(64n, Rt.Rt.u64(8, 0), Sd.Word.shl_by(64n, 3n, c))
  +np = Word.add(64n, Rt.Rt.u64(65536, 0), sz)
  +caller : Ex.Wasm.Frame = Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
    [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{c}, Sx.Wasm.Value.i64{Word.zero(64n)}]}
  +fl_lbl : List<&2, Ex.Wasm.Label> = [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_after_fl_code(), 0n, Nil{}}]
  +locs1 : List<&2, Sx.Wasm.Value> =
    [Sx.Wasm.Value.i64{c}, Sx.Wasm.Value.i64{slot},
     Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]
  +locs_fl : List<&2, Sx.Wasm.Value> =
    [Sx.Wasm.Value.i64{c}, Sx.Wasm.Value.i64{fl_addr},
     Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]
  +locs_gt : List<&2, Sx.Wasm.Value> =
    [Sx.Wasm.Value.i64{c}, Sx.Wasm.Value.i64{fl_addr}, Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)},
     Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{np}, Sx.Wasm.Value.i32{0}]
  +rhs : Wn.Wasm.Call = Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
    RWP.store(RWP.mem0(), np, Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits), cs2, 58n}
  +p1 : {Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, c), s0, cs2) ==
         Wn.Wasm.call.go(105n, 15n, fx,
           [Ex.Wasm.Frame{Con{RWP.rt_alloc_fl_if(), RWP.rt_alloc_after_fl_code()}, Nil{}, 1n, [Ex.Wasm.bool(True{})], locs1}, caller],
           s0, cs2) : Wn.Wasm.Call} =
    (%hfl :
       {Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, c), s0, cs2) ==
        Wn.Wasm.call.go(105n, 15n, fx,
          [Ex.Wasm.Frame{Con{RWP.rt_alloc_fl_if(), RWP.rt_alloc_after_fl_code()}, Nil{}, 1n, [Ex.Wasm.bool(_)], locs1}, caller],
          s0, cs2) : Wn.Wasm.Call}
     RWP.rt_alloc_to_fl_if(105n, 9n, fx, kw, c, gs, bits, cs2))
  +p2 = RWP.lt8_fl_to_shl3(101n, 15n, fx, kw, c, slot, gs, bits, cs2)
  +p3 = RWP.step_binop_shl3(100n, 19n, fx, RWP.rt_alloc_fl_after_shl3_code(), fl_lbl, 1n,
    slot, [Sx.Wasm.Value.i64{Rt.Rt.u64(64, 0)}], locs1, [caller], s0, cs2)
  +p4 = RWP.lt8_fl_to_load(97n, 20n, fx, kw, c, slot, sh_fl, gs, bits, cs2)
  +p5 = RWP.step_load64_zero(96n, 23n, fx, fl_a32, RWP.rt_alloc_fl_after_load_code(), fl_lbl, 1n,
    Nil{}, locs_fl, [caller], gs, bits, cs2, hload)
  +p6 = RWP.lt8_fl_finish(90n, 24n, fx, kw, c, fl_addr, gs, bits, cs2)
  +p7 : {Wn.Wasm.call.go(90n, 30n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{}, locs_fl}, caller], s0, cs2) ==
         Wn.Wasm.call.go(77n, 43n, fx, [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n, [Ex.Wasm.bool(False{})], locs_gt}, caller], s0, cs2) : Wn.Wasm.Call} =
    (%hngt :
       {Wn.Wasm.call.go(90n, 30n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{}, locs_fl}, caller], s0, cs2) ==
        Wn.Wasm.call.go(77n, 43n, fx, [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n, [Ex.Wasm.bool(_)], locs_gt}, caller], s0, cs2) : Wn.Wasm.Call}
     RWP.rt_alloc_after_fl_to_gt(77n, 30n, fx, kw, c, fl_addr, gs, bits, cs2))
  +p8 = RWP.rt_alloc_nogrow_finish(62n, 43n, fx, kw, c, fl_addr, sz, np, gs, bits, cs2)
  %Equal.sym(Wn.Wasm.Call, Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, c), s0, cs2),
    Wn.Wasm.call.go(105n, 15n, fx, [Ex.Wasm.Frame{Con{RWP.rt_alloc_fl_if(), RWP.rt_alloc_after_fl_code()}, Nil{}, 1n, [Ex.Wasm.bool(True{})], locs1}, caller], s0, cs2), p1) :
    {_ == rhs : Wn.Wasm.Call}
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.go(105n, 15n, fx, [Ex.Wasm.Frame{Con{RWP.rt_alloc_fl_if(), RWP.rt_alloc_after_fl_code()}, Nil{}, 1n, [Ex.Wasm.bool(True{})], locs1}, caller], s0, cs2),
    Wn.Wasm.call.go(101n, 19n, fx, [Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, RWP.rt_alloc_fl_after_shl3_code()}, fl_lbl, 1n, [Sx.Wasm.Value.i64{Rt.Rt.u64(3, 0)}, Sx.Wasm.Value.i64{slot}, Sx.Wasm.Value.i64{Rt.Rt.u64(64, 0)}], locs1}, caller], s0, cs2), p2) :
    {_ == rhs : Wn.Wasm.Call}
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.go(101n, 19n, fx, [Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, RWP.rt_alloc_fl_after_shl3_code()}, fl_lbl, 1n, [Sx.Wasm.Value.i64{Rt.Rt.u64(3, 0)}, Sx.Wasm.Value.i64{slot}, Sx.Wasm.Value.i64{Rt.Rt.u64(64, 0)}], locs1}, caller], s0, cs2),
    Wn.Wasm.call.go(100n, 20n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_fl_after_shl3_code(), fl_lbl, 1n, [Sx.Wasm.Value.i64{sh_fl}, Sx.Wasm.Value.i64{Rt.Rt.u64(64, 0)}], locs1}, caller], s0, cs2), p3) :
    {_ == rhs : Wn.Wasm.Call}
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.go(100n, 20n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_fl_after_shl3_code(), fl_lbl, 1n, [Sx.Wasm.Value.i64{sh_fl}, Sx.Wasm.Value.i64{Rt.Rt.u64(64, 0)}], locs1}, caller], s0, cs2),
    Wn.Wasm.call.go(97n, 23n, fx, [Ex.Wasm.Frame{Con{RP.RP.load64(3, 0), RWP.rt_alloc_fl_after_load_code()}, fl_lbl, 1n, [Sx.Wasm.Value.i32{U32{fl_a32}}], locs_fl}, caller], s0, cs2), p4) :
    {_ == rhs : Wn.Wasm.Call}
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.go(97n, 23n, fx, [Ex.Wasm.Frame{Con{RP.RP.load64(3, 0), RWP.rt_alloc_fl_after_load_code()}, fl_lbl, 1n, [Sx.Wasm.Value.i32{U32{fl_a32}}], locs_fl}, caller], s0, cs2),
    Wn.Wasm.call.go(96n, 24n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_fl_after_load_code(), fl_lbl, 1n, [Sx.Wasm.Value.i64{Word.zero(64n)}], locs_fl}, caller], s0, cs2), p5) :
    {_ == rhs : Wn.Wasm.Call}
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.go(96n, 24n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_fl_after_load_code(), fl_lbl, 1n, [Sx.Wasm.Value.i64{Word.zero(64n)}], locs_fl}, caller], s0, cs2),
    Wn.Wasm.call.go(90n, 30n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{}, locs_fl}, caller], s0, cs2), p6) :
    {_ == rhs : Wn.Wasm.Call}
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.go(90n, 30n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{}, locs_fl}, caller], s0, cs2),
    Wn.Wasm.call.go(77n, 43n, fx, [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n, [Ex.Wasm.bool(False{})], locs_gt}, caller], s0, cs2), p7) :
    {_ == rhs : Wn.Wasm.Call}
  p8

def RWP.alloc_lt8.one(
  +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n), +c: Word(64n),
  +hnw: {RWP.nwords(kw) == c : Word(64n)},
  hfl: {In.Int.is_lt_u(64n, Word.sub(64n, c, Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == True{} : Bool},
  hload: {Mm.Wasm.Mem.load(8n, RWP.mem0(),
            Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, Word.add(64n, Rt.Rt.u64(64, 0), Sd.Word.shl_by(64n, 3n, Word.sub(64n, c, Rt.Rt.u64(1, 0)))))),
            Word.zero(64n)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>},
  +hngt: {In.Int.is_gt_u(64n, Word.add(64n, Rt.Rt.u64(65536, 0), Word.add(64n, Rt.Rt.u64(8, 0), Sd.Word.shl_by(64n, 3n, c))), Rt.Rt.u64(131072, 0)) == False{} : Bool}
) -> Pair({Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2) ==
           Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
             RWP.store(RWP.mem0(), RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits), cs2, 58n} : Wn.Wasm.Call},
          {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), RWP.C131072()) == True{} : Bool}):
  +h1 : {Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2) ==
         Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
           RWP.store(RWP.mem0(), RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits), cs2, 58n} : Wn.Wasm.Call} =
    (%Equal.sym(Word(64n), RWP.nwords(kw), c, hnw) :
       {Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, _), RWP.store0(gs, bits), cs2) ==
        Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
          RWP.store(RWP.mem0(), Word.add(64n, Rt.Rt.u64(65536, 0), Word.add(64n, Rt.Rt.u64(8, 0), Sd.Word.shl_by(64n, 3n, _))),
            Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits), cs2, 58n} : Wn.Wasm.Call}
     RWP.alloc_lt8.exec(m, rel, gs, bits, cs2, kw, c, hfl, hload, hngt))
  +hnp_le : {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), RWP.C131072()) == True{} : Bool} =
    (%Equal.sym(Word(64n), RWP.nwords(kw), c, hnw) :
       {Nat.is_le(Word.to_nat(64n, Word.add(64n, Rt.Rt.u64(65536, 0), Word.add(64n, Rt.Rt.u64(8, 0), Sd.Word.shl_by(64n, 3n, _)))), RWP.C131072()) == True{} : Bool}
     RWP.not_gt_131_to_le(Word.add(64n, Rt.Rt.u64(65536, 0), Word.add(64n, Rt.Rt.u64(8, 0), Sd.Word.shl_by(64n, 3n, c))), hngt))
  +h2 : {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), RWP.C131072()) == True{} : Bool} =
    RWP.le_trans(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), Word.to_nat(64n, RWP.new_ptr(kw)), RWP.C131072(),
      RWP.new_ptr_ge(kw), hnp_le)
  Tuple{h1, h2}

def RWP.alloc_lt8.cases(
  low3: Word(3n),
  +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  hpad: {Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)) == Sd.Word.pad(3n, 61n, low3) : Word(64n)},
  hsucc: {RWP.nwords(kw) == Word.add(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(1, 0)) : Word(64n)}
) -> Pair({Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2) ==
           Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
             RWP.store(RWP.mem0(), RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits), cs2, 58n} : Wn.Wasm.Call},
          {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), RWP.C131072()) == True{} : Bool}):
  match low3:
    case WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}:
      +hnw : {RWP.nwords(kw) == Rt.Rt.u64(1, 0) : Word(64n)} =
        Equal.trans(Word(64n), RWP.nwords(kw), Word.add(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(1, 0)), Rt.Rt.u64(1, 0),
          hsucc, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, Rt.Rt.u64(1, 0)), Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(0, 0), hpad))
      RWP.alloc_lt8.one(m, rel, gs, bits, cs2, kw, Rt.Rt.u64(1, 0), hnw, {==}, {==}, {==})
    case WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}:
      +hnw : {RWP.nwords(kw) == Rt.Rt.u64(2, 0) : Word(64n)} =
        Equal.trans(Word(64n), RWP.nwords(kw), Word.add(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(1, 0)), Rt.Rt.u64(2, 0),
          hsucc, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, Rt.Rt.u64(1, 0)), Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(1, 0), hpad))
      RWP.alloc_lt8.one(m, rel, gs, bits, cs2, kw, Rt.Rt.u64(2, 0), hnw, {==}, {==}, {==})
    case WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}:
      +hnw : {RWP.nwords(kw) == Rt.Rt.u64(3, 0) : Word(64n)} =
        Equal.trans(Word(64n), RWP.nwords(kw), Word.add(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(1, 0)), Rt.Rt.u64(3, 0),
          hsucc, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, Rt.Rt.u64(1, 0)), Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(2, 0), hpad))
      RWP.alloc_lt8.one(m, rel, gs, bits, cs2, kw, Rt.Rt.u64(3, 0), hnw, {==}, {==}, {==})
    case WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}:
      +hnw : {RWP.nwords(kw) == Rt.Rt.u64(4, 0) : Word(64n)} =
        Equal.trans(Word(64n), RWP.nwords(kw), Word.add(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(1, 0)), Rt.Rt.u64(4, 0),
          hsucc, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, Rt.Rt.u64(1, 0)), Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(3, 0), hpad))
      RWP.alloc_lt8.one(m, rel, gs, bits, cs2, kw, Rt.Rt.u64(4, 0), hnw, {==}, {==}, {==})
    case WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}:
      +hnw : {RWP.nwords(kw) == Rt.Rt.u64(5, 0) : Word(64n)} =
        Equal.trans(Word(64n), RWP.nwords(kw), Word.add(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(1, 0)), Rt.Rt.u64(5, 0),
          hsucc, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, Rt.Rt.u64(1, 0)), Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(4, 0), hpad))
      RWP.alloc_lt8.one(m, rel, gs, bits, cs2, kw, Rt.Rt.u64(5, 0), hnw, {==}, {==}, {==})
    case WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}:
      +hnw : {RWP.nwords(kw) == Rt.Rt.u64(6, 0) : Word(64n)} =
        Equal.trans(Word(64n), RWP.nwords(kw), Word.add(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(1, 0)), Rt.Rt.u64(6, 0),
          hsucc, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, Rt.Rt.u64(1, 0)), Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(5, 0), hpad))
      RWP.alloc_lt8.one(m, rel, gs, bits, cs2, kw, Rt.Rt.u64(6, 0), hnw, {==}, {==}, {==})
    case WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}:
      +hnw : {RWP.nwords(kw) == Rt.Rt.u64(7, 0) : Word(64n)} =
        Equal.trans(Word(64n), RWP.nwords(kw), Word.add(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(1, 0)), Rt.Rt.u64(7, 0),
          hsucc, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, Rt.Rt.u64(1, 0)), Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(6, 0), hpad))
      RWP.alloc_lt8.one(m, rel, gs, bits, cs2, kw, Rt.Rt.u64(7, 0), hnw, {==}, {==}, {==})
    case WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}:
      +hnw : {RWP.nwords(kw) == Rt.Rt.u64(8, 0) : Word(64n)} =
        Equal.trans(Word(64n), RWP.nwords(kw), Word.add(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0),
          hsucc, Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, Rt.Rt.u64(1, 0)), Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(7, 0), hpad))
      RWP.alloc_lt8.one(m, rel, gs, bits, cs2, kw, Rt.Rt.u64(8, 0), hnw, {==}, {==}, {==})

def RWP.alloc_lt8(
  +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  +hfl: {In.Int.is_lt_u(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == True{} : Bool}
) -> Pair({Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2) ==
           Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
             RWP.store(RWP.mem0(), RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits), cs2, 58n} : Wn.Wasm.Call},
          {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), RWP.C131072()) == True{} : Bool}):
  +slot = Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0))
  RWP.alloc_lt8.cases(Sd.Word.low(3n, 61n, slot), m, rel, gs, bits, cs2, kw,
    WA.hz(3n, 61n, slot, WWr.ones(3n), RWP.lt8_to_le7(slot, hfl)),
    RWP.nw_eq_succ_slot(RWP.nwords(kw), hfl))

# Helper: stepping past the skipped free-list if (slot >= 8) to after_fl
def RWP.ge8_skip_fl(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +kw: Word(32n), +nw: Word(64n), +slot: Word(64n),
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>
) -> {Wn.Wasm.call.go(2n+f, n, fx,
        [Ex.Wasm.Frame{Con{RWP.rt_alloc_fl_if(), RWP.rt_alloc_after_fl_code()}, Nil{}, 1n, [Ex.Wasm.bool(False{})],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot},
            Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.call.go(f, 2n+n, fx,
        [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot},
            Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) : Wn.Wasm.Call}:
  {==}

def RWP.alloc_ge8_step1(
  +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  hfl: {In.Int.is_lt_u(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == False{} : Bool}
) -> {Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.call.go(103n, 17n, RWP.fx(m, rel),
        [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i64{RWP.nwords(kw)}, Sx.Wasm.Value.i64{Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0))},
            Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{RWP.nwords(kw)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) : Wn.Wasm.Call}:
  +slot = Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0))
  +fx = RWP.fx(m, rel)
  +s0 = RWP.store0(gs, bits)
  +caller : Ex.Wasm.Frame = Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
    [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{RWP.nwords(kw)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}
  +locs1 : List<&2, Sx.Wasm.Value> =
    [Sx.Wasm.Value.i64{RWP.nwords(kw)}, Sx.Wasm.Value.i64{slot},
     Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]
  +p1 : {Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), s0, cs2) ==
         Wn.Wasm.call.go(105n, 15n, fx,
           [Ex.Wasm.Frame{Con{RWP.rt_alloc_fl_if(), RWP.rt_alloc_after_fl_code()}, Nil{}, 1n, [Ex.Wasm.bool(False{})], locs1}, caller],
           s0, cs2) : Wn.Wasm.Call} =
    (%hfl :
       {Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), s0, cs2) ==
        Wn.Wasm.call.go(105n, 15n, fx,
          [Ex.Wasm.Frame{Con{RWP.rt_alloc_fl_if(), RWP.rt_alloc_after_fl_code()}, Nil{}, 1n, [Ex.Wasm.bool(_)], locs1}, caller],
          s0, cs2) : Wn.Wasm.Call}
     RWP.rt_alloc_to_fl_if(105n, 9n, fx, kw, RWP.nwords(kw), gs, bits, cs2))
  Equal.trans(Wn.Wasm.Call,
    Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), s0, cs2),
    Wn.Wasm.call.go(105n, 15n, fx,
      [Ex.Wasm.Frame{Con{RWP.rt_alloc_fl_if(), RWP.rt_alloc_after_fl_code()}, Nil{}, 1n, [Ex.Wasm.bool(False{})], locs1}, caller],
      s0, cs2),
    Wn.Wasm.call.go(103n, 17n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{}, locs1}, caller], s0, cs2),
    p1, RWP.ge8_skip_fl(103n, 15n, fx, kw, RWP.nwords(kw), slot, gs, bits, cs2))

def RWP.rt_alloc_after_fl_to_gt_kw(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +kw: Word(32n), +l1: Word(64n),
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>
) -> {Wn.Wasm.call.go(13n+f, n, fx,
        [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i64{RWP.nwords(kw)}, Sx.Wasm.Value.i64{l1},
            Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{RWP.nwords(kw)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.call.go(f, 13n+n, fx,
        [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n,
           [Ex.Wasm.bool(In.Int.is_gt_u(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)))],
           [Sx.Wasm.Value.i64{RWP.nwords(kw)}, Sx.Wasm.Value.i64{l1},
            Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)}, Sx.Wasm.Value.i64{RWP.alloc_size(kw)},
            Sx.Wasm.Value.i64{RWP.new_ptr(kw)}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{RWP.nwords(kw)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) : Wn.Wasm.Call}:
  RWP.rt_alloc_after_fl_to_gt(f, n, fx, kw, RWP.nwords(kw), l1, gs, bits, cs2)

# Branch B1 (slot >= 8, new_ptr <= 131072): no grow needed
def RWP.alloc_ge8_nogrow(
  +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  hfl: {In.Int.is_lt_u(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == False{} : Bool},
  hgt: {In.Int.is_gt_u(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)) == False{} : Bool}
) -> {Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
        RWP.store(RWP.mem0(), RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits), cs2, 45n} : Wn.Wasm.Call}:
  +fx = RWP.fx(m, rel)
  +s0 = RWP.store0(gs, bits)
  +nw = RWP.nwords(kw)
  +slot = Word.sub(64n, nw, Rt.Rt.u64(1, 0))
  +caller : Ex.Wasm.Frame = Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
    [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}
  +locs1 : List<&2, Sx.Wasm.Value> =
    [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot},
     Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]
  +locs2 : List<&2, Sx.Wasm.Value> =
    [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot},
     Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)}, Sx.Wasm.Value.i64{RWP.alloc_size(kw)}, Sx.Wasm.Value.i64{RWP.new_ptr(kw)}, Sx.Wasm.Value.i32{0}]
  +rhs : Wn.Wasm.Call = Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
    RWP.store(RWP.mem0(), RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits), cs2, 45n}
  +p2 : {Wn.Wasm.call.go(103n, 17n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{}, locs1}, caller], s0, cs2) ==
         Wn.Wasm.call.go(90n, 30n, fx, [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n, [Ex.Wasm.bool(False{})], locs2}, caller], s0, cs2) : Wn.Wasm.Call} =
    (%hgt :
       {Wn.Wasm.call.go(103n, 17n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{}, locs1}, caller], s0, cs2) ==
        Wn.Wasm.call.go(90n, 30n, fx, [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n, [Ex.Wasm.bool(_)], locs2}, caller], s0, cs2) : Wn.Wasm.Call}
     RWP.rt_alloc_after_fl_to_gt_kw(90n, 17n, fx, kw, slot, gs, bits, cs2))
  Equal.trans(Wn.Wasm.Call,
    Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, nw), s0, cs2),
    Wn.Wasm.call.go(103n, 17n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{}, locs1}, caller], s0, cs2),
    rhs,
    RWP.alloc_ge8_step1(m, rel, gs, bits, cs2, kw, hfl),
    Equal.trans(Wn.Wasm.Call,
      Wn.Wasm.call.go(103n, 17n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{}, locs1}, caller], s0, cs2),
      Wn.Wasm.call.go(90n, 30n, fx, [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n, [Ex.Wasm.bool(False{})], locs2}, caller], s0, cs2),
      rhs, p2,
      RWP.rt_alloc_nogrow_finish(75n, 30n, fx, kw, nw, slot, RWP.alloc_size(kw), RWP.new_ptr(kw), gs, bits, cs2)))

# Branch B2 (slot >= 8, new_ptr > 131072): reaching memory.grow{0}
def RWP.ge8_grow_to_shr16(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +kw: Word(32n), +nw: Word(64n), +slot: Word(64n), +sz: Word(64n), +np: Word(64n),
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>
) -> {Wn.Wasm.call.go(7n+f, n, fx,
        [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n, [Ex.Wasm.bool(True{})],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot}, Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)},
            Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{np}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.call.go(f, 7n+n, fx,
        [Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}}, RWP.grow_after_shr16_code()},
           [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n,
           [Sx.Wasm.Value.i64{Rt.Rt.u64(16, 0)}, Sx.Wasm.Value.i64{Word.add(64n, Word.sub(64n, np, Rt.Rt.u64(131072, 0)), Rt.Rt.u64(65535, 0))}],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot}, Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)},
            Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{np}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) : Wn.Wasm.Call}:
  {==}

def RWP.ge8_grow_after_shr16(
  +m: Word(64n), +rel: Ex.Wasm.Relaxed, +kw: Word(32n), +nw: Word(64n), +slot: Word(64n), +sz: Word(64n), +np: Word(64n), +d64: Word(64n),
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>
) -> {Wn.Wasm.call.go(82n, 38n, RWP.fx(m, rel),
        [Ex.Wasm.Frame{RWP.grow_after_shr16_code(),
           [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n,
           [Sx.Wasm.Value.i64{d64}],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot}, Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)},
            Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{np}, Sx.Wasm.Value.i32{0}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.call.stepped(
        Ex.Wasm.step.plain(
          Ex.Wasm.grow32.done(
            Ex.Wasm.Store.grow(
              U32.is_ge(U32.add(2, U32{Sd.Word.low(32n, 32n, d64)}), 2) &&
              U32.is_le(U32.add(2, U32{Sd.Word.low(32n, 32n, d64)}), Ex.Wasm.limit32(m, None{})),
              RWP.store0(gs, bits)),
            0, 2, U32.add(2, U32{Sd.Word.low(32n, 32n, d64)}), None{}, Mm.Wasm.Bytes.zero{}, Nil{}),
          RWP.grow_rest_code(),
          [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}],
          1n,
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot}, Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{np}, Sx.Wasm.Value.i32{U32{Sd.Word.low(32n, 32n, d64)}}]),
        [Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        cs2, 41n, fs => st => c => Wn.Wasm.call.go(79n, 41n, RWP.fx(m, rel), fs, st, c)) : Wn.Wasm.Call}:
  {==}

def RWP.step_binop_shr16_kw(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed,
  +code: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +res: Nat,
  +kw: Word(32n), +stack: List<&2, Sx.Wasm.Value>, +locs: List<&2, Sx.Wasm.Value>,
  +callers: List<&2, Ex.Wasm.Frame>, +st: Ex.Wasm.Store, +cs: List<&2, Nat>
) -> {Wn.Wasm.call.go(1n+f, n, fx,
        Con{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}}, code},
          labels, res, Con{Sx.Wasm.Value.i64{Rt.Rt.u64(16, 0)},
            Con{Sx.Wasm.Value.i64{Word.add(64n, Word.sub(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)), Rt.Rt.u64(65535, 0))}, stack}}, locs}, callers}, st, cs) ==
      Wn.Wasm.call.go(f, 1n+n, fx,
        Con{Ex.Wasm.Frame{code, labels, res, Con{Sx.Wasm.Value.i64{RWP.grow_delta64(kw)}, stack}, locs}, callers}, st, cs) : Wn.Wasm.Call}:
  RWP.step_binop_shr16(f, n, fx, code, labels, res,
    Word.add(64n, Word.sub(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)), Rt.Rt.u64(65535, 0)), stack, locs, callers, st, cs)

def RWP.alloc_ge8_grow_step(
  +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  hfl: {In.Int.is_lt_u(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == False{} : Bool},
  hgt: {In.Int.is_gt_u(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)) == True{} : Bool}
) -> {Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.call.stepped(
        Ex.Wasm.step.plain(
          Ex.Wasm.grow32.done(
            Ex.Wasm.Store.grow(
              U32.is_ge(U32.add(2, RWP.grow_delta32(kw)), 2) && U32.is_le(U32.add(2, RWP.grow_delta32(kw)), Ex.Wasm.limit32(m, None{})),
              RWP.store0(gs, bits)),
            0, 2, U32.add(2, RWP.grow_delta32(kw)), None{}, Mm.Wasm.Bytes.zero{}, Nil{}),
          RWP.grow_rest_code(),
          [Ex.Wasm.Label{0n, None{}, [Sx.Wasm.Instr.local_get{4}, Sx.Wasm.Instr.global_set{0}, Sx.Wasm.Instr.local_get{2}], 0n, Nil{}}],
          1n,
          [Sx.Wasm.Value.i64{RWP.nwords(kw)}, Sx.Wasm.Value.i64{Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0))},
           Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)}, Sx.Wasm.Value.i64{RWP.alloc_size(kw)},
           Sx.Wasm.Value.i64{RWP.new_ptr(kw)}, Sx.Wasm.Value.i32{RWP.grow_delta32(kw)}]),
        [Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{RWP.nwords(kw)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        cs2, 41n, fs => st => c => Wn.Wasm.call.go(79n, 41n, RWP.fx(m, rel), fs, st, c)) : Wn.Wasm.Call}:
  +fx = RWP.fx(m, rel)
  +s0 = RWP.store0(gs, bits)
  +nw = RWP.nwords(kw)
  +slot = Word.sub(64n, nw, Rt.Rt.u64(1, 0))
  +sz = RWP.alloc_size(kw)
  +np = RWP.new_ptr(kw)
  +dp = Word.add(64n, Word.sub(64n, np, Rt.Rt.u64(131072, 0)), Rt.Rt.u64(65535, 0))
  +caller : Ex.Wasm.Frame = Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
    [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}
  +locs1 : List<&2, Sx.Wasm.Value> =
    [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot},
     Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]
  +locs2 : List<&2, Sx.Wasm.Value> =
    [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot},
     Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)}, Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{np}, Sx.Wasm.Value.i32{0}]
  +rhs : Wn.Wasm.Call = Wn.Wasm.call.stepped(
    Ex.Wasm.step.plain(
      Ex.Wasm.grow32.done(
        Ex.Wasm.Store.grow(
          U32.is_ge(U32.add(2, RWP.grow_delta32(kw)), 2) && U32.is_le(U32.add(2, RWP.grow_delta32(kw)), Ex.Wasm.limit32(m, None{})), s0),
        0, 2, U32.add(2, RWP.grow_delta32(kw)), None{}, Mm.Wasm.Bytes.zero{}, Nil{}),
      RWP.grow_rest_code(), [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n,
      [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot}, Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)},
       Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{np}, Sx.Wasm.Value.i32{RWP.grow_delta32(kw)}]),
    [caller], cs2, 41n, fs => st => c => Wn.Wasm.call.go(79n, 41n, fx, fs, st, c))
  +p2 : {Wn.Wasm.call.go(103n, 17n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{}, locs1}, caller], s0, cs2) ==
         Wn.Wasm.call.go(90n, 30n, fx, [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n, [Ex.Wasm.bool(True{})], locs2}, caller], s0, cs2) : Wn.Wasm.Call} =
    (%hgt :
       {Wn.Wasm.call.go(103n, 17n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{}, locs1}, caller], s0, cs2) ==
        Wn.Wasm.call.go(90n, 30n, fx, [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n, [Ex.Wasm.bool(_)], locs2}, caller], s0, cs2) : Wn.Wasm.Call}
     RWP.rt_alloc_after_fl_to_gt_kw(90n, 17n, fx, kw, slot, gs, bits, cs2))
  +p3 = RWP.ge8_grow_to_shr16(83n, 30n, fx, kw, nw, slot, sz, np, gs, bits, cs2)
  +p4 = RWP.step_binop_shr16_kw(82n, 37n, fx, RWP.grow_after_shr16_code(),
    [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n, kw, Nil{}, locs2, [caller], s0, cs2)
  +p5 = RWP.ge8_grow_after_shr16(m, rel, kw, nw, slot, sz, np, RWP.grow_delta64(kw), gs, bits, cs2)
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, nw), s0, cs2),
    Wn.Wasm.call.go(103n, 17n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{}, locs1}, caller], s0, cs2),
    RWP.alloc_ge8_step1(m, rel, gs, bits, cs2, kw, hfl)) : {_ == rhs : Wn.Wasm.Call}
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.go(103n, 17n, fx, [Ex.Wasm.Frame{RWP.rt_alloc_after_fl_code(), Nil{}, 1n, Nil{}, locs1}, caller], s0, cs2),
    Wn.Wasm.call.go(90n, 30n, fx, [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n, [Ex.Wasm.bool(True{})], locs2}, caller], s0, cs2),
    p2) : {_ == rhs : Wn.Wasm.Call}
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.go(90n, 30n, fx, [Ex.Wasm.Frame{Con{RWP.rt_alloc_grow_if(), RWP.rt_alloc_tail_code()}, Nil{}, 1n, [Ex.Wasm.bool(True{})], locs2}, caller], s0, cs2),
    Wn.Wasm.call.go(83n, 37n, fx, [Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}}, RWP.grow_after_shr16_code()},
      [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n,
      [Sx.Wasm.Value.i64{Rt.Rt.u64(16, 0)}, Sx.Wasm.Value.i64{dp}], locs2}, caller], s0, cs2),
    p3) : {_ == rhs : Wn.Wasm.Call}
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.go(83n, 37n, fx, [Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}}, RWP.grow_after_shr16_code()},
      [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n,
      [Sx.Wasm.Value.i64{Rt.Rt.u64(16, 0)}, Sx.Wasm.Value.i64{dp}], locs2}, caller], s0, cs2),
    Wn.Wasm.call.go(82n, 38n, fx, [Ex.Wasm.Frame{RWP.grow_after_shr16_code(),
      [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n,
      [Sx.Wasm.Value.i64{RWP.grow_delta64(kw)}], locs2}, caller], s0, cs2),
    p4) : {_ == rhs : Wn.Wasm.Call}
  p5

def RWP.ge8_grow_ok_to_shl16(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +kw: Word(32n), +nw: Word(64n), +slot: Word(64n), +sz: Word(64n), +np: Word(64n),
  +d32: Word(32n), +mem: Mm.Wasm.Mem, +gs1: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>
) -> {Wn.Wasm.call.go(8n+f, n, fx,
        [Ex.Wasm.Frame{RWP.grow_rest_code(), [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n,
           [Sx.Wasm.Value.i32{2}],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot}, Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)},
            Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{np}, Sx.Wasm.Value.i32{U32{d32}}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store(mem, Rt.Rt.u64(65536, 0), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs1, bits), cs2) ==
      Wn.Wasm.call.go(f, 8n+n, fx,
        [Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, RWP.grow_after_shl16_code()},
           [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n,
           [Sx.Wasm.Value.i64{Rt.Rt.u64(16, 0)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, d32)}, Sx.Wasm.Value.i64{Rt.Rt.u64(131072, 0)}],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot}, Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)},
            Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{np}, Sx.Wasm.Value.i32{U32{d32}}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store(mem, Rt.Rt.u64(65536, 0), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs1, bits), cs2) : Wn.Wasm.Call}:
  {==}

def RWP.ge8_grow_ok_after_shl16(
  +f: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +kw: Word(32n), +nw: Word(64n), +slot: Word(64n), +sz: Word(64n), +np: Word(64n),
  +d32: Word(32n), +sh: Word(64n), +mem: Mm.Wasm.Mem, +gs1: List<&2, Bool>, +bits: List<&2, Bool>, +cs2: List<&2, Nat>
) -> {Wn.Wasm.call.go(7n+f, n, fx,
        [Ex.Wasm.Frame{RWP.grow_after_shl16_code(),
           [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n,
           [Sx.Wasm.Value.i64{sh}, Sx.Wasm.Value.i64{Rt.Rt.u64(131072, 0)}],
           [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot}, Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)},
            Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{np}, Sx.Wasm.Value.i32{U32{d32}}]},
         Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store(mem, Rt.Rt.u64(65536, 0), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs1, bits), cs2) ==
      Wn.Wasm.call.go(f, 7n+n, fx,
        [Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, [Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)}],
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store(mem, np, Word.add(64n, Rt.Rt.u64(131072, 0), sh), Rt.Rt.u64(0, 0), 0, gs1, bits), cs2) : Wn.Wasm.Call}:
  {==}

def RWP.alloc_ge8_grow_ok(
  +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  hfl: {In.Int.is_lt_u(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == False{} : Bool},
  hgt: {In.Int.is_gt_u(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)) == True{} : Bool},
  hin: {U32.is_ge(U32.add(2, RWP.grow_delta32(kw)), 2) && U32.is_le(U32.add(2, RWP.grow_delta32(kw)), Ex.Wasm.limit32(m, None{})) == True{} : Bool},
  hgr: {Ex.Wasm.grants(gs) == True{} : Bool}
) -> {Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
        RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(U32.add(2, RWP.grow_delta32(kw))), None{}, Mm.Wasm.Bytes.zero{}},
          RWP.new_ptr(kw), RWP.g1_after_grow(kw), Rt.Rt.u64(0, 0), 0, List.drop(&2, Bool, gs, 1n), bits),
        cs2, 66n} : Wn.Wasm.Call}:
  +fx = RWP.fx(m, rel)
  +s0 = RWP.store0(gs, bits)
  +nw = RWP.nwords(kw)
  +slot = Word.sub(64n, nw, Rt.Rt.u64(1, 0))
  +sz = RWP.alloc_size(kw)
  +np = RWP.new_ptr(kw)
  +d32 = Sd.Word.low(32n, 32n, RWP.grow_delta64(kw))
  +np_pages = U32.add(2, RWP.grow_delta32(kw))
  +mem_new : Mm.Wasm.Mem = Mm.Wasm.Mem{False{}, Ex.Wasm.w64(np_pages), None{}, Mm.Wasm.Bytes.zero{}}
  +gs1 = List.drop(&2, Bool, gs, 1n)
  +st1 = RWP.store(mem_new, Rt.Rt.u64(65536, 0), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs1, bits)
  +caller : Ex.Wasm.Frame = Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
    [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}
  +locs3 : List<&2, Sx.Wasm.Value> =
    [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{slot}, Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)},
     Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{np}, Sx.Wasm.Value.i32{RWP.grow_delta32(kw)}]
  +rhs : Wn.Wasm.Call = Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
    RWP.store(mem_new, np, RWP.g1_after_grow(kw), Rt.Rt.u64(0, 0), 0, gs1, bits), cs2, 66n}
  +p_grow : {Wn.Wasm.call.stepped(
      Ex.Wasm.step.plain(
        Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(U32.is_ge(np_pages, 2) && U32.is_le(np_pages, Ex.Wasm.limit32(m, None{})), s0),
          0, 2, np_pages, None{}, Mm.Wasm.Bytes.zero{}, Nil{}),
        RWP.grow_rest_code(), [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n, locs3),
      [caller], cs2, 41n, fs => st => c => Wn.Wasm.call.go(79n, 41n, fx, fs, st, c)) ==
      Wn.Wasm.call.go(79n, 41n, fx,
        [Ex.Wasm.Frame{RWP.grow_rest_code(), [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n,
           [Sx.Wasm.Value.i32{2}], locs3}, caller], st1, cs2) : Wn.Wasm.Call} =
    (%Equal.sym(Bool, U32.is_ge(np_pages, 2) && U32.is_le(np_pages, Ex.Wasm.limit32(m, None{})), True{}, hin) :
       {Wn.Wasm.call.stepped(
          Ex.Wasm.step.plain(
            Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(_, s0), 0, 2, np_pages, None{}, Mm.Wasm.Bytes.zero{}, Nil{}),
            RWP.grow_rest_code(), [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n, locs3),
          [caller], cs2, 41n, fs => st => c => Wn.Wasm.call.go(79n, 41n, fx, fs, st, c)) ==
        Wn.Wasm.call.go(79n, 41n, fx,
          [Ex.Wasm.Frame{RWP.grow_rest_code(), [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n,
             [Sx.Wasm.Value.i32{2}], locs3}, caller], st1, cs2) : Wn.Wasm.Call}
     %Equal.sym(Bool, Ex.Wasm.grants(gs), True{}, hgr) :
       {Wn.Wasm.call.stepped(
          Ex.Wasm.step.plain(
            Ex.Wasm.grow32.done((_, RWP.store0(gs1, bits)), 0, 2, np_pages, None{}, Mm.Wasm.Bytes.zero{}, Nil{}),
            RWP.grow_rest_code(), [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n, locs3),
          [caller], cs2, 41n, fs => st => c => Wn.Wasm.call.go(79n, 41n, fx, fs, st, c)) ==
        Wn.Wasm.call.go(79n, 41n, fx,
          [Ex.Wasm.Frame{RWP.grow_rest_code(), [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n,
             [Sx.Wasm.Value.i32{2}], locs3}, caller], st1, cs2) : Wn.Wasm.Call}
     {==})
  +p1 = RWP.ge8_grow_ok_to_shl16(71n, 41n, fx, kw, nw, slot, sz, np, d32, mem_new, gs1, bits, cs2)
  +p2 = RWP.step_binop_shl16(70n, 49n, fx, RWP.grow_after_shl16_code(),
    [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n,
    Sd.Word.pad(32n, 32n, d32), [Sx.Wasm.Value.i64{Rt.Rt.u64(131072, 0)}], locs3, [caller], st1, cs2)
  +p3 = RWP.ge8_grow_ok_after_shl16(63n, 50n, fx, kw, nw, slot, sz, np, d32,
    Sd.Word.shl_by(64n, 16n, Sd.Word.pad(32n, 32n, d32)), mem_new, gs1, bits, cs2)
  +p4 = RWP.host_alloc_return_ok(54n, 57n, fx, kw, nw, mem_new, np, RWP.g1_after_grow(kw), Rt.Rt.u64(0, 0), 0, gs1, bits, cs2)
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, nw), s0, cs2),
    Wn.Wasm.call.stepped(
      Ex.Wasm.step.plain(
        Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(U32.is_ge(np_pages, 2) && U32.is_le(np_pages, Ex.Wasm.limit32(m, None{})), s0),
          0, 2, np_pages, None{}, Mm.Wasm.Bytes.zero{}, Nil{}),
        RWP.grow_rest_code(), [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n, locs3),
      [caller], cs2, 41n, fs => st => c => Wn.Wasm.call.go(79n, 41n, fx, fs, st, c)),
    RWP.alloc_ge8_grow_step(m, rel, gs, bits, cs2, kw, hfl, hgt)) : {_ == rhs : Wn.Wasm.Call}
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.stepped(
      Ex.Wasm.step.plain(
        Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(U32.is_ge(np_pages, 2) && U32.is_le(np_pages, Ex.Wasm.limit32(m, None{})), s0),
          0, 2, np_pages, None{}, Mm.Wasm.Bytes.zero{}, Nil{}),
        RWP.grow_rest_code(), [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n, locs3),
      [caller], cs2, 41n, fs => st => c => Wn.Wasm.call.go(79n, 41n, fx, fs, st, c)),
    Wn.Wasm.call.go(79n, 41n, fx,
      [Ex.Wasm.Frame{RWP.grow_rest_code(), [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n, [Sx.Wasm.Value.i32{2}], locs3}, caller], st1, cs2),
    p_grow) : {_ == rhs : Wn.Wasm.Call}
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.go(79n, 41n, fx,
      [Ex.Wasm.Frame{RWP.grow_rest_code(), [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n, [Sx.Wasm.Value.i32{2}], locs3}, caller], st1, cs2),
    Wn.Wasm.call.go(71n, 49n, fx,
      [Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, RWP.grow_after_shl16_code()},
         [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n,
         [Sx.Wasm.Value.i64{Rt.Rt.u64(16, 0)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, d32)}, Sx.Wasm.Value.i64{Rt.Rt.u64(131072, 0)}], locs3}, caller], st1, cs2),
    p1) : {_ == rhs : Wn.Wasm.Call}
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.go(71n, 49n, fx,
      [Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, RWP.grow_after_shl16_code()},
         [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n,
         [Sx.Wasm.Value.i64{Rt.Rt.u64(16, 0)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, d32)}, Sx.Wasm.Value.i64{Rt.Rt.u64(131072, 0)}], locs3}, caller], st1, cs2),
    Wn.Wasm.call.go(70n, 50n, fx,
      [Ex.Wasm.Frame{RWP.grow_after_shl16_code(),
         [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n,
         [Sx.Wasm.Value.i64{Sd.Word.shl_by(64n, 16n, Sd.Word.pad(32n, 32n, d32))}, Sx.Wasm.Value.i64{Rt.Rt.u64(131072, 0)}], locs3}, caller], st1, cs2),
    p2) : {_ == rhs : Wn.Wasm.Call}
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.go(70n, 50n, fx,
      [Ex.Wasm.Frame{RWP.grow_after_shl16_code(),
         [Ex.Wasm.Label{0n, None{}, RWP.rt_alloc_tail_code(), 0n, Nil{}}], 1n,
         [Sx.Wasm.Value.i64{Sd.Word.shl_by(64n, 16n, Sd.Word.pad(32n, 32n, d32))}, Sx.Wasm.Value.i64{Rt.Rt.u64(131072, 0)}], locs3}, caller], st1, cs2),
    Wn.Wasm.call.go(63n, 57n, fx,
      [Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, [Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)}],
         [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
      RWP.store(mem_new, np, RWP.g1_after_grow(kw), Rt.Rt.u64(0, 0), 0, gs1, bits), cs2),
    p3) : {_ == rhs : Wn.Wasm.Call}
  p4

def RWP.alloc_ge8_grow_fail_lim(
  +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  hfl: {In.Int.is_lt_u(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == False{} : Bool},
  hgt: {In.Int.is_gt_u(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)) == True{} : Bool},
  hin: {U32.is_ge(U32.add(2, RWP.grow_delta32(kw)), 2) && U32.is_le(U32.add(2, RWP.grow_delta32(kw)), Ex.Wasm.limit32(m, None{})) == False{} : Bool}
) -> {Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{4294967295}], RWP.store0(gs, bits), cs2, 52n} : Wn.Wasm.Call}:
  +fx = RWP.fx(m, rel)
  +s0 = RWP.store0(gs, bits)
  +np = U32.add(2, RWP.grow_delta32(kw))
  +slot = Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0))
  +caller : Ex.Wasm.Frame = Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
    [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{RWP.nwords(kw)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}
  +rt_tail : List<&2, Sx.Wasm.Instr> = [Sx.Wasm.Instr.local_get{4}, Sx.Wasm.Instr.global_set{0}, Sx.Wasm.Instr.local_get{2}]
  +locs3 : List<&2, Sx.Wasm.Value> =
    [Sx.Wasm.Value.i64{RWP.nwords(kw)}, Sx.Wasm.Value.i64{slot},
     Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)}, Sx.Wasm.Value.i64{RWP.alloc_size(kw)},
     Sx.Wasm.Value.i64{RWP.new_ptr(kw)}, Sx.Wasm.Value.i32{RWP.grow_delta32(kw)}]
  +rhs : Wn.Wasm.Call = Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{4294967295}], s0, cs2, 52n}
  Equal.trans(Wn.Wasm.Call,
    Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), s0, cs2),
    Wn.Wasm.call.stepped(
      Ex.Wasm.step.plain(
        Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(U32.is_ge(np, 2) && U32.is_le(np, Ex.Wasm.limit32(m, None{})), s0),
          0, 2, np, None{}, Mm.Wasm.Bytes.zero{}, Nil{}),
        RWP.grow_rest_code(), [Ex.Wasm.Label{0n, None{}, rt_tail, 0n, Nil{}}], 1n, locs3),
      [caller], cs2, 41n, fs => st => c => Wn.Wasm.call.go(79n, 41n, fx, fs, st, c)),
    rhs,
    RWP.alloc_ge8_grow_step(m, rel, gs, bits, cs2, kw, hfl, hgt),
    (%Equal.sym(Bool, U32.is_ge(np, 2) && U32.is_le(np, Ex.Wasm.limit32(m, None{})), False{}, hin) :
       {Wn.Wasm.call.stepped(
          Ex.Wasm.step.plain(
            Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(_, s0), 0, 2, np, None{}, Mm.Wasm.Bytes.zero{}, Nil{}),
            RWP.grow_rest_code(), [Ex.Wasm.Label{0n, None{}, rt_tail, 0n, Nil{}}], 1n, locs3),
          [caller], cs2, 41n, fs => st => c => Wn.Wasm.call.go(79n, 41n, fx, fs, st, c)) == rhs : Wn.Wasm.Call}
     {==}))

def RWP.alloc_ge8_grow_fail_eng(
  +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  hfl: {In.Int.is_lt_u(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == False{} : Bool},
  hgt: {In.Int.is_gt_u(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)) == True{} : Bool},
  hin: {U32.is_ge(U32.add(2, RWP.grow_delta32(kw)), 2) && U32.is_le(U32.add(2, RWP.grow_delta32(kw)), Ex.Wasm.limit32(m, None{})) == True{} : Bool},
  hgr: {Ex.Wasm.grants(gs) == False{} : Bool}
) -> {Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2) ==
      Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{4294967295}], RWP.store0(List.drop(&2, Bool, gs, 1n), bits), cs2, 52n} : Wn.Wasm.Call}:
  +fx = RWP.fx(m, rel)
  +s0 = RWP.store0(gs, bits)
  +np = U32.add(2, RWP.grow_delta32(kw))
  +slot = Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0))
  +caller : Ex.Wasm.Frame = Ex.Wasm.Frame{RWP.host_alloc_rest_code(), Nil{}, 1n, Nil{},
    [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{RWP.nwords(kw)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}
  +rt_tail : List<&2, Sx.Wasm.Instr> = [Sx.Wasm.Instr.local_get{4}, Sx.Wasm.Instr.global_set{0}, Sx.Wasm.Instr.local_get{2}]
  +locs3 : List<&2, Sx.Wasm.Value> =
    [Sx.Wasm.Value.i64{RWP.nwords(kw)}, Sx.Wasm.Value.i64{slot},
     Sx.Wasm.Value.i64{Rt.Rt.u64(65536, 0)}, Sx.Wasm.Value.i64{RWP.alloc_size(kw)},
     Sx.Wasm.Value.i64{RWP.new_ptr(kw)}, Sx.Wasm.Value.i32{RWP.grow_delta32(kw)}]
  +rhs : Wn.Wasm.Call = Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{4294967295}], RWP.store0(List.drop(&2, Bool, gs, 1n), bits), cs2, 52n}
  Equal.trans(Wn.Wasm.Call,
    Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), s0, cs2),
    Wn.Wasm.call.stepped(
      Ex.Wasm.step.plain(
        Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(U32.is_ge(np, 2) && U32.is_le(np, Ex.Wasm.limit32(m, None{})), s0),
          0, 2, np, None{}, Mm.Wasm.Bytes.zero{}, Nil{}),
        RWP.grow_rest_code(), [Ex.Wasm.Label{0n, None{}, rt_tail, 0n, Nil{}}], 1n, locs3),
      [caller], cs2, 41n, fs => st => c => Wn.Wasm.call.go(79n, 41n, fx, fs, st, c)),
    rhs,
    RWP.alloc_ge8_grow_step(m, rel, gs, bits, cs2, kw, hfl, hgt),
    (%Equal.sym(Bool, U32.is_ge(np, 2) && U32.is_le(np, Ex.Wasm.limit32(m, None{})), True{}, hin) :
       {Wn.Wasm.call.stepped(
          Ex.Wasm.step.plain(
            Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(_, s0), 0, 2, np, None{}, Mm.Wasm.Bytes.zero{}, Nil{}),
            RWP.grow_rest_code(), [Ex.Wasm.Label{0n, None{}, rt_tail, 0n, Nil{}}], 1n, locs3),
          [caller], cs2, 41n, fs => st => c => Wn.Wasm.call.go(79n, 41n, fx, fs, st, c)) == rhs : Wn.Wasm.Call}
     %Equal.sym(Bool, Ex.Wasm.grants(gs), False{}, hgr) :
       {Wn.Wasm.call.stepped(
          Ex.Wasm.step.plain(
            Ex.Wasm.grow32.done((_, RWP.store0(List.drop(&2, Bool, gs, 1n), bits)), 0, 2, np, None{}, Mm.Wasm.Bytes.zero{}, Nil{}),
            RWP.grow_rest_code(), [Ex.Wasm.Label{0n, None{}, rt_tail, 0n, Nil{}}], 1n, locs3),
          [caller], cs2, 41n, fs => st => c => Wn.Wasm.call.go(79n, 41n, fx, fs, st, c)) == rhs : Wn.Wasm.Call}
     {==}))

# Helper: entering host_alloc -> rt_alloc when cs grants calls 1 and 2 (chunked around shr_u 3)
def RWP.host_alloc_to_shr3(
  +f: Nat, +fx: Ex.Wasm.Fixed, +kw: Word(32n), +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs1: List<&2, Nat>
) -> {Wn.Wasm.call.go(5n+f, 0n, fx,
        [Ex.Wasm.Frame{RWP.code_body(RP.RP.code.host_alloc()), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs1) ==
      Wn.Wasm.call.go(f, 5n, fx,
        [Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}}, RWP.host_alloc_after_shr3_code()},
           Nil{}, 1n, [Sx.Wasm.Value.i64{Rt.Rt.u64(3, 0)}, Sx.Wasm.Value.i64{RWP.k_plus_7(kw)}],
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs1) : Wn.Wasm.Call}:
  {==}

def RWP.host_alloc_after_shr3(
  +m: Word(64n), +rel: Ex.Wasm.Relaxed, +kw: Word(32n), +nw: Word(64n),
  +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs1: List<&2, Nat>
) -> {Wn.Wasm.call.go(114n, 6n, RWP.fx(m, rel),
        [Ex.Wasm.Frame{RWP.host_alloc_after_shr3_code(), Nil{}, 1n, [Sx.Wasm.Value.i64{nw}],
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        RWP.store0(gs, bits), cs1) ==
      Wn.Wasm.call.pushed(Wn.Wasm.grants.call(cs1, 2n), RWP.rt_alloc_frames(kw, nw), RWP.store0(gs, bits),
        List.drop(&2, Nat, cs1, 1n), fs => st => c => Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), fs, st, c)) : Wn.Wasm.Call}:
  {==}

def RWP.host_alloc_to_call2(
  +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs: List<&2, Nat>, +kw: Word(32n),
  hg1: {Wn.Wasm.grants.call(cs, 1n) == True{} : Bool}
) -> {Wn.Wasm.invoke(120n, Wn.Wasm.Instance{RWP.fx(m, rel), RWP.store0(gs, bits), cs}, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]) ==
      Wn.Wasm.invoked(Wn.Wasm.call.pushed(Wn.Wasm.grants.call(List.drop(&2, Nat, cs, 1n), 2n),
        RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits),
        List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n),
        fs => st => c => Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), fs, st, c)), RWP.fx(m, rel)) : Wn.Wasm.Invoked}:
  +fx = RWP.fx(m, rel)
  +s0 = RWP.store0(gs, bits)
  +cs1 = List.drop(&2, Nat, cs, 1n)
  +cs2 = List.drop(&2, Nat, cs1, 1n)
  +locs0 : List<&2, Sx.Wasm.Value> = [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]
  +rhs_call : Wn.Wasm.Call = Wn.Wasm.call.pushed(Wn.Wasm.grants.call(cs1, 2n), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), s0, cs2,
    fs => st => c => Wn.Wasm.call.go(111n, 9n, fx, fs, st, c))
  %Equal.sym(Bool, Wn.Wasm.grants.call(cs, 1n), True{}, hg1) :
    {Wn.Wasm.invoked(Wn.Wasm.call.pushed(_,
       [Ex.Wasm.Frame{RWP.code_body(RP.RP.code.host_alloc()), Nil{}, 1n, Nil{}, locs0}],
       s0, cs1, fs => st => c => Wn.Wasm.call.go(120n, 0n, fx, fs, st, c)), fx) == Wn.Wasm.invoked(rhs_call, fx) : Wn.Wasm.Invoked}
  Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, r => Wn.Wasm.invoked(r, fx),
    Wn.Wasm.call.go(120n, 0n, fx, [Ex.Wasm.Frame{RWP.code_body(RP.RP.code.host_alloc()), Nil{}, 1n, Nil{}, locs0}], s0, cs1),
    rhs_call,
    Equal.trans(Wn.Wasm.Call,
      Wn.Wasm.call.go(120n, 0n, fx, [Ex.Wasm.Frame{RWP.code_body(RP.RP.code.host_alloc()), Nil{}, 1n, Nil{}, locs0}], s0, cs1),
      Wn.Wasm.call.go(115n, 5n, fx,
        [Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}}, RWP.host_alloc_after_shr3_code()},
           Nil{}, 1n, [Sx.Wasm.Value.i64{Rt.Rt.u64(3, 0)}, Sx.Wasm.Value.i64{RWP.k_plus_7(kw)}], locs0}], s0, cs1),
      rhs_call,
      RWP.host_alloc_to_shr3(115n, fx, kw, gs, bits, cs1),
      Equal.trans(Wn.Wasm.Call,
        Wn.Wasm.call.go(115n, 5n, fx,
          [Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}}, RWP.host_alloc_after_shr3_code()},
             Nil{}, 1n, [Sx.Wasm.Value.i64{Rt.Rt.u64(3, 0)}, Sx.Wasm.Value.i64{RWP.k_plus_7(kw)}], locs0}], s0, cs1),
        Wn.Wasm.call.go(114n, 6n, fx,
          [Ex.Wasm.Frame{RWP.host_alloc_after_shr3_code(), Nil{}, 1n, [Sx.Wasm.Value.i64{RWP.nwords(kw)}], locs0}], s0, cs1),
        rhs_call,
        RWP.step_binop_shr3(114n, 5n, fx, RWP.host_alloc_after_shr3_code(), Nil{}, 1n, RWP.k_plus_7(kw), Nil{}, locs0, Nil{}, s0, cs1),
        RWP.host_alloc_after_shr3(m, rel, kw, RWP.nwords(kw), gs, bits, cs1))))

def RWP.host_alloc_enter(
  +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs: List<&2, Nat>, +kw: Word(32n),
  hg1: {Wn.Wasm.grants.call(cs, 1n) == True{} : Bool},
  hg2: {Wn.Wasm.grants.call(List.drop(&2, Nat, cs, 1n), 2n) == True{} : Bool}
) -> {Wn.Wasm.invoke(120n, Wn.Wasm.Instance{RWP.fx(m, rel), RWP.store0(gs, bits), cs}, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]) ==
      Wn.Wasm.invoked(Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits),
        List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n)), RWP.fx(m, rel)) : Wn.Wasm.Invoked}:
  +fx = RWP.fx(m, rel)
  +s0 = RWP.store0(gs, bits)
  +cs1 = List.drop(&2, Nat, cs, 1n)
  +cs2 = List.drop(&2, Nat, cs1, 1n)
  +rhs : Wn.Wasm.Invoked = Wn.Wasm.invoked(Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), s0, cs2), fx)
  Equal.trans(Wn.Wasm.Invoked,
    Wn.Wasm.invoke(120n, Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]),
    Wn.Wasm.invoked(Wn.Wasm.call.pushed(Wn.Wasm.grants.call(cs1, 2n), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), s0, cs2,
      fs => st => c => Wn.Wasm.call.go(111n, 9n, fx, fs, st, c)), fx),
    rhs,
    RWP.host_alloc_to_call2(m, rel, gs, bits, cs, kw, hg1),
    (%Equal.sym(Bool, Wn.Wasm.grants.call(cs1, 2n), True{}, hg2) :
       {Wn.Wasm.invoked(Wn.Wasm.call.pushed(_, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), s0, cs2,
          fs => st => c => Wn.Wasm.call.go(111n, 9n, fx, fs, st, c)), fx) == rhs : Wn.Wasm.Invoked}
     {==}))

def RWP.host_alloc_oos1(
  +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs: List<&2, Nat>, +kw: Word(32n), +i: List<&2, Word(8n)>,
  hg1: {Wn.Wasm.grants.call(cs, 1n) == False{} : Bool}
) -> {Wn.Wasm.run.alloced(
        Wn.Wasm.invoke(120n, Wn.Wasm.Instance{RWP.fx(m, rel), RWP.store0(gs, bits), cs}, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]),
        120n, U32{kw}, i) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome}:
  +fx = RWP.fx(m, rel)
  +s0 = RWP.store0(gs, bits)
  +cs1 = List.drop(&2, Nat, cs, 1n)
  %Equal.sym(Bool, Wn.Wasm.grants.call(cs, 1n), False{}, hg1) :
    {Wn.Wasm.run.alloced(Wn.Wasm.invoked(Wn.Wasm.call.pushed(_,
       [Ex.Wasm.Frame{RWP.code_body(RP.RP.code.host_alloc()), Nil{}, 1n, Nil{},
          [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
       s0, cs1, fs => st => c => Wn.Wasm.call.go(120n, 0n, fx, fs, st, c)), fx), 120n, U32{kw}, i) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome}
  {==}

def RWP.host_alloc_oos2(
  +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs: List<&2, Nat>, +kw: Word(32n), +i: List<&2, Word(8n)>,
  hg1: {Wn.Wasm.grants.call(cs, 1n) == True{} : Bool},
  hg2: {Wn.Wasm.grants.call(List.drop(&2, Nat, cs, 1n), 2n) == False{} : Bool}
) -> {Wn.Wasm.run.alloced(
        Wn.Wasm.invoke(120n, Wn.Wasm.Instance{RWP.fx(m, rel), RWP.store0(gs, bits), cs}, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]),
        120n, U32{kw}, i) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome}:
  +fx = RWP.fx(m, rel)
  +s0 = RWP.store0(gs, bits)
  +cs1 = List.drop(&2, Nat, cs, 1n)
  +cs2 = List.drop(&2, Nat, cs1, 1n)
  %Equal.sym(Wn.Wasm.Invoked,
    Wn.Wasm.invoke(120n, Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]),
    Wn.Wasm.invoked(Wn.Wasm.call.pushed(Wn.Wasm.grants.call(cs1, 2n), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), s0, cs2,
      fs => st => c => Wn.Wasm.call.go(111n, 9n, fx, fs, st, c)), fx),
    RWP.host_alloc_to_call2(m, rel, gs, bits, cs, kw, hg1)) :
    {Wn.Wasm.run.alloced(_, 120n, U32{kw}, i) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome}
  %Equal.sym(Bool, Wn.Wasm.grants.call(cs1, 2n), False{}, hg2) :
    {Wn.Wasm.run.alloced(Wn.Wasm.invoked(Wn.Wasm.call.pushed(_, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), s0, cs2,
       fs => st => c => Wn.Wasm.call.go(111n, 9n, fx, fs, st, c)), fx), 120n, U32{kw}, i) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome}
  {==}


# Section 6: Main Theorems (id_run_120, id_no_other_failure, id_sound, id_in_subset, id_enough_memory)
# ----------------------------------------------------------------------------------------------------

# Abstract decode+validate elimination (prevents Lean 4 from evaluating decode/valid on concrete bytes)
def RWP.run_of_decoded(
  +f: Nat, +w: List<&2, Word(8n)>, +mod: Sx.Wasm.Module, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine,
  hdec: {Dc.Wasm.decode.module(w) == Some{mod} : Maybe<&2, Sx.Wasm.Module>},
  hval: {Vd.Wasm.valid.module(mod) == True{} : Bool}
) -> {Wn.Wasm.run(f, w, i, eng) == Wn.Wasm.run.made(f, Wn.Wasm.instantiate.valid(True{}, f, mod, eng), i) : Wn.Wasm.Outcome}:
  %Equal.sym(Maybe<&2, Sx.Wasm.Module>, Dc.Wasm.decode.module(w), Some{mod}, hdec) :
    {Wn.Wasm.run.made(f, Wn.Wasm.instantiate.decoded(f, _, eng), i) ==
     Wn.Wasm.run.made(f, Wn.Wasm.instantiate.valid(True{}, f, mod, eng), i) : Wn.Wasm.Outcome}
  %Equal.sym(Bool, Vd.Wasm.valid.module(mod), True{}, hval) :
    {Wn.Wasm.run.made(f, Wn.Wasm.instantiate.valid(_, f, mod, eng), i) ==
     Wn.Wasm.run.made(f, Wn.Wasm.instantiate.valid(True{}, f, mod, eng), i) : Wn.Wasm.Outcome}
  {==}

def RWP.run_id_decoded(
  +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine
) -> {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng) ==
      Wn.Wasm.run.made(f, Wn.Wasm.instantiate.valid(True{}, f, RWP.mod(), eng), i) : Wn.Wasm.Outcome}:
  Equal.trans(Wn.Wasm.Outcome,
    Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng),
    Wn.Wasm.run.made(f, Wn.Wasm.instantiate.valid(True{}, f, RP.RP.linked_module(RP.RP.code.id_entry()), eng), i),
    Wn.Wasm.run.made(f, Wn.Wasm.instantiate.valid(True{}, f, RWP.mod(), eng), i),
    RWP.run_of_decoded(f, RP.RP.id_module_bytes(), RP.RP.linked_module(RP.RP.code.id_entry()), i, eng,
      RP.RP.decode_id_module(), RP.RP.valid_id_module()),
    Equal.cong(Sx.Wasm.Module, Wn.Wasm.Outcome,
      mod => Wn.Wasm.run.made(f, Wn.Wasm.instantiate.valid(True{}, f, mod, eng), i),
      RP.RP.linked_module(RP.RP.code.id_entry()), RWP.mod(), {==}))

# 6a. Complete classification of Wasm.run at fixed fuel 120n

def RWP.id_run_120.grow_gr(
  gr: Bool,
  +i: List<&2, Word(8n)>, +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  +hlen: {List.length(&2, Word(8n), i) == Word.to_nat(32n, kw) : Nat},
  hfl: {In.Int.is_lt_u(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == False{} : Bool},
  +hgt: {In.Int.is_gt_u(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)) == True{} : Bool},
  +hin: {U32.is_ge(U32.add(2, RWP.grow_delta32(kw)), 2) && U32.is_le(U32.add(2, RWP.grow_delta32(kw)), Ex.Wasm.limit32(m, None{})) == True{} : Bool},
  hgr: {Ex.Wasm.grants(gs) == gr : Bool}
) -> RWP.Safe(Wn.Wasm.run.alloced(
       Wn.Wasm.invoked(Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2), RWP.fx(m, rel)),
       120n, U32{kw}, i), i):
  match gr:
    case False{}:
      +fx = RWP.fx(m, rel)
      Inr{Inl{
        (%Equal.sym(Wn.Wasm.Call,
            Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2),
            Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{4294967295}], RWP.store0(List.drop(&2, Bool, gs, 1n), bits), cs2, 52n},
            RWP.alloc_ge8_grow_fail_eng(m, rel, gs, bits, cs2, kw, hfl, hgt, hin, hgr)) :
           {Wn.Wasm.run.alloced(Wn.Wasm.invoked(_, fx), 120n, U32{kw}, i) == Wn.Wasm.Outcome.out_of_memory{} : Wn.Wasm.Outcome}
         {==})}}
    case True{}:
      +fx = RWP.fx(m, rel)
      +np = U32.add(2, RWP.grow_delta32(kw))
      +lim = Ex.Wasm.limit32(m, None{})
      +hge2 : {U32.is_ge(np, 2) == True{} : Bool} = RWP.and_fst(U32.is_ge(np, 2), U32.is_le(np, lim), hin)
      +hle_lim : {U32.is_le(np, lim) == True{} : Bool} = RWP.and_snd(U32.is_ge(np, 2), U32.is_le(np, lim), hin)
      +hle65 : {U32.is_le(np, 65536) == True{} : Bool} = RWP.u32_le_trans(np, lim, 65536, hle_lim, RWP.limit32_le_65536(m))
      +hnp_cov : {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, U32.to_nat(np))) == True{} : Bool} =
        Pair.snd({U32.is_ge(np, 2) == True{} : Bool},
          {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, U32.to_nat(np))) == True{} : Bool},
          Pair.snd({U32.to_nat(np) == Nat.add(2n, WWr.hn(16n, Nat.add(Word.to_nat(64n, Word.sub(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0))), RWP.C65535()))) : Nat},
            Pair({U32.is_ge(np, 2) == True{} : Bool},
                 {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, U32.to_nat(np))) == True{} : Bool}),
            RWP.grow_delta_spec(kw, hgt)))
      +hcov : {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), WWr.dn(16n, U32.to_nat(np))) == True{} : Bool} =
        RWP.le_trans(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, U32.to_nat(np)),
          RWP.new_ptr_ge(kw), hnp_cov)
      %Equal.sym(Wn.Wasm.Call,
        Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2),
        Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
          RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(np), None{}, Mm.Wasm.Bytes.zero{}},
            RWP.new_ptr(kw), RWP.g1_after_grow(kw), Rt.Rt.u64(0, 0), 0, List.drop(&2, Bool, gs, 1n), bits), cs2, 66n},
        RWP.alloc_ge8_grow_ok(m, rel, gs, bits, cs2, kw, hfl, hgt, hin, hgr)) :
        RWP.Safe(Wn.Wasm.run.alloced(Wn.Wasm.invoked(_, fx), 120n, U32{kw}, i), i)
      RWP.after_alloc_any(34n, m, rel, np, Mm.Wasm.Bytes.zero{}, RWP.new_ptr(kw), RWP.g1_after_grow(kw), Rt.Rt.u64(0, 0), 0,
        List.drop(&2, Bool, gs, 1n), bits, cs2, kw, i, hge2, hle65, hcov, hlen)

def RWP.id_run_120.grow_in(
  inb: Bool,
  +i: List<&2, Word(8n)>, +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  +hlen: {List.length(&2, Word(8n), i) == Word.to_nat(32n, kw) : Nat},
  hfl: {In.Int.is_lt_u(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == False{} : Bool},
  +hgt: {In.Int.is_gt_u(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)) == True{} : Bool},
  hin: {U32.is_ge(U32.add(2, RWP.grow_delta32(kw)), 2) && U32.is_le(U32.add(2, RWP.grow_delta32(kw)), Ex.Wasm.limit32(m, None{})) == inb : Bool}
) -> RWP.Safe(Wn.Wasm.run.alloced(
       Wn.Wasm.invoked(Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2), RWP.fx(m, rel)),
       120n, U32{kw}, i), i):
  match inb:
    case False{}:
      +fx = RWP.fx(m, rel)
      Inr{Inl{
        (%Equal.sym(Wn.Wasm.Call,
            Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2),
            Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{4294967295}], RWP.store0(gs, bits), cs2, 52n},
            RWP.alloc_ge8_grow_fail_lim(m, rel, gs, bits, cs2, kw, hfl, hgt, hin)) :
           {Wn.Wasm.run.alloced(Wn.Wasm.invoked(_, fx), 120n, U32{kw}, i) == Wn.Wasm.Outcome.out_of_memory{} : Wn.Wasm.Outcome}
         {==})}}
    case True{}:
      RWP.id_run_120.grow_gr(Ex.Wasm.grants(gs), i, m, rel, gs, bits, cs2, kw, hlen, hfl, hgt, hin, {==})

def RWP.id_run_120.gt(
  gtb: Bool,
  +i: List<&2, Word(8n)>, +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  +hlen: {List.length(&2, Word(8n), i) == Word.to_nat(32n, kw) : Nat},
  hfl: {In.Int.is_lt_u(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == False{} : Bool},
  +hgt: {In.Int.is_gt_u(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)) == gtb : Bool}
) -> RWP.Safe(Wn.Wasm.run.alloced(
       Wn.Wasm.invoked(Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2), RWP.fx(m, rel)),
       120n, U32{kw}, i), i):
  match gtb:
    case False{}:
      +fx = RWP.fx(m, rel)
      +hnp_le : {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), RWP.C131072()) == True{} : Bool} =
        RWP.not_gt_131_to_le(RWP.new_ptr(kw), hgt)
      +hcov : {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), RWP.C131072()) == True{} : Bool} =
        RWP.le_trans(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), Word.to_nat(64n, RWP.new_ptr(kw)), RWP.C131072(), RWP.new_ptr_ge(kw), hnp_le)
      %Equal.sym(Wn.Wasm.Call,
        Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2),
        Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
          RWP.store(RWP.mem0(), RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits), cs2, 45n},
        RWP.alloc_ge8_nogrow(m, rel, gs, bits, cs2, kw, hfl, hgt)) :
        RWP.Safe(Wn.Wasm.run.alloced(Wn.Wasm.invoked(_, fx), 120n, U32{kw}, i), i)
      RWP.after_alloc_any(55n, m, rel, 2, Mm.Wasm.Bytes.zero{}, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0,
        gs, bits, cs2, kw, i, {==}, {==}, hcov, hlen)
    case True{}:
      +np = U32.add(2, RWP.grow_delta32(kw))
      RWP.id_run_120.grow_in(U32.is_ge(np, 2) && U32.is_le(np, Ex.Wasm.limit32(m, None{})),
        i, m, rel, gs, bits, cs2, kw, hlen, hfl, hgt, {==})

def RWP.id_run_120.fl(
  flb: Bool,
  +i: List<&2, Word(8n)>, +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  +hlen: {List.length(&2, Word(8n), i) == Word.to_nat(32n, kw) : Nat},
  +hfl: {In.Int.is_lt_u(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == flb : Bool}
) -> RWP.Safe(Wn.Wasm.run.alloced(
       Wn.Wasm.invoked(Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2), RWP.fx(m, rel)),
       120n, U32{kw}, i), i):
  match flb:
    case True{}:
      +fx = RWP.fx(m, rel)
      +hexec = Pair.fst(
        {Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2) ==
         Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
           RWP.store(RWP.mem0(), RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits), cs2, 58n} : Wn.Wasm.Call},
        {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), RWP.C131072()) == True{} : Bool},
        RWP.alloc_lt8(m, rel, gs, bits, cs2, kw, hfl))
      +hcov = Pair.snd(
        {Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2) ==
         Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
           RWP.store(RWP.mem0(), RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits), cs2, 58n} : Wn.Wasm.Call},
        {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), RWP.C131072()) == True{} : Bool},
        RWP.alloc_lt8(m, rel, gs, bits, cs2, kw, hfl))
      %Equal.sym(Wn.Wasm.Call,
        Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2),
        Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
          RWP.store(RWP.mem0(), RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, gs, bits), cs2, 58n},
        hexec) :
        RWP.Safe(Wn.Wasm.run.alloced(Wn.Wasm.invoked(_, fx), 120n, U32{kw}, i), i)
      RWP.after_alloc_any(42n, m, rel, 2, Mm.Wasm.Bytes.zero{}, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0,
        gs, bits, cs2, kw, i, {==}, {==}, hcov, hlen)
    case False{}:
      RWP.id_run_120.gt(In.Int.is_gt_u(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)),
        i, m, rel, gs, bits, cs2, kw, hlen, hfl, {==})

def RWP.id_run_120.g2(
  g2b: Bool,
  +i: List<&2, Word(8n)>, +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs: List<&2, Nat>, +kw: Word(32n),
  +hlen: {List.length(&2, Word(8n), i) == Word.to_nat(32n, kw) : Nat},
  hg1: {Wn.Wasm.grants.call(cs, 1n) == True{} : Bool},
  hg2: {Wn.Wasm.grants.call(List.drop(&2, Nat, cs, 1n), 2n) == g2b : Bool}
) -> RWP.Safe(Wn.Wasm.run.alloced(
       Wn.Wasm.invoke(120n, Wn.Wasm.Instance{RWP.fx(m, rel), RWP.store0(gs, bits), cs}, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]),
       120n, U32{kw}, i), i):
  match g2b:
    case False{}:
      Inr{Inr{Inl{RWP.host_alloc_oos2(m, rel, gs, bits, cs, kw, i, hg1, hg2)}}}
    case True{}:
      +fx = RWP.fx(m, rel)
      +cs2 = List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n)
      %Equal.sym(Wn.Wasm.Invoked,
        Wn.Wasm.invoke(120n, Wn.Wasm.Instance{fx, RWP.store0(gs, bits), cs}, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]),
        Wn.Wasm.invoked(Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0(gs, bits), cs2), fx),
        RWP.host_alloc_enter(m, rel, gs, bits, cs, kw, hg1, hg2)) :
        RWP.Safe(Wn.Wasm.run.alloced(_, 120n, U32{kw}, i), i)
      RWP.id_run_120.fl(In.Int.is_lt_u(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)),
        i, m, rel, gs, bits, cs2, kw, hlen, {==})

def RWP.id_run_120.g1(
  g1b: Bool,
  +i: List<&2, Word(8n)>, +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs: List<&2, Nat>, +kw: Word(32n),
  +hlen: {List.length(&2, Word(8n), i) == Word.to_nat(32n, kw) : Nat},
  hg1: {Wn.Wasm.grants.call(cs, 1n) == g1b : Bool}
) -> RWP.Safe(Wn.Wasm.run.alloced(
       Wn.Wasm.invoke(120n, Wn.Wasm.Instance{RWP.fx(m, rel), RWP.store0(gs, bits), cs}, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]),
       120n, U32{kw}, i), i):
  match g1b:
    case False{}:
      Inr{Inr{Inl{RWP.host_alloc_oos1(m, rel, gs, bits, cs, kw, i, hg1)}}}
    case True{}:
      RWP.id_run_120.g2(Wn.Wasm.grants.call(List.drop(&2, Nat, cs, 1n), 2n), i, m, rel, gs, bits, cs, kw, hlen, hg1, {==})

def RWP.id_run_120.sized(
  len: Maybe<&2, U32>,
  +i: List<&2, Word(8n)>, +m: Word(64n), +rel: Ex.Wasm.Relaxed, +gs: List<&2, Bool>, +bits: List<&2, Bool>, +cs: List<&2, Nat>,
  elen: {Wn.Wasm.length32(i) == len : Maybe<&2, U32>}
) -> RWP.Safe(Wn.Wasm.run.sized(len, 120n, Wn.Wasm.Instance{RWP.fx(m, rel), RWP.store0(gs, bits), cs}, i), i):
  match len:
    case None{}: Inr{Inl{{==}}}
    case Some{U32{+kw}}:
      +hlen : {List.length(&2, Word(8n), i) == Word.to_nat(32n, kw) : Nat} = RWP.len32_some(i, U32{kw}, elen)
      RWP.id_run_120.g1(Wn.Wasm.grants.call(cs, 1n), i, m, rel, gs, bits, cs, kw, hlen, {==})

def RWP.id_run_120.relaxed(
  rb: Ex.Wasm.Relaxed & List<&2, Bool>,
  +i: List<&2, Word(8n)>, +m: Word(64n), +gs: List<&2, Bool>, +cs: List<&2, Nat>
) -> RWP.Safe(Wn.Wasm.run.made(120n, Wn.Wasm.instantiate.relaxed(rb, 120n, RWP.mod(), [RWP.mem0()], m, gs, cs), i), i):
  (rel, bits) = rb
  RWP.id_run_120.sized(Wn.Wasm.length32(i), i, m, rel, gs, bits, cs, {==})

def RWP.id_run_120.mem_ok(
  ok: Bool,
  +i: List<&2, Word(8n)>, +m: Word(64n), +gs: List<&2, Bool>, +cs: List<&2, Nat>, +x: List<&2, Bool>
) -> RWP.Safe(Wn.Wasm.run.made(120n,
       Wn.Wasm.instantiate.sized(Wn.Wasm.mems.if(ok, RWP.mem0(), u => Some{Nil{}}),
         120n, RWP.mod(), m, gs, cs, Wn.Wasm.relaxed(Ex.Wasm.bits(11n, x))), i), i):
  match ok:
    case False{}: Inr{Inl{{==}}}
    case True{}: RWP.id_run_120.relaxed(Wn.Wasm.relaxed(Ex.Wasm.bits(11n, x)), i, m, gs, cs)

def RWP.id_run_120(
  +i: List<&2, Word(8n)>, +m: Word(64n), +gs: List<&2, Bool>, +a: Bool, +cs: List<&2, Nat>, +x: List<&2, Bool>
) -> RWP.Safe(Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, gs, a, cs, x}), i):
  match a:
    case False{}:
      %Equal.sym(Wn.Wasm.Outcome,
        Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, gs, False{}, cs, x}),
        Wn.Wasm.run.made(120n, Wn.Wasm.instantiate.valid(True{}, 120n, RWP.mod(), Wn.Wasm.Engine{m, gs, False{}, cs, x}), i),
        RWP.run_id_decoded(120n, i, Wn.Wasm.Engine{m, gs, False{}, cs, x})) : RWP.Safe(_, i)
      Inr{Inr{Inr{{==}}}}
    case True{}:
      %Equal.sym(Wn.Wasm.Outcome,
        Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, gs, True{}, cs, x}),
        Wn.Wasm.run.made(120n, Wn.Wasm.instantiate.valid(True{}, 120n, RWP.mod(), Wn.Wasm.Engine{m, gs, True{}, cs, x}), i),
        RWP.run_id_decoded(120n, i, Wn.Wasm.Engine{m, gs, True{}, cs, x})) : RWP.Safe(_, i)
      RWP.id_run_120.mem_ok(Cmp.is_le(Word.cmp(64n, Rt.Rt.u64(2, 0), m)), i, m, gs, cs, x)

# 6b. Theorem 2: RWP.id_no_other_failure
def RWP.id_no_other_failure(
  +i: List<&2, Word(8n)>, +m: Word(64n)
) -> &f:Nat -> @+gs:List<&2, Bool> -> @+a:Bool -> @+cs:List<&2, Nat> -> @+x:List<&2, Bool> ->
  Or({Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome},
    Or({Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_memory{} : Wn.Wasm.Outcome},
      Or({Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.out_of_stack{} : Wn.Wasm.Outcome},
        {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.Outcome.refused{} : Wn.Wasm.Outcome}))):
  (120n, gs => a => cs => x => RWP.id_run_120(i, m, gs, a, cs, x))

# 6c. Theorem 1: RWP.id_sound (for ALL f: Nat, i, eng, o)
def RWP.safe_eq_result(
  +r: Wn.Wasm.Outcome, +i: List<&2, Word(8n)>, +o: List<&2, Word(8n)>,
  hs: RWP.Safe(r, i),
  ho: {r == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}
) -> {o == i : List<&2, Word(8n)>}:
  match hs:
    case Inl{hi}:
      RWP.result_inj(o, i, Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.Outcome.result{o}, r, Wn.Wasm.Outcome.result{i},
        Equal.sym(Wn.Wasm.Outcome, r, Wn.Wasm.Outcome.result{o}, ho), hi))
    case Inr{Inl{hm}}:
      RWP.outcome_disj({o == i : List<&2, Word(8n)>}, Wn.Wasm.Outcome.result{o}, Wn.Wasm.Outcome.out_of_memory{},
        Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.Outcome.result{o}, r, Wn.Wasm.Outcome.out_of_memory{},
          Equal.sym(Wn.Wasm.Outcome, r, Wn.Wasm.Outcome.result{o}, ho), hm), {==})
    case Inr{Inr{Inl{hs2}}}:
      RWP.outcome_disj({o == i : List<&2, Word(8n)>}, Wn.Wasm.Outcome.result{o}, Wn.Wasm.Outcome.out_of_stack{},
        Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.Outcome.result{o}, r, Wn.Wasm.Outcome.out_of_stack{},
          Equal.sym(Wn.Wasm.Outcome, r, Wn.Wasm.Outcome.result{o}, ho), hs2), {==})
    case Inr{Inr{Inr{hr}}}:
      RWP.outcome_disj({o == i : List<&2, Word(8n)>}, Wn.Wasm.Outcome.result{o}, Wn.Wasm.Outcome.refused{},
        Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.Outcome.result{o}, r, Wn.Wasm.Outcome.refused{},
          Equal.sym(Wn.Wasm.Outcome, r, Wn.Wasm.Outcome.result{o}, ho), hr), {==})

def RWP.safe_ne_not_done(
  +r: Wn.Wasm.Outcome, +i: List<&2, Word(8n)>,
  hs: RWP.Safe(r, i),
  hnd: {r == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome}
) -> Empty:
  match hs:
    case Inl{hi}:
      RWP.outcome_disj(Empty, Wn.Wasm.Outcome.result{i}, Wn.Wasm.Outcome.not_done{},
        Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.Outcome.result{i}, r, Wn.Wasm.Outcome.not_done{},
          Equal.sym(Wn.Wasm.Outcome, r, Wn.Wasm.Outcome.result{i}, hi), hnd), {==})
    case Inr{Inl{hm}}:
      RWP.outcome_disj(Empty, Wn.Wasm.Outcome.out_of_memory{}, Wn.Wasm.Outcome.not_done{},
        Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.Outcome.out_of_memory{}, r, Wn.Wasm.Outcome.not_done{},
          Equal.sym(Wn.Wasm.Outcome, r, Wn.Wasm.Outcome.out_of_memory{}, hm), hnd), {==})
    case Inr{Inr{Inl{hs2}}}:
      RWP.outcome_disj(Empty, Wn.Wasm.Outcome.out_of_stack{}, Wn.Wasm.Outcome.not_done{},
        Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.Outcome.out_of_stack{}, r, Wn.Wasm.Outcome.not_done{},
          Equal.sym(Wn.Wasm.Outcome, r, Wn.Wasm.Outcome.out_of_stack{}, hs2), hnd), {==})
    case Inr{Inr{Inr{hr}}}:
      RWP.outcome_disj(Empty, Wn.Wasm.Outcome.refused{}, Wn.Wasm.Outcome.not_done{},
        Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.Outcome.refused{}, r, Wn.Wasm.Outcome.not_done{},
          Equal.sym(Wn.Wasm.Outcome, r, Wn.Wasm.Outcome.refused{}, hr), hnd), {==})

def RWP.id_sound.mono_le(
  +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine, +o: List<&2, Word(8n)>,
  e: {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome},
  hs: RWP.Safe(Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng), i),
  hm: Or({Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
         {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng) == Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng) : Wn.Wasm.Outcome})
) -> {o == i : List<&2, Word(8n)>}:
  match hm:
    case Inl{hnd}:
      RWP.outcome_disj({o == i : List<&2, Word(8n)>}, Wn.Wasm.Outcome.result{o}, Wn.Wasm.Outcome.not_done{},
        Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.Outcome.result{o}, Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng), Wn.Wasm.Outcome.not_done{},
          Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng), Wn.Wasm.Outcome.result{o}, e), hnd), {==})
    case Inr{heq}:
      RWP.safe_eq_result(Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng), i, o, hs,
        Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng),
          Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng), Wn.Wasm.Outcome.result{o},
          Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng), Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng), heq), e))

def RWP.id_sound.mono_ge(
  +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine, +o: List<&2, Word(8n)>,
  e: {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome},
  hs: RWP.Safe(Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng), i),
  hm: Or({Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
         {Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng) == Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng) : Wn.Wasm.Outcome})
) -> {o == i : List<&2, Word(8n)>}:
  match hm:
    case Inl{hnd}:
      Empty.absurd({o == i : List<&2, Word(8n)>}, RWP.safe_ne_not_done(Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng), i, hs, hnd))
    case Inr{heq}:
      RWP.safe_eq_result(Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng), i, o, hs,
        Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng),
          Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng), Wn.Wasm.Outcome.result{o}, heq, e))

def RWP.id_sound.cmp(
  le: Bool, +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine, +o: List<&2, Word(8n)>,
  ele: {Nat.is_le(f, 120n) == le : Bool},
  e: {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome},
  hs: RWP.Safe(Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng), i)
) -> {o == i : List<&2, Word(8n)>}:
  match le:
    case True{}:
      RWP.id_sound.mono_le(f, i, eng, o, e, hs,
        RWP.run_nostart_mono(f, 120n, RP.RP.id_module_bytes(), RWP.mod(), i, eng, RP.RP.decode_id_module(), {==}, ele))
    case False{}:
      RWP.id_sound.mono_ge(f, i, eng, o, e, hs,
        RWP.run_nostart_mono(120n, f, RP.RP.id_module_bytes(), RWP.mod(), i, eng, RP.RP.decode_id_module(), {==}, RWP.le_total_false(f, 120n, ele)))

def RWP.id_sound(
  +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine, +o: List<&2, Word(8n)>,
  e: {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng) == Wn.Wasm.Outcome.result{o} : Wn.Wasm.Outcome}
) -> {o == i : List<&2, Word(8n)>}:
  match eng:
    case Wn.Wasm.Engine{+m, +gs, +a, +cs, +x}:
      RWP.id_sound.cmp(Nat.is_le(f, 120n), f, i, Wn.Wasm.Engine{m, gs, a, cs, x}, o, {==}, e, RWP.id_run_120(i, m, gs, a, cs, x))

# 6d. Bonus: RWP.id_in_subset (never returns unsupported{} for any fuel/input/engine)
def RWP.safe_ne_unsupported(
  +r: Wn.Wasm.Outcome, +i: List<&2, Word(8n)>,
  hs: RWP.Safe(r, i),
  hu: {r == Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}
) -> Empty:
  match hs:
    case Inl{hi}:
      RWP.outcome_disj(Empty, Wn.Wasm.Outcome.result{i}, Wn.Wasm.Outcome.unsupported{},
        Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.Outcome.result{i}, r, Wn.Wasm.Outcome.unsupported{},
          Equal.sym(Wn.Wasm.Outcome, r, Wn.Wasm.Outcome.result{i}, hi), hu), {==})
    case Inr{Inl{hm}}:
      RWP.outcome_disj(Empty, Wn.Wasm.Outcome.out_of_memory{}, Wn.Wasm.Outcome.unsupported{},
        Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.Outcome.out_of_memory{}, r, Wn.Wasm.Outcome.unsupported{},
          Equal.sym(Wn.Wasm.Outcome, r, Wn.Wasm.Outcome.out_of_memory{}, hm), hu), {==})
    case Inr{Inr{Inl{hs2}}}:
      RWP.outcome_disj(Empty, Wn.Wasm.Outcome.out_of_stack{}, Wn.Wasm.Outcome.unsupported{},
        Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.Outcome.out_of_stack{}, r, Wn.Wasm.Outcome.unsupported{},
          Equal.sym(Wn.Wasm.Outcome, r, Wn.Wasm.Outcome.out_of_stack{}, hs2), hu), {==})
    case Inr{Inr{Inr{hr}}}:
      RWP.outcome_disj(Empty, Wn.Wasm.Outcome.refused{}, Wn.Wasm.Outcome.unsupported{},
        Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.Outcome.refused{}, r, Wn.Wasm.Outcome.unsupported{},
          Equal.sym(Wn.Wasm.Outcome, r, Wn.Wasm.Outcome.refused{}, hr), hu), {==})

def RWP.id_in_subset.mono_le(
  +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine,
  hs: RWP.Safe(Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng), i),
  hu: {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng) == Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome},
  hm: Or({Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
         {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng) == Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng) : Wn.Wasm.Outcome})
) -> Empty:
  match hm:
    case Inl{hnd}:
      RWP.outcome_disj(Empty, Wn.Wasm.Outcome.unsupported{}, Wn.Wasm.Outcome.not_done{},
        Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.Outcome.unsupported{}, Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng), Wn.Wasm.Outcome.not_done{},
          Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng), Wn.Wasm.Outcome.unsupported{}, hu), hnd), {==})
    case Inr{heq}:
      RWP.safe_ne_unsupported(Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng), i, hs,
        Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng),
          Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng), Wn.Wasm.Outcome.unsupported{},
          Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng), Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng), heq), hu))

def RWP.id_in_subset.mono_ge(
  +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine,
  hs: RWP.Safe(Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng), i),
  hu: {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng) == Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome},
  hm: Or({Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng) == Wn.Wasm.Outcome.not_done{} : Wn.Wasm.Outcome},
         {Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng) == Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng) : Wn.Wasm.Outcome})
) -> Empty:
  match hm:
    case Inl{hnd}:
      RWP.safe_ne_not_done(Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng), i, hs, hnd)
    case Inr{heq}:
      RWP.safe_ne_unsupported(Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng), i, hs,
        Equal.trans(Wn.Wasm.Outcome, Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng),
          Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng), Wn.Wasm.Outcome.unsupported{}, heq, hu))

def RWP.id_in_subset.cmp(
  le: Bool, +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine,
  ele: {Nat.is_le(f, 120n) == le : Bool},
  hs: RWP.Safe(Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, eng), i),
  hu: {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng) == Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}
) -> Empty:
  match le:
    case True{}:
      RWP.id_in_subset.mono_le(f, i, eng, hs, hu,
        RWP.run_nostart_mono(f, 120n, RP.RP.id_module_bytes(), RWP.mod(), i, eng, RP.RP.decode_id_module(), {==}, ele))
    case False{}:
      RWP.id_in_subset.mono_ge(f, i, eng, hs, hu,
        RWP.run_nostart_mono(120n, f, RP.RP.id_module_bytes(), RWP.mod(), i, eng, RP.RP.decode_id_module(), {==}, RWP.le_total_false(f, 120n, ele)))

def RWP.id_in_subset(
  +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine
) -> {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match eng:
    case Wn.Wasm.Engine{+m, +gs, +a, +cs, +x}:
      hu => RWP.id_in_subset.cmp(Nat.is_le(f, 120n), f, i, Wn.Wasm.Engine{m, gs, a, cs, x}, {==}, RWP.id_run_120(i, m, gs, a, cs, x), hu)

# 6e. Theorem 3: RWP.id_enough_memory_mem, RWP.id_enough_memory, RWP.id_enough_memory_gives

def RWP.min_le_l(a: Nat, b: Nat) -> {Nat.is_le(Nat.min(a, b), a) == True{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: RWP.min_le_l(ap, bp)

def RWP.len32_go_none_ge.if(
  z: Bool, a: U32, +rest: List<&2, Word(8n)>, +T: Nat,
  +hones: {1n+Word.to_nat(32n, WWr.ones(32n)) == T : Nat},
  ez: {U32.is_eq(a, 4294967295) == z : Bool},
  h: {Wn.Wasm.length32.if(z, u => Wn.Wasm.length32.go(rest, U32.inc(a))) == None{} : Maybe<&2, U32>},
  ih: @+c: U32 -> {Wn.Wasm.length32.go(rest, c) == None{} : Maybe<&2, U32>} -> {Nat.is_le(T, Nat.add(U32.to_nat(c), List.length(&2, Word(8n), rest))) == True{} : Bool}
) -> {Nat.is_le(T, Nat.add(U32.to_nat(a), 1n+List.length(&2, Word(8n), rest))) == True{} : Bool}:
  match z:
    case True{}:
      match a:
        case U32{+aw}:
          +hT : {1n+Word.to_nat(32n, aw) == T : Nat} =
            Equal.trans(Nat, 1n+Word.to_nat(32n, aw), 1n+Word.to_nat(32n, WWr.ones(32n)), T,
              Equal.cong(Word(32n), Nat, w => 1n+Word.to_nat(32n, w), aw, WWr.ones(32n), WF.Word.cmp_eq(32n, aw, WWr.ones(32n), ez)),
              hones)
          %hT : {Nat.is_le(_, Nat.add(Word.to_nat(32n, aw), 1n+List.length(&2, Word(8n), rest))) == True{} : Bool}
          %Equal.sym(Nat, Nat.add(Word.to_nat(32n, aw), 1n+List.length(&2, Word(8n), rest)), 1n+Nat.add(Word.to_nat(32n, aw), List.length(&2, Word(8n), rest)),
             WA.add.succ(Word.to_nat(32n, aw), List.length(&2, Word(8n), rest))) : {Nat.is_le(1n+Word.to_nat(32n, aw), _) == True{} : Bool}
          RWP.le_add_r(Word.to_nat(32n, aw), List.length(&2, Word(8n), rest))
    case False{}:
      match a:
        case U32{+aw}:
          +hinc = WWr.inc.nat(32n, aw, ez)
          +hnext : {Nat.is_le(T, Nat.add(U32.to_nat(U32.inc(U32{aw})), List.length(&2, Word(8n), rest))) == True{} : Bool} =
            ih(U32.inc(U32{aw}), h)
          %Equal.sym(Nat, Nat.add(Word.to_nat(32n, aw), 1n+List.length(&2, Word(8n), rest)), 1n+Nat.add(Word.to_nat(32n, aw), List.length(&2, Word(8n), rest)),
             WA.add.succ(Word.to_nat(32n, aw), List.length(&2, Word(8n), rest))) : {Nat.is_le(T, _) == True{} : Bool}
          %hinc : {Nat.is_le(T, Nat.add(_, List.length(&2, Word(8n), rest))) == True{} : Bool}
          hnext

def RWP.len32_go_none_ge(
  xs: List<&2, Word(8n)>, +a: U32, +T: Nat,
  +hones: {1n+Word.to_nat(32n, WWr.ones(32n)) == T : Nat},
  h: {Wn.Wasm.length32.go(xs, a) == None{} : Maybe<&2, U32>}
) -> {Nat.is_le(T, Nat.add(U32.to_nat(a), List.length(&2, Word(8n), xs))) == True{} : Bool}:
  match xs:
    case Nil{}:
      WF.none.some(U32, {Nat.is_le(T, Nat.add(U32.to_nat(a), 0n)) == True{} : Bool}, a,
        Equal.sym(Maybe<&2, U32>, Some{a}, None{}, h))
    case Con{_, +rest}:
      RWP.len32_go_none_ge.if(U32.is_eq(a, 4294967295), a, rest, T, hones, {==}, h,
        +c => hc => RWP.len32_go_none_ge(rest, c, T, hones, hc))

def RWP.id_enough_120.gt(
  gtb: Bool,
  +i: List<&2, Word(8n)>, +m: Word(64n), +rel: Ex.Wasm.Relaxed, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  +hlen: {List.length(&2, Word(8n), i) == Word.to_nat(32n, kw) : Nat},
  +hmem_dn: {Nat.is_le(Nat.add(Word.to_nat(32n, kw), RWP.C131072()), WWr.dn(16n, U32.to_nat(Ex.Wasm.limit32(m, None{})))) == True{} : Bool},
  +hg3: {Wn.Wasm.grants.call(cs2, 1n) == True{} : Bool},
  +hg4: {Wn.Wasm.grants.call(List.drop(&2, Nat, cs2, 1n), 2n) == True{} : Bool},
  hfl: {In.Int.is_lt_u(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == False{} : Bool},
  +hgt: {In.Int.is_gt_u(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)) == gtb : Bool}
) -> {Wn.Wasm.run.alloced(
        Wn.Wasm.invoked(Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0([], bits), cs2), RWP.fx(m, rel)),
        120n, U32{kw}, i) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}:
  match gtb:
    case False{}:
      +fx = RWP.fx(m, rel)
      +hnp_le : {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), RWP.C131072()) == True{} : Bool} =
        RWP.not_gt_131_to_le(RWP.new_ptr(kw), hgt)
      +hcov : {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), RWP.C131072()) == True{} : Bool} =
        RWP.le_trans(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), Word.to_nat(64n, RWP.new_ptr(kw)), RWP.C131072(), RWP.new_ptr_ge(kw), hnp_le)
      %Equal.sym(Wn.Wasm.Call,
        Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0([], bits), cs2),
        Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
          RWP.store(RWP.mem0(), RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, [], bits), cs2, 45n},
        RWP.alloc_ge8_nogrow(m, rel, [], bits, cs2, kw, hfl, hgt)) :
        {Wn.Wasm.run.alloced(Wn.Wasm.invoked(_, fx), 120n, U32{kw}, i) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}
      RWP.after_alloc_ok(55n, m, rel, 2, Mm.Wasm.Bytes.zero{}, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0,
        [], bits, cs2, kw, i, {==}, {==}, hcov, hlen, hg3, hg4)
    case True{}:
      +fx = RWP.fx(m, rel)
      +np = U32.add(2, RWP.grow_delta32(kw))
      +lim = Ex.Wasm.limit32(m, None{})
      +hge2 : {U32.is_ge(np, 2) == True{} : Bool} =
        Pair.fst({U32.is_ge(np, 2) == True{} : Bool},
          {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, U32.to_nat(np))) == True{} : Bool},
          Pair.snd({U32.to_nat(np) == Nat.add(2n, WWr.hn(16n, Nat.add(Word.to_nat(64n, Word.sub(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0))), RWP.C65535()))) : Nat},
            Pair({U32.is_ge(np, 2) == True{} : Bool},
                 {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, U32.to_nat(np))) == True{} : Bool}),
            RWP.grow_delta_spec(kw, hgt)))
      +hnp_cov : {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, U32.to_nat(np))) == True{} : Bool} =
        Pair.snd({U32.is_ge(np, 2) == True{} : Bool},
          {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, U32.to_nat(np))) == True{} : Bool},
          Pair.snd({U32.to_nat(np) == Nat.add(2n, WWr.hn(16n, Nat.add(Word.to_nat(64n, Word.sub(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0))), RWP.C65535()))) : Nat},
            Pair({U32.is_ge(np, 2) == True{} : Bool},
                 {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, U32.to_nat(np))) == True{} : Bool}),
            RWP.grow_delta_spec(kw, hgt)))
      +hnp_le_lim : {Nat.is_le(Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, U32.to_nat(lim))) == True{} : Bool} =
        RWP.le_trans(Word.to_nat(64n, RWP.new_ptr(kw)), Nat.add(Word.to_nat(32n, kw), RWP.C65551()), WWr.dn(16n, U32.to_nat(lim)),
          RWP.new_ptr_le(kw),
          RWP.le_trans(Nat.add(Word.to_nat(32n, kw), RWP.C65551()), Nat.add(Word.to_nat(32n, kw), RWP.C131072()), WWr.dn(16n, U32.to_nat(lim)),
            RWP.add_le_mono(Word.to_nat(32n, kw), Word.to_nat(32n, kw), RWP.C65551(), RWP.C131072(), RWP.le_refl(Word.to_nat(32n, kw)), RWP.c65551_le_c131072()),
            hmem_dn))
      +hle_lim : {U32.is_le(np, lim) == True{} : Bool} = RWP.grow_delta_le_lim(kw, lim, hgt, hnp_le_lim)
      +hle65 : {U32.is_le(np, 65536) == True{} : Bool} = RWP.u32_le_trans(np, lim, 65536, hle_lim, RWP.limit32_le_65536(m))
      +hin : {U32.is_ge(np, 2) && U32.is_le(np, lim) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_ge(np, 2), True{}, hge2) : {_ && U32.is_le(np, lim) == True{} : Bool}; hle_lim)
      +hcov : {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), WWr.dn(16n, U32.to_nat(np))) == True{} : Bool} =
        RWP.le_trans(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), Word.to_nat(64n, RWP.new_ptr(kw)), WWr.dn(16n, U32.to_nat(np)),
          RWP.new_ptr_ge(kw), hnp_cov)
      %Equal.sym(Wn.Wasm.Call,
        Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0([], bits), cs2),
        Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
          RWP.store(Mm.Wasm.Mem{False{}, Ex.Wasm.w64(np), None{}, Mm.Wasm.Bytes.zero{}},
            RWP.new_ptr(kw), RWP.g1_after_grow(kw), Rt.Rt.u64(0, 0), 0, [], bits), cs2, 66n},
        RWP.alloc_ge8_grow_ok(m, rel, [], bits, cs2, kw, hfl, hgt, hin, {==})) :
        {Wn.Wasm.run.alloced(Wn.Wasm.invoked(_, fx), 120n, U32{kw}, i) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}
      RWP.after_alloc_ok(34n, m, rel, np, Mm.Wasm.Bytes.zero{}, RWP.new_ptr(kw), RWP.g1_after_grow(kw), Rt.Rt.u64(0, 0), 0,
        [], bits, cs2, kw, i, hge2, hle65, hcov, hlen, hg3, hg4)

def RWP.id_enough_120.fl(
  flb: Bool,
  +i: List<&2, Word(8n)>, +m: Word(64n), +rel: Ex.Wasm.Relaxed, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  +hlen: {List.length(&2, Word(8n), i) == Word.to_nat(32n, kw) : Nat},
  +hmem_dn: {Nat.is_le(Nat.add(Word.to_nat(32n, kw), RWP.C131072()), WWr.dn(16n, U32.to_nat(Ex.Wasm.limit32(m, None{})))) == True{} : Bool},
  +hg3: {Wn.Wasm.grants.call(cs2, 1n) == True{} : Bool},
  +hg4: {Wn.Wasm.grants.call(List.drop(&2, Nat, cs2, 1n), 2n) == True{} : Bool},
  +hfl: {In.Int.is_lt_u(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == flb : Bool}
) -> {Wn.Wasm.run.alloced(
        Wn.Wasm.invoked(Wn.Wasm.call.go(111n, 9n, RWP.fx(m, rel), RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0([], bits), cs2), RWP.fx(m, rel)),
        120n, U32{kw}, i) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}:
  match flb:
    case True{}:
      +fx = RWP.fx(m, rel)
      +hexec = Pair.fst(
        {Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0([], bits), cs2) ==
         Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
           RWP.store(RWP.mem0(), RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, [], bits), cs2, 58n} : Wn.Wasm.Call},
        {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), RWP.C131072()) == True{} : Bool},
        RWP.alloc_lt8(m, rel, [], bits, cs2, kw, hfl))
      +hcov = Pair.snd(
        {Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0([], bits), cs2) ==
         Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
           RWP.store(RWP.mem0(), RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, [], bits), cs2, 58n} : Wn.Wasm.Call},
        {Nat.is_le(Nat.add(RWP.C65544(), Word.to_nat(32n, kw)), RWP.C131072()) == True{} : Bool},
        RWP.alloc_lt8(m, rel, [], bits, cs2, kw, hfl))
      %Equal.sym(Wn.Wasm.Call,
        Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0([], bits), cs2),
        Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{65544}],
          RWP.store(RWP.mem0(), RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0, [], bits), cs2, 58n},
        hexec) :
        {Wn.Wasm.run.alloced(Wn.Wasm.invoked(_, fx), 120n, U32{kw}, i) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}
      RWP.after_alloc_ok(42n, m, rel, 2, Mm.Wasm.Bytes.zero{}, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0), Rt.Rt.u64(0, 0), 0,
        [], bits, cs2, kw, i, {==}, {==}, hcov, hlen, hg3, hg4)
    case False{}:
      RWP.id_enough_120.gt(In.Int.is_gt_u(64n, RWP.new_ptr(kw), Rt.Rt.u64(131072, 0)),
        i, m, rel, bits, cs2, kw, hlen, hmem_dn, hg3, hg4, hfl, {==})

def RWP.id_enough_120.sized(
  len: Maybe<&2, U32>,
  +i: List<&2, Word(8n)>, +m: Word(64n), +rel: Ex.Wasm.Relaxed, +bits: List<&2, Bool>, +cs: List<&2, Nat>,
  +hmem_dn: {Nat.is_le(Nat.add(List.length(&2, Word(8n), i), RWP.C131072()), WWr.dn(16n, U32.to_nat(Ex.Wasm.limit32(m, None{})))) == True{} : Bool},
  +deep: {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool},
  elen: {Wn.Wasm.length32(i) == len : Maybe<&2, U32>}
) -> {Wn.Wasm.run.sized(len, 120n, Wn.Wasm.Instance{RWP.fx(m, rel), RWP.store0([], bits), cs}, i) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}:
  match len:
    case None{}:
      RWP.with_two32(
        {Wn.Wasm.Outcome.out_of_memory{} == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome},
        +T => +hones => hT =>
          +hT_le : {Nat.is_le(T, List.length(&2, Word(8n), i)) == True{} : Bool} =
            RWP.len32_go_none_ge(i, 0, T, hones, elen)
          +hlim65 : {Nat.is_le(U32.to_nat(Ex.Wasm.limit32(m, None{})), U32.to_nat(65536)) == True{} : Bool} =
            (%WWr.u32.le(Ex.Wasm.limit32(m, None{}), 65536) : {_ == True{} : Bool}; RWP.limit32_le_65536(m))
          +hlt_T : {Nat.is_lt(List.length(&2, Word(8n), i), T) == True{} : Bool} =
            (%Equal.sym(Bool, Nat.is_lt(List.length(&2, Word(8n), i), T), Nat.is_le(1n+List.length(&2, Word(8n), i), T),
               WWr.lt.le1(List.length(&2, Word(8n), i), T)) : {_ == True{} : Bool}
             RWP.le_trans(1n+List.length(&2, Word(8n), i), Nat.add(List.length(&2, Word(8n), i), RWP.C131072()), T,
               (%Equal.sym(Nat, Nat.add(List.length(&2, Word(8n), i), RWP.C131072()), Nat.add(RWP.C131072(), List.length(&2, Word(8n), i)),
                  WA.add.comm(List.length(&2, Word(8n), i), RWP.C131072())) : {Nat.is_le(1n+List.length(&2, Word(8n), i), _) == True{} : Bool}
                RWP.add_le_mono(1n, RWP.C131072(), List.length(&2, Word(8n), i), List.length(&2, Word(8n), i),
                  RWP.c131072_ge1(), RWP.le_refl(List.length(&2, Word(8n), i)))),
               RWP.le_trans(Nat.add(List.length(&2, Word(8n), i), RWP.C131072()), WWr.dn(16n, U32.to_nat(Ex.Wasm.limit32(m, None{}))), T,
                 hmem_dn,
                 (%hT : {Nat.is_le(WWr.dn(16n, U32.to_nat(Ex.Wasm.limit32(m, None{}))), _) == True{} : Bool}
                  RWP.dn_le(16n, U32.to_nat(Ex.Wasm.limit32(m, None{})), U32.to_nat(65536), hlim65)))))
          Empty.absurd({Wn.Wasm.Outcome.out_of_memory{} == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome},
            WWr.lt.le.absurd(List.length(&2, Word(8n), i), T, hlt_T, hT_le)))
    case Some{U32{+kw}}:
      +fx = RWP.fx(m, rel)
      +hlen : {List.length(&2, Word(8n), i) == Word.to_nat(32n, kw) : Nat} = RWP.len32_some(i, U32{kw}, elen)
      +hmem_kw : {Nat.is_le(Nat.add(Word.to_nat(32n, kw), RWP.C131072()), WWr.dn(16n, U32.to_nat(Ex.Wasm.limit32(m, None{})))) == True{} : Bool} =
        (%hlen : {Nat.is_le(Nat.add(_, RWP.C131072()), WWr.dn(16n, U32.to_nat(Ex.Wasm.limit32(m, None{})))) == True{} : Bool}; hmem_dn)
      +cs1 = List.drop(&2, Nat, cs, 1n)
      +cs2 = List.drop(&2, Nat, cs1, 1n)
      +d1 : {Wn.Wasm.holds(cs1, 16n) == True{} : Bool} = RWP.holds_drop1(cs, 16n, deep)
      +d2 : {Wn.Wasm.holds(cs2, 16n) == True{} : Bool} = RWP.holds_drop1(cs1, 16n, d1)
      +d3 : {Wn.Wasm.holds(List.drop(&2, Nat, cs2, 1n), 16n) == True{} : Bool} = RWP.holds_drop1(cs2, 16n, d2)
      +hg1 : {Wn.Wasm.grants.call(cs, 1n) == True{} : Bool} = RWP.holds_grants(cs, 16n, 1n, deep, {==})
      +hg2 : {Wn.Wasm.grants.call(cs1, 2n) == True{} : Bool} = RWP.holds_grants(cs1, 16n, 2n, d1, {==})
      +hg3 : {Wn.Wasm.grants.call(cs2, 1n) == True{} : Bool} = RWP.holds_grants(cs2, 16n, 1n, d2, {==})
      +hg4 : {Wn.Wasm.grants.call(List.drop(&2, Nat, cs2, 1n), 2n) == True{} : Bool} = RWP.holds_grants(List.drop(&2, Nat, cs2, 1n), 16n, 2n, d3, {==})
      %Equal.sym(Wn.Wasm.Invoked,
        Wn.Wasm.invoke(120n, Wn.Wasm.Instance{fx, RWP.store0([], bits), cs}, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]),
        Wn.Wasm.invoked(Wn.Wasm.call.go(111n, 9n, fx, RWP.rt_alloc_frames(kw, RWP.nwords(kw)), RWP.store0([], bits), cs2), fx),
        RWP.host_alloc_enter(m, rel, [], bits, cs, kw, hg1, hg2)) :
        {Wn.Wasm.run.alloced(_, 120n, U32{kw}, i) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}
      RWP.id_enough_120.fl(In.Int.is_lt_u(64n, Word.sub(64n, RWP.nwords(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)),
        i, m, rel, bits, cs2, kw, hlen, hmem_kw, hg3, hg4, {==})

def RWP.id_enough_120.relaxed(
  rb: Ex.Wasm.Relaxed & List<&2, Bool>,
  +i: List<&2, Word(8n)>, +m: Word(64n), +cs: List<&2, Nat>,
  +hmem_dn: {Nat.is_le(Nat.add(List.length(&2, Word(8n), i), RWP.C131072()), WWr.dn(16n, U32.to_nat(Ex.Wasm.limit32(m, None{})))) == True{} : Bool},
  +deep: {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool}
) -> {Wn.Wasm.run.made(120n, Wn.Wasm.instantiate.relaxed(rb, 120n, RWP.mod(), [RWP.mem0()], m, [], cs), i) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}:
  (rel, bits) = rb
  RWP.id_enough_120.sized(Wn.Wasm.length32(i), i, m, rel, bits, cs, hmem_dn, deep, {==})

def RWP.id_enough_120(
  +i: List<&2, Word(8n)>, +m: Word(64n), +cs: List<&2, Nat>, +x: List<&2, Bool>,
  hmem: {Nat.is_le(Nat.add(List.length(&2, Word(8n), i), 131072n), Pg.Program.memory(m)) == True{} : Bool},
  deep: {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool}
) -> {Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}:
  +hmem_c : {Nat.is_le(Nat.add(List.length(&2, Word(8n), i), RWP.C131072()), Pg.Program.memory(m)) == True{} : Bool} =
    (%RWP.c131072_eq() : {Nat.is_le(Nat.add(List.length(&2, Word(8n), i), _), Pg.Program.memory(m)) == True{} : Bool}; hmem)
  +hmem_dn : {Nat.is_le(Nat.add(List.length(&2, Word(8n), i), RWP.C131072()), WWr.dn(16n, U32.to_nat(Ex.Wasm.limit32(m, None{})))) == True{} : Bool} =
    (%RWP.prog_mem_eq_dn(m) : {Nat.is_le(Nat.add(List.length(&2, Word(8n), i), RWP.C131072()), _) == True{} : Bool}; hmem_c)
  +h131_dn : {Nat.is_le(RWP.C131072(), WWr.dn(16n, U32.to_nat(Ex.Wasm.limit32(m, None{})))) == True{} : Bool} =
    RWP.le_trans(RWP.C131072(), Nat.add(List.length(&2, Word(8n), i), RWP.C131072()), WWr.dn(16n, U32.to_nat(Ex.Wasm.limit32(m, None{}))),
      RWP.le_add_l(List.length(&2, Word(8n), i), RWP.C131072()), hmem_dn)
  +h2_lim : {Nat.is_le(2n, U32.to_nat(Ex.Wasm.limit32(m, None{}))) == True{} : Bool} =
    RWP.le_2_of_dn16(U32.to_nat(Ex.Wasm.limit32(m, None{})), h131_dn)
  +h2_m_nat : {Nat.is_le(2n, Word.to_nat(64n, m)) == True{} : Bool} =
    RWP.le_trans(2n, Nat.min(Word.to_nat(64n, m), 65536n), Word.to_nat(64n, m),
      (%RWP.limit32_nat(m) : {Nat.is_le(2n, _) == True{} : Bool}; h2_lim),
      RWP.min_le_l(Word.to_nat(64n, m), 65536n))
  +h2_m : {Cmp.is_le(Word.cmp(64n, Rt.Rt.u64(2, 0), m)) == True{} : Bool} =
    (%WA.cmp.nat(64n, Rt.Rt.u64(2, 0), m) : {Cmp.is_le(_) == True{} : Bool}; h2_m_nat)
  %Equal.sym(Wn.Wasm.Outcome,
    Wn.Wasm.run(120n, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, [], True{}, cs, x}),
    Wn.Wasm.run.made(120n, Wn.Wasm.instantiate.valid(True{}, 120n, RWP.mod(), Wn.Wasm.Engine{m, [], True{}, cs, x}), i),
    RWP.run_id_decoded(120n, i, Wn.Wasm.Engine{m, [], True{}, cs, x})) :
    {_ == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}
  %Equal.sym(Bool, Cmp.is_le(Word.cmp(64n, Rt.Rt.u64(2, 0), m)), True{}, h2_m) :
    {Wn.Wasm.run.made(120n, Wn.Wasm.instantiate.sized(Wn.Wasm.mems.if(_, RWP.mem0(), u => Some{Nil{}}),
       120n, RWP.mod(), m, [], cs, Wn.Wasm.relaxed(Ex.Wasm.bits(11n, x))), i) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}
  RWP.id_enough_120.relaxed(Wn.Wasm.relaxed(Ex.Wasm.bits(11n, x)), i, m, cs, hmem_dn, deep)

def RWP.id_enough_memory_mem(
  +i: List<&2, Word(8n)>, +m: Word(64n),
  +hmem: {Nat.is_le(Nat.add(List.length(&2, Word(8n), i), 131072n), Pg.Program.memory(m)) == True{} : Bool}
) -> &f:Nat -> @+cs:List<&2, Nat> -> {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x:List<&2, Bool> ->
  {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}:
  (120n, cs => deep => x => RWP.id_enough_120(i, m, cs, x, hmem, deep))

def RWP.id_enough_memory(
  +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +m: Word(64n), +ds: List<&2, Bk.Def>,
  hread: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}
) -> &f:Nat -> @+cs:List<&2, Nat> -> {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x:List<&2, Bool> ->
  {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}:
  RWP.id_enough_memory_mem(i, m, RWP.need_to_mem_bound(p, i, n, m, ds, hread, big))

def RWP.id_enough_memory_gives.go(
  r: Maybe<List<&2, Bk.Def>>,
  +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: Word(64n),
  er: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>},
  e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}
) -> &f:Nat -> @+cs:List<&2, Nat> -> {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x:List<&2, Bool> ->
  {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}:
  match r:
    case None{}:
      +hbot : {None{} == Some{o} : Maybe<&2, List<&2, Word(8n)>>} =
        (%er : {Pg.Program.gives.of(_, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; e)
      WF.none.some(List<&2, Word(8n)>,
        &f:Nat -> @+cs:List<&2, Nat> -> {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x:List<&2, Bool> ->
          {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome},
        o, hbot)
    case Some{+ds}:
      RWP.id_enough_memory(p, i, n, m, ds, er, big)

def RWP.id_enough_memory_gives(
  +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>, +m: Word(64n),
  e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}
) -> &f:Nat -> @+cs:List<&2, Nat> -> {Wn.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x:List<&2, Bool> ->
  {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, Wn.Wasm.Engine{m, [], True{}, cs, x}) == Wn.Wasm.Outcome.result{i} : Wn.Wasm.Outcome}:
  RWP.id_enough_memory_gives.go(Bk.Book.read(p), p, i, n, o, m, {==}, e, big)
