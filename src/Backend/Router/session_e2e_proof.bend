import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/shared/memory.bend as Mm
import ../../Wasm/shared/shared/num/int.bend as In
import ../../Wasm/shared/decode.bend as Dc
import ../../Wasm/shared/valid.bend as Vd
import ../../Wasm/shared/exec.bend as Ex
import ../../Wasm/impl.bend as Wn
import ../../Wasm/proofs/facts.bend as WF
import ../../Wasm/proofs/arith.bend as WA
import ../../Session/impl.bend as Sn
import ../../Session/spec.bend as Ss
import ../Runtime/impl.bend as Rt
import ../Runtime/proof.bend as RP
import ../Runtime/subset_proof.bend as SubP
import ./impl.bend as Rtr

# Backend.Router.session_e2e_proof
# ================================
#
# End-to-end Wasm 3.0 multi-turn session execution proofs for the native
# 64-bit session module `Rtr.Router.emit_session_module()`, connecting it to
# `src/Session/spec.bend`:
#   1. `SEP.emit_session_in_subset`:
#      Instantiates `Session.InSubset(_ => Router.emit_session_module())`.
#   2. `SEP.session_entry_turn_do` & `SEP.session_entry_turn_halt`:
#      Exact single-turn execution of exported `run(ptr, len)` for `len > 0`
#      (status 3 = Do, writes `(ptr, len)` to `mem[0..8]`, preserves `mem[>=8]`)
#      and `len == 0` (status 0 = Halt, leaves `mem` intact, returns previous output).
#   3. `SEP.session_module_multi_turn` (and corollaries `never_trap`,
#      `never_no_result`, `never_unsupported`, `trace_sound`, `no_other_failure`):
#      Induction over reply list `rs` proving multi-turn `Wasm.run_session`
#      executes `alloc + run` keeping linear memory live across turns and
#      producing exact `yield`/`halt` traces (or OOM/OOS/refused/not_done on
#      resource exhaustion; NEVER trap, no_result, unsupported, or wrong trace).

# ==============================================================================
# Section 0: Goal 1 — Session Module `in_subset` Law
# ==============================================================================

def SEP.emit_session_in_subset() -> Ss.Session.InSubset(_ => Rtr.Router.emit_session_module()):
  +f => +p => +i => +rs => +eng => SubP.SubP.session_module_session_in_subset(f, i, rs, eng)

# ==============================================================================
# Section 1: Core Nat, Bool, Word, U32, and Fuel Monotonicity Helpers
# ==============================================================================

# Self-contained Nat / Word / U32 helpers (zero dependency on Wasm/spec.bend)
def SEP.w.dn(k: Nat, x: Nat) -> Nat:
  match k:
    case 0n: x
    case 1n+p: Nat.double(SEP.w.dn(p, x))

def SEP.w.half(x: Nat) -> Nat:
  match x:
    case 0n: 0n
    case 1n+p:
      match p:
        case 0n: 0n
        case 1n+q: 1n+SEP.w.half(q)

def SEP.w.hn(k: Nat, x: Nat) -> Nat:
  match k:
    case 0n: x
    case 1n+p: SEP.w.half(SEP.w.hn(p, x))

def SEP.w.cmp.refl(x: Nat) -> {Nat.cmp(x, x) == EQ{} : Cmp}:
  match x:
    case 0n: {==}
    case 1n+p: SEP.w.cmp.refl(p)

def SEP.w.lt.le1(a: Nat, b: Nat) -> {Nat.is_lt(a, b) == Nat.is_le(1n+a, b) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+q:
      match q:
        case 0n: {==}
        case 1n+r: {==}
    case 1n+p 0n: {==}
    case 1n+p 1n+q: SEP.w.lt.le1(p, q)

def SEP.w.lt.half(x: Nat, y: Nat) -> {Nat.is_lt(SEP.w.half(x), y) == Nat.is_lt(x, Nat.double(y)) : Bool}:
  match x:
    case 0n:
      match y:
        case 0n: {==}
        case 1n+_: {==}
    case 1n+p:
      match p:
        case 0n:
          match y:
            case 0n: {==}
            case 1n+_: {==}
        case 1n+r:
          match y:
            case 0n: {==}
            case 1n+q: SEP.w.lt.half(r, q)

def SEP.w.half.d(x: Nat) -> {SEP.w.half(Nat.double(x)) == x : Nat}:
  match x:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, z => 1n+z, SEP.w.half(Nat.double(p)), p, SEP.w.half.d(p))

def SEP.w.half.d1(x: Nat) -> {SEP.w.half(1n+Nat.double(x)) == x : Nat}:
  match x:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, z => 1n+z, SEP.w.half(1n+Nat.double(p)), p, SEP.w.half.d1(p))

def SEP.w.half.tn(b: Bool, x: Nat) -> {SEP.w.half(WA.tn(b, x)) == x : Nat}:
  match b:
    case True{}: SEP.w.half.d1(x)
    case False{}: SEP.w.half.d(x)

def SEP.w.add.le(k: Nat, x: Nat, y: Nat) -> {Nat.is_le(Nat.add(k, x), Nat.add(k, y)) == Nat.is_le(x, y) : Bool}:
  match k:
    case 0n: {==}
    case 1n+p: SEP.w.add.le(p, x, y)

def SEP.w.add.lt(k: Nat, x: Nat, y: Nat) -> {Nat.is_lt(Nat.add(k, x), Nat.add(k, y)) == Nat.is_lt(x, y) : Bool}:
  match k:
    case 0n: {==}
    case 1n+p: SEP.w.add.lt(p, x, y)

def SEP.w.lt.tn(b: Bool, x: Nat, y: Nat, h: {Nat.is_lt(x, y) == True{} : Bool}) -> {Nat.is_lt(WA.tn(b, x), Nat.double(y)) == True{} : Bool}:
  match b x y:
    case _ _ 0n: WF.ft({Nat.is_lt(WA.tn(b, x), 0n) == True{} : Bool}, h)
    case True{} 0n 1n+_: {==}
    case False{} 0n 1n+_: {==}
    case True{} 1n+p 1n+q: SEP.w.lt.tn(True{}, p, q, h)
    case False{} 1n+p 1n+q: SEP.w.lt.tn(False{}, p, q, h)

def SEP.w.tn.add(s: Bool, x: Nat, y: Nat) -> {Nat.add(WA.tn(s, x), Nat.double(y)) == WA.tn(s, Nat.add(x, y)) : Nat}:
  match s:
    case True{}:
      Equal.sym(Nat, 1n+Nat.double(Nat.add(x, y)), 1n+Nat.add(Nat.double(x), Nat.double(y)),
        Equal.cong(Nat, Nat, n => 1n+n, Nat.double(Nat.add(x, y)), Nat.add(Nat.double(x), Nat.double(y)), WA.double.add(x, y)))
    case False{}:
      Equal.sym(Nat, Nat.double(Nat.add(x, y)), Nat.add(Nat.double(x), Nat.double(y)), WA.double.add(x, y))

def SEP.w.dn.add0(a: Nat, b: Nat, x: Nat) -> {SEP.w.dn(a, SEP.w.dn(b, x)) == SEP.w.dn(Nat.add(a, b), x) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, z => Nat.double(z), SEP.w.dn(p, SEP.w.dn(b, x)), SEP.w.dn(Nat.add(p, b), x), SEP.w.dn.add0(p, b, x))

def SEP.w.dn.add(a: Nat, b: Nat, c: Nat, x: Nat, e: {Nat.add(a, b) == c : Nat}) -> {SEP.w.dn(a, SEP.w.dn(b, x)) == SEP.w.dn(c, x) : Nat}:
  %e : {SEP.w.dn(a, SEP.w.dn(b, x)) == SEP.w.dn(_, x) : Nat}
  SEP.w.dn.add0(a, b, x)

def SEP.w.dn.double(k: Nat, y: Nat) -> {SEP.w.dn(k, Nat.double(y)) == Nat.double(SEP.w.dn(k, y)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, z => Nat.double(z), SEP.w.dn(p, Nat.double(y)), Nat.double(SEP.w.dn(p, y)), SEP.w.dn.double(p, y))

def SEP.w.dn.zero(k: Nat) -> {SEP.w.dn(k, 0n) == 0n : Nat}:
  match k:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, z => Nat.double(z), SEP.w.dn(p, 0n), 0n, SEP.w.dn.zero(p))

def SEP.w.lt.double(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case _ 0n: WF.ft({Nat.is_lt(Nat.double(a), 0n) == True{} : Bool}, h)
    case 0n 1n+_: {==}
    case 1n+p 1n+q: SEP.w.lt.double(p, q, h)

def SEP.w.dn.lt(k: Nat, +a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(SEP.w.dn(k, a), SEP.w.dn(k, b)) == True{} : Bool}:
  match k:
    case 0n: h
    case 1n+(+p): SEP.w.lt.double(SEP.w.dn(p, a), SEP.w.dn(p, b), SEP.w.dn.lt(p, a, b, h))

def SEP.w.hn.lt(k: Nat, +x: Nat, +y: Nat) -> {Nat.is_lt(SEP.w.hn(k, x), y) == Nat.is_lt(x, SEP.w.dn(k, y)) : Bool}:
  match k:
    case 0n: {==}
    case 1n+(+p):
      Equal.trans(Bool, Nat.is_lt(SEP.w.half(SEP.w.hn(p, x)), y), Nat.is_lt(SEP.w.hn(p, x), Nat.double(y)), Nat.is_lt(x, Nat.double(SEP.w.dn(p, y))),
        SEP.w.lt.half(SEP.w.hn(p, x), y),
        Equal.trans(Bool, Nat.is_lt(SEP.w.hn(p, x), Nat.double(y)), Nat.is_lt(x, SEP.w.dn(p, Nat.double(y))), Nat.is_lt(x, Nat.double(SEP.w.dn(p, y))),
          SEP.w.hn.lt(p, x, Nat.double(y)),
          Equal.cong(Nat, Bool, z => Nat.is_lt(x, z), SEP.w.dn(p, Nat.double(y)), Nat.double(SEP.w.dn(p, y)), SEP.w.dn.double(p, y))))

def SEP.w.lt.add.f(k: Nat, +n: Nat) -> {Nat.is_lt(Nat.add(k, n), k) == False{} : Bool}:
  match k:
    case 0n:
      match n:
        case 0n: {==}
        case 1n+_: {==}
    case 1n+p: SEP.w.lt.add.f(p, n)

def SEP.w.eq0(x: Nat, h: {Nat.is_eq(x, 0n) == True{} : Bool}) -> {x == 0n : Nat}:
  match x:
    case 0n: {==}
    case 1n+p: WF.ft({1n+p == 0n : Nat}, h)

def SEP.w.nle.lt(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> {Nat.is_lt(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n: WF.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+q: WF.tf({Nat.is_lt(1n+q, 0n) == True{} : Bool}, h)
    case 1n+p 0n: {==}
    case 1n+p 1n+q: SEP.w.nle.lt(p, q, h)

def SEP.w.le.antisym(a: Nat, b: Nat, h1: {Nat.is_le(a, b) == True{} : Bool}, h2: {Nat.is_le(b, a) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+q: WF.ft({0n == 1n+q : Nat}, h2)
    case 1n+p 0n: WF.ft({1n+p == 0n : Nat}, h1)
    case 1n+p 1n+q: Equal.cong(Nat, Nat, z => 1n+z, p, q, SEP.w.le.antisym(p, q, h1, h2))

def SEP.w.le.succ.add(+e: Nat, t: Nat) -> {Nat.is_le(1n+Nat.add(e, t), t) == False{} : Bool}:
  match t:
    case 0n: {==}
    case 1n+(+q):
      %Equal.sym(Nat, Nat.add(e, 1n+q), 1n+Nat.add(e, q), WA.add.succ(e, q)) : {Nat.is_le(_, q) == False{} : Bool}
      SEP.w.le.succ.add(e, q)

def SEP.w.lt.nle(q: Nat, t: Nat, h: {Nat.is_lt(q, t) == True{} : Bool}) -> {Nat.is_le(t, q) == False{} : Bool}:
  match q t:
    case _ 0n: WF.ft({Nat.is_le(0n, q) == False{} : Bool}, h)
    case 0n 1n+_: {==}
    case 1n+q2 1n+t2: SEP.w.lt.nle(q2, t2, h)

def SEP.w.le.f.succ(x: Nat, q: Nat, h: {Nat.is_le(x, q) == False{} : Bool}) -> {Nat.is_le(1n+x, q) == False{} : Bool}:
  match x q:
    case 0n 0n: WF.tf({Nat.is_le(1n, 0n) == False{} : Bool}, h)
    case 0n 1n+q2: WF.tf({Nat.is_le(1n, 1n+q2) == False{} : Bool}, h)
    case 1n+_ 0n: {==}
    case 1n+x2 1n+q2: SEP.w.le.f.succ(x2, q2, h)

def SEP.w.lt.le.add.f(+q: Nat, +t: Nat, e: Nat, h: {Nat.is_lt(q, t) == True{} : Bool}) -> {Nat.is_le(Nat.add(e, t), q) == False{} : Bool}:
  match e:
    case 0n: SEP.w.lt.nle(q, t, h)
    case 1n+(+p): SEP.w.le.f.succ(Nat.add(p, t), q, SEP.w.lt.le.add.f(q, t, p, h))

def SEP.w.adc.nat(n: Nat, a: Word(n), b: Word(n), +c: Bool) ->
  {Nat.add(Word.to_nat(n, Word.adc(n, a, b, False{}, c)), SEP.w.dn(n, WA.B(WA.cout(n, a, b, c)))) == Nat.add(WA.B(c), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))) : Nat}:
  match n:
    case 0n:
      match a b c:
        case WNil{} WNil{} True{}: {==}
        case WNil{} WNil{} False{}: {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          +s = WA.sum(x, y, c)
          +k = WA.carry(x, y, c)
          +R = Word.adc(p, at, bt, False{}, k)
          +Ap = Word.to_nat(p, at)
          +Dp = Word.to_nat(p, bt)
          +Cp = SEP.w.dn(p, WA.B(WA.cout(p, at, bt, k)))
          %Equal.sym(Word(1n+p), Word.adc(1n+p, WCon{x, at}, WCon{y, bt}, False{}, c), WCon{s, R}, WA.adc.eq(p, x, y, c, at, bt)) :
            {Nat.add(Word.to_nat(1n+p, _), Nat.double(Cp)) == Nat.add(WA.B(c), Nat.add(Word.to_nat(1n+p, WCon{x, at}), Word.to_nat(1n+p, WCon{y, bt}))) : Nat}
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{s, R}), WA.tn(s, Word.to_nat(p, R)), WA.tn.eq(p, s, R)) :
            {Nat.add(_, Nat.double(Cp)) == Nat.add(WA.B(c), Nat.add(Word.to_nat(1n+p, WCon{x, at}), Word.to_nat(1n+p, WCon{y, bt}))) : Nat}
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{x, at}), WA.tn(x, Ap), WA.tn.eq(p, x, at)) :
            {Nat.add(WA.tn(s, Word.to_nat(p, R)), Nat.double(Cp)) == Nat.add(WA.B(c), Nat.add(_, Word.to_nat(1n+p, WCon{y, bt}))) : Nat}
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{y, bt}), WA.tn(y, Dp), WA.tn.eq(p, y, bt)) :
            {Nat.add(WA.tn(s, Word.to_nat(p, R)), Nat.double(Cp)) == Nat.add(WA.B(c), Nat.add(WA.tn(x, Ap), _)) : Nat}
          Equal.trans(Nat, Nat.add(WA.tn(s, Word.to_nat(p, R)), Nat.double(Cp)), WA.tn(s, Nat.add(Word.to_nat(p, R), Cp)), Nat.add(WA.B(c), Nat.add(WA.tn(x, Ap), WA.tn(y, Dp))),
            SEP.w.tn.add(s, Word.to_nat(p, R), Cp),
            Equal.trans(Nat, WA.tn(s, Nat.add(Word.to_nat(p, R), Cp)), WA.tn(s, Nat.add(WA.B(k), Nat.add(Ap, Dp))), Nat.add(WA.B(c), Nat.add(WA.tn(x, Ap), WA.tn(y, Dp))),
              Equal.cong(Nat, Nat, z => WA.tn(s, z), Nat.add(Word.to_nat(p, R), Cp), Nat.add(WA.B(k), Nat.add(Ap, Dp)), SEP.w.adc.nat(p, at, bt, k)),
              WA.fa(x, y, c, Ap, Dp)))

def SEP.w.adc.carry(+n: Nat, +a: Word(n), +b: Word(n), +c: Bool, h: {WA.cout(n, a, b, c) == True{} : Bool}) ->
  {Nat.add(Word.to_nat(n, Word.adc(n, a, b, False{}, c)), SEP.w.dn(n, 1n)) == Nat.add(WA.B(c), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))) : Nat}:
  %h : {Nat.add(Word.to_nat(n, Word.adc(n, a, b, False{}, c)), SEP.w.dn(n, WA.B(_))) == Nat.add(WA.B(c), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))) : Nat}
  SEP.w.adc.nat(n, a, b, c)

def SEP.w.lt.dn(n: Nat, w: Word(n)) -> {Nat.is_lt(Word.to_nat(n, w), SEP.w.dn(n, 1n)) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+(+p):
      match w:
        case WCon{+b, +t}:
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{b, t}), WA.tn(b, Word.to_nat(p, t)), WA.tn.eq(p, b, t)) :
            {Nat.is_lt(_, Nat.double(SEP.w.dn(p, 1n))) == True{} : Bool}
          SEP.w.lt.tn(b, Word.to_nat(p, t), SEP.w.dn(p, 1n), SEP.w.lt.dn(p, t))

def SEP.w.not.nat(n: Nat, b: Word(n)) -> {1n+Nat.add(Word.to_nat(n, Word.not(n, b)), Word.to_nat(n, b)) == SEP.w.dn(n, 1n) : Nat}:
  match n:
    case 0n:
      match b:
        case WNil{}: {==}
    case 1n+(+p):
      match b:
        case WCon{x, +t}:
          match x:
            case True{}:
              +X = Word.to_nat(p, Word.not(p, t))
              +Y = Word.to_nat(p, t)
              %SEP.w.not.nat(p, t) : {1n+Nat.add(Nat.double(X), 1n+Nat.double(Y)) == Nat.double(_) : Nat}
              Equal.trans(Nat, 1n+Nat.add(Nat.double(X), 1n+Nat.double(Y)), 2n+Nat.add(Nat.double(X), Nat.double(Y)), 2n+Nat.double(Nat.add(X, Y)),
                Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.double(X), 1n+Nat.double(Y)), 1n+Nat.add(Nat.double(X), Nat.double(Y)), WA.add.succ(Nat.double(X), Nat.double(Y))),
                Equal.cong(Nat, Nat, z => 2n+z, Nat.add(Nat.double(X), Nat.double(Y)), Nat.double(Nat.add(X, Y)),
                  Equal.sym(Nat, Nat.double(Nat.add(X, Y)), Nat.add(Nat.double(X), Nat.double(Y)), WA.double.add(X, Y))))
            case False{}:
              +X = Word.to_nat(p, Word.not(p, t))
              +Y = Word.to_nat(p, t)
              %SEP.w.not.nat(p, t) : {2n+Nat.add(Nat.double(X), Nat.double(Y)) == Nat.double(_) : Nat}
              Equal.cong(Nat, Nat, z => 2n+z, Nat.add(Nat.double(X), Nat.double(Y)), Nat.double(Nat.add(X, Y)),
                Equal.sym(Nat, Nat.double(Nat.add(X, Y)), Nat.add(Nat.double(X), Nat.double(Y)), WA.double.add(X, Y)))

def SEP.w.adc.not.con(+p: Nat, +at: Word(p), +bt: Word(p), sk: Bool & Bool,
  ih: @k: Bool -> {Word.adc(p, at, bt, True{}, k) == Word.adc(p, at, Word.not(p, bt), False{}, k) : Word(p)}) ->
  {Word.adc.con(p, at, bt, True{}, sk) == Word.adc.con(p, at, Word.not(p, bt), False{}, sk) : Word(1n+p)}:
  match sk:
    case (+s, +k):
      Equal.cong(Word(p), Word(1n+p), w => WCon{s, w}, Word.adc(p, at, bt, True{}, k), Word.adc(p, at, Word.not(p, bt), False{}, k), ih(k))

def SEP.w.adc.not(n: Nat, a: Word(n), b: Word(n), +c: Bool) -> {Word.adc(n, a, b, True{}, c) == Word.adc(n, a, Word.not(n, b), False{}, c) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          SEP.w.adc.not.con(p, at, bt, Bool.full_add(x, Bool.not(y), c), k => SEP.w.adc.not(p, at, bt, k))

def SEP.w.pre(x: Nat) -> Nat:
  match x:
    case 0n: 0n
    case 1n+p: p

def SEP.w.add.cancel(c: Nat, +x: Nat, +y: Nat, h: {Nat.add(c, x) == Nat.add(c, y) : Nat}) -> {x == y : Nat}:
  match c:
    case 0n: h
    case 1n+p: SEP.w.add.cancel(p, x, y, Equal.cong(Nat, Nat, z => SEP.w.pre(z), 1n+Nat.add(p, x), 1n+Nat.add(p, y), h))

def SEP.w.lt.le.absurd(a: Nat, b: Nat, h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_le(b, a) == True{} : Bool}) -> Empty:
  match a b:
    case _ 0n: WF.ft(Empty, h1)
    case 0n 1n+_: WF.ft(Empty, h2)
    case 1n+p 1n+q: SEP.w.lt.le.absurd(p, q, h1, h2)

def SEP.w.sub.t(+R: Nat, +Av: Nat, +NB: Nat, +Bv: Nat, +T: Nat,
  h1: {Nat.add(R, T) == Nat.add(WA.B(True{}), Nat.add(Av, NB)) : Nat}, h2: {1n+Nat.add(NB, Bv) == T : Nat}
) -> {Nat.add(R, Bv) == Av : Nat}:
  +h1b : {Nat.add(R, 1n+Nat.add(NB, Bv)) == 1n+Nat.add(Av, NB) : Nat} =
    (%Equal.sym(Nat, 1n+Nat.add(NB, Bv), T, h2) : {Nat.add(R, _) == 1n+Nat.add(Av, NB) : Nat}; h1)
  +hc : {1n+Nat.add(NB, Nat.add(R, Bv)) == 1n+Nat.add(NB, Av) : Nat} =
    (%WA.add.comm(Av, NB) : {1n+Nat.add(NB, Nat.add(R, Bv)) == 1n+_ : Nat}
     %WA.add.assoc(NB, R, Bv) : {1n+_ == 1n+Nat.add(Av, NB) : Nat}
     %WA.add.comm(R, NB) : {1n+Nat.add(_, Bv) == 1n+Nat.add(Av, NB) : Nat}
     %Equal.sym(Nat, Nat.add(Nat.add(R, NB), Bv), Nat.add(R, Nat.add(NB, Bv)), WA.add.assoc(R, NB, Bv)) : {1n+_ == 1n+Nat.add(Av, NB) : Nat}
     %WA.add.succ(R, Nat.add(NB, Bv)) : {_ == 1n+Nat.add(Av, NB) : Nat}
     h1b)
  SEP.w.add.cancel(1n+NB, Nat.add(R, Bv), Av, hc)

def SEP.w.sub.f(+R: Nat, +Av: Nat, +NB: Nat, +Bv: Nat, +T: Nat,
  h1: {Nat.add(R, 0n) == Nat.add(WA.B(True{}), Nat.add(Av, NB)) : Nat}, h2: {1n+Nat.add(NB, Bv) == T : Nat},
  hlt: {Nat.is_lt(R, T) == True{} : Bool}, hle: {Nat.is_le(Bv, Av) == True{} : Bool}
) -> Empty:
  +hr : {R == 1n+Nat.add(Av, NB) : Nat} = Equal.trans(Nat, R, Nat.add(R, 0n), 1n+Nat.add(Av, NB), Equal.sym(Nat, Nat.add(R, 0n), R, WA.add.zero(R)), h1)
  +hx : {Nat.is_lt(Nat.add(NB, Av), Nat.add(NB, Bv)) == True{} : Bool} =
    (%WA.add.comm(Av, NB) : {Nat.is_lt(_, Nat.add(NB, Bv)) == True{} : Bool}
     %hr : {Nat.is_lt(_, 1n+Nat.add(NB, Bv)) == True{} : Bool}
     %Equal.sym(Nat, 1n+Nat.add(NB, Bv), T, h2) : {Nat.is_lt(R, _) == True{} : Bool}
     hlt)
  SEP.w.lt.le.absurd(Av, Bv, Equal.trans(Bool, Nat.is_lt(Av, Bv), Nat.is_lt(Nat.add(NB, Av), Nat.add(NB, Bv)), True{},
    Equal.sym(Bool, Nat.is_lt(Nat.add(NB, Av), Nat.add(NB, Bv)), Nat.is_lt(Av, Bv), SEP.w.add.lt(NB, Av, Bv)), hx), hle)

def SEP.w.sub.co(+n: Nat, +a: Word(n), +b: Word(n), co: Bool,
  eco: {WA.cout(n, a, Word.not(n, b), True{}) == co : Bool},
  h: {Nat.is_le(Word.to_nat(n, b), Word.to_nat(n, a)) == True{} : Bool}
) -> {Nat.add(Word.to_nat(n, Word.adc(n, a, Word.not(n, b), False{}, True{})), Word.to_nat(n, b)) == Word.to_nat(n, a) : Nat}:
  match co:
    case True{}:
      +R = Word.to_nat(n, Word.adc(n, a, Word.not(n, b), False{}, True{}))
      +NB = Word.to_nat(n, Word.not(n, b))
      +Av = Word.to_nat(n, a)
      +Bv = Word.to_nat(n, b)
      SEP.w.sub.t(R, Av, NB, Bv, SEP.w.dn(n, 1n),
        (%eco : {Nat.add(R, SEP.w.dn(n, WA.B(_))) == Nat.add(WA.B(True{}), Nat.add(Av, NB)) : Nat}
         SEP.w.adc.nat(n, a, Word.not(n, b), True{})),
        SEP.w.not.nat(n, b))
    case False{}:
      +R = Word.to_nat(n, Word.adc(n, a, Word.not(n, b), False{}, True{}))
      +NB = Word.to_nat(n, Word.not(n, b))
      +Av = Word.to_nat(n, a)
      +Bv = Word.to_nat(n, b)
      Empty.absurd({Nat.add(R, Bv) == Av : Nat}, SEP.w.sub.f(R, Av, NB, Bv, SEP.w.dn(n, 1n),
        (%SEP.w.dn.zero(n) : {Nat.add(R, _) == Nat.add(WA.B(True{}), Nat.add(Av, NB)) : Nat}
         %eco : {Nat.add(R, SEP.w.dn(n, WA.B(_))) == Nat.add(WA.B(True{}), Nat.add(Av, NB)) : Nat}
         SEP.w.adc.nat(n, a, Word.not(n, b), True{})),
        SEP.w.not.nat(n, b), SEP.w.lt.dn(n, Word.adc(n, a, Word.not(n, b), False{}, True{})), h))

def SEP.w.sub.nat(+n: Nat, +a: Word(n), +b: Word(n), h: {Nat.is_le(Word.to_nat(n, b), Word.to_nat(n, a)) == True{} : Bool}) ->
  {Nat.add(Word.to_nat(n, Word.sub(n, a, b)), Word.to_nat(n, b)) == Word.to_nat(n, a) : Nat}:
  %Equal.sym(Word(n), Word.adc(n, a, b, True{}, True{}), Word.adc(n, a, Word.not(n, b), False{}, True{}), SEP.w.adc.not(n, a, b, True{})) :
    {Nat.add(Word.to_nat(n, _), Word.to_nat(n, b)) == Word.to_nat(n, a) : Nat}
  SEP.w.sub.co(n, a, b, WA.cout(n, a, Word.not(n, b), True{}), {==}, h)

def SEP.w.some.inj(-A: Data, -a: A, -b: A, e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, z => Maybe.default(&2, A, z, a), Some{a}, Some{b}, e)

def SEP.w.ones(n: Nat) -> Word(n):
  match n:
    case 0n: WNil{}
    case 1n+p: WCon{True{}, SEP.w.ones(p)}

def SEP.w.fin.tt(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, True{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def SEP.w.inc.nat(n: Nat, w: Word(n), h: {Cmp.is_eq(Word.cmp(n, w, SEP.w.ones(n))) == False{} : Bool}) -> {Word.to_nat(n, Word.inc(n, w)) == 1n+Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}: WF.tf({Word.to_nat(0n, Word.inc(0n, WNil{})) == 1n+Word.to_nat(0n, WNil{}) : Nat}, h)
    case 1n+(+p):
      match w:
        case WCon{b, +t}:
          match b:
            case False{}: {==}
            case True{}:
              Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(p, Word.inc(p, t)), 1n+Word.to_nat(p, t),
                SEP.w.inc.nat(p, t, Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, t, SEP.w.ones(p))), Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, t, SEP.w.ones(p)))), False{},
                  Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, t, SEP.w.ones(p)))), Cmp.is_eq(Word.cmp(p, t, SEP.w.ones(p))), SEP.w.fin.tt(Word.cmp(p, t, SEP.w.ones(p)))), h)))

def SEP.w.shrpad.nat(n: Nat, w: Word(n)) -> {Word.to_nat(1n+n, Word.shr.pad(n, w)) == Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+(+p):
      match w:
        case WCon{b, +t}:
          match b:
            case True{}:
              %SEP.w.shrpad.nat(p, t) : {1n+Nat.double(Word.to_nat(1n+p, Word.shr.pad(p, t))) == 1n+Nat.double(_) : Nat}
              {==}
            case False{}:
              %SEP.w.shrpad.nat(p, t) : {Nat.double(Word.to_nat(1n+p, Word.shr.pad(p, t))) == Nat.double(_) : Nat}
              {==}

def SEP.w.u32.shr(x: U32) -> {U32.to_nat(U32.shr(x)) == SEP.w.half(U32.to_nat(x)) : Nat}:
  match x:
    case U32{w}:
      match w:
        case WCon{+b, +t}:
          %Equal.sym(Nat, Word.to_nat(32n, WCon{b, t}), WA.tn(b, Word.to_nat(31n, t)), WA.tn.eq(31n, b, t)) :
            {Word.to_nat(32n, Word.shr.pad(31n, t)) == SEP.w.half(_) : Nat}
          Equal.trans(Nat, Word.to_nat(32n, Word.shr.pad(31n, t)), Word.to_nat(31n, t), SEP.w.half(WA.tn(b, Word.to_nat(31n, t))),
            SEP.w.shrpad.nat(31n, t), Equal.sym(Nat, SEP.w.half(WA.tn(b, Word.to_nat(31n, t))), Word.to_nat(31n, t), SEP.w.half.tn(b, Word.to_nat(31n, t))))

def SEP.w.u32.shrn(+x: U32, k: Nat) -> {U32.to_nat(U32.shrn(x, k)) == SEP.w.hn(k, U32.to_nat(x)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+(+p):
      Equal.trans(Nat, U32.to_nat(U32.shr(U32.shrn(x, p))), SEP.w.half(U32.to_nat(U32.shrn(x, p))), SEP.w.half(SEP.w.hn(p, U32.to_nat(x))),
        SEP.w.u32.shr(U32.shrn(x, p)), Equal.cong(Nat, Nat, z => SEP.w.half(z), U32.to_nat(U32.shrn(x, p)), SEP.w.hn(p, U32.to_nat(x)), SEP.w.u32.shrn(x, p)))

def SEP.w.u32.lt(a: U32, b: U32) -> {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %WA.cmp.nat(32n, x, y) : {Cmp.is_lt(_) == Nat.is_lt(Word.to_nat(32n, x), Word.to_nat(32n, y)) : Bool}
      {==}

def SEP.w.u32.le(a: U32, b: U32) -> {U32.is_le(a, b) == Nat.is_le(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %WA.cmp.nat(32n, x, y) : {Cmp.is_le(_) == Nat.is_le(Word.to_nat(32n, x), Word.to_nat(32n, y)) : Bool}
      {==}

def SEP.w.u32.zero(a: U32) -> {U32.is_zero(a) == Nat.is_eq(U32.to_nat(a), 0n) : Bool}:
  match a:
    case U32{+x}:
      %WA.cmp.nat(32n, x, Word.zero(32n)) : {Cmp.is_eq(_) == Nat.is_eq(Word.to_nat(32n, x), 0n) : Bool}
      {==}

def SEP.w.u32.eq.nat(a: U32, b: U32) -> {U32.is_eq(a, b) == Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %WA.cmp.nat(32n, x, y) : {Cmp.is_eq(_) == Nat.is_eq(Word.to_nat(32n, x), Word.to_nat(32n, y)) : Bool}
      {==}

def SEP.w.g16() -> {U32.to_nat(65536) == SEP.w.dn(16n, 1n) : Nat}:
  {==}

def SEP.w.pages.max() -> {SEP.w.dn(16n, U32.to_nat(65536)) == SEP.w.dn(32n, 1n) : Nat}:
  %Equal.sym(Nat, U32.to_nat(65536), SEP.w.dn(16n, 1n), SEP.w.g16()) : {SEP.w.dn(16n, _) == SEP.w.dn(32n, 1n) : Nat}
  SEP.w.dn.add(16n, 16n, 32n, 1n, {==})

def SEP.w.nz_ge1(n: Nat, h: {Nat.is_eq(n, 0n) == False{} : Bool}) -> {Nat.is_le(1n, n) == True{} : Bool}:
  match n:
    case 0n: WF.tf({False{} == True{} : Bool}, h)
    case 1n+p:
      match p:
        case 0n: {==}
        case 1n+_: {==}

def SEP.w.dec_u32(u: U32, hz: {U32.is_zero(u) == False{} : Bool}) -> {1n+U32.to_nat(U32.sub(u, 1)) == U32.to_nat(u) : Nat}:
  match u:
    case U32{+w}:
      +hnz : {Nat.is_eq(Word.to_nat(32n, w), 0n) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(Word.to_nat(32n, w), 0n), U32.is_zero(U32{w}), False{},
          Equal.sym(Bool, U32.is_zero(U32{w}), Nat.is_eq(Word.to_nat(32n, w), 0n), SEP.w.u32.zero(U32{w})), hz)
      +hsub = SEP.w.sub.nat(32n, w, WA.bits(1), SEP.w.nz_ge1(Word.to_nat(32n, w), hnz))
      Equal.trans(Nat, 1n+U32.to_nat(U32.sub(U32{w}, 1)), Nat.add(U32.to_nat(U32.sub(U32{w}, 1)), 1n), Word.to_nat(32n, w),
        WA.add.comm(1n, U32.to_nat(U32.sub(U32{w}, 1))), hsub)

def SEP.w.wrap.lt(+E: Nat, +K: Nat, +N: Nat, +T: Nat, ha: {Nat.add(E, T) == Nat.add(WA.B(False{}), Nat.add(K, N)) : Nat}, hb: {Nat.is_lt(N, T) == True{} : Bool}) ->
  {Nat.is_lt(E, K) == True{} : Bool}:
  %SEP.w.add.lt(T, E, K) : {_ == True{} : Bool}
  %WA.add.comm(E, T) : {Nat.is_lt(_, Nat.add(T, K)) == True{} : Bool}
  %WA.add.comm(K, T) : {Nat.is_lt(Nat.add(E, T), _) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(E, T), Nat.add(WA.B(False{}), Nat.add(K, N)), ha) : {Nat.is_lt(_, Nat.add(K, T)) == True{} : Bool}
  Equal.trans(Bool, Nat.is_lt(Nat.add(K, N), Nat.add(K, T)), Nat.is_lt(N, T), True{}, SEP.w.add.lt(K, N, T), hb)

def SEP.w.wrap.f(e: Nat) -> {Bool.and(Nat.is_eq(e, 0n), False{}) == False{} : Bool}:
  match e:
    case 0n: {==}
    case 1n+_: {==}

def SEP.w.wrap.t(e: Nat, +T: Nat) -> {Bool.and(Nat.is_eq(e, 0n), True{}) == Nat.is_le(Nat.add(e, T), T) : Bool}:
  match e:
    case 0n: Equal.sym(Bool, Nat.is_le(T, T), True{}, WF.le.refl(T))
    case 1n+p: Equal.sym(Bool, Nat.is_le(1n+Nat.add(p, T), T), False{}, SEP.w.le.succ.add(p, T))

def SEP.w.wrap.q(+E: Nat, +T: Nat, +P: Nat, +G: Nat, qv: Bool, eq: {Nat.is_le(G, P) == qv : Bool}, hP: {Nat.is_le(P, G) == True{} : Bool},
  hT: {SEP.w.dn(16n, G) == T : Nat}
) -> {Bool.and(Nat.is_eq(E, 0n), qv) == Nat.is_le(Nat.add(E, T), SEP.w.dn(16n, P)) : Bool}:
  match qv:
    case False{}:
      +hd : {Nat.is_lt(SEP.w.dn(16n, P), T) == True{} : Bool} =
        (%hT : {Nat.is_lt(SEP.w.dn(16n, P), _) == True{} : Bool}
         SEP.w.dn.lt(16n, P, G, SEP.w.nle.lt(G, P, eq)))
      %Equal.sym(Bool, Nat.is_le(Nat.add(E, T), SEP.w.dn(16n, P)), False{}, SEP.w.lt.le.add.f(SEP.w.dn(16n, P), T, E, hd)) :
        {Bool.and(Nat.is_eq(E, 0n), False{}) == _ : Bool}
      SEP.w.wrap.f(E)
    case True{}:
      +hPT : {SEP.w.dn(16n, P) == T : Nat} =
        Equal.trans(Nat, SEP.w.dn(16n, P), SEP.w.dn(16n, G), T, Equal.cong(Nat, Nat, z => SEP.w.dn(16n, z), P, G, SEP.w.le.antisym(P, G, hP, eq)), hT)
      %Equal.sym(Nat, SEP.w.dn(16n, P), T, hPT) : {Bool.and(Nat.is_eq(E, 0n), True{}) == Nat.is_le(Nat.add(E, T), _) : Bool}
      SEP.w.wrap.t(E, T)

def SEP.w.wrap(+E: Nat, +K: Nat, +N: Nat, +T: Nat, +P: Nat, +G: Nat, +z: Bool, +q: Bool,
  ha: {Nat.add(E, T) == Nat.add(WA.B(False{}), Nat.add(K, N)) : Nat}, hz: {z == Nat.is_eq(E, 0n) : Bool}, hq: {q == Nat.is_le(G, P) : Bool},
  hP: {Nat.is_le(P, G) == True{} : Bool}, hT: {SEP.w.dn(16n, G) == T : Nat}
) -> {Bool.and(z, q) == Nat.is_le(Nat.add(K, N), SEP.w.dn(16n, P)) : Bool}:
  %ha : {Bool.and(z, q) == Nat.is_le(_, SEP.w.dn(16n, P)) : Bool}
  %Equal.sym(Bool, z, Nat.is_eq(E, 0n), hz) : {Bool.and(_, q) == Nat.is_le(Nat.add(E, T), SEP.w.dn(16n, P)) : Bool}
  %Equal.sym(Bool, q, Nat.is_le(G, P), hq) : {Bool.and(Nat.is_eq(E, 0n), _) == Nat.is_le(Nat.add(E, T), SEP.w.dn(16n, P)) : Bool}
  SEP.w.wrap.q(E, T, P, G, Nat.is_le(G, P), {==}, hP, hT)

def SEP.w.le.zero(x: Nat) -> {Nat.is_le(0n, x) == True{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+_: {==}

def SEP.w.nowrap.z(z: Bool, +p: U32, +ew: Word(32n), +K: Nat, +N: Nat, ez: {U32.is_zero(U32{ew}) == z : Bool}, hE: {Word.to_nat(32n, ew) == Nat.add(K, N) : Nat}) ->
  {Bool.or(z, U32.is_lt(U32.shrn(U32.sub(U32{ew}, 1), 16n), p)) == Nat.is_le(Nat.add(K, N), SEP.w.dn(16n, U32.to_nat(p))) : Bool}:
  match z:
    case True{}:
      +E = Word.to_nat(32n, ew)
      +hz0 : {Nat.is_eq(E, 0n) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(E, 0n), U32.is_zero(U32{ew}), True{}, Equal.sym(Bool, U32.is_zero(U32{ew}), Nat.is_eq(E, 0n), SEP.w.u32.zero(U32{ew})), ez)
      +h0 : {Nat.add(K, N) == 0n : Nat} = Equal.trans(Nat, Nat.add(K, N), E, 0n, Equal.sym(Nat, E, Nat.add(K, N), hE), SEP.w.eq0(E, hz0))
      %Equal.sym(Nat, Nat.add(K, N), 0n, h0) : {True{} == Nat.is_le(_, SEP.w.dn(16n, U32.to_nat(p))) : Bool}
      Equal.sym(Bool, Nat.is_le(0n, SEP.w.dn(16n, U32.to_nat(p))), True{}, SEP.w.le.zero(SEP.w.dn(16n, U32.to_nat(p))))
    case False{}:
      +E = Word.to_nat(32n, ew)
      +P = U32.to_nat(p)
      +Q = SEP.w.dn(16n, P)
      +sh = U32.shrn(U32.sub(U32{ew}, 1), 16n)
      +X = U32.to_nat(U32.sub(U32{ew}, 1))
      %Equal.sym(Bool, U32.is_lt(sh, p), Nat.is_lt(U32.to_nat(sh), P), SEP.w.u32.lt(sh, p)) : {_ == Nat.is_le(Nat.add(K, N), Q) : Bool}
      %Equal.sym(Nat, U32.to_nat(sh), SEP.w.hn(16n, X), SEP.w.u32.shrn(U32.sub(U32{ew}, 1), 16n)) : {Nat.is_lt(_, P) == Nat.is_le(Nat.add(K, N), Q) : Bool}
      %Equal.sym(Bool, Nat.is_lt(SEP.w.hn(16n, X), P), Nat.is_lt(X, Q), SEP.w.hn.lt(16n, X, P)) : {_ == Nat.is_le(Nat.add(K, N), Q) : Bool}
      %Equal.sym(Bool, Nat.is_lt(X, Q), Nat.is_le(1n+X, Q), SEP.w.lt.le1(X, Q)) : {_ == Nat.is_le(Nat.add(K, N), Q) : Bool}
      %Equal.sym(Nat, 1n+X, E, SEP.w.dec_u32(U32{ew}, ez)) : {Nat.is_le(_, Q) == Nat.is_le(Nat.add(K, N), Q) : Bool}
      %Equal.sym(Nat, E, Nat.add(K, N), hE) : {Nat.is_le(_, Q) == Nat.is_le(Nat.add(K, N), Q) : Bool}
      {==}

def SEP.w.fits.co(co: Bool, +p: U32, +kw: Word(32n), +nw: Word(32n), eco: {WA.cout(32n, kw, nw, False{}) == co : Bool},
  h2: {U32.is_le(p, 65536) == True{} : Bool}
) -> {Ex.Wasm.fits(p, U32{kw}, U32{nw}) == Nat.is_le(Nat.add(Word.to_nat(32n, kw), Word.to_nat(32n, nw)), SEP.w.dn(16n, U32.to_nat(p))) : Bool}:
  match co:
    case False{}:
      +ew = Word.adc(32n, kw, nw, False{}, False{})
      +E = Word.to_nat(32n, ew)
      +K = Word.to_nat(32n, kw)
      +N = Word.to_nat(32n, nw)
      +hE : {E == Nat.add(K, N) : Nat} = WA.nc(32n, kw, nw, False{}, eco)
      +hlt : {U32.is_lt(U32{ew}, U32{kw}) == False{} : Bool} =
        (%Equal.sym(Bool, U32.is_lt(U32{ew}, U32{kw}), Nat.is_lt(E, K), SEP.w.u32.lt(U32{ew}, U32{kw})) : {_ == False{} : Bool}
         %Equal.sym(Nat, E, Nat.add(K, N), hE) : {Nat.is_lt(_, K) == False{} : Bool}
         SEP.w.lt.add.f(K, N))
      %Equal.sym(Bool, U32.is_lt(U32{ew}, U32{kw}), False{}, hlt) :
        {Ex.Wasm.fits.end(_, p, U32{ew}) == Nat.is_le(Nat.add(K, N), SEP.w.dn(16n, U32.to_nat(p))) : Bool}
      SEP.w.nowrap.z(U32.is_zero(U32{ew}), p, ew, K, N, {==}, hE)
    case True{}:
      +ew = Word.adc(32n, kw, nw, False{}, False{})
      +E = Word.to_nat(32n, ew)
      +K = Word.to_nat(32n, kw)
      +N = Word.to_nat(32n, nw)
      +P = U32.to_nat(p)
      +ha : {Nat.add(E, SEP.w.dn(32n, 1n)) == Nat.add(WA.B(False{}), Nat.add(K, N)) : Nat} = SEP.w.adc.carry(32n, kw, nw, False{}, eco)
      +hlt : {U32.is_lt(U32{ew}, U32{kw}) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_lt(U32{ew}, U32{kw}), Nat.is_lt(E, K), SEP.w.u32.lt(U32{ew}, U32{kw})) : {_ == True{} : Bool}
         SEP.w.wrap.lt(E, K, N, SEP.w.dn(32n, 1n), ha, SEP.w.lt.dn(32n, nw)))
      +hP : {Nat.is_le(P, U32.to_nat(65536)) == True{} : Bool} =
        (%SEP.w.u32.le(p, 65536) : {_ == True{} : Bool}; h2)
      %Equal.sym(Bool, U32.is_lt(U32{ew}, U32{kw}), True{}, hlt) :
        {Ex.Wasm.fits.end(_, p, U32{ew}) == Nat.is_le(Nat.add(K, N), SEP.w.dn(16n, P)) : Bool}
      SEP.w.wrap(E, K, N, SEP.w.dn(32n, 1n), P, U32.to_nat(65536), U32.is_zero(U32{ew}), U32.is_le(65536, p), ha, SEP.w.u32.zero(U32{ew}), SEP.w.u32.le(65536, p), hP, SEP.w.pages.max())

def SEP.sub_zero(f: Nat) -> {Nat.sub(f, 0n) == f : Nat}:
  match f:
    case 0n: {==}
    case 1n+_: {==}

def SEP.le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: SEP.le_refl(p)

def SEP.le_zero(x: Nat) -> {Nat.is_le(0n, x) == True{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+_: {==}

def SEP.le_trans(a: Nat, b: Nat, c: Nat,
  h1: {Nat.is_le(a, b) == True{} : Bool},
  h2: {Nat.is_le(b, c) == True{} : Bool}
) -> {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ 0n: {==}
    case 0n _ 1n+_: {==}
    case 1n+_ 0n _: WF.ft({Nat.is_le(a, c) == True{} : Bool}, h1)
    case 1n+_ 1n+_ 0n: WF.ft({Nat.is_le(a, c) == True{} : Bool}, h2)
    case 1n+ap 1n+bp 1n+cp: SEP.le_trans(ap, bp, cp, h1, h2)

def SEP.le_succ_r(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n+_ 0n: WF.ft({Nat.is_le(a, 1n) == True{} : Bool}, h)
    case 1n+ap 1n+bp: SEP.le_succ_r(ap, bp, h)

def SEP.le_add_r(a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n: SEP.le_zero(b)
    case 1n+ap: SEP.le_add_r(ap, b)

def SEP.le_add_l(+a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}:
  %WA.add.comm(b, a) : {Nat.is_le(b, _) == True{} : Bool}
  SEP.le_add_r(b, a)

def SEP.add_le_l(a: Nat, b: Nat, +c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}:
  match a b:
    case 0n _: SEP.le_add_l(b, c)
    case 1n+_ 0n: WF.ft({Nat.is_le(Nat.add(a, c), c) == True{} : Bool}, h)
    case 1n+ap 1n+bp: SEP.add_le_l(ap, bp, c, h)

def SEP.add_le_mono(+a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat,
  h1: {Nat.is_le(a1, a2) == True{} : Bool},
  h2: {Nat.is_le(b1, b2) == True{} : Bool}
) -> {Nat.is_le(Nat.add(a1, b1), Nat.add(a2, b2)) == True{} : Bool}:
  SEP.le_trans(Nat.add(a1, b1), Nat.add(a2, b1), Nat.add(a2, b2),
    SEP.add_le_l(a1, a2, b1, h1),
    (%Equal.sym(Bool, Nat.is_le(Nat.add(a2, b1), Nat.add(a2, b2)), Nat.is_le(b1, b2), SEP.w.add.le(a2, b1, b2)) : {_ == True{} : Bool}; h2))

def SEP.sub_le_mono(c: Nat, a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(a, c), Nat.sub(b, c)) == True{} : Bool}:
  match c:
    case 0n:
      %Equal.sym(Nat, Nat.sub(a, 0n), a, SEP.sub_zero(a)) : {Nat.is_le(_, Nat.sub(b, 0n)) == True{} : Bool}
      %Equal.sym(Nat, Nat.sub(b, 0n), b, SEP.sub_zero(b)) : {Nat.is_le(a, _) == True{} : Bool}
      h
    case 1n+cp:
      match a b:
        case 0n _: SEP.le_zero(Nat.sub(b, 1n+cp))
        case 1n+_ 0n: WF.ft({Nat.is_le(Nat.sub(a, 1n+cp), Nat.sub(0n, 1n+cp)) == True{} : Bool}, h)
        case 1n+ap 1n+bp: SEP.sub_le_mono(cp, ap, bp, h)

def SEP.sub_le_self(+b: Nat, +c: Nat) -> {Nat.is_le(Nat.sub(c, b), c) == True{} : Bool}:
  match b c:
    case 0n _:
      %Equal.sym(Nat, Nat.sub(c, 0n), c, SEP.sub_zero(c)) : {Nat.is_le(_, c) == True{} : Bool}
      SEP.le_refl(c)
    case 1n+_ 0n: {==}
    case 1n+bp 1n+cp:
      SEP.le_succ_r(Nat.sub(cp, bp), cp, SEP.sub_le_self(bp, cp))

def SEP.sub_le_antitone(a: Nat, b: Nat, +c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(c, b), Nat.sub(c, a)) == True{} : Bool}:
  match a b c:
    case 0n _ _:
      %Equal.sym(Nat, Nat.sub(c, 0n), c, SEP.sub_zero(c)) : {Nat.is_le(Nat.sub(c, b), _) == True{} : Bool}
      SEP.sub_le_self(b, c)
    case 1n+_ 0n _: WF.ft({Nat.is_le(Nat.sub(c, 0n), Nat.sub(c, a)) == True{} : Bool}, h)
    case 1n+_ 1n+_ 0n: {==}
    case 1n+ap 1n+bp 1n+cp: SEP.sub_le_antitone(ap, bp, cp, h)

def SEP.sub_add_ge(a: Nat, b: Nat, c: Nat, h: {Nat.is_le(Nat.add(a, b), c) == True{} : Bool}) ->
  {Nat.is_le(b, Nat.sub(c, a)) == True{} : Bool}:
  match a c:
    case 0n _:
      %Equal.sym(Nat, Nat.sub(c, 0n), c, SEP.sub_zero(c)) : {Nat.is_le(b, _) == True{} : Bool}
      h
    case 1n+_ 0n: WF.ft({Nat.is_le(b, 0n) == True{} : Bool}, h)
    case 1n+ap 1n+cp: SEP.sub_add_ge(ap, b, cp, h)

def SEP.le_total_false(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) ->
  {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n: WF.tf({Nat.is_le(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+_: WF.tf({Nat.is_le(b, 0n) == True{} : Bool}, h)
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: SEP.le_total_false(ap, bp, h)

def SEP.lt_to_le(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case _ 0n: WF.ft({Nat.is_le(a, 0n) == True{} : Bool}, h)
    case 0n 1n+_: {==}
    case 1n+ap 1n+bp: SEP.lt_to_le(ap, bp, h)

def SEP.lt_le_trans(+a: Nat, +b: Nat, +c: Nat,
  h1: {Nat.is_lt(a, b) == True{} : Bool},
  h2: {Nat.is_le(b, c) == True{} : Bool}
) -> {Nat.is_lt(a, c) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_lt(a, c), Nat.is_le(1n+a, c), SEP.w.lt.le1(a, c)) : {_ == True{} : Bool}
  SEP.le_trans(1n+a, b, c, (%SEP.w.lt.le1(a, b) : {_ == True{} : Bool}; h1), h2)

def SEP.le_lt_trans(+a: Nat, +b: Nat, +c: Nat,
  h1: {Nat.is_le(a, b) == True{} : Bool},
  h2: {Nat.is_lt(b, c) == True{} : Bool}
) -> {Nat.is_lt(a, c) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_lt(a, c), Nat.is_le(1n+a, c), SEP.w.lt.le1(a, c)) : {_ == True{} : Bool}
  SEP.le_trans(1n+a, 1n+b, c, h1, (%SEP.w.lt.le1(b, c) : {_ == True{} : Bool}; h2))

def SEP.lt_ne_nat(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case _ 0n: WF.ft({Nat.is_eq(a, 0n) == False{} : Bool}, h)
    case 0n 1n+_: {==}
    case 1n+ap 1n+bp: SEP.lt_ne_nat(ap, bp, h)

def SEP.nat_ne_of_gt(a: Nat, b: Nat, hlt: {Nat.is_lt(b, a) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n: WF.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, hlt)
    case 0n 1n+_: WF.ft({Nat.is_eq(0n, b) == False{} : Bool}, hlt)
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: SEP.nat_ne_of_gt(ap, bp, hlt)

def SEP.gt_to_ge_nat(a: Nat, b: Nat, h: {Cmp.is_gt(Nat.cmp(a, b)) == True{} : Bool}) ->
  {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n: WF.ft({Nat.is_le(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+_: WF.ft({Nat.is_le(b, 0n) == True{} : Bool}, h)
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: SEP.gt_to_ge_nat(ap, bp, h)

def SEP.gt_or_eq_to_le(a: Nat, b: Nat, h: {Cmp.is_ge(Nat.cmp(a, b)) == True{} : Bool}) ->
  {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: WF.ft({Nat.is_le(b, 0n) == True{} : Bool}, h)
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: SEP.gt_or_eq_to_le(ap, bp, h)

def SEP.ngt_to_le(a: Nat, b: Nat, h: {Cmp.is_gt(Nat.cmp(a, b)) == False{} : Bool}) ->
  {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n _: SEP.le_zero(b)
    case 1n+_ 0n: WF.tf({Nat.is_le(a, 0n) == True{} : Bool}, h)
    case 1n+ap 1n+bp: SEP.ngt_to_le(ap, bp, h)

def SEP.add_le_cancel(c: Nat, +x: Nat, +y: Nat, h: {Nat.is_le(Nat.add(c, x), Nat.add(c, y)) == True{} : Bool}) ->
  {Nat.is_le(x, y) == True{} : Bool}:
  %SEP.w.add.le(c, x, y) : {_ == True{} : Bool}
  h

def SEP.le_add_2(+x: Nat, +y: Nat) -> {Nat.is_le(2n+x, Nat.add(x, 2n+y)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(x, 2n+y), Nat.add(2n+y, x), WA.add.comm(x, 2n+y)) : {Nat.is_le(2n+x, _) == True{} : Bool}
  SEP.le_add_l(y, x)

def SEP.dn_add(k: Nat, +a: Nat, +b: Nat) -> {SEP.w.dn(k, Nat.add(a, b)) == Nat.add(SEP.w.dn(k, a), SEP.w.dn(k, b)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+(+kp):
      Equal.trans(Nat, Nat.double(SEP.w.dn(kp, Nat.add(a, b))), Nat.double(Nat.add(SEP.w.dn(kp, a), SEP.w.dn(kp, b))),
        Nat.add(Nat.double(SEP.w.dn(kp, a)), Nat.double(SEP.w.dn(kp, b))),
        Equal.cong(Nat, Nat, z => Nat.double(z), SEP.w.dn(kp, Nat.add(a, b)), Nat.add(SEP.w.dn(kp, a), SEP.w.dn(kp, b)), SEP.dn_add(kp, a, b)),
        WA.double.add(SEP.w.dn(kp, a), SEP.w.dn(kp, b)))

def SEP.le_double(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: WF.ft({Nat.is_le(Nat.double(a), 0n) == True{} : Bool}, h)
    case 1n+ap 1n+bp: SEP.le_double(ap, bp, h)

def SEP.dn_le(k: Nat, +a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(SEP.w.dn(k, a), SEP.w.dn(k, b)) == True{} : Bool}:
  match k:
    case 0n: h
    case 1n+(+kp): SEP.le_double(SEP.w.dn(kp, a), SEP.w.dn(kp, b), SEP.dn_le(kp, a, b, h))

def SEP.dn_hn_upper(+k: Nat, +x: Nat) -> {Nat.is_lt(x, SEP.w.dn(k, 1n+SEP.w.hn(k, x))) == True{} : Bool}:
  %SEP.w.hn.lt(k, x, 1n+SEP.w.hn(k, x)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(SEP.w.hn(k, x), 1n+SEP.w.hn(k, x)), Nat.is_le(1n+SEP.w.hn(k, x), 1n+SEP.w.hn(k, x)),
    SEP.w.lt.le1(SEP.w.hn(k, x), 1n+SEP.w.hn(k, x))) : {_ == True{} : Bool}
  SEP.le_refl(1n+SEP.w.hn(k, x))

def SEP.round_up_ge(+k: Nat, +x: Nat, +mask: Nat, hpow: {1n+mask == SEP.w.dn(k, 1n) : Nat}) ->
  {Nat.is_le(x, SEP.w.dn(k, SEP.w.hn(k, Nat.add(x, mask)))) == True{} : Bool}:
  +y = Nat.add(x, mask)
  +hlt : {Nat.is_lt(y, SEP.w.dn(k, 1n+SEP.w.hn(k, y))) == True{} : Bool} = SEP.dn_hn_upper(k, y)
  +hle1 : {Nat.is_le(1n+y, SEP.w.dn(k, 1n+SEP.w.hn(k, y))) == True{} : Bool} =
    (%SEP.w.lt.le1(y, SEP.w.dn(k, 1n+SEP.w.hn(k, y))) : {_ == True{} : Bool}; hlt)
  +h_lhs : {Nat.add(SEP.w.dn(k, 1n), x) == 1n+y : Nat} =
    (%hpow : {Nat.add(_, x) == 1n+Nat.add(x, mask) : Nat}
     Equal.cong(Nat, Nat, z => 1n+z, Nat.add(mask, x), Nat.add(x, mask), WA.add.comm(mask, x)))
  +h_rhs : {SEP.w.dn(k, 1n+SEP.w.hn(k, y)) == Nat.add(SEP.w.dn(k, 1n), SEP.w.dn(k, SEP.w.hn(k, y))) : Nat} =
    SEP.dn_add(k, 1n, SEP.w.hn(k, y))
  SEP.add_le_cancel(SEP.w.dn(k, 1n), x, SEP.w.dn(k, SEP.w.hn(k, y)),
    (%Equal.sym(Nat, Nat.add(SEP.w.dn(k, 1n), x), 1n+y, h_lhs) : {Nat.is_le(_, Nat.add(SEP.w.dn(k, 1n), SEP.w.dn(k, SEP.w.hn(k, y)))) == True{} : Bool}
     %h_rhs : {Nat.is_le(1n+y, _) == True{} : Bool}
     hle1))

# Word & U32 bit-width and arithmetic helpers (zero large unary Nat literals!)
def SEP.not_ones(n: Nat) -> {Word.not(n, SEP.w.ones(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.not(p, SEP.w.ones(p)), Word.zero(p), SEP.not_ones(p))

def SEP.zero_nat(n: Nat) -> {Word.to_nat(n, Word.zero(n)) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(p, Word.zero(p)), 0n, SEP.zero_nat(p))

def SEP.ones_nat(+n: Nat) -> {1n+Word.to_nat(n, SEP.w.ones(n)) == SEP.w.dn(n, 1n) : Nat}:
  %SEP.zero_nat(n) : {1n+Nat.add(_, Word.to_nat(n, SEP.w.ones(n))) == SEP.w.dn(n, 1n) : Nat}
  %SEP.not_ones(n) : {1n+Nat.add(Word.to_nat(n, _), Word.to_nat(n, SEP.w.ones(n))) == SEP.w.dn(n, 1n) : Nat}
  SEP.w.not.nat(n, SEP.w.ones(n))

def SEP.u32_ne_ones_of_lt.if(
  eq: Bool, +aw: Word(32n), +T: Nat,
  hones: {1n+Word.to_nat(32n, SEP.w.ones(32n)) == T : Nat},
  heq: {U32.is_eq(U32{aw}, 4294967295) == eq : Bool},
  hlt: {Nat.is_lt(1n+Word.to_nat(32n, aw), T) == True{} : Bool}
) -> {eq == False{} : Bool}:
  match eq:
    case False{}: {==}
    case True{}:
      +h2 : {1n+Word.to_nat(32n, aw) == T : Nat} =
        Equal.trans(Nat, 1n+Word.to_nat(32n, aw), 1n+Word.to_nat(32n, SEP.w.ones(32n)), T,
          Equal.cong(Word(32n), Nat, w => 1n+Word.to_nat(32n, w), aw, SEP.w.ones(32n), WF.Word.cmp_eq(32n, aw, SEP.w.ones(32n), heq)),
          hones)
      +hlt2 : {Nat.is_lt(T, T) == True{} : Bool} = (%h2 : {Nat.is_lt(_, T) == True{} : Bool}; hlt)
      Empty.absurd({True{} == False{} : Bool}, SEP.w.lt.le.absurd(T, T, hlt2, SEP.le_refl(T)))

def SEP.u32_ne_ones_of_lt(
  a: U32, +T: Nat,
  hones: {1n+Word.to_nat(32n, SEP.w.ones(32n)) == T : Nat},
  hlt: {Nat.is_lt(1n+U32.to_nat(a), T) == True{} : Bool}
) -> {U32.is_eq(a, 4294967295) == False{} : Bool}:
  match a:
    case U32{+aw}:
      SEP.u32_ne_ones_of_lt.if(U32.is_eq(U32{aw}, 4294967295), aw, T, hones, {==}, hlt)

def SEP.u32_inc_nat(
  +a: U32, +T: Nat,
  hones: {1n+Word.to_nat(32n, SEP.w.ones(32n)) == T : Nat},
  hlt: {Nat.is_lt(1n+U32.to_nat(a), T) == True{} : Bool}
) -> {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a:
    case U32{+aw}:
      SEP.w.inc.nat(32n, aw, SEP.u32_ne_ones_of_lt(U32{aw}, T, hones, hlt))

def SEP.u32_ge_to_nat_le(a: U32, b: U32, h: {U32.is_ge(a, b) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(b), U32.to_nat(a)) == True{} : Bool}:
  match a b:
    case U32{+aw} U32{+bw}:
      SEP.gt_or_eq_to_le(Word.to_nat(32n, aw), Word.to_nat(32n, bw),
        (%Equal.sym(Cmp, Nat.cmp(Word.to_nat(32n, aw), Word.to_nat(32n, bw)), Word.cmp(32n, aw, bw), WA.cmp.nat(32n, aw, bw)) : {Cmp.is_ge(_) == True{} : Bool}; h))

def SEP.u32_ne_of_lt(+a: U32, +b: U32, hlt: {Nat.is_lt(U32.to_nat(b), U32.to_nat(a)) == True{} : Bool}) ->
  {U32.is_eq(a, b) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(a, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), False{},
    SEP.w.u32.eq.nat(a, b), SEP.nat_ne_of_gt(U32.to_nat(a), U32.to_nat(b), hlt))

def SEP.u32_w64_round(p: U32) -> {Ex.Wasm.u32(Ex.Wasm.w64(p)) == p : U32}:
  match p:
    case U32{pw}: Equal.cong(Word(32n), U32, w => U32{w}, Sd.Word.low(32n, 32n, Sd.Word.pad(32n, 32n, pw)), pw, WF.low_pad(32n, 32n, pw))

def SEP.pad_nat(k: Nat, +m: Nat, w: Word(k)) ->
  {Word.to_nat(Nat.add(k, m), Sd.Word.pad(k, m, w)) == Word.to_nat(k, w) : Nat}:
  match k:
    case 0n:
      match w:
        case WNil{}: SEP.zero_nat(m)
    case 1n+(+kp):
      match w:
        case WCon{False{}, t}:
          Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(Nat.add(kp, m), Sd.Word.pad(kp, m, t)), Word.to_nat(kp, t), SEP.pad_nat(kp, m, t))
        case WCon{True{}, t}:
          Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(Nat.add(kp, m), Sd.Word.pad(kp, m, t)), Word.to_nat(kp, t), SEP.pad_nat(kp, m, t))

def SEP.w64_nat(p: U32) -> {Word.to_nat(64n, Ex.Wasm.w64(p)) == U32.to_nat(p) : Nat}:
  match p:
    case U32{pw}: SEP.pad_nat(32n, 32n, pw)

def SEP.word_is_zero_pad(+k: Nat, +m: Nat, +w: Word(k)) ->
  {Sd.Word.is_zero(Nat.add(k, m), Sd.Word.pad(k, m, w)) == Sd.Word.is_zero(k, w) : Bool}:
  %WA.cmp.nat(Nat.add(k, m), Sd.Word.pad(k, m, w), Word.zero(Nat.add(k, m))) :
    {Cmp.is_eq(_) == Cmp.is_eq(Word.cmp(k, w, Word.zero(k))) : Bool}
  %WA.cmp.nat(k, w, Word.zero(k)) :
    {Cmp.is_eq(Nat.cmp(Word.to_nat(Nat.add(k, m), Sd.Word.pad(k, m, w)), Word.to_nat(Nat.add(k, m), Word.zero(Nat.add(k, m))))) == Cmp.is_eq(_) : Bool}
  %Equal.sym(Nat, Word.to_nat(Nat.add(k, m), Sd.Word.pad(k, m, w)), Word.to_nat(k, w), SEP.pad_nat(k, m, w)) :
    {Cmp.is_eq(Nat.cmp(_, Word.to_nat(Nat.add(k, m), Word.zero(Nat.add(k, m))))) == Cmp.is_eq(Nat.cmp(Word.to_nat(k, w), Word.to_nat(k, Word.zero(k)))) : Bool}
  %Equal.sym(Nat, Word.to_nat(Nat.add(k, m), Word.zero(Nat.add(k, m))), 0n, SEP.zero_nat(Nat.add(k, m))) :
    {Cmp.is_eq(Nat.cmp(Word.to_nat(k, w), _)) == Cmp.is_eq(Nat.cmp(Word.to_nat(k, w), Word.to_nat(k, Word.zero(k)))) : Bool}
  %Equal.sym(Nat, Word.to_nat(k, Word.zero(k)), 0n, SEP.zero_nat(k)) :
    {Cmp.is_eq(Nat.cmp(Word.to_nat(k, w), 0n)) == Cmp.is_eq(Nat.cmp(Word.to_nat(k, w), _)) : Bool}
  {==}

def SEP.u32_is_zero_eq(u: U32) -> {U32.is_zero(u) == Sd.Word.is_zero(32n, WA.bits(u)) : Bool}:
  match u:
    case U32{+w}:
      %Equal.sym(Bool, U32.is_zero(U32{w}), Nat.is_eq(Word.to_nat(32n, w), 0n), SEP.w.u32.zero(U32{w})) :
        {_ == Cmp.is_eq(Word.cmp(32n, w, Word.zero(32n))) : Bool}
      %WA.cmp.nat(32n, w, Word.zero(32n)) : {Cmp.is_eq(Nat.cmp(Word.to_nat(32n, w), 0n)) == Cmp.is_eq(_) : Bool}
      %Equal.sym(Nat, Word.to_nat(32n, Word.zero(32n)), 0n, SEP.zero_nat(32n)) :
        {Cmp.is_eq(Nat.cmp(Word.to_nat(32n, w), 0n)) == Cmp.is_eq(Nat.cmp(Word.to_nat(32n, w), _)) : Bool}
      {==}

# Bit-width predicate fits_bits(k, n, w): bits >= k of w are all zero
def SEP.fits_bits(k: Nat, +n: Nat, w: Word(n)) -> Bool:
  match k n:
    case 0n _: Cmp.is_eq(Word.cmp(n, w, Word.zero(n)))
    case 1n+_ 0n: True{}
    case 1n+kp 1n+np:
      match w:
        case WCon{_, t}: SEP.fits_bits(kp, np, t)

def SEP.word_cmp_zero_refl(n: Nat) -> {Word.cmp(n, Word.zero(n), Word.zero(n)) == EQ{} : Cmp}:
  match n:
    case 0n: {==}
    case 1n+np:
      %Equal.sym(Cmp, Word.cmp(np, Word.zero(np), Word.zero(np)), EQ{}, SEP.word_cmp_zero_refl(np)) :
        {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
      {==}

def SEP.fits_zero(k: Nat, n: Nat) -> {SEP.fits_bits(k, n, Word.zero(n)) == True{} : Bool}:
  match k n:
    case 0n _:
      %Equal.sym(Cmp, Word.cmp(n, Word.zero(n), Word.zero(n)), EQ{}, SEP.word_cmp_zero_refl(n)) :
        {Cmp.is_eq(_) == True{} : Bool}
      {==}
    case 1n+_ 0n: {==}
    case 1n+kp 1n+np: SEP.fits_zero(kp, np)

def SEP.fits_pad(k: Nat, +m: Nat, w: Word(k)) -> {SEP.fits_bits(k, Nat.add(k, m), Sd.Word.pad(k, m, w)) == True{} : Bool}:
  match k:
    case 0n:
      match w:
        case WNil{}: SEP.fits_zero(0n, m)
    case 1n+kp:
      match w:
        case WCon{_, t}: SEP.fits_pad(kp, m, t)

def SEP.fits_to_pad(k: Nat, +m: Nat, w: Word(Nat.add(k, m)),
  h: {SEP.fits_bits(k, Nat.add(k, m), w) == True{} : Bool}
) -> {w == Sd.Word.pad(k, m, Sd.Word.low(k, m, w)) : Word(Nat.add(k, m))}:
  match k:
    case 0n: WF.Word.cmp_eq(m, w, Word.zero(m), h)
    case 1n+kp:
      match w:
        case WCon{b, t}:
          Equal.cong(Word(Nat.add(kp, m)), Word(1n+Nat.add(kp, m)), r => WCon{b, r},
            t, Sd.Word.pad(kp, m, Sd.Word.low(kp, m, t)), SEP.fits_to_pad(kp, m, t, h))

def SEP.word_tail(+n: Nat, w: Word(1n+n)) -> Word(n):
  match w:
    case WCon{_, t}: t

def SEP.fits_mono(k: Nat, n: Nat, w: Word(n), h: {SEP.fits_bits(k, n, w) == True{} : Bool}) ->
  {SEP.fits_bits(1n+k, n, w) == True{} : Bool}:
  match k n:
    case 0n 0n: {==}
    case 0n 1n+(+np):
      match w:
        case WCon{+b, +t}:
          +hw : {WCon{b, t} == Word.zero(1n+np) : Word(1n+np)} = WF.Word.cmp_eq(1n+np, WCon{b, t}, Word.zero(1n+np), h)
          +ht : {t == Word.zero(np) : Word(np)} =
            Equal.cong(Word(1n+np), Word(np), z => SEP.word_tail(np, z), WCon{b, t}, Word.zero(1n+np), hw)
          %Equal.sym(Word(np), t, Word.zero(np), ht) : {SEP.fits_bits(0n, np, _) == True{} : Bool}
          SEP.fits_zero(0n, np)
    case 1n+_ 0n: {==}
    case 1n+kp 1n+np:
      match w:
        case WCon{_, t}: SEP.fits_mono(kp, np, t, h)

def SEP.fits_add(d: Nat, +k: Nat, +n: Nat, +w: Word(n), h: {SEP.fits_bits(k, n, w) == True{} : Bool}) ->
  {SEP.fits_bits(Nat.add(d, k), n, w) == True{} : Bool}:
  match d:
    case 0n: h
    case 1n+(+dp): SEP.fits_mono(Nat.add(dp, k), n, w, SEP.fits_add(dp, k, n, w, h))

def SEP.adc_zero_zero(m: Nat) -> {Word.adc(m, Word.zero(m), Word.zero(m), False{}, False{}) == Word.zero(m) : Word(m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      Equal.cong(Word(mp), Word(1n+mp), r => WCon{False{}, r},
        Word.adc(mp, Word.zero(mp), Word.zero(mp), False{}, False{}), Word.zero(mp), SEP.adc_zero_zero(mp))

def SEP.fits_adc(k: Nat, n: Nat, a: Word(n), b: Word(n), +c: Bool,
  ha: {SEP.fits_bits(k, n, a) == True{} : Bool},
  hb: {SEP.fits_bits(k, n, b) == True{} : Bool}
) -> {SEP.fits_bits(1n+k, n, Word.adc(n, a, b, False{}, c)) == True{} : Bool}:
  match k n:
    case 0n 0n: {==}
    case 0n 1n+(+np):
      +ea = WF.Word.cmp_eq(1n+np, a, Word.zero(1n+np), ha)
      +eb = WF.Word.cmp_eq(1n+np, b, Word.zero(1n+np), hb)
      %Equal.sym(Word(1n+np), a, Word.zero(1n+np), ea) : {SEP.fits_bits(1n, 1n+np, Word.adc(1n+np, _, b, False{}, c)) == True{} : Bool}
      %Equal.sym(Word(1n+np), b, Word.zero(1n+np), eb) : {SEP.fits_bits(1n, 1n+np, Word.adc(1n+np, Word.zero(1n+np), _, False{}, c)) == True{} : Bool}
      %Equal.sym(Word(1n+np), Word.adc(1n+np, Word.zero(1n+np), Word.zero(1n+np), False{}, c),
        WCon{WA.sum(False{}, False{}, c), Word.adc(np, Word.zero(np), Word.zero(np), False{}, WA.carry(False{}, False{}, c))},
        WA.adc.eq(np, False{}, False{}, c, Word.zero(np), Word.zero(np))) : {SEP.fits_bits(1n, 1n+np, _) == True{} : Bool}
      %Equal.sym(Word(np), Word.adc(np, Word.zero(np), Word.zero(np), False{}, False{}), Word.zero(np), SEP.adc_zero_zero(np)) :
        {SEP.fits_bits(0n, np, _) == True{} : Bool}
      SEP.fits_zero(0n, np)
    case 1n+_ 0n: {==}
    case 1n+(+kp) 1n+(+np):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          %Equal.sym(Word(1n+np), Word.adc(1n+np, WCon{x, at}, WCon{y, bt}, False{}, c),
            WCon{WA.sum(x, y, c), Word.adc(np, at, bt, False{}, WA.carry(x, y, c))},
            WA.adc.eq(np, x, y, c, at, bt)) : {SEP.fits_bits(2n+kp, 1n+np, _) == True{} : Bool}
          SEP.fits_adc(kp, np, at, bt, WA.carry(x, y, c), ha, hb)

def SEP.fits_cout(k: Nat, n: Nat, a: Word(n), b: Word(n), +c: Bool,
  hlt: {Nat.is_lt(k, n) == True{} : Bool},
  ha: {SEP.fits_bits(k, n, a) == True{} : Bool},
  hb: {SEP.fits_bits(k, n, b) == True{} : Bool}
) -> {WA.cout(n, a, b, c) == False{} : Bool}:
  match k n:
    case 0n 0n: WF.ft({WA.cout(0n, a, b, c) == False{} : Bool}, hlt)
    case 0n 1n+(+np):
      +ea = WF.Word.cmp_eq(1n+np, a, Word.zero(1n+np), ha)
      +eb = WF.Word.cmp_eq(1n+np, b, Word.zero(1n+np), hb)
      %Equal.sym(Word(1n+np), a, Word.zero(1n+np), ea) : {WA.cout(1n+np, _, b, c) == False{} : Bool}
      %Equal.sym(Word(1n+np), b, Word.zero(1n+np), eb) : {WA.cout(1n+np, Word.zero(1n+np), _, c) == False{} : Bool}
      WA.cout.zero(np)
    case 1n+_ 0n: WF.ft({WA.cout(0n, a, b, c) == False{} : Bool}, hlt)
    case 1n+kp 1n+np:
      match a b:
        case WCon{x, at} WCon{y, bt}:
          SEP.fits_cout(kp, np, at, bt, WA.carry(x, y, c), hlt, ha, hb)

def SEP.shl_put_zero(m: Nat) -> {Word.shl.put(m, False{}, Word.zero(m)) == Word.zero(m) : Word(m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      Equal.cong(Word(mp), Word(1n+mp), r => WCon{False{}, r}, Word.shl.put(mp, False{}, Word.zero(mp)), Word.zero(mp), SEP.shl_put_zero(mp))

def SEP.fits_shl_put(k: Nat, n: Nat, +c: Bool, w: Word(n),
  hw: {SEP.fits_bits(k, n, w) == True{} : Bool}
) -> {SEP.fits_bits(1n+k, n, Word.shl.put(n, c, w)) == True{} : Bool}:
  match k n:
    case 0n 0n: {==}
    case 0n 1n+(+np):
      +ew = WF.Word.cmp_eq(1n+np, w, Word.zero(1n+np), hw)
      %Equal.sym(Word(1n+np), w, Word.zero(1n+np), ew) : {SEP.fits_bits(1n, 1n+np, Word.shl.put(1n+np, c, _)) == True{} : Bool}
      %Equal.sym(Word(np), Word.shl.put(np, False{}, Word.zero(np)), Word.zero(np), SEP.shl_put_zero(np)) :
        {SEP.fits_bits(0n, np, _) == True{} : Bool}
      SEP.fits_zero(0n, np)
    case 1n+_ 0n: {==}
    case 1n+kp 1n+np:
      match w:
        case WCon{b, t}: SEP.fits_shl_put(kp, np, b, t, hw)

def SEP.fits_shl(+k: Nat, n: Nat, w: Word(n),
  hw: {SEP.fits_bits(k, n, w) == True{} : Bool}
) -> {SEP.fits_bits(1n+k, n, Word.shl(n, w)) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+np:
      match w:
        case WCon{b, t}: SEP.fits_shl_put(k, 1n+np, False{}, WCon{b, t}, hw)

def SEP.shl_put_nat(k: Nat, n: Nat, +c: Bool, w: Word(n),
  hlt: {Nat.is_lt(k, n) == True{} : Bool},
  hw: {SEP.fits_bits(k, n, w) == True{} : Bool}
) -> {Word.to_nat(n, Word.shl.put(n, c, w)) == WA.tn(c, Word.to_nat(n, w)) : Nat}:
  match k n:
    case 0n 0n: WF.ft({Word.to_nat(0n, Word.shl.put(0n, c, w)) == WA.tn(c, Word.to_nat(0n, w)) : Nat}, hlt)
    case 0n 1n+(+np):
      +ew = WF.Word.cmp_eq(1n+np, w, Word.zero(1n+np), hw)
      %Equal.sym(Word(1n+np), w, Word.zero(1n+np), ew) : {Word.to_nat(1n+np, Word.shl.put(1n+np, c, _)) == WA.tn(c, Word.to_nat(1n+np, _)) : Nat}
      %Equal.sym(Word(np), Word.shl.put(np, False{}, Word.zero(np)), Word.zero(np), SEP.shl_put_zero(np)) :
        {Word.to_nat(1n+np, WCon{c, _}) == WA.tn(c, Word.to_nat(1n+np, Word.zero(1n+np))) : Nat}
      %Equal.sym(Nat, Word.to_nat(1n+np, WCon{c, Word.zero(np)}), WA.tn(c, Word.to_nat(np, Word.zero(np))), WA.tn.eq(np, c, Word.zero(np))) :
        {_ == WA.tn(c, Word.to_nat(1n+np, Word.zero(1n+np))) : Nat}
      %Equal.sym(Nat, Word.to_nat(np, Word.zero(np)), 0n, SEP.zero_nat(np)) :
        {WA.tn(c, _) == WA.tn(c, Word.to_nat(1n+np, Word.zero(1n+np))) : Nat}
      %Equal.sym(Nat, Word.to_nat(1n+np, Word.zero(1n+np)), 0n, SEP.zero_nat(1n+np)) :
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
                SEP.shl_put_nat(kp, np, b, t, hlt, hw),
                Equal.sym(Nat, Word.to_nat(1n+np, WCon{b, t}), WA.tn(b, Word.to_nat(np, t)), WA.tn.eq(np, b, t)))))

def SEP.shl_nat(k: Nat, n: Nat, w: Word(n),
  hlt: {Nat.is_lt(k, n) == True{} : Bool},
  hw: {SEP.fits_bits(k, n, w) == True{} : Bool}
) -> {Word.to_nat(n, Word.shl(n, w)) == Nat.double(Word.to_nat(n, w)) : Nat}:
  match k n:
    case 0n 0n: WF.ft({Word.to_nat(0n, Word.shl(0n, w)) == Nat.double(Word.to_nat(0n, w)) : Nat}, hlt)
    case 1n+_ 0n: WF.ft({Word.to_nat(0n, Word.shl(0n, w)) == Nat.double(Word.to_nat(0n, w)) : Nat}, hlt)
    case _ 1n+np:
      match w:
        case WCon{b, t}: SEP.shl_put_nat(k, 1n+np, False{}, WCon{b, t}, hlt, hw)

def SEP.fits_shl_by(s: Nat, +k: Nat, +n: Nat, +w: Word(n),
  hw: {SEP.fits_bits(k, n, w) == True{} : Bool}
) -> {SEP.fits_bits(Nat.add(s, k), n, Sd.Word.shl_by(n, s, w)) == True{} : Bool}:
  match s:
    case 0n: hw
    case 1n+(+sp):
      %WA.add.succ(sp, k) : {SEP.fits_bits(_, n, Sd.Word.shl_by(n, sp, Word.shl(n, w))) == True{} : Bool}
      SEP.fits_shl_by(sp, 1n+k, n, Word.shl(n, w), SEP.fits_shl(k, n, w, hw))

def SEP.shl_by_nat(s: Nat, +k: Nat, +n: Nat, +w: Word(n),
  +hlt: {Nat.is_le(Nat.add(s, k), n) == True{} : Bool},
  +hw: {SEP.fits_bits(k, n, w) == True{} : Bool}
) -> {Word.to_nat(n, Sd.Word.shl_by(n, s, w)) == SEP.w.dn(s, Word.to_nat(n, w)) : Nat}:
  match s:
    case 0n: {==}
    case 1n+(+sp):
      +hlt0 : {Nat.is_lt(k, n) == True{} : Bool} =
        (%Equal.sym(Bool, Nat.is_lt(k, n), Nat.is_le(1n+k, n), SEP.w.lt.le1(k, n)) : {_ == True{} : Bool}
         SEP.le_trans(1n+k, 1n+Nat.add(sp, k), n, SEP.le_add_l(sp, k), hlt))
      +hle_next : {Nat.is_le(Nat.add(sp, 1n+k), n) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(sp, 1n+k), 1n+Nat.add(sp, k), WA.add.succ(sp, k)) : {Nat.is_le(_, n) == True{} : Bool}; hlt)
      Equal.trans(Nat, Word.to_nat(n, Sd.Word.shl_by(n, sp, Word.shl(n, w))),
        SEP.w.dn(sp, Word.to_nat(n, Word.shl(n, w))),
        Nat.double(SEP.w.dn(sp, Word.to_nat(n, w))),
        SEP.shl_by_nat(sp, 1n+k, n, Word.shl(n, w), hle_next, SEP.fits_shl(k, n, w, hw)),
        Equal.trans(Nat, SEP.w.dn(sp, Word.to_nat(n, Word.shl(n, w))), SEP.w.dn(sp, Nat.double(Word.to_nat(n, w))),
          Nat.double(SEP.w.dn(sp, Word.to_nat(n, w))),
          Equal.cong(Nat, Nat, z => SEP.w.dn(sp, z), Word.to_nat(n, Word.shl(n, w)), Nat.double(Word.to_nat(n, w)), SEP.shl_nat(k, n, w, hlt0, hw)),
          SEP.w.dn.double(sp, Word.to_nat(n, w))))

def SEP.fits_shr_pad(k: Nat, +n: Nat, w: Word(n),
  hw: {SEP.fits_bits(k, n, w) == True{} : Bool}
) -> {SEP.fits_bits(k, 1n+n, Word.shr.pad(n, w)) == True{} : Bool}:
  match k n:
    case 0n _:
      +ew = WF.Word.cmp_eq(n, w, Word.zero(n), hw)
      %Equal.sym(Word(n), w, Word.zero(n), ew) : {SEP.fits_bits(0n, 1n+n, Word.shr.pad(n, _)) == True{} : Bool}
      %Equal.sym(Word(1n+n), Word.shr.pad(n, Word.zero(n)), Word.zero(1n+n), RP.RP.shr_pad_zero(n)) :
        {SEP.fits_bits(0n, 1n+n, _) == True{} : Bool}
      SEP.fits_zero(0n, 1n+n)
    case 1n+kp 0n:
      match w:
        case WNil{}: SEP.fits_zero(kp, 0n)
    case 1n+kp 1n+np:
      match w:
        case WCon{_, t}: SEP.fits_shr_pad(kp, np, t, hw)

def SEP.fits_shr(+k: Nat, n: Nat, w: Word(n),
  hw: {SEP.fits_bits(1n+k, n, w) == True{} : Bool}
) -> {SEP.fits_bits(k, n, Word.shr(n, w)) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}: SEP.fits_zero(k, 0n)
    case 1n+np:
      match w:
        case WCon{_, t}: SEP.fits_shr_pad(k, np, t, hw)

def SEP.fits_shr_by(s: Nat, +k: Nat, +n: Nat, +w: Word(n),
  hw: {SEP.fits_bits(Nat.add(s, k), n, w) == True{} : Bool}
) -> {SEP.fits_bits(k, n, Sd.Word.shr_by(n, s, w)) == True{} : Bool}:
  match s:
    case 0n: hw
    case 1n+(+sp): SEP.fits_shr_by(sp, k, n, Word.shr(n, w), SEP.fits_shr(Nat.add(sp, k), n, w, hw))

def SEP.word_shr_nat(n: Nat, w: Word(n)) -> {Word.to_nat(n, Word.shr(n, w)) == SEP.w.half(Word.to_nat(n, w)) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+(+p):
      match w:
        case WCon{+b, +t}:
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{b, t}), WA.tn(b, Word.to_nat(p, t)), WA.tn.eq(p, b, t)) :
            {Word.to_nat(1n+p, Word.shr.pad(p, t)) == SEP.w.half(_) : Nat}
          Equal.trans(Nat, Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), SEP.w.half(WA.tn(b, Word.to_nat(p, t))),
            SEP.w.shrpad.nat(p, t),
            Equal.sym(Nat, SEP.w.half(WA.tn(b, Word.to_nat(p, t))), Word.to_nat(p, t), SEP.w.half.tn(b, Word.to_nat(p, t))))

def SEP.hn_half_comm(k: Nat, +x: Nat) -> {SEP.w.hn(k, SEP.w.half(x)) == SEP.w.half(SEP.w.hn(k, x)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+kp:
      Equal.cong(Nat, Nat, z => SEP.w.half(z), SEP.w.hn(kp, SEP.w.half(x)), SEP.w.half(SEP.w.hn(kp, x)), SEP.hn_half_comm(kp, x))

def SEP.word_shr_by_nat(+n: Nat, k: Nat, +w: Word(n)) ->
  {Word.to_nat(n, Sd.Word.shr_by(n, k, w)) == SEP.w.hn(k, Word.to_nat(n, w)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+(+kp):
      Equal.trans(Nat, Word.to_nat(n, Sd.Word.shr_by(n, kp, Word.shr(n, w))),
        SEP.w.hn(kp, Word.to_nat(n, Word.shr(n, w))), SEP.w.half(SEP.w.hn(kp, Word.to_nat(n, w))),
        SEP.word_shr_by_nat(n, kp, Word.shr(n, w)),
        Equal.trans(Nat, SEP.w.hn(kp, Word.to_nat(n, Word.shr(n, w))), SEP.w.hn(kp, SEP.w.half(Word.to_nat(n, w))), SEP.w.half(SEP.w.hn(kp, Word.to_nat(n, w))),
          Equal.cong(Nat, Nat, z => SEP.w.hn(kp, z), Word.to_nat(n, Word.shr(n, w)), SEP.w.half(Word.to_nat(n, w)), SEP.word_shr_nat(n, w)),
          SEP.hn_half_comm(kp, Word.to_nat(n, w))))

def SEP.low_zero(k: Nat, m: Nat) -> {Sd.Word.low(k, m, Word.zero(Nat.add(k, m))) == Word.zero(k) : Word(k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      Equal.cong(Word(kp), Word(1n+kp), r => WCon{False{}, r},
        Sd.Word.low(kp, m, Word.zero(Nat.add(kp, m))), Word.zero(kp), SEP.low_zero(kp, m))

def SEP.fits_low_nat(+k: Nat, +m: Nat, +w: Word(Nat.add(k, m)),
  h: {SEP.fits_bits(k, Nat.add(k, m), w) == True{} : Bool}
) -> {Word.to_nat(k, Sd.Word.low(k, m, w)) == Word.to_nat(Nat.add(k, m), w) : Nat}:
  +hp = SEP.fits_to_pad(k, m, w, h)
  Equal.trans(Nat, Word.to_nat(k, Sd.Word.low(k, m, w)),
    Word.to_nat(Nat.add(k, m), Sd.Word.pad(k, m, Sd.Word.low(k, m, w))), Word.to_nat(Nat.add(k, m), w),
    Equal.sym(Nat, Word.to_nat(Nat.add(k, m), Sd.Word.pad(k, m, Sd.Word.low(k, m, w))), Word.to_nat(k, Sd.Word.low(k, m, w)),
      SEP.pad_nat(k, m, Sd.Word.low(k, m, w))),
    Equal.cong(Word(Nat.add(k, m)), Nat, z => Word.to_nat(Nat.add(k, m), z),
      Sd.Word.pad(k, m, Sd.Word.low(k, m, w)), w,
      Equal.sym(Word(Nat.add(k, m)), w, Sd.Word.pad(k, m, Sd.Word.low(k, m, w)), hp)))

def SEP.fits_low_bits(k: Nat, +d: Nat, +m: Nat, w: Word(Nat.add(Nat.add(k, d), m)),
  h: {SEP.fits_bits(k, Nat.add(Nat.add(k, d), m), w) == True{} : Bool}
) -> {SEP.fits_bits(k, Nat.add(k, d), Sd.Word.low(Nat.add(k, d), m, w)) == True{} : Bool}:
  match k:
    case 0n:
      +ew = WF.Word.cmp_eq(Nat.add(d, m), w, Word.zero(Nat.add(d, m)), h)
      %Equal.sym(Word(Nat.add(d, m)), w, Word.zero(Nat.add(d, m)), ew) : {SEP.fits_bits(0n, d, Sd.Word.low(d, m, _)) == True{} : Bool}
      %Equal.sym(Word(d), Sd.Word.low(d, m, Word.zero(Nat.add(d, m))), Word.zero(d), SEP.low_zero(d, m)) :
        {SEP.fits_bits(0n, d, _) == True{} : Bool}
      SEP.fits_zero(0n, d)
    case 1n+kp:
      match w:
        case WCon{_, t}: SEP.fits_low_bits(kp, d, m, t, h)

def SEP.sub_zero_zero(m: Nat) -> {Word.adc(m, Word.zero(m), Word.zero(m), True{}, True{}) == Word.zero(m) : Word(m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      Equal.cong(Word(mp), Word(1n+mp), r => WCon{False{}, r},
        Word.adc(mp, Word.zero(mp), Word.zero(mp), True{}, True{}), Word.zero(mp), SEP.sub_zero_zero(mp))

def SEP.sub_pad_c(k: Nat, +m: Nat, a: Word(k), b: Word(k), +c: Bool,
  hco: {WA.cout(k, a, Word.not(k, b), c) == True{} : Bool}
) -> {Word.adc(Nat.add(k, m), Sd.Word.pad(k, m, a), Sd.Word.pad(k, m, b), True{}, c) ==
      Sd.Word.pad(k, m, Word.adc(k, a, b, True{}, c)) : Word(Nat.add(k, m))}:
  match k:
    case 0n:
      match a b c:
        case WNil{} WNil{} False{}:
          WF.ft({Word.adc(m, Word.zero(m), Word.zero(m), True{}, False{}) == Word.zero(m) : Word(m)}, hco)
        case WNil{} WNil{} True{}:
          SEP.sub_zero_zero(m)
    case 1n+(+kp):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          +s = WA.sum(x, Bool.not(y), c)
          +nc = WA.carry(x, Bool.not(y), c)
          %Equal.sym(Word(1n+Nat.add(kp, m)),
            Word.adc(1n+Nat.add(kp, m), WCon{x, Sd.Word.pad(kp, m, at)}, WCon{y, Sd.Word.pad(kp, m, bt)}, True{}, c),
            Word.adc(1n+Nat.add(kp, m), WCon{x, Sd.Word.pad(kp, m, at)}, Word.not(1n+Nat.add(kp, m), WCon{y, Sd.Word.pad(kp, m, bt)}), False{}, c),
            SEP.w.adc.not(1n+Nat.add(kp, m), WCon{x, Sd.Word.pad(kp, m, at)}, WCon{y, Sd.Word.pad(kp, m, bt)}, c)) :
            {_ == Sd.Word.pad(1n+kp, m, Word.adc(1n+kp, WCon{x, at}, WCon{y, bt}, True{}, c)) : Word(1n+Nat.add(kp, m))}
          %Equal.sym(Word(1n+kp), Word.adc(1n+kp, WCon{x, at}, WCon{y, bt}, True{}, c),
            Word.adc(1n+kp, WCon{x, at}, Word.not(1n+kp, WCon{y, bt}), False{}, c),
            SEP.w.adc.not(1n+kp, WCon{x, at}, WCon{y, bt}, c)) :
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
          %SEP.w.adc.not(Nat.add(kp, m), Sd.Word.pad(kp, m, at), Sd.Word.pad(kp, m, bt), nc) :
            {WCon{s, _} == WCon{s, Sd.Word.pad(kp, m, Word.adc(kp, at, Word.not(kp, bt), False{}, nc))} : Word(1n+Nat.add(kp, m))}
          %SEP.w.adc.not(kp, at, bt, nc) :
            {WCon{s, Word.adc(Nat.add(kp, m), Sd.Word.pad(kp, m, at), Sd.Word.pad(kp, m, bt), True{}, nc)} ==
             WCon{s, Sd.Word.pad(kp, m, _)} : Word(1n+Nat.add(kp, m))}
          Equal.cong(Word(Nat.add(kp, m)), Word(1n+Nat.add(kp, m)), r => WCon{s, r},
            Word.adc(Nat.add(kp, m), Sd.Word.pad(kp, m, at), Sd.Word.pad(kp, m, bt), True{}, nc),
            Sd.Word.pad(kp, m, Word.adc(kp, at, bt, True{}, nc)),
            SEP.sub_pad_c(kp, m, at, bt, nc, hco))

def SEP.sub_cout_true.if(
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
        SEP.w.sub.f(R, Av, NB, Bv, SEP.w.dn(k, 1n),
          (%SEP.w.dn.zero(k) : {Nat.add(R, _) == Nat.add(WA.B(True{}), Nat.add(Av, NB)) : Nat}
           %eco : {Nat.add(R, SEP.w.dn(k, WA.B(_))) == Nat.add(WA.B(True{}), Nat.add(Av, NB)) : Nat}
           SEP.w.adc.nat(k, a, Word.not(k, b), True{})),
          SEP.w.not.nat(k, b), SEP.w.lt.dn(k, Word.adc(k, a, Word.not(k, b), False{}, True{})), hle))

def SEP.sub_pad(+k: Nat, +m: Nat, +a: Word(k), +b: Word(k),
  hle: {Nat.is_le(Word.to_nat(k, b), Word.to_nat(k, a)) == True{} : Bool}
) -> {Word.sub(Nat.add(k, m), Sd.Word.pad(k, m, a), Sd.Word.pad(k, m, b)) == Sd.Word.pad(k, m, Word.sub(k, a, b)) : Word(Nat.add(k, m))}:
  SEP.sub_pad_c(k, m, a, b, True{}, SEP.sub_cout_true.if(WA.cout(k, a, Word.not(k, b), True{}), k, a, b, {==}, hle))

def SEP.dn_cong(+k: Nat, +a: Nat, +b: Nat, h: {a == b : Nat}) -> {SEP.w.dn(k, a) == SEP.w.dn(k, b) : Nat}:
  Equal.cong(Nat, Nat, z => SEP.w.dn(k, z), a, b, h)

def SEP.fits_of_le_ones(+k: Nat, +m: Nat, +w: Word(Nat.add(k, m)),
  hle: {Nat.is_le(Word.to_nat(Nat.add(k, m), w), Word.to_nat(k, SEP.w.ones(k))) == True{} : Bool}
) -> {SEP.fits_bits(k, Nat.add(k, m), w) == True{} : Bool}:
  +hcmp : {Cmp.is_le(Word.cmp(Nat.add(k, m), w, Sd.Word.pad(k, m, SEP.w.ones(k)))) == True{} : Bool} =
    (%WA.cmp.nat(Nat.add(k, m), w, Sd.Word.pad(k, m, SEP.w.ones(k))) : {Cmp.is_le(_) == True{} : Bool}
     %Equal.sym(Nat, Word.to_nat(Nat.add(k, m), Sd.Word.pad(k, m, SEP.w.ones(k))), Word.to_nat(k, SEP.w.ones(k)),
       SEP.pad_nat(k, m, SEP.w.ones(k))) : {Nat.is_le(Word.to_nat(Nat.add(k, m), w), _) == True{} : Bool}
     hle)
  +heq = WA.hz(k, m, w, SEP.w.ones(k), hcmp)
  %Equal.sym(Word(Nat.add(k, m)), w, Sd.Word.pad(k, m, Sd.Word.low(k, m, w)), heq) :
    {SEP.fits_bits(k, Nat.add(k, m), _) == True{} : Bool}
  SEP.fits_pad(k, m, Sd.Word.low(k, m, w))

def SEP.le_double_self(x: Nat) -> {Nat.is_le(x, Nat.double(x)) == True{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+(+xp):
      SEP.le_succ_r(xp, Nat.double(xp), SEP.le_double_self(xp))

def SEP.ones_succ_le(+k: Nat) -> {Nat.is_le(1n+Word.to_nat(k, SEP.w.ones(k)), Word.to_nat(1n+k, SEP.w.ones(1n+k))) == True{} : Bool}:
  %Equal.sym(Nat, Word.to_nat(1n+k, WCon{True{}, SEP.w.ones(k)}), WA.tn(True{}, Word.to_nat(k, SEP.w.ones(k))),
    WA.tn.eq(k, True{}, SEP.w.ones(k))) : {Nat.is_le(1n+Word.to_nat(k, SEP.w.ones(k)), _) == True{} : Bool}
  SEP.le_double_self(Word.to_nat(k, SEP.w.ones(k)))

def SEP.fits_lt_succ_ones(+k: Nat, +m: Nat, +T: Nat,
  h1: {1n+Word.to_nat(k, SEP.w.ones(k)) == T : Nat},
  +w: Word(Nat.add(k, m)),
  hlt: {Nat.is_lt(Word.to_nat(Nat.add(k, m), w), T) == True{} : Bool}
) -> {SEP.fits_bits(k, Nat.add(k, m), w) == True{} : Bool}:
  +hle : {Nat.is_le(Word.to_nat(Nat.add(k, m), w), Word.to_nat(k, SEP.w.ones(k))) == True{} : Bool} =
    (%SEP.w.lt.le1(Word.to_nat(Nat.add(k, m), w), 1n+Word.to_nat(k, SEP.w.ones(k))) : {_ == True{} : Bool}
     %Equal.sym(Nat, 1n+Word.to_nat(k, SEP.w.ones(k)), T, h1) : {Nat.is_lt(Word.to_nat(Nat.add(k, m), w), _) == True{} : Bool}
     hlt)
  SEP.fits_of_le_ones(k, m, w, hle)

def SEP.fits_le_succ_ones(+k: Nat, +m: Nat, +T: Nat,
  h1: {1n+Word.to_nat(k, SEP.w.ones(k)) == T : Nat},
  +w: Word(Nat.add(1n+k, m)),
  hle: {Nat.is_le(Word.to_nat(Nat.add(1n+k, m), w), T) == True{} : Bool}
) -> {SEP.fits_bits(1n+k, Nat.add(1n+k, m), w) == True{} : Bool}:
  +hle1 : {Nat.is_le(Word.to_nat(Nat.add(1n+k, m), w), 1n+Word.to_nat(k, SEP.w.ones(k))) == True{} : Bool} =
    (%Equal.sym(Nat, 1n+Word.to_nat(k, SEP.w.ones(k)), T, h1) : {Nat.is_le(Word.to_nat(Nat.add(1n+k, m), w), _) == True{} : Bool}; hle)
  SEP.fits_of_le_ones(1n+k, m, w,
    SEP.le_trans(Word.to_nat(Nat.add(1n+k, m), w), 1n+Word.to_nat(k, SEP.w.ones(k)), Word.to_nat(1n+k, SEP.w.ones(1n+k)),
      hle1, SEP.ones_succ_le(k)))

def SEP.fits32_of_lt_T(+T: Nat,
  h1: {1n+Word.to_nat(32n, SEP.w.ones(32n)) == T : Nat},
  +w: Word(64n),
  hlt: {Nat.is_lt(Word.to_nat(64n, w), T) == True{} : Bool}
) -> {SEP.fits_bits(32n, 64n, w) == True{} : Bool}:
  SEP.fits_lt_succ_ones(32n, 32n, T, h1, w, hlt)

def SEP.fits33_of_le_T(+T: Nat,
  h1: {1n+Word.to_nat(32n, SEP.w.ones(32n)) == T : Nat},
  +w: Word(64n),
  hle: {Nat.is_le(Word.to_nat(64n, w), T) == True{} : Bool}
) -> {SEP.fits_bits(33n, 64n, w) == True{} : Bool}:
  SEP.fits_le_succ_ones(32n, 31n, T, h1, w, hle)

def SEP.with_two32(
  -G: Type,
  k: @+T: Nat ->
     {1n+Word.to_nat(32n, SEP.w.ones(32n)) == T : Nat} ->
     {SEP.w.dn(16n, U32.to_nat(65536)) == T : Nat} -> G
) -> G:
  k(SEP.w.dn(32n, 1n), SEP.ones_nat(32n), SEP.w.pages.max())

# Constants as dn(16n, ...) without large unary Nats
def SEP.u64_65536_nat() -> {Word.to_nat(64n, Rt.Rt.u64(65536, 0)) == SEP.w.dn(16n, 1n) : Nat}:
  Equal.trans(Nat, Word.to_nat(64n, Rt.Rt.u64(65536, 0)), U32.to_nat(65536), SEP.w.dn(16n, 1n),
    SEP.pad_nat(32n, 32n, WA.bits(65536)), SEP.w.g16())

def SEP.u64_131072_nat() -> {Word.to_nat(64n, Rt.Rt.u64(131072, 0)) == SEP.w.dn(16n, 2n) : Nat}:
  Equal.trans(Nat, Word.to_nat(64n, Rt.Rt.u64(131072, 0)), Word.to_nat(64n, Sd.Word.shl_by(64n, 16n, Rt.Rt.u64(2, 0))), SEP.w.dn(16n, 2n),
    Equal.cong(Word(64n), Nat, w => Word.to_nat(64n, w), Rt.Rt.u64(131072, 0), Sd.Word.shl_by(64n, 16n, Rt.Rt.u64(2, 0)), {==}),
    Equal.trans(Nat, Word.to_nat(64n, Sd.Word.shl_by(64n, 16n, Rt.Rt.u64(2, 0))), SEP.w.dn(16n, Word.to_nat(64n, Rt.Rt.u64(2, 0))), SEP.w.dn(16n, 2n),
      SEP.shl_by_nat(16n, 2n, 64n, Rt.Rt.u64(2, 0), {==}, {==}),
      SEP.dn_cong(16n, Word.to_nat(64n, Rt.Rt.u64(2, 0)), 2n, {==})))

def SEP.u64_65535_pow() -> {1n+Word.to_nat(64n, Rt.Rt.u64(65535, 0)) == SEP.w.dn(16n, 1n) : Nat}:
  Equal.trans(Nat, 1n+Word.to_nat(64n, Rt.Rt.u64(65535, 0)), 1n+Word.to_nat(16n, SEP.w.ones(16n)), SEP.w.dn(16n, 1n),
    Equal.cong(Nat, Nat, z => 1n+z, Word.to_nat(64n, Rt.Rt.u64(65535, 0)), Word.to_nat(16n, SEP.w.ones(16n)),
      Equal.trans(Nat, Word.to_nat(64n, Rt.Rt.u64(65535, 0)), Word.to_nat(64n, Sd.Word.pad(16n, 48n, SEP.w.ones(16n))), Word.to_nat(16n, SEP.w.ones(16n)),
        Equal.cong(Word(64n), Nat, w => Word.to_nat(64n, w), Rt.Rt.u64(65535, 0), Sd.Word.pad(16n, 48n, SEP.w.ones(16n)), {==}),
        SEP.pad_nat(16n, 48n, SEP.w.ones(16n)))),
    SEP.ones_nat(16n))

# 8-byte alignment (lowest 3 bits are 000): implies low 32 bits != 4294967295!
def SEP.is_aligned8(w: Word(64n)) -> Bool:
  match w:
    case WCon{False{}, WCon{False{}, WCon{False{}, _}}}: True{}
    case _: False{}

def SEP.aligned8_shl3(w: Word(64n)) -> {SEP.is_aligned8(Sd.Word.shl_by(64n, 3n, w)) == True{} : Bool}:
  match w:
    case WCon{_, WCon{_, WCon{_, _}}}: {==}

def SEP.aligned8_add(a: Word(64n), b: Word(64n),
  ha: {SEP.is_aligned8(a) == True{} : Bool},
  hb: {SEP.is_aligned8(b) == True{} : Bool}
) -> {SEP.is_aligned8(Word.add(64n, a, b)) == True{} : Bool}:
  match a b:
    case WCon{False{}, WCon{False{}, WCon{False{}, _}}} WCon{False{}, WCon{False{}, WCon{False{}, _}}}: {==}
    case WCon{True{}, _} _: WF.ft({SEP.is_aligned8(Word.add(64n, a, b)) == True{} : Bool}, ha)
    case WCon{False{}, WCon{True{}, _}} _: WF.ft({SEP.is_aligned8(Word.add(64n, a, b)) == True{} : Bool}, ha)
    case WCon{False{}, WCon{False{}, WCon{True{}, _}}} _: WF.ft({SEP.is_aligned8(Word.add(64n, a, b)) == True{} : Bool}, ha)
    case _ WCon{True{}, _}: WF.ft({SEP.is_aligned8(Word.add(64n, a, b)) == True{} : Bool}, hb)
    case _ WCon{False{}, WCon{True{}, _}}: WF.ft({SEP.is_aligned8(Word.add(64n, a, b)) == True{} : Bool}, hb)
    case _ WCon{False{}, WCon{False{}, WCon{True{}, _}}}: WF.ft({SEP.is_aligned8(Word.add(64n, a, b)) == True{} : Bool}, hb)

def SEP.cmp_fin_f_t_ne(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, True{}, c)) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def SEP.aligned8_wrap_ne_neg1(w: Word(64n), ha: {SEP.is_aligned8(w) == True{} : Bool}) ->
  {U32.is_eq(Ex.Wasm.u32(w), 4294967295) == False{} : Bool}:
  match w:
    case WCon{False{}, WCon{False{}, WCon{False{}, t}}}:
      SEP.cmp_fin_f_t_ne(Word.cmp(31n, Sd.Word.low(31n, 32n, WCon{False{}, WCon{False{}, t}}), SEP.w.ones(31n)))
    case WCon{True{}, _}: WF.ft({U32.is_eq(Ex.Wasm.u32(w), 4294967295) == False{} : Bool}, ha)
    case WCon{False{}, WCon{True{}, _}}: WF.ft({U32.is_eq(Ex.Wasm.u32(w), 4294967295) == False{} : Bool}, ha)
    case WCon{False{}, WCon{False{}, WCon{True{}, _}}}: WF.ft({U32.is_eq(Ex.Wasm.u32(w), 4294967295) == False{} : Bool}, ha)

# Wasm.length32 soundness
def SEP.len32_if_some(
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
          +hinc = SEP.w.inc.nat(32n, aw, ez)
          +hnext = ih(U32.inc(U32{aw}), h)
          +h1 : {1n+Nat.add(A, L) == U32.to_nat(k) : Nat} = (%hinc : {Nat.add(_, L) == U32.to_nat(k) : Nat}; hnext)
          Equal.trans(Nat, Nat.add(A, 1n+L), 1n+Nat.add(A, L), U32.to_nat(k), WA.add.succ(A, L), h1)

def SEP.len32_go_some(
  xs: List<&2, Word(8n)>, +a: U32, +k: U32,
  h: {Wn.Wasm.length32.go(xs, a) == Some{k} : Maybe<&2, U32>}
) -> {Nat.add(U32.to_nat(a), List.length(&2, Word(8n), xs)) == U32.to_nat(k) : Nat}:
  match xs:
    case Nil{}:
      Equal.trans(Nat, Nat.add(U32.to_nat(a), 0n), U32.to_nat(a), U32.to_nat(k),
        WA.add.zero(U32.to_nat(a)),
        Equal.cong(U32, Nat, u => U32.to_nat(u), a, k, SEP.w.some.inj(U32, a, k, h)))
    case Con{_, +rest}:
      SEP.len32_if_some(U32.is_eq(a, 4294967295), a, rest, k, {==}, h,
        +c => hc => SEP.len32_go_some(rest, c, k, hc))

def SEP.len32_some(
  +xs: List<&2, Word(8n)>, +k: U32,
  h: {Wn.Wasm.length32(xs) == Some{k} : Maybe<&2, U32>}
) -> {List.length(&2, Word(8n), xs) == U32.to_nat(k) : Nat}:
  SEP.len32_go_some(xs, 0, k, h)

# Fuel monotonicity for Wasm.call.go & Wasm.call
def SEP.call_pushed_mono(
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

def SEP.call_go_step_mono(
  st: Ex.Wasm.Step, +k1: Nat, +k2: Nat, +m: Nat, +fx: Ex.Wasm.Fixed, +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>,
  ih: @fs: List<&2, Ex.Wasm.Frame> -> @st2: Ex.Wasm.Store -> @cs2: List<&2, Nat> ->
    Or({Wn.Wasm.call.go(k1, m, fx, fs, st2, cs2) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
       {Wn.Wasm.call.go(k1, m, fx, fs, st2, cs2) == Wn.Wasm.call.go(k2, m, fx, fs, st2, cs2) : Wn.Wasm.Call})
) -> Or({Wn.Wasm.call.stepped(st, callers, cs, m, fs => st2 => c => Wn.Wasm.call.go(k1, m, fx, fs, st2, c)) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
        {Wn.Wasm.call.stepped(st, callers, cs, m, fs => st2 => c => Wn.Wasm.call.go(k1, m, fx, fs, st2, c)) ==
         Wn.Wasm.call.stepped(st, callers, cs, m, fs => st2 => c => Wn.Wasm.call.go(k2, m, fx, fs, st2, c)) : Wn.Wasm.Call}):
  match st:
    case Ex.Wasm.Step.next{fr2, s2}: ih(Con{fr2, callers}, s2, cs)
    case Ex.Wasm.Step.call{callee, caller, s2}:
      SEP.call_pushed_mono(
        Wn.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers)),
        Con{callee, Con{caller, callers}}, s2, List.drop(&2, Nat, cs, 1n),
        fs => st2 => c => Wn.Wasm.call.go(k1, m, fx, fs, st2, c),
        fs => st2 => c => Wn.Wasm.call.go(k2, m, fx, fs, st2, c),
        ih)
    case Ex.Wasm.Step.tail{callee, s2}: ih(Con{callee, callers}, s2, cs)
    case Ex.Wasm.Step.done{rs, s2}:
      match callers:
        case Nil{}: Inr{{==}}
        case Con{Ex.Wasm.Frame{code, labels, results, stack, locals}, rest}:
          ih(Con{Ex.Wasm.Frame{code, labels, results, List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, rs), stack), locals}, rest}, s2, cs)
    case Ex.Wasm.Step.trap{_}: Inr{{==}}
    case Ex.Wasm.Step.throw{a, s2}:
      match callers:
        case Nil{}: Inr{{==}}
        case Con{Ex.Wasm.Frame{code, labels, results, stack, locals}, rest}:
          ih(Con{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.throw_ref{}, code}, labels, results, Con{Sx.Wasm.Value.exn{a}, stack}, locals}, rest}, s2, cs)

def SEP.call_go_mono(
  f1: Nat, f2: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, frames: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.call.go(f1, n, fx, frames, s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
        {Wn.Wasm.call.go(f1, n, fx, frames, s, cs) == Wn.Wasm.call.go(f2, n, fx, frames, s, cs) : Wn.Wasm.Call}):
  match f1 f2:
    case 0n _: Inl{{==}}
    case 1n+_ 0n:
      WF.ft(Or({Wn.Wasm.call.go(f1, n, fx, frames, s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
               {Wn.Wasm.call.go(f1, n, fx, frames, s, cs) == Wn.Wasm.call.go(0n, n, fx, frames, s, cs) : Wn.Wasm.Call}), hle)
    case 1n+(+k1) 1n+(+k2):
      match frames:
        case Nil{}: Inr{{==}}
        case Con{fr, +callers}:
          SEP.call_go_step_mono(Ex.Wasm.step(fx, fr, s), k1, k2, 1n+n, fx, callers, cs,
            fs => st2 => cs2 => SEP.call_go_mono(k1, k2, 1n+n, fx, fs, st2, cs2, hle))

def SEP.call_mono(
  +f1: Nat, +f2: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, func: Sx.Wasm.Func, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  hle: {Nat.is_le(f1, f2) == True{} : Bool}
) -> Or({Wn.Wasm.call(f1, fx, q, func, args, s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
        {Wn.Wasm.call(f1, fx, q, func, args, s, cs) == Wn.Wasm.call(f2, fx, q, func, args, s, cs) : Wn.Wasm.Call}):
  match func:
    case Sx.Wasm.Func{_, ls, body}:
      SEP.call_pushed_mono(
        Wn.Wasm.grants.call(cs, 1n),
        [Ex.Wasm.Frame{body, Nil{}, q, Nil{}, List.append(&2, Sx.Wasm.Value, args, Ex.Wasm.defaults(ls))}],
        s, List.drop(&2, Nat, cs, 1n),
        fs => st => c => Wn.Wasm.call.go(f1, 0n, fx, fs, st, c),
        fs => st => c => Wn.Wasm.call.go(f2, 0n, fx, fs, st, c),
        fs => st => c => SEP.call_go_mono(f1, f2, 0n, fx, fs, st, c, hle))

def SEP.call_is_nd(c: Wn.Wasm.Call) -> Bool:
  match c:
    case Wn.Wasm.Call.not_done{}: True{}
    case _: False{}

def SEP.call_enough_fuel.of(
  +f: Nat, +N: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +func: Sx.Wasm.Func, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  +X: Wn.Wasm.Call,
  hX: {Wn.Wasm.call(N, fx, q, func, args, s, cs) == X : Wn.Wasm.Call},
  hnd: {SEP.call_is_nd(X) == False{} : Bool},
  hm: Or({Wn.Wasm.call(N, fx, q, func, args, s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
         {Wn.Wasm.call(N, fx, q, func, args, s, cs) == Wn.Wasm.call(f, fx, q, func, args, s, cs) : Wn.Wasm.Call})
) -> {Wn.Wasm.call(f, fx, q, func, args, s, cs) == X : Wn.Wasm.Call}:
  match hm:
    case Inl{h1}:
      +h2 : {X == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call} = Equal.trans(Wn.Wasm.Call, X, Wn.Wasm.call(N, fx, q, func, args, s, cs), Wn.Wasm.Call.not_done{}, Equal.sym(Wn.Wasm.Call, Wn.Wasm.call(N, fx, q, func, args, s, cs), X, hX), h1)
      WF.ft({Wn.Wasm.call(f, fx, q, func, args, s, cs) == X : Wn.Wasm.Call},
        Equal.trans(Bool, False{}, SEP.call_is_nd(X), True{}, Equal.sym(Bool, SEP.call_is_nd(X), False{}, hnd),
          Equal.cong(Wn.Wasm.Call, Bool, c => SEP.call_is_nd(c), X, Wn.Wasm.Call.not_done{}, h2)))
    case Inr{h1}:
      Equal.trans(Wn.Wasm.Call, Wn.Wasm.call(f, fx, q, func, args, s, cs), Wn.Wasm.call(N, fx, q, func, args, s, cs), X,
        Equal.sym(Wn.Wasm.Call, Wn.Wasm.call(N, fx, q, func, args, s, cs), Wn.Wasm.call(f, fx, q, func, args, s, cs), h1), hX)

def SEP.call_enough_fuel(
  +f: Nat, +N: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +func: Sx.Wasm.Func, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  +X: Wn.Wasm.Call,
  hX: {Wn.Wasm.call(N, fx, q, func, args, s, cs) == X : Wn.Wasm.Call},
  hnd: {SEP.call_is_nd(X) == False{} : Bool},
  hle: {Nat.is_le(N, f) == True{} : Bool}
) -> {Wn.Wasm.call(f, fx, q, func, args, s, cs) == X : Wn.Wasm.Call}:
  SEP.call_enough_fuel.of(f, N, fx, q, func, args, s, cs, X, hX, hnd, SEP.call_mono(N, f, fx, q, func, args, s, cs, hle))

def SEP.call_any_fuel.of(
  +f: Nat, +N: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +func: Sx.Wasm.Func, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  +X: Wn.Wasm.Call,
  hX: {Wn.Wasm.call(N, fx, q, func, args, s, cs) == X : Wn.Wasm.Call},
  hm: Or({Wn.Wasm.call(f, fx, q, func, args, s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
         {Wn.Wasm.call(f, fx, q, func, args, s, cs) == Wn.Wasm.call(N, fx, q, func, args, s, cs) : Wn.Wasm.Call})
) -> Or({Wn.Wasm.call(f, fx, q, func, args, s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
        {Wn.Wasm.call(f, fx, q, func, args, s, cs) == X : Wn.Wasm.Call}):
  match hm:
    case Inl{h1}: Inl{h1}
    case Inr{h1}: Inr{Equal.trans(Wn.Wasm.Call, Wn.Wasm.call(f, fx, q, func, args, s, cs), Wn.Wasm.call(N, fx, q, func, args, s, cs), X, h1, hX)}

def SEP.call_any_fuel.if(
  b: Bool, +f: Nat, +N: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +func: Sx.Wasm.Func, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  +X: Wn.Wasm.Call,
  eb: {Nat.is_le(f, N) == b : Bool},
  hX: {Wn.Wasm.call(N, fx, q, func, args, s, cs) == X : Wn.Wasm.Call},
  hnd: {SEP.call_is_nd(X) == False{} : Bool}
) -> Or({Wn.Wasm.call(f, fx, q, func, args, s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
        {Wn.Wasm.call(f, fx, q, func, args, s, cs) == X : Wn.Wasm.Call}):
  match b:
    case True{}: SEP.call_any_fuel.of(f, N, fx, q, func, args, s, cs, X, hX, SEP.call_mono(f, N, fx, q, func, args, s, cs, eb))
    case False{}: Inr{SEP.call_enough_fuel(f, N, fx, q, func, args, s, cs, X, hX, hnd, SEP.le_total_false(f, N, eb))}

def SEP.call_any_fuel(
  +f: Nat, +N: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +func: Sx.Wasm.Func, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  +X: Wn.Wasm.Call,
  hX: {Wn.Wasm.call(N, fx, q, func, args, s, cs) == X : Wn.Wasm.Call},
  hnd: {SEP.call_is_nd(X) == False{} : Bool}
) -> Or({Wn.Wasm.call(f, fx, q, func, args, s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
        {Wn.Wasm.call(f, fx, q, func, args, s, cs) == X : Wn.Wasm.Call}):
  SEP.call_any_fuel.if(Nat.is_le(f, N), f, N, fx, q, func, args, s, cs, X, {==}, hX, hnd)

# ==============================================================================
# Section 2: Linear Memory Trie, Header, Slice, and Free-List Lemmas
# ==============================================================================

def SEP.get_byte(n: Nat, w: Word(n), m: Mm.Wasm.Bytes) -> Word(8n):
  match n:
    case 0n:
      match m:
        case Mm.Wasm.Bytes.byte{b}: b
        case _: Word.zero(8n)
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          match m:
            case Mm.Wasm.Bytes.node{lo, _}: SEP.get_byte(p, t, lo)
            case _: Word.zero(8n)
        case WCon{True{}, t}:
          match m:
            case Mm.Wasm.Bytes.node{_, hi}: SEP.get_byte(p, t, hi)
            case _: Word.zero(8n)

def SEP.get_u32(m: Mm.Wasm.Bytes, a: U32) -> Word(8n):
  match a:
    case U32{w}: SEP.get_byte(32n, w, m)

def SEP.peek_eq(n: Nat, w: Word(n), m: Mm.Wasm.Bytes) ->
  {Ex.Wasm.Bytes.peek(n, w, m) == Ex.Wasm.Peek{SEP.get_byte(n, w, m), m} : Ex.Wasm.Peek<Word(8n)>}:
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
              %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.Bytes.peek(p, t, lo), Ex.Wasm.Peek{SEP.get_byte(p, t, lo), lo}, SEP.peek_eq(p, t, lo)) :
                {Ex.Wasm.Bytes.peek.lo(_, hi) == Ex.Wasm.Peek{SEP.get_byte(p, t, lo), Mm.Wasm.Bytes.node{lo, hi}} : Ex.Wasm.Peek<Word(8n)>}
              {==}
            case Mm.Wasm.Bytes.zero{}: {==}
            case Mm.Wasm.Bytes.byte{_}: {==}
        case WCon{True{}, +t}:
          match m:
            case Mm.Wasm.Bytes.node{+lo, +hi}:
              %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.Bytes.peek(p, t, hi), Ex.Wasm.Peek{SEP.get_byte(p, t, hi), hi}, SEP.peek_eq(p, t, hi)) :
                {Ex.Wasm.Bytes.peek.hi(lo, _) == Ex.Wasm.Peek{SEP.get_byte(p, t, hi), Mm.Wasm.Bytes.node{lo, hi}} : Ex.Wasm.Peek<Word(8n)>}
              {==}
            case Mm.Wasm.Bytes.zero{}: {==}
            case Mm.Wasm.Bytes.byte{_}: {==}

def SEP.get_zero(n: Nat, w: Word(n)) -> {SEP.get_byte(n, w, Mm.Wasm.Bytes.zero{}) == Word.zero(8n) : Word(8n)}:
  match n:
    case 0n: {==}
    case 1n+p:
      match w:
        case WCon{False{}, _}: {==}
        case WCon{True{}, _}: {==}

def SEP.bool_eq(x: Bool, y: Bool) -> Bool:
  match x y:
    case True{} True{}: True{}
    case False{} False{}: True{}
    case _ _: False{}

def SEP.cmp_fin_eq_bool(x: Bool, y: Bool, c: Cmp) ->
  {Cmp.is_eq(Word.cmp.fin(x, y, c)) == Bool.and(SEP.bool_eq(x, y), Cmp.is_eq(c)) : Bool}:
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

def SEP.get_set_zero(+p: Nat, +t1: Word(p), +t2: Word(p), +b: Word(8n),
  ih: {SEP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, Mm.Wasm.Bytes.zero{}, b)) ==
       Bool.pick(Word(8n), Cmp.is_eq(Word.cmp(p, t1, t2)), b, SEP.get_byte(p, t1, Mm.Wasm.Bytes.zero{})) : Word(8n)}
) -> {SEP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, Mm.Wasm.Bytes.zero{}, b)) ==
      Bool.pick(Word(8n), Cmp.is_eq(Word.cmp(p, t1, t2)), b, Word.zero(8n)) : Word(8n)}:
  Equal.trans(Word(8n), SEP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, Mm.Wasm.Bytes.zero{}, b)),
    Bool.pick(Word(8n), Cmp.is_eq(Word.cmp(p, t1, t2)), b, SEP.get_byte(p, t1, Mm.Wasm.Bytes.zero{})),
    Bool.pick(Word(8n), Cmp.is_eq(Word.cmp(p, t1, t2)), b, Word.zero(8n)),
    ih,
    Equal.cong(Word(8n), Word(8n), z => Bool.pick(Word(8n), Cmp.is_eq(Word.cmp(p, t1, t2)), b, z),
      SEP.get_byte(p, t1, Mm.Wasm.Bytes.zero{}), Word.zero(8n), SEP.get_zero(p, t1)))

def SEP.get_set(n: Nat, w1: Word(n), w2: Word(n), m: Mm.Wasm.Bytes, +b: Word(8n)) ->
  {SEP.get_byte(n, w1, Ex.Wasm.Bytes.set(n, w2, m, b)) ==
   Bool.pick(Word(8n), Cmp.is_eq(Word.cmp(n, w1, w2)), b, SEP.get_byte(n, w1, m)) : Word(8n)}:
  match n:
    case 0n:
      match w1 w2:
        case WNil{} WNil{}: {==}
    case 1n+(+p):
      match w1 w2 m:
        case WCon{False{}, +t1} WCon{False{}, +t2} Mm.Wasm.Bytes.node{lo, _}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, t1, t2))), Cmp.is_eq(Word.cmp(p, t1, t2)),
            SEP.cmp_fin_eq_bool(False{}, False{}, Word.cmp(p, t1, t2))) :
            {SEP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, lo, b)) == Bool.pick(Word(8n), _, b, SEP.get_byte(p, t1, lo)) : Word(8n)}
          SEP.get_set(p, t1, t2, lo, b)
        case WCon{False{}, +t1} WCon{False{}, +t2} Mm.Wasm.Bytes.zero{}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, t1, t2))), Cmp.is_eq(Word.cmp(p, t1, t2)),
            SEP.cmp_fin_eq_bool(False{}, False{}, Word.cmp(p, t1, t2))) :
            {SEP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, Mm.Wasm.Bytes.zero{}, b)) == Bool.pick(Word(8n), _, b, Word.zero(8n)) : Word(8n)}
          SEP.get_set_zero(p, t1, t2, b, SEP.get_set(p, t1, t2, Mm.Wasm.Bytes.zero{}, b))
        case WCon{False{}, +t1} WCon{False{}, +t2} Mm.Wasm.Bytes.byte{_}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, t1, t2))), Cmp.is_eq(Word.cmp(p, t1, t2)),
            SEP.cmp_fin_eq_bool(False{}, False{}, Word.cmp(p, t1, t2))) :
            {SEP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, Mm.Wasm.Bytes.zero{}, b)) == Bool.pick(Word(8n), _, b, Word.zero(8n)) : Word(8n)}
          SEP.get_set_zero(p, t1, t2, b, SEP.get_set(p, t1, t2, Mm.Wasm.Bytes.zero{}, b))
        case WCon{True{}, +t1} WCon{True{}, +t2} Mm.Wasm.Bytes.node{_, hi}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, t1, t2))), Cmp.is_eq(Word.cmp(p, t1, t2)),
            SEP.cmp_fin_eq_bool(True{}, True{}, Word.cmp(p, t1, t2))) :
            {SEP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, hi, b)) == Bool.pick(Word(8n), _, b, SEP.get_byte(p, t1, hi)) : Word(8n)}
          SEP.get_set(p, t1, t2, hi, b)
        case WCon{True{}, +t1} WCon{True{}, +t2} Mm.Wasm.Bytes.zero{}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, t1, t2))), Cmp.is_eq(Word.cmp(p, t1, t2)),
            SEP.cmp_fin_eq_bool(True{}, True{}, Word.cmp(p, t1, t2))) :
            {SEP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, Mm.Wasm.Bytes.zero{}, b)) == Bool.pick(Word(8n), _, b, Word.zero(8n)) : Word(8n)}
          SEP.get_set_zero(p, t1, t2, b, SEP.get_set(p, t1, t2, Mm.Wasm.Bytes.zero{}, b))
        case WCon{True{}, +t1} WCon{True{}, +t2} Mm.Wasm.Bytes.byte{_}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, t1, t2))), Cmp.is_eq(Word.cmp(p, t1, t2)),
            SEP.cmp_fin_eq_bool(True{}, True{}, Word.cmp(p, t1, t2))) :
            {SEP.get_byte(p, t1, Ex.Wasm.Bytes.set(p, t2, Mm.Wasm.Bytes.zero{}, b)) == Bool.pick(Word(8n), _, b, Word.zero(8n)) : Word(8n)}
          SEP.get_set_zero(p, t1, t2, b, SEP.get_set(p, t1, t2, Mm.Wasm.Bytes.zero{}, b))
        case WCon{False{}, +t1} WCon{True{}, +t2} Mm.Wasm.Bytes.node{lo, _}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, t1, t2))), False{},
            SEP.cmp_fin_eq_bool(False{}, True{}, Word.cmp(p, t1, t2))) :
            {SEP.get_byte(p, t1, lo) == Bool.pick(Word(8n), _, b, SEP.get_byte(p, t1, lo)) : Word(8n)}
          {==}
        case WCon{False{}, +t1} WCon{True{}, +t2} Mm.Wasm.Bytes.zero{}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, t1, t2))), False{},
            SEP.cmp_fin_eq_bool(False{}, True{}, Word.cmp(p, t1, t2))) :
            {SEP.get_byte(p, t1, Mm.Wasm.Bytes.zero{}) == Bool.pick(Word(8n), _, b, Word.zero(8n)) : Word(8n)}
          SEP.get_zero(p, t1)
        case WCon{False{}, +t1} WCon{True{}, +t2} Mm.Wasm.Bytes.byte{_}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, t1, t2))), False{},
            SEP.cmp_fin_eq_bool(False{}, True{}, Word.cmp(p, t1, t2))) :
            {SEP.get_byte(p, t1, Mm.Wasm.Bytes.zero{}) == Bool.pick(Word(8n), _, b, Word.zero(8n)) : Word(8n)}
          SEP.get_zero(p, t1)
        case WCon{True{}, +t1} WCon{False{}, +t2} Mm.Wasm.Bytes.node{_, hi}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, t1, t2))), False{},
            SEP.cmp_fin_eq_bool(True{}, False{}, Word.cmp(p, t1, t2))) :
            {SEP.get_byte(p, t1, hi) == Bool.pick(Word(8n), _, b, SEP.get_byte(p, t1, hi)) : Word(8n)}
          {==}
        case WCon{True{}, +t1} WCon{False{}, +t2} Mm.Wasm.Bytes.zero{}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, t1, t2))), False{},
            SEP.cmp_fin_eq_bool(True{}, False{}, Word.cmp(p, t1, t2))) :
            {SEP.get_byte(p, t1, Mm.Wasm.Bytes.zero{}) == Bool.pick(Word(8n), _, b, Word.zero(8n)) : Word(8n)}
          SEP.get_zero(p, t1)
        case WCon{True{}, +t1} WCon{False{}, +t2} Mm.Wasm.Bytes.byte{_}:
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, t1, t2))), False{},
            SEP.cmp_fin_eq_bool(True{}, False{}, Word.cmp(p, t1, t2))) :
            {SEP.get_byte(p, t1, Mm.Wasm.Bytes.zero{}) == Bool.pick(Word(8n), _, b, Word.zero(8n)) : Word(8n)}
          SEP.get_zero(p, t1)

def SEP.mm_set_eq_ex_set(d: Nat, +k: Nat, w: Word(Nat.add(d, k)), m: Mm.Wasm.Bytes, +b: Word(8n)) ->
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
                SEP.mm_set_eq_ex_set(p, k, t, lo, b))
            case Mm.Wasm.Bytes.zero{}:
              Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, x => Mm.Wasm.Bytes.node{x, Mm.Wasm.Bytes.zero{}},
                Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b), Ex.Wasm.Bytes.set(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero{}, b),
                SEP.mm_set_eq_ex_set(p, k, t, Mm.Wasm.Bytes.zero{}, b))
            case Mm.Wasm.Bytes.byte{_}:
              Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, x => Mm.Wasm.Bytes.node{x, Mm.Wasm.Bytes.zero{}},
                Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b), Ex.Wasm.Bytes.set(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero{}, b),
                SEP.mm_set_eq_ex_set(p, k, t, Mm.Wasm.Bytes.zero{}, b))
        case WCon{True{}, +t}:
          match m:
            case Mm.Wasm.Bytes.node{lo, hi}:
              Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, x => Mm.Wasm.Bytes.node{lo, x},
                Mm.Wasm.Bytes.set.go(p, k, t, hi, b), Ex.Wasm.Bytes.set(p, Sd.Word.low(p, k, t), hi, b),
                SEP.mm_set_eq_ex_set(p, k, t, hi, b))
            case Mm.Wasm.Bytes.zero{}:
              Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, x => Mm.Wasm.Bytes.node{Mm.Wasm.Bytes.zero{}, x},
                Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b), Ex.Wasm.Bytes.set(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero{}, b),
                SEP.mm_set_eq_ex_set(p, k, t, Mm.Wasm.Bytes.zero{}, b))
            case Mm.Wasm.Bytes.byte{_}:
              Equal.cong(Mm.Wasm.Bytes, Mm.Wasm.Bytes, x => Mm.Wasm.Bytes.node{Mm.Wasm.Bytes.zero{}, x},
                Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b), Ex.Wasm.Bytes.set(p, Sd.Word.low(p, k, t), Mm.Wasm.Bytes.zero{}, b),
                SEP.mm_set_eq_ex_set(p, k, t, Mm.Wasm.Bytes.zero{}, b))

def SEP.mm_get_eq_get_byte(d: Nat, +k: Nat, w: Word(Nat.add(d, k)), m: Mm.Wasm.Bytes) ->
  {Mm.Wasm.Bytes.get.go(d, k, w, m) == SEP.get_byte(d, Sd.Word.low(d, k, w), m) : Word(8n)}:
  match d:
    case 0n:
      match m:
        case Mm.Wasm.Bytes.byte{_}: {==}
        case Mm.Wasm.Bytes.zero{}: {==}
        case Mm.Wasm.Bytes.node{_, _}: {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          match m:
            case Mm.Wasm.Bytes.node{lo, _}: SEP.mm_get_eq_get_byte(p, k, t, lo)
            case Mm.Wasm.Bytes.zero{}: {==}
            case Mm.Wasm.Bytes.byte{_}: {==}
        case WCon{True{}, t}:
          match m:
            case Mm.Wasm.Bytes.node{_, hi}: SEP.mm_get_eq_get_byte(p, k, t, hi)
            case Mm.Wasm.Bytes.zero{}: {==}
            case Mm.Wasm.Bytes.byte{_}: {==}

def SEP.mm_get_eq_get_u32(+a: Word(64n), +m: Mm.Wasm.Bytes) ->
  {Mm.Wasm.Bytes.get(False{}, a, m) == SEP.get_u32(m, Ex.Wasm.u32(a)) : Word(8n)}:
  SEP.mm_get_eq_get_byte(32n, 32n, a, m)

def SEP.read8_eq(m: Mm.Wasm.Bytes, a: U32) ->
  {Ex.Wasm.read8(m, a) == Ex.Wasm.Peek{SEP.get_u32(m, a), m} : Ex.Wasm.Peek<Word(8n)>}:
  match a:
    case U32{w}: SEP.peek_eq(32n, w, m)

def SEP.get_write8(m: Mm.Wasm.Bytes, a1: U32, a2: U32, +b: Word(8n)) ->
  {SEP.get_u32(Ex.Wasm.write8(m, a2, b), a1) == Bool.pick(Word(8n), U32.is_eq(a1, a2), b, SEP.get_u32(m, a1)) : Word(8n)}:
  match a1 a2:
    case U32{w1} U32{w2}: SEP.get_set(32n, w1, w2, m, b)

def SEP.get_write8_same(m: Mm.Wasm.Bytes, +a: U32, +b: Word(8n)) ->
  {SEP.get_u32(Ex.Wasm.write8(m, a, b), a) == b : Word(8n)}:
  match a:
    case U32{+w}:
      +hrefl : {U32.is_eq(U32{w}, U32{w}) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_eq(U32{w}, U32{w}), Nat.is_eq(Word.to_nat(32n, w), Word.to_nat(32n, w)), SEP.w.u32.eq.nat(U32{w}, U32{w})) : {_ == True{} : Bool}
         %Equal.sym(Cmp, Nat.cmp(Word.to_nat(32n, w), Word.to_nat(32n, w)), EQ{}, SEP.w.cmp.refl(Word.to_nat(32n, w))) : {Cmp.is_eq(_) == True{} : Bool}
         {==})
      Equal.trans(Word(8n), SEP.get_u32(Ex.Wasm.write8(m, U32{w}, b), U32{w}),
        Bool.pick(Word(8n), U32.is_eq(U32{w}, U32{w}), b, SEP.get_u32(m, U32{w})), b,
        SEP.get_write8(m, U32{w}, U32{w}, b),
        (%Equal.sym(Bool, U32.is_eq(U32{w}, U32{w}), True{}, hrefl) : {Bool.pick(Word(8n), _, b, SEP.get_u32(m, U32{w})) == b : Word(8n)}; {==}))

def SEP.get_write8_other(m: Mm.Wasm.Bytes, +a1: U32, +a2: U32, +b: Word(8n),
  hne: {U32.is_eq(a1, a2) == False{} : Bool}
) -> {SEP.get_u32(Ex.Wasm.write8(m, a2, b), a1) == SEP.get_u32(m, a1) : Word(8n)}:
  Equal.trans(Word(8n), SEP.get_u32(Ex.Wasm.write8(m, a2, b), a1),
    Bool.pick(Word(8n), U32.is_eq(a1, a2), b, SEP.get_u32(m, a1)), SEP.get_u32(m, a1),
    SEP.get_write8(m, a1, a2, b),
    (%Equal.sym(Bool, U32.is_eq(a1, a2), False{}, hne) : {Bool.pick(Word(8n), _, b, SEP.get_u32(m, a1)) == SEP.get_u32(m, a1) : Word(8n)}; {==}))

def SEP.get_mm_set(+m: Mm.Wasm.Bytes, +a1: U32, +a2: Word(64n), +b: Word(8n)) ->
  {SEP.get_u32(Mm.Wasm.Bytes.set(False{}, a2, m, b), a1) ==
   Bool.pick(Word(8n), U32.is_eq(a1, Ex.Wasm.u32(a2)), b, SEP.get_u32(m, a1)) : Word(8n)}:
  %Equal.sym(Mm.Wasm.Bytes, Mm.Wasm.Bytes.set(False{}, a2, m, b), Ex.Wasm.write8(m, Ex.Wasm.u32(a2), b),
    SEP.mm_set_eq_ex_set(32n, 32n, a2, m, b)) :
    {SEP.get_u32(_, a1) == Bool.pick(Word(8n), U32.is_eq(a1, Ex.Wasm.u32(a2)), b, SEP.get_u32(m, a1)) : Word(8n)}
  SEP.get_write8(m, a1, Ex.Wasm.u32(a2), b)

# General 8-byte header write: mem[0..4] := pw, mem[4..8] := lw
def SEP.store_hdr(m: Mm.Wasm.Bytes, pw: Word(32n), lw: Word(32n)) -> Mm.Wasm.Bytes:
  Mm.Wasm.Bytes.write(4n, False{}, Rt.Rt.u64(4, 0),
    Mm.Wasm.Bytes.write(4n, False{}, Word.zero(64n), m, pw), lw)

def SEP.or_false_r(b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def SEP.word_or_zero_r(n: Nat, w: Word(n)) -> {Word.or(n, w, Word.zero(n)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          %Equal.sym(Bool, Bool.or(b, False{}), b, SEP.or_false_r(b)) : {WCon{_, Word.or(p, t, Word.zero(p))} == WCon{b, t} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), r => WCon{b, r}, Word.or(p, t, Word.zero(p)), t, SEP.word_or_zero_r(p, t))

def SEP.word_or_zero_l(n: Nat, w: Word(n)) -> {Word.or(n, Word.zero(n), w) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{b, r}, Word.or(p, Word.zero(p), t), t, SEP.word_or_zero_l(p, t))

def SEP.word_or_cat(k: Nat, -m: Nat, a1: Word(k), b1: Word(k), a2: Word(m), b2: Word(m)) ->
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
            SEP.word_or_cat(p, m, at, bt, a2, b2))

def SEP.word_or_pad_cat(+k: Nat, +m: Nat, +a: Word(k), +b: Word(m)) ->
  {Word.or(Nat.add(k, m), Sd.Word.pad(k, m, a), Sd.Word.cat(k, m, Word.zero(k), b)) == Sd.Word.cat(k, m, a, b) : Word(Nat.add(k, m))}:
  %Equal.sym(Word(Nat.add(k, m)), Sd.Word.pad(k, m, a), Sd.Word.cat(k, m, a, Word.zero(m)), RP.RP.word_pad_is_cat(k, m, a)) :
    {Word.or(Nat.add(k, m), _, Sd.Word.cat(k, m, Word.zero(k), b)) == Sd.Word.cat(k, m, a, b) : Word(Nat.add(k, m))}
  %Equal.sym(Word(Nat.add(k, m)), Word.or(Nat.add(k, m), Sd.Word.cat(k, m, a, Word.zero(m)), Sd.Word.cat(k, m, Word.zero(k), b)),
    Sd.Word.cat(k, m, Word.or(k, a, Word.zero(k)), Word.or(m, Word.zero(m), b)),
    SEP.word_or_cat(k, m, a, Word.zero(k), Word.zero(m), b)) :
    {_ == Sd.Word.cat(k, m, a, b) : Word(Nat.add(k, m))}
  %Equal.sym(Word(k), Word.or(k, a, Word.zero(k)), a, SEP.word_or_zero_r(k, a)) :
    {Sd.Word.cat(k, m, _, Word.or(m, Word.zero(m), b)) == Sd.Word.cat(k, m, a, b) : Word(Nat.add(k, m))}
  %Equal.sym(Word(m), Word.or(m, Word.zero(m), b), b, SEP.word_or_zero_l(m, b)) :
    {Sd.Word.cat(k, m, a, _) == Sd.Word.cat(k, m, a, b) : Word(Nat.add(k, m))}
  {==}

def SEP.u32_shln8(b: Word(8n)) ->
  {U32.shln(Sd.Byte.to_u32(b), 8n) == U32{Sd.Word.cat(8n, 24n, Word.zero(8n), Sd.Word.pad(8n, 16n, b))} : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def SEP.u32_shln16(b: Word(8n)) ->
  {U32.shln(Sd.Byte.to_u32(b), 16n) == U32{Sd.Word.cat(16n, 16n, Word.zero(16n), Sd.Word.pad(8n, 8n, b))} : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def SEP.u32_shln24(b: Word(8n)) ->
  {U32.shln(Sd.Byte.to_u32(b), 24n) == U32{Sd.Word.cat(24n, 8n, Word.zero(24n), b)} : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def SEP.cat8_pad16(b0: Word(8n), +b1: Word(8n)) ->
  {Sd.Word.cat(8n, 24n, b0, Sd.Word.pad(8n, 16n, b1)) == Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1)) : Word(32n)}:
  match b0:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      match b1:
        case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def SEP.cat16_pad8(b0: Word(8n), b1: Word(8n), +b2: Word(8n)) ->
  {Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1), Sd.Word.pad(8n, 8n, b2)) ==
   Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1, b2))) : Word(32n)}:
  match b0 b1 b2:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def SEP.cat24_assoc(b0: Word(8n), b1: Word(8n), b2: Word(8n), +b3: Word(8n)) ->
  {Sd.Word.cat(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1, b2)), b3) ==
   Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3))) : Word(32n)}:
  match b0 b1 b2:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def SEP.pack_bytes_word(
  +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n)
) -> {U32.or(U32.or(U32.or(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(b1), 8n)), U32.shln(Sd.Byte.to_u32(b2), 16n)), U32.shln(Sd.Byte.to_u32(b3), 24n)) ==
      U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}:
  %Equal.sym(U32, U32.shln(Sd.Byte.to_u32(b1), 8n), U32{Sd.Word.cat(8n, 24n, Word.zero(8n), Sd.Word.pad(8n, 16n, b1))}, SEP.u32_shln8(b1)) :
    {U32.or(U32.or(U32.or(Sd.Byte.to_u32(b0), _), U32.shln(Sd.Byte.to_u32(b2), 16n)), U32.shln(Sd.Byte.to_u32(b3), 24n)) ==
     U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}
  %Equal.sym(Word(32n), Word.or(32n, Sd.Word.pad(8n, 24n, b0), Sd.Word.cat(8n, 24n, Word.zero(8n), Sd.Word.pad(8n, 16n, b1))),
    Sd.Word.cat(8n, 24n, b0, Sd.Word.pad(8n, 16n, b1)),
    SEP.word_or_pad_cat(8n, 24n, b0, Sd.Word.pad(8n, 16n, b1))) :
    {U32.or(U32.or(U32{_}, U32.shln(Sd.Byte.to_u32(b2), 16n)), U32.shln(Sd.Byte.to_u32(b3), 24n)) ==
     U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}
  %Equal.sym(Word(32n), Sd.Word.cat(8n, 24n, b0, Sd.Word.pad(8n, 16n, b1)), Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1)),
    SEP.cat8_pad16(b0, b1)) :
    {U32.or(U32.or(U32{_}, U32.shln(Sd.Byte.to_u32(b2), 16n)), U32.shln(Sd.Byte.to_u32(b3), 24n)) ==
     U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}
  %Equal.sym(U32, U32.shln(Sd.Byte.to_u32(b2), 16n), U32{Sd.Word.cat(16n, 16n, Word.zero(16n), Sd.Word.pad(8n, 8n, b2))}, SEP.u32_shln16(b2)) :
    {U32.or(U32.or(U32{Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1))}, _), U32.shln(Sd.Byte.to_u32(b3), 24n)) ==
     U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}
  %Equal.sym(Word(32n), Word.or(32n, Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1)), Sd.Word.cat(16n, 16n, Word.zero(16n), Sd.Word.pad(8n, 8n, b2))),
    Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1), Sd.Word.pad(8n, 8n, b2)),
    SEP.word_or_pad_cat(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1), Sd.Word.pad(8n, 8n, b2))) :
    {U32.or(U32{_}, U32.shln(Sd.Byte.to_u32(b3), 24n)) ==
     U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}
  %Equal.sym(Word(32n), Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1), Sd.Word.pad(8n, 8n, b2)),
    Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1, b2))),
    SEP.cat16_pad8(b0, b1, b2)) :
    {U32.or(U32{_}, U32.shln(Sd.Byte.to_u32(b3), 24n)) ==
     U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}
  %Equal.sym(U32, U32.shln(Sd.Byte.to_u32(b3), 24n), U32{Sd.Word.cat(24n, 8n, Word.zero(24n), b3)}, SEP.u32_shln24(b3)) :
    {U32.or(U32{Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1, b2)))}, _) ==
     U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}
  %Equal.sym(Word(32n), Word.or(32n, Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1, b2))), Sd.Word.cat(24n, 8n, Word.zero(24n), b3)),
    Sd.Word.cat(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1, b2)), b3),
    SEP.word_or_pad_cat(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1, b2)), b3)) :
    {U32{_} == U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))} : U32}
  Equal.cong(Word(32n), U32, w => U32{w},
    Sd.Word.cat(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1, b2)), b3),
    Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3))),
    SEP.cat24_assoc(b0, b1, b2, b3))

def SEP.read32_eq(+m: Mm.Wasm.Bytes, +a: U32) ->
  {Ex.Wasm.read32(m, a) ==
   Ex.Wasm.Peek{
     U32.or(U32.or(U32.or(Sd.Byte.to_u32(SEP.get_u32(m, a)),
       U32.shln(Sd.Byte.to_u32(SEP.get_u32(m, U32.add(a, 1))), 8n)),
       U32.shln(Sd.Byte.to_u32(SEP.get_u32(m, U32.add(a, 2))), 16n)),
       U32.shln(Sd.Byte.to_u32(SEP.get_u32(m, U32.add(a, 3))), 24n)), m} : Ex.Wasm.Peek<U32>}:
  +b0 = SEP.get_u32(m, a)
  +b1 = SEP.get_u32(m, U32.add(a, 1))
  +b2 = SEP.get_u32(m, U32.add(a, 2))
  +b3 = SEP.get_u32(m, U32.add(a, 3))
  +v1 = U32.or(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(b1), 8n))
  +v2 = U32.or(v1, U32.shln(Sd.Byte.to_u32(b2), 16n))
  +v3 = U32.or(v2, U32.shln(Sd.Byte.to_u32(b3), 24n))
  %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, a), Ex.Wasm.Peek{b0, m}, SEP.read8_eq(m, a)) :
    {Ex.Wasm.read32.b0(_, a) == Ex.Wasm.Peek{v3, m} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, U32.add(a, 1)), Ex.Wasm.Peek{b1, m}, SEP.read8_eq(m, U32.add(a, 1))) :
    {Ex.Wasm.read32.b1(Sd.Byte.to_u32(b0), _, a) == Ex.Wasm.Peek{v3, m} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, U32.add(a, 2)), Ex.Wasm.Peek{b2, m}, SEP.read8_eq(m, U32.add(a, 2))) :
    {Ex.Wasm.read32.b2(v1, _, a) == Ex.Wasm.Peek{v3, m} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, U32.add(a, 3)), Ex.Wasm.Peek{b3, m}, SEP.read8_eq(m, U32.add(a, 3))) :
    {Ex.Wasm.read32.b3(v2, _) == Ex.Wasm.Peek{v3, m} : Ex.Wasm.Peek<U32>}
  {==}

def SEP.mm_write_succ(
  +p: Nat, +a: Word(64n), m: Mm.Wasm.Bytes, v: Word(8n+Mm.Wasm.Bytes.bits(p))
) -> {Mm.Wasm.Bytes.write(1n+p, False{}, a, m, v) ==
      Mm.Wasm.Bytes.write(p, False{}, Word.inc(64n, a),
        Mm.Wasm.Bytes.set(False{}, a, m, Sd.Word.low(8n, Mm.Wasm.Bytes.bits(p), v)),
        Sd.Word.high(8n, Mm.Wasm.Bytes.bits(p), v)) : Mm.Wasm.Bytes}:
  match v:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}}}}: {==}

def SEP.mm_write_1(+a: Word(64n), m: Mm.Wasm.Bytes, v: Word(8n)) ->
  {Mm.Wasm.Bytes.write(1n, False{}, a, m, v) == Mm.Wasm.Bytes.set(False{}, a, m, v) : Mm.Wasm.Bytes}:
  match v:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}: {==}

def SEP.high8_high8(w: Word(32n)) ->
  {Sd.Word.high(8n, 16n, Sd.Word.high(8n, 24n, w)) == Sd.Word.high(16n, 16n, w) : Word(16n)}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}}}}: {==}

def SEP.high8_high16(w: Word(32n)) ->
  {Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, w)) == Sd.Word.high(24n, 8n, w) : Word(8n)}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}}}}}}}}}}}}: {==}

def SEP.get_mm_write4(+m: Mm.Wasm.Bytes, +a: U32, +base: Word(64n), +w: Word(32n)) ->
  {SEP.get_u32(Mm.Wasm.Bytes.write(4n, False{}, base, m, w), a) ==
   Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, base))))), Sd.Word.high(24n, 8n, w),
   Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, base)))), Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)),
   Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(Word.inc(64n, base))), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w)),
   Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(base)), Sd.Word.low(8n, 24n, w),
     SEP.get_u32(m, a))))) : Word(8n)}:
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
           SEP.get_u32(m, a)))))
  %Equal.sym(Mm.Wasm.Bytes, Mm.Wasm.Bytes.write(4n, False{}, base, m, w), Mm.Wasm.Bytes.write(3n, False{}, a1, m1, h1),
    SEP.mm_write_succ(3n, base, m, w)) : {SEP.get_u32(_, a) == rhs : Word(8n)}
  %Equal.sym(Mm.Wasm.Bytes, Mm.Wasm.Bytes.write(3n, False{}, a1, m1, h1), Mm.Wasm.Bytes.write(2n, False{}, a2, m2, Sd.Word.high(8n, 16n, h1)),
    SEP.mm_write_succ(2n, a1, m1, h1)) : {SEP.get_u32(_, a) == rhs : Word(8n)}
  %Equal.sym(Word(16n), Sd.Word.high(8n, 16n, h1), h2, SEP.high8_high8(w)) :
    {SEP.get_u32(Mm.Wasm.Bytes.write(2n, False{}, a2, m2, _), a) == rhs : Word(8n)}
  %Equal.sym(Mm.Wasm.Bytes, Mm.Wasm.Bytes.write(2n, False{}, a2, m2, h2), Mm.Wasm.Bytes.write(1n, False{}, a3, m3, Sd.Word.high(8n, 8n, h2)),
    SEP.mm_write_succ(1n, a2, m2, h2)) : {SEP.get_u32(_, a) == rhs : Word(8n)}
  %Equal.sym(Word(8n), Sd.Word.high(8n, 8n, h2), b3, SEP.high8_high16(w)) :
    {SEP.get_u32(Mm.Wasm.Bytes.write(1n, False{}, a3, m3, _), a) == rhs : Word(8n)}
  %Equal.sym(Mm.Wasm.Bytes, Mm.Wasm.Bytes.write(1n, False{}, a3, m3, b3), m4,
    SEP.mm_write_1(a3, m3, b3)) : {SEP.get_u32(_, a) == rhs : Word(8n)}
  %Equal.sym(Word(8n), SEP.get_u32(m4, a), Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a3)), b3, SEP.get_u32(m3, a)),
    SEP.get_mm_set(m3, a, a3, b3)) : {_ == rhs : Word(8n)}
  %Equal.sym(Word(8n), SEP.get_u32(m3, a), Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a2)), b2, SEP.get_u32(m2, a)),
    SEP.get_mm_set(m2, a, a2, b2)) : {Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a3)), b3, _) == rhs : Word(8n)}
  %Equal.sym(Word(8n), SEP.get_u32(m2, a), Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a1)), b1, SEP.get_u32(m1, a)),
    SEP.get_mm_set(m1, a, a1, b1)) : {Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a3)), b3, Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a2)), b2, _)) == rhs : Word(8n)}
  %Equal.sym(Word(8n), SEP.get_u32(m1, a), Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(base)), b0, SEP.get_u32(m, a)),
    SEP.get_mm_set(m, a, base, b0)) : {Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a3)), b3, Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a2)), b2, Bool.pick(Word(8n), U32.is_eq(a, Ex.Wasm.u32(a1)), b1, _))) == rhs : Word(8n)}
  {==}

def SEP.word32_split_bytes(+w: Word(32n)) ->
  {Sd.Word.cat(8n, 24n, Sd.Word.low(8n, 24n, w),
   Sd.Word.cat(8n, 16n, Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w)),
   Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)),
     Sd.Word.high(24n, 8n, w)))) == w : Word(32n)}:
  +h2 : {Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)), Sd.Word.high(24n, 8n, w)) == Sd.Word.high(16n, 16n, w) : Word(16n)} =
    (%SEP.high8_high16(w) : {Sd.Word.cat(8n, 8n, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)), _) == Sd.Word.high(16n, 16n, w) : Word(16n)}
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
      (%SEP.high8_high8(w) : {Sd.Word.cat(8n, 16n, Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w)), _) == Sd.Word.high(8n, 24n, w) : Word(24n)}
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

def SEP.read32_of_4bytes(
  +m: Mm.Wasm.Bytes, +a: U32, +w: Word(32n),
  g0: {SEP.get_u32(m, a) == Sd.Word.low(8n, 24n, w) : Word(8n)},
  g1: {SEP.get_u32(m, U32.add(a, 1)) == Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w)) : Word(8n)},
  g2: {SEP.get_u32(m, U32.add(a, 2)) == Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)) : Word(8n)},
  g3: {SEP.get_u32(m, U32.add(a, 3)) == Sd.Word.high(24n, 8n, w) : Word(8n)}
) -> {Ex.Wasm.read32(m, a) == Ex.Wasm.Peek{U32{w}, m} : Ex.Wasm.Peek<U32>}:
  +b0 = Sd.Word.low(8n, 24n, w)
  +b1 = Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, w))
  +b2 = Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w))
  +b3 = Sd.Word.high(24n, 8n, w)
  %Equal.sym(Ex.Wasm.Peek<U32>, Ex.Wasm.read32(m, a),
    Ex.Wasm.Peek{U32.or(U32.or(U32.or(Sd.Byte.to_u32(SEP.get_u32(m, a)),
      U32.shln(Sd.Byte.to_u32(SEP.get_u32(m, U32.add(a, 1))), 8n)),
      U32.shln(Sd.Byte.to_u32(SEP.get_u32(m, U32.add(a, 2))), 16n)),
      U32.shln(Sd.Byte.to_u32(SEP.get_u32(m, U32.add(a, 3))), 24n)), m},
    SEP.read32_eq(m, a)) : {_ == Ex.Wasm.Peek{U32{w}, m} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Word(8n), SEP.get_u32(m, a), b0, g0) :
    {Ex.Wasm.Peek{U32.or(U32.or(U32.or(Sd.Byte.to_u32(_), U32.shln(Sd.Byte.to_u32(SEP.get_u32(m, U32.add(a, 1))), 8n)),
      U32.shln(Sd.Byte.to_u32(SEP.get_u32(m, U32.add(a, 2))), 16n)), U32.shln(Sd.Byte.to_u32(SEP.get_u32(m, U32.add(a, 3))), 24n)), m} == Ex.Wasm.Peek{U32{w}, m} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Word(8n), SEP.get_u32(m, U32.add(a, 1)), b1, g1) :
    {Ex.Wasm.Peek{U32.or(U32.or(U32.or(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(_), 8n)),
      U32.shln(Sd.Byte.to_u32(SEP.get_u32(m, U32.add(a, 2))), 16n)), U32.shln(Sd.Byte.to_u32(SEP.get_u32(m, U32.add(a, 3))), 24n)), m} == Ex.Wasm.Peek{U32{w}, m} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Word(8n), SEP.get_u32(m, U32.add(a, 2)), b2, g2) :
    {Ex.Wasm.Peek{U32.or(U32.or(U32.or(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(b1), 8n)),
      U32.shln(Sd.Byte.to_u32(_), 16n)), U32.shln(Sd.Byte.to_u32(SEP.get_u32(m, U32.add(a, 3))), 24n)), m} == Ex.Wasm.Peek{U32{w}, m} : Ex.Wasm.Peek<U32>}
  %Equal.sym(Word(8n), SEP.get_u32(m, U32.add(a, 3)), b3, g3) :
    {Ex.Wasm.Peek{U32.or(U32.or(U32.or(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(b1), 8n)),
      U32.shln(Sd.Byte.to_u32(b2), 16n)), U32.shln(Sd.Byte.to_u32(_), 24n)), m} == Ex.Wasm.Peek{U32{w}, m} : Ex.Wasm.Peek<U32>}
  %Equal.sym(U32, U32.or(U32.or(U32.or(Sd.Byte.to_u32(b0), U32.shln(Sd.Byte.to_u32(b1), 8n)),
      U32.shln(Sd.Byte.to_u32(b2), 16n)), U32.shln(Sd.Byte.to_u32(b3), 24n)),
    U32{Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))},
    SEP.pack_bytes_word(b0, b1, b2, b3)) : {Ex.Wasm.Peek{_, m} == Ex.Wasm.Peek{U32{w}, m} : Ex.Wasm.Peek<U32>}
  Equal.cong(Word(32n), Ex.Wasm.Peek<U32>, z => Ex.Wasm.Peek{U32{z}, m},
    Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3))), w, SEP.word32_split_bytes(w))

def SEP.read32_store_hdr_0(+m: Mm.Wasm.Bytes, +pw: Word(32n), +lw: Word(32n)) ->
  {Ex.Wasm.read32(SEP.store_hdr(m, pw, lw), 0) == Ex.Wasm.Peek{U32{pw}, SEP.store_hdr(m, pw, lw)} : Ex.Wasm.Peek<U32>}:
  +m2 = Mm.Wasm.Bytes.write(4n, False{}, Word.zero(64n), m, pw)
  +m3 = SEP.store_hdr(m, pw, lw)
  SEP.read32_of_4bytes(m3, 0, pw,
    Equal.trans(Word(8n), SEP.get_u32(m3, 0), SEP.get_u32(m2, 0), Sd.Word.low(8n, 24n, pw),
      SEP.get_mm_write4(m2, 0, Rt.Rt.u64(4, 0), lw), SEP.get_mm_write4(m, 0, Word.zero(64n), pw)),
    Equal.trans(Word(8n), SEP.get_u32(m3, 1), SEP.get_u32(m2, 1), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, pw)),
      SEP.get_mm_write4(m2, 1, Rt.Rt.u64(4, 0), lw), SEP.get_mm_write4(m, 1, Word.zero(64n), pw)),
    Equal.trans(Word(8n), SEP.get_u32(m3, 2), SEP.get_u32(m2, 2), Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, pw)),
      SEP.get_mm_write4(m2, 2, Rt.Rt.u64(4, 0), lw), SEP.get_mm_write4(m, 2, Word.zero(64n), pw)),
    Equal.trans(Word(8n), SEP.get_u32(m3, 3), SEP.get_u32(m2, 3), Sd.Word.high(24n, 8n, pw),
      SEP.get_mm_write4(m2, 3, Rt.Rt.u64(4, 0), lw), SEP.get_mm_write4(m, 3, Word.zero(64n), pw)))

def SEP.read32_store_hdr_4(+m: Mm.Wasm.Bytes, +pw: Word(32n), +lw: Word(32n)) ->
  {Ex.Wasm.read32(SEP.store_hdr(m, pw, lw), 4) == Ex.Wasm.Peek{U32{lw}, SEP.store_hdr(m, pw, lw)} : Ex.Wasm.Peek<U32>}:
  +m2 = Mm.Wasm.Bytes.write(4n, False{}, Word.zero(64n), m, pw)
  +m3 = SEP.store_hdr(m, pw, lw)
  SEP.read32_of_4bytes(m3, 4, lw,
    SEP.get_mm_write4(m2, 4, Rt.Rt.u64(4, 0), lw),
    SEP.get_mm_write4(m2, 5, Rt.Rt.u64(4, 0), lw),
    SEP.get_mm_write4(m2, 6, Rt.Rt.u64(4, 0), lw),
    SEP.get_mm_write4(m2, 7, Rt.Rt.u64(4, 0), lw))

def SEP.get_store_hdr_ge8(
  +m: Mm.Wasm.Bytes, +pw: Word(32n), +lw: Word(32n), +a: U32,
  +hge: {Nat.is_le(8n, U32.to_nat(a)) == True{} : Bool}
) -> {SEP.get_u32(SEP.store_hdr(m, pw, lw), a) == SEP.get_u32(m, a) : Word(8n)}:
  +m2 = Mm.Wasm.Bytes.write(4n, False{}, Word.zero(64n), m, pw)
  +m3 = SEP.store_hdr(m, pw, lw)
  +n0 = SEP.u32_ne_of_lt(a, 0, SEP.lt_le_trans(0n, 8n, U32.to_nat(a), {==}, hge))
  +n1 = SEP.u32_ne_of_lt(a, 1, SEP.lt_le_trans(1n, 8n, U32.to_nat(a), {==}, hge))
  +n2 = SEP.u32_ne_of_lt(a, 2, SEP.lt_le_trans(2n, 8n, U32.to_nat(a), {==}, hge))
  +n3 = SEP.u32_ne_of_lt(a, 3, SEP.lt_le_trans(3n, 8n, U32.to_nat(a), {==}, hge))
  +n4 = SEP.u32_ne_of_lt(a, 4, SEP.lt_le_trans(4n, 8n, U32.to_nat(a), {==}, hge))
  +n5 = SEP.u32_ne_of_lt(a, 5, SEP.lt_le_trans(5n, 8n, U32.to_nat(a), {==}, hge))
  +n6 = SEP.u32_ne_of_lt(a, 6, SEP.lt_le_trans(6n, 8n, U32.to_nat(a), {==}, hge))
  +n7 = SEP.u32_ne_of_lt(a, 7, SEP.lt_le_trans(7n, 8n, U32.to_nat(a), {==}, hge))
  +h_hi : {SEP.get_u32(m3, a) == SEP.get_u32(m2, a) : Word(8n)} =
    (%Equal.sym(Word(8n), SEP.get_u32(m3, a),
       Bool.pick(Word(8n), U32.is_eq(a, 7), Sd.Word.high(24n, 8n, lw),
       Bool.pick(Word(8n), U32.is_eq(a, 6), Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, lw)),
       Bool.pick(Word(8n), U32.is_eq(a, 5), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, lw)),
       Bool.pick(Word(8n), U32.is_eq(a, 4), Sd.Word.low(8n, 24n, lw), SEP.get_u32(m2, a))))),
       SEP.get_mm_write4(m2, a, Rt.Rt.u64(4, 0), lw)) : {_ == SEP.get_u32(m2, a) : Word(8n)}
     %Equal.sym(Bool, U32.is_eq(a, 7), False{}, n7) : {Bool.pick(Word(8n), _, Sd.Word.high(24n, 8n, lw), Bool.pick(Word(8n), U32.is_eq(a, 6), Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, lw)), Bool.pick(Word(8n), U32.is_eq(a, 5), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, lw)), Bool.pick(Word(8n), U32.is_eq(a, 4), Sd.Word.low(8n, 24n, lw), SEP.get_u32(m2, a))))) == SEP.get_u32(m2, a) : Word(8n)}
     %Equal.sym(Bool, U32.is_eq(a, 6), False{}, n6) : {Bool.pick(Word(8n), _, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, lw)), Bool.pick(Word(8n), U32.is_eq(a, 5), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, lw)), Bool.pick(Word(8n), U32.is_eq(a, 4), Sd.Word.low(8n, 24n, lw), SEP.get_u32(m2, a)))) == SEP.get_u32(m2, a) : Word(8n)}
     %Equal.sym(Bool, U32.is_eq(a, 5), False{}, n5) : {Bool.pick(Word(8n), _, Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, lw)), Bool.pick(Word(8n), U32.is_eq(a, 4), Sd.Word.low(8n, 24n, lw), SEP.get_u32(m2, a))) == SEP.get_u32(m2, a) : Word(8n)}
     %Equal.sym(Bool, U32.is_eq(a, 4), False{}, n4) : {Bool.pick(Word(8n), _, Sd.Word.low(8n, 24n, lw), SEP.get_u32(m2, a)) == SEP.get_u32(m2, a) : Word(8n)}
     {==})
  +h_lo : {SEP.get_u32(m2, a) == SEP.get_u32(m, a) : Word(8n)} =
    (%Equal.sym(Word(8n), SEP.get_u32(m2, a),
       Bool.pick(Word(8n), U32.is_eq(a, 3), Sd.Word.high(24n, 8n, pw),
       Bool.pick(Word(8n), U32.is_eq(a, 2), Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, pw)),
       Bool.pick(Word(8n), U32.is_eq(a, 1), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, pw)),
       Bool.pick(Word(8n), U32.is_eq(a, 0), Sd.Word.low(8n, 24n, pw), SEP.get_u32(m, a))))),
       SEP.get_mm_write4(m, a, Word.zero(64n), pw)) : {_ == SEP.get_u32(m, a) : Word(8n)}
     %Equal.sym(Bool, U32.is_eq(a, 3), False{}, n3) : {Bool.pick(Word(8n), _, Sd.Word.high(24n, 8n, pw), Bool.pick(Word(8n), U32.is_eq(a, 2), Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, pw)), Bool.pick(Word(8n), U32.is_eq(a, 1), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, pw)), Bool.pick(Word(8n), U32.is_eq(a, 0), Sd.Word.low(8n, 24n, pw), SEP.get_u32(m, a))))) == SEP.get_u32(m, a) : Word(8n)}
     %Equal.sym(Bool, U32.is_eq(a, 2), False{}, n2) : {Bool.pick(Word(8n), _, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, pw)), Bool.pick(Word(8n), U32.is_eq(a, 1), Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, pw)), Bool.pick(Word(8n), U32.is_eq(a, 0), Sd.Word.low(8n, 24n, pw), SEP.get_u32(m, a)))) == SEP.get_u32(m, a) : Word(8n)}
     %Equal.sym(Bool, U32.is_eq(a, 1), False{}, n1) : {Bool.pick(Word(8n), _, Sd.Word.low(8n, 16n, Sd.Word.high(8n, 24n, pw)), Bool.pick(Word(8n), U32.is_eq(a, 0), Sd.Word.low(8n, 24n, pw), SEP.get_u32(m, a))) == SEP.get_u32(m, a) : Word(8n)}
     %Equal.sym(Bool, U32.is_eq(a, 0), False{}, n0) : {Bool.pick(Word(8n), _, Sd.Word.low(8n, 24n, pw), SEP.get_u32(m, a)) == SEP.get_u32(m, a) : Word(8n)}
     {==})
  Equal.trans(Word(8n), SEP.get_u32(m3, a), SEP.get_u32(m2, a), SEP.get_u32(m, a), h_hi, h_lo)

def SEP.read_bytes_store_hdr(
  n: Nat, +m: Mm.Wasm.Bytes, +pw: Word(32n), +lw: Word(32n), +a: U32, +T: Nat,
  +hones: {1n+Word.to_nat(32n, SEP.w.ones(32n)) == T : Nat},
  +hge: {Nat.is_le(8n, U32.to_nat(a)) == True{} : Bool},
  +hbd: {Nat.is_le(Nat.add(U32.to_nat(a), n), T) == True{} : Bool}
) -> {Ex.Wasm.read.bytes(n, SEP.store_hdr(m, pw, lw), a) == Ex.Wasm.read.bytes(n, m, a) : List<&2, Word(8n)>}:
  match n:
    case 0n: {==}
    case 1n+0n:
      +m3 = SEP.store_hdr(m, pw, lw)
      %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m3, a), Ex.Wasm.Peek{SEP.get_u32(m3, a), m3}, SEP.read8_eq(m3, a)) :
        {Ex.Wasm.read.bytes.of(_, m2 => Nil{}) == Ex.Wasm.read.bytes(1n, m, a) : List<&2, Word(8n)>}
      %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, a), Ex.Wasm.Peek{SEP.get_u32(m, a), m}, SEP.read8_eq(m, a)) :
        {Con{SEP.get_u32(m3, a), Nil{}} == Ex.Wasm.read.bytes.of(_, m2 => Nil{}) : List<&2, Word(8n)>}
      Equal.cong(Word(8n), List<&2, Word(8n)>, b => Con{b, Nil{}}, SEP.get_u32(m3, a), SEP.get_u32(m, a), SEP.get_store_hdr_ge8(m, pw, lw, a, hge))
    case 1n+(1n+(+q)):
      +m3 = SEP.store_hdr(m, pw, lw)
      %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m3, a), Ex.Wasm.Peek{SEP.get_u32(m3, a), m3}, SEP.read8_eq(m3, a)) :
        {Ex.Wasm.read.bytes.of(_, m2 => Ex.Wasm.read.bytes(1n+q, m2, U32.inc(a))) == Ex.Wasm.read.bytes(2n+q, m, a) : List<&2, Word(8n)>}
      %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m, a), Ex.Wasm.Peek{SEP.get_u32(m, a), m}, SEP.read8_eq(m, a)) :
        {Con{SEP.get_u32(m3, a), Ex.Wasm.read.bytes(1n+q, m3, U32.inc(a))} == Ex.Wasm.read.bytes.of(_, m2 => Ex.Wasm.read.bytes(1n+q, m2, U32.inc(a))) : List<&2, Word(8n)>}
      %Equal.sym(Word(8n), SEP.get_u32(m3, a), SEP.get_u32(m, a), SEP.get_store_hdr_ge8(m, pw, lw, a, hge)) :
        {Con{_, Ex.Wasm.read.bytes(1n+q, m3, U32.inc(a))} == Con{SEP.get_u32(m, a), Ex.Wasm.read.bytes(1n+q, m, U32.inc(a))} : List<&2, Word(8n)>}
      +hlt1 : {Nat.is_lt(1n+U32.to_nat(a), T) == True{} : Bool} =
        (%Equal.sym(Bool, Nat.is_lt(1n+U32.to_nat(a), T), Nat.is_le(2n+U32.to_nat(a), T), SEP.w.lt.le1(1n+U32.to_nat(a), T)) : {_ == True{} : Bool}
         SEP.le_trans(2n+U32.to_nat(a), Nat.add(U32.to_nat(a), 2n+q), T, SEP.le_add_2(U32.to_nat(a), q), hbd))
      +hinc = SEP.u32_inc_nat(a, T, hones, hlt1)
      +hge_next : {Nat.is_le(8n, U32.to_nat(U32.inc(a))) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), hinc) : {Nat.is_le(8n, _) == True{} : Bool}
         SEP.le_succ_r(8n, U32.to_nat(a), hge))
      +hbd_next : {Nat.is_le(Nat.add(U32.to_nat(U32.inc(a)), 1n+q), T) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), hinc) : {Nat.is_le(Nat.add(_, 1n+q), T) == True{} : Bool}
         %WA.add.succ(U32.to_nat(a), 1n+q) : {Nat.is_le(_, T) == True{} : Bool}
         hbd)
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, rest => Con{SEP.get_u32(m, a), rest},
        Ex.Wasm.read.bytes(1n+q, m3, U32.inc(a)), Ex.Wasm.read.bytes(1n+q, m, U32.inc(a)),
        SEP.read_bytes_store_hdr(1n+q, m, pw, lw, U32.inc(a), T, hones, hge_next, hbd_next))

def SEP.get_write_bytes_gt(
  xs: List<&2, Word(8n)>, +start: U32, +a: U32, +m: Mm.Wasm.Bytes, +T: Nat,
  +hones: {1n+Word.to_nat(32n, SEP.w.ones(32n)) == T : Nat},
  +hlt: {Nat.is_lt(U32.to_nat(a), U32.to_nat(start)) == True{} : Bool},
  +hbd: {Nat.is_le(Nat.add(U32.to_nat(start), List.length(&2, Word(8n), xs)), T) == True{} : Bool}
) -> {SEP.get_u32(Ex.Wasm.write.bytes(xs, start, m), a) == SEP.get_u32(m, a) : Word(8n)}:
  match xs:
    case Nil{}: {==}
    case Con{+x, Nil{}}:
      +hne : {U32.is_eq(a, start) == False{} : Bool} =
        Equal.trans(Bool, U32.is_eq(a, start), Nat.is_eq(U32.to_nat(a), U32.to_nat(start)), False{},
          SEP.w.u32.eq.nat(a, start), SEP.lt_ne_nat(U32.to_nat(a), U32.to_nat(start), hlt))
      SEP.get_write8_other(m, a, start, x, hne)
    case Con{+x, Con{+y, +rest2}}:
      +hne : {U32.is_eq(a, start) == False{} : Bool} =
        Equal.trans(Bool, U32.is_eq(a, start), Nat.is_eq(U32.to_nat(a), U32.to_nat(start)), False{},
          SEP.w.u32.eq.nat(a, start), SEP.lt_ne_nat(U32.to_nat(a), U32.to_nat(start), hlt))
      +m1 = Ex.Wasm.write8(m, start, x)
      +h1 = SEP.get_write8_other(m, a, start, x, hne)
      +hlt1 : {Nat.is_lt(1n+U32.to_nat(start), T) == True{} : Bool} =
        (%Equal.sym(Bool, Nat.is_lt(1n+U32.to_nat(start), T), Nat.is_le(2n+U32.to_nat(start), T), SEP.w.lt.le1(1n+U32.to_nat(start), T)) : {_ == True{} : Bool}
         SEP.le_trans(2n+U32.to_nat(start), Nat.add(U32.to_nat(start), 2n+List.length(&2, Word(8n), rest2)), T,
           SEP.le_add_2(U32.to_nat(start), List.length(&2, Word(8n), rest2)), hbd))
      +hinc = SEP.u32_inc_nat(start, T, hones, hlt1)
      +hlt_next : {Nat.is_lt(U32.to_nat(a), U32.to_nat(U32.inc(start))) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), hinc) : {Nat.is_lt(U32.to_nat(a), _) == True{} : Bool}
         %Equal.sym(Bool, Nat.is_lt(U32.to_nat(a), 1n+U32.to_nat(start)), Nat.is_le(1n+U32.to_nat(a), 1n+U32.to_nat(start)), SEP.w.lt.le1(U32.to_nat(a), 1n+U32.to_nat(start))) : {_ == True{} : Bool}
         SEP.le_succ_r(1n+U32.to_nat(a), U32.to_nat(start),
           (%SEP.w.lt.le1(U32.to_nat(a), U32.to_nat(start)) : {_ == True{} : Bool}; hlt)))
      +hbd_next : {Nat.is_le(Nat.add(U32.to_nat(U32.inc(start)), 1n+List.length(&2, Word(8n), rest2)), T) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), hinc) : {Nat.is_le(Nat.add(_, 1n+List.length(&2, Word(8n), rest2)), T) == True{} : Bool}
         %WA.add.succ(U32.to_nat(start), 1n+List.length(&2, Word(8n), rest2)) : {Nat.is_le(_, T) == True{} : Bool}
         hbd)
      Equal.trans(Word(8n),
        SEP.get_u32(Ex.Wasm.write.bytes(Con{y, rest2}, U32.inc(start), m1), a),
        SEP.get_u32(m1, a), SEP.get_u32(m, a),
        SEP.get_write_bytes_gt(Con{y, rest2}, U32.inc(start), a, m1, T, hones, hlt_next, hbd_next), h1)

def SEP.read_after_write_bytes(
  xs: List<&2, Word(8n)>, +a: U32, +m: Mm.Wasm.Bytes, +T: Nat,
  +hones: {1n+Word.to_nat(32n, SEP.w.ones(32n)) == T : Nat},
  +hbd: {Nat.is_le(Nat.add(U32.to_nat(a), List.length(&2, Word(8n), xs)), T) == True{} : Bool}
) -> {Ex.Wasm.read.bytes(List.length(&2, Word(8n), xs), Ex.Wasm.write.bytes(xs, a, m), a) == xs : List<&2, Word(8n)>}:
  match xs:
    case Nil{}: {==}
    case Con{+x, Nil{}}:
      +m1 = Ex.Wasm.write8(m, a, x)
      %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m1, a), Ex.Wasm.Peek{SEP.get_u32(m1, a), m1}, SEP.read8_eq(m1, a)) :
        {Ex.Wasm.read.bytes.of(_, m3 => Nil{}) == Con{x, Nil{}} : List<&2, Word(8n)>}
      Equal.cong(Word(8n), List<&2, Word(8n)>, b => Con{b, Nil{}}, SEP.get_u32(m1, a), x, SEP.get_write8_same(m, a, x))
    case Con{+x, Con{+y, +rest2}}:
      +m1 = Ex.Wasm.write8(m, a, x)
      +m2 = Ex.Wasm.write.bytes(Con{y, rest2}, U32.inc(a), m1)
      %Equal.sym(Ex.Wasm.Peek<Word(8n)>, Ex.Wasm.read8(m2, a), Ex.Wasm.Peek{SEP.get_u32(m2, a), m2}, SEP.read8_eq(m2, a)) :
        {Ex.Wasm.read.bytes.of(_, m3 => Ex.Wasm.read.bytes(1n+List.length(&2, Word(8n), rest2), m3, U32.inc(a))) == Con{x, Con{y, rest2}} : List<&2, Word(8n)>}
      +hlt1 : {Nat.is_lt(1n+U32.to_nat(a), T) == True{} : Bool} =
        (%Equal.sym(Bool, Nat.is_lt(1n+U32.to_nat(a), T), Nat.is_le(2n+U32.to_nat(a), T), SEP.w.lt.le1(1n+U32.to_nat(a), T)) : {_ == True{} : Bool}
         SEP.le_trans(2n+U32.to_nat(a), Nat.add(U32.to_nat(a), 2n+List.length(&2, Word(8n), rest2)), T,
           SEP.le_add_2(U32.to_nat(a), List.length(&2, Word(8n), rest2)), hbd))
      +hinc = SEP.u32_inc_nat(a, T, hones, hlt1)
      +hlt_a : {Nat.is_lt(U32.to_nat(a), U32.to_nat(U32.inc(a))) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), hinc) : {Nat.is_lt(U32.to_nat(a), _) == True{} : Bool}
         %Equal.sym(Bool, Nat.is_lt(U32.to_nat(a), 1n+U32.to_nat(a)), Nat.is_le(1n+U32.to_nat(a), 1n+U32.to_nat(a)), SEP.w.lt.le1(U32.to_nat(a), 1n+U32.to_nat(a))) : {_ == True{} : Bool}
         SEP.le_refl(1n+U32.to_nat(a)))
      +hbd_next : {Nat.is_le(Nat.add(U32.to_nat(U32.inc(a)), 1n+List.length(&2, Word(8n), rest2)), T) == True{} : Bool} =
        (%Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), hinc) : {Nat.is_le(Nat.add(_, 1n+List.length(&2, Word(8n), rest2)), T) == True{} : Bool}
         %WA.add.succ(U32.to_nat(a), 1n+List.length(&2, Word(8n), rest2)) : {Nat.is_le(_, T) == True{} : Bool}
         hbd)
      +hhead : {SEP.get_u32(m2, a) == x : Word(8n)} =
        Equal.trans(Word(8n), SEP.get_u32(m2, a), SEP.get_u32(m1, a), x,
          SEP.get_write_bytes_gt(Con{y, rest2}, U32.inc(a), a, m1, T, hones, hlt_a, hbd_next),
          SEP.get_write8_same(m, a, x))
      %Equal.sym(Word(8n), SEP.get_u32(m2, a), x, hhead) :
        {Con{_, Ex.Wasm.read.bytes(1n+List.length(&2, Word(8n), rest2), m2, U32.inc(a))} == Con{x, Con{y, rest2}} : List<&2, Word(8n)>}
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, r => Con{x, r},
        Ex.Wasm.read.bytes(1n+List.length(&2, Word(8n), rest2), m2, U32.inc(a)),
        Con{y, rest2},
        SEP.read_after_write_bytes(Con{y, rest2}, U32.inc(a), m1, T, hones, hbd_next))

# Memory bounds helpers
def SEP.cmp_cat_lt(k: Nat, -m: Nat, a: Word(k), b: Word(k), +hi1: Word(m), +hi2: Word(m),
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
            SEP.cmp_cat_lt(kp, m, at, bt, hi1, hi2, hlt)) : {Word.cmp.fin(x, y, _) == LT{} : Cmp}
          {==}

def SEP.cmp_is_lt_eq(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {c == LT{} : Cmp}:
  match c:
    case LT{}: {==}
    case EQ{}: WF.ft({EQ{} == LT{} : Cmp}, h)
    case GT{}: WF.ft({GT{} == LT{} : Cmp}, h)

def SEP.u32_gt0_of_ge2(p: U32, hge: {U32.is_ge(p, 2) == True{} : Bool}) ->
  {Word.cmp(64n, Word.zero(64n), Ex.Wasm.w64(p)) == LT{} : Cmp}:
  match p:
    case U32{+pw}:
      +hge_nat : {Nat.is_le(2n, Word.to_nat(32n, pw)) == True{} : Bool} = SEP.u32_ge_to_nat_le(U32{pw}, 2, hge)
      +hlt0 : {Nat.is_lt(0n, Word.to_nat(64n, Sd.Word.pad(32n, 32n, pw))) == True{} : Bool} =
        (%Equal.sym(Nat, Word.to_nat(64n, Sd.Word.pad(32n, 32n, pw)), Word.to_nat(32n, pw), SEP.pad_nat(32n, 32n, pw)) : {Nat.is_lt(0n, _) == True{} : Bool}
         SEP.lt_le_trans(0n, 2n, Word.to_nat(32n, pw), {==}, hge_nat))
      %WA.cmp.nat(64n, Word.zero(64n), Sd.Word.pad(32n, 32n, pw)) : {_ == LT{} : Cmp}
      SEP.cmp_is_lt_eq(Nat.cmp(0n, Word.to_nat(64n, Sd.Word.pad(32n, 32n, pw))), hlt0)

def SEP.mem_fits_low16(+p: U32, +lo: Word(16n), hge: {U32.is_ge(p, 2) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp(80n, Sd.Word.cat(16n, 64n, lo, Word.zero(64n)), Mm.Wasm.Mem.size_bytes(Ex.Wasm.w64(p)))) == True{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(80n, Sd.Word.cat(16n, 64n, lo, Word.zero(64n)), Mm.Wasm.Mem.size_bytes(Ex.Wasm.w64(p))), LT{},
    SEP.cmp_cat_lt(16n, 64n, lo, Word.zero(16n), Word.zero(64n), Ex.Wasm.w64(p), SEP.u32_gt0_of_ge2(p, hge))) :
    {Cmp.is_le(_) == True{} : Bool}
  {==}

def SEP.mem_fits_0_4(+p: U32, hge: {U32.is_ge(p, 2) == True{} : Bool}) ->
  {Mm.Wasm.Mem.fits(Ex.Wasm.w64(p), Word.zero(80n), Rt.Rt.u64(4, 0)) == True{} : Bool}:
  SEP.mem_fits_low16(p, Sd.Word.low(16n, 64n, Mm.Wasm.Mem.wide(Rt.Rt.u64(4, 0))), hge)

def SEP.mem_fits_4_4(+p: U32, hge: {U32.is_ge(p, 2) == True{} : Bool}) ->
  {Mm.Wasm.Mem.fits(Ex.Wasm.w64(p), Mm.Wasm.Mem.wide(Rt.Rt.u64(4, 0)), Rt.Rt.u64(4, 0)) == True{} : Bool}:
  SEP.mem_fits_low16(p, Sd.Word.low(16n, 64n, Mm.Wasm.Mem.wide(Rt.Rt.u64(8, 0))), hge)

def SEP.ex_fits_0_8(+p: U32, hge: {U32.is_ge(p, 2) == True{} : Bool}) ->
  {Ex.Wasm.fits(p, 0, 8) == True{} : Bool}:
  +hlt : {Nat.is_lt(0n, U32.to_nat(p)) == True{} : Bool} =
    SEP.lt_le_trans(0n, 2n, U32.to_nat(p), {==}, SEP.u32_ge_to_nat_le(p, 2, hge))
  %Equal.sym(Bool, U32.is_lt(0, p), Nat.is_lt(0n, U32.to_nat(p)), SEP.w.u32.lt(0, p)) : {_ == True{} : Bool}
  hlt

def SEP.ex_fits_of_le(
  +p: U32, a: U32, k: U32,
  hp_le: {U32.is_le(p, 65536) == True{} : Bool},
  hcov: {Nat.is_le(Nat.add(U32.to_nat(a), U32.to_nat(k)), SEP.w.dn(16n, U32.to_nat(p))) == True{} : Bool}
) -> {Ex.Wasm.fits(p, a, k) == True{} : Bool}:
  match a k:
    case U32{+aw} U32{+kw}:
      %Equal.sym(Bool, Ex.Wasm.fits(p, U32{aw}, U32{kw}),
        Nat.is_le(Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, kw)), SEP.w.dn(16n, U32.to_nat(p))),
        SEP.w.fits.co(WA.cout(32n, aw, kw, False{}), p, aw, kw, {==}, hp_le)) : {_ == True{} : Bool}
      hcov

def SEP.ex_fits_zero_len(+p: U32, +a: U32,
  hp_le: {U32.is_le(p, 65536) == True{} : Bool},
  ha_le: {Nat.is_le(U32.to_nat(a), SEP.w.dn(16n, U32.to_nat(p))) == True{} : Bool}
) -> {Ex.Wasm.fits(p, a, 0) == True{} : Bool}:
  SEP.ex_fits_of_le(p, a, 0, hp_le,
    (%Equal.sym(Nat, Nat.add(U32.to_nat(a), 0n), U32.to_nat(a), WA.add.zero(U32.to_nat(a))) :
       {Nat.is_le(_, SEP.w.dn(16n, U32.to_nat(p))) == True{} : Bool}
     ha_le))

# Free-list region [64..128) is all zero (computable Bool predicate -> Data!)
def SEP.is_zero8(+bytes: Mm.Wasm.Bytes, +a: U32) -> Bool:
  Cmp.is_eq(Word.cmp(64n, Mm.Wasm.Bytes.read(8n, False{}, bytes, Ex.Wasm.w64(a)), Word.zero(64n)))

def SEP.is_freelist_zero(+bytes: Mm.Wasm.Bytes) -> Bool:
  SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) &&
  SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) &&
  SEP.is_zero8(bytes, 96) && SEP.is_zero8(bytes, 104) &&
  SEP.is_zero8(bytes, 112) && SEP.is_zero8(bytes, 120)

def SEP.freelist_zero_init() -> {SEP.is_freelist_zero(Mm.Wasm.Bytes.zero{}) == True{} : Bool}:
  {==}

def SEP.bytes_read8_eq(
  +m1: Mm.Wasm.Bytes, +m2: Mm.Wasm.Bytes, +a: Word(64n),
  h0: {SEP.get_u32(m1, Ex.Wasm.u32(a)) == SEP.get_u32(m2, Ex.Wasm.u32(a)) : Word(8n)},
  h1: {SEP.get_u32(m1, Ex.Wasm.u32(Word.inc(64n, a))) == SEP.get_u32(m2, Ex.Wasm.u32(Word.inc(64n, a))) : Word(8n)},
  h2: {SEP.get_u32(m1, Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, a)))) == SEP.get_u32(m2, Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, a)))) : Word(8n)},
  h3: {SEP.get_u32(m1, Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, a))))) == SEP.get_u32(m2, Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, a))))) : Word(8n)},
  h4: {SEP.get_u32(m1, Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, a)))))) == SEP.get_u32(m2, Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, a)))))) : Word(8n)},
  h5: {SEP.get_u32(m1, Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, a))))))) == SEP.get_u32(m2, Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, a))))))) : Word(8n)},
  h6: {SEP.get_u32(m1, Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, a)))))))) == SEP.get_u32(m2, Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, a)))))))) : Word(8n)},
  h7: {SEP.get_u32(m1, Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, a))))))))) == SEP.get_u32(m2, Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, a))))))))) : Word(8n)}
) -> {Mm.Wasm.Bytes.read(8n, False{}, m1, a) == Mm.Wasm.Bytes.read(8n, False{}, m2, a) : Word(64n)}:
  +a1 = Word.inc(64n, a)
  +a2 = Word.inc(64n, a1)
  +a3 = Word.inc(64n, a2)
  +a4 = Word.inc(64n, a3)
  +a5 = Word.inc(64n, a4)
  +a6 = Word.inc(64n, a5)
  +a7 = Word.inc(64n, a6)
  +e0 = Equal.trans(Word(8n), Mm.Wasm.Bytes.get(False{}, a, m1), SEP.get_u32(m1, Ex.Wasm.u32(a)), Mm.Wasm.Bytes.get(False{}, a, m2),
    SEP.mm_get_eq_get_u32(a, m1),
    Equal.trans(Word(8n), SEP.get_u32(m1, Ex.Wasm.u32(a)), SEP.get_u32(m2, Ex.Wasm.u32(a)), Mm.Wasm.Bytes.get(False{}, a, m2),
      h0, Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, a, m2), SEP.get_u32(m2, Ex.Wasm.u32(a)), SEP.mm_get_eq_get_u32(a, m2))))
  +e1 = Equal.trans(Word(8n), Mm.Wasm.Bytes.get(False{}, a1, m1), SEP.get_u32(m1, Ex.Wasm.u32(a1)), Mm.Wasm.Bytes.get(False{}, a1, m2),
    SEP.mm_get_eq_get_u32(a1, m1),
    Equal.trans(Word(8n), SEP.get_u32(m1, Ex.Wasm.u32(a1)), SEP.get_u32(m2, Ex.Wasm.u32(a1)), Mm.Wasm.Bytes.get(False{}, a1, m2),
      h1, Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, a1, m2), SEP.get_u32(m2, Ex.Wasm.u32(a1)), SEP.mm_get_eq_get_u32(a1, m2))))
  +e2 = Equal.trans(Word(8n), Mm.Wasm.Bytes.get(False{}, a2, m1), SEP.get_u32(m1, Ex.Wasm.u32(a2)), Mm.Wasm.Bytes.get(False{}, a2, m2),
    SEP.mm_get_eq_get_u32(a2, m1),
    Equal.trans(Word(8n), SEP.get_u32(m1, Ex.Wasm.u32(a2)), SEP.get_u32(m2, Ex.Wasm.u32(a2)), Mm.Wasm.Bytes.get(False{}, a2, m2),
      h2, Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, a2, m2), SEP.get_u32(m2, Ex.Wasm.u32(a2)), SEP.mm_get_eq_get_u32(a2, m2))))
  +e3 = Equal.trans(Word(8n), Mm.Wasm.Bytes.get(False{}, a3, m1), SEP.get_u32(m1, Ex.Wasm.u32(a3)), Mm.Wasm.Bytes.get(False{}, a3, m2),
    SEP.mm_get_eq_get_u32(a3, m1),
    Equal.trans(Word(8n), SEP.get_u32(m1, Ex.Wasm.u32(a3)), SEP.get_u32(m2, Ex.Wasm.u32(a3)), Mm.Wasm.Bytes.get(False{}, a3, m2),
      h3, Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, a3, m2), SEP.get_u32(m2, Ex.Wasm.u32(a3)), SEP.mm_get_eq_get_u32(a3, m2))))
  +e4 = Equal.trans(Word(8n), Mm.Wasm.Bytes.get(False{}, a4, m1), SEP.get_u32(m1, Ex.Wasm.u32(a4)), Mm.Wasm.Bytes.get(False{}, a4, m2),
    SEP.mm_get_eq_get_u32(a4, m1),
    Equal.trans(Word(8n), SEP.get_u32(m1, Ex.Wasm.u32(a4)), SEP.get_u32(m2, Ex.Wasm.u32(a4)), Mm.Wasm.Bytes.get(False{}, a4, m2),
      h4, Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, a4, m2), SEP.get_u32(m2, Ex.Wasm.u32(a4)), SEP.mm_get_eq_get_u32(a4, m2))))
  +e5 = Equal.trans(Word(8n), Mm.Wasm.Bytes.get(False{}, a5, m1), SEP.get_u32(m1, Ex.Wasm.u32(a5)), Mm.Wasm.Bytes.get(False{}, a5, m2),
    SEP.mm_get_eq_get_u32(a5, m1),
    Equal.trans(Word(8n), SEP.get_u32(m1, Ex.Wasm.u32(a5)), SEP.get_u32(m2, Ex.Wasm.u32(a5)), Mm.Wasm.Bytes.get(False{}, a5, m2),
      h5, Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, a5, m2), SEP.get_u32(m2, Ex.Wasm.u32(a5)), SEP.mm_get_eq_get_u32(a5, m2))))
  +e6 = Equal.trans(Word(8n), Mm.Wasm.Bytes.get(False{}, a6, m1), SEP.get_u32(m1, Ex.Wasm.u32(a6)), Mm.Wasm.Bytes.get(False{}, a6, m2),
    SEP.mm_get_eq_get_u32(a6, m1),
    Equal.trans(Word(8n), SEP.get_u32(m1, Ex.Wasm.u32(a6)), SEP.get_u32(m2, Ex.Wasm.u32(a6)), Mm.Wasm.Bytes.get(False{}, a6, m2),
      h6, Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, a6, m2), SEP.get_u32(m2, Ex.Wasm.u32(a6)), SEP.mm_get_eq_get_u32(a6, m2))))
  +e7 = Equal.trans(Word(8n), Mm.Wasm.Bytes.get(False{}, a7, m1), SEP.get_u32(m1, Ex.Wasm.u32(a7)), Mm.Wasm.Bytes.get(False{}, a7, m2),
    SEP.mm_get_eq_get_u32(a7, m1),
    Equal.trans(Word(8n), SEP.get_u32(m1, Ex.Wasm.u32(a7)), SEP.get_u32(m2, Ex.Wasm.u32(a7)), Mm.Wasm.Bytes.get(False{}, a7, m2),
      h7, Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, a7, m2), SEP.get_u32(m2, Ex.Wasm.u32(a7)), SEP.mm_get_eq_get_u32(a7, m2))))
  %Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, a, m1), Mm.Wasm.Bytes.get(False{}, a, m2), e0) :
    {Sd.Word.cat(8n, 56n, _, Mm.Wasm.Bytes.read(7n, False{}, m1, a1)) == Mm.Wasm.Bytes.read(8n, False{}, m2, a) : Word(64n)}
  %Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, a1, m1), Mm.Wasm.Bytes.get(False{}, a1, m2), e1) :
    {Sd.Word.cat(8n, 56n, Mm.Wasm.Bytes.get(False{}, a, m2), Sd.Word.cat(8n, 48n, _, Mm.Wasm.Bytes.read(6n, False{}, m1, a2))) == Mm.Wasm.Bytes.read(8n, False{}, m2, a) : Word(64n)}
  %Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, a2, m1), Mm.Wasm.Bytes.get(False{}, a2, m2), e2) :
    {Sd.Word.cat(8n, 56n, Mm.Wasm.Bytes.get(False{}, a, m2), Sd.Word.cat(8n, 48n, Mm.Wasm.Bytes.get(False{}, a1, m2), Sd.Word.cat(8n, 40n, _, Mm.Wasm.Bytes.read(5n, False{}, m1, a3)))) == Mm.Wasm.Bytes.read(8n, False{}, m2, a) : Word(64n)}
  %Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, a3, m1), Mm.Wasm.Bytes.get(False{}, a3, m2), e3) :
    {Sd.Word.cat(8n, 56n, Mm.Wasm.Bytes.get(False{}, a, m2), Sd.Word.cat(8n, 48n, Mm.Wasm.Bytes.get(False{}, a1, m2), Sd.Word.cat(8n, 40n, Mm.Wasm.Bytes.get(False{}, a2, m2), Sd.Word.cat(8n, 32n, _, Mm.Wasm.Bytes.read(4n, False{}, m1, a4))))) == Mm.Wasm.Bytes.read(8n, False{}, m2, a) : Word(64n)}
  %Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, a4, m1), Mm.Wasm.Bytes.get(False{}, a4, m2), e4) :
    {Sd.Word.cat(8n, 56n, Mm.Wasm.Bytes.get(False{}, a, m2), Sd.Word.cat(8n, 48n, Mm.Wasm.Bytes.get(False{}, a1, m2), Sd.Word.cat(8n, 40n, Mm.Wasm.Bytes.get(False{}, a2, m2), Sd.Word.cat(8n, 32n, Mm.Wasm.Bytes.get(False{}, a3, m2), Sd.Word.cat(8n, 24n, _, Mm.Wasm.Bytes.read(3n, False{}, m1, a5)))))) == Mm.Wasm.Bytes.read(8n, False{}, m2, a) : Word(64n)}
  %Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, a5, m1), Mm.Wasm.Bytes.get(False{}, a5, m2), e5) :
    {Sd.Word.cat(8n, 56n, Mm.Wasm.Bytes.get(False{}, a, m2), Sd.Word.cat(8n, 48n, Mm.Wasm.Bytes.get(False{}, a1, m2), Sd.Word.cat(8n, 40n, Mm.Wasm.Bytes.get(False{}, a2, m2), Sd.Word.cat(8n, 32n, Mm.Wasm.Bytes.get(False{}, a3, m2), Sd.Word.cat(8n, 24n, Mm.Wasm.Bytes.get(False{}, a4, m2), Sd.Word.cat(8n, 16n, _, Mm.Wasm.Bytes.read(2n, False{}, m1, a6))))))) == Mm.Wasm.Bytes.read(8n, False{}, m2, a) : Word(64n)}
  %Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, a6, m1), Mm.Wasm.Bytes.get(False{}, a6, m2), e6) :
    {Sd.Word.cat(8n, 56n, Mm.Wasm.Bytes.get(False{}, a, m2), Sd.Word.cat(8n, 48n, Mm.Wasm.Bytes.get(False{}, a1, m2), Sd.Word.cat(8n, 40n, Mm.Wasm.Bytes.get(False{}, a2, m2), Sd.Word.cat(8n, 32n, Mm.Wasm.Bytes.get(False{}, a3, m2), Sd.Word.cat(8n, 24n, Mm.Wasm.Bytes.get(False{}, a4, m2), Sd.Word.cat(8n, 16n, Mm.Wasm.Bytes.get(False{}, a5, m2), Sd.Word.cat(8n, 8n, _, Mm.Wasm.Bytes.read(1n, False{}, m1, a7)))))))) == Mm.Wasm.Bytes.read(8n, False{}, m2, a) : Word(64n)}
  %Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, a7, m1), Mm.Wasm.Bytes.get(False{}, a7, m2), e7) :
    {Sd.Word.cat(8n, 56n, Mm.Wasm.Bytes.get(False{}, a, m2), Sd.Word.cat(8n, 48n, Mm.Wasm.Bytes.get(False{}, a1, m2), Sd.Word.cat(8n, 40n, Mm.Wasm.Bytes.get(False{}, a2, m2), Sd.Word.cat(8n, 32n, Mm.Wasm.Bytes.get(False{}, a3, m2), Sd.Word.cat(8n, 24n, Mm.Wasm.Bytes.get(False{}, a4, m2), Sd.Word.cat(8n, 16n, Mm.Wasm.Bytes.get(False{}, a5, m2), Sd.Word.cat(8n, 8n, Mm.Wasm.Bytes.get(False{}, a6, m2), Sd.Word.cat(8n, 0n, _, WNil{})))))))) == Mm.Wasm.Bytes.read(8n, False{}, m2, a) : Word(64n)}
  {==}

def SEP.is_zero8_store_hdr(
  +m: Mm.Wasm.Bytes, +pw: Word(32n), +lw: Word(32n), +a: U32,
  h0: {Nat.is_le(8n, U32.to_nat(Ex.Wasm.u32(Ex.Wasm.w64(a)))) == True{} : Bool},
  h1: {Nat.is_le(8n, U32.to_nat(Ex.Wasm.u32(Word.inc(64n, Ex.Wasm.w64(a))))) == True{} : Bool},
  h2: {Nat.is_le(8n, U32.to_nat(Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Ex.Wasm.w64(a)))))) == True{} : Bool},
  h3: {Nat.is_le(8n, U32.to_nat(Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Ex.Wasm.w64(a))))))) == True{} : Bool},
  h4: {Nat.is_le(8n, U32.to_nat(Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Ex.Wasm.w64(a)))))))) == True{} : Bool},
  h5: {Nat.is_le(8n, U32.to_nat(Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Ex.Wasm.w64(a))))))))) == True{} : Bool},
  h6: {Nat.is_le(8n, U32.to_nat(Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Ex.Wasm.w64(a)))))))))) == True{} : Bool},
  h7: {Nat.is_le(8n, U32.to_nat(Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Ex.Wasm.w64(a))))))))))) == True{} : Bool}
) -> {SEP.is_zero8(SEP.store_hdr(m, pw, lw), a) == SEP.is_zero8(m, a) : Bool}:
  +a0 = Ex.Wasm.w64(a)
  +a1 = Word.inc(64n, a0)
  +a2 = Word.inc(64n, a1)
  +a3 = Word.inc(64n, a2)
  +a4 = Word.inc(64n, a3)
  +a5 = Word.inc(64n, a4)
  +a6 = Word.inc(64n, a5)
  +a7 = Word.inc(64n, a6)
  Equal.cong(Word(64n), Bool, w => Cmp.is_eq(Word.cmp(64n, w, Word.zero(64n))),
    Mm.Wasm.Bytes.read(8n, False{}, SEP.store_hdr(m, pw, lw), a0),
    Mm.Wasm.Bytes.read(8n, False{}, m, a0),
    SEP.bytes_read8_eq(SEP.store_hdr(m, pw, lw), m, a0,
      SEP.get_store_hdr_ge8(m, pw, lw, Ex.Wasm.u32(a0), h0),
      SEP.get_store_hdr_ge8(m, pw, lw, Ex.Wasm.u32(a1), h1),
      SEP.get_store_hdr_ge8(m, pw, lw, Ex.Wasm.u32(a2), h2),
      SEP.get_store_hdr_ge8(m, pw, lw, Ex.Wasm.u32(a3), h3),
      SEP.get_store_hdr_ge8(m, pw, lw, Ex.Wasm.u32(a4), h4),
      SEP.get_store_hdr_ge8(m, pw, lw, Ex.Wasm.u32(a5), h5),
      SEP.get_store_hdr_ge8(m, pw, lw, Ex.Wasm.u32(a6), h6),
      SEP.get_store_hdr_ge8(m, pw, lw, Ex.Wasm.u32(a7), h7)))

def SEP.freelist_zero_store_hdr(
  +m: Mm.Wasm.Bytes, +pw: Word(32n), +lw: Word(32n),
  hf: {SEP.is_freelist_zero(m) == True{} : Bool}
) -> {SEP.is_freelist_zero(SEP.store_hdr(m, pw, lw)) == True{} : Bool}:
  +m1 = SEP.store_hdr(m, pw, lw)
  %Equal.sym(Bool, SEP.is_zero8(m1, 64), SEP.is_zero8(m, 64), SEP.is_zero8_store_hdr(m, pw, lw, 64, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) :
    {(_ && SEP.is_zero8(m1, 72) && SEP.is_zero8(m1, 80) && SEP.is_zero8(m1, 88) && SEP.is_zero8(m1, 96) && SEP.is_zero8(m1, 104) && SEP.is_zero8(m1, 112) && SEP.is_zero8(m1, 120)) == True{} : Bool}
  %Equal.sym(Bool, SEP.is_zero8(m1, 72), SEP.is_zero8(m, 72), SEP.is_zero8_store_hdr(m, pw, lw, 72, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) :
    {(SEP.is_zero8(m, 64) && _ && SEP.is_zero8(m1, 80) && SEP.is_zero8(m1, 88) && SEP.is_zero8(m1, 96) && SEP.is_zero8(m1, 104) && SEP.is_zero8(m1, 112) && SEP.is_zero8(m1, 120)) == True{} : Bool}
  %Equal.sym(Bool, SEP.is_zero8(m1, 80), SEP.is_zero8(m, 80), SEP.is_zero8_store_hdr(m, pw, lw, 80, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) :
    {(SEP.is_zero8(m, 64) && SEP.is_zero8(m, 72) && _ && SEP.is_zero8(m1, 88) && SEP.is_zero8(m1, 96) && SEP.is_zero8(m1, 104) && SEP.is_zero8(m1, 112) && SEP.is_zero8(m1, 120)) == True{} : Bool}
  %Equal.sym(Bool, SEP.is_zero8(m1, 88), SEP.is_zero8(m, 88), SEP.is_zero8_store_hdr(m, pw, lw, 88, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) :
    {(SEP.is_zero8(m, 64) && SEP.is_zero8(m, 72) && SEP.is_zero8(m, 80) && _ && SEP.is_zero8(m1, 96) && SEP.is_zero8(m1, 104) && SEP.is_zero8(m1, 112) && SEP.is_zero8(m1, 120)) == True{} : Bool}
  %Equal.sym(Bool, SEP.is_zero8(m1, 96), SEP.is_zero8(m, 96), SEP.is_zero8_store_hdr(m, pw, lw, 96, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) :
    {(SEP.is_zero8(m, 64) && SEP.is_zero8(m, 72) && SEP.is_zero8(m, 80) && SEP.is_zero8(m, 88) && _ && SEP.is_zero8(m1, 104) && SEP.is_zero8(m1, 112) && SEP.is_zero8(m1, 120)) == True{} : Bool}
  %Equal.sym(Bool, SEP.is_zero8(m1, 104), SEP.is_zero8(m, 104), SEP.is_zero8_store_hdr(m, pw, lw, 104, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) :
    {(SEP.is_zero8(m, 64) && SEP.is_zero8(m, 72) && SEP.is_zero8(m, 80) && SEP.is_zero8(m, 88) && SEP.is_zero8(m, 96) && _ && SEP.is_zero8(m1, 112) && SEP.is_zero8(m1, 120)) == True{} : Bool}
  %Equal.sym(Bool, SEP.is_zero8(m1, 112), SEP.is_zero8(m, 112), SEP.is_zero8_store_hdr(m, pw, lw, 112, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) :
    {(SEP.is_zero8(m, 64) && SEP.is_zero8(m, 72) && SEP.is_zero8(m, 80) && SEP.is_zero8(m, 88) && SEP.is_zero8(m, 96) && SEP.is_zero8(m, 104) && _ && SEP.is_zero8(m1, 120)) == True{} : Bool}
  %Equal.sym(Bool, SEP.is_zero8(m1, 120), SEP.is_zero8(m, 120), SEP.is_zero8_store_hdr(m, pw, lw, 120, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) :
    {(SEP.is_zero8(m, 64) && SEP.is_zero8(m, 72) && SEP.is_zero8(m, 80) && SEP.is_zero8(m, 88) && SEP.is_zero8(m, 96) && SEP.is_zero8(m, 104) && SEP.is_zero8(m, 112) && _) == True{} : Bool}
  hf

def SEP.is_zero8_write_bytes(
  +xs: List<&2, Word(8n)>, +start: U32, +m: Mm.Wasm.Bytes, +T: Nat, +a: U32,
  +hones: {1n+Word.to_nat(32n, SEP.w.ones(32n)) == T : Nat},
  +hge128: {Nat.is_le(128n, U32.to_nat(start)) == True{} : Bool},
  +hbd: {Nat.is_le(Nat.add(U32.to_nat(start), List.length(&2, Word(8n), xs)), T) == True{} : Bool},
  h0: {Nat.is_lt(U32.to_nat(Ex.Wasm.u32(Ex.Wasm.w64(a))), 128n) == True{} : Bool},
  h1: {Nat.is_lt(U32.to_nat(Ex.Wasm.u32(Word.inc(64n, Ex.Wasm.w64(a)))), 128n) == True{} : Bool},
  h2: {Nat.is_lt(U32.to_nat(Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Ex.Wasm.w64(a))))), 128n) == True{} : Bool},
  h3: {Nat.is_lt(U32.to_nat(Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Ex.Wasm.w64(a)))))), 128n) == True{} : Bool},
  h4: {Nat.is_lt(U32.to_nat(Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Ex.Wasm.w64(a))))))), 128n) == True{} : Bool},
  h5: {Nat.is_lt(U32.to_nat(Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Ex.Wasm.w64(a)))))))), 128n) == True{} : Bool},
  h6: {Nat.is_lt(U32.to_nat(Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Ex.Wasm.w64(a))))))))), 128n) == True{} : Bool},
  h7: {Nat.is_lt(U32.to_nat(Ex.Wasm.u32(Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Ex.Wasm.w64(a)))))))))), 128n) == True{} : Bool}
) -> {SEP.is_zero8(Ex.Wasm.write.bytes(xs, start, m), a) == SEP.is_zero8(m, a) : Bool}:
  +a0 = Ex.Wasm.w64(a)
  +a1 = Word.inc(64n, a0)
  +a2 = Word.inc(64n, a1)
  +a3 = Word.inc(64n, a2)
  +a4 = Word.inc(64n, a3)
  +a5 = Word.inc(64n, a4)
  +a6 = Word.inc(64n, a5)
  +a7 = Word.inc(64n, a6)
  Equal.cong(Word(64n), Bool, w => Cmp.is_eq(Word.cmp(64n, w, Word.zero(64n))),
    Mm.Wasm.Bytes.read(8n, False{}, Ex.Wasm.write.bytes(xs, start, m), a0),
    Mm.Wasm.Bytes.read(8n, False{}, m, a0),
    SEP.bytes_read8_eq(Ex.Wasm.write.bytes(xs, start, m), m, a0,
      SEP.get_write_bytes_gt(xs, start, Ex.Wasm.u32(a0), m, T, hones, SEP.lt_le_trans(U32.to_nat(Ex.Wasm.u32(a0)), 128n, U32.to_nat(start), h0, hge128), hbd),
      SEP.get_write_bytes_gt(xs, start, Ex.Wasm.u32(a1), m, T, hones, SEP.lt_le_trans(U32.to_nat(Ex.Wasm.u32(a1)), 128n, U32.to_nat(start), h1, hge128), hbd),
      SEP.get_write_bytes_gt(xs, start, Ex.Wasm.u32(a2), m, T, hones, SEP.lt_le_trans(U32.to_nat(Ex.Wasm.u32(a2)), 128n, U32.to_nat(start), h2, hge128), hbd),
      SEP.get_write_bytes_gt(xs, start, Ex.Wasm.u32(a3), m, T, hones, SEP.lt_le_trans(U32.to_nat(Ex.Wasm.u32(a3)), 128n, U32.to_nat(start), h3, hge128), hbd),
      SEP.get_write_bytes_gt(xs, start, Ex.Wasm.u32(a4), m, T, hones, SEP.lt_le_trans(U32.to_nat(Ex.Wasm.u32(a4)), 128n, U32.to_nat(start), h4, hge128), hbd),
      SEP.get_write_bytes_gt(xs, start, Ex.Wasm.u32(a5), m, T, hones, SEP.lt_le_trans(U32.to_nat(Ex.Wasm.u32(a5)), 128n, U32.to_nat(start), h5, hge128), hbd),
      SEP.get_write_bytes_gt(xs, start, Ex.Wasm.u32(a6), m, T, hones, SEP.lt_le_trans(U32.to_nat(Ex.Wasm.u32(a6)), 128n, U32.to_nat(start), h6, hge128), hbd),
      SEP.get_write_bytes_gt(xs, start, Ex.Wasm.u32(a7), m, T, hones, SEP.lt_le_trans(U32.to_nat(Ex.Wasm.u32(a7)), 128n, U32.to_nat(start), h7, hge128), hbd)))

def SEP.freelist_zero_write_bytes(
  +xs: List<&2, Word(8n)>, +start: U32, +m: Mm.Wasm.Bytes, +T: Nat,
  +hones: {1n+Word.to_nat(32n, SEP.w.ones(32n)) == T : Nat},
  +hge128: {Nat.is_le(128n, U32.to_nat(start)) == True{} : Bool},
  +hbd: {Nat.is_le(Nat.add(U32.to_nat(start), List.length(&2, Word(8n), xs)), T) == True{} : Bool},
  hf: {SEP.is_freelist_zero(m) == True{} : Bool}
) -> {SEP.is_freelist_zero(Ex.Wasm.write.bytes(xs, start, m)) == True{} : Bool}:
  +m1 = Ex.Wasm.write.bytes(xs, start, m)
  %Equal.sym(Bool, SEP.is_zero8(m1, 64), SEP.is_zero8(m, 64), SEP.is_zero8_write_bytes(xs, start, m, T, 64, hones, hge128, hbd, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) :
    {(_ && SEP.is_zero8(m1, 72) && SEP.is_zero8(m1, 80) && SEP.is_zero8(m1, 88) && SEP.is_zero8(m1, 96) && SEP.is_zero8(m1, 104) && SEP.is_zero8(m1, 112) && SEP.is_zero8(m1, 120)) == True{} : Bool}
  %Equal.sym(Bool, SEP.is_zero8(m1, 72), SEP.is_zero8(m, 72), SEP.is_zero8_write_bytes(xs, start, m, T, 72, hones, hge128, hbd, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) :
    {(SEP.is_zero8(m, 64) && _ && SEP.is_zero8(m1, 80) && SEP.is_zero8(m1, 88) && SEP.is_zero8(m1, 96) && SEP.is_zero8(m1, 104) && SEP.is_zero8(m1, 112) && SEP.is_zero8(m1, 120)) == True{} : Bool}
  %Equal.sym(Bool, SEP.is_zero8(m1, 80), SEP.is_zero8(m, 80), SEP.is_zero8_write_bytes(xs, start, m, T, 80, hones, hge128, hbd, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) :
    {(SEP.is_zero8(m, 64) && SEP.is_zero8(m, 72) && _ && SEP.is_zero8(m1, 88) && SEP.is_zero8(m1, 96) && SEP.is_zero8(m1, 104) && SEP.is_zero8(m1, 112) && SEP.is_zero8(m1, 120)) == True{} : Bool}
  %Equal.sym(Bool, SEP.is_zero8(m1, 88), SEP.is_zero8(m, 88), SEP.is_zero8_write_bytes(xs, start, m, T, 88, hones, hge128, hbd, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) :
    {(SEP.is_zero8(m, 64) && SEP.is_zero8(m, 72) && SEP.is_zero8(m, 80) && _ && SEP.is_zero8(m1, 96) && SEP.is_zero8(m1, 104) && SEP.is_zero8(m1, 112) && SEP.is_zero8(m1, 120)) == True{} : Bool}
  %Equal.sym(Bool, SEP.is_zero8(m1, 96), SEP.is_zero8(m, 96), SEP.is_zero8_write_bytes(xs, start, m, T, 96, hones, hge128, hbd, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) :
    {(SEP.is_zero8(m, 64) && SEP.is_zero8(m, 72) && SEP.is_zero8(m, 80) && SEP.is_zero8(m, 88) && _ && SEP.is_zero8(m1, 104) && SEP.is_zero8(m1, 112) && SEP.is_zero8(m1, 120)) == True{} : Bool}
  %Equal.sym(Bool, SEP.is_zero8(m1, 104), SEP.is_zero8(m, 104), SEP.is_zero8_write_bytes(xs, start, m, T, 104, hones, hge128, hbd, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) :
    {(SEP.is_zero8(m, 64) && SEP.is_zero8(m, 72) && SEP.is_zero8(m, 80) && SEP.is_zero8(m, 88) && SEP.is_zero8(m, 96) && _ && SEP.is_zero8(m1, 112) && SEP.is_zero8(m1, 120)) == True{} : Bool}
  %Equal.sym(Bool, SEP.is_zero8(m1, 112), SEP.is_zero8(m, 112), SEP.is_zero8_write_bytes(xs, start, m, T, 112, hones, hge128, hbd, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) :
    {(SEP.is_zero8(m, 64) && SEP.is_zero8(m, 72) && SEP.is_zero8(m, 80) && SEP.is_zero8(m, 88) && SEP.is_zero8(m, 96) && SEP.is_zero8(m, 104) && _ && SEP.is_zero8(m1, 120)) == True{} : Bool}
  %Equal.sym(Bool, SEP.is_zero8(m1, 120), SEP.is_zero8(m, 120), SEP.is_zero8_write_bytes(xs, start, m, T, 120, hones, hge128, hbd, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})) :
    {(SEP.is_zero8(m, 64) && SEP.is_zero8(m, 72) && SEP.is_zero8(m, 80) && SEP.is_zero8(m, 88) && SEP.is_zero8(m, 96) && SEP.is_zero8(m, 104) && SEP.is_zero8(m, 112) && _) == True{} : Bool}
  hf

def SEP.and_l(a: Bool, b: Bool, h: {(a && b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: WF.ft({False{} == True{} : Bool}, h)

def SEP.and_r(a: Bool, b: Bool, h: {(a && b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: h
    case False{}: WF.ft({b == True{} : Bool}, h)

def SEP.is_zero8_to_eq(+bytes: Mm.Wasm.Bytes, +a: U32, h: {SEP.is_zero8(bytes, a) == True{} : Bool}) ->
  {Mm.Wasm.Bytes.read(8n, False{}, bytes, Ex.Wasm.w64(a)) == Word.zero(64n) : Word(64n)}:
  WF.Word.cmp_eq(64n, Mm.Wasm.Bytes.read(8n, False{}, bytes, Ex.Wasm.w64(a)), Word.zero(64n), h)

def SEP.mod_width_64_zero(m: Nat) -> {In.Int.mod_width.go(64n, m, Word.zero(m)) == 0n : Nat}:
  match m:
    case 0n: {==}
    case 1n+p:
      %Equal.sym(Nat, In.Int.mod_width.go(64n, p, Word.zero(p)), 0n, SEP.mod_width_64_zero(p)) :
        {In.Int.mod_width.step(64n, Nat.double(_)) == 0n : Nat}
      {==}

def SEP.mod_width_cong(+a: Word(64n), +b: Word(64n), +n: Nat, hab: {a == b : Word(64n)}, hb: {In.Int.mod_width(64n, b) == n : Nat}) ->
  {In.Int.mod_width(64n, a) == n : Nat}:
  %Equal.sym(Word(64n), a, b, hab) : {In.Int.mod_width(64n, _) == n : Nat}
  hb

def SEP.mod_width_64_3.of(+t: Word(62n), ht: {In.Int.mod_width.go(64n, 62n, t) == 0n : Nat}) ->
  {In.Int.mod_width(64n, WCon{True{}, WCon{True{}, t}}) == 3n : Nat}:
  %Equal.sym(Nat, In.Int.mod_width.go(64n, 62n, t), 0n, ht) :
    {In.Int.mod_width.step(64n, 1n+Nat.double(In.Int.mod_width.step(64n, 1n+Nat.double(_)))) == 3n : Nat}
  {==}

def SEP.mod_width_64_3() -> {In.Int.mod_width(64n, Rt.Rt.u64(3, 0)) == 3n : Nat}:
  SEP.mod_width_cong(Rt.Rt.u64(3, 0), WCon{True{}, WCon{True{}, Word.zero(62n)}}, 3n, {==},
    SEP.mod_width_64_3.of(Word.zero(62n), SEP.mod_width_64_zero(62n)))

def SEP.mod_width_64_16.of(+t: Word(59n), ht: {In.Int.mod_width.go(64n, 59n, t) == 0n : Nat}) ->
  {In.Int.mod_width(64n, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}) == 16n : Nat}:
  %Equal.sym(Nat, In.Int.mod_width.go(64n, 59n, t), 0n, ht) :
    {In.Int.mod_width.step(64n, Nat.double(In.Int.mod_width.step(64n, Nat.double(In.Int.mod_width.step(64n, Nat.double(In.Int.mod_width.step(64n, Nat.double(In.Int.mod_width.step(64n, 1n+Nat.double(_)))))))))) == 16n : Nat}
  {==}

def SEP.mod_width_64_16() -> {In.Int.mod_width(64n, Rt.Rt.u64(16, 0)) == 16n : Nat}:
  SEP.mod_width_cong(Rt.Rt.u64(16, 0), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(59n)}}}}}, 16n, {==},
    SEP.mod_width_64_16.of(Word.zero(59n), SEP.mod_width_64_zero(59n)))

def SEP.shl64_of_mw(+x: Word(64n), +k: Word(64n), +n: Nat, h: {In.Int.mod_width(64n, k) == n : Nat}) ->
  {In.Int.shl(64n, x, k) == Sd.Word.shl_by(64n, n, x) : Word(64n)}:
  Equal.cong(Nat, Word(64n), m => Sd.Word.shl_by(64n, m, x), In.Int.mod_width(64n, k), n, h)

def SEP.shr64_of_mw(+x: Word(64n), +k: Word(64n), +n: Nat, h: {In.Int.mod_width(64n, k) == n : Nat}) ->
  {In.Int.shr_u(64n, x, k) == Sd.Word.shr_by(64n, n, x) : Word(64n)}:
  Equal.cong(Nat, Word(64n), m => Sd.Word.shr_by(64n, m, x), In.Int.mod_width(64n, k), n, h)

def SEP.shl64_3(+x: Word(64n)) -> {In.Int.shl(64n, x, Rt.Rt.u64(3, 0)) == Sd.Word.shl_by(64n, 3n, x) : Word(64n)}:
  SEP.shl64_of_mw(x, Rt.Rt.u64(3, 0), 3n, SEP.mod_width_64_3())

def SEP.shr64_3(+x: Word(64n)) -> {In.Int.shr_u(64n, x, Rt.Rt.u64(3, 0)) == Sd.Word.shr_by(64n, 3n, x) : Word(64n)}:
  SEP.shr64_of_mw(x, Rt.Rt.u64(3, 0), 3n, SEP.mod_width_64_3())

def SEP.shl64_16(+x: Word(64n)) -> {In.Int.shl(64n, x, Rt.Rt.u64(16, 0)) == Sd.Word.shl_by(64n, 16n, x) : Word(64n)}:
  SEP.shl64_of_mw(x, Rt.Rt.u64(16, 0), 16n, SEP.mod_width_64_16())

def SEP.shr64_16(+x: Word(64n)) -> {In.Int.shr_u(64n, x, Rt.Rt.u64(16, 0)) == Sd.Word.shr_by(64n, 16n, x) : Word(64n)}:
  SEP.shr64_of_mw(x, Rt.Rt.u64(16, 0), 16n, SEP.mod_width_64_16())

def SEP.mem_load64_fl_0(
  +p: U32, +bytes: Mm.Wasm.Bytes,
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hf: {SEP.is_freelist_zero(bytes) == True{} : Bool}
) -> {Mm.Wasm.Mem.load(8n, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes},
        Ex.Wasm.w64(Ex.Wasm.u32(Word.add(64n, Rt.Rt.u64(64, 0), Sd.Word.shl_by(64n, 3n, Sd.Word.pad(3n, 61n, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}))))),
        Word.zero(64n)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}:
  +r6 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96) && SEP.is_zero8(bytes, 104) && SEP.is_zero8(bytes, 112), SEP.is_zero8(bytes, 120), hf)
  +r5 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96) && SEP.is_zero8(bytes, 104), SEP.is_zero8(bytes, 112), r6)
  +r4 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96), SEP.is_zero8(bytes, 104), r5)
  +r3 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88), SEP.is_zero8(bytes, 96), r4)
  +r2 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80), SEP.is_zero8(bytes, 88), r3)
  +r1 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72), SEP.is_zero8(bytes, 80), r2)
  +h = SEP.and_l(SEP.is_zero8(bytes, 64), SEP.is_zero8(bytes, 72), r1)
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(Ex.Wasm.w64(p), Mm.Wasm.Mem.wide(Rt.Rt.u64(64, 0)), Rt.Rt.u64(8, 0)), True{},
    SEP.mem_fits_low16(p, Sd.Word.low(16n, 64n, Mm.Wasm.Mem.wide(Rt.Rt.u64(72, 0))), hge)) :
    {Mm.Wasm.Mem.load.if(_, 8n, False{}, bytes, Rt.Rt.u64(64, 0)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}
  Equal.cong(Word(64n), Maybe<&2, Word(64n)>, w => Some{w}, Mm.Wasm.Bytes.read(8n, False{}, bytes, Rt.Rt.u64(64, 0)), Word.zero(64n),
    SEP.is_zero8_to_eq(bytes, 64, h))

def SEP.mem_load64_fl_1(
  +p: U32, +bytes: Mm.Wasm.Bytes,
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hf: {SEP.is_freelist_zero(bytes) == True{} : Bool}
) -> {Mm.Wasm.Mem.load(8n, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes},
        Ex.Wasm.w64(Ex.Wasm.u32(Word.add(64n, Rt.Rt.u64(64, 0), Sd.Word.shl_by(64n, 3n, Sd.Word.pad(3n, 61n, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}))))),
        Word.zero(64n)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}:
  +r6 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96) && SEP.is_zero8(bytes, 104) && SEP.is_zero8(bytes, 112), SEP.is_zero8(bytes, 120), hf)
  +r5 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96) && SEP.is_zero8(bytes, 104), SEP.is_zero8(bytes, 112), r6)
  +r4 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96), SEP.is_zero8(bytes, 104), r5)
  +r3 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88), SEP.is_zero8(bytes, 96), r4)
  +r2 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80), SEP.is_zero8(bytes, 88), r3)
  +r1 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72), SEP.is_zero8(bytes, 80), r2)
  +h = SEP.and_r(SEP.is_zero8(bytes, 64), SEP.is_zero8(bytes, 72), r1)
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(Ex.Wasm.w64(p), Mm.Wasm.Mem.wide(Rt.Rt.u64(72, 0)), Rt.Rt.u64(8, 0)), True{},
    SEP.mem_fits_low16(p, Sd.Word.low(16n, 64n, Mm.Wasm.Mem.wide(Rt.Rt.u64(80, 0))), hge)) :
    {Mm.Wasm.Mem.load.if(_, 8n, False{}, bytes, Rt.Rt.u64(72, 0)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}
  Equal.cong(Word(64n), Maybe<&2, Word(64n)>, w => Some{w}, Mm.Wasm.Bytes.read(8n, False{}, bytes, Rt.Rt.u64(72, 0)), Word.zero(64n),
    SEP.is_zero8_to_eq(bytes, 72, h))

def SEP.mem_load64_fl_2(
  +p: U32, +bytes: Mm.Wasm.Bytes,
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hf: {SEP.is_freelist_zero(bytes) == True{} : Bool}
) -> {Mm.Wasm.Mem.load(8n, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes},
        Ex.Wasm.w64(Ex.Wasm.u32(Word.add(64n, Rt.Rt.u64(64, 0), Sd.Word.shl_by(64n, 3n, Sd.Word.pad(3n, 61n, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}))))),
        Word.zero(64n)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}:
  +r6 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96) && SEP.is_zero8(bytes, 104) && SEP.is_zero8(bytes, 112), SEP.is_zero8(bytes, 120), hf)
  +r5 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96) && SEP.is_zero8(bytes, 104), SEP.is_zero8(bytes, 112), r6)
  +r4 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96), SEP.is_zero8(bytes, 104), r5)
  +r3 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88), SEP.is_zero8(bytes, 96), r4)
  +r2 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80), SEP.is_zero8(bytes, 88), r3)
  +h = SEP.and_r(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72), SEP.is_zero8(bytes, 80), r2)
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(Ex.Wasm.w64(p), Mm.Wasm.Mem.wide(Rt.Rt.u64(80, 0)), Rt.Rt.u64(8, 0)), True{},
    SEP.mem_fits_low16(p, Sd.Word.low(16n, 64n, Mm.Wasm.Mem.wide(Rt.Rt.u64(88, 0))), hge)) :
    {Mm.Wasm.Mem.load.if(_, 8n, False{}, bytes, Rt.Rt.u64(80, 0)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}
  Equal.cong(Word(64n), Maybe<&2, Word(64n)>, w => Some{w}, Mm.Wasm.Bytes.read(8n, False{}, bytes, Rt.Rt.u64(80, 0)), Word.zero(64n),
    SEP.is_zero8_to_eq(bytes, 80, h))

def SEP.mem_load64_fl_3(
  +p: U32, +bytes: Mm.Wasm.Bytes,
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hf: {SEP.is_freelist_zero(bytes) == True{} : Bool}
) -> {Mm.Wasm.Mem.load(8n, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes},
        Ex.Wasm.w64(Ex.Wasm.u32(Word.add(64n, Rt.Rt.u64(64, 0), Sd.Word.shl_by(64n, 3n, Sd.Word.pad(3n, 61n, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}))))),
        Word.zero(64n)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}:
  +r6 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96) && SEP.is_zero8(bytes, 104) && SEP.is_zero8(bytes, 112), SEP.is_zero8(bytes, 120), hf)
  +r5 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96) && SEP.is_zero8(bytes, 104), SEP.is_zero8(bytes, 112), r6)
  +r4 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96), SEP.is_zero8(bytes, 104), r5)
  +r3 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88), SEP.is_zero8(bytes, 96), r4)
  +h = SEP.and_r(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80), SEP.is_zero8(bytes, 88), r3)
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(Ex.Wasm.w64(p), Mm.Wasm.Mem.wide(Rt.Rt.u64(88, 0)), Rt.Rt.u64(8, 0)), True{},
    SEP.mem_fits_low16(p, Sd.Word.low(16n, 64n, Mm.Wasm.Mem.wide(Rt.Rt.u64(96, 0))), hge)) :
    {Mm.Wasm.Mem.load.if(_, 8n, False{}, bytes, Rt.Rt.u64(88, 0)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}
  Equal.cong(Word(64n), Maybe<&2, Word(64n)>, w => Some{w}, Mm.Wasm.Bytes.read(8n, False{}, bytes, Rt.Rt.u64(88, 0)), Word.zero(64n),
    SEP.is_zero8_to_eq(bytes, 88, h))

def SEP.mem_load64_fl_4(
  +p: U32, +bytes: Mm.Wasm.Bytes,
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hf: {SEP.is_freelist_zero(bytes) == True{} : Bool}
) -> {Mm.Wasm.Mem.load(8n, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes},
        Ex.Wasm.w64(Ex.Wasm.u32(Word.add(64n, Rt.Rt.u64(64, 0), Sd.Word.shl_by(64n, 3n, Sd.Word.pad(3n, 61n, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}))))),
        Word.zero(64n)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}:
  +r6 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96) && SEP.is_zero8(bytes, 104) && SEP.is_zero8(bytes, 112), SEP.is_zero8(bytes, 120), hf)
  +r5 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96) && SEP.is_zero8(bytes, 104), SEP.is_zero8(bytes, 112), r6)
  +r4 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96), SEP.is_zero8(bytes, 104), r5)
  +h = SEP.and_r(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88), SEP.is_zero8(bytes, 96), r4)
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(Ex.Wasm.w64(p), Mm.Wasm.Mem.wide(Rt.Rt.u64(96, 0)), Rt.Rt.u64(8, 0)), True{},
    SEP.mem_fits_low16(p, Sd.Word.low(16n, 64n, Mm.Wasm.Mem.wide(Rt.Rt.u64(104, 0))), hge)) :
    {Mm.Wasm.Mem.load.if(_, 8n, False{}, bytes, Rt.Rt.u64(96, 0)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}
  Equal.cong(Word(64n), Maybe<&2, Word(64n)>, w => Some{w}, Mm.Wasm.Bytes.read(8n, False{}, bytes, Rt.Rt.u64(96, 0)), Word.zero(64n),
    SEP.is_zero8_to_eq(bytes, 96, h))

def SEP.mem_load64_fl_5(
  +p: U32, +bytes: Mm.Wasm.Bytes,
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hf: {SEP.is_freelist_zero(bytes) == True{} : Bool}
) -> {Mm.Wasm.Mem.load(8n, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes},
        Ex.Wasm.w64(Ex.Wasm.u32(Word.add(64n, Rt.Rt.u64(64, 0), Sd.Word.shl_by(64n, 3n, Sd.Word.pad(3n, 61n, WCon{True{}, WCon{False{}, WCon{True{}, WNil{}}}}))))),
        Word.zero(64n)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}:
  +r6 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96) && SEP.is_zero8(bytes, 104) && SEP.is_zero8(bytes, 112), SEP.is_zero8(bytes, 120), hf)
  +r5 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96) && SEP.is_zero8(bytes, 104), SEP.is_zero8(bytes, 112), r6)
  +h = SEP.and_r(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96), SEP.is_zero8(bytes, 104), r5)
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(Ex.Wasm.w64(p), Mm.Wasm.Mem.wide(Rt.Rt.u64(104, 0)), Rt.Rt.u64(8, 0)), True{},
    SEP.mem_fits_low16(p, Sd.Word.low(16n, 64n, Mm.Wasm.Mem.wide(Rt.Rt.u64(112, 0))), hge)) :
    {Mm.Wasm.Mem.load.if(_, 8n, False{}, bytes, Rt.Rt.u64(104, 0)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}
  Equal.cong(Word(64n), Maybe<&2, Word(64n)>, w => Some{w}, Mm.Wasm.Bytes.read(8n, False{}, bytes, Rt.Rt.u64(104, 0)), Word.zero(64n),
    SEP.is_zero8_to_eq(bytes, 104, h))

def SEP.mem_load64_fl_6(
  +p: U32, +bytes: Mm.Wasm.Bytes,
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hf: {SEP.is_freelist_zero(bytes) == True{} : Bool}
) -> {Mm.Wasm.Mem.load(8n, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes},
        Ex.Wasm.w64(Ex.Wasm.u32(Word.add(64n, Rt.Rt.u64(64, 0), Sd.Word.shl_by(64n, 3n, Sd.Word.pad(3n, 61n, WCon{False{}, WCon{True{}, WCon{True{}, WNil{}}}}))))),
        Word.zero(64n)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}:
  +r6 = SEP.and_l(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96) && SEP.is_zero8(bytes, 104) && SEP.is_zero8(bytes, 112), SEP.is_zero8(bytes, 120), hf)
  +h = SEP.and_r(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96) && SEP.is_zero8(bytes, 104), SEP.is_zero8(bytes, 112), r6)
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(Ex.Wasm.w64(p), Mm.Wasm.Mem.wide(Rt.Rt.u64(112, 0)), Rt.Rt.u64(8, 0)), True{},
    SEP.mem_fits_low16(p, Sd.Word.low(16n, 64n, Mm.Wasm.Mem.wide(Rt.Rt.u64(120, 0))), hge)) :
    {Mm.Wasm.Mem.load.if(_, 8n, False{}, bytes, Rt.Rt.u64(112, 0)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}
  Equal.cong(Word(64n), Maybe<&2, Word(64n)>, w => Some{w}, Mm.Wasm.Bytes.read(8n, False{}, bytes, Rt.Rt.u64(112, 0)), Word.zero(64n),
    SEP.is_zero8_to_eq(bytes, 112, h))

def SEP.mem_load64_fl_7(
  +p: U32, +bytes: Mm.Wasm.Bytes,
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hf: {SEP.is_freelist_zero(bytes) == True{} : Bool}
) -> {Mm.Wasm.Mem.load(8n, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes},
        Ex.Wasm.w64(Ex.Wasm.u32(Word.add(64n, Rt.Rt.u64(64, 0), Sd.Word.shl_by(64n, 3n, Sd.Word.pad(3n, 61n, WCon{True{}, WCon{True{}, WCon{True{}, WNil{}}}}))))),
        Word.zero(64n)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}:
  +h = SEP.and_r(SEP.is_zero8(bytes, 64) && SEP.is_zero8(bytes, 72) && SEP.is_zero8(bytes, 80) && SEP.is_zero8(bytes, 88) && SEP.is_zero8(bytes, 96) && SEP.is_zero8(bytes, 104) && SEP.is_zero8(bytes, 112), SEP.is_zero8(bytes, 120), hf)
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(Ex.Wasm.w64(p), Mm.Wasm.Mem.wide(Rt.Rt.u64(120, 0)), Rt.Rt.u64(8, 0)), True{},
    SEP.mem_fits_low16(p, Sd.Word.low(16n, 64n, Mm.Wasm.Mem.wide(Rt.Rt.u64(128, 0))), hge)) :
    {Mm.Wasm.Mem.load.if(_, 8n, False{}, bytes, Rt.Rt.u64(120, 0)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}
  Equal.cong(Word(64n), Maybe<&2, Word(64n)>, w => Some{w}, Mm.Wasm.Bytes.read(8n, False{}, bytes, Rt.Rt.u64(120, 0)), Word.zero(64n),
    SEP.is_zero8_to_eq(bytes, 120, h))

def SEP.mem_load64_fl_slot(
  +p: U32, +bytes: Mm.Wasm.Bytes, b0: Bool, b1: Bool, b2: Bool,
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hf: {SEP.is_freelist_zero(bytes) == True{} : Bool}
) -> {Mm.Wasm.Mem.load(8n, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes},
        Ex.Wasm.w64(Ex.Wasm.u32(Word.add(64n, Rt.Rt.u64(64, 0), Sd.Word.shl_by(64n, 3n, Sd.Word.pad(3n, 61n, WCon{b0, WCon{b1, WCon{b2, WNil{}}}}))))),
        Word.zero(64n)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}:
  match b0 b1 b2:
    case False{} False{} False{}: SEP.mem_load64_fl_0(p, bytes, hge, hf)
    case True{} False{} False{}: SEP.mem_load64_fl_1(p, bytes, hge, hf)
    case False{} True{} False{}: SEP.mem_load64_fl_2(p, bytes, hge, hf)
    case True{} True{} False{}: SEP.mem_load64_fl_3(p, bytes, hge, hf)
    case False{} False{} True{}: SEP.mem_load64_fl_4(p, bytes, hge, hf)
    case True{} False{} True{}: SEP.mem_load64_fl_5(p, bytes, hge, hf)
    case False{} True{} True{}: SEP.mem_load64_fl_6(p, bytes, hge, hf)
    case True{} True{} True{}: SEP.mem_load64_fl_7(p, bytes, hge, hf)

def SEP.lt8_to_le7(+l1: Word(64n), hlt: {In.Int.is_lt_u(64n, l1, Rt.Rt.u64(8, 0)) == True{} : Bool}) ->
  {l1 == Sd.Word.pad(3n, 61n, Sd.Word.low(3n, 61n, l1)) : Word(64n)}:
  +hlt_nat : {Nat.is_lt(Word.to_nat(64n, l1), 8n) == True{} : Bool} =
    (%Equal.sym(Cmp, Nat.cmp(Word.to_nat(64n, l1), 8n), Word.cmp(64n, l1, Rt.Rt.u64(8, 0)), WA.cmp.nat(64n, l1, Rt.Rt.u64(8, 0))) :
       {Cmp.is_lt(_) == True{} : Bool}; hlt)
  +hle7 : {Nat.is_le(Word.to_nat(64n, l1), 7n) == True{} : Bool} =
    (%SEP.w.lt.le1(Word.to_nat(64n, l1), 8n) : {_ == True{} : Bool}; hlt_nat)
  +hcmp7 : {Cmp.is_le(Word.cmp(64n, l1, Sd.Word.pad(3n, 61n, SEP.w.ones(3n)))) == True{} : Bool} =
    (%WA.cmp.nat(64n, l1, Sd.Word.pad(3n, 61n, SEP.w.ones(3n))) : {Cmp.is_le(_) == True{} : Bool}; hle7)
  WA.hz(3n, 61n, l1, SEP.w.ones(3n), hcmp7)

def SEP.mem_load64_fl_w3(
  +p: U32, +bytes: Mm.Wasm.Bytes, w3: Word(3n),
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hf: {SEP.is_freelist_zero(bytes) == True{} : Bool}
) -> {Mm.Wasm.Mem.load(8n, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes},
        Ex.Wasm.w64(Ex.Wasm.u32(Word.add(64n, Rt.Rt.u64(64, 0), Sd.Word.shl_by(64n, 3n, Sd.Word.pad(3n, 61n, w3))))),
        Word.zero(64n)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}:
  match w3:
    case WCon{b0, WCon{b1, WCon{b2, WNil{}}}}:
      SEP.mem_load64_fl_slot(p, bytes, b0, b1, b2, hge, hf)

def SEP.mem_load64_freelist_zero(
  +p: U32, +bytes: Mm.Wasm.Bytes, +l1: Word(64n),
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  hlt: {In.Int.is_lt_u(64n, l1, Rt.Rt.u64(8, 0)) == True{} : Bool},
  +hf: {SEP.is_freelist_zero(bytes) == True{} : Bool}
) -> {Mm.Wasm.Mem.load(8n, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes},
        Ex.Wasm.w64(Ex.Wasm.u32(Word.add(64n, Rt.Rt.u64(64, 0), In.Int.shl(64n, l1, Rt.Rt.u64(3, 0))))),
        Word.zero(64n)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}:
  +hp3 = SEP.lt8_to_le7(l1, hlt)
  %Equal.sym(Word(64n), In.Int.shl(64n, l1, Rt.Rt.u64(3, 0)), Sd.Word.shl_by(64n, 3n, l1), SEP.shl64_3(l1)) :
    {Mm.Wasm.Mem.load(8n, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes},
      Ex.Wasm.w64(Ex.Wasm.u32(Word.add(64n, Rt.Rt.u64(64, 0), _))),
      Word.zero(64n)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}
  %Equal.sym(Word(64n), l1, Sd.Word.pad(3n, 61n, Sd.Word.low(3n, 61n, l1)), hp3) :
    {Mm.Wasm.Mem.load(8n, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes},
      Ex.Wasm.w64(Ex.Wasm.u32(Word.add(64n, Rt.Rt.u64(64, 0), Sd.Word.shl_by(64n, 3n, _)))),
      Word.zero(64n)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}
  SEP.mem_load64_fl_w3(p, bytes, Sd.Word.low(3n, 61n, l1), hge, hf)


# ==============================================================================
# Section 3: Goal 2 — Decoded Session Entry & Single-Turn Execution
# ==============================================================================

def SEP.low_pad(k: Nat, +m: Nat, w: Word(k)) -> {Sd.Word.low(k, m, Sd.Word.pad(k, m, w)) == w : Word(k)}:
  match k:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+kp:
      match w:
        case WCon{b, t}:
          Equal.cong(Word(kp), Word(1n+kp), r => WCon{b, r},
            Sd.Word.low(kp, m, Sd.Word.pad(kp, m, t)), t, SEP.low_pad(kp, m, t))

def SEP.session_mod() -> Sx.Wasm.Module:
  RP.RP.linked_module(RP.RP.code.session_entry())

def SEP.mk_fixed(cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed) -> Ex.Wasm.Fixed:
  Ex.Wasm.Fixed{SEP.session_mod(), cn, pages, r}

def SEP.mk_store(
  ts: List<&2, Ex.Wasm.Tab>, m: Mm.Wasm.Mem,
  hp: Word(64n), hlim: Word(64n), g2: Word(64n), g3: U32,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>
) -> Ex.Wasm.Store:
  Ex.Wasm.Store{ts, [m],
    [Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{hlim}, Sx.Wasm.Value.i64{g2}, Sx.Wasm.Value.i32{g3}],
    es, ds, xs, ws, bits}

def SEP.run_output_eq(
  +p: U32, +bytes: Mm.Wasm.Bytes, +a: U32, +n: U32,
  h08: {Ex.Wasm.fits(p, 0, 8) == True{} : Bool},
  hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{a, bytes} : Ex.Wasm.Peek<U32>},
  hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{n, bytes} : Ex.Wasm.Peek<U32>},
  han: {Ex.Wasm.fits(p, a, n) == True{} : Bool}
) -> {Wn.Wasm.run.output(Some{Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}}) ==
      Wn.Wasm.Outcome.result{Ex.Wasm.read.bytes(U32.to_nat(n), bytes, a)} : Wn.Wasm.Outcome}:
  +hp = SEP.u32_w64_round(p)
  %Equal.sym(U32, Ex.Wasm.u32(Ex.Wasm.w64(p)), p, hp) :
    {Wn.Wasm.run.output.at(Ex.Wasm.fits(_, 0, 8), _, bytes) == Wn.Wasm.Outcome.result{Ex.Wasm.read.bytes(U32.to_nat(n), bytes, a)} : Wn.Wasm.Outcome}
  %Equal.sym(Bool, Ex.Wasm.fits(p, 0, 8), True{}, h08) :
    {Wn.Wasm.run.output.at(_, p, bytes) == Wn.Wasm.Outcome.result{Ex.Wasm.read.bytes(U32.to_nat(n), bytes, a)} : Wn.Wasm.Outcome}
  %Equal.sym(Ex.Wasm.Peek<U32>, Ex.Wasm.read32(bytes, 0), Ex.Wasm.Peek{a, bytes}, hr0) :
    {Wn.Wasm.run.output.a(p, _) == Wn.Wasm.Outcome.result{Ex.Wasm.read.bytes(U32.to_nat(n), bytes, a)} : Wn.Wasm.Outcome}
  %Equal.sym(Ex.Wasm.Peek<U32>, Ex.Wasm.read32(bytes, 4), Ex.Wasm.Peek{n, bytes}, hr4) :
    {Wn.Wasm.run.output.n(p, a, _) == Wn.Wasm.Outcome.result{Ex.Wasm.read.bytes(U32.to_nat(n), bytes, a)} : Wn.Wasm.Outcome}
  %Equal.sym(Bool, Ex.Wasm.fits(p, a, n), True{}, han) :
    {Wn.Wasm.run.output.if(_, bytes, a, n) == Wn.Wasm.Outcome.result{Ex.Wasm.read.bytes(U32.to_nat(n), bytes, a)} : Wn.Wasm.Outcome}
  {==}

# Chunked step lemmas for host_run(8) and session_entry
def SEP.host_run_caller(pw: Word(32n), lw: Word(32n)) -> Ex.Wasm.Frame:
  Ex.Wasm.Frame{
    [Sx.Wasm.Instr.drop{}, Sx.Wasm.Instr.global_get{3}],
    Nil{}, 1n, Nil{},
    [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}]
  }

def SEP.se_tail() -> List<&2, Sx.Wasm.Instr>:
  [RP.RP.c64n(0), Sx.Wasm.Instr.return{}, RP.RP.c64n(0)]

def SEP.se_if_instr() -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.if{
    Sx.Wasm.Blocktype.empty{},
    [RP.RP.c32(0), Sx.Wasm.Instr.global_set{3}, RP.RP.c64n(0), Sx.Wasm.Instr.return{}],
    [
      RP.RP.c64n(0), RP.RP.wrap(), Sx.Wasm.Instr.local_get{0}, RP.RP.store32(0),
      RP.RP.c64n(0), RP.RP.wrap(), Sx.Wasm.Instr.local_get{1}, RP.RP.store32(4),
      RP.RP.c32(3), Sx.Wasm.Instr.global_set{3}, RP.RP.c64n(0), Sx.Wasm.Instr.return{}
    ]
  }

def SEP.code_body(c: Dc.Wasm.Code) -> List<&2, Sx.Wasm.Instr>:
  match c:
    case Dc.Wasm.Code{_, body}: body

def SEP.se_entry_frame(pw: Word(32n), lw: Word(32n)) -> Ex.Wasm.Frame:
  Ex.Wasm.Frame{SEP.code_body(RP.RP.code.session_entry()), Nil{}, 1n, Nil{},
    [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]}

def SEP.host_run_pre(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, m: Mm.Wasm.Mem,
  hp: Word(64n), hlim: Word(64n), g2: Word(64n), g3: U32,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  +pw: Word(32n), +lw: Word(32n), +cs: List<&2, Nat>
) -> {Wn.Wasm.call.go(7n+rem, n, SEP.mk_fixed(cn, pages, r),
        [Ex.Wasm.Frame{SEP.code_body(RP.RP.code.host_run(8)), Nil{}, 1n, Nil{},
          [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}]}],
        SEP.mk_store(ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
      Wn.Wasm.call.pushed(Wn.Wasm.grants.call(cs, 2n),
        [SEP.se_entry_frame(pw, lw), SEP.host_run_caller(pw, lw)],
        SEP.mk_store(ts, m, hp, hlim, g2, 0, es, ds, xs, ws, bits),
        List.drop(&2, Nat, cs, 1n),
        fs => st => c => Wn.Wasm.call.go(rem, 7n+n, SEP.mk_fixed(cn, pages, r), fs, st, c)) : Wn.Wasm.Call}:
  {==}

def SEP.se_cond_steps(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, ms: List<&2, Mm.Wasm.Mem>, gs: List<&2, Sx.Wasm.Value>,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>,
  +pw: Word(32n), +lw: Word(32n)
) -> {Wn.Wasm.call.go(2n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{SEP.se_entry_frame(pw, lw), callers},
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) ==
      Wn.Wasm.call.go(rem, 2n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          Con{RP.RP.ext_u(), Con{RP.RP.wrap(), Con{SEP.se_if_instr(), SEP.se_tail()}}},
          Nil{}, 1n,
          [Sx.Wasm.Value.i32{Bool.to_u32(Sd.Word.is_zero(64n, Sd.Word.pad(32n, 32n, lw)))}],
          [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]}, callers},
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) : Wn.Wasm.Call}:
  {==}

def SEP.se_halt_steps(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, m: Mm.Wasm.Mem,
  hp: Word(64n), hlim: Word(64n), g2: Word(64n), g3: U32,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  +pw: Word(32n), +lw: Word(32n), cs: List<&2, Nat>
) -> {Wn.Wasm.call.go(10n+rem, n, SEP.mk_fixed(cn, pages, r),
        [Ex.Wasm.Frame{Con{RP.RP.ext_u(), Con{RP.RP.wrap(), Con{SEP.se_if_instr(), SEP.se_tail()}}}, Nil{}, 1n,
          [Sx.Wasm.Value.i32{1}],
          [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]},
         SEP.host_run_caller(pw, lw)],
        SEP.mk_store(ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
      Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{0}],
        SEP.mk_store(ts, m, hp, hlim, g2, 0, es, ds, xs, ws, bits), cs, 10n+n} : Wn.Wasm.Call}:
  {==}

def SEP.se_do_pre_store0(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, ms: List<&2, Mm.Wasm.Mem>, gs: List<&2, Sx.Wasm.Value>,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>,
  +pw: Word(32n), +lw: Word(32n)
) -> {Wn.Wasm.call.go(6n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{Con{RP.RP.ext_u(), Con{RP.RP.wrap(), Con{SEP.se_if_instr(), SEP.se_tail()}}}, Nil{}, 1n,
          [Sx.Wasm.Value.i32{0}],
          [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]}, callers},
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) ==
      Wn.Wasm.call.go(rem, 6n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          [RP.RP.store32(0),
           RP.RP.c64n(0), RP.RP.wrap(), Sx.Wasm.Instr.local_get{1}, RP.RP.store32(4),
           RP.RP.c32(3), Sx.Wasm.Instr.global_set{3}, RP.RP.c64n(0), Sx.Wasm.Instr.return{}],
          [Ex.Wasm.Label{0n, None{}, SEP.se_tail(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i32{0}],
          [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]}, callers},
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) : Wn.Wasm.Call}:
  {==}

def SEP.se_do_store0(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes,
  hp: Word(64n), hlim: Word(64n), g2: Word(64n), g3: U32,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>,
  +pw: Word(32n), +lw: Word(32n),
  hge: {U32.is_ge(p, 2) == True{} : Bool}
) -> {Wn.Wasm.call.go(4n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          [RP.RP.store32(0),
           RP.RP.c64n(0), RP.RP.wrap(), Sx.Wasm.Instr.local_get{1}, RP.RP.store32(4),
           RP.RP.c32(3), Sx.Wasm.Instr.global_set{3}, RP.RP.c64n(0), Sx.Wasm.Instr.return{}],
          [Ex.Wasm.Label{0n, None{}, SEP.se_tail(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i32{0}],
          [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]}, callers},
        SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
      Wn.Wasm.call.go(rem, 4n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          [RP.RP.store32(4),
           RP.RP.c32(3), Sx.Wasm.Instr.global_set{3}, RP.RP.c64n(0), Sx.Wasm.Instr.return{}],
          [Ex.Wasm.Label{0n, None{}, SEP.se_tail(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}, Sx.Wasm.Value.i32{0}],
          [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]}, callers},
        SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{},
          Mm.Wasm.Bytes.write(4n, False{}, Word.zero(64n), bytes, pw)}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) : Wn.Wasm.Call}:
  +hf = SEP.mem_fits_0_4(p, hge)
  +hl = SEP.low_pad(32n, 32n, pw)
  +fr_after : Ex.Wasm.Frame = Ex.Wasm.Frame{
    [RP.RP.c64n(0), RP.RP.wrap(), Sx.Wasm.Instr.local_get{1}, RP.RP.store32(4),
     RP.RP.c32(3), Sx.Wasm.Instr.global_set{3}, RP.RP.c64n(0), Sx.Wasm.Instr.return{}],
    [Ex.Wasm.Label{0n, None{}, SEP.se_tail(), 0n, Nil{}}], 1n, Nil{},
    [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]}
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(Ex.Wasm.w64(p), Word.zero(80n), Rt.Rt.u64(4, 0)), True{}, hf) :
    {Wn.Wasm.call.stepped(
      Ex.Wasm.step.plain(Ex.Wasm.stored(Mm.Wasm.Mem.store.if(_, 4n, False{}, Ex.Wasm.w64(p), None{}, bytes, Word.zero(64n), Sd.Word.low(32n, 32n, Sd.Word.pad(32n, 32n, pw))), 0, Nil{},
        SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits)),
        [RP.RP.c64n(0), RP.RP.wrap(), Sx.Wasm.Instr.local_get{1}, RP.RP.store32(4), RP.RP.c32(3), Sx.Wasm.Instr.global_set{3}, RP.RP.c64n(0), Sx.Wasm.Instr.return{}],
        [Ex.Wasm.Label{0n, None{}, SEP.se_tail(), 0n, Nil{}}], 1n,
        [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]),
      callers, cs, 1n+n,
      fs => st => c => Wn.Wasm.call.go(3n+rem, 1n+n, SEP.mk_fixed(cn, pages, r), fs, st, c)) ==
     Wn.Wasm.call.go(rem, 4n+n, SEP.mk_fixed(cn, pages, r),
       Con{Ex.Wasm.Frame{
         [RP.RP.store32(4), RP.RP.c32(3), Sx.Wasm.Instr.global_set{3}, RP.RP.c64n(0), Sx.Wasm.Instr.return{}],
         [Ex.Wasm.Label{0n, None{}, SEP.se_tail(), 0n, Nil{}}], 1n,
         [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}, Sx.Wasm.Value.i32{0}],
         [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]}, callers},
       SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{},
         Mm.Wasm.Bytes.write(4n, False{}, Word.zero(64n), bytes, pw)}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) : Wn.Wasm.Call}
  %Equal.sym(Word(32n), Sd.Word.low(32n, 32n, Sd.Word.pad(32n, 32n, pw)), pw, hl) :
    {Wn.Wasm.call.go(3n+rem, 1n+n, SEP.mk_fixed(cn, pages, r), Con{fr_after, callers},
      SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, Mm.Wasm.Bytes.write(4n, False{}, Word.zero(64n), bytes, _)}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
     Wn.Wasm.call.go(rem, 4n+n, SEP.mk_fixed(cn, pages, r),
       Con{Ex.Wasm.Frame{
         [RP.RP.store32(4), RP.RP.c32(3), Sx.Wasm.Instr.global_set{3}, RP.RP.c64n(0), Sx.Wasm.Instr.return{}],
         [Ex.Wasm.Label{0n, None{}, SEP.se_tail(), 0n, Nil{}}], 1n,
         [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}, Sx.Wasm.Value.i32{0}],
         [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]}, callers},
       SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{},
         Mm.Wasm.Bytes.write(4n, False{}, Word.zero(64n), bytes, pw)}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) : Wn.Wasm.Call}
  {==}

def SEP.se_do_store4(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes1: Mm.Wasm.Bytes,
  hp: Word(64n), hlim: Word(64n), g2: Word(64n), g3: U32,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  cs: List<&2, Nat>,
  +pw: Word(32n), +lw: Word(32n),
  hge: {U32.is_ge(p, 2) == True{} : Bool}
) -> {Wn.Wasm.call.go(8n+rem, n, SEP.mk_fixed(cn, pages, r),
        [Ex.Wasm.Frame{
          [RP.RP.store32(4),
           RP.RP.c32(3), Sx.Wasm.Instr.global_set{3}, RP.RP.c64n(0), Sx.Wasm.Instr.return{}],
          [Ex.Wasm.Label{0n, None{}, SEP.se_tail(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}, Sx.Wasm.Value.i32{0}],
          [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]},
         SEP.host_run_caller(pw, lw)],
        SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes1}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
      Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{3}],
        SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{},
          Mm.Wasm.Bytes.write(4n, False{}, Rt.Rt.u64(4, 0), bytes1, lw)}, hp, hlim, g2, 3, es, ds, xs, ws, bits),
        cs, 8n+n} : Wn.Wasm.Call}:
  +hf = SEP.mem_fits_4_4(p, hge)
  +hl = SEP.low_pad(32n, 32n, lw)
  +fr_after : Ex.Wasm.Frame = Ex.Wasm.Frame{
    [RP.RP.c32(3), Sx.Wasm.Instr.global_set{3}, RP.RP.c64n(0), Sx.Wasm.Instr.return{}],
    [Ex.Wasm.Label{0n, None{}, SEP.se_tail(), 0n, Nil{}}], 1n, Nil{},
    [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]}
  %Equal.sym(Bool, Mm.Wasm.Mem.fits(Ex.Wasm.w64(p), Mm.Wasm.Mem.wide(Rt.Rt.u64(4, 0)), Rt.Rt.u64(4, 0)), True{}, hf) :
    {Wn.Wasm.call.stepped(
      Ex.Wasm.step.plain(Ex.Wasm.stored(Mm.Wasm.Mem.store.if(_, 4n, False{}, Ex.Wasm.w64(p), None{}, bytes1, Rt.Rt.u64(4, 0), Sd.Word.low(32n, 32n, Sd.Word.pad(32n, 32n, lw))), 0, Nil{},
        SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes1}, hp, hlim, g2, g3, es, ds, xs, ws, bits)),
        [RP.RP.c32(3), Sx.Wasm.Instr.global_set{3}, RP.RP.c64n(0), Sx.Wasm.Instr.return{}],
        [Ex.Wasm.Label{0n, None{}, SEP.se_tail(), 0n, Nil{}}], 1n,
        [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]),
      [SEP.host_run_caller(pw, lw)], cs, 1n+n,
      fs => st => c => Wn.Wasm.call.go(7n+rem, 1n+n, SEP.mk_fixed(cn, pages, r), fs, st, c)) ==
     Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{3}],
       SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{},
         Mm.Wasm.Bytes.write(4n, False{}, Rt.Rt.u64(4, 0), bytes1, lw)}, hp, hlim, g2, 3, es, ds, xs, ws, bits),
       cs, 8n+n} : Wn.Wasm.Call}
  %Equal.sym(Word(32n), Sd.Word.low(32n, 32n, Sd.Word.pad(32n, 32n, lw)), lw, hl) :
    {Wn.Wasm.call.go(7n+rem, 1n+n, SEP.mk_fixed(cn, pages, r), [fr_after, SEP.host_run_caller(pw, lw)],
      SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, Mm.Wasm.Bytes.write(4n, False{}, Rt.Rt.u64(4, 0), bytes1, _)}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
     Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{3}],
       SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{},
         Mm.Wasm.Bytes.write(4n, False{}, Rt.Rt.u64(4, 0), bytes1, lw)}, hp, hlim, g2, 3, es, ds, xs, ws, bits),
       cs, 8n+n} : Wn.Wasm.Call}
  {==}

# Combined fixed-fuel invoke theorems for run(ptr, len)
def SEP.call_run_halt_go(
  +rem: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +m: Mm.Wasm.Mem,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +pw: Word(32n), +lw: Word(32n), +cs: List<&2, Nat>,
  hcs1: {Wn.Wasm.grants.call(cs, 1n) == True{} : Bool},
  hcs2: {Wn.Wasm.grants.call(List.drop(&2, Nat, cs, 1n), 2n) == True{} : Bool},
  hz: {U32.is_zero(U32{lw}) == True{} : Bool}
) -> {Wn.Wasm.call(19n+rem, SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)),
        [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}],
        SEP.mk_store(ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
      Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{0}],
        SEP.mk_store(ts, m, hp, hlim, g2, 0, es, ds, xs, ws, bits),
        List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n), 19n} : Wn.Wasm.Call}:
  +fx = SEP.mk_fixed(cn, pages, r)
  +s0 = SEP.mk_store(ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits)
  +s1 = SEP.mk_store(ts, m, hp, hlim, g2, 0, es, ds, xs, ws, bits)
  +cs1 = List.drop(&2, Nat, cs, 1n)
  +cs2 = List.drop(&2, Nat, cs1, 1n)
  %Equal.sym(Bool, Wn.Wasm.grants.call(cs, 1n), True{}, hcs1) :
    {Wn.Wasm.call.pushed(_, [Ex.Wasm.Frame{SEP.code_body(RP.RP.code.host_run(8)), Nil{}, 1n, Nil{}, [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}]}], s0, cs1, fs => st => c => Wn.Wasm.call.go(19n+rem, 0n, fx, fs, st, c)) ==
     Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{0}], s1, cs2, 19n} : Wn.Wasm.Call}
  +e1 = SEP.host_run_pre(12n+rem, 0n, cn, pages, r, ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits, pw, lw, cs1)
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.go(19n+rem, 0n, fx, [Ex.Wasm.Frame{SEP.code_body(RP.RP.code.host_run(8)), Nil{}, 1n, Nil{}, [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}]}], s0, cs1),
    Wn.Wasm.call.pushed(Wn.Wasm.grants.call(cs1, 2n), [SEP.se_entry_frame(pw, lw), SEP.host_run_caller(pw, lw)], s1, cs2, fs => st => c => Wn.Wasm.call.go(12n+rem, 7n, fx, fs, st, c)), e1) :
    {_ == Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{0}], s1, cs2, 19n} : Wn.Wasm.Call}
  %Equal.sym(Bool, Wn.Wasm.grants.call(cs1, 2n), True{}, hcs2) :
    {Wn.Wasm.call.pushed(_, [SEP.se_entry_frame(pw, lw), SEP.host_run_caller(pw, lw)], s1, cs2, fs => st => c => Wn.Wasm.call.go(12n+rem, 7n, fx, fs, st, c)) ==
     Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{0}], s1, cs2, 19n} : Wn.Wasm.Call}
  +gs1 : List<&2, Sx.Wasm.Value> = [Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{hlim}, Sx.Wasm.Value.i64{g2}, Sx.Wasm.Value.i32{0}]
  +e2 = SEP.se_cond_steps(10n+rem, 7n, cn, pages, r, ts, [m], gs1, es, ds, xs, ws, bits, [SEP.host_run_caller(pw, lw)], cs2, pw, lw)
  +hzw : {Sd.Word.is_zero(64n, Sd.Word.pad(32n, 32n, lw)) == True{} : Bool} =
    Equal.trans(Bool, Sd.Word.is_zero(64n, Sd.Word.pad(32n, 32n, lw)), Sd.Word.is_zero(32n, lw), True{},
      SEP.word_is_zero_pad(32n, 32n, lw), hz)
  Equal.trans(Wn.Wasm.Call,
    Wn.Wasm.call.go(12n+rem, 7n, fx, [SEP.se_entry_frame(pw, lw), SEP.host_run_caller(pw, lw)], s1, cs2),
    Wn.Wasm.call.go(10n+rem, 9n, fx,
      [Ex.Wasm.Frame{Con{RP.RP.ext_u(), Con{RP.RP.wrap(), Con{SEP.se_if_instr(), SEP.se_tail()}}}, Nil{}, 1n,
        [Sx.Wasm.Value.i32{Bool.to_u32(Sd.Word.is_zero(64n, Sd.Word.pad(32n, 32n, lw)))}],
        [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]},
       SEP.host_run_caller(pw, lw)], s1, cs2),
    Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{0}], s1, cs2, 19n},
    e2,
    (%Equal.sym(Bool, Sd.Word.is_zero(64n, Sd.Word.pad(32n, 32n, lw)), True{}, hzw) :
       {Wn.Wasm.call.go(10n+rem, 9n, fx,
         [Ex.Wasm.Frame{Con{RP.RP.ext_u(), Con{RP.RP.wrap(), Con{SEP.se_if_instr(), SEP.se_tail()}}}, Nil{}, 1n,
           [Sx.Wasm.Value.i32{Bool.to_u32(_)}],
           [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]},
          SEP.host_run_caller(pw, lw)], s1, cs2) ==
        Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{0}], s1, cs2, 19n} : Wn.Wasm.Call}
     SEP.se_halt_steps(rem, 9n, cn, pages, r, ts, m, hp, hlim, g2, 0, es, ds, xs, ws, bits, pw, lw, cs2)))

def SEP.call_run_do_go(
  +rem: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +pw: Word(32n), +lw: Word(32n), +cs: List<&2, Nat>,
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  hcs1: {Wn.Wasm.grants.call(cs, 1n) == True{} : Bool},
  hcs2: {Wn.Wasm.grants.call(List.drop(&2, Nat, cs, 1n), 2n) == True{} : Bool},
  hnz: {U32.is_zero(U32{lw}) == False{} : Bool}
) -> {Wn.Wasm.call(27n+rem, SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)),
        [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}],
        SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
      Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{3}],
        SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, SEP.store_hdr(bytes, pw, lw)}, hp, hlim, g2, 3, es, ds, xs, ws, bits),
        List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n), 27n} : Wn.Wasm.Call}:
  +fx = SEP.mk_fixed(cn, pages, r)
  +m0 : Mm.Wasm.Mem = Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}
  +bytes1 = Mm.Wasm.Bytes.write(4n, False{}, Word.zero(64n), bytes, pw)
  +s0 = SEP.mk_store(ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits)
  +s1 = SEP.mk_store(ts, m0, hp, hlim, g2, 0, es, ds, xs, ws, bits)
  +s2 = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes1}, hp, hlim, g2, 0, es, ds, xs, ws, bits)
  +s3 = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, SEP.store_hdr(bytes, pw, lw)}, hp, hlim, g2, 3, es, ds, xs, ws, bits)
  +cs1 = List.drop(&2, Nat, cs, 1n)
  +cs2 = List.drop(&2, Nat, cs1, 1n)
  %Equal.sym(Bool, Wn.Wasm.grants.call(cs, 1n), True{}, hcs1) :
    {Wn.Wasm.call.pushed(_, [Ex.Wasm.Frame{SEP.code_body(RP.RP.code.host_run(8)), Nil{}, 1n, Nil{}, [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}]}], s0, cs1, fs => st => c => Wn.Wasm.call.go(27n+rem, 0n, fx, fs, st, c)) ==
     Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{3}], s3, cs2, 27n} : Wn.Wasm.Call}
  +e1 = SEP.host_run_pre(20n+rem, 0n, cn, pages, r, ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits, pw, lw, cs1)
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.go(27n+rem, 0n, fx, [Ex.Wasm.Frame{SEP.code_body(RP.RP.code.host_run(8)), Nil{}, 1n, Nil{}, [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}]}], s0, cs1),
    Wn.Wasm.call.pushed(Wn.Wasm.grants.call(cs1, 2n), [SEP.se_entry_frame(pw, lw), SEP.host_run_caller(pw, lw)], s1, cs2, fs => st => c => Wn.Wasm.call.go(20n+rem, 7n, fx, fs, st, c)), e1) :
    {_ == Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{3}], s3, cs2, 27n} : Wn.Wasm.Call}
  %Equal.sym(Bool, Wn.Wasm.grants.call(cs1, 2n), True{}, hcs2) :
    {Wn.Wasm.call.pushed(_, [SEP.se_entry_frame(pw, lw), SEP.host_run_caller(pw, lw)], s1, cs2, fs => st => c => Wn.Wasm.call.go(20n+rem, 7n, fx, fs, st, c)) ==
     Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{3}], s3, cs2, 27n} : Wn.Wasm.Call}
  +hzw : {Sd.Word.is_zero(64n, Sd.Word.pad(32n, 32n, lw)) == False{} : Bool} =
    Equal.trans(Bool, Sd.Word.is_zero(64n, Sd.Word.pad(32n, 32n, lw)), Sd.Word.is_zero(32n, lw), False{},
      SEP.word_is_zero_pad(32n, 32n, lw), hnz)
  +gs1 : List<&2, Sx.Wasm.Value> = [Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{hlim}, Sx.Wasm.Value.i64{g2}, Sx.Wasm.Value.i32{0}]
  +e2 = SEP.se_cond_steps(18n+rem, 7n, cn, pages, r, ts, [m0], gs1, es, ds, xs, ws, bits, [SEP.host_run_caller(pw, lw)], cs2, pw, lw)
  +e3 = SEP.se_do_pre_store0(12n+rem, 9n, cn, pages, r, ts, [m0], gs1, es, ds, xs, ws, bits, [SEP.host_run_caller(pw, lw)], cs2, pw, lw)
  +e4 = SEP.se_do_store0(8n+rem, 15n, cn, pages, r, ts, p, bytes, hp, hlim, g2, 0, es, ds, xs, ws, bits, [SEP.host_run_caller(pw, lw)], cs2, pw, lw, hge)
  +e5 = SEP.se_do_store4(rem, 19n, cn, pages, r, ts, p, bytes1, hp, hlim, g2, 0, es, ds, xs, ws, bits, cs2, pw, lw, hge)
  Equal.trans(Wn.Wasm.Call,
    Wn.Wasm.call.go(20n+rem, 7n, fx, [SEP.se_entry_frame(pw, lw), SEP.host_run_caller(pw, lw)], s1, cs2),
    Wn.Wasm.call.go(18n+rem, 9n, fx,
      [Ex.Wasm.Frame{Con{RP.RP.ext_u(), Con{RP.RP.wrap(), Con{SEP.se_if_instr(), SEP.se_tail()}}}, Nil{}, 1n,
        [Sx.Wasm.Value.i32{Bool.to_u32(Sd.Word.is_zero(64n, Sd.Word.pad(32n, 32n, lw)))}],
        [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]},
       SEP.host_run_caller(pw, lw)], s1, cs2),
    Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{3}], s3, cs2, 27n},
    e2,
    (%Equal.sym(Bool, Sd.Word.is_zero(64n, Sd.Word.pad(32n, 32n, lw)), False{}, hzw) :
       {Wn.Wasm.call.go(18n+rem, 9n, fx,
         [Ex.Wasm.Frame{Con{RP.RP.ext_u(), Con{RP.RP.wrap(), Con{SEP.se_if_instr(), SEP.se_tail()}}}, Nil{}, 1n,
           [Sx.Wasm.Value.i32{Bool.to_u32(_)}],
           [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]},
          SEP.host_run_caller(pw, lw)], s1, cs2) ==
        Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{3}], s3, cs2, 27n} : Wn.Wasm.Call}
     Equal.trans(Wn.Wasm.Call,
       Wn.Wasm.call.go(18n+rem, 9n, fx,
         [Ex.Wasm.Frame{Con{RP.RP.ext_u(), Con{RP.RP.wrap(), Con{SEP.se_if_instr(), SEP.se_tail()}}}, Nil{}, 1n, [Sx.Wasm.Value.i32{0}],
           [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]},
          SEP.host_run_caller(pw, lw)], s1, cs2),
       Wn.Wasm.call.go(12n+rem, 15n, fx,
         [Ex.Wasm.Frame{
           [RP.RP.store32(0), RP.RP.c64n(0), RP.RP.wrap(), Sx.Wasm.Instr.local_get{1}, RP.RP.store32(4),
            RP.RP.c32(3), Sx.Wasm.Instr.global_set{3}, RP.RP.c64n(0), Sx.Wasm.Instr.return{}],
           [Ex.Wasm.Label{0n, None{}, SEP.se_tail(), 0n, Nil{}}], 1n,
           [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i32{0}],
           [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]},
          SEP.host_run_caller(pw, lw)], s1, cs2),
       Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{3}], s3, cs2, 27n},
       e3,
       Equal.trans(Wn.Wasm.Call,
         Wn.Wasm.call.go(12n+rem, 15n, fx,
           [Ex.Wasm.Frame{
             [RP.RP.store32(0), RP.RP.c64n(0), RP.RP.wrap(), Sx.Wasm.Instr.local_get{1}, RP.RP.store32(4),
              RP.RP.c32(3), Sx.Wasm.Instr.global_set{3}, RP.RP.c64n(0), Sx.Wasm.Instr.return{}],
             [Ex.Wasm.Label{0n, None{}, SEP.se_tail(), 0n, Nil{}}], 1n,
             [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i32{0}],
             [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]},
            SEP.host_run_caller(pw, lw)], s1, cs2),
         Wn.Wasm.call.go(8n+rem, 19n, fx,
           [Ex.Wasm.Frame{
             [RP.RP.store32(4), RP.RP.c32(3), Sx.Wasm.Instr.global_set{3}, RP.RP.c64n(0), Sx.Wasm.Instr.return{}],
             [Ex.Wasm.Label{0n, None{}, SEP.se_tail(), 0n, Nil{}}], 1n,
             [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}, Sx.Wasm.Value.i32{0}],
             [Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, pw)}, Sx.Wasm.Value.i64{Sd.Word.pad(32n, 32n, lw)}]},
            SEP.host_run_caller(pw, lw)], s2, cs2),
         Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{3}], s3, cs2, 27n},
         e4, e5))))

# Out-of-stack paths for run(ptr, len)
def SEP.call_run_oos1(
  f: Nat, fx: Ex.Wasm.Fixed, pw: Word(32n), lw: Word(32n), s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  hcs1: {Wn.Wasm.grants.call(cs, 1n) == False{} : Bool}
) -> {Wn.Wasm.call(f, fx, 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)),
        [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}], s, cs) ==
      Wn.Wasm.Call.out_of_stack{s, List.drop(&2, Nat, cs, 1n)} : Wn.Wasm.Call}:
  %Equal.sym(Bool, Wn.Wasm.grants.call(cs, 1n), False{}, hcs1) :
    {Wn.Wasm.call.pushed(_, [Ex.Wasm.Frame{SEP.code_body(RP.RP.code.host_run(8)), Nil{}, 1n, Nil{}, [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}]}], s, List.drop(&2, Nat, cs, 1n), fs => st => c => Wn.Wasm.call.go(f, 0n, fx, fs, st, c)) ==
     Wn.Wasm.Call.out_of_stack{s, List.drop(&2, Nat, cs, 1n)} : Wn.Wasm.Call}
  {==}

def SEP.call_run_oos2(
  +rem: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +m: Mm.Wasm.Mem,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +pw: Word(32n), +lw: Word(32n), +cs: List<&2, Nat>,
  hcs1: {Wn.Wasm.grants.call(cs, 1n) == True{} : Bool},
  hcs2: {Wn.Wasm.grants.call(List.drop(&2, Nat, cs, 1n), 2n) == False{} : Bool}
) -> {Wn.Wasm.call(7n+rem, SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)),
        [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}],
        SEP.mk_store(ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
      Wn.Wasm.Call.out_of_stack{
        SEP.mk_store(ts, m, hp, hlim, g2, 0, es, ds, xs, ws, bits),
        List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n)} : Wn.Wasm.Call}:
  +fx = SEP.mk_fixed(cn, pages, r)
  +s0 = SEP.mk_store(ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits)
  +s1 = SEP.mk_store(ts, m, hp, hlim, g2, 0, es, ds, xs, ws, bits)
  +cs1 = List.drop(&2, Nat, cs, 1n)
  +cs2 = List.drop(&2, Nat, cs1, 1n)
  %Equal.sym(Bool, Wn.Wasm.grants.call(cs, 1n), True{}, hcs1) :
    {Wn.Wasm.call.pushed(_, [Ex.Wasm.Frame{SEP.code_body(RP.RP.code.host_run(8)), Nil{}, 1n, Nil{}, [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}]}], s0, cs1, fs => st => c => Wn.Wasm.call.go(7n+rem, 0n, fx, fs, st, c)) ==
     Wn.Wasm.Call.out_of_stack{s1, cs2} : Wn.Wasm.Call}
  +e1 = SEP.host_run_pre(rem, 0n, cn, pages, r, ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits, pw, lw, cs1)
  %Equal.sym(Wn.Wasm.Call,
    Wn.Wasm.call.go(7n+rem, 0n, fx, [Ex.Wasm.Frame{SEP.code_body(RP.RP.code.host_run(8)), Nil{}, 1n, Nil{}, [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}]}], s0, cs1),
    Wn.Wasm.call.pushed(Wn.Wasm.grants.call(cs1, 2n), [SEP.se_entry_frame(pw, lw), SEP.host_run_caller(pw, lw)], s1, cs2, fs => st => c => Wn.Wasm.call.go(rem, 7n, fx, fs, st, c)), e1) :
    {_ == Wn.Wasm.Call.out_of_stack{s1, cs2} : Wn.Wasm.Call}
  %Equal.sym(Bool, Wn.Wasm.grants.call(cs1, 2n), False{}, hcs2) :
    {Wn.Wasm.call.pushed(_, [SEP.se_entry_frame(pw, lw), SEP.host_run_caller(pw, lw)], s1, cs2, fs => st => c => Wn.Wasm.call.go(rem, 7n, fx, fs, st, c)) ==
     Wn.Wasm.Call.out_of_stack{s1, cs2} : Wn.Wasm.Call}
  {==}

# Goal 2 Deliverable Types & Theorems: SEP.session_entry_turn_do & SEP.session_entry_turn_halt
type SEP.DoTurnResult<f: Nat, inst: Wn.Wasm.Instance, ptr: U32, len: U32, inst_out: Wn.Wasm.Instance, bytes: Mm.Wasm.Bytes, bytes_out: Mm.Wasm.Bytes> is Type:
  SEP.DoTurnResult.mk{
    invoked: {Wn.Wasm.invoke(f, inst, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{ptr}, Sx.Wasm.Value.i32{len}]) ==
              Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{3}], inst_out, 27n} : Wn.Wasm.Invoked},
    hdr_ptr: {Ex.Wasm.read32(bytes_out, 0) == Ex.Wasm.Peek{ptr, bytes_out} : Ex.Wasm.Peek<U32>},
    hdr_len: {Ex.Wasm.read32(bytes_out, 4) == Ex.Wasm.Peek{len, bytes_out} : Ex.Wasm.Peek<U32>},
    mem_preserved: @+a: U32 -> {Nat.is_le(8n, U32.to_nat(a)) == True{} : Bool} ->
      {SEP.get_u32(bytes_out, a) == SEP.get_u32(bytes, a) : Word(8n)},
    turn_effect: {Wn.Wasm.turn.ran(Wn.Wasm.invoke(f, inst, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{ptr}, Sx.Wasm.Value.i32{len}]), f) ==
                  Wn.Wasm.Turn.effect{Ex.Wasm.read.bytes(U32.to_nat(len), bytes, ptr), inst_out, Nat.sub(f, 27n)} : Wn.Wasm.Turn}
  }

type SEP.HaltTurnResult<f: Nat, inst: Wn.Wasm.Instance, ptr: U32, inst_out: Wn.Wasm.Instance, bytes: Mm.Wasm.Bytes, prev_ptr: U32, prev_len: U32> is Data:
  SEP.HaltTurnResult.mk{
    invoked: {Wn.Wasm.invoke(f, inst, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{ptr}, Sx.Wasm.Value.i32{0}]) ==
              Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{0}], inst_out, 19n} : Wn.Wasm.Invoked},
    turn_halt: {Wn.Wasm.turn.ran(Wn.Wasm.invoke(f, inst, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{ptr}, Sx.Wasm.Value.i32{0}]), f) ==
                Wn.Wasm.Turn.halt{Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr)} : Wn.Wasm.Turn}
  }

def SEP.session_entry_turn_do(
  +f: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +pw: Word(32n), +lw: Word(32n), +cs: List<&2, Nat>,
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hple: {U32.is_le(p, 65536) == True{} : Bool},
  +hp8: {Nat.is_le(8n, Word.to_nat(32n, pw)) == True{} : Bool},
  +hcov: {Nat.is_le(Nat.add(Word.to_nat(32n, pw), Word.to_nat(32n, lw)), SEP.w.dn(16n, U32.to_nat(p))) == True{} : Bool},
  +hf: {Nat.is_le(27n, f) == True{} : Bool},
  +hcs1: {Wn.Wasm.grants.call(cs, 1n) == True{} : Bool},
  +hcs2: {Wn.Wasm.grants.call(List.drop(&2, Nat, cs, 1n), 2n) == True{} : Bool},
  +hnz: {U32.is_zero(U32{lw}) == False{} : Bool}
) -> SEP.DoTurnResult<
  f,
  Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r),
    SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs},
  U32{pw}, U32{lw},
  Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r),
    SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, SEP.store_hdr(bytes, pw, lw)}, hp, hlim, g2, 3, es, ds, xs, ws, bits),
    List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n)},
  bytes, SEP.store_hdr(bytes, pw, lw)>:
  +fx = SEP.mk_fixed(cn, pages, r)
  +s0 = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits)
  +bytes_out = SEP.store_hdr(bytes, pw, lw)
  +s_out = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes_out}, hp, hlim, g2, 3, es, ds, xs, ws, bits)
  +cs2 = List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n)
  +inst : Wn.Wasm.Instance = Wn.Wasm.Instance{fx, s0, cs}
  +inst_out : Wn.Wasm.Instance = Wn.Wasm.Instance{fx, s_out, cs2}
  +hcall27 = SEP.call_run_do_go(0n, cn, pages, r, ts, p, bytes, hp, hlim, g2, g3, es, ds, xs, ws, bits, pw, lw, cs, hge, hcs1, hcs2, hnz)
  +hcall = SEP.call_enough_fuel(f, 27n, fx, 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)),
    [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}], s0, cs,
    Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{3}], s_out, cs2, 27n}, hcall27, {==}, hf)
  +hinv : {Wn.Wasm.invoke(f, inst, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}]) ==
           Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{3}], inst_out, 27n} : Wn.Wasm.Invoked} =
    Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx),
      Wn.Wasm.call(f, fx, 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}], s0, cs),
      Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{3}], s_out, cs2, 27n}, hcall)
  +hr0 = SEP.read32_store_hdr_0(bytes, pw, lw)
  +hr4 = SEP.read32_store_hdr_4(bytes, pw, lw)
  +hout = SEP.run_output_eq(p, bytes_out, U32{pw}, U32{lw},
    SEP.ex_fits_0_8(p, hge), hr0, hr4, SEP.ex_fits_of_le(p, U32{pw}, U32{lw}, hple, hcov))
  +hbytes : {Ex.Wasm.read.bytes(Word.to_nat(32n, lw), bytes_out, U32{pw}) ==
             Ex.Wasm.read.bytes(Word.to_nat(32n, lw), bytes, U32{pw}) : List<&2, Word(8n)>} =
    SEP.with_two32({Ex.Wasm.read.bytes(Word.to_nat(32n, lw), bytes_out, U32{pw}) == Ex.Wasm.read.bytes(Word.to_nat(32n, lw), bytes, U32{pw}) : List<&2, Word(8n)>},
      +T => h1 => h2 =>
        SEP.read_bytes_store_hdr(Word.to_nat(32n, lw), bytes, pw, lw, U32{pw}, T, h1, hp8,
          SEP.le_trans(Nat.add(Word.to_nat(32n, pw), Word.to_nat(32n, lw)), SEP.w.dn(16n, U32.to_nat(p)), T,
            hcov,
            (%h2 : {Nat.is_le(SEP.w.dn(16n, U32.to_nat(p)), _) == True{} : Bool}
             SEP.dn_le(16n, U32.to_nat(p), U32.to_nat(65536),
               Equal.trans(Bool, Nat.is_le(U32.to_nat(p), U32.to_nat(65536)), U32.is_le(p, 65536), True{},
                 Equal.sym(Bool, U32.is_le(p, 65536), Nat.is_le(U32.to_nat(p), U32.to_nat(65536)), SEP.w.u32.le(p, 65536)), hple))))))
  +hturn : {Wn.Wasm.turn.ran(Wn.Wasm.invoke(f, inst, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}]), f) ==
            Wn.Wasm.Turn.effect{Ex.Wasm.read.bytes(Word.to_nat(32n, lw), bytes, U32{pw}), inst_out, Nat.sub(f, 27n)} : Wn.Wasm.Turn} =
    (%Equal.sym(Wn.Wasm.Invoked, Wn.Wasm.invoke(f, inst, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}]),
       Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{3}], inst_out, 27n}, hinv) :
       {Wn.Wasm.turn.ran(_, f) == Wn.Wasm.Turn.effect{Ex.Wasm.read.bytes(Word.to_nat(32n, lw), bytes, U32{pw}), inst_out, Nat.sub(f, 27n)} : Wn.Wasm.Turn}
     %Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.run.output(Some{Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes_out}}),
       Wn.Wasm.Outcome.result{Ex.Wasm.read.bytes(Word.to_nat(32n, lw), bytes_out, U32{pw})}, hout) :
       {Wn.Wasm.turn.out_effect(_, inst_out, Nat.sub(f, 27n)) == Wn.Wasm.Turn.effect{Ex.Wasm.read.bytes(Word.to_nat(32n, lw), bytes, U32{pw}), inst_out, Nat.sub(f, 27n)} : Wn.Wasm.Turn}
     Equal.cong(List<&2, Word(8n)>, Wn.Wasm.Turn, bs => Wn.Wasm.Turn.effect{bs, inst_out, Nat.sub(f, 27n)},
       Ex.Wasm.read.bytes(Word.to_nat(32n, lw), bytes_out, U32{pw}),
       Ex.Wasm.read.bytes(Word.to_nat(32n, lw), bytes, U32{pw}), hbytes))
  SEP.DoTurnResult.mk{hinv, hr0, hr4, +a => ha => SEP.get_store_hdr_ge8(bytes, pw, lw, a, ha), hturn}

def SEP.session_entry_turn_halt(
  +f: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +pw: Word(32n), +prev_ptr: U32, +prev_len: U32, +cs: List<&2, Nat>,
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hple: {U32.is_le(p, 65536) == True{} : Bool},
  +hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
  +hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
  +hcov: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), SEP.w.dn(16n, U32.to_nat(p))) == True{} : Bool},
  +hf: {Nat.is_le(19n, f) == True{} : Bool},
  +hcs1: {Wn.Wasm.grants.call(cs, 1n) == True{} : Bool},
  +hcs2: {Wn.Wasm.grants.call(List.drop(&2, Nat, cs, 1n), 2n) == True{} : Bool}
) -> SEP.HaltTurnResult<
  f,
  Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r),
    SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs},
  U32{pw},
  Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r),
    SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, 0, es, ds, xs, ws, bits),
    List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n)},
  bytes, prev_ptr, prev_len>:
  +fx = SEP.mk_fixed(cn, pages, r)
  +m0 : Mm.Wasm.Mem = Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}
  +s0 = SEP.mk_store(ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits)
  +s_out = SEP.mk_store(ts, m0, hp, hlim, g2, 0, es, ds, xs, ws, bits)
  +cs2 = List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n)
  +inst : Wn.Wasm.Instance = Wn.Wasm.Instance{fx, s0, cs}
  +inst_out : Wn.Wasm.Instance = Wn.Wasm.Instance{fx, s_out, cs2}
  +hcall19 = SEP.call_run_halt_go(0n, cn, pages, r, ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits, pw, Word.zero(32n), cs, hcs1, hcs2, {==})
  +hcall = SEP.call_enough_fuel(f, 19n, fx, 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)),
    [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}], s0, cs,
    Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{0}], s_out, cs2, 19n}, hcall19, {==}, hf)
  +hinv : {Wn.Wasm.invoke(f, inst, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}]) ==
           Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{0}], inst_out, 19n} : Wn.Wasm.Invoked} =
    Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx),
      Wn.Wasm.call(f, fx, 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}], s0, cs),
      Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{0}], s_out, cs2, 19n}, hcall)
  +hout = SEP.run_output_eq(p, bytes, prev_ptr, prev_len,
    SEP.ex_fits_0_8(p, hge), hr0, hr4, SEP.ex_fits_of_le(p, prev_ptr, prev_len, hple, hcov))
  +hturn : {Wn.Wasm.turn.ran(Wn.Wasm.invoke(f, inst, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}]), f) ==
            Wn.Wasm.Turn.halt{Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr)} : Wn.Wasm.Turn} =
    (%Equal.sym(Wn.Wasm.Invoked, Wn.Wasm.invoke(f, inst, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}]),
       Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{0}], inst_out, 19n}, hinv) :
       {Wn.Wasm.turn.ran(_, f) == Wn.Wasm.Turn.halt{Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr)} : Wn.Wasm.Turn}
     %Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.run.output(Some{m0}),
       Wn.Wasm.Outcome.result{Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr)}, hout) :
       {Wn.Wasm.turn.out_halt(_) == Wn.Wasm.Turn.halt{Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr)} : Wn.Wasm.Turn}
     {==})
  SEP.HaltTurnResult.mk{hinv, hturn}


# ==============================================================================
# Section 4: Multi-Turn State Invariant & Bump Allocator (`host_alloc` + `rt_alloc`)
# ==============================================================================

# 4a. State Invariant & Bump Allocator Arithmetic
# -----------------------------------------------

type SEP.StateInv<s: Ex.Wasm.Store, prev: List<&2, Word(8n)>> is Data:
  SEP.StateInv.mk{
    +ts: List<&2, Ex.Wasm.Tab>,
    +p: U32,
    +bytes: Mm.Wasm.Bytes,
    +hp: Word(64n),
    +hlim: Word(64n),
    +g2: Word(64n),
    +g3: U32,
    +es: List<&2, List<&2, Sx.Wasm.Value>>,
    +ds: List<&2, List<&2, Word(8n)>>,
    +xs: List<&2, Ex.Wasm.Exn>,
    +ws: List<&2, Bool>,
    +bits: List<&2, Bool>,
    +prev_ptr: U32,
    +prev_len: U32,
    hs: {s == SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits) : Ex.Wasm.Store},
    hp_ge2: {U32.is_ge(p, 2) == True{} : Bool},
    hp_le65536: {U32.is_le(p, 65536) == True{} : Bool},
    hhlim_eq: {Word.to_nat(64n, hlim) == SEP.w.dn(16n, U32.to_nat(p)) : Nat},
    hhlim_f33: {SEP.fits_bits(33n, 64n, hlim) == True{} : Bool},
    hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool},
    hhp_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp)) == True{} : Bool},
    hhp_le_lim: {Nat.is_le(Word.to_nat(64n, hp), Word.to_nat(64n, hlim)) == True{} : Bool},
    hhp_al8: {SEP.is_aligned8(hp) == True{} : Bool},
    hfl: {SEP.is_freelist_zero(bytes) == True{} : Bool},
    hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
    hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
    hprev_len: {List.length(&2, Word(8n), prev) == U32.to_nat(prev_len) : Nat},
    hprev_bd: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), Word.to_nat(64n, hp)) == True{} : Bool},
    hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>}
  }

def SEP.tn_le_mono(b: Bool, x: Nat, y: Nat, h: {Nat.is_le(x, y) == True{} : Bool}) ->
  {Nat.is_le(WA.tn(b, x), WA.tn(b, y)) == True{} : Bool}:
  match b:
    case False{}: SEP.le_double(x, y, h)
    case True{}: SEP.le_double(x, y, h)

def SEP.low_le_nat(k: Nat, +m: Nat, w: Word(Nat.add(k, m))) ->
  {Nat.is_le(Word.to_nat(k, Sd.Word.low(k, m, w)), Word.to_nat(Nat.add(k, m), w)) == True{} : Bool}:
  match k:
    case 0n:
      SEP.le_zero(Word.to_nat(m, w))
    case 1n+(+kp):
      match w:
        case WCon{+b, +t}:
          %Equal.sym(Nat, Word.to_nat(1n+kp, WCon{b, Sd.Word.low(kp, m, t)}), WA.tn(b, Word.to_nat(kp, Sd.Word.low(kp, m, t))),
            WA.tn.eq(kp, b, Sd.Word.low(kp, m, t))) : {Nat.is_le(_, Word.to_nat(1n+Nat.add(kp, m), WCon{b, t})) == True{} : Bool}
          %Equal.sym(Nat, Word.to_nat(1n+Nat.add(kp, m), WCon{b, t}), WA.tn(b, Word.to_nat(Nat.add(kp, m), t)),
            WA.tn.eq(Nat.add(kp, m), b, t)) : {Nat.is_le(WA.tn(b, Word.to_nat(kp, Sd.Word.low(kp, m, t))), _) == True{} : Bool}
          SEP.tn_le_mono(b, Word.to_nat(kp, Sd.Word.low(kp, m, t)), Word.to_nat(Nat.add(kp, m), t), SEP.low_le_nat(kp, m, t))

def SEP.u32_of_w64_le_nat(+w: Word(64n)) -> {Nat.is_le(U32.to_nat(Ex.Wasm.u32(w)), Word.to_nat(64n, w)) == True{} : Bool}:
  SEP.low_le_nat(32n, 32n, w)

def SEP.lt_add_succ(k: Nat, +m: Nat) -> {Nat.is_lt(k, Nat.add(1n+k, m)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp: SEP.lt_add_succ(kp, m)

def SEP.add_sub_cancel(+x: Nat, y: Nat) -> {Nat.sub(Nat.add(x, y), y) == x : Nat}:
  match y:
    case 0n:
      %Equal.sym(Nat, Nat.add(x, 0n), x, WA.add.zero(x)) : {Nat.sub(_, 0n) == x : Nat}
      SEP.sub_zero(x)
    case 1n+(+yp):
      %Equal.sym(Nat, Nat.add(x, 1n+yp), 1n+Nat.add(x, yp), WA.add.succ(x, yp)) : {Nat.sub(_, 1n+yp) == x : Nat}
      SEP.add_sub_cancel(x, yp)

def SEP.word_add_nat_fits(
  +k: Nat, +m: Nat, +a: Word(Nat.add(1n+k, m)), +b: Word(Nat.add(1n+k, m)),
  ha: {SEP.fits_bits(k, Nat.add(1n+k, m), a) == True{} : Bool},
  hb: {SEP.fits_bits(k, Nat.add(1n+k, m), b) == True{} : Bool}
) -> {Word.to_nat(Nat.add(1n+k, m), Word.add(Nat.add(1n+k, m), a, b)) ==
      Nat.add(Word.to_nat(Nat.add(1n+k, m), a), Word.to_nat(Nat.add(1n+k, m), b)) : Nat}:
  +n = Nat.add(1n+k, m)
  +hco : {WA.cout(n, a, b, False{}) == False{} : Bool} = SEP.fits_cout(k, n, a, b, False{}, SEP.lt_add_succ(k, m), ha, hb)
  +hadc = SEP.w.adc.nat(n, a, b, False{})
  +h1 : {Nat.add(Word.to_nat(n, Word.adc(n, a, b, False{}, False{})), 0n) == Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat} =
    (%SEP.w.dn.zero(n) : {Nat.add(Word.to_nat(n, Word.adc(n, a, b, False{}, False{})), _) == Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}
     %hco :
       {Nat.add(Word.to_nat(n, Word.adc(n, a, b, False{}, False{})), SEP.w.dn(n, WA.B(_))) == Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}
     hadc)
  Equal.trans(Nat, Word.to_nat(n, Word.adc(n, a, b, False{}, False{})),
    Nat.add(Word.to_nat(n, Word.adc(n, a, b, False{}, False{})), 0n),
    Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)),
    Equal.sym(Nat, Nat.add(Word.to_nat(n, Word.adc(n, a, b, False{}, False{})), 0n),
      Word.to_nat(n, Word.adc(n, a, b, False{}, False{})),
      WA.add.zero(Word.to_nat(n, Word.adc(n, a, b, False{}, False{})))),
    h1)

def SEP.word_sub_nat_le(+n: Nat, +a: Word(n), +b: Word(n),
  hle: {Nat.is_le(Word.to_nat(n, b), Word.to_nat(n, a)) == True{} : Bool}
) -> {Word.to_nat(n, Word.sub(n, a, b)) == Nat.sub(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}:
  Equal.trans(Nat, Word.to_nat(n, Word.sub(n, a, b)),
    Nat.sub(Nat.add(Word.to_nat(n, Word.sub(n, a, b)), Word.to_nat(n, b)), Word.to_nat(n, b)),
    Nat.sub(Word.to_nat(n, a), Word.to_nat(n, b)),
    Equal.sym(Nat, Nat.sub(Nat.add(Word.to_nat(n, Word.sub(n, a, b)), Word.to_nat(n, b)), Word.to_nat(n, b)),
      Word.to_nat(n, Word.sub(n, a, b)),
      SEP.add_sub_cancel(Word.to_nat(n, Word.sub(n, a, b)), Word.to_nat(n, b))),
    Equal.cong(Nat, Nat, z => Nat.sub(z, Word.to_nat(n, b)),
      Nat.add(Word.to_nat(n, Word.sub(n, a, b)), Word.to_nat(n, b)),
      Word.to_nat(n, a), SEP.w.sub.nat(n, a, b, hle)))

def SEP.fits_sub_le(+k: Nat, +m: Nat, +a: Word(Nat.add(k, m)), +b: Word(Nat.add(k, m)),
  +ha: {SEP.fits_bits(k, Nat.add(k, m), a) == True{} : Bool},
  +hb: {SEP.fits_bits(k, Nat.add(k, m), b) == True{} : Bool},
  hle: {Nat.is_le(Word.to_nat(Nat.add(k, m), b), Word.to_nat(Nat.add(k, m), a)) == True{} : Bool}
) -> {SEP.fits_bits(k, Nat.add(k, m), Word.sub(Nat.add(k, m), a, b)) == True{} : Bool}:
  +pa = SEP.fits_to_pad(k, m, a, ha)
  +pb = SEP.fits_to_pad(k, m, b, hb)
  +hle_lo : {Nat.is_le(Word.to_nat(k, Sd.Word.low(k, m, b)), Word.to_nat(k, Sd.Word.low(k, m, a))) == True{} : Bool} =
    (%Equal.sym(Nat, Word.to_nat(k, Sd.Word.low(k, m, b)), Word.to_nat(Nat.add(k, m), b), SEP.fits_low_nat(k, m, b, hb)) :
       {Nat.is_le(_, Word.to_nat(k, Sd.Word.low(k, m, a))) == True{} : Bool}
     %Equal.sym(Nat, Word.to_nat(k, Sd.Word.low(k, m, a)), Word.to_nat(Nat.add(k, m), a), SEP.fits_low_nat(k, m, a, ha)) :
       {Nat.is_le(Word.to_nat(Nat.add(k, m), b), _) == True{} : Bool}
     hle)
  +hsub = SEP.sub_pad(k, m, Sd.Word.low(k, m, a), Sd.Word.low(k, m, b), hle_lo)
  %Equal.sym(Word(Nat.add(k, m)), a, Sd.Word.pad(k, m, Sd.Word.low(k, m, a)), pa) :
    {SEP.fits_bits(k, Nat.add(k, m), Word.sub(Nat.add(k, m), _, b)) == True{} : Bool}
  %Equal.sym(Word(Nat.add(k, m)), b, Sd.Word.pad(k, m, Sd.Word.low(k, m, b)), pb) :
    {SEP.fits_bits(k, Nat.add(k, m), Word.sub(Nat.add(k, m), Sd.Word.pad(k, m, Sd.Word.low(k, m, a)), _)) == True{} : Bool}
  %Equal.sym(Word(Nat.add(k, m)), Word.sub(Nat.add(k, m), Sd.Word.pad(k, m, Sd.Word.low(k, m, a)), Sd.Word.pad(k, m, Sd.Word.low(k, m, b))),
    Sd.Word.pad(k, m, Word.sub(k, Sd.Word.low(k, m, a), Sd.Word.low(k, m, b))), hsub) :
    {SEP.fits_bits(k, Nat.add(k, m), _) == True{} : Bool}
  SEP.fits_pad(k, m, Word.sub(k, Sd.Word.low(k, m, a), Sd.Word.low(k, m, b)))

def SEP.u32_add_nat_fits(
  +k: Nat, +m: Nat, +a: Word(Nat.add(1n+k, m)), +b: Word(Nat.add(1n+k, m)),
  ha: {SEP.fits_bits(k, Nat.add(1n+k, m), a) == True{} : Bool},
  hb: {SEP.fits_bits(k, Nat.add(1n+k, m), b) == True{} : Bool}
) -> {Word.to_nat(Nat.add(1n+k, m), Word.add(Nat.add(1n+k, m), a, b)) ==
      Nat.add(Word.to_nat(Nat.add(1n+k, m), a), Word.to_nat(Nat.add(1n+k, m), b)) : Nat}:
  SEP.word_add_nat_fits(k, m, a, b, ha, hb)

def SEP.u32_ne_neg1_of_le65536.if(eq: Bool, +pw: Word(32n),
  eeq: {Cmp.is_eq(Word.cmp(32n, pw, WA.bits(4294967295))) == eq : Bool},
  hle: {U32.is_le(U32{pw}, 65536) == True{} : Bool}
) -> {eq == False{} : Bool}:
  match eq:
    case False{}: {==}
    case True{}:
      +hpw : {pw == WA.bits(4294967295) : Word(32n)} = WF.Word.cmp_eq(32n, pw, WA.bits(4294967295), eeq)
      +hbad : {U32.is_le(4294967295, 65536) == True{} : Bool} =
        (%hpw : {U32.is_le(U32{_}, 65536) == True{} : Bool}; hle)
      WF.ft({True{} == False{} : Bool}, hbad)

def SEP.u32_ne_neg1_of_le65536(+p: U32, hle: {U32.is_le(p, 65536) == True{} : Bool}) ->
  {U32.is_eq(p, 4294967295) == False{} : Bool}:
  match p:
    case U32{+pw}:
      SEP.u32_ne_neg1_of_le65536.if(Cmp.is_eq(Word.cmp(32n, pw, WA.bits(4294967295))), pw, {==}, hle)

def SEP.limit32_le_65536.if(b: Bool, +w: Word(64n), eb: {Cmp.is_le(Word.cmp(64n, w, Ex.Wasm.w64(65536))) == b : Bool}) ->
  {U32.is_le(Bool.pick(U32, b, Ex.Wasm.u32(w), 65536), 65536) == True{} : Bool}:
  match b:
    case False{}: {==}
    case True{}:
      +hle_nat : {Nat.is_le(Word.to_nat(64n, w), U32.to_nat(65536)) == True{} : Bool} =
        (%Equal.sym(Nat, Word.to_nat(64n, Ex.Wasm.w64(65536)), U32.to_nat(65536), SEP.w64_nat(65536)) :
           {Nat.is_le(Word.to_nat(64n, w), _) == True{} : Bool}
         %Equal.sym(Cmp, Nat.cmp(Word.to_nat(64n, w), Word.to_nat(64n, Ex.Wasm.w64(65536))), Word.cmp(64n, w, Ex.Wasm.w64(65536)), WA.cmp.nat(64n, w, Ex.Wasm.w64(65536))) :
           {Cmp.is_le(_) == True{} : Bool}
         eb)
      +hlo : {Nat.is_le(U32.to_nat(Ex.Wasm.u32(w)), U32.to_nat(65536)) == True{} : Bool} =
        SEP.le_trans(U32.to_nat(Ex.Wasm.u32(w)), Word.to_nat(64n, w), U32.to_nat(65536), SEP.u32_of_w64_le_nat(w), hle_nat)
      %Equal.sym(Bool, U32.is_le(Ex.Wasm.u32(w), 65536), Nat.is_le(U32.to_nat(Ex.Wasm.u32(w)), U32.to_nat(65536)), SEP.w.u32.le(Ex.Wasm.u32(w), 65536)) :
        {_ == True{} : Bool}
      hlo

def SEP.limit32_le_65536(+lim: Word(64n)) -> {U32.is_le(Ex.Wasm.limit32(lim, None{}), 65536) == True{} : Bool}:
  SEP.limit32_le_65536.if(Cmp.is_le(Word.cmp(64n, lim, Ex.Wasm.w64(65536))), lim, {==})

def SEP.u32_le_trans(+a: U32, +b: U32, +c: U32,
  h1: {U32.is_le(a, b) == True{} : Bool},
  h2: {U32.is_le(b, c) == True{} : Bool}
) -> {U32.is_le(a, c) == True{} : Bool}:
  +h1n = Equal.trans(Bool, Nat.is_le(U32.to_nat(a), U32.to_nat(b)), U32.is_le(a, b), True{},
    Equal.sym(Bool, U32.is_le(a, b), Nat.is_le(U32.to_nat(a), U32.to_nat(b)), SEP.w.u32.le(a, b)), h1)
  +h2n = Equal.trans(Bool, Nat.is_le(U32.to_nat(b), U32.to_nat(c)), U32.is_le(b, c), True{},
    Equal.sym(Bool, U32.is_le(b, c), Nat.is_le(U32.to_nat(b), U32.to_nat(c)), SEP.w.u32.le(b, c)), h2)
  %Equal.sym(Bool, U32.is_le(a, c), Nat.is_le(U32.to_nat(a), U32.to_nat(c)), SEP.w.u32.le(a, c)) : {_ == True{} : Bool}
  SEP.le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), h1n, h2n)

def SEP.nat_le_to_ge(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_ge(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: WF.ft({Nat.is_ge(0n, a) == True{} : Bool}, h)
    case 1n+ap 1n+bp: SEP.nat_le_to_ge(ap, bp, h)

def SEP.u32_ge_of_ge_le(+a: U32, +b: U32, +c: U32,
  h1: {U32.is_ge(a, b) == True{} : Bool},
  h2: {U32.is_ge(b, c) == True{} : Bool}
) -> {U32.is_ge(a, c) == True{} : Bool}:
  match a c:
    case U32{+aw} U32{+cw}:
      +h1n = SEP.u32_ge_to_nat_le(U32{aw}, b, h1)
      +h2n = SEP.u32_ge_to_nat_le(b, U32{cw}, h2)
      +hcn = SEP.le_trans(U32.to_nat(U32{cw}), U32.to_nat(b), U32.to_nat(U32{aw}), h2n, h1n)
      %WA.cmp.nat(32n, aw, cw) : {Cmp.is_ge(_) == True{} : Bool}
      SEP.nat_le_to_ge(U32.to_nat(U32{cw}), U32.to_nat(U32{aw}), hcn)

# Allocator word computations
def SEP.alloc_nw(kw: Word(32n)) -> Word(64n):
  Sd.Word.shr_by(64n, 3n, Word.add(64n, Sd.Word.pad(32n, 32n, kw), Rt.Rt.u64(7, 0)))

def SEP.alloc_sz(kw: Word(32n)) -> Word(64n):
  Word.add(64n, Rt.Rt.u64(8, 0), Sd.Word.shl_by(64n, 3n, SEP.alloc_nw(kw)))

def SEP.alloc_sz_fits(+kw: Word(32n)) -> {SEP.fits_bits(34n, 64n, SEP.alloc_sz(kw)) == True{} : Bool}:
  +hf_sum : {SEP.fits_bits(33n, 64n, Word.add(64n, Sd.Word.pad(32n, 32n, kw), Rt.Rt.u64(7, 0))) == True{} : Bool} =
    SEP.fits_adc(32n, 64n, Sd.Word.pad(32n, 32n, kw), Rt.Rt.u64(7, 0), False{}, SEP.fits_pad(32n, 32n, kw), {==})
  +hf_nw : {SEP.fits_bits(30n, 64n, SEP.alloc_nw(kw)) == True{} : Bool} =
    SEP.fits_shr_by(3n, 30n, 64n, Word.add(64n, Sd.Word.pad(32n, 32n, kw), Rt.Rt.u64(7, 0)), hf_sum)
  +hf_shl : {SEP.fits_bits(33n, 64n, Sd.Word.shl_by(64n, 3n, SEP.alloc_nw(kw))) == True{} : Bool} =
    SEP.fits_shl_by(3n, 30n, 64n, SEP.alloc_nw(kw), hf_nw)
  SEP.fits_adc(33n, 64n, Rt.Rt.u64(8, 0), Sd.Word.shl_by(64n, 3n, SEP.alloc_nw(kw)), False{}, {==}, hf_shl)

def SEP.alloc_sz_nat(+kw: Word(32n)) ->
  {Word.to_nat(64n, SEP.alloc_sz(kw)) == Nat.add(8n, SEP.w.dn(3n, SEP.w.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)))) : Nat}:
  +sum = Word.add(64n, Sd.Word.pad(32n, 32n, kw), Rt.Rt.u64(7, 0))
  +hf_sum : {SEP.fits_bits(33n, 64n, sum) == True{} : Bool} =
    SEP.fits_adc(32n, 64n, Sd.Word.pad(32n, 32n, kw), Rt.Rt.u64(7, 0), False{}, SEP.fits_pad(32n, 32n, kw), {==})
  +hsum_nat : {Word.to_nat(64n, sum) == Nat.add(Word.to_nat(32n, kw), 7n) : Nat} =
    Equal.trans(Nat, Word.to_nat(64n, sum),
      Nat.add(Word.to_nat(64n, Sd.Word.pad(32n, 32n, kw)), Word.to_nat(64n, Rt.Rt.u64(7, 0))),
      Nat.add(Word.to_nat(32n, kw), 7n),
      SEP.word_add_nat_fits(32n, 31n, Sd.Word.pad(32n, 32n, kw), Rt.Rt.u64(7, 0), SEP.fits_pad(32n, 32n, kw), {==}),
      Equal.cong(Nat, Nat, z => Nat.add(z, 7n), Word.to_nat(64n, Sd.Word.pad(32n, 32n, kw)), Word.to_nat(32n, kw), SEP.pad_nat(32n, 32n, kw)))
  +hf_nw : {SEP.fits_bits(30n, 64n, SEP.alloc_nw(kw)) == True{} : Bool} =
    SEP.fits_shr_by(3n, 30n, 64n, sum, hf_sum)
  +hnw_nat : {Word.to_nat(64n, SEP.alloc_nw(kw)) == SEP.w.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)) : Nat} =
    Equal.trans(Nat, Word.to_nat(64n, SEP.alloc_nw(kw)), SEP.w.hn(3n, Word.to_nat(64n, sum)), SEP.w.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)),
      SEP.word_shr_by_nat(64n, 3n, sum),
      Equal.cong(Nat, Nat, z => SEP.w.hn(3n, z), Word.to_nat(64n, sum), Nat.add(Word.to_nat(32n, kw), 7n), hsum_nat))
  +hf_shl : {SEP.fits_bits(33n, 64n, Sd.Word.shl_by(64n, 3n, SEP.alloc_nw(kw))) == True{} : Bool} =
    SEP.fits_shl_by(3n, 30n, 64n, SEP.alloc_nw(kw), hf_nw)
  +hshl_nat : {Word.to_nat(64n, Sd.Word.shl_by(64n, 3n, SEP.alloc_nw(kw))) == SEP.w.dn(3n, SEP.w.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n))) : Nat} =
    Equal.trans(Nat, Word.to_nat(64n, Sd.Word.shl_by(64n, 3n, SEP.alloc_nw(kw))),
      SEP.w.dn(3n, Word.to_nat(64n, SEP.alloc_nw(kw))), SEP.w.dn(3n, SEP.w.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n))),
      SEP.shl_by_nat(3n, 30n, 64n, SEP.alloc_nw(kw), {==}, hf_nw),
      SEP.dn_cong(3n, Word.to_nat(64n, SEP.alloc_nw(kw)), SEP.w.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)), hnw_nat))
  Equal.trans(Nat, Word.to_nat(64n, SEP.alloc_sz(kw)),
    Nat.add(8n, Word.to_nat(64n, Sd.Word.shl_by(64n, 3n, SEP.alloc_nw(kw)))),
    Nat.add(8n, SEP.w.dn(3n, SEP.w.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)))),
    SEP.word_add_nat_fits(33n, 30n, Rt.Rt.u64(8, 0), Sd.Word.shl_by(64n, 3n, SEP.alloc_nw(kw)), {==}, hf_shl),
    Equal.cong(Nat, Nat, z => Nat.add(8n, z),
      Word.to_nat(64n, Sd.Word.shl_by(64n, 3n, SEP.alloc_nw(kw))),
      SEP.w.dn(3n, SEP.w.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n))), hshl_nat))

def SEP.alloc_sz_ge(+kw: Word(32n)) ->
  {Nat.is_le(Nat.add(8n, Word.to_nat(32n, kw)), Word.to_nat(64n, SEP.alloc_sz(kw))) == True{} : Bool}:
  %Equal.sym(Nat, Word.to_nat(64n, SEP.alloc_sz(kw)), Nat.add(8n, SEP.w.dn(3n, SEP.w.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)))), SEP.alloc_sz_nat(kw)) :
    {Nat.is_le(Nat.add(8n, Word.to_nat(32n, kw)), _) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_le(Nat.add(8n, Word.to_nat(32n, kw)), Nat.add(8n, SEP.w.dn(3n, SEP.w.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n))))),
    Nat.is_le(Word.to_nat(32n, kw), SEP.w.dn(3n, SEP.w.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n)))),
    SEP.w.add.le(8n, Word.to_nat(32n, kw), SEP.w.dn(3n, SEP.w.hn(3n, Nat.add(Word.to_nat(32n, kw), 7n))))) : {_ == True{} : Bool}
  SEP.round_up_ge(3n, Word.to_nat(32n, kw), 7n, {==})

def SEP.alloc_sz_al8(+kw: Word(32n)) -> {SEP.is_aligned8(SEP.alloc_sz(kw)) == True{} : Bool}:
  SEP.aligned8_add(Rt.Rt.u64(8, 0), Sd.Word.shl_by(64n, 3n, SEP.alloc_nw(kw)), {==}, SEP.aligned8_shl3(SEP.alloc_nw(kw)))

def SEP.newhp_fits(+hp: Word(64n), +kw: Word(32n),
  hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool}
) -> {SEP.fits_bits(35n, 64n, Word.add(64n, hp, SEP.alloc_sz(kw))) == True{} : Bool}:
  SEP.fits_adc(34n, 64n, hp, SEP.alloc_sz(kw), False{},
    SEP.fits_add(1n, 33n, 64n, hp, hhp_f33), SEP.alloc_sz_fits(kw))

def SEP.newhp_nat(+hp: Word(64n), +kw: Word(32n),
  hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool}
) -> {Word.to_nat(64n, Word.add(64n, hp, SEP.alloc_sz(kw))) == Nat.add(Word.to_nat(64n, hp), Word.to_nat(64n, SEP.alloc_sz(kw))) : Nat}:
  SEP.word_add_nat_fits(34n, 29n, hp, SEP.alloc_sz(kw),
    SEP.fits_add(1n, 33n, 64n, hp, hhp_f33), SEP.alloc_sz_fits(kw))

def SEP.hp8_nat(+hp: Word(64n),
  hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool}
) -> {Word.to_nat(64n, Word.add(64n, hp, Rt.Rt.u64(8, 0))) == Nat.add(Word.to_nat(64n, hp), 8n) : Nat}:
  SEP.word_add_nat_fits(33n, 30n, hp, Rt.Rt.u64(8, 0), hhp_f33, {==})

def SEP.dn_pos_k(k: Nat) -> {Nat.is_lt(0n, SEP.w.dn(k, 1n)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+(+kp): SEP.w.lt.double(0n, SEP.w.dn(kp, 1n), SEP.dn_pos_k(kp))

def SEP.dn_pos_16() -> {Nat.is_lt(0n, SEP.w.dn(16n, 1n)) == True{} : Bool}:
  SEP.dn_pos_k(16n)

def SEP.hp_is_zero_false(+hp: Word(64n),
  hge: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp)) == True{} : Bool}
) -> {Sd.Word.is_zero(64n, hp) == False{} : Bool}:
  +hlt : {Nat.is_lt(0n, Word.to_nat(64n, hp)) == True{} : Bool} =
    SEP.lt_le_trans(0n, SEP.w.dn(16n, 1n), Word.to_nat(64n, hp), SEP.dn_pos_16(), hge)
  %WA.cmp.nat(64n, hp, Word.zero(64n)) : {Cmp.is_eq(_) == False{} : Bool}
  %Equal.sym(Nat, Word.to_nat(64n, Word.zero(64n)), 0n, SEP.zero_nat(64n)) :
    {Cmp.is_eq(Nat.cmp(Word.to_nat(64n, hp), _)) == False{} : Bool}
  SEP.nat_ne_of_gt(Word.to_nat(64n, hp), 0n, hlt)

# Grow delta arithmetic
def SEP.grow_delta64(new_hp: Word(64n), hlim: Word(64n)) -> Word(64n):
  Sd.Word.shr_by(64n, 16n, Word.add(64n, Word.sub(64n, new_hp, hlim), Rt.Rt.u64(65535, 0)))

def SEP.grow_delta_fits(
  +new_hp: Word(64n), +hlim: Word(64n),
  hnh_f35: {SEP.fits_bits(35n, 64n, new_hp) == True{} : Bool},
  hhl_f33: {SEP.fits_bits(33n, 64n, hlim) == True{} : Bool},
  hgt: {In.Int.is_gt_u(64n, new_hp, hlim) == True{} : Bool}
) -> {SEP.fits_bits(20n, 64n, SEP.grow_delta64(new_hp, hlim)) == True{} : Bool}:
  +hgt_nat : {Nat.is_gt(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)) == True{} : Bool} =
    (%Equal.sym(Cmp, Nat.cmp(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), Word.cmp(64n, new_hp, hlim), WA.cmp.nat(64n, new_hp, hlim)) :
       {Cmp.is_gt(_) == True{} : Bool}; hgt)
  +hle : {Nat.is_le(Word.to_nat(64n, hlim), Word.to_nat(64n, new_hp)) == True{} : Bool} =
    SEP.gt_to_ge_nat(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim), hgt_nat)
  +hdiff_f35 : {SEP.fits_bits(35n, 64n, Word.sub(64n, new_hp, hlim)) == True{} : Bool} =
    SEP.fits_sub_le(35n, 29n, new_hp, hlim, hnh_f35, SEP.fits_add(2n, 33n, 64n, hlim, hhl_f33), hle)
  +hsum_f36 : {SEP.fits_bits(36n, 64n, Word.add(64n, Word.sub(64n, new_hp, hlim), Rt.Rt.u64(65535, 0))) == True{} : Bool} =
    SEP.fits_adc(35n, 64n, Word.sub(64n, new_hp, hlim), Rt.Rt.u64(65535, 0), False{}, hdiff_f35, {==})
  SEP.fits_shr_by(16n, 20n, 64n, Word.add(64n, Word.sub(64n, new_hp, hlim), Rt.Rt.u64(65535, 0)), hsum_f36)

def SEP.grow_delta_nat(
  +new_hp: Word(64n), +hlim: Word(64n),
  +hnh_f35: {SEP.fits_bits(35n, 64n, new_hp) == True{} : Bool},
  +hhl_f33: {SEP.fits_bits(33n, 64n, hlim) == True{} : Bool},
  +hgt: {In.Int.is_gt_u(64n, new_hp, hlim) == True{} : Bool}
) -> {U32.to_nat(Ex.Wasm.u32(SEP.grow_delta64(new_hp, hlim))) ==
      SEP.w.hn(16n, Nat.add(Nat.sub(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), Word.to_nat(64n, Rt.Rt.u64(65535, 0)))) : Nat}:
  +hgt_nat : {Nat.is_gt(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)) == True{} : Bool} =
    (%Equal.sym(Cmp, Nat.cmp(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), Word.cmp(64n, new_hp, hlim), WA.cmp.nat(64n, new_hp, hlim)) :
       {Cmp.is_gt(_) == True{} : Bool}; hgt)
  +hle : {Nat.is_le(Word.to_nat(64n, hlim), Word.to_nat(64n, new_hp)) == True{} : Bool} =
    SEP.gt_to_ge_nat(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim), hgt_nat)
  +diff = Word.sub(64n, new_hp, hlim)
  +hdiff_f35 = SEP.fits_sub_le(35n, 29n, new_hp, hlim, hnh_f35, SEP.fits_add(2n, 33n, 64n, hlim, hhl_f33), hle)
  +hdiff_nat = SEP.word_sub_nat_le(64n, new_hp, hlim, hle)
  +hsum_nat : {Word.to_nat(64n, Word.add(64n, diff, Rt.Rt.u64(65535, 0))) ==
               Nat.add(Nat.sub(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), Word.to_nat(64n, Rt.Rt.u64(65535, 0))) : Nat} =
    Equal.trans(Nat, Word.to_nat(64n, Word.add(64n, diff, Rt.Rt.u64(65535, 0))),
      Nat.add(Word.to_nat(64n, diff), Word.to_nat(64n, Rt.Rt.u64(65535, 0))),
      Nat.add(Nat.sub(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), Word.to_nat(64n, Rt.Rt.u64(65535, 0))),
      SEP.word_add_nat_fits(35n, 28n, diff, Rt.Rt.u64(65535, 0), hdiff_f35, {==}),
      Equal.cong(Nat, Nat, z => Nat.add(z, Word.to_nat(64n, Rt.Rt.u64(65535, 0))),
        Word.to_nat(64n, diff), Nat.sub(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), hdiff_nat))
  +hf20 = SEP.grow_delta_fits(new_hp, hlim, hnh_f35, hhl_f33, hgt)
  +hf32 = SEP.fits_add(12n, 20n, 64n, SEP.grow_delta64(new_hp, hlim), hf20)
  Equal.trans(Nat, U32.to_nat(Ex.Wasm.u32(SEP.grow_delta64(new_hp, hlim))),
    Word.to_nat(64n, SEP.grow_delta64(new_hp, hlim)),
    SEP.w.hn(16n, Nat.add(Nat.sub(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), Word.to_nat(64n, Rt.Rt.u64(65535, 0)))),
    SEP.fits_low_nat(32n, 32n, SEP.grow_delta64(new_hp, hlim), hf32),
    Equal.trans(Nat, Word.to_nat(64n, SEP.grow_delta64(new_hp, hlim)),
      SEP.w.hn(16n, Word.to_nat(64n, Word.add(64n, diff, Rt.Rt.u64(65535, 0)))),
      SEP.w.hn(16n, Nat.add(Nat.sub(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), Word.to_nat(64n, Rt.Rt.u64(65535, 0)))),
      SEP.word_shr_by_nat(64n, 16n, Word.add(64n, diff, Rt.Rt.u64(65535, 0))),
      Equal.cong(Nat, Nat, z => SEP.w.hn(16n, z),
        Word.to_nat(64n, Word.add(64n, diff, Rt.Rt.u64(65535, 0))),
        Nat.add(Nat.sub(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), Word.to_nat(64n, Rt.Rt.u64(65535, 0))), hsum_nat)))

def SEP.u32_add_nat_20(+p: U32, +d: U32,
  hp: {U32.is_le(p, 65536) == True{} : Bool},
  hd: {SEP.fits_bits(20n, 32n, WA.bits(d)) == True{} : Bool}
) -> {U32.to_nat(U32.add(p, d)) == Nat.add(U32.to_nat(p), U32.to_nat(d)) : Nat}:
  match p d:
    case U32{+pw} U32{+dw}:
      +hpf17 : {SEP.fits_bits(17n, 32n, pw) == True{} : Bool} =
        SEP.fits_of_le_ones(17n, 15n, pw,
          SEP.le_trans(Word.to_nat(32n, pw), U32.to_nat(65536), Word.to_nat(17n, SEP.w.ones(17n)),
            Equal.trans(Bool, Nat.is_le(Word.to_nat(32n, pw), U32.to_nat(65536)), U32.is_le(U32{pw}, 65536), True{},
              Equal.sym(Bool, U32.is_le(U32{pw}, 65536), Nat.is_le(Word.to_nat(32n, pw), U32.to_nat(65536)), SEP.w.u32.le(U32{pw}, 65536)), hp),
            (%Equal.sym(Nat, U32.to_nat(65536), 1n+Word.to_nat(16n, SEP.w.ones(16n)),
               Equal.trans(Nat, U32.to_nat(65536), SEP.w.dn(16n, 1n), 1n+Word.to_nat(16n, SEP.w.ones(16n)),
                 SEP.w.g16(), Equal.sym(Nat, 1n+Word.to_nat(16n, SEP.w.ones(16n)), SEP.w.dn(16n, 1n), SEP.ones_nat(16n)))) :
               {Nat.is_le(_, Word.to_nat(17n, SEP.w.ones(17n))) == True{} : Bool}
             SEP.ones_succ_le(16n))))
      SEP.word_add_nat_fits(20n, 11n, pw, dw, SEP.fits_add(3n, 17n, 32n, pw, hpf17), hd)

def SEP.sub_add_id(a: Nat, b: Nat, h: {Nat.is_le(b, a) == True{} : Bool}) -> {Nat.add(Nat.sub(a, b), b) == a : Nat}:
  match a b:
    case _ 0n:
      %Equal.sym(Nat, Nat.sub(a, 0n), a, SEP.sub_zero(a)) : {Nat.add(_, 0n) == a : Nat}
      WA.add.zero(a)
    case 0n 1n+_: WF.ft({Nat.add(0n, b) == 0n : Nat}, h)
    case 1n+(+ap) 1n+(+bp):
      %Equal.sym(Nat, Nat.add(Nat.sub(ap, bp), 1n+bp), 1n+Nat.add(Nat.sub(ap, bp), bp), WA.add.succ(Nat.sub(ap, bp), bp)) :
        {_ == 1n+ap : Nat}
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.sub(ap, bp), bp), ap, SEP.sub_add_id(ap, bp, h))

def SEP.grow_new_hlim_spec(
  +p: U32, +hlim: Word(64n), +new_hp: Word(64n),
  +hp_le65536: {U32.is_le(p, 65536) == True{} : Bool},
  +hhlim_eq: {Word.to_nat(64n, hlim) == SEP.w.dn(16n, U32.to_nat(p)) : Nat},
  +hhl_f33: {SEP.fits_bits(33n, 64n, hlim) == True{} : Bool},
  +hnh_f35: {SEP.fits_bits(35n, 64n, new_hp) == True{} : Bool},
  +hgt: {In.Int.is_gt_u(64n, new_hp, hlim) == True{} : Bool}
) -> {Word.to_nat(64n, Word.add(64n, hlim, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(Ex.Wasm.u32(SEP.grow_delta64(new_hp, hlim)))))) ==
      SEP.w.dn(16n, U32.to_nat(U32.add(p, Ex.Wasm.u32(SEP.grow_delta64(new_hp, hlim))))) : Nat} &
     {Nat.is_le(Word.to_nat(64n, new_hp), Word.to_nat(64n, Word.add(64n, hlim, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(Ex.Wasm.u32(SEP.grow_delta64(new_hp, hlim))))))) == True{} : Bool}:
  +d64 = SEP.grow_delta64(new_hp, hlim)
  +d = Ex.Wasm.u32(d64)
  +hd20 = SEP.grow_delta_fits(new_hp, hlim, hnh_f35, hhl_f33, hgt)
  +hd20_32 : {SEP.fits_bits(20n, 32n, Sd.Word.low(32n, 32n, d64)) == True{} : Bool} =
    SEP.fits_low_bits(20n, 12n, 32n, d64, hd20)
  +hd_w64_f20 : {SEP.fits_bits(20n, 64n, Ex.Wasm.w64(d)) == True{} : Bool} =
    (%SEP.fits_to_pad(32n, 32n, d64, SEP.fits_add(12n, 20n, 64n, d64, hd20)) : {SEP.fits_bits(20n, 64n, _) == True{} : Bool}; hd20)
  +hshl_f36 : {SEP.fits_bits(36n, 64n, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(d))) == True{} : Bool} =
    SEP.fits_shl_by(16n, 20n, 64n, Ex.Wasm.w64(d), hd_w64_f20)
  +hshl_nat : {Word.to_nat(64n, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(d))) == SEP.w.dn(16n, U32.to_nat(d)) : Nat} =
    Equal.trans(Nat, Word.to_nat(64n, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(d))),
      SEP.w.dn(16n, Word.to_nat(64n, Ex.Wasm.w64(d))), SEP.w.dn(16n, U32.to_nat(d)),
      SEP.shl_by_nat(16n, 20n, 64n, Ex.Wasm.w64(d), {==}, hd_w64_f20),
      SEP.dn_cong(16n, Word.to_nat(64n, Ex.Wasm.w64(d)), U32.to_nat(d), SEP.w64_nat(d)))
  +hsum_nat : {Word.to_nat(64n, Word.add(64n, hlim, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(d)))) ==
               Nat.add(SEP.w.dn(16n, U32.to_nat(p)), SEP.w.dn(16n, U32.to_nat(d))) : Nat} =
    Equal.trans(Nat, Word.to_nat(64n, Word.add(64n, hlim, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(d)))),
      Nat.add(Word.to_nat(64n, hlim), Word.to_nat(64n, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(d)))),
      Nat.add(SEP.w.dn(16n, U32.to_nat(p)), SEP.w.dn(16n, U32.to_nat(d))),
      SEP.word_add_nat_fits(36n, 27n, hlim, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(d)),
        SEP.fits_add(3n, 33n, 64n, hlim, hhl_f33), hshl_f36),
      Equal.trans(Nat, Nat.add(Word.to_nat(64n, hlim), Word.to_nat(64n, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(d)))),
        Nat.add(SEP.w.dn(16n, U32.to_nat(p)), Word.to_nat(64n, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(d)))),
        Nat.add(SEP.w.dn(16n, U32.to_nat(p)), SEP.w.dn(16n, U32.to_nat(d))),
        Equal.cong(Nat, Nat, z => Nat.add(z, Word.to_nat(64n, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(d)))), Word.to_nat(64n, hlim), SEP.w.dn(16n, U32.to_nat(p)), hhlim_eq),
        Equal.cong(Nat, Nat, z => Nat.add(SEP.w.dn(16n, U32.to_nat(p)), z), Word.to_nat(64n, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(d))), SEP.w.dn(16n, U32.to_nat(d)), hshl_nat)))
  +hadd_pd = SEP.u32_add_nat_20(p, d, hp_le65536, hd20_32)
  +hnew_eq : {Word.to_nat(64n, Word.add(64n, hlim, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(d)))) == SEP.w.dn(16n, U32.to_nat(U32.add(p, d))) : Nat} =
    Equal.trans(Nat, Word.to_nat(64n, Word.add(64n, hlim, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(d)))),
      Nat.add(SEP.w.dn(16n, U32.to_nat(p)), SEP.w.dn(16n, U32.to_nat(d))),
      SEP.w.dn(16n, U32.to_nat(U32.add(p, d))),
      hsum_nat,
      Equal.trans(Nat, Nat.add(SEP.w.dn(16n, U32.to_nat(p)), SEP.w.dn(16n, U32.to_nat(d))),
        SEP.w.dn(16n, Nat.add(U32.to_nat(p), U32.to_nat(d))),
        SEP.w.dn(16n, U32.to_nat(U32.add(p, d))),
        Equal.sym(Nat, SEP.w.dn(16n, Nat.add(U32.to_nat(p), U32.to_nat(d))), Nat.add(SEP.w.dn(16n, U32.to_nat(p)), SEP.w.dn(16n, U32.to_nat(d))), SEP.dn_add(16n, U32.to_nat(p), U32.to_nat(d))),
        SEP.dn_cong(16n, Nat.add(U32.to_nat(p), U32.to_nat(d)), U32.to_nat(U32.add(p, d)),
          Equal.sym(Nat, U32.to_nat(U32.add(p, d)), Nat.add(U32.to_nat(p), U32.to_nat(d)), hadd_pd))))
  +hgt_nat : {Nat.is_gt(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)) == True{} : Bool} =
    (%Equal.sym(Cmp, Nat.cmp(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), Word.cmp(64n, new_hp, hlim), WA.cmp.nat(64n, new_hp, hlim)) :
       {Cmp.is_gt(_) == True{} : Bool}; hgt)
  +hle_hl : {Nat.is_le(Word.to_nat(64n, hlim), Word.to_nat(64n, new_hp)) == True{} : Bool} =
    SEP.gt_to_ge_nat(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim), hgt_nat)
  +hd_nat = SEP.grow_delta_nat(new_hp, hlim, hnh_f35, hhl_f33, hgt)
  +hdiff_le : {Nat.is_le(Nat.sub(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), SEP.w.dn(16n, U32.to_nat(d))) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(d), SEP.w.hn(16n, Nat.add(Nat.sub(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), Word.to_nat(64n, Rt.Rt.u64(65535, 0)))), hd_nat) :
       {Nat.is_le(Nat.sub(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), SEP.w.dn(16n, _)) == True{} : Bool}
     SEP.round_up_ge(16n, Nat.sub(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), Word.to_nat(64n, Rt.Rt.u64(65535, 0)), SEP.u64_65535_pow()))
  +hnh_le : {Nat.is_le(Word.to_nat(64n, new_hp), Word.to_nat(64n, Word.add(64n, hlim, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(d))))) == True{} : Bool} =
    (%Equal.sym(Nat, Word.to_nat(64n, Word.add(64n, hlim, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(d)))),
       Nat.add(SEP.w.dn(16n, U32.to_nat(p)), SEP.w.dn(16n, U32.to_nat(d))), hsum_nat) :
       {Nat.is_le(Word.to_nat(64n, new_hp), _) == True{} : Bool}
     %hhlim_eq : {Nat.is_le(Word.to_nat(64n, new_hp), Nat.add(_, SEP.w.dn(16n, U32.to_nat(d)))) == True{} : Bool}
     %Equal.trans(Nat, Nat.add(Word.to_nat(64n, hlim), Nat.sub(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim))),
       Nat.add(Nat.sub(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), Word.to_nat(64n, hlim)),
       Word.to_nat(64n, new_hp),
       WA.add.comm(Word.to_nat(64n, hlim), Nat.sub(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim))),
       SEP.sub_add_id(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim), hle_hl)) :
       {Nat.is_le(_, Nat.add(Word.to_nat(64n, hlim), SEP.w.dn(16n, U32.to_nat(d)))) == True{} : Bool}
     %Equal.sym(Bool, Nat.is_le(Nat.add(Word.to_nat(64n, hlim), Nat.sub(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim))), Nat.add(Word.to_nat(64n, hlim), SEP.w.dn(16n, U32.to_nat(d)))),
       Nat.is_le(Nat.sub(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), SEP.w.dn(16n, U32.to_nat(d))),
       SEP.w.add.le(Word.to_nat(64n, hlim), Nat.sub(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), SEP.w.dn(16n, U32.to_nat(d)))) :
       {_ == True{} : Bool}
     hdiff_le)
  (hnew_eq, hnh_le)


# 4b. Chunked Wasm Execution Proofs for `host_alloc` + `rt_alloc`
# ---------------------------------------------------------------

def SEP.inst_fx(inst: Wn.Wasm.Instance) -> Ex.Wasm.Fixed:
  match inst:
    case Wn.Wasm.Instance{fx, _, _}: fx

def SEP.host_alloc_caller(+kw: Word(32n)) -> Ex.Wasm.Frame:
  Ex.Wasm.Frame{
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
    ],
    Nil{}, 1n, Nil{},
    [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{Word.zero(64n)}]
  }

def SEP.rt_fl_inner_if() -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.if{
    Sx.Wasm.Blocktype.empty{},
    [
      Sx.Wasm.Instr.local_get{1},
      RP.RP.wrap(),
      Sx.Wasm.Instr.local_get{2},
      RP.RP.wrap(),
      RP.RP.load64(3, 8),
      RP.RP.store64(3, 0),
      Sx.Wasm.Instr.local_get{2},
      Sx.Wasm.Instr.return{}
    ],
    []
  }

def SEP.rt_fl_if() -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.if{
    Sx.Wasm.Blocktype.empty{},
    [
      RP.RP.c64n(64),
      Sx.Wasm.Instr.local_get{1},
      RP.RP.c64n(3),
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}},
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
      Sx.Wasm.Instr.local_tee{1},
      RP.RP.wrap(),
      RP.RP.load64(3, 0),
      Sx.Wasm.Instr.local_tee{2},
      Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
      Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}},
      SEP.rt_fl_inner_if()
    ],
    []
  }

def SEP.rt_grow_if() -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.if{
    Sx.Wasm.Blocktype.empty{},
    [
      Sx.Wasm.Instr.local_get{4},
      Sx.Wasm.Instr.global_get{1},
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.sub{}},
      RP.RP.c64n(65535),
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
      RP.RP.c64n(16),
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}},
      RP.RP.wrap(),
      Sx.Wasm.Instr.local_tee{5},
      Sx.Wasm.Instr.memory_grow{0},
      RP.RP.c32(4294967295),
      Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.eq{}},
      Sx.Wasm.Instr.if{
        Sx.Wasm.Blocktype.empty{},
        [RP.RP.c64n(0), Sx.Wasm.Instr.return{}],
        []
      },
      Sx.Wasm.Instr.global_get{1},
      Sx.Wasm.Instr.local_get{5},
      RP.RP.ext_u(),
      RP.RP.c64n(16),
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}},
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
      Sx.Wasm.Instr.global_set{1}
    ],
    []
  }

def SEP.rt_finish_code() -> List<&2, Sx.Wasm.Instr>:
  [Sx.Wasm.Instr.local_get{4}, Sx.Wasm.Instr.global_set{0}, Sx.Wasm.Instr.local_get{2}]

def SEP.rt_bump_code() -> List<&2, Sx.Wasm.Instr>:
  [
    RP.RP.c64n(8),
    Sx.Wasm.Instr.local_get{0},
    RP.RP.c64n(3),
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}},
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
    Sx.Wasm.Instr.local_set{3},
    Sx.Wasm.Instr.global_get{0},
    Sx.Wasm.Instr.local_tee{2},
    Sx.Wasm.Instr.local_get{3},
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
    Sx.Wasm.Instr.local_tee{4},
    Sx.Wasm.Instr.global_get{1},
    Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.gt{False{}}},
    SEP.rt_grow_if(),
    Sx.Wasm.Instr.local_get{4},
    Sx.Wasm.Instr.global_set{0},
    Sx.Wasm.Instr.local_get{2}
  ]

def SEP.rt_bump_mid_code() -> List<&2, Sx.Wasm.Instr>:
  [
    Sx.Wasm.Instr.global_get{0},
    Sx.Wasm.Instr.local_tee{2},
    Sx.Wasm.Instr.local_get{3},
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
    Sx.Wasm.Instr.local_tee{4},
    Sx.Wasm.Instr.global_get{1},
    Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.gt{False{}}},
    SEP.rt_grow_if(),
    Sx.Wasm.Instr.local_get{4},
    Sx.Wasm.Instr.global_set{0},
    Sx.Wasm.Instr.local_get{2}
  ]

def SEP.rt_grow_after_code() -> List<&2, Sx.Wasm.Instr>:
  [
    RP.RP.c32(4294967295),
    Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.eq{}},
    Sx.Wasm.Instr.if{
      Sx.Wasm.Blocktype.empty{},
      [RP.RP.c64n(0), Sx.Wasm.Instr.return{}],
      []
    },
    Sx.Wasm.Instr.global_get{1},
    Sx.Wasm.Instr.local_get{5},
    RP.RP.ext_u(),
    RP.RP.c64n(16),
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}},
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
    Sx.Wasm.Instr.global_set{1}
  ]

def SEP.rt_grow_post_check() -> List<&2, Sx.Wasm.Instr>:
  [
    Sx.Wasm.Instr.global_get{1},
    Sx.Wasm.Instr.local_get{5},
    RP.RP.ext_u(),
    RP.RP.c64n(16),
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}},
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
    Sx.Wasm.Instr.global_set{1}
  ]

def SEP.rt_alloc_entry_frame(nw: Word(64n)) -> Ex.Wasm.Frame:
  Ex.Wasm.Frame{
    SEP.code_body(RP.RP.code.rt_alloc()), Nil{}, 1n, Nil{},
    [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)},
     Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]
  }

def SEP.host_alloc_pre.tail() -> List<&2, Sx.Wasm.Instr>:
  [
    Sx.Wasm.Instr.local_tee{2},
    Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
    Sx.Wasm.Instr.if{
      Sx.Wasm.Blocktype.value{RP.RP.i32()},
      [RP.RP.c32(4294967295)],
      [Sx.Wasm.Instr.local_get{2}, RP.RP.c64n(8), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, RP.RP.wrap()]
    }
  ]

def SEP.host_alloc_pre.s1(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, ms: List<&2, Mm.Wasm.Mem>, gs: List<&2, Sx.Wasm.Value>,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  +kw: Word(32n), +cs: List<&2, Nat>
) -> {Wn.Wasm.call.go(4n+rem, n, SEP.mk_fixed(cn, pages, r),
        [Ex.Wasm.Frame{SEP.code_body(RP.RP.code.host_alloc()), Nil{}, 1n, Nil{},
          [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) ==
      Wn.Wasm.call.go(rem, 4n+n, SEP.mk_fixed(cn, pages, r),
        [Ex.Wasm.Frame{
          List.append(&2, Sx.Wasm.Instr,
            [RP.RP.c64n(3), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}},
             Sx.Wasm.Instr.local_set{1}, Sx.Wasm.Instr.local_get{1}, Sx.Wasm.Instr.call{2}],
            SEP.host_alloc_pre.tail()),
          Nil{}, 1n,
          [Sx.Wasm.Value.i64{Word.add(64n, Sd.Word.pad(32n, 32n, kw), Rt.Rt.u64(7, 0))}],
          [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) : Wn.Wasm.Call}:
  {==}

def SEP.host_alloc_pre.s2(
  +rem: Nat, +n: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +ms: List<&2, Mm.Wasm.Mem>, +gs: List<&2, Sx.Wasm.Value>,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +kw: Word(32n), +x: Word(64n), +cs: List<&2, Nat>
) -> {Wn.Wasm.call.go(2n+rem, n, SEP.mk_fixed(cn, pages, r),
        [Ex.Wasm.Frame{
          List.append(&2, Sx.Wasm.Instr,
            [RP.RP.c64n(3), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}},
             Sx.Wasm.Instr.local_set{1}, Sx.Wasm.Instr.local_get{1}, Sx.Wasm.Instr.call{2}],
            SEP.host_alloc_pre.tail()),
          Nil{}, 1n, [Sx.Wasm.Value.i64{x}],
          [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) ==
      Wn.Wasm.call.go(rem, 2n+n, SEP.mk_fixed(cn, pages, r),
        [Ex.Wasm.Frame{
          List.append(&2, Sx.Wasm.Instr,
            [Sx.Wasm.Instr.local_set{1}, Sx.Wasm.Instr.local_get{1}, Sx.Wasm.Instr.call{2}],
            SEP.host_alloc_pre.tail()),
          Nil{}, 1n, [Sx.Wasm.Value.i64{Sd.Word.shr_by(64n, 3n, x)}],
          [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) : Wn.Wasm.Call}:
  Equal.cong(Word(64n), Wn.Wasm.Call,
    w => Wn.Wasm.call.go(rem, 2n+n, SEP.mk_fixed(cn, pages, r),
      [Ex.Wasm.Frame{
        List.append(&2, Sx.Wasm.Instr,
          [Sx.Wasm.Instr.local_set{1}, Sx.Wasm.Instr.local_get{1}, Sx.Wasm.Instr.call{2}],
          SEP.host_alloc_pre.tail()),
        Nil{}, 1n, [Sx.Wasm.Value.i64{w}],
        [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
      Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs),
    In.Int.shr_u(64n, x, Rt.Rt.u64(3, 0)), Sd.Word.shr_by(64n, 3n, x), SEP.shr64_3(x))

def SEP.host_alloc_pre.s3(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, ms: List<&2, Mm.Wasm.Mem>, gs: List<&2, Sx.Wasm.Value>,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  +kw: Word(32n), +nw: Word(64n), +cs: List<&2, Nat>
) -> {Wn.Wasm.call.go(3n+rem, n, SEP.mk_fixed(cn, pages, r),
        [Ex.Wasm.Frame{
          List.append(&2, Sx.Wasm.Instr,
            [Sx.Wasm.Instr.local_set{1}, Sx.Wasm.Instr.local_get{1}, Sx.Wasm.Instr.call{2}],
            SEP.host_alloc_pre.tail()),
          Nil{}, 1n, [Sx.Wasm.Value.i64{nw}],
          [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) ==
      Wn.Wasm.call.pushed(Wn.Wasm.grants.call(cs, 2n),
        [SEP.rt_alloc_entry_frame(nw),
         Ex.Wasm.Frame{SEP.host_alloc_pre.tail(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits},
        List.drop(&2, Nat, cs, 1n),
        fs => st => c => Wn.Wasm.call.go(rem, 3n+n, SEP.mk_fixed(cn, pages, r), fs, st, c)) : Wn.Wasm.Call}:
  {==}

def SEP.host_alloc_pre(
  +rem: Nat, +n: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +ms: List<&2, Mm.Wasm.Mem>, +gs: List<&2, Sx.Wasm.Value>,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +kw: Word(32n), +cs: List<&2, Nat>
) -> {Wn.Wasm.call.go(9n+rem, n, SEP.mk_fixed(cn, pages, r),
        [Ex.Wasm.Frame{SEP.code_body(RP.RP.code.host_alloc()), Nil{}, 1n, Nil{},
          [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) ==
      Wn.Wasm.call.pushed(Wn.Wasm.grants.call(cs, 2n),
        [SEP.rt_alloc_entry_frame(SEP.alloc_nw(kw)), SEP.host_alloc_caller(kw)],
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits},
        List.drop(&2, Nat, cs, 1n),
        fs => st => c => Wn.Wasm.call.go(rem, 9n+n, SEP.mk_fixed(cn, pages, r), fs, st, c)) : Wn.Wasm.Call}:
  +x = Word.add(64n, Sd.Word.pad(32n, 32n, kw), Rt.Rt.u64(7, 0))
  +fx = SEP.mk_fixed(cn, pages, r)
  +st : Ex.Wasm.Store = Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}
  +e1 = SEP.host_alloc_pre.s1(5n+rem, n, cn, pages, r, ts, ms, gs, es, ds, xs, ws, bits, kw, cs)
  +e2 = SEP.host_alloc_pre.s2(3n+rem, 4n+n, cn, pages, r, ts, ms, gs, es, ds, xs, ws, bits, kw, x, cs)
  +e3 = SEP.host_alloc_pre.s3(rem, 6n+n, cn, pages, r, ts, ms, gs, es, ds, xs, ws, bits, kw, SEP.alloc_nw(kw), cs)
  Equal.trans(Wn.Wasm.Call,
    Wn.Wasm.call.go(9n+rem, n, fx,
      [Ex.Wasm.Frame{SEP.code_body(RP.RP.code.host_alloc()), Nil{}, 1n, Nil{},
        [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}], st, cs),
    Wn.Wasm.call.go(5n+rem, 4n+n, fx,
      [Ex.Wasm.Frame{
        List.append(&2, Sx.Wasm.Instr,
          [RP.RP.c64n(3), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}},
           Sx.Wasm.Instr.local_set{1}, Sx.Wasm.Instr.local_get{1}, Sx.Wasm.Instr.call{2}],
          SEP.host_alloc_pre.tail()),
        Nil{}, 1n, [Sx.Wasm.Value.i64{x}],
        [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}], st, cs),
    Wn.Wasm.call.pushed(Wn.Wasm.grants.call(cs, 2n),
      [SEP.rt_alloc_entry_frame(SEP.alloc_nw(kw)), SEP.host_alloc_caller(kw)], st,
      List.drop(&2, Nat, cs, 1n), fs => s1 => c => Wn.Wasm.call.go(rem, 9n+n, fx, fs, s1, c)),
    e1,
    Equal.trans(Wn.Wasm.Call,
      Wn.Wasm.call.go(5n+rem, 4n+n, fx,
        [Ex.Wasm.Frame{
          List.append(&2, Sx.Wasm.Instr,
            [RP.RP.c64n(3), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}},
             Sx.Wasm.Instr.local_set{1}, Sx.Wasm.Instr.local_get{1}, Sx.Wasm.Instr.call{2}],
            SEP.host_alloc_pre.tail()),
          Nil{}, 1n, [Sx.Wasm.Value.i64{x}],
          [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}], st, cs),
      Wn.Wasm.call.go(3n+rem, 6n+n, fx,
        [Ex.Wasm.Frame{
          List.append(&2, Sx.Wasm.Instr,
            [Sx.Wasm.Instr.local_set{1}, Sx.Wasm.Instr.local_get{1}, Sx.Wasm.Instr.call{2}],
            SEP.host_alloc_pre.tail()),
          Nil{}, 1n, [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}],
          [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}], st, cs),
      Wn.Wasm.call.pushed(Wn.Wasm.grants.call(cs, 2n),
        [SEP.rt_alloc_entry_frame(SEP.alloc_nw(kw)), SEP.host_alloc_caller(kw)], st,
        List.drop(&2, Nat, cs, 1n), fs => s1 => c => Wn.Wasm.call.go(rem, 9n+n, fx, fs, s1, c)),
      e2, e3))

def SEP.rt_alloc_fl_cond(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, ms: List<&2, Mm.Wasm.Mem>, gs: List<&2, Sx.Wasm.Value>,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>, +nw: Word(64n)
) -> {Wn.Wasm.call.go(6n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{SEP.rt_alloc_entry_frame(nw), callers},
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) ==
      Wn.Wasm.call.go(rem, 6n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n,
          [Sx.Wasm.Value.i32{Bool.to_u32(In.Int.is_lt_u(64n, Word.sub(64n, nw, Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)))}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.sub(64n, nw, Rt.Rt.u64(1, 0))},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) : Wn.Wasm.Call}:
  {==}

def SEP.rt_alloc_fl_false(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  s: Ex.Wasm.Store, callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>,
  +nw: Word(64n), +l1: Word(64n)
) -> {Wn.Wasm.call.go(2n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{0}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        s, cs) ==
      Wn.Wasm.call.go(rem, 2n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{SEP.rt_bump_code(), Nil{}, 1n, Nil{},
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        s, cs) : Wn.Wasm.Call}:
  {==}

def SEP.rt_alloc_fl_true_pre(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, ms: List<&2, Mm.Wasm.Mem>, gs: List<&2, Sx.Wasm.Value>,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>,
  +nw: Word(64n), +l1: Word(64n)
) -> {Wn.Wasm.call.go(8n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{1}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) ==
      Wn.Wasm.call.go(rem, 8n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          [RP.RP.load64(3, 0), Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
           Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, SEP.rt_fl_inner_if()],
          [Ex.Wasm.Label{0n, None{}, SEP.rt_bump_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i32{Ex.Wasm.u32(Word.add(64n, Rt.Rt.u64(64, 0), In.Int.shl(64n, l1, Rt.Rt.u64(3, 0))))}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.add(64n, Rt.Rt.u64(64, 0), In.Int.shl(64n, l1, Rt.Rt.u64(3, 0)))},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) : Wn.Wasm.Call}:
  {==}

def SEP.rt_alloc_fl_true_load.s1(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes, gs: List<&2, Sx.Wasm.Value>,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>,
  +nw: Word(64n), +fl_addr: Word(64n),
  hload: {Mm.Wasm.Mem.load(8n, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, Ex.Wasm.w64(Ex.Wasm.u32(fl_addr)), Word.zero(64n)) == Some{Word.zero(64n)} : Maybe<&2, Word(64n)>}
) -> {Wn.Wasm.call.go(1n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          [RP.RP.load64(3, 0), Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
           Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, SEP.rt_fl_inner_if()],
          [Ex.Wasm.Label{0n, None{}, SEP.rt_bump_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i32{Ex.Wasm.u32(fl_addr)}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{fl_addr},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        Ex.Wasm.Store{ts, [Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}], gs, es, ds, xs, ws, bits}, cs) ==
      Wn.Wasm.call.go(rem, 1n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          [Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
           Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, SEP.rt_fl_inner_if()],
          [Ex.Wasm.Label{0n, None{}, SEP.rt_bump_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i64{Word.zero(64n)}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{fl_addr},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        Ex.Wasm.Store{ts, [Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}], gs, es, ds, xs, ws, bits}, cs) : Wn.Wasm.Call}:
  +st : Ex.Wasm.Store = Ex.Wasm.Store{ts, [Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}], gs, es, ds, xs, ws, bits}
  +locs : List<&2, Sx.Wasm.Value> = [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{fl_addr}, Sx.Wasm.Value.i64{Word.zero(64n)},
    Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]
  %Equal.sym(Maybe<&2, Word(64n)>,
    Mm.Wasm.Mem.load(8n, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, Ex.Wasm.w64(Ex.Wasm.u32(fl_addr)), Word.zero(64n)),
    Some{Word.zero(64n)}, hload) :
    {Wn.Wasm.call.stepped(
      Ex.Wasm.step.plain(Ex.Wasm.loaded(64n, _, w => Sx.Wasm.Value.i64{w}, Nil{}, st),
        [Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, SEP.rt_fl_inner_if()],
        [Ex.Wasm.Label{0n, None{}, SEP.rt_bump_code(), 0n, Nil{}}], 1n, locs),
      callers, cs, 1n+n,
      fs => s1 => c => Wn.Wasm.call.go(rem, 1n+n, SEP.mk_fixed(cn, pages, r), fs, s1, c)) ==
     Wn.Wasm.call.go(rem, 1n+n, SEP.mk_fixed(cn, pages, r),
       Con{Ex.Wasm.Frame{
         [Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
          Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, SEP.rt_fl_inner_if()],
         [Ex.Wasm.Label{0n, None{}, SEP.rt_bump_code(), 0n, Nil{}}], 1n,
         [Sx.Wasm.Value.i64{Word.zero(64n)}], locs}, callers}, st, cs) : Wn.Wasm.Call}
  {==}

def SEP.rt_alloc_fl_true_load.s2(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  st: Ex.Wasm.Store, callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>,
  +nw: Word(64n), +fl_addr: Word(64n)
) -> {Wn.Wasm.call.go(3n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          [Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
           Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, SEP.rt_fl_inner_if()],
          [Ex.Wasm.Label{0n, None{}, SEP.rt_bump_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i64{Word.zero(64n)}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{fl_addr},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        st, cs) ==
      Wn.Wasm.call.go(rem, 3n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          [SEP.rt_fl_inner_if()],
          [Ex.Wasm.Label{0n, None{}, SEP.rt_bump_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i32{0}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{fl_addr},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        st, cs) : Wn.Wasm.Call}:
  {==}

def SEP.rt_alloc_fl_true_load.s3(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  st: Ex.Wasm.Store, callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>,
  +nw: Word(64n), +fl_addr: Word(64n)
) -> {Wn.Wasm.call.go(3n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          [SEP.rt_fl_inner_if()],
          [Ex.Wasm.Label{0n, None{}, SEP.rt_bump_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i32{0}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{fl_addr},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        st, cs) ==
      Wn.Wasm.call.go(rem, 3n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{SEP.rt_bump_code(), Nil{}, 1n, Nil{},
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{fl_addr},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        st, cs) : Wn.Wasm.Call}:
  {==}

def SEP.rt_alloc_fl_true_load(
  +rem: Nat, +n: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes, +gs: List<&2, Sx.Wasm.Value>,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>,
  +nw: Word(64n), +l1: Word(64n),
  hge: {U32.is_ge(p, 2) == True{} : Bool},
  hlt: {In.Int.is_lt_u(64n, l1, Rt.Rt.u64(8, 0)) == True{} : Bool},
  hfl: {SEP.is_freelist_zero(bytes) == True{} : Bool}
) -> {Wn.Wasm.call.go(7n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          [RP.RP.load64(3, 0), Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
           Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, SEP.rt_fl_inner_if()],
          [Ex.Wasm.Label{0n, None{}, SEP.rt_bump_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i32{Ex.Wasm.u32(Word.add(64n, Rt.Rt.u64(64, 0), In.Int.shl(64n, l1, Rt.Rt.u64(3, 0))))}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.add(64n, Rt.Rt.u64(64, 0), In.Int.shl(64n, l1, Rt.Rt.u64(3, 0)))},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        Ex.Wasm.Store{ts, [Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}], gs, es, ds, xs, ws, bits}, cs) ==
      Wn.Wasm.call.go(rem, 7n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{SEP.rt_bump_code(), Nil{}, 1n, Nil{},
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.add(64n, Rt.Rt.u64(64, 0), In.Int.shl(64n, l1, Rt.Rt.u64(3, 0)))},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        Ex.Wasm.Store{ts, [Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}], gs, es, ds, xs, ws, bits}, cs) : Wn.Wasm.Call}:
  +fl_addr = Word.add(64n, Rt.Rt.u64(64, 0), In.Int.shl(64n, l1, Rt.Rt.u64(3, 0)))
  +fx = SEP.mk_fixed(cn, pages, r)
  +st : Ex.Wasm.Store = Ex.Wasm.Store{ts, [Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}], gs, es, ds, xs, ws, bits}
  +locs : List<&2, Sx.Wasm.Value> = [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{fl_addr}, Sx.Wasm.Value.i64{Word.zero(64n)},
    Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]
  +e1 = SEP.rt_alloc_fl_true_load.s1(6n+rem, n, cn, pages, r, ts, p, bytes, gs, es, ds, xs, ws, bits, callers, cs, nw, fl_addr,
    SEP.mem_load64_freelist_zero(p, bytes, l1, hge, hlt, hfl))
  +e2 = SEP.rt_alloc_fl_true_load.s2(3n+rem, 1n+n, cn, pages, r, st, callers, cs, nw, fl_addr)
  +e3 = SEP.rt_alloc_fl_true_load.s3(rem, 4n+n, cn, pages, r, st, callers, cs, nw, fl_addr)
  Equal.trans(Wn.Wasm.Call,
    Wn.Wasm.call.go(7n+rem, n, fx,
      Con{Ex.Wasm.Frame{
        [RP.RP.load64(3, 0), Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
         Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, SEP.rt_fl_inner_if()],
        [Ex.Wasm.Label{0n, None{}, SEP.rt_bump_code(), 0n, Nil{}}], 1n,
        [Sx.Wasm.Value.i32{Ex.Wasm.u32(fl_addr)}], locs}, callers}, st, cs),
    Wn.Wasm.call.go(6n+rem, 1n+n, fx,
      Con{Ex.Wasm.Frame{
        [Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
         Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, SEP.rt_fl_inner_if()],
        [Ex.Wasm.Label{0n, None{}, SEP.rt_bump_code(), 0n, Nil{}}], 1n,
        [Sx.Wasm.Value.i64{Word.zero(64n)}], locs}, callers}, st, cs),
    Wn.Wasm.call.go(rem, 7n+n, fx, Con{Ex.Wasm.Frame{SEP.rt_bump_code(), Nil{}, 1n, Nil{}, locs}, callers}, st, cs),
    e1,
    Equal.trans(Wn.Wasm.Call,
      Wn.Wasm.call.go(6n+rem, 1n+n, fx,
        Con{Ex.Wasm.Frame{
          [Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
           Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, SEP.rt_fl_inner_if()],
          [Ex.Wasm.Label{0n, None{}, SEP.rt_bump_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i64{Word.zero(64n)}], locs}, callers}, st, cs),
      Wn.Wasm.call.go(3n+rem, 4n+n, fx,
        Con{Ex.Wasm.Frame{[SEP.rt_fl_inner_if()], [Ex.Wasm.Label{0n, None{}, SEP.rt_bump_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i32{0}], locs}, callers}, st, cs),
      Wn.Wasm.call.go(rem, 7n+n, fx, Con{Ex.Wasm.Frame{SEP.rt_bump_code(), Nil{}, 1n, Nil{}, locs}, callers}, st, cs),
      e2, e3))

def SEP.rt_alloc_bump_sz.s1(
  +rem: Nat, +n: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  st: Ex.Wasm.Store, +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>,
  +nw: Word(64n), +l1: Word(64n)
) -> {Wn.Wasm.call.go(4n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{SEP.rt_bump_code(), Nil{}, 1n, Nil{},
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        st, cs) ==
      Wn.Wasm.call.go(rem, 4n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          List.append(&2, Sx.Wasm.Instr,
            [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, Sx.Wasm.Instr.local_set{3}],
            SEP.rt_bump_mid_code()),
          Nil{}, 1n,
          [Sx.Wasm.Value.i64{Sd.Word.shl_by(64n, 3n, nw)}, Sx.Wasm.Value.i64{Rt.Rt.u64(8, 0)}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        st, cs) : Wn.Wasm.Call}:
  match st:
    case Ex.Wasm.Store{+ts, +ms, +gs, +es, +ds, +xs, +ws, +bits}:
      Equal.cong(Word(64n), Wn.Wasm.Call,
        w => Wn.Wasm.call.go(rem, 4n+n, SEP.mk_fixed(cn, pages, r),
          Con{Ex.Wasm.Frame{
            List.append(&2, Sx.Wasm.Instr,
              [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, Sx.Wasm.Instr.local_set{3}],
              SEP.rt_bump_mid_code()),
            Nil{}, 1n,
            [Sx.Wasm.Value.i64{w}, Sx.Wasm.Value.i64{Rt.Rt.u64(8, 0)}],
            [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
             Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
          Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs),
        In.Int.shl(64n, nw, Rt.Rt.u64(3, 0)), Sd.Word.shl_by(64n, 3n, nw), SEP.shl64_3(nw))

def SEP.rt_alloc_bump_sz.s2(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  st: Ex.Wasm.Store, callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>,
  +nw: Word(64n), +l1: Word(64n), +sh: Word(64n)
) -> {Wn.Wasm.call.go(2n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          List.append(&2, Sx.Wasm.Instr,
            [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, Sx.Wasm.Instr.local_set{3}],
            SEP.rt_bump_mid_code()),
          Nil{}, 1n,
          [Sx.Wasm.Value.i64{sh}, Sx.Wasm.Value.i64{Rt.Rt.u64(8, 0)}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        st, cs) ==
      Wn.Wasm.call.go(rem, 2n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{SEP.rt_bump_mid_code(), Nil{}, 1n, Nil{},
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.add(64n, Rt.Rt.u64(8, 0), sh)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        st, cs) : Wn.Wasm.Call}:
  match st:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}: {==}

def SEP.rt_alloc_bump_sz(
  +rem: Nat, +n: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +ms: List<&2, Mm.Wasm.Mem>, +gs: List<&2, Sx.Wasm.Value>,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>,
  +kw: Word(32n), +l1: Word(64n)
) -> {Wn.Wasm.call.go(6n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{SEP.rt_bump_code(), Nil{}, 1n, Nil{},
          [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) ==
      Wn.Wasm.call.go(rem, 6n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{SEP.rt_bump_mid_code(), Nil{}, 1n, Nil{},
          [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{SEP.alloc_sz(kw)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) : Wn.Wasm.Call}:
  +nw = SEP.alloc_nw(kw)
  +sh = Sd.Word.shl_by(64n, 3n, nw)
  +fx = SEP.mk_fixed(cn, pages, r)
  +st : Ex.Wasm.Store = Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}
  Equal.trans(Wn.Wasm.Call,
    Wn.Wasm.call.go(6n+rem, n, fx,
      Con{Ex.Wasm.Frame{SEP.rt_bump_code(), Nil{}, 1n, Nil{},
        [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
         Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers}, st, cs),
    Wn.Wasm.call.go(2n+rem, 4n+n, fx,
      Con{Ex.Wasm.Frame{
        List.append(&2, Sx.Wasm.Instr,
          [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, Sx.Wasm.Instr.local_set{3}],
          SEP.rt_bump_mid_code()),
        Nil{}, 1n, [Sx.Wasm.Value.i64{sh}, Sx.Wasm.Value.i64{Rt.Rt.u64(8, 0)}],
        [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
         Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers}, st, cs),
    Wn.Wasm.call.go(rem, 6n+n, fx,
      Con{Ex.Wasm.Frame{SEP.rt_bump_mid_code(), Nil{}, 1n, Nil{},
        [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
         Sx.Wasm.Value.i64{SEP.alloc_sz(kw)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers}, st, cs),
    SEP.rt_alloc_bump_sz.s1(2n+rem, n, cn, pages, r, st, callers, cs, nw, l1),
    SEP.rt_alloc_bump_sz.s2(rem, 4n+n, cn, pages, r, st, callers, cs, nw, l1, sh))

def SEP.rt_alloc_bump_cmp(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, m: Mm.Wasm.Mem,
  +hp: Word(64n), +hlim: Word(64n), g2: Word(64n), g3: U32,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>,
  +nw: Word(64n), +l1: Word(64n), +sz: Word(64n)
) -> {Wn.Wasm.call.go(7n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{SEP.rt_bump_mid_code(), Nil{}, 1n, Nil{},
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]}, callers},
        SEP.mk_store(ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
      Wn.Wasm.call.go(rem, 7n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{Con{SEP.rt_grow_if(), SEP.rt_finish_code()}, Nil{}, 1n,
          [Sx.Wasm.Value.i32{Bool.to_u32(In.Int.is_gt_u(64n, Word.add(64n, hp, sz), hlim))}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{Word.add(64n, hp, sz)}, Sx.Wasm.Value.i32{0}]}, callers},
        SEP.mk_store(ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) : Wn.Wasm.Call}:
  {==}

def SEP.host_alloc_ok_epilogue(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, ms: List<&2, Mm.Wasm.Mem>, gs: List<&2, Sx.Wasm.Value>,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  cs: List<&2, Nat>, +kw: Word(32n), +hp: Word(64n),
  hnz: {Sd.Word.is_zero(64n, hp) == False{} : Bool}
) -> {Wn.Wasm.call.go(9n+rem, n, SEP.mk_fixed(cn, pages, r),
        [Ex.Wasm.Frame{
          [Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
           Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.value{RP.RP.i32()}, [RP.RP.c32(4294967295)],
             [Sx.Wasm.Instr.local_get{2}, RP.RP.c64n(8), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, RP.RP.wrap()]}],
          Nil{}, 1n, [Sx.Wasm.Value.i64{hp}],
          [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) ==
      Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{Ex.Wasm.u32(Word.add(64n, hp, Rt.Rt.u64(8, 0)))}],
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs, 9n+n} : Wn.Wasm.Call}:
  %Equal.sym(Bool, Sd.Word.is_zero(64n, hp), False{}, hnz) :
    {Wn.Wasm.call.go(7n+rem, 2n+n, SEP.mk_fixed(cn, pages, r),
      [Ex.Wasm.Frame{
        [Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.value{RP.RP.i32()}, [RP.RP.c32(4294967295)],
          [Sx.Wasm.Instr.local_get{2}, RP.RP.c64n(8), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, RP.RP.wrap()]}],
        Nil{}, 1n, [Sx.Wasm.Value.i32{Bool.to_u32(_)}],
        [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{hp}]}],
      Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) ==
     Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{Ex.Wasm.u32(Word.add(64n, hp, Rt.Rt.u64(8, 0)))}],
       Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs, 9n+n} : Wn.Wasm.Call}
  {==}

def SEP.rt_alloc_nogrow_steps(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, m: Mm.Wasm.Mem,
  +hp: Word(64n), hlim: Word(64n), g2: Word(64n), g3: U32,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  cs: List<&2, Nat>, +kw: Word(32n), +l1: Word(64n), +sz: Word(64n), +new_hp: Word(64n)
) -> {Wn.Wasm.call.go(6n+rem, n, SEP.mk_fixed(cn, pages, r),
        [Ex.Wasm.Frame{Con{SEP.rt_grow_if(), SEP.rt_finish_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{0}],
          [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{0}]},
         SEP.host_alloc_caller(kw)],
        SEP.mk_store(ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
      Wn.Wasm.call.go(rem, 6n+n, SEP.mk_fixed(cn, pages, r),
        [Ex.Wasm.Frame{
          [Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
           Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.value{RP.RP.i32()}, [RP.RP.c32(4294967295)],
             [Sx.Wasm.Instr.local_get{2}, RP.RP.c64n(8), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, RP.RP.wrap()]}],
          Nil{}, 1n, [Sx.Wasm.Value.i64{hp}],
          [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        SEP.mk_store(ts, m, new_hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) : Wn.Wasm.Call}:
  {==}

def SEP.rt_alloc_grow_pre1(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, m: Mm.Wasm.Mem,
  hp: Word(64n), +hlim: Word(64n), g2: Word(64n), g3: U32,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>,
  +nw: Word(64n), +l1: Word(64n), +sz: Word(64n), +new_hp: Word(64n)
) -> {Wn.Wasm.call.go(6n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{Con{SEP.rt_grow_if(), SEP.rt_finish_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{1}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{0}]}, callers},
        SEP.mk_store(ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
      Wn.Wasm.call.go(rem, 6n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          List.append(&2, Sx.Wasm.Instr,
            [RP.RP.c64n(16), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}},
             RP.RP.wrap(), Sx.Wasm.Instr.local_tee{5}, Sx.Wasm.Instr.memory_grow{0}],
            SEP.rt_grow_after_code()),
          [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i64{Word.add(64n, Word.sub(64n, new_hp, hlim), Rt.Rt.u64(65535, 0))}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{0}]}, callers},
        SEP.mk_store(ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) : Wn.Wasm.Call}:
  {==}

def SEP.rt_alloc_grow_pre2.s1(
  +rem: Nat, +n: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  st: Ex.Wasm.Store, +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>,
  +nw: Word(64n), +l1: Word(64n), +hp: Word(64n), +sz: Word(64n), +new_hp: Word(64n), +x: Word(64n)
) -> {Wn.Wasm.call.go(2n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          List.append(&2, Sx.Wasm.Instr,
            [RP.RP.c64n(16), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}},
             RP.RP.wrap(), Sx.Wasm.Instr.local_tee{5}, Sx.Wasm.Instr.memory_grow{0}],
            SEP.rt_grow_after_code()),
          [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i64{x}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{0}]}, callers},
        st, cs) ==
      Wn.Wasm.call.go(rem, 2n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          List.append(&2, Sx.Wasm.Instr,
            [RP.RP.wrap(), Sx.Wasm.Instr.local_tee{5}, Sx.Wasm.Instr.memory_grow{0}],
            SEP.rt_grow_after_code()),
          [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i64{Sd.Word.shr_by(64n, 16n, x)}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{0}]}, callers},
        st, cs) : Wn.Wasm.Call}:
  match st:
    case Ex.Wasm.Store{+ts, +ms, +gs, +es, +ds, +xs, +ws, +bits}:
      Equal.cong(Word(64n), Wn.Wasm.Call,
        w => Wn.Wasm.call.go(rem, 2n+n, SEP.mk_fixed(cn, pages, r),
          Con{Ex.Wasm.Frame{
            List.append(&2, Sx.Wasm.Instr,
              [RP.RP.wrap(), Sx.Wasm.Instr.local_tee{5}, Sx.Wasm.Instr.memory_grow{0}],
              SEP.rt_grow_after_code()),
            [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
            [Sx.Wasm.Value.i64{w}],
            [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
             Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{0}]}, callers},
          Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs),
        In.Int.shr_u(64n, x, Rt.Rt.u64(16, 0)), Sd.Word.shr_by(64n, 16n, x), SEP.shr64_16(x))

def SEP.rt_alloc_grow_pre2.s2(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  st: Ex.Wasm.Store, callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>,
  +nw: Word(64n), +l1: Word(64n), +hp: Word(64n), +sz: Word(64n), +new_hp: Word(64n), +y: Word(64n)
) -> {Wn.Wasm.call.go(2n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          List.append(&2, Sx.Wasm.Instr,
            [RP.RP.wrap(), Sx.Wasm.Instr.local_tee{5}, Sx.Wasm.Instr.memory_grow{0}],
            SEP.rt_grow_after_code()),
          [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i64{y}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{0}]}, callers},
        st, cs) ==
      Wn.Wasm.call.go(rem, 2n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          Con{Sx.Wasm.Instr.memory_grow{0}, SEP.rt_grow_after_code()},
          [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i32{Ex.Wasm.u32(y)}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{Ex.Wasm.u32(y)}]}, callers},
        st, cs) : Wn.Wasm.Call}:
  match st:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}: {==}

def SEP.rt_alloc_grow_pre2(
  +rem: Nat, +n: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +ms: List<&2, Mm.Wasm.Mem>, +gs: List<&2, Sx.Wasm.Value>,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>,
  +nw: Word(64n), +l1: Word(64n), +hp: Word(64n), +sz: Word(64n), +new_hp: Word(64n), +hlim: Word(64n)
) -> {Wn.Wasm.call.go(4n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          List.append(&2, Sx.Wasm.Instr,
            [RP.RP.c64n(16), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}},
             RP.RP.wrap(), Sx.Wasm.Instr.local_tee{5}, Sx.Wasm.Instr.memory_grow{0}],
            SEP.rt_grow_after_code()),
          [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i64{Word.add(64n, Word.sub(64n, new_hp, hlim), Rt.Rt.u64(65535, 0))}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{0}]}, callers},
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) ==
      Wn.Wasm.call.go(rem, 4n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          Con{Sx.Wasm.Instr.memory_grow{0}, SEP.rt_grow_after_code()},
          [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i32{Ex.Wasm.u32(SEP.grow_delta64(new_hp, hlim))}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{Ex.Wasm.u32(SEP.grow_delta64(new_hp, hlim))}]}, callers},
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) : Wn.Wasm.Call}:
  +x = Word.add(64n, Word.sub(64n, new_hp, hlim), Rt.Rt.u64(65535, 0))
  +y = SEP.grow_delta64(new_hp, hlim)
  +fx = SEP.mk_fixed(cn, pages, r)
  +st : Ex.Wasm.Store = Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}
  Equal.trans(Wn.Wasm.Call,
    Wn.Wasm.call.go(4n+rem, n, fx,
      Con{Ex.Wasm.Frame{
        List.append(&2, Sx.Wasm.Instr,
          [RP.RP.c64n(16), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}},
           RP.RP.wrap(), Sx.Wasm.Instr.local_tee{5}, Sx.Wasm.Instr.memory_grow{0}],
          SEP.rt_grow_after_code()),
        [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
        [Sx.Wasm.Value.i64{x}],
        [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
         Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{0}]}, callers}, st, cs),
    Wn.Wasm.call.go(2n+rem, 2n+n, fx,
      Con{Ex.Wasm.Frame{
        List.append(&2, Sx.Wasm.Instr,
          [RP.RP.wrap(), Sx.Wasm.Instr.local_tee{5}, Sx.Wasm.Instr.memory_grow{0}],
          SEP.rt_grow_after_code()),
        [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
        [Sx.Wasm.Value.i64{y}],
        [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
         Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{0}]}, callers}, st, cs),
    Wn.Wasm.call.go(rem, 4n+n, fx,
      Con{Ex.Wasm.Frame{
        Con{Sx.Wasm.Instr.memory_grow{0}, SEP.rt_grow_after_code()},
        [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
        [Sx.Wasm.Value.i32{Ex.Wasm.u32(y)}],
        [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
         Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{Ex.Wasm.u32(y)}]}, callers}, st, cs),
    SEP.rt_alloc_grow_pre2.s1(2n+rem, n, cn, pages, r, st, callers, cs, nw, l1, hp, sz, new_hp, x),
    SEP.rt_alloc_grow_pre2.s2(rem, 2n+n, cn, pages, r, st, callers, cs, nw, l1, hp, sz, new_hp, y))

def SEP.rt_alloc_grow_fail_steps(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, ms: List<&2, Mm.Wasm.Mem>, gs: List<&2, Sx.Wasm.Value>,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  cs: List<&2, Nat>, +kw: Word(32n), +l1: Word(64n), +hp: Word(64n), +sz: Word(64n), +new_hp: Word(64n), +d: U32
) -> {Wn.Wasm.call.go(11n+rem, n, SEP.mk_fixed(cn, pages, r),
        [Ex.Wasm.Frame{
          SEP.rt_grow_after_code(),
          [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i32{4294967295}],
          [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]},
         SEP.host_alloc_caller(kw)],
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs) ==
      Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{4294967295}],
        Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs, 11n+n} : Wn.Wasm.Call}:
  {==}

def SEP.rt_alloc_grow_ok_check(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  s: Ex.Wasm.Store, callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>,
  +p: U32, +nw: Word(64n), +l1: Word(64n), +hp: Word(64n), +sz: Word(64n), +new_hp: Word(64n), +d: U32,
  hne: {U32.is_eq(p, 4294967295) == False{} : Bool}
) -> {Wn.Wasm.call.go(4n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          SEP.rt_grow_after_code(),
          [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i32{p}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]}, callers},
        s, cs) ==
      Wn.Wasm.call.go(rem, 4n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          SEP.rt_grow_post_check(),
          [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n, Nil{},
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]}, callers},
        s, cs) : Wn.Wasm.Call}:
  match p:
    case U32{+pw}:
      %Equal.sym(Bool, Cmp.is_eq(Word.cmp(32n, pw, WA.bits(4294967295))), False{}, hne) :
        {Wn.Wasm.call.go(2n+rem, 2n+n, SEP.mk_fixed(cn, pages, r),
          Con{Ex.Wasm.Frame{
            Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, [RP.RP.c64n(0), Sx.Wasm.Instr.return{}], []}, SEP.rt_grow_post_check()},
            [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
            [Sx.Wasm.Value.i32{Bool.to_u32(_)}],
            [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
             Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]}, callers},
          s, cs) ==
         Wn.Wasm.call.go(rem, 4n+n, SEP.mk_fixed(cn, pages, r),
           Con{Ex.Wasm.Frame{
             SEP.rt_grow_post_check(),
             [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n, Nil{},
             [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
              Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]}, callers},
           s, cs) : Wn.Wasm.Call}
      {==}

def SEP.rt_alloc_grow_ok_set.s1(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, m: Mm.Wasm.Mem,
  +hp: Word(64n), +hlim: Word(64n), g2: Word(64n), g3: U32,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>,
  +nw: Word(64n), +l1: Word(64n), +sz: Word(64n), +new_hp: Word(64n), d: U32
) -> {Wn.Wasm.call.go(3n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          SEP.rt_grow_post_check(),
          [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n, Nil{},
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]}, callers},
        SEP.mk_store(ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
      Wn.Wasm.call.go(rem, 3n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          [RP.RP.c64n(16), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}},
           Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, Sx.Wasm.Instr.global_set{1}],
          [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i64{Ex.Wasm.w64(d)}, Sx.Wasm.Value.i64{hlim}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]}, callers},
        SEP.mk_store(ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) : Wn.Wasm.Call}:
  match d:
    case U32{dw}: {==}

def SEP.rt_alloc_grow_ok_set.s2(
  +rem: Nat, +n: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  st: Ex.Wasm.Store, +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>,
  +nw: Word(64n), +l1: Word(64n), +hp: Word(64n), +sz: Word(64n), +new_hp: Word(64n), +d: U32,
  +hlim: Word(64n), +x: Word(64n)
) -> {Wn.Wasm.call.go(2n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          [RP.RP.c64n(16), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}},
           Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, Sx.Wasm.Instr.global_set{1}],
          [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i64{x}, Sx.Wasm.Value.i64{hlim}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]}, callers},
        st, cs) ==
      Wn.Wasm.call.go(rem, 2n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, Sx.Wasm.Instr.global_set{1}],
          [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i64{Sd.Word.shl_by(64n, 16n, x)}, Sx.Wasm.Value.i64{hlim}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]}, callers},
        st, cs) : Wn.Wasm.Call}:
  match st:
    case Ex.Wasm.Store{+ts, +ms, +gs, +es, +ds, +xs, +ws, +bits}:
      Equal.cong(Word(64n), Wn.Wasm.Call,
        w => Wn.Wasm.call.go(rem, 2n+n, SEP.mk_fixed(cn, pages, r),
          Con{Ex.Wasm.Frame{
            [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, Sx.Wasm.Instr.global_set{1}],
            [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
            [Sx.Wasm.Value.i64{w}, Sx.Wasm.Value.i64{hlim}],
            [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
             Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]}, callers},
          Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bits}, cs),
        In.Int.shl(64n, x, Rt.Rt.u64(16, 0)), Sd.Word.shl_by(64n, 16n, x), SEP.shl64_16(x))

def SEP.rt_alloc_grow_ok_set.s3(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, m: Mm.Wasm.Mem,
  +hp: Word(64n), +hlim: Word(64n), g2: Word(64n), g3: U32,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>,
  +nw: Word(64n), +l1: Word(64n), +sz: Word(64n), +new_hp: Word(64n), +d: U32, +sh: Word(64n)
) -> {Wn.Wasm.call.go(3n+rem, n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          [Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, Sx.Wasm.Instr.global_set{1}],
          [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i64{sh}, Sx.Wasm.Value.i64{hlim}],
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]}, callers},
        SEP.mk_store(ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
      Wn.Wasm.call.go(rem, 3n+n, SEP.mk_fixed(cn, pages, r),
        Con{Ex.Wasm.Frame{
          SEP.rt_finish_code(), Nil{}, 1n, Nil{},
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]}, callers},
        SEP.mk_store(ts, m, hp, Word.add(64n, hlim, sh), g2, g3, es, ds, xs, ws, bits), cs) : Wn.Wasm.Call}:
  {==}

def SEP.rt_alloc_grow_ok_set.s4(
  rem: Nat, n: Nat,
  cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed,
  ts: List<&2, Ex.Wasm.Tab>, m: Mm.Wasm.Mem,
  +hp: Word(64n), +hlim1: Word(64n), g2: Word(64n), g3: U32,
  es: List<&2, List<&2, Sx.Wasm.Value>>, ds: List<&2, List<&2, Word(8n)>>,
  xs: List<&2, Ex.Wasm.Exn>, ws: List<&2, Bool>, bits: List<&2, Bool>,
  cs: List<&2, Nat>, +kw: Word(32n), +nw: Word(64n), +l1: Word(64n), +sz: Word(64n), +new_hp: Word(64n), +d: U32
) -> {Wn.Wasm.call.go(4n+rem, n, SEP.mk_fixed(cn, pages, r),
        [Ex.Wasm.Frame{
          SEP.rt_finish_code(), Nil{}, 1n, Nil{},
          [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]},
         Ex.Wasm.Frame{SEP.host_alloc_pre.tail(), Nil{}, 1n, Nil{},
           [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        SEP.mk_store(ts, m, hp, hlim1, g2, g3, es, ds, xs, ws, bits), cs) ==
      Wn.Wasm.call.go(rem, 4n+n, SEP.mk_fixed(cn, pages, r),
        [Ex.Wasm.Frame{SEP.host_alloc_pre.tail(), Nil{}, 1n, [Sx.Wasm.Value.i64{hp}],
          [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        SEP.mk_store(ts, m, new_hp, hlim1, g2, g3, es, ds, xs, ws, bits), cs) : Wn.Wasm.Call}:
  {==}

def SEP.rt_alloc_grow_ok_set(
  +rem: Nat, +n: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +m: Mm.Wasm.Mem,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs: List<&2, Nat>, +kw: Word(32n), +l1: Word(64n), +sz: Word(64n), +new_hp: Word(64n), +d: U32
) -> {Wn.Wasm.call.go(12n+rem, n, SEP.mk_fixed(cn, pages, r),
        [Ex.Wasm.Frame{
          SEP.rt_grow_post_check(),
          [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n, Nil{},
          [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]},
         SEP.host_alloc_caller(kw)],
        SEP.mk_store(ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
      Wn.Wasm.call.go(rem, 12n+n, SEP.mk_fixed(cn, pages, r),
        [Ex.Wasm.Frame{
          [Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
           Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.value{RP.RP.i32()}, [RP.RP.c32(4294967295)],
             [Sx.Wasm.Instr.local_get{2}, RP.RP.c64n(8), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, RP.RP.wrap()]}],
          Nil{}, 1n, [Sx.Wasm.Value.i64{hp}],
          [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
        SEP.mk_store(ts, m, new_hp, Word.add(64n, hlim, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(d))), g2, g3, es, ds, xs, ws, bits), cs) : Wn.Wasm.Call}:
  +nw = SEP.alloc_nw(kw)
  +x = Ex.Wasm.w64(d)
  +sh = Sd.Word.shl_by(64n, 16n, x)
  +hlim1 = Word.add(64n, hlim, sh)
  +fx = SEP.mk_fixed(cn, pages, r)
  +st0 = SEP.mk_store(ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits)
  +st1 = SEP.mk_store(ts, m, hp, hlim1, g2, g3, es, ds, xs, ws, bits)
  +st2 = SEP.mk_store(ts, m, new_hp, hlim1, g2, g3, es, ds, xs, ws, bits)
  +locs : List<&2, Sx.Wasm.Value> = [Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]
  +c1 : List<&2, Ex.Wasm.Frame> = [SEP.host_alloc_caller(kw)]
  +e1 = SEP.rt_alloc_grow_ok_set.s1(9n+rem, n, cn, pages, r, ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits, c1, cs, nw, l1, sz, new_hp, d)
  +e2 = SEP.rt_alloc_grow_ok_set.s2(7n+rem, 3n+n, cn, pages, r, st0, c1, cs, nw, l1, hp, sz, new_hp, d, hlim, x)
  +e3 = SEP.rt_alloc_grow_ok_set.s3(4n+rem, 5n+n, cn, pages, r, ts, m, hp, hlim, g2, g3, es, ds, xs, ws, bits, c1, cs, nw, l1, sz, new_hp, d, sh)
  +e4 = SEP.rt_alloc_grow_ok_set.s4(rem, 8n+n, cn, pages, r, ts, m, hp, hlim1, g2, g3, es, ds, xs, ws, bits, cs, kw, nw, l1, sz, new_hp, d)
  Equal.trans(Wn.Wasm.Call,
    Wn.Wasm.call.go(12n+rem, n, fx, Con{Ex.Wasm.Frame{SEP.rt_grow_post_check(), [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n, Nil{}, locs}, c1}, st0, cs),
    Wn.Wasm.call.go(9n+rem, 3n+n, fx, Con{Ex.Wasm.Frame{[RP.RP.c64n(16), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, Sx.Wasm.Instr.global_set{1}], [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n, [Sx.Wasm.Value.i64{x}, Sx.Wasm.Value.i64{hlim}], locs}, c1}, st0, cs),
    Wn.Wasm.call.go(rem, 12n+n, fx, [Ex.Wasm.Frame{SEP.host_alloc_pre.tail(), Nil{}, 1n, [Sx.Wasm.Value.i64{hp}], [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}], st2, cs),
    e1,
    Equal.trans(Wn.Wasm.Call,
      Wn.Wasm.call.go(9n+rem, 3n+n, fx, Con{Ex.Wasm.Frame{[RP.RP.c64n(16), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}}, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, Sx.Wasm.Instr.global_set{1}], [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n, [Sx.Wasm.Value.i64{x}, Sx.Wasm.Value.i64{hlim}], locs}, c1}, st0, cs),
      Wn.Wasm.call.go(7n+rem, 5n+n, fx, Con{Ex.Wasm.Frame{[Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, Sx.Wasm.Instr.global_set{1}], [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n, [Sx.Wasm.Value.i64{sh}, Sx.Wasm.Value.i64{hlim}], locs}, c1}, st0, cs),
      Wn.Wasm.call.go(rem, 12n+n, fx, [Ex.Wasm.Frame{SEP.host_alloc_pre.tail(), Nil{}, 1n, [Sx.Wasm.Value.i64{hp}], [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}], st2, cs),
      e2,
      Equal.trans(Wn.Wasm.Call,
        Wn.Wasm.call.go(7n+rem, 5n+n, fx, Con{Ex.Wasm.Frame{[Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, Sx.Wasm.Instr.global_set{1}], [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n, [Sx.Wasm.Value.i64{sh}, Sx.Wasm.Value.i64{hlim}], locs}, c1}, st0, cs),
        Wn.Wasm.call.go(4n+rem, 8n+n, fx, Con{Ex.Wasm.Frame{SEP.rt_finish_code(), Nil{}, 1n, Nil{}, locs}, c1}, st1, cs),
        Wn.Wasm.call.go(rem, 12n+n, fx, [Ex.Wasm.Frame{SEP.host_alloc_pre.tail(), Nil{}, 1n, [Sx.Wasm.Value.i64{hp}], [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{nw}, Sx.Wasm.Value.i64{Word.zero(64n)}]}], st2, cs),
        e3, e4)))


# 4c. Complete `host_alloc` + `rt_alloc` Theorem under `SEP.StateInv`
# -------------------------------------------------------------------

def SEP.call_any_fuel_bounded.of(
  +f: Nat, +N: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +func: Sx.Wasm.Func, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  +X: Wn.Wasm.Call,
  hflt: {Nat.is_le(N, f) == False{} : Bool},
  hX: {Wn.Wasm.call(N, fx, q, func, args, s, cs) == X : Wn.Wasm.Call},
  hm: Or({Wn.Wasm.call(f, fx, q, func, args, s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
         {Wn.Wasm.call(f, fx, q, func, args, s, cs) == Wn.Wasm.call(N, fx, q, func, args, s, cs) : Wn.Wasm.Call})
) -> Or({Nat.is_le(N, f) == False{} : Bool} & {Wn.Wasm.call(f, fx, q, func, args, s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
        {Wn.Wasm.call(f, fx, q, func, args, s, cs) == X : Wn.Wasm.Call}):
  match hm:
    case Inl{h1}: Inl{(hflt, h1)}
    case Inr{h1}: Inr{Equal.trans(Wn.Wasm.Call, Wn.Wasm.call(f, fx, q, func, args, s, cs), Wn.Wasm.call(N, fx, q, func, args, s, cs), X, h1, hX)}

def SEP.call_any_fuel_bounded.if(
  b: Bool, +f: Nat, +N: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +func: Sx.Wasm.Func, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  +X: Wn.Wasm.Call,
  +eb: {Nat.is_le(N, f) == b : Bool},
  hX: {Wn.Wasm.call(N, fx, q, func, args, s, cs) == X : Wn.Wasm.Call},
  hnd: {SEP.call_is_nd(X) == False{} : Bool}
) -> Or({Nat.is_le(N, f) == False{} : Bool} & {Wn.Wasm.call(f, fx, q, func, args, s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
        {Wn.Wasm.call(f, fx, q, func, args, s, cs) == X : Wn.Wasm.Call}):
  match b:
    case True{}: Inr{SEP.call_enough_fuel(f, N, fx, q, func, args, s, cs, X, hX, hnd, eb)}
    case False{}:
      SEP.call_any_fuel_bounded.of(f, N, fx, q, func, args, s, cs, X, eb, hX,
        SEP.call_mono(f, N, fx, q, func, args, s, cs, SEP.le_total_false(N, f, eb)))

def SEP.call_any_fuel_bounded(
  +f: Nat, +N: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +func: Sx.Wasm.Func, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  +X: Wn.Wasm.Call,
  hX: {Wn.Wasm.call(N, fx, q, func, args, s, cs) == X : Wn.Wasm.Call},
  hnd: {SEP.call_is_nd(X) == False{} : Bool}
) -> Or({Nat.is_le(N, f) == False{} : Bool} & {Wn.Wasm.call(f, fx, q, func, args, s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
        {Wn.Wasm.call(f, fx, q, func, args, s, cs) == X : Wn.Wasm.Call}):
  SEP.call_any_fuel_bounded.if(Nat.is_le(N, f), f, N, fx, q, func, args, s, cs, X, {==}, hX, hnd)

type SEP.AllocCallRes<c: Wn.Wasm.Call, kw: Word(32n), prev: List<&2, Word(8n)>> is Data:
  SEP.AllocCallRes.ok{
    +p2: U32, +bytes: Mm.Wasm.Bytes, +hp0: Word(64n), +new_hp: Word(64n), +new_hlim: Word(64n),
    +g2: Word(64n), +g3: U32,
    +ts: List<&2, Ex.Wasm.Tab>, +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
    +xs: List<&2, Ex.Wasm.Exn>, +ws2: List<&2, Bool>, +bits: List<&2, Bool>,
    +cs2: List<&2, Nat>, +used: Nat, +ret_a: U32, +prev_ptr: U32, +prev_len: U32,
    hc: {c == Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{ret_a}],
          SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p2), None{}, bytes}, new_hp, new_hlim, g2, g3, es, ds, xs, ws2, bits),
          cs2, used} : Wn.Wasm.Call},
    hused_le: {Nat.is_le(used, 80n) == True{} : Bool},
    hne_neg1: {U32.is_eq(ret_a, 4294967295) == False{} : Bool},
    hret_eq: {ret_a == Ex.Wasm.u32(Word.add(64n, hp0, Rt.Rt.u64(8, 0))) : U32},
    hhp0_f33: {SEP.fits_bits(33n, 64n, hp0) == True{} : Bool},
    hhp0_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp0)) == True{} : Bool},
    hspan: {Nat.is_le(Nat.add(Nat.add(Word.to_nat(64n, hp0), 8n), Word.to_nat(32n, kw)), Word.to_nat(64n, new_hp)) == True{} : Bool},
    hp2_ge2: {U32.is_ge(p2, 2) == True{} : Bool},
    hp2_le65536: {U32.is_le(p2, 65536) == True{} : Bool},
    hhlim_eq: {Word.to_nat(64n, new_hlim) == SEP.w.dn(16n, U32.to_nat(p2)) : Nat},
    hhlim_f33: {SEP.fits_bits(33n, 64n, new_hlim) == True{} : Bool},
    hnh_f33: {SEP.fits_bits(33n, 64n, new_hp) == True{} : Bool},
    hnh_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, new_hp)) == True{} : Bool},
    hnh_le_lim: {Nat.is_le(Word.to_nat(64n, new_hp), Word.to_nat(64n, new_hlim)) == True{} : Bool},
    hnh_al8: {SEP.is_aligned8(new_hp) == True{} : Bool},
    hfl: {SEP.is_freelist_zero(bytes) == True{} : Bool},
    hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
    hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
    hprev_len: {List.length(&2, Word(8n), prev) == U32.to_nat(prev_len) : Nat},
    hprev_bd_hp0: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), Word.to_nat(64n, hp0)) == True{} : Bool},
    hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>}
  }
  SEP.AllocCallRes.oom{
    +s2: Ex.Wasm.Store, +cs2: List<&2, Nat>, +used: Nat,
    hc: {c == Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{4294967295}], s2, cs2, used} : Wn.Wasm.Call}
  }
  SEP.AllocCallRes.oos{
    +s2: Ex.Wasm.Store, +cs2: List<&2, Nat>,
    hc: {c == Wn.Wasm.Call.out_of_stack{s2, cs2} : Wn.Wasm.Call}
  }

def SEP.alloc_res_rewrite(+c1: Wn.Wasm.Call, +c2: Wn.Wasm.Call, +kw: Word(32n), +prev: List<&2, Word(8n)>,
  heq: {c1 == c2 : Wn.Wasm.Call},
  res: SEP.AllocCallRes<c2, kw, prev>
) -> SEP.AllocCallRes<c1, kw, prev>:
  %Equal.sym(Wn.Wasm.Call, c1, c2, heq) : SEP.AllocCallRes<_, kw, prev>
  res

def SEP.alloc_span_lemma(
  +hp: Word(64n), +kw: Word(32n),
  hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool}
) -> {Nat.is_le(Nat.add(Nat.add(Word.to_nat(64n, hp), 8n), Word.to_nat(32n, kw)), Word.to_nat(64n, Word.add(64n, hp, SEP.alloc_sz(kw)))) == True{} : Bool}:
  %Equal.sym(Nat, Word.to_nat(64n, Word.add(64n, hp, SEP.alloc_sz(kw))), Nat.add(Word.to_nat(64n, hp), Word.to_nat(64n, SEP.alloc_sz(kw))),
    SEP.newhp_nat(hp, kw, hhp_f33)) :
    {Nat.is_le(Nat.add(Nat.add(Word.to_nat(64n, hp), 8n), Word.to_nat(32n, kw)), _) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(Nat.add(Word.to_nat(64n, hp), 8n), Word.to_nat(32n, kw)),
    Nat.add(Word.to_nat(64n, hp), Nat.add(8n, Word.to_nat(32n, kw))),
    WA.add.assoc(Word.to_nat(64n, hp), 8n, Word.to_nat(32n, kw))) :
    {Nat.is_le(_, Nat.add(Word.to_nat(64n, hp), Word.to_nat(64n, SEP.alloc_sz(kw)))) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_le(Nat.add(Word.to_nat(64n, hp), Nat.add(8n, Word.to_nat(32n, kw))), Nat.add(Word.to_nat(64n, hp), Word.to_nat(64n, SEP.alloc_sz(kw)))),
    Nat.is_le(Nat.add(8n, Word.to_nat(32n, kw)), Word.to_nat(64n, SEP.alloc_sz(kw))),
    SEP.w.add.le(Word.to_nat(64n, hp), Nat.add(8n, Word.to_nat(32n, kw)), Word.to_nat(64n, SEP.alloc_sz(kw)))) : {_ == True{} : Bool}
  SEP.alloc_sz_ge(kw)

def SEP.alloc_f33_of_le_p(
  +p: U32, +w: Word(64n),
  hp_le65536: {U32.is_le(p, 65536) == True{} : Bool},
  hw_le: {Nat.is_le(Word.to_nat(64n, w), SEP.w.dn(16n, U32.to_nat(p))) == True{} : Bool}
) -> {SEP.fits_bits(33n, 64n, w) == True{} : Bool}:
  SEP.with_two32({SEP.fits_bits(33n, 64n, w) == True{} : Bool}, +T => h1 => h2 =>
    SEP.fits33_of_le_T(T, h1, w,
      SEP.le_trans(Word.to_nat(64n, w), SEP.w.dn(16n, U32.to_nat(p)), T, hw_le,
        (%h2 : {Nat.is_le(SEP.w.dn(16n, U32.to_nat(p)), _) == True{} : Bool}
         SEP.dn_le(16n, U32.to_nat(p), U32.to_nat(65536),
           Equal.trans(Bool, Nat.is_le(U32.to_nat(p), U32.to_nat(65536)), U32.is_le(p, 65536), True{},
             Equal.sym(Bool, U32.is_le(p, 65536), Nat.is_le(U32.to_nat(p), U32.to_nat(65536)), SEP.w.u32.le(p, 65536)), hp_le65536))))))

def SEP.fst(-A: Data, -B: Data, p: A & B) -> A:
  (a, _) = p
  a

def SEP.snd(-A: Data, -B: Data, p: A & B) -> B:
  (_, b) = p
  b

# Grow branch (starts at memory.grow 0 with 26n+rem fuel, n <= 53n)
def SEP.rt_alloc_grow_branch.done(
  ok: Bool,
  +rem: Nat, +n: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws_after: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n), +l1: Word(64n),
  +prev: List<&2, Word(8n)>, +prev_ptr: U32, +prev_len: U32,
  +in_lim: Bool,
  hok_imp: {ok == True{} : Bool} -> {in_lim == True{} : Bool},
  +hin_eq: {(U32.is_ge(U32.add(p, Ex.Wasm.u32(SEP.grow_delta64(Word.add(64n, hp, SEP.alloc_sz(kw)), hlim))), p) &&
             U32.is_le(U32.add(p, Ex.Wasm.u32(SEP.grow_delta64(Word.add(64n, hp, SEP.alloc_sz(kw)), hlim))), Ex.Wasm.limit32(pages, None{}))) == in_lim : Bool},
  +hn_le: {Nat.is_le(n, 53n) == True{} : Bool},
  +hp_ge2: {U32.is_ge(p, 2) == True{} : Bool},
  +hp_le65536: {U32.is_le(p, 65536) == True{} : Bool},
  +hhlim_eq: {Word.to_nat(64n, hlim) == SEP.w.dn(16n, U32.to_nat(p)) : Nat},
  +hhlim_f33: {SEP.fits_bits(33n, 64n, hlim) == True{} : Bool},
  +hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool},
  +hhp_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp)) == True{} : Bool},
  +hhp_al8: {SEP.is_aligned8(hp) == True{} : Bool},
  +hfl: {SEP.is_freelist_zero(bytes) == True{} : Bool},
  +hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
  +hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
  +hprev_len: {List.length(&2, Word(8n), prev) == U32.to_nat(prev_len) : Nat},
  +hprev_bd: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), Word.to_nat(64n, hp)) == True{} : Bool},
  +hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>},
  +hgt: {In.Int.is_gt_u(64n, Word.add(64n, hp, SEP.alloc_sz(kw)), hlim) == True{} : Bool}
) -> SEP.AllocCallRes<
  Wn.Wasm.call.stepped(
    Ex.Wasm.step.plain(
      Ex.Wasm.grow32.done((ok, SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws_after, bits)),
        0, p, U32.add(p, Ex.Wasm.u32(SEP.grow_delta64(Word.add(64n, hp, SEP.alloc_sz(kw)), hlim))), None{}, bytes, Nil{}),
      SEP.rt_grow_after_code(), [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
      [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
       Sx.Wasm.Value.i64{SEP.alloc_sz(kw)}, Sx.Wasm.Value.i64{Word.add(64n, hp, SEP.alloc_sz(kw))},
       Sx.Wasm.Value.i32{Ex.Wasm.u32(SEP.grow_delta64(Word.add(64n, hp, SEP.alloc_sz(kw)), hlim))}]),
    [SEP.host_alloc_caller(kw)], cs2, 1n+n,
    fs => st => c => Wn.Wasm.call.go(25n+rem, 1n+n, SEP.mk_fixed(cn, pages, r), fs, st, c)),
  kw, prev>:
  match ok:
    case False{}:
      +sz = SEP.alloc_sz(kw)
      +new_hp = Word.add(64n, hp, sz)
      +d = Ex.Wasm.u32(SEP.grow_delta64(new_hp, hlim))
      +s_fail = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws_after, bits)
      +gs0 : List<&2, Sx.Wasm.Value> = [Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{hlim}, Sx.Wasm.Value.i64{g2}, Sx.Wasm.Value.i32{g3}]
      SEP.AllocCallRes.oom{s_fail, cs2, 12n+n,
        SEP.rt_alloc_grow_fail_steps(14n+rem, 1n+n, cn, pages, r, ts, [Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}], gs0, es, ds, xs, ws_after, bits, cs2, kw, l1, hp, sz, new_hp, d)}
    case True{}:
      +sz = SEP.alloc_sz(kw)
      +new_hp = Word.add(64n, hp, sz)
      +d = Ex.Wasm.u32(SEP.grow_delta64(new_hp, hlim))
      +new_p = U32.add(p, d)
      +new_hlim = Word.add(64n, hlim, Sd.Word.shl_by(64n, 16n, Ex.Wasm.w64(d)))
      +ret_a = Ex.Wasm.u32(Word.add(64n, hp, Rt.Rt.u64(8, 0)))
      +fx = SEP.mk_fixed(cn, pages, r)
      +m_new : Mm.Wasm.Mem = Mm.Wasm.Mem{False{}, Ex.Wasm.w64(new_p), None{}, bytes}
      +s_mid = SEP.mk_store(ts, m_new, hp, hlim, g2, g3, es, ds, xs, ws_after, bits)
      +s_out = SEP.mk_store(ts, m_new, new_hp, new_hlim, g2, g3, es, ds, xs, ws_after, bits)
      +gs_out : List<&2, Sx.Wasm.Value> = [Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i64{new_hlim}, Sx.Wasm.Value.i64{g2}, Sx.Wasm.Value.i32{g3}]
      +hin_true : {(U32.is_ge(new_p, p) && U32.is_le(new_p, Ex.Wasm.limit32(pages, None{}))) == True{} : Bool} =
        Equal.trans(Bool, U32.is_ge(new_p, p) && U32.is_le(new_p, Ex.Wasm.limit32(pages, None{})), in_lim, True{}, hin_eq, hok_imp({==}))
      +hnewp_gep = SEP.and_l(U32.is_ge(new_p, p), U32.is_le(new_p, Ex.Wasm.limit32(pages, None{})), hin_true)
      +hnewp_lelim = SEP.and_r(U32.is_ge(new_p, p), U32.is_le(new_p, Ex.Wasm.limit32(pages, None{})), hin_true)
      +hnewp_ge2 = SEP.u32_ge_of_ge_le(new_p, p, 2, hnewp_gep, hp_ge2)
      +hnewp_le65536 = SEP.u32_le_trans(new_p, Ex.Wasm.limit32(pages, None{}), 65536, hnewp_lelim, SEP.limit32_le_65536(pages))
      +hnh_f35 = SEP.newhp_fits(hp, kw, hhp_f33)
      +hnew_hlim_eq = SEP.fst({Word.to_nat(64n, new_hlim) == SEP.w.dn(16n, U32.to_nat(new_p)) : Nat},
        {Nat.is_le(Word.to_nat(64n, new_hp), Word.to_nat(64n, new_hlim)) == True{} : Bool},
        SEP.grow_new_hlim_spec(p, hlim, new_hp, hp_le65536, hhlim_eq, hhlim_f33, hnh_f35, hgt))
      +hnh_le_lim = SEP.snd({Word.to_nat(64n, new_hlim) == SEP.w.dn(16n, U32.to_nat(new_p)) : Nat},
        {Nat.is_le(Word.to_nat(64n, new_hp), Word.to_nat(64n, new_hlim)) == True{} : Bool},
        SEP.grow_new_hlim_spec(p, hlim, new_hp, hp_le65536, hhlim_eq, hhlim_f33, hnh_f35, hgt))
      +hnew_hlim_f33 = SEP.alloc_f33_of_le_p(new_p, new_hlim, hnewp_le65536,
        (%Equal.sym(Nat, Word.to_nat(64n, new_hlim), SEP.w.dn(16n, U32.to_nat(new_p)), hnew_hlim_eq) : {Nat.is_le(_, SEP.w.dn(16n, U32.to_nat(new_p))) == True{} : Bool}
         SEP.le_refl(SEP.w.dn(16n, U32.to_nat(new_p)))))
      +hnh_f33 = SEP.alloc_f33_of_le_p(new_p, new_hp, hnewp_le65536,
        (%hnew_hlim_eq : {Nat.is_le(Word.to_nat(64n, new_hp), _) == True{} : Bool}
         hnh_le_lim))
      +hnh_ge64k = SEP.le_trans(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp), Word.to_nat(64n, new_hp), hhp_ge64k,
        (%Equal.sym(Nat, Word.to_nat(64n, new_hp), Nat.add(Word.to_nat(64n, hp), Word.to_nat(64n, sz)), SEP.newhp_nat(hp, kw, hhp_f33)) :
           {Nat.is_le(Word.to_nat(64n, hp), _) == True{} : Bool}
         SEP.le_add_r(Word.to_nat(64n, hp), Word.to_nat(64n, sz))))
      +hnh_al8 = SEP.aligned8_add(hp, sz, hhp_al8, SEP.alloc_sz_al8(kw))
      +hne_neg1 = SEP.aligned8_wrap_ne_neg1(Word.add(64n, hp, Rt.Rt.u64(8, 0)), SEP.aligned8_add(hp, Rt.Rt.u64(8, 0), hhp_al8, {==}))
      +hused_le : {Nat.is_le(26n+n, 80n) == True{} : Bool} =
        (%WA.add.comm(n, 26n) : {Nat.is_le(_, 80n) == True{} : Bool}
         SEP.le_trans(Nat.add(n, 26n), Nat.add(53n, 26n), 80n, SEP.add_le_l(n, 53n, 26n, hn_le), {==}))
      +e1 = SEP.rt_alloc_grow_ok_check(21n+rem, 1n+n, cn, pages, r, s_mid, [SEP.host_alloc_caller(kw)], cs2, p, SEP.alloc_nw(kw), l1, hp, sz, new_hp, d, SEP.u32_ne_neg1_of_le65536(p, hp_le65536))
      +e2 = SEP.rt_alloc_grow_ok_set(9n+rem, 5n+n, cn, pages, r, ts, m_new, hp, hlim, g2, g3, es, ds, xs, ws_after, bits, cs2, kw, l1, sz, new_hp, d)
      +e3 = SEP.host_alloc_ok_epilogue(rem, 17n+n, cn, pages, r, ts, [m_new], gs_out, es, ds, xs, ws_after, bits, cs2, kw, hp, SEP.hp_is_zero_false(hp, hhp_ge64k))
      +hc = Equal.trans(Wn.Wasm.Call,
        Wn.Wasm.call.go(25n+rem, 1n+n, fx,
          [Ex.Wasm.Frame{SEP.rt_grow_after_code(), [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n, [Sx.Wasm.Value.i32{p}],
            [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]},
           SEP.host_alloc_caller(kw)], s_mid, cs2),
        Wn.Wasm.call.go(21n+rem, 5n+n, fx,
          [Ex.Wasm.Frame{SEP.rt_grow_post_check(), [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n, Nil{},
            [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]},
           SEP.host_alloc_caller(kw)], s_mid, cs2),
        Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{ret_a}], s_out, cs2, 26n+n},
        e1,
        Equal.trans(Wn.Wasm.Call,
          Wn.Wasm.call.go(21n+rem, 5n+n, fx,
            [Ex.Wasm.Frame{SEP.rt_grow_post_check(), [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n, Nil{},
              [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{d}]},
             SEP.host_alloc_caller(kw)], s_mid, cs2),
          Wn.Wasm.call.go(9n+rem, 17n+n, fx,
            [Ex.Wasm.Frame{
              [Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
               Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.value{RP.RP.i32()}, [RP.RP.c32(4294967295)],
                 [Sx.Wasm.Instr.local_get{2}, RP.RP.c64n(8), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, RP.RP.wrap()]}],
              Nil{}, 1n, [Sx.Wasm.Value.i64{hp}],
              [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
            s_out, cs2),
          Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{ret_a}], s_out, cs2, 26n+n},
          e2, e3))
      SEP.AllocCallRes.ok{new_p, bytes, hp, new_hp, new_hlim, g2, g3, ts, es, ds, xs, ws_after, bits, cs2, 26n+n, ret_a, prev_ptr, prev_len,
        hc, hused_le, hne_neg1, {==}, hhp_f33, hhp_ge64k, SEP.alloc_span_lemma(hp, kw, hhp_f33),
        hnewp_ge2, hnewp_le65536, hnew_hlim_eq, hnew_hlim_f33, hnh_f33, hnh_ge64k, hnh_le_lim, hnh_al8,
        hfl, hr0, hr4, hprev_len, hprev_bd, hprev_eq}

def SEP.rt_alloc_grow_branch.if(
  in_lim: Bool,
  +rem: Nat, +n: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n), +l1: Word(64n),
  +prev: List<&2, Word(8n)>, +prev_ptr: U32, +prev_len: U32,
  +hin_eq: {(U32.is_ge(U32.add(p, Ex.Wasm.u32(SEP.grow_delta64(Word.add(64n, hp, SEP.alloc_sz(kw)), hlim))), p) &&
             U32.is_le(U32.add(p, Ex.Wasm.u32(SEP.grow_delta64(Word.add(64n, hp, SEP.alloc_sz(kw)), hlim))), Ex.Wasm.limit32(pages, None{}))) == in_lim : Bool},
  +hn_le: {Nat.is_le(n, 53n) == True{} : Bool},
  +hp_ge2: {U32.is_ge(p, 2) == True{} : Bool},
  +hp_le65536: {U32.is_le(p, 65536) == True{} : Bool},
  +hhlim_eq: {Word.to_nat(64n, hlim) == SEP.w.dn(16n, U32.to_nat(p)) : Nat},
  +hhlim_f33: {SEP.fits_bits(33n, 64n, hlim) == True{} : Bool},
  +hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool},
  +hhp_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp)) == True{} : Bool},
  +hhp_al8: {SEP.is_aligned8(hp) == True{} : Bool},
  +hfl: {SEP.is_freelist_zero(bytes) == True{} : Bool},
  +hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
  +hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
  +hprev_len: {List.length(&2, Word(8n), prev) == U32.to_nat(prev_len) : Nat},
  +hprev_bd: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), Word.to_nat(64n, hp)) == True{} : Bool},
  +hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>},
  +hgt: {In.Int.is_gt_u(64n, Word.add(64n, hp, SEP.alloc_sz(kw)), hlim) == True{} : Bool}
) -> SEP.AllocCallRes<
  Wn.Wasm.call.stepped(
    Ex.Wasm.step.plain(
      Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(in_lim, SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits)),
        0, p, U32.add(p, Ex.Wasm.u32(SEP.grow_delta64(Word.add(64n, hp, SEP.alloc_sz(kw)), hlim))), None{}, bytes, Nil{}),
      SEP.rt_grow_after_code(), [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
      [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
       Sx.Wasm.Value.i64{SEP.alloc_sz(kw)}, Sx.Wasm.Value.i64{Word.add(64n, hp, SEP.alloc_sz(kw))},
       Sx.Wasm.Value.i32{Ex.Wasm.u32(SEP.grow_delta64(Word.add(64n, hp, SEP.alloc_sz(kw)), hlim))}]),
    [SEP.host_alloc_caller(kw)], cs2, 1n+n,
    fs => st => c => Wn.Wasm.call.go(25n+rem, 1n+n, SEP.mk_fixed(cn, pages, r), fs, st, c)),
  kw, prev>:
  match in_lim:
    case False{}:
      SEP.rt_alloc_grow_branch.done(False{}, rem, n, cn, pages, r, ts, p, bytes, hp, hlim, g2, g3, es, ds, xs, ws, bits, cs2, kw, l1,
        prev, prev_ptr, prev_len, False{}, h => h, hin_eq, hn_le, hp_ge2, hp_le65536, hhlim_eq, hhlim_f33, hhp_f33, hhp_ge64k, hhp_al8, hfl, hr0, hr4, hprev_len, hprev_bd, hprev_eq, hgt)
    case True{}:
      SEP.rt_alloc_grow_branch.done(Ex.Wasm.grants(ws), rem, n, cn, pages, r, ts, p, bytes, hp, hlim, g2, g3, es, ds, xs, List.drop(&2, Bool, ws, 1n), bits, cs2, kw, l1,
        prev, prev_ptr, prev_len, True{}, _ => {==}, hin_eq, hn_le, hp_ge2, hp_le65536, hhlim_eq, hhlim_f33, hhp_f33, hhp_ge64k, hhp_al8, hfl, hr0, hr4, hprev_len, hprev_bd, hprev_eq, hgt)

def SEP.rt_alloc_grow_branch(
  +rem: Nat, +n: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n), +l1: Word(64n),
  +prev: List<&2, Word(8n)>, +prev_ptr: U32, +prev_len: U32,
  +hn_le: {Nat.is_le(n, 53n) == True{} : Bool},
  +hp_ge2: {U32.is_ge(p, 2) == True{} : Bool},
  +hp_le65536: {U32.is_le(p, 65536) == True{} : Bool},
  +hhlim_eq: {Word.to_nat(64n, hlim) == SEP.w.dn(16n, U32.to_nat(p)) : Nat},
  +hhlim_f33: {SEP.fits_bits(33n, 64n, hlim) == True{} : Bool},
  +hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool},
  +hhp_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp)) == True{} : Bool},
  +hhp_al8: {SEP.is_aligned8(hp) == True{} : Bool},
  +hfl: {SEP.is_freelist_zero(bytes) == True{} : Bool},
  +hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
  +hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
  +hprev_len: {List.length(&2, Word(8n), prev) == U32.to_nat(prev_len) : Nat},
  +hprev_bd: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), Word.to_nat(64n, hp)) == True{} : Bool},
  +hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>},
  +hgt: {In.Int.is_gt_u(64n, Word.add(64n, hp, SEP.alloc_sz(kw)), hlim) == True{} : Bool}
) -> SEP.AllocCallRes<
  Wn.Wasm.call.go(26n+rem, n, SEP.mk_fixed(cn, pages, r),
    [Ex.Wasm.Frame{
      Con{Sx.Wasm.Instr.memory_grow{0}, SEP.rt_grow_after_code()},
      [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
      [Sx.Wasm.Value.i32{Ex.Wasm.u32(SEP.grow_delta64(Word.add(64n, hp, SEP.alloc_sz(kw)), hlim))}],
      [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
       Sx.Wasm.Value.i64{SEP.alloc_sz(kw)}, Sx.Wasm.Value.i64{Word.add(64n, hp, SEP.alloc_sz(kw))},
       Sx.Wasm.Value.i32{Ex.Wasm.u32(SEP.grow_delta64(Word.add(64n, hp, SEP.alloc_sz(kw)), hlim))}]},
     SEP.host_alloc_caller(kw)],
    SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs2),
  kw, prev>:
  +d = Ex.Wasm.u32(SEP.grow_delta64(Word.add(64n, hp, SEP.alloc_sz(kw)), hlim))
  +in_lim = U32.is_ge(U32.add(p, d), p) && U32.is_le(U32.add(p, d), Ex.Wasm.limit32(pages, None{}))
  %Equal.sym(U32, Ex.Wasm.u32(Ex.Wasm.w64(p)), p, SEP.u32_w64_round(p)) :
    SEP.AllocCallRes<
      Wn.Wasm.call.stepped(
        Ex.Wasm.step.plain(
          Ex.Wasm.grow32(0, _, Ex.Wasm.limit32(pages, None{}), None{}, bytes, d, Nil{},
            SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits)),
          SEP.rt_grow_after_code(), [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
          [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
           Sx.Wasm.Value.i64{SEP.alloc_sz(kw)}, Sx.Wasm.Value.i64{Word.add(64n, hp, SEP.alloc_sz(kw))}, Sx.Wasm.Value.i32{d}]),
        [SEP.host_alloc_caller(kw)], cs2, 1n+n,
        fs => st => c => Wn.Wasm.call.go(25n+rem, 1n+n, SEP.mk_fixed(cn, pages, r), fs, st, c)),
      kw, prev>
  SEP.rt_alloc_grow_branch.if(in_lim, rem, n, cn, pages, r, ts, p, bytes, hp, hlim, g2, g3, es, ds, xs, ws, bits, cs2, kw, l1,
    prev, prev_ptr, prev_len, {==}, hn_le, hp_ge2, hp_le65536, hhlim_eq, hhlim_f33, hhp_f33, hhp_ge64k, hhp_al8, hfl, hr0, hr4, hprev_len, hprev_bd, hprev_eq, hgt)

# Bump phase (starts at SEP.rt_bump_code() with 49n+rem fuel, n <= 30n)
def SEP.rt_alloc_bump_spec.if(
  need_grow: Bool,
  +rem: Nat, +n: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n), +l1: Word(64n),
  +prev: List<&2, Word(8n)>, +prev_ptr: U32, +prev_len: U32,
  +eng: {In.Int.is_gt_u(64n, Word.add(64n, hp, SEP.alloc_sz(kw)), hlim) == need_grow : Bool},
  +hn_le: {Nat.is_le(n, 30n) == True{} : Bool},
  +hp_ge2: {U32.is_ge(p, 2) == True{} : Bool},
  +hp_le65536: {U32.is_le(p, 65536) == True{} : Bool},
  +hhlim_eq: {Word.to_nat(64n, hlim) == SEP.w.dn(16n, U32.to_nat(p)) : Nat},
  +hhlim_f33: {SEP.fits_bits(33n, 64n, hlim) == True{} : Bool},
  +hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool},
  +hhp_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp)) == True{} : Bool},
  +hhp_al8: {SEP.is_aligned8(hp) == True{} : Bool},
  +hfl: {SEP.is_freelist_zero(bytes) == True{} : Bool},
  +hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
  +hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
  +hprev_len: {List.length(&2, Word(8n), prev) == U32.to_nat(prev_len) : Nat},
  +hprev_bd: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), Word.to_nat(64n, hp)) == True{} : Bool},
  +hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>}
) -> SEP.AllocCallRes<
  Wn.Wasm.call.go(36n+rem, 13n+n, SEP.mk_fixed(cn, pages, r),
    [Ex.Wasm.Frame{Con{SEP.rt_grow_if(), SEP.rt_finish_code()}, Nil{}, 1n,
      [Sx.Wasm.Value.i32{Bool.to_u32(need_grow)}],
      [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp},
       Sx.Wasm.Value.i64{SEP.alloc_sz(kw)}, Sx.Wasm.Value.i64{Word.add(64n, hp, SEP.alloc_sz(kw))}, Sx.Wasm.Value.i32{0}]},
     SEP.host_alloc_caller(kw)],
    SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs2),
  kw, prev>:
  match need_grow:
    case False{}:
      +sz = SEP.alloc_sz(kw)
      +new_hp = Word.add(64n, hp, sz)
      +ret_a = Ex.Wasm.u32(Word.add(64n, hp, Rt.Rt.u64(8, 0)))
      +fx = SEP.mk_fixed(cn, pages, r)
      +m0 : Mm.Wasm.Mem = Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}
      +s0 = SEP.mk_store(ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits)
      +s_out = SEP.mk_store(ts, m0, new_hp, hlim, g2, g3, es, ds, xs, ws, bits)
      +gs_out : List<&2, Sx.Wasm.Value> = [Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i64{hlim}, Sx.Wasm.Value.i64{g2}, Sx.Wasm.Value.i32{g3}]
      +hnh_le_lim : {Nat.is_le(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)) == True{} : Bool} =
        SEP.ngt_to_le(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim),
          (%Equal.sym(Cmp, Nat.cmp(Word.to_nat(64n, new_hp), Word.to_nat(64n, hlim)), Word.cmp(64n, new_hp, hlim), WA.cmp.nat(64n, new_hp, hlim)) :
             {Cmp.is_gt(_) == False{} : Bool}; eng))
      +hnh_f33 = SEP.alloc_f33_of_le_p(p, new_hp, hp_le65536,
        (%hhlim_eq : {Nat.is_le(Word.to_nat(64n, new_hp), _) == True{} : Bool}
         hnh_le_lim))
      +hnh_ge64k = SEP.le_trans(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp), Word.to_nat(64n, new_hp), hhp_ge64k,
        (%Equal.sym(Nat, Word.to_nat(64n, new_hp), Nat.add(Word.to_nat(64n, hp), Word.to_nat(64n, sz)), SEP.newhp_nat(hp, kw, hhp_f33)) :
           {Nat.is_le(Word.to_nat(64n, hp), _) == True{} : Bool}
         SEP.le_add_r(Word.to_nat(64n, hp), Word.to_nat(64n, sz))))
      +hnh_al8 = SEP.aligned8_add(hp, sz, hhp_al8, SEP.alloc_sz_al8(kw))
      +hne_neg1 = SEP.aligned8_wrap_ne_neg1(Word.add(64n, hp, Rt.Rt.u64(8, 0)), SEP.aligned8_add(hp, Rt.Rt.u64(8, 0), hhp_al8, {==}))
      +hused_le : {Nat.is_le(28n+n, 80n) == True{} : Bool} =
        (%WA.add.comm(n, 28n) : {Nat.is_le(_, 80n) == True{} : Bool}
         SEP.le_trans(Nat.add(n, 28n), Nat.add(30n, 28n), 80n, SEP.add_le_l(n, 30n, 28n, hn_le), {==}))
      +e1 = SEP.rt_alloc_nogrow_steps(30n+rem, 13n+n, cn, pages, r, ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits, cs2, kw, l1, sz, new_hp)
      +e2 = SEP.host_alloc_ok_epilogue(21n+rem, 19n+n, cn, pages, r, ts, [m0], gs_out, es, ds, xs, ws, bits, cs2, kw, hp, SEP.hp_is_zero_false(hp, hhp_ge64k))
      +hc = Equal.trans(Wn.Wasm.Call,
        Wn.Wasm.call.go(36n+rem, 13n+n, fx,
          [Ex.Wasm.Frame{Con{SEP.rt_grow_if(), SEP.rt_finish_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{0}],
            [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{0}]},
           SEP.host_alloc_caller(kw)], s0, cs2),
        Wn.Wasm.call.go(30n+rem, 19n+n, fx,
          [Ex.Wasm.Frame{
            [Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
             Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.value{RP.RP.i32()}, [RP.RP.c32(4294967295)],
               [Sx.Wasm.Instr.local_get{2}, RP.RP.c64n(8), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}}, RP.RP.wrap()]}],
            Nil{}, 1n, [Sx.Wasm.Value.i64{hp}],
            [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
          s_out, cs2),
        Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{ret_a}], s_out, cs2, 28n+n},
        e1, e2)
      SEP.AllocCallRes.ok{p, bytes, hp, new_hp, hlim, g2, g3, ts, es, ds, xs, ws, bits, cs2, 28n+n, ret_a, prev_ptr, prev_len,
        hc, hused_le, hne_neg1, {==}, hhp_f33, hhp_ge64k, SEP.alloc_span_lemma(hp, kw, hhp_f33),
        hp_ge2, hp_le65536, hhlim_eq, hhlim_f33, hnh_f33, hnh_ge64k, hnh_le_lim, hnh_al8,
        hfl, hr0, hr4, hprev_len, hprev_bd, hprev_eq}
    case True{}:
      +sz = SEP.alloc_sz(kw)
      +new_hp = Word.add(64n, hp, sz)
      +fx = SEP.mk_fixed(cn, pages, r)
      +m0 : Mm.Wasm.Mem = Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}
      +gs0 : List<&2, Sx.Wasm.Value> = [Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{hlim}, Sx.Wasm.Value.i64{g2}, Sx.Wasm.Value.i32{g3}]
      +s0 = SEP.mk_store(ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits)
      +hn23 : {Nat.is_le(23n+n, 53n) == True{} : Bool} =
        (%WA.add.comm(n, 23n) : {Nat.is_le(_, 53n) == True{} : Bool}
         SEP.add_le_l(n, 30n, 23n, hn_le))
      +e1 = SEP.rt_alloc_grow_pre1(30n+rem, 13n+n, cn, pages, r, ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits, [SEP.host_alloc_caller(kw)], cs2, SEP.alloc_nw(kw), l1, sz, new_hp)
      +e2 = SEP.rt_alloc_grow_pre2(26n+rem, 19n+n, cn, pages, r, ts, [m0], gs0, es, ds, xs, ws, bits, [SEP.host_alloc_caller(kw)], cs2, SEP.alloc_nw(kw), l1, hp, sz, new_hp, hlim)
      +e12 = Equal.trans(Wn.Wasm.Call,
        Wn.Wasm.call.go(36n+rem, 13n+n, fx,
          [Ex.Wasm.Frame{Con{SEP.rt_grow_if(), SEP.rt_finish_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{1}],
            [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{0}]},
           SEP.host_alloc_caller(kw)], s0, cs2),
        Wn.Wasm.call.go(30n+rem, 19n+n, fx,
          [Ex.Wasm.Frame{
            List.append(&2, Sx.Wasm.Instr,
              [RP.RP.c64n(16), Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}},
               RP.RP.wrap(), Sx.Wasm.Instr.local_tee{5}, Sx.Wasm.Instr.memory_grow{0}],
              SEP.rt_grow_after_code()),
            [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
            [Sx.Wasm.Value.i64{Word.add(64n, Word.sub(64n, new_hp, hlim), Rt.Rt.u64(65535, 0))}],
            [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{0}]},
           SEP.host_alloc_caller(kw)], s0, cs2),
        Wn.Wasm.call.go(26n+rem, 23n+n, fx,
          [Ex.Wasm.Frame{
            Con{Sx.Wasm.Instr.memory_grow{0}, SEP.rt_grow_after_code()},
            [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
            [Sx.Wasm.Value.i32{Ex.Wasm.u32(SEP.grow_delta64(new_hp, hlim))}],
            [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{Ex.Wasm.u32(SEP.grow_delta64(new_hp, hlim))}]},
           SEP.host_alloc_caller(kw)], s0, cs2),
        e1, e2)
      SEP.alloc_res_rewrite(
        Wn.Wasm.call.go(36n+rem, 13n+n, fx,
          [Ex.Wasm.Frame{Con{SEP.rt_grow_if(), SEP.rt_finish_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{1}],
            [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{0}]},
           SEP.host_alloc_caller(kw)], s0, cs2),
        Wn.Wasm.call.go(26n+rem, 23n+n, fx,
          [Ex.Wasm.Frame{
            Con{Sx.Wasm.Instr.memory_grow{0}, SEP.rt_grow_after_code()},
            [Ex.Wasm.Label{0n, None{}, SEP.rt_finish_code(), 0n, Nil{}}], 1n,
            [Sx.Wasm.Value.i32{Ex.Wasm.u32(SEP.grow_delta64(new_hp, hlim))}],
            [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{Ex.Wasm.u32(SEP.grow_delta64(new_hp, hlim))}]},
           SEP.host_alloc_caller(kw)], s0, cs2),
        kw, prev, e12,
        SEP.rt_alloc_grow_branch(rem, 23n+n, cn, pages, r, ts, p, bytes, hp, hlim, g2, g3, es, ds, xs, ws, bits, cs2, kw, l1,
          prev, prev_ptr, prev_len, hn23, hp_ge2, hp_le65536, hhlim_eq, hhlim_f33, hhp_f33, hhp_ge64k, hhp_al8, hfl, hr0, hr4, hprev_len, hprev_bd, hprev_eq, eng))

def SEP.rt_alloc_bump_spec(
  +rem: Nat, +n: Nat,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n), +l1: Word(64n),
  +prev: List<&2, Word(8n)>, +prev_ptr: U32, +prev_len: U32,
  +hn_le: {Nat.is_le(n, 30n) == True{} : Bool},
  +hp_ge2: {U32.is_ge(p, 2) == True{} : Bool},
  +hp_le65536: {U32.is_le(p, 65536) == True{} : Bool},
  +hhlim_eq: {Word.to_nat(64n, hlim) == SEP.w.dn(16n, U32.to_nat(p)) : Nat},
  +hhlim_f33: {SEP.fits_bits(33n, 64n, hlim) == True{} : Bool},
  +hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool},
  +hhp_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp)) == True{} : Bool},
  +hhp_al8: {SEP.is_aligned8(hp) == True{} : Bool},
  +hfl: {SEP.is_freelist_zero(bytes) == True{} : Bool},
  +hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
  +hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
  +hprev_len: {List.length(&2, Word(8n), prev) == U32.to_nat(prev_len) : Nat},
  +hprev_bd: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), Word.to_nat(64n, hp)) == True{} : Bool},
  +hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>}
) -> SEP.AllocCallRes<
  Wn.Wasm.call.go(49n+rem, n, SEP.mk_fixed(cn, pages, r),
    [Ex.Wasm.Frame{SEP.rt_bump_code(), Nil{}, 1n, Nil{},
      [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
       Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
     SEP.host_alloc_caller(kw)],
    SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs2),
  kw, prev>:
  +fx = SEP.mk_fixed(cn, pages, r)
  +m0 : Mm.Wasm.Mem = Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}
  +gs0 : List<&2, Sx.Wasm.Value> = [Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{hlim}, Sx.Wasm.Value.i64{g2}, Sx.Wasm.Value.i32{g3}]
  +s0 = SEP.mk_store(ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits)
  +sz = SEP.alloc_sz(kw)
  +new_hp = Word.add(64n, hp, sz)
  +e1 = SEP.rt_alloc_bump_sz(43n+rem, n, cn, pages, r, ts, [m0], gs0, es, ds, xs, ws, bits, [SEP.host_alloc_caller(kw)], cs2, kw, l1)
  +e2 = SEP.rt_alloc_bump_cmp(36n+rem, 6n+n, cn, pages, r, ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits, [SEP.host_alloc_caller(kw)], cs2, SEP.alloc_nw(kw), l1, sz)
  +e12 = Equal.trans(Wn.Wasm.Call,
    Wn.Wasm.call.go(49n+rem, n, fx,
      [Ex.Wasm.Frame{SEP.rt_bump_code(), Nil{}, 1n, Nil{},
        [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
         Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
       SEP.host_alloc_caller(kw)], s0, cs2),
    Wn.Wasm.call.go(43n+rem, 6n+n, fx,
      [Ex.Wasm.Frame{SEP.rt_bump_mid_code(), Nil{}, 1n, Nil{},
        [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
         Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
       SEP.host_alloc_caller(kw)], s0, cs2),
    Wn.Wasm.call.go(36n+rem, 13n+n, fx,
      [Ex.Wasm.Frame{Con{SEP.rt_grow_if(), SEP.rt_finish_code()}, Nil{}, 1n,
        [Sx.Wasm.Value.i32{Bool.to_u32(In.Int.is_gt_u(64n, new_hp, hlim))}],
        [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{0}]},
       SEP.host_alloc_caller(kw)], s0, cs2),
    e1, e2)
  SEP.alloc_res_rewrite(
    Wn.Wasm.call.go(49n+rem, n, fx,
      [Ex.Wasm.Frame{SEP.rt_bump_code(), Nil{}, 1n, Nil{},
        [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
         Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
       SEP.host_alloc_caller(kw)], s0, cs2),
    Wn.Wasm.call.go(36n+rem, 13n+n, fx,
      [Ex.Wasm.Frame{Con{SEP.rt_grow_if(), SEP.rt_finish_code()}, Nil{}, 1n,
        [Sx.Wasm.Value.i32{Bool.to_u32(In.Int.is_gt_u(64n, new_hp, hlim))}],
        [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{sz}, Sx.Wasm.Value.i64{new_hp}, Sx.Wasm.Value.i32{0}]},
       SEP.host_alloc_caller(kw)], s0, cs2),
    kw, prev, e12,
    SEP.rt_alloc_bump_spec.if(In.Int.is_gt_u(64n, new_hp, hlim), rem, n, cn, pages, r, ts, p, bytes, hp, hlim, g2, g3, es, ds, xs, ws, bits, cs2, kw, l1,
      prev, prev_ptr, prev_len, {==}, hn_le, hp_ge2, hp_le65536, hhlim_eq, hhlim_f33, hhp_f33, hhp_ge64k, hhp_al8, hfl, hr0, hr4, hprev_len, hprev_bd, hprev_eq))

# Free-list dispatch & full 80n-step call_alloc_80
def SEP.call_alloc_80.fl_false(
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  +prev: List<&2, Word(8n)>, +prev_ptr: U32, +prev_len: U32,
  +hp_ge2: {U32.is_ge(p, 2) == True{} : Bool},
  +hp_le65536: {U32.is_le(p, 65536) == True{} : Bool},
  +hhlim_eq: {Word.to_nat(64n, hlim) == SEP.w.dn(16n, U32.to_nat(p)) : Nat},
  +hhlim_f33: {SEP.fits_bits(33n, 64n, hlim) == True{} : Bool},
  +hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool},
  +hhp_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp)) == True{} : Bool},
  +hhp_al8: {SEP.is_aligned8(hp) == True{} : Bool},
  +hfl: {SEP.is_freelist_zero(bytes) == True{} : Bool},
  +hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
  +hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
  +hprev_len: {List.length(&2, Word(8n), prev) == U32.to_nat(prev_len) : Nat},
  +hprev_bd: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), Word.to_nat(64n, hp)) == True{} : Bool},
  +hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>}
) -> SEP.AllocCallRes<
  Wn.Wasm.call.go(65n, 15n, SEP.mk_fixed(cn, pages, r),
    [Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n,
      [Sx.Wasm.Value.i32{Bool.to_u32(False{})}],
      [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{Word.sub(64n, SEP.alloc_nw(kw), Rt.Rt.u64(1, 0))},
       Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
     SEP.host_alloc_caller(kw)],
    SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs2),
  kw, prev>:
  +fx = SEP.mk_fixed(cn, pages, r)
  +l1 = Word.sub(64n, SEP.alloc_nw(kw), Rt.Rt.u64(1, 0))
  +s0 = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits)
  +e0 = Equal.cong(U32, Wn.Wasm.Call,
    u => Wn.Wasm.call.go(65n, 15n, fx,
      [Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{u}],
        [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
         Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
       SEP.host_alloc_caller(kw)], s0, cs2),
    Bool.to_u32(False{}), 0, {==})
  +e1 = SEP.rt_alloc_fl_false(63n, 15n, cn, pages, r, s0, [SEP.host_alloc_caller(kw)], cs2, SEP.alloc_nw(kw), l1)
  SEP.alloc_res_rewrite(
    Wn.Wasm.call.go(65n, 15n, fx,
      [Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{Bool.to_u32(False{})}],
        [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
         Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
       SEP.host_alloc_caller(kw)], s0, cs2),
    Wn.Wasm.call.go(65n, 15n, fx,
      [Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{0}],
        [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
         Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
       SEP.host_alloc_caller(kw)], s0, cs2),
    kw, prev, e0,
    SEP.alloc_res_rewrite(
      Wn.Wasm.call.go(65n, 15n, fx,
        [Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{0}],
          [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         SEP.host_alloc_caller(kw)], s0, cs2),
      Wn.Wasm.call.go(63n, 17n, fx,
        [Ex.Wasm.Frame{SEP.rt_bump_code(), Nil{}, 1n, Nil{},
          [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         SEP.host_alloc_caller(kw)], s0, cs2),
      kw, prev, e1,
      SEP.rt_alloc_bump_spec(14n, 17n, cn, pages, r, ts, p, bytes, hp, hlim, g2, g3, es, ds, xs, ws, bits, cs2, kw, l1,
        prev, prev_ptr, prev_len, {==}, hp_ge2, hp_le65536, hhlim_eq, hhlim_f33, hhp_f33, hhp_ge64k, hhp_al8, hfl, hr0, hr4, hprev_len, hprev_bd, hprev_eq)))

def SEP.call_alloc_80.fl_true(
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  +prev: List<&2, Word(8n)>, +prev_ptr: U32, +prev_len: U32,
  +ebfl: {In.Int.is_lt_u(64n, Word.sub(64n, SEP.alloc_nw(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == True{} : Bool},
  +hp_ge2: {U32.is_ge(p, 2) == True{} : Bool},
  +hp_le65536: {U32.is_le(p, 65536) == True{} : Bool},
  +hhlim_eq: {Word.to_nat(64n, hlim) == SEP.w.dn(16n, U32.to_nat(p)) : Nat},
  +hhlim_f33: {SEP.fits_bits(33n, 64n, hlim) == True{} : Bool},
  +hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool},
  +hhp_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp)) == True{} : Bool},
  +hhp_al8: {SEP.is_aligned8(hp) == True{} : Bool},
  +hfl: {SEP.is_freelist_zero(bytes) == True{} : Bool},
  +hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
  +hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
  +hprev_len: {List.length(&2, Word(8n), prev) == U32.to_nat(prev_len) : Nat},
  +hprev_bd: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), Word.to_nat(64n, hp)) == True{} : Bool},
  +hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>}
) -> SEP.AllocCallRes<
  Wn.Wasm.call.go(65n, 15n, SEP.mk_fixed(cn, pages, r),
    [Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n,
      [Sx.Wasm.Value.i32{Bool.to_u32(True{})}],
      [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{Word.sub(64n, SEP.alloc_nw(kw), Rt.Rt.u64(1, 0))},
       Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
     SEP.host_alloc_caller(kw)],
    SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs2),
  kw, prev>:
  +fx = SEP.mk_fixed(cn, pages, r)
  +l1 = Word.sub(64n, SEP.alloc_nw(kw), Rt.Rt.u64(1, 0))
  +fl_addr = Word.add(64n, Rt.Rt.u64(64, 0), In.Int.shl(64n, l1, Rt.Rt.u64(3, 0)))
  +m0 : Mm.Wasm.Mem = Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}
  +gs0 : List<&2, Sx.Wasm.Value> = [Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{hlim}, Sx.Wasm.Value.i64{g2}, Sx.Wasm.Value.i32{g3}]
  +s0 = SEP.mk_store(ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits)
  +st0 : Ex.Wasm.Store = Ex.Wasm.Store{ts, [m0], gs0, es, ds, xs, ws, bits}
  +e0a = Equal.cong(U32, Wn.Wasm.Call,
    u => Wn.Wasm.call.go(65n, 15n, fx,
      [Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{u}],
        [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
         Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
       SEP.host_alloc_caller(kw)], s0, cs2),
    Bool.to_u32(True{}), 1, {==})
  +e0b = Equal.cong(Ex.Wasm.Store, Wn.Wasm.Call,
    s => Wn.Wasm.call.go(65n, 15n, fx,
      [Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{1}],
        [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
         Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
       SEP.host_alloc_caller(kw)], s, cs2),
    s0, st0, {==})
  +e1 = SEP.rt_alloc_fl_true_pre(57n, 15n, cn, pages, r, ts, [m0], gs0, es, ds, xs, ws, bits, [SEP.host_alloc_caller(kw)], cs2, SEP.alloc_nw(kw), l1)
  +e2 = SEP.rt_alloc_fl_true_load(50n, 23n, cn, pages, r, ts, p, bytes, gs0, es, ds, xs, ws, bits, [SEP.host_alloc_caller(kw)], cs2, SEP.alloc_nw(kw), l1, hp_ge2, ebfl, hfl)
  +e3 = Equal.cong(Ex.Wasm.Store, Wn.Wasm.Call,
    s => Wn.Wasm.call.go(50n, 30n, fx,
      [Ex.Wasm.Frame{SEP.rt_bump_code(), Nil{}, 1n, Nil{},
        [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{fl_addr}, Sx.Wasm.Value.i64{Word.zero(64n)},
         Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
       SEP.host_alloc_caller(kw)], s, cs2),
    st0, s0, {==})
  SEP.alloc_res_rewrite(
    Wn.Wasm.call.go(65n, 15n, fx,
      [Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{Bool.to_u32(True{})}],
        [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
         Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
       SEP.host_alloc_caller(kw)], s0, cs2),
    Wn.Wasm.call.go(65n, 15n, fx,
      [Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{1}],
        [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
         Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
       SEP.host_alloc_caller(kw)], s0, cs2),
    kw, prev, e0a,
    SEP.alloc_res_rewrite(
      Wn.Wasm.call.go(65n, 15n, fx,
        [Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{1}],
          [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         SEP.host_alloc_caller(kw)], s0, cs2),
      Wn.Wasm.call.go(65n, 15n, fx,
        [Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{1}],
          [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
           Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
         SEP.host_alloc_caller(kw)], st0, cs2),
      kw, prev, e0b,
      SEP.alloc_res_rewrite(
        Wn.Wasm.call.go(65n, 15n, fx,
          [Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n, [Sx.Wasm.Value.i32{1}],
            [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{l1}, Sx.Wasm.Value.i64{Word.zero(64n)},
             Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
           SEP.host_alloc_caller(kw)], st0, cs2),
        Wn.Wasm.call.go(57n, 23n, fx,
          [Ex.Wasm.Frame{
            [RP.RP.load64(3, 0), Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, SEP.rt_fl_inner_if()],
            [Ex.Wasm.Label{0n, None{}, SEP.rt_bump_code(), 0n, Nil{}}], 1n,
            [Sx.Wasm.Value.i32{Ex.Wasm.u32(fl_addr)}],
            [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{fl_addr}, Sx.Wasm.Value.i64{Word.zero(64n)},
             Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
           SEP.host_alloc_caller(kw)], st0, cs2),
        kw, prev, e1,
        SEP.alloc_res_rewrite(
          Wn.Wasm.call.go(57n, 23n, fx,
            [Ex.Wasm.Frame{
              [RP.RP.load64(3, 0), Sx.Wasm.Instr.local_tee{2}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, SEP.rt_fl_inner_if()],
              [Ex.Wasm.Label{0n, None{}, SEP.rt_bump_code(), 0n, Nil{}}], 1n,
              [Sx.Wasm.Value.i32{Ex.Wasm.u32(fl_addr)}],
              [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{fl_addr}, Sx.Wasm.Value.i64{Word.zero(64n)},
               Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
             SEP.host_alloc_caller(kw)], st0, cs2),
          Wn.Wasm.call.go(50n, 30n, fx,
            [Ex.Wasm.Frame{SEP.rt_bump_code(), Nil{}, 1n, Nil{},
              [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{fl_addr}, Sx.Wasm.Value.i64{Word.zero(64n)},
               Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
             SEP.host_alloc_caller(kw)], st0, cs2),
          kw, prev, e2,
          SEP.alloc_res_rewrite(
            Wn.Wasm.call.go(50n, 30n, fx,
              [Ex.Wasm.Frame{SEP.rt_bump_code(), Nil{}, 1n, Nil{},
                [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{fl_addr}, Sx.Wasm.Value.i64{Word.zero(64n)},
                 Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
               SEP.host_alloc_caller(kw)], st0, cs2),
            Wn.Wasm.call.go(50n, 30n, fx,
              [Ex.Wasm.Frame{SEP.rt_bump_code(), Nil{}, 1n, Nil{},
                [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{fl_addr}, Sx.Wasm.Value.i64{Word.zero(64n)},
                 Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
               SEP.host_alloc_caller(kw)], s0, cs2),
            kw, prev, e3,
            SEP.rt_alloc_bump_spec(1n, 30n, cn, pages, r, ts, p, bytes, hp, hlim, g2, g3, es, ds, xs, ws, bits, cs2, kw, fl_addr,
              prev, prev_ptr, prev_len, {==}, hp_ge2, hp_le65536, hhlim_eq, hhlim_f33, hhp_f33, hhp_ge64k, hhp_al8, hfl, hr0, hr4, hprev_len, hprev_bd, hprev_eq))))))

def SEP.call_alloc_80.fl(
  b_fl: Bool,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  +prev: List<&2, Word(8n)>, +prev_ptr: U32, +prev_len: U32,
  +ebfl: {In.Int.is_lt_u(64n, Word.sub(64n, SEP.alloc_nw(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)) == b_fl : Bool},
  +hp_ge2: {U32.is_ge(p, 2) == True{} : Bool},
  +hp_le65536: {U32.is_le(p, 65536) == True{} : Bool},
  +hhlim_eq: {Word.to_nat(64n, hlim) == SEP.w.dn(16n, U32.to_nat(p)) : Nat},
  +hhlim_f33: {SEP.fits_bits(33n, 64n, hlim) == True{} : Bool},
  +hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool},
  +hhp_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp)) == True{} : Bool},
  +hhp_al8: {SEP.is_aligned8(hp) == True{} : Bool},
  +hfl: {SEP.is_freelist_zero(bytes) == True{} : Bool},
  +hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
  +hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
  +hprev_len: {List.length(&2, Word(8n), prev) == U32.to_nat(prev_len) : Nat},
  +hprev_bd: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), Word.to_nat(64n, hp)) == True{} : Bool},
  +hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>}
) -> SEP.AllocCallRes<
  Wn.Wasm.call.go(65n, 15n, SEP.mk_fixed(cn, pages, r),
    [Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n,
      [Sx.Wasm.Value.i32{Bool.to_u32(b_fl)}],
      [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{Word.sub(64n, SEP.alloc_nw(kw), Rt.Rt.u64(1, 0))},
       Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
     SEP.host_alloc_caller(kw)],
    SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs2),
  kw, prev>:
  match b_fl:
    case False{}:
      SEP.call_alloc_80.fl_false(cn, pages, r, ts, p, bytes, hp, hlim, g2, g3, es, ds, xs, ws, bits, cs2, kw,
        prev, prev_ptr, prev_len, hp_ge2, hp_le65536, hhlim_eq, hhlim_f33, hhp_f33, hhp_ge64k, hhp_al8, hfl, hr0, hr4, hprev_len, hprev_bd, hprev_eq)
    case True{}:
      SEP.call_alloc_80.fl_true(cn, pages, r, ts, p, bytes, hp, hlim, g2, g3, es, ds, xs, ws, bits, cs2, kw,
        prev, prev_ptr, prev_len, ebfl, hp_ge2, hp_le65536, hhlim_eq, hhlim_f33, hhp_f33, hhp_ge64k, hhp_al8, hfl, hr0, hr4, hprev_len, hprev_bd, hprev_eq)

def SEP.call_alloc_80.cs2(
  g2_ok: Bool,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +kw: Word(32n),
  +prev: List<&2, Word(8n)>, +prev_ptr: U32, +prev_len: U32,
  +hp_ge2: {U32.is_ge(p, 2) == True{} : Bool},
  +hp_le65536: {U32.is_le(p, 65536) == True{} : Bool},
  +hhlim_eq: {Word.to_nat(64n, hlim) == SEP.w.dn(16n, U32.to_nat(p)) : Nat},
  +hhlim_f33: {SEP.fits_bits(33n, 64n, hlim) == True{} : Bool},
  +hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool},
  +hhp_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp)) == True{} : Bool},
  +hhp_al8: {SEP.is_aligned8(hp) == True{} : Bool},
  +hfl: {SEP.is_freelist_zero(bytes) == True{} : Bool},
  +hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
  +hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
  +hprev_len: {List.length(&2, Word(8n), prev) == U32.to_nat(prev_len) : Nat},
  +hprev_bd: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), Word.to_nat(64n, hp)) == True{} : Bool},
  +hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>}
) -> SEP.AllocCallRes<
  Wn.Wasm.call.pushed(g2_ok,
    [SEP.rt_alloc_entry_frame(SEP.alloc_nw(kw)), SEP.host_alloc_caller(kw)],
    SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs2,
    fs => st => c => Wn.Wasm.call.go(71n, 9n, SEP.mk_fixed(cn, pages, r), fs, st, c)),
  kw, prev>:
  match g2_ok:
    case False{}:
      SEP.AllocCallRes.oos{
        SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs2, {==}}
    case True{}:
      +fx = SEP.mk_fixed(cn, pages, r)
      +m0 : Mm.Wasm.Mem = Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}
      +gs0 : List<&2, Sx.Wasm.Value> = [Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{hlim}, Sx.Wasm.Value.i64{g2}, Sx.Wasm.Value.i32{g3}]
      +s0 = SEP.mk_store(ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits)
      +e1 = SEP.rt_alloc_fl_cond(65n, 9n, cn, pages, r, ts, [m0], gs0, es, ds, xs, ws, bits, [SEP.host_alloc_caller(kw)], cs2, SEP.alloc_nw(kw))
      SEP.alloc_res_rewrite(
        Wn.Wasm.call.go(71n, 9n, fx, [SEP.rt_alloc_entry_frame(SEP.alloc_nw(kw)), SEP.host_alloc_caller(kw)], s0, cs2),
        Wn.Wasm.call.go(65n, 15n, fx,
          [Ex.Wasm.Frame{Con{SEP.rt_fl_if(), SEP.rt_bump_code()}, Nil{}, 1n,
            [Sx.Wasm.Value.i32{Bool.to_u32(In.Int.is_lt_u(64n, Word.sub(64n, SEP.alloc_nw(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)))}],
            [Sx.Wasm.Value.i64{SEP.alloc_nw(kw)}, Sx.Wasm.Value.i64{Word.sub(64n, SEP.alloc_nw(kw), Rt.Rt.u64(1, 0))},
             Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i32{0}]},
           SEP.host_alloc_caller(kw)], s0, cs2),
        kw, prev, e1,
        SEP.call_alloc_80.fl(In.Int.is_lt_u(64n, Word.sub(64n, SEP.alloc_nw(kw), Rt.Rt.u64(1, 0)), Rt.Rt.u64(8, 0)),
          cn, pages, r, ts, p, bytes, hp, hlim, g2, g3, es, ds, xs, ws, bits, cs2, kw, prev, prev_ptr, prev_len, {==},
          hp_ge2, hp_le65536, hhlim_eq, hhlim_f33, hhp_f33, hhp_ge64k, hhp_al8, hfl, hr0, hr4, hprev_len, hprev_bd, hprev_eq))

def SEP.call_alloc_80.cs1(
  g1_ok: Bool,
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs1: List<&2, Nat>, +kw: Word(32n),
  +prev: List<&2, Word(8n)>, +prev_ptr: U32, +prev_len: U32,
  +hp_ge2: {U32.is_ge(p, 2) == True{} : Bool},
  +hp_le65536: {U32.is_le(p, 65536) == True{} : Bool},
  +hhlim_eq: {Word.to_nat(64n, hlim) == SEP.w.dn(16n, U32.to_nat(p)) : Nat},
  +hhlim_f33: {SEP.fits_bits(33n, 64n, hlim) == True{} : Bool},
  +hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool},
  +hhp_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp)) == True{} : Bool},
  +hhp_al8: {SEP.is_aligned8(hp) == True{} : Bool},
  +hfl: {SEP.is_freelist_zero(bytes) == True{} : Bool},
  +hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
  +hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
  +hprev_len: {List.length(&2, Word(8n), prev) == U32.to_nat(prev_len) : Nat},
  +hprev_bd: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), Word.to_nat(64n, hp)) == True{} : Bool},
  +hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>}
) -> SEP.AllocCallRes<
  Wn.Wasm.call.pushed(g1_ok,
    [Ex.Wasm.Frame{SEP.code_body(RP.RP.code.host_alloc()), Nil{}, 1n, Nil{},
      [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}],
    SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs1,
    fs => st => c => Wn.Wasm.call.go(80n, 0n, SEP.mk_fixed(cn, pages, r), fs, st, c)),
  kw, prev>:
  match g1_ok:
    case False{}:
      SEP.AllocCallRes.oos{
        SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs1, {==}}
    case True{}:
      +fx = SEP.mk_fixed(cn, pages, r)
      +m0 : Mm.Wasm.Mem = Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}
      +gs0 : List<&2, Sx.Wasm.Value> = [Sx.Wasm.Value.i64{hp}, Sx.Wasm.Value.i64{hlim}, Sx.Wasm.Value.i64{g2}, Sx.Wasm.Value.i32{g3}]
      +s0 = SEP.mk_store(ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits)
      +e1 = SEP.host_alloc_pre(71n, 0n, cn, pages, r, ts, [m0], gs0, es, ds, xs, ws, bits, kw, cs1)
      SEP.alloc_res_rewrite(
        Wn.Wasm.call.go(80n, 0n, fx,
          [Ex.Wasm.Frame{SEP.code_body(RP.RP.code.host_alloc()), Nil{}, 1n, Nil{},
            [Sx.Wasm.Value.i32{U32{kw}}, Sx.Wasm.Value.i64{Word.zero(64n)}, Sx.Wasm.Value.i64{Word.zero(64n)}]}], s0, cs1),
        Wn.Wasm.call.pushed(Wn.Wasm.grants.call(cs1, 2n),
          [SEP.rt_alloc_entry_frame(SEP.alloc_nw(kw)), SEP.host_alloc_caller(kw)], s0, List.drop(&2, Nat, cs1, 1n),
          fs => st => c => Wn.Wasm.call.go(71n, 9n, fx, fs, st, c)),
        kw, prev, e1,
        SEP.call_alloc_80.cs2(Wn.Wasm.grants.call(cs1, 2n), cn, pages, r, ts, p, bytes, hp, hlim, g2, g3, es, ds, xs, ws, bits,
          List.drop(&2, Nat, cs1, 1n), kw, prev, prev_ptr, prev_len,
          hp_ge2, hp_le65536, hhlim_eq, hhlim_f33, hhp_f33, hhp_ge64k, hhp_al8, hfl, hr0, hr4, hprev_len, hprev_bd, hprev_eq))

def SEP.call_alloc_80(
  +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +kw: Word(32n), +prev: List<&2, Word(8n)>,
  inv: SEP.StateInv<s, prev>
) -> SEP.AllocCallRes<
  Wn.Wasm.call(80n, SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], s, cs),
  kw, prev>:
  match inv:
    case SEP.StateInv.mk{+ts, +p, +bytes, +hp, +hlim, +g2, +g3, +es, +ds, +xs, +ws, +bits, +prev_ptr, +prev_len,
      hs, hp_ge2, hp_le65536, hhlim_eq, hhlim_f33, hhp_f33, hhp_ge64k, _, hhp_al8, hfl, hr0, hr4, hprev_len, hprev_bd, hprev_eq}:
      %Equal.sym(Ex.Wasm.Store, s, SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), hs) :
        SEP.AllocCallRes<Wn.Wasm.call(80n, SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], _, cs), kw, prev>
      SEP.call_alloc_80.cs1(Wn.Wasm.grants.call(cs, 1n), cn, pages, r, ts, p, bytes, hp, hlim, g2, g3, es, ds, xs, ws, bits,
        List.drop(&2, Nat, cs, 1n), kw, prev, prev_ptr, prev_len,
        hp_ge2, hp_le65536, hhlim_eq, hhlim_f33, hhp_f33, hhp_ge64k, hhp_al8, hfl, hr0, hr4, hprev_len, hprev_bd, hprev_eq)

type SEP.AllocOutcome<f: Nat, inst: Wn.Wasm.Instance, kw: Word(32n), prev: List<&2, Word(8n)>> is Data:
  SEP.AllocOutcome.ok{
    +p2: U32, +bytes: Mm.Wasm.Bytes, +hp0: Word(64n), +new_hp: Word(64n), +new_hlim: Word(64n),
    +g2: Word(64n), +g3: U32,
    +ts: List<&2, Ex.Wasm.Tab>, +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
    +xs: List<&2, Ex.Wasm.Exn>, +ws2: List<&2, Bool>, +bits: List<&2, Bool>,
    +cs2: List<&2, Nat>, +used: Nat, +ret_a: U32, +prev_ptr: U32, +prev_len: U32,
    hinv: {Wn.Wasm.invoke(f, inst, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]) ==
           Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{ret_a}],
             Wn.Wasm.Instance{SEP.inst_fx(inst), SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p2), None{}, bytes}, new_hp, new_hlim, g2, g3, es, ds, xs, ws2, bits), cs2},
             used} : Wn.Wasm.Invoked},
    hused_le: {Nat.is_le(used, 80n) == True{} : Bool},
    hne_neg1: {U32.is_eq(ret_a, 4294967295) == False{} : Bool},
    hret_eq: {ret_a == Ex.Wasm.u32(Word.add(64n, hp0, Rt.Rt.u64(8, 0))) : U32},
    hhp0_f33: {SEP.fits_bits(33n, 64n, hp0) == True{} : Bool},
    hhp0_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp0)) == True{} : Bool},
    hspan: {Nat.is_le(Nat.add(Nat.add(Word.to_nat(64n, hp0), 8n), Word.to_nat(32n, kw)), Word.to_nat(64n, new_hp)) == True{} : Bool},
    hp2_ge2: {U32.is_ge(p2, 2) == True{} : Bool},
    hp2_le65536: {U32.is_le(p2, 65536) == True{} : Bool},
    hhlim_eq: {Word.to_nat(64n, new_hlim) == SEP.w.dn(16n, U32.to_nat(p2)) : Nat},
    hhlim_f33: {SEP.fits_bits(33n, 64n, new_hlim) == True{} : Bool},
    hnh_f33: {SEP.fits_bits(33n, 64n, new_hp) == True{} : Bool},
    hnh_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, new_hp)) == True{} : Bool},
    hnh_le_lim: {Nat.is_le(Word.to_nat(64n, new_hp), Word.to_nat(64n, new_hlim)) == True{} : Bool},
    hnh_al8: {SEP.is_aligned8(new_hp) == True{} : Bool},
    hfl: {SEP.is_freelist_zero(bytes) == True{} : Bool},
    hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
    hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
    hprev_len: {List.length(&2, Word(8n), prev) == U32.to_nat(prev_len) : Nat},
    hprev_bd_hp0: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), Word.to_nat(64n, hp0)) == True{} : Bool},
    hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>}
  }
  SEP.AllocOutcome.oom{
    +inst2: Wn.Wasm.Instance, +used: Nat,
    hinv: {Wn.Wasm.invoke(f, inst, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]) ==
           Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{4294967295}], inst2, used} : Wn.Wasm.Invoked}
  }
  SEP.AllocOutcome.oos{
    +inst2: Wn.Wasm.Instance,
    hinv: {Wn.Wasm.invoke(f, inst, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]) ==
           Wn.Wasm.Invoked.out_of_stack{inst2} : Wn.Wasm.Invoked}
  }
  SEP.AllocOutcome.not_done{
    hf_lt: {Nat.is_le(80n, f) == False{} : Bool},
    hinv: {Wn.Wasm.invoke(f, inst, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]) ==
           Wn.Wasm.Invoked.not_done{} : Wn.Wasm.Invoked}
  }

def SEP.invoke_alloc_spec.lift_ok(
  +f: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +kw: Word(32n), +prev: List<&2, Word(8n)>,
  +p2: U32, +bytes: Mm.Wasm.Bytes, +hp0: Word(64n), +new_hp: Word(64n), +new_hlim: Word(64n),
  +g2: Word(64n), +g3: U32,
  +ts: List<&2, Ex.Wasm.Tab>, +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws2: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +used: Nat, +ret_a: U32, +prev_ptr: U32, +prev_len: U32,
  hused_le: {Nat.is_le(used, 80n) == True{} : Bool},
  hne_neg1: {U32.is_eq(ret_a, 4294967295) == False{} : Bool},
  hret_eq: {ret_a == Ex.Wasm.u32(Word.add(64n, hp0, Rt.Rt.u64(8, 0))) : U32},
  hhp0_f33: {SEP.fits_bits(33n, 64n, hp0) == True{} : Bool},
  hhp0_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp0)) == True{} : Bool},
  hspan: {Nat.is_le(Nat.add(Nat.add(Word.to_nat(64n, hp0), 8n), Word.to_nat(32n, kw)), Word.to_nat(64n, new_hp)) == True{} : Bool},
  hp2_ge2: {U32.is_ge(p2, 2) == True{} : Bool},
  hp2_le65536: {U32.is_le(p2, 65536) == True{} : Bool},
  hhlim_eq: {Word.to_nat(64n, new_hlim) == SEP.w.dn(16n, U32.to_nat(p2)) : Nat},
  hhlim_f33: {SEP.fits_bits(33n, 64n, new_hlim) == True{} : Bool},
  hnh_f33: {SEP.fits_bits(33n, 64n, new_hp) == True{} : Bool},
  hnh_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, new_hp)) == True{} : Bool},
  hnh_le_lim: {Nat.is_le(Word.to_nat(64n, new_hp), Word.to_nat(64n, new_hlim)) == True{} : Bool},
  hnh_al8: {SEP.is_aligned8(new_hp) == True{} : Bool},
  hfl: {SEP.is_freelist_zero(bytes) == True{} : Bool},
  hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
  hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
  hprev_len: {List.length(&2, Word(8n), prev) == U32.to_nat(prev_len) : Nat},
  hprev_bd_hp0: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), Word.to_nat(64n, hp0)) == True{} : Bool},
  hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>},
  hb: Or({Nat.is_le(80n, f) == False{} : Bool} & {Wn.Wasm.call(f, SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
         {Wn.Wasm.call(f, SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], s, cs) ==
          Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{ret_a}],
            SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p2), None{}, bytes}, new_hp, new_hlim, g2, g3, es, ds, xs, ws2, bits), cs2, used} : Wn.Wasm.Call})
) -> SEP.AllocOutcome<f, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s, cs}, kw, prev>:
  match hb:
    case Inl{p_nd}:
      (hflt, hnd) = p_nd
      +fx = SEP.mk_fixed(cn, pages, r)
      SEP.AllocOutcome.not_done{hflt,
        Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx),
          Wn.Wasm.call(f, fx, 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], s, cs), Wn.Wasm.Call.not_done{}, hnd)}
    case Inr{hd}:
      +fx = SEP.mk_fixed(cn, pages, r)
      +s_out = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p2), None{}, bytes}, new_hp, new_hlim, g2, g3, es, ds, xs, ws2, bits)
      SEP.AllocOutcome.ok{p2, bytes, hp0, new_hp, new_hlim, g2, g3, ts, es, ds, xs, ws2, bits, cs2, used, ret_a, prev_ptr, prev_len,
        Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx),
          Wn.Wasm.call(f, fx, 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], s, cs),
          Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{ret_a}], s_out, cs2, used}, hd),
        hused_le, hne_neg1, hret_eq, hhp0_f33, hhp0_ge64k, hspan, hp2_ge2, hp2_le65536, hhlim_eq, hhlim_f33, hnh_f33, hnh_ge64k, hnh_le_lim, hnh_al8,
        hfl, hr0, hr4, hprev_len, hprev_bd_hp0, hprev_eq}

def SEP.invoke_alloc_spec.lift_oom(
  +f: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +kw: Word(32n), +prev: List<&2, Word(8n)>,
  +s2: Ex.Wasm.Store, +cs2: List<&2, Nat>, +used: Nat,
  hb: Or({Nat.is_le(80n, f) == False{} : Bool} & {Wn.Wasm.call(f, SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
         {Wn.Wasm.call(f, SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], s, cs) ==
          Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{4294967295}], s2, cs2, used} : Wn.Wasm.Call})
) -> SEP.AllocOutcome<f, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s, cs}, kw, prev>:
  match hb:
    case Inl{p_nd}:
      (hflt, hnd) = p_nd
      +fx = SEP.mk_fixed(cn, pages, r)
      SEP.AllocOutcome.not_done{hflt,
        Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx),
          Wn.Wasm.call(f, fx, 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], s, cs), Wn.Wasm.Call.not_done{}, hnd)}
    case Inr{hd}:
      +fx = SEP.mk_fixed(cn, pages, r)
      SEP.AllocOutcome.oom{Wn.Wasm.Instance{fx, s2, cs2}, used,
        Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx),
          Wn.Wasm.call(f, fx, 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], s, cs),
          Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{4294967295}], s2, cs2, used}, hd)}

def SEP.invoke_alloc_spec.lift_oos(
  +f: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +kw: Word(32n), +prev: List<&2, Word(8n)>,
  +s2: Ex.Wasm.Store, +cs2: List<&2, Nat>,
  hb: Or({Nat.is_le(80n, f) == False{} : Bool} & {Wn.Wasm.call(f, SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], s, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
         {Wn.Wasm.call(f, SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], s, cs) ==
          Wn.Wasm.Call.out_of_stack{s2, cs2} : Wn.Wasm.Call})
) -> SEP.AllocOutcome<f, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s, cs}, kw, prev>:
  match hb:
    case Inl{p_nd}:
      (hflt, hnd) = p_nd
      +fx = SEP.mk_fixed(cn, pages, r)
      SEP.AllocOutcome.not_done{hflt,
        Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx),
          Wn.Wasm.call(f, fx, 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], s, cs), Wn.Wasm.Call.not_done{}, hnd)}
    case Inr{hd}:
      +fx = SEP.mk_fixed(cn, pages, r)
      SEP.AllocOutcome.oos{Wn.Wasm.Instance{fx, s2, cs2},
        Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx),
          Wn.Wasm.call(f, fx, 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], s, cs),
          Wn.Wasm.Call.out_of_stack{s2, cs2}, hd)}

def SEP.invoke_alloc_spec.lift(
  +f: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +kw: Word(32n), +prev: List<&2, Word(8n)>,
  res: SEP.AllocCallRes<
    Wn.Wasm.call(80n, SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], s, cs),
    kw, prev>
) -> SEP.AllocOutcome<f, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s, cs}, kw, prev>:
  match res:
    case SEP.AllocCallRes.ok{+p2, +bytes, +hp0, +new_hp, +new_hlim, +g2, +g3, +ts, +es, +ds, +xs, +ws2, +bits, +cs2, +used, +ret_a, +prev_ptr, +prev_len,
      hc, hused_le, hne_neg1, hret_eq, hhp0_f33, hhp0_ge64k, hspan, hp2_ge2, hp2_le65536, hhlim_eq, hhlim_f33, hnh_f33, hnh_ge64k, hnh_le_lim, hnh_al8,
      hfl, hr0, hr4, hprev_len, hprev_bd_hp0, hprev_eq}:
      +fx = SEP.mk_fixed(cn, pages, r)
      +s_out = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p2), None{}, bytes}, new_hp, new_hlim, g2, g3, es, ds, xs, ws2, bits)
      SEP.invoke_alloc_spec.lift_ok(f, cn, pages, r, s, cs, kw, prev,
        p2, bytes, hp0, new_hp, new_hlim, g2, g3, ts, es, ds, xs, ws2, bits, cs2, used, ret_a, prev_ptr, prev_len,
        hused_le, hne_neg1, hret_eq, hhp0_f33, hhp0_ge64k, hspan, hp2_ge2, hp2_le65536, hhlim_eq, hhlim_f33, hnh_f33, hnh_ge64k, hnh_le_lim, hnh_al8,
        hfl, hr0, hr4, hprev_len, hprev_bd_hp0, hprev_eq,
        SEP.call_any_fuel_bounded(f, 80n, fx, 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], s, cs,
          Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{ret_a}], s_out, cs2, used}, hc, {==}))
    case SEP.AllocCallRes.oom{+s2, +cs2, +used, hc}:
      +fx = SEP.mk_fixed(cn, pages, r)
      SEP.invoke_alloc_spec.lift_oom(f, cn, pages, r, s, cs, kw, prev, s2, cs2, used,
        SEP.call_any_fuel_bounded(f, 80n, fx, 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], s, cs,
          Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{4294967295}], s2, cs2, used}, hc, {==}))
    case SEP.AllocCallRes.oos{+s2, +cs2, hc}:
      +fx = SEP.mk_fixed(cn, pages, r)
      SEP.invoke_alloc_spec.lift_oos(f, cn, pages, r, s, cs, kw, prev, s2, cs2,
        SEP.call_any_fuel_bounded(f, 80n, fx, 1n, RP.RP.func_of(0, RP.RP.code.host_alloc()), [Sx.Wasm.Value.i32{U32{kw}}], s, cs,
          Wn.Wasm.Call.out_of_stack{s2, cs2}, hc, {==}))

def SEP.invoke_alloc_spec(
  +f: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +kw: Word(32n), +prev: List<&2, Word(8n)>,
  inv: SEP.StateInv<s, prev>
) -> SEP.AllocOutcome<f, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s, cs}, kw, prev>:
  SEP.invoke_alloc_spec.lift(f, cn, pages, r, s, cs, kw, prev, SEP.call_alloc_80(cn, pages, r, s, cs, kw, prev, inv))


# ==============================================================================
# Section 5: Goal 3 — Multi-Turn `Wasm.run_session` Trace Theorem & Corollaries
# ==============================================================================

# 5a. Any-fuel `run(ptr, len)` dispatch & single-turn `Wasm.turn` spec
# --------------------------------------------------------------------

def SEP.fuel_needed(rs: List<&2, List<&2, Word(8n)>>) -> Nat:
  match rs:
    case Nil{}: 110n
    case Con{_, rest}: Nat.add(110n, SEP.fuel_needed(rest))

def SEP.fuel_needed_ge_110(rs: List<&2, List<&2, Word(8n)>>) -> {Nat.is_le(110n, SEP.fuel_needed(rs)) == True{} : Bool}:
  match rs:
    case Nil{}: {==}
    case Con{_, rest}: SEP.le_add_r(110n, SEP.fuel_needed(rest))

def SEP.le_false_of_le_le_false.if(bc: Bool, +a: Nat, +b: Nat, +c: Nat,
  ebc: {Nat.is_le(b, c) == bc : Bool},
  hab: {Nat.is_le(a, b) == True{} : Bool},
  hac: {Nat.is_le(a, c) == False{} : Bool}
) -> {bc == False{} : Bool}:
  match bc:
    case False{}: {==}
    case True{}:
      WF.ft({True{} == False{} : Bool},
        Equal.trans(Bool, False{}, Nat.is_le(a, c), True{},
          Equal.sym(Bool, Nat.is_le(a, c), False{}, hac),
          SEP.le_trans(a, b, c, hab, ebc)))

def SEP.le_false_of_le_le_false(+a: Nat, +b: Nat, +c: Nat,
  hab: {Nat.is_le(a, b) == True{} : Bool},
  hac: {Nat.is_le(a, c) == False{} : Bool}
) -> {Nat.is_le(b, c) == False{} : Bool}:
  SEP.le_false_of_le_le_false.if(Nat.is_le(b, c), a, b, c, {==}, hab, hac)

def SEP.sub_succ_r(x: Nat, y: Nat) -> {Nat.sub(x, 1n+y) == Nat.sub(Nat.sub(x, y), 1n) : Nat}:
  match x y:
    case 0n _: {==}
    case 1n+(+xp) 0n:
      %Equal.sym(Nat, Nat.sub(xp, 0n), xp, SEP.sub_zero(xp)) : {_ == Nat.sub(Nat.sub(1n+xp, 0n), 1n) : Nat}
      %Equal.sym(Nat, Nat.sub(1n+xp, 0n), 1n+xp, SEP.sub_zero(1n+xp)) : {xp == Nat.sub(_, 1n) : Nat}
      Equal.sym(Nat, Nat.sub(xp, 0n), xp, SEP.sub_zero(xp))
    case 1n+xp 1n+yp: SEP.sub_succ_r(xp, yp)

def SEP.sub_sub_eq(+f: Nat, +a: Nat, b: Nat) -> {Nat.sub(Nat.sub(f, a), b) == Nat.sub(f, Nat.add(a, b)) : Nat}:
  match b:
    case 0n:
      %Equal.sym(Nat, Nat.add(a, 0n), a, WA.add.zero(a)) : {Nat.sub(Nat.sub(f, a), 0n) == Nat.sub(f, _) : Nat}
      SEP.sub_zero(Nat.sub(f, a))
    case 1n+(+bp):
      %Equal.sym(Nat, Nat.add(a, 1n+bp), 1n+Nat.add(a, bp), WA.add.succ(a, bp)) :
        {Nat.sub(Nat.sub(f, a), 1n+bp) == Nat.sub(f, _) : Nat}
      Equal.trans(Nat, Nat.sub(Nat.sub(f, a), 1n+bp),
        Nat.sub(Nat.sub(Nat.sub(f, a), bp), 1n),
        Nat.sub(f, 1n+Nat.add(a, bp)),
        SEP.sub_succ_r(Nat.sub(f, a), bp),
        Equal.trans(Nat, Nat.sub(Nat.sub(Nat.sub(f, a), bp), 1n),
          Nat.sub(Nat.sub(f, Nat.add(a, bp)), 1n),
          Nat.sub(f, 1n+Nat.add(a, bp)),
          Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), Nat.sub(Nat.sub(f, a), bp), Nat.sub(f, Nat.add(a, bp)), SEP.sub_sub_eq(f, a, bp)),
          Equal.sym(Nat, Nat.sub(f, 1n+Nat.add(a, bp)), Nat.sub(Nat.sub(f, Nat.add(a, bp)), 1n), SEP.sub_succ_r(f, Nat.add(a, bp)))))

def SEP.fuel_step_sub(+f: Nat, +used_a: Nat, +used_r: Nat, +rest: Nat,
  ha: {Nat.is_le(used_a, 80n) == True{} : Bool},
  hr: {Nat.is_le(used_r, 30n) == True{} : Bool},
  hf: {Nat.is_le(Nat.add(110n, rest), f) == True{} : Bool}
) -> {Nat.is_le(rest, Nat.sub(Nat.sub(f, used_a), used_r)) == True{} : Bool}:
  +hsum : {Nat.is_le(Nat.add(used_a, used_r), 110n) == True{} : Bool} =
    SEP.add_le_mono(used_a, 80n, used_r, 30n, ha, hr)
  +h1 : {Nat.is_le(Nat.sub(Nat.add(110n, rest), 110n), Nat.sub(f, 110n)) == True{} : Bool} =
    SEP.sub_le_mono(110n, Nat.add(110n, rest), f, hf)
  +h2 : {Nat.is_le(rest, Nat.sub(f, 110n)) == True{} : Bool} =
    (%Equal.trans(Nat, Nat.sub(Nat.add(110n, rest), 110n), Nat.sub(Nat.add(rest, 110n), 110n), rest,
       Equal.cong(Nat, Nat, z => Nat.sub(z, 110n), Nat.add(110n, rest), Nat.add(rest, 110n), WA.add.comm(110n, rest)),
       SEP.add_sub_cancel(rest, 110n)) : {Nat.is_le(_, Nat.sub(f, 110n)) == True{} : Bool}; h1)
  +h3 : {Nat.is_le(Nat.sub(f, 110n), Nat.sub(f, Nat.add(used_a, used_r))) == True{} : Bool} =
    SEP.sub_le_antitone(Nat.add(used_a, used_r), 110n, f, hsum)
  %Equal.sym(Nat, Nat.sub(Nat.sub(f, used_a), used_r), Nat.sub(f, Nat.add(used_a, used_r)), SEP.sub_sub_eq(f, used_a, used_r)) : {Nat.is_le(rest, _) == True{} : Bool}
  SEP.le_trans(rest, Nat.sub(f, 110n), Nat.sub(f, Nat.add(used_a, used_r)), h2, h3)

def SEP.fuel_not_done_after_alloc.if(b: Bool, +f: Nat, +used_a: Nat, +need_r: Nat,
  eb: {Nat.is_le(110n, f) == b : Bool},
  ha: {Nat.is_le(used_a, 80n) == True{} : Bool},
  hr: {Nat.is_le(need_r, 30n) == True{} : Bool},
  hf1: {Nat.is_le(need_r, Nat.sub(f, used_a)) == False{} : Bool}
) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}:
      +h1 : {Nat.is_le(30n, Nat.sub(f, 80n)) == True{} : Bool} =
        SEP.sub_le_mono(80n, 110n, f, eb)
      +h2 : {Nat.is_le(need_r, Nat.sub(f, used_a)) == True{} : Bool} =
        SEP.le_trans(need_r, 30n, Nat.sub(f, used_a), hr,
          SEP.le_trans(30n, Nat.sub(f, 80n), Nat.sub(f, used_a), h1, SEP.sub_le_antitone(used_a, 80n, f, ha)))
      WF.ft({True{} == False{} : Bool},
        Equal.trans(Bool, False{}, Nat.is_le(need_r, Nat.sub(f, used_a)), True{},
          Equal.sym(Bool, Nat.is_le(need_r, Nat.sub(f, used_a)), False{}, hf1), h2))

def SEP.fuel_not_done_after_alloc(+f: Nat, +used_a: Nat, +need_r: Nat,
  ha: {Nat.is_le(used_a, 80n) == True{} : Bool},
  hr: {Nat.is_le(need_r, 30n) == True{} : Bool},
  hf1: {Nat.is_le(need_r, Nat.sub(f, used_a)) == False{} : Bool}
) -> {Nat.is_le(110n, f) == False{} : Bool}:
  SEP.fuel_not_done_after_alloc.if(Nat.is_le(110n, f), f, used_a, need_r, {==}, ha, hr, hf1)

def SEP.eq0_to_u32_zero(u: U32, h: {U32.to_nat(u) == 0n : Nat}) -> {u == 0 : U32}:
  match u:
    case U32{+w}:
      +hz : {Sd.Word.is_zero(32n, w) == True{} : Bool} =
        (%WA.cmp.nat(32n, w, Word.zero(32n)) : {Cmp.is_eq(_) == True{} : Bool}
         %Equal.sym(Nat, Word.to_nat(32n, w), 0n, h) : {Cmp.is_eq(Nat.cmp(_, Word.to_nat(32n, Word.zero(32n)))) == True{} : Bool}
         %Equal.sym(Nat, Word.to_nat(32n, Word.zero(32n)), 0n, SEP.zero_nat(32n)) : {Cmp.is_eq(Nat.cmp(0n, _)) == True{} : Bool}
         {==})
      Equal.cong(Word(32n), U32, x => U32{x}, w, Word.zero(32n), WF.Word.cmp_eq(32n, w, Word.zero(32n), hz))

def SEP.u32_nz_of_succ(u: U32, +k: Nat, h: {1n+k == U32.to_nat(u) : Nat}) -> {U32.is_zero(u) == False{} : Bool}:
  match u:
    case U32{+w}:
      +hgt : {Nat.is_lt(0n, Word.to_nat(32n, w)) == True{} : Bool} =
        (%h : {Nat.is_lt(0n, _) == True{} : Bool}; {==})
      %WA.cmp.nat(32n, w, Word.zero(32n)) : {Cmp.is_eq(_) == False{} : Bool}
      %Equal.sym(Nat, Word.to_nat(32n, Word.zero(32n)), 0n, SEP.zero_nat(32n)) :
        {Cmp.is_eq(Nat.cmp(Word.to_nat(32n, w), _)) == False{} : Bool}
      SEP.nat_ne_of_gt(Word.to_nat(32n, w), 0n, hgt)

# Turn outcome ADT
type SEP.TurnOutcome<f: Nat, cn: List<&2, U32>, pages: Word(64n), r: Ex.Wasm.Relaxed, t: Wn.Wasm.Turn, prev: List<&2, Word(8n)>, cur: List<&2, Word(8n)>> is Data:
  SEP.TurnOutcome.halt{
    hcur: {cur == Nil{} : List<&2, Word(8n)>},
    ht: {t == Wn.Wasm.Turn.halt{prev} : Wn.Wasm.Turn}
  }
  SEP.TurnOutcome.effect{
    +s2: Ex.Wasm.Store, +cs2: List<&2, Nat>, +left: Nat, +used_a: Nat, +b: Word(8n), +bs: List<&2, Word(8n)>,
    hcur: {cur == Con{b, bs} : List<&2, Word(8n)>},
    ht: {t == Wn.Wasm.Turn.effect{cur, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s2, cs2}, left} : Wn.Wasm.Turn},
    inv2: SEP.StateInv<s2, cur>,
    hused_a: {Nat.is_le(used_a, 80n) == True{} : Bool},
    hleft_eq: {left == Nat.sub(Nat.sub(f, used_a), 27n) : Nat}
  }
  SEP.TurnOutcome.oom{ht: {t == Wn.Wasm.Turn.out_of_memory{} : Wn.Wasm.Turn}}
  SEP.TurnOutcome.oos{ht: {t == Wn.Wasm.Turn.out_of_stack{} : Wn.Wasm.Turn}}
  SEP.TurnOutcome.not_done{
    hf_lt: {Nat.is_le(110n, f) == False{} : Bool},
    ht: {t == Wn.Wasm.Turn.not_done{} : Wn.Wasm.Turn}
  }


# Any-fuel Halt run branch
def SEP.turn_run_halt.lift(
  +f: Nat, +used_a: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs: List<&2, Nat>, +pw: Word(32n),
  +prev: List<&2, Word(8n)>, +prev_ptr: U32, +prev_len: U32,
  +hused_a: {Nat.is_le(used_a, 80n) == True{} : Bool},
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hple: {U32.is_le(p, 65536) == True{} : Bool},
  +hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
  +hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
  +hcov: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), SEP.w.dn(16n, U32.to_nat(p))) == True{} : Bool},
  +hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>},
  hb: Or({Nat.is_le(19n, Nat.sub(f, used_a)) == False{} : Bool} &
         {Wn.Wasm.call(Nat.sub(f, used_a), SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)),
            [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}],
            SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
          Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
         {Wn.Wasm.call(Nat.sub(f, used_a), SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)),
            [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}],
            SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
          Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{0}],
            SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, 0, es, ds, xs, ws, bits),
            List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n), 19n} : Wn.Wasm.Call})
) -> SEP.TurnOutcome<f, cn, pages, r,
  Wn.Wasm.turn.ran(Wn.Wasm.invoke(Nat.sub(f, used_a),
    Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r),
      SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs},
    Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}]), Nat.sub(f, used_a)),
  prev, Nil{}>:
  match hb:
    case Inl{p_nd}:
      (hf1, hnd) = p_nd
      +fx = SEP.mk_fixed(cn, pages, r)
      +s0 = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits)
      +hinv : {Wn.Wasm.invoke(Nat.sub(f, used_a), Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}]) == Wn.Wasm.Invoked.not_done{} : Wn.Wasm.Invoked} =
        Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx),
          Wn.Wasm.call(Nat.sub(f, used_a), fx, 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}], s0, cs),
          Wn.Wasm.Call.not_done{}, hnd)
      SEP.TurnOutcome.not_done{
        SEP.fuel_not_done_after_alloc(f, used_a, 19n, hused_a, {==}, hf1),
        Equal.cong(Wn.Wasm.Invoked, Wn.Wasm.Turn, inv => Wn.Wasm.turn.ran(inv, Nat.sub(f, used_a)),
          Wn.Wasm.invoke(Nat.sub(f, used_a), Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}]),
          Wn.Wasm.Invoked.not_done{}, hinv)}
    case Inr{hd}:
      +fx = SEP.mk_fixed(cn, pages, r)
      +m0 : Mm.Wasm.Mem = Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}
      +s0 = SEP.mk_store(ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits)
      +s1 = SEP.mk_store(ts, m0, hp, hlim, g2, 0, es, ds, xs, ws, bits)
      +cs2 = List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n)
      +inst1 : Wn.Wasm.Instance = Wn.Wasm.Instance{fx, s1, cs2}
      +hinv : {Wn.Wasm.invoke(Nat.sub(f, used_a), Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}]) ==
               Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{0}], inst1, 19n} : Wn.Wasm.Invoked} =
        Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx),
          Wn.Wasm.call(Nat.sub(f, used_a), fx, 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}], s0, cs),
          Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{0}], s1, cs2, 19n}, hd)
      +hout = SEP.run_output_eq(p, bytes, prev_ptr, prev_len, SEP.ex_fits_0_8(p, hge), hr0, hr4, SEP.ex_fits_of_le(p, prev_ptr, prev_len, hple, hcov))
      SEP.TurnOutcome.halt{{==},
        (%Equal.sym(Wn.Wasm.Invoked, Wn.Wasm.invoke(Nat.sub(f, used_a), Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}]),
           Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{0}], inst1, 19n}, hinv) :
           {Wn.Wasm.turn.ran(_, Nat.sub(f, used_a)) == Wn.Wasm.Turn.halt{prev} : Wn.Wasm.Turn}
         %Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.run.output(Some{m0}), Wn.Wasm.Outcome.result{Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr)}, hout) :
           {Wn.Wasm.turn.out_halt(_) == Wn.Wasm.Turn.halt{prev} : Wn.Wasm.Turn}
         Equal.cong(List<&2, Word(8n)>, Wn.Wasm.Turn, bs => Wn.Wasm.Turn.halt{bs},
           Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr), prev, hprev_eq))}

def SEP.turn_run_oos2.lift(
  +f: Nat, +used_a: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +s0: Ex.Wasm.Store, +s1: Ex.Wasm.Store, +cs: List<&2, Nat>, +pw: Word(32n), +lw: Word(32n),
  +prev: List<&2, Word(8n)>, +cur: List<&2, Word(8n)>,
  +hused_a: {Nat.is_le(used_a, 80n) == True{} : Bool},
  hb: Or({Nat.is_le(7n, Nat.sub(f, used_a)) == False{} : Bool} &
         {Wn.Wasm.call(Nat.sub(f, used_a), SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)),
            [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}], s0, cs) == Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
         {Wn.Wasm.call(Nat.sub(f, used_a), SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)),
            [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}], s0, cs) ==
          Wn.Wasm.Call.out_of_stack{s1, List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n)} : Wn.Wasm.Call})
) -> SEP.TurnOutcome<f, cn, pages, r,
  Wn.Wasm.turn.ran(Wn.Wasm.invoke(Nat.sub(f, used_a), Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s0, cs},
    Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}]), Nat.sub(f, used_a)),
  prev, cur>:
  match hb:
    case Inl{p_nd}:
      (hf1, hnd) = p_nd
      +fx = SEP.mk_fixed(cn, pages, r)
      +hinv : {Wn.Wasm.invoke(Nat.sub(f, used_a), Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}]) == Wn.Wasm.Invoked.not_done{} : Wn.Wasm.Invoked} =
        Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx),
          Wn.Wasm.call(Nat.sub(f, used_a), fx, 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}], s0, cs),
          Wn.Wasm.Call.not_done{}, hnd)
      SEP.TurnOutcome.not_done{
        SEP.fuel_not_done_after_alloc(f, used_a, 7n, hused_a, {==}, hf1),
        Equal.cong(Wn.Wasm.Invoked, Wn.Wasm.Turn, inv => Wn.Wasm.turn.ran(inv, Nat.sub(f, used_a)),
          Wn.Wasm.invoke(Nat.sub(f, used_a), Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}]),
          Wn.Wasm.Invoked.not_done{}, hinv)}
    case Inr{hoos}:
      +fx = SEP.mk_fixed(cn, pages, r)
      +cs2 = List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n)
      +hinv : {Wn.Wasm.invoke(Nat.sub(f, used_a), Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}]) ==
               Wn.Wasm.Invoked.out_of_stack{Wn.Wasm.Instance{fx, s1, cs2}} : Wn.Wasm.Invoked} =
        Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx),
          Wn.Wasm.call(Nat.sub(f, used_a), fx, 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}], s0, cs),
          Wn.Wasm.Call.out_of_stack{s1, cs2}, hoos)
      SEP.TurnOutcome.oos{
        Equal.cong(Wn.Wasm.Invoked, Wn.Wasm.Turn, inv => Wn.Wasm.turn.ran(inv, Nat.sub(f, used_a)),
          Wn.Wasm.invoke(Nat.sub(f, used_a), Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{lw}}]),
          Wn.Wasm.Invoked.out_of_stack{Wn.Wasm.Instance{fx, s1, cs2}}, hinv)}

def SEP.turn_run_halt.cs2(
  g2_ok: Bool,
  +f: Nat, +used_a: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs: List<&2, Nat>, +pw: Word(32n),
  +prev: List<&2, Word(8n)>, +prev_ptr: U32, +prev_len: U32,
  +hcs1: {Wn.Wasm.grants.call(cs, 1n) == True{} : Bool},
  +eg2: {Wn.Wasm.grants.call(List.drop(&2, Nat, cs, 1n), 2n) == g2_ok : Bool},
  +hused_a: {Nat.is_le(used_a, 80n) == True{} : Bool},
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hple: {U32.is_le(p, 65536) == True{} : Bool},
  +hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
  +hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
  +hcov: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), SEP.w.dn(16n, U32.to_nat(p))) == True{} : Bool},
  +hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>}
) -> SEP.TurnOutcome<f, cn, pages, r,
  Wn.Wasm.turn.ran(Wn.Wasm.invoke(Nat.sub(f, used_a),
    Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r),
      SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs},
    Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}]), Nat.sub(f, used_a)),
  prev, Nil{}>:
  match g2_ok:
    case False{}:
      +fx = SEP.mk_fixed(cn, pages, r)
      +m0 : Mm.Wasm.Mem = Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}
      +s0 = SEP.mk_store(ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits)
      +s1 = SEP.mk_store(ts, m0, hp, hlim, g2, 0, es, ds, xs, ws, bits)
      +cs2 = List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n)
      +hoos7 = SEP.call_run_oos2(0n, cn, pages, r, ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits, pw, Word.zero(32n), cs, hcs1, eg2)
      SEP.turn_run_oos2.lift(f, used_a, cn, pages, r, s0, s1, cs, pw, Word.zero(32n), prev, Nil{}, hused_a,
        SEP.call_any_fuel_bounded(Nat.sub(f, used_a), 7n, fx, 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)),
          [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}], s0, cs, Wn.Wasm.Call.out_of_stack{s1, cs2}, hoos7, {==}))
    case True{}:
      +fx = SEP.mk_fixed(cn, pages, r)
      +m0 : Mm.Wasm.Mem = Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}
      +s0 = SEP.mk_store(ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits)
      +s1 = SEP.mk_store(ts, m0, hp, hlim, g2, 0, es, ds, xs, ws, bits)
      +cs2 = List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n)
      +hd19 = SEP.call_run_halt_go(0n, cn, pages, r, ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits, pw, Word.zero(32n), cs, hcs1, eg2, {==})
      SEP.turn_run_halt.lift(f, used_a, cn, pages, r, ts, p, bytes, hp, hlim, g2, g3, es, ds, xs, ws, bits, cs, pw, prev, prev_ptr, prev_len,
        hused_a, hge, hple, hr0, hr4, hcov, hprev_eq,
        SEP.call_any_fuel_bounded(Nat.sub(f, used_a), 19n, fx, 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)),
          [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}], s0, cs, Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{0}], s1, cs2, 19n}, hd19, {==}))

def SEP.turn_run_halt.cs1(
  g1_ok: Bool,
  +f: Nat, +used_a: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs: List<&2, Nat>, +pw: Word(32n),
  +prev: List<&2, Word(8n)>, +prev_ptr: U32, +prev_len: U32,
  +eg1: {Wn.Wasm.grants.call(cs, 1n) == g1_ok : Bool},
  +hused_a: {Nat.is_le(used_a, 80n) == True{} : Bool},
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hple: {U32.is_le(p, 65536) == True{} : Bool},
  +hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
  +hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
  +hcov: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), SEP.w.dn(16n, U32.to_nat(p))) == True{} : Bool},
  +hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>}
) -> SEP.TurnOutcome<f, cn, pages, r,
  Wn.Wasm.turn.ran(Wn.Wasm.invoke(Nat.sub(f, used_a),
    Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r),
      SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs},
    Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}]), Nat.sub(f, used_a)),
  prev, Nil{}>:
  match g1_ok:
    case False{}:
      +fx = SEP.mk_fixed(cn, pages, r)
      +s0 = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes}, hp, hlim, g2, g3, es, ds, xs, ws, bits)
      +hoos = SEP.call_run_oos1(Nat.sub(f, used_a), fx, pw, Word.zero(32n), s0, cs, eg1)
      +hinv : {Wn.Wasm.invoke(Nat.sub(f, used_a), Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}]) ==
               Wn.Wasm.Invoked.out_of_stack{Wn.Wasm.Instance{fx, s0, List.drop(&2, Nat, cs, 1n)}} : Wn.Wasm.Invoked} =
        Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx),
          Wn.Wasm.call(Nat.sub(f, used_a), fx, 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}], s0, cs),
          Wn.Wasm.Call.out_of_stack{s0, List.drop(&2, Nat, cs, 1n)}, hoos)
      SEP.TurnOutcome.oos{
        Equal.cong(Wn.Wasm.Invoked, Wn.Wasm.Turn, inv => Wn.Wasm.turn.ran(inv, Nat.sub(f, used_a)),
          Wn.Wasm.invoke(Nat.sub(f, used_a), Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{0}]),
          Wn.Wasm.Invoked.out_of_stack{Wn.Wasm.Instance{fx, s0, List.drop(&2, Nat, cs, 1n)}}, hinv)}
    case True{}:
      SEP.turn_run_halt.cs2(Wn.Wasm.grants.call(List.drop(&2, Nat, cs, 1n), 2n), f, used_a, cn, pages, r, ts, p, bytes, hp, hlim, g2, g3, es, ds, xs, ws, bits, cs, pw,
        prev, prev_ptr, prev_len, eg1, {==}, hused_a, hge, hple, hr0, hr4, hcov, hprev_eq)

# Any-fuel Do run branch (maintaining StateInv)
def SEP.turn_run_do.lift(
  +f: Nat, +used_a: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes_w: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs: List<&2, Nat>, +pw: Word(32n), +kw: Word(32n),
  +prev: List<&2, Word(8n)>, +b: Word(8n), +bs: List<&2, Word(8n)>,
  +hused_a: {Nat.is_le(used_a, 80n) == True{} : Bool},
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hple: {U32.is_le(p, 65536) == True{} : Bool},
  +hhlim_eq: {Word.to_nat(64n, hlim) == SEP.w.dn(16n, U32.to_nat(p)) : Nat},
  +hhlim_f33: {SEP.fits_bits(33n, 64n, hlim) == True{} : Bool},
  +hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool},
  +hhp_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp)) == True{} : Bool},
  +hhp_le_lim: {Nat.is_le(Word.to_nat(64n, hp), Word.to_nat(64n, hlim)) == True{} : Bool},
  +hhp_al8: {SEP.is_aligned8(hp) == True{} : Bool},
  +hfl_w: {SEP.is_freelist_zero(bytes_w) == True{} : Bool},
  +hp8: {Nat.is_le(8n, Word.to_nat(32n, pw)) == True{} : Bool},
  +hcur_len: {List.length(&2, Word(8n), Con{b, bs}) == Word.to_nat(32n, kw) : Nat},
  +hbd_hp: {Nat.is_le(Nat.add(Word.to_nat(32n, pw), Word.to_nat(32n, kw)), Word.to_nat(64n, hp)) == True{} : Bool},
  +hcov: {Nat.is_le(Nat.add(Word.to_nat(32n, pw), Word.to_nat(32n, kw)), SEP.w.dn(16n, U32.to_nat(p))) == True{} : Bool},
  +hread_w: {Ex.Wasm.read.bytes(Word.to_nat(32n, kw), bytes_w, U32{pw}) == Con{b, bs} : List<&2, Word(8n)>},
  hb: Or({Nat.is_le(27n, Nat.sub(f, used_a)) == False{} : Bool} &
         {Wn.Wasm.call(Nat.sub(f, used_a), SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)),
            [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{kw}}],
            SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes_w}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
          Wn.Wasm.Call.not_done{} : Wn.Wasm.Call},
         {Wn.Wasm.call(Nat.sub(f, used_a), SEP.mk_fixed(cn, pages, r), 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)),
            [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{kw}}],
            SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes_w}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs) ==
          Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{3}],
            SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, SEP.store_hdr(bytes_w, pw, kw)}, hp, hlim, g2, 3, es, ds, xs, ws, bits),
            List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n), 27n} : Wn.Wasm.Call})
) -> SEP.TurnOutcome<f, cn, pages, r,
  Wn.Wasm.turn.ran(Wn.Wasm.invoke(Nat.sub(f, used_a),
    Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r),
      SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes_w}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs},
    Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{kw}}]), Nat.sub(f, used_a)),
  prev, Con{b, bs}>:
  match hb:
    case Inl{p_nd}:
      (hf1, hnd) = p_nd
      +fx = SEP.mk_fixed(cn, pages, r)
      +s0 = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes_w}, hp, hlim, g2, g3, es, ds, xs, ws, bits)
      +hinv : {Wn.Wasm.invoke(Nat.sub(f, used_a), Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{kw}}]) == Wn.Wasm.Invoked.not_done{} : Wn.Wasm.Invoked} =
        Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx),
          Wn.Wasm.call(Nat.sub(f, used_a), fx, 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{kw}}], s0, cs),
          Wn.Wasm.Call.not_done{}, hnd)
      SEP.TurnOutcome.not_done{
        SEP.fuel_not_done_after_alloc(f, used_a, 27n, hused_a, {==}, hf1),
        Equal.cong(Wn.Wasm.Invoked, Wn.Wasm.Turn, inv => Wn.Wasm.turn.ran(inv, Nat.sub(f, used_a)),
          Wn.Wasm.invoke(Nat.sub(f, used_a), Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{kw}}]),
          Wn.Wasm.Invoked.not_done{}, hinv)}
    case Inr{hd}:
      +fx = SEP.mk_fixed(cn, pages, r)
      +bytes_out = SEP.store_hdr(bytes_w, pw, kw)
      +s0 = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes_w}, hp, hlim, g2, g3, es, ds, xs, ws, bits)
      +s_out = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes_out}, hp, hlim, g2, 3, es, ds, xs, ws, bits)
      +cs2 = List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n)
      +inst_out : Wn.Wasm.Instance = Wn.Wasm.Instance{fx, s_out, cs2}
      +hinv : {Wn.Wasm.invoke(Nat.sub(f, used_a), Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{kw}}]) ==
               Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{3}], inst_out, 27n} : Wn.Wasm.Invoked} =
        Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx),
          Wn.Wasm.call(Nat.sub(f, used_a), fx, 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{kw}}], s0, cs),
          Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{3}], s_out, cs2, 27n}, hd)
      +hr0 = SEP.read32_store_hdr_0(bytes_w, pw, kw)
      +hr4 = SEP.read32_store_hdr_4(bytes_w, pw, kw)
      +hout = SEP.run_output_eq(p, bytes_out, U32{pw}, U32{kw}, SEP.ex_fits_0_8(p, hge), hr0, hr4, SEP.ex_fits_of_le(p, U32{pw}, U32{kw}, hple, hcov))
      +hbytes_eq : {Ex.Wasm.read.bytes(Word.to_nat(32n, kw), bytes_out, U32{pw}) == Con{b, bs} : List<&2, Word(8n)>} =
        Equal.trans(List<&2, Word(8n)>,
          Ex.Wasm.read.bytes(Word.to_nat(32n, kw), bytes_out, U32{pw}),
          Ex.Wasm.read.bytes(Word.to_nat(32n, kw), bytes_w, U32{pw}),
          Con{b, bs},
          SEP.with_two32({Ex.Wasm.read.bytes(Word.to_nat(32n, kw), bytes_out, U32{pw}) == Ex.Wasm.read.bytes(Word.to_nat(32n, kw), bytes_w, U32{pw}) : List<&2, Word(8n)>},
            +T => h1 => h2 =>
              SEP.read_bytes_store_hdr(Word.to_nat(32n, kw), bytes_w, pw, kw, U32{pw}, T, h1, hp8,
                SEP.le_trans(Nat.add(Word.to_nat(32n, pw), Word.to_nat(32n, kw)), SEP.w.dn(16n, U32.to_nat(p)), T, hcov,
                  (%h2 : {Nat.is_le(SEP.w.dn(16n, U32.to_nat(p)), _) == True{} : Bool}
                   SEP.dn_le(16n, U32.to_nat(p), U32.to_nat(65536),
                     Equal.trans(Bool, Nat.is_le(U32.to_nat(p), U32.to_nat(65536)), U32.is_le(p, 65536), True{},
                       Equal.sym(Bool, U32.is_le(p, 65536), Nat.is_le(U32.to_nat(p), U32.to_nat(65536)), SEP.w.u32.le(p, 65536)), hple)))))),
          hread_w)
      +inv2 : SEP.StateInv<s_out, Con{b, bs}> =
        SEP.StateInv.mk{ts, p, bytes_out, hp, hlim, g2, 3, es, ds, xs, ws, bits, U32{pw}, U32{kw},
          {==}, hge, hple, hhlim_eq, hhlim_f33, hhp_f33, hhp_ge64k, hhp_le_lim, hhp_al8,
          SEP.freelist_zero_store_hdr(bytes_w, pw, kw, hfl_w), hr0, hr4, hcur_len, hbd_hp, hbytes_eq}
      SEP.TurnOutcome.effect{s_out, cs2, Nat.sub(Nat.sub(f, used_a), 27n), used_a, b, bs, {==},
        (%Equal.sym(Wn.Wasm.Invoked, Wn.Wasm.invoke(Nat.sub(f, used_a), Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{kw}}]),
           Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{3}], inst_out, 27n}, hinv) :
           {Wn.Wasm.turn.ran(_, Nat.sub(f, used_a)) == Wn.Wasm.Turn.effect{Con{b, bs}, inst_out, Nat.sub(Nat.sub(f, used_a), 27n)} : Wn.Wasm.Turn}
         %Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.run.output(Some{Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes_out}}),
           Wn.Wasm.Outcome.result{Ex.Wasm.read.bytes(Word.to_nat(32n, kw), bytes_out, U32{pw})}, hout) :
           {Wn.Wasm.turn.out_effect(_, inst_out, Nat.sub(Nat.sub(f, used_a), 27n)) == Wn.Wasm.Turn.effect{Con{b, bs}, inst_out, Nat.sub(Nat.sub(f, used_a), 27n)} : Wn.Wasm.Turn}
         Equal.cong(List<&2, Word(8n)>, Wn.Wasm.Turn, req => Wn.Wasm.Turn.effect{req, inst_out, Nat.sub(Nat.sub(f, used_a), 27n)},
           Ex.Wasm.read.bytes(Word.to_nat(32n, kw), bytes_out, U32{pw}), Con{b, bs}, hbytes_eq)),
        inv2, hused_a, {==}}

def SEP.turn_run_do.cs2(
  g2_ok: Bool,
  +f: Nat, +used_a: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes_w: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs: List<&2, Nat>, +pw: Word(32n), +kw: Word(32n),
  +prev: List<&2, Word(8n)>, +b: Word(8n), +bs: List<&2, Word(8n)>,
  +hcs1: {Wn.Wasm.grants.call(cs, 1n) == True{} : Bool},
  +eg2: {Wn.Wasm.grants.call(List.drop(&2, Nat, cs, 1n), 2n) == g2_ok : Bool},
  +hused_a: {Nat.is_le(used_a, 80n) == True{} : Bool},
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hple: {U32.is_le(p, 65536) == True{} : Bool},
  +hhlim_eq: {Word.to_nat(64n, hlim) == SEP.w.dn(16n, U32.to_nat(p)) : Nat},
  +hhlim_f33: {SEP.fits_bits(33n, 64n, hlim) == True{} : Bool},
  +hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool},
  +hhp_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp)) == True{} : Bool},
  +hhp_le_lim: {Nat.is_le(Word.to_nat(64n, hp), Word.to_nat(64n, hlim)) == True{} : Bool},
  +hhp_al8: {SEP.is_aligned8(hp) == True{} : Bool},
  +hfl_w: {SEP.is_freelist_zero(bytes_w) == True{} : Bool},
  +hp8: {Nat.is_le(8n, Word.to_nat(32n, pw)) == True{} : Bool},
  +hcur_len: {List.length(&2, Word(8n), Con{b, bs}) == Word.to_nat(32n, kw) : Nat},
  +hbd_hp: {Nat.is_le(Nat.add(Word.to_nat(32n, pw), Word.to_nat(32n, kw)), Word.to_nat(64n, hp)) == True{} : Bool},
  +hcov: {Nat.is_le(Nat.add(Word.to_nat(32n, pw), Word.to_nat(32n, kw)), SEP.w.dn(16n, U32.to_nat(p))) == True{} : Bool},
  +hread_w: {Ex.Wasm.read.bytes(Word.to_nat(32n, kw), bytes_w, U32{pw}) == Con{b, bs} : List<&2, Word(8n)>},
  +hnz: {U32.is_zero(U32{kw}) == False{} : Bool}
) -> SEP.TurnOutcome<f, cn, pages, r,
  Wn.Wasm.turn.ran(Wn.Wasm.invoke(Nat.sub(f, used_a),
    Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r),
      SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes_w}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs},
    Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{kw}}]), Nat.sub(f, used_a)),
  prev, Con{b, bs}>:
  match g2_ok:
    case False{}:
      +fx = SEP.mk_fixed(cn, pages, r)
      +m0 : Mm.Wasm.Mem = Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes_w}
      +s0 = SEP.mk_store(ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits)
      +s1 = SEP.mk_store(ts, m0, hp, hlim, g2, 0, es, ds, xs, ws, bits)
      +cs2 = List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n)
      +hoos7 = SEP.call_run_oos2(0n, cn, pages, r, ts, m0, hp, hlim, g2, g3, es, ds, xs, ws, bits, pw, kw, cs, hcs1, eg2)
      SEP.turn_run_oos2.lift(f, used_a, cn, pages, r, s0, s1, cs, pw, kw, prev, Con{b, bs}, hused_a,
        SEP.call_any_fuel_bounded(Nat.sub(f, used_a), 7n, fx, 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)),
          [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{kw}}], s0, cs, Wn.Wasm.Call.out_of_stack{s1, cs2}, hoos7, {==}))
    case True{}:
      +fx = SEP.mk_fixed(cn, pages, r)
      +s0 = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes_w}, hp, hlim, g2, g3, es, ds, xs, ws, bits)
      +s_out = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, SEP.store_hdr(bytes_w, pw, kw)}, hp, hlim, g2, 3, es, ds, xs, ws, bits)
      +cs2 = List.drop(&2, Nat, List.drop(&2, Nat, cs, 1n), 1n)
      +hd27 = SEP.call_run_do_go(0n, cn, pages, r, ts, p, bytes_w, hp, hlim, g2, g3, es, ds, xs, ws, bits, pw, kw, cs, hge, hcs1, eg2, hnz)
      SEP.turn_run_do.lift(f, used_a, cn, pages, r, ts, p, bytes_w, hp, hlim, g2, g3, es, ds, xs, ws, bits, cs, pw, kw, prev, b, bs,
        hused_a, hge, hple, hhlim_eq, hhlim_f33, hhp_f33, hhp_ge64k, hhp_le_lim, hhp_al8, hfl_w, hp8, hcur_len, hbd_hp, hcov, hread_w,
        SEP.call_any_fuel_bounded(Nat.sub(f, used_a), 27n, fx, 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)),
          [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{kw}}], s0, cs, Wn.Wasm.Call.done{[Sx.Wasm.Value.i32{3}], s_out, cs2, 27n}, hd27, {==}))

def SEP.turn_run_do.cs1(
  g1_ok: Bool,
  +f: Nat, +used_a: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +ts: List<&2, Ex.Wasm.Tab>, +p: U32, +bytes_w: Mm.Wasm.Bytes,
  +hp: Word(64n), +hlim: Word(64n), +g2: Word(64n), +g3: U32,
  +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs: List<&2, Nat>, +pw: Word(32n), +kw: Word(32n),
  +prev: List<&2, Word(8n)>, +b: Word(8n), +bs: List<&2, Word(8n)>,
  +eg1: {Wn.Wasm.grants.call(cs, 1n) == g1_ok : Bool},
  +hused_a: {Nat.is_le(used_a, 80n) == True{} : Bool},
  +hge: {U32.is_ge(p, 2) == True{} : Bool},
  +hple: {U32.is_le(p, 65536) == True{} : Bool},
  +hhlim_eq: {Word.to_nat(64n, hlim) == SEP.w.dn(16n, U32.to_nat(p)) : Nat},
  +hhlim_f33: {SEP.fits_bits(33n, 64n, hlim) == True{} : Bool},
  +hhp_f33: {SEP.fits_bits(33n, 64n, hp) == True{} : Bool},
  +hhp_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp)) == True{} : Bool},
  +hhp_le_lim: {Nat.is_le(Word.to_nat(64n, hp), Word.to_nat(64n, hlim)) == True{} : Bool},
  +hhp_al8: {SEP.is_aligned8(hp) == True{} : Bool},
  +hfl_w: {SEP.is_freelist_zero(bytes_w) == True{} : Bool},
  +hp8: {Nat.is_le(8n, Word.to_nat(32n, pw)) == True{} : Bool},
  +hcur_len: {List.length(&2, Word(8n), Con{b, bs}) == Word.to_nat(32n, kw) : Nat},
  +hbd_hp: {Nat.is_le(Nat.add(Word.to_nat(32n, pw), Word.to_nat(32n, kw)), Word.to_nat(64n, hp)) == True{} : Bool},
  +hcov: {Nat.is_le(Nat.add(Word.to_nat(32n, pw), Word.to_nat(32n, kw)), SEP.w.dn(16n, U32.to_nat(p))) == True{} : Bool},
  +hread_w: {Ex.Wasm.read.bytes(Word.to_nat(32n, kw), bytes_w, U32{pw}) == Con{b, bs} : List<&2, Word(8n)>},
  +hnz: {U32.is_zero(U32{kw}) == False{} : Bool}
) -> SEP.TurnOutcome<f, cn, pages, r,
  Wn.Wasm.turn.ran(Wn.Wasm.invoke(Nat.sub(f, used_a),
    Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r),
      SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes_w}, hp, hlim, g2, g3, es, ds, xs, ws, bits), cs},
    Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{kw}}]), Nat.sub(f, used_a)),
  prev, Con{b, bs}>:
  match g1_ok:
    case False{}:
      +fx = SEP.mk_fixed(cn, pages, r)
      +s0 = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p), None{}, bytes_w}, hp, hlim, g2, g3, es, ds, xs, ws, bits)
      +hoos = SEP.call_run_oos1(Nat.sub(f, used_a), fx, pw, kw, s0, cs, eg1)
      +hinv : {Wn.Wasm.invoke(Nat.sub(f, used_a), Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{kw}}]) ==
               Wn.Wasm.Invoked.out_of_stack{Wn.Wasm.Instance{fx, s0, List.drop(&2, Nat, cs, 1n)}} : Wn.Wasm.Invoked} =
        Equal.cong(Wn.Wasm.Call, Wn.Wasm.Invoked, c => Wn.Wasm.invoked(c, fx),
          Wn.Wasm.call(Nat.sub(f, used_a), fx, 1n, RP.RP.func_of(1, RP.RP.code.host_run(8)), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{kw}}], s0, cs),
          Wn.Wasm.Call.out_of_stack{s0, List.drop(&2, Nat, cs, 1n)}, hoos)
      SEP.TurnOutcome.oos{
        Equal.cong(Wn.Wasm.Invoked, Wn.Wasm.Turn, inv => Wn.Wasm.turn.ran(inv, Nat.sub(f, used_a)),
          Wn.Wasm.invoke(Nat.sub(f, used_a), Wn.Wasm.Instance{fx, s0, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{U32{pw}}, Sx.Wasm.Value.i32{U32{kw}}]),
          Wn.Wasm.Invoked.out_of_stack{Wn.Wasm.Instance{fx, s0, List.drop(&2, Nat, cs, 1n)}}, hinv)}
    case True{}:
      SEP.turn_run_do.cs2(Wn.Wasm.grants.call(List.drop(&2, Nat, cs, 1n), 2n), f, used_a, cn, pages, r, ts, p, bytes_w, hp, hlim, g2, g3, es, ds, xs, ws, bits, cs, pw, kw,
        prev, b, bs, eg1, {==}, hused_a, hge, hple, hhlim_eq, hhlim_f33, hhp_f33, hhp_ge64k, hhp_le_lim, hhp_al8, hfl_w, hp8, hcur_len, hbd_hp, hcov, hread_w, hnz)

# Helper: 128n <= SEP.w.dn(16n, 1n) without normalizing 65536n!
def SEP.le_128_dn16() -> {Nat.is_le(128n, SEP.w.dn(16n, 1n)) == True{} : Bool}:
  %Equal.sym(Nat, SEP.w.dn(16n, 1n), SEP.w.dn(7n, SEP.w.dn(9n, 1n)), {==}) : {Nat.is_le(128n, _) == True{} : Bool}
  %Equal.sym(Nat, 128n, SEP.w.dn(7n, 1n), {==}) : {Nat.is_le(_, SEP.w.dn(7n, SEP.w.dn(9n, 1n))) == True{} : Bool}
  SEP.dn_le(7n, 1n, SEP.w.dn(9n, 1n), {==})

# Single turn after alloc succeeded
def SEP.turn_after_alloc_ok(
  +f: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +p2: U32, +bytes: Mm.Wasm.Bytes, +hp0: Word(64n), +new_hp: Word(64n), +new_hlim: Word(64n),
  +g2: Word(64n), +g3: U32,
  +ts: List<&2, Ex.Wasm.Tab>, +es: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, List<&2, Word(8n)>>,
  +xs: List<&2, Ex.Wasm.Exn>, +ws2: List<&2, Bool>, +bits: List<&2, Bool>,
  +cs2: List<&2, Nat>, +used: Nat, ret_a: U32, +kw: Word(32n),
  +prev: List<&2, Word(8n)>, cur: List<&2, Word(8n)>, +prev_ptr: U32, +prev_len: U32,
  +hlen: {List.length(&2, Word(8n), cur) == Word.to_nat(32n, kw) : Nat},
  +hused_le: {Nat.is_le(used, 80n) == True{} : Bool},
  +hret_eq: {ret_a == Ex.Wasm.u32(Word.add(64n, hp0, Rt.Rt.u64(8, 0))) : U32},
  +hhp0_f33: {SEP.fits_bits(33n, 64n, hp0) == True{} : Bool},
  +hhp0_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp0)) == True{} : Bool},
  +hspan: {Nat.is_le(Nat.add(Nat.add(Word.to_nat(64n, hp0), 8n), Word.to_nat(32n, kw)), Word.to_nat(64n, new_hp)) == True{} : Bool},
  +hp2_ge2: {U32.is_ge(p2, 2) == True{} : Bool},
  +hp2_le65536: {U32.is_le(p2, 65536) == True{} : Bool},
  +hhlim_eq: {Word.to_nat(64n, new_hlim) == SEP.w.dn(16n, U32.to_nat(p2)) : Nat},
  +hhlim_f33: {SEP.fits_bits(33n, 64n, new_hlim) == True{} : Bool},
  +hnh_f33: {SEP.fits_bits(33n, 64n, new_hp) == True{} : Bool},
  +hnh_ge64k: {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, new_hp)) == True{} : Bool},
  +hnh_le_lim: {Nat.is_le(Word.to_nat(64n, new_hp), Word.to_nat(64n, new_hlim)) == True{} : Bool},
  +hnh_al8: {SEP.is_aligned8(new_hp) == True{} : Bool},
  +hfl: {SEP.is_freelist_zero(bytes) == True{} : Bool},
  +hr0: {Ex.Wasm.read32(bytes, 0) == Ex.Wasm.Peek{prev_ptr, bytes} : Ex.Wasm.Peek<U32>},
  +hr4: {Ex.Wasm.read32(bytes, 4) == Ex.Wasm.Peek{prev_len, bytes} : Ex.Wasm.Peek<U32>},
  +hprev_len: {List.length(&2, Word(8n), prev) == U32.to_nat(prev_len) : Nat},
  +hprev_bd_hp0: {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), Word.to_nat(64n, hp0)) == True{} : Bool},
  +hprev_eq: {Ex.Wasm.read.bytes(U32.to_nat(prev_len), bytes, prev_ptr) == prev : List<&2, Word(8n)>}
) -> SEP.TurnOutcome<f, cn, pages, r,
  Wn.Wasm.turn.input.of(Some{Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p2), None{}, bytes}}, Nat.sub(f, used),
    Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r),
      SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p2), None{}, bytes}, new_hp, new_hlim, g2, g3, es, ds, xs, ws2, bits), cs2},
    ret_a, U32{kw}, cur),
  prev, cur>:
  match ret_a cur:
    case U32{+aw} Nil{}:
      +hkw0 : {U32{kw} == 0 : U32} = SEP.eq0_to_u32_zero(U32{kw}, Equal.sym(Nat, 0n, Word.to_nat(32n, kw), hlen))
      +haw_le_lim : {Nat.is_le(Word.to_nat(32n, aw), SEP.w.dn(16n, U32.to_nat(p2))) == True{} : Bool} =
        SEP.le_trans(Word.to_nat(32n, aw), Word.to_nat(64n, Word.add(64n, hp0, Rt.Rt.u64(8, 0))), SEP.w.dn(16n, U32.to_nat(p2)),
          (%Equal.sym(U32, U32{aw}, Ex.Wasm.u32(Word.add(64n, hp0, Rt.Rt.u64(8, 0))), hret_eq) : {Nat.is_le(U32.to_nat(_), Word.to_nat(64n, Word.add(64n, hp0, Rt.Rt.u64(8, 0)))) == True{} : Bool}
           SEP.u32_of_w64_le_nat(Word.add(64n, hp0, Rt.Rt.u64(8, 0)))),
          SEP.le_trans(Word.to_nat(64n, Word.add(64n, hp0, Rt.Rt.u64(8, 0))), Word.to_nat(64n, new_hp), SEP.w.dn(16n, U32.to_nat(p2)),
            (%Equal.sym(Nat, Word.to_nat(64n, Word.add(64n, hp0, Rt.Rt.u64(8, 0))), Nat.add(Word.to_nat(64n, hp0), 8n), SEP.hp8_nat(hp0, hhp0_f33)) :
               {Nat.is_le(_, Word.to_nat(64n, new_hp)) == True{} : Bool}
             SEP.le_trans(Nat.add(Word.to_nat(64n, hp0), 8n), Nat.add(Nat.add(Word.to_nat(64n, hp0), 8n), Word.to_nat(32n, kw)), Word.to_nat(64n, new_hp),
               SEP.le_add_r(Nat.add(Word.to_nat(64n, hp0), 8n), Word.to_nat(32n, kw)), hspan)),
            (%hhlim_eq : {Nat.is_le(Word.to_nat(64n, new_hp), _) == True{} : Bool}; hnh_le_lim)))
      +hfits0 : {Ex.Wasm.fits(p2, U32{aw}, 0) == True{} : Bool} = SEP.ex_fits_zero_len(p2, U32{aw}, hp2_le65536, haw_le_lim)
      +hprev_cov : {Nat.is_le(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), SEP.w.dn(16n, U32.to_nat(p2))) == True{} : Bool} =
        SEP.le_trans(Nat.add(U32.to_nat(prev_ptr), U32.to_nat(prev_len)), Word.to_nat(64n, hp0), SEP.w.dn(16n, U32.to_nat(p2)),
          hprev_bd_hp0,
          SEP.le_trans(Word.to_nat(64n, hp0), Word.to_nat(64n, new_hp), SEP.w.dn(16n, U32.to_nat(p2)),
            SEP.le_trans(Word.to_nat(64n, hp0), Nat.add(Word.to_nat(64n, hp0), 8n), Word.to_nat(64n, new_hp),
              SEP.le_add_r(Word.to_nat(64n, hp0), 8n),
              SEP.le_trans(Nat.add(Word.to_nat(64n, hp0), 8n), Nat.add(Nat.add(Word.to_nat(64n, hp0), 8n), Word.to_nat(32n, kw)), Word.to_nat(64n, new_hp),
                SEP.le_add_r(Nat.add(Word.to_nat(64n, hp0), 8n), Word.to_nat(32n, kw)), hspan)),
            (%hhlim_eq : {Nat.is_le(Word.to_nat(64n, new_hp), _) == True{} : Bool}; hnh_le_lim)))
      +fx = SEP.mk_fixed(cn, pages, r)
      +s_in = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p2), None{}, bytes}, new_hp, new_hlim, g2, g3, es, ds, xs, ws2, bits)
      %Equal.sym(U32, Ex.Wasm.u32(Ex.Wasm.w64(p2)), p2, SEP.u32_w64_round(p2)) :
        SEP.TurnOutcome<f, cn, pages, r,
          Wn.Wasm.turn.written32(Ex.Wasm.fits(_, U32{aw}, U32{kw}), Nat.sub(f, used), Wn.Wasm.Instance{fx, s_in, cs2},
            Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p2), None{}, bytes}, U32{aw}, U32{kw}), prev, Nil{}>
      %Equal.sym(U32, U32{kw}, 0, hkw0) :
        SEP.TurnOutcome<f, cn, pages, r,
          Wn.Wasm.turn.written32(Ex.Wasm.fits(p2, U32{aw}, _), Nat.sub(f, used), Wn.Wasm.Instance{fx, s_in, cs2},
            Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p2), None{}, bytes}, U32{aw}, _), prev, Nil{}>
      %Equal.sym(Bool, Ex.Wasm.fits(p2, U32{aw}, 0), True{}, hfits0) :
        SEP.TurnOutcome<f, cn, pages, r,
          Wn.Wasm.turn.written32(_, Nat.sub(f, used), Wn.Wasm.Instance{fx, s_in, cs2},
            Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p2), None{}, bytes}, U32{aw}, 0), prev, Nil{}>
      SEP.turn_run_halt.cs1(Wn.Wasm.grants.call(cs2, 1n), f, used, cn, pages, r, ts, p2, bytes, new_hp, new_hlim, g2, g3, es, ds, xs, ws2, bits, cs2, aw,
        prev, prev_ptr, prev_len, {==}, hused_le, hp2_ge2, hp2_le65536, hr0, hr4, hprev_cov, hprev_eq)
    case U32{+aw} Con{+b, +bs}:
      +cur_l : List<&2, Word(8n)> = Con{b, bs}
      +hnz = SEP.u32_nz_of_succ(U32{kw}, List.length(&2, Word(8n), bs), hlen)
      +hp8_w = Word.add(64n, hp0, Rt.Rt.u64(8, 0))
      +hp8_n = SEP.hp8_nat(hp0, hhp0_f33)
      +haw_nat : {Word.to_nat(32n, aw) == Nat.add(Word.to_nat(64n, hp0), 8n) : Nat} =
        SEP.with_two32({Word.to_nat(32n, aw) == Nat.add(Word.to_nat(64n, hp0), 8n) : Nat}, +T => +h1 => +h2 =>
          +hlim_le_T : {Nat.is_le(SEP.w.dn(16n, U32.to_nat(p2)), T) == True{} : Bool} =
            (%h2 : {Nat.is_le(SEP.w.dn(16n, U32.to_nat(p2)), _) == True{} : Bool}
             SEP.dn_le(16n, U32.to_nat(p2), U32.to_nat(65536),
               Equal.trans(Bool, Nat.is_le(U32.to_nat(p2), U32.to_nat(65536)), U32.is_le(p2, 65536), True{},
                 Equal.sym(Bool, U32.is_le(p2, 65536), Nat.is_le(U32.to_nat(p2), U32.to_nat(65536)), SEP.w.u32.le(p2, 65536)), hp2_le65536)))
          +hlt_T : {Nat.is_lt(Word.to_nat(64n, hp8_w), T) == True{} : Bool} =
            (%Equal.sym(Bool, Nat.is_lt(Word.to_nat(64n, hp8_w), T), Nat.is_le(1n+Word.to_nat(64n, hp8_w), T), SEP.w.lt.le1(Word.to_nat(64n, hp8_w), T)) :
               {_ == True{} : Bool}
             %Equal.sym(Nat, Word.to_nat(64n, hp8_w), Nat.add(Word.to_nat(64n, hp0), 8n), hp8_n) : {Nat.is_le(1n+_, T) == True{} : Bool}
             SEP.le_trans(1n+Nat.add(Word.to_nat(64n, hp0), 8n), Nat.add(Nat.add(Word.to_nat(64n, hp0), 8n), Word.to_nat(32n, kw)), T,
               (%hlen :
                  {Nat.is_le(1n+Nat.add(Word.to_nat(64n, hp0), 8n), Nat.add(Nat.add(Word.to_nat(64n, hp0), 8n), _)) == True{} : Bool}
                %Equal.sym(Nat, Nat.add(Nat.add(Word.to_nat(64n, hp0), 8n), 1n+List.length(&2, Word(8n), bs)),
                  1n+Nat.add(Nat.add(Word.to_nat(64n, hp0), 8n), List.length(&2, Word(8n), bs)),
                  WA.add.succ(Nat.add(Word.to_nat(64n, hp0), 8n), List.length(&2, Word(8n), bs))) :
                  {Nat.is_le(1n+Nat.add(Word.to_nat(64n, hp0), 8n), _) == True{} : Bool}
                SEP.le_add_r(Nat.add(Word.to_nat(64n, hp0), 8n), List.length(&2, Word(8n), bs))),
               SEP.le_trans(Nat.add(Nat.add(Word.to_nat(64n, hp0), 8n), Word.to_nat(32n, kw)), Word.to_nat(64n, new_hp), T, hspan,
                 SEP.le_trans(Word.to_nat(64n, new_hp), SEP.w.dn(16n, U32.to_nat(p2)), T,
                   (%hhlim_eq : {Nat.is_le(Word.to_nat(64n, new_hp), _) == True{} : Bool}; hnh_le_lim), hlim_le_T))))
          +hf32 = SEP.fits32_of_lt_T(T, h1, hp8_w, hlt_T)
          Equal.trans(Nat, Word.to_nat(32n, aw), Word.to_nat(64n, hp8_w), Nat.add(Word.to_nat(64n, hp0), 8n),
            Equal.trans(Nat, U32.to_nat(U32{aw}), U32.to_nat(Ex.Wasm.u32(hp8_w)), Word.to_nat(64n, hp8_w),
              Equal.cong(U32, Nat, u => U32.to_nat(u), U32{aw}, Ex.Wasm.u32(hp8_w), hret_eq),
              SEP.fits_low_nat(32n, 32n, hp8_w, hf32)),
            hp8_n))
      +haw_ge128 : {Nat.is_le(128n, Word.to_nat(32n, aw)) == True{} : Bool} =
        (%Equal.sym(Nat, Word.to_nat(32n, aw), Nat.add(Word.to_nat(64n, hp0), 8n), haw_nat) : {Nat.is_le(128n, _) == True{} : Bool}
         SEP.le_trans(128n, SEP.w.dn(16n, 1n), Nat.add(Word.to_nat(64n, hp0), 8n), SEP.le_128_dn16(),
           SEP.le_trans(SEP.w.dn(16n, 1n), Word.to_nat(64n, hp0), Nat.add(Word.to_nat(64n, hp0), 8n), hhp0_ge64k, SEP.le_add_r(Word.to_nat(64n, hp0), 8n))))
      +haw_ge8 : {Nat.is_le(8n, Word.to_nat(32n, aw)) == True{} : Bool} = SEP.le_trans(8n, 128n, Word.to_nat(32n, aw), {==}, haw_ge128)
      +hbd_hp : {Nat.is_le(Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, kw)), Word.to_nat(64n, new_hp)) == True{} : Bool} =
        (%Equal.sym(Nat, Word.to_nat(32n, aw), Nat.add(Word.to_nat(64n, hp0), 8n), haw_nat) :
           {Nat.is_le(Nat.add(_, Word.to_nat(32n, kw)), Word.to_nat(64n, new_hp)) == True{} : Bool}
         hspan)
      +hcov : {Nat.is_le(Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, kw)), SEP.w.dn(16n, U32.to_nat(p2))) == True{} : Bool} =
        SEP.le_trans(Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, kw)), Word.to_nat(64n, new_hp), SEP.w.dn(16n, U32.to_nat(p2)),
          hbd_hp, (%hhlim_eq : {Nat.is_le(Word.to_nat(64n, new_hp), _) == True{} : Bool}; hnh_le_lim))
      +hfits = SEP.ex_fits_of_le(p2, U32{aw}, U32{kw}, hp2_le65536, hcov)
      +bytes_w = Ex.Wasm.write.bytes(cur_l, U32{aw}, bytes)
      +hfl_w : {SEP.is_freelist_zero(bytes_w) == True{} : Bool} =
        SEP.with_two32({SEP.is_freelist_zero(bytes_w) == True{} : Bool}, +T => +h1 => +h2 =>
          +hbd_T : {Nat.is_le(Nat.add(Word.to_nat(32n, aw), List.length(&2, Word(8n), cur_l)), T) == True{} : Bool} =
            (%Equal.sym(Nat, List.length(&2, Word(8n), cur_l), Word.to_nat(32n, kw), hlen) : {Nat.is_le(Nat.add(Word.to_nat(32n, aw), _), T) == True{} : Bool}
             SEP.le_trans(Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, kw)), SEP.w.dn(16n, U32.to_nat(p2)), T, hcov,
               (%h2 : {Nat.is_le(SEP.w.dn(16n, U32.to_nat(p2)), _) == True{} : Bool}
                SEP.dn_le(16n, U32.to_nat(p2), U32.to_nat(65536),
                  Equal.trans(Bool, Nat.is_le(U32.to_nat(p2), U32.to_nat(65536)), U32.is_le(p2, 65536), True{},
                    Equal.sym(Bool, U32.is_le(p2, 65536), Nat.is_le(U32.to_nat(p2), U32.to_nat(65536)), SEP.w.u32.le(p2, 65536)), hp2_le65536)))))
          SEP.freelist_zero_write_bytes(cur_l, U32{aw}, bytes, T, h1, haw_ge128, hbd_T, hfl))
      +hread_w : {Ex.Wasm.read.bytes(Word.to_nat(32n, kw), bytes_w, U32{aw}) == cur_l : List<&2, Word(8n)>} =
        (%hlen : {Ex.Wasm.read.bytes(_, bytes_w, U32{aw}) == cur_l : List<&2, Word(8n)>}
         SEP.with_two32({Ex.Wasm.read.bytes(List.length(&2, Word(8n), cur_l), bytes_w, U32{aw}) == cur_l : List<&2, Word(8n)>}, +T => +h1 => +h2 =>
           +hbd_T : {Nat.is_le(Nat.add(Word.to_nat(32n, aw), List.length(&2, Word(8n), cur_l)), T) == True{} : Bool} =
             (%Equal.sym(Nat, List.length(&2, Word(8n), cur_l), Word.to_nat(32n, kw), hlen) : {Nat.is_le(Nat.add(Word.to_nat(32n, aw), _), T) == True{} : Bool}
              SEP.le_trans(Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, kw)), SEP.w.dn(16n, U32.to_nat(p2)), T, hcov,
                (%h2 : {Nat.is_le(SEP.w.dn(16n, U32.to_nat(p2)), _) == True{} : Bool}
                 SEP.dn_le(16n, U32.to_nat(p2), U32.to_nat(65536),
                   Equal.trans(Bool, Nat.is_le(U32.to_nat(p2), U32.to_nat(65536)), U32.is_le(p2, 65536), True{},
                     Equal.sym(Bool, U32.is_le(p2, 65536), Nat.is_le(U32.to_nat(p2), U32.to_nat(65536)), SEP.w.u32.le(p2, 65536)), hp2_le65536)))))
           SEP.read_after_write_bytes(cur_l, U32{aw}, bytes, T, h1, hbd_T)))
      +fx = SEP.mk_fixed(cn, pages, r)
      +s_in = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p2), None{}, bytes}, new_hp, new_hlim, g2, g3, es, ds, xs, ws2, bits)
      %Equal.sym(U32, Ex.Wasm.u32(Ex.Wasm.w64(p2)), p2, SEP.u32_w64_round(p2)) :
        SEP.TurnOutcome<f, cn, pages, r,
          Wn.Wasm.turn.written32(Ex.Wasm.fits(_, U32{aw}, U32{kw}), Nat.sub(f, used), Wn.Wasm.Instance{fx, s_in, cs2},
            Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p2), None{}, bytes_w}, U32{aw}, U32{kw}), prev, cur_l>
      %Equal.sym(Bool, Ex.Wasm.fits(p2, U32{aw}, U32{kw}), True{}, hfits) :
        SEP.TurnOutcome<f, cn, pages, r,
          Wn.Wasm.turn.written32(_, Nat.sub(f, used), Wn.Wasm.Instance{fx, s_in, cs2},
            Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p2), None{}, bytes_w}, U32{aw}, U32{kw}), prev, cur_l>
      SEP.turn_run_do.cs1(Wn.Wasm.grants.call(cs2, 1n), f, used, cn, pages, r, ts, p2, bytes_w, new_hp, new_hlim, g2, g3, es, ds, xs, ws2, bits, cs2, aw, kw,
        prev, b, bs, {==}, hused_le, hp2_ge2, hp2_le65536, hhlim_eq, hhlim_f33, hnh_f33, hnh_ge64k, hnh_le_lim, hnh_al8, hfl_w, haw_ge8, hlen, hbd_hp, hcov, hread_w, hnz)

def SEP.turn_spec.after_alloc(
  +f: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +kw: Word(32n),
  +prev: List<&2, Word(8n)>, +cur: List<&2, Word(8n)>,
  +hlen: {List.length(&2, Word(8n), cur) == Word.to_nat(32n, kw) : Nat},
  ao: SEP.AllocOutcome<f, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s, cs}, kw, prev>
) -> SEP.TurnOutcome<f, cn, pages, r,
  Wn.Wasm.turn.alloced(Wn.Wasm.invoke(f, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s, cs}, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]), f, U32{kw}, cur),
  prev, cur>:
  match ao:
    case SEP.AllocOutcome.not_done{hflt, hinv}:
      +fx = SEP.mk_fixed(cn, pages, r)
      SEP.TurnOutcome.not_done{
        SEP.le_false_of_le_le_false(80n, 110n, f, {==}, hflt),
        Equal.cong(Wn.Wasm.Invoked, Wn.Wasm.Turn, x => Wn.Wasm.turn.alloced(x, f, U32{kw}, cur),
          Wn.Wasm.invoke(f, Wn.Wasm.Instance{fx, s, cs}, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]), Wn.Wasm.Invoked.not_done{}, hinv)}
    case SEP.AllocOutcome.oos{+inst2, hinv}:
      +fx = SEP.mk_fixed(cn, pages, r)
      SEP.TurnOutcome.oos{
        Equal.cong(Wn.Wasm.Invoked, Wn.Wasm.Turn, x => Wn.Wasm.turn.alloced(x, f, U32{kw}, cur),
          Wn.Wasm.invoke(f, Wn.Wasm.Instance{fx, s, cs}, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]), Wn.Wasm.Invoked.out_of_stack{inst2}, hinv)}
    case SEP.AllocOutcome.oom{+inst2, +used, hinv}:
      +fx = SEP.mk_fixed(cn, pages, r)
      SEP.TurnOutcome.oom{
        Equal.cong(Wn.Wasm.Invoked, Wn.Wasm.Turn, x => Wn.Wasm.turn.alloced(x, f, U32{kw}, cur),
          Wn.Wasm.invoke(f, Wn.Wasm.Instance{fx, s, cs}, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]),
          Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{4294967295}], inst2, used}, hinv)}
    case SEP.AllocOutcome.ok{+p2, +bytes, +hp0, +new_hp, +new_hlim, +g2, +g3, +ts, +es, +ds, +xs, +ws2, +bits, +cs2, +used, +ret_a, +prev_ptr, +prev_len,
      hinv, hused_le, hne_neg1, hret_eq, hhp0_f33, hhp0_ge64k, hspan, hp2_ge2, hp2_le65536, hhlim_eq, hhlim_f33, hnh_f33, hnh_ge64k, hnh_le_lim, hnh_al8,
      hfl, hr0, hr4, hprev_len, hprev_bd_hp0, hprev_eq}:
      +fx = SEP.mk_fixed(cn, pages, r)
      +s2 = SEP.mk_store(ts, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(p2), None{}, bytes}, new_hp, new_hlim, g2, g3, es, ds, xs, ws2, bits)
      %Equal.sym(Wn.Wasm.Invoked,
        Wn.Wasm.invoke(f, Wn.Wasm.Instance{fx, s, cs}, Wn.Wasm.name.alloc(), [Sx.Wasm.Value.i32{U32{kw}}]),
        Wn.Wasm.Invoked.values{[Sx.Wasm.Value.i32{ret_a}], Wn.Wasm.Instance{fx, s2, cs2}, used}, hinv) :
        SEP.TurnOutcome<f, cn, pages, r, Wn.Wasm.turn.alloced(_, f, U32{kw}, cur), prev, cur>
      %Equal.sym(Bool, U32.is_eq(ret_a, 4294967295), False{}, hne_neg1) :
        SEP.TurnOutcome<f, cn, pages, r, Wn.Wasm.turn.alloced.if(_, Nat.sub(f, used), Wn.Wasm.Instance{fx, s2, cs2}, ret_a, U32{kw}, cur), prev, cur>
      SEP.turn_after_alloc_ok(f, cn, pages, r, p2, bytes, hp0, new_hp, new_hlim, g2, g3, ts, es, ds, xs, ws2, bits, cs2, used, ret_a, kw,
        prev, cur, prev_ptr, prev_len, hlen, hused_le, hret_eq, hhp0_f33, hhp0_ge64k, hspan, hp2_ge2, hp2_le65536, hhlim_eq, hhlim_f33,
        hnh_f33, hnh_ge64k, hnh_le_lim, hnh_al8, hfl, hr0, hr4, hprev_len, hprev_bd_hp0, hprev_eq)

def SEP.turn_spec.sized(
  mlen: Maybe<&2, U32>,
  +f: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +prev: List<&2, Word(8n)>, +cur: List<&2, Word(8n)>,
  elen: {Wn.Wasm.length32(cur) == mlen : Maybe<&2, U32>},
  inv: SEP.StateInv<s, prev>
) -> SEP.TurnOutcome<f, cn, pages, r,
  Wn.Wasm.turn.sized(mlen, f, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s, cs}, cur),
  prev, cur>:
  match mlen:
    case None{}: SEP.TurnOutcome.oom{{==}}
    case Some{U32{+kw}}:
      +hlen = SEP.len32_some(cur, U32{kw}, elen)
      SEP.turn_spec.after_alloc(f, cn, pages, r, s, cs, kw, prev, cur, hlen,
        SEP.invoke_alloc_spec(f, cn, pages, r, s, cs, kw, prev, inv))

def SEP.turn_spec(
  +f: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +prev: List<&2, Word(8n)>, +cur: List<&2, Word(8n)>,
  inv: SEP.StateInv<s, prev>
) -> SEP.TurnOutcome<f, cn, pages, r,
  Wn.Wasm.turn(f, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s, cs}, cur),
  prev, cur>:
  SEP.turn_spec.sized(Wn.Wasm.length32(cur), f, cn, pages, r, s, cs, prev, cur, {==}, inv)

# 5b. Multi-Turn Induction, Instantiation, Main Theorem & Corollaries
# -------------------------------------------------------------------

def SEP.trace_cons(req: List<&2, Word(8n)>, tr: Sn.Session.Trace) -> Sn.Session.Trace:
  match tr:
    case Sn.Session.Trace.halt{reqs, out}: Sn.Session.Trace.halt{Con{req, reqs}, out}
    case Sn.Session.Trace.yield{reqs}: Sn.Session.Trace.yield{Con{req, reqs}}

def SEP.expected_trace.go(rs: List<&2, List<&2, Word(8n)>>, prev: List<&2, Word(8n)>, cur: List<&2, Word(8n)>) -> Sn.Session.Trace:
  match rs cur:
    case _ Nil{}: Sn.Session.Trace.halt{Nil{}, prev}
    case Nil{} Con{b, bs}: Sn.Session.Trace.yield{[Con{b, bs}]}
    case Con{r, rs2} Con{+b, +bs}: SEP.trace_cons(Con{b, bs}, SEP.expected_trace.go(rs2, Con{b, bs}, r))

def SEP.expected_trace(prev: List<&2, Word(8n)>, cur: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>) -> Sn.Session.Trace:
  SEP.expected_trace.go(rs, prev, cur)

def SEP.expected_trace_nil(prev: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>) ->
  {SEP.expected_trace(prev, Nil{}, rs) == Sn.Session.Trace.halt{Nil{}, prev} : Sn.Session.Trace}:
  match rs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def SEP.run_session_turn_halt(rs: List<&2, List<&2, Word(8n)>>, out: List<&2, Word(8n)>) ->
  {Wn.Wasm.run_session.turn(rs, Wn.Wasm.Turn.halt{out}) == Wn.Wasm.SessionOutcome.halt{Nil{}, out} : Wn.Wasm.SessionOutcome}:
  match rs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def SEP.run_session_turn_oom(rs: List<&2, List<&2, Word(8n)>>) ->
  {Wn.Wasm.run_session.turn(rs, Wn.Wasm.Turn.out_of_memory{}) == Wn.Wasm.SessionOutcome.out_of_memory{} : Wn.Wasm.SessionOutcome}:
  match rs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def SEP.run_session_turn_oos(rs: List<&2, List<&2, Word(8n)>>) ->
  {Wn.Wasm.run_session.turn(rs, Wn.Wasm.Turn.out_of_stack{}) == Wn.Wasm.SessionOutcome.out_of_stack{} : Wn.Wasm.SessionOutcome}:
  match rs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def SEP.run_session_turn_nd(rs: List<&2, List<&2, Word(8n)>>) ->
  {Wn.Wasm.run_session.turn(rs, Wn.Wasm.Turn.not_done{}) == Wn.Wasm.SessionOutcome.not_done{} : Wn.Wasm.SessionOutcome}:
  match rs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def SEP.session_cons_outcome(req: List<&2, Word(8n)>, tr: Sn.Session.Trace) ->
  {Wn.Wasm.session.cons(req, Ss.Session.outcome_of(tr)) == Ss.Session.outcome_of(SEP.trace_cons(req, tr)) : Wn.Wasm.SessionOutcome}:
  match tr:
    case Sn.Session.Trace.halt{_, _}: {==}
    case Sn.Session.Trace.yield{_}: {==}

type SEP.SessionAllowed<f: Nat, rs: List<&2, List<&2, Word(8n)>>, out: Wn.Wasm.SessionOutcome, tr: Sn.Session.Trace> is Data:
  SEP.SessionAllowed.trace{h: {out == Ss.Session.outcome_of(tr) : Wn.Wasm.SessionOutcome}}
  SEP.SessionAllowed.oom{h: {out == Wn.Wasm.SessionOutcome.out_of_memory{} : Wn.Wasm.SessionOutcome}}
  SEP.SessionAllowed.oos{h: {out == Wn.Wasm.SessionOutcome.out_of_stack{} : Wn.Wasm.SessionOutcome}}
  SEP.SessionAllowed.refused{h: {out == Wn.Wasm.SessionOutcome.refused{} : Wn.Wasm.SessionOutcome}}
  SEP.SessionAllowed.not_done{
    hf_lt: {Nat.is_le(SEP.fuel_needed(rs), f) == False{} : Bool},
    h: {out == Wn.Wasm.SessionOutcome.not_done{} : Wn.Wasm.SessionOutcome}
  }

def SEP.fuel_ind_false.if(b: Bool, +f: Nat, +used_a: Nat, +rs2: List<&2, List<&2, Word(8n)>>, +r1: List<&2, Word(8n)>,
  eb: {Nat.is_le(SEP.fuel_needed(Con{r1, rs2}), f) == b : Bool},
  hused_a: {Nat.is_le(used_a, 80n) == True{} : Bool},
  hleft_lt: {Nat.is_le(SEP.fuel_needed(rs2), Nat.sub(Nat.sub(f, used_a), 27n)) == False{} : Bool}
) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}:
      +hgood = SEP.fuel_step_sub(f, used_a, 27n, SEP.fuel_needed(rs2), hused_a, {==}, eb)
      WF.ft({True{} == False{} : Bool},
        Equal.trans(Bool, False{}, Nat.is_le(SEP.fuel_needed(rs2), Nat.sub(Nat.sub(f, used_a), 27n)), True{},
          Equal.sym(Bool, Nat.is_le(SEP.fuel_needed(rs2), Nat.sub(Nat.sub(f, used_a), 27n)), False{}, hleft_lt), hgood))

def SEP.fuel_ind_false(+f: Nat, +used_a: Nat, +r1: List<&2, Word(8n)>, +rs2: List<&2, List<&2, Word(8n)>>,
  hused_a: {Nat.is_le(used_a, 80n) == True{} : Bool},
  hleft_lt: {Nat.is_le(SEP.fuel_needed(rs2), Nat.sub(Nat.sub(f, used_a), 27n)) == False{} : Bool}
) -> {Nat.is_le(SEP.fuel_needed(Con{r1, rs2}), f) == False{} : Bool}:
  SEP.fuel_ind_false.if(Nat.is_le(SEP.fuel_needed(Con{r1, rs2}), f), f, used_a, rs2, r1, {==}, hused_a, hleft_lt)

def SEP.session_allowed_cons(
  +f: Nat, +used_a: Nat, +left: Nat,
  +req: List<&2, Word(8n)>, +r1: List<&2, Word(8n)>, +rs2: List<&2, List<&2, Word(8n)>>,
  +out2: Wn.Wasm.SessionOutcome, +tr2: Sn.Session.Trace,
  hused_a: {Nat.is_le(used_a, 80n) == True{} : Bool},
  hleft_eq: {left == Nat.sub(Nat.sub(f, used_a), 27n) : Nat},
  al2: SEP.SessionAllowed<left, rs2, out2, tr2>
) -> SEP.SessionAllowed<f, Con{r1, rs2}, Wn.Wasm.session.cons(req, out2), SEP.trace_cons(req, tr2)>:
  match al2:
    case SEP.SessionAllowed.trace{h}:
      SEP.SessionAllowed.trace{
        Equal.trans(Wn.Wasm.SessionOutcome,
          Wn.Wasm.session.cons(req, out2), Wn.Wasm.session.cons(req, Ss.Session.outcome_of(tr2)), Ss.Session.outcome_of(SEP.trace_cons(req, tr2)),
          Equal.cong(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome, o => Wn.Wasm.session.cons(req, o), out2, Ss.Session.outcome_of(tr2), h),
          SEP.session_cons_outcome(req, tr2))}
    case SEP.SessionAllowed.oom{h}:
      SEP.SessionAllowed.oom{
        Equal.cong(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome, o => Wn.Wasm.session.cons(req, o), out2, Wn.Wasm.SessionOutcome.out_of_memory{}, h)}
    case SEP.SessionAllowed.oos{h}:
      SEP.SessionAllowed.oos{
        Equal.cong(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome, o => Wn.Wasm.session.cons(req, o), out2, Wn.Wasm.SessionOutcome.out_of_stack{}, h)}
    case SEP.SessionAllowed.refused{h}:
      SEP.SessionAllowed.refused{
        Equal.cong(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome, o => Wn.Wasm.session.cons(req, o), out2, Wn.Wasm.SessionOutcome.refused{}, h)}
    case SEP.SessionAllowed.not_done{hleft_lt, h}:
      +hleft_lt2 : {Nat.is_le(SEP.fuel_needed(rs2), Nat.sub(Nat.sub(f, used_a), 27n)) == False{} : Bool} =
        (%hleft_eq : {Nat.is_le(SEP.fuel_needed(rs2), _) == False{} : Bool}; hleft_lt)
      SEP.SessionAllowed.not_done{
        SEP.fuel_ind_false(f, used_a, r1, rs2, hused_a, hleft_lt2),
        Equal.cong(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome, o => Wn.Wasm.session.cons(req, o), out2, Wn.Wasm.SessionOutcome.not_done{}, h)}

def SEP.list_is_con(-A: Data, l: List<&2, A>) -> Bool:
  match l:
    case Nil{}: False{}
    case Con{_, _}: True{}

def SEP.list_head_or(-A: Data, d: A, l: List<&2, A>) -> A:
  match l:
    case Nil{}: d
    case Con{a, _}: a

def SEP.list_tail_or(-A: Data, d: List<&2, A>, l: List<&2, A>) -> List<&2, A>:
  match l:
    case Nil{}: d
    case Con{_, b}: b

def SEP.nil_ne_con(-A: Data, +x: A, +xs: List<&2, A>, h: {Nil{} == Con{x, xs} : List<&2, A>}) -> Empty:
  WF.ft(Empty, Equal.cong(List<&2, A>, Bool, l => SEP.list_is_con(A, l), Nil{}, Con{x, xs}, h))

def SEP.con_head(-A: Data, +x: A, +xs: List<&2, A>, +y: A, +ys: List<&2, A>, h: {Con{x, xs} == Con{y, ys} : List<&2, A>}) -> {x == y : A}:
  Equal.cong(List<&2, A>, A, l => SEP.list_head_or(A, x, l), Con{x, xs}, Con{y, ys}, h)

def SEP.con_tail(-A: Data, +x: A, +xs: List<&2, A>, +y: A, +ys: List<&2, A>, h: {Con{x, xs} == Con{y, ys} : List<&2, A>}) -> {xs == ys : List<&2, A>}:
  Equal.cong(List<&2, A>, List<&2, A>, l => SEP.list_tail_or(A, xs, l), Con{x, xs}, Con{y, ys}, h)

def SEP.run_session_turn_ind.effect(
  rs: List<&2, List<&2, Word(8n)>>,
  +f: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +t: Wn.Wasm.Turn, +prev: List<&2, Word(8n)>, +cur: List<&2, Word(8n)>,
  +s2: Ex.Wasm.Store, +cs2: List<&2, Nat>, +left: Nat, +used_a: Nat, +b: Word(8n), +bs: List<&2, Word(8n)>,
  +hcur: {cur == Con{b, bs} : List<&2, Word(8n)>},
  +ht: {t == Wn.Wasm.Turn.effect{cur, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s2, cs2}, left} : Wn.Wasm.Turn},
  inv2: SEP.StateInv<s2, cur>,
  hused_a: {Nat.is_le(used_a, 80n) == True{} : Bool},
  hleft_eq: {left == Nat.sub(Nat.sub(f, used_a), 27n) : Nat},
  ih: @+r1: List<&2, Word(8n)> -> @+rs2: List<&2, List<&2, Word(8n)>> -> {rs == Con{r1, rs2} : List<&2, List<&2, Word(8n)>>} ->
      @+f2: Nat -> @+s3: Ex.Wasm.Store -> @+cs3: List<&2, Nat> -> @+prev2: List<&2, Word(8n)> ->
      SEP.StateInv<s3, prev2> ->
      SEP.SessionAllowed<f2, rs2, Wn.Wasm.run_session.turn(rs2, Wn.Wasm.turn(f2, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s3, cs3}, r1)), SEP.expected_trace(prev2, r1, rs2)>
) -> SEP.SessionAllowed<f, rs, Wn.Wasm.run_session.turn(rs, t), SEP.expected_trace(prev, cur, rs)>:
  match rs:
    case Nil{}:
      %Equal.sym(List<&2, Word(8n)>, cur, Con{b, bs}, hcur) : SEP.SessionAllowed<f, Nil{}, Wn.Wasm.run_session.turn(Nil{}, t), SEP.expected_trace(prev, _, Nil{})>
      %Equal.sym(Wn.Wasm.Turn, t, Wn.Wasm.Turn.effect{Con{b, bs}, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s2, cs2}, left},
        (%hcur : {t == Wn.Wasm.Turn.effect{_, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s2, cs2}, left} : Wn.Wasm.Turn}; ht)) :
        SEP.SessionAllowed<f, Nil{}, Wn.Wasm.run_session.turn(Nil{}, _), Sn.Session.Trace.yield{[Con{b, bs}]}>
      SEP.SessionAllowed.trace{{==}}
    case Con{+r1, +rs2}:
      %Equal.sym(List<&2, Word(8n)>, cur, Con{b, bs}, hcur) : SEP.SessionAllowed<f, Con{r1, rs2}, Wn.Wasm.run_session.turn(Con{r1, rs2}, t), SEP.expected_trace(prev, _, Con{r1, rs2})>
      +inv2c : SEP.StateInv<s2, Con{b, bs}> = (%hcur : SEP.StateInv<s2, _>; inv2)
      %Equal.sym(Wn.Wasm.Turn, t, Wn.Wasm.Turn.effect{Con{b, bs}, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s2, cs2}, left},
        (%hcur : {t == Wn.Wasm.Turn.effect{_, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s2, cs2}, left} : Wn.Wasm.Turn}; ht)) :
        SEP.SessionAllowed<f, Con{r1, rs2}, Wn.Wasm.run_session.turn(Con{r1, rs2}, _), SEP.trace_cons(Con{b, bs}, SEP.expected_trace(Con{b, bs}, r1, rs2))>
      SEP.session_allowed_cons(f, used_a, left, Con{b, bs}, r1, rs2,
        Wn.Wasm.run_session.turn(rs2, Wn.Wasm.turn(left, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s2, cs2}, r1)),
        SEP.expected_trace(Con{b, bs}, r1, rs2),
        hused_a, hleft_eq, ih(r1, rs2, {==}, left, s2, cs2, Con{b, bs}, inv2c))

def SEP.run_session_turn_ind.step(
  +rs: List<&2, List<&2, Word(8n)>>,
  +f: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +t: Wn.Wasm.Turn, +prev: List<&2, Word(8n)>, +cur: List<&2, Word(8n)>,
  to: SEP.TurnOutcome<f, cn, pages, r, t, prev, cur>,
  ih: @+r1: List<&2, Word(8n)> -> @+rs2: List<&2, List<&2, Word(8n)>> -> {rs == Con{r1, rs2} : List<&2, List<&2, Word(8n)>>} ->
      @+f2: Nat -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> -> @+prev2: List<&2, Word(8n)> ->
      SEP.StateInv<s2, prev2> ->
      SEP.SessionAllowed<f2, rs2, Wn.Wasm.run_session.turn(rs2, Wn.Wasm.turn(f2, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s2, cs2}, r1)), SEP.expected_trace(prev2, r1, rs2)>
) -> SEP.SessionAllowed<f, rs, Wn.Wasm.run_session.turn(rs, t), SEP.expected_trace(prev, cur, rs)>:
  match to:
    case SEP.TurnOutcome.halt{hcur, ht}:
      %Equal.sym(List<&2, Word(8n)>, cur, Nil{}, hcur) : SEP.SessionAllowed<f, rs, Wn.Wasm.run_session.turn(rs, t), SEP.expected_trace(prev, _, rs)>
      %Equal.sym(Sn.Session.Trace, SEP.expected_trace(prev, Nil{}, rs), Sn.Session.Trace.halt{Nil{}, prev}, SEP.expected_trace_nil(prev, rs)) :
        SEP.SessionAllowed<f, rs, Wn.Wasm.run_session.turn(rs, t), _>
      %Equal.sym(Wn.Wasm.Turn, t, Wn.Wasm.Turn.halt{prev}, ht) : SEP.SessionAllowed<f, rs, Wn.Wasm.run_session.turn(rs, _), Sn.Session.Trace.halt{Nil{}, prev}>
      SEP.SessionAllowed.trace{SEP.run_session_turn_halt(rs, prev)}
    case SEP.TurnOutcome.oom{ht}:
      %Equal.sym(Wn.Wasm.Turn, t, Wn.Wasm.Turn.out_of_memory{}, ht) : SEP.SessionAllowed<f, rs, Wn.Wasm.run_session.turn(rs, _), SEP.expected_trace(prev, cur, rs)>
      SEP.SessionAllowed.oom{SEP.run_session_turn_oom(rs)}
    case SEP.TurnOutcome.oos{ht}:
      %Equal.sym(Wn.Wasm.Turn, t, Wn.Wasm.Turn.out_of_stack{}, ht) : SEP.SessionAllowed<f, rs, Wn.Wasm.run_session.turn(rs, _), SEP.expected_trace(prev, cur, rs)>
      SEP.SessionAllowed.oos{SEP.run_session_turn_oos(rs)}
    case SEP.TurnOutcome.not_done{hf_lt, ht}:
      %Equal.sym(Wn.Wasm.Turn, t, Wn.Wasm.Turn.not_done{}, ht) : SEP.SessionAllowed<f, rs, Wn.Wasm.run_session.turn(rs, _), SEP.expected_trace(prev, cur, rs)>
      SEP.SessionAllowed.not_done{SEP.le_false_of_le_le_false(110n, SEP.fuel_needed(rs), f, SEP.fuel_needed_ge_110(rs), hf_lt), SEP.run_session_turn_nd(rs)}
    case SEP.TurnOutcome.effect{+s2, +cs2, +left, +used_a, +b, +bs, hcur, ht, inv2, hused_a, hleft_eq}:
      SEP.run_session_turn_ind.effect(rs, f, cn, pages, r, t, prev, cur, s2, cs2, left, used_a, b, bs, hcur, ht, inv2, hused_a, hleft_eq, ih)

def SEP.run_session_turn_ind(
  rs: List<&2, List<&2, Word(8n)>>,
  +f: Nat, +cn: List<&2, U32>, +pages: Word(64n), +r: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +prev: List<&2, Word(8n)>, +cur: List<&2, Word(8n)>,
  inv: SEP.StateInv<s, prev>
) -> SEP.SessionAllowed<f, rs,
  Wn.Wasm.run_session.turn(rs, Wn.Wasm.turn(f, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s, cs}, cur)),
  SEP.expected_trace(prev, cur, rs)>:
  match rs:
    case Nil{}:
      SEP.run_session_turn_ind.step(Nil{}, f, cn, pages, r,
        Wn.Wasm.turn(f, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s, cs}, cur), prev, cur,
        SEP.turn_spec(f, cn, pages, r, s, cs, prev, cur, inv),
        +r1 => +rs2 => h => +f2 => +s2 => +cs2 => +prev2 => inv2 =>
          Empty.absurd(
            SEP.SessionAllowed<f2, rs2, Wn.Wasm.run_session.turn(rs2, Wn.Wasm.turn(f2, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s2, cs2}, r1)), SEP.expected_trace(prev2, r1, rs2)>,
            SEP.nil_ne_con(List<&2, Word(8n)>, r1, rs2, h)))
    case Con{+r1, +rs2}:
      SEP.run_session_turn_ind.step(Con{r1, rs2}, f, cn, pages, r,
        Wn.Wasm.turn(f, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s, cs}, cur), prev, cur,
        SEP.turn_spec(f, cn, pages, r, s, cs, prev, cur, inv),
        +r1p => +rs2p => +h => +f2 => +s2 => +cs2 => +prev2 => inv2 =>
          (%SEP.con_tail(List<&2, Word(8n)>, r1, rs2, r1p, rs2p, h) :
             SEP.SessionAllowed<f2, _, Wn.Wasm.run_session.turn(_, Wn.Wasm.turn(f2, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s2, cs2}, r1p)), SEP.expected_trace(prev2, r1p, _)>
           %SEP.con_head(List<&2, Word(8n)>, r1, rs2, r1p, rs2p, h) :
             SEP.SessionAllowed<f2, rs2, Wn.Wasm.run_session.turn(rs2, Wn.Wasm.turn(f2, Wn.Wasm.Instance{SEP.mk_fixed(cn, pages, r), s2, cs2}, _)), SEP.expected_trace(prev2, _, rs2)>
           SEP.run_session_turn_ind(rs2, f2, cn, pages, r, s2, cs2, prev2, r1, inv2)))

# Initial StateInv for instantiated Router.emit_session_module()
def SEP.init_state_inv(+ws: List<&2, Bool>, +bits: List<&2, Bool>) ->
  SEP.StateInv<
    SEP.mk_store(Nil{}, Mm.Wasm.Mem{False{}, Rt.Rt.u64(2, 0), None{}, Mm.Wasm.Bytes.zero{}},
      Rt.Rt.u64(65536, 0), Rt.Rt.u64(131072, 0), Word.zero(64n), 0, Nil{}, Nil{}, Nil{}, ws, bits),
    Nil{}>:
  +h64 = SEP.u64_65536_nat()
  +h128 = SEP.u64_131072_nat()
  +hge64 : {Nat.is_le(SEP.w.dn(16n, 1n), Word.to_nat(64n, Rt.Rt.u64(65536, 0))) == True{} : Bool} =
    (%Equal.sym(Nat, Word.to_nat(64n, Rt.Rt.u64(65536, 0)), SEP.w.dn(16n, 1n), h64) : {Nat.is_le(SEP.w.dn(16n, 1n), _) == True{} : Bool}
     SEP.le_refl(SEP.w.dn(16n, 1n)))
  +hle_lim : {Nat.is_le(Word.to_nat(64n, Rt.Rt.u64(65536, 0)), Word.to_nat(64n, Rt.Rt.u64(131072, 0))) == True{} : Bool} =
    (%Equal.sym(Nat, Word.to_nat(64n, Rt.Rt.u64(65536, 0)), SEP.w.dn(16n, 1n), h64) : {Nat.is_le(_, Word.to_nat(64n, Rt.Rt.u64(131072, 0))) == True{} : Bool}
     %Equal.sym(Nat, Word.to_nat(64n, Rt.Rt.u64(131072, 0)), SEP.w.dn(16n, 2n), h128) : {Nat.is_le(SEP.w.dn(16n, 1n), _) == True{} : Bool}
     SEP.dn_le(16n, 1n, 2n, {==}))
  SEP.StateInv.mk{Nil{}, 2, Mm.Wasm.Bytes.zero{}, Rt.Rt.u64(65536, 0), Rt.Rt.u64(131072, 0), Word.zero(64n), 0,
    Nil{}, Nil{}, Nil{}, ws, bits, 0, 0,
    {==}, {==}, {==}, h128, {==}, {==}, hge64, hle_lim, {==}, SEP.freelist_zero_init(),
    {==}, {==}, {==}, SEP.le_zero(Word.to_nat(64n, Rt.Rt.u64(65536, 0))), {==}}

# Goal 3 Main Theorem: Multi-turn `Wasm.run_session` correctness on `Router.emit_session_module()`
def SEP.session_module_multi_turn.rb(
  +f: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>,
  rb: Ex.Wasm.Relaxed & List<&2, Bool>
) -> SEP.SessionAllowed<f, rs,
  Wn.Wasm.run_session.made(f,
    Wn.Wasm.instantiate.relaxed(rb, f, SEP.session_mod(), [Mm.Wasm.Mem{False{}, Rt.Rt.u64(2, 0), None{}, Mm.Wasm.Bytes.zero{}}], pages, grows, calls),
    i, rs),
  SEP.expected_trace(Nil{}, i, rs)>:
  (+r0, +bits0) = rb
  +cn0 = Vd.Wasm.valid.canon(RP.RP.base_types(), RP.RP.base_types(), Nil{}, 0)
  +s0 = SEP.mk_store(Nil{}, Mm.Wasm.Mem{False{}, Rt.Rt.u64(2, 0), None{}, Mm.Wasm.Bytes.zero{}},
    Rt.Rt.u64(65536, 0), Rt.Rt.u64(131072, 0), Word.zero(64n), 0, Nil{}, Nil{}, Nil{}, grows, bits0)
  %Equal.sym(Nat, Nat.sub(f, 0n), f, SEP.sub_zero(f)) :
    SEP.SessionAllowed<f, rs,
      Wn.Wasm.run_session.turn(rs, Wn.Wasm.turn(_, Wn.Wasm.Instance{SEP.mk_fixed(cn0, pages, r0), s0, calls}, i)),
      SEP.expected_trace(Nil{}, i, rs)>
  SEP.run_session_turn_ind(rs, f, cn0, pages, r0, s0, calls, Nil{}, i, SEP.init_state_inv(grows, bits0))

def SEP.session_module_multi_turn.mem(
  ok_mem: Bool,
  +f: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>
) -> SEP.SessionAllowed<f, rs,
  Wn.Wasm.run_session.made(f,
    Wn.Wasm.instantiate.sized(
      Wn.Wasm.mems.if(ok_mem, Mm.Wasm.Mem.alloc(False{}, Rt.Rt.u64(2, 0), None{}), u => Some{Nil{}}),
      f, SEP.session_mod(), pages, grows, calls, Wn.Wasm.relaxed(Ex.Wasm.bits(11n, bits))),
    i, rs),
  SEP.expected_trace(Nil{}, i, rs)>:
  match ok_mem:
    case False{}: SEP.SessionAllowed.oom{{==}}
    case True{}: SEP.session_module_multi_turn.rb(f, i, rs, pages, grows, calls, Wn.Wasm.relaxed(Ex.Wasm.bits(11n, bits)))

def SEP.session_module_multi_turn.acc(
  accepts: Bool,
  +f: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +pages: Word(64n), +grows: List<&2, Bool>, +calls: List<&2, Nat>, +bits: List<&2, Bool>
) -> SEP.SessionAllowed<f, rs,
  Wn.Wasm.run_session.made(f,
    Wn.Wasm.instantiate.accepted(accepts, f, SEP.session_mod(), pages, grows, calls, bits),
    i, rs),
  SEP.expected_trace(Nil{}, i, rs)>:
  match accepts:
    case False{}: SEP.SessionAllowed.refused{{==}}
    case True{}: SEP.session_module_multi_turn.mem(Cmp.is_le(Word.cmp(64n, Rt.Rt.u64(2, 0), pages)), f, i, rs, pages, grows, calls, bits)

def SEP.session_module_multi_turn.of(
  +f: Nat, +w: List<&2, Word(8n)>, +m: Sx.Wasm.Module,
  +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, eng: Wn.Wasm.Engine,
  hdec: {Dc.Wasm.decode.module(w) == Some{m} : Maybe<&2, Sx.Wasm.Module>},
  hval: {Vd.Wasm.valid.module(m) == True{} : Bool},
  hm: {m == SEP.session_mod() : Sx.Wasm.Module}
) -> SEP.SessionAllowed<f, rs,
  Wn.Wasm.run_session(f, w, i, rs, eng),
  SEP.expected_trace(Nil{}, i, rs)>:
  match eng:
    case Wn.Wasm.Engine{+pages, +grows, +accepts, +calls, +bits}:
      %Equal.sym(Maybe<&2, Sx.Wasm.Module>, Dc.Wasm.decode.module(w), Some{m}, hdec) :
        SEP.SessionAllowed<f, rs, Wn.Wasm.run_session.made(f, Wn.Wasm.instantiate.decoded(f, _, Wn.Wasm.Engine{pages, grows, accepts, calls, bits}), i, rs), SEP.expected_trace(Nil{}, i, rs)>
      %Equal.sym(Bool, Vd.Wasm.valid.module(m), True{}, hval) :
        SEP.SessionAllowed<f, rs, Wn.Wasm.run_session.made(f, Wn.Wasm.instantiate.valid(_, f, m, Wn.Wasm.Engine{pages, grows, accepts, calls, bits}), i, rs), SEP.expected_trace(Nil{}, i, rs)>
      %Equal.sym(Sx.Wasm.Module, m, SEP.session_mod(), hm) :
        SEP.SessionAllowed<f, rs, Wn.Wasm.run_session.made(f, Wn.Wasm.instantiate.accepted(accepts, f, _, pages, grows, calls, bits), i, rs), SEP.expected_trace(Nil{}, i, rs)>
      SEP.session_module_multi_turn.acc(accepts, f, i, rs, pages, grows, calls, bits)

def SEP.session_module_multi_turn(
  +f: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +eng: Wn.Wasm.Engine
) -> SEP.SessionAllowed<f, rs,
  Wn.Wasm.run_session(f, Rtr.Router.emit_session_module(), i, rs, eng),
  SEP.expected_trace(Nil{}, i, rs)>:
  SEP.session_module_multi_turn.of(f, Rtr.Router.emit_session_module(), RP.RP.linked_module(RP.RP.code.session_entry()), i, rs, eng,
    RP.RP.decode_session_module(), RP.RP.valid_session_module(), {==})

# Corollaries of SEP.session_module_multi_turn
# --------------------------------------------

def SEP.outcome_tag(o: Wn.Wasm.SessionOutcome) -> Nat:
  match o:
    case Wn.Wasm.SessionOutcome.halt{_, _}: 0n
    case Wn.Wasm.SessionOutcome.yield{_}: 1n
    case Wn.Wasm.SessionOutcome.out_of_memory{}: 2n
    case Wn.Wasm.SessionOutcome.out_of_stack{}: 3n
    case Wn.Wasm.SessionOutcome.refused{}: 4n
    case Wn.Wasm.SessionOutcome.no_result{}: 5n
    case Wn.Wasm.SessionOutcome.unsupported{}: 6n
    case Wn.Wasm.SessionOutcome.trap{}: 7n
    case Wn.Wasm.SessionOutcome.not_done{}: 8n

def SEP.outcome_of_ne_tag(tr: Sn.Session.Trace, +k: Nat,
  h0: {Nat.is_eq(0n, k) == False{} : Bool},
  h1: {Nat.is_eq(1n, k) == False{} : Bool},
  heq: {SEP.outcome_tag(Ss.Session.outcome_of(tr)) == k : Nat}
) -> Empty:
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      WF.ft(Empty, Equal.trans(Bool, False{}, Nat.is_eq(0n, k), True{},
        Equal.sym(Bool, Nat.is_eq(0n, k), False{}, h0),
        (%heq : {Nat.is_eq(0n, _) == True{} : Bool}; {==})))
    case Sn.Session.Trace.yield{_}:
      WF.ft(Empty, Equal.trans(Bool, False{}, Nat.is_eq(1n, k), True{},
        Equal.sym(Bool, Nat.is_eq(1n, k), False{}, h1),
        (%heq : {Nat.is_eq(1n, _) == True{} : Bool}; {==})))

def SEP.allowed_ne_bad(
  +f: Nat, +rs: List<&2, List<&2, Word(8n)>>, +out: Wn.Wasm.SessionOutcome, +tr: Sn.Session.Trace, +bad: Wn.Wasm.SessionOutcome,
  h0: {Nat.is_eq(0n, SEP.outcome_tag(bad)) == False{} : Bool},
  h1: {Nat.is_eq(1n, SEP.outcome_tag(bad)) == False{} : Bool},
  h2: {Nat.is_eq(2n, SEP.outcome_tag(bad)) == False{} : Bool},
  h3: {Nat.is_eq(3n, SEP.outcome_tag(bad)) == False{} : Bool},
  h4: {Nat.is_eq(4n, SEP.outcome_tag(bad)) == False{} : Bool},
  h8: {Nat.is_eq(8n, SEP.outcome_tag(bad)) == False{} : Bool},
  al: SEP.SessionAllowed<f, rs, out, tr>,
  heq: {out == bad : Wn.Wasm.SessionOutcome}
) -> Empty:
  match al:
    case SEP.SessionAllowed.trace{h}:
      +htag = Equal.cong(Wn.Wasm.SessionOutcome, Nat, o => SEP.outcome_tag(o), Ss.Session.outcome_of(tr), bad,
        Equal.trans(Wn.Wasm.SessionOutcome, Ss.Session.outcome_of(tr), out, bad, Equal.sym(Wn.Wasm.SessionOutcome, out, Ss.Session.outcome_of(tr), h), heq))
      SEP.outcome_of_ne_tag(tr, SEP.outcome_tag(bad), h0, h1, htag)
    case SEP.SessionAllowed.oom{h}:
      +htag = Equal.cong(Wn.Wasm.SessionOutcome, Nat, o => SEP.outcome_tag(o), Wn.Wasm.SessionOutcome.out_of_memory{}, bad,
        Equal.trans(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.out_of_memory{}, out, bad, Equal.sym(Wn.Wasm.SessionOutcome, out, Wn.Wasm.SessionOutcome.out_of_memory{}, h), heq))
      WF.ft(Empty, Equal.trans(Bool, False{}, Nat.is_eq(2n, SEP.outcome_tag(bad)), True{},
        Equal.sym(Bool, Nat.is_eq(2n, SEP.outcome_tag(bad)), False{}, h2),
        (%htag : {Nat.is_eq(2n, _) == True{} : Bool}; {==})))
    case SEP.SessionAllowed.oos{h}:
      +htag = Equal.cong(Wn.Wasm.SessionOutcome, Nat, o => SEP.outcome_tag(o), Wn.Wasm.SessionOutcome.out_of_stack{}, bad,
        Equal.trans(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.out_of_stack{}, out, bad, Equal.sym(Wn.Wasm.SessionOutcome, out, Wn.Wasm.SessionOutcome.out_of_stack{}, h), heq))
      WF.ft(Empty, Equal.trans(Bool, False{}, Nat.is_eq(3n, SEP.outcome_tag(bad)), True{},
        Equal.sym(Bool, Nat.is_eq(3n, SEP.outcome_tag(bad)), False{}, h3),
        (%htag : {Nat.is_eq(3n, _) == True{} : Bool}; {==})))
    case SEP.SessionAllowed.refused{h}:
      +htag = Equal.cong(Wn.Wasm.SessionOutcome, Nat, o => SEP.outcome_tag(o), Wn.Wasm.SessionOutcome.refused{}, bad,
        Equal.trans(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.refused{}, out, bad, Equal.sym(Wn.Wasm.SessionOutcome, out, Wn.Wasm.SessionOutcome.refused{}, h), heq))
      WF.ft(Empty, Equal.trans(Bool, False{}, Nat.is_eq(4n, SEP.outcome_tag(bad)), True{},
        Equal.sym(Bool, Nat.is_eq(4n, SEP.outcome_tag(bad)), False{}, h4),
        (%htag : {Nat.is_eq(4n, _) == True{} : Bool}; {==})))
    case SEP.SessionAllowed.not_done{_, h}:
      +htag = Equal.cong(Wn.Wasm.SessionOutcome, Nat, o => SEP.outcome_tag(o), Wn.Wasm.SessionOutcome.not_done{}, bad,
        Equal.trans(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.not_done{}, out, bad, Equal.sym(Wn.Wasm.SessionOutcome, out, Wn.Wasm.SessionOutcome.not_done{}, h), heq))
      WF.ft(Empty, Equal.trans(Bool, False{}, Nat.is_eq(8n, SEP.outcome_tag(bad)), True{},
        Equal.sym(Bool, Nat.is_eq(8n, SEP.outcome_tag(bad)), False{}, h8),
        (%htag : {Nat.is_eq(8n, _) == True{} : Bool}; {==})))

def SEP.session_module_never_trap(
  +f: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +eng: Wn.Wasm.Engine
) -> {Wn.Wasm.run_session(f, Rtr.Router.emit_session_module(), i, rs, eng) != Wn.Wasm.SessionOutcome.trap{} : Wn.Wasm.SessionOutcome}:
  heq => SEP.allowed_ne_bad(f, rs, Wn.Wasm.run_session(f, Rtr.Router.emit_session_module(), i, rs, eng),
    SEP.expected_trace(Nil{}, i, rs), Wn.Wasm.SessionOutcome.trap{}, {==}, {==}, {==}, {==}, {==}, {==},
    SEP.session_module_multi_turn(f, i, rs, eng), heq)

def SEP.session_module_never_no_result(
  +f: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +eng: Wn.Wasm.Engine
) -> {Wn.Wasm.run_session(f, Rtr.Router.emit_session_module(), i, rs, eng) != Wn.Wasm.SessionOutcome.no_result{} : Wn.Wasm.SessionOutcome}:
  heq => SEP.allowed_ne_bad(f, rs, Wn.Wasm.run_session(f, Rtr.Router.emit_session_module(), i, rs, eng),
    SEP.expected_trace(Nil{}, i, rs), Wn.Wasm.SessionOutcome.no_result{}, {==}, {==}, {==}, {==}, {==}, {==},
    SEP.session_module_multi_turn(f, i, rs, eng), heq)

def SEP.session_module_never_unsupported(
  +f: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +eng: Wn.Wasm.Engine
) -> {Wn.Wasm.run_session(f, Rtr.Router.emit_session_module(), i, rs, eng) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}:
  heq => SEP.allowed_ne_bad(f, rs, Wn.Wasm.run_session(f, Rtr.Router.emit_session_module(), i, rs, eng),
    SEP.expected_trace(Nil{}, i, rs), Wn.Wasm.SessionOutcome.unsupported{}, {==}, {==}, {==}, {==}, {==}, {==},
    SEP.session_module_multi_turn(f, i, rs, eng), heq)

def SEP.out_halt_reqs(d: List<&2, List<&2, Word(8n)>>, o: Wn.Wasm.SessionOutcome) -> List<&2, List<&2, Word(8n)>>:
  match o:
    case Wn.Wasm.SessionOutcome.halt{r, _}: r
    case _: d

def SEP.out_halt_out(d: List<&2, Word(8n)>, o: Wn.Wasm.SessionOutcome) -> List<&2, Word(8n)>:
  match o:
    case Wn.Wasm.SessionOutcome.halt{_, b}: b
    case _: d

def SEP.out_yield_tr(d: List<&2, List<&2, Word(8n)>>, o: Wn.Wasm.SessionOutcome) -> Sn.Session.Trace:
  match o:
    case Wn.Wasm.SessionOutcome.yield{r}: Sn.Session.Trace.yield{r}
    case _: Sn.Session.Trace.yield{d}

def SEP.out_is_yield(o: Wn.Wasm.SessionOutcome) -> Bool:
  match o:
    case Wn.Wasm.SessionOutcome.yield{_}: True{}
    case _: False{}

def SEP.out_is_halt(o: Wn.Wasm.SessionOutcome) -> Bool:
  match o:
    case Wn.Wasm.SessionOutcome.halt{_, _}: True{}
    case _: False{}

def SEP.outcome_of_inj(t1: Sn.Session.Trace, t2: Sn.Session.Trace,
  +h: {Ss.Session.outcome_of(t1) == Ss.Session.outcome_of(t2) : Wn.Wasm.SessionOutcome}
) -> {t1 == t2 : Sn.Session.Trace}:
  match t1 t2:
    case Sn.Session.Trace.halt{+r1, +o1} Sn.Session.Trace.halt{+r2, +o2}:
      +hr : {r1 == r2 : List<&2, List<&2, Word(8n)>>} =
        Equal.cong(Wn.Wasm.SessionOutcome, List<&2, List<&2, Word(8n)>>, o => SEP.out_halt_reqs(r1, o),
          Wn.Wasm.SessionOutcome.halt{r1, o1}, Wn.Wasm.SessionOutcome.halt{r2, o2}, h)
      +ho : {o1 == o2 : List<&2, Word(8n)>} =
        Equal.cong(Wn.Wasm.SessionOutcome, List<&2, Word(8n)>, o => SEP.out_halt_out(o1, o),
          Wn.Wasm.SessionOutcome.halt{r1, o1}, Wn.Wasm.SessionOutcome.halt{r2, o2}, h)
      %Equal.sym(List<&2, List<&2, Word(8n)>>, r1, r2, hr) : {Sn.Session.Trace.halt{_, o1} == Sn.Session.Trace.halt{r2, o2} : Sn.Session.Trace}
      Equal.cong(List<&2, Word(8n)>, Sn.Session.Trace, b => Sn.Session.Trace.halt{r2, b}, o1, o2, ho)
    case Sn.Session.Trace.yield{+r1} Sn.Session.Trace.yield{+r2}:
      Equal.cong(Wn.Wasm.SessionOutcome, Sn.Session.Trace, o => SEP.out_yield_tr(r1, o),
        Wn.Wasm.SessionOutcome.yield{r1}, Wn.Wasm.SessionOutcome.yield{r2}, h)
    case Sn.Session.Trace.halt{r1, o1} Sn.Session.Trace.yield{r2}:
      Empty.absurd({Sn.Session.Trace.halt{r1, o1} == Sn.Session.Trace.yield{r2} : Sn.Session.Trace},
        WF.ft(Empty, Equal.cong(Wn.Wasm.SessionOutcome, Bool, o => SEP.out_is_yield(o),
          Wn.Wasm.SessionOutcome.halt{r1, o1}, Wn.Wasm.SessionOutcome.yield{r2}, h)))
    case Sn.Session.Trace.yield{r1} Sn.Session.Trace.halt{r2, o2}:
      Empty.absurd({Sn.Session.Trace.yield{r1} == Sn.Session.Trace.halt{r2, o2} : Sn.Session.Trace},
        WF.ft(Empty, Equal.cong(Wn.Wasm.SessionOutcome, Bool, o => SEP.out_is_halt(o),
          Wn.Wasm.SessionOutcome.yield{r1}, Wn.Wasm.SessionOutcome.halt{r2, o2}, h)))

def SEP.trace_sound.of(
  +f: Nat, +rs: List<&2, List<&2, Word(8n)>>, +out: Wn.Wasm.SessionOutcome, +tr: Sn.Session.Trace, +tr_exp: Sn.Session.Trace,
  al: SEP.SessionAllowed<f, rs, out, tr_exp>,
  h: {out == Ss.Session.outcome_of(tr) : Wn.Wasm.SessionOutcome}
) -> {tr == tr_exp : Sn.Session.Trace}:
  match al:
    case SEP.SessionAllowed.trace{ht}:
      SEP.outcome_of_inj(tr, tr_exp, Equal.trans(Wn.Wasm.SessionOutcome, Ss.Session.outcome_of(tr), out, Ss.Session.outcome_of(tr_exp),
        Equal.sym(Wn.Wasm.SessionOutcome, out, Ss.Session.outcome_of(tr), h), ht))
    case SEP.SessionAllowed.oom{ho}:
      Empty.absurd({tr == tr_exp : Sn.Session.Trace},
        SEP.outcome_of_ne_tag(tr, 2n, {==}, {==},
          Equal.cong(Wn.Wasm.SessionOutcome, Nat, o => SEP.outcome_tag(o), Ss.Session.outcome_of(tr), Wn.Wasm.SessionOutcome.out_of_memory{},
            Equal.trans(Wn.Wasm.SessionOutcome, Ss.Session.outcome_of(tr), out, Wn.Wasm.SessionOutcome.out_of_memory{},
              Equal.sym(Wn.Wasm.SessionOutcome, out, Ss.Session.outcome_of(tr), h), ho))))
    case SEP.SessionAllowed.oos{ho}:
      Empty.absurd({tr == tr_exp : Sn.Session.Trace},
        SEP.outcome_of_ne_tag(tr, 3n, {==}, {==},
          Equal.cong(Wn.Wasm.SessionOutcome, Nat, o => SEP.outcome_tag(o), Ss.Session.outcome_of(tr), Wn.Wasm.SessionOutcome.out_of_stack{},
            Equal.trans(Wn.Wasm.SessionOutcome, Ss.Session.outcome_of(tr), out, Wn.Wasm.SessionOutcome.out_of_stack{},
              Equal.sym(Wn.Wasm.SessionOutcome, out, Ss.Session.outcome_of(tr), h), ho))))
    case SEP.SessionAllowed.refused{ho}:
      Empty.absurd({tr == tr_exp : Sn.Session.Trace},
        SEP.outcome_of_ne_tag(tr, 4n, {==}, {==},
          Equal.cong(Wn.Wasm.SessionOutcome, Nat, o => SEP.outcome_tag(o), Ss.Session.outcome_of(tr), Wn.Wasm.SessionOutcome.refused{},
            Equal.trans(Wn.Wasm.SessionOutcome, Ss.Session.outcome_of(tr), out, Wn.Wasm.SessionOutcome.refused{},
              Equal.sym(Wn.Wasm.SessionOutcome, out, Ss.Session.outcome_of(tr), h), ho))))
    case SEP.SessionAllowed.not_done{_, ho}:
      Empty.absurd({tr == tr_exp : Sn.Session.Trace},
        SEP.outcome_of_ne_tag(tr, 8n, {==}, {==},
          Equal.cong(Wn.Wasm.SessionOutcome, Nat, o => SEP.outcome_tag(o), Ss.Session.outcome_of(tr), Wn.Wasm.SessionOutcome.not_done{},
            Equal.trans(Wn.Wasm.SessionOutcome, Ss.Session.outcome_of(tr), out, Wn.Wasm.SessionOutcome.not_done{},
              Equal.sym(Wn.Wasm.SessionOutcome, out, Ss.Session.outcome_of(tr), h), ho))))

def SEP.session_module_trace_sound(
  +f: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +eng: Wn.Wasm.Engine, +tr: Sn.Session.Trace,
  h: {Wn.Wasm.run_session(f, Rtr.Router.emit_session_module(), i, rs, eng) == Ss.Session.outcome_of(tr) : Wn.Wasm.SessionOutcome}
) -> {tr == SEP.expected_trace(Nil{}, i, rs) : Sn.Session.Trace}:
  SEP.trace_sound.of(f, rs, Wn.Wasm.run_session(f, Rtr.Router.emit_session_module(), i, rs, eng), tr, SEP.expected_trace(Nil{}, i, rs),
    SEP.session_module_multi_turn(f, i, rs, eng), h)

def SEP.no_other_failure.of(
  +rs: List<&2, List<&2, Word(8n)>>, +out: Wn.Wasm.SessionOutcome, +tr: Sn.Session.Trace,
  al: SEP.SessionAllowed<SEP.fuel_needed(rs), rs, out, tr>
) -> Either<{out == Ss.Session.outcome_of(tr) : Wn.Wasm.SessionOutcome},
       Either<{out == Wn.Wasm.SessionOutcome.out_of_memory{} : Wn.Wasm.SessionOutcome},
         Either<{out == Wn.Wasm.SessionOutcome.out_of_stack{} : Wn.Wasm.SessionOutcome},
           {out == Wn.Wasm.SessionOutcome.refused{} : Wn.Wasm.SessionOutcome}>>>:
  match al:
    case SEP.SessionAllowed.trace{h}: Inl{h}
    case SEP.SessionAllowed.oom{h}: Inr{Inl{h}}
    case SEP.SessionAllowed.oos{h}: Inr{Inr{Inl{h}}}
    case SEP.SessionAllowed.refused{h}: Inr{Inr{Inr{h}}}
    case SEP.SessionAllowed.not_done{hf_lt, _}:
      WF.ft(Either<{out == Ss.Session.outcome_of(tr) : Wn.Wasm.SessionOutcome},
              Either<{out == Wn.Wasm.SessionOutcome.out_of_memory{} : Wn.Wasm.SessionOutcome},
                Either<{out == Wn.Wasm.SessionOutcome.out_of_stack{} : Wn.Wasm.SessionOutcome},
                  {out == Wn.Wasm.SessionOutcome.refused{} : Wn.Wasm.SessionOutcome}>>>,
        Equal.trans(Bool, False{}, Nat.is_le(SEP.fuel_needed(rs), SEP.fuel_needed(rs)), True{},
          Equal.sym(Bool, Nat.is_le(SEP.fuel_needed(rs), SEP.fuel_needed(rs)), False{}, hf_lt),
          SEP.le_refl(SEP.fuel_needed(rs))))

def SEP.session_module_no_other_failure(
  +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +m: Word(64n)
) -> Sigma<Nat, f =>
  @+gs: List<&2, Bool> ->
  @+a: Bool ->
  @+cs: List<&2, Nat> ->
  @+x: List<&2, Bool> ->
  Either<{Wn.Wasm.run_session(f, Rtr.Router.emit_session_module(), i, rs, Wn.Wasm.Engine{m, gs, a, cs, x}) == Ss.Session.outcome_of(SEP.expected_trace(Nil{}, i, rs)) : Wn.Wasm.SessionOutcome},
    Either<{Wn.Wasm.run_session(f, Rtr.Router.emit_session_module(), i, rs, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.SessionOutcome.out_of_memory{} : Wn.Wasm.SessionOutcome},
      Either<{Wn.Wasm.run_session(f, Rtr.Router.emit_session_module(), i, rs, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.SessionOutcome.out_of_stack{} : Wn.Wasm.SessionOutcome},
        {Wn.Wasm.run_session(f, Rtr.Router.emit_session_module(), i, rs, Wn.Wasm.Engine{m, gs, a, cs, x}) == Wn.Wasm.SessionOutcome.refused{} : Wn.Wasm.SessionOutcome}>>>>:
  Tuple{SEP.fuel_needed(rs), +gs => +a => +cs => +x =>
    SEP.no_other_failure.of(rs,
      Wn.Wasm.run_session(SEP.fuel_needed(rs), Rtr.Router.emit_session_module(), i, rs, Wn.Wasm.Engine{m, gs, a, cs, x}),
      SEP.expected_trace(Nil{}, i, rs),
      SEP.session_module_multi_turn(SEP.fuel_needed(rs), i, rs, Wn.Wasm.Engine{m, gs, a, cs, x}))}
