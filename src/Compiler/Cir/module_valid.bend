# compiler: the modules of Cir.module and Cir.module.with are valid
# =================================================================
#
# Wasm.valid.module accepts the module of Cir.module.with (valid.module.with)
# and Cir.module (valid.module) when every program/helper register and field
# exists, switches stay within block depth, helper calls match signatures and
# OOM conventions (ok.stmt.with, ok.funcs), and locals/indices stay within U32
# bounds. The proof splits Wasm.valid.go in two: locs says that every local
# index is below the locals' number, and free.go is validation without local
# checks (go.free shows they agree when locs holds). Over Cir.code, free.go
# computes: expressions leave one value (free.expr), statements leave the
# stack unchanged (free.stmt), and OOM/halt/switch branches target valid
# labels (lab.br.out, lab.zero, iota.ok).

import Base
import ../../Wasm/i32/impl.bend as Wa
import ./impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../need_big.bend as N
import ./leb_round_trip.bend as L
import ./instrs_round_trip.bend as I
import ../img_small.bend as G
import ./module_round_trip.bend as M

# The programs' bounds
# --------------------

# every register that e reads is below regs, every field is at most 3, and
# inside a helper function (in_func = True) byte and size are forbidden
def ok.expr.in(+in_func: Bool, e: Cr.Cir.Expr, +regs: Nat) -> Bool:
  match e:
    case Cr.Cir.Expr.const{_}:
      True{}
    case Cr.Cir.Expr.get{r}:
      Nat.is_lt(r, regs)
    case Cr.Cir.Expr.op{_, a, b}:
      ok.expr.in(in_func, a, regs) && ok.expr.in(in_func, b, regs)
    case Cr.Cir.Expr.eqz{a}:
      ok.expr.in(in_func, a, regs)
    case Cr.Cir.Expr.field{k, c}:
      Nat.is_le(k, 3n) && ok.expr.in(in_func, c, regs)
    case Cr.Cir.Expr.byte{i}:
      Bool.not(in_func) && ok.expr.in(in_func, i, regs)
    case Cr.Cir.Expr.size{}:
      Bool.not(in_func)

# every register that e reads is below regs, and every field is at most 3
def ok.expr(e: Cr.Cir.Expr, +regs: Nat) -> Bool:
  ok.expr.in(False{}, e, regs)

def ok.exprs(+in_func: Bool, es: List<&2, Cr.Cir.Expr>, +regs: Nat) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{e, rest}:
      ok.expr.in(in_func, e, regs) && ok.exprs(in_func, rest, regs)

def ok.regs(rs: List<&2, Nat>, +regs: Nat) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{r, rest}:
      Nat.is_lt(r, regs) && ok.regs(rest, regs)

def ok.call.of(
  mf: Maybe<&2, Cr.Cir.Func>, +in_func: Bool, +can_oom: Bool, +regs: Nat,
  +args: List<&2, Cr.Cir.Expr>, +dsts: List<&2, Nat>, +oom_zero: Bool
) -> Bool:
  match mf:
    case None{}:
      False{}
    case Some{Cr.Cir.Func{p, _, _, ret, foom}}:
      Nat.is_eq(List.length(&2, Cr.Cir.Expr, args), p) &&
      (Nat.is_eq(List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, ret)) &&
      (ok.exprs(in_func, args, regs) &&
      (ok.regs(dsts, regs) &&
      ((Bool.not(oom_zero) || can_oom) &&
      (List.is_empty(&2, U32, foom) || oom_zero)))))

# a helper call matches the target function's arity, register bounds, and OOM
# discipline: infallible callers (can_oom = False) cannot check OOM or call
# OOM-capable helpers, and every call to an OOM-capable helper sets oom_zero
def ok.call(
  +in_func: Bool, +can_oom: Bool, +funcs: List<&2, Cr.Cir.Func>, +regs: Nat,
  fn: U32, +args: List<&2, Cr.Cir.Expr>, +dsts: List<&2, Nat>, +oom_zero: Bool
) -> Bool:
  ok.call.of(List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)), in_func, can_oom, regs, args, dsts, oom_zero)

# every register that s reads or writes is below regs, every field is at most 3,
# switch labels stay within depth d, helper calls match funcs, and helper
# functions forbid emit/halt (and alloc/make/oom-calls when can_oom = False)
def ok.stmt.go(
  +in_func: Bool, +can_oom: Bool, +funcs: List<&2, Cr.Cir.Func>,
  s: Cr.Cir.Stmt, +regs: Nat, +d: Nat
) -> Bool:
  match s:
    case Cr.Cir.Stmt.nop{}:
      True{}
    case Cr.Cir.Stmt.set{r, e}:
      Nat.is_lt(r, regs) && ok.expr.in(in_func, e, regs)
    case Cr.Cir.Stmt.store{k, c, v}:
      Nat.is_le(k, 3n) && (ok.expr.in(in_func, c, regs) && ok.expr.in(in_func, v, regs))
    case Cr.Cir.Stmt.alloc{r}:
      can_oom && Nat.is_lt(r, regs)
    case Cr.Cir.Stmt.make{r, f0, f1, f2, f3}:
      can_oom && (Nat.is_lt(r, regs) &&
      (ok.expr.in(in_func, f0, regs) && (ok.expr.in(in_func, f1, regs) &&
      (ok.expr.in(in_func, f2, regs) && ok.expr.in(in_func, f3, regs)))))
    case Cr.Cir.Stmt.release{c}:
      ok.expr.in(in_func, c, regs)
    case Cr.Cir.Stmt.emit{v}:
      Bool.not(in_func) && ok.expr.in(in_func, v, regs)
    case Cr.Cir.Stmt.seq{a, b}:
      ok.stmt.go(in_func, can_oom, funcs, a, regs, d) && ok.stmt.go(in_func, can_oom, funcs, b, regs, d)
    case Cr.Cir.Stmt.if{c, t, e}:
      ok.expr.in(in_func, c, regs) &&
      (ok.stmt.go(in_func, can_oom, funcs, t, regs, 2n+d) &&
      ok.stmt.go(in_func, can_oom, funcs, e, regs, 1n+d))
    case Cr.Cir.Stmt.br_table{e, n}:
      Nat.is_le(n, d) && ok.expr.in(in_func, e, regs)
    case Cr.Cir.Stmt.arm{inner, body, rem}:
      Nat.is_le(rem, d) &&
      (ok.stmt.go(in_func, can_oom, funcs, inner, regs, 1n+d) &&
      ok.stmt.go(in_func, can_oom, funcs, body, regs, 1n+d))
    case Cr.Cir.Stmt.switch_end{inner, other}:
      ok.stmt.go(in_func, can_oom, funcs, inner, regs, 1n+d) &&
      ok.stmt.go(in_func, can_oom, funcs, other, regs, 1n+d)
    case Cr.Cir.Stmt.while{c, body}:
      ok.expr.in(in_func, c, regs) && ok.stmt.go(in_func, can_oom, funcs, body, regs, 2n+d)
    case Cr.Cir.Stmt.call{fn, args, dsts, oom_zero}:
      ok.call(in_func, can_oom, funcs, regs, fn, args, dsts, oom_zero)
    case Cr.Cir.Stmt.halt{_}:
      Bool.not(in_func)

# well-formedness of run's statement relative to helper functions funcs
def ok.stmt.with(+funcs: List<&2, Cr.Cir.Func>, s: Cr.Cir.Stmt, +regs: Nat) -> Bool:
  ok.stmt.go(False{}, True{}, funcs, s, regs, 0n)

# well-formedness of a standalone program (no helper functions)
def ok.stmt(s: Cr.Cir.Stmt, +regs: Nat) -> Bool:
  ok.stmt.with([], s, regs)

# helper OOM constants: empty (infallible), or starts with 0 and has length q
def ok.oom(oom: List<&2, U32>, q: Nat) -> Bool:
  match oom:
    case Nil{}:
      True{}
    case Con{v0, rest}:
      U32.is_zero(v0) && Nat.is_eq(1n+List.length(&2, U32, rest), q)

# a helper function is well-formed relative to all helper functions all_fs
def ok.func(+all_fs: List<&2, Cr.Cir.Func>, f: Cr.Cir.Func) -> Bool:
  match f:
    case Cr.Cir.Func{+p, +regs, body, +ret, +oom}:
      +can_oom = Bool.not(List.is_empty(&2, U32, oom))
      Nat.is_le(p, regs) &&
      (ok.oom(oom, List.length(&2, Cr.Cir.Expr, ret)) &&
      (ok.exprs(True{}, ret, regs) &&
      ok.stmt.go(True{}, can_oom, all_fs, body, regs, 0n)))

def ok.funcs(+all_fs: List<&2, Cr.Cir.Func>, fs: List<&2, Cr.Cir.Func>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{f, rest}:
      ok.func(all_fs, f) && ok.funcs(all_fs, rest)

# every helper function's register count is at most n
def funcs.regs.le(fs: List<&2, Cr.Cir.Func>, +n: Nat) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Cr.Cir.Func{_, regs, _, _, _}, rest}:
      Nat.is_le(regs, n) && funcs.regs.le(rest, n)

def funcs.le(fs: List<&2, Cr.Cir.Func>, +M: U32) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{Cr.Cir.Func{_, regs, _, _, _}, rest}:
      Sigma<&2, &2, N.Le(regs, U32.to_nat(M)), _ => funcs.le(rest, M)>

def funcs.le.of(fs: List<&2, Cr.Cir.Func>, +M: U32, +h: {funcs.regs.le(fs, U32.to_nat(M)) == True{} : Bool}) -> funcs.le(fs, M):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Cr.Cir.Func{_, +regs, _, _, _}, +rest}:
      (N.toLe(regs, U32.to_nat(M), I.and.l(Nat.is_le(regs, U32.to_nat(M)), funcs.regs.le(rest, U32.to_nat(M)), h)),
       funcs.le.of(rest, M, I.and.r(Nat.is_le(regs, U32.to_nat(M)), funcs.regs.le(rest, U32.to_nat(M)), h)))

def funcs.le.mono(fs: List<&2, Cr.Cir.Func>, +M1: U32, +M2: U32, +hm: N.Le(U32.to_nat(M1), U32.to_nat(M2)), h: funcs.le(fs, M1)) -> funcs.le(fs, M2):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Cr.Cir.Func{_, +regs, _, _, _}, rest}:
      (h1, hr) = h
      (N.le_trans(regs, U32.to_nat(M1), U32.to_nat(M2), h1, hm), funcs.le.mono(rest, M1, M2, hm, hr))

# Arithmetic and list helpers
# ---------------------------

def nat.eq_refl(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat.eq_refl(p)

def nat.eq_of_is_eq(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      L.ft({0n == 1n+q : Nat}, h)
    case 1n+p 0n:
      L.ft({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, v => 1n+v, p, q, nat.eq_of_is_eq(p, q, h))

def nat.ge_refl(n: Nat) -> {Nat.is_ge(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat.ge_refl(p)

def nat.ge_zero(n: Nat) -> {Nat.is_ge(n, 0n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def nat.add_sub(p: Nat, r: Nat, h: N.Le(p, r)) -> {Nat.add(p, Nat.sub(r, p)) == r : Nat}:
  match p r:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+a 0n:
      Empty.absurd({1n+Nat.add(a, 0n) == 0n : Nat}, h)
    case 1n+a 1n+q:
      Equal.cong(Nat, Nat, v => 1n+v, Nat.add(a, Nat.sub(q, a)), q, nat.add_sub(a, q, h))

def bool.cmp.eq(a: Bool, b: Bool, h: {Bool.cmp(a, b) == EQ{} : Cmp}) -> {a == b : Bool}:
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      L.ft({False{} == True{} : Bool}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), LT{}, EQ{}, h))
    case True{} False{}:
      L.ft({True{} == False{} : Bool}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), GT{}, EQ{}, h))
    case True{} True{}:
      {==}

def word.cmp.fin.t(ab: Bool, bb: Bool, t: Cmp, h: {Word.cmp.fin(ab, bb, t) == EQ{} : Cmp}) -> {t == EQ{} : Cmp}:
  match t:
    case LT{}:
      L.ft({LT{} == EQ{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), LT{}, EQ{}, h))
    case EQ{}:
      {==}
    case GT{}:
      L.ft({GT{} == EQ{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), GT{}, EQ{}, h))

def word.cmp.fin.b(ab: Bool, bb: Bool, t: Cmp, h: {Word.cmp.fin(ab, bb, t) == EQ{} : Cmp}) -> {ab == bb : Bool}:
  match t:
    case LT{}:
      L.ft({ab == bb : Bool}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), LT{}, EQ{}, h))
    case EQ{}:
      bool.cmp.eq(ab, bb, h)
    case GT{}:
      L.ft({ab == bb : Bool}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), GT{}, EQ{}, h))

def word.cmp.eq(+n: Nat, a: Word(n), b: Word(n), +h: {Word.cmp(n, a, b) == EQ{} : Cmp}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +et = word.cmp.fin.t(ab, bb, Word.cmp(p, at, bt), h)
          +eb = word.cmp.fin.b(ab, bb, Word.cmp(p, at, bt), h)
          %eb : {WCon{ab, at} == WCon{_, bt} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), w => WCon{ab, w}, at, bt, word.cmp.eq(p, at, bt, et))

def cmp.of_eq(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), e: {x == y : Nat}) -> {c == EQ{} : Cmp}:
  match c:
    case LT{}:
      Empty.absurd({LT{} == EQ{} : Cmp}, N.not_succ_le(y,
        N.le_rw_l(1n+x, 1n+y, y, Equal.cong(Nat, Nat, v => 1n+v, x, y, e), r)))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({GT{} == EQ{} : Cmp}, N.not_succ_le(x,
        N.le_rw_l(1n+y, 1n+x, x, Equal.cong(Nat, Nat, v => 1n+v, y, x, Equal.sym(Nat, x, y, e)), r)))

def u32.inj(a: U32, b: U32, e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      +ec = cmp.of_eq(Word.cmp(32n, x, y), U32.to_nat(U32{x}), U32.to_nat(U32{y}), N.U32.rel(U32{x}, U32{y}), e)
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, word.cmp.eq(32n, x, y, ec))

def u32.from_to(+x: U32, +M: U32, h: N.Le(U32.to_nat(x), U32.to_nat(M))) -> {U32.from_nat(U32.to_nat(x)) == x : U32}:
  u32.inj(U32.from_nat(U32.to_nat(x)), x, M.tofrom(U32.to_nat(x), M, h))

def len.from(-A: Data, xs: List<&2, A>) -> {Cr.Wasm.encode.len(A, xs) == U32.from_nat(List.length(&2, A, xs)) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +rest}:
      Equal.trans(U32, Cr.Wasm.encode.len(A, Con{x, rest}), U32.inc(Cr.Wasm.encode.len(A, rest)),
        U32.inc(U32.from_nat(List.length(&2, A, rest))), L.len.cons(A, x, rest),
        Equal.cong(U32, U32, v => U32.inc(v), Cr.Wasm.encode.len(A, rest), U32.from_nat(List.length(&2, A, rest)), len.from(A, rest)))

# Validation without the locals
# -----------------------------

# h >= k, by the steps of k
def ge(k: Nat, h: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+q:
      match h:
        case 0n:
          False{}
        case 1n+p:
          ge(q, p)

# h - k, by the steps of k
def sb(k: Nat, h: Nat) -> Nat:
  match k:
    case 0n:
      h
    case 1n+q:
      match h:
        case 0n:
          0n
        case 1n+p:
          sb(q, p)

# Nat.is_ge is ge
def ge.eq(k: Nat, h: Nat) -> {Nat.is_ge(h, k) == ge(k, h) : Bool}:
  match k:
    case 0n:
      match h:
        case 0n:
          {==}
        case 1n+p:
          {==}
    case 1n+q:
      match h:
        case 0n:
          {==}
        case 1n+p:
          ge.eq(q, p)

# Nat.sub is sb
def sb.eq(k: Nat, h: Nat) -> {Nat.sub(h, k) == sb(k, h) : Nat}:
  match k:
    case 0n:
      match h:
        case 0n:
          {==}
        case 1n+p:
          {==}
    case 1n+q:
      match h:
        case 0n:
          {==}
        case 1n+p:
          sb.eq(q, p)

# x + q, by the steps of q
def ad(q: Nat, x: Nat) -> Nat:
  match q:
    case 0n:
      x
    case 1n+r:
      1n+ad(r, x)

# Nat.add is ad
def ad.eq(q: Nat, +x: Nat) -> {Nat.add(x, q) == ad(q, x) : Nat}:
  match q:
    case 0n:
      N.add_zero(x)
    case 1n+(+r):
      Equal.trans(Nat, Nat.add(x, 1n+r), 1n+Nat.add(x, r), 1n+ad(r, x), N.add_succ_r(x, r),
        Equal.cong(Nat, Nat, v => 1n+v, Nat.add(x, r), ad(r, x), ad.eq(r, x)))

def ad.zero(q: Nat) -> {ad(q, 0n) == q : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+r:
      Equal.cong(Nat, Nat, v => 1n+v, ad(r, 0n), r, ad.zero(r))

def ad.succ(q: Nat, +x: Nat) -> {ad(q, 1n+x) == 1n+ad(q, x) : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+r:
      Equal.cong(Nat, Nat, v => 1n+v, ad(r, 1n+x), 1n+ad(r, x), ad.succ(r, x))

def ge.ad(p: Nat, +h: Nat) -> {ge(p, ad(p, h)) == True{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      ge.ad(q, h)

def sb.ad(p: Nat, +h: Nat) -> {sb(p, ad(p, h)) == h : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      sb.ad(q, h)

# Wasm.valid.block, with the heights by the steps of the type's numbers
def free.block(
  t: Maybe<&2, Wa.Wasm.Type>, +h: Nat, loop: Bool, body: Nat -> Nat -> Maybe<&2, Wa.Wasm.Height>,
  more: Nat -> Maybe<&2, Wa.Wasm.Height>
) -> Maybe<&2, Wa.Wasm.Height>:
  match t:
    case None{}:
      None{}
    case Some{Wa.Wasm.Type{+p, +q}}:
      Wa.Wasm.valid.if(ge(p, h) && Wa.Wasm.valid.is_results(body(p, Bool.pick(Nat, loop, p, q)), q),
        u => more(ad(q, sb(p, h))))

# Wasm.valid.call, with the heights by the steps of the type's numbers
def free.call(
  t: Maybe<&2, Wa.Wasm.Type>, +h: Nat, more: Nat -> Maybe<&2, Wa.Wasm.Height>
) -> Maybe<&2, Wa.Wasm.Height>:
  match t:
    case None{}:
      None{}
    case Some{Wa.Wasm.Type{+p, +q}}:
      Wa.Wasm.valid.if(ge(p, h), u => more(ad(q, sb(p, h))))

# Wasm.valid.go with no check of the local indices
def free.go(
  xs: List<&2, Wa.Wasm.Instr>, +h: Nat, +labels: List<&2, Nat>,
  +types: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Wa.Wasm.Func>, +mem: Bool
) -> Maybe<&2, Wa.Wasm.Height>:
  match xs:
    case Nil{}:
      Some{Wa.Wasm.Height.at{h}}
    case Con{Wa.Wasm.Instr.const{_}, rest}:
      free.go(rest, 1n+h, labels, types, funcs, mem)
    case Con{Wa.Wasm.Instr.local_get{_}, rest}:
      free.go(rest, 1n+h, labels, types, funcs, mem)
    case Con{Wa.Wasm.Instr.local_set{_}, rest}:
      Wa.Wasm.valid.if(ge(1n, h), u => free.go(rest, sb(1n, h), labels, types, funcs, mem))
    case Con{Wa.Wasm.Instr.local_tee{_}, rest}:
      Wa.Wasm.valid.if(ge(1n, h), u => free.go(rest, h, labels, types, funcs, mem))
    case Con{Wa.Wasm.Instr.op{_}, rest}:
      Wa.Wasm.valid.if(ge(2n, h), u => free.go(rest, sb(1n, h), labels, types, funcs, mem))
    case Con{Wa.Wasm.Instr.eqz{}, rest}:
      Wa.Wasm.valid.if(ge(1n, h), u => free.go(rest, h, labels, types, funcs, mem))
    case Con{Wa.Wasm.Instr.load{_}, rest}:
      Wa.Wasm.valid.if(mem && ge(1n, h), u => free.go(rest, h, labels, types, funcs, mem))
    case Con{Wa.Wasm.Instr.load8_u{_}, rest}:
      Wa.Wasm.valid.if(mem && ge(1n, h), u => free.go(rest, h, labels, types, funcs, mem))
    case Con{Wa.Wasm.Instr.store{_}, rest}:
      Wa.Wasm.valid.if(mem && ge(2n, h), u => free.go(rest, sb(2n, h), labels, types, funcs, mem))
    case Con{Wa.Wasm.Instr.store8{_}, rest}:
      Wa.Wasm.valid.if(mem && ge(2n, h), u => free.go(rest, sb(2n, h), labels, types, funcs, mem))
    case Con{Wa.Wasm.Instr.memory_size{}, rest}:
      Wa.Wasm.valid.if(mem, u => free.go(rest, 1n+h, labels, types, funcs, mem))
    case Con{Wa.Wasm.Instr.memory_grow{}, rest}:
      Wa.Wasm.valid.if(mem && ge(1n, h), u => free.go(rest, h, labels, types, funcs, mem))
    case Con{Wa.Wasm.Instr.block{bt, body}, rest}:
      free.block(Wa.Wasm.blocktype(types, bt), h, False{},
        p => a => free.go(body, p, Con{a, labels}, types, funcs, mem),
        g => free.go(rest, g, labels, types, funcs, mem))
    case Con{Wa.Wasm.Instr.loop{bt, body}, rest}:
      free.block(Wa.Wasm.blocktype(types, bt), h, True{},
        p => a => free.go(body, p, Con{a, labels}, types, funcs, mem),
        g => free.go(rest, g, labels, types, funcs, mem))
    case Con{Wa.Wasm.Instr.br{l}, rest}:
      Wa.Wasm.valid.if(Wa.Wasm.valid.br(Wa.Wasm.valid.label(labels, l), h) && List.is_empty(&2, Wa.Wasm.Instr, rest),
        u => Some{Wa.Wasm.Height.any{}})
    case Con{Wa.Wasm.Instr.br_if{l}, rest}:
      Wa.Wasm.valid.if(Wa.Wasm.valid.br_if(Wa.Wasm.valid.label(labels, l), h),
        u => free.go(rest, sb(1n, h), labels, types, funcs, mem))
    case Con{Wa.Wasm.Instr.br_table{ls, d}, rest}:
      Wa.Wasm.valid.if(Wa.Wasm.valid.br_table(ls, labels, Wa.Wasm.valid.label(labels, d), h) && List.is_empty(&2, Wa.Wasm.Instr, rest),
        u => Some{Wa.Wasm.Height.any{}})
    case Con{Wa.Wasm.Instr.call{x}, rest}:
      free.call(Wa.Wasm.func.type(types, funcs, x), h,
        g => free.go(rest, g, labels, types, funcs, mem))

# the local i is below n
def chk(i: U32, n: Nat) -> Bool:
  Nat.is_lt(U32.to_nat(i), n)

# every local index of xs, also inside its blocks, is below n
def locs(xs: List<&2, Wa.Wasm.Instr>, +n: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Wa.Wasm.Instr.local_get{i}, rest}:
      chk(i, n) && locs(rest, n)
    case Con{Wa.Wasm.Instr.local_set{i}, rest}:
      chk(i, n) && locs(rest, n)
    case Con{Wa.Wasm.Instr.local_tee{i}, rest}:
      chk(i, n) && locs(rest, n)
    case Con{Wa.Wasm.Instr.block{_, body}, rest}:
      locs(body, n) && locs(rest, n)
    case Con{Wa.Wasm.Instr.loop{_, body}, rest}:
      locs(body, n) && locs(rest, n)
    case Con{_, rest}:
      locs(rest, n)

# a local below n = |loc| passes the check of Wasm.valid.go
def chk.lt(+i: U32, +loc: U32, +n: Nat, en: {U32.to_nat(loc) == n : Nat}, c: {chk(i, n) == True{} : Bool}) ->
  {U32.is_lt(i, loc) == True{} : Bool}:
  G.lt_true(U32.cmp(i, loc), U32.to_nat(i), U32.to_nat(loc), N.U32.rel(i, loc),
    N.le_rw_r(1n+U32.to_nat(i), n, U32.to_nat(loc), Equal.sym(Nat, U32.to_nat(loc), n, en), M.lt_le(U32.to_nat(i), n, c)))

# equal conditions and equal results
def if.cong(-c1: Bool, -c2: Bool, -a: Maybe<&2, Wa.Wasm.Height>, -b: Maybe<&2, Wa.Wasm.Height>,
  ec: {c1 == c2 : Bool}, e: {a == b : Maybe<&2, Wa.Wasm.Height>}) ->
  {Wa.Wasm.valid.if(c1, u => a) == Wa.Wasm.valid.if(c2, u => b) : Maybe<&2, Wa.Wasm.Height>}:
  %ec : {Wa.Wasm.valid.if(c1, u => a) == Wa.Wasm.valid.if(_, u => b) : Maybe<&2, Wa.Wasm.Height>}
  %e : {Wa.Wasm.valid.if(c1, u => a) == Wa.Wasm.valid.if(c1, u => _) : Maybe<&2, Wa.Wasm.Height>}
  {==}

# equal conditions after the memory's
def mem.cong(+mem: Bool, -c1: Bool, -c2: Bool, ec: {c1 == c2 : Bool}) -> {Bool.and(mem, c1) == Bool.and(mem, c2) : Bool}:
  %ec : {Bool.and(mem, c1) == Bool.and(mem, _) : Bool}
  {==}

# go at the height k1 = k2
def go.at(+rest: List<&2, Wa.Wasm.Instr>, -k1: Nat, -k2: Nat, +labels: List<&2, Nat>, +loc: U32,
  +types: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Wa.Wasm.Func>, +mem: Bool,
  ek: {k1 == k2 : Nat},
  ih: {Wa.Wasm.valid.go(rest, k2, labels, loc, types, funcs, mem) == free.go(rest, k2, labels, types, funcs, mem) : Maybe<&2, Wa.Wasm.Height>}) ->
  {Wa.Wasm.valid.go(rest, k1, labels, loc, types, funcs, mem) == free.go(rest, k2, labels, types, funcs, mem) : Maybe<&2, Wa.Wasm.Height>}:
  %Equal.sym(Nat, k1, k2, ek) :
    {Wa.Wasm.valid.go(rest, _, labels, loc, types, funcs, mem) == free.go(rest, k2, labels, types, funcs, mem) : Maybe<&2, Wa.Wasm.Height>}
  ih

# a block's checks agree when its body's checks and the checks after it agree
def block.free(t: Maybe<&2, Wa.Wasm.Type>, +h: Nat, +loop: Bool,
  -b1: Nat -> Nat -> Maybe<&2, Wa.Wasm.Height>, -b2: Nat -> Nat -> Maybe<&2, Wa.Wasm.Height>,
  -m1: Nat -> Maybe<&2, Wa.Wasm.Height>, -m2: Nat -> Maybe<&2, Wa.Wasm.Height>,
  eb: @p: Nat -> @a: Nat -> {b1(p, a) == b2(p, a) : Maybe<&2, Wa.Wasm.Height>},
  em: @g: Nat -> {m1(g) == m2(g) : Maybe<&2, Wa.Wasm.Height>}) ->
  {Wa.Wasm.valid.block(t, h, loop, b1, m1) == free.block(t, h, loop, b2, m2) : Maybe<&2, Wa.Wasm.Height>}:
  match t:
    case None{}:
      {==}
    case Some{Wa.Wasm.Type{+p, +q}}:
      +a = Bool.pick(Nat, loop, p, q)
      +g = ad(q, sb(p, h))
      +eg = Equal.trans(Nat, Nat.add(Nat.sub(h, p), q), ad(q, Nat.sub(h, p)), g, ad.eq(q, Nat.sub(h, p)),
        Equal.cong(Nat, Nat, v => ad(q, v), Nat.sub(h, p), sb(p, h), sb.eq(p, h)))
      if.cong(Bool.and(Nat.is_ge(h, p), Wa.Wasm.valid.is_results(b1(p, a), q)), Bool.and(ge(p, h), Wa.Wasm.valid.is_results(b2(p, a), q)),
        m1(Nat.add(Nat.sub(h, p), q)), m2(g),
        Equal.trans(Bool, Bool.and(Nat.is_ge(h, p), Wa.Wasm.valid.is_results(b1(p, a), q)),
          Bool.and(ge(p, h), Wa.Wasm.valid.is_results(b1(p, a), q)), Bool.and(ge(p, h), Wa.Wasm.valid.is_results(b2(p, a), q)),
          Equal.cong(Bool, Bool, c => Bool.and(c, Wa.Wasm.valid.is_results(b1(p, a), q)), Nat.is_ge(h, p), ge(p, h), ge.eq(p, h)),
          Equal.cong(Maybe<&2, Wa.Wasm.Height>, Bool, m => Bool.and(ge(p, h), Wa.Wasm.valid.is_results(m, q)), b1(p, a), b2(p, a), eb(p, a))),
        Equal.trans(Maybe<&2, Wa.Wasm.Height>, m1(Nat.add(Nat.sub(h, p), q)), m1(g), m2(g),
          Equal.cong(Nat, Maybe<&2, Wa.Wasm.Height>, v => m1(v), Nat.add(Nat.sub(h, p), q), g, eg), em(g)))

def call.free(t: Maybe<&2, Wa.Wasm.Type>, +h: Nat,
  -m1: Nat -> Maybe<&2, Wa.Wasm.Height>, -m2: Nat -> Maybe<&2, Wa.Wasm.Height>,
  em: @g: Nat -> {m1(g) == m2(g) : Maybe<&2, Wa.Wasm.Height>}) ->
  {Wa.Wasm.valid.call(t, h, m1) == free.call(t, h, m2) : Maybe<&2, Wa.Wasm.Height>}:
  match t:
    case None{}:
      {==}
    case Some{Wa.Wasm.Type{+p, +q}}:
      +g = ad(q, sb(p, h))
      +eg = Equal.trans(Nat, Nat.add(Nat.sub(h, p), q), ad(q, Nat.sub(h, p)), g, ad.eq(q, Nat.sub(h, p)),
        Equal.cong(Nat, Nat, v => ad(q, v), Nat.sub(h, p), sb(p, h), sb.eq(p, h)))
      if.cong(Nat.is_ge(h, p), ge(p, h), m1(Nat.add(Nat.sub(h, p), q)), m2(g), ge.eq(p, h),
        Equal.trans(Maybe<&2, Wa.Wasm.Height>, m1(Nat.add(Nat.sub(h, p), q)), m1(g), m2(g),
          Equal.cong(Nat, Maybe<&2, Wa.Wasm.Height>, v => m1(v), Nat.add(Nat.sub(h, p), q), g, eg), em(g)))

# with every local below the locals' number, Wasm.valid.go is free.go
def go.free(xs: List<&2, Wa.Wasm.Instr>, +h: Nat, +labels: List<&2, Nat>, +loc: U32, +n: Nat,
  +types: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Wa.Wasm.Func>, +mem: Bool,
  +en: {U32.to_nat(loc) == n : Nat}, +ok: {locs(xs, n) == True{} : Bool}) ->
  {Wa.Wasm.valid.go(xs, h, labels, loc, types, funcs, mem) == free.go(xs, h, labels, types, funcs, mem) : Maybe<&2, Wa.Wasm.Height>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +rest}:
      match x:
        case Wa.Wasm.Instr.const{_}:
          go.free(rest, 1n+h, labels, loc, n, types, funcs, mem, en, ok)
        case Wa.Wasm.Instr.local_get{+i}:
          +c = chk.lt(i, loc, n, en, I.and.l(chk(i, n), locs(rest, n), ok))
          %Equal.sym(Bool, U32.is_lt(i, loc), True{}, c) :
            {Wa.Wasm.valid.if(_, u => Wa.Wasm.valid.go(rest, 1n+h, labels, loc, types, funcs, mem)) == free.go(rest, 1n+h, labels, types, funcs, mem) : Maybe<&2, Wa.Wasm.Height>}
          go.free(rest, 1n+h, labels, loc, n, types, funcs, mem, en, I.and.r(chk(i, n), locs(rest, n), ok))
        case Wa.Wasm.Instr.local_set{+i}:
          +c = chk.lt(i, loc, n, en, I.and.l(chk(i, n), locs(rest, n), ok))
          %Equal.sym(Bool, U32.is_lt(i, loc), True{}, c) :
            {Wa.Wasm.valid.if(Bool.and(_, Nat.is_ge(h, 1n)), u => Wa.Wasm.valid.go(rest, Nat.sub(h, 1n), labels, loc, types, funcs, mem)) ==
              Wa.Wasm.valid.if(ge(1n, h), u => free.go(rest, sb(1n, h), labels, types, funcs, mem)) : Maybe<&2, Wa.Wasm.Height>}
          if.cong(Nat.is_ge(h, 1n), ge(1n, h), Wa.Wasm.valid.go(rest, Nat.sub(h, 1n), labels, loc, types, funcs, mem), free.go(rest, sb(1n, h), labels, types, funcs, mem),
            ge.eq(1n, h), go.at(rest, Nat.sub(h, 1n), sb(1n, h), labels, loc, types, funcs, mem, sb.eq(1n, h),
              go.free(rest, sb(1n, h), labels, loc, n, types, funcs, mem, en, I.and.r(chk(i, n), locs(rest, n), ok))))
        case Wa.Wasm.Instr.local_tee{+i}:
          +c = chk.lt(i, loc, n, en, I.and.l(chk(i, n), locs(rest, n), ok))
          %Equal.sym(Bool, U32.is_lt(i, loc), True{}, c) :
            {Wa.Wasm.valid.if(Bool.and(_, Nat.is_ge(h, 1n)), u => Wa.Wasm.valid.go(rest, h, labels, loc, types, funcs, mem)) ==
              Wa.Wasm.valid.if(ge(1n, h), u => free.go(rest, h, labels, types, funcs, mem)) : Maybe<&2, Wa.Wasm.Height>}
          if.cong(Nat.is_ge(h, 1n), ge(1n, h), Wa.Wasm.valid.go(rest, h, labels, loc, types, funcs, mem), free.go(rest, h, labels, types, funcs, mem),
            ge.eq(1n, h), go.free(rest, h, labels, loc, n, types, funcs, mem, en, I.and.r(chk(i, n), locs(rest, n), ok)))
        case Wa.Wasm.Instr.op{_}:
          if.cong(Nat.is_ge(h, 2n), ge(2n, h), Wa.Wasm.valid.go(rest, Nat.sub(h, 1n), labels, loc, types, funcs, mem), free.go(rest, sb(1n, h), labels, types, funcs, mem),
            ge.eq(2n, h), go.at(rest, Nat.sub(h, 1n), sb(1n, h), labels, loc, types, funcs, mem, sb.eq(1n, h),
              go.free(rest, sb(1n, h), labels, loc, n, types, funcs, mem, en, ok)))
        case Wa.Wasm.Instr.eqz{}:
          if.cong(Nat.is_ge(h, 1n), ge(1n, h), Wa.Wasm.valid.go(rest, h, labels, loc, types, funcs, mem), free.go(rest, h, labels, types, funcs, mem),
            ge.eq(1n, h), go.free(rest, h, labels, loc, n, types, funcs, mem, en, ok))
        case Wa.Wasm.Instr.load{_}:
          if.cong(Bool.and(mem, Nat.is_ge(h, 1n)), Bool.and(mem, ge(1n, h)), Wa.Wasm.valid.go(rest, h, labels, loc, types, funcs, mem), free.go(rest, h, labels, types, funcs, mem),
            mem.cong(mem, Nat.is_ge(h, 1n), ge(1n, h), ge.eq(1n, h)), go.free(rest, h, labels, loc, n, types, funcs, mem, en, ok))
        case Wa.Wasm.Instr.load8_u{_}:
          if.cong(Bool.and(mem, Nat.is_ge(h, 1n)), Bool.and(mem, ge(1n, h)), Wa.Wasm.valid.go(rest, h, labels, loc, types, funcs, mem), free.go(rest, h, labels, types, funcs, mem),
            mem.cong(mem, Nat.is_ge(h, 1n), ge(1n, h), ge.eq(1n, h)), go.free(rest, h, labels, loc, n, types, funcs, mem, en, ok))
        case Wa.Wasm.Instr.store{_}:
          if.cong(Bool.and(mem, Nat.is_ge(h, 2n)), Bool.and(mem, ge(2n, h)), Wa.Wasm.valid.go(rest, Nat.sub(h, 2n), labels, loc, types, funcs, mem), free.go(rest, sb(2n, h), labels, types, funcs, mem),
            mem.cong(mem, Nat.is_ge(h, 2n), ge(2n, h), ge.eq(2n, h)), go.at(rest, Nat.sub(h, 2n), sb(2n, h), labels, loc, types, funcs, mem, sb.eq(2n, h),
              go.free(rest, sb(2n, h), labels, loc, n, types, funcs, mem, en, ok)))
        case Wa.Wasm.Instr.store8{_}:
          if.cong(Bool.and(mem, Nat.is_ge(h, 2n)), Bool.and(mem, ge(2n, h)), Wa.Wasm.valid.go(rest, Nat.sub(h, 2n), labels, loc, types, funcs, mem), free.go(rest, sb(2n, h), labels, types, funcs, mem),
            mem.cong(mem, Nat.is_ge(h, 2n), ge(2n, h), ge.eq(2n, h)), go.at(rest, Nat.sub(h, 2n), sb(2n, h), labels, loc, types, funcs, mem, sb.eq(2n, h),
              go.free(rest, sb(2n, h), labels, loc, n, types, funcs, mem, en, ok)))
        case Wa.Wasm.Instr.memory_size{}:
          Equal.cong(Maybe<&2, Wa.Wasm.Height>, Maybe<&2, Wa.Wasm.Height>, m => Wa.Wasm.valid.if(mem, u => m),
            Wa.Wasm.valid.go(rest, 1n+h, labels, loc, types, funcs, mem), free.go(rest, 1n+h, labels, types, funcs, mem),
            go.free(rest, 1n+h, labels, loc, n, types, funcs, mem, en, ok))
        case Wa.Wasm.Instr.memory_grow{}:
          if.cong(Bool.and(mem, Nat.is_ge(h, 1n)), Bool.and(mem, ge(1n, h)), Wa.Wasm.valid.go(rest, h, labels, loc, types, funcs, mem), free.go(rest, h, labels, types, funcs, mem),
            mem.cong(mem, Nat.is_ge(h, 1n), ge(1n, h), ge.eq(1n, h)), go.free(rest, h, labels, loc, n, types, funcs, mem, en, ok))
        case Wa.Wasm.Instr.block{+bt, +body}:
          block.free(Wa.Wasm.blocktype(types, bt), h, False{},
            p => a => Wa.Wasm.valid.go(body, p, Con{a, labels}, loc, types, funcs, mem), p => a => free.go(body, p, Con{a, labels}, types, funcs, mem),
            g => Wa.Wasm.valid.go(rest, g, labels, loc, types, funcs, mem), g => free.go(rest, g, labels, types, funcs, mem),
            p => a => go.free(body, p, Con{a, labels}, loc, n, types, funcs, mem, en, I.and.l(locs(body, n), locs(rest, n), ok)),
            g => go.free(rest, g, labels, loc, n, types, funcs, mem, en, I.and.r(locs(body, n), locs(rest, n), ok)))
        case Wa.Wasm.Instr.loop{+bt, +body}:
          block.free(Wa.Wasm.blocktype(types, bt), h, True{},
            p => a => Wa.Wasm.valid.go(body, p, Con{a, labels}, loc, types, funcs, mem), p => a => free.go(body, p, Con{a, labels}, types, funcs, mem),
            g => Wa.Wasm.valid.go(rest, g, labels, loc, types, funcs, mem), g => free.go(rest, g, labels, types, funcs, mem),
            p => a => go.free(body, p, Con{a, labels}, loc, n, types, funcs, mem, en, I.and.l(locs(body, n), locs(rest, n), ok)),
            g => go.free(rest, g, labels, loc, n, types, funcs, mem, en, I.and.r(locs(body, n), locs(rest, n), ok)))
        case Wa.Wasm.Instr.br{_}:
          {==}
        case Wa.Wasm.Instr.br_if{+l}:
          Equal.cong(Maybe<&2, Wa.Wasm.Height>, Maybe<&2, Wa.Wasm.Height>,
            m => Wa.Wasm.valid.if(Wa.Wasm.valid.br_if(Wa.Wasm.valid.label(labels, l), h), u => m),
            Wa.Wasm.valid.go(rest, Nat.sub(h, 1n), labels, loc, types, funcs, mem), free.go(rest, sb(1n, h), labels, types, funcs, mem),
            go.at(rest, Nat.sub(h, 1n), sb(1n, h), labels, loc, types, funcs, mem, sb.eq(1n, h),
              go.free(rest, sb(1n, h), labels, loc, n, types, funcs, mem, en, ok)))
        case Wa.Wasm.Instr.br_table{_, _}:
          {==}
        case Wa.Wasm.Instr.call{+x}:
          call.free(Wa.Wasm.func.type(types, funcs, x), h,
            g => Wa.Wasm.valid.go(rest, g, labels, loc, types, funcs, mem), g => free.go(rest, g, labels, types, funcs, mem),
            g => go.free(rest, g, labels, loc, n, types, funcs, mem, en, ok))

# Labels
# ------

# d inner blocks of no values, then outer block of oq values, then function
# label of fq values
def lab.of(d: Nat, oq: Nat, fq: Nat) -> List<&2, Nat>:
  match d:
    case 0n:
      [oq, fq]
    case 1n+p:
      Con{0n, lab.of(p, oq, fq)}

def lab(d: Nat) -> List<&2, Nat>:
  lab.of(d, 0n, 1n)

def lab.zero.if(z: Bool, +p: Nat, +d: Nat, +oq: Nat, +fq: Nat,
  ih: {Wa.Wasm.valid.label(lab.of(1n+d, oq, fq), U32.from_nat(p)) == Some{0n} : Maybe<&2, Nat>}) ->
  {Wa.Wasm.valid.label.if(z, 0n, u => Wa.Wasm.valid.label(lab.of(1n+d, oq, fq), U32.sub(U32.inc(U32.from_nat(p)), 1))) == Some{0n} : Maybe<&2, Nat>}:
  match z:
    case True{}:
      {==}
    case False{}:
      %I.U32.inc_dec(U32.from_nat(p)) : {Wa.Wasm.valid.label(lab.of(1n+d, oq, fq), _) == Some{0n} : Maybe<&2, Nat>}
      ih

# any label m <= d inside 1 + d zero-arity blocks has arity 0 (also on U32 wrap)
def lab.zero(+m: Nat, +d: Nat, +oq: Nat, +fq: Nat, h: N.Le(m, d)) ->
  {Wa.Wasm.valid.label(lab.of(1n+d, oq, fq), U32.from_nat(m)) == Some{0n} : Maybe<&2, Nat>}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match d:
        case 0n:
          Empty.absurd({Wa.Wasm.valid.label(lab.of(1n, oq, fq), U32.from_nat(1n+p)) == Some{0n} : Maybe<&2, Nat>}, h)
        case 1n+q:
          lab.zero.if(U32.is_zero(U32.inc(U32.from_nat(p))), p, q, oq, fq, lab.zero(p, q, oq, fq, h))

# every label in iota(k, a) has arity 0 when a + k <= d
def iota.ok(+k: Nat, +a: Nat, +d: Nat, +oq: Nat, +fq: Nat, +h: N.Le(Nat.add(a, k), d)) ->
  {Wa.Wasm.valid.labels_eq(Cr.Cir.code.iota(k, U32.from_nat(a)), lab.of(1n+d, oq, fq), 0n) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +ha = N.le_trans(a, Nat.add(a, 1n+p), d, N.le_add_r(a, 1n+p), h)
      +h1 = N.le_rw_l(Nat.add(a, 1n+p), Nat.add(1n+a, p), d, N.add_succ_r(a, p), h)
      %Equal.sym(Maybe<&2, Nat>, Wa.Wasm.valid.label(lab.of(1n+d, oq, fq), U32.from_nat(a)), Some{0n}, lab.zero(a, d, oq, fq, ha)) :
        {Bool.and(Wa.Wasm.valid.same_arity(_, 0n), Wa.Wasm.valid.labels_eq(Cr.Cir.code.iota(p, U32.inc(U32.from_nat(a))), lab.of(1n+d, oq, fq), 0n)) == True{} : Bool}
      iota.ok(p, 1n+a, d, oq, fq, h1)

def lab.br.if(z: Bool, +p: Nat, +oq: Nat, +fq: Nat,
  ih: {Wa.Wasm.valid.br(Wa.Wasm.valid.label(lab.of(p, oq, fq), U32.from_nat(p)), oq) == True{} : Bool}) ->
  {Wa.Wasm.valid.br(Wa.Wasm.valid.label.if(z, 0n, u => Wa.Wasm.valid.label(lab.of(p, oq, fq), U32.sub(U32.inc(U32.from_nat(p)), 1))), oq) == True{} : Bool}:
  match z:
    case True{}:
      nat.ge_zero(oq)
    case False{}:
      %I.U32.inc_dec(U32.from_nat(p)) : {Wa.Wasm.valid.br(Wa.Wasm.valid.label(lab.of(p, oq, fq), _), oq) == True{} : Bool}
      ih

# branching to label d with oq values on the stack is valid from d levels inside
# the outer block (also when d wraps around, hitting an inner 0-arity block)
def lab.br.out(+d: Nat, +oq: Nat, +fq: Nat) ->
  {Wa.Wasm.valid.br(Wa.Wasm.valid.label(lab.of(d, oq, fq), U32.from_nat(d)), oq) == True{} : Bool}:
  match d:
    case 0n:
      nat.ge_refl(oq)
    case 1n+p:
      lab.br.if(U32.is_zero(U32.inc(U32.from_nat(p))), p, oq, fq, lab.br.out(p, oq, fq))

# Register indices
# ----------------

# a carry in adds one
def adc.carry(+n: Nat, a: Word(n), b: Word(n)) ->
  {Word.adc(n, a, b, False{}, True{}) == Word.inc(n, Word.adc(n, a, b, False{}, False{})) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{False{}, at} WCon{False{}, bt}:
          {==}
        case WCon{False{}, +at} WCon{True{}, +bt}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, at, bt, False{}, True{}),
            Word.inc(p, Word.adc(p, at, bt, False{}, False{})), adc.carry(p, at, bt))
        case WCon{True{}, +at} WCon{False{}, +bt}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, at, bt, False{}, True{}),
            Word.inc(p, Word.adc(p, at, bt, False{}, False{})), adc.carry(p, at, bt))
        case WCon{True{}, at} WCon{True{}, bt}:
          {==}

# a + (b + 1) = (a + b) + 1, with the carry c
def adc.inc(+n: Nat, a: Word(n), b: Word(n), c: Bool) ->
  {Word.adc(n, a, Word.inc(n, b), False{}, c) == Word.inc(n, Word.adc(n, a, b, False{}, c)) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b c:
        case WCon{False{}, at} WCon{False{}, bt} False{}:
          {==}
        case WCon{False{}, +at} WCon{False{}, +bt} True{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, at, bt, False{}, True{}),
            Word.inc(p, Word.adc(p, at, bt, False{}, False{})), adc.carry(p, at, bt))
        case WCon{True{}, +at} WCon{False{}, +bt} False{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, at, bt, False{}, True{}),
            Word.inc(p, Word.adc(p, at, bt, False{}, False{})), adc.carry(p, at, bt))
        case WCon{True{}, at} WCon{False{}, bt} True{}:
          {==}
        case WCon{False{}, +at} WCon{True{}, +bt} False{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, at, Word.inc(p, bt), False{}, False{}),
            Word.inc(p, Word.adc(p, at, bt, False{}, False{})), adc.inc(p, at, bt, False{}))
        case WCon{False{}, +at} WCon{True{}, +bt} True{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, at, Word.inc(p, bt), False{}, False{}),
            Word.adc(p, at, bt, False{}, True{}),
            Equal.trans(Word(p), Word.adc(p, at, Word.inc(p, bt), False{}, False{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})),
              Word.adc(p, at, bt, False{}, True{}), adc.inc(p, at, bt, False{}),
              Equal.sym(Word(p), Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})), adc.carry(p, at, bt))))
        case WCon{True{}, +at} WCon{True{}, +bt} False{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, at, Word.inc(p, bt), False{}, False{}),
            Word.adc(p, at, bt, False{}, True{}),
            Equal.trans(Word(p), Word.adc(p, at, Word.inc(p, bt), False{}, False{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})),
              Word.adc(p, at, bt, False{}, True{}), adc.inc(p, at, bt, False{}),
              Equal.sym(Word(p), Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})), adc.carry(p, at, bt))))
        case WCon{True{}, +at} WCon{True{}, +bt} True{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, at, Word.inc(p, bt), False{}, True{}),
            Word.inc(p, Word.adc(p, at, bt, False{}, True{})), adc.inc(p, at, bt, True{}))

# a + (b + 1) = (a + b) + 1 on U32
def add.inc(a: U32, b: U32) -> {U32.add(a, U32.inc(b)) == U32.inc(U32.add(a, b)) : U32}:
  match a b:
    case U32{x} U32{y}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.adc(32n, x, Word.inc(32n, y), False{}, False{}),
        Word.inc(32n, Word.adc(32n, x, y, False{}, False{})), adc.inc(32n, x, y, False{}))

# register r in helper is local r
def add0(+r: Nat) -> {Cr.Cir.l.of(0, r) == U32.from_nat(r) : U32}:
  match r:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(U32, U32.add(0, U32.inc(U32.from_nat(p))), U32.inc(U32.add(0, U32.from_nat(p))), U32.from_nat(1n+p),
        add.inc(0, U32.from_nat(p)), Equal.cong(U32, U32, x => U32.inc(x), U32.add(0, U32.from_nat(p)), U32.from_nat(p), add0(p)))

# helper function index r is WASM function 5 + r
def add5(+r: Nat) -> {U32.add(5, U32.from_nat(r)) == U32.from_nat(5n+r) : U32}:
  match r:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(U32, U32.add(5, U32.inc(U32.from_nat(p))), U32.inc(U32.add(5, U32.from_nat(p))), U32.from_nat(6n+p),
        add.inc(5, U32.from_nat(p)), Equal.cong(U32, U32, x => U32.inc(x), U32.add(5, U32.from_nat(p)), U32.from_nat(5n+p), add5(p)))

# register r in run is local 8 + r
def add8(+r: Nat) -> {Cr.Cir.l.reg(r) == U32.from_nat(8n+r) : U32}:
  match r:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(U32, U32.add(8, U32.inc(U32.from_nat(p))), U32.inc(U32.add(8, U32.from_nat(p))), U32.from_nat(9n+p),
        add.inc(8, U32.from_nat(p)), Equal.cong(U32, U32, x => U32.inc(x), U32.add(8, U32.from_nat(p)), U32.from_nat(8n+p), add8(p)))

# Type and function lookups in Cir.module.with
# --------------------------------------------

def type.at.get(xs: List<&2, Wa.Wasm.Type>, +i: Nat, +M: U32, +h: N.Le(i, U32.to_nat(M))) ->
  {Wa.Wasm.type.at(xs, U32.from_nat(i)) == List.get(&2, Wa.Wasm.Type, xs, i) : Maybe<&2, Wa.Wasm.Type>}:
  match xs:
    case Nil{}:
      match i:
        case 0n:
          {==}
        case 1n+_:
          {==}
    case Con{t, +rest}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          +hp = N.weaken(p, U32.to_nat(M), h)
          +ep = M.tofrom(p, M, hp)
          +h2 = N.le_rw_l(1n+p, 1n+U32.to_nat(U32.from_nat(p)), U32.to_nat(M),
            Equal.cong(Nat, Nat, v => 1n+v, p, U32.to_nat(U32.from_nat(p)), Equal.sym(Nat, U32.to_nat(U32.from_nat(p)), p, ep)), h)
          +hz = M.nz(U32.from_nat(p), M, h2)
          %Equal.sym(Bool, U32.is_zero(U32.inc(U32.from_nat(p))), False{}, hz) :
            {Wa.Wasm.type.at.if(_, t, u => Wa.Wasm.type.at(rest, U32.sub(U32.inc(U32.from_nat(p)), 1))) == List.get(&2, Wa.Wasm.Type, rest, p) : Maybe<&2, Wa.Wasm.Type>}
          %I.U32.inc_dec(U32.from_nat(p)) : {Wa.Wasm.type.at(rest, _) == List.get(&2, Wa.Wasm.Type, rest, p) : Maybe<&2, Wa.Wasm.Type>}
          type.at.get(rest, p, M, hp)

def func.at.get(fs: List<&2, Wa.Wasm.Func>, +i: Nat, +M: U32, +h: N.Le(i, U32.to_nat(M))) ->
  {Wa.Wasm.func.at(fs, U32.from_nat(i)) == List.get(&2, Wa.Wasm.Func, fs, i) : Maybe<&2, Wa.Wasm.Func>}:
  match fs:
    case Nil{}:
      match i:
        case 0n:
          {==}
        case 1n+_:
          {==}
    case Con{f, +rest}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          +hp = N.weaken(p, U32.to_nat(M), h)
          +ep = M.tofrom(p, M, hp)
          +h2 = N.le_rw_l(1n+p, 1n+U32.to_nat(U32.from_nat(p)), U32.to_nat(M),
            Equal.cong(Nat, Nat, v => 1n+v, p, U32.to_nat(U32.from_nat(p)), Equal.sym(Nat, U32.to_nat(U32.from_nat(p)), p, ep)), h)
          +hz = M.nz(U32.from_nat(p), M, h2)
          %Equal.sym(Bool, U32.is_zero(U32.inc(U32.from_nat(p))), False{}, hz) :
            {Wa.Wasm.func.at.if(_, f, u => Wa.Wasm.func.at(rest, U32.sub(U32.inc(U32.from_nat(p)), 1))) == List.get(&2, Wa.Wasm.Func, rest, p) : Maybe<&2, Wa.Wasm.Func>}
          %I.U32.inc_dec(U32.from_nat(p)) : {Wa.Wasm.func.at(rest, _) == List.get(&2, Wa.Wasm.Func, rest, p) : Maybe<&2, Wa.Wasm.Func>}
          func.at.get(rest, p, M, hp)

def none.ne.some(-A: Data, -x: A, e: {None{} == Some{x} : Maybe<&2, A>}) -> Empty:
  +eb = Equal.cong(Maybe<&2, A>, Bool, m => Maybe.is_some(&2, A, m), None{}, Some{x}, e)
  L.ft(Empty, eb)

def some.inj(-A: Data, +x: A, +y: A, e: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, x), Some{x}, Some{y}, e)

def get.lt(-A: Data, xs: List<&2, A>, i: Nat, -x: A, e: {List.get(&2, A, xs, i) == Some{x} : Maybe<&2, A>}) ->
  N.Le(1n+i, List.length(&2, A, xs)):
  match xs:
    case Nil{}:
      Empty.absurd(N.Le(1n+i, 0n), none.ne.some(A, x, e))
    case Con{_, rest}:
      match i:
        case 0n:
          N.le_zero(List.length(&2, A, rest))
        case 1n+p:
          get.lt(A, rest, p, x, e)

def get.app.l(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, i: Nat, h: N.Le(1n+i, List.length(&2, A, xs))) ->
  {List.get(&2, A, List.append(&2, A, xs, ys), i) == List.get(&2, A, xs, i) : Maybe<&2, A>}:
  match xs:
    case Nil{}:
      Empty.absurd({List.get(&2, A, ys, i) == None{} : Maybe<&2, A>}, h)
    case Con{_, rest}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          get.app.l(A, rest, ys, p, h)

def get.app.r(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +i: Nat) ->
  {List.get(&2, A, List.append(&2, A, xs, ys), Nat.add(List.length(&2, A, xs), i)) == List.get(&2, A, ys, i) : Maybe<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      get.app.r(A, rest, ys, i)

def len.func.types(fs: List<&2, Cr.Cir.Func>) ->
  {List.length(&2, Wa.Wasm.Type, Cr.Cir.func.types(fs)) == List.length(&2, Cr.Cir.Func, fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Func{_, _, _, _, _}, rest}:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Wa.Wasm.Type, Cr.Cir.func.types(rest)), List.length(&2, Cr.Cir.Func, rest), len.func.types(rest))

def len.func.all(fs: List<&2, Cr.Cir.Func>, +ti: U32, +bti: U32) ->
  {List.length(&2, Wa.Wasm.Func, Cr.Cir.func.all(fs, ti, bti)) == List.length(&2, Cr.Cir.Func, fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, Wa.Wasm.Func, Cr.Cir.func.all(rest, U32.inc(ti), U32.inc(bti))),
        List.length(&2, Cr.Cir.Func, rest), len.func.all(rest, U32.inc(ti), U32.inc(bti)))

def func.ftype(fn: Cr.Cir.Func) -> Maybe<&2, Wa.Wasm.Type>:
  match fn:
    case Cr.Cir.Func{a, _, _, rs, _}:
      Some{Wa.Wasm.Type{a, List.length(&2, Cr.Cir.Expr, rs)}}

def func.btype(fn: Cr.Cir.Func) -> Maybe<&2, Wa.Wasm.Type>:
  match fn:
    case Cr.Cir.Func{_, _, _, rs, _}:
      Some{Wa.Wasm.Type{0n, List.length(&2, Cr.Cir.Expr, rs)}}

def get.func.types(fs: List<&2, Cr.Cir.Func>, i: Nat,
  +p: Nat, +fregs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>,
  e: {List.get(&2, Cr.Cir.Func, fs, i) == Some{Cr.Cir.Func{p, fregs, body, ret, oom}} : Maybe<&2, Cr.Cir.Func>}) ->
  {List.get(&2, Wa.Wasm.Type, Cr.Cir.func.types(fs), i) == Some{Wa.Wasm.Type{p, List.length(&2, Cr.Cir.Expr, ret)}} : Maybe<&2, Wa.Wasm.Type>}:
  match fs:
    case Nil{}:
      Empty.absurd({None{} == Some{Wa.Wasm.Type{p, List.length(&2, Cr.Cir.Expr, ret)}} : Maybe<&2, Wa.Wasm.Type>},
        none.ne.some(Cr.Cir.Func, Cr.Cir.Func{p, fregs, body, ret, oom}, e))
    case Con{Cr.Cir.Func{+px, +rx, +bx, +retx, +ox}, rest}:
      match i:
        case 0n:
          +ef = some.inj(Cr.Cir.Func, Cr.Cir.Func{px, rx, bx, retx, ox}, Cr.Cir.Func{p, fregs, body, ret, oom}, e)
          Equal.cong(Cr.Cir.Func, Maybe<&2, Wa.Wasm.Type>, fn => func.ftype(fn),
            Cr.Cir.Func{px, rx, bx, retx, ox}, Cr.Cir.Func{p, fregs, body, ret, oom}, ef)
        case 1n+q:
          get.func.types(rest, q, p, fregs, body, ret, oom, e)

def get.func.btypes(fs: List<&2, Cr.Cir.Func>, i: Nat,
  +p: Nat, +fregs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>,
  e: {List.get(&2, Cr.Cir.Func, fs, i) == Some{Cr.Cir.Func{p, fregs, body, ret, oom}} : Maybe<&2, Cr.Cir.Func>}) ->
  {List.get(&2, Wa.Wasm.Type, Cr.Cir.func.block_types(fs), i) == Some{Wa.Wasm.Type{0n, List.length(&2, Cr.Cir.Expr, ret)}} : Maybe<&2, Wa.Wasm.Type>}:
  match fs:
    case Nil{}:
      Empty.absurd({None{} == Some{Wa.Wasm.Type{0n, List.length(&2, Cr.Cir.Expr, ret)}} : Maybe<&2, Wa.Wasm.Type>},
        none.ne.some(Cr.Cir.Func, Cr.Cir.Func{p, fregs, body, ret, oom}, e))
    case Con{Cr.Cir.Func{+px, +rx, +bx, +retx, +ox}, rest}:
      match i:
        case 0n:
          +ef = some.inj(Cr.Cir.Func, Cr.Cir.Func{px, rx, bx, retx, ox}, Cr.Cir.Func{p, fregs, body, ret, oom}, e)
          Equal.cong(Cr.Cir.Func, Maybe<&2, Wa.Wasm.Type>, fn => func.btype(fn),
            Cr.Cir.Func{px, rx, bx, retx, ox}, Cr.Cir.Func{p, fregs, body, ret, oom}, ef)
        case 1n+q:
          get.func.btypes(rest, q, p, fregs, body, ret, oom, e)

def get.func.type.of(fs: List<&2, Cr.Cir.Func>, +ts: List<&2, Wa.Wasm.Type>, +a: Nat, +bti: U32, +i: Nat,
  -f: Cr.Cir.Func, e: {List.get(&2, Cr.Cir.Func, fs, i) == Some{f} : Maybe<&2, Cr.Cir.Func>}) ->
  {Maybe.bind(&2, Wa.Wasm.Func, Wa.Wasm.Type, List.get(&2, Wa.Wasm.Func, Cr.Cir.func.all(fs, U32.from_nat(a), bti), i),
    wf => Wa.Wasm.func.type.of(ts, wf)) == Wa.Wasm.type.at(ts, U32.from_nat(Nat.add(a, i))) : Maybe<&2, Wa.Wasm.Type>}:
  match fs:
    case Nil{}:
      Empty.absurd({None{} == Wa.Wasm.type.at(ts, U32.from_nat(Nat.add(a, i))) : Maybe<&2, Wa.Wasm.Type>},
        none.ne.some(Cr.Cir.Func, f, e))
    case Con{Cr.Cir.Func{_, _, _, _, _}, rest}:
      match i:
        case 0n:
          Equal.cong(Nat, Maybe<&2, Wa.Wasm.Type>, v => Wa.Wasm.type.at(ts, U32.from_nat(v)), a, Nat.add(a, 0n),
            Equal.sym(Nat, Nat.add(a, 0n), a, N.add_zero(a)))
        case 1n+q:
          Equal.trans(Maybe<&2, Wa.Wasm.Type>,
            Maybe.bind(&2, Wa.Wasm.Func, Wa.Wasm.Type, List.get(&2, Wa.Wasm.Func, Cr.Cir.func.all(rest, U32.from_nat(1n+a), U32.inc(bti)), q),
              wf => Wa.Wasm.func.type.of(ts, wf)),
            Wa.Wasm.type.at(ts, U32.from_nat(Nat.add(1n+a, q))),
            Wa.Wasm.type.at(ts, U32.from_nat(Nat.add(a, 1n+q))),
            get.func.type.of(rest, ts, 1n+a, U32.inc(bti), q, f, e),
            Equal.cong(Nat, Maybe<&2, Wa.Wasm.Type>, v => Wa.Wasm.type.at(ts, U32.from_nat(v)),
              1n+Nat.add(a, q), Nat.add(a, 1n+q), Equal.sym(Nat, Nat.add(a, 1n+q), 1n+Nat.add(a, q), N.add_succ_r(a, q))))

def le.double(+n: Nat) -> N.Le(n, Nat.double(n)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      N.le_succ(p, Nat.double(p), le.double(p))

def add.self_double(+n: Nat) -> {Nat.add(n, n) == Nat.double(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat, 1n+Nat.add(p, 1n+p), 2n+Nat.add(p, p), 2n+Nat.double(p),
        Equal.cong(Nat, Nat, v => 1n+v, Nat.add(p, 1n+p), 1n+Nat.add(p, p), N.add_succ_r(p, p)),
        Equal.cong(Nat, Nat, v => 2n+v, Nat.add(p, p), Nat.double(p), add.self_double(p)))

# type index 5 + i in Cir.module.with's types is helper i's function type
def ts.at.fn(+funcs: List<&2, Cr.Cir.Func>, +i: Nat, +M: U32,
  +p: Nat, +fregs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>,
  +e: {List.get(&2, Cr.Cir.Func, funcs, i) == Some{Cr.Cir.Func{p, fregs, body, ret, oom}} : Maybe<&2, Cr.Cir.Func>},
  +bn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M))) ->
  {Wa.Wasm.type.at(M.mod.with.ts(funcs), U32.from_nat(5n+i)) == Some{Wa.Wasm.Type{p, List.length(&2, Cr.Cir.Expr, ret)}} : Maybe<&2, Wa.Wasm.Type>}:
  +nf = List.length(&2, Cr.Cir.Func, funcs)
  +hlt = get.lt(Cr.Cir.Func, funcs, i, Cr.Cir.Func{p, fregs, body, ret, oom}, e)
  +hi5 = N.le_trans(5n+i, 5n+nf, U32.to_nat(M), N.weaken(i, nf, hlt),
    N.le_trans(5n+nf, 5n+Nat.double(nf), U32.to_nat(M), le.double(nf), bn))
  +hlt2 = N.le_rw_r(1n+i, nf, List.length(&2, Wa.Wasm.Type, Cr.Cir.func.types(funcs)),
    Equal.sym(Nat, List.length(&2, Wa.Wasm.Type, Cr.Cir.func.types(funcs)), nf, len.func.types(funcs)), hlt)
  Equal.trans(Maybe<&2, Wa.Wasm.Type>,
    Wa.Wasm.type.at(M.mod.with.ts(funcs), U32.from_nat(5n+i)),
    List.get(&2, Wa.Wasm.Type, M.mod.with.ts(funcs), 5n+i),
    Some{Wa.Wasm.Type{p, List.length(&2, Cr.Cir.Expr, ret)}},
    type.at.get(M.mod.with.ts(funcs), 5n+i, M, hi5),
    Equal.trans(Maybe<&2, Wa.Wasm.Type>,
      List.get(&2, Wa.Wasm.Type, List.append(&2, Wa.Wasm.Type, Cr.Cir.func.types(funcs), Cr.Cir.func.block_types(funcs)), i),
      List.get(&2, Wa.Wasm.Type, Cr.Cir.func.types(funcs), i),
      Some{Wa.Wasm.Type{p, List.length(&2, Cr.Cir.Expr, ret)}},
      get.app.l(Wa.Wasm.Type, Cr.Cir.func.types(funcs), Cr.Cir.func.block_types(funcs), i, hlt2),
      get.func.types(funcs, i, p, fregs, body, ret, oom, e)))

# type index 5 + |funcs| + i in Cir.module.with's types is helper i's block type
def ts.at.blk(+funcs: List<&2, Cr.Cir.Func>, +i: Nat, +M: U32,
  +p: Nat, +fregs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>,
  +e: {List.get(&2, Cr.Cir.Func, funcs, i) == Some{Cr.Cir.Func{p, fregs, body, ret, oom}} : Maybe<&2, Cr.Cir.Func>},
  +bn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M))) ->
  {Wa.Wasm.type.at(M.mod.with.ts(funcs), U32.from_nat(5n+Nat.add(List.length(&2, Cr.Cir.Func, funcs), i))) ==
    Some{Wa.Wasm.Type{0n, List.length(&2, Cr.Cir.Expr, ret)}} : Maybe<&2, Wa.Wasm.Type>}:
  +nf = List.length(&2, Cr.Cir.Func, funcs)
  +hlt = get.lt(Cr.Cir.Func, funcs, i, Cr.Cir.Func{p, fregs, body, ret, oom}, e)
  +hi2 = N.le_trans(5n+Nat.add(nf, i), 5n+Nat.double(nf), U32.to_nat(M),
    N.le_rw_r(Nat.add(nf, i), Nat.add(nf, nf), Nat.double(nf), add.self_double(nf),
      N.add_mono(nf, nf, i, nf, N.le_refl(nf), N.weaken(i, nf, hlt))), bn)
  +ft = Cr.Cir.func.types(funcs)
  +fb = Cr.Cir.func.block_types(funcs)
  Equal.trans(Maybe<&2, Wa.Wasm.Type>,
    Wa.Wasm.type.at(M.mod.with.ts(funcs), U32.from_nat(5n+Nat.add(nf, i))),
    List.get(&2, Wa.Wasm.Type, M.mod.with.ts(funcs), 5n+Nat.add(nf, i)),
    Some{Wa.Wasm.Type{0n, List.length(&2, Cr.Cir.Expr, ret)}},
    type.at.get(M.mod.with.ts(funcs), 5n+Nat.add(nf, i), M, hi2),
    Equal.trans(Maybe<&2, Wa.Wasm.Type>,
      List.get(&2, Wa.Wasm.Type, List.append(&2, Wa.Wasm.Type, ft, fb), Nat.add(nf, i)),
      List.get(&2, Wa.Wasm.Type, List.append(&2, Wa.Wasm.Type, ft, fb), Nat.add(List.length(&2, Wa.Wasm.Type, ft), i)),
      Some{Wa.Wasm.Type{0n, List.length(&2, Cr.Cir.Expr, ret)}},
      Equal.cong(Nat, Maybe<&2, Wa.Wasm.Type>, v => List.get(&2, Wa.Wasm.Type, List.append(&2, Wa.Wasm.Type, ft, fb), Nat.add(v, i)),
        nf, List.length(&2, Wa.Wasm.Type, ft), Equal.sym(Nat, List.length(&2, Wa.Wasm.Type, ft), nf, len.func.types(funcs))),
      Equal.trans(Maybe<&2, Wa.Wasm.Type>,
        List.get(&2, Wa.Wasm.Type, List.append(&2, Wa.Wasm.Type, ft, fb), Nat.add(List.length(&2, Wa.Wasm.Type, ft), i)),
        List.get(&2, Wa.Wasm.Type, fb, i),
        Some{Wa.Wasm.Type{0n, List.length(&2, Cr.Cir.Expr, ret)}},
        get.app.r(Wa.Wasm.Type, ft, fb, i),
        get.func.btypes(funcs, i, p, fregs, body, ret, oom, e))))

# function index 5 + fn in Cir.module.with has helper fn's type
def func.type.fn(+prog0: Cr.Cir.Stmt, +regs0: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +fn: U32, +M: U32,
  +p: Nat, +fregs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>,
  +e: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == Some{Cr.Cir.Func{p, fregs, body, ret, oom}} : Maybe<&2, Cr.Cir.Func>},
  +bn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M))) ->
  {Wa.Wasm.func.type(M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), U32.add(5, fn)) ==
    Some{Wa.Wasm.Type{p, List.length(&2, Cr.Cir.Expr, ret)}} : Maybe<&2, Wa.Wasm.Type>}:
  +i = U32.to_nat(fn)
  +nf = List.length(&2, Cr.Cir.Func, funcs)
  +hlt = get.lt(Cr.Cir.Func, funcs, i, Cr.Cir.Func{p, fregs, body, ret, oom}, e)
  +hi5 = N.le_trans(5n+i, 5n+nf, U32.to_nat(M), N.weaken(i, nf, hlt),
    N.le_trans(5n+nf, 5n+Nat.double(nf), U32.to_nat(M), le.double(nf), bn))
  +hi = N.le_trans(i, 5n+i, U32.to_nat(M), N.le_add_l(5n, i), hi5)
  +eadd = Equal.trans(U32, U32.add(5, fn), U32.add(5, U32.from_nat(i)), U32.from_nat(5n+i),
    Equal.cong(U32, U32, v => U32.add(5, v), fn, U32.from_nat(i), Equal.sym(U32, U32.from_nat(i), fn, u32.from_to(fn, M, hi))),
    add5(i))
  +ts = M.mod.with.ts(funcs)
  +fs = M.mod.with.fs(prog0, regs0, funcs, k)
  +bti = U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs))
  %Equal.sym(U32, U32.add(5, fn), U32.from_nat(5n+i), eadd) :
    {Wa.Wasm.func.type(ts, fs, _) == Some{Wa.Wasm.Type{p, List.length(&2, Cr.Cir.Expr, ret)}} : Maybe<&2, Wa.Wasm.Type>}
  Equal.trans(Maybe<&2, Wa.Wasm.Type>,
    Maybe.bind(&2, Wa.Wasm.Func, Wa.Wasm.Type, Wa.Wasm.func.at(fs, U32.from_nat(5n+i)), wf => Wa.Wasm.func.type.of(ts, wf)),
    Maybe.bind(&2, Wa.Wasm.Func, Wa.Wasm.Type, List.get(&2, Wa.Wasm.Func, fs, 5n+i), wf => Wa.Wasm.func.type.of(ts, wf)),
    Some{Wa.Wasm.Type{p, List.length(&2, Cr.Cir.Expr, ret)}},
    Equal.cong(Maybe<&2, Wa.Wasm.Func>, Maybe<&2, Wa.Wasm.Type>,
      mf => Maybe.bind(&2, Wa.Wasm.Func, Wa.Wasm.Type, mf, wf => Wa.Wasm.func.type.of(ts, wf)),
      Wa.Wasm.func.at(fs, U32.from_nat(5n+i)), List.get(&2, Wa.Wasm.Func, fs, 5n+i), func.at.get(fs, 5n+i, M, hi5)),
    Equal.trans(Maybe<&2, Wa.Wasm.Type>,
      Maybe.bind(&2, Wa.Wasm.Func, Wa.Wasm.Type, List.get(&2, Wa.Wasm.Func, Cr.Cir.func.all(funcs, 5, bti), i), wf => Wa.Wasm.func.type.of(ts, wf)),
      Wa.Wasm.type.at(ts, U32.from_nat(5n+i)),
      Some{Wa.Wasm.Type{p, List.length(&2, Cr.Cir.Expr, ret)}},
      get.func.type.of(funcs, ts, 5n, bti, i, Cr.Cir.Func{p, fregs, body, ret, oom}, e),
      ts.at.fn(funcs, i, M, p, fregs, body, ret, oom, e, bn)))

# Expressions, constants, and pops
# --------------------------------

# the code of an expression leaves one value
def free.expr(+base: U32, e: Cr.Cir.Expr, +acc: List<&2, Wa.Wasm.Instr>, +h: Nat,
  +labels: List<&2, Nat>, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>) ->
  {free.go(Cr.Cir.code.expr(base, e, acc), h, labels, ts, fs, True{}) == free.go(acc, 1n+h, labels, ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}:
  match e:
    case Cr.Cir.Expr.const{_}:
      {==}
    case Cr.Cir.Expr.get{_}:
      {==}
    case Cr.Cir.Expr.op{+o, +a, +b}:
      +X = Cr.Cir.code.expr(base, b, Con{Cr.Cir.i.op(Cr.Cir.op.wasm(o)), acc})
      Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.expr(base, a, X), h, labels, ts, fs, True{}), free.go(X, 1n+h, labels, ts, fs, True{}),
        free.go(acc, 1n+h, labels, ts, fs, True{}), free.expr(base, a, X, h, labels, ts, fs),
        free.expr(base, b, Con{Cr.Cir.i.op(Cr.Cir.op.wasm(o)), acc}, 1n+h, labels, ts, fs))
    case Cr.Cir.Expr.eqz{+a}:
      free.expr(base, a, Con{Wa.Wasm.Instr.eqz{}, acc}, h, labels, ts, fs)
    case Cr.Cir.Expr.field{+k, +c}:
      free.expr(base, c, Cr.Cir.code.at(Con{Wa.Wasm.Instr.load{U32.shln(U32.from_nat(k), 2n)}, acc}), h, labels, ts, fs)
    case Cr.Cir.Expr.byte{+i}:
      free.expr(base, i, Con{Cr.Cir.i.get(0), Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}), Con{Wa.Wasm.Instr.load8_u{0}, acc}}}, h, labels, ts, fs)
    case Cr.Cir.Expr.size{}:
      {==}

def free.exprs(+base: U32, es: List<&2, Cr.Cir.Expr>, +acc: List<&2, Wa.Wasm.Instr>, +h: Nat,
  +labels: List<&2, Nat>, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>) ->
  {free.go(Cr.Cir.code.exprs(base, es, acc), h, labels, ts, fs, True{}) == free.go(acc, ad(List.length(&2, Cr.Cir.Expr, es), h), labels, ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      +X = Cr.Cir.code.exprs(base, rest, acc)
      Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.expr(base, e, X), h, labels, ts, fs, True{}),
        free.go(X, 1n+h, labels, ts, fs, True{}), free.go(acc, 1n+ad(List.length(&2, Cr.Cir.Expr, rest), h), labels, ts, fs, True{}),
        free.expr(base, e, X, h, labels, ts, fs),
        Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(X, 1n+h, labels, ts, fs, True{}),
          free.go(acc, ad(List.length(&2, Cr.Cir.Expr, rest), 1n+h), labels, ts, fs, True{}),
          free.go(acc, 1n+ad(List.length(&2, Cr.Cir.Expr, rest), h), labels, ts, fs, True{}),
          free.exprs(base, rest, acc, 1n+h, labels, ts, fs),
          Equal.cong(Nat, Maybe<&2, Wa.Wasm.Height>, v => free.go(acc, v, labels, ts, fs, True{}),
            ad(List.length(&2, Cr.Cir.Expr, rest), 1n+h), 1n+ad(List.length(&2, Cr.Cir.Expr, rest), h), ad.succ(List.length(&2, Cr.Cir.Expr, rest), h))))

def free.consts(xs: List<&2, U32>, +acc: List<&2, Wa.Wasm.Instr>, +h: Nat,
  +labels: List<&2, Nat>, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>) ->
  {free.go(Cr.Cir.code.consts(xs, acc), h, labels, ts, fs, True{}) == free.go(acc, ad(List.length(&2, U32, xs), h), labels, ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.consts(rest, acc), 1n+h, labels, ts, fs, True{}),
        free.go(acc, ad(List.length(&2, U32, rest), 1n+h), labels, ts, fs, True{}),
        free.go(acc, 1n+ad(List.length(&2, U32, rest), h), labels, ts, fs, True{}),
        free.consts(rest, acc, 1n+h, labels, ts, fs),
        Equal.cong(Nat, Maybe<&2, Wa.Wasm.Height>, v => free.go(acc, v, labels, ts, fs, True{}),
          ad(List.length(&2, U32, rest), 1n+h), 1n+ad(List.length(&2, U32, rest), h), ad.succ(List.length(&2, U32, rest), h)))

def free.pops(+base: U32, dsts: List<&2, Nat>, +acc: List<&2, Wa.Wasm.Instr>, +h: Nat,
  +labels: List<&2, Nat>, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>) ->
  {free.go(Cr.Cir.code.pops(base, dsts, acc), ad(List.length(&2, Nat, dsts), h), labels, ts, fs, True{}) == free.go(acc, h, labels, ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}:
  match dsts:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +A = {Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), acc} : List<&2, Wa.Wasm.Instr>}
      Equal.trans(Maybe<&2, Wa.Wasm.Height>,
        free.go(Cr.Cir.code.pops(base, rest, A), 1n+ad(List.length(&2, Nat, rest), h), labels, ts, fs, True{}),
        free.go(Cr.Cir.code.pops(base, rest, A), ad(List.length(&2, Nat, rest), 1n+h), labels, ts, fs, True{}),
        free.go(acc, h, labels, ts, fs, True{}),
        Equal.cong(Nat, Maybe<&2, Wa.Wasm.Height>, v => free.go(Cr.Cir.code.pops(base, rest, A), v, labels, ts, fs, True{}),
          1n+ad(List.length(&2, Nat, rest), h), ad(List.length(&2, Nat, rest), 1n+h),
          Equal.sym(Nat, ad(List.length(&2, Nat, rest), 1n+h), 1n+ad(List.length(&2, Nat, rest), h), ad.succ(List.length(&2, Nat, rest), h))),
        free.pops(base, rest, A, 1n+h, labels, ts, fs))

# Branches out of run and helper functions
# ----------------------------------------

# context invariant for OOM exits in run (in_func = False) and helpers (in_func = True)
def OomOK(in_func: Bool, can_oom: Bool, oom: List<&2, U32>, oq: Nat) -> Data:
  match in_func can_oom:
    case False{} True{}:
      Sigma<&2, &2, {oom == Nil{} : List<&2, U32>}, _ => {oq == 0n : Nat}>
    case False{} False{}:
      Empty
    case True{} False{}:
      Unit
    case True{} True{}:
      match oom:
        case Nil{}:
          Empty
        case Con{_, rest}:
          {1n+List.length(&2, U32, rest) == oq : Nat}

def br.valid(+l: U32, +h: Nat, +labels: List<&2, Nat>, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  e: {Wa.Wasm.valid.br(Wa.Wasm.valid.label(labels, l), h) == True{} : Bool}) ->
  {free.go([Wa.Wasm.Instr.br{l}], h, labels, ts, fs, True{}) == Some{Wa.Wasm.Height.any{}} : Maybe<&2, Wa.Wasm.Height>}:
  %Equal.sym(Bool, Wa.Wasm.valid.br(Wa.Wasm.valid.label(labels, l), h), True{}, e) :
    {Wa.Wasm.valid.if(Bool.and(_, List.is_empty(&2, Wa.Wasm.Instr, [])), u => Some{Wa.Wasm.Height.any{}}) ==
      Some{Wa.Wasm.Height.any{}} : Maybe<&2, Wa.Wasm.Height>}
  {==}

def exit.ok(+s: U32, +d: Nat, +fq: Nat, +rest: List<&2, Wa.Wasm.Instr>, +h: Nat,
  +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>) ->
  {free.go(Con{Cr.Cir.code.exit(s, d), rest}, h, lab.of(d, 0n, fq), ts, fs, True{}) == free.go(rest, h, lab.of(d, 0n, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}:
  %Equal.sym(Maybe<&2, Wa.Wasm.Height>, free.go([Wa.Wasm.Instr.br{U32.from_nat(1n+d)}], 0n, lab.of(1n+d, 0n, fq), ts, fs, True{}), Some{Wa.Wasm.Height.any{}},
    br.valid(U32.from_nat(1n+d), 0n, lab.of(1n+d, 0n, fq), ts, fs, lab.br.out(1n+d, 0n, fq))) :
    {Wa.Wasm.valid.if(Wa.Wasm.valid.is_results(_, 0n), u => free.go(rest, h, lab.of(d, 0n, fq), ts, fs, True{})) == free.go(rest, h, lab.of(d, 0n, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}
  {==}

def oom.consts.ok(+v0: U32, +xs: List<&2, U32>, +d: Nat, +oq: Nat, +fq: Nat, +rest: List<&2, Wa.Wasm.Instr>, +h: Nat,
  +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, eo: {1n+List.length(&2, U32, xs) == oq : Nat}) ->
  {free.go(Con{Cr.Cir.code.oom(Con{v0, xs}, d), rest}, h, lab.of(d, oq, fq), ts, fs, True{}) == free.go(rest, h, lab.of(d, oq, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}:
  +B = Cr.Cir.code.consts(Con{v0, xs}, [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}])
  +lb = lab.of(1n+d, oq, fq)
  +e0 = Equal.trans(Nat, ad(1n+List.length(&2, U32, xs), 0n), 1n+List.length(&2, U32, xs), oq, ad.zero(1n+List.length(&2, U32, xs)), eo)
  +eb = Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(B, 0n, lb, ts, fs, True{}),
    free.go([Wa.Wasm.Instr.br{U32.from_nat(1n+d)}], ad(1n+List.length(&2, U32, xs), 0n), lb, ts, fs, True{}),
    Some{Wa.Wasm.Height.any{}},
    free.consts(Con{v0, xs}, [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}], 0n, lb, ts, fs),
    Equal.trans(Maybe<&2, Wa.Wasm.Height>,
      free.go([Wa.Wasm.Instr.br{U32.from_nat(1n+d)}], ad(1n+List.length(&2, U32, xs), 0n), lb, ts, fs, True{}),
      free.go([Wa.Wasm.Instr.br{U32.from_nat(1n+d)}], oq, lb, ts, fs, True{}),
      Some{Wa.Wasm.Height.any{}},
      Equal.cong(Nat, Maybe<&2, Wa.Wasm.Height>, v => free.go([Wa.Wasm.Instr.br{U32.from_nat(1n+d)}], v, lb, ts, fs, True{}),
        ad(1n+List.length(&2, U32, xs), 0n), oq, e0),
      br.valid(U32.from_nat(1n+d), oq, lb, ts, fs, lab.br.out(1n+d, oq, fq))))
  %Equal.sym(Maybe<&2, Wa.Wasm.Height>, free.go(B, 0n, lb, ts, fs, True{}), Some{Wa.Wasm.Height.any{}}, eb) :
    {Wa.Wasm.valid.if(Wa.Wasm.valid.is_results(_, 0n), u => free.go(rest, h, lab.of(d, oq, fq), ts, fs, True{})) == free.go(rest, h, lab.of(d, oq, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}
  {==}

def oom.ok(in_func: Bool, +oom: List<&2, U32>, +d: Nat, +oq: Nat, +fq: Nat, +rest: List<&2, Wa.Wasm.Instr>, +h: Nat,
  +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, ho: OomOK(in_func, True{}, oom, oq)) ->
  {free.go(Con{Cr.Cir.code.oom(oom, d), rest}, h, lab.of(d, oq, fq), ts, fs, True{}) == free.go(rest, h, lab.of(d, oq, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}:
  match in_func:
    case False{}:
      (eo, eq) = ho
      %Equal.sym(List<&2, U32>, oom, Nil{}, eo) :
        {free.go(Con{Cr.Cir.code.oom(_, d), rest}, h, lab.of(d, oq, fq), ts, fs, True{}) == free.go(rest, h, lab.of(d, oq, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}
      %Equal.sym(Nat, oq, 0n, eq) :
        {free.go(Con{Cr.Cir.code.exit(1, d), rest}, h, lab.of(d, _, fq), ts, fs, True{}) == free.go(rest, h, lab.of(d, _, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}
      exit.ok(1, d, fq, rest, h, ts, fs)
    case True{}:
      match oom:
        case Nil{}:
          Empty.absurd({free.go(Con{Cr.Cir.code.oom(Nil{}, d), rest}, h, lab.of(d, oq, fq), ts, fs, True{}) == free.go(rest, h, lab.of(d, oq, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}, ho)
        case Con{+v0, +xs}:
          oom.consts.ok(v0, xs, d, oq, fq, rest, h, ts, fs, ho)

def check_oom.ok(in_func: Bool, +lr: U32, +oom: List<&2, U32>, +d: Nat, +oq: Nat, +fq: Nat,
  +acc: List<&2, Wa.Wasm.Instr>, +h: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  ho: OomOK(in_func, True{}, oom, oq)) ->
  {free.go(Cr.Cir.code.check_oom(lr, oom, d, acc), h, lab.of(d, oq, fq), ts, fs, True{}) == free.go(acc, h, lab.of(d, oq, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}:
  %Equal.sym(Maybe<&2, Wa.Wasm.Height>, free.go([Cr.Cir.code.oom(oom, 1n+d)], 0n, lab.of(1n+d, oq, fq), ts, fs, True{}),
    free.go([], 0n, lab.of(1n+d, oq, fq), ts, fs, True{}), oom.ok(in_func, oom, 1n+d, oq, fq, [], 0n, ts, fs, ho)) :
    {Wa.Wasm.valid.if(Wa.Wasm.valid.is_results(_, 0n), u => free.go(acc, h, lab.of(d, oq, fq), ts, fs, True{})) ==
      free.go(acc, h, lab.of(d, oq, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}
  {==}

def unless.ok(+cond: List<&2, Wa.Wasm.Instr>, +d: Nat, +fq: Nat, +acc: List<&2, Wa.Wasm.Instr>, +h: Nat,
  +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  ec: {free.go(List.append(&2, Wa.Wasm.Instr, cond, [Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.exit(1, 1n+d)]), 0n, lab.of(1n+d, 0n, fq), ts, fs, True{}) ==
    free.go([Cr.Cir.code.exit(1, 1n+d)], 0n, lab.of(1n+d, 0n, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}) ->
  {free.go(Cr.Cir.code.unless(cond, d, acc), h, lab.of(d, 0n, fq), ts, fs, True{}) == free.go(acc, h, lab.of(d, 0n, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}:
  +B = List.append(&2, Wa.Wasm.Instr, cond, [Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.exit(1, 1n+d)])
  +e = Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(B, 0n, lab.of(1n+d, 0n, fq), ts, fs, True{}),
    free.go([Cr.Cir.code.exit(1, 1n+d)], 0n, lab.of(1n+d, 0n, fq), ts, fs, True{}),
    free.go([], 0n, lab.of(1n+d, 0n, fq), ts, fs, True{}), ec, exit.ok(1, 1n+d, fq, [], 0n, ts, fs))
  %Equal.sym(Maybe<&2, Wa.Wasm.Height>, free.go(B, 0n, lab.of(1n+d, 0n, fq), ts, fs, True{}), free.go([], 0n, lab.of(1n+d, 0n, fq), ts, fs, True{}), e) :
    {Wa.Wasm.valid.if(Wa.Wasm.valid.is_results(_, 0n), u => free.go(acc, h, lab.of(d, 0n, fq), ts, fs, True{})) == free.go(acc, h, lab.of(d, 0n, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}
  {==}

def grow.cond() -> List<&2, Wa.Wasm.Instr>:
  [Cr.Cir.i.get(Cr.Cir.l.need()), Wa.Wasm.Instr.memory_size{}, Cr.Cir.i.op(Wa.Wasm.Op.sub{}),
    Wa.Wasm.Instr.memory_grow{}, Cr.Cir.i.const(4294967295), Cr.Cir.i.op(Wa.Wasm.Op.ne{})]

def grow.ok(+d: Nat, +fq: Nat, +acc: List<&2, Wa.Wasm.Instr>, +h: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>) ->
  {free.go(Cr.Cir.code.grow(d, acc), h, lab.of(d, 0n, fq), ts, fs, True{}) == free.go(acc, h, lab.of(d, 0n, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}:
  %Equal.sym(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.unless(grow.cond(), 1n+d, []), 0n, lab.of(1n+d, 0n, fq), ts, fs, True{}),
    free.go([], 0n, lab.of(1n+d, 0n, fq), ts, fs, True{}), unless.ok(grow.cond(), 1n+d, fq, [], 0n, ts, fs, {==})) :
    {Wa.Wasm.valid.if(Wa.Wasm.valid.is_results(_, 0n), u => free.go(acc, h, lab.of(d, 0n, fq), ts, fs, True{})) == free.go(acc, h, lab.of(d, 0n, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}
  {==}

def emit.cond() -> List<&2, Wa.Wasm.Instr>:
  [Cr.Cir.i.const(0), Wa.Wasm.Instr.load{12}, Cr.Cir.i.const(268435456), Cr.Cir.i.op(Wa.Wasm.Op.lt_u{}),
    Cr.Cir.i.get(Cr.Cir.l.addr()), Cr.Cir.i.get(Cr.Cir.l.outn()), Cr.Cir.i.op(Wa.Wasm.Op.ge_u{}), Cr.Cir.i.op(Wa.Wasm.Op.and{})]

def emit.store(acc: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  Con{Wa.Wasm.Instr.store8{0}, Con{Cr.Cir.i.get(Cr.Cir.l.outn()), Con{Cr.Cir.i.const(1), Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}),
    Con{Cr.Cir.i.set(Cr.Cir.l.outn()), acc}}}}}

def emit.tail(+base: U32, +v: Cr.Cir.Expr, acc: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  Con{Cr.Cir.i.get(Cr.Cir.l.addr()), Cr.Cir.code.expr(base, v, emit.store(acc))}

def emit.rest(+base: U32, +v: Cr.Cir.Expr, +d: Nat, acc: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  Con{Cr.Cir.i.get(Cr.Cir.l.addr()), Cr.Cir.code.need(Cr.Cir.code.grow(d, emit.tail(base, v, acc)))}

def emit.ok(+base: U32, +v: Cr.Cir.Expr, +d: Nat, +fq: Nat, +acc: List<&2, Wa.Wasm.Instr>, +h: Nat,
  +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>) ->
  {free.go(Cr.Cir.code.emit(base, v, d, acc), h, lab.of(d, 0n, fq), ts, fs, True{}) == free.go(acc, h, lab.of(d, 0n, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}:
  +R = emit.rest(base, v, d, acc)
  +K = emit.tail(base, v, acc)
  Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.emit(base, v, d, acc), h, lab.of(d, 0n, fq), ts, fs, True{}),
    free.go(R, h, lab.of(d, 0n, fq), ts, fs, True{}), free.go(acc, h, lab.of(d, 0n, fq), ts, fs, True{}),
    unless.ok(emit.cond(), d, fq, R, h, ts, fs, {==}),
    Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(R, h, lab.of(d, 0n, fq), ts, fs, True{}),
      free.go(K, h, lab.of(d, 0n, fq), ts, fs, True{}), free.go(acc, h, lab.of(d, 0n, fq), ts, fs, True{}),
      grow.ok(d, fq, K, h, ts, fs), free.expr(base, v, emit.store(acc), 1n+h, lab.of(d, 0n, fq), ts, fs)))

def result.ok(z: Bool, +l: U32, +labels: List<&2, Nat>, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  e: {Wa.Wasm.valid.br(Wa.Wasm.valid.label(labels, l), 0n) == True{} : Bool}) ->
  {free.go(List.append(&2, Wa.Wasm.Instr, Cr.Cir.code.result(z), [Wa.Wasm.Instr.br{l}]), 0n, labels, ts, fs, True{}) == Some{Wa.Wasm.Height.any{}} : Maybe<&2, Wa.Wasm.Height>}:
  match z:
    case True{}:
      br.valid(l, 0n, labels, ts, fs, e)
    case False{}:
      br.valid(l, 0n, labels, ts, fs, e)

def halt.ok(+s: U32, +d: Nat, +fq: Nat, +acc: List<&2, Wa.Wasm.Instr>, +h: Nat,
  +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>) ->
  {free.go(Con{Cr.Cir.code.halt(s, d), acc}, h, lab.of(d, 0n, fq), ts, fs, True{}) == free.go(acc, h, lab.of(d, 0n, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}:
  +A = List.append(&2, Wa.Wasm.Instr, Cr.Cir.code.result(U32.is_zero(s)), [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}])
  %Equal.sym(Maybe<&2, Wa.Wasm.Height>, free.go(A, 0n, lab.of(1n+d, 0n, fq), ts, fs, True{}), Some{Wa.Wasm.Height.any{}},
    result.ok(U32.is_zero(s), U32.from_nat(1n+d), lab.of(1n+d, 0n, fq), ts, fs, lab.br.out(1n+d, 0n, fq))) :
    {Wa.Wasm.valid.if(Wa.Wasm.valid.is_results(_, 0n), u => free.go(acc, h, lab.of(d, 0n, fq), ts, fs, True{})) == free.go(acc, h, lab.of(d, 0n, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}
  {==}

def call_oom.ok(in_func: Bool, +base: U32, oom_zero: Bool, dsts: List<&2, Nat>, +can_oom: Bool, +oom: List<&2, U32>,
  +d: Nat, +oq: Nat, +fq: Nat, +acc: List<&2, Wa.Wasm.Instr>, +h: Nat,
  +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  eo: {Bool.or(Bool.not(oom_zero), can_oom) == True{} : Bool}, ho: OomOK(in_func, can_oom, oom, oq)) ->
  {free.go(Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc), h, lab.of(d, oq, fq), ts, fs, True{}) ==
    free.go(acc, h, lab.of(d, oq, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}:
  match oom_zero dsts:
    case True{} Con{+r, _}:
      match can_oom:
        case False{}:
          L.ft({free.go(Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, acc), h, lab.of(d, oq, fq), ts, fs, True{}) ==
            free.go(acc, h, lab.of(d, oq, fq), ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}, eo)
        case True{}:
          check_oom.ok(in_func, Cr.Cir.l.of(base, r), oom, d, oq, fq, acc, h, ts, fs, ho)
    case False{} _:
      {==}
    case True{} Nil{}:
      {==}

def free.call_stmt(
  mf: Maybe<&2, Cr.Cir.Func>, +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>, +fn: U32,
  +args: List<&2, Cr.Cir.Expr>, +dsts: List<&2, Nat>, +oom_zero: Bool, +d: Nat, +oq: Nat, +fq: Nat,
  +acc: List<&2, Wa.Wasm.Instr>, +h: Nat, +prog0: Cr.Cir.Stmt, +regs0: Nat, +funcs: List<&2, Cr.Cir.Func>,
  +k: U32, +regs: Nat, +M: U32,
  +ok: {ok.call(in_func, can_oom, funcs, regs, fn, args, dsts, oom_zero) == True{} : Bool},
  +ho: OomOK(in_func, can_oom, oom, oq),
  +bn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M)),
  +emf: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == mf : Maybe<&2, Cr.Cir.Func>}) ->
  {free.go(Cr.Cir.code.exprs(base, args, Con{Wa.Wasm.Instr.call{U32.add(5, fn)},
    Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc))}),
    h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) ==
    free.go(acc, h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) : Maybe<&2, Wa.Wasm.Height>}:
  match mf:
    case None{}:
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog0, regs0, funcs, k)
      +lb = lab.of(d, oq, fq)
      +CO = Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc)
      +PP = Cr.Cir.code.pops(base, dsts, CO)
      +ok0 = {(%emf : {ok.call.of(_, in_func, can_oom, regs, args, dsts, oom_zero) == True{} : Bool} ok) : {False{} == True{} : Bool}}
      L.ft({free.go(Cr.Cir.code.exprs(base, args, Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, PP}), h, lb, ts, fs, True{}) ==
        free.go(acc, h, lb, ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}, ok0)
    case Some{Cr.Cir.Func{+p, +fregs, +fbody, +fret, +foom}}:
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog0, regs0, funcs, k)
      +lb = lab.of(d, oq, fq)
      +CO = Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc)
      +PP = Cr.Cir.code.pops(base, dsts, CO)
      +ok1 = {(%emf : {ok.call.of(_, in_func, can_oom, regs, args, dsts, oom_zero) == True{} : Bool} ok) :
        {Nat.is_eq(List.length(&2, Cr.Cir.Expr, args), p) &&
         (Nat.is_eq(List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, fret)) &&
         (ok.exprs(in_func, args, regs) && (ok.regs(dsts, regs) &&
         ((Bool.not(oom_zero) || can_oom) && (List.is_empty(&2, U32, foom) || oom_zero))))) == True{} : Bool}}
      +c1 = Nat.is_eq(List.length(&2, Cr.Cir.Expr, args), p)
      +c2 = Nat.is_eq(List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, fret))
      +c3 = ok.exprs(in_func, args, regs)
      +c4 = ok.regs(dsts, regs)
      +c5 = Bool.or(Bool.not(oom_zero), can_oom)
      +c6 = Bool.or(List.is_empty(&2, U32, foom), oom_zero)
      +r2 = I.and.r(c1, c2 && (c3 && (c4 && (c5 && c6))), ok1)
      +r3 = I.and.r(c2, c3 && (c4 && (c5 && c6)), r2)
      +r4 = I.and.r(c3, c4 && (c5 && c6), r3)
      +r5 = I.and.r(c4, c5 && c6, r4)
      +ep = nat.eq_of_is_eq(List.length(&2, Cr.Cir.Expr, args), p, I.and.l(c1, c2 && (c3 && (c4 && (c5 && c6))), ok1))
      +eq = nat.eq_of_is_eq(List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, fret), I.and.l(c2, c3 && (c4 && (c5 && c6)), r2))
      +eo = I.and.l(c5, c6, r5)
      +eft = func.type.fn(prog0, regs0, funcs, k, fn, M, p, fregs, fbody, fret, foom, emf, bn)
      +e_call = {(
        %Equal.sym(Maybe<&2, Wa.Wasm.Type>, Wa.Wasm.func.type(ts, fs, U32.add(5, fn)), Some{Wa.Wasm.Type{p, List.length(&2, Cr.Cir.Expr, fret)}}, eft) :
          {free.call(_, ad(p, h), g => free.go(PP, g, lb, ts, fs, True{})) == free.go(PP, ad(List.length(&2, Cr.Cir.Expr, fret), h), lb, ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}
        %Equal.sym(Bool, ge(p, ad(p, h)), True{}, ge.ad(p, h)) :
          {Wa.Wasm.valid.if(_, u => free.go(PP, ad(List.length(&2, Cr.Cir.Expr, fret), sb(p, ad(p, h))), lb, ts, fs, True{})) ==
            free.go(PP, ad(List.length(&2, Cr.Cir.Expr, fret), h), lb, ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}
        %Equal.sym(Nat, sb(p, ad(p, h)), h, sb.ad(p, h)) :
          {free.go(PP, ad(List.length(&2, Cr.Cir.Expr, fret), _), lb, ts, fs, True{}) ==
            free.go(PP, ad(List.length(&2, Cr.Cir.Expr, fret), h), lb, ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}
        {==}) : {free.go(Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, PP}, ad(p, h), lb, ts, fs, True{}) ==
          free.go(PP, ad(List.length(&2, Cr.Cir.Expr, fret), h), lb, ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}}
      Equal.trans(Maybe<&2, Wa.Wasm.Height>,
        free.go(Cr.Cir.code.exprs(base, args, Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, PP}), h, lb, ts, fs, True{}),
        free.go(Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, PP}, ad(List.length(&2, Cr.Cir.Expr, args), h), lb, ts, fs, True{}),
        free.go(acc, h, lb, ts, fs, True{}),
        free.exprs(base, args, Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, PP}, h, lb, ts, fs),
        Equal.trans(Maybe<&2, Wa.Wasm.Height>,
          free.go(Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, PP}, ad(List.length(&2, Cr.Cir.Expr, args), h), lb, ts, fs, True{}),
          free.go(Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, PP}, ad(p, h), lb, ts, fs, True{}),
          free.go(acc, h, lb, ts, fs, True{}),
          Equal.cong(Nat, Maybe<&2, Wa.Wasm.Height>, v => free.go(Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, PP}, ad(v, h), lb, ts, fs, True{}),
            List.length(&2, Cr.Cir.Expr, args), p, ep),
          Equal.trans(Maybe<&2, Wa.Wasm.Height>,
            free.go(Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, PP}, ad(p, h), lb, ts, fs, True{}),
            free.go(PP, ad(List.length(&2, Cr.Cir.Expr, fret), h), lb, ts, fs, True{}),
            free.go(acc, h, lb, ts, fs, True{}),
            e_call,
            Equal.trans(Maybe<&2, Wa.Wasm.Height>,
              free.go(PP, ad(List.length(&2, Cr.Cir.Expr, fret), h), lb, ts, fs, True{}),
              free.go(PP, ad(List.length(&2, Nat, dsts), h), lb, ts, fs, True{}),
              free.go(acc, h, lb, ts, fs, True{}),
              Equal.cong(Nat, Maybe<&2, Wa.Wasm.Height>, v => free.go(PP, ad(v, h), lb, ts, fs, True{}),
                List.length(&2, Cr.Cir.Expr, fret), List.length(&2, Nat, dsts), Equal.sym(Nat, List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, fret), eq)),
              Equal.trans(Maybe<&2, Wa.Wasm.Height>,
                free.go(PP, ad(List.length(&2, Nat, dsts), h), lb, ts, fs, True{}),
                free.go(CO, h, lb, ts, fs, True{}),
                free.go(acc, h, lb, ts, fs, True{}),
                free.pops(base, dsts, CO, h, lb, ts, fs),
                call_oom.ok(in_func, base, oom_zero, dsts, can_oom, oom, d, oq, fq, acc, h, ts, fs, eo, ho))))))

# Statements
# ----------

# the code of a statement at d levels inside the outer block leaves the stack as
# it found it
def free.stmt(
  s: Cr.Cir.Stmt, +in_func: Bool, +can_oom: Bool, +base: U32, +oom: List<&2, U32>,
  +d: Nat, +oq: Nat, +fq: Nat, +acc: List<&2, Wa.Wasm.Instr>, +h: Nat,
  +prog0: Cr.Cir.Stmt, +regs0: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +regs: Nat, +M: U32,
  +ok: {ok.stmt.go(in_func, can_oom, funcs, s, regs, d) == True{} : Bool},
  +ho: OomOK(in_func, can_oom, oom, oq),
  +bn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M))
) -> {free.go(Cr.Cir.code.stmt(base, oom, s, d, acc), h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) ==
  free.go(acc, h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) : Maybe<&2, Wa.Wasm.Height>}:
  match s:
    case Cr.Cir.Stmt.nop{}:
      {==}
    case Cr.Cir.Stmt.set{+r, +e}:
      free.expr(base, e, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), acc}, h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k))
    case Cr.Cir.Stmt.store{+k0, +c, +v}:
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog0, regs0, funcs, k)
      +lb = lab.of(d, oq, fq)
      +X = Cr.Cir.code.expr(base, v, Con{Wa.Wasm.Instr.store{U32.shln(U32.from_nat(k0), 2n)}, acc})
      Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.expr(base, c, Cr.Cir.code.at(X)), h, lb, ts, fs, True{}),
        free.go(Cr.Cir.code.at(X), 1n+h, lb, ts, fs, True{}), free.go(acc, h, lb, ts, fs, True{}),
        free.expr(base, c, Cr.Cir.code.at(X), h, lb, ts, fs),
        free.expr(base, v, Con{Wa.Wasm.Instr.store{U32.shln(U32.from_nat(k0), 2n)}, acc}, 1n+h, lb, ts, fs))
    case Cr.Cir.Stmt.alloc{+r}:
      match can_oom:
        case False{}:
          L.ft({free.go(Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.alloc{r}, d, acc), h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) ==
            free.go(acc, h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) : Maybe<&2, Wa.Wasm.Height>}, ok)
        case True{}:
          check_oom.ok(in_func, Cr.Cir.l.of(base, r), oom, d, oq, fq, acc, h, M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), ho)
    case Cr.Cir.Stmt.make{+r, +f0, +f1, +f2, +f3}:
      match can_oom:
        case False{}:
          L.ft({free.go(Cr.Cir.code.stmt(base, oom, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, d, acc), h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) ==
            free.go(acc, h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) : Maybe<&2, Wa.Wasm.Height>}, ok)
        case True{}:
          +ts = M.mod.with.ts(funcs)
          +fs = M.mod.with.fs(prog0, regs0, funcs, k)
          +lb = lab.of(d, oq, fq)
          +lr = Cr.Cir.l.of(base, r)
          +X4 = {Con{Wa.Wasm.Instr.call{3}, Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, acc)}} : List<&2, Wa.Wasm.Instr>}
          +X3 = Cr.Cir.code.expr(base, f3, X4)
          +X2 = Cr.Cir.code.expr(base, f2, X3)
          +X1 = Cr.Cir.code.expr(base, f1, X2)
          Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.expr(base, f0, X1), h, lb, ts, fs, True{}),
            free.go(X1, 1n+h, lb, ts, fs, True{}), free.go(acc, h, lb, ts, fs, True{}),
            free.expr(base, f0, X1, h, lb, ts, fs),
            Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(X1, 1n+h, lb, ts, fs, True{}),
              free.go(X2, 2n+h, lb, ts, fs, True{}), free.go(acc, h, lb, ts, fs, True{}),
              free.expr(base, f1, X2, 1n+h, lb, ts, fs),
              Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(X2, 2n+h, lb, ts, fs, True{}),
                free.go(X3, 3n+h, lb, ts, fs, True{}), free.go(acc, h, lb, ts, fs, True{}),
                free.expr(base, f2, X3, 2n+h, lb, ts, fs),
                Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(X3, 3n+h, lb, ts, fs, True{}),
                  free.go(X4, 4n+h, lb, ts, fs, True{}), free.go(acc, h, lb, ts, fs, True{}),
                  free.expr(base, f3, X4, 3n+h, lb, ts, fs),
                  check_oom.ok(in_func, lr, oom, d, oq, fq, acc, h, ts, fs, ho)))))
    case Cr.Cir.Stmt.release{+c}:
      free.expr(base, c, Con{Wa.Wasm.Instr.call{4}, acc}, h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k))
    case Cr.Cir.Stmt.emit{+v}:
      match in_func:
        case True{}:
          L.ft({free.go(Cr.Cir.code.emit(base, v, d, acc), h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) ==
            free.go(acc, h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) : Maybe<&2, Wa.Wasm.Height>}, ok)
        case False{}:
          match can_oom:
            case False{}:
              Empty.absurd({free.go(Cr.Cir.code.emit(base, v, d, acc), h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) ==
                free.go(acc, h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) : Maybe<&2, Wa.Wasm.Height>}, ho)
            case True{}:
              (_, eq) = ho
              %Equal.sym(Nat, oq, 0n, eq) :
                {free.go(Cr.Cir.code.emit(base, v, d, acc), h, lab.of(d, _, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) ==
                  free.go(acc, h, lab.of(d, _, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) : Maybe<&2, Wa.Wasm.Height>}
              emit.ok(base, v, d, fq, acc, h, M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k))
    case Cr.Cir.Stmt.seq{+a, +b}:
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog0, regs0, funcs, k)
      +lb = lab.of(d, oq, fq)
      +X = Cr.Cir.code.stmt(base, oom, b, d, acc)
      Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.stmt(base, oom, a, d, X), h, lb, ts, fs, True{}),
        free.go(X, h, lb, ts, fs, True{}), free.go(acc, h, lb, ts, fs, True{}),
        free.stmt(a, in_func, can_oom, base, oom, d, oq, fq, X, h, prog0, regs0, funcs, k, regs, M,
          I.and.l(ok.stmt.go(in_func, can_oom, funcs, a, regs, d), ok.stmt.go(in_func, can_oom, funcs, b, regs, d), ok), ho, bn),
        free.stmt(b, in_func, can_oom, base, oom, d, oq, fq, acc, h, prog0, regs0, funcs, k, regs, M,
          I.and.r(ok.stmt.go(in_func, can_oom, funcs, a, regs, d), ok.stmt.go(in_func, can_oom, funcs, b, regs, d), ok), ho, bn))
    case Cr.Cir.Stmt.if{+c, +t, +e}:
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog0, regs0, funcs, k)
      +lb = lab.of(d, oq, fq)
      +T = Cr.Cir.code.stmt(base, oom, t, 2n+d, [Wa.Wasm.Instr.br{1}])
      +X = {Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{0}, T}} : List<&2, Wa.Wasm.Instr>}
      +E = Cr.Cir.code.stmt(base, oom, e, 1n+d, [])
      +ct = I.and.r(ok.expr.in(in_func, c, regs), ok.stmt.go(in_func, can_oom, funcs, t, regs, 2n+d) && ok.stmt.go(in_func, can_oom, funcs, e, regs, 1n+d), ok)
      +okt = I.and.l(ok.stmt.go(in_func, can_oom, funcs, t, regs, 2n+d), ok.stmt.go(in_func, can_oom, funcs, e, regs, 1n+d), ct)
      +oke = I.and.r(ok.stmt.go(in_func, can_oom, funcs, t, regs, 2n+d), ok.stmt.go(in_func, can_oom, funcs, e, regs, 1n+d), ct)
      +e1 = Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.expr(base, c, X), 0n, lab.of(2n+d, oq, fq), ts, fs, True{}),
        free.go(T, 0n, lab.of(2n+d, oq, fq), ts, fs, True{}), free.go([Wa.Wasm.Instr.br{1}], 0n, lab.of(2n+d, oq, fq), ts, fs, True{}),
        free.expr(base, c, X, 0n, lab.of(2n+d, oq, fq), ts, fs),
        free.stmt(t, in_func, can_oom, base, oom, 2n+d, oq, fq, [Wa.Wasm.Instr.br{1}], 0n, prog0, regs0, funcs, k, regs, M, okt, ho, bn))
      %Equal.sym(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.expr(base, c, X), 0n, lab.of(2n+d, oq, fq), ts, fs, True{}),
        free.go([Wa.Wasm.Instr.br{1}], 0n, lab.of(2n+d, oq, fq), ts, fs, True{}), e1) :
        {Wa.Wasm.valid.if(Wa.Wasm.valid.is_results(Wa.Wasm.valid.if(Wa.Wasm.valid.is_results(_, 0n), u => free.go(E, 0n, lab.of(1n+d, oq, fq), ts, fs, True{})), 0n),
          u => free.go(acc, h, lb, ts, fs, True{})) == free.go(acc, h, lb, ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}
      %Equal.sym(Maybe<&2, Wa.Wasm.Height>, free.go(E, 0n, lab.of(1n+d, oq, fq), ts, fs, True{}),
        free.go([], 0n, lab.of(1n+d, oq, fq), ts, fs, True{}),
        free.stmt(e, in_func, can_oom, base, oom, 1n+d, oq, fq, [], 0n, prog0, regs0, funcs, k, regs, M, oke, ho, bn)) :
        {Wa.Wasm.valid.if(Wa.Wasm.valid.is_results(_, 0n), u => free.go(acc, h, lb, ts, fs, True{})) == free.go(acc, h, lb, ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}
      {==}
    case Cr.Cir.Stmt.br_table{+e, +n}:
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog0, regs0, funcs, k)
      +lb = lab.of(d, oq, fq)
      +hn = N.toLe(n, d, I.and.l(Nat.is_le(n, d), ok.expr.in(in_func, e, regs), ok))
      +lb1 = lab.of(1n+d, oq, fq)
      +BT = {[Wa.Wasm.Instr.br_table{Cr.Cir.code.iota(n, 0), U32.from_nat(n)}] : List<&2, Wa.Wasm.Instr>}
      +ebt = {(
        %Equal.sym(Maybe<&2, Nat>, Wa.Wasm.valid.label(lb1, U32.from_nat(n)), Some{0n}, lab.zero(n, d, oq, fq, hn)) :
          {Wa.Wasm.valid.if(Bool.and(Wa.Wasm.valid.br_table(Cr.Cir.code.iota(n, 0), lb1, _, 1n), True{}), u => Some{Wa.Wasm.Height.any{}}) == Some{Wa.Wasm.Height.any{}} : Maybe<&2, Wa.Wasm.Height>}
        %Equal.sym(Bool, Wa.Wasm.valid.labels_eq(Cr.Cir.code.iota(n, 0), lb1, 0n), True{}, iota.ok(n, 0n, d, oq, fq, hn)) :
          {Wa.Wasm.valid.if(Bool.and(_, True{}), u => Some{Wa.Wasm.Height.any{}}) == Some{Wa.Wasm.Height.any{}} : Maybe<&2, Wa.Wasm.Height>}
        {==}) : {free.go(BT, 1n, lb1, ts, fs, True{}) == Some{Wa.Wasm.Height.any{}} : Maybe<&2, Wa.Wasm.Height>}}
      +e1 = Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.expr(base, e, BT), 0n, lb1, ts, fs, True{}),
        free.go(BT, 1n, lb1, ts, fs, True{}), Some{Wa.Wasm.Height.any{}},
        free.expr(base, e, BT, 0n, lb1, ts, fs), ebt)
      %Equal.sym(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.expr(base, e, BT), 0n, lb1, ts, fs, True{}), Some{Wa.Wasm.Height.any{}}, e1) :
        {Wa.Wasm.valid.if(Wa.Wasm.valid.is_results(_, 0n), u => free.go(acc, h, lb, ts, fs, True{})) == free.go(acc, h, lb, ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}
      {==}
    case Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog0, regs0, funcs, k)
      +lb = lab.of(d, oq, fq)
      +hrem = N.toLe(rem, d, I.and.l(Nat.is_le(rem, d), ok.stmt.go(in_func, can_oom, funcs, inner, regs, 1n+d) && ok.stmt.go(in_func, can_oom, funcs, body, regs, 1n+d), ok))
      +r1 = I.and.r(Nat.is_le(rem, d), ok.stmt.go(in_func, can_oom, funcs, inner, regs, 1n+d) && ok.stmt.go(in_func, can_oom, funcs, body, regs, 1n+d), ok)
      +oki = I.and.l(ok.stmt.go(in_func, can_oom, funcs, inner, regs, 1n+d), ok.stmt.go(in_func, can_oom, funcs, body, regs, 1n+d), r1)
      +okb = I.and.r(ok.stmt.go(in_func, can_oom, funcs, inner, regs, 1n+d), ok.stmt.go(in_func, can_oom, funcs, body, regs, 1n+d), r1)
      +lb1 = lab.of(1n+d, oq, fq)
      +BR = {[Wa.Wasm.Instr.br{U32.from_nat(rem)}] : List<&2, Wa.Wasm.Instr>}
      +B = Cr.Cir.code.stmt(base, oom, body, 1n+d, BR)
      +ebr = br.valid(U32.from_nat(rem), 0n, lb1, ts, fs,
        Equal.cong(Maybe<&2, Nat>, Bool, m => Wa.Wasm.valid.br(m, 0n), Wa.Wasm.valid.label(lb1, U32.from_nat(rem)), Some{0n}, lab.zero(rem, d, oq, fq, hrem)))
      +e1 = Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.stmt(base, oom, inner, 1n+d, B), 0n, lb1, ts, fs, True{}),
        free.go(B, 0n, lb1, ts, fs, True{}), Some{Wa.Wasm.Height.any{}},
        free.stmt(inner, in_func, can_oom, base, oom, 1n+d, oq, fq, B, 0n, prog0, regs0, funcs, k, regs, M, oki, ho, bn),
        Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(B, 0n, lb1, ts, fs, True{}),
          free.go(BR, 0n, lb1, ts, fs, True{}), Some{Wa.Wasm.Height.any{}},
          free.stmt(body, in_func, can_oom, base, oom, 1n+d, oq, fq, BR, 0n, prog0, regs0, funcs, k, regs, M, okb, ho, bn), ebr))
      %Equal.sym(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.stmt(base, oom, inner, 1n+d, B), 0n, lb1, ts, fs, True{}), Some{Wa.Wasm.Height.any{}}, e1) :
        {Wa.Wasm.valid.if(Wa.Wasm.valid.is_results(_, 0n), u => free.go(acc, h, lb, ts, fs, True{})) == free.go(acc, h, lb, ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}
      {==}
    case Cr.Cir.Stmt.switch_end{+inner, +other}:
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog0, regs0, funcs, k)
      +lb = lab.of(d, oq, fq)
      +oki = I.and.l(ok.stmt.go(in_func, can_oom, funcs, inner, regs, 1n+d), ok.stmt.go(in_func, can_oom, funcs, other, regs, 1n+d), ok)
      +oko = I.and.r(ok.stmt.go(in_func, can_oom, funcs, inner, regs, 1n+d), ok.stmt.go(in_func, can_oom, funcs, other, regs, 1n+d), ok)
      +lb1 = lab.of(1n+d, oq, fq)
      +O = Cr.Cir.code.stmt(base, oom, other, 1n+d, [])
      +e1 = Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.stmt(base, oom, inner, 1n+d, O), 0n, lb1, ts, fs, True{}),
        free.go(O, 0n, lb1, ts, fs, True{}), free.go([], 0n, lb1, ts, fs, True{}),
        free.stmt(inner, in_func, can_oom, base, oom, 1n+d, oq, fq, O, 0n, prog0, regs0, funcs, k, regs, M, oki, ho, bn),
        free.stmt(other, in_func, can_oom, base, oom, 1n+d, oq, fq, [], 0n, prog0, regs0, funcs, k, regs, M, oko, ho, bn))
      %Equal.sym(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.stmt(base, oom, inner, 1n+d, O), 0n, lb1, ts, fs, True{}),
        free.go([], 0n, lb1, ts, fs, True{}), e1) :
        {Wa.Wasm.valid.if(Wa.Wasm.valid.is_results(_, 0n), u => free.go(acc, h, lb, ts, fs, True{})) == free.go(acc, h, lb, ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}
      {==}
    case Cr.Cir.Stmt.while{+c, +body}:
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog0, regs0, funcs, k)
      +lb = lab.of(d, oq, fq)
      +T = Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])
      +X = {Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, T}} : List<&2, Wa.Wasm.Instr>}
      +okb = I.and.r(ok.expr.in(in_func, c, regs), ok.stmt.go(in_func, can_oom, funcs, body, regs, 2n+d), ok)
      +e1 = Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.expr(base, c, X), 0n, lab.of(2n+d, oq, fq), ts, fs, True{}),
        free.go(T, 0n, lab.of(2n+d, oq, fq), ts, fs, True{}), free.go([Wa.Wasm.Instr.br{0}], 0n, lab.of(2n+d, oq, fq), ts, fs, True{}),
        free.expr(base, c, X, 0n, lab.of(2n+d, oq, fq), ts, fs),
        free.stmt(body, in_func, can_oom, base, oom, 2n+d, oq, fq, [Wa.Wasm.Instr.br{0}], 0n, prog0, regs0, funcs, k, regs, M, okb, ho, bn))
      %Equal.sym(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.expr(base, c, X), 0n, lab.of(2n+d, oq, fq), ts, fs, True{}),
        free.go([Wa.Wasm.Instr.br{0}], 0n, lab.of(2n+d, oq, fq), ts, fs, True{}), e1) :
        {Wa.Wasm.valid.if(Wa.Wasm.valid.is_results(Wa.Wasm.valid.if(Wa.Wasm.valid.is_results(_, 0n), u => free.go([], 0n, lab.of(1n+d, oq, fq), ts, fs, True{})), 0n),
          u => free.go(acc, h, lb, ts, fs, True{})) == free.go(acc, h, lb, ts, fs, True{}) : Maybe<&2, Wa.Wasm.Height>}
      {==}
    case Cr.Cir.Stmt.call{+fn, +args, +dsts, +oom_zero}:
      free.call_stmt(List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)), in_func, can_oom, base, oom, fn, args, dsts, oom_zero, d, oq, fq, acc, h,
        prog0, regs0, funcs, k, regs, M, ok, ho, bn, {==})
    case Cr.Cir.Stmt.halt{+s0}:
      match in_func:
        case True{}:
          L.ft({free.go(Con{Cr.Cir.code.halt(s0, d), acc}, h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) ==
            free.go(acc, h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) : Maybe<&2, Wa.Wasm.Height>}, ok)
        case False{}:
          match can_oom:
            case False{}:
              Empty.absurd({free.go(Con{Cr.Cir.code.halt(s0, d), acc}, h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) ==
                free.go(acc, h, lab.of(d, oq, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) : Maybe<&2, Wa.Wasm.Height>}, ho)
            case True{}:
              (_, eq) = ho
              %Equal.sym(Nat, oq, 0n, eq) :
                {free.go(Con{Cr.Cir.code.halt(s0, d), acc}, h, lab.of(d, _, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) ==
                  free.go(acc, h, lab.of(d, _, fq), M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{}) : Maybe<&2, Wa.Wasm.Height>}
              halt.ok(s0, d, fq, acc, h, M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k))

# Local indices
# -------------

def base.u32(in_func: Bool) -> U32:
  match in_func:
    case True{}:
      0
    case False{}:
      8

def locs.n(in_func: Bool, regs: Nat) -> Nat:
  match in_func:
    case True{}:
      regs
    case False{}:
      8n+regs

# a register below regs is a local below 8 + regs (in run) or regs (in helper)
def reg.chk(+r: Nat, +regs: Nat, +M: U32, +ok: {Nat.is_lt(r, regs) == True{} : Bool}, b: N.Le(8n+regs, U32.to_nat(M))) ->
  {chk(Cr.Cir.l.reg(r), 8n+regs) == True{} : Bool}:
  +le = N.le_trans(8n+r, 8n+regs, U32.to_nat(M), N.weaken(r, regs, M.lt_le(r, regs, ok)), b)
  +e2 = M.tofrom(8n+r, M, le)
  %Equal.sym(U32, Cr.Cir.l.reg(r), U32.from_nat(8n+r), add8(r)) : {Nat.is_lt(U32.to_nat(_), 8n+regs) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(8n+r)), 8n+r, e2) : {Nat.is_lt(_, 8n+regs) == True{} : Bool}
  ok

def reg.chk.in(in_func: Bool, +r: Nat, +regs: Nat, +M: U32, +ok: {Nat.is_lt(r, regs) == True{} : Bool}, b: N.Le(locs.n(in_func, regs), U32.to_nat(M))) ->
  {chk(Cr.Cir.l.of(base.u32(in_func), r), locs.n(in_func, regs)) == True{} : Bool}:
  match in_func:
    case False{}:
      reg.chk(r, regs, M, ok, b)
    case True{}:
      +le = N.le_trans(r, regs, U32.to_nat(M), N.weaken(r, regs, M.lt_le(r, regs, ok)), b)
      +e2 = M.tofrom(r, M, le)
      %Equal.sym(U32, Cr.Cir.l.of(0, r), U32.from_nat(r), add0(r)) : {Nat.is_lt(U32.to_nat(_), regs) == True{} : Bool}
      %Equal.sym(Nat, U32.to_nat(U32.from_nat(r)), r, e2) : {Nat.is_lt(_, regs) == True{} : Bool}
      ok

# True && x = x
def and.true(-c: Bool, -x: Bool, e: {c == True{} : Bool}) -> {Bool.and(c, x) == x : Bool}:
  %Equal.sym(Bool, c, True{}, e) : {Bool.and(_, x) == x : Bool}
  {==}

def locs.expr(e: Cr.Cir.Expr, +in_func: Bool, +acc: List<&2, Wa.Wasm.Instr>, +regs: Nat, +M: U32,
  +ok: {ok.expr.in(in_func, e, regs) == True{} : Bool}, +b: N.Le(locs.n(in_func, regs), U32.to_nat(M))) ->
  {locs(Cr.Cir.code.expr(base.u32(in_func), e, acc), locs.n(in_func, regs)) == locs(acc, locs.n(in_func, regs)) : Bool}:
  match e:
    case Cr.Cir.Expr.const{_}:
      {==}
    case Cr.Cir.Expr.get{+r}:
      and.true(chk(Cr.Cir.l.of(base.u32(in_func), r), locs.n(in_func, regs)), locs(acc, locs.n(in_func, regs)), reg.chk.in(in_func, r, regs, M, ok, b))
    case Cr.Cir.Expr.op{+o, +a, +c}:
      +n = locs.n(in_func, regs)
      +base = base.u32(in_func)
      +X = Cr.Cir.code.expr(base, c, Con{Cr.Cir.i.op(Cr.Cir.op.wasm(o)), acc})
      Equal.trans(Bool, locs(Cr.Cir.code.expr(base, a, X), n), locs(X, n), locs(acc, n),
        locs.expr(a, in_func, X, regs, M, I.and.l(ok.expr.in(in_func, a, regs), ok.expr.in(in_func, c, regs), ok), b),
        locs.expr(c, in_func, Con{Cr.Cir.i.op(Cr.Cir.op.wasm(o)), acc}, regs, M, I.and.r(ok.expr.in(in_func, a, regs), ok.expr.in(in_func, c, regs), ok), b))
    case Cr.Cir.Expr.eqz{+a}:
      locs.expr(a, in_func, Con{Wa.Wasm.Instr.eqz{}, acc}, regs, M, ok, b)
    case Cr.Cir.Expr.field{+k, +c}:
      locs.expr(c, in_func, Cr.Cir.code.at(Con{Wa.Wasm.Instr.load{U32.shln(U32.from_nat(k), 2n)}, acc}), regs, M,
        I.and.r(Nat.is_le(k, 3n), ok.expr.in(in_func, c, regs), ok), b)
    case Cr.Cir.Expr.byte{+i}:
      match in_func:
        case True{}:
          L.ft({locs(Cr.Cir.code.expr(0, Cr.Cir.Expr.byte{i}, acc), regs) == locs(acc, regs) : Bool}, ok)
        case False{}:
          locs.expr(i, False{}, Con{Cr.Cir.i.get(0), Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}), Con{Wa.Wasm.Instr.load8_u{0}, acc}}}, regs, M, ok, b)
    case Cr.Cir.Expr.size{}:
      match in_func:
        case True{}:
          L.ft({locs(Cr.Cir.code.expr(0, Cr.Cir.Expr.size{}, acc), regs) == locs(acc, regs) : Bool}, ok)
        case False{}:
          {==}

def locs.exprs(es: List<&2, Cr.Cir.Expr>, +in_func: Bool, +acc: List<&2, Wa.Wasm.Instr>, +regs: Nat, +M: U32,
  +ok: {ok.exprs(in_func, es, regs) == True{} : Bool}, +b: N.Le(locs.n(in_func, regs), U32.to_nat(M))) ->
  {locs(Cr.Cir.code.exprs(base.u32(in_func), es, acc), locs.n(in_func, regs)) == locs(acc, locs.n(in_func, regs)) : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      +X = Cr.Cir.code.exprs(base.u32(in_func), rest, acc)
      Equal.trans(Bool, locs(Cr.Cir.code.expr(base.u32(in_func), e, X), locs.n(in_func, regs)),
        locs(X, locs.n(in_func, regs)), locs(acc, locs.n(in_func, regs)),
        locs.expr(e, in_func, X, regs, M, I.and.l(ok.expr.in(in_func, e, regs), ok.exprs(in_func, rest, regs), ok), b),
        locs.exprs(rest, in_func, acc, regs, M, I.and.r(ok.expr.in(in_func, e, regs), ok.exprs(in_func, rest, regs), ok), b))

def locs.consts(xs: List<&2, U32>, +acc: List<&2, Wa.Wasm.Instr>, +n: Nat) ->
  {locs(Cr.Cir.code.consts(xs, acc), n) == locs(acc, n) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      locs.consts(rest, acc, n)

def locs.pops(+in_func: Bool, dsts: List<&2, Nat>, +acc: List<&2, Wa.Wasm.Instr>, +regs: Nat, +M: U32,
  +ok: {ok.regs(dsts, regs) == True{} : Bool}, +b: N.Le(locs.n(in_func, regs), U32.to_nat(M))) ->
  {locs(Cr.Cir.code.pops(base.u32(in_func), dsts, acc), locs.n(in_func, regs)) == locs(acc, locs.n(in_func, regs)) : Bool}:
  match dsts:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +A = {Con{Cr.Cir.i.set(Cr.Cir.l.of(base.u32(in_func), r)), acc} : List<&2, Wa.Wasm.Instr>}
      Equal.trans(Bool, locs(Cr.Cir.code.pops(base.u32(in_func), rest, A), locs.n(in_func, regs)),
        locs(A, locs.n(in_func, regs)), locs(acc, locs.n(in_func, regs)),
        locs.pops(in_func, rest, A, regs, M, I.and.r(Nat.is_lt(r, regs), ok.regs(rest, regs), ok), b),
        and.true(chk(Cr.Cir.l.of(base.u32(in_func), r), locs.n(in_func, regs)), locs(acc, locs.n(in_func, regs)),
          reg.chk.in(in_func, r, regs, M, I.and.l(Nat.is_lt(r, regs), ok.regs(rest, regs), ok), b)))

def locs.result(z: Bool, +l: U32, +regs: Nat) ->
  {locs(List.append(&2, Wa.Wasm.Instr, Cr.Cir.code.result(z), [Wa.Wasm.Instr.br{l}]), 8n+regs) == True{} : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def locs.oom(in_func: Bool, +oom: List<&2, U32>, +d: Nat, +oq: Nat, +regs: Nat, ho: OomOK(in_func, True{}, oom, oq)) ->
  {locs([Cr.Cir.code.oom(oom, d)], locs.n(in_func, regs)) == True{} : Bool}:
  match in_func:
    case False{}:
      (eo, _) = ho
      %Equal.sym(List<&2, U32>, oom, Nil{}, eo) : {locs([Cr.Cir.code.oom(_, d)], 8n+regs) == True{} : Bool}
      {==}
    case True{}:
      match oom:
        case Nil{}:
          Empty.absurd({locs([Cr.Cir.code.oom(Nil{}, d)], regs) == True{} : Bool}, ho)
        case Con{+v0, +xs}:
          %Equal.sym(Bool, locs(Cr.Cir.code.consts(xs, [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}]), regs), True{},
            locs.consts(xs, [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}], regs)) : {Bool.and(_, True{}) == True{} : Bool}
          {==}

def locs.check_oom(+in_func: Bool, +lr: U32, +oom: List<&2, U32>, +d: Nat, +oq: Nat, +acc: List<&2, Wa.Wasm.Instr>,
  +regs: Nat, hl: {chk(lr, locs.n(in_func, regs)) == True{} : Bool}, ho: OomOK(in_func, True{}, oom, oq)) ->
  {locs(Cr.Cir.code.check_oom(lr, oom, d, acc), locs.n(in_func, regs)) == locs(acc, locs.n(in_func, regs)) : Bool}:
  +n = locs.n(in_func, regs)
  %Equal.sym(Bool, chk(lr, n), True{}, hl) :
    {Bool.and(Bool.and(_, locs([Cr.Cir.code.oom(oom, 1n+d)], n)), locs(acc, n)) == locs(acc, n) : Bool}
  %Equal.sym(Bool, locs([Cr.Cir.code.oom(oom, 1n+d)], n), True{}, locs.oom(in_func, oom, 1n+d, oq, regs, ho)) :
    {Bool.and(_, locs(acc, n)) == locs(acc, n) : Bool}
  {==}

def locs.call_oom(+in_func: Bool, oom_zero: Bool, dsts: List<&2, Nat>, +can_oom: Bool, +oom: List<&2, U32>,
  +d: Nat, +oq: Nat, +acc: List<&2, Wa.Wasm.Instr>, +regs: Nat, +M: U32,
  +okd: {ok.regs(dsts, regs) == True{} : Bool},
  +eo: {Bool.or(Bool.not(oom_zero), can_oom) == True{} : Bool},
  +ho: OomOK(in_func, can_oom, oom, oq),
  +b: N.Le(locs.n(in_func, regs), U32.to_nat(M))) ->
  {locs(Cr.Cir.code.call_oom(base.u32(in_func), oom_zero, dsts, oom, d, acc), locs.n(in_func, regs)) == locs(acc, locs.n(in_func, regs)) : Bool}:
  match oom_zero dsts:
    case True{} Con{+r, +rest}:
      match can_oom:
        case False{}:
          L.ft({locs(Cr.Cir.code.check_oom(Cr.Cir.l.of(base.u32(in_func), r), oom, d, acc), locs.n(in_func, regs)) == locs(acc, locs.n(in_func, regs)) : Bool}, eo)
        case True{}:
          locs.check_oom(in_func, Cr.Cir.l.of(base.u32(in_func), r), oom, d, oq, acc, regs,
            reg.chk.in(in_func, r, regs, M, I.and.l(Nat.is_lt(r, regs), ok.regs(rest, regs), okd), b), ho)
    case False{} _:
      {==}
    case True{} Nil{}:
      {==}

def locs.call_stmt(
  mf: Maybe<&2, Cr.Cir.Func>, +in_func: Bool, +can_oom: Bool, +oom: List<&2, U32>, +fn: U32, +args: List<&2, Cr.Cir.Expr>,
  +dsts: List<&2, Nat>, +oom_zero: Bool, +d: Nat, +oq: Nat, +acc: List<&2, Wa.Wasm.Instr>,
  +funcs: List<&2, Cr.Cir.Func>, +regs: Nat, +M: U32,
  +ok: {ok.call(in_func, can_oom, funcs, regs, fn, args, dsts, oom_zero) == True{} : Bool},
  +ho: OomOK(in_func, can_oom, oom, oq),
  +b: N.Le(locs.n(in_func, regs), U32.to_nat(M)),
  +emf: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == mf : Maybe<&2, Cr.Cir.Func>}) ->
  {locs(Cr.Cir.code.exprs(base.u32(in_func), args, Con{Wa.Wasm.Instr.call{U32.add(5, fn)},
    Cr.Cir.code.pops(base.u32(in_func), dsts, Cr.Cir.code.call_oom(base.u32(in_func), oom_zero, dsts, oom, d, acc))}),
    locs.n(in_func, regs)) == locs(acc, locs.n(in_func, regs)) : Bool}:
  match mf:
    case None{}:
      +base = base.u32(in_func)
      +n = locs.n(in_func, regs)
      +CO = Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc)
      +PP = Cr.Cir.code.pops(base, dsts, CO)
      +ok0 = {(%emf : {ok.call.of(_, in_func, can_oom, regs, args, dsts, oom_zero) == True{} : Bool} ok) : {False{} == True{} : Bool}}
      L.ft({locs(Cr.Cir.code.exprs(base, args, Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, PP}), n) == locs(acc, n) : Bool}, ok0)
    case Some{Cr.Cir.Func{+p, +fregs, +fbody, +fret, +foom}}:
      +base = base.u32(in_func)
      +n = locs.n(in_func, regs)
      +CO = Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc)
      +PP = Cr.Cir.code.pops(base, dsts, CO)
      +ok1 = {(%emf : {ok.call.of(_, in_func, can_oom, regs, args, dsts, oom_zero) == True{} : Bool} ok) :
        {Nat.is_eq(List.length(&2, Cr.Cir.Expr, args), p) &&
         (Nat.is_eq(List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, fret)) &&
         (ok.exprs(in_func, args, regs) && (ok.regs(dsts, regs) &&
         ((Bool.not(oom_zero) || can_oom) && (List.is_empty(&2, U32, foom) || oom_zero))))) == True{} : Bool}}
      +c1 = Nat.is_eq(List.length(&2, Cr.Cir.Expr, args), p)
      +c2 = Nat.is_eq(List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, fret))
      +c3 = ok.exprs(in_func, args, regs)
      +c4 = ok.regs(dsts, regs)
      +c5 = Bool.or(Bool.not(oom_zero), can_oom)
      +c6 = Bool.or(List.is_empty(&2, U32, foom), oom_zero)
      +r2 = I.and.r(c1, c2 && (c3 && (c4 && (c5 && c6))), ok1)
      +r3 = I.and.r(c2, c3 && (c4 && (c5 && c6)), r2)
      +r4 = I.and.r(c3, c4 && (c5 && c6), r3)
      +r5 = I.and.r(c4, c5 && c6, r4)
      +oka = I.and.l(c3, c4 && (c5 && c6), r3)
      +okd = I.and.l(c4, c5 && c6, r4)
      +eo = I.and.l(c5, c6, r5)
      Equal.trans(Bool, locs(Cr.Cir.code.exprs(base, args, Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, PP}), n),
        locs(PP, n), locs(acc, n),
        locs.exprs(args, in_func, Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, PP}, regs, M, oka, b),
        Equal.trans(Bool, locs(PP, n), locs(CO, n), locs(acc, n),
          locs.pops(in_func, dsts, CO, regs, M, okd, b),
          locs.call_oom(in_func, oom_zero, dsts, can_oom, oom, d, oq, acc, regs, M, okd, eo, ho, b)))

# the code of a statement uses locals below 8 + regs (in run) or regs (in helper)
def locs.stmt(
  s: Cr.Cir.Stmt, +in_func: Bool, +can_oom: Bool, +oom: List<&2, U32>, +d: Nat, +oq: Nat,
  +acc: List<&2, Wa.Wasm.Instr>, +funcs: List<&2, Cr.Cir.Func>, +regs: Nat, +M: U32,
  +ok: {ok.stmt.go(in_func, can_oom, funcs, s, regs, d) == True{} : Bool},
  +ho: OomOK(in_func, can_oom, oom, oq),
  +b: N.Le(locs.n(in_func, regs), U32.to_nat(M))
) -> {locs(Cr.Cir.code.stmt(base.u32(in_func), oom, s, d, acc), locs.n(in_func, regs)) == locs(acc, locs.n(in_func, regs)) : Bool}:
  match s:
    case Cr.Cir.Stmt.nop{}:
      {==}
    case Cr.Cir.Stmt.set{+r, +e}:
      +base = base.u32(in_func)
      +n = locs.n(in_func, regs)
      Equal.trans(Bool, locs(Cr.Cir.code.expr(base, e, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), acc}), n),
        locs(Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), acc}, n), locs(acc, n),
        locs.expr(e, in_func, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), acc}, regs, M, I.and.r(Nat.is_lt(r, regs), ok.expr.in(in_func, e, regs), ok), b),
        and.true(chk(Cr.Cir.l.of(base, r), n), locs(acc, n), reg.chk.in(in_func, r, regs, M, I.and.l(Nat.is_lt(r, regs), ok.expr.in(in_func, e, regs), ok), b)))
    case Cr.Cir.Stmt.store{+k, +c, +v}:
      +base = base.u32(in_func)
      +n = locs.n(in_func, regs)
      +X = Cr.Cir.code.expr(base, v, Con{Wa.Wasm.Instr.store{U32.shln(U32.from_nat(k), 2n)}, acc})
      +r1 = I.and.r(Nat.is_le(k, 3n), ok.expr.in(in_func, c, regs) && ok.expr.in(in_func, v, regs), ok)
      Equal.trans(Bool, locs(Cr.Cir.code.expr(base, c, Cr.Cir.code.at(X)), n), locs(Cr.Cir.code.at(X), n), locs(acc, n),
        locs.expr(c, in_func, Cr.Cir.code.at(X), regs, M, I.and.l(ok.expr.in(in_func, c, regs), ok.expr.in(in_func, v, regs), r1), b),
        locs.expr(v, in_func, Con{Wa.Wasm.Instr.store{U32.shln(U32.from_nat(k), 2n)}, acc}, regs, M,
          I.and.r(ok.expr.in(in_func, c, regs), ok.expr.in(in_func, v, regs), r1), b))
    case Cr.Cir.Stmt.alloc{+r}:
      match can_oom:
        case False{}:
          L.ft({locs(Cr.Cir.code.stmt(base.u32(in_func), oom, Cr.Cir.Stmt.alloc{r}, d, acc), locs.n(in_func, regs)) == locs(acc, locs.n(in_func, regs)) : Bool}, ok)
        case True{}:
          +base = base.u32(in_func)
          +n = locs.n(in_func, regs)
          +lr = Cr.Cir.l.of(base, r)
          +hl = reg.chk.in(in_func, r, regs, M, ok, b)
          Equal.trans(Bool, locs(Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, acc)}, n),
            locs(Cr.Cir.code.check_oom(lr, oom, d, acc), n), locs(acc, n),
            and.true(chk(lr, n), locs(Cr.Cir.code.check_oom(lr, oom, d, acc), n), hl),
            locs.check_oom(in_func, lr, oom, d, oq, acc, regs, hl, ho))
    case Cr.Cir.Stmt.make{+r, +f0, +f1, +f2, +f3}:
      match can_oom:
        case False{}:
          L.ft({locs(Cr.Cir.code.stmt(base.u32(in_func), oom, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, d, acc), locs.n(in_func, regs)) == locs(acc, locs.n(in_func, regs)) : Bool}, ok)
        case True{}:
          +base = base.u32(in_func)
          +n = locs.n(in_func, regs)
          +lr = Cr.Cir.l.of(base, r)
          +e0 = ok.expr.in(in_func, f0, regs)
          +e1 = ok.expr.in(in_func, f1, regs)
          +e2 = ok.expr.in(in_func, f2, regs)
          +e3 = ok.expr.in(in_func, f3, regs)
          +r0 = I.and.r(Nat.is_lt(r, regs), e0 && (e1 && (e2 && e3)), ok)
          +r1 = I.and.r(e0, e1 && (e2 && e3), r0)
          +r2 = I.and.r(e1, e2 && e3, r1)
          +hl = reg.chk.in(in_func, r, regs, M, I.and.l(Nat.is_lt(r, regs), e0 && (e1 && (e2 && e3)), ok), b)
          +X4 = {Con{Wa.Wasm.Instr.call{3}, Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, acc)}} : List<&2, Wa.Wasm.Instr>}
          +X3 = Cr.Cir.code.expr(base, f3, X4)
          +X2 = Cr.Cir.code.expr(base, f2, X3)
          +X1 = Cr.Cir.code.expr(base, f1, X2)
          Equal.trans(Bool, locs(Cr.Cir.code.expr(base, f0, X1), n), locs(X1, n), locs(acc, n),
            locs.expr(f0, in_func, X1, regs, M, I.and.l(e0, e1 && (e2 && e3), r0), b),
            Equal.trans(Bool, locs(X1, n), locs(X2, n), locs(acc, n),
              locs.expr(f1, in_func, X2, regs, M, I.and.l(e1, e2 && e3, r1), b),
              Equal.trans(Bool, locs(X2, n), locs(X3, n), locs(acc, n),
                locs.expr(f2, in_func, X3, regs, M, I.and.l(e2, e3, r2), b),
                Equal.trans(Bool, locs(X3, n), locs(X4, n), locs(acc, n),
                  locs.expr(f3, in_func, X4, regs, M, I.and.r(e2, e3, r2), b),
                  Equal.trans(Bool, locs(Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, acc)}, n),
                    locs(Cr.Cir.code.check_oom(lr, oom, d, acc), n), locs(acc, n),
                    and.true(chk(lr, n), locs(Cr.Cir.code.check_oom(lr, oom, d, acc), n), hl),
                    locs.check_oom(in_func, lr, oom, d, oq, acc, regs, hl, ho))))))
    case Cr.Cir.Stmt.release{+c}:
      locs.expr(c, in_func, Con{Wa.Wasm.Instr.call{4}, acc}, regs, M, ok, b)
    case Cr.Cir.Stmt.emit{+v}:
      match in_func:
        case True{}:
          L.ft({locs(Cr.Cir.code.emit(0, v, d, acc), regs) == locs(acc, regs) : Bool}, ok)
        case False{}:
          locs.expr(v, False{}, emit.store(acc), regs, M, ok, b)
    case Cr.Cir.Stmt.seq{+a, +c}:
      +base = base.u32(in_func)
      +n = locs.n(in_func, regs)
      +X = Cr.Cir.code.stmt(base, oom, c, d, acc)
      Equal.trans(Bool, locs(Cr.Cir.code.stmt(base, oom, a, d, X), n), locs(X, n), locs(acc, n),
        locs.stmt(a, in_func, can_oom, oom, d, oq, X, funcs, regs, M,
          I.and.l(ok.stmt.go(in_func, can_oom, funcs, a, regs, d), ok.stmt.go(in_func, can_oom, funcs, c, regs, d), ok), ho, b),
        locs.stmt(c, in_func, can_oom, oom, d, oq, acc, funcs, regs, M,
          I.and.r(ok.stmt.go(in_func, can_oom, funcs, a, regs, d), ok.stmt.go(in_func, can_oom, funcs, c, regs, d), ok), ho, b))
    case Cr.Cir.Stmt.if{+c, +t, +e}:
      +base = base.u32(in_func)
      +n = locs.n(in_func, regs)
      +T = Cr.Cir.code.stmt(base, oom, t, 2n+d, [Wa.Wasm.Instr.br{1}])
      +X = {Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{0}, T}} : List<&2, Wa.Wasm.Instr>}
      +E = Cr.Cir.code.stmt(base, oom, e, 1n+d, [])
      +ct = I.and.r(ok.expr.in(in_func, c, regs), ok.stmt.go(in_func, can_oom, funcs, t, regs, 2n+d) && ok.stmt.go(in_func, can_oom, funcs, e, regs, 1n+d), ok)
      +e1 = Equal.trans(Bool, locs(Cr.Cir.code.expr(base, c, X), n), locs(T, n), True{},
        locs.expr(c, in_func, X, regs, M, I.and.l(ok.expr.in(in_func, c, regs), ok.stmt.go(in_func, can_oom, funcs, t, regs, 2n+d) && ok.stmt.go(in_func, can_oom, funcs, e, regs, 1n+d), ok), b),
        locs.stmt(t, in_func, can_oom, oom, 2n+d, oq, [Wa.Wasm.Instr.br{1}], funcs, regs, M,
          I.and.l(ok.stmt.go(in_func, can_oom, funcs, t, regs, 2n+d), ok.stmt.go(in_func, can_oom, funcs, e, regs, 1n+d), ct), ho, b))
      %Equal.sym(Bool, locs(Cr.Cir.code.expr(base, c, X), n), True{}, e1) : {Bool.and(Bool.and(_, locs(E, n)), locs(acc, n)) == locs(acc, n) : Bool}
      %Equal.sym(Bool, locs(E, n), True{},
        locs.stmt(e, in_func, can_oom, oom, 1n+d, oq, [], funcs, regs, M,
          I.and.r(ok.stmt.go(in_func, can_oom, funcs, t, regs, 2n+d), ok.stmt.go(in_func, can_oom, funcs, e, regs, 1n+d), ct), ho, b)) :
        {Bool.and(Bool.and(True{}, _), locs(acc, n)) == locs(acc, n) : Bool}
      {==}
    case Cr.Cir.Stmt.br_table{+e, +k}:
      +base = base.u32(in_func)
      +n = locs.n(in_func, regs)
      +BT = {[Wa.Wasm.Instr.br_table{Cr.Cir.code.iota(k, 0), U32.from_nat(k)}] : List<&2, Wa.Wasm.Instr>}
      %Equal.sym(Bool, locs(Cr.Cir.code.expr(base, e, BT), n), True{},
        locs.expr(e, in_func, BT, regs, M, I.and.r(Nat.is_le(k, d), ok.expr.in(in_func, e, regs), ok), b)) :
        {Bool.and(_, locs(acc, n)) == locs(acc, n) : Bool}
      {==}
    case Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      +base = base.u32(in_func)
      +n = locs.n(in_func, regs)
      +r1 = I.and.r(Nat.is_le(rem, d), ok.stmt.go(in_func, can_oom, funcs, inner, regs, 1n+d) && ok.stmt.go(in_func, can_oom, funcs, body, regs, 1n+d), ok)
      +BR = {[Wa.Wasm.Instr.br{U32.from_nat(rem)}] : List<&2, Wa.Wasm.Instr>}
      +B = Cr.Cir.code.stmt(base, oom, body, 1n+d, BR)
      +e1 = Equal.trans(Bool, locs(Cr.Cir.code.stmt(base, oom, inner, 1n+d, B), n), locs(B, n), True{},
        locs.stmt(inner, in_func, can_oom, oom, 1n+d, oq, B, funcs, regs, M,
          I.and.l(ok.stmt.go(in_func, can_oom, funcs, inner, regs, 1n+d), ok.stmt.go(in_func, can_oom, funcs, body, regs, 1n+d), r1), ho, b),
        locs.stmt(body, in_func, can_oom, oom, 1n+d, oq, BR, funcs, regs, M,
          I.and.r(ok.stmt.go(in_func, can_oom, funcs, inner, regs, 1n+d), ok.stmt.go(in_func, can_oom, funcs, body, regs, 1n+d), r1), ho, b))
      %Equal.sym(Bool, locs(Cr.Cir.code.stmt(base, oom, inner, 1n+d, B), n), True{}, e1) :
        {Bool.and(_, locs(acc, n)) == locs(acc, n) : Bool}
      {==}
    case Cr.Cir.Stmt.switch_end{+inner, +other}:
      +base = base.u32(in_func)
      +n = locs.n(in_func, regs)
      +O = Cr.Cir.code.stmt(base, oom, other, 1n+d, [])
      +e1 = Equal.trans(Bool, locs(Cr.Cir.code.stmt(base, oom, inner, 1n+d, O), n), locs(O, n), True{},
        locs.stmt(inner, in_func, can_oom, oom, 1n+d, oq, O, funcs, regs, M,
          I.and.l(ok.stmt.go(in_func, can_oom, funcs, inner, regs, 1n+d), ok.stmt.go(in_func, can_oom, funcs, other, regs, 1n+d), ok), ho, b),
        locs.stmt(other, in_func, can_oom, oom, 1n+d, oq, [], funcs, regs, M,
          I.and.r(ok.stmt.go(in_func, can_oom, funcs, inner, regs, 1n+d), ok.stmt.go(in_func, can_oom, funcs, other, regs, 1n+d), ok), ho, b))
      %Equal.sym(Bool, locs(Cr.Cir.code.stmt(base, oom, inner, 1n+d, O), n), True{}, e1) :
        {Bool.and(_, locs(acc, n)) == locs(acc, n) : Bool}
      {==}
    case Cr.Cir.Stmt.while{+c, +body}:
      +base = base.u32(in_func)
      +n = locs.n(in_func, regs)
      +T = Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])
      +X = {Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, T}} : List<&2, Wa.Wasm.Instr>}
      +e1 = Equal.trans(Bool, locs(Cr.Cir.code.expr(base, c, X), n), locs(T, n), True{},
        locs.expr(c, in_func, X, regs, M, I.and.l(ok.expr.in(in_func, c, regs), ok.stmt.go(in_func, can_oom, funcs, body, regs, 2n+d), ok), b),
        locs.stmt(body, in_func, can_oom, oom, 2n+d, oq, [Wa.Wasm.Instr.br{0}], funcs, regs, M,
          I.and.r(ok.expr.in(in_func, c, regs), ok.stmt.go(in_func, can_oom, funcs, body, regs, 2n+d), ok), ho, b))
      %Equal.sym(Bool, locs(Cr.Cir.code.expr(base, c, X), n), True{}, e1) : {Bool.and(Bool.and(_, True{}), locs(acc, n)) == locs(acc, n) : Bool}
      {==}
    case Cr.Cir.Stmt.call{+fn, +args, +dsts, +oom_zero}:
      locs.call_stmt(List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)), in_func, can_oom, oom, fn, args, dsts, oom_zero, d, oq, acc, funcs, regs, M, ok, ho, b, {==})
    case Cr.Cir.Stmt.halt{+s0}:
      match in_func:
        case True{}:
          L.ft({locs(Con{Cr.Cir.code.halt(s0, d), acc}, regs) == locs(acc, regs) : Bool}, ok)
        case False{}:
          %Equal.sym(Bool, locs(List.append(&2, Wa.Wasm.Instr, Cr.Cir.code.result(U32.is_zero(s0)), [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}]), 8n+regs), True{},
            locs.result(U32.is_zero(s0), U32.from_nat(1n+d), regs)) : {Bool.and(_, locs(acc, 8n+regs)) == locs(acc, 8n+regs) : Bool}
          {==}

# The memory
# ----------

# a word shifted right with a 0 on top keeps its number
def pad.val(+p: Nat, t: Word(p)) -> {Word.to_nat(1n+p, Word.shr.pad(p, t)) == Word.to_nat(p, t) : Nat}:
  match p:
    case 0n:
      match t:
        case WNil{}:
          {==}
    case 1n+q:
      match t:
        case WCon{False{}, +r}:
          Equal.cong(Nat, Nat, v => Nat.double(v), Word.to_nat(1n+q, Word.shr.pad(q, r)), Word.to_nat(q, r), pad.val(q, r))
        case WCon{True{}, +r}:
          Equal.cong(Nat, Nat, v => 1n+Nat.double(v), Word.to_nat(1n+q, Word.shr.pad(q, r)), Word.to_nat(q, r), pad.val(q, r))

# 2 (x >> 1) <= x
def shr.le(x: U32) -> N.Le(Nat.double(U32.to_nat(U32.shr(x))), U32.to_nat(x)):
  match x:
    case U32{w}:
      match w:
        case WCon{False{}, +t}:
          +a = Nat.double(Word.to_nat(31n, t))
          N.le_rw_l(a, Nat.double(Word.to_nat(32n, Word.shr.pad(31n, t))), a,
            Equal.cong(Nat, Nat, v => Nat.double(v), Word.to_nat(31n, t), Word.to_nat(32n, Word.shr.pad(31n, t)),
              Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, t)), Word.to_nat(31n, t), pad.val(31n, t))),
            N.le_refl(a))
        case WCon{True{}, +t}:
          +a = Nat.double(Word.to_nat(31n, t))
          N.le_rw_l(a, Nat.double(Word.to_nat(32n, Word.shr.pad(31n, t))), 1n+a,
            Equal.cong(Nat, Nat, v => Nat.double(v), Word.to_nat(31n, t), Word.to_nat(32n, Word.shr.pad(31n, t)),
              Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, t)), Word.to_nat(31n, t), pad.val(31n, t))),
            N.le_succ(a, a, N.le_refl(a)))

# x >> (1 + q) = (x >> 1) >> q
def shrn.succ(+x: U32, q: Nat) -> {U32.shrn(x, 1n+q) == U32.shrn(U32.shr(x), q) : U32}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(U32, U32, y => U32.shr(y), U32.shrn(x, 1n+p), U32.shrn(U32.shr(x), p), shrn.succ(x, p))

# 2^k (x >> k) <= x
def shrn.le(+k: Nat, +x: U32) -> N.Le(N.D(k, U32.to_nat(U32.shrn(x, k))), U32.to_nat(x)):
  match k:
    case 0n:
      N.le_refl(U32.to_nat(x))
    case 1n+q:
      +y = U32.shr(x)
      +a = Nat.double(N.D(q, U32.to_nat(U32.shrn(y, q))))
      +h = N.le_trans(a, Nat.double(U32.to_nat(y)), U32.to_nat(x),
        N.double_mono(N.D(q, U32.to_nat(U32.shrn(y, q))), U32.to_nat(y), shrn.le(q, y)), shr.le(x))
      N.le_rw_l(a, Nat.double(N.D(q, U32.to_nat(U32.shrn(x, 1n+q)))), U32.to_nat(x),
        Equal.cong(U32, Nat, z => Nat.double(N.D(q, U32.to_nat(z))), U32.shrn(y, q), U32.shrn(x, 1n+q),
          Equal.sym(U32, U32.shrn(x, 1n+q), U32.shrn(y, q), shrn.succ(x, q))), h)

# a word of n bits is below 2^n
def word.lt(+n: Nat, w: Word(n)) -> N.Le(1n+Word.to_nat(n, w), N.D(n, 1n)):
  match n:
    case 0n:
      match w:
        case WNil{}:
          Unit{}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          N.lt_dd(Word.to_nat(p, t), N.D(p, 1n), word.lt(p, t))
        case WCon{True{}, +t}:
          N.double_mono(1n+Word.to_nat(p, t), N.D(p, 1n), word.lt(p, t))

# a U32 is below 2^32
def u32.lt(x: U32) -> N.Le(1n+U32.to_nat(x), N.D(32n, 1n)):
  match x:
    case U32{+w}:
      N.le_rw_l(1n+Word.to_nat(32n, w), 1n+U32.to_nat(U32{w}), N.D(32n, 1n),
        Equal.cong(Nat, Nat, v => 1n+v, Word.to_nat(32n, w), U32.to_nat(U32{w}), Equal.sym(Nat, U32.to_nat(U32{w}), Word.to_nat(32n, w), N.u32_to_nat(w))),
        word.lt(32n, w))

# 1 + 2^k a <= 2^k b gives 1 + a <= b
def dlt(+k: Nat, +a: Nat, +b: Nat, h: N.Le(1n+N.D(k, a), N.D(k, b))) -> N.Le(1n+a, b):
  match k:
    case 0n:
      h
    case 1n+q:
      dlt(q, a, b, G.half_lt(N.D(q, a), N.D(q, b), h))

# (x >> 16) + 1 <= 65536: a memory of Cir.pages(b) pages is never too big
def pages.le(+x: U32) -> {U32.is_le(U32.inc(U32.shrn(x, 16n)), 65536) == True{} : Bool}:
  +A = U32.inc(U32.shrn(x, 16n))
  +s = U32.to_nat(U32.shrn(x, 16n))
  +h3 = N.le_trans(1n+N.D(16n, s), 1n+U32.to_nat(x), N.D(32n, 1n), shrn.le(16n, x), u32.lt(x))
  +h4 = N.le_rw_r(1n+N.D(16n, s), N.D(32n, 1n), N.D(16n, N.D(16n, 1n)),
    Equal.sym(Nat, N.D(16n, N.D(16n, 1n)), N.D(32n, 1n), N.D_add(16n, 16n, 32n, 1n, {==})), h3)
  +h5 = dlt(16n, s, N.D(16n, 1n), h4)
  +h6 = N.le_trans(U32.to_nat(A), 1n+s, U32.to_nat(65536), N.U32.inc_le(U32.shrn(x, 16n)),
    N.le_rw_r(1n+s, N.D(16n, 1n), U32.to_nat(65536), Equal.sym(Nat, U32.to_nat(65536), N.D(16n, 1n), N.val_65536()), h5))
  M.le_true(U32.cmp(A, 65536), U32.to_nat(A), U32.to_nat(65536), N.U32.rel(A, 65536), h6)

# Functions and modules
# ---------------------

# run's body uses locals below 8 + regs
def run.locs(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32,
  ok: {ok.stmt.with(funcs, prog, regs) == True{} : Bool}, b: N.Le(8n+regs, U32.to_nat(M))) ->
  {locs(M.body(Cr.Cir.run(prog, regs, k)), 8n+regs) == True{} : Bool}:
  %Equal.sym(Bool, locs(Cr.Cir.code.stmt(8, [], prog, 0n, []), 8n+regs), True{},
    locs.stmt(prog, False{}, True{}, [], 0n, 0n, [], funcs, regs, M, ok, ({==}, {==}), b)) :
    {Bool.and(_, True{}) == True{} : Bool}
  {==}

# run is valid in Cir.module.with
def run.with.ok(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32,
  +ok: {ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +b: N.Le(8n+regs, U32.to_nat(M)),
  +bn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M))) ->
  {Wa.Wasm.valid.func(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), True{}, Cr.Cir.run(prog, regs, k)) == True{} : Bool}:
  +ts = M.mod.with.ts(funcs)
  +fs = M.mod.with.fs(prog, regs, funcs, k)
  +B = M.body(Cr.Cir.run(prog, regs, k))
  +loc = U32.from_nat(8n+regs)
  +eg = go.free(B, 0n, [1n], loc, 8n+regs, ts, fs, True{}, M.tofrom(8n+regs, M, b), run.locs(prog, regs, funcs, k, M, ok, b))
  %Equal.sym(Maybe<&2, Wa.Wasm.Height>, Wa.Wasm.valid.go(B, 0n, [1n], loc, ts, fs, True{}), free.go(B, 0n, [1n], ts, fs, True{}), eg) :
    {Wa.Wasm.valid.is_results(_, 1n) == True{} : Bool}
  %Equal.sym(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.stmt(8, [], prog, 0n, []), 0n, lab(0n), ts, fs, True{}),
    free.go([], 0n, lab(0n), ts, fs, True{}),
    free.stmt(prog, False{}, True{}, 8, [], 0n, 0n, 1n, [], 0n, prog, regs, funcs, k, regs, M, ok, ({==}, {==}), bn)) :
    {Wa.Wasm.valid.is_results(Wa.Wasm.valid.if(Wa.Wasm.valid.is_results(_, 0n), u => Some{Wa.Wasm.Height.at{1n}}), 1n) == True{} : Bool}
  {==}

def blocktype.ok(q: Nat, +ts: List<&2, Wa.Wasm.Type>, +bti: U32,
  eb: {Wa.Wasm.type.at(ts, bti) == Some{Wa.Wasm.Type{0n, q}} : Maybe<&2, Wa.Wasm.Type>}) ->
  {Wa.Wasm.blocktype(ts, Cr.Cir.func.blocktype(q, bti)) == Some{Wa.Wasm.Type{0n, q}} : Maybe<&2, Wa.Wasm.Type>}:
  match q:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+_:
      eb

def helper.oom.ok(oom: List<&2, U32>, +q: Nat, h: {ok.oom(oom, q) == True{} : Bool}) ->
  OomOK(True{}, Bool.not(List.is_empty(&2, U32, oom)), oom, q):
  match oom:
    case Nil{}:
      Unit{}
    case Con{+v0, +rest}:
      nat.eq_of_is_eq(1n+List.length(&2, U32, rest), q,
        I.and.r(U32.is_zero(v0), Nat.is_eq(1n+List.length(&2, U32, rest), q), h))

def drop.get(-A: Data, xs: List<&2, A>, idx: Nat, +x: A, +rest: List<&2, A>,
  e: {List.drop(&2, A, xs, idx) == Con{x, rest} : List<&2, A>}) ->
  {List.get(&2, A, xs, idx) == Some{x} : Maybe<&2, A>}:
  match xs idx:
    case Nil{} 0n:
      L.ft({None{} == Some{x} : Maybe<&2, A>},
        Equal.cong(List<&2, A>, Bool, l => Bool.not(List.is_empty(&2, A, l)), Nil{}, Con{x, rest}, e))
    case Con{+y, +ys} 0n:
      Equal.cong(List<&2, A>, Maybe<&2, A>, l => List.get(&2, A, l, 0n), Con{y, ys}, Con{x, rest}, e)
    case Nil{} 1n+p:
      L.ft({None{} == Some{x} : Maybe<&2, A>},
        Equal.cong(List<&2, A>, Bool, l => Bool.not(List.is_empty(&2, A, l)), Nil{}, Con{x, rest}, e))
    case Con{_, ys} 1n+p:
      drop.get(A, ys, p, x, rest, e)

def drop.zero(-A: Data, xs: List<&2, A>) -> {List.drop(&2, A, xs, 0n) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def drop.succ(-A: Data, xs: List<&2, A>, idx: Nat, +x: A, +rest: List<&2, A>,
  e: {List.drop(&2, A, xs, idx) == Con{x, rest} : List<&2, A>}) ->
  {List.drop(&2, A, xs, 1n+idx) == rest : List<&2, A>}:
  match xs idx:
    case Nil{} 0n:
      L.ft({Nil{} == rest : List<&2, A>},
        Equal.cong(List<&2, A>, Bool, l => Bool.not(List.is_empty(&2, A, l)), Nil{}, Con{x, rest}, e))
    case Con{+y, +ys} 0n:
      Equal.trans(List<&2, A>, List.drop(&2, A, ys, 0n), List.drop(&2, A, rest, 0n), rest,
        Equal.cong(List<&2, A>, List<&2, A>, l => List.drop(&2, A, l, 1n), Con{y, ys}, Con{x, rest}, e),
        drop.zero(A, rest))
    case Nil{} 1n+p:
      L.ft({Nil{} == rest : List<&2, A>},
        Equal.cong(List<&2, A>, Bool, l => Bool.not(List.is_empty(&2, A, l)), Nil{}, Con{x, rest}, e))
    case Con{_, ys} 1n+p:
      drop.succ(A, ys, p, x, rest, e)

# a single helper function at index idx in funcs is valid
def helper.ok(
  +idx: Nat, +p: Nat, +fregs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>,
  +prog0: Cr.Cir.Stmt, +regs0: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32,
  +eg: {List.get(&2, Cr.Cir.Func, funcs, idx) == Some{Cr.Cir.Func{p, fregs, body, ret, oom}} : Maybe<&2, Cr.Cir.Func>},
  +okf: {ok.func(funcs, Cr.Cir.Func{p, fregs, body, ret, oom}) == True{} : Bool},
  +bf: N.Le(fregs, U32.to_nat(M)),
  +bn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M))
) -> {Wa.Wasm.valid.func(M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{},
  Cr.Cir.func.compile(Cr.Cir.Func{p, fregs, body, ret, oom}, U32.from_nat(5n+idx), U32.from_nat(5n+Nat.add(List.length(&2, Cr.Cir.Func, funcs), idx)))) == True{} : Bool}:
  +ts = M.mod.with.ts(funcs)
  +fs = M.mod.with.fs(prog0, regs0, funcs, k)
  +nf = List.length(&2, Cr.Cir.Func, funcs)
  +q = List.length(&2, Cr.Cir.Expr, ret)
  +can_oom = Bool.not(List.is_empty(&2, U32, oom))
  +c1 = Nat.is_le(p, fregs)
  +c2 = ok.oom(oom, q)
  +c3 = ok.exprs(True{}, ret, fregs)
  +c4 = ok.stmt.go(True{}, can_oom, funcs, body, fregs, 0n)
  +r2 = I.and.r(c1, c2 && (c3 && c4), okf)
  +r3 = I.and.r(c2, c3 && c4, r2)
  +hpr = N.toLe(p, fregs, I.and.l(c1, c2 && (c3 && c4), okf))
  +ho = helper.oom.ok(oom, q, I.and.l(c2, c3 && c4, r2))
  +okr = I.and.l(c3, c4, r3)
  +okb = I.and.r(c3, c4, r3)
  +ti = U32.from_nat(5n+idx)
  +bti = U32.from_nat(5n+Nat.add(nf, idx))
  +bt = Cr.Cir.func.blocktype(q, bti)
  +inner = Cr.Cir.code.stmt(0, oom, body, 0n, Cr.Cir.code.exprs(0, ret, []))
  +B = {[Wa.Wasm.Instr.block{bt, inner}] : List<&2, Wa.Wasm.Instr>}
  +eas = nat.add_sub(p, fregs, hpr)
  +eloc = Equal.trans(Nat, U32.to_nat(U32.from_nat(Nat.add(p, Nat.sub(fregs, p)))), U32.to_nat(U32.from_nat(fregs)), fregs,
    Equal.cong(Nat, Nat, v => U32.to_nat(U32.from_nat(v)), Nat.add(p, Nat.sub(fregs, p)), fregs, eas), M.tofrom(fregs, M, bf))
  +elocs = Equal.trans(Bool, locs(B, fregs), Bool.and(locs(inner, fregs), True{}), True{}, {==},
    Equal.cong(Bool, Bool, v => Bool.and(v, True{}), locs(inner, fregs), True{},
      Equal.trans(Bool, locs(inner, fregs), locs(Cr.Cir.code.exprs(0, ret, []), fregs), True{},
        locs.stmt(body, True{}, can_oom, oom, 0n, q, Cr.Cir.code.exprs(0, ret, []), funcs, fregs, M, okb, ho, bf),
        locs.exprs(ret, True{}, [], fregs, M, okr, bf))))
  +egf = go.free(B, 0n, [q], U32.from_nat(Nat.add(p, Nat.sub(fregs, p))), fregs, ts, fs, True{}, eloc, elocs)
  +et = ts.at.fn(funcs, idx, M, p, fregs, body, ret, oom, eg, bn)
  +ebt = blocktype.ok(q, ts, bti, ts.at.blk(funcs, idx, M, p, fregs, body, ret, oom, eg, bn))
  +efree = Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(inner, 0n, [q, q], ts, fs, True{}),
    free.go(Cr.Cir.code.exprs(0, ret, []), 0n, [q, q], ts, fs, True{}), Some{Wa.Wasm.Height.at{q}},
    free.stmt(body, True{}, can_oom, 0, oom, 0n, q, q, Cr.Cir.code.exprs(0, ret, []), 0n, prog0, regs0, funcs, k, fregs, M, okb, ho, bn),
    Equal.trans(Maybe<&2, Wa.Wasm.Height>, free.go(Cr.Cir.code.exprs(0, ret, []), 0n, [q, q], ts, fs, True{}),
      Some{Wa.Wasm.Height.at{ad(q, 0n)}}, Some{Wa.Wasm.Height.at{q}},
      free.exprs(0, ret, [], 0n, [q, q], ts, fs),
      Equal.cong(Nat, Maybe<&2, Wa.Wasm.Height>, v => Some{Wa.Wasm.Height.at{v}}, ad(q, 0n), q, ad.zero(q))))
  %Equal.sym(Maybe<&2, Wa.Wasm.Type>, Wa.Wasm.type.at(ts, ti), Some{Wa.Wasm.Type{p, q}}, et) :
    {Wa.Wasm.valid.func.of(_, Nat.sub(fregs, p), B, ts, fs, True{}) == True{} : Bool}
  %Equal.sym(Maybe<&2, Wa.Wasm.Height>, Wa.Wasm.valid.go(B, 0n, [q], U32.from_nat(Nat.add(p, Nat.sub(fregs, p))), ts, fs, True{}),
    free.go(B, 0n, [q], ts, fs, True{}), egf) : {Wa.Wasm.valid.is_results(_, q) == True{} : Bool}
  %Equal.sym(Maybe<&2, Wa.Wasm.Type>, Wa.Wasm.blocktype(ts, bt), Some{Wa.Wasm.Type{0n, q}}, ebt) :
    {Wa.Wasm.valid.is_results(free.block(_, 0n, False{}, p0 => a0 => free.go(inner, p0, Con{a0, [q]}, ts, fs, True{}),
      g => free.go([], g, [q], ts, fs, True{})), q) == True{} : Bool}
  %Equal.sym(Maybe<&2, Wa.Wasm.Height>, free.go(inner, 0n, [q, q], ts, fs, True{}), Some{Wa.Wasm.Height.at{q}}, efree) :
    {Wa.Wasm.valid.is_results(Wa.Wasm.valid.if(Wa.Wasm.valid.is_results(_, q), u => Some{Wa.Wasm.Height.at{ad(q, 0n)}}), q) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_eq(q, q), True{}, nat.eq_refl(q)) :
    {Wa.Wasm.valid.is_results(Wa.Wasm.valid.if(_, u => Some{Wa.Wasm.Height.at{ad(q, 0n)}}), q) == True{} : Bool}
  %Equal.sym(Nat, ad(q, 0n), q, ad.zero(q)) : {Nat.is_eq(_, q) == True{} : Bool}
  nat.eq_refl(q)

# all helper functions in rem (the suffix of funcs starting at idx) are valid
def helper.all.ok(
  rem: List<&2, Cr.Cir.Func>, +idx: Nat, +funcs: List<&2, Cr.Cir.Func>,
  +prog0: Cr.Cir.Stmt, +regs0: Nat, +k: U32, +M: U32,
  +esuf: {List.drop(&2, Cr.Cir.Func, funcs, idx) == rem : List<&2, Cr.Cir.Func>},
  +bn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M)),
  +okf: {ok.funcs(funcs, rem) == True{} : Bool},
  bf: funcs.le(rem, M)
) -> {Wa.Wasm.valid.funcs(M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), True{},
  Cr.Cir.func.all(rem, U32.from_nat(5n+idx), U32.from_nat(5n+Nat.add(List.length(&2, Cr.Cir.Func, funcs), idx)))) == True{} : Bool}:
  match rem:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Func{+p, +fregs, +body, +ret, +oom}, +rest}:
      (bf1, bfr) = bf
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog0, regs0, funcs, k)
      +nf = List.length(&2, Cr.Cir.Func, funcs)
      +f = {Cr.Cir.Func{p, fregs, body, ret, oom} : Cr.Cir.Func}
      +ok1 = I.and.l(ok.func(funcs, f), ok.funcs(funcs, rest), okf)
      +okr = I.and.r(ok.func(funcs, f), ok.funcs(funcs, rest), okf)
      +eg = drop.get(Cr.Cir.Func, funcs, idx, f, rest, esuf)
      +esuf1 = drop.succ(Cr.Cir.Func, funcs, idx, f, rest, esuf)
      +h1 = helper.ok(idx, p, fregs, body, ret, oom, prog0, regs0, funcs, k, M, eg, ok1, bf1, bn)
      +ebti = Equal.cong(Nat, U32, v => U32.from_nat(5n+v), 1n+Nat.add(nf, idx), Nat.add(nf, 1n+idx),
        Equal.sym(Nat, Nat.add(nf, 1n+idx), 1n+Nat.add(nf, idx), N.add_succ_r(nf, idx)))
      +hr = helper.all.ok(rest, 1n+idx, funcs, prog0, regs0, k, M, esuf1, bn, okr, bfr)
      %Equal.sym(Bool, Wa.Wasm.valid.func(ts, fs, True{}, Cr.Cir.func.compile(f, U32.from_nat(5n+idx), U32.from_nat(5n+Nat.add(nf, idx)))), True{}, h1) :
        {Bool.and(_, Wa.Wasm.valid.funcs(ts, fs, True{}, Cr.Cir.func.all(rest, U32.from_nat(6n+idx), U32.from_nat(6n+Nat.add(nf, idx))))) == True{} : Bool}
      %Equal.sym(U32, U32.from_nat(6n+Nat.add(nf, idx)), U32.from_nat(5n+Nat.add(nf, 1n+idx)), ebti) :
        {Wa.Wasm.valid.funcs(ts, fs, True{}, Cr.Cir.func.all(rest, U32.from_nat(6n+idx), _)) == True{} : Bool}
      hr

# exports are valid for 5 + |funcs| functions when 5 + 2*|funcs| <= M
def exports.ok(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32,
  +bn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M))) ->
  {Wa.Wasm.valid.exports(M.mod.exports(), U32.from_nat(List.length(&2, Wa.Wasm.Func, M.mod.with.fs(prog, regs, funcs, k))), True{}) == True{} : Bool}:
  +nf = List.length(&2, Cr.Cir.Func, funcs)
  +bti = U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs))
  +elen = Equal.cong(Nat, Nat, v => 5n+v, List.length(&2, Wa.Wasm.Func, Cr.Cir.func.all(funcs, 5, bti)), nf, len.func.all(funcs, 5, bti))
  +h5 = N.le_trans(5n+nf, 5n+Nat.double(nf), U32.to_nat(M), le.double(nf), bn)
  +en = M.tofrom(5n+nf, M, h5)
  +loc = U32.from_nat(5n+nf)
  +c0 = chk.lt(0, loc, 5n+nf, en, {==})
  +c1 = chk.lt(1, loc, 5n+nf, en, {==})
  %Equal.sym(Nat, List.length(&2, Wa.Wasm.Func, M.mod.with.fs(prog, regs, funcs, k)), 5n+nf, elen) :
    {Wa.Wasm.valid.exports(M.mod.exports(), U32.from_nat(_), True{}) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(0, loc), True{}, c0) :
    {Bool.and(Bool.and(_, True{}), Bool.and(Bool.and(U32.is_lt(1, loc), True{}), True{})) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(1, loc), True{}, c1) :
    {Bool.and(Bool.and(_, True{}), True{}) == True{} : Bool}
  {==}

# Cir.module.with is valid, with the U32 bound M kept as a variable
def module.with.sized(
  +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +M: U32,
  +okp: {ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +okf: {ok.funcs(funcs, funcs) == True{} : Bool},
  +b: N.Le(8n+regs, U32.to_nat(M)),
  bf: funcs.le(funcs, M),
  +bn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M))
) -> {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, regs, funcs, cells)) == True{} : Bool}:
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +nf = List.length(&2, Cr.Cir.Func, funcs)
  +ts = M.mod.with.ts(funcs)
  +fs = M.mod.with.fs(prog, regs, funcs, k)
  +ebti = Equal.trans(U32, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)), U32.add(5, U32.from_nat(nf)), U32.from_nat(5n+Nat.add(nf, 0n)),
    Equal.cong(U32, U32, v => U32.add(5, v), Cr.Wasm.encode.len(Cr.Cir.Func, funcs), U32.from_nat(nf), len.from(Cr.Cir.Func, funcs)),
    Equal.trans(U32, U32.add(5, U32.from_nat(nf)), U32.from_nat(5n+nf), U32.from_nat(5n+Nat.add(nf, 0n)),
      add5(nf), Equal.cong(Nat, U32, v => U32.from_nat(5n+v), nf, Nat.add(nf, 0n), Equal.sym(Nat, Nat.add(nf, 0n), nf, N.add_zero(nf)))))
  +hhelpers = {(
    %Equal.sym(U32, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)), U32.from_nat(5n+Nat.add(nf, 0n)), ebti) :
      {Wa.Wasm.valid.funcs(ts, fs, True{}, Cr.Cir.func.all(funcs, 5, _)) == True{} : Bool}
    helper.all.ok(funcs, 0n, funcs, prog, regs, k, M, drop.zero(Cr.Cir.Func, funcs), bn, okf, bf)) :
    {Wa.Wasm.valid.funcs(ts, fs, True{}, Cr.Cir.func.all(funcs, 5, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)))) == True{} : Bool}}
  %Equal.sym(Bool, U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), 65536), True{}, pages.le(U32.sub(Cr.Cir.input.at(k), 1))) :
    {Bool.and(Bool.and(Bool.and(_, Wa.Wasm.valid.funcs(ts, fs, True{}, fs)),
      Wa.Wasm.valid.exports(M.mod.exports(), U32.from_nat(List.length(&2, Wa.Wasm.Func, fs)), True{})), True{}) == True{} : Bool}
  %Equal.sym(Bool, Wa.Wasm.valid.func(ts, fs, True{}, Cr.Cir.run(prog, regs, k)), True{}, run.with.ok(prog, regs, funcs, k, M, okp, b, bn)) :
    {Bool.and(Bool.and(Bool.and(_, Wa.Wasm.valid.funcs(ts, fs, True{}, Cr.Cir.func.all(funcs, 5, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs))))),
      Wa.Wasm.valid.exports(M.mod.exports(), U32.from_nat(List.length(&2, Wa.Wasm.Func, fs)), True{})), True{}) == True{} : Bool}
  %Equal.sym(Bool, Wa.Wasm.valid.funcs(ts, fs, True{}, Cr.Cir.func.all(funcs, 5, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)))), True{}, hhelpers) :
    {Bool.and(Bool.and(_, Wa.Wasm.valid.exports(M.mod.exports(), U32.from_nat(List.length(&2, Wa.Wasm.Func, fs)), True{})), True{}) == True{} : Bool}
  %Equal.sym(Bool, Wa.Wasm.valid.exports(M.mod.exports(), U32.from_nat(List.length(&2, Wa.Wasm.Func, fs)), True{}), True{},
    exports.ok(prog, regs, funcs, k, M, bn)) :
    {Bool.and(_, True{}) == True{} : Bool}
  {==}

# Cir.module (no helper functions) is valid, with 8 + regs <= M
def module.sized(+prog: Cr.Cir.Stmt, +regs: Nat, +cells: List<&2, Cr.Cir.Cell>, +M: U32,
  ok: {ok.stmt(prog, regs) == True{} : Bool}, +b: N.Le(8n+regs, U32.to_nat(M))) ->
  {Wa.Wasm.valid.module(Cr.Cir.module(prog, regs, cells)) == True{} : Bool}:
  module.with.sized(prog, regs, [], cells, M, ok, {==}, b, Unit{}, N.le_trans(5n, 8n+regs, U32.to_nat(M), Unit{}, b))

# 6 + regs <= W gives 8 + regs <= W + 2, when W + 1 and W + 2 do not wrap
def regs.le(+regs: Nat, +W: U32, hr: N.Le(6n+regs, U32.to_nat(W)),
  z1: {False{} == U32.is_zero(U32.inc(W)) : Bool}, z2: {False{} == U32.is_zero(U32.inc(U32.inc(W))) : Bool}) ->
  N.Le(8n+regs, U32.to_nat(U32.inc(U32.inc(W)))):
  +W1 = U32.inc(W)
  +W2 = U32.inc(W1)
  +e = Equal.trans(Nat, U32.to_nat(W2), 1n+U32.to_nat(W1), 2n+U32.to_nat(W), I.U32.inc_nat(W1, z2),
    Equal.cong(Nat, Nat, v => 1n+v, U32.to_nat(W1), 1n+U32.to_nat(W), I.U32.inc_nat(W, z1)))
  N.le_rw_r(8n+regs, 2n+U32.to_nat(W), U32.to_nat(W2), Equal.sym(Nat, U32.to_nat(W2), 2n+U32.to_nat(W), e), hr)


# The validity of the modules
# ---------------------------


# Wasm.valid.module accepts the module of Cir.module when every register of
# the program is below regs, every field is at most 3 (ok.stmt), and run has
# at most 50000 locals
def valid.module(+prog: Cr.Cir.Stmt, +regs: Nat, +cells: List<&2, Cr.Cir.Cell>,
  ok: {ok.stmt(prog, regs) == True{} : Bool},
  hr: {Nat.is_le(6n+regs, U32.to_nat(50000)) == True{} : Bool}) ->
  {Wa.Wasm.valid.module(Cr.Cir.module(prog, regs, cells)) == True{} : Bool}:
  module.sized(prog, regs, cells, U32.inc(U32.inc(50000)), ok, regs.le(regs, 50000, N.toLe(6n+regs, U32.to_nat(50000), hr), {==}, {==}))

# The machine and halt
# --------------------

# the machine's program and helper functions are well-formed. Each part of
# Mach.code is evaluated alone: the whole at once runs out of the kernel's fuel
def mach.ok.input() -> {ok.stmt.go(False{}, True{}, Mc.Mach.funcs(), Mc.M.input(), Mc.Mach.regs(), 0n) == True{} : Bool}:
  {==}

def mach.ok.ev() -> {ok.stmt.go(False{}, True{}, Mc.Mach.funcs(), Mc.M.ev(), Mc.Mach.regs(), 4n) == True{} : Bool}:
  {==}

def mach.ok.ret.out() -> {ok.stmt.go(False{}, True{}, Mc.Mach.funcs(), Mc.M.out(), Mc.Mach.regs(), 5n) == True{} : Bool}:
  {==}

def mach.ok.ret.sw() -> {ok.stmt.go(False{}, True{}, Mc.Mach.funcs(), Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), [ Mc.M.ret.app_arg(), Mc.M.ret.app_arg(), Mc.M.do([ Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]), Mc.M.ret.let(), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))), Mc.M.ret.tup(), Mc.M.ret.rwt(), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min()], Mc.M.halt(2)), Mc.Mach.regs(), 4n) == True{} : Bool}:
  {==}

def mach.ok.ret.redex() -> {ok.stmt.go(False{}, True{}, Mc.Mach.funcs(), Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex()), Mc.Mach.regs(), 4n) == True{} : Bool}:
  {==}

def mach.ok.and(a: Bool, b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {a && b == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {_ && b == True{} : Bool}
  hb

def mach.ok.ret() -> {ok.stmt.go(False{}, True{}, Mc.Mach.funcs(), Mc.M.ret(), Mc.Mach.regs(), 3n) == True{} : Bool}:
  +funcs = Mc.Mach.funcs()
  +regs = Mc.Mach.regs()
  mach.ok.and(ok.expr.in(False{}, Mc.M.eq(Mc.M.g(Mc.R.sp()), Mc.M.c(0)), regs), ok.stmt.go(False{}, True{}, funcs, Mc.M.out(), regs, 5n) && ok.stmt.go(False{}, True{}, funcs, Mc.M.do([Mc.M.set(Mc.R.h(), Mc.M.g(Mc.R.sp())), Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.ij(), Mc.M.c(0)), Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), [ Mc.M.ret.app_arg(), Mc.M.ret.app_arg(), Mc.M.do([ Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]), Mc.M.ret.let(), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))), Mc.M.ret.tup(), Mc.M.ret.rwt(), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min()], Mc.M.halt(2)), Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), regs, 4n), {==},
    mach.ok.and(ok.stmt.go(False{}, True{}, funcs, Mc.M.out(), regs, 5n), ok.stmt.go(False{}, True{}, funcs, Mc.M.do([Mc.M.set(Mc.R.h(), Mc.M.g(Mc.R.sp())), Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.ij(), Mc.M.c(0)), Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), [ Mc.M.ret.app_arg(), Mc.M.ret.app_arg(), Mc.M.do([ Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]), Mc.M.ret.let(), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))), Mc.M.ret.tup(), Mc.M.ret.rwt(), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min()], Mc.M.halt(2)), Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), regs, 4n), mach.ok.ret.out(),
      mach.ok.and(ok.stmt.go(False{}, True{}, funcs, Mc.M.set(Mc.R.h(), Mc.M.g(Mc.R.sp())), regs, 4n),
      ok.stmt.go(False{}, True{}, funcs, Mc.M.do([Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.ij(), Mc.M.c(0)), Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), [ Mc.M.ret.app_arg(), Mc.M.ret.app_arg(), Mc.M.do([ Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]), Mc.M.ret.let(), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))), Mc.M.ret.tup(), Mc.M.ret.rwt(), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min()], Mc.M.halt(2)), Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), regs, 4n),
      {==}, mach.ok.and(ok.stmt.go(False{}, True{}, funcs, Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h()))), regs, 4n),
      ok.stmt.go(False{}, True{}, funcs, Mc.M.do([Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.ij(), Mc.M.c(0)), Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), [ Mc.M.ret.app_arg(), Mc.M.ret.app_arg(), Mc.M.do([ Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]), Mc.M.ret.let(), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))), Mc.M.ret.tup(), Mc.M.ret.rwt(), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min()], Mc.M.halt(2)), Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), regs, 4n),
      {==}, mach.ok.and(ok.stmt.go(False{}, True{}, funcs, Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), regs, 4n),
      ok.stmt.go(False{}, True{}, funcs, Mc.M.do([Mc.M.set(Mc.R.ij(), Mc.M.c(0)), Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), [ Mc.M.ret.app_arg(), Mc.M.ret.app_arg(), Mc.M.do([ Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]), Mc.M.ret.let(), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))), Mc.M.ret.tup(), Mc.M.ret.rwt(), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min()], Mc.M.halt(2)), Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), regs, 4n),
      {==}, mach.ok.and(ok.stmt.go(False{}, True{}, funcs, Mc.M.set(Mc.R.ij(), Mc.M.c(0)), regs, 4n),
      ok.stmt.go(False{}, True{}, funcs, Mc.M.do([Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), [ Mc.M.ret.app_arg(), Mc.M.ret.app_arg(), Mc.M.do([ Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]), Mc.M.ret.let(), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))), Mc.M.ret.tup(), Mc.M.ret.rwt(), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min()], Mc.M.halt(2)), Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), regs, 4n),
      {==}, mach.ok.and(ok.stmt.go(False{}, True{}, funcs, Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), [ Mc.M.ret.app_arg(), Mc.M.ret.app_arg(), Mc.M.do([ Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]), Mc.M.ret.let(), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))), Mc.M.ret.tup(), Mc.M.ret.rwt(), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min()], Mc.M.halt(2)), regs, 4n),
      ok.stmt.go(False{}, True{}, funcs, Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), regs, 4n),
      mach.ok.ret.sw(), mach.ok.and(ok.stmt.go(False{}, True{}, funcs, Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex()), regs, 4n),
      ok.stmt.go(False{}, True{}, funcs, Mc.M.do([]), regs, 4n),
      mach.ok.ret.redex(), {==}))))))))

def mach.ok() -> {ok.stmt.with(Mc.Mach.funcs(), Mc.Mach.code(), Mc.Mach.regs()) == True{} : Bool}:
  +funcs = Mc.Mach.funcs()
  +regs = Mc.Mach.regs()
  +round = mach.ok.and(ok.expr.in(False{}, Mc.M.eq(Mc.M.g(Mc.R.mode()), Mc.M.c(0)), regs),
    ok.stmt.go(False{}, True{}, funcs, Mc.M.ev(), regs, 4n) && ok.stmt.go(False{}, True{}, funcs, Mc.M.ret(), regs, 3n), {==},
    mach.ok.and(ok.stmt.go(False{}, True{}, funcs, Mc.M.ev(), regs, 4n), ok.stmt.go(False{}, True{}, funcs, Mc.M.ret(), regs, 3n),
      mach.ok.ev(), mach.ok.ret()))
  +loop = mach.ok.and(ok.expr.in(False{}, Mc.M.c(1), regs), ok.stmt.go(False{}, True{}, funcs, Mc.Mach.round(), regs, 2n), {==}, round)
  mach.ok.and(ok.stmt.go(False{}, True{}, funcs, Mc.M.input(), regs, 0n),
    ok.stmt.go(False{}, True{}, funcs, Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.mode(), Mc.M.c(0)), Mc.M.do([Mc.M.while(Mc.M.c(1), Mc.Mach.round())])}, regs, 0n),
    mach.ok.input(),
    mach.ok.and(ok.stmt.go(False{}, True{}, funcs, Mc.M.set(Mc.R.mode(), Mc.M.c(0)), regs, 0n),
      ok.stmt.go(False{}, True{}, funcs, Mc.M.do([Mc.M.while(Mc.M.c(1), Mc.Mach.round())]), regs, 0n), {==},
      mach.ok.and(ok.stmt.go(False{}, True{}, funcs, Mc.M.while(Mc.M.c(1), Mc.Mach.round()), regs, 0n), True{}, loop, {==})))

def mach.funcs.ok() -> {ok.funcs(Mc.Mach.funcs(), Mc.Mach.funcs()) == True{} : Bool}:
  {==}


# the machine's module is valid, for every image
def valid.machine(+cells: List<&2, Cr.Cir.Cell>) ->
  {Wa.Wasm.valid.module(Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells)) == True{} : Bool}:
  module.with.sized(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, 64,
    mach.ok(), mach.funcs.ok(), Unit{},
    funcs.le.of(Mc.Mach.funcs(), 64, {==}), Unit{})

