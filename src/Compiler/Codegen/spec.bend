# compiler: specifications and invariants for Codegen
# ===================================================
#
# Structural, bit-packing, static-analysis, and Cir well-formedness predicates
# for Codegen/impl.bend. Proofs live in Codegen/proof.bend.

import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ./impl.bend as C

# Result projections
# ------------------

def Result.funcs(r: C.Cg.Result) -> List<&2, Cr.Cir.Func>:
  match r:
    case C.Cg.Result{fs, _, _}:
      fs

def Result.cells(r: C.Cg.Result) -> List<&2, Cr.Cir.Cell>:
  match r:
    case C.Cg.Result{_, cs, _}:
      cs

# Hash trie universal predicate
# -----------------------------

def Bucket.all(P: U32 -> Data, es: List<&2, Mc.Img.Entry>) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Mc.Img.Entry{_, v}, rest}:
      Sigma<&2, &2, P(v), _ => Bucket.all(P, rest)>

def Trie.all(P: U32 -> Data, t: Mc.Img.Trie) -> Data:
  match t:
    case Mc.Img.Trie.none{}:
      Unit
    case Mc.Img.Trie.leaf{es}:
      Bucket.all(P, es)
    case Mc.Img.Trie.node{c0, c1, c2, c3}:
      Sigma<&2, &2, Trie.all(P, c0), _ =>
      Sigma<&2, &2, Trie.all(P, c1), _ =>
      Sigma<&2, &2, Trie.all(P, c2), _ =>
        Trie.all(P, c3)>>>

# Bit-packing bounds
# ------------------

def Info.fits(+id: U32, +ar: Nat, +qm: U32, +dp: U32) -> Bool:
  U32.is_lt(id, 8192) && Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) &&
    U32.is_lt(qm, 64) && U32.is_lt(dp, 16)

def Meta.fits(+id: U32, +ar: Nat, +qm: U32) -> Bool:
  U32.is_lt(id, 8192) && Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) && U32.is_lt(qm, 16)

# Signature bounds
# ----------------

def Sig.ok(r: C.Cg.SigRes) -> Bool:
  match r:
    case C.Cg.SigRes.bad{}:
      True{}
    case C.Cg.SigRes.any{}:
      True{}
    case C.Cg.SigRes.ok{+ar, +qm}:
      Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) && U32.is_lt(qm, 16)

# Cir well-formedness (matching Cir/module_valid.bend)
# ----------------------------------------------------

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
  +in_func: Bool, +can_oom: Bool, +regs: Nat,
  m: Maybe<&2, Cr.Cir.Func>, +args: List<&2, Cr.Cir.Expr>, +dsts: List<&2, Nat>, +oom_zero: Bool
) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{Cr.Cir.Func{p, _, _, ret, foom}}:
      Nat.is_eq(List.length(&2, Cr.Cir.Expr, args), p) &&
      Nat.is_eq(List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, ret)) &&
      ok.exprs(in_func, args, regs) &&
      ok.regs(dsts, regs) &&
      (Bool.not(oom_zero) || can_oom) &&
      (List.is_empty(&2, U32, foom) || oom_zero)

def ok.call(
  +in_func: Bool, +can_oom: Bool, +funcs: List<&2, Cr.Cir.Func>, +regs: Nat,
  fn: U32, +args: List<&2, Cr.Cir.Expr>, +dsts: List<&2, Nat>, +oom_zero: Bool
) -> Bool:
  ok.call.of(in_func, can_oom, regs, List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)), args, dsts, oom_zero)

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
      Nat.is_le(k, 3n) && ok.expr.in(in_func, c, regs) && ok.expr.in(in_func, v, regs)
    case Cr.Cir.Stmt.alloc{r}:
      can_oom && Nat.is_lt(r, regs)
    case Cr.Cir.Stmt.make{r, f0, f1, f2, f3}:
      can_oom && Nat.is_lt(r, regs) &&
      ok.expr.in(in_func, f0, regs) && ok.expr.in(in_func, f1, regs) &&
      ok.expr.in(in_func, f2, regs) && ok.expr.in(in_func, f3, regs)
    case Cr.Cir.Stmt.release{c}:
      ok.expr.in(in_func, c, regs)
    case Cr.Cir.Stmt.emit{v}:
      Bool.not(in_func) && ok.expr.in(in_func, v, regs)
    case Cr.Cir.Stmt.seq{a, b}:
      ok.stmt.go(in_func, can_oom, funcs, a, regs, d) && ok.stmt.go(in_func, can_oom, funcs, b, regs, d)
    case Cr.Cir.Stmt.if{c, t, e}:
      ok.expr.in(in_func, c, regs) &&
      ok.stmt.go(in_func, can_oom, funcs, t, regs, 2n+d) &&
      ok.stmt.go(in_func, can_oom, funcs, e, regs, 1n+d)
    case Cr.Cir.Stmt.br_table{e, n}:
      Nat.is_le(n, d) && ok.expr.in(in_func, e, regs)
    case Cr.Cir.Stmt.arm{inner, body, rem}:
      Nat.is_le(rem, d) &&
      ok.stmt.go(in_func, can_oom, funcs, inner, regs, 1n+d) &&
      ok.stmt.go(in_func, can_oom, funcs, body, regs, 1n+d)
    case Cr.Cir.Stmt.switch_end{inner, other}:
      ok.stmt.go(in_func, can_oom, funcs, inner, regs, 1n+d) &&
      ok.stmt.go(in_func, can_oom, funcs, other, regs, 1n+d)
    case Cr.Cir.Stmt.while{c, body}:
      ok.expr.in(in_func, c, regs) && ok.stmt.go(in_func, can_oom, funcs, body, regs, 2n+d)
    case Cr.Cir.Stmt.call{fn, args, dsts, oom_zero}:
      ok.call(in_func, can_oom, funcs, regs, fn, args, dsts, oom_zero)
    case Cr.Cir.Stmt.halt{_}:
      Bool.not(in_func)

def ok.oom(oom: List<&2, U32>, q: Nat) -> Bool:
  match oom:
    case Nil{}:
      True{}
    case Con{v0, rest}:
      U32.is_zero(v0) && Nat.is_eq(1n+List.length(&2, U32, rest), q)

def ok.func(+all_fs: List<&2, Cr.Cir.Func>, f: Cr.Cir.Func) -> Bool:
  match f:
    case Cr.Cir.Func{+p, +regs, body, +ret, +oom}:
      +can_oom = Bool.not(List.is_empty(&2, U32, oom))
      Nat.is_le(p, regs) &&
      ok.oom(oom, List.length(&2, Cr.Cir.Expr, ret)) &&
      ok.exprs(True{}, ret, regs) &&
      ok.stmt.go(True{}, can_oom, all_fs, body, regs, 0n)

def ok.funcs(+all_fs: List<&2, Cr.Cir.Func>, fs: List<&2, Cr.Cir.Func>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{f, rest}:
      ok.func(all_fs, f) && ok.funcs(all_fs, rest)

def funcs.regs.le(fs: List<&2, Cr.Cir.Func>, +n: Nat) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Cr.Cir.Func{_, regs, _, _, _}, rest}:
      Nat.is_le(regs, n) && funcs.regs.le(rest, n)

# Direct-call slot & register invariants
# --------------------------------------

def Funcs.has.of(m: Maybe<&2, Cr.Cir.Func>, +ar: Nat) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{Cr.Cir.Func{p, _, _, ret, oom}}:
      Nat.is_eq(p, ar) && Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), 2n) && Bool.not(List.is_empty(&2, U32, oom))

def Funcs.has(all_fs: List<&2, Cr.Cir.Func>, cid: U32, +ar: Nat) -> Bool:
  Funcs.has.of(List.get(&2, Cr.Cir.Func, all_fs, U32.to_nat(U32.add(7, cid))), ar)

def Info.ok(all_fs: List<&2, Cr.Cir.Func>, +info: U32) -> Bool:
  +cid = C.Cg.info.id(info)
  U32.is_zero(cid) || Funcs.has(all_fs, cid, C.Cg.info.arity(info))

def Scrut.lt(s: C.Cg.Scrut, +n: Nat) -> Bool:
  match s:
    case C.Cg.Scrut.cell{r}:
      Nat.is_lt(r, n)
    case C.Cg.Scrut.nat_rem{r, _}:
      Nat.is_lt(r, n)
    case C.Cg.Scrut.unit{}:
      True{}
    case C.Cg.Scrut.con_tail{r}:
      Nat.is_lt(r, n)
    case C.Cg.Scrut.con_pair{h, t}:
      Nat.is_lt(h, n) && Nat.is_lt(t, n)
    case C.Cg.Scrut.word_tail{r, _}:
      Nat.is_lt(r, n)
    case C.Cg.Scrut.word_val{r, _}:
      Nat.is_lt(r, n)

def Scruts.lt(ss: List<&2, C.Cg.Scrut>, +n: Nat) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{s, rest}:
      Scrut.lt(s, n) && Scruts.lt(rest, n)
