# compiler: the host's run of the module
# ======================================
#
# Wasm.run of the module of a Cir program with helper functions
# (Cir.module.with), step by step as the host does it (instantiation, alloc,
# the input's write, run, the status and the output), against Cir.result.with:
# the module decodes to itself and is valid, so the instance has the memory of
# the minimum with the book's cells (inst); alloc gives what Cir.alloc.pages
# says (AF.af.steps); run's start reaches the program's block with
# next = Cir.first (PR.pr.go), where the relation holds (IN.inv0); the
# program's code does what Cir.exec.with says (T.sim.stmt), and run's status
# gives what Cir.ended says (host.all). When Cir's program is out of fuel n,
# the host's run in a fuel F with 41 <= F <= n is out of fuel too, or out of
# memory after an engine's refusal (host.all.nd): each unit of Cir's fuel costs
# a step of run (T.GPost).

import Base
import ../../Wasm/impl.bend as Wa
import ./impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../need_big.bend as N
import ./halt.bend as PH
import ./module_round_trip.bend as M
import ./module_valid.bend as V
import ../img_small.bend as G
import ./simulation_steps.bend as S
import ./simulation_memory_bytes.bend as Y
import ./simulation_numbers.bend as Z
import ./simulation_relation.bend as Q
import ./simulation_write_frame.bend as F
import ./simulation_alloc_emit.bend as A
import ./simulation_first_cell_division.bend as DV
import ./simulation_stmt.bend as T
import ./simulation_alloc_run.bend as AF
import ./simulation_run_start.bend as PR
import ./simulation_start_memory.bend as IN
import ./simulation_code_size.bend as CS

# Numbers
# -------

# 1 + (2^32 - 1) = 2^32
def max.nat(+W: Nat, +hW: {W == Z.H.W(32n) : Nat}) -> {1n+U32.to_nat(4294967295) == W : Nat}:
  Equal.trans(Nat, 1n+U32.to_nat(4294967295), N.D(32n, 1n), W, M.val_MAX(), Z.d32.w(W, hW))

# a < b is false: b <= a
def nlt.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), e: {Cmp.is_lt(c) == False{} : Bool}) -> N.Le(y, x):
  match c:
    case LT{}:
      Empty.absurd(N.Le(y, x), N.true_ne_false(e))
    case EQ{}:
      (%Equal.sym(Nat, x, y, r) : N.Le(y, _); N.le_refl(y))
    case GT{}:
      N.weaken(y, x, r)

def nlt.to(+a: U32, +b: U32, e: {U32.is_lt(a, b) == False{} : Bool}) -> N.Le(U32.to_nat(b), U32.to_nat(a)):
  nlt.rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

# a > b is false: a <= b
def ngt.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), e: {Cmp.is_gt(c) == False{} : Bool}) -> N.Le(x, y):
  match c:
    case LT{}:
      N.weaken(x, y, r)
    case EQ{}:
      (%r : N.Le(x, _); N.le_refl(x))
    case GT{}:
      Empty.absurd(N.Le(x, y), N.true_ne_false(e))

def ngt.to(+a: U32, +b: U32, e: {U32.is_gt(a, b) == False{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  ngt.rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

# a <= b: a <= b as numbers
def le.to(+a: U32, +b: U32, e: {U32.is_le(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  Z.rel.le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

# a = b is false, a <= b: a < b
def ne.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), e: {Cmp.is_eq(c) == False{} : Bool}, h: N.Le(x, y)) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      r
    case EQ{}:
      Empty.absurd(N.Le(1n+x, y), N.true_ne_false(e))
    case GT{}:
      Empty.absurd(N.Le(1n+x, y), N.not_succ_le(y, N.le_trans(1n+y, x, y, r, h)))

# n + 1, when n is not 2^32 - 1 = T
def inc.go(+n: U32, +T: Nat, +eT: {U32.to_nat(4294967295) == T : Nat}, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +eW: {1n+T == W : Nat}, e: {U32.is_eq(n, 4294967295) == False{} : Bool}) ->
  {U32.to_nat(U32.inc(n)) == 1n+U32.to_nat(n) : Nat}:
  +X = U32.to_nat(n)
  +hn = N.le_rw_r(1n+X, W, 1n+T, Equal.sym(Nat, 1n+T, W, eW), Z.u32.w(n, W, hW))
  r = {(%eT : N.Rel(U32.cmp(n, 4294967295), X, _); N.U32.rel(n, 4294967295)) :
    N.Rel(U32.cmp(n, 4294967295), X, T)}
  +lt = ne.rel(U32.cmp(n, 4294967295), X, T, r, e, hn)
  F.inc.eq(n, X, {==}, W, hW, N.le_rw_r(2n+X, 1n+T, W, eW, lt))

def inc.ne1(+n: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, e: {U32.is_eq(n, 4294967295) == False{} : Bool}) ->
  {U32.to_nat(U32.inc(n)) == 1n+U32.to_nat(n) : Nat}:
  inc.go(n, U32.to_nat(4294967295), {==}, W, hW, max.nat(W, hW), e)

# a sum that does not wrap is exact
def nw.go(c: Bool, +V: Nat, +A0: Nat, +B0: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  e: {Nat.add(V, N.D(32n, Z.H.bn(c))) == Nat.add(A0, B0) : Nat}, h: N.Le(A0, V), hB: N.Le(1n+B0, W)) -> {V == Nat.add(A0, B0) : Nat}:
  match c:
    case False{}:
      Equal.trans(Nat, V, Nat.add(V, 0n), Nat.add(A0, B0), Equal.sym(Nat, Nat.add(V, 0n), V, N.add_zero(V)),
        (%Equal.sym(Nat, N.D(32n, 0n), 0n, {==}) : {Nat.add(V, _) == Nat.add(A0, B0) : Nat}; e))
    case True{}:
      +e2 = Equal.trans(Nat, Nat.add(V, W), Nat.add(V, N.D(32n, Z.H.bn(True{}))), Nat.add(A0, B0),
        Equal.cong(Nat, Nat, z => Nat.add(V, z), W, N.D(32n, Z.H.bn(True{})), Equal.trans(Nat, W, Z.H.W(32n), N.D(32n, Z.H.bn(True{})), hW, Z.w.d(32n))), e)
      +l1 = N.le_rw_r(Nat.add(A0, W), Nat.add(V, W), Nat.add(A0, B0), e2, N.add_mono(A0, V, W, W, h, N.le_refl(W)))
      +l2 = PH.H.le_sub_add(A0, W, Nat.add(A0, B0), l1)
      +l3 = {(%Equal.trans(Nat, Nat.sub(Nat.add(A0, B0), A0), Nat.sub(Nat.add(B0, A0), A0), B0,
          Equal.cong(Nat, Nat, z => Nat.sub(z, A0), Nat.add(A0, B0), Nat.add(B0, A0), Z.add.comm(A0, B0)), DV.add.sub.r(B0, A0)) : N.Le(W, _); l2) : N.Le(W, B0)}
      Empty.absurd({V == Nat.add(A0, B0) : Nat}, N.not_succ_le(B0, N.le_trans(1n+B0, W, B0, hB, l3)))

def nowrap(+x: U32, +y: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, e: {U32.is_lt(U32.add(x, y), x) == False{} : Bool}) ->
  {U32.to_nat(U32.add(x, y)) == Nat.add(U32.to_nat(x), U32.to_nat(y)) : Nat}:
  match x y:
    case U32{+xw} U32{+yw}:
      +V = Word.to_nat(32n, Word.add(32n, xw, yw))
      nw.go(Z.H.cout(32n, xw, yw, False{}), V, Word.to_nat(32n, xw), Word.to_nat(32n, yw), W, hW, Z.H.adc(32n, xw, yw, False{}),
        nlt.to(U32{Word.add(32n, xw, yw)}, U32{xw}, e), Z.u32.w(U32{yw}, W, hW))

# 1 <= 2^16 * n implies 1 <= n
def nat.ge1(n: Nat, h: N.Le(1n, N.D(16n, n))) -> N.Le(1n, n):
  match n:
    case 0n:
      Empty.absurd(N.Le(1n, 0n), h)
    case 1n+q:
      N.le_zero(q)

# 1 <= x <= PB(p2) implies 0 < p2
def p2.gt0(+p2: U32, +x: Nat, h1: N.Le(1n, x), h2: N.Le(x, Q.PB(p2))) -> {U32.is_lt(0, p2) == True{} : Bool}:
  Z.lt.to(0, p2, nat.ge1(U32.to_nat(p2), N.le_trans(1n, x, Q.PB(p2), h1, h2)))

# The lengths
# -----------

def enc.from(-X: Data, xs: List<&2, X>) -> {Cr.Wasm.encode.len(X, xs) == U32.from_nat(List.length(&2, X, xs)) : U32}:
  V.len.from(X, xs)

def L32.T(xs: List<&2, Word(8n)>, +n: U32, +v: U32) -> Data:
  S.P2({v == Z.incn(List.length(&2, Word(8n), xs), n) : U32}, {U32.to_nat(v) == Nat.add(List.length(&2, Word(8n), xs), U32.to_nat(n)) : Nat})

def L32.fin(+x: Word(8n), +rest: List<&2, Word(8n)>, +n: U32, +v: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  eb: {U32.is_eq(n, 4294967295) == False{} : Bool}, pr: L32.T(rest, U32.inc(n), v)) -> L32.T(Con{x, rest}, n, v):
  (+e1, +e2) = pr
  +q = List.length(&2, Word(8n), rest)
  (e1, Equal.trans(Nat, U32.to_nat(v), Nat.add(q, U32.to_nat(U32.inc(n))), 1n+Nat.add(q, U32.to_nat(n)), e2,
    Equal.trans(Nat, Nat.add(q, U32.to_nat(U32.inc(n))), Nat.add(q, 1n+U32.to_nat(n)), 1n+Nat.add(q, U32.to_nat(n)),
      Equal.cong(Nat, Nat, z => Nat.add(q, z), U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), inc.ne1(n, W, hW, eb)),
      N.add_succ_r(q, U32.to_nat(n)))))

def L32.if(b: Bool, +x: Word(8n), +n: U32, +rest: List<&2, Word(8n)>, +v: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  eb: {U32.is_eq(n, 4294967295) == b : Bool},
  e: {Wa.Wasm.length32.if(b, u => Wa.Wasm.length32.go(rest, U32.inc(n))) == Some{v} : Maybe<&2, U32>},
  ih: {Wa.Wasm.length32.go(rest, U32.inc(n)) == Some{v} : Maybe<&2, U32>} -> L32.T(rest, U32.inc(n), v)) -> L32.T(Con{x, rest}, n, v):
  match b:
    case True{}:
      Empty.absurd(L32.T(Con{x, rest}, n, v), Q.none.some(v, e))
    case False{}:
      L32.fin(x, rest, n, v, W, hW, eb, ih(e))

# the length that length32 counts from n
def L32.go(xs: List<&2, Word(8n)>, +n: U32, +v: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  e: {Wa.Wasm.length32.go(xs, n) == Some{v} : Maybe<&2, U32>}) -> L32.T(xs, n, v):
  match xs:
    case Nil{}:
      +ev = Equal.sym(U32, n, v, Q.some.inj(n, v, e))
      (ev, Equal.cong(U32, Nat, z => U32.to_nat(z), v, n, ev))
    case Con{+x, +rest}:
      L32.if(U32.is_eq(n, 4294967295), x, n, rest, v, W, hW, {==}, e, y => L32.go(rest, U32.inc(n), v, W, hW, y))

# Helper function invariants (FuncsOK & Builtins)
# -----------------------------------------------

def h.and.l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def h.and.r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Empty.absurd({b == True{} : Bool}, N.false_ne_true(h))

def builtins.ok(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32) ->
  A.Builtins(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k)):
  ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))

def nil.ne.con.f(-f: Cr.Cir.Func, -rest: List<&2, Cr.Cir.Func>,
  e: {Nil{} == Con{f, rest} : List<&2, Cr.Cir.Func>}) -> Empty:
  +eb = Equal.cong(List<&2, Cr.Cir.Func>, Bool, xs => List.is_empty(&2, Cr.Cir.Func, xs), Nil{}, Con{f, rest}, e)
  N.false_ne_true(Equal.sym(Bool, True{}, False{}, eb))

def hd.f(+d: Cr.Cir.Func, xs: List<&2, Cr.Cir.Func>) -> Cr.Cir.Func:
  match xs:
    case Nil{}: d
    case Con{x, _}: x

def tl.f(xs: List<&2, Cr.Cir.Func>) -> List<&2, Cr.Cir.Func>:
  match xs:
    case Nil{}: Nil{}
    case Con{_, rest}: rest

def get.of.drop(xs: List<&2, Cr.Cir.Func>, idx: Nat, +f: Cr.Cir.Func, +rest: List<&2, Cr.Cir.Func>,
  e: {List.drop(&2, Cr.Cir.Func, xs, idx) == Con{f, rest} : List<&2, Cr.Cir.Func>}) ->
  {List.get(&2, Cr.Cir.Func, xs, idx) == Some{f} : Maybe<&2, Cr.Cir.Func>}:
  match xs idx:
    case Nil{} 0n:
      Empty.absurd({None{} == Some{f} : Maybe<&2, Cr.Cir.Func>}, nil.ne.con.f(f, rest, e))
    case Nil{} 1n+p:
      Empty.absurd({None{} == Some{f} : Maybe<&2, Cr.Cir.Func>}, nil.ne.con.f(f, rest, e))
    case Con{+x, +tl} 0n:
      Equal.cong(Cr.Cir.Func, Maybe<&2, Cr.Cir.Func>, v => Some{v}, x, f,
        Equal.cong(List<&2, Cr.Cir.Func>, Cr.Cir.Func, ys => hd.f(x, ys), Con{x, tl}, Con{f, rest}, e))
    case Con{_, +tl} 1n+p:
      get.of.drop(tl, p, f, rest, e)

def drop.zero(xs: List<&2, Cr.Cir.Func>) -> {List.drop(&2, Cr.Cir.Func, xs, 0n) == xs : List<&2, Cr.Cir.Func>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def drop.succ(xs: List<&2, Cr.Cir.Func>, idx: Nat, +f: Cr.Cir.Func, +rest: List<&2, Cr.Cir.Func>,
  e: {List.drop(&2, Cr.Cir.Func, xs, idx) == Con{f, rest} : List<&2, Cr.Cir.Func>}) ->
  {List.drop(&2, Cr.Cir.Func, xs, 1n+idx) == rest : List<&2, Cr.Cir.Func>}:
  match xs idx:
    case Nil{} 0n:
      Empty.absurd({Nil{} == rest : List<&2, Cr.Cir.Func>}, nil.ne.con.f(f, rest, e))
    case Nil{} 1n+p:
      Empty.absurd({Nil{} == rest : List<&2, Cr.Cir.Func>}, nil.ne.con.f(f, rest, e))
    case Con{+x, +tl} 0n:
      Equal.trans(List<&2, Cr.Cir.Func>, List.drop(&2, Cr.Cir.Func, tl, 0n), tl, rest,
        drop.zero(tl),
        Equal.cong(List<&2, Cr.Cir.Func>, List<&2, Cr.Cir.Func>, tl.f, Con{x, tl}, Con{f, rest}, e))
    case Con{_, +tl} 1n+p:
      drop.succ(tl, p, f, rest, e)

def len.rep(A: Data, n: Nat, +x: A) -> {List.length(&2, A, List.replicate(A, n, x)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.replicate(A, m, x)), m, len.rep(A, m, x))

def funcs.regs.ok(fs: List<&2, Cr.Cir.Func>, +MX: U32) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{Cr.Cir.Func{_, r, _, _, _}, rest}:
      S.P2(N.Le(8n+r, U32.to_nat(MX)), funcs.regs.ok(rest, MX))

def funcs.regs.bool(fs: List<&2, Cr.Cir.Func>, +MX: Nat) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Cr.Cir.Func{_, r, _, _, _}, rest}:
      Nat.is_le(8n+r, MX) && funcs.regs.bool(rest, MX)

def funcs.regs.ok.of(fs: List<&2, Cr.Cir.Func>, +MX: U32, +h: {funcs.regs.bool(fs, U32.to_nat(MX)) == True{} : Bool}) ->
  funcs.regs.ok(fs, MX):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Cr.Cir.Func{_, +r, _, _, _}, +rest}:
      (N.toLe(8n+r, U32.to_nat(MX), h.and.l(Nat.is_le(8n+r, U32.to_nat(MX)), funcs.regs.bool(rest, U32.to_nat(MX)), h)),
       funcs.regs.ok.of(rest, MX, h.and.r(Nat.is_le(8n+r, U32.to_nat(MX)), funcs.regs.bool(rest, U32.to_nat(MX)), h)))

def funcs.dep.ok(fs: List<&2, Cr.Cir.Func>, +MD: U32) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{Cr.Cir.Func{_, _, body, _, _}, rest}:
      S.P2(N.Le(T.dep(body), U32.to_nat(MD)), funcs.dep.ok(rest, MD))

def funcs.dep.bool(fs: List<&2, Cr.Cir.Func>, +MD: Nat) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Cr.Cir.Func{_, _, body, _, _}, rest}:
      Nat.is_le(T.dep(body), MD) && funcs.dep.bool(rest, MD)

def funcs.dep.ok.of(fs: List<&2, Cr.Cir.Func>, +MD: U32, +h: {funcs.dep.bool(fs, U32.to_nat(MD)) == True{} : Bool}) ->
  funcs.dep.ok(fs, MD):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Cr.Cir.Func{_, _, +body, _, _}, +rest}:
      (N.toLe(T.dep(body), U32.to_nat(MD), h.and.l(Nat.is_le(T.dep(body), U32.to_nat(MD)), funcs.dep.bool(rest, U32.to_nat(MD)), h)),
       funcs.dep.ok.of(rest, MD, h.and.r(Nat.is_le(T.dep(body), U32.to_nat(MD)), funcs.dep.bool(rest, U32.to_nat(MD)), h)))

def get.func.all(fs: List<&2, Cr.Cir.Func>, +a: Nat, +b: Nat, i: Nat,
  +f: Cr.Cir.Func, e: {List.get(&2, Cr.Cir.Func, fs, i) == Some{f} : Maybe<&2, Cr.Cir.Func>}) ->
  {List.get(&2, Wa.Wasm.Func, Cr.Cir.func.all(fs, U32.from_nat(a), U32.from_nat(b)), i) ==
    Some{Cr.Cir.func.compile(f, U32.from_nat(Nat.add(a, i)), U32.from_nat(Nat.add(b, i)))} : Maybe<&2, Wa.Wasm.Func>}:
  match fs:
    case Nil{}:
      Empty.absurd({None{} == Some{Cr.Cir.func.compile(f, U32.from_nat(Nat.add(a, i)), U32.from_nat(Nat.add(b, i)))} : Maybe<&2, Wa.Wasm.Func>},
        V.none.ne.some(Cr.Cir.Func, f, e))
    case Con{+fx, +rest}:
      match i:
        case 0n:
          +ef = V.some.inj(Cr.Cir.Func, fx, f, e)
          +ea = Equal.sym(Nat, Nat.add(a, 0n), a, N.add_zero(a))
          +eb = Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b))
          (%ef : {Some{Cr.Cir.func.compile(fx, U32.from_nat(a), U32.from_nat(b))} == Some{Cr.Cir.func.compile(_, U32.from_nat(Nat.add(a, 0n)), U32.from_nat(Nat.add(b, 0n)))} : Maybe<&2, Wa.Wasm.Func>};
           %ea : {Some{Cr.Cir.func.compile(fx, U32.from_nat(a), U32.from_nat(b))} == Some{Cr.Cir.func.compile(fx, U32.from_nat(_), U32.from_nat(Nat.add(b, 0n)))} : Maybe<&2, Wa.Wasm.Func>};
           %eb : {Some{Cr.Cir.func.compile(fx, U32.from_nat(a), U32.from_nat(b))} == Some{Cr.Cir.func.compile(fx, U32.from_nat(a), U32.from_nat(_))} : Maybe<&2, Wa.Wasm.Func>}; {==})
        case 1n+(+q):
          +ih = get.func.all(rest, 1n+a, 1n+b, q, f, e)
          +ea = Equal.sym(Nat, Nat.add(a, 1n+q), 1n+Nat.add(a, q), N.add_succ_r(a, q))
          +eb = Equal.sym(Nat, Nat.add(b, 1n+q), 1n+Nat.add(b, q), N.add_succ_r(b, q))
          Equal.trans(Maybe<&2, Wa.Wasm.Func>,
            List.get(&2, Wa.Wasm.Func, Cr.Cir.func.all(rest, U32.from_nat(1n+a), U32.from_nat(1n+b)), q),
            Some{Cr.Cir.func.compile(f, U32.from_nat(1n+Nat.add(a, q)), U32.from_nat(1n+Nat.add(b, q)))},
            Some{Cr.Cir.func.compile(f, U32.from_nat(Nat.add(a, 1n+q)), U32.from_nat(Nat.add(b, 1n+q)))},
            ih,
            (%ea : {Some{Cr.Cir.func.compile(f, U32.from_nat(1n+Nat.add(a, q)), U32.from_nat(1n+Nat.add(b, q)))} == Some{Cr.Cir.func.compile(f, U32.from_nat(_), U32.from_nat(Nat.add(b, 1n+q)))} : Maybe<&2, Wa.Wasm.Func>};
             %eb : {Some{Cr.Cir.func.compile(f, U32.from_nat(1n+Nat.add(a, q)), U32.from_nat(1n+Nat.add(b, q)))} == Some{Cr.Cir.func.compile(f, U32.from_nat(1n+Nat.add(a, q)), U32.from_nat(_))} : Maybe<&2, Wa.Wasm.Func>}; {==}))

def fs.at.fn(+prog0: Cr.Cir.Stmt, +regs0: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +i: Nat, +MX: U32,
  +f: Cr.Cir.Func,
  +e: {List.get(&2, Cr.Cir.Func, funcs, i) == Some{f} : Maybe<&2, Cr.Cir.Func>},
  +bn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(MX))) ->
  {Wa.Wasm.func.at(M.mod.with.fs(prog0, regs0, funcs, k), U32.add(5, U32.from_nat(i))) ==
    Some{Cr.Cir.func.compile(f, U32.from_nat(5n+i), U32.from_nat(5n+Nat.add(List.length(&2, Cr.Cir.Func, funcs), i)))} : Maybe<&2, Wa.Wasm.Func>}:
  +nf = List.length(&2, Cr.Cir.Func, funcs)
  +hlt = V.get.lt(Cr.Cir.Func, funcs, i, f, e)
  +hi5 = N.le_trans(5n+i, 5n+nf, U32.to_nat(MX), N.weaken(i, nf, hlt),
    N.le_trans(5n+nf, 5n+Nat.double(nf), U32.to_nat(MX), V.le.double(nf), bn))
  +ebti = Equal.trans(U32, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)), U32.add(5, U32.from_nat(nf)), U32.from_nat(5n+nf),
    Equal.cong(U32, U32, z => U32.add(5, z), Cr.Wasm.encode.len(Cr.Cir.Func, funcs), U32.from_nat(nf), V.len.from(Cr.Cir.Func, funcs)),
    V.add5(nf))
  +fs = M.mod.with.fs(prog0, regs0, funcs, k)
  %Equal.sym(U32, U32.add(5, U32.from_nat(i)), U32.from_nat(5n+i), V.add5(i)) :
    {Wa.Wasm.func.at(fs, _) == Some{Cr.Cir.func.compile(f, U32.from_nat(5n+i), U32.from_nat(5n+Nat.add(nf, i)))} : Maybe<&2, Wa.Wasm.Func>}
  Equal.trans(Maybe<&2, Wa.Wasm.Func>,
    Wa.Wasm.func.at(fs, U32.from_nat(5n+i)),
    List.get(&2, Wa.Wasm.Func, fs, 5n+i),
    Some{Cr.Cir.func.compile(f, U32.from_nat(5n+i), U32.from_nat(5n+Nat.add(nf, i)))},
    V.func.at.get(fs, 5n+i, MX, hi5),
    (%Equal.sym(U32, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)), U32.from_nat(5n+nf), ebti) :
      {List.get(&2, Wa.Wasm.Func, Cr.Cir.func.all(funcs, 5, _), i) == Some{Cr.Cir.func.compile(f, U32.from_nat(5n+i), U32.from_nat(5n+Nat.add(nf, i)))} : Maybe<&2, Wa.Wasm.Func>};
     get.func.all(funcs, 5n, 5n+nf, i, f, e)))

def blocktype.fn(+funcs: List<&2, Cr.Cir.Func>, +i: Nat, +MX: U32,
  +p: Nat, +fregs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>,
  +e: {List.get(&2, Cr.Cir.Func, funcs, i) == Some{Cr.Cir.Func{p, fregs, body, ret, oom}} : Maybe<&2, Cr.Cir.Func>},
  +bn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(MX)),
  q: Nat, eq: {List.length(&2, Cr.Cir.Expr, ret) == q : Nat}) ->
  {Wa.Wasm.blocktype(M.mod.with.ts(funcs), Cr.Cir.func.blocktype(q, U32.from_nat(5n+Nat.add(List.length(&2, Cr.Cir.Func, funcs), i)))) ==
    Some{Wa.Wasm.Type{0n, q}} : Maybe<&2, Wa.Wasm.Type>}:
  match q:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+r):
      Equal.trans(Maybe<&2, Wa.Wasm.Type>,
        Wa.Wasm.type.at(M.mod.with.ts(funcs), U32.from_nat(5n+Nat.add(List.length(&2, Cr.Cir.Func, funcs), i))),
        Some{Wa.Wasm.Type{0n, List.length(&2, Cr.Cir.Expr, ret)}},
        Some{Wa.Wasm.Type{0n, 2n+r}},
        V.ts.at.blk(funcs, i, MX, p, fregs, body, ret, oom, e, bn),
        Equal.cong(Nat, Maybe<&2, Wa.Wasm.Type>, z => Some{Wa.Wasm.Type{0n, z}}, List.length(&2, Cr.Cir.Expr, ret), 2n+r, eq))

def funcs.ok.go(+prog0: Cr.Cir.Stmt, +regs0: Nat, +all_fs: List<&2, Cr.Cir.Func>, +k: U32, +MX: U32, +MD: U32,
  fs: List<&2, Cr.Cir.Func>, +idx: Nat,
  +edrop: {List.drop(&2, Cr.Cir.Func, all_fs, idx) == fs : List<&2, Cr.Cir.Func>},
  +okf: {V.ok.funcs(all_fs, fs) == True{} : Bool},
  hfr: funcs.regs.ok(fs, MX),
  hfd: funcs.dep.ok(fs, MD),
  +hfn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, all_fs)), U32.to_nat(MX))) ->
  T.FuncsOK.go(M.mod.with.ts(all_fs), M.mod.with.fs(prog0, regs0, all_fs, k), all_fs, MX, MD, fs, idx):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Cr.Cir.Func{+p, +fregs, +body, +ret, +oom}, +rest}:
      (hr1, hrr) = hfr
      (hd1, hdr) = hfd
      +f = {Cr.Cir.Func{p, fregs, body, ret, oom} : Cr.Cir.Func}
      +ok1 = h.and.l(V.ok.func(all_fs, f), V.ok.funcs(all_fs, rest), okf)
      +okr = h.and.r(V.ok.func(all_fs, f), V.ok.funcs(all_fs, rest), okf)
      +eg = get.of.drop(all_fs, idx, f, rest, edrop)
      +ed1 = drop.succ(all_fs, idx, f, rest, edrop)
      +nf = List.length(&2, Cr.Cir.Func, all_fs)
      +ti = U32.from_nat(5n+idx)
      +bti = U32.from_nat(5n+Nat.add(nf, idx))
      ((ok1,
        (hr1,
         (hd1,
          (ti, (bti,
            (fs.at.fn(prog0, regs0, all_fs, k, idx, MX, f, eg, hfn),
             (V.ts.at.fn(all_fs, idx, MX, p, fregs, body, ret, oom, eg, hfn),
              blocktype.fn(all_fs, idx, MX, p, fregs, body, ret, oom, eg, hfn, List.length(&2, Cr.Cir.Expr, ret), {==})))))))),
       funcs.ok.go(prog0, regs0, all_fs, k, MX, MD, rest, 1n+idx, ed1, okr, hrr, hdr, hfn))

def funcs.ok.build(+prog0: Cr.Cir.Stmt, +regs0: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +MX: U32, +MD: U32,
  +okf: {V.ok.funcs(funcs, funcs) == True{} : Bool},
  hfr: funcs.regs.ok(funcs, MX),
  hfd: funcs.dep.ok(funcs, MD),
  +hfn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(MX))) ->
  T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog0, regs0, funcs, k), funcs, MX, MD):
  funcs.ok.go(prog0, regs0, funcs, k, MX, MD, funcs, 0n, drop.zero(funcs), okf, hfr, hfd, hfn)

# The host's run (H1, H2)
# -----------------------
#
# A program prog of regs registers with helper functions funcs whose code the
# simulation covers (ok, okf, hR, hd, hfr, hfd, hfn), on an engine of m pages
# with grow answers gs: when Cir gives a result, the host gives it too (or out
# of memory after a refused grow), with the fuel of alloc (41) and of run. The
# machine's program is one (mach.all).

# Outcomes

# a result
def is.res(x: Wa.Wasm.Outcome) -> Data:
  match x:
    case Wa.Wasm.Outcome.result{_}:
      Unit
    case Wa.Wasm.Outcome.out_of_memory{}:
      Empty
    case Wa.Wasm.Outcome.no_result{}:
      Empty
    case Wa.Wasm.Outcome.unsupported{}:
      Empty
    case Wa.Wasm.Outcome.trap{}:
      Empty
    case Wa.Wasm.Outcome.not_done{}:
      Empty

# an outcome equal to a result is one
def res.is(x: Wa.Wasm.Outcome, -o: List<&2, Word(8n)>, e: {x == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) -> is.res(x):
  %Equal.sym(Wa.Wasm.Outcome, x, Wa.Wasm.Outcome.result{o}, e) : is.res(_)
  Unit{}

# Numbers of the host

# (c + N) - j >= N, for j <= c
def sub.ge(c: Nat, +N0: Nat, j: Nat, h: N.Le(j, c)) -> N.Le(N0, Nat.sub(Nat.add(c, N0), j)):
  match c j:
    case _ 0n:
      N.le_rw_r(N0, Nat.add(c, N0), Nat.sub(Nat.add(c, N0), 0n), Equal.sym(Nat, Nat.sub(Nat.add(c, N0), 0n), Nat.add(c, N0), Q.sub0(Nat.add(c, N0))),
        N.le_add_l(c, N0))
    case 0n 1n+q:
      Empty.absurd(N.Le(N0, Nat.sub(Nat.add(0n, N0), 1n+q)), h)
    case 1n+(+d) 1n+(+q):
      sub.ge(d, N0, q, h)

# x <= c, where 2^32 - 1 > c: x is not 2^32 - 1
def ne.max(+x: U32, +c: U32, h: {U32.is_le(x, c) == True{} : Bool}, hc: {U32.is_le(4294967295, c) == False{} : Bool}) ->
  {U32.is_eq(x, 4294967295) == False{} : Bool}:
  Y.U32.ne(x, 4294967295, ex => N.false_ne_true(Equal.trans(Bool, False{}, U32.is_le(4294967295, c), True{},
    Equal.sym(Bool, U32.is_le(4294967295, c), False{}, hc),
    {(%ex : {U32.is_le(_, c) == True{} : Bool}; h) : {U32.is_le(4294967295, c) == True{} : Bool}})))

def ph.w.eq(+n: Nat) -> {PH.H.W(n) == Z.H.W(n) : Nat}:
  {==}

def e16.go(+E: Nat, +F0: Nat, +F1: Nat, +S16: Nat, +W1: Nat, +W2: Nat, +W: Nat, +P: Nat,
  e0: {F0 == F1 : Nat},
  e16: {S16 == 16n : Nat},
  efw: {Nat.add(S16, F1) == W1 : Nat},
  ew12: {W1 == W2 : Nat},
  hW: {W == W2 : Nat},
  hP: {N.D(4n, P) == W : Nat},
  hle: N.Le(E, F0)) -> N.Le(Nat.add(16n, E), N.D(4n, P)):
  +h0 = N.le_rw_r(E, F0, F1, e0, hle)
  +h1 = N.add_mono(16n, 16n, E, F1, N.le_refl(16n), h0)
  +e1 = Equal.trans(Nat, Nat.add(16n, F1), Nat.add(S16, F1), N.D(4n, P),
    Equal.cong(Nat, Nat, z => Nat.add(z, F1), 16n, S16, Equal.sym(Nat, S16, 16n, e16)),
    Equal.trans(Nat, Nat.add(S16, F1), W1, N.D(4n, P), efw,
      Equal.trans(Nat, W1, W2, N.D(4n, P), ew12,
        Equal.trans(Nat, W2, W, N.D(4n, P), Equal.sym(Nat, W, W2, hW), Equal.sym(Nat, N.D(4n, P), W, hP)))))
  N.le_rw_r(Nat.add(16n, E), Nat.add(16n, F1), N.D(4n, P), e1, h1)

# 16 + E <= 2^32 = 16 P, when E > 2^32 - 16 is false
def e16.of(+E: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  c2: {U32.is_gt(E, 4294967280) == False{} : Bool}) -> N.Le(Nat.add(16n, U32.to_nat(E)), N.D(4n, P)):
  +fw = PH.H.fwc(32n, 4n)
  +c2w = Equal.trans(Bool, U32.is_gt(E, U32{fw}), U32.is_gt(E, 4294967280), False{},
    Equal.cong(U32, Bool, z => U32.is_gt(E, z), U32{fw}, 4294967280, Equal.sym(U32, 4294967280, U32{fw}, PH.H.lit_fw())), c2)
  e16.go(U32.to_nat(E), U32.to_nat(U32{fw}), Word.to_nat(32n, fw), PH.H.W(4n), PH.H.W(32n), Z.H.W(32n), W, P,
    N.u32_to_nat(fw), {==}, PH.H.fwc_val(32n, 4n, Unit{}), ph.w.eq(32n), hW, hP, ngt.to(E, U32{fw}, c2w))

# p <= m and p <= 2^16: p is at most the limit, min(m, 2^16)
def le.min.if(c: Bool, +p: U32, +m: U32, h1: {U32.is_le(p, m) == True{} : Bool}, h2: {U32.is_le(p, 65536) == True{} : Bool}) ->
  {U32.is_le(p, Wa.Wasm.min.if(c, m, 65536)) == True{} : Bool}:
  match c:
    case True{}:
      h1
    case False{}:
      h2

def le.min(+p: U32, +m: U32, h1: {U32.is_le(p, m) == True{} : Bool}, h2: {U32.is_le(p, 65536) == True{} : Bool}) ->
  {U32.is_le(p, Wa.Wasm.min(m, 65536)) == True{} : Bool}:
  le.min.if(U32.is_le(m, 65536), p, m, h1, h2)

# the limit, min(m, 2^16), is at most G = 2^16 (kept a variable)
def lim.le.if(c: Bool, +m: U32, +lim: U32, el: {Wa.Wasm.min.if(c, m, 65536) == lim : U32}, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat},
  e: {U32.is_le(m, 65536) == c : Bool}) -> N.Le(U32.to_nat(lim), G):
  match c:
    case True{}:
      %el : N.Le(U32.to_nat(_), G)
      N.le_rw_r(U32.to_nat(m), U32.to_nat(65536), G, eG, Z.le.of(m, 65536, e))
    case False{}:
      # in the syntax of the rewrite, so that no 2^16 is compared with another
      %el : N.Le(U32.to_nat(_), G)
      N.le_rw_r(U32.to_nat(Wa.Wasm.min.if(False{}, m, 65536)), U32.to_nat(65536), G, eG, N.le_refl(U32.to_nat(65536)))

def lim.le(+m: U32, +G: Nat, +eG: {U32.to_nat(65536) == G : Nat}) -> N.Le(U32.to_nat(Wa.Wasm.min(m, 65536)), G):
  lim.le.if(U32.is_le(m, 65536), m, Wa.Wasm.min(m, 65536), {==}, G, eG, {==})

# 2^16 × 2^16 is W = 2^32
def gw(+W: Nat, +hW: {W == Z.H.W(32n) : Nat}) -> {N.D(16n, N.D(16n, 1n)) == W : Nat}:
  Equal.trans(Nat, N.D(16n, N.D(16n, 1n)), N.D(32n, 1n), W, N.D_add(16n, 16n, 32n, 1n, {==}), Z.d32.w(W, hW))

# 16 × 2^28 is W = 2^32
def pw(+W: Nat, +hW: {W == Z.H.W(32n) : Nat}) -> {N.D(4n, N.D(28n, 1n)) == W : Nat}:
  Equal.trans(Nat, N.D(4n, N.D(28n, 1n)), N.D(32n, 1n), W, N.D_add(4n, 28n, 32n, 1n, {==}), Z.d32.w(W, hW))

# a memory of at most 2^16 = G pages has at most 2^32 = W bytes
def pb.w(+p: U32, +G: Nat, +W: Nat, +hG: {N.D(16n, G) == W : Nat}, +eG: {U32.to_nat(65536) == G : Nat},
  h: {U32.is_le(p, 65536) == True{} : Bool}) -> N.Le(Q.PB(p), W):
  N.le_rw_r(Q.PB(p), N.D(16n, G), W, hG,
    M.D_mono(16n, U32.to_nat(p), G, N.le_rw_r(U32.to_nat(p), U32.to_nat(65536), G, eG, Z.le.of(p, 65536, h))))

# a <= b gives 1 + a <= 1 + b
def le.ss(+a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(1n+a, 1n+b):
  h

# w bytes from x >= 1 fit in the memory of p pages, when they end within it
# (w may be 0)
def fits.go(wn: Nat, +p: U32, +x: U32, +w: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +ew: {U32.to_nat(w) == wn : Nat},
  +hx: N.Le(1n, U32.to_nat(x)), +h: N.Le(Nat.add(U32.to_nat(x), U32.to_nat(w)), Q.PB(p)), +hb: N.Le(Q.PB(p), W)) ->
  {Wa.Wasm.fits(p, x, w) == True{} : Bool}:
  match wn:
    case 0n:
      +e0 = Equal.trans(U32, w, U32.from_nat(U32.to_nat(w)), 0, Equal.sym(U32, U32.from_nat(U32.to_nat(w)), w, Z.from.to(w)),
        Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(w), 0n, ew))
      %Equal.sym(U32, w, 0, e0) : {Wa.Wasm.fits(p, x, _) == True{} : Bool}
      F.fits0(p, x, hx, N.le_trans(U32.to_nat(x), Nat.add(U32.to_nat(x), U32.to_nat(w)), Q.PB(p), N.le_add_r(U32.to_nat(x), U32.to_nat(w)), h))
    case 1n+(+q):
      F.fits.ok(p, x, w, W, hW, {(%Equal.sym(Nat, U32.to_nat(w), 1n+q, ew) : N.Le(1n, _); N.le_zero(q)) : N.Le(1n, U32.to_nat(w))}, h, hb)

def fits.gen(+p: U32, +x: U32, +w: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hx: N.Le(1n, U32.to_nat(x)),
  +h: N.Le(Nat.add(U32.to_nat(x), U32.to_nat(w)), Q.PB(p)), +hb: N.Le(Q.PB(p), W)) -> {Wa.Wasm.fits(p, x, w) == True{} : Bool}:
  fits.go(U32.to_nat(w), p, x, w, W, hW, {==}, hx, h, hb)

# The data segment (H1)

# 16 bytes for each cell
def bytes.len(+cs: List<&2, Cr.Cir.Cell>) -> {List.length(&2, Word(8n), Cr.Cir.bytes(cs)) == N.D(4n, List.length(&2, Cr.Cir.Cell, cs)) : Nat}:
  Equal.trans(Nat, List.length(&2, Word(8n), Cr.Cir.bytes(cs)), List.length(&2, Word(8n), IN.bytes.cat(cs, Nil{})), N.D(4n, List.length(&2, Cr.Cir.Cell, cs)),
    Equal.cong(List<&2, Word(8n)>, Nat, z => List.length(&2, Word(8n), z), Cr.Cir.bytes(cs), IN.bytes.cat(cs, Nil{}), IN.bytes.eq(cs)),
    IN.bytes.cat.len(cs))

# 2 + q + n <= W = 1 + T, for T = 2^32 - 1 (kept a variable): n is not T
def ne.top(+n: U32, +q: Nat, +T: Nat, +eT: {U32.to_nat(4294967295) == T : Nat}, +W: Nat, +eW: {1n+T == W : Nat},
  h: N.Le(2n+Nat.add(q, U32.to_nat(n)), W)) -> {U32.is_eq(n, 4294967295) == False{} : Bool}:
  Y.U32.ne(n, 4294967295, en =>
    N.not_succ_le(T, N.le_trans(1n+T, 1n+Nat.add(q, T), T, N.le_add_l(q, T),
      N.le_rw_r(2n+Nat.add(q, T), W, 1n+T, Equal.sym(Nat, 1n+T, W, eW),
        N.le_rw_l(2n+Nat.add(q, U32.to_nat(4294967295)), 2n+Nat.add(q, T), W,
          Equal.cong(Nat, Nat, z => 2n+Nat.add(q, z), U32.to_nat(4294967295), T, eT),
          {(%en : N.Le(2n+Nat.add(q, U32.to_nat(_)), W); h) : N.Le(2n+Nat.add(q, U32.to_nat(4294967295)), W)})))))

# the step of L32.ex: one byte more, counted from n + 1
def L32.cons(+x: Word(8n), +rest: List<&2, Word(8n)>, +n: U32, ne: {U32.is_eq(n, 4294967295) == False{} : Bool},
  ea: {Nat.add(List.length(&2, Word(8n), rest), U32.to_nat(U32.inc(n))) == 1n+Nat.add(List.length(&2, Word(8n), rest), U32.to_nat(n)) : Nat},
  r: Q.EXU(v => S.P2({Wa.Wasm.length32.go(rest, U32.inc(n)) == Some{v} : Maybe<&2, U32>},
    {U32.to_nat(v) == Nat.add(List.length(&2, Word(8n), rest), U32.to_nat(U32.inc(n))) : Nat}))) ->
  Q.EXU(v => S.P2({Wa.Wasm.length32.go(Con{x, rest}, n) == Some{v} : Maybe<&2, U32>},
    {U32.to_nat(v) == Nat.add(List.length(&2, Word(8n), Con{x, rest}), U32.to_nat(n)) : Nat})):
  (+v, r1) = r
  (ev, nv) = r1
  (v, ({(%Equal.sym(Bool, U32.is_eq(n, 4294967295), False{}, ne) :
      {Wa.Wasm.length32.if(_, u => Wa.Wasm.length32.go(rest, U32.inc(n))) == Some{v} : Maybe<&2, U32>}; ev) :
      {Wa.Wasm.length32.go(Con{x, rest}, n) == Some{v} : Maybe<&2, U32>}},
    Equal.trans(Nat, U32.to_nat(v), Nat.add(List.length(&2, Word(8n), rest), U32.to_nat(U32.inc(n))),
      1n+Nat.add(List.length(&2, Word(8n), rest), U32.to_nat(n)), nv, ea)))

# length32 counts the bytes from n, when they end below 2^32 - 1
def L32.ex(xs: List<&2, Word(8n)>, +n: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +h: N.Le(1n+Nat.add(List.length(&2, Word(8n), xs), U32.to_nat(n)), W)) ->
  Q.EXU(v => S.P2({Wa.Wasm.length32.go(xs, n) == Some{v} : Maybe<&2, U32>}, {U32.to_nat(v) == Nat.add(List.length(&2, Word(8n), xs), U32.to_nat(n)) : Nat})):
  match xs:
    case Nil{}:
      (n, ({==}, {==}))
    case Con{+x, +rest}:
      +q = List.length(&2, Word(8n), rest)
      +N0 = U32.to_nat(n)
      +ne = ne.top(n, q, U32.to_nat(4294967295), {==}, W, max.nat(W, hW), h)
      +ei = inc.ne1(n, W, hW, ne)
      +ea = Equal.trans(Nat, Nat.add(q, U32.to_nat(U32.inc(n))), Nat.add(q, 1n+N0), 1n+Nat.add(q, N0),
        Equal.cong(Nat, Nat, z => Nat.add(q, z), U32.to_nat(U32.inc(n)), 1n+N0, ei), N.add_succ_r(q, N0))
      L32.cons(x, rest, n, ne, ea, L32.ex(rest, U32.inc(n), W, hW, N.le_rw_l(2n+Nat.add(q, N0), 1n+Nat.add(q, U32.to_nat(U32.inc(n))), W,
        Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(q, N0), Nat.add(q, U32.to_nat(U32.inc(n))), Equal.sym(Nat, Nat.add(q, U32.to_nat(U32.inc(n))), 1n+Nat.add(q, N0), ea)), h)))

# the cells' bytes, from byte 16, fit in the memory of the module's minimum,
# Cir.pages(a) pages for a = 16 (k + 1), by the length that length32 gives
def seg.go(+cells: List<&2, Cr.Cir.Cell>, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +G: Nat, +hG: {N.D(16n, G) == W : Nat}, +eG: {U32.to_nat(65536) == G : Nat},
  +eA: {U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))) == N.D(4n, 1n+List.length(&2, Cr.Cir.Cell, cells)) : Nat},
  +eBz: {Nat.add(List.length(&2, Word(8n), Cr.Cir.bytes(cells)), U32.to_nat(0)) == N.D(4n, List.length(&2, Cr.Cir.Cell, cells)) : Nat},
  r: Q.EXU(v => S.P2({Wa.Wasm.length32.go(Cr.Cir.bytes(cells), 0) == Some{v} : Maybe<&2, U32>},
    {U32.to_nat(v) == Nat.add(List.length(&2, Word(8n), Cr.Cir.bytes(cells)), U32.to_nat(0)) : Nat}))) ->
  {Wa.Wasm.fits.len(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), 16, Wa.Wasm.length32(Cr.Cir.bytes(cells))) == True{} : Bool}:
  (+v, l1) = r
  (ev, nv) = l1
  +K = List.length(&2, Cr.Cir.Cell, cells)
  +a = Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))
  +p0 = Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)))
  +B = Cr.Cir.bytes(cells)
  +LB = List.length(&2, Word(8n), B)
  # 16 + 16K = a <= 2^16 p0
  +h1a = N.le_rw_r(1n, N.D(4n, 1n+K), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), N.D(4n, 1n+K), eA), Unit{})
  +ha = N.le_rw_l(1n+U32.to_nat(U32.sub(a, 1)), U32.to_nat(a), Q.PB(p0), Z.dec.nat(a, h1a),
    A.room.of(U32.sub(a, 1), p0, W, hW, F.w16(W, hW), N.le_refl(U32.to_nat(p0))))
  +e16v = Equal.trans(Nat, Nat.add(U32.to_nat(16), U32.to_nat(v)), Nat.add(U32.to_nat(16), N.D(4n, K)), U32.to_nat(a),
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(16), z), U32.to_nat(v), N.D(4n, K), Equal.trans(Nat, U32.to_nat(v), Nat.add(LB, U32.to_nat(0)), N.D(4n, K), nv, eBz)),
    Equal.sym(Nat, U32.to_nat(a), N.D(4n, 1n+K), eA))
  %Equal.sym(Maybe<&2, U32>, Wa.Wasm.length32(B), Some{v}, ev) : {Wa.Wasm.fits.len(p0, 16, _) == True{} : Bool}
  fits.gen(p0, 16, v, W, hW, Unit{}, N.le_rw_l(U32.to_nat(a), Nat.add(U32.to_nat(16), U32.to_nat(v)), Q.PB(p0), Equal.sym(Nat, Nat.add(U32.to_nat(16), U32.to_nat(v)), U32.to_nat(a), e16v), ha),
    pb.w(p0, G, W, hG, eG, V.pages.le(U32.sub(a, 1))))

# the data segment fits (H1)
def seg.fits(+cells: List<&2, Cr.Cir.Cell>, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +G: Nat, +hG: {N.D(16n, G) == W : Nat}, +eG: {U32.to_nat(65536) == G : Nat},
  +hK1: N.Le(1n+List.length(&2, Cr.Cir.Cell, cells), P),
  +eA: {U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))) == N.D(4n, 1n+List.length(&2, Cr.Cir.Cell, cells)) : Nat}) ->
  {Wa.Wasm.fits.len(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), 16, Wa.Wasm.length32(Cr.Cir.bytes(cells))) == True{} : Bool}:
  +K = List.length(&2, Cr.Cir.Cell, cells)
  +LB = List.length(&2, Word(8n), Cr.Cir.bytes(cells))
  +eBz = Equal.trans(Nat, Nat.add(LB, U32.to_nat(0)), LB, N.D(4n, K), N.add_zero(LB), bytes.len(cells))
  +hBn = N.le_trans(1n+N.D(4n, K), 16n+N.D(4n, K), W, Z.le.add_r(1n, 16n, N.D(4n, K), Unit{}),
    N.le_rw_r(N.D(4n, 1n+K), N.D(4n, P), W, hP, M.D_mono(4n, 1n+K, P, hK1)))
  seg.go(cells, P, W, hW, hP, G, hG, eG, eA, eBz, L32.ex(Cr.Cir.bytes(cells), 0, W, hW, N.le_rw_l(1n+N.D(4n, K), 1n+Nat.add(LB, U32.to_nat(0)), W,
    Equal.cong(Nat, Nat, z => 1n+z, N.D(4n, K), Nat.add(LB, U32.to_nat(0)), Equal.sym(Nat, Nat.add(LB, U32.to_nat(0)), N.D(4n, K), eBz)), hBn)))

# the module of Cir.module.with exports what the host uses
def is.host(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +mem: Wa.Wasm.Memory) ->
  {Wa.Wasm.run.is_host(Wa.Wasm.Instance{Cr.Cir.module.with(prog, regs, funcs, cells), mem}) == True{} : Bool}:
  {==}

# The call of run (H2)

# an outcome that a run of Cir's program that ends can give here: a result, out of memory or no result
def is.ro(x: Wa.Wasm.Outcome) -> Data:
  match x:
    case Wa.Wasm.Outcome.result{_}:
      Unit
    case Wa.Wasm.Outcome.out_of_memory{}:
      Unit
    case Wa.Wasm.Outcome.no_result{}:
      Unit
    case _:
      Empty

# an outcome of the other forms (hy) is not one of these
def ro.bad(+x: Wa.Wasm.Outcome, +y: Wa.Wasm.Outcome, hx: is.ro(x), hy: is.ro(y) -> Empty, e: {y == x : Wa.Wasm.Outcome}) -> Empty:
  hy((%Equal.sym(Wa.Wasm.Outcome, y, x, e) : is.ro(_); hx))

# run's run from its frame fr in the memory mem: N2 steps end with a status
# s0, of a memory that the host reads as x
def RS(+x: Wa.Wasm.Outcome, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +fr: Wa.Wasm.Frame, +mem: Wa.Wasm.Memory) -> Data:
  S.EX(N2 => T.EXM(mm => Q.EXU(s0 => S.P2({S.msteps(N2, ts, fns, S.MStep.next{[fr], mem}) == S.MStep.done{[s0], mm} : S.MStep},
    {Wa.Wasm.run.status(U32.is_eq(s0, 0), U32.is_eq(s0, 1), U32.is_eq(s0, 2), mm) == x : Wa.Wasm.Outcome}))))

# an engine refusal ends run with 1, and k is the answer that refused it
def OMS(+gs: List<&2, Bool>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +fr: Wa.Wasm.Frame, +mem: Wa.Wasm.Memory) -> Data:
  S.EX(N2 => T.EXM(mm => S.EX(k => S.P2({List.get(&2, Bool, gs, k) == Some{False{}} : Maybe<&2, Bool>},
    {S.msteps(N2, ts, fns, S.MStep.next{[fr], mem}) == S.MStep.done{[1], mm} : S.MStep}))))

# either the host's exact outcome, or out of memory after a refused grow
def RSO(+x: Wa.Wasm.Outcome, +gs: List<&2, Bool>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +fr: Wa.Wasm.Frame, +mem: Wa.Wasm.Memory) -> Data:
  S.OR(RS(x, ts, fns, fr, mem), OMS(gs, ts, fns, fr, mem))

# the host's outcome, with the refusing answer retained
def HO(+x: Wa.Wasm.Outcome, +gs: List<&2, Bool>, +y: Wa.Wasm.Outcome) -> Data:
  S.OR({y == x : Wa.Wasm.Outcome}, S.EX(k => S.P2({List.get(&2, Bool, gs, k) == Some{False{}} : Maybe<&2, Bool>},
    {y == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome})))

# no answer can refuse a grow
def ho.empty(+x: Wa.Wasm.Outcome, +y: Wa.Wasm.Outcome, q: HO(x, [], y)) -> {y == x : Wa.Wasm.Outcome}:
  match q:
    case Inl{e}:
      e
    case Inr{r}:
      (+k, p) = r
      (hg, eq) = p
      Empty.absurd({y == x : Wa.Wasm.Outcome}, S.none.someb(False{}, hg))

# drop the witness of a refusal
def ho.or(+x: Wa.Wasm.Outcome, +gs: List<&2, Bool>, +y: Wa.Wasm.Outcome, q: HO(x, gs, y)) ->
  Or({y == x : Wa.Wasm.Outcome}, {y == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  match q:
    case Inl{e}:
      Inl{e}
    case Inr{r}:
      (+k, p) = r
      (hg, eq) = p
      Inr{eq}

# the host's outcome is out of memory, when Cir's is
def ho.oom(+gs: List<&2, Bool>, +y: Wa.Wasm.Outcome, q: HO(Wa.Wasm.Outcome.out_of_memory{}, gs, y)) ->
  {y == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  match q:
    case Inl{e}:
      e
    case Inr{r}:
      (+k, p) = r
      (hg, eq) = p
      eq

# past its program, run gives its status 2 in three steps: the end of its block, the status, the end of run
def end.steps(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +a: U32, +n: U32, +nx0: U32, +on: U32,
  +t: U32, +nd: U32, +ad: U32, +rg: List<&2, U32>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes) ->
  {S.msteps(3n, ts, fns, Q.Cfg([], [T.RL()], 1n, [], Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), [], Wa.Wasm.Memory{pg, lm, gs, m})) ==
    S.MStep.done{[2], Wa.Wasm.Memory{pg, lm, gs, m}} : S.MStep}:
  {==}

def end.steps.loc(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +a: U32, +n: U32, +on: U32, +R: Nat,
  +rg: List<&2, U32>, +loc: List<&2, U32>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  hloc: T.StmtLoc(False{}, 8, a, n, on, R, rg, loc)) ->
  {S.msteps(3n, ts, fns, Q.Cfg([], [T.RL()], 1n, [], loc, [], Wa.Wasm.Memory{pg, lm, gs, m})) ==
    S.MStep.done{[2], Wa.Wasm.Memory{pg, lm, gs, m}} : S.MStep}:
  (_, h1) = hloc
  (_, h2) = h1
  (+nx0, h3) = h2
  (+t, h4) = h3
  (+nd, h5) = h4
  (+ad, el) = h5
  %Equal.sym(List<&2, U32>, loc, Q.Loc(a, n, 2, nx0, on, t, nd, ad, rg), el) :
    {S.msteps(3n, ts, fns, Q.Cfg([], [T.RL()], 1n, [], _, [], Wa.Wasm.Memory{pg, lm, gs, m})) ==
      S.MStep.done{[2], Wa.Wasm.Memory{pg, lm, gs, m}} : S.MStep}
  end.steps(ts, fns, a, n, nx0, on, t, nd, ad, rg, pg, lm, gs, m)

# run's run, by how Cir's program ends (oc): a result only at a halt, whose
# status the host reads as Cir.ended says (HaltOK); past its end, at the status 2; an engine refusal ends at 1
def rs.out(oc: Cr.Cir.Out, +fu: Nat, +x: Wa.Wasm.Outcome, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>,
  +R: Nat, +X: List<&2, Wa.Wasm.Instr>, +a: U32, +n: U32, +loc: List<&2, U32>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat,
  +fr: Wa.Wasm.Frame, +mem: Wa.Wasm.Memory, +N1: Nat, +hx: is.ro(x),
  pre: {S.msteps(N1, ts, fns, S.MStep.next{[fr], mem}) == Q.Cfg(X, [T.RL()], 1n, [], loc, [], Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep},
  sp: T.GPost(oc, fu, ts, fns, False{}, True{}, 8, [], 1n, R, X, [T.RL()], [], [T.RL()], a, n, loc, [], pg, lm, gs, m, P, G),
  e: {Cr.Cir.ended(oc) == x : Wa.Wasm.Outcome}) -> RSO(x, gs, ts, fns, fr, mem):
  match oc:
    case Cr.Cir.Out.next{+st2}:
      match st2:
        case Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          match sp:
            case Inl{q}:
              (+k, r0) = q
              (+N2, p1) = r0
              (+loc2, p2) = p1
              (+m2, p3) = p2
              (eq, p4) = p3
              (hloc2, _) = p4
              Inl{(Nat.add(N1, Nat.add(N2, 3n)), (Wa.Wasm.Memory{pg2, lm2, S.Drop(k, gs), m2}, (2, (S.steps.then(N1, Nat.add(N2, 3n), ts, fns, S.MStep.next{[fr], mem},
                Q.Cfg(X, [T.RL()], 1n, [], loc, [], Wa.Wasm.Memory{pg, lm, gs, m}), S.MStep.done{[2], Wa.Wasm.Memory{pg2, lm2, S.Drop(k, gs), m2}}, pre,
                S.steps.then(N2, 3n, ts, fns, Q.Cfg(X, [T.RL()], 1n, [], loc, [], Wa.Wasm.Memory{pg, lm, gs, m}),
                  Q.Cfg([], [T.RL()], 1n, [], loc2, [], Wa.Wasm.Memory{pg2, lm2, S.Drop(k, gs), m2}), S.MStep.done{[2], Wa.Wasm.Memory{pg2, lm2, S.Drop(k, gs), m2}}, eq,
                  end.steps.loc(ts, fns, a, n, on2, R, rg2, loc2, pg2, lm2, S.Drop(k, gs), m2, hloc2))), e))))}
            case Inr{q}:
              (_, q0) = q
              (+N2, q1) = q0
              (+mm, q2) = q1
              (+k, q3) = q2
              (hg, eq) = q3
              Inr{(Nat.add(N1, N2), (mm, (k, (hg, S.steps.then(N1, N2, ts, fns, S.MStep.next{[fr], mem},
                Q.Cfg(X, [T.RL()], 1n, [], loc, [], Wa.Wasm.Memory{pg, lm, gs, m}), S.MStep.done{[1], mm}, pre, eq)))))}
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(RSO(x, gs, ts, fns, fr, mem), ro.bad(x, Wa.Wasm.Outcome.trap{}, hx, z => z, e))
    case Cr.Cir.Out.halt{+s0, st2}:
      match st2:
        case Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          match sp:
            case Inl{q}:
              (+k, r0) = q
              (+N2, p1) = r0
              (+mm, p2) = p1
              (eq, ok) = p2
              Inl{(Nat.add(N1, N2), (mm, (s0, (S.steps.then(N1, N2, ts, fns, S.MStep.next{[fr], mem}, Q.Cfg(X, [T.RL()], 1n, [], loc, [], Wa.Wasm.Memory{pg, lm, gs, m}),
                S.MStep.done{[s0], mm}, pre, eq),
                Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.run.status(U32.is_eq(s0, 0), U32.is_eq(s0, 1), U32.is_eq(s0, 2), mm),
                  Cr.Cir.ended.halt(U32.is_eq(s0, 0), U32.is_eq(s0, 1), U32.is_eq(s0, 2), Wa.Wasm.fits(pg2, Cr.Cir.at(nx2), on2), ou2), x, ok, e)))))}
            case Inr{q}:
              (_, q0) = q
              (+N2, q1) = q0
              (+mm, q2) = q1
              (+k, q3) = q2
              (hg, eq) = q3
              Inr{(Nat.add(N1, N2), (mm, (k, (hg, S.steps.then(N1, N2, ts, fns, S.MStep.next{[fr], mem},
                Q.Cfg(X, [T.RL()], 1n, [], loc, [], Wa.Wasm.Memory{pg, lm, gs, m}), S.MStep.done{[1], mm}, pre, eq)))))}
    case Cr.Cir.Out.out_of_memory{}:
      match sp:
        case Inl{q}:
          (+k, r0) = q
          (+N2, p1) = r0
          (+mm, eq) = p1
          Inl{(Nat.add(N1, N2), (mm, (1, (S.steps.then(N1, N2, ts, fns, S.MStep.next{[fr], mem},
            Q.Cfg(X, [T.RL()], 1n, [], loc, [], Wa.Wasm.Memory{pg, lm, gs, m}), S.MStep.done{[1], mm}, pre, eq), e))))}
        case Inr{q}:
          (_, q0) = q
          (+N2, q1) = q0
          (+mm, q2) = q1
          (+k, q3) = q2
          (hg, eq) = q3
          Inr{(Nat.add(N1, N2), (mm, (k, (hg, S.steps.then(N1, N2, ts, fns, S.MStep.next{[fr], mem},
            Q.Cfg(X, [T.RL()], 1n, [], loc, [], Wa.Wasm.Memory{pg, lm, gs, m}), S.MStep.done{[1], mm}, pre, eq)))))}
    case Cr.Cir.Out.trap{}:
      Empty.absurd(RSO(x, gs, ts, fns, fr, mem), ro.bad(x, Wa.Wasm.Outcome.trap{}, hx, z => z, e))
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(RSO(x, gs, ts, fns, fr, mem), ro.bad(x, Wa.Wasm.Outcome.not_done{}, hx, z => z, e))

# the call of run gives the status s0 and the memory mm (c): the host reads
# what the status gives (ok)
def ran.go(+x: Wa.Wasm.Outcome, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +fr: Wa.Wasm.Frame, +mem: Wa.Wasm.Memory,
  +X: Wa.Wasm.Module, +F: Nat, +N2: Nat, +mm: Wa.Wasm.Memory, +s0: U32,
  ok: {Wa.Wasm.run.status(U32.is_eq(s0, 0), U32.is_eq(s0, 1), U32.is_eq(s0, 2), mm) == x : Wa.Wasm.Outcome},
  c: S.EX(j => S.P2({Wa.Wasm.call.go(F, ts, fns, [fr], mem) == Wa.Wasm.Call.done{[s0], mm, j} : Wa.Wasm.Call}, N.Le(j, N2)))) ->
  {Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call.go(F, ts, fns, [fr], mem), X)) == x : Wa.Wasm.Outcome}:
  (+j, r1) = c
  (ec, hj) = r1
  %Equal.sym(Wa.Wasm.Call, Wa.Wasm.call.go(F, ts, fns, [fr], mem), Wa.Wasm.Call.done{[s0], mm, j}, ec) :
    {Wa.Wasm.run.ran(Wa.Wasm.invoked(_, X)) == x : Wa.Wasm.Outcome}
  ok

# the call of run, from a run that ends at the status s0 in N2 steps, with
# fuel F >= N2 (S.run.call)
def ran.of(+x: Wa.Wasm.Outcome, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +fr: Wa.Wasm.Frame, +mem: Wa.Wasm.Memory,
  +X: Wa.Wasm.Module, +F: Nat, +N2: Nat, +mm: Wa.Wasm.Memory, +s0: U32,
  eq: {S.msteps(N2, ts, fns, S.MStep.next{[fr], mem}) == S.MStep.done{[s0], mm} : S.MStep},
  ok: {Wa.Wasm.run.status(U32.is_eq(s0, 0), U32.is_eq(s0, 1), U32.is_eq(s0, 2), mm) == x : Wa.Wasm.Outcome},
  hF: N.Le(N2, F)) -> {Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call.go(F, ts, fns, [fr], mem), X)) == x : Wa.Wasm.Outcome}:
  ran.go(x, ts, fns, fr, mem, X, F, N2, mm, s0, ok, S.run.call(N2, F, ts, fns, [fr], mem, [s0], mm, eq, hF))

# run's start reaches the program's block after N1 steps, where Cir's program is simulated (T.sim.stmt)
def PRD(+n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +p2: U32, +lim: U32, +gs: List<&2, Bool>, +P: Nat, +G: Nat) -> Data:
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +ts = M.mod.with.ts(funcs)
  +fns = M.mod.with.fs(prog, regs, funcs, k)
  +a = Cr.Cir.input.at(k)
  +ad = U32.add(a, len)
  +fst = Cr.Cir.first(k, ad)
  +B2 = IN.B2(cells, i)
  +B3 = IN.B3(cells, i, fst)
  +rg = List.replicate(U32, regs, 0)
  +loc0 = Q.Loc(a, len, 2, fst, 0, 0, 0, 0, rg)
  +X = Cr.Cir.code.stmt(8, [], prog, 0n, [])
  S.EX(N1 => S.P2({S.msteps(N1, ts, fns, S.MStep.next{[PR.pr.fr(prog, regs, k, a, len)], Wa.Wasm.Memory{p2, lim, gs, B2}}) ==
      Q.Cfg(X, [T.RL()], 1n, [], loc0, [], Wa.Wasm.Memory{p2, lim, gs, B3}) : S.MStep},
    T.GPost(Cr.Cir.exec.with(n, funcs, prog, Q.St(rg, Cr.Cir.load(cells, 1, Cr.Cir.Cells.none{}), 0, fst, fst, k, p2, lim, i, [], 0)),
      n, ts, fns, False{}, True{}, 8, [], 1n, regs, X, [T.RL()], [], [T.RL()],
      a, len, loc0, [], p2, lim, gs, B3, P, G)))

# run's run of prog from the program's block, which run's start reaches
# (pre): the relation there (IN.inv0), then the program (T.sim.stmt)
def rs.pre(+n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +p2: U32, +lim: U32, +gs: List<&2, Bool>, +MX: U32, +MD: U32,
  +P: Nat, +G: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +eK: {U32.to_nat(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) == List.length(&2, Cr.Cir.Cell, cells) : Nat},
  +hK: N.Le(2n+List.length(&2, Cr.Cir.Cell, cells), P),
  +eLn: {len == Cr.Wasm.encode.len(Word(8n), i) : U32},
  +eE: {U32.to_nat(U32.add(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len)) == Nat.add(U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), List.length(&2, Word(8n), i)) : Nat},
  +hEP: N.Le(Nat.add(16n, Nat.add(U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), List.length(&2, Word(8n), i))), N.D(4n, P)),
  +hEB: N.Le(Nat.add(U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), List.length(&2, Word(8n), i)), Q.PB(p2)),
  +hlm: N.Le(U32.to_nat(lim), G), +hpl: N.Le(U32.to_nat(p2), U32.to_nat(lim)),
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)),
  pre: PR.PRE(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), prog, regs,
    Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len, p2, lim, gs, IN.B2(cells, i),
    Cr.Cir.first(Cr.Wasm.encode.len(Cr.Cir.Cell, cells), U32.add(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len)), P)) ->
  PRD(n, prog, regs, funcs, cells, i, len, p2, lim, gs, P, G):
  (pre1, pre2) = pre
  (+N1, eq1) = pre1
  (hEF0, hFP) = pre2
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +ts = M.mod.with.ts(funcs)
  +fns = M.mod.with.fs(prog, regs, funcs, k)
  +a = Cr.Cir.input.at(k)
  +L = List.length(&2, Word(8n), i)
  +ad = U32.add(a, len)
  +fst = Cr.Cir.first(k, ad)
  +B3 = IN.B3(cells, i, fst)
  +rg = List.replicate(U32, regs, 0)
  +cl = Cr.Cir.load(cells, 1, Cr.Cir.Cells.none{})
  +hEF = N.le_rw_l(U32.to_nat(ad), Nat.add(U32.to_nat(a), L), N.D(4n, U32.to_nat(fst)), eE, hEF0)
  +hI = IN.inv0(cells, i, len, p2, lim, fst, P, G, W, hW, hP, eK, hK, eLn, hEP, hEB, hEF, hFP, hlm, hpl)
  +sp = T.sim.stmt(n, funcs, ts, fns, MX, MD, builtins.ok(prog, regs, funcs, k), hFS, prog, rg, cl, 0, fst, fst, k, p2, lim, i, [], 0,
    [], regs, P, G, a, len, fst, 0, 0, 0, len.rep(U32, regs, 0), gs, B3, hI, W, hW, hP, hG, ok, hR, hd)
  (N1, (eq1, sp))

# run's run of prog, from the call's frame, with the input of len bytes at
# a in p2 pages: run's start (PR.pr.go), then the program's block (rs.pre)
def rs.run(+n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +p2: U32, +lim: U32, +gs: List<&2, Bool>, +MX: U32, +MD: U32,
  +P: Nat, +G: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +eK: {U32.to_nat(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) == List.length(&2, Cr.Cir.Cell, cells) : Nat},
  +hK: N.Le(2n+List.length(&2, Cr.Cir.Cell, cells), P),
  +eLn: {len == Cr.Wasm.encode.len(Word(8n), i) : U32},
  +eE0: {U32.to_nat(U32.add(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len)) == Nat.add(U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), U32.to_nat(len)) : Nat},
  +eE: {U32.to_nat(U32.add(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len)) == Nat.add(U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), List.length(&2, Word(8n), i)) : Nat},
  +hEP: N.Le(Nat.add(16n, Nat.add(U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), List.length(&2, Word(8n), i))), N.D(4n, P)),
  +hEB: N.Le(Nat.add(U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), List.length(&2, Word(8n), i)), Q.PB(p2)),
  +hp2: {U32.is_lt(0, p2) == True{} : Bool},
  +hlm: N.Le(U32.to_nat(lim), G), +hpl: N.Le(U32.to_nat(p2), U32.to_nat(lim)),
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD))) ->
  PRD(n, prog, regs, funcs, cells, i, len, p2, lim, gs, P, G):
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +ts = M.mod.with.ts(funcs)
  +fns = M.mod.with.fs(prog, regs, funcs, k)
  +a = Cr.Cir.input.at(k)
  +L = List.length(&2, Word(8n), i)
  +ad = U32.add(a, len)
  +hKu = N.le_rw_l(2n+List.length(&2, Cr.Cir.Cell, cells), 2n+U32.to_nat(k), P,
    Equal.cong(Nat, Nat, z => 2n+z, List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), List.length(&2, Cr.Cir.Cell, cells), eK)), hK)
  +hA = N.le_rw_r(U32.to_nat(a), Nat.add(U32.to_nat(a), U32.to_nat(len)), U32.to_nat(ad),
    Equal.sym(Nat, U32.to_nat(ad), Nat.add(U32.to_nat(a), U32.to_nat(len)), eE0), N.le_add_r(U32.to_nat(a), U32.to_nat(len)))
  +hE = N.le_rw_l(Nat.add(16n, Nat.add(U32.to_nat(a), L)), Nat.add(16n, U32.to_nat(ad)), N.D(4n, P),
    Equal.cong(Nat, Nat, z => Nat.add(16n, z), Nat.add(U32.to_nat(a), L), U32.to_nat(ad), Equal.sym(Nat, U32.to_nat(ad), Nat.add(U32.to_nat(a), L), eE)), hEP)
  rs.pre(n, prog, regs, funcs, cells, i, len, p2, lim, gs, MX, MD, P, G, W, hW, hP, hG, eK, hK, eLn, eE, hEP, hEB, hlm, hpl, ok, hFS, hR, hd,
    PR.pr.go(ts, fns, prog, regs, k, a, len, p2, lim, gs, IN.B2(cells, i), P, W, hW, hP, hKu, hA, hE, hp2))

# run's run, from the call's frame, ends as Cir's program does (e), at the status that the host reads as x (rs.out)
def rs.fin(+n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +p2: U32, +lim: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>, +P: Nat, +G: Nat, +hx: is.ro(x),
  e: {Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, Cr.Cir.State{List.replicate(U32, regs, 0), Cr.Cir.load(cells, 1, Cr.Cir.Cells.none{}), 0,
    Cr.Cir.first(Cr.Wasm.encode.len(Cr.Cir.Cell, cells), U32.add(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len)),
    Cr.Cir.first(Cr.Wasm.encode.len(Cr.Cir.Cell, cells), U32.add(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len)),
    Cr.Wasm.encode.len(Cr.Cir.Cell, cells), p2, lim, i, Nil{}, 0})) == x : Wa.Wasm.Outcome},
  prd: PRD(n, prog, regs, funcs, cells, i, len, p2, lim, gs, P, G)) ->
  RSO(x, gs, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    PR.pr.fr(prog, regs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len),
    Wa.Wasm.Memory{p2, lim, gs, IN.B2(cells, i)}):
  (+N1, q) = prd
  (eq1, sp) = q
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +ts = M.mod.with.ts(funcs)
  +fns = M.mod.with.fs(prog, regs, funcs, k)
  +a = Cr.Cir.input.at(k)
  +ad = U32.add(a, len)
  +fst = Cr.Cir.first(k, ad)
  +B2 = IN.B2(cells, i)
  +B3 = IN.B3(cells, i, fst)
  +rg = List.replicate(U32, regs, 0)
  +cl = Cr.Cir.load(cells, 1, Cr.Cir.Cells.none{})
  +loc0 = Q.Loc(a, len, 2, fst, 0, 0, 0, 0, rg)
  +X = Cr.Cir.code.stmt(8, [], prog, 0n, [])
  rs.out(Cr.Cir.exec.with(n, funcs, prog, Q.St(rg, cl, 0, fst, fst, k, p2, lim, i, [], 0)), n, x, ts, fns, regs, X, a, len, loc0,
    p2, lim, gs, B3, P, G, PR.pr.fr(prog, regs, k, a, len), Wa.Wasm.Memory{p2, lim, gs, B2}, N1, hx, eq1, sp, e)

# The host's run (H2)

# the call of alloc gave a (c), and took the answers to g1, in the fuel 41 + N3, of
# which run's run takes N3 (eq3, ok3): the input fits (fin) at a, not -1 (ane)
def host.call(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +lim: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>, +g1: List<&2, Bool>,
  +p2: U32, +N3: Nat, +mm: Wa.Wasm.Memory, +s0: U32,
  eq3: {S.msteps(N3, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    S.MStep.next{[PR.pr.fr(prog, regs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len)], Wa.Wasm.Memory{p2, lim, g1, IN.B2(cells, i)}}) ==
    S.MStep.done{[s0], mm} : S.MStep},
  ok3: {Wa.Wasm.run.status(U32.is_eq(s0, 0), U32.is_eq(s0, 1), U32.is_eq(s0, 2), mm) == x : Wa.Wasm.Outcome},
  ane: {U32.is_eq(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), 4294967295) == False{} : Bool},
  fin: {Wa.Wasm.fits(p2, Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len) == True{} : Bool},
  c: S.EX(j => S.P2({Wa.Wasm.call(Nat.add(41n, N3), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len],
    Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}) ==
    Wa.Wasm.Call.done{[AF.af.a(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))], Wa.Wasm.Memory{p2, lim, g1, IN.B0(cells)}, j} : Wa.Wasm.Call}, N.Le(j, 41n)))) ->
  {Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(41n, N3), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len],
    Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}),
    Cr.Cir.module.with(prog, regs, funcs, cells)), Nat.add(41n, N3), len, i) == x : Wa.Wasm.Outcome}:
  (+j, c1) = c
  (ec, hj) = c1
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +ts = M.mod.with.ts(funcs)
  +fns = M.mod.with.fs(prog, regs, funcs, k)
  +a = Cr.Cir.input.at(k)
  +p0 = Cr.Cir.pages(a)
  +B0 = IN.B0(cells)
  +X = Cr.Cir.module.with(prog, regs, funcs, cells)
  +f = Nat.add(41n, N3)
  +F0 = Nat.sub(f, j)
  +ran = ran.of(x, ts, fns, PR.pr.fr(prog, regs, k, a, len), Wa.Wasm.Memory{p2, lim, g1, IN.B2(cells, i)}, X, F0, N3, mm, s0, eq3, ok3, sub.ge(41n, N3, j, hj))
  %Equal.sym(Wa.Wasm.Call, Wa.Wasm.call(f, ts, fns, 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}),
      Wa.Wasm.Call.done{[AF.af.a(k)], Wa.Wasm.Memory{p2, lim, g1, B0}, j}, ec) :
    {Wa.Wasm.run.alloced(Wa.Wasm.invoked(_, X), f, len, i) == x : Wa.Wasm.Outcome}
  %Equal.sym(Bool, U32.is_eq(a, 4294967295), False{}, ane) :
    {Wa.Wasm.run.alloced.if(_, F0, Wa.Wasm.Instance{X, Wa.Wasm.Memory{p2, lim, g1, B0}}, a, len, i) == x : Wa.Wasm.Outcome}
  %Equal.sym(Bool, Wa.Wasm.fits(p2, a, len), True{}, fin) :
    {Wa.Wasm.run.written(_, F0, Wa.Wasm.Instance{X, Wa.Wasm.Memory{p2, lim, g1, Wa.Wasm.write.bytes(i, a, B0)}}, a, len) == x : Wa.Wasm.Outcome}
  ran

# the call of alloc gave -1 (c): out of memory
def host.neg(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +M0: Wa.Wasm.Memory, +M1: Wa.Wasm.Memory, +F: Nat,
  c: S.EX(j => S.P2({Wa.Wasm.call(F, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], M0) ==
    Wa.Wasm.Call.done{[4294967295], M1, j} : Wa.Wasm.Call}, N.Le(j, 41n)))) ->
  {Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(F, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], M0),
    Cr.Cir.module.with(prog, regs, funcs, cells)), F, len, i) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  (+j, c1) = c
  (ec, hj) = c1
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  %Equal.sym(Wa.Wasm.Call, Wa.Wasm.call(F, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), 1n, Cr.Cir.alloc(k), [len], M0),
      Wa.Wasm.Call.done{[4294967295], M1, j}, ec) :
    {Wa.Wasm.run.alloced(Wa.Wasm.invoked(_, Cr.Cir.module.with(prog, regs, funcs, cells)), F, len, i) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}
  {==}

# alloc gave -1 after an engine's refusal (h): out of memory, with the answer's index
def host.refused(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +lim: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>,
  h: AF.AFR(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    Cr.Wasm.encode.len(Cr.Cir.Cell, cells), len, Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells))) ->
  &f:Nat -> HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(f, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len],
    Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}),
    Cr.Cir.module.with(prog, regs, funcs, cells)), f, len, i)):
  (+N2, h1) = h
  (+k0, h2) = h1
  (hg, h3) = h2
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +ts = M.mod.with.ts(funcs)
  +fns = M.mod.with.fs(prog, regs, funcs, k)
  +p0 = Cr.Cir.pages(Cr.Cir.input.at(k))
  (41n, Inr{(k0, (hg, host.neg(prog, regs, funcs, cells, i, len, Wa.Wasm.Memory{p0, lim, gs, IN.B0(cells)},
    Wa.Wasm.Memory{p0, lim, S.Drop(1n, gs), IN.B0(cells)}, 41n,
    AF.af.done(ts, fns, k, len, Wa.Wasm.Memory{p0, lim, gs, IN.B0(cells)}, 4294967295,
      Wa.Wasm.Memory{p0, lim, S.Drop(1n, gs), IN.B0(cells)}, 41n, N.le_refl(41n), N2, h3))))})

# alloc gave -1 with no refusal (h), as Cir does (e): out of memory
def host.none(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +lim: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>,
  h: S.EX(N2 => S.P2({S.msteps(N2, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    S.MStep.next{[AF.af.fr0(Cr.Wasm.encode.len(Cr.Cir.Cell, cells), len)],
      Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}}) ==
    S.MStep.done{[4294967295], Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}} : S.MStep}, N.Le(N2, 41n))),
  e: {Wa.Wasm.Outcome.out_of_memory{} == x : Wa.Wasm.Outcome}) ->
  &f:Nat -> HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(f, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len],
    Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}),
    Cr.Cir.module.with(prog, regs, funcs, cells)), f, len, i)):
  (+N2, h1) = h
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +ts = M.mod.with.ts(funcs)
  +fns = M.mod.with.fs(prog, regs, funcs, k)
  +p0 = Cr.Cir.pages(Cr.Cir.input.at(k))
  (41n, Inl{Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(41n, ts, fns, 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, IN.B0(cells)}),
    Cr.Cir.module.with(prog, regs, funcs, cells)), 41n, len, i), Wa.Wasm.Outcome.out_of_memory{}, x,
    host.neg(prog, regs, funcs, cells, i, len, Wa.Wasm.Memory{p0, lim, gs, IN.B0(cells)},
      Wa.Wasm.Memory{p0, lim, gs, IN.B0(cells)}, 41n,
      AF.af.done(ts, fns, k, len, Wa.Wasm.Memory{p0, lim, gs, IN.B0(cells)}, 4294967295,
        Wa.Wasm.Memory{p0, lim, gs, IN.B0(cells)}, 41n, N.le_refl(41n), N2, h1)), e)})

# alloc's run gave a in N2 <= 41 steps (h2), and took the answers to those after k0; run's run is rr:
# the fuel is 41 + run's steps; a refusal retains its answer's index
def host.ran(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +lim: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>, +k0: Nat, +p2: U32, +N2: Nat,
  h2: S.P2({S.msteps(N2, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    S.MStep.next{[AF.af.fr0(Cr.Wasm.encode.len(Cr.Cir.Cell, cells), len)],
      Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}}) ==
    S.MStep.done{[AF.af.a(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))], Wa.Wasm.Memory{p2, lim, S.Drop(k0, gs), IN.B0(cells)}} : S.MStep}, N.Le(N2, 41n)),
  ane: {U32.is_eq(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), 4294967295) == False{} : Bool},
  fin: {Wa.Wasm.fits(p2, Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len) == True{} : Bool},
  rr: RSO(x, S.Drop(k0, gs), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    PR.pr.fr(prog, regs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len),
    Wa.Wasm.Memory{p2, lim, S.Drop(k0, gs), IN.B2(cells, i)})) ->
  &f:Nat -> HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(f, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len],
    Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}),
    Cr.Cir.module.with(prog, regs, funcs, cells)), f, len, i)):
  match rr:
    case Inl{r}:
      (+N3, r1) = r
      (+mm, r2) = r1
      (+s0, r3) = r2
      (eq3, ok3) = r3
      +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
      +ts = M.mod.with.ts(funcs)
      +fns = M.mod.with.fs(prog, regs, funcs, k)
      +p0 = Cr.Cir.pages(Cr.Cir.input.at(k))
      (Nat.add(41n, N3), Inl{host.call(prog, regs, funcs, cells, i, len, lim, x, gs, S.Drop(k0, gs), p2, N3, mm, s0, eq3, ok3, ane, fin,
        AF.af.done(ts, fns, k, len, Wa.Wasm.Memory{p0, lim, gs, IN.B0(cells)}, AF.af.a(k),
          Wa.Wasm.Memory{p2, lim, S.Drop(k0, gs), IN.B0(cells)}, Nat.add(41n, N3), N.le_add_r(41n, N3), N2, h2))})
    case Inr{r}:
      (+N3, r1) = r
      (+mm, r2) = r1
      (+k1, r3) = r2
      (hg, eq3) = r3
      +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
      +ts = M.mod.with.ts(funcs)
      +fns = M.mod.with.fs(prog, regs, funcs, k)
      +p0 = Cr.Cir.pages(Cr.Cir.input.at(k))
      (Nat.add(41n, N3), Inr{(Nat.add(k0, k1), (Equal.trans(Maybe<&2, Bool>, List.get(&2, Bool, gs, Nat.add(k0, k1)), List.get(&2, Bool, S.Drop(k0, gs), k1), Some{False{}},
        S.get.add(k0, gs, k1), hg),
        host.call(prog, regs, funcs, cells, i, len, lim, Wa.Wasm.Outcome.out_of_memory{}, gs, S.Drop(k0, gs), p2, N3, mm, 1, eq3, {==}, ane, fin,
          AF.af.done(ts, fns, k, len, Wa.Wasm.Memory{p0, lim, gs, IN.B0(cells)}, AF.af.a(k),
            Wa.Wasm.Memory{p2, lim, S.Drop(k0, gs), IN.B0(cells)}, Nat.add(41n, N3), N.le_add_r(41n, N3), N2, h2))))})

# alloc's call, by what Cir.alloc.pages gives (r), exactly or stopped by an engine's refusal (h); then the input's write
# and run's call
def host.alloced(r: Maybe<&2, U32>, +n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +lim: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>, +MX: U32, +MD: U32,
  +P: Nat, +G: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +eK: {U32.to_nat(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) == List.length(&2, Cr.Cir.Cell, cells) : Nat},
  +hK: N.Le(2n+List.length(&2, Cr.Cir.Cell, cells), P),
  +eA: {U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))) == N.D(4n, 1n+List.length(&2, Cr.Cir.Cell, cells)) : Nat},
  +eLn: {len == Cr.Wasm.encode.len(Word(8n), i) : U32}, +eL: {U32.to_nat(len) == List.length(&2, Word(8n), i) : Nat}, +hlm: N.Le(U32.to_nat(lim), G),
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)), +hx: is.ro(x),
  h: AF.AFS(r, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    Cr.Wasm.encode.len(Cr.Cir.Cell, cells), len, Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)),
  e: {Cr.Cir.result.alloced(r, n, prog, regs, funcs, cells, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), U32.add(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len), lim, i) == x : Wa.Wasm.Outcome}) ->
  &f:Nat -> HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(f, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len],
    Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}),
    Cr.Cir.module.with(prog, regs, funcs, cells)), f, len, i)):
  match r:
    case None{}:
      match h:
        case Inl{h1}:
          host.none(prog, regs, funcs, cells, i, len, lim, x, gs, h1, e)
        case Inr{h1}:
          host.refused(prog, regs, funcs, cells, i, len, lim, x, gs, h1)
    case Some{+p2}:
      match h:
        case Inr{h1}:
          host.refused(prog, regs, funcs, cells, i, len, lim, x, gs, h1)
        case Inl{h1}:
          (+N2, h2) = h1
          (+k0, h3) = h2
          (h4, ff) = h3
          (e1, f1) = ff
          (+e2, f2) = f1
          (e3, e4) = f2
          +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
          +a = Cr.Cir.input.at(k)
          +E = U32.add(a, len)
          +K = List.length(&2, Cr.Cir.Cell, cells)
          +L = List.length(&2, Word(8n), i)
          +A = U32.to_nat(a)
          # the input's end, a + len exactly, 16 + E <= 2^32 = 16 P
          +eE0 = nowrap(a, len, W, hW, e1)
          +eE = Equal.trans(Nat, U32.to_nat(E), Nat.add(A, U32.to_nat(len)), Nat.add(A, L), eE0, Equal.cong(Nat, Nat, z => Nat.add(A, z), U32.to_nat(len), L, eL))
          +hE = e16.of(E, P, W, hW, hP, e2)
          +hEP = N.le_rw_l(Nat.add(16n, U32.to_nat(E)), Nat.add(16n, Nat.add(A, L)), N.D(4n, P), Equal.cong(Nat, Nat, z => Nat.add(16n, z), U32.to_nat(E), Nat.add(A, L), eE), hE)
          # and within the p2 pages
          +h1A = N.le_rw_r(1n, N.D(4n, 1n+K), A, Equal.sym(Nat, A, N.D(4n, 1n+K), eA), Unit{})
          +h1E = N.le_rw_r(1n, Nat.add(A, U32.to_nat(len)), U32.to_nat(E), Equal.sym(Nat, U32.to_nat(E), Nat.add(A, U32.to_nat(len)), eE0),
            N.le_trans(1n, A, Nat.add(A, U32.to_nat(len)), h1A, N.le_add_r(A, U32.to_nat(len))))
          +hpp = N.le_rw_l(U32.to_nat(AF.af.need(k, len)), U32.to_nat(U32.inc(U32.shrn(U32.sub(E, 1), 16n))), U32.to_nat(p2),
            Equal.cong(U32, Nat, z => U32.to_nat(z), AF.af.need(k, len), U32.inc(U32.shrn(U32.sub(E, 1), 16n)), F.inc.add1(U32.shrn(U32.sub(E, 1), 16n))),
            Z.le.of(AF.af.need(k, len), p2, e3))
          +hEB0 = N.le_rw_l(1n+U32.to_nat(U32.sub(E, 1)), U32.to_nat(E), Q.PB(p2), Z.dec.nat(E, h1E),
            A.room.of(U32.sub(E, 1), p2, W, hW, F.w16(W, hW), hpp))
          +hEB = N.le_rw_l(U32.to_nat(E), Nat.add(A, L), Q.PB(p2), eE, hEB0)
          +hp2 = p2.gt0(p2, U32.to_nat(E), h1E, hEB0)
          +hpl = Z.le.of(p2, lim, e4)
          # alloc gave a, not -1, and the input fits
          +ane = ne.max(a, 4294967280, Z.le.to(a, 4294967280, N.le_trans(A, U32.to_nat(E), U32.to_nat(4294967280),
            N.le_rw_r(A, Nat.add(A, U32.to_nat(len)), U32.to_nat(E), Equal.sym(Nat, U32.to_nat(E), Nat.add(A, U32.to_nat(len)), eE0), N.le_add_r(A, U32.to_nat(len))),
            ngt.to(E, 4294967280, e2))), {==})
          +fin = fits.gen(p2, a, len, W, hW, h1A, N.le_rw_l(U32.to_nat(E), Nat.add(A, U32.to_nat(len)), Q.PB(p2), eE0, hEB0), A.pb2.le(p2, lim, G, W, hG, hpl, hlm))
          host.ran(prog, regs, funcs, cells, i, len, lim, x, gs, k0, p2, N2, h4, ane, fin,
            rs.fin(n, prog, regs, funcs, cells, i, len, p2, lim, x, S.Drop(k0, gs), P, G, hx, e,
              rs.run(n, prog, regs, funcs, cells, i, len, p2, lim, S.Drop(k0, gs), MX, MD, P, G, W, hW, hP, hG, eK, hK, eLn, eE0, eE, hEP, hEB, hp2, hlm, hpl, ok, hFS, hR, hd)))

# the input of len bytes, as length32 counts them (lt)
def host.len(+n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +lim: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>, +MX: U32, +MD: U32,
  +P: Nat, +G: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +eK: {U32.to_nat(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) == List.length(&2, Cr.Cir.Cell, cells) : Nat},
  +hK: N.Le(2n+List.length(&2, Cr.Cir.Cell, cells), P),
  +eA: {U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))) == N.D(4n, 1n+List.length(&2, Cr.Cir.Cell, cells)) : Nat}, +hlm: N.Le(U32.to_nat(lim), G),
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)), +hx: is.ro(x),
  +hp0: {U32.is_eq(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), 4294967295) == False{} : Bool},
  +hpl0: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim) == True{} : Bool},
  e: {Cr.Cir.result.alloced(Cr.Cir.alloc.pages(Cr.Wasm.encode.len(Cr.Cir.Cell, cells), len, Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim), n, prog, regs, funcs, cells, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), U32.add(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len), lim, i) ==
    x : Wa.Wasm.Outcome},
  lt: L32.T(i, 0, len)) ->
  &f:Nat -> HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(f, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len],
    Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}),
    Cr.Cir.module.with(prog, regs, funcs, cells)), f, len, i)):
  (el1, el2) = lt
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +L = List.length(&2, Word(8n), i)
  +eL = Equal.trans(Nat, U32.to_nat(len), Nat.add(L, U32.to_nat(0)), L, el2, N.add_zero(L))
  +eLn = Equal.trans(U32, len, Z.incn(L, 0), Cr.Wasm.encode.len(Word(8n), i), el1,
    Equal.trans(U32, Z.incn(L, 0), U32.add(U32.from_nat(L), 0), Cr.Wasm.encode.len(Word(8n), i), Z.incn.add(L, 0),
      Equal.trans(U32, U32.add(U32.from_nat(L), 0), U32.from_nat(L), Cr.Wasm.encode.len(Word(8n), i), Y.U32.add_zero(U32.from_nat(L)),
        Equal.sym(U32, Cr.Wasm.encode.len(Word(8n), i), U32.from_nat(L), enc.from(Word(8n), i)))))
  host.alloced(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), n, prog, regs, funcs, cells, i, len, lim, x, gs, MX, MD, P, G, W, hW, hP, hG,
    eK, hK, eA, eLn, eL, hlm, ok, hFS, hR, hd, hx,
    AF.af.steps(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim, gs, IN.B0(cells), hp0, hpl0), e)

# the input's length, by length32 (ln): none is out of memory, for both
def host.sized(ln: Maybe<&2, U32>, +n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +lim: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>, +MX: U32, +MD: U32,
  +P: Nat, +G: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +eK: {U32.to_nat(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) == List.length(&2, Cr.Cir.Cell, cells) : Nat},
  +hK: N.Le(2n+List.length(&2, Cr.Cir.Cell, cells), P),
  +eA: {U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))) == N.D(4n, 1n+List.length(&2, Cr.Cir.Cell, cells)) : Nat}, +hlm: N.Le(U32.to_nat(lim), G),
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)), +hx: is.ro(x),
  +hp0: {U32.is_eq(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), 4294967295) == False{} : Bool},
  +hpl0: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim) == True{} : Bool},
  eln: {Wa.Wasm.length32(i) == ln : Maybe<&2, U32>},
  e: {Cr.Cir.result.sized(ln, n, prog, regs, funcs, cells, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, i) == x : Wa.Wasm.Outcome}) ->
  &f:Nat -> HO(x, gs, Wa.Wasm.run.sized(ln, f, Wa.Wasm.Instance{Cr.Cir.module.with(prog, regs, funcs, cells), Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}}, i)):
  match ln:
    case None{}:
      (0n, Inl{Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.run.sized(None{}, 0n, Wa.Wasm.Instance{Cr.Cir.module.with(prog, regs, funcs, cells), Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}}, i),
        Wa.Wasm.Outcome.out_of_memory{}, x, {==}, e)})
    case Some{+len}:
      host.len(n, prog, regs, funcs, cells, i, len, lim, x, gs, MX, MD, P, G, W, hW, hP, hG, eK, hK, eA, hlm, ok, hFS, hR, hd, hx, hp0, hpl0, e,
        L32.go(i, 0, len, W, hW, eln))

# the instance of the memory of the module's minimum, with the data segment,
# exports what the host uses (H1): the host's run is that of the input (q)
def host.made(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>,
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +G: Nat, +hG: {N.D(16n, G) == W : Nat}, +eG: {U32.to_nat(65536) == G : Nat},
  +hK1: N.Le(1n+List.length(&2, Cr.Cir.Cell, cells), P),
  +eA: {U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))) == N.D(4n, 1n+List.length(&2, Cr.Cir.Cell, cells)) : Nat},
  q: &f:Nat -> HO(x, gs, Wa.Wasm.run.sized(Wa.Wasm.length32(i), f, Wa.Wasm.Instance{Cr.Cir.module.with(prog, regs, funcs, cells),
    Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536), gs, IN.B0(cells)}}, i))) ->
  &f:Nat -> HO(x, gs, Wa.Wasm.run.made(f, Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of.if(True{}, Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536), gs, Wa.Wasm.Bytes.zero{}}),
    Some{Wa.Wasm.Segment{16, Cr.Cir.bytes(cells)}}, Cr.Cir.module.with(prog, regs, funcs, cells)), i)):
  (+f0, pr0) = q
  +p0 = Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)))
  +lim = Wa.Wasm.min(m, 65536)
  +B0 = IN.B0(cells)
  +X = Cr.Cir.module.with(prog, regs, funcs, cells)
  (f0, {(
    %Equal.sym(Bool, Wa.Wasm.fits.len(p0, 16, Wa.Wasm.length32(Cr.Cir.bytes(cells))), True{}, seg.fits(cells, P, W, hW, hP, G, hG, eG, hK1, eA)) :
      HO(x, gs, Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.made(Wa.Wasm.memory.init.if(_, p0, lim, gs, Wa.Wasm.write.bytes(Cr.Cir.bytes(cells), 16, Wa.Wasm.Bytes.zero{})),
        X), i))
    %Equal.sym(Bool, Wa.Wasm.run.is_host(Wa.Wasm.Instance{X, Wa.Wasm.Memory{p0, lim, gs, B0}}), True{}, is.host(prog, regs, funcs, cells, Wa.Wasm.Memory{p0, lim, gs, B0})) :
      HO(x, gs, Wa.Wasm.run.instance(_, f0, Wa.Wasm.Instance{X, Wa.Wasm.Memory{p0, lim, gs, B0}}, i))
    pr0) : HO(x, gs, Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of.if(True{}, Wa.Wasm.Memory{p0, lim, gs, Wa.Wasm.Bytes.zero{}}),
      Some{Wa.Wasm.Segment{16, Cr.Cir.bytes(cells)}}, X), i))})

# the memory of the module's minimum, when the engine allows that many pages
# (b); then the data segment and the exports (H1)
def host.mem(b: Bool, +n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>, +MX: U32, +MD: U32,
  +P: Nat, +G: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +eK: {U32.to_nat(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) == List.length(&2, Cr.Cir.Cell, cells) : Nat},
  +hK: N.Le(2n+List.length(&2, Cr.Cir.Cell, cells), P), +hK1: N.Le(1n+List.length(&2, Cr.Cir.Cell, cells), P),
  +eA: {U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))) == N.D(4n, 1n+List.length(&2, Cr.Cir.Cell, cells)) : Nat},
  +eG: {U32.to_nat(65536) == G : Nat}, +hlm: N.Le(U32.to_nat(Wa.Wasm.min(m, 65536)), G),
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)), +hx: is.ro(x),
  eb: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), m) == b : Bool},
  e: {Cr.Cir.result.memory(b, n, prog, regs, funcs, cells, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536), i) == x : Wa.Wasm.Outcome}) ->
  &f:Nat -> HO(x, gs, Wa.Wasm.run.made(f, Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of.if(b, Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536), gs, Wa.Wasm.Bytes.zero{}}),
    Some{Wa.Wasm.Segment{16, Cr.Cir.bytes(cells)}}, Cr.Cir.module.with(prog, regs, funcs, cells)), i)):
  match b:
    case False{}:
      (0n, Inl{Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.run.made(0n, Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of.if(False{}, Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536), gs, Wa.Wasm.Bytes.zero{}}),
        Some{Wa.Wasm.Segment{16, Cr.Cir.bytes(cells)}}, Cr.Cir.module.with(prog, regs, funcs, cells)), i), Wa.Wasm.Outcome.out_of_memory{}, x, {==}, e)})
    case True{}:
      +a = Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))
      +p0 = Cr.Cir.pages(a)
      +lim = Wa.Wasm.min(m, 65536)
      +hle = V.pages.le(U32.sub(a, 1))
      host.made(prog, regs, funcs, cells, i, m, x, gs, P, W, hW, hP, G, hG, eG, hK1, eA,
        host.sized(Wa.Wasm.length32(i), n, prog, regs, funcs, cells, i, lim, x, gs, MX, MD, P, G, W, hW, hP, hG, eK, hK, eA, hlm,
          ok, hFS, hR, hd, hx, ne.max(p0, 65536, hle, {==}), le.min(p0, m, eb, hle), {==}, e))

# 1 + K <= M2 < PU = P gives 2 + K <= P; M2 and PU stay variables, so that
# no check compares two closed numbers by counting
def k.lt.p(+K: Nat, +M2: U32, +PU: U32, +P: Nat, h: N.Le(1n+K, U32.to_nat(M2)), hl: {U32.is_lt(M2, PU) == True{} : Bool},
  eP: {U32.to_nat(PU) == P : Nat}) -> N.Le(2n+K, P):
  N.le_trans(2n+K, 1n+U32.to_nat(M2), P, le.ss(1n+K, U32.to_nat(M2), h),
    N.le_rw_r(1n+U32.to_nat(M2), U32.to_nat(PU), P, eP, Z.lt.of(M2, PU, hl)))

# the valid module of prog (with helper functions funcs), instantiated on an
# engine of m pages with the answers gs to its grows: the host gives Cir's
# outcome x (a result, or out of memory), or runs out of memory after an answer
# that refuses a grow
def host.all(+n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>, +MX: U32, +MD: U32,
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)), +hx: is.ro(x),
  e: {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) == x : Wa.Wasm.Outcome}) ->
  &f:Nat -> HO(x, gs, Wa.Wasm.run.made(f, Wa.Wasm.instantiate.valid(True{}, Cr.Cir.module.with(prog, regs, funcs, cells), m, gs), i)):
  +W = Z.H.W(32n)
  +P = N.D(28n, 1n)
  +G = N.D(16n, 1n)
  +hW = {{==} : {W == Z.H.W(32n) : Nat}}
  +hP = pw(W, hW)
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +K = List.length(&2, Cr.Cir.Cell, cells)
  # the book's cells: K < 2^26, so the number k is K, and 2 + K <= P = 2^28
  +hK0 = M.lt_le(K, U32.to_nat(67108864), small)
  +eK = Equal.trans(Nat, U32.to_nat(k), U32.to_nat(U32.from_nat(K)), K, Equal.cong(U32, Nat, z => U32.to_nat(z), k, U32.from_nat(K), enc.from(Cr.Cir.Cell, cells)),
    M.tofrom(K, 67108864, N.weaken(K, U32.to_nat(67108864), hK0)))
  +hK = k.lt.p(K, 67108864, 268435456, P, hK0, {==}, A.lit.P(P, W, hW, hP))
  +hK1 = N.le_trans(1n+K, 2n+K, P, N.le_succ(1n+K, 1n+K, N.le_refl(1n+K)), hK)
  # k + 1 = K + 1, and the input's address is a = 16 (K + 1)
  +ek1 = F.inc.eq(k, K, eK, W, hW, IN.le.P.W(2n+K, P, W, hP, hK))
  +hX0 = N.le_rw_l(2n+K, 1n+U32.to_nat(U32.inc(k)), P,
    Equal.cong(Nat, Nat, z => 1n+z, 1n+K, U32.to_nat(U32.inc(k)), Equal.sym(Nat, U32.to_nat(U32.inc(k)), 1n+K, ek1)), hK)
  +eA = Equal.trans(Nat, U32.to_nat(Cr.Cir.input.at(k)), N.D(4n, U32.to_nat(U32.inc(k))), N.D(4n, 1n+K),
    Q.at.nat(U32.inc(k), P, W, hW, hP, hX0), Equal.cong(Nat, Nat, z => N.D(4n, z), U32.to_nat(U32.inc(k)), 1n+K, ek1))
  +eG = {N.val_65536() : {U32.to_nat(65536) == G : Nat}}
  host.mem(U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m), n, prog, regs, funcs, cells, i, m, x, gs, MX, MD, P, G, W, hW, hP, gw(W, hW),
    eK, hK, hK1, eA, eG, lim.le(m, G, eG), ok, hFS, hR, hd, hx, {==}, e)

# an outcome equal to a host outcome is one, with the same refusal
def ho.rw(+x: Wa.Wasm.Outcome, +gs: List<&2, Bool>, +y: Wa.Wasm.Outcome, +y2: Wa.Wasm.Outcome, e: {y2 == y : Wa.Wasm.Outcome}, q: HO(x, gs, y)) -> HO(x, gs, y2):
  match q:
    case Inl{p}:
      Inl{Equal.trans(Wa.Wasm.Outcome, y2, y, x, e, p)}
    case Inr{r}:
      (+k, r1) = r
      (hg, p) = r1
      Inr{(k, (hg, Equal.trans(Wa.Wasm.Outcome, y2, y, Wa.Wasm.Outcome.out_of_memory{}, e, p)))}

# the bytes of prog's module decode to the module (rd), which is valid (val):
# their run is the instance's (q)
def run.of(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>,
  rd: {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))) == Some{Cr.Cir.module.with(prog, regs, funcs, cells)} : Maybe<&2, Wa.Wasm.Module>},
  val: {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, regs, funcs, cells)) == True{} : Bool},
  q: &f:Nat -> HO(x, gs, Wa.Wasm.run.made(f, Wa.Wasm.instantiate.valid(True{}, Cr.Cir.module.with(prog, regs, funcs, cells), m, gs), i))) ->
  &f:Nat -> HO(x, gs, Wa.Wasm.run(f, Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells)), i, Wa.Wasm.Engine{m, gs})):
  (+f0, pr) = q
  +X = Cr.Cir.module.with(prog, regs, funcs, cells)
  +w = Cr.Wasm.encode(X)
  +rest = {(
    %Equal.sym(Maybe<&2, Wa.Wasm.Module>, Wa.Wasm.decode.module(w), Some{X}, rd) :
      HO(x, gs, Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.decoded(_, m, gs), i))
    %Equal.sym(Wa.Wasm.Made, Wa.Wasm.instantiate.decoded(Some{X}, m, gs), Wa.Wasm.instantiate.valid(Wa.Wasm.valid.module(X), X, m, gs), PH.H.inst.dec(X, m, gs)) :
      HO(x, gs, Wa.Wasm.run.made(f0, _, i))
    %Equal.sym(Bool, Wa.Wasm.valid.module(X), True{}, val) :
      HO(x, gs, Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.valid(_, X, m, gs), i))
    pr) : HO(x, gs, Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.decoded(Wa.Wasm.decode.module(w), m, gs), i))}
  (f0, ho.rw(x, gs, Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.decoded(Wa.Wasm.decode.module(w), m, gs), i), Wa.Wasm.run(f0, w, i, Wa.Wasm.Engine{m, gs}),
    PH.H.run.eq(f0, w, i, m, gs), rest))

# the run of the bytes of prog's module, on an engine with the answers gs: Cir's outcome x (a result, or out of
# memory), or out of memory after a refusal
def run.all(+n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>, +MX: U32, +MD: U32,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)), +hx: is.ro(x),
  rd: {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))) == Some{Cr.Cir.module.with(prog, regs, funcs, cells)} : Maybe<&2, Wa.Wasm.Module>},
  val: {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, regs, funcs, cells)) == True{} : Bool},
  e: {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) == x : Wa.Wasm.Outcome}) ->
  &f:Nat -> HO(x, gs, Wa.Wasm.run(f, Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells)), i, Wa.Wasm.Engine{m, gs})):
  run.of(prog, regs, funcs, cells, i, m, x, gs, rd, val, host.all(n, prog, regs, funcs, cells, i, m, x, gs, MX, MD, small, ok, hFS, hR, hd, hx, e))

# The host's run that does not end (H6)
# --------------------------------------
#
# When Cir's program is out of fuel n, the host's run in a fuel F, with 41 <= F <= n, is out of fuel, or out of
# memory after an engine's refusal: each unit of Cir's fuel costs a step of run (T.GPost, H6), and alloc takes
# at most 41 of the F steps.

# an outcome that is out of fuel
def is.ndo(y: Wa.Wasm.Outcome) -> Data:
  match y:
    case Wa.Wasm.Outcome.not_done{}:
      Unit
    case _:
      Empty

# an outcome equal to not_done is out of fuel
def ndo.is(y: Wa.Wasm.Outcome, e: {y == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome}) -> is.ndo(y):
  %Equal.sym(Wa.Wasm.Outcome, y, Wa.Wasm.Outcome.not_done{}, e) : is.ndo(_)
  Unit{}

# a status and an output never give an outcome that is out of fuel
def halt.nnd(zero: Bool, one: Bool, two: Bool, fits: Bool, out: List<&2, Word(8n)>,
  e: {Cr.Cir.ended.halt(zero, one, two, fits, out) == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome}) -> Empty:
  match zero one two:
    case True{} _ _:
      match fits:
        case True{}:
          ndo.is(Wa.Wasm.Outcome.result{List.reverse(&2, Word(8n), out)}, e)
        case False{}:
          ndo.is(Wa.Wasm.Outcome.trap{}, e)
    case False{} True{} _:
      ndo.is(Wa.Wasm.Outcome.out_of_memory{}, e)
    case False{} False{} True{}:
      ndo.is(Wa.Wasm.Outcome.no_result{}, e)
    case False{} False{} False{}:
      ndo.is(Wa.Wasm.Outcome.trap{}, e)

# a run of Cir's program that ends out of fuel (e) is out of fuel
def ended.nd(oc: Cr.Cir.Out, e: {Cr.Cir.ended(oc) == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome}) -> {oc == Cr.Cir.Out.not_done{} : Cr.Cir.Out}:
  match oc:
    case Cr.Cir.Out.next{+st}:
      Empty.absurd({Cr.Cir.Out.next{st} == Cr.Cir.Out.not_done{} : Cr.Cir.Out}, ndo.is(Wa.Wasm.Outcome.no_result{}, e))
    case Cr.Cir.Out.br{+bk, +st}:
      Empty.absurd({Cr.Cir.Out.br{bk, st} == Cr.Cir.Out.not_done{} : Cr.Cir.Out}, ndo.is(Wa.Wasm.Outcome.trap{}, e))
    case Cr.Cir.Out.halt{+s0, st2}:
      match st2:
        case Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          Empty.absurd({Cr.Cir.Out.halt{s0, Cr.Cir.State{rg2, cl2, fr2, nx2, fi2, im2, pg2, lm2, inp2, ou2, on2}} == Cr.Cir.Out.not_done{} : Cr.Cir.Out},
            halt.nnd(U32.is_eq(s0, 0), U32.is_eq(s0, 1), U32.is_eq(s0, 2), Wa.Wasm.fits(pg2, Cr.Cir.at(nx2), on2), ou2, e))
    case Cr.Cir.Out.out_of_memory{}:
      Empty.absurd({Cr.Cir.Out.out_of_memory{} == Cr.Cir.Out.not_done{} : Cr.Cir.Out}, ndo.is(Wa.Wasm.Outcome.out_of_memory{}, e))
    case Cr.Cir.Out.trap{}:
      Empty.absurd({Cr.Cir.Out.trap{} == Cr.Cir.Out.not_done{} : Cr.Cir.Out}, ndo.is(Wa.Wasm.Outcome.trap{}, e))
    case Cr.Cir.Out.not_done{}:
      {==}

# an outcome that Cir can give: anything but unsupported
def is.cir(y: Wa.Wasm.Outcome) -> Data:
  match y:
    case Wa.Wasm.Outcome.unsupported{}:
      Empty
    case _:
      Unit

# a status and an output give an outcome that is not unsupported
def halt.cir(zero: Bool, one: Bool, two: Bool, fits: Bool, out: List<&2, Word(8n)>) -> is.cir(Cr.Cir.ended.halt(zero, one, two, fits, out)):
  match zero one two:
    case True{} _ _:
      match fits:
        case True{}:
          Unit{}
        case False{}:
          Unit{}
    case False{} True{} _:
      Unit{}
    case False{} False{} True{}:
      Unit{}
    case False{} False{} False{}:
      Unit{}

# how a run of Cir's program ends is not unsupported
def ended.cir(oc: Cr.Cir.Out) -> is.cir(Cr.Cir.ended(oc)):
  match oc:
    case Cr.Cir.Out.next{_}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.halt{+s0, st2}:
      match st2:
        case Cr.Cir.State{+rg2, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +inp2, +ou2, +on2}:
          halt.cir(U32.is_eq(s0, 0), U32.is_eq(s0, 1), U32.is_eq(s0, 2), Wa.Wasm.fits(pg2, Cr.Cir.at(nx2), on2), ou2)
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def result.alloced.cir(r: Maybe<&2, U32>, fuel: Nat, prog: Cr.Cir.Stmt, +regs: Nat, funcs: List<&2, Cr.Cir.Func>, cells: List<&2, Cr.Cir.Cell>,
  +k: U32, +end: U32, +lim: U32, i: List<&2, Word(8n)>) -> is.cir(Cr.Cir.result.alloced(r, fuel, prog, regs, funcs, cells, k, end, lim, i)):
  match r:
    case None{}:
      Unit{}
    case Some{+p}:
      ended.cir(Cr.Cir.exec.with(fuel, funcs, prog, Cr.Cir.State{List.replicate(U32, regs, 0), Cr.Cir.load(cells, 1, Cr.Cir.Cells.none{}), 0,
        Cr.Cir.first(k, end), Cr.Cir.first(k, end), k, p, lim, i, Nil{}, 0}))

def result.sized.cir(ln: Maybe<&2, U32>, fuel: Nat, prog: Cr.Cir.Stmt, +regs: Nat, funcs: List<&2, Cr.Cir.Func>, cells: List<&2, Cr.Cir.Cell>,
  +k: U32, +p: U32, +lim: U32, +i: List<&2, Word(8n)>) -> is.cir(Cr.Cir.result.sized(ln, fuel, prog, regs, funcs, cells, k, p, lim, i)):
  match ln:
    case None{}:
      Unit{}
    case Some{+len}:
      result.alloced.cir(Cr.Cir.alloc.pages(k, len, p, lim), fuel, prog, regs, funcs, cells, k, U32.add(Cr.Cir.input.at(k), len), lim, i)

def result.memory.cir(ok: Bool, fuel: Nat, prog: Cr.Cir.Stmt, +regs: Nat, funcs: List<&2, Cr.Cir.Func>, cells: List<&2, Cr.Cir.Cell>,
  +k: U32, +p: U32, +lim: U32, +i: List<&2, Word(8n)>) -> is.cir(Cr.Cir.result.memory(ok, fuel, prog, regs, funcs, cells, k, p, lim, i)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      result.sized.cir(Wa.Wasm.length32(i), fuel, prog, regs, funcs, cells, k, p, lim, i)

# what Cir gives is not unsupported
def result.cir(fuel: Nat, prog: Cr.Cir.Stmt, +regs: Nat, funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32) ->
  is.cir(Cr.Cir.result.with(fuel, prog, regs, funcs, cells, i, m)):
  result.memory.cir(U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), m), fuel, prog, regs, funcs, cells,
    Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536), i)

# a - b <= a
def sub.le(a: Nat, b: Nat) -> N.Le(Nat.sub(a, b), a):
  match a b:
    case _ 0n:
      N.le_rw_l(a, Nat.sub(a, 0n), a, Equal.sym(Nat, Nat.sub(a, 0n), a, Q.sub0(a)), N.le_refl(a))
    case 0n 1n+q:
      N.le_refl(0n)
    case 1n+(+d) 1n+(+q):
      N.le_trans(Nat.sub(d, q), d, 1n+d, sub.le(d, q), N.le_succ(d, d, N.le_refl(d)))

# the answers left after k0 grows: a refusal among them is a refusal among the answers
def ho.drop(+k0: Nat, +gs: List<&2, Bool>, +x: Wa.Wasm.Outcome, +y: Wa.Wasm.Outcome, q: HO(x, S.Drop(k0, gs), y)) -> HO(x, gs, y):
  match q:
    case Inl{e}:
      Inl{e}
    case Inr{r}:
      (+k, r1) = r
      (hg, eq) = r1
      Inr{(Nat.add(k0, k), (Equal.trans(Maybe<&2, Bool>, List.get(&2, Bool, gs, Nat.add(k0, k)), List.get(&2, Bool, S.Drop(k0, gs), k), Some{False{}},
        S.get.add(k0, gs, k), hg), eq))}

# the call of a run that reaches the status [1] in the memory mm (dd), after the refusal hg of an answer: out of fuel,
# or out of memory
def rs.nd.dich(+gs: List<&2, Bool>, +F0: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +fr: Wa.Wasm.Frame,
  +mem: Wa.Wasm.Memory, +md: Wa.Wasm.Module, +k: Nat,
  hg: {List.get(&2, Bool, gs, k) == Some{False{}} : Maybe<&2, Bool>}, -mm: Wa.Wasm.Memory,
  dd: S.DICH(Wa.Wasm.call.go(F0, ts, fns, [fr], mem), mm)) ->
  HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call.go(F0, ts, fns, [fr], mem), md))):
  match dd:
    case Inl{ec}:
      Inl{(%Equal.sym(Wa.Wasm.Call, Wa.Wasm.call.go(F0, ts, fns, [fr], mem), Wa.Wasm.Call.not_done{}, ec) :
        {Wa.Wasm.run.ran(Wa.Wasm.invoked(_, md)) == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome}; {==})}
    case Inr{r}:
      (+j, ec) = r
      Inr{(k, (hg, (%Equal.sym(Wa.Wasm.Call, Wa.Wasm.call.go(F0, ts, fns, [fr], mem), Wa.Wasm.Call.done{[1], mm, j}, ec) :
        {Wa.Wasm.run.ran(Wa.Wasm.invoked(_, md)) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}; {==})))}

# the call of run, in a fuel F0 <= n, from the frame fr, which reaches the program's block after N1 steps (pre), when
# Cir's program is out of fuel n (sp): out of fuel, or out of memory after a refusal
def rs.nd.go(+n: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +fr: Wa.Wasm.Frame, +mem: Wa.Wasm.Memory,
  +md: Wa.Wasm.Module, +R: Nat, +X: List<&2, Wa.Wasm.Instr>, +a: U32, +len: U32, +loc: List<&2, U32>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes, +P: Nat, +G: Nat, +N1: Nat,
  +F0: Nat, hF: N.Le(F0, n),
  pre: {S.msteps(N1, ts, fns, S.MStep.next{[fr], mem}) == Q.Cfg(X, [T.RL()], 1n, [], loc, [], Wa.Wasm.Memory{pg, lm, gs, m}) : S.MStep},
  sp: T.GPost(Cr.Cir.Out.not_done{}, n, ts, fns, False{}, True{}, 8, [], 1n, R, X, [T.RL()], [], [T.RL()], a, len, loc, [], pg, lm, gs, m, P, G)) ->
  HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call.go(F0, ts, fns, [fr], mem), md))):
  match sp:
    case Inl{q}:
      (+k, p) = q
      +ec = S.call.nd(F0, Nat.add(N1, n), ts, fns, [fr], mem, N.le_trans(F0, n, Nat.add(N1, n), hF, N.le_add_l(N1, n)),
        S.next.then(N1, n, ts, fns, S.MStep.next{[fr], mem}, Q.Cfg(X, [T.RL()], 1n, [], loc, [], Wa.Wasm.Memory{pg, lm, gs, m}), pre, p))
      Inl{(%Equal.sym(Wa.Wasm.Call, Wa.Wasm.call.go(F0, ts, fns, [fr], mem), Wa.Wasm.Call.not_done{}, ec) :
        {Wa.Wasm.run.ran(Wa.Wasm.invoked(_, md)) == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome}; {==})}
    case Inr{q}:
      (_, q0) = q
      (+N2, q1) = q0
      (+mm, q2) = q1
      (+k, q3) = q2
      (hg, eq) = q3
      rs.nd.dich(gs, F0, ts, fns, fr, mem, md, k, hg, mm, S.call.dich(F0, Nat.add(N1, N2), ts, fns, [fr], mem, mm,
        S.steps.then(N1, N2, ts, fns, S.MStep.next{[fr], mem}, Q.Cfg(X, [T.RL()], 1n, [], loc, [], Wa.Wasm.Memory{pg, lm, gs, m}), S.MStep.done{[1], mm}, pre, eq)))

# the call of run from run's start, in a fuel F0 <= n, when Cir's program is out of fuel n (e)
def rs.nd.fin(+n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +p2: U32, +lim: U32, +gs: List<&2, Bool>, +P: Nat, +G: Nat, +F0: Nat, hF: N.Le(F0, n),
  e: {Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, Cr.Cir.State{List.replicate(U32, regs, 0), Cr.Cir.load(cells, 1, Cr.Cir.Cells.none{}), 0,
    Cr.Cir.first(Cr.Wasm.encode.len(Cr.Cir.Cell, cells), U32.add(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len)),
    Cr.Cir.first(Cr.Wasm.encode.len(Cr.Cir.Cell, cells), U32.add(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len)),
    Cr.Wasm.encode.len(Cr.Cir.Cell, cells), p2, lim, i, Nil{}, 0})) == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome},
  prd: PRD(n, prog, regs, funcs, cells, i, len, p2, lim, gs, P, G)) ->
  HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call.go(F0, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    [PR.pr.fr(prog, regs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len)], Wa.Wasm.Memory{p2, lim, gs, IN.B2(cells, i)}),
    Cr.Cir.module.with(prog, regs, funcs, cells)))):
  (+N1, q) = prd
  (eq1, sp) = q
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +ts = M.mod.with.ts(funcs)
  +fns = M.mod.with.fs(prog, regs, funcs, k)
  +a = Cr.Cir.input.at(k)
  +ad = U32.add(a, len)
  +fst = Cr.Cir.first(k, ad)
  +B2 = IN.B2(cells, i)
  +B3 = IN.B3(cells, i, fst)
  +rg = List.replicate(U32, regs, 0)
  +cl = Cr.Cir.load(cells, 1, Cr.Cir.Cells.none{})
  +loc0 = Q.Loc(a, len, 2, fst, 0, 0, 0, 0, rg)
  +X = Cr.Cir.code.stmt(8, [], prog, 0n, [])
  rs.nd.go(n, ts, fns, PR.pr.fr(prog, regs, k, a, len), Wa.Wasm.Memory{p2, lim, gs, B2}, Cr.Cir.module.with(prog, regs, funcs, cells),
    regs, X, a, len, loc0, p2, lim, gs, B3, P, G, N1, F0, hF, eq1,
    (%ended.nd(Cr.Cir.exec.with(n, funcs, prog, Q.St(rg, cl, 0, fst, fst, k, p2, lim, i, [], 0)), e) :
      T.GPost(_, n, ts, fns, False{}, True{}, 8, [], 1n, regs, X, [T.RL()], [], [T.RL()], a, len, loc0, [], p2, lim, gs, B3, P, G); sp))

# the call of alloc gave a (c) in F >= 41 steps, and took the answers to g1: run's call has the fuel F - j <= n; out of
# fuel, or out of memory after a refusal (rr)
def host.call.nd(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +lim: U32, +gs: List<&2, Bool>, +g1: List<&2, Bool>, +p2: U32, +n: Nat, +F: Nat, hF: N.Le(F, n),
  rr: @F0: Nat -> N.Le(F0, n) -> HO(Wa.Wasm.Outcome.not_done{}, g1, Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call.go(F0, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    [PR.pr.fr(prog, regs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len)], Wa.Wasm.Memory{p2, lim, g1, IN.B2(cells, i)}),
    Cr.Cir.module.with(prog, regs, funcs, cells)))),
  ane: {U32.is_eq(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), 4294967295) == False{} : Bool},
  fin: {Wa.Wasm.fits(p2, Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len) == True{} : Bool},
  c: S.EX(j => S.P2({Wa.Wasm.call(F, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len],
    Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}) ==
    Wa.Wasm.Call.done{[AF.af.a(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))], Wa.Wasm.Memory{p2, lim, g1, IN.B0(cells)}, j} : Wa.Wasm.Call}, N.Le(j, 41n)))) ->
  HO(Wa.Wasm.Outcome.not_done{}, g1, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(F, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len],
    Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}),
    Cr.Cir.module.with(prog, regs, funcs, cells)), F, len, i)):
  (+j, c1) = c
  (ec, hj) = c1
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +ts = M.mod.with.ts(funcs)
  +fns = M.mod.with.fs(prog, regs, funcs, k)
  +a = Cr.Cir.input.at(k)
  +p0 = Cr.Cir.pages(a)
  +B0 = IN.B0(cells)
  +X = Cr.Cir.module.with(prog, regs, funcs, cells)
  +ran = rr(Nat.sub(F, j), N.le_trans(Nat.sub(F, j), F, n, sub.le(F, j), hF))
  %Equal.sym(Wa.Wasm.Call, Wa.Wasm.call(F, ts, fns, 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, B0}),
      Wa.Wasm.Call.done{[AF.af.a(k)], Wa.Wasm.Memory{p2, lim, g1, B0}, j}, ec) :
    HO(Wa.Wasm.Outcome.not_done{}, g1, Wa.Wasm.run.alloced(Wa.Wasm.invoked(_, X), F, len, i))
  %Equal.sym(Bool, U32.is_eq(a, 4294967295), False{}, ane) :
    HO(Wa.Wasm.Outcome.not_done{}, g1, Wa.Wasm.run.alloced.if(_, Nat.sub(F, j), Wa.Wasm.Instance{X, Wa.Wasm.Memory{p2, lim, g1, B0}}, a, len, i))
  %Equal.sym(Bool, Wa.Wasm.fits(p2, a, len), True{}, fin) :
    HO(Wa.Wasm.Outcome.not_done{}, g1, Wa.Wasm.run.written(_, Nat.sub(F, j), Wa.Wasm.Instance{X, Wa.Wasm.Memory{p2, lim, g1, Wa.Wasm.write.bytes(i, a, B0)}}, a, len))
  ran

# alloc gave -1 after an engine's refusal (h), in a fuel F >= 41: out of memory, with the answer's index
def host.refused.nd(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +lim: U32, +gs: List<&2, Bool>, +F: Nat, h41: N.Le(41n, F),
  h: AF.AFR(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    Cr.Wasm.encode.len(Cr.Cir.Cell, cells), len, Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells))) ->
  HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(F, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len],
    Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}),
    Cr.Cir.module.with(prog, regs, funcs, cells)), F, len, i)):
  (+N2, h1) = h
  (+k0, h2) = h1
  (hg, h3) = h2
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +ts = M.mod.with.ts(funcs)
  +fns = M.mod.with.fs(prog, regs, funcs, k)
  +p0 = Cr.Cir.pages(Cr.Cir.input.at(k))
  Inr{(k0, (hg, host.neg(prog, regs, funcs, cells, i, len, Wa.Wasm.Memory{p0, lim, gs, IN.B0(cells)},
    Wa.Wasm.Memory{p0, lim, S.Drop(1n, gs), IN.B0(cells)}, F,
    AF.af.done(ts, fns, k, len, Wa.Wasm.Memory{p0, lim, gs, IN.B0(cells)}, 4294967295,
      Wa.Wasm.Memory{p0, lim, S.Drop(1n, gs), IN.B0(cells)}, F, h41, N2, h3))))}

# alloc's call, by what Cir.alloc.pages gives (r), exactly or stopped by an engine's refusal (h); then the input's write
# and run's call, in a fuel F, when Cir's program is out of fuel n (e)
def host.alloced.nd(r: Maybe<&2, U32>, +n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +lim: U32, +gs: List<&2, Bool>, +MX: U32, +MD: U32,
  +P: Nat, +G: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +eK: {U32.to_nat(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) == List.length(&2, Cr.Cir.Cell, cells) : Nat},
  +hK: N.Le(2n+List.length(&2, Cr.Cir.Cell, cells), P),
  +eA: {U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))) == N.D(4n, 1n+List.length(&2, Cr.Cir.Cell, cells)) : Nat},
  +eLn: {len == Cr.Wasm.encode.len(Word(8n), i) : U32}, +eL: {U32.to_nat(len) == List.length(&2, Word(8n), i) : Nat}, +hlm: N.Le(U32.to_nat(lim), G),
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)),
  +F: Nat, h41: N.Le(41n, F), hF: N.Le(F, n),
  h: AF.AFS(r, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    Cr.Wasm.encode.len(Cr.Cir.Cell, cells), len, Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)),
  e: {Cr.Cir.result.alloced(r, n, prog, regs, funcs, cells, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), U32.add(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len), lim, i) == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome}) ->
  HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(F, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len],
    Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}),
    Cr.Cir.module.with(prog, regs, funcs, cells)), F, len, i)):
  match r:
    case None{}:
      match h:
        case Inl{h1}:
          Empty.absurd(HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(F, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
            1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len],
            Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}),
            Cr.Cir.module.with(prog, regs, funcs, cells)), F, len, i)), ndo.is(Wa.Wasm.Outcome.out_of_memory{}, e))
        case Inr{h1}:
          host.refused.nd(prog, regs, funcs, cells, i, len, lim, gs, F, h41, h1)
    case Some{+p2}:
      match h:
        case Inr{h1}:
          host.refused.nd(prog, regs, funcs, cells, i, len, lim, gs, F, h41, h1)
        case Inl{h1}:
          (+N2, h2) = h1
          (+k0, h3) = h2
          (h4, ff) = h3
          (e1, f1) = ff
          (+e2, f2) = f1
          (e3, e4) = f2
          +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
          +ts = M.mod.with.ts(funcs)
          +fns = M.mod.with.fs(prog, regs, funcs, k)
          +a = Cr.Cir.input.at(k)
          +E = U32.add(a, len)
          +K = List.length(&2, Cr.Cir.Cell, cells)
          +L = List.length(&2, Word(8n), i)
          +A = U32.to_nat(a)
          # the input's end, a + len exactly, 16 + E <= 2^32 = 16 P
          +eE0 = nowrap(a, len, W, hW, e1)
          +eE = Equal.trans(Nat, U32.to_nat(E), Nat.add(A, U32.to_nat(len)), Nat.add(A, L), eE0, Equal.cong(Nat, Nat, z => Nat.add(A, z), U32.to_nat(len), L, eL))
          +hE = e16.of(E, P, W, hW, hP, e2)
          +hEP = N.le_rw_l(Nat.add(16n, U32.to_nat(E)), Nat.add(16n, Nat.add(A, L)), N.D(4n, P), Equal.cong(Nat, Nat, z => Nat.add(16n, z), U32.to_nat(E), Nat.add(A, L), eE), hE)
          # and within the p2 pages
          +h1A = N.le_rw_r(1n, N.D(4n, 1n+K), A, Equal.sym(Nat, A, N.D(4n, 1n+K), eA), Unit{})
          +h1E = N.le_rw_r(1n, Nat.add(A, U32.to_nat(len)), U32.to_nat(E), Equal.sym(Nat, U32.to_nat(E), Nat.add(A, U32.to_nat(len)), eE0),
            N.le_trans(1n, A, Nat.add(A, U32.to_nat(len)), h1A, N.le_add_r(A, U32.to_nat(len))))
          +hpp = N.le_rw_l(U32.to_nat(AF.af.need(k, len)), U32.to_nat(U32.inc(U32.shrn(U32.sub(E, 1), 16n))), U32.to_nat(p2),
            Equal.cong(U32, Nat, z => U32.to_nat(z), AF.af.need(k, len), U32.inc(U32.shrn(U32.sub(E, 1), 16n)), F.inc.add1(U32.shrn(U32.sub(E, 1), 16n))),
            Z.le.of(AF.af.need(k, len), p2, e3))
          +hEB0 = N.le_rw_l(1n+U32.to_nat(U32.sub(E, 1)), U32.to_nat(E), Q.PB(p2), Z.dec.nat(E, h1E),
            A.room.of(U32.sub(E, 1), p2, W, hW, F.w16(W, hW), hpp))
          +hEB = N.le_rw_l(U32.to_nat(E), Nat.add(A, L), Q.PB(p2), eE, hEB0)
          +hp2 = p2.gt0(p2, U32.to_nat(E), h1E, hEB0)
          +hpl = Z.le.of(p2, lim, e4)
          # alloc gave a, not -1, and the input fits
          +ane = ne.max(a, 4294967280, Z.le.to(a, 4294967280, N.le_trans(A, U32.to_nat(E), U32.to_nat(4294967280),
            N.le_rw_r(A, Nat.add(A, U32.to_nat(len)), U32.to_nat(E), Equal.sym(Nat, U32.to_nat(E), Nat.add(A, U32.to_nat(len)), eE0), N.le_add_r(A, U32.to_nat(len))),
            ngt.to(E, 4294967280, e2))), {==})
          +fin = fits.gen(p2, a, len, W, hW, h1A, N.le_rw_l(U32.to_nat(E), Nat.add(A, U32.to_nat(len)), Q.PB(p2), eE0, hEB0), A.pb2.le(p2, lim, G, W, hG, hpl, hlm))
          ho.drop(k0, gs, Wa.Wasm.Outcome.not_done{}, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(F, ts, fns, 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{Cr.Cir.pages(a), lim, gs, IN.B0(cells)}),
            Cr.Cir.module.with(prog, regs, funcs, cells)), F, len, i),
            host.call.nd(prog, regs, funcs, cells, i, len, lim, gs, S.Drop(k0, gs), p2, n, F, hF,
              F0 => hF0 => rs.nd.fin(n, prog, regs, funcs, cells, i, len, p2, lim, S.Drop(k0, gs), P, G, F0, hF0, e,
                rs.run(n, prog, regs, funcs, cells, i, len, p2, lim, S.Drop(k0, gs), MX, MD, P, G, W, hW, hP, hG, eK, hK, eLn, eE0, eE, hEP, hEB, hp2, hlm, hpl, ok, hFS, hR, hd)),
              ane, fin, AF.af.done(ts, fns, k, len, Wa.Wasm.Memory{Cr.Cir.pages(a), lim, gs, IN.B0(cells)}, AF.af.a(k), Wa.Wasm.Memory{p2, lim, S.Drop(k0, gs), IN.B0(cells)}, F, h41, N2, h4)))

# the input of len bytes, as length32 counts them (lt), when Cir's program is out of fuel n (e)
def host.len.nd(+n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +lim: U32, +gs: List<&2, Bool>, +MX: U32, +MD: U32,
  +P: Nat, +G: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +eK: {U32.to_nat(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) == List.length(&2, Cr.Cir.Cell, cells) : Nat},
  +hK: N.Le(2n+List.length(&2, Cr.Cir.Cell, cells), P),
  +eA: {U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))) == N.D(4n, 1n+List.length(&2, Cr.Cir.Cell, cells)) : Nat}, +hlm: N.Le(U32.to_nat(lim), G),
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)),
  +F: Nat, h41: N.Le(41n, F), hF: N.Le(F, n),
  +hp0: {U32.is_eq(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), 4294967295) == False{} : Bool},
  +hpl0: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim) == True{} : Bool},
  e: {Cr.Cir.result.alloced(Cr.Cir.alloc.pages(Cr.Wasm.encode.len(Cr.Cir.Cell, cells), len, Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim), n, prog, regs, funcs, cells, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), U32.add(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len), lim, i) ==
    Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome},
  lt: L32.T(i, 0, len)) ->
  HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(F, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len],
    Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}),
    Cr.Cir.module.with(prog, regs, funcs, cells)), F, len, i)):
  (el1, el2) = lt
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +L = List.length(&2, Word(8n), i)
  +eL = Equal.trans(Nat, U32.to_nat(len), Nat.add(L, U32.to_nat(0)), L, el2, N.add_zero(L))
  +eLn = Equal.trans(U32, len, Z.incn(L, 0), Cr.Wasm.encode.len(Word(8n), i), el1,
    Equal.trans(U32, Z.incn(L, 0), U32.add(U32.from_nat(L), 0), Cr.Wasm.encode.len(Word(8n), i), Z.incn.add(L, 0),
      Equal.trans(U32, U32.add(U32.from_nat(L), 0), U32.from_nat(L), Cr.Wasm.encode.len(Word(8n), i), Y.U32.add_zero(U32.from_nat(L)),
        Equal.sym(U32, Cr.Wasm.encode.len(Word(8n), i), U32.from_nat(L), enc.from(Word(8n), i)))))
  host.alloced.nd(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), n, prog, regs, funcs, cells, i, len, lim, gs, MX, MD, P, G, W, hW, hP, hG,
    eK, hK, eA, eLn, eL, hlm, ok, hFS, hR, hd, F, h41, hF,
    AF.af.steps(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim, gs, IN.B0(cells), hp0, hpl0), e)

# the input's length, by length32 (ln): none is out of memory, which Cir's program that is out of fuel (e) is not
def host.sized.nd(ln: Maybe<&2, U32>, +n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +lim: U32, +gs: List<&2, Bool>, +MX: U32, +MD: U32,
  +P: Nat, +G: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +eK: {U32.to_nat(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) == List.length(&2, Cr.Cir.Cell, cells) : Nat},
  +hK: N.Le(2n+List.length(&2, Cr.Cir.Cell, cells), P),
  +eA: {U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))) == N.D(4n, 1n+List.length(&2, Cr.Cir.Cell, cells)) : Nat}, +hlm: N.Le(U32.to_nat(lim), G),
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)),
  +F: Nat, h41: N.Le(41n, F), hF: N.Le(F, n),
  +hp0: {U32.is_eq(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), 4294967295) == False{} : Bool},
  +hpl0: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim) == True{} : Bool},
  eln: {Wa.Wasm.length32(i) == ln : Maybe<&2, U32>},
  e: {Cr.Cir.result.sized(ln, n, prog, regs, funcs, cells, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, i) == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome}) ->
  HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.sized(ln, F, Wa.Wasm.Instance{Cr.Cir.module.with(prog, regs, funcs, cells), Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}}, i)):
  match ln:
    case None{}:
      Empty.absurd(HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.sized(None{}, F, Wa.Wasm.Instance{Cr.Cir.module.with(prog, regs, funcs, cells), Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), lim, gs, IN.B0(cells)}}, i)),
        ndo.is(Wa.Wasm.Outcome.out_of_memory{}, e))
    case Some{+len}:
      host.len.nd(n, prog, regs, funcs, cells, i, len, lim, gs, MX, MD, P, G, W, hW, hP, hG, eK, hK, eA, hlm, ok, hFS, hR, hd, F, h41, hF, hp0, hpl0, e,
        L32.go(i, 0, len, W, hW, eln))

# the instance of the memory of the module's minimum, with the data segment, exports what the host uses (H1): the
# host's run is that of the input (q)
def host.made.nd(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +G: Nat, +hG: {N.D(16n, G) == W : Nat}, +eG: {U32.to_nat(65536) == G : Nat},
  +hK1: N.Le(1n+List.length(&2, Cr.Cir.Cell, cells), P),
  +eA: {U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))) == N.D(4n, 1n+List.length(&2, Cr.Cir.Cell, cells)) : Nat}, +F: Nat,
  q: HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.sized(Wa.Wasm.length32(i), F, Wa.Wasm.Instance{Cr.Cir.module.with(prog, regs, funcs, cells),
    Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536), gs, IN.B0(cells)}}, i))) ->
  HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.made(F, Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of.if(True{}, Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536), gs, Wa.Wasm.Bytes.zero{}}),
    Some{Wa.Wasm.Segment{16, Cr.Cir.bytes(cells)}}, Cr.Cir.module.with(prog, regs, funcs, cells)), i)):
  +p0 = Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)))
  +lim = Wa.Wasm.min(m, 65536)
  +B0 = IN.B0(cells)
  +X = Cr.Cir.module.with(prog, regs, funcs, cells)
  {(
    %Equal.sym(Bool, Wa.Wasm.fits.len(p0, 16, Wa.Wasm.length32(Cr.Cir.bytes(cells))), True{}, seg.fits(cells, P, W, hW, hP, G, hG, eG, hK1, eA)) :
      HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.made(F, Wa.Wasm.instantiate.made(Wa.Wasm.memory.init.if(_, p0, lim, gs, Wa.Wasm.write.bytes(Cr.Cir.bytes(cells), 16, Wa.Wasm.Bytes.zero{})),
        X), i))
    %Equal.sym(Bool, Wa.Wasm.run.is_host(Wa.Wasm.Instance{X, Wa.Wasm.Memory{p0, lim, gs, B0}}), True{}, is.host(prog, regs, funcs, cells, Wa.Wasm.Memory{p0, lim, gs, B0})) :
      HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.instance(_, F, Wa.Wasm.Instance{X, Wa.Wasm.Memory{p0, lim, gs, B0}}, i))
    q) : HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.made(F, Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of.if(True{}, Wa.Wasm.Memory{p0, lim, gs, Wa.Wasm.Bytes.zero{}}),
      Some{Wa.Wasm.Segment{16, Cr.Cir.bytes(cells)}}, X), i))}

# the memory of the module's minimum, when the engine allows that many pages (b), which Cir's program that is out of
# fuel (e) has; then the data segment and the exports (H1)
def host.mem.nd(b: Bool, +n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +MX: U32, +MD: U32,
  +P: Nat, +G: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +eK: {U32.to_nat(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) == List.length(&2, Cr.Cir.Cell, cells) : Nat},
  +hK: N.Le(2n+List.length(&2, Cr.Cir.Cell, cells), P), +hK1: N.Le(1n+List.length(&2, Cr.Cir.Cell, cells), P),
  +eA: {U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))) == N.D(4n, 1n+List.length(&2, Cr.Cir.Cell, cells)) : Nat},
  +eG: {U32.to_nat(65536) == G : Nat}, +hlm: N.Le(U32.to_nat(Wa.Wasm.min(m, 65536)), G),
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)),
  +F: Nat, h41: N.Le(41n, F), hF: N.Le(F, n),
  eb: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), m) == b : Bool},
  e: {Cr.Cir.result.memory(b, n, prog, regs, funcs, cells, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536), i) == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome}) ->
  HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.made(F, Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of.if(b, Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536), gs, Wa.Wasm.Bytes.zero{}}),
    Some{Wa.Wasm.Segment{16, Cr.Cir.bytes(cells)}}, Cr.Cir.module.with(prog, regs, funcs, cells)), i)):
  match b:
    case False{}:
      Empty.absurd(HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.made(F, Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of.if(False{}, Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536), gs, Wa.Wasm.Bytes.zero{}}),
        Some{Wa.Wasm.Segment{16, Cr.Cir.bytes(cells)}}, Cr.Cir.module.with(prog, regs, funcs, cells)), i)), ndo.is(Wa.Wasm.Outcome.out_of_memory{}, e))
    case True{}:
      +a = Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))
      +p0 = Cr.Cir.pages(a)
      +lim = Wa.Wasm.min(m, 65536)
      +hle = V.pages.le(U32.sub(a, 1))
      host.made.nd(prog, regs, funcs, cells, i, m, gs, P, W, hW, hP, G, hG, eG, hK1, eA, F,
        host.sized.nd(Wa.Wasm.length32(i), n, prog, regs, funcs, cells, i, lim, gs, MX, MD, P, G, W, hW, hP, hG, eK, hK, eA, hlm,
          ok, hFS, hR, hd, F, h41, hF, ne.max(p0, 65536, hle, {==}), le.min(p0, m, eb, hle), {==}, e))

# the valid module of prog (with helper functions funcs), instantiated on an engine of m pages with the answers gs to its grows:
# the host's run, in a fuel F with 41 <= F <= n, is out of fuel, or out of memory after a refusal, when Cir's program is out of fuel n (e)
def host.all.nd(+n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +MX: U32, +MD: U32,
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)),
  +F: Nat, h41: N.Le(41n, F), hF: N.Le(F, n),
  e: {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome}) ->
  HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.made(F, Wa.Wasm.instantiate.valid(True{}, Cr.Cir.module.with(prog, regs, funcs, cells), m, gs), i)):
  +W = Z.H.W(32n)
  +P = N.D(28n, 1n)
  +G = N.D(16n, 1n)
  +hW = {{==} : {W == Z.H.W(32n) : Nat}}
  +hP = pw(W, hW)
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +K = List.length(&2, Cr.Cir.Cell, cells)
  # the book's cells: K < 2^26, so the number k is K, and 2 + K <= P = 2^28
  +hK0 = M.lt_le(K, U32.to_nat(67108864), small)
  +eK = Equal.trans(Nat, U32.to_nat(k), U32.to_nat(U32.from_nat(K)), K, Equal.cong(U32, Nat, z => U32.to_nat(z), k, U32.from_nat(K), enc.from(Cr.Cir.Cell, cells)),
    M.tofrom(K, 67108864, N.weaken(K, U32.to_nat(67108864), hK0)))
  +hK = k.lt.p(K, 67108864, 268435456, P, hK0, {==}, A.lit.P(P, W, hW, hP))
  +hK1 = N.le_trans(1n+K, 2n+K, P, N.le_succ(1n+K, 1n+K, N.le_refl(1n+K)), hK)
  # k + 1 = K + 1, and the input's address is a = 16 (K + 1)
  +ek1 = F.inc.eq(k, K, eK, W, hW, IN.le.P.W(2n+K, P, W, hP, hK))
  +hX0 = N.le_rw_l(2n+K, 1n+U32.to_nat(U32.inc(k)), P,
    Equal.cong(Nat, Nat, z => 1n+z, 1n+K, U32.to_nat(U32.inc(k)), Equal.sym(Nat, U32.to_nat(U32.inc(k)), 1n+K, ek1)), hK)
  +eA = Equal.trans(Nat, U32.to_nat(Cr.Cir.input.at(k)), N.D(4n, U32.to_nat(U32.inc(k))), N.D(4n, 1n+K),
    Q.at.nat(U32.inc(k), P, W, hW, hP, hX0), Equal.cong(Nat, Nat, z => N.D(4n, z), U32.to_nat(U32.inc(k)), 1n+K, ek1))
  +eG = {N.val_65536() : {U32.to_nat(65536) == G : Nat}}
  host.mem.nd(U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m), n, prog, regs, funcs, cells, i, m, gs, MX, MD, P, G, W, hW, hP, gw(W, hW),
    eK, hK, hK1, eA, eG, lim.le(m, G, eG), ok, hFS, hR, hd, F, h41, hF, {==}, e)

# the bytes of prog's module decode to the module (rd), which is valid (val):
# the run of the bytes, in a fuel F with 41 <= F <= n, is out of fuel, or out of memory after a refusal (q)
def run.of.nd(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +F: Nat,
  rd: {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))) == Some{Cr.Cir.module.with(prog, regs, funcs, cells)} : Maybe<&2, Wa.Wasm.Module>},
  val: {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, regs, funcs, cells)) == True{} : Bool},
  q: HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.made(F, Wa.Wasm.instantiate.valid(True{}, Cr.Cir.module.with(prog, regs, funcs, cells), m, gs), i))) ->
  HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run(F, Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells)), i, Wa.Wasm.Engine{m, gs})):
  +X = Cr.Cir.module.with(prog, regs, funcs, cells)
  +w = Cr.Wasm.encode(X)
  +rest = {(
    %Equal.sym(Maybe<&2, Wa.Wasm.Module>, Wa.Wasm.decode.module(w), Some{X}, rd) :
      HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.made(F, Wa.Wasm.instantiate.decoded(_, m, gs), i))
    %Equal.sym(Wa.Wasm.Made, Wa.Wasm.instantiate.decoded(Some{X}, m, gs), Wa.Wasm.instantiate.valid(Wa.Wasm.valid.module(X), X, m, gs), PH.H.inst.dec(X, m, gs)) :
      HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.made(F, _, i))
    %Equal.sym(Bool, Wa.Wasm.valid.module(X), True{}, val) :
      HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.made(F, Wa.Wasm.instantiate.valid(_, X, m, gs), i))
    q) : HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.made(F, Wa.Wasm.instantiate.decoded(Wa.Wasm.decode.module(w), m, gs), i))}
  ho.rw(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run.made(F, Wa.Wasm.instantiate.decoded(Wa.Wasm.decode.module(w), m, gs), i), Wa.Wasm.run(F, w, i, Wa.Wasm.Engine{m, gs}),
    PH.H.run.eq(F, w, i, m, gs), rest)

# the run of the bytes of prog's module, in a fuel F with 41 <= F <= n: out of fuel, or out of memory after a refusal,
# when Cir's program is out of fuel n (e)
def run.all.nd(+n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +MX: U32, +MD: U32,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)),
  +F: Nat, h41: N.Le(41n, F), hF: N.Le(F, n),
  rd: {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))) == Some{Cr.Cir.module.with(prog, regs, funcs, cells)} : Maybe<&2, Wa.Wasm.Module>},
  val: {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, regs, funcs, cells)) == True{} : Bool},
  e: {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome}) ->
  HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run(F, Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells)), i, Wa.Wasm.Engine{m, gs})):
  run.of.nd(prog, regs, funcs, cells, i, m, gs, F, rd, val, host.all.nd(n, prog, regs, funcs, cells, i, m, gs, MX, MD, small, ok, hFS, hR, hd, F, h41, hF, e))

# The machine (mach_wasm.result, .oom, .result.all)

# the machine's registers, as locals, have numbers below 64
def mach.hR() -> N.Le(8n+Mc.Mach.regs(), U32.to_nat(64)):
  Unit{}

# the labels of the machine's code are fewer than 4096
def mach.hd() -> N.Le(T.dep(Mc.Mach.code()), U32.to_nat(4096)):
  N.toLe(T.dep(Mc.Mach.code()), U32.to_nat(4096), {==})

# the helper functions' registers and label depths fit in 64 and 4096
def mach.hfr() -> funcs.regs.ok(Mc.Mach.funcs(), 64):
  funcs.regs.ok.of(Mc.Mach.funcs(), 64, {==})

def mach.hfd() -> funcs.dep.ok(Mc.Mach.funcs(), 4096):
  funcs.dep.ok.of(Mc.Mach.funcs(), 4096, {==})

def mach.hfn() -> N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, Mc.Mach.funcs())), U32.to_nat(64)):
  Unit{}

def mach.hFS(+k: U32) -> T.FuncsOK(M.mod.with.ts(Mc.Mach.funcs()), M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), k), Mc.Mach.funcs(), 64, 4096):
  funcs.ok.build(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), k, 64, 4096, V.mach.funcs.ok(), mach.hfr(), mach.hfd(), mach.hfn())

# the machine's module, run on an engine with the answers gs, gives Cir's outcome x (a result, or out of memory),
# or runs out of memory after a refusal
def mach.all(+n: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool}, +hx: is.ro(x),
  e: {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, i, m) == x : Wa.Wasm.Outcome}) ->
  &f:Nat -> HO(x, gs, Wa.Wasm.run(f, Cr.Wasm.encode(Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells)), i, Wa.Wasm.Engine{m, gs})):
  run.all(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, i, m, x, gs, 64, 4096, small,
    V.mach.ok(), mach.hFS(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), mach.hR(), mach.hd(), hx,
    CS.mach.with.round(cells, small), V.valid.machine(cells), e)

# the machine's module, run on an engine with the answers gs, in a fuel F with 41 <= F <= n, is out of fuel, or out of
# memory after a refusal, when Cir's outcome with the fuel n is out of fuel
def mach.all.nd(+n: Nat, +F: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  h41: N.Le(41n, F), hF: N.Le(F, n),
  e: {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, i, m) == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome}) ->
  HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run(F, Cr.Wasm.encode(Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells)), i, Wa.Wasm.Engine{m, gs})):
  run.all.nd(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, i, m, gs, 64, 4096, small,
    V.mach.ok(), mach.hFS(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), mach.hR(), mach.hd(), F, h41, hF,
    CS.mach.with.round(cells, small), V.valid.machine(cells), e)
