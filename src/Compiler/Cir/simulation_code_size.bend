# compiler: the size of the machine's code
# ========================================
#
# The bytes of the code section of Cir.module.with(Mach.code(), ...) are fewer
# than 2^32 - 1, the premise of M.round.sized / M.round.with.sized (mach.size,
# mach.with.size), so that the machine's module decodes to itself (mach.round,
# mach.with.round): each instruction encodes to at most 7 bytes, br_table to
# 11 + 8*|ls|, a block to 2 + |bt| more than its body (M.ib.len); the code of
# each unit of a Cir program (NE, NS, NF: about one per node) has at most 512
# such bytes (cb.expr, cb.stmt, cb.funcs); and Mach.code / Mach.funcs have at
# most 2^16 units (mach.nodes, mach.with.nodes, by evaluation). The code of
# Mach.code itself is never encoded here.

import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/impl.bend as Wa
import ./impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../need_big.bend as N
import ./module_round_trip.bend as M
import ./simulation_numbers.bend as Z
import ../img_small.bend as G

# the units of code of expressions, statements, and helper functions: about one
# for each node, in the order that the code chains them (see cb.expr, cb.stmt, cb.funcs)
def NE(e: Cr.Cir.Expr) -> Nat:
  match e:
    case Cr.Cir.Expr.const{_}:
      1n
    case Cr.Cir.Expr.get{_}:
      1n
    case Cr.Cir.Expr.op{_, a, b}:
      Nat.add(NE(a), Nat.add(NE(b), 1n))
    case Cr.Cir.Expr.eqz{a}:
      Nat.add(NE(a), 1n)
    case Cr.Cir.Expr.field{_, c}:
      Nat.add(NE(c), 1n)
    case Cr.Cir.Expr.byte{i}:
      Nat.add(NE(i), 1n)
    case Cr.Cir.Expr.size{}:
      1n

def NEs(es: List<&2, Cr.Cir.Expr>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{e, rest}:
      Nat.add(NE(e), NEs(rest))

def NS(s: Cr.Cir.Stmt) -> Nat:
  match s:
    case Cr.Cir.Stmt.nop{}:
      0n
    case Cr.Cir.Stmt.set{_, e}:
      Nat.add(NE(e), 1n)
    case Cr.Cir.Stmt.store{_, c, v}:
      Nat.add(NE(c), Nat.add(1n, Nat.add(NE(v), 1n)))
    case Cr.Cir.Stmt.alloc{_}:
      1n
    case Cr.Cir.Stmt.make{_, f0, f1, f2, f3}:
      Nat.add(NE(f0), Nat.add(NE(f1), Nat.add(NE(f2), Nat.add(NE(f3), 1n))))
    case Cr.Cir.Stmt.release{c}:
      Nat.add(NE(c), 1n)
    case Cr.Cir.Stmt.emit{v}:
      Nat.add(1n, Nat.add(NE(v), 1n))
    case Cr.Cir.Stmt.seq{a, b}:
      Nat.add(NS(a), NS(b))
    case Cr.Cir.Stmt.if{c, t, e}:
      Nat.add(Nat.add(Nat.add(Nat.add(NE(c), Nat.add(1n, NS(t))), 1n), NS(e)), 1n)
    case Cr.Cir.Stmt.br_table{e, n}:
      Nat.add(Nat.add(NE(e), n), 1n)
    case Cr.Cir.Stmt.arm{inner, body, _}:
      Nat.add(Nat.add(NS(inner), NS(body)), 1n)
    case Cr.Cir.Stmt.switch_end{inner, other}:
      Nat.add(Nat.add(NS(inner), NS(other)), 1n)
    case Cr.Cir.Stmt.while{c, body}:
      Nat.add(Nat.add(Nat.add(NE(c), Nat.add(1n, NS(body))), 1n), 1n)
    case Cr.Cir.Stmt.call{_, args, dsts, _}:
      Nat.add(NEs(args), Nat.add(1n, Nat.add(List.length(&2, Nat, dsts), 1n)))
    case Cr.Cir.Stmt.halt{_}:
      1n

def NF(f: Cr.Cir.Func) -> Nat:
  match f:
    case Cr.Cir.Func{_, _, body, ret, _}:
      1n+Nat.add(NS(body), NEs(ret))

def NFs(fs: List<&2, Cr.Cir.Func>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{f, rest}:
      Nat.add(NF(f), NFs(rest))

# each helper function's OOM return vector has at most 60 values
def OomsOk(fs: List<&2, Cr.Cir.Func>) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{Cr.Cir.Func{_, _, _, _, oom}, rest}:
      Sigma<&2, &2, N.Le(List.length(&2, U32, oom), 60n), _ => OomsOk(rest)>

# a + (k + x) = k + (a + x)
def shk(+a: Nat, +k: Nat, +x: Nat) -> {Nat.add(a, Nat.add(k, x)) == Nat.add(k, Nat.add(a, x)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+q:
      %shk(a, q, x) : {Nat.add(a, 1n+Nat.add(q, x)) == 1n+_ : Nat}
      N.add_succ_r(a, Nat.add(q, x))

def le.double(+x: Nat) -> N.Le(x, Nat.double(x)):
  match x:
    case 0n:
      Unit{}
    case 1n+p:
      N.le_succ(p, Nat.double(p), le.double(p))

# Bytes of the code of a program
# -------------------------------

# 512 n: the bound on the instruction bytes of n units of code
def L(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      512n+L(p)

def L.add(+a: Nat, +b: Nat) -> {L(Nat.add(a, b)) == Nat.add(L(a), L(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 512n+z, L(Nat.add(p, b)), Nat.add(L(p), L(b)), L.add(p, b))

def L.mono(+a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(L(a), L(b)):
  match a:
    case 0n:
      N.le_zero(L(b))
    case 1n+p:
      match b:
        case 0n:
          Empty.absurd(N.Le(512n+L(p), 0n), h)
        case 1n+q:
          L.mono(p, q, h)

# 2 × (512 x) = 512 (2 x)
def L.double(+x: Nat) -> {L(Nat.double(x)) == Nat.double(L(x)) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat, 1024n+L(Nat.double(p)), 1024n+Nat.double(L(p)), Nat.double(512n+L(p)),
        Equal.cong(Nat, Nat, z => 1024n+z, L(Nat.double(p)), Nat.double(L(p)), L.double(p)), {==})

def L.D(+k: Nat, +x: Nat) -> {L(N.D(k, x)) == N.D(k, L(x)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+q:
      Equal.trans(Nat, L(Nat.double(N.D(q, x))), Nat.double(L(N.D(q, x))), Nat.double(N.D(q, L(x))),
        L.double(N.D(q, x)),
        Equal.cong(Nat, Nat, z => Nat.double(z), L(N.D(q, x)), N.D(q, L(x)), L.D(q, x)))

# the bytes X, then Z: at most the bytes of n units more than Z
def B(X: Nat, n: Nat, Z: Nat) -> Data:
  N.Le(X, Nat.add(L(n), Z))

# Y, at most c more than Z, for c <= 512: one unit
def B.one(+c: Nat, +Y: Nat, +Z: Nat, h: N.Le(Y, Nat.add(c, Z)), hc: N.Le(c, 512n)) -> B(Y, 1n, Z):
  N.le_trans(Y, Nat.add(c, Z), Nat.add(512n, Z), h, Z.le.add_r(c, 512n, Z, hc))

# X before Y, Y before Z
def B.chain(+X: Nat, +Y: Nat, +a: Nat, +b: Nat, +Zv: Nat, h1: B(X, a, Y), h2: B(Y, b, Zv)) -> B(X, Nat.add(a, b), Zv):
  N.le_trans(X, Nat.add(L(a), Y), Nat.add(L(Nat.add(a, b)), Zv), h1,
    N.le_rw_r(Nat.add(L(a), Y), Nat.add(L(a), Nat.add(L(b), Zv)), Nat.add(L(Nat.add(a, b)), Zv),
      Equal.trans(Nat, Nat.add(L(a), Nat.add(L(b), Zv)), Nat.add(Nat.add(L(a), L(b)), Zv), Nat.add(L(Nat.add(a, b)), Zv),
        Equal.sym(Nat, Nat.add(Nat.add(L(a), L(b)), Zv), Nat.add(L(a), Nat.add(L(b), Zv)), Z.add.assoc(L(a), L(b), Zv)),
        Equal.cong(Nat, Nat, z => Nat.add(z, Zv), Nat.add(L(a), L(b)), L(Nat.add(a, b)), Equal.sym(Nat, L(Nat.add(a, b)), Nat.add(L(a), L(b)), L.add(a, b)))),
      N.add_mono(L(a), L(a), Y, Nat.add(L(b), Zv), N.le_refl(L(a)), h2)))

# a block of the body P, then Z: P is at most c, c <= 509, more than a units
def B.blk(+P: Nat, +a: Nat, +Zv: Nat, +c: Nat, h: B(P, a, c), hc: N.Le(c, 509n)) -> B(3n+Nat.add(P, Zv), Nat.add(a, 1n), Zv):
  +La = L(a)
  N.le_trans(3n+Nat.add(P, Zv), 3n+Nat.add(Nat.add(La, c), Zv), Nat.add(L(Nat.add(a, 1n)), Zv),
    Z.le.add_r(P, Nat.add(La, c), Zv, h),
    N.le_rw_l(Nat.add(La, Nat.add(3n+c, Zv)), 3n+Nat.add(Nat.add(La, c), Zv), Nat.add(L(Nat.add(a, 1n)), Zv),
      Equal.trans(Nat, Nat.add(La, Nat.add(3n, Nat.add(c, Zv))), Nat.add(3n, Nat.add(La, Nat.add(c, Zv))), 3n+Nat.add(Nat.add(La, c), Zv),
        shk(La, 3n, Nat.add(c, Zv)),
        Equal.cong(Nat, Nat, z => 3n+z, Nat.add(La, Nat.add(c, Zv)), Nat.add(Nat.add(La, c), Zv),
          Equal.sym(Nat, Nat.add(Nat.add(La, c), Zv), Nat.add(La, Nat.add(c, Zv)), Z.add.assoc(La, c, Zv)))),
      N.le_rw_r(Nat.add(La, Nat.add(3n+c, Zv)), Nat.add(La, Nat.add(512n, Zv)), Nat.add(L(Nat.add(a, 1n)), Zv),
        Equal.trans(Nat, Nat.add(La, Nat.add(512n, Zv)), Nat.add(Nat.add(La, L(1n)), Zv), Nat.add(L(Nat.add(a, 1n)), Zv),
          Equal.sym(Nat, Nat.add(Nat.add(La, L(1n)), Zv), Nat.add(La, Nat.add(L(1n), Zv)), Z.add.assoc(La, L(1n), Zv)),
          Equal.cong(Nat, Nat, z => Nat.add(z, Zv), Nat.add(La, L(1n)), L(Nat.add(a, 1n)), Equal.sym(Nat, L(Nat.add(a, 1n)), Nat.add(La, L(1n)), L.add(a, 1n)))),
        N.add_mono(La, La, Nat.add(3n+c, Zv), Nat.add(512n, Zv), N.le_refl(La), Z.le.add_r(3n+c, 512n, Zv, hc)))))

def B.refl(+Y: Nat) -> B(Y, 0n, Y):
  N.le_refl(Y)

# the code of an expression, then acc
def cb.expr(+base: U32, e: Cr.Cir.Expr, +acc: List<&2, Wa.Wasm.Instr>) -> B(M.ib(Cr.Cir.code.expr(base, e, acc)), NE(e), M.ib(acc)):
  match e:
    case Cr.Cir.Expr.const{+n}:
      B.one(7n, 7n+M.ib(acc), M.ib(acc), N.le_refl(7n+M.ib(acc)), Unit{})
    case Cr.Cir.Expr.get{+r}:
      B.one(7n, 7n+M.ib(acc), M.ib(acc), N.le_refl(7n+M.ib(acc)), Unit{})
    case Cr.Cir.Expr.op{+o, +a, +b}:
      +Ab = Cr.Cir.code.expr(base, b, Con{Cr.Cir.i.op(Cr.Cir.op.wasm(o)), acc})
      B.chain(M.ib(Cr.Cir.code.expr(base, a, Ab)), M.ib(Ab), NE(a), Nat.add(NE(b), 1n), M.ib(acc), cb.expr(base, a, Ab),
        B.chain(M.ib(Ab), 7n+M.ib(acc), NE(b), 1n, M.ib(acc), cb.expr(base, b, Con{Cr.Cir.i.op(Cr.Cir.op.wasm(o)), acc}),
          B.one(7n, 7n+M.ib(acc), M.ib(acc), N.le_refl(7n+M.ib(acc)), Unit{})))
    case Cr.Cir.Expr.eqz{+a}:
      B.chain(M.ib(Cr.Cir.code.expr(base, a, Con{Wa.Wasm.Instr.eqz{}, acc})), 7n+M.ib(acc), NE(a), 1n, M.ib(acc), cb.expr(base, a, Con{Wa.Wasm.Instr.eqz{}, acc}),
        B.one(7n, 7n+M.ib(acc), M.ib(acc), N.le_refl(7n+M.ib(acc)), Unit{}))
    case Cr.Cir.Expr.field{+k, +c}:
      +Ac = Cr.Cir.code.at(Con{Wa.Wasm.Instr.load{U32.shln(U32.from_nat(k), 2n)}, acc})
      B.chain(M.ib(Cr.Cir.code.expr(base, c, Ac)), 21n+M.ib(acc), NE(c), 1n, M.ib(acc), cb.expr(base, c, Ac),
        B.one(21n, 21n+M.ib(acc), M.ib(acc), N.le_refl(21n+M.ib(acc)), Unit{}))
    case Cr.Cir.Expr.byte{+i}:
      +Ab = {Con{Cr.Cir.i.get(0), Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}), Con{Wa.Wasm.Instr.load8_u{0}, acc}}} : List<&2, Wa.Wasm.Instr>}
      B.chain(M.ib(Cr.Cir.code.expr(base, i, Ab)), 21n+M.ib(acc), NE(i), 1n, M.ib(acc), cb.expr(base, i, Ab),
        B.one(21n, 21n+M.ib(acc), M.ib(acc), N.le_refl(21n+M.ib(acc)), Unit{}))
    case Cr.Cir.Expr.size{}:
      B.one(7n, 7n+M.ib(acc), M.ib(acc), N.le_refl(7n+M.ib(acc)), Unit{})

# the code of a list of expressions, then acc
def cb.exprs(+base: U32, es: List<&2, Cr.Cir.Expr>, +acc: List<&2, Wa.Wasm.Instr>) -> B(M.ib(Cr.Cir.code.exprs(base, es, acc)), NEs(es), M.ib(acc)):
  match es:
    case Nil{}:
      B.refl(M.ib(acc))
    case Con{+e, +rest}:
      +Ar = Cr.Cir.code.exprs(base, rest, acc)
      B.chain(M.ib(Cr.Cir.code.expr(base, e, Ar)), M.ib(Ar), NE(e), NEs(rest), M.ib(acc), cb.expr(base, e, Ar), cb.exprs(base, rest, acc))

# 7 * n, for bounding Cir.code.consts
def mul7(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      7n+mul7(p)

def mul7.mono(+a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(mul7(a), mul7(b)):
  match a:
    case 0n:
      N.le_zero(mul7(b))
    case 1n+p:
      match b:
        case 0n:
          Empty.absurd(N.Le(7n+mul7(p), 0n), h)
        case 1n+q:
          mul7.mono(p, q, h)

def cb.consts(xs: List<&2, U32>, +acc: List<&2, Wa.Wasm.Instr>) ->
  N.Le(M.ib(Cr.Cir.code.consts(xs, acc)), Nat.add(mul7(List.length(&2, U32, xs)), M.ib(acc))):
  match xs:
    case Nil{}:
      N.le_refl(M.ib(acc))
    case Con{_, +rest}:
      cb.consts(rest, acc)

# the bytes of an OOM exit block, for |oom| <= 60
def cb.oom(oom: List<&2, U32>, +d: Nat, ho: N.Le(List.length(&2, U32, oom), 60n)) ->
  N.Le(M.ib([Cr.Cir.code.oom(oom, d)]), 430n):
  match oom:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      +R = M.ib(Cr.Cir.code.consts(rest, [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}]))
      +h1 = N.le_trans(R, Nat.add(mul7(List.length(&2, U32, rest)), 7n), 420n,
        cb.consts(rest, [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}]),
        Z.le.add_r(mul7(List.length(&2, U32, rest)), 413n, 7n, mul7.mono(List.length(&2, U32, rest), 59n, ho)))
      N.le_rw_l(R, Nat.add(R, 0n), 420n, Equal.sym(Nat, Nat.add(R, 0n), R, N.add_zero(R)), h1)

# check_oom: at most 461 bytes more than acc, for |oom| <= 60
def cb.check_oom(+r: U32, +oom: List<&2, U32>, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>, ho: N.Le(List.length(&2, U32, oom), 60n)) ->
  N.Le(M.ib(Cr.Cir.code.check_oom(r, oom, d, acc)), 461n+M.ib(acc)):
  Z.le.add_r(M.ib([Cr.Cir.code.oom(oom, 1n+d)]), 430n, M.ib(acc), cb.oom(oom, 1n+d, ho))

# call_oom: at most 1 unit more than acc
def cb.call_oom(+base: U32, oom_zero: Bool, dsts: List<&2, Nat>, +oom: List<&2, U32>, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>,
  ho: N.Le(List.length(&2, U32, oom), 60n)) -> B(M.ib(Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc)), 1n, M.ib(acc)):
  match oom_zero dsts:
    case True{} Con{+r, _}:
      B.one(461n, M.ib(Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, acc)), M.ib(acc),
        cb.check_oom(Cr.Cir.l.of(base, r), oom, d, acc, ho), Unit{})
    case True{} Nil{}:
      B.one(0n, M.ib(acc), M.ib(acc), N.le_refl(M.ib(acc)), Unit{})
    case False{} _:
      B.one(0n, M.ib(acc), M.ib(acc), N.le_refl(M.ib(acc)), Unit{})

# pops: 1 unit per destination register
def cb.pops(+base: U32, dsts: List<&2, Nat>, +acc: List<&2, Wa.Wasm.Instr>) ->
  B(M.ib(Cr.Cir.code.pops(base, dsts, acc)), List.length(&2, Nat, dsts), M.ib(acc)):
  match dsts:
    case Nil{}:
      B.refl(M.ib(acc))
    case Con{+r, +rest}:
      +Lr = L(List.length(&2, Nat, rest))
      +A = M.ib(acc)
      +h1 = cb.pops(base, rest, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), acc})
      N.le_trans(M.ib(Cr.Cir.code.pops(base, rest, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), acc})),
        Nat.add(Lr, 7n+A), 512n+Nat.add(Lr, A), h1,
        N.le_rw_r(Nat.add(Lr, 7n+A), Nat.add(Lr, 512n+A), 512n+Nat.add(Lr, A), shk(Lr, 512n, A),
          N.add_mono(Lr, Lr, 7n+A, 512n+A, N.le_refl(Lr), Z.le.add_r(7n, 512n, A, Unit{}))))

# iota has length n, and 8n <= 512n
def iota.len(+n: Nat, +i: U32) -> {List.length(&2, U32, Cr.Cir.code.iota(n, i)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, Cr.Cir.code.iota(p, U32.inc(i))), p, iota.len(p, U32.inc(i)))

def d3.le.L(+n: Nat) -> N.Le(N.D(3n, n), L(n)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      N.le_trans(8n+N.D(3n, p), 8n+L(p), 512n+L(p), d3.le.L(p), Z.le.add_r(8n, 512n, L(p), Unit{}))

def cb.br_table(+n: Nat) -> B(M.ib([Wa.Wasm.Instr.br_table{Cr.Cir.code.iota(n, 0), U32.from_nat(n)}]), n, 11n):
  +k = List.length(&2, U32, Cr.Cir.code.iota(n, 0))
  +e1 = Equal.trans(Nat, Nat.add(11n+N.D(3n, k), 0n), 11n+N.D(3n, k), 11n+N.D(3n, n),
    N.add_zero(11n+N.D(3n, k)), Equal.cong(Nat, Nat, z => 11n+N.D(3n, z), k, n, iota.len(n, 0)))
  N.le_rw_l(11n+N.D(3n, n), Nat.add(11n+N.D(3n, k), 0n), Nat.add(L(n), 11n), Equal.sym(Nat, Nat.add(11n+N.D(3n, k), 0n), 11n+N.D(3n, n), e1),
    N.le_rw_r(11n+N.D(3n, n), 11n+L(n), Nat.add(L(n), 11n), Z.add.comm(11n, L(n)), d3.le.L(n)))

# the bytes of a halt's result and branch
def cb.res(b: Bool, +q: U32) -> N.Le(M.ib(List.append(&2, Wa.Wasm.Instr, Cr.Cir.code.result(b), [Wa.Wasm.Instr.br{q}])), 98n):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

# the code of a statement at d levels inside outer block, then acc
def cb.stmt(+base: U32, +oom: List<&2, U32>, s: Cr.Cir.Stmt, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>,
  +ho: N.Le(List.length(&2, U32, oom), 60n)) -> B(M.ib(Cr.Cir.code.stmt(base, oom, s, d, acc)), NS(s), M.ib(acc)):
  match s:
    case Cr.Cir.Stmt.nop{}:
      B.refl(M.ib(acc))
    case Cr.Cir.Stmt.set{+r, +e}:
      +Ae = {Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), acc} : List<&2, Wa.Wasm.Instr>}
      B.chain(M.ib(Cr.Cir.code.expr(base, e, Ae)), 7n+M.ib(acc), NE(e), 1n, M.ib(acc), cb.expr(base, e, Ae),
        B.one(7n, 7n+M.ib(acc), M.ib(acc), N.le_refl(7n+M.ib(acc)), Unit{}))
    case Cr.Cir.Stmt.store{+k, +c, +v}:
      +Av = {Con{Wa.Wasm.Instr.store{U32.shln(U32.from_nat(k), 2n)}, acc} : List<&2, Wa.Wasm.Instr>}
      +Ev = Cr.Cir.code.expr(base, v, Av)
      +Ac = Cr.Cir.code.at(Ev)
      B.chain(M.ib(Cr.Cir.code.expr(base, c, Ac)), M.ib(Ac), NE(c), Nat.add(1n, Nat.add(NE(v), 1n)), M.ib(acc), cb.expr(base, c, Ac),
        B.chain(M.ib(Ac), M.ib(Ev), 1n, Nat.add(NE(v), 1n), M.ib(acc), B.one(14n, M.ib(Ac), M.ib(Ev), N.le_refl(14n+M.ib(Ev)), Unit{}),
          B.chain(M.ib(Ev), 7n+M.ib(acc), NE(v), 1n, M.ib(acc), cb.expr(base, v, Av),
            B.one(7n, 7n+M.ib(acc), M.ib(acc), N.le_refl(7n+M.ib(acc)), Unit{}))))
    case Cr.Cir.Stmt.alloc{+r}:
      +lr = Cr.Cir.l.of(base, r)
      B.one(475n, 14n+M.ib(Cr.Cir.code.check_oom(lr, oom, d, acc)), M.ib(acc), cb.check_oom(lr, oom, d, acc, ho), Unit{})
    case Cr.Cir.Stmt.make{+r, +f0, +f1, +f2, +f3}:
      +lr = Cr.Cir.l.of(base, r)
      +At = {Con{Wa.Wasm.Instr.call{3}, Con{Cr.Cir.i.set(lr), Cr.Cir.code.check_oom(lr, oom, d, acc)}} : List<&2, Wa.Wasm.Instr>}
      +E3 = Cr.Cir.code.expr(base, f3, At)
      +E2 = Cr.Cir.code.expr(base, f2, E3)
      +E1 = Cr.Cir.code.expr(base, f1, E2)
      B.chain(M.ib(Cr.Cir.code.expr(base, f0, E1)), M.ib(E1), NE(f0), Nat.add(NE(f1), Nat.add(NE(f2), Nat.add(NE(f3), 1n))), M.ib(acc), cb.expr(base, f0, E1),
        B.chain(M.ib(E1), M.ib(E2), NE(f1), Nat.add(NE(f2), Nat.add(NE(f3), 1n)), M.ib(acc), cb.expr(base, f1, E2),
          B.chain(M.ib(E2), M.ib(E3), NE(f2), Nat.add(NE(f3), 1n), M.ib(acc), cb.expr(base, f2, E3),
            B.chain(M.ib(E3), M.ib(At), NE(f3), 1n, M.ib(acc), cb.expr(base, f3, At),
              B.one(475n, 14n+M.ib(Cr.Cir.code.check_oom(lr, oom, d, acc)), M.ib(acc), cb.check_oom(lr, oom, d, acc, ho), Unit{})))))
    case Cr.Cir.Stmt.release{+c}:
      +Ac = {Con{Wa.Wasm.Instr.call{4}, acc} : List<&2, Wa.Wasm.Instr>}
      B.chain(M.ib(Cr.Cir.code.expr(base, c, Ac)), 7n+M.ib(acc), NE(c), 1n, M.ib(acc), cb.expr(base, c, Ac),
        B.one(7n, 7n+M.ib(acc), M.ib(acc), N.le_refl(7n+M.ib(acc)), Unit{}))
    case Cr.Cir.Stmt.emit{+v}:
      +Av = {Con{Wa.Wasm.Instr.store8{0}, Con{Cr.Cir.i.get(Cr.Cir.l.outn()), Con{Cr.Cir.i.const(1), Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}),
        Con{Cr.Cir.i.set(Cr.Cir.l.outn()), acc}}}}} : List<&2, Wa.Wasm.Instr>}
      +Ev = Cr.Cir.code.expr(base, v, Av)
      B.chain(M.ib(Cr.Cir.code.emit(base, v, d, acc)), M.ib(Ev), 1n, Nat.add(NE(v), 1n), M.ib(acc),
        B.one(295n, M.ib(Cr.Cir.code.emit(base, v, d, acc)), M.ib(Ev), N.le_refl(295n+M.ib(Ev)), Unit{}),
        B.chain(M.ib(Ev), 35n+M.ib(acc), NE(v), 1n, M.ib(acc), cb.expr(base, v, Av),
          B.one(35n, 35n+M.ib(acc), M.ib(acc), N.le_refl(35n+M.ib(acc)), Unit{})))
    case Cr.Cir.Stmt.seq{+a, +b}:
      +Sb = Cr.Cir.code.stmt(base, oom, b, d, acc)
      B.chain(M.ib(Cr.Cir.code.stmt(base, oom, a, d, Sb)), M.ib(Sb), NS(a), NS(b), M.ib(acc), cb.stmt(base, oom, a, d, Sb, ho), cb.stmt(base, oom, b, d, acc, ho))
    case Cr.Cir.Stmt.if{+c, +t, +e}:
      +St = Cr.Cir.code.stmt(base, oom, t, 2n+d, [Wa.Wasm.Instr.br{1}])
      +Ae = {Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{0}, St}} : List<&2, Wa.Wasm.Instr>}
      +B1 = Cr.Cir.code.expr(base, c, Ae)
      +Se = Cr.Cir.code.stmt(base, oom, e, 1n+d, [])
      +n1 = Nat.add(NE(c), Nat.add(1n, NS(t)))
      +h1 = B.chain(M.ib(B1), M.ib(Ae), NE(c), Nat.add(1n, NS(t)), 7n, cb.expr(base, c, Ae),
        B.chain(M.ib(Ae), M.ib(St), 1n, NS(t), 7n, B.one(14n, M.ib(Ae), M.ib(St), N.le_refl(14n+M.ib(St)), Unit{}),
          cb.stmt(base, oom, t, 2n+d, [Wa.Wasm.Instr.br{1}], ho)))
      +h2 = B.blk(M.ib(B1), n1, M.ib(Se), 7n, h1, Unit{})
      +h3 = B.chain(3n+Nat.add(M.ib(B1), M.ib(Se)), M.ib(Se), Nat.add(n1, 1n), NS(e), 0n, h2, cb.stmt(base, oom, e, 1n+d, [], ho))
      B.blk(3n+Nat.add(M.ib(B1), M.ib(Se)), Nat.add(Nat.add(n1, 1n), NS(e)), M.ib(acc), 0n, h3, Unit{})
    case Cr.Cir.Stmt.br_table{+e, +n}:
      +Bt = {[Wa.Wasm.Instr.br_table{Cr.Cir.code.iota(n, 0), U32.from_nat(n)}] : List<&2, Wa.Wasm.Instr>}
      +B1 = Cr.Cir.code.expr(base, e, Bt)
      +h1 = B.chain(M.ib(B1), M.ib(Bt), NE(e), n, 11n, cb.expr(base, e, Bt), cb.br_table(n))
      B.blk(M.ib(B1), Nat.add(NE(e), n), M.ib(acc), 11n, h1, Unit{})
    case Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      +Sb = Cr.Cir.code.stmt(base, oom, body, 1n+d, [Wa.Wasm.Instr.br{U32.from_nat(rem)}])
      +Si = Cr.Cir.code.stmt(base, oom, inner, 1n+d, Sb)
      +h1 = B.chain(M.ib(Si), M.ib(Sb), NS(inner), NS(body), 7n, cb.stmt(base, oom, inner, 1n+d, Sb, ho),
        cb.stmt(base, oom, body, 1n+d, [Wa.Wasm.Instr.br{U32.from_nat(rem)}], ho))
      B.blk(M.ib(Si), Nat.add(NS(inner), NS(body)), M.ib(acc), 7n, h1, Unit{})
    case Cr.Cir.Stmt.switch_end{+inner, +other}:
      +So = Cr.Cir.code.stmt(base, oom, other, 1n+d, [])
      +Si = Cr.Cir.code.stmt(base, oom, inner, 1n+d, So)
      +h1 = B.chain(M.ib(Si), M.ib(So), NS(inner), NS(other), 0n, cb.stmt(base, oom, inner, 1n+d, So, ho),
        cb.stmt(base, oom, other, 1n+d, [], ho))
      B.blk(M.ib(Si), Nat.add(NS(inner), NS(other)), M.ib(acc), 0n, h1, Unit{})
    case Cr.Cir.Stmt.while{+c, +body}:
      +Sb = Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])
      +Ae = {Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Sb}} : List<&2, Wa.Wasm.Instr>}
      +B1 = Cr.Cir.code.expr(base, c, Ae)
      +n1 = Nat.add(NE(c), Nat.add(1n, NS(body)))
      +h1 = B.chain(M.ib(B1), M.ib(Ae), NE(c), Nat.add(1n, NS(body)), 7n, cb.expr(base, c, Ae),
        B.chain(M.ib(Ae), M.ib(Sb), 1n, NS(body), 7n, B.one(14n, M.ib(Ae), M.ib(Sb), N.le_refl(14n+M.ib(Sb)), Unit{}),
          cb.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}], ho)))
      +h2 = B.blk(M.ib(B1), n1, 0n, 7n, h1, Unit{})
      B.blk(3n+Nat.add(M.ib(B1), 0n), Nat.add(n1, 1n), M.ib(acc), 0n, h2, Unit{})
    case Cr.Cir.Stmt.call{+fn, +args, +dsts, +oom_zero}:
      +Ao = Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc)
      +Ap = Cr.Cir.code.pops(base, dsts, Ao)
      +Ac = {Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, Ap} : List<&2, Wa.Wasm.Instr>}
      B.chain(M.ib(Cr.Cir.code.exprs(base, args, Ac)), M.ib(Ac), NEs(args), Nat.add(1n, Nat.add(List.length(&2, Nat, dsts), 1n)), M.ib(acc),
        cb.exprs(base, args, Ac),
        B.chain(M.ib(Ac), M.ib(Ap), 1n, Nat.add(List.length(&2, Nat, dsts), 1n), M.ib(acc),
          B.one(7n, 7n+M.ib(Ap), M.ib(Ap), N.le_refl(7n+M.ib(Ap)), Unit{}),
          B.chain(M.ib(Ap), M.ib(Ao), List.length(&2, Nat, dsts), 1n, M.ib(acc),
            cb.pops(base, dsts, Ao), cb.call_oom(base, oom_zero, dsts, oom, d, acc, ho))))
    case Cr.Cir.Stmt.halt{+v}:
      +R = M.ib(List.append(&2, Wa.Wasm.Instr, Cr.Cir.code.result(U32.is_zero(v)), [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}]))
      B.one(115n, 17n+Nat.add(R, M.ib(acc)), M.ib(acc), Z.le.add_r(R, 98n, M.ib(acc), cb.res(U32.is_zero(v), U32.from_nat(1n+d))), Unit{})

# Helper functions
# ----------------

def s33.len.if(c: Bool, +b: U32, +p: Nat, +r: U32,
  ih: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.s33.go(p, r)), p)) ->
  N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.leb.if(c, b, u => Cr.Wasm.encode.s33.go(p, r))), 1n+p):
  match c:
    case True{}:
      N.le_zero(p)
    case False{}:
      ih

def s33.len(+k: Nat, +v: U32) -> N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.s33.go(k, v)), k):
  match k:
    case 0n:
      Unit{}
    case 1n+p:
      +b = U32.and(v, 127)
      +r = U32.shrn(v, 7n)
      s33.len.if(U32.is_zero(r) && U32.is_lt(b, 64), b, p, r, s33.len(p, r))

def cb.blocktype(r: Nat, +bti: U32) ->
  N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.blocktype(Cr.Cir.func.blocktype(r, bti))), 5n):
  match r:
    case 0n:
      Unit{}
    case 1n:
      Unit{}
    case 2n+_:
      s33.len(5n, bti)

def func.oom(f: Cr.Cir.Func) -> List<&2, U32>:
  match f:
    case Cr.Cir.Func{_, _, _, _, o}:
      o

# the code bound of one compiled helper function: at most L(NF(f))
def cb.func(f: Cr.Cir.Func, +ti: U32, +bti: U32, +ho: N.Le(List.length(&2, U32, func.oom(f)), 60n)) ->
  N.Le(12n+Nat.add(M.ib(M.body(Cr.Cir.func.compile(f, ti, bti))), 1n), L(NF(f))):
  match f:
    case Cr.Cir.Func{+p, +regs, +body, +ret, +oom}:
      +bt = Cr.Cir.func.blocktype(List.length(&2, Cr.Cir.Expr, ret), bti)
      +lt = List.length(&2, Word(8n), Cr.Wasm.encode.blocktype(bt))
      +Er = Cr.Cir.code.exprs(0, ret, [])
      +Sb = Cr.Cir.code.stmt(0, oom, body, 0n, Er)
      +S = M.ib(Sb)
      +n = Nat.add(NS(body), NEs(ret))
      +hS0 = B.chain(S, M.ib(Er), NS(body), NEs(ret), 0n, cb.stmt(0, oom, body, 0n, Er, ho), cb.exprs(0, ret, []))
      +hS = N.le_rw_r(S, Nat.add(L(n), 0n), L(n), N.add_zero(L(n)), hS0)
      +hS_z = N.le_rw_l(S, Nat.add(S, 0n), L(n), Equal.sym(Nat, Nat.add(S, 0n), S, N.add_zero(S)), hS)
      +hbt = cb.blocktype(List.length(&2, Cr.Cir.Expr, ret), bti)
      +h1 = N.add_mono(lt, 5n, Nat.add(S, 0n), L(n), hbt, hS_z)
      +h2 = N.le_rw_r(Nat.add(2n+lt, Nat.add(S, 0n)), 7n+L(n), 7n+L(n), {==}, h1)
      +h3 = Z.le.add_r(Nat.add(2n+lt, Nat.add(S, 0n)), 7n+L(n), 1n, h2)
      +e1 = Equal.trans(Nat, Nat.add(7n+L(n), 1n), Nat.add(7n, Nat.add(L(n), 1n)), 8n+L(n),
        Z.add.assoc(7n, L(n), 1n),
        Equal.cong(Nat, Nat, z => 7n+z, Nat.add(L(n), 1n), 1n+L(n), Z.add.comm(L(n), 1n)))
      +h4 = N.le_rw_r(Nat.add(Nat.add(2n+lt, Nat.add(S, 0n)), 1n), Nat.add(7n+L(n), 1n), 8n+L(n), e1, h3)
      N.le_trans(12n+Nat.add(Nat.add(2n+lt, Nat.add(S, 0n)), 1n), 20n+L(n), 512n+L(n), h4, Z.le.add_r(20n, 512n, L(n), Unit{}))

# the code bound of a list of compiled helper functions: at most L(NFs(fs))
def cb.funcs(fs: List<&2, Cr.Cir.Func>, +ti: U32, +bti: U32, ho: OomsOk(fs)) ->
  N.Le(M.codes.bound(Cr.Cir.func.all(fs, ti, bti)), L(NFs(fs))):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      match f:
        case Cr.Cir.Func{+p, +regs, +body, +ret, +oom}:
          (+h1, +h2) = ho
          +F : Cr.Cir.Func = Cr.Cir.Func{p, regs, body, ret, oom}
          N.le_rw_r(Nat.add(12n+Nat.add(M.ib(M.body(Cr.Cir.func.compile(F, ti, bti))), 1n), M.codes.bound(Cr.Cir.func.all(rest, U32.inc(ti), U32.inc(bti)))),
            Nat.add(L(NF(F)), L(NFs(rest))), L(Nat.add(NF(F), NFs(rest))),
            Equal.sym(Nat, L(Nat.add(NF(F), NFs(rest))), Nat.add(L(NF(F)), L(NFs(rest))), L.add(NF(F), NFs(rest))),
            N.add_mono(12n+Nat.add(M.ib(M.body(Cr.Cir.func.compile(F, ti, bti))), 1n), L(NF(F)),
              M.codes.bound(Cr.Cir.func.all(rest, U32.inc(ti), U32.inc(bti))), L(NFs(rest)),
              cb.func(F, ti, bti, h1), cb.funcs(rest, U32.inc(ti), U32.inc(bti), h2)))

# The code section
# ----------------

# x <= 2^k x
def D.ge(+k: Nat, +x: Nat) -> N.Le(x, N.D(k, x)):
  match k:
    case 0n:
      N.le_refl(x)
    case 1n+q:
      N.le_trans(x, N.D(q, x), Nat.double(N.D(q, x)), D.ge(q, x), le.double(N.D(q, x)))

def add.self(+x: Nat) -> {Nat.add(x, x) == Nat.double(x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat, 1n+Nat.add(p, 1n+p), 2n+Nat.add(p, p), Nat.double(1n+p),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 1n+p), 1n+Nat.add(p, p), N.add_succ_r(p, p)),
        Equal.cong(Nat, Nat, z => 2n+z, Nat.add(p, p), Nat.double(p), add.self(p)))

# the 5 core functions (alloc, run, fn.alloc, fn.make, fn.release) plus helper
# funcs bound F add up to 1180 + (I + F)
def tot.with(+I: Nat, +F: Nat) ->
  N.Le(Nat.add(12n+Nat.add(258n, 1n), Nat.add(12n+Nat.add(115n+Nat.add(I, 7n), 1n),
    Nat.add(12n+Nat.add(376n, 1n), Nat.add(12n+Nat.add(268n, 1n), Nat.add(12n+Nat.add(91n, 1n), F))))),
    1180n+Nat.add(I, F)):
  +A = Nat.add(Nat.add(I, 7n), 1n)
  +e1 = Equal.trans(Nat, Nat.add(A, 774n+F), Nat.add(774n+F, A), 774n+Nat.add(F, A),
    Z.add.comm(A, 774n+F), {==})
  +e2 = Equal.trans(Nat, A, Nat.add(I, 8n), 8n+I, Z.add.assoc(I, 7n, 1n), Z.add.comm(I, 8n))
  +e3 = Equal.trans(Nat, Nat.add(F, A), Nat.add(F, 8n+I), 8n+Nat.add(I, F),
    Equal.cong(Nat, Nat, z => Nat.add(F, z), A, 8n+I, e2),
    Equal.trans(Nat, Nat.add(F, 8n+I), 8n+Nat.add(F, I), 8n+Nat.add(I, F),
      shk(F, 8n, I), Equal.cong(Nat, Nat, z => 8n+z, Nat.add(F, I), Nat.add(I, F), Z.add.comm(F, I))))
  +e = Equal.trans(Nat, Nat.add(A, 774n+F), 774n+Nat.add(F, A), 782n+Nat.add(I, F),
    e1, Equal.cong(Nat, Nat, z => 774n+z, Nat.add(F, A), 8n+Nat.add(I, F), e3))
  N.le_rw_l(782n+Nat.add(I, F), Nat.add(A, 774n+F), 782n+Nat.add(I, F), Equal.sym(Nat, Nat.add(A, 774n+F), 782n+Nat.add(I, F), e),
    N.le_refl(782n+Nat.add(I, F)))

# 1187 + Y <= 2^3 X, for Y <= X and 1187 <= X
def fin.le(+Y: Nat, +X: Nat, hY: N.Le(Y, X), hc: N.Le(1187n, X)) -> N.Le(1187n+Y, N.D(3n, X)):
  N.le_trans(1187n+Y, N.D(1n, X), N.D(3n, X),
    N.le_rw_r(Nat.add(1187n, Y), Nat.add(X, X), N.D(1n, X), add.self(X), N.add_mono(1187n, X, Y, X, hc, hY)),
    N.le_rw_r(N.D(1n, X), N.D(2n, N.D(1n, X)), N.D(3n, X), N.D_add(2n, 1n, 3n, X, {==}), D.ge(2n, N.D(1n, X))))

# common bound: 6 + |encode.codes(mod.with.fs(...))| < 2^32, for at most 2^20 units
def prog.with.codes.bound(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32,
  +M: U32, vM: {1n+U32.to_nat(M) == N.D(32n, 1n) : Nat},
  ho: OomsOk(funcs), hN: N.Le(Nat.add(NS(prog), NFs(funcs)), N.D(20n, 1n))) ->
  N.Le(6n+List.length(&2, Word(8n), Cr.Wasm.encode.codes(M.mod.with.fs(prog, regs, funcs, k))), U32.to_nat(M)):
  +fs = M.mod.with.fs(prog, regs, funcs, k)
  +nf = Cr.Wasm.encode.len(Cr.Cir.Func, funcs)
  +I = M.ib(Cr.Cir.code.stmt(8, [], prog, 0n, []))
  +F = M.codes.bound(Cr.Cir.func.all(funcs, 5, U32.add(5, nf)))
  +S = List.length(&2, Word(8n), Cr.Wasm.encode.codes(fs))
  +hS = N.le_trans(S, M.codes.bound(fs), 1180n+Nat.add(I, F), M.codes.list.len(fs), tot.with(I, F))
  +X = N.D(29n, 1n)
  +eX = Equal.trans(Nat, N.D(20n, L(1n)), N.D(20n, N.D(9n, 1n)), X,
    Equal.cong(Nat, Nat, z => N.D(20n, z), L(1n), N.D(9n, 1n), {==}), N.D_add(20n, 9n, 29n, 1n, {==}))
  +hI = N.le_rw_r(I, Nat.add(L(NS(prog)), 0n), L(NS(prog)), N.add_zero(L(NS(prog))), cb.stmt(8, [], prog, 0n, [], Unit{}))
  +hF = cb.funcs(funcs, 5, U32.add(5, nf), ho)
  +hIF = N.le_rw_r(Nat.add(I, F), Nat.add(L(NS(prog)), L(NFs(funcs))), L(Nat.add(NS(prog), NFs(funcs))),
    Equal.sym(Nat, L(Nat.add(NS(prog), NFs(funcs))), Nat.add(L(NS(prog)), L(NFs(funcs))), L.add(NS(prog), NFs(funcs))),
    N.add_mono(I, L(NS(prog)), F, L(NFs(funcs)), hI, hF))
  +hY = N.le_rw_r(Nat.add(I, F), N.D(20n, L(1n)), X, eX,
    N.le_rw_r(Nat.add(I, F), L(N.D(20n, 1n)), N.D(20n, L(1n)), L.D(20n, 1n),
      N.le_trans(Nat.add(I, F), L(Nat.add(NS(prog), NFs(funcs))), L(N.D(20n, 1n)), hIF, L.mono(Nat.add(NS(prog), NFs(funcs)), N.D(20n, 1n), hN))))
  +hc = N.le_trans(1187n, N.D(11n, 1n), X, Unit{},
    N.le_rw_r(N.D(11n, 1n), N.D(18n, N.D(11n, 1n)), X, N.D_add(18n, 11n, 29n, 1n, {==}), D.ge(18n, N.D(11n, 1n))))
  +h32 = N.le_rw_r(1187n+Nat.add(I, F), N.D(3n, X), N.D(32n, 1n), N.D_add(3n, 29n, 32n, 1n, {==}), fin.le(Nat.add(I, F), X, hY, hc))
  N.le_rw_r(7n+S, N.D(32n, 1n), 1n+U32.to_nat(M), Equal.sym(Nat, 1n+U32.to_nat(M), N.D(32n, 1n), vM),
    N.le_trans(7n+S, 1187n+Nat.add(I, F), N.D(32n, 1n), hS, h32))

# the code section vector of Cir.module.with(prog, regs, funcs, ...), <= M
def prog.with.size(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32,
  +M: U32, vM: {1n+U32.to_nat(M) == N.D(32n, 1n) : Nat},
  ho: OomsOk(funcs), hN: N.Le(Nat.add(NS(prog), NFs(funcs)), N.D(20n, 1n))) ->
  N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, M.mod.with.fs(prog, regs, funcs, k)),
    Cr.Wasm.encode.codes(M.mod.with.fs(prog, regs, funcs, k)))), U32.to_nat(M)):
  +fs = M.mod.with.fs(prog, regs, funcs, k)
  +u = Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Wa.Wasm.Func, fs))
  +c = Cr.Wasm.encode.codes(fs)
  +h1 = N.le_rw_l(Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), c)),
    List.length(&2, Word(8n), List.append(&2, Word(8n), u, c)),
    5n+List.length(&2, Word(8n), c),
    Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), u, c)),
      Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), c)), M.len.app(Word(8n), u, c)),
    N.add_mono(List.length(&2, Word(8n), u), 5n, List.length(&2, Word(8n), c), List.length(&2, Word(8n), c),
      M.len.u(Cr.Wasm.encode.len(Wa.Wasm.Func, fs)), N.le_refl(List.length(&2, Word(8n), c))))
  N.le_trans(List.length(&2, Word(8n), List.append(&2, Word(8n), u, c)), 5n+List.length(&2, Word(8n), c), U32.to_nat(M), h1,
    N.le_trans(5n+List.length(&2, Word(8n), c), 6n+List.length(&2, Word(8n), c), U32.to_nat(M),
      N.le_succ(5n+List.length(&2, Word(8n), c), 5n+List.length(&2, Word(8n), c), N.le_refl(5n+List.length(&2, Word(8n), c))),
      prog.with.codes.bound(prog, regs, funcs, k, M, vM, ho, hN)))

# the bytes of the code section of a program with no helper funcs (<= 2^16 units)
def prog.size(+prog: Cr.Cir.Stmt, +regs: Nat, +k: U32, +M: U32, vM: {1n+U32.to_nat(M) == N.D(32n, 1n) : Nat},
  hN: N.Le(NS(prog), N.D(16n, 1n))) ->
  N.Le(1n+List.length(&2, Word(8n), Cr.Wasm.encode.codes(M.mod.with.fs(prog, regs, [], k))), U32.to_nat(M)):
  +h20 = N.le_trans(Nat.add(NS(prog), 0n), N.D(16n, 1n), N.D(20n, 1n),
    N.le_rw_l(NS(prog), Nat.add(NS(prog), 0n), N.D(16n, 1n), Equal.sym(Nat, Nat.add(NS(prog), 0n), NS(prog), N.add_zero(NS(prog))), hN),
    N.le_rw_r(N.D(16n, 1n), N.D(4n, N.D(16n, 1n)), N.D(20n, 1n), N.D_add(4n, 16n, 20n, 1n, {==}), D.ge(4n, N.D(16n, 1n))))
  +hb = prog.with.codes.bound(prog, regs, [], k, M, vM, Unit{}, h20)
  +S = List.length(&2, Word(8n), Cr.Wasm.encode.codes(M.mod.with.fs(prog, regs, [], k)))
  N.le_trans(1n+S, 6n+S, U32.to_nat(M), Z.le.add_r(1n, 6n, S, Unit{}), hb)

def mach.nodes() -> N.Le(NS(Mc.Mach.code()), N.D(16n, 1n)):
  Unit{}

def mach.with.nodes() -> N.Le(Nat.add(NS(Mc.Mach.code()), NFs(Mc.Mach.funcs())), N.D(16n, 1n)):
  Unit{}

def mach.with.ooms() -> OomsOk(Mc.Mach.funcs()):
  (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))))))

# the code section of the machine's module (no extra funcs), for any cells
def mach.size(+cells: List<&2, Cr.Cir.Cell>) ->
  N.Le(1n+List.length(&2, Word(8n), Cr.Wasm.encode.codes(M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), [], Cr.Wasm.encode.len(Cr.Cir.Cell, cells)))),
    U32.to_nat(4294967295)):
  prog.size(Mc.Mach.code(), Mc.Mach.regs(), Cr.Wasm.encode.len(Cr.Cir.Cell, cells), 4294967295, M.val_MAX(), mach.nodes())

# the machine's module (funcs = []) decodes to itself, for fewer than 2^26 cells
def mach.round(+cells: List<&2, Cr.Cir.Cell>,
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool}) ->
  {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module(Mc.Mach.code(), Mc.Mach.regs(), cells))) ==
    Some{Cr.Cir.module(Mc.Mach.code(), Mc.Mach.regs(), cells)} : Maybe<&2, Wa.Wasm.Module>}:
  M.round.sized(Mc.Mach.code(), Mc.Mach.regs(), cells, 67108864, 4294967295, 50000, G.val_M2(), M.val_MAX(), {==},
    M.lt_le(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864), small),
    N.toLe(6n+Mc.Mach.regs(), U32.to_nat(50000), {==}), mach.size(cells))

# the code section of the machine's module with Mach.funcs(), for any cells
def mach.with.size(+cells: List<&2, Cr.Cir.Cell>) ->
  N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), Cr.Wasm.encode.len(Cr.Cir.Cell, cells))),
    Cr.Wasm.encode.codes(M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), Cr.Wasm.encode.len(Cr.Cir.Cell, cells))))),
    U32.to_nat(4294967295)):
  +h20 = N.le_trans(Nat.add(NS(Mc.Mach.code()), NFs(Mc.Mach.funcs())), N.D(16n, 1n), N.D(20n, 1n), mach.with.nodes(),
    N.le_rw_r(N.D(16n, 1n), N.D(4n, N.D(16n, 1n)), N.D(20n, 1n), N.D_add(4n, 16n, 20n, 1n, {==}), D.ge(4n, N.D(16n, 1n))))
  prog.with.size(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), Cr.Wasm.encode.len(Cr.Cir.Cell, cells), 4294967295, M.val_MAX(), mach.with.ooms(), h20)

# the machine's module with Mach.funcs() decodes to itself, for fewer than 2^26 cells
def mach.with.round(+cells: List<&2, Cr.Cir.Cell>,
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool}) ->
  {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells))) ==
    Some{Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells)} : Maybe<&2, Wa.Wasm.Module>}:
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +h256 = M.le.p256(4294967295, M.val_MAX())
  +hl : M.all.locals(M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), k), 50000) =
    (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{})))))))))))))
  +ht = N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, M.mod.with.ts(Mc.Mach.funcs())),
    Cr.Wasm.encode.functypes(M.mod.with.ts(Mc.Mach.funcs())))), 256n, U32.to_nat(4294967295), Unit{}, h256)
  +h3 = N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), k)),
    Cr.Wasm.encode.indices(M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), k)))), 256n, U32.to_nat(4294967295), Unit{}, h256)
  M.round.with.sized(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, 67108864, 4294967295, 50000, G.val_M2(), M.val_MAX(), {==},
    M.lt_le(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864), small), hl, ht, h3, mach.with.size(cells))
