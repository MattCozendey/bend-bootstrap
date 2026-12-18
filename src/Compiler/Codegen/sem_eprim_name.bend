# compiler: the loop of name_is_eq (Cg.emit_prim2, prim 34) in the in_func True form of the codegen proofs
# =========================================================================================================
# A copy of the machine's proof of M.prim2's loop (moves/prim_name.bend, ppn.*) for the loop that
# Cg.emit_prim2 writes: the scratch registers are 4+ar, 5+ar and 6+ar (Cg.r.ta, tb, tc), the heads
# are read in place (no k, t4), and the loop runs with in_func True. The writes of the loop are kept
# as the state epn.St(u, ar, A, B, C): u with the three scratch registers set.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/prims/spec.bend as Pr
import ../Machine/prims/impl.bend as PrP
import ../Machine/routines/out.bend as RO
import ../Machine/moves/ret.bend as Ret
import ../Machine/moves/call.bend as MvC
import ../Machine/moves/prim_paths.bend as PP
import ../Machine/moves/prim_name.bend as PN
import ./sem_spec.bend as SS
import ./sem_expr.bend as SE
import ./sem_inline_prims.bend as IPr
import ./sem_vm.bend as VM
import ./sem_vm_dec.bend as VD
import ./sem_vm_make.bend as VMK
import ./sem_prims.bend as SP
import ./sem_read_bool.bend as RB

def epn.file() -> Unit:
  Unit{}

# Section 1: the scratch registers and their writes
# -------------------------------------------------

def epn.d1(a: Nat) -> {Nat.is_eq(1n+a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      epn.d1(p)

def epn.d2(a: Nat) -> {Nat.is_eq(2n+a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      epn.d2(p)

def epn.e1(a: Nat) -> {Nat.is_eq(a, 1n+a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      epn.e1(p)

def epn.e2(a: Nat) -> {Nat.is_eq(a, 2n+a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      epn.e2(p)

# writes of two different registers commute
def epn.lcomm(xs: List<&2, U32>, i: Nat, j: Nat, +a: U32, +b: U32, +h: {Nat.is_eq(i, j) == False{} : Bool}) ->
  {List.set(&2, U32, List.set(&2, U32, xs, i, a), j, b) == List.set(&2, U32, List.set(&2, U32, xs, j, b), i, a) : List<&2, U32>}:
  match xs i j:
    case Nil{} _ _:
      {==}
    case Con{+y, +ys} 0n 0n:
      K.bool.ff({List.set(&2, U32, List.set(&2, U32, Con{y, ys}, 0n, a), 0n, b) == List.set(&2, U32, List.set(&2, U32, Con{y, ys}, 0n, b), 0n, a) : List<&2, U32>},
        Equal.sym(Bool, True{}, False{}, h))
    case Con{+y, +ys} 0n 1n+q:
      {==}
    case Con{+y, +ys} 1n+p 0n:
      {==}
    case Con{+y, +ys} 1n+p 1n+q:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{y, z},
        List.set(&2, U32, List.set(&2, U32, ys, p, a), q, b), List.set(&2, U32, List.set(&2, U32, ys, q, b), p, a),
        epn.lcomm(ys, p, q, a, b, h))

def epn.scomm(st: Cr.Cir.State, +i: Nat, +j: Nat, +a: U32, +b: U32, +h: {Nat.is_eq(i, j) == False{} : Bool}) ->
  {Lg.St.set(Lg.St.set(st, i, a), j, b) == Lg.St.set(Lg.St.set(st, j, b), i, a) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      Equal.cong(List<&2, U32>, Cr.Cir.State, z => Cr.Cir.State{z, cells, free, next, first, image, pages, limit, input, out, outn},
        List.set(&2, U32, List.set(&2, U32, regs, i, a), j, b), List.set(&2, U32, List.set(&2, U32, regs, j, b), i, a),
        epn.lcomm(regs, i, j, a, b, h))

# u with the scratch registers 4+ar, 5+ar, 6+ar set to A, B, C
def epn.St(u: Cr.Cir.State, +ar: Nat, +A: U32, +B: U32, +C: U32) -> Cr.Cir.State:
  Lg.St.set(Lg.St.set(Lg.St.set(u, 4n+ar, A), 5n+ar, B), 6n+ar, C)

def epn.ua(+u: Cr.Cir.State, +ar: Nat, +A: U32, +B: U32, +C: U32, +A2: U32) ->
  {Lg.St.set(epn.St(u, ar, A, B, C), 4n+ar, A2) == epn.St(u, ar, A2, B, C) : Cr.Cir.State}:
  +X = Lg.St.set(Lg.St.set(u, 4n+ar, A), 5n+ar, B)
  +e1 = epn.scomm(X, 6n+ar, 4n+ar, C, A2, epn.d2(ar))
  +e2 = epn.scomm(Lg.St.set(u, 4n+ar, A), 5n+ar, 4n+ar, B, A2, epn.d1(ar))
  +e3 = PP.ppb.set_set(u, 4n+ar, A, A2)
  +e23 = Equal.trans(Cr.Cir.State, Lg.St.set(X, 4n+ar, A2), Lg.St.set(Lg.St.set(Lg.St.set(u, 4n+ar, A), 4n+ar, A2), 5n+ar, B),
    Lg.St.set(Lg.St.set(u, 4n+ar, A2), 5n+ar, B), e2,
    Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.set(z, 5n+ar, B), Lg.St.set(Lg.St.set(u, 4n+ar, A), 4n+ar, A2), Lg.St.set(u, 4n+ar, A2), e3))
  Equal.trans(Cr.Cir.State, Lg.St.set(Lg.St.set(X, 6n+ar, C), 4n+ar, A2), Lg.St.set(Lg.St.set(X, 4n+ar, A2), 6n+ar, C), epn.St(u, ar, A2, B, C),
    e1, Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.set(z, 6n+ar, C), Lg.St.set(X, 4n+ar, A2), Lg.St.set(Lg.St.set(u, 4n+ar, A2), 5n+ar, B), e23))

def epn.ub(+u: Cr.Cir.State, +ar: Nat, +A: U32, +B: U32, +C: U32, +B2: U32) ->
  {Lg.St.set(epn.St(u, ar, A, B, C), 5n+ar, B2) == epn.St(u, ar, A, B2, C) : Cr.Cir.State}:
  +Y = Lg.St.set(u, 4n+ar, A)
  Equal.trans(Cr.Cir.State, Lg.St.set(Lg.St.set(Lg.St.set(Y, 5n+ar, B), 6n+ar, C), 5n+ar, B2),
    Lg.St.set(Lg.St.set(Lg.St.set(Y, 5n+ar, B), 5n+ar, B2), 6n+ar, C), epn.St(u, ar, A, B2, C),
    epn.scomm(Lg.St.set(Y, 5n+ar, B), 6n+ar, 5n+ar, C, B2, epn.d1(ar)),
    Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.set(z, 6n+ar, C), Lg.St.set(Lg.St.set(Y, 5n+ar, B), 5n+ar, B2), Lg.St.set(Y, 5n+ar, B2),
      PP.ppb.set_set(Y, 5n+ar, B, B2)))

def epn.uc(+u: Cr.Cir.State, +ar: Nat, +A: U32, +B: U32, +C: U32, +C2: U32) ->
  {Lg.St.set(epn.St(u, ar, A, B, C), 6n+ar, C2) == epn.St(u, ar, A, B, C2) : Cr.Cir.State}:
  PP.ppb.set_set(Lg.St.set(Lg.St.set(u, 4n+ar, A), 5n+ar, B), 6n+ar, C, C2)

def epn.ea_a(+s: Cr.Cir.State, +u: Cr.Cir.State, +ar: Nat, +A: U32, +B: U32, +C: U32, +v: U32,
  +ea: {s == epn.St(u, ar, A, B, C) : Cr.Cir.State}) -> {Lg.St.set(s, 4n+ar, v) == epn.St(u, ar, v, B, C) : Cr.Cir.State}:
  Equal.trans(Cr.Cir.State, Lg.St.set(s, 4n+ar, v), Lg.St.set(epn.St(u, ar, A, B, C), 4n+ar, v), epn.St(u, ar, v, B, C),
    Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.set(z, 4n+ar, v), s, epn.St(u, ar, A, B, C), ea), epn.ua(u, ar, A, B, C, v))

def epn.ea_b(+s: Cr.Cir.State, +u: Cr.Cir.State, +ar: Nat, +A: U32, +B: U32, +C: U32, +v: U32,
  +ea: {s == epn.St(u, ar, A, B, C) : Cr.Cir.State}) -> {Lg.St.set(s, 5n+ar, v) == epn.St(u, ar, A, v, C) : Cr.Cir.State}:
  Equal.trans(Cr.Cir.State, Lg.St.set(s, 5n+ar, v), Lg.St.set(epn.St(u, ar, A, B, C), 5n+ar, v), epn.St(u, ar, A, v, C),
    Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.set(z, 5n+ar, v), s, epn.St(u, ar, A, B, C), ea), epn.ub(u, ar, A, B, C, v))

def epn.ea_c(+s: Cr.Cir.State, +u: Cr.Cir.State, +ar: Nat, +A: U32, +B: U32, +C: U32, +v: U32,
  +ea: {s == epn.St(u, ar, A, B, C) : Cr.Cir.State}) -> {Lg.St.set(s, 6n+ar, v) == epn.St(u, ar, A, B, v) : Cr.Cir.State}:
  Equal.trans(Cr.Cir.State, Lg.St.set(s, 6n+ar, v), Lg.St.set(epn.St(u, ar, A, B, C), 6n+ar, v), epn.St(u, ar, A, B, v),
    Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.set(z, 6n+ar, v), s, epn.St(u, ar, A, B, C), ea), epn.uc(u, ar, A, B, C, v))

def epn.lt(+s: Cr.Cir.State, +u: Cr.Cir.State, +r: Nat, +hn: {Lg.St.nregs(s) == Lg.St.nregs(u) : Nat},
  +hr: {Nat.is_lt(r, Lg.St.nregs(u)) == True{} : Bool}) -> {Nat.is_lt(r, Lg.St.nregs(s)) == True{} : Bool}:
  %Equal.sym(Nat, Lg.St.nregs(s), Lg.St.nregs(u), hn) : {Nat.is_lt(r, _) == True{} : Bool}
  hr

def epn.hn_set(+s: Cr.Cir.State, +u: Cr.Cir.State, +r: Nat, +v: U32,
  +hn: {Lg.St.nregs(s) == Lg.St.nregs(u) : Nat}) -> {Lg.St.nregs(Lg.St.set(s, r, v)) == Lg.St.nregs(u) : Nat}:
  Equal.trans(Nat, Lg.St.nregs(Lg.St.set(s, r, v)), Lg.St.nregs(s), Lg.St.nregs(u), Lg.nregs.set(s, r, v), hn)

# Section 2: the loop, as Cg.emit_prim2 writes it (ta = 4+ar, tb = 5+ar, tc = 6+ar)
# ---------------------------------------------------------------------------------

def epn.cnd(+ar: Nat) -> Cr.Cir.Expr:
  Mc.M.or(Mc.M.eq(Mc.M.g(6n+ar), Mc.M.c(1)), Mc.M.eq(Mc.M.g(6n+ar), Mc.M.c(4)))

def epn.cc(+ar: Nat) -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(4n+ar)), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.tag(Mc.M.g(5n+ar)), Mc.M.c(Mc.T.con())))

def epn.w8(+ar: Nat) -> Cr.Cir.Expr:
  Mc.M.and(
    Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(4n+ar))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(4n+ar))), Mc.M.c(8))),
    Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(5n+ar))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(5n+ar))), Mc.M.c(8))))

def epn.ne(+ar: Nat) -> Cr.Cir.Expr:
  Mc.M.ne(Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(4n+ar))), Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(5n+ar))))

def epn.when(+ar: Nat) -> Cr.Cir.Stmt:
  Mc.M.when(epn.ne(ar), Mc.M.set(6n+ar, Mc.M.c(4)))

def epn.adv(+ar: Nat) -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(4n+ar, Mc.M.f(3n, Mc.M.g(4n+ar))), Mc.M.set(5n+ar, Mc.M.f(3n, Mc.M.g(5n+ar)))])

def epn.inner(+ar: Nat) -> Cr.Cir.Stmt:
  Mc.M.do([epn.when(ar), Mc.M.set(4n+ar, Mc.M.f(3n, Mc.M.g(4n+ar))), Mc.M.set(5n+ar, Mc.M.f(3n, Mc.M.g(5n+ar)))])

def epn.ccb(+ar: Nat) -> Cr.Cir.Stmt:
  Mc.M.if(epn.w8(ar), epn.inner(ar), Mc.M.set(6n+ar, Mc.M.c(0)))

def epn.nn(+ar: Nat) -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.g(4n+ar), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.g(5n+ar), Mc.M.c(Mc.I.nil())))

def epn.nnb(+ar: Nat) -> Cr.Cir.Stmt:
  Mc.M.set(6n+ar, Mc.M.pick(Mc.M.eq(Mc.M.g(6n+ar), Mc.M.c(1)), Mc.M.c(3), Mc.M.c(2)))

def epn.mix(+ar: Nat) -> Cr.Cir.Expr:
  Mc.M.or(Mc.M.and(Mc.M.eq(Mc.M.g(4n+ar), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.tag(Mc.M.g(5n+ar)), Mc.M.c(Mc.T.con()))),
    Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(4n+ar)), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(5n+ar), Mc.M.c(Mc.I.nil()))))

def epn.mixs(+ar: Nat) -> Cr.Cir.Stmt:
  Mc.M.if(epn.mix(ar), Mc.M.set(6n+ar, Mc.M.c(2)), Mc.M.set(6n+ar, Mc.M.c(0)))

def epn.rest(+ar: Nat) -> Cr.Cir.Stmt:
  Mc.M.if(epn.nn(ar), epn.nnb(ar), epn.mixs(ar))

def epn.body(+ar: Nat) -> Cr.Cir.Stmt:
  Mc.M.if(epn.cc(ar), epn.ccb(ar), epn.rest(ar))

def epn.while(+ar: Nat) -> Cr.Cir.Stmt:
  Mc.M.while(epn.cnd(ar), epn.body(ar))

# Section 3: Lg.Tot.go steps with in_func True
# --------------------------------------------

def epn.if_b(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +cb: Bool,
  +he: {Cr.Cir.eval.in(True{}, c, st) == Some{Bool.to_u32(cb)} : Maybe<&2, U32>},
  ht: @+h: {cb == True{} : Bool} -> Lg.Tot.go(funcs, True{}, y, st, b, Q, H),
  hf: @+h: {cb == False{} : Bool} -> Lg.Tot.go(funcs, True{}, n, st, b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.if(c, y, n), st, b, Q, H):
  Lg.tot.if.go(funcs, True{}, c, y, n, st, b, Q, H, Bool.to_u32(cb), he,
    K.bool.case(cb, Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(cb)), n, y), st, b, Q, H),
      +h1 => (%Equal.sym(Bool, cb, True{}, h1) : Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(_)), n, y), st, b, Q, H); ht(h1)),
      +h0 => (%Equal.sym(Bool, cb, False{}, h0) : Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(_)), n, y), st, b, Q, H); hf(h0))))

def epn.seq(+funcs: List<&2, Cr.Cir.Func>, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  t: Lg.Tot.go(funcs, True{}, a, st, b, s => Lg.Tot.go(funcs, True{}, c, s, b, Q, H), H)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{a, c}, st, b, Q, H):
  Lg.tot.seq.go(funcs, True{}, a, c, st, b, Q, H, t)

def epn.nop(+funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  q: Q(st)) -> Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, st, b, Q, H):
  (0n, q)

def epn.set(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval.in(True{}, e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  q: Q(Lg.St.set(st, r, v))) -> Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.set{r, e}, st, b, Q, H):
  (0n, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.set(r, Cr.Cir.eval.in(True{}, e, st), st), Cr.Cir.Out.next{Lg.St.set(st, r, v)},
    SE.se.exec.set.ok(r, e, st, v, he, hr)) : Lg.Ok(_, Lg.Lim(st), b, Q, H); q))

def epn.seq_set(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval.in(True{}, e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  tc: Lg.Tot.go(funcs, True{}, c, Lg.St.set(st, r, v), b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{r, e}, c}, st, b, Q, H):
  epn.seq(funcs, Cr.Cir.Stmt.set{r, e}, c, st, b, Q, H,
    epn.set(funcs, r, e, st, b, s => Lg.Tot.go(funcs, True{}, c, s, b, Q, H), H, v, he, hr, tc))

def epn.set1(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval.in(True{}, e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  q: Q(Lg.St.set(st, r, v))) -> Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.set(r, e)]), st, b, Q, H):
  epn.seq_set(funcs, r, e, Cr.Cir.Stmt.nop{}, st, b, Q, H, v, he, hr, epn.nop(funcs, Lg.St.set(st, r, v), b, Q, H, q))

def epn.when_no(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +body: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +cb: Bool,
  +he: {Cr.Cir.eval.in(True{}, c, st) == Some{Bool.to_u32(cb)} : Maybe<&2, U32>}, +hf: {cb == False{} : Bool}, q: Q(st)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.when(c, body), st, b, Q, H):
  epn.if_b(funcs, c, body, Cr.Cir.Stmt.nop{}, st, b, Q, H, cb, he,
    +h => K.bool.tf2(Lg.Tot.go(funcs, True{}, body, st, b, Q, H), cb, h, hf),
    +_ => epn.nop(funcs, st, b, Q, H, q))

# the value of a field (or the tag) of a cell of u, read in s
def epn.ev_fd(+k: Nat, +e: Cr.Cir.Expr, +s: Cr.Cir.State, +u: Cr.Cir.State, +i: U32,
  +he: {Cr.Cir.eval.in(True{}, e, s) == Some{i} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(s, i) == True{} : Bool},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.f(k, e), s) == Some{Hp.Fd(k, Lg.St.cells(u), i)} : Maybe<&2, U32>}:
  %ec : {Cr.Cir.eval.in(True{}, Mc.M.f(k, e), s) == Some{Hp.Fd(k, _, i)} : Maybe<&2, U32>}
  IPr.ip.eval_field(k, e, s, i, he, hc)

def epn.ev_tg(+e: Cr.Cir.Expr, +s: Cr.Cir.State, +u: Cr.Cir.State, +i: U32,
  +he: {Cr.Cir.eval.in(True{}, e, s) == Some{i} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(s, i) == True{} : Bool},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.tag(e), s) == Some{Hp.Tg(Lg.St.cells(u), i)} : Maybe<&2, U32>}:
  IPr.ip.eval_op(Cr.Cir.Op.and{}, Mc.M.f(0n, e), Mc.M.c(63), s, Hp.Fd(0n, Lg.St.cells(u), i), 63,
    epn.ev_fd(0n, e, s, u, i, he, hc, ec), {==})

def epn.ev_and(+a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +ba: Bool, +bb: Bool,
  +ha: {Cr.Cir.eval.in(True{}, a, st) == Some{Bool.to_u32(ba)} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval.in(True{}, b, st) == Some{Bool.to_u32(bb)} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.and(a, b), st) == Some{Bool.to_u32(Bool.and(ba, bb))} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.and(a, b), st), Some{U32.and(Bool.to_u32(ba), Bool.to_u32(bb))}, Some{Bool.to_u32(Bool.and(ba, bb))},
    IPr.ip.eval_op(Cr.Cir.Op.and{}, a, b, st, Bool.to_u32(ba), Bool.to_u32(bb), ha, hb),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Bool.to_u32(ba), Bool.to_u32(bb)), Bool.to_u32(Bool.and(ba, bb)), PP.pp.b2u_and(ba, bb)))

def epn.ev_or(+a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +ba: Bool, +bb: Bool,
  +ha: {Cr.Cir.eval.in(True{}, a, st) == Some{Bool.to_u32(ba)} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval.in(True{}, b, st) == Some{Bool.to_u32(bb)} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.or(a, b), st) == Some{Bool.to_u32(Bool.or(ba, bb))} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.or(a, b), st), Some{U32.or(Bool.to_u32(ba), Bool.to_u32(bb))}, Some{Bool.to_u32(Bool.or(ba, bb))},
    IPr.ip.eval_op(Cr.Cir.Op.or{}, a, b, st, Bool.to_u32(ba), Bool.to_u32(bb), ha, hb),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.or(Bool.to_u32(ba), Bool.to_u32(bb)), Bool.to_u32(Bool.or(ba, bb)), PP.pp.b2u_or(ba, bb)))

# Section 4: the walk (from moves/prim_name.bend, ppn.K .. ppn.loop)
# -------------------------------------------------------------------

# the loop's continuation, for flag fl and the pair (ta, tb) still to compare
def epn.K(+x: Hp.Cx, +u: Cr.Cir.State, +ar: Nat, -Q: Cr.Cir.State -> Type, +fl: Bool, +ta: Bk.Term, +tb: Bk.Term) -> Type:
  @+s2: Cr.Cir.State -> @+v: U32 -> @+A: U32 -> @+B: U32 ->
    @+ea: {s2 == epn.St(u, ar, A, B, v) : Cr.Cir.State} ->
    @+hv: {Lg.Reg(s2, 6n+ar) == Some{v} : Maybe<&2, U32>} ->
    @+hc: {Lg.St.cells(s2) == Lg.St.cells(u) : Cr.Cir.Cells} ->
    Or({v == 0 : U32}, &eq:Bool -> Pair({v == Bool.pick(U32, Bool.and(fl, eq), 3, 2) : U32}, Pr.NamePair(Hp.Cx.ds(x), ta, tb, eq))) -> Q(s2)

# the loop stops: 6+ar is v0, not 1 or 4
def epn.exit(+funcs: List<&2, Cr.Cir.Func>, +ar: Nat, +s: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v0: U32,
  +h3: {Lg.Reg(s, 6n+ar) == Some{v0} : Maybe<&2, U32>},
  +hz: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.or{}, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 1), Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 4))) == True{} : Bool},
  q: Q(s)) -> Lg.Tot.go(funcs, True{}, epn.while(ar), s, b, Q, H):
  Lg.tot.while.done.go(funcs, True{}, epn.cnd(ar), epn.body(ar), s, b, Q, H,
    Cr.Cir.op.eval(Cr.Cir.Op.or{}, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 1), Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 4)),
    IPr.ip.eval_op(Cr.Cir.Op.or{}, Mc.M.eq(Mc.M.g(6n+ar), Mc.M.c(1)), Mc.M.eq(Mc.M.g(6n+ar), Mc.M.c(4)), s,
      Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 1), Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 4),
      IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(6n+ar), Mc.M.c(1), s, v0, 1, h3, {==}),
      IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(6n+ar), Mc.M.c(4), s, v0, 4, h3, {==})),
    hz, q)

# one more round: 6+ar is 1 or 4
def epn.step(+funcs: List<&2, Cr.Cir.Func>, +ar: Nat, +s: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +fl: Bool,
  +h3: {Lg.Reg(s, 6n+ar) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  t: Lg.Tot.go(funcs, True{}, epn.body(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H)) -> Lg.Tot.go(funcs, True{}, epn.while(ar), s, b, Q, H):
  +v0 = Bool.pick(U32, fl, 1, 4)
  Lg.tot.while.step.go(funcs, True{}, epn.cnd(ar), epn.body(ar), s, b, Q, H,
    Cr.Cir.op.eval(Cr.Cir.Op.or{}, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 1), Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 4)),
    IPr.ip.eval_op(Cr.Cir.Op.or{}, Mc.M.eq(Mc.M.g(6n+ar), Mc.M.c(1)), Mc.M.eq(Mc.M.g(6n+ar), Mc.M.c(4)), s,
      Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 1), Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 4),
      IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(6n+ar), Mc.M.c(1), s, v0, 1, h3, {==}),
      IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(6n+ar), Mc.M.c(4), s, v0, 4, h3, {==})),
    PN.ppn.cnd_nz(fl), t)

# set 6+ar = v0 (done by the caller), then the loop stops with result r
def epn.fin(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +ar: Nat,
  +hla: {Nat.is_lt(4n+ar, Lg.St.nregs(u)) == True{} : Bool}, +hlb: {Nat.is_lt(5n+ar, Lg.St.nregs(u)) == True{} : Bool},
  +hlc: {Nat.is_lt(6n+ar, Lg.St.nregs(u)) == True{} : Bool}, +s: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +fl: Bool, +ta: Bk.Term, +tb: Bk.Term, +a1: U32, +a2: U32,
  +ea: {s == epn.St(u, ar, a1, a2, Bool.pick(U32, fl, 1, 4)) : Cr.Cir.State},
  +hn: {Lg.St.nregs(s) == Lg.St.nregs(u) : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +v0: U32,
  +hz: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.or{}, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 1), Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 4))) == True{} : Bool},
  r: Or({v0 == 0 : U32}, &eq:Bool -> Pair({v0 == Bool.pick(U32, Bool.and(fl, eq), 3, 2) : U32}, Pr.NamePair(Hp.Cx.ds(x), ta, tb, eq))),
  k: epn.K(x, u, ar, Q, fl, ta, tb)) -> Lg.Tot.go(funcs, True{}, epn.while(ar), Lg.St.set(s, 6n+ar, v0), b, Q, H):
  +lt = epn.lt(s, u, 6n+ar, hn, hlc)
  +s5 = Lg.St.set(s, 6n+ar, v0)
  +h5 = MvC.cl.reg_set_eq(s, 6n+ar, v0, lt)
  epn.exit(funcs, ar, s5, b, Q, H, v0, h5, hz,
    k(s5, v0, a1, a2, epn.ea_c(s, u, ar, a1, a2, Bool.pick(U32, fl, 1, 4), v0, ea), h5, PN.ppn.ec_set(s, u, 6n+ar, v0, ec), r))

# after the bytes: 4+ar = tail 1, 5+ar = tail 2, and the loop goes on
def epn.b_adv(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +ar: Nat,
  +hla: {Nat.is_lt(4n+ar, Lg.St.nregs(u)) == True{} : Bool}, +hlb: {Nat.is_lt(5n+ar, Lg.St.nregs(u)) == True{} : Bool},
  +hlc: {Nat.is_lt(6n+ar, Lg.St.nregs(u)) == True{} : Bool}, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gf: Nat, +g2: Nat, +tl1: Bk.Term, +tl2: Bk.Term, +xa: Word(8n), +xb: Word(8n), +fl: Bool, +be: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, 4n+ar) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, 5n+ar) == Some{a2} : Maybe<&2, U32>},
  +h3: {Lg.Reg(s, 6n+ar) == Some{Bool.pick(U32, Bool.and(fl, be), 1, 4)} : Maybe<&2, U32>},
  +ea: {s == epn.St(u, ar, a1, a2, Bool.pick(U32, Bool.and(fl, be), 1, 4)) : Cr.Cir.State},
  +hn: {Lg.St.nregs(s) == Lg.St.nregs(u) : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {PN.ppn.Ifn(s) == PN.ppn.Ifn(u) : List<&2, U32>},
  +ic1: {Lg.St.is_cell(u, a1) == True{} : Bool}, +ic2: {Lg.St.is_cell(u, a2) == True{} : Bool},
  +ot1: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, Hp.Fd(3n, Lg.St.cells(u), a1), tl1),
  +ot2: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), g2, Hp.Fd(3n, Lg.St.cells(u), a2), tl2),
  +eta: {ta == Pr.T.con(Pr.T.byte(xa), tl1) : Bk.Term},
  +etb: {tb == Pr.T.con(Pr.T.byte(xb), tl2) : Bk.Term},
  +hbb: {be == Sd.Byte.is_eq(xa, xb) : Bool},
  k: epn.K(x, u, ar, Q, fl, ta, tb),
  rec: @+s5: Cr.Cir.State -> @+n1: U32 -> @+n2: U32 -> @+t1: Bk.Term -> @+t2: Bk.Term -> @+gy2: Nat -> @+fl2: Bool ->
    @+h1x: {Lg.Reg(s5, 4n+ar) == Some{n1} : Maybe<&2, U32>} -> @+h2x: {Lg.Reg(s5, 5n+ar) == Some{n2} : Maybe<&2, U32>} -> @+h3x: {Lg.Reg(s5, 6n+ar) == Some{Bool.pick(U32, fl2, 1, 4)} : Maybe<&2, U32>} ->
    @+eax: {s5 == epn.St(u, ar, n1, n2, Bool.pick(U32, fl2, 1, 4)) : Cr.Cir.State} ->
    @+hnx: {Lg.St.nregs(s5) == Lg.St.nregs(u) : Nat} -> @+ecx: {Lg.St.cells(s5) == Lg.St.cells(u) : Cr.Cir.Cells} ->
    @+eix: {PN.ppn.Ifn(s5) == PN.ppn.Ifn(u) : List<&2, U32>} ->
    @+ozx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, n1, t1) -> @+oyx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy2, n2, t2) ->
    @kx: epn.K(x, u, ar, Q, fl2, t1, t2) -> Lg.Tot.go(funcs, True{}, epn.while(ar), s5, b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, epn.adv(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H):
  +C = Bool.pick(U32, Bool.and(fl, be), 1, 4)
  +n1 = Hp.Fd(3n, Lg.St.cells(u), a1)
  +n2 = Hp.Fd(3n, Lg.St.cells(u), a2)
  +lt1 = epn.lt(s, u, 4n+ar, hn, hla)
  +s1 = Lg.St.set(s, 4n+ar, n1)
  +hn1 = epn.hn_set(s, u, 4n+ar, n1, hn)
  +ec1 = PN.ppn.ec_set(s, u, 4n+ar, n1, ec)
  +ei1 = PN.ppn.ei_set(s, u, 4n+ar, n1, ei)
  +ea1 = epn.ea_a(s, u, ar, a1, a2, C, n1, ea)
  +lt2 = epn.lt(s1, u, 5n+ar, hn1, hlb)
  +s2 = Lg.St.set(s1, 5n+ar, n2)
  +h2a = PP.pp.reg_keep(s, 4n+ar, n1, 5n+ar, a2, lt1, epn.e1(ar), h2)
  +h1b = PP.pp.reg_keep(s1, 5n+ar, n2, 4n+ar, n1, lt2, epn.d1(ar), MvC.cl.reg_set_eq(s, 4n+ar, n1, lt1))
  +h3b = PP.pp.reg_keep(s1, 5n+ar, n2, 6n+ar, C, lt2, epn.e1(ar),
    PP.pp.reg_keep(s, 4n+ar, n1, 6n+ar, C, lt1, epn.e2(ar), h3))
  epn.seq_set(funcs, 4n+ar, Mc.M.f(3n, Mc.M.g(4n+ar)), Mc.M.do([Mc.M.set(5n+ar, Mc.M.f(3n, Mc.M.g(5n+ar)))]),
    s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H, n1,
    epn.ev_fd(3n, Mc.M.g(4n+ar), s, u, a1, h1, PN.ppn.ic(s, u, a1, ei, ic1), ec), lt1,
    epn.set1(funcs, 5n+ar, Mc.M.f(3n, Mc.M.g(5n+ar)), s1, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H, n2,
      epn.ev_fd(3n, Mc.M.g(5n+ar), s1, u, a2, h2a, PN.ppn.ic(s1, u, a2, ei1, ic2), ec1), lt2,
      rec(s2, n1, n2, tl1, tl2, g2, Bool.and(fl, be), h1b, MvC.cl.reg_set_eq(s1, 5n+ar, n2, lt2), h3b,
        epn.ea_b(s1, u, ar, n1, a2, C, n2, ea1),
        epn.hn_set(s1, u, 5n+ar, n2, hn1), PN.ppn.ec_set(s1, u, 5n+ar, n2, ec1), PN.ppn.ei_set(s1, u, 5n+ar, n2, ei1),
        ot1, ot2,
        +s9 => +v => +A9 => +B9 => +ea9 => +hv => +hc => r =>
          k(s9, v, A9, B9, ea9, hv, hc, PN.ppn.tr(Hp.Cx.ds(x), fl, be, xa, xb, ta, tb, tl1, tl2, v, eta, etb, hbb, r)))))

# the when of the byte compare, by the value be of the compare
def epn.adv_go(be: Bool, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +ar: Nat,
  +hla: {Nat.is_lt(4n+ar, Lg.St.nregs(u)) == True{} : Bool}, +hlb: {Nat.is_lt(5n+ar, Lg.St.nregs(u)) == True{} : Bool},
  +hlc: {Nat.is_lt(6n+ar, Lg.St.nregs(u)) == True{} : Bool}, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gf: Nat, +g2: Nat, +tl1: Bk.Term, +tl2: Bk.Term, +xa: Word(8n), +xb: Word(8n), +fl: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, 4n+ar) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, 5n+ar) == Some{a2} : Maybe<&2, U32>},
  +h3: {Lg.Reg(s, 6n+ar) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  +ea: {s == epn.St(u, ar, a1, a2, Bool.pick(U32, fl, 1, 4)) : Cr.Cir.State},
  +hn: {Lg.St.nregs(s) == Lg.St.nregs(u) : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {PN.ppn.Ifn(s) == PN.ppn.Ifn(u) : List<&2, U32>},
  +ic1: {Lg.St.is_cell(u, a1) == True{} : Bool}, +ic2: {Lg.St.is_cell(u, a2) == True{} : Bool},
  +ot1: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, Hp.Fd(3n, Lg.St.cells(u), a1), tl1),
  +ot2: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), g2, Hp.Fd(3n, Lg.St.cells(u), a2), tl2),
  +eta: {ta == Pr.T.con(Pr.T.byte(xa), tl1) : Bk.Term},
  +etb: {tb == Pr.T.con(Pr.T.byte(xb), tl2) : Bk.Term},
  +hbb: {be == Sd.Byte.is_eq(xa, xb) : Bool},
  +hne: {Cr.Cir.eval.in(True{}, epn.ne(ar), s) == Some{Bool.to_u32(Bool.not(be))} : Maybe<&2, U32>},
  k: epn.K(x, u, ar, Q, fl, ta, tb),
  rec: @+s5: Cr.Cir.State -> @+n1: U32 -> @+n2: U32 -> @+t1: Bk.Term -> @+t2: Bk.Term -> @+gy2: Nat -> @+fl2: Bool ->
    @+h1x: {Lg.Reg(s5, 4n+ar) == Some{n1} : Maybe<&2, U32>} -> @+h2x: {Lg.Reg(s5, 5n+ar) == Some{n2} : Maybe<&2, U32>} -> @+h3x: {Lg.Reg(s5, 6n+ar) == Some{Bool.pick(U32, fl2, 1, 4)} : Maybe<&2, U32>} ->
    @+eax: {s5 == epn.St(u, ar, n1, n2, Bool.pick(U32, fl2, 1, 4)) : Cr.Cir.State} ->
    @+hnx: {Lg.St.nregs(s5) == Lg.St.nregs(u) : Nat} -> @+ecx: {Lg.St.cells(s5) == Lg.St.cells(u) : Cr.Cir.Cells} ->
    @+eix: {PN.ppn.Ifn(s5) == PN.ppn.Ifn(u) : List<&2, U32>} ->
    @+ozx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, n1, t1) -> @+oyx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy2, n2, t2) ->
    @kx: epn.K(x, u, ar, Q, fl2, t1, t2) -> Lg.Tot.go(funcs, True{}, epn.while(ar), s5, b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, epn.inner(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H):
  match be:
    case True{}:
      epn.seq(funcs, epn.when(ar), epn.adv(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H,
        epn.when_no(funcs, epn.ne(ar), Mc.M.set(6n+ar, Mc.M.c(4)), s, b, s8 => Lg.Tot.go(funcs, True{}, epn.adv(ar), s8, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H), H, False{}, hne, {==},
          epn.b_adv(funcs, x, u, ar, hla, hlb, hlc, s, a1, a2, ta, tb, gf, g2, tl1, tl2, xa, xb, fl, True{}, b, Q, H, h1, h2,
            (%PN.ppn.pk_t0(fl) : {Lg.Reg(s, 6n+ar) == Some{_} : Maybe<&2, U32>}; h3),
            (%PN.ppn.pk_t0(fl) : {s == epn.St(u, ar, a1, a2, _) : Cr.Cir.State}; ea),
            hn, ec, ei, ic1, ic2, ot1, ot2, eta, etb, hbb, k, rec)))
    case False{}:
      +lt3 = epn.lt(s, u, 6n+ar, hn, hlc)
      +s5 = Lg.St.set(s, 6n+ar, 4)
      epn.seq(funcs, epn.when(ar), epn.adv(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H,
        epn.if_b(funcs, epn.ne(ar), Mc.M.set(6n+ar, Mc.M.c(4)), Cr.Cir.Stmt.nop{}, s, b, s8 => Lg.Tot.go(funcs, True{}, epn.adv(ar), s8, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H), H, True{}, hne,
          +_ => epn.set(funcs, 6n+ar, Mc.M.c(4), s, b, s8 => Lg.Tot.go(funcs, True{}, epn.adv(ar), s8, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H), H, 4, {==}, lt3,
            epn.b_adv(funcs, x, u, ar, hla, hlb, hlc, s5, a1, a2, ta, tb, gf, g2, tl1, tl2, xa, xb, fl, False{}, b, Q, H,
              PP.pp.reg_keep(s, 6n+ar, 4, 4n+ar, a1, lt3, epn.d2(ar), h1),
              PP.pp.reg_keep(s, 6n+ar, 4, 5n+ar, a2, lt3, epn.d1(ar), h2),
              (%PN.ppn.pk_f0(fl) : {Lg.Reg(s5, 6n+ar) == Some{_} : Maybe<&2, U32>}; MvC.cl.reg_set_eq(s, 6n+ar, 4, lt3)),
              (%PN.ppn.pk_f0(fl) : {s5 == epn.St(u, ar, a1, a2, _) : Cr.Cir.State}; epn.ea_c(s, u, ar, a1, a2, Bool.pick(U32, fl, 1, 4), 4, ea)),
              epn.hn_set(s, u, 6n+ar, 4, hn), PN.ppn.ec_set(s, u, 6n+ar, 4, ec), PN.ppn.ei_set(s, u, 6n+ar, 4, ei),
              ic1, ic2, ot1, ot2, eta, etb, hbb, k, rec)),
          +h => K.bool.ff(Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, s, b, s8 => Lg.Tot.go(funcs, True{}, epn.adv(ar), s8, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H), H), Equal.sym(Bool, True{}, False{}, h))))

# both heads are bytes: compare them, then go on
def epn.byt(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +ar: Nat,
  +hla: {Nat.is_lt(4n+ar, Lg.St.nregs(u)) == True{} : Bool}, +hlb: {Nat.is_lt(5n+ar, Lg.St.nregs(u)) == True{} : Bool},
  +hlc: {Nat.is_lt(6n+ar, Lg.St.nregs(u)) == True{} : Bool}, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gf: Nat, +f1: Nat, +f2: Nat, +hh1: Bk.Term, +hh2: Bk.Term, +tl1: Bk.Term, +tl2: Bk.Term, +fl: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, 4n+ar) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, 5n+ar) == Some{a2} : Maybe<&2, U32>},
  +h3: {Lg.Reg(s, 6n+ar) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  +ea: {s == epn.St(u, ar, a1, a2, Bool.pick(U32, fl, 1, 4)) : Cr.Cir.State},
  +hn: {Lg.St.nregs(s) == Lg.St.nregs(u) : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {PN.ppn.Ifn(s) == PN.ppn.Ifn(u) : List<&2, U32>},
  +ic1: {Lg.St.is_cell(u, a1) == True{} : Bool}, +ic2: {Lg.St.is_cell(u, a2) == True{} : Bool},
  +hoh1: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f1, Hp.Fd(2n, Lg.St.cells(u), a1), hh1), +hoh2: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(2n, Lg.St.cells(u), a2), hh2),
  +et1: {ta == Pr.T.con(hh1, tl1) : Bk.Term}, +et2: {tb == Pr.T.con(hh2, tl2) : Bk.Term},
  +ot1: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, Hp.Fd(3n, Lg.St.cells(u), a1), tl1), +ot2: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(3n, Lg.St.cells(u), a2), tl2),
  +hcw: {True{} == Bool.and(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8)), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8))) : Bool},
  k: epn.K(x, u, ar, Q, fl, ta, tb),
  rec: @+s5: Cr.Cir.State -> @+n1: U32 -> @+n2: U32 -> @+t1: Bk.Term -> @+t2: Bk.Term -> @+gy2: Nat -> @+fl2: Bool ->
    @+h1x: {Lg.Reg(s5, 4n+ar) == Some{n1} : Maybe<&2, U32>} -> @+h2x: {Lg.Reg(s5, 5n+ar) == Some{n2} : Maybe<&2, U32>} -> @+h3x: {Lg.Reg(s5, 6n+ar) == Some{Bool.pick(U32, fl2, 1, 4)} : Maybe<&2, U32>} ->
    @+eax: {s5 == epn.St(u, ar, n1, n2, Bool.pick(U32, fl2, 1, 4)) : Cr.Cir.State} ->
    @+hnx: {Lg.St.nregs(s5) == Lg.St.nregs(u) : Nat} -> @+ecx: {Lg.St.cells(s5) == Lg.St.cells(u) : Cr.Cir.Cells} ->
    @+eix: {PN.ppn.Ifn(s5) == PN.ppn.Ifn(u) : List<&2, U32>} ->
    @+ozx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, n1, t1) -> @+oyx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy2, n2, t2) ->
    @kx: epn.K(x, u, ar, Q, fl2, t1, t2) -> Lg.Tot.go(funcs, True{}, epn.while(ar), s5, b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, epn.inner(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H):
  +hc = Equal.sym(Bool, True{}, Bool.and(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8)), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8))), hcw)
  +hL = K.bool.and_l(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8)), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8)), hc)
  +hR = K.bool.and_r(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8)), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8)), hc)
  +hA19 = K.bool.and_l(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8), hL)
  +hA8 = K.bool.and_r(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8), hL)
  +hB19 = K.bool.and_l(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8), hR)
  +hB8 = K.bool.and_r(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8), hR)
  +evA = RO.out.ok_tm(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f1, Hp.Fd(2n, Lg.St.cells(u), a1), hh1, hoh1)
  +evB = RO.out.ok_tm(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(2n, Lg.St.cells(u), a2), hh2, hoh2)
  +eb1 = PN.ppn.byte_t(f1, x, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1), hh1, evA, hA19, hA8)
  +eb2 = PN.ppn.byte_t(f2, x, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2), hh2, evB, hB19, hB8)
  +hz1 = PN.ppn.byte_z(f1, x, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1), hh1, evA, hA19, hA8)
  +hz2 = PN.ppn.byte_z(f2, x, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2), hh2, evB, hB19, hB8)
  +X3 = Hp.Fd(3n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1))
  +Y3 = Hp.Fd(3n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2))
  +hbb = IPr.ip.u32_eq_byte(X3, Y3, hz1, hz2)
  +eta : {ta == Pr.T.con(Pr.T.byte(IPr.ip.word_take(8n, X3)), tl1) : Bk.Term} = (%eb1 : {ta == Pr.T.con(_, tl1) : Bk.Term}; et1)
  +etb : {tb == Pr.T.con(Pr.T.byte(IPr.ip.word_take(8n, Y3)), tl2) : Bk.Term} = (%eb2 : {tb == Pr.T.con(_, tl2) : Bk.Term}; et2)
  +ick1 = PN.ppn.ic(s, u, Hp.Fd(2n, Lg.St.cells(u), a1), ei, RO.out.ok_is_cell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f1, Hp.Fd(2n, Lg.St.cells(u), a1), hh1, hoh1))
  +ick2 = PN.ppn.ic(s, u, Hp.Fd(2n, Lg.St.cells(u), a2), ei, RO.out.ok_is_cell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(2n, Lg.St.cells(u), a2), hh2, hoh2))
  +ef1 = epn.ev_fd(2n, Mc.M.g(4n+ar), s, u, a1, h1, PN.ppn.ic(s, u, a1, ei, ic1), ec)
  +ef2 = epn.ev_fd(2n, Mc.M.g(5n+ar), s, u, a2, h2, PN.ppn.ic(s, u, a2, ei, ic2), ec)
  +hne = IPr.ip.eval_op(Cr.Cir.Op.ne{}, Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(4n+ar))), Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(5n+ar))), s, X3, Y3,
    epn.ev_fd(3n, Mc.M.f(2n, Mc.M.g(4n+ar)), s, u, Hp.Fd(2n, Lg.St.cells(u), a1), ef1, ick1, ec),
    epn.ev_fd(3n, Mc.M.f(2n, Mc.M.g(5n+ar)), s, u, Hp.Fd(2n, Lg.St.cells(u), a2), ef2, ick2, ec))
  epn.adv_go(U32.is_eq(X3, Y3), funcs, x, u, ar, hla, hlb, hlc, s, a1, a2, ta, tb, gf, f2, tl1, tl2, IPr.ip.word_take(8n, X3), IPr.ip.word_take(8n, Y3), fl, b, Q, H,
    h1, h2, h3, ea, hn, ec, ei, ic1, ic2, ot1, ot2, eta, etb, hbb, hne, k, rec)

# the w8 test, by its value cw
def epn.w8_go(cw: Bool, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +ar: Nat,
  +hla: {Nat.is_lt(4n+ar, Lg.St.nregs(u)) == True{} : Bool}, +hlb: {Nat.is_lt(5n+ar, Lg.St.nregs(u)) == True{} : Bool},
  +hlc: {Nat.is_lt(6n+ar, Lg.St.nregs(u)) == True{} : Bool}, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gf: Nat, +f1: Nat, +f2: Nat, +hh1: Bk.Term, +hh2: Bk.Term, +tl1: Bk.Term, +tl2: Bk.Term, +fl: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, 4n+ar) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, 5n+ar) == Some{a2} : Maybe<&2, U32>},
  +h3: {Lg.Reg(s, 6n+ar) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  +ea: {s == epn.St(u, ar, a1, a2, Bool.pick(U32, fl, 1, 4)) : Cr.Cir.State},
  +hn: {Lg.St.nregs(s) == Lg.St.nregs(u) : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {PN.ppn.Ifn(s) == PN.ppn.Ifn(u) : List<&2, U32>},
  +ic1: {Lg.St.is_cell(u, a1) == True{} : Bool}, +ic2: {Lg.St.is_cell(u, a2) == True{} : Bool},
  +hoh1: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f1, Hp.Fd(2n, Lg.St.cells(u), a1), hh1), +hoh2: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(2n, Lg.St.cells(u), a2), hh2),
  +et1: {ta == Pr.T.con(hh1, tl1) : Bk.Term}, +et2: {tb == Pr.T.con(hh2, tl2) : Bk.Term},
  +ot1: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, Hp.Fd(3n, Lg.St.cells(u), a1), tl1), +ot2: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(3n, Lg.St.cells(u), a2), tl2),
  +he: {Cr.Cir.eval.in(True{}, epn.w8(ar), s) == Some{Bool.to_u32(cw)} : Maybe<&2, U32>},
  +hcw: {cw == Bool.and(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8)), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8))) : Bool},
  k: epn.K(x, u, ar, Q, fl, ta, tb),
  rec: @+s5: Cr.Cir.State -> @+n1: U32 -> @+n2: U32 -> @+t1: Bk.Term -> @+t2: Bk.Term -> @+gy2: Nat -> @+fl2: Bool ->
    @+h1x: {Lg.Reg(s5, 4n+ar) == Some{n1} : Maybe<&2, U32>} -> @+h2x: {Lg.Reg(s5, 5n+ar) == Some{n2} : Maybe<&2, U32>} -> @+h3x: {Lg.Reg(s5, 6n+ar) == Some{Bool.pick(U32, fl2, 1, 4)} : Maybe<&2, U32>} ->
    @+eax: {s5 == epn.St(u, ar, n1, n2, Bool.pick(U32, fl2, 1, 4)) : Cr.Cir.State} ->
    @+hnx: {Lg.St.nregs(s5) == Lg.St.nregs(u) : Nat} -> @+ecx: {Lg.St.cells(s5) == Lg.St.cells(u) : Cr.Cir.Cells} ->
    @+eix: {PN.ppn.Ifn(s5) == PN.ppn.Ifn(u) : List<&2, U32>} ->
    @+ozx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, n1, t1) -> @+oyx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy2, n2, t2) ->
    @kx: epn.K(x, u, ar, Q, fl2, t1, t2) -> Lg.Tot.go(funcs, True{}, epn.while(ar), s5, b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, epn.ccb(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H):
  match cw:
    case True{}:
      epn.if_b(funcs, epn.w8(ar), epn.inner(ar), Mc.M.set(6n+ar, Mc.M.c(0)), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H, True{}, he,
        +_ => epn.byt(funcs, x, u, ar, hla, hlb, hlc, s, a1, a2, ta, tb, gf, f1, f2, hh1, hh2, tl1, tl2, fl, b, Q, H, h1, h2, h3, ea, hn, ec, ei, ic1, ic2, hoh1, hoh2, et1, et2, ot1, ot2, hcw, k, rec),
        +h => K.bool.ff(Lg.Tot.go(funcs, True{}, Mc.M.set(6n+ar, Mc.M.c(0)), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H), Equal.sym(Bool, True{}, False{}, h)))
    case False{}:
      epn.if_b(funcs, epn.w8(ar), epn.inner(ar), Mc.M.set(6n+ar, Mc.M.c(0)), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H, False{}, he,
        +h => K.bool.ff(Lg.Tot.go(funcs, True{}, epn.inner(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H), h),
        +_ => epn.set(funcs, 6n+ar, Mc.M.c(0), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H, 0, {==}, epn.lt(s, u, 6n+ar, hn, hlc),
          epn.fin(funcs, x, u, ar, hla, hlb, hlc, s, b, Q, H, fl, ta, tb, a1, a2, ea, hn, ec, 0, {==}, Inl{{==}}, k)))

# both are Cons: the w8 test on their heads
def epn.b_cc2(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +ar: Nat,
  +hla: {Nat.is_lt(4n+ar, Lg.St.nregs(u)) == True{} : Bool}, +hlb: {Nat.is_lt(5n+ar, Lg.St.nregs(u)) == True{} : Bool},
  +hlc: {Nat.is_lt(6n+ar, Lg.St.nregs(u)) == True{} : Bool}, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gf: Nat, +f1: Nat, +f2: Nat, +hh1: Bk.Term, +hh2: Bk.Term, +tl1: Bk.Term, +tl2: Bk.Term, +fl: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, 4n+ar) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, 5n+ar) == Some{a2} : Maybe<&2, U32>},
  +h3: {Lg.Reg(s, 6n+ar) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  +ea: {s == epn.St(u, ar, a1, a2, Bool.pick(U32, fl, 1, 4)) : Cr.Cir.State},
  +hn: {Lg.St.nregs(s) == Lg.St.nregs(u) : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {PN.ppn.Ifn(s) == PN.ppn.Ifn(u) : List<&2, U32>},
  +ic1: {Lg.St.is_cell(u, a1) == True{} : Bool}, +ic2: {Lg.St.is_cell(u, a2) == True{} : Bool},
  +eg1: {1n+gf == 1n+f1 : Nat},
  +et1: {ta == Hp.V.con(hh1, tl1) : Bk.Term}, +hoh1: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f1, Hp.Fd(2n, Lg.St.cells(u), a1), hh1), +hotl1: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f1, Hp.Fd(3n, Lg.St.cells(u), a1), tl1),
  +et2: {tb == Hp.V.con(hh2, tl2) : Bk.Term}, +hoh2: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(2n, Lg.St.cells(u), a2), hh2), +hotl2: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(3n, Lg.St.cells(u), a2), tl2),
  k: epn.K(x, u, ar, Q, fl, ta, tb),
  rec: @+s5: Cr.Cir.State -> @+n1: U32 -> @+n2: U32 -> @+t1: Bk.Term -> @+t2: Bk.Term -> @+gy2: Nat -> @+fl2: Bool ->
    @+h1x: {Lg.Reg(s5, 4n+ar) == Some{n1} : Maybe<&2, U32>} -> @+h2x: {Lg.Reg(s5, 5n+ar) == Some{n2} : Maybe<&2, U32>} -> @+h3x: {Lg.Reg(s5, 6n+ar) == Some{Bool.pick(U32, fl2, 1, 4)} : Maybe<&2, U32>} ->
    @+eax: {s5 == epn.St(u, ar, n1, n2, Bool.pick(U32, fl2, 1, 4)) : Cr.Cir.State} ->
    @+hnx: {Lg.St.nregs(s5) == Lg.St.nregs(u) : Nat} -> @+ecx: {Lg.St.cells(s5) == Lg.St.cells(u) : Cr.Cir.Cells} ->
    @+eix: {PN.ppn.Ifn(s5) == PN.ppn.Ifn(u) : List<&2, U32>} ->
    @+ozx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, n1, t1) -> @+oyx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy2, n2, t2) ->
    @kx: epn.K(x, u, ar, Q, fl2, t1, t2) -> Lg.Tot.go(funcs, True{}, epn.while(ar), s5, b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, epn.ccb(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H):
  +ot1 : RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, Hp.Fd(3n, Lg.St.cells(u), a1), tl1) =
    (%Equal.sym(Nat, gf, f1, PN.ppn.succ_inj(gf, f1, eg1)) : RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), _, Hp.Fd(3n, Lg.St.cells(u), a1), tl1); hotl1)
  +ick1 = PN.ppn.ic(s, u, Hp.Fd(2n, Lg.St.cells(u), a1), ei, RO.out.ok_is_cell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f1, Hp.Fd(2n, Lg.St.cells(u), a1), hh1, hoh1))
  +ick2 = PN.ppn.ic(s, u, Hp.Fd(2n, Lg.St.cells(u), a2), ei, RO.out.ok_is_cell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(2n, Lg.St.cells(u), a2), hh2, hoh2))
  +ef1 = epn.ev_fd(2n, Mc.M.g(4n+ar), s, u, a1, h1, PN.ppn.ic(s, u, a1, ei, ic1), ec)
  +ef2 = epn.ev_fd(2n, Mc.M.g(5n+ar), s, u, a2, h2, PN.ppn.ic(s, u, a2, ei, ic2), ec)
  +eA = IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.f(2n, Mc.M.g(4n+ar))), Mc.M.c(Mc.T.word()), s, Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word(),
    epn.ev_tg(Mc.M.f(2n, Mc.M.g(4n+ar)), s, u, Hp.Fd(2n, Lg.St.cells(u), a1), ef1, ick1, ec), {==})
  +eB = IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(4n+ar))), Mc.M.c(8), s, Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8,
    epn.ev_fd(2n, Mc.M.f(2n, Mc.M.g(4n+ar)), s, u, Hp.Fd(2n, Lg.St.cells(u), a1), ef1, ick1, ec), {==})
  +eC = IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.f(2n, Mc.M.g(5n+ar))), Mc.M.c(Mc.T.word()), s, Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word(),
    epn.ev_tg(Mc.M.f(2n, Mc.M.g(5n+ar)), s, u, Hp.Fd(2n, Lg.St.cells(u), a2), ef2, ick2, ec), {==})
  +eD = IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(5n+ar))), Mc.M.c(8), s, Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8,
    epn.ev_fd(2n, Mc.M.f(2n, Mc.M.g(5n+ar)), s, u, Hp.Fd(2n, Lg.St.cells(u), a2), ef2, ick2, ec), {==})
  +bA = U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word())
  +bB = U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8)
  +bC = U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word())
  +bD = U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8)
  +eL = epn.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(4n+ar))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(4n+ar))), Mc.M.c(8)), s, bA, bB, eA, eB)
  +eR = epn.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(5n+ar))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(5n+ar))), Mc.M.c(8)), s, bC, bD, eC, eD)
  +ew = epn.ev_and(
    Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(4n+ar))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(4n+ar))), Mc.M.c(8))),
    Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(5n+ar))), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(5n+ar))), Mc.M.c(8))),
    s, Bool.and(bA, bB), Bool.and(bC, bD), eL, eR)
  epn.w8_go(Bool.and(Bool.and(bA, bB), Bool.and(bC, bD)), funcs, x, u, ar, hla, hlb, hlc, s, a1, a2, ta, tb, gf, f1, f2, hh1, hh2, tl1, tl2, fl, b, Q, H,
    h1, h2, h3, ea, hn, ec, ei, ic1, ic2, hoh1, hoh2, et1, et2, ot1, hotl2, ew, {==}, k, rec)

# the mix test: one is Nil, the other a Con
def epn.mix_go(cm: Bool, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +ar: Nat,
  +hla: {Nat.is_lt(4n+ar, Lg.St.nregs(u)) == True{} : Bool}, +hlb: {Nat.is_lt(5n+ar, Lg.St.nregs(u)) == True{} : Bool},
  +hlc: {Nat.is_lt(6n+ar, Lg.St.nregs(u)) == True{} : Bool}, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gf: Nat, +gy: Nat, +fl: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, 4n+ar) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, 5n+ar) == Some{a2} : Maybe<&2, U32>},
  +h3: {Lg.Reg(s, 6n+ar) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  +ea: {s == epn.St(u, ar, a1, a2, Bool.pick(U32, fl, 1, 4)) : Cr.Cir.State},
  +hn: {Lg.St.nregs(s) == Lg.St.nregs(u) : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {PN.ppn.Ifn(s) == PN.ppn.Ifn(u) : List<&2, U32>},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +ic1: {Lg.St.is_cell(u, a1) == True{} : Bool}, +ic2: {Lg.St.is_cell(u, a2) == True{} : Bool},
  +oz: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), 1n+gf, a1, ta), +oy: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, a2, tb),
  +hm: {Cr.Cir.eval.in(True{}, epn.mix(ar), s) == Some{Bool.to_u32(cm)} : Maybe<&2, U32>},
  +hcm: {cm == Bool.or(Bool.and(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con())), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(a2, Mc.I.nil()))) : Bool},
  k: epn.K(x, u, ar, Q, fl, ta, tb)) ->
  Lg.Tot.go(funcs, True{}, epn.mixs(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H):
  match cm:
    case True{}:
      +hc = Equal.sym(Bool, True{}, Bool.or(Bool.and(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con())), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(a2, Mc.I.nil()))), hcm)
      np = K.bool.case(Bool.and(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con())), Pr.NamePair(Hp.Cx.ds(x), ta, tb, False{}),
        +hx =>
          +ha1 = MvC.cl.u32_eq_ok(a1, Mc.I.nil(), K.bool.and_l(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con()), hx))
          +htg = K.bool.and_r(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con()), hx)
          +ota : {Hp.V.tm(1n+gf, x, Lg.St.cells(u), Mc.I.nil(), 0n) == Some{ta} : Maybe<&2, Bk.Term>} =
            (%ha1 : {Hp.V.tm(1n+gf, x, Lg.St.cells(u), _, 0n) == Some{ta} : Maybe<&2, Bk.Term>}; RO.out.ok_tm(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), 1n+gf, a1, ta, oz))
          +ena = PP.ppn.nil_view(1n+gf, x, Lg.St.cells(u), ta, hi, ota)
          PN.ppn.con_vals(x, gy, Lg.St.cells(u), a2, tb, RO.out.ok_tm(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, a2, tb, oy), htg, Pr.NamePair(Hp.Cx.ds(x), ta, tb, False{}),
            +h => +tl => +et => vh => vt => Pr.NamePair.NilCon{h, tl, ena, et, vh, vt, {==}}),
        +hx =>
          +hy = MvC.cl.or_elim_f(Bool.and(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con())), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(a2, Mc.I.nil())), hx, hc)
          +ha2 = MvC.cl.u32_eq_ok(a2, Mc.I.nil(), K.bool.and_r(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(a2, Mc.I.nil()), hy))
          +htg = K.bool.and_l(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(a2, Mc.I.nil()), hy)
          +otb : {Hp.V.tm(gy, x, Lg.St.cells(u), Mc.I.nil(), 0n) == Some{tb} : Maybe<&2, Bk.Term>} =
            (%ha2 : {Hp.V.tm(gy, x, Lg.St.cells(u), _, 0n) == Some{tb} : Maybe<&2, Bk.Term>}; RO.out.ok_tm(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, a2, tb, oy))
          +enb = PP.ppn.nil_view(gy, x, Lg.St.cells(u), tb, hi, otb)
          PN.ppn.con_vals(x, 1n+gf, Lg.St.cells(u), a1, ta, RO.out.ok_tm(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), 1n+gf, a1, ta, oz), htg, Pr.NamePair(Hp.Cx.ds(x), ta, tb, False{}),
            +h => +tl => +et => vh => vt => Pr.NamePair.ConNil{h, tl, et, enb, vh, vt, {==}}))
      epn.if_b(funcs, epn.mix(ar), Mc.M.set(6n+ar, Mc.M.c(2)), Mc.M.set(6n+ar, Mc.M.c(0)), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H, True{}, hm,
        +_ => epn.set(funcs, 6n+ar, Mc.M.c(2), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H, 2, {==}, epn.lt(s, u, 6n+ar, hn, hlc),
          epn.fin(funcs, x, u, ar, hla, hlb, hlc, s, b, Q, H, fl, ta, tb, a1, a2, ea, hn, ec, 2, {==}, Inr{(False{}, (PN.ppn.two(fl), np))}, k)),
        +h => K.bool.ff(Lg.Tot.go(funcs, True{}, Mc.M.set(6n+ar, Mc.M.c(0)), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H), Equal.sym(Bool, True{}, False{}, h)))
    case False{}:
      epn.if_b(funcs, epn.mix(ar), Mc.M.set(6n+ar, Mc.M.c(2)), Mc.M.set(6n+ar, Mc.M.c(0)), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H, False{}, hm,
        +h => K.bool.ff(Lg.Tot.go(funcs, True{}, Mc.M.set(6n+ar, Mc.M.c(2)), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H), h),
        +_ => epn.set(funcs, 6n+ar, Mc.M.c(0), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H, 0, {==}, epn.lt(s, u, 6n+ar, hn, hlc),
          epn.fin(funcs, x, u, ar, hla, hlb, hlc, s, b, Q, H, fl, ta, tb, a1, a2, ea, hn, ec, 0, {==}, Inl{{==}}, k)))

# the nn test: both are Nil
def epn.nn_go(cn: Bool, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +ar: Nat,
  +hla: {Nat.is_lt(4n+ar, Lg.St.nregs(u)) == True{} : Bool}, +hlb: {Nat.is_lt(5n+ar, Lg.St.nregs(u)) == True{} : Bool},
  +hlc: {Nat.is_lt(6n+ar, Lg.St.nregs(u)) == True{} : Bool}, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gf: Nat, +gy: Nat, +fl: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, 4n+ar) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, 5n+ar) == Some{a2} : Maybe<&2, U32>},
  +h3: {Lg.Reg(s, 6n+ar) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  +ea: {s == epn.St(u, ar, a1, a2, Bool.pick(U32, fl, 1, 4)) : Cr.Cir.State},
  +hn: {Lg.St.nregs(s) == Lg.St.nregs(u) : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {PN.ppn.Ifn(s) == PN.ppn.Ifn(u) : List<&2, U32>},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +ic1: {Lg.St.is_cell(u, a1) == True{} : Bool}, +ic2: {Lg.St.is_cell(u, a2) == True{} : Bool},
  +oz: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), 1n+gf, a1, ta), +oy: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, a2, tb),
  +hnn: {Cr.Cir.eval.in(True{}, epn.nn(ar), s) == Some{Bool.to_u32(cn)} : Maybe<&2, U32>},
  +hcn: {cn == Bool.and(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(a2, Mc.I.nil())) : Bool},
  k: epn.K(x, u, ar, Q, fl, ta, tb)) ->
  Lg.Tot.go(funcs, True{}, epn.rest(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H):
  match cn:
    case True{}:
      +hc = Equal.sym(Bool, True{}, Bool.and(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(a2, Mc.I.nil())), hcn)
      +ha1 = MvC.cl.u32_eq_ok(a1, Mc.I.nil(), K.bool.and_l(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(a2, Mc.I.nil()), hc))
      +ha2 = MvC.cl.u32_eq_ok(a2, Mc.I.nil(), K.bool.and_r(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(a2, Mc.I.nil()), hc))
      +ota : {Hp.V.tm(1n+gf, x, Lg.St.cells(u), Mc.I.nil(), 0n) == Some{ta} : Maybe<&2, Bk.Term>} =
        (%ha1 : {Hp.V.tm(1n+gf, x, Lg.St.cells(u), _, 0n) == Some{ta} : Maybe<&2, Bk.Term>}; RO.out.ok_tm(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), 1n+gf, a1, ta, oz))
      +otb : {Hp.V.tm(gy, x, Lg.St.cells(u), Mc.I.nil(), 0n) == Some{tb} : Maybe<&2, Bk.Term>} =
        (%ha2 : {Hp.V.tm(gy, x, Lg.St.cells(u), _, 0n) == Some{tb} : Maybe<&2, Bk.Term>}; RO.out.ok_tm(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, a2, tb, oy))
      +ena = PP.ppn.nil_view(1n+gf, x, Lg.St.cells(u), ta, hi, ota)
      +enb = PP.ppn.nil_view(gy, x, Lg.St.cells(u), tb, hi, otb)
      +v0 = Bool.pick(U32, U32.is_eq(Bool.pick(U32, fl, 1, 4), 1), 3, 2)
      +hep = IPr.ip.eval_pick(Mc.M.eq(Mc.M.g(6n+ar), Mc.M.c(1)), Mc.M.c(3), Mc.M.c(2), s, U32.is_eq(Bool.pick(U32, fl, 1, 4), 1), 3, 2,
        IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(6n+ar), Mc.M.c(1), s, Bool.pick(U32, fl, 1, 4), 1, h3, {==}), {==}, {==})
      epn.if_b(funcs, epn.nn(ar), epn.nnb(ar), epn.mixs(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H, True{}, hnn,
        +_ => epn.set(funcs, 6n+ar, Mc.M.pick(Mc.M.eq(Mc.M.g(6n+ar), Mc.M.c(1)), Mc.M.c(3), Mc.M.c(2)), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H, v0, hep,
          epn.lt(s, u, 6n+ar, hn, hlc),
          epn.fin(funcs, x, u, ar, hla, hlb, hlc, s, b, Q, H, fl, ta, tb, a1, a2, ea, hn, ec, v0, PN.ppn.nn_z(fl),
            Inr{(True{}, (PN.ppn.nn_v(fl), Pr.NamePair.NilNil{ena, enb, {==}}))}, k)),
        +h => K.bool.ff(Lg.Tot.go(funcs, True{}, epn.mixs(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H), Equal.sym(Bool, True{}, False{}, h)))
    case False{}:
      +hm = epn.ev_or(Mc.M.and(Mc.M.eq(Mc.M.g(4n+ar), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.tag(Mc.M.g(5n+ar)), Mc.M.c(Mc.T.con()))), Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(4n+ar)), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(5n+ar), Mc.M.c(Mc.I.nil()))), s,
        Bool.and(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con())), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(a2, Mc.I.nil())),
        epn.ev_and(Mc.M.eq(Mc.M.g(4n+ar), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.tag(Mc.M.g(5n+ar)), Mc.M.c(Mc.T.con())), s, U32.is_eq(a1, Mc.I.nil()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con()),
          IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(4n+ar), Mc.M.c(Mc.I.nil()), s, a1, Mc.I.nil(), h1, {==}),
          IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(5n+ar)), Mc.M.c(Mc.T.con()), s, Hp.Tg(Lg.St.cells(u), a2), Mc.T.con(), epn.ev_tg(Mc.M.g(5n+ar), s, u, a2, h2, PN.ppn.ic(s, u, a2, ei, ic2), ec), {==})),
        epn.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.g(4n+ar)), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(5n+ar), Mc.M.c(Mc.I.nil())), s, U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(a2, Mc.I.nil()),
          IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(4n+ar)), Mc.M.c(Mc.T.con()), s, Hp.Tg(Lg.St.cells(u), a1), Mc.T.con(), epn.ev_tg(Mc.M.g(4n+ar), s, u, a1, h1, PN.ppn.ic(s, u, a1, ei, ic1), ec), {==}),
          IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(5n+ar), Mc.M.c(Mc.I.nil()), s, a2, Mc.I.nil(), h2, {==})))
      epn.if_b(funcs, epn.nn(ar), epn.nnb(ar), epn.mixs(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H, False{}, hnn,
        +h => K.bool.ff(Lg.Tot.go(funcs, True{}, epn.nnb(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H), h),
        +_ => epn.mix_go(Bool.or(Bool.and(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con())), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(a2, Mc.I.nil()))),
          funcs, x, u, ar, hla, hlb, hlc, s, a1, a2, ta, tb, gf, gy, fl, b, Q, H, h1, h2, h3, ea, hn, ec, ei, hi, ic1, ic2, oz, oy, hm, {==}, k))

# the cc test: both are Cons
def epn.cc_go(cb: Bool, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +ar: Nat,
  +hla: {Nat.is_lt(4n+ar, Lg.St.nregs(u)) == True{} : Bool}, +hlb: {Nat.is_lt(5n+ar, Lg.St.nregs(u)) == True{} : Bool},
  +hlc: {Nat.is_lt(6n+ar, Lg.St.nregs(u)) == True{} : Bool}, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gf: Nat, +gy: Nat, +fl: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, 4n+ar) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, 5n+ar) == Some{a2} : Maybe<&2, U32>},
  +h3: {Lg.Reg(s, 6n+ar) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  +ea: {s == epn.St(u, ar, a1, a2, Bool.pick(U32, fl, 1, 4)) : Cr.Cir.State},
  +hn: {Lg.St.nregs(s) == Lg.St.nregs(u) : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {PN.ppn.Ifn(s) == PN.ppn.Ifn(u) : List<&2, U32>},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +ic1: {Lg.St.is_cell(u, a1) == True{} : Bool}, +ic2: {Lg.St.is_cell(u, a2) == True{} : Bool},
  +oz: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), 1n+gf, a1, ta), +oy: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, a2, tb),
  +he: {Cr.Cir.eval.in(True{}, epn.cc(ar), s) == Some{Bool.to_u32(cb)} : Maybe<&2, U32>},
  +hcb: {cb == Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con())) : Bool},
  k: epn.K(x, u, ar, Q, fl, ta, tb),
  rec: @+s5: Cr.Cir.State -> @+n1: U32 -> @+n2: U32 -> @+t1: Bk.Term -> @+t2: Bk.Term -> @+gy2: Nat -> @+fl2: Bool ->
    @+h1x: {Lg.Reg(s5, 4n+ar) == Some{n1} : Maybe<&2, U32>} -> @+h2x: {Lg.Reg(s5, 5n+ar) == Some{n2} : Maybe<&2, U32>} -> @+h3x: {Lg.Reg(s5, 6n+ar) == Some{Bool.pick(U32, fl2, 1, 4)} : Maybe<&2, U32>} ->
    @+eax: {s5 == epn.St(u, ar, n1, n2, Bool.pick(U32, fl2, 1, 4)) : Cr.Cir.State} ->
    @+hnx: {Lg.St.nregs(s5) == Lg.St.nregs(u) : Nat} -> @+ecx: {Lg.St.cells(s5) == Lg.St.cells(u) : Cr.Cir.Cells} ->
    @+eix: {PN.ppn.Ifn(s5) == PN.ppn.Ifn(u) : List<&2, U32>} ->
    @+ozx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, n1, t1) -> @+oyx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy2, n2, t2) ->
    @kx: epn.K(x, u, ar, Q, fl2, t1, t2) -> Lg.Tot.go(funcs, True{}, epn.while(ar), s5, b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, epn.body(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H):
  match cb:
    case True{}:
      +hc = Equal.sym(Bool, True{}, Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con())), hcb)
      +e1 = MvC.cl.u32_eq_ok(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con(), K.bool.and_l(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con()), hc))
      +e2 = MvC.cl.u32_eq_ok(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con(), K.bool.and_r(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con()), hc))
      epn.if_b(funcs, epn.cc(ar), epn.ccb(ar), epn.rest(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H, True{}, he,
        +_ => RO.out.ok_con_kids(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), 1n+gf, a1, ta, oz, e1, Lg.Tot.go(funcs, True{}, epn.ccb(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H),
          +f1 => +eg1 => +hh1 => +tl1 => +et1 => +hoh1 => +hotl1 =>
          RO.out.ok_con_kids(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, a2, tb, oy, e2, Lg.Tot.go(funcs, True{}, epn.ccb(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H),
            +f2 => +eg2 => +hh2 => +tl2 => +et2 => +hoh2 => +hotl2 =>
            epn.b_cc2(funcs, x, u, ar, hla, hlb, hlc, s, a1, a2, ta, tb, gf, f1, f2, hh1, hh2, tl1, tl2, fl, b, Q, H, h1, h2, h3, ea, hn, ec, ei, ic1, ic2,
              eg1, et1, hoh1, hotl1, et2, hoh2, hotl2, k, rec))),
        +h => K.bool.ff(Lg.Tot.go(funcs, True{}, epn.rest(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H), Equal.sym(Bool, True{}, False{}, h)))
    case False{}:
      +hnn = epn.ev_and(Mc.M.eq(Mc.M.g(4n+ar), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.g(5n+ar), Mc.M.c(Mc.I.nil())), s, U32.is_eq(a1, Mc.I.nil()), U32.is_eq(a2, Mc.I.nil()),
        IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(4n+ar), Mc.M.c(Mc.I.nil()), s, a1, Mc.I.nil(), h1, {==}),
        IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(5n+ar), Mc.M.c(Mc.I.nil()), s, a2, Mc.I.nil(), h2, {==}))
      epn.if_b(funcs, epn.cc(ar), epn.ccb(ar), epn.rest(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H, False{}, he,
        +h => K.bool.ff(Lg.Tot.go(funcs, True{}, epn.ccb(ar), s, b, s9 => Lg.Tot.go(funcs, True{}, epn.while(ar), s9, b, Q, H), H), h),
        +_ => epn.nn_go(Bool.and(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(a2, Mc.I.nil())), funcs, x, u, ar, hla, hlb, hlc, s, a1, a2, ta, tb, gf, gy, fl, b, Q, H,
          h1, h2, h3, ea, hn, ec, ei, hi, ic1, ic2, oz, oy, hnn, {==}, k))

# the loop, by the fuel of the first list
def epn.lp(gz: Nat, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +ar: Nat,
  +hla: {Nat.is_lt(4n+ar, Lg.St.nregs(u)) == True{} : Bool}, +hlb: {Nat.is_lt(5n+ar, Lg.St.nregs(u)) == True{} : Bool},
  +hlc: {Nat.is_lt(6n+ar, Lg.St.nregs(u)) == True{} : Bool}, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gy: Nat, +fl: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, 4n+ar) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, 5n+ar) == Some{a2} : Maybe<&2, U32>},
  +h3: {Lg.Reg(s, 6n+ar) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  +ea: {s == epn.St(u, ar, a1, a2, Bool.pick(U32, fl, 1, 4)) : Cr.Cir.State},
  +hn: {Lg.St.nregs(s) == Lg.St.nregs(u) : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {PN.ppn.Ifn(s) == PN.ppn.Ifn(u) : List<&2, U32>},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +oz: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, a1, ta), +oy: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, a2, tb),
  k: epn.K(x, u, ar, Q, fl, ta, tb)) ->
  Lg.Tot.go(funcs, True{}, epn.while(ar), s, b, Q, H):
  match gz:
    case 0n:
      (htm, _) = oz
      MvC.cl.none_ne_some(Bk.Term, Lg.Tot.go(funcs, True{}, epn.while(ar), s, b, Q, H), ta, htm)
    case 1n+(+gf):
      +ic1 = RO.out.ok_is_cell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), 1n+gf, a1, ta, oz)
      +ic2 = RO.out.ok_is_cell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, a2, tb, oy)
      +he = epn.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.g(4n+ar)), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.tag(Mc.M.g(5n+ar)), Mc.M.c(Mc.T.con())), s,
        U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con()),
        IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(4n+ar)), Mc.M.c(Mc.T.con()), s, Hp.Tg(Lg.St.cells(u), a1), Mc.T.con(), epn.ev_tg(Mc.M.g(4n+ar), s, u, a1, h1, PN.ppn.ic(s, u, a1, ei, ic1), ec), {==}),
        IPr.ip.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(5n+ar)), Mc.M.c(Mc.T.con()), s, Hp.Tg(Lg.St.cells(u), a2), Mc.T.con(), epn.ev_tg(Mc.M.g(5n+ar), s, u, a2, h2, PN.ppn.ic(s, u, a2, ei, ic2), ec), {==}))
      epn.step(funcs, ar, s, b, Q, H, fl, h3,
        epn.cc_go(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con())), funcs, x, u, ar, hla, hlb, hlc, s, a1, a2, ta, tb, gf, gy, fl, b, Q, H,
          h1, h2, h3, ea, hn, ec, ei, hi, ic1, ic2, oz, oy, he, {==}, k,
          +s5 => +n1 => +n2 => +t1 => +t2 => +gy2 => +fl2 => +h1x => +h2x => +h3x => +eax => +hnx => +ecx => +eix =>
            +ozx => +oyx => kx =>
            epn.lp(gf, funcs, x, u, ar, hla, hlb, hlc, s5, n1, n2, t1, t2, gy2, fl2, b, Q, H, h1x, h2x, h3x, eax, hnx, ecx, eix, hi, ozx, oyx, kx)))

# the loop of Cg.emit_prim2's name_is_eq, from u with 4+ar = cz, 5+ar = cy, 6+ar = 1
def epn.loop(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +ar: Nat,
  +hla: {Nat.is_lt(4n+ar, Lg.St.nregs(u)) == True{} : Bool}, +hlb: {Nat.is_lt(5n+ar, Lg.St.nregs(u)) == True{} : Bool},
  +hlc: {Nat.is_lt(6n+ar, Lg.St.nregs(u)) == True{} : Bool}, +cz: U32, +cy: U32, +tz: Bk.Term, +ty: Bk.Term, +gz: Nat, +gy: Nat, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +oz: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, tz), +oy: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, cy, ty),
  k: epn.K(x, u, ar, Q, True{}, tz, ty)) ->
  Lg.Tot.go(funcs, True{}, epn.while(ar), epn.St(u, ar, cz, cy, 1), b, Q, H):
  +s0 = Lg.St.set(u, 4n+ar, cz)
  +s1 = Lg.St.set(s0, 5n+ar, cy)
  +hn0 = Lg.nregs.set(u, 4n+ar, cz)
  +hn1 = epn.hn_set(s0, u, 5n+ar, cy, hn0)
  +lt1 = epn.lt(s0, u, 5n+ar, hn0, hlb)
  +lt2 = epn.lt(s1, u, 6n+ar, hn1, hlc)
  +h1 = PP.pp.reg_keep(s1, 6n+ar, 1, 4n+ar, cz, lt2, epn.d2(ar),
    PP.pp.reg_keep(s0, 5n+ar, cy, 4n+ar, cz, lt1, epn.d1(ar), MvC.cl.reg_set_eq(u, 4n+ar, cz, hla)))
  +h2 = PP.pp.reg_keep(s1, 6n+ar, 1, 5n+ar, cy, lt2, epn.d1(ar), MvC.cl.reg_set_eq(s0, 5n+ar, cy, lt1))
  +h3 = MvC.cl.reg_set_eq(s1, 6n+ar, 1, lt2)
  +ec = PN.ppn.ec_set(s1, u, 6n+ar, 1, PN.ppn.ec_set(s0, u, 5n+ar, cy, PP.pp.cells_set(u, 4n+ar, cz)))
  +ei = PN.ppn.ei_set(s1, u, 6n+ar, 1, PN.ppn.ei_set(s0, u, 5n+ar, cy, PN.ppn.ifn_set(u, 4n+ar, cz)))
  epn.lp(gz, funcs, x, u, ar, hla, hlb, hlc, epn.St(u, ar, cz, cy, 1), cz, cy, tz, ty, gy, True{}, b, Q, H, h1, h2, h3, {==},
    epn.hn_set(s1, u, 6n+ar, 1, hn1), ec, ei, hi, oz, oy, k)

# Section 5: the views of the two roots, from the codegen heap invariant (as RB.rb.read_bool reads them)
# -----------------------------------------------------------------------------------------------------

def epn.okc(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +mp: VM.MetaPrimOk(x, meta),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c, 0n, t}, rs}, sp, fs, []) == True{} : Bool}) ->
  RO.Out.OkCell(x, Lg.St.cells(st), Lg.St.next(st), Lg.St.first(st), Lg.St.image(st), U32.to_nat(Lg.St.next(st)), c, t):
  +crg = VM.CallerRegs(sp)
  +s1 = SP.HSt(crg, st)
  +hH = VD.vmd.cgh.fwd(x, meta, nregs, crg, st, L, Con{Hp.Rt{c, 0n, t}, rs}, sp, fs, [], mp, hic,
    VM.vm.caller_regs_len(sp), VMK.vmk.hst_reg_sp(sp, st), hh)
  RB.rb.ok_hst(x, crg, st, c, t, Ret.rt.tp.out_ok(x, s1, L, rs, fs, [], c, t, hH))

def epn.imgok(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +mp: VM.MetaPrimOk(x, meta),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c, 0n, t}, rs}, sp, fs, []) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool}:
  +crg = VM.CallerRegs(sp)
  +s1 = SP.HSt(crg, st)
  +hH = VD.vmd.cgh.fwd(x, meta, nregs, crg, st, L, Con{Hp.Rt{c, 0n, t}, rs}, sp, fs, [], mp, hic,
    VM.vm.caller_regs_len(sp), VMK.vmk.hst_reg_sp(sp, st), hh)
  RB.rb.img_hst(x, crg, st, MvC.cl.fix_img(x, s1, Ret.rt.h.fix(x, s1, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, [], hH)))
