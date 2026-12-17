# compiler: name_is_eq: the partial path (ppn.p1p34) and the loop of M.prim2 (ppn.loop)


import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_memory_bytes.bend as SB
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ../routines/spec.bend as R
import ../memory/spec.bend as Me
import ../prims/spec.bend as Pr
import ./spec.bend as Mv
import ./ev.bend as MvE
import ../header/impl.bend as HsP
import ../logic/impl.bend as LgP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC
import ../image/impl.bend as IP
import ../routines/prims.bend as RP
import ../routines/dec.bend as RD
import ../memory/impl.bend as MeP
import ../routines/copy.bend as RC
import ../routines/copy_slow.bend as RCS
import ../routines/walk_go.bend as RW
import ./ret.bend as Ret
import ./call.bend as MvC
import ../prims/impl.bend as PrP
import ../../Codegen/sem_inline_prims.bend as IPr

import ../routines/out.bend as RO
import ../../Codegen/sem_tree.bend as ST
import ./prim_paths.bend as PP

def ppn.file() -> Unit:
  Unit{}

# Section 1 (the partial application, ppn.p1p34 and its helpers) now lives in prim_paths.bend.

# Section 2: the name_is_eq loop of M.prim2 (ppn.loop)
# ----------------------------------------------------

def ppn.cnd() -> Cr.Cir.Expr:
  Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.t3()), Mc.M.c(1)), Mc.M.eq(Mc.M.g(Mc.R.t3()), Mc.M.c(4)))

def ppn.cc() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t1())), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t2())), Mc.M.c(Mc.T.con())))

def ppn.w8() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.k())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.k())), Mc.M.c(8))),
    Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t4())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.t4())), Mc.M.c(8))))

def ppn.inner() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.when(Mc.M.ne(Mc.M.f(3n, Mc.M.g(Mc.R.k())), Mc.M.f(3n, Mc.M.g(Mc.R.t4()))),
      Mc.M.set(Mc.R.t3(), Mc.M.c(4))),
    Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.t1()))),
    Mc.M.set(Mc.R.t2(), Mc.M.f(3n, Mc.M.g(Mc.R.t2())))])

def ppn.ccb() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.t1()))),
    Mc.M.set(Mc.R.t4(), Mc.M.f(2n, Mc.M.g(Mc.R.t2()))),
    Mc.M.if(ppn.w8(), ppn.inner(), Mc.M.set(Mc.R.t3(), Mc.M.c(0)))])

def ppn.nn() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.I.nil())))

def ppn.nnb() -> Cr.Cir.Stmt:
  Mc.M.set(Mc.R.t3(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.t3()), Mc.M.c(1)), Mc.M.c(3), Mc.M.c(2)))

def ppn.mix() -> Cr.Cir.Expr:
  Mc.M.or(Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t2())), Mc.M.c(Mc.T.con()))),
    Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t1())), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.I.nil()))))

def ppn.rest() -> Cr.Cir.Stmt:
  Mc.M.if(ppn.nn(), ppn.nnb(),
    Mc.M.if(ppn.mix(), Mc.M.set(Mc.R.t3(), Mc.M.c(2)), Mc.M.set(Mc.R.t3(), Mc.M.c(0))))

def ppn.body() -> Cr.Cir.Stmt:
  Mc.M.if(ppn.cc(), ppn.ccb(), ppn.rest())

# the while of M.prim2's name_is_eq block, as impl.bend writes it
def ppn.while() -> Cr.Cir.Stmt:
  Mc.M.while(ppn.cnd(), ppn.body())

# M.prim2's while is ppn.while (a check that the copy is exact)
def ppn.while_eq() -> {Mc.M.while(Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.t3()), Mc.M.c(1)), Mc.M.eq(Mc.M.g(Mc.R.t3()), Mc.M.c(4))),
        Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t1())), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t2())), Mc.M.c(Mc.T.con()))), Mc.M.do([
          Mc.M.set(Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.t1()))),
          Mc.M.set(Mc.R.t4(), Mc.M.f(2n, Mc.M.g(Mc.R.t2()))),
          Mc.M.if(Mc.M.and(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.k())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.k())), Mc.M.c(8))),
            Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t4())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.t4())), Mc.M.c(8)))), Mc.M.do([
            Mc.M.when(Mc.M.ne(Mc.M.f(3n, Mc.M.g(Mc.R.k())), Mc.M.f(3n, Mc.M.g(Mc.R.t4()))),
              Mc.M.set(Mc.R.t3(), Mc.M.c(4))),
            Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.t1()))),
            Mc.M.set(Mc.R.t2(), Mc.M.f(3n, Mc.M.g(Mc.R.t2())))]),
            Mc.M.set(Mc.R.t3(), Mc.M.c(0)))]),
        Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.I.nil()))),
          Mc.M.set(Mc.R.t3(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.t3()), Mc.M.c(1)), Mc.M.c(3), Mc.M.c(2))),
        Mc.M.if(Mc.M.or(Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t2())), Mc.M.c(Mc.T.con()))),
          Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t1())), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.I.nil())))),
          Mc.M.set(Mc.R.t3(), Mc.M.c(2)),
          Mc.M.set(Mc.R.t3(), Mc.M.c(0)))))) == ppn.while() : Cr.Cir.Stmt}:
  {==}

# the loop's invariant on a state s of the loop, from its start u
def ppn.Iv(+u: Cr.Cir.State, -P: Cr.Cir.State -> Type, +s: Cr.Cir.State) -> Type:
  {Lg.St.nregs(s) == Mc.Mach.regs() : Nat} & ({Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells} &
    ((@+c: U32 -> @+h: {Lg.St.is_cell(u, c) == True{} : Bool} -> {Lg.St.is_cell(s, c) == True{} : Bool}) & P(s)))

def ppn.iv_hn(+u: Cr.Cir.State, -P: Cr.Cir.State -> Type, +s: Cr.Cir.State, iv: ppn.Iv(u, P, s)) ->
  {Lg.St.nregs(s) == Mc.Mach.regs() : Nat}:
  (+hn, _) = iv
  hn

def ppn.iv_ec(+u: Cr.Cir.State, -P: Cr.Cir.State -> Type, +s: Cr.Cir.State, iv: ppn.Iv(u, P, s)) ->
  {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells}:
  (_, r) = iv
  (+ec, _) = r
  ec

def ppn.iv_ic(+u: Cr.Cir.State, -P: Cr.Cir.State -> Type, +s: Cr.Cir.State, iv: ppn.Iv(u, P, s), +c: U32,
  +h: {Lg.St.is_cell(u, c) == True{} : Bool}) -> {Lg.St.is_cell(s, c) == True{} : Bool}:
  (_, r) = iv
  (_, r2) = r
  (hic, _) = r2
  hic(c, h)

def ppn.iv_p(+u: Cr.Cir.State, -P: Cr.Cir.State -> Type, +s: Cr.Cir.State, iv: ppn.Iv(u, P, s)) -> P(s):
  (_, r) = iv
  (_, r2) = r
  (_, p) = r2
  p

def ppn.iv_set(+u: Cr.Cir.State, -P: Cr.Cir.State -> Type, +s: Cr.Cir.State, +r: Nat, +v: U32,
  iv: ppn.Iv(u, P, s), cl: P(s) -> P(Lg.St.set(s, r, v))) -> ppn.Iv(u, P, Lg.St.set(s, r, v)):
  (+hn, r1) = iv
  (+ec, r2) = r1
  (hic, p) = r2
  (Equal.trans(Nat, Lg.St.nregs(Lg.St.set(s, r, v)), Lg.St.nregs(s), Mc.Mach.regs(), Lg.nregs.set(s, r, v), hn),
   (Equal.trans(Cr.Cir.Cells, Lg.St.cells(Lg.St.set(s, r, v)), Lg.St.cells(s), Lg.St.cells(u), PP.pp.cells_set(s, r, v), ec),
    (+c => +h => Equal.trans(Bool, Lg.St.is_cell(Lg.St.set(s, r, v), c), Lg.St.is_cell(s, c), True{}, MvC.cl.st_is_cell_set(s, r, v, c), hic(c, h)),
     cl(p))))

def ppn.lt(+s: Cr.Cir.State, +r: Nat, +hn: {Lg.St.nregs(s) == Mc.Mach.regs() : Nat},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool}) -> {Nat.is_lt(r, Lg.St.nregs(s)) == True{} : Bool}:
  %Equal.sym(Nat, Lg.St.nregs(s), Mc.Mach.regs(), hn) : {Nat.is_lt(r, _) == True{} : Bool}
  hr

def ppn.ev_fd(+k: Nat, +e: Cr.Cir.Expr, +s: Cr.Cir.State, +u: Cr.Cir.State, +i: U32,
  +he: {Cr.Cir.eval(e, s) == Some{i} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(s, i) == True{} : Bool},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells}) ->
  {Cr.Cir.eval(Mc.M.f(k, e), s) == Some{Hp.Fd(k, Lg.St.cells(u), i)} : Maybe<&2, U32>}:
  %ec : {Cr.Cir.eval(Mc.M.f(k, e), s) == Some{Hp.Fd(k, _, i)} : Maybe<&2, U32>}
  MvC.cl.eval_field(k, e, s, i, he, hc)

def ppn.ev_tg(+e: Cr.Cir.Expr, +s: Cr.Cir.State, +u: Cr.Cir.State, +i: U32,
  +he: {Cr.Cir.eval(e, s) == Some{i} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(s, i) == True{} : Bool},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells}) ->
  {Cr.Cir.eval(Mc.M.tag(e), s) == Some{Hp.Tg(Lg.St.cells(u), i)} : Maybe<&2, U32>}:
  MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.f(0n, e), Mc.M.c(63), s, Hp.Fd(0n, Lg.St.cells(u), i), 63,
    ppn.ev_fd(0n, e, s, u, i, he, hc, ec), {==})

def ppn.pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def ppn.succ_inj(+a: Nat, +b: Nat, +e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, n => ppn.pred(n), 1n+a, 1n+b, e)

def ppn.not_t(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.bool.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def ppn.not_f(b: Bool, +h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.bool.ff({False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))

def ppn.pk_t0(fl: Bool) -> {Bool.pick(U32, fl, 1, 4) == Bool.pick(U32, Bool.and(fl, True{}), 1, 4) : U32}:
  match fl:
    case True{}:
      {==}
    case False{}:
      {==}

def ppn.pk_f0(fl: Bool) -> {4 == Bool.pick(U32, Bool.and(fl, False{}), 1, 4) : U32}:
  match fl:
    case True{}:
      {==}
    case False{}:
      {==}

def ppn.pk_t(+fl: Bool, +be: Bool, +h: {be == True{} : Bool}) ->
  {Bool.pick(U32, fl, 1, 4) == Bool.pick(U32, Bool.and(fl, be), 1, 4) : U32}:
  %Equal.sym(Bool, be, True{}, h) : {Bool.pick(U32, fl, 1, 4) == Bool.pick(U32, Bool.and(fl, _), 1, 4) : U32}
  ppn.pk_t0(fl)

def ppn.pk_f(+fl: Bool, +be: Bool, +h: {be == False{} : Bool}) ->
  {4 == Bool.pick(U32, Bool.and(fl, be), 1, 4) : U32}:
  %Equal.sym(Bool, be, False{}, h) : {4 == Bool.pick(U32, Bool.and(fl, _), 1, 4) : U32}
  ppn.pk_f0(fl)

def ppn.and_assoc(a: Bool, +b: Bool, +c: Bool) -> {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def ppn.cnd_nz(fl: Bool) ->
  {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.or{}, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, Bool.pick(U32, fl, 1, 4), 1), Cr.Cir.op.eval(Cr.Cir.Op.eq{}, Bool.pick(U32, fl, 1, 4), 4))) == False{} : Bool}:
  match fl:
    case True{}:
      {==}
    case False{}:
      {==}

def ppn.nn_v(fl: Bool) -> {Bool.pick(U32, U32.is_eq(Bool.pick(U32, fl, 1, 4), 1), 3, 2) == Bool.pick(U32, Bool.and(fl, True{}), 3, 2) : U32}:
  match fl:
    case True{}:
      {==}
    case False{}:
      {==}

def ppn.nn_z(fl: Bool) ->
  {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.or{}, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, Bool.pick(U32, U32.is_eq(Bool.pick(U32, fl, 1, 4), 1), 3, 2), 1),
     Cr.Cir.op.eval(Cr.Cir.Op.eq{}, Bool.pick(U32, U32.is_eq(Bool.pick(U32, fl, 1, 4), 1), 3, 2), 4))) == True{} : Bool}:
  match fl:
    case True{}:
      {==}
    case False{}:
      {==}

def ppn.two(fl: Bool) -> {2 == Bool.pick(U32, Bool.and(fl, False{}), 3, 2) : U32}:
  match fl:
    case True{}:
      {==}
    case False{}:
      {==}

# the loop's continuation, for flag fl and the pair (ta, tb) still to compare
def ppn.K(+x: Hp.Cx, +u: Cr.Cir.State, -P: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, +fl: Bool, +ta: Bk.Term, +tb: Bk.Term) -> Type:
  @+s2: Cr.Cir.State -> @+v: U32 -> P(s2) ->
    @+hv: {Lg.Reg(s2, Mc.R.t3()) == Some{v} : Maybe<&2, U32>} ->
    @+hc: {Lg.St.cells(s2) == Lg.St.cells(u) : Cr.Cir.Cells} ->
    Or({v == 0 : U32}, &eq:Bool -> Pair({v == Bool.pick(U32, Bool.and(fl, eq), 3, 2) : U32}, Pr.NamePair(Hp.Cx.ds(x), ta, tb, eq))) -> Q(s2)

# the loop stops: t3 is v0, not 1 or 4
def ppn.exit(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v0: U32,
  +h3: {Lg.Reg(s, Mc.R.t3()) == Some{v0} : Maybe<&2, U32>},
  +hz: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.or{}, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 1), Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 4))) == True{} : Bool},
  q: Q(s)) -> Lg.Tot.with(funcs, ppn.while(), s, b, Q, H):
  Lg.tot.while.done.go(funcs, False{}, ppn.cnd(), ppn.body(), s, b, Q, H,
    Cr.Cir.op.eval(Cr.Cir.Op.or{}, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 1), Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 4)),
    MvC.cl.eval_op(Cr.Cir.Op.or{}, Mc.M.eq(Mc.M.g(Mc.R.t3()), Mc.M.c(1)), Mc.M.eq(Mc.M.g(Mc.R.t3()), Mc.M.c(4)), s,
      Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 1), Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 4),
      MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t3()), Mc.M.c(1), s, v0, 1, h3, {==}),
      MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t3()), Mc.M.c(4), s, v0, 4, h3, {==})),
    hz, q)

# one more round: t3 is 1 or 4
def ppn.step(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +fl: Bool,
  +h3: {Lg.Reg(s, Mc.R.t3()) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  t: Lg.Tot.with(funcs, ppn.body(), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H)) ->
  Lg.Tot.with(funcs, ppn.while(), s, b, Q, H):
  +v0 = Bool.pick(U32, fl, 1, 4)
  Lg.tot.while.step.go(funcs, False{}, ppn.cnd(), ppn.body(), s, b, Q, H,
    Cr.Cir.op.eval(Cr.Cir.Op.or{}, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 1), Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 4)),
    MvC.cl.eval_op(Cr.Cir.Op.or{}, Mc.M.eq(Mc.M.g(Mc.R.t3()), Mc.M.c(1)), Mc.M.eq(Mc.M.g(Mc.R.t3()), Mc.M.c(4)), s,
      Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 1), Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 4),
      MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t3()), Mc.M.c(1), s, v0, 1, h3, {==}),
      MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t3()), Mc.M.c(4), s, v0, 4, h3, {==})),
    ppn.cnd_nz(fl), t)

# a T.con cell's term is a Con of two values
def ppn.con_vals(+x: Hp.Cx, +g: Nat, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +ev: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +htg: {U32.is_eq(Hp.Tg(m, c), Mc.T.con()) == True{} : Bool}, -G: Type,
  cont: @+h: Bk.Term -> @+tl: Bk.Term -> @+et: {t == Pr.T.con(h, tl) : Bk.Term} ->
    Pr.IsVal(Hp.Cx.ds(x), h) -> Pr.IsVal(Hp.Cx.ds(x), tl) -> G) -> G:
  +ds = Hp.Cx.ds(x)
  +tg = Hp.Tg(m, c)
  +hnot : {Bool.not(U32.is_eq(tg, Mc.T.con())) == False{} : Bool} =
    Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_eq(tg, Mc.T.con()), True{}, htg)
  +hfl = MvC.cl.or_elim_f(Bool.not(U32.is_eq(tg, Mc.T.con())), Hp.Fl(m, c, Mc.F.value()), hnot,
    MvC.cl.chk_con_val(x, m, c, 0n, t, Hp.view.chk(g, x, m, c, 0n, t, ev)))
  +hv = MvC.cl.er_vals_vb(x, g, m, c, t, ev, hfl)
  PrP.p.sig_elim(Bk.Term, h => &tl:Bk.Term -> {t == Pr.T.con(h, tl) : Bk.Term}, G,
    PP.ppn.con_view(g, x, m, c, 0n, t, ev, MvC.cl.u32_eq_ok(tg, Mc.T.con(), htg)), +h => r1 =>
    PrP.p.sig_elim(Bk.Term, tl => {t == Pr.T.con(h, tl) : Bk.Term}, G, r1, +tl => et =>
      PrP.p.eq_bang(Bk.Term, t, Pr.T.con(h, tl), G, et)(et2 =>
        +hv2 : {El.Eval.vals(ds, Pr.T.con(h, tl), False{}) == True{} : Bool} =
          (%et2 : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; hv)
        +hv3 : {Bool.and(El.Eval.vals(ds, h, False{}), Bool.and(El.Eval.vals(ds, tl, False{}), True{})) == True{} : Bool} = hv2
        +vh = K.bool.and_l(El.Eval.vals(ds, h, False{}), Bool.and(El.Eval.vals(ds, tl, False{}), True{}), hv3)
        +vt = K.bool.and_l(El.Eval.vals(ds, tl, False{}), True{},
          K.bool.and_r(El.Eval.vals(ds, h, False{}), Bool.and(El.Eval.vals(ds, tl, False{}), True{}), hv3))
        cont(h, tl, et2, (ST.st.vals_no_step(ds, h, vh), vh), (ST.st.vals_no_step(ds, tl, vt), vt)))))

def ppn.loop(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +cz: U32, +cy: U32, +tz: Bk.Term, +ty: Bk.Term, +gz: Nat, +gy: Nat, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, -P: Cr.Cir.State -> Type,
  +h1: {Lg.Reg(u, Mc.R.t1()) == Some{cz} : Maybe<&2, U32>},
  +h2: {Lg.Reg(u, Mc.R.t2()) == Some{cy} : Maybe<&2, U32>},
  +h3: {Lg.Reg(u, Mc.R.t3()) == Some{1} : Maybe<&2, U32>},
  +hn: {Lg.St.nregs(u) == Mc.Mach.regs() : Nat},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +oz: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, tz),
  +oy: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, cy, ty),
  p: P(u),
  c1: @+s: Cr.Cir.State -> @+v: U32 -> P(s) -> P(Lg.St.set(s, Mc.R.t1(), v)),
  c2: @+s: Cr.Cir.State -> @+v: U32 -> P(s) -> P(Lg.St.set(s, Mc.R.t2(), v)),
  c3: @+s: Cr.Cir.State -> @+v: U32 -> P(s) -> P(Lg.St.set(s, Mc.R.t3(), v)),
  c4: @+s: Cr.Cir.State -> @+v: U32 -> P(s) -> P(Lg.St.set(s, Mc.R.t4(), v)),
  ck: @+s: Cr.Cir.State -> @+v: U32 -> P(s) -> P(Lg.St.set(s, Mc.R.k(), v)),
  k: @+s2: Cr.Cir.State -> @+v: U32 -> P(s2) ->
    @+hv: {Lg.Reg(s2, Mc.R.t3()) == Some{v} : Maybe<&2, U32>} ->
    @+hc: {Lg.St.cells(s2) == Lg.St.cells(u) : Cr.Cir.Cells} ->
    Or({v == 0 : U32}, &eq:Bool -> Pair({v == Bool.pick(U32, eq, 3, 2) : U32}, Pr.NamePair(Hp.Cx.ds(x), tz, ty, eq))) -> Q(s2)) ->
  Lg.Tot.with(funcs, ppn.while(), u, b, Q, H):
  ?TODO
