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

# the bounds that Lg.St.is_cell reads
def ppn.Ifn(+s: Cr.Cir.State) -> List<&2, U32>:
  [Lg.St.image(s), Lg.St.first(s), Lg.St.next(s)]

def ppn.isc(l: List<&2, U32>, +c: U32) -> Bool:
  match l:
    case [i, f, n]:
      Cr.Cir.is_cell(c, i, f, n)
    case _:
      False{}

def ppn.ifn_set(s: Cr.Cir.State, +r: Nat, +v: U32) -> {ppn.Ifn(Lg.St.set(s, r, v)) == ppn.Ifn(s) : List<&2, U32>}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def ppn.ic(+s: Cr.Cir.State, +u: Cr.Cir.State, +c: U32,
  +ei: {ppn.Ifn(s) == ppn.Ifn(u) : List<&2, U32>},
  +h: {Lg.St.is_cell(u, c) == True{} : Bool}) -> {Lg.St.is_cell(s, c) == True{} : Bool}:
  +h1 : {ppn.isc(ppn.Ifn(u), c) == True{} : Bool} = h
  +h2 : {ppn.isc(ppn.Ifn(s), c) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, ppn.Ifn(s), ppn.Ifn(u), ei) : {ppn.isc(_, c) == True{} : Bool}; h1)
  h2

def ppn.ei_set(+s: Cr.Cir.State, +u: Cr.Cir.State, +r: Nat, +v: U32,
  +ei: {ppn.Ifn(s) == ppn.Ifn(u) : List<&2, U32>}) -> {ppn.Ifn(Lg.St.set(s, r, v)) == ppn.Ifn(u) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, ppn.Ifn(Lg.St.set(s, r, v)), ppn.Ifn(s), ppn.Ifn(u), ppn.ifn_set(s, r, v), ei)

def ppn.ec_set(+s: Cr.Cir.State, +u: Cr.Cir.State, +r: Nat, +v: U32,
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells}) -> {Lg.St.cells(Lg.St.set(s, r, v)) == Lg.St.cells(u) : Cr.Cir.Cells}:
  Equal.trans(Cr.Cir.Cells, Lg.St.cells(Lg.St.set(s, r, v)), Lg.St.cells(s), Lg.St.cells(u), PP.pp.cells_set(s, r, v), ec)

def ppn.hn_set(+s: Cr.Cir.State, +r: Nat, +v: U32,
  +hn: {Lg.St.nregs(s) == Mc.Mach.regs() : Nat}) -> {Lg.St.nregs(Lg.St.set(s, r, v)) == Mc.Mach.regs() : Nat}:
  Equal.trans(Nat, Lg.St.nregs(Lg.St.set(s, r, v)), Lg.St.nregs(s), Mc.Mach.regs(), Lg.nregs.set(s, r, v), hn)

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

# the writes of the loop: u, then each set of rs, vs (the last first)
def ppn.app(+u: Cr.Cir.State, rs: List<&2, Nat>, vs: List<&2, U32>) -> Cr.Cir.State:
  match rs:
    case Con{+r, rr}:
      match vs:
        case Con{+v, vv}:
          Lg.St.set(ppn.app(u, rr, vv), r, v)
        case Nil{}:
          u
    case Nil{}:
      u

# a scratch register: exactly the premises of pp.fail_set
def ppn.isw(+r: Nat) -> Bool:
  Bool.and(Bool.and(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.sp()))),
    Bool.and(Bool.not(Nat.is_eq(r, Mc.R.wok())), Bool.and(Bool.not(Nat.is_eq(r, Mc.R.x())),
      Bool.and(Bool.not(Nat.is_eq(r, Mc.R.y())), Bool.not(Nat.is_eq(r, Mc.R.q()))))))

def ppn.okw(rs: List<&2, Nat>) -> Bool:
  match rs:
    case Con{+r, rr}:
      Bool.and(ppn.isw(r), ppn.okw(rr))
    case Nil{}:
      True{}

def ppn.ea_set(+s: Cr.Cir.State, +u: Cr.Cir.State, +rs: List<&2, Nat>, +vs: List<&2, U32>, +r: Nat, +v: U32,
  +ea: {s == ppn.app(u, rs, vs) : Cr.Cir.State}) -> {Lg.St.set(s, r, v) == ppn.app(u, Con{r, rs}, Con{v, vs}) : Cr.Cir.State}:
  Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.set(z, r, v), s, ppn.app(u, rs, vs), ea)

# Fail survives the writes of the loop
def ppn.fail_app(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, rs: List<&2, Nat>, vs: List<&2, U32>,
  +hw: {ppn.okw(rs) == True{} : Bool},
  f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u)) -> PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(ppn.app(u, rs, vs)):
  match rs:
    case Con{+r, +rr}:
      match vs:
        case Con{+v, +vv}:
          +A = Bool.and(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.sp())))
          +B4 = Bool.not(Nat.is_eq(r, Mc.R.q()))
          +B3 = Bool.and(Bool.not(Nat.is_eq(r, Mc.R.y())), B4)
          +B2 = Bool.and(Bool.not(Nat.is_eq(r, Mc.R.x())), B3)
          +B1 = Bool.and(Bool.not(Nat.is_eq(r, Mc.R.wok())), B2)
          +hi = K.bool.and_l(ppn.isw(r), ppn.okw(rr), hw)
          +hw2 = K.bool.and_r(ppn.isw(r), ppn.okw(rr), hw)
          +hr = K.bool.and_l(A, B1, hi)
          +hb1 = K.bool.and_r(A, B1, hi)
          +hrl = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.sp())), hr)
          +hn1 = ppn.not_t(Nat.is_eq(r, Mc.R.wok()), K.bool.and_l(Bool.not(Nat.is_eq(r, Mc.R.wok())), B2, hb1))
          +hb2 = K.bool.and_r(Bool.not(Nat.is_eq(r, Mc.R.wok())), B2, hb1)
          +hn2 = ppn.not_t(Nat.is_eq(r, Mc.R.x()), K.bool.and_l(Bool.not(Nat.is_eq(r, Mc.R.x())), B3, hb2))
          +hb3 = K.bool.and_r(Bool.not(Nat.is_eq(r, Mc.R.x())), B3, hb2)
          +hn3 = ppn.not_t(Nat.is_eq(r, Mc.R.y()), K.bool.and_l(Bool.not(Nat.is_eq(r, Mc.R.y())), B4, hb3))
          +hn4 = ppn.not_t(Nat.is_eq(r, Mc.R.q()), K.bool.and_r(Bool.not(Nat.is_eq(r, Mc.R.y())), B4, hb3))
          PP.pp.fail_set(x, st, q, g, a, fs, Lr, cx, cy, ppn.app(u, rr, vv), r, v, hr, hrl, hn1, hn2, hn3, hn4,
            ppn.fail_app(x, st, q, g, a, fs, Lr, cx, cy, u, rr, vv, hw2, f))
        case Nil{}:
          f
    case Nil{}:
      f

# the loop's continuation, for flag fl and the pair (ta, tb) still to compare
def ppn.K(+x: Hp.Cx, +u: Cr.Cir.State, -Q: Cr.Cir.State -> Type, +fl: Bool, +ta: Bk.Term, +tb: Bk.Term) -> Type:
  @+s2: Cr.Cir.State -> @+v: U32 -> @+rs: List<&2, Nat> -> @+vs: List<&2, U32> ->
    @+ea: {s2 == ppn.app(u, rs, vs) : Cr.Cir.State} ->
    @+hw: {ppn.okw(rs) == True{} : Bool} ->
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

# the transform of the result for the tails into the result for the Cons
def ppn.tr(+ds: List<&2, Bk.Def>, +fl: Bool, +be: Bool, +xa: Word(8n), +xb: Word(8n), +ta: Bk.Term, +tb: Bk.Term,
  +tl1: Bk.Term, +tl2: Bk.Term, +v: U32,
  +eta: {ta == Pr.T.con(Pr.T.byte(xa), tl1) : Bk.Term},
  +etb: {tb == Pr.T.con(Pr.T.byte(xb), tl2) : Bk.Term},
  +hbb: {be == Sd.Byte.is_eq(xa, xb) : Bool},
  r: Or({v == 0 : U32}, &eq:Bool -> Pair({v == Bool.pick(U32, Bool.and(Bool.and(fl, be), eq), 3, 2) : U32}, Pr.NamePair(ds, tl1, tl2, eq)))) ->
  Or({v == 0 : U32}, &eq:Bool -> Pair({v == Bool.pick(U32, Bool.and(fl, eq), 3, 2) : U32}, Pr.NamePair(ds, ta, tb, eq))):
  -G = Or({v == 0 : U32}, &eq:Bool -> Pair({v == Bool.pick(U32, Bool.and(fl, eq), 3, 2) : U32}, Pr.NamePair(ds, ta, tb, eq)))
  PrP.p.or_elim({v == 0 : U32}, &eq:Bool -> Pair({v == Bool.pick(U32, Bool.and(Bool.and(fl, be), eq), 3, 2) : U32}, Pr.NamePair(ds, tl1, tl2, eq)), G, r,
    e0 => Inl{e0},
    r1 => PrP.p.sig_elim(Bool, eq => Pair({v == Bool.pick(U32, Bool.and(Bool.and(fl, be), eq), 3, 2) : U32}, Pr.NamePair(ds, tl1, tl2, eq)), G, r1, +eq => r2 =>
      PrP.p.pair_elim({v == Bool.pick(U32, Bool.and(Bool.and(fl, be), eq), 3, 2) : U32}, Pr.NamePair(ds, tl1, tl2, eq), G, r2, hv => np =>
        +hv1 = Equal.trans(U32, v, Bool.pick(U32, Bool.and(Bool.and(fl, be), eq), 3, 2), Bool.pick(U32, Bool.and(fl, Bool.and(be, eq)), 3, 2), hv,
          Equal.cong(Bool, U32, z => Bool.pick(U32, z, 3, 2), Bool.and(Bool.and(fl, be), eq), Bool.and(fl, Bool.and(be, eq)), ppn.and_assoc(fl, be, eq)))
        +hv2 : {v == Bool.pick(U32, Bool.and(fl, Bool.and(Sd.Byte.is_eq(xa, xb), eq)), 3, 2) : U32} =
          (%hbb : {v == Bool.pick(U32, Bool.and(fl, Bool.and(_, eq)), 3, 2) : U32}; hv1)
        Inr{(Bool.and(Sd.Byte.is_eq(xa, xb), eq), (hv2, Pr.NamePair.ConCon{xa, xb, tl1, tl2, eq, eta, etb, np, {==}}))})))

# set t3 = v0 (done by the caller), then the loop stops with result r
def ppn.fin(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +s: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +fl: Bool, +ta: Bk.Term, +tb: Bk.Term,
  +rs: List<&2, Nat>, +vs: List<&2, U32>, +ea: {s == ppn.app(u, rs, vs) : Cr.Cir.State}, +hw: {ppn.okw(rs) == True{} : Bool},
  +hn: {Lg.St.nregs(s) == Mc.Mach.regs() : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {ppn.Ifn(s) == ppn.Ifn(u) : List<&2, U32>},
  +v0: U32,
  +hz: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.or{}, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 1), Cr.Cir.op.eval(Cr.Cir.Op.eq{}, v0, 4))) == True{} : Bool},
  r: Or({v0 == 0 : U32}, &eq:Bool -> Pair({v0 == Bool.pick(U32, Bool.and(fl, eq), 3, 2) : U32}, Pr.NamePair(Hp.Cx.ds(x), ta, tb, eq))),
  k: ppn.K(x, u, Q, fl, ta, tb)) -> Lg.Tot.with(funcs, ppn.while(), Lg.St.set(s, Mc.R.t3(), v0), b, Q, H):
  +lt = ppn.lt(s, Mc.R.t3(), hn, {==})
  +s5 = Lg.St.set(s, Mc.R.t3(), v0)
  +h5 = MvC.cl.reg_set_eq(s, Mc.R.t3(), v0, lt)
  ppn.exit(funcs, s5, b, Q, H, v0, h5, hz,
    k(s5, v0, Con{Mc.R.t3(), rs}, Con{v0, vs}, ppn.ea_set(s, u, rs, vs, Mc.R.t3(), v0, ea), hw, h5, ppn.ec_set(s, u, Mc.R.t3(), v0, ec), r))

# after the bytes: t1 = tail 1, t2 = tail 2, and the loop goes on
def ppn.b_adv(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gf: Nat, +g2: Nat, +tl1: Bk.Term, +tl2: Bk.Term, +xa: Word(8n), +xb: Word(8n), +fl: Bool, +be: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, Mc.R.t1()) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, Mc.R.t2()) == Some{a2} : Maybe<&2, U32>},
  +h3: {Lg.Reg(s, Mc.R.t3()) == Some{Bool.pick(U32, Bool.and(fl, be), 1, 4)} : Maybe<&2, U32>},
  +rs: List<&2, Nat>, +vs: List<&2, U32>, +ea: {s == ppn.app(u, rs, vs) : Cr.Cir.State}, +hw: {ppn.okw(rs) == True{} : Bool},
  +hn: {Lg.St.nregs(s) == Mc.Mach.regs() : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {ppn.Ifn(s) == ppn.Ifn(u) : List<&2, U32>},
  +ic1: {Lg.St.is_cell(u, a1) == True{} : Bool}, +ic2: {Lg.St.is_cell(u, a2) == True{} : Bool},
  +ot1: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, Hp.Fd(3n, Lg.St.cells(u), a1), tl1),
  +ot2: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), g2, Hp.Fd(3n, Lg.St.cells(u), a2), tl2),
  +eta: {ta == Pr.T.con(Pr.T.byte(xa), tl1) : Bk.Term},
  +etb: {tb == Pr.T.con(Pr.T.byte(xb), tl2) : Bk.Term},
  +hbb: {be == Sd.Byte.is_eq(xa, xb) : Bool},
  k: ppn.K(x, u, Q, fl, ta, tb),
  rec: @+s5: Cr.Cir.State -> @+n1: U32 -> @+n2: U32 -> @+t1: Bk.Term -> @+t2: Bk.Term -> @+gy2: Nat -> @+fl2: Bool ->
    @+h1x: {Lg.Reg(s5, Mc.R.t1()) == Some{n1} : Maybe<&2, U32>} -> @+h2x: {Lg.Reg(s5, Mc.R.t2()) == Some{n2} : Maybe<&2, U32>} -> @+h3x: {Lg.Reg(s5, Mc.R.t3()) == Some{Bool.pick(U32, fl2, 1, 4)} : Maybe<&2, U32>} ->
    @+rsx: List<&2, Nat> -> @+vsx: List<&2, U32> -> @+eax: {s5 == ppn.app(u, rsx, vsx) : Cr.Cir.State} -> @+hwx: {ppn.okw(rsx) == True{} : Bool} ->
    @+hnx: {Lg.St.nregs(s5) == Mc.Mach.regs() : Nat} -> @+ecx: {Lg.St.cells(s5) == Lg.St.cells(u) : Cr.Cir.Cells} ->
    @+eix: {ppn.Ifn(s5) == ppn.Ifn(u) : List<&2, U32>} ->
    @+ozx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, n1, t1) -> @+oyx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy2, n2, t2) ->
    @kx: ppn.K(x, u, Q, fl2, t1, t2) -> Lg.Tot.with(funcs, ppn.while(), s5, b, Q, H)) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.t1()))), Mc.M.set(Mc.R.t2(), Mc.M.f(3n, Mc.M.g(Mc.R.t2())))]), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H):
  +n1 = Hp.Fd(3n, Lg.St.cells(u), a1)
  +n2 = Hp.Fd(3n, Lg.St.cells(u), a2)
  +lt1 = ppn.lt(s, Mc.R.t1(), hn, {==})
  +s1 = Lg.St.set(s, Mc.R.t1(), n1)
  +hn1 = ppn.hn_set(s, Mc.R.t1(), n1, hn)
  +ec1 = ppn.ec_set(s, u, Mc.R.t1(), n1, ec)
  +ei1 = ppn.ei_set(s, u, Mc.R.t1(), n1, ei)
  +ea1 = ppn.ea_set(s, u, rs, vs, Mc.R.t1(), n1, ea)
  +lt2 = ppn.lt(s1, Mc.R.t2(), hn1, {==})
  +s2 = Lg.St.set(s1, Mc.R.t2(), n2)
  +h2a = PP.pp.reg_keep(s, Mc.R.t1(), n1, Mc.R.t2(), a2, lt1, {==}, h2)
  +h1b = PP.pp.reg_keep(s1, Mc.R.t2(), n2, Mc.R.t1(), n1, lt2, {==}, MvC.cl.reg_set_eq(s, Mc.R.t1(), n1, lt1))
  +h3b = PP.pp.reg_keep(s1, Mc.R.t2(), n2, Mc.R.t3(), Bool.pick(U32, Bool.and(fl, be), 1, 4), lt2, {==},
    PP.pp.reg_keep(s, Mc.R.t1(), n1, Mc.R.t3(), Bool.pick(U32, Bool.and(fl, be), 1, 4), lt1, {==}, h3))
  MvC.cl.tot_seq_set(funcs, Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.t1())), Mc.M.do([Mc.M.set(Mc.R.t2(), Mc.M.f(3n, Mc.M.g(Mc.R.t2())))]),
    s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H, n1,
    ppn.ev_fd(3n, Mc.M.g(Mc.R.t1()), s, u, a1, h1, ppn.ic(s, u, a1, ei, ic1), ec), lt1,
    MvC.cl.tot_set1(funcs, Mc.R.t2(), Mc.M.f(3n, Mc.M.g(Mc.R.t2())), s1, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H, n2,
      ppn.ev_fd(3n, Mc.M.g(Mc.R.t2()), s1, u, a2, h2a, ppn.ic(s1, u, a2, ei1, ic2), ec1), lt2,
      rec(s2, n1, n2, tl1, tl2, g2, Bool.and(fl, be), h1b, MvC.cl.reg_set_eq(s1, Mc.R.t2(), n2, lt2), h3b,
        Con{Mc.R.t2(), Con{Mc.R.t1(), rs}}, Con{n2, Con{n1, vs}},
        ppn.ea_set(s1, u, Con{Mc.R.t1(), rs}, Con{n1, vs}, Mc.R.t2(), n2, ea1), hw,
        ppn.hn_set(s1, Mc.R.t2(), n2, hn1), ppn.ec_set(s1, u, Mc.R.t2(), n2, ec1), ppn.ei_set(s1, u, Mc.R.t2(), n2, ei1),
        ot1, ot2,
        +s9 => +v => +rs9 => +vs9 => +ea9 => +hw9 => +hv => +hc => r =>
          k(s9, v, rs9, vs9, ea9, hw9, hv, hc, ppn.tr(Hp.Cx.ds(x), fl, be, xa, xb, ta, tb, tl1, tl2, v, eta, etb, hbb, r)))))

# the when of the byte compare, by the value be of the compare
def ppn.adv_go(be: Bool, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gf: Nat, +g2: Nat, +tl1: Bk.Term, +tl2: Bk.Term, +xa: Word(8n), +xb: Word(8n), +fl: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, Mc.R.t1()) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, Mc.R.t2()) == Some{a2} : Maybe<&2, U32>}, +h3: {Lg.Reg(s, Mc.R.t3()) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  +rs: List<&2, Nat>, +vs: List<&2, U32>, +ea: {s == ppn.app(u, rs, vs) : Cr.Cir.State}, +hw: {ppn.okw(rs) == True{} : Bool},
  +hn: {Lg.St.nregs(s) == Mc.Mach.regs() : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {ppn.Ifn(s) == ppn.Ifn(u) : List<&2, U32>},
  +ic1: {Lg.St.is_cell(u, a1) == True{} : Bool}, +ic2: {Lg.St.is_cell(u, a2) == True{} : Bool},
  +ot1: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, Hp.Fd(3n, Lg.St.cells(u), a1), tl1),
  +ot2: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), g2, Hp.Fd(3n, Lg.St.cells(u), a2), tl2),
  +eta: {ta == Pr.T.con(Pr.T.byte(xa), tl1) : Bk.Term},
  +etb: {tb == Pr.T.con(Pr.T.byte(xb), tl2) : Bk.Term},
  +hbb: {be == Sd.Byte.is_eq(xa, xb) : Bool},
  +hne: {Cr.Cir.eval(Mc.M.ne(Mc.M.f(3n, Mc.M.g(Mc.R.k())), Mc.M.f(3n, Mc.M.g(Mc.R.t4()))), s) == Some{Bool.to_u32(Bool.not(be))} : Maybe<&2, U32>},
  k: ppn.K(x, u, Q, fl, ta, tb),
  rec: @+s5: Cr.Cir.State -> @+n1: U32 -> @+n2: U32 -> @+t1: Bk.Term -> @+t2: Bk.Term -> @+gy2: Nat -> @+fl2: Bool ->
    @+h1x: {Lg.Reg(s5, Mc.R.t1()) == Some{n1} : Maybe<&2, U32>} -> @+h2x: {Lg.Reg(s5, Mc.R.t2()) == Some{n2} : Maybe<&2, U32>} -> @+h3x: {Lg.Reg(s5, Mc.R.t3()) == Some{Bool.pick(U32, fl2, 1, 4)} : Maybe<&2, U32>} ->
    @+rsx: List<&2, Nat> -> @+vsx: List<&2, U32> -> @+eax: {s5 == ppn.app(u, rsx, vsx) : Cr.Cir.State} -> @+hwx: {ppn.okw(rsx) == True{} : Bool} ->
    @+hnx: {Lg.St.nregs(s5) == Mc.Mach.regs() : Nat} -> @+ecx: {Lg.St.cells(s5) == Lg.St.cells(u) : Cr.Cir.Cells} ->
    @+eix: {ppn.Ifn(s5) == ppn.Ifn(u) : List<&2, U32>} ->
    @+ozx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, n1, t1) -> @+oyx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy2, n2, t2) ->
    @kx: ppn.K(x, u, Q, fl2, t1, t2) -> Lg.Tot.with(funcs, ppn.while(), s5, b, Q, H)) ->
  Lg.Tot.with(funcs, ppn.inner(), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H):
  match be:
    case True{}:
      PP.pp.seq(funcs, Mc.M.when(Mc.M.ne(Mc.M.f(3n, Mc.M.g(Mc.R.k())), Mc.M.f(3n, Mc.M.g(Mc.R.t4()))), Mc.M.set(Mc.R.t3(), Mc.M.c(4))), Mc.M.do([Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.t1()))), Mc.M.set(Mc.R.t2(), Mc.M.f(3n, Mc.M.g(Mc.R.t2())))]), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H,
        PP.pp.when_no(funcs, Mc.M.ne(Mc.M.f(3n, Mc.M.g(Mc.R.k())), Mc.M.f(3n, Mc.M.g(Mc.R.t4()))), Mc.M.set(Mc.R.t3(), Mc.M.c(4)), s, b, s9 => Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.t1()))), Mc.M.set(Mc.R.t2(), Mc.M.f(3n, Mc.M.g(Mc.R.t2())))]), s9, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H), H, False{}, hne, {==},
          ppn.b_adv(funcs, x, u, s, a1, a2, ta, tb, gf, g2, tl1, tl2, xa, xb, fl, True{}, b, Q, H, h1, h2,
            (%ppn.pk_t0(fl) : {Lg.Reg(s, Mc.R.t3()) == Some{_} : Maybe<&2, U32>}; h3), rs, vs, ea, hw, hn, ec, ei, ic1, ic2, ot1, ot2, eta, etb, hbb, k, rec)))
    case False{}:
      +lt3 = ppn.lt(s, Mc.R.t3(), hn, {==})
      +s5 = Lg.St.set(s, Mc.R.t3(), 4)
      PP.pp.seq(funcs, Mc.M.when(Mc.M.ne(Mc.M.f(3n, Mc.M.g(Mc.R.k())), Mc.M.f(3n, Mc.M.g(Mc.R.t4()))), Mc.M.set(Mc.R.t3(), Mc.M.c(4))), Mc.M.do([Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.t1()))), Mc.M.set(Mc.R.t2(), Mc.M.f(3n, Mc.M.g(Mc.R.t2())))]), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H,
        PP.pp.if_b(funcs, Mc.M.ne(Mc.M.f(3n, Mc.M.g(Mc.R.k())), Mc.M.f(3n, Mc.M.g(Mc.R.t4()))), Mc.M.set(Mc.R.t3(), Mc.M.c(4)), Cr.Cir.Stmt.nop{}, s, b, s9 => Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.t1()))), Mc.M.set(Mc.R.t2(), Mc.M.f(3n, Mc.M.g(Mc.R.t2())))]), s9, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H), H, True{}, hne,
          +_ => MvC.cl.tot_set(funcs, Mc.R.t3(), Mc.M.c(4), s, b, s9 => Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.t1()))), Mc.M.set(Mc.R.t2(), Mc.M.f(3n, Mc.M.g(Mc.R.t2())))]), s9, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H), H, 4, {==}, lt3,
            ppn.b_adv(funcs, x, u, s5, a1, a2, ta, tb, gf, g2, tl1, tl2, xa, xb, fl, False{}, b, Q, H,
              PP.pp.reg_keep(s, Mc.R.t3(), 4, Mc.R.t1(), a1, lt3, {==}, h1),
              PP.pp.reg_keep(s, Mc.R.t3(), 4, Mc.R.t2(), a2, lt3, {==}, h2),
              (%ppn.pk_f0(fl) : {Lg.Reg(s5, Mc.R.t3()) == Some{_} : Maybe<&2, U32>}; MvC.cl.reg_set_eq(s, Mc.R.t3(), 4, lt3)),
              Con{Mc.R.t3(), rs}, Con{4, vs}, ppn.ea_set(s, u, rs, vs, Mc.R.t3(), 4, ea), hw,
              ppn.hn_set(s, Mc.R.t3(), 4, hn), ppn.ec_set(s, u, Mc.R.t3(), 4, ec), ppn.ei_set(s, u, Mc.R.t3(), 4, ei),
              ic1, ic2, ot1, ot2, eta, etb, hbb, k, rec)),
          +h => K.bool.ff(Lg.Tot.with(funcs, Cr.Cir.Stmt.nop{}, s, b, s9 => Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.t1()))), Mc.M.set(Mc.R.t2(), Mc.M.f(3n, Mc.M.g(Mc.R.t2())))]), s9, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H), H), Equal.sym(Bool, True{}, False{}, h))))

# a word cell of width 8 is a byte
def ppn.byte_t(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +ev: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +h19: {U32.is_eq(Hp.Tg(m, c), Mc.T.word()) == True{} : Bool},
  +h8: {U32.is_eq(Hp.Fd(2n, m, c), 8) == True{} : Bool}) -> {t == Pr.T.byte(IPr.ip.word_take(8n, Hp.Fd(3n, m, c))) : Bk.Term}:
  +e8 = MvC.cl.u32_eq_ok(Hp.Fd(2n, m, c), 8, h8)
  +v3 = Hp.Fd(3n, m, c)
  +ea0 = Pair.snd({Hp.V.word.ok(Hp.Fd(2n, m, c), v3) == True{} : Bool}, {t == Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), v3) : Bk.Term},
    Hp.view.word(g, x, m, c, 0n, t, ev, MvC.cl.u32_eq_ok(Hp.Tg(m, c), Mc.T.word(), h19)))
  +ea1 : {t == Hp.V.word(8n, v3) : Bk.Term} = (%e8 : {t == Hp.V.word(U32.to_nat(_), v3) : Bk.Term}; ea0)
  Equal.trans(Bk.Term, t, Hp.V.word(8n, v3), Pr.T.byte(IPr.ip.word_take(8n, v3)), ea1, IPr.ip.v_word_is_take(8n, v3))

def ppn.byte_z(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +ev: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +h19: {U32.is_eq(Hp.Tg(m, c), Mc.T.word()) == True{} : Bool},
  +h8: {U32.is_eq(Hp.Fd(2n, m, c), 8) == True{} : Bool}) -> {U32.is_zero(U32.shrn(Hp.Fd(3n, m, c), 8n)) == True{} : Bool}:
  +e8 = MvC.cl.u32_eq_ok(Hp.Fd(2n, m, c), 8, h8)
  +v3 = Hp.Fd(3n, m, c)
  +hok0 = Pair.fst({Hp.V.word.ok(Hp.Fd(2n, m, c), v3) == True{} : Bool}, {t == Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), v3) : Bk.Term},
    Hp.view.word(g, x, m, c, 0n, t, ev, MvC.cl.u32_eq_ok(Hp.Tg(m, c), Mc.T.word(), h19)))
  +hok : {Hp.V.word.ok(8, v3) == True{} : Bool} = (%e8 : {Hp.V.word.ok(_, v3) == True{} : Bool}; hok0)
  K.bool.and_r(U32.is_le(8, 32), U32.is_zero(U32.shrn(v3, 8n)), hok)

# both heads are bytes: compare them, then go on
def ppn.byt(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gf: Nat, +f1: Nat, +f2: Nat, +hh1: Bk.Term, +hh2: Bk.Term, +tl1: Bk.Term, +tl2: Bk.Term, +fl: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, Mc.R.t1()) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, Mc.R.t2()) == Some{a2} : Maybe<&2, U32>}, +h3: {Lg.Reg(s, Mc.R.t3()) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  +hk: {Lg.Reg(s, Mc.R.k()) == Some{Hp.Fd(2n, Lg.St.cells(u), a1)} : Maybe<&2, U32>}, +h4: {Lg.Reg(s, Mc.R.t4()) == Some{Hp.Fd(2n, Lg.St.cells(u), a2)} : Maybe<&2, U32>},
  +rs: List<&2, Nat>, +vs: List<&2, U32>, +ea: {s == ppn.app(u, rs, vs) : Cr.Cir.State}, +hw: {ppn.okw(rs) == True{} : Bool},
  +hn: {Lg.St.nregs(s) == Mc.Mach.regs() : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {ppn.Ifn(s) == ppn.Ifn(u) : List<&2, U32>},
  +ic1: {Lg.St.is_cell(u, a1) == True{} : Bool}, +ic2: {Lg.St.is_cell(u, a2) == True{} : Bool},
  +hoh1: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f1, Hp.Fd(2n, Lg.St.cells(u), a1), hh1), +hoh2: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(2n, Lg.St.cells(u), a2), hh2),
  +et1: {ta == Pr.T.con(hh1, tl1) : Bk.Term}, +et2: {tb == Pr.T.con(hh2, tl2) : Bk.Term},
  +ot1: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, Hp.Fd(3n, Lg.St.cells(u), a1), tl1), +ot2: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(3n, Lg.St.cells(u), a2), tl2),
  +hcw: {True{} == Bool.and(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8)), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8))) : Bool},
  k: ppn.K(x, u, Q, fl, ta, tb),
  rec: @+s5: Cr.Cir.State -> @+n1: U32 -> @+n2: U32 -> @+t1: Bk.Term -> @+t2: Bk.Term -> @+gy2: Nat -> @+fl2: Bool ->
    @+h1x: {Lg.Reg(s5, Mc.R.t1()) == Some{n1} : Maybe<&2, U32>} -> @+h2x: {Lg.Reg(s5, Mc.R.t2()) == Some{n2} : Maybe<&2, U32>} -> @+h3x: {Lg.Reg(s5, Mc.R.t3()) == Some{Bool.pick(U32, fl2, 1, 4)} : Maybe<&2, U32>} ->
    @+rsx: List<&2, Nat> -> @+vsx: List<&2, U32> -> @+eax: {s5 == ppn.app(u, rsx, vsx) : Cr.Cir.State} -> @+hwx: {ppn.okw(rsx) == True{} : Bool} ->
    @+hnx: {Lg.St.nregs(s5) == Mc.Mach.regs() : Nat} -> @+ecx: {Lg.St.cells(s5) == Lg.St.cells(u) : Cr.Cir.Cells} ->
    @+eix: {ppn.Ifn(s5) == ppn.Ifn(u) : List<&2, U32>} ->
    @+ozx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, n1, t1) -> @+oyx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy2, n2, t2) ->
    @kx: ppn.K(x, u, Q, fl2, t1, t2) -> Lg.Tot.with(funcs, ppn.while(), s5, b, Q, H)) ->
  Lg.Tot.with(funcs, ppn.inner(), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H):
  +hc = Equal.sym(Bool, True{}, Bool.and(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8)), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8))), hcw)
  +hL = K.bool.and_l(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8)), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8)), hc)
  +hR = K.bool.and_r(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8)), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8)), hc)
  +hA19 = K.bool.and_l(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8), hL)
  +hA8 = K.bool.and_r(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8), hL)
  +hB19 = K.bool.and_l(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8), hR)
  +hB8 = K.bool.and_r(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8), hR)
  +evA = RO.out.ok_tm(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f1, Hp.Fd(2n, Lg.St.cells(u), a1), hh1, hoh1)
  +evB = RO.out.ok_tm(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(2n, Lg.St.cells(u), a2), hh2, hoh2)
  +eb1 = ppn.byte_t(f1, x, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1), hh1, evA, hA19, hA8)
  +eb2 = ppn.byte_t(f2, x, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2), hh2, evB, hB19, hB8)
  +hz1 = ppn.byte_z(f1, x, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1), hh1, evA, hA19, hA8)
  +hz2 = ppn.byte_z(f2, x, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2), hh2, evB, hB19, hB8)
  +hbb = IPr.ip.u32_eq_byte(Hp.Fd(3n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Hp.Fd(3n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), hz1, hz2)
  +eta : {ta == Pr.T.con(Pr.T.byte(IPr.ip.word_take(8n, Hp.Fd(3n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)))), tl1) : Bk.Term} = (%eb1 : {ta == Pr.T.con(_, tl1) : Bk.Term}; et1)
  +etb : {tb == Pr.T.con(Pr.T.byte(IPr.ip.word_take(8n, Hp.Fd(3n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)))), tl2) : Bk.Term} = (%eb2 : {tb == Pr.T.con(_, tl2) : Bk.Term}; et2)
  +ick1 = ppn.ic(s, u, Hp.Fd(2n, Lg.St.cells(u), a1), ei, RO.out.ok_is_cell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f1, Hp.Fd(2n, Lg.St.cells(u), a1), hh1, hoh1))
  +ick2 = ppn.ic(s, u, Hp.Fd(2n, Lg.St.cells(u), a2), ei, RO.out.ok_is_cell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(2n, Lg.St.cells(u), a2), hh2, hoh2))
  +hne = MvC.cl.eval_op(Cr.Cir.Op.ne{}, Mc.M.f(3n, Mc.M.g(Mc.R.k())), Mc.M.f(3n, Mc.M.g(Mc.R.t4())), s, Hp.Fd(3n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Hp.Fd(3n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)),
    ppn.ev_fd(3n, Mc.M.g(Mc.R.k()), s, u, Hp.Fd(2n, Lg.St.cells(u), a1), hk, ick1, ec), ppn.ev_fd(3n, Mc.M.g(Mc.R.t4()), s, u, Hp.Fd(2n, Lg.St.cells(u), a2), h4, ick2, ec))
  ppn.adv_go(U32.is_eq(Hp.Fd(3n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Hp.Fd(3n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2))), funcs, x, u, s, a1, a2, ta, tb, gf, f2, tl1, tl2, IPr.ip.word_take(8n, Hp.Fd(3n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1))), IPr.ip.word_take(8n, Hp.Fd(3n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2))), fl, b, Q, H, h1, h2, h3,
    rs, vs, ea, hw, hn, ec, ei, ic1, ic2, ot1, ot2, eta, etb, hbb, hne, k, rec)

# the w8 test, by its value cw
def ppn.w8_go(cw: Bool, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gf: Nat, +f1: Nat, +f2: Nat, +hh1: Bk.Term, +hh2: Bk.Term, +tl1: Bk.Term, +tl2: Bk.Term, +fl: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, Mc.R.t1()) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, Mc.R.t2()) == Some{a2} : Maybe<&2, U32>}, +h3: {Lg.Reg(s, Mc.R.t3()) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  +hk: {Lg.Reg(s, Mc.R.k()) == Some{Hp.Fd(2n, Lg.St.cells(u), a1)} : Maybe<&2, U32>}, +h4: {Lg.Reg(s, Mc.R.t4()) == Some{Hp.Fd(2n, Lg.St.cells(u), a2)} : Maybe<&2, U32>},
  +rs: List<&2, Nat>, +vs: List<&2, U32>, +ea: {s == ppn.app(u, rs, vs) : Cr.Cir.State}, +hw: {ppn.okw(rs) == True{} : Bool},
  +hn: {Lg.St.nregs(s) == Mc.Mach.regs() : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {ppn.Ifn(s) == ppn.Ifn(u) : List<&2, U32>},
  +ic1: {Lg.St.is_cell(u, a1) == True{} : Bool}, +ic2: {Lg.St.is_cell(u, a2) == True{} : Bool},
  +hoh1: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f1, Hp.Fd(2n, Lg.St.cells(u), a1), hh1), +hoh2: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(2n, Lg.St.cells(u), a2), hh2),
  +et1: {ta == Pr.T.con(hh1, tl1) : Bk.Term}, +et2: {tb == Pr.T.con(hh2, tl2) : Bk.Term},
  +ot1: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, Hp.Fd(3n, Lg.St.cells(u), a1), tl1), +ot2: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(3n, Lg.St.cells(u), a2), tl2),
  +he: {Cr.Cir.eval(ppn.w8(), s) == Some{Bool.to_u32(cw)} : Maybe<&2, U32>},
  +hcw: {cw == Bool.and(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8)), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8))) : Bool},
  k: ppn.K(x, u, Q, fl, ta, tb),
  rec: @+s5: Cr.Cir.State -> @+n1: U32 -> @+n2: U32 -> @+t1: Bk.Term -> @+t2: Bk.Term -> @+gy2: Nat -> @+fl2: Bool ->
    @+h1x: {Lg.Reg(s5, Mc.R.t1()) == Some{n1} : Maybe<&2, U32>} -> @+h2x: {Lg.Reg(s5, Mc.R.t2()) == Some{n2} : Maybe<&2, U32>} -> @+h3x: {Lg.Reg(s5, Mc.R.t3()) == Some{Bool.pick(U32, fl2, 1, 4)} : Maybe<&2, U32>} ->
    @+rsx: List<&2, Nat> -> @+vsx: List<&2, U32> -> @+eax: {s5 == ppn.app(u, rsx, vsx) : Cr.Cir.State} -> @+hwx: {ppn.okw(rsx) == True{} : Bool} ->
    @+hnx: {Lg.St.nregs(s5) == Mc.Mach.regs() : Nat} -> @+ecx: {Lg.St.cells(s5) == Lg.St.cells(u) : Cr.Cir.Cells} ->
    @+eix: {ppn.Ifn(s5) == ppn.Ifn(u) : List<&2, U32>} ->
    @+ozx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, n1, t1) -> @+oyx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy2, n2, t2) ->
    @kx: ppn.K(x, u, Q, fl2, t1, t2) -> Lg.Tot.with(funcs, ppn.while(), s5, b, Q, H)) ->
  Lg.Tot.with(funcs, Mc.M.if(ppn.w8(), ppn.inner(), Mc.M.set(Mc.R.t3(), Mc.M.c(0))), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H):
  match cw:
    case True{}:
      PP.pp.if_b(funcs, ppn.w8(), ppn.inner(), Mc.M.set(Mc.R.t3(), Mc.M.c(0)), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H, True{}, he,
        +_ => ppn.byt(funcs, x, u, s, a1, a2, ta, tb, gf, f1, f2, hh1, hh2, tl1, tl2, fl, b, Q, H, h1, h2, h3, hk, h4, rs, vs, ea, hw, hn, ec, ei, ic1, ic2, hoh1, hoh2, et1, et2, ot1, ot2, hcw, k, rec),
        +h => K.bool.ff(Lg.Tot.with(funcs, Mc.M.set(Mc.R.t3(), Mc.M.c(0)), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H), Equal.sym(Bool, True{}, False{}, h)))
    case False{}:
      PP.pp.if_b(funcs, ppn.w8(), ppn.inner(), Mc.M.set(Mc.R.t3(), Mc.M.c(0)), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H, False{}, he,
        +h => K.bool.ff(Lg.Tot.with(funcs, ppn.inner(), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H), h),
        +_ => MvC.cl.tot_set(funcs, Mc.R.t3(), Mc.M.c(0), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H, 0, {==}, ppn.lt(s, Mc.R.t3(), hn, {==}),
          ppn.fin(funcs, x, u, s, b, Q, H, fl, ta, tb, rs, vs, ea, hw, hn, ec, ei, 0, {==}, Inl{{==}}, k)))

# both are Cons: k = head 1, t4 = head 2, then the w8 test
def ppn.b_cc2(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gf: Nat, +f1: Nat, +f2: Nat, +hh1: Bk.Term, +hh2: Bk.Term, +tl1: Bk.Term, +tl2: Bk.Term, +fl: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, Mc.R.t1()) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, Mc.R.t2()) == Some{a2} : Maybe<&2, U32>}, +h3: {Lg.Reg(s, Mc.R.t3()) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  +rs: List<&2, Nat>, +vs: List<&2, U32>, +ea: {s == ppn.app(u, rs, vs) : Cr.Cir.State}, +hw: {ppn.okw(rs) == True{} : Bool},
  +hn: {Lg.St.nregs(s) == Mc.Mach.regs() : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {ppn.Ifn(s) == ppn.Ifn(u) : List<&2, U32>},
  +ic1: {Lg.St.is_cell(u, a1) == True{} : Bool}, +ic2: {Lg.St.is_cell(u, a2) == True{} : Bool},
  +eg1: {1n+gf == 1n+f1 : Nat},
  +et1: {ta == Hp.V.con(hh1, tl1) : Bk.Term}, +hoh1: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f1, Hp.Fd(2n, Lg.St.cells(u), a1), hh1), +hotl1: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f1, Hp.Fd(3n, Lg.St.cells(u), a1), tl1),
  +et2: {tb == Hp.V.con(hh2, tl2) : Bk.Term}, +hoh2: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(2n, Lg.St.cells(u), a2), hh2), +hotl2: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(3n, Lg.St.cells(u), a2), tl2),
  k: ppn.K(x, u, Q, fl, ta, tb),
  rec: @+s5: Cr.Cir.State -> @+n1: U32 -> @+n2: U32 -> @+t1: Bk.Term -> @+t2: Bk.Term -> @+gy2: Nat -> @+fl2: Bool ->
    @+h1x: {Lg.Reg(s5, Mc.R.t1()) == Some{n1} : Maybe<&2, U32>} -> @+h2x: {Lg.Reg(s5, Mc.R.t2()) == Some{n2} : Maybe<&2, U32>} -> @+h3x: {Lg.Reg(s5, Mc.R.t3()) == Some{Bool.pick(U32, fl2, 1, 4)} : Maybe<&2, U32>} ->
    @+rsx: List<&2, Nat> -> @+vsx: List<&2, U32> -> @+eax: {s5 == ppn.app(u, rsx, vsx) : Cr.Cir.State} -> @+hwx: {ppn.okw(rsx) == True{} : Bool} ->
    @+hnx: {Lg.St.nregs(s5) == Mc.Mach.regs() : Nat} -> @+ecx: {Lg.St.cells(s5) == Lg.St.cells(u) : Cr.Cir.Cells} ->
    @+eix: {ppn.Ifn(s5) == ppn.Ifn(u) : List<&2, U32>} ->
    @+ozx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, n1, t1) -> @+oyx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy2, n2, t2) ->
    @kx: ppn.K(x, u, Q, fl2, t1, t2) -> Lg.Tot.with(funcs, ppn.while(), s5, b, Q, H)) ->
  Lg.Tot.with(funcs, ppn.ccb(), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H):
  +ot1 : RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, Hp.Fd(3n, Lg.St.cells(u), a1), tl1) =
    (%Equal.sym(Nat, gf, f1, ppn.succ_inj(gf, f1, eg1)) : RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), _, Hp.Fd(3n, Lg.St.cells(u), a1), tl1); hotl1)
  +ltk = ppn.lt(s, Mc.R.k(), hn, {==})
  +sk = Lg.St.set(s, Mc.R.k(), Hp.Fd(2n, Lg.St.cells(u), a1))
  +hnk = ppn.hn_set(s, Mc.R.k(), Hp.Fd(2n, Lg.St.cells(u), a1), hn)
  +eck = ppn.ec_set(s, u, Mc.R.k(), Hp.Fd(2n, Lg.St.cells(u), a1), ec)
  +eik = ppn.ei_set(s, u, Mc.R.k(), Hp.Fd(2n, Lg.St.cells(u), a1), ei)
  +eak = ppn.ea_set(s, u, rs, vs, Mc.R.k(), Hp.Fd(2n, Lg.St.cells(u), a1), ea)
  +lt4 = ppn.lt(sk, Mc.R.t4(), hnk, {==})
  +s4 = Lg.St.set(sk, Mc.R.t4(), Hp.Fd(2n, Lg.St.cells(u), a2))
  +h1k = PP.pp.reg_keep(s, Mc.R.k(), Hp.Fd(2n, Lg.St.cells(u), a1), Mc.R.t1(), a1, ltk, {==}, h1)
  +h2k = PP.pp.reg_keep(s, Mc.R.k(), Hp.Fd(2n, Lg.St.cells(u), a1), Mc.R.t2(), a2, ltk, {==}, h2)
  +h3k = PP.pp.reg_keep(s, Mc.R.k(), Hp.Fd(2n, Lg.St.cells(u), a1), Mc.R.t3(), Bool.pick(U32, fl, 1, 4), ltk, {==}, h3)
  +h14 = PP.pp.reg_keep(sk, Mc.R.t4(), Hp.Fd(2n, Lg.St.cells(u), a2), Mc.R.t1(), a1, lt4, {==}, h1k)
  +h24 = PP.pp.reg_keep(sk, Mc.R.t4(), Hp.Fd(2n, Lg.St.cells(u), a2), Mc.R.t2(), a2, lt4, {==}, h2k)
  +h34 = PP.pp.reg_keep(sk, Mc.R.t4(), Hp.Fd(2n, Lg.St.cells(u), a2), Mc.R.t3(), Bool.pick(U32, fl, 1, 4), lt4, {==}, h3k)
  +hk4 = PP.pp.reg_keep(sk, Mc.R.t4(), Hp.Fd(2n, Lg.St.cells(u), a2), Mc.R.k(), Hp.Fd(2n, Lg.St.cells(u), a1), lt4, {==}, MvC.cl.reg_set_eq(s, Mc.R.k(), Hp.Fd(2n, Lg.St.cells(u), a1), ltk))
  +h44 = MvC.cl.reg_set_eq(sk, Mc.R.t4(), Hp.Fd(2n, Lg.St.cells(u), a2), lt4)
  +rs4 : List<&2, Nat> = Con{Mc.R.t4(), Con{Mc.R.k(), rs}}
  +vs4 : List<&2, U32> = Con{Hp.Fd(2n, Lg.St.cells(u), a2), Con{Hp.Fd(2n, Lg.St.cells(u), a1), vs}}
  +ea4 = ppn.ea_set(sk, u, Con{Mc.R.k(), rs}, Con{Hp.Fd(2n, Lg.St.cells(u), a1), vs}, Mc.R.t4(), Hp.Fd(2n, Lg.St.cells(u), a2), eak)
  +hn4 = ppn.hn_set(sk, Mc.R.t4(), Hp.Fd(2n, Lg.St.cells(u), a2), hnk)
  +ec4 = ppn.ec_set(sk, u, Mc.R.t4(), Hp.Fd(2n, Lg.St.cells(u), a2), eck)
  +ei4 = ppn.ei_set(sk, u, Mc.R.t4(), Hp.Fd(2n, Lg.St.cells(u), a2), eik)
  +ick1 = ppn.ic(s4, u, Hp.Fd(2n, Lg.St.cells(u), a1), ei4, RO.out.ok_is_cell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f1, Hp.Fd(2n, Lg.St.cells(u), a1), hh1, hoh1))
  +ick2 = ppn.ic(s4, u, Hp.Fd(2n, Lg.St.cells(u), a2), ei4, RO.out.ok_is_cell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f2, Hp.Fd(2n, Lg.St.cells(u), a2), hh2, hoh2))
  +eA = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.k())), Mc.M.c(Mc.T.word()), s4, Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word(),
    ppn.ev_tg(Mc.M.g(Mc.R.k()), s4, u, Hp.Fd(2n, Lg.St.cells(u), a1), hk4, ick1, ec4), {==})
  +eB = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(Mc.R.k())), Mc.M.c(8), s4, Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8,
    ppn.ev_fd(2n, Mc.M.g(Mc.R.k()), s4, u, Hp.Fd(2n, Lg.St.cells(u), a1), hk4, ick1, ec4), {==})
  +eC = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.t4())), Mc.M.c(Mc.T.word()), s4, Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word(),
    ppn.ev_tg(Mc.M.g(Mc.R.t4()), s4, u, Hp.Fd(2n, Lg.St.cells(u), a2), h44, ick2, ec4), {==})
  +eD = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(Mc.R.t4())), Mc.M.c(8), s4, Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8,
    ppn.ev_fd(2n, Mc.M.g(Mc.R.t4()), s4, u, Hp.Fd(2n, Lg.St.cells(u), a2), h44, ick2, ec4), {==})
  +eL = PP.pp.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.k())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.k())), Mc.M.c(8)), s4, U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8), eA, eB)
  +eR = PP.pp.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t4())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.t4())), Mc.M.c(8)), s4, U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8), eC, eD)
  +ew = PP.pp.ev_and(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.k())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.k())), Mc.M.c(8))),
    Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t4())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.t4())), Mc.M.c(8))), s4,
    Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8)), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8)), eL, eR)
  MvC.cl.tot_seq_set(funcs, Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.t1())), Mc.M.do([Mc.M.set(Mc.R.t4(), Mc.M.f(2n, Mc.M.g(Mc.R.t2()))), Mc.M.if(ppn.w8(), ppn.inner(), Mc.M.set(Mc.R.t3(), Mc.M.c(0)))]),
    s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H, Hp.Fd(2n, Lg.St.cells(u), a1), ppn.ev_fd(2n, Mc.M.g(Mc.R.t1()), s, u, a1, h1, ppn.ic(s, u, a1, ei, ic1), ec), ltk,
    MvC.cl.tot_seq_set(funcs, Mc.R.t4(), Mc.M.f(2n, Mc.M.g(Mc.R.t2())), Mc.M.do([Mc.M.if(ppn.w8(), ppn.inner(), Mc.M.set(Mc.R.t3(), Mc.M.c(0)))]),
      sk, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H, Hp.Fd(2n, Lg.St.cells(u), a2), ppn.ev_fd(2n, Mc.M.g(Mc.R.t2()), sk, u, a2, h2k, ppn.ic(sk, u, a2, eik, ic2), eck), lt4,
      PP.pp.seq_nop(funcs, Mc.M.if(ppn.w8(), ppn.inner(), Mc.M.set(Mc.R.t3(), Mc.M.c(0))), s4, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H,
        ppn.w8_go(Bool.and(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a1)), 8)), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), Hp.Fd(2n, Lg.St.cells(u), a2)), 8))), funcs, x, u, s4, a1, a2, ta, tb, gf, f1, f2, hh1, hh2, tl1, tl2, fl, b, Q, H, h14, h24, h34, hk4, h44,
          rs4, vs4, ea4, hw, hn4, ec4, ei4, ic1, ic2, hoh1, hoh2, et1, et2, ot1, hotl2, ew, {==}, k, rec))))

# the mix test: one is Nil, the other a Con
def ppn.mix_go(cm: Bool, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gf: Nat, +gy: Nat, +fl: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, Mc.R.t1()) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, Mc.R.t2()) == Some{a2} : Maybe<&2, U32>}, +h3: {Lg.Reg(s, Mc.R.t3()) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  +rs: List<&2, Nat>, +vs: List<&2, U32>, +ea: {s == ppn.app(u, rs, vs) : Cr.Cir.State}, +hw: {ppn.okw(rs) == True{} : Bool},
  +hn: {Lg.St.nregs(s) == Mc.Mach.regs() : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {ppn.Ifn(s) == ppn.Ifn(u) : List<&2, U32>},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +ic1: {Lg.St.is_cell(u, a1) == True{} : Bool}, +ic2: {Lg.St.is_cell(u, a2) == True{} : Bool},
  +oz: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), 1n+gf, a1, ta), +oy: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, a2, tb),
  +hm: {Cr.Cir.eval(ppn.mix(), s) == Some{Bool.to_u32(cm)} : Maybe<&2, U32>},
  +hcm: {cm == Bool.or(Bool.and(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con())), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(a2, Mc.I.nil()))) : Bool},
  k: ppn.K(x, u, Q, fl, ta, tb)) ->
  Lg.Tot.with(funcs, Mc.M.if(ppn.mix(), Mc.M.set(Mc.R.t3(), Mc.M.c(2)), Mc.M.set(Mc.R.t3(), Mc.M.c(0))), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H):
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
          ppn.con_vals(x, gy, Lg.St.cells(u), a2, tb, RO.out.ok_tm(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, a2, tb, oy), htg, Pr.NamePair(Hp.Cx.ds(x), ta, tb, False{}),
            +h => +tl => +et => vh => vt => Pr.NamePair.NilCon{h, tl, ena, et, vh, vt, {==}}),
        +hx =>
          +hy = MvC.cl.or_elim_f(Bool.and(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con())), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(a2, Mc.I.nil())), hx, hc)
          +ha2 = MvC.cl.u32_eq_ok(a2, Mc.I.nil(), K.bool.and_r(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(a2, Mc.I.nil()), hy))
          +htg = K.bool.and_l(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(a2, Mc.I.nil()), hy)
          +otb : {Hp.V.tm(gy, x, Lg.St.cells(u), Mc.I.nil(), 0n) == Some{tb} : Maybe<&2, Bk.Term>} =
            (%ha2 : {Hp.V.tm(gy, x, Lg.St.cells(u), _, 0n) == Some{tb} : Maybe<&2, Bk.Term>}; RO.out.ok_tm(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, a2, tb, oy))
          +enb = PP.ppn.nil_view(gy, x, Lg.St.cells(u), tb, hi, otb)
          ppn.con_vals(x, 1n+gf, Lg.St.cells(u), a1, ta, RO.out.ok_tm(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), 1n+gf, a1, ta, oz), htg, Pr.NamePair(Hp.Cx.ds(x), ta, tb, False{}),
            +h => +tl => +et => vh => vt => Pr.NamePair.ConNil{h, tl, et, enb, vh, vt, {==}}))
      PP.pp.if_b(funcs, ppn.mix(), Mc.M.set(Mc.R.t3(), Mc.M.c(2)), Mc.M.set(Mc.R.t3(), Mc.M.c(0)), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H, True{}, hm,
        +_ => MvC.cl.tot_set(funcs, Mc.R.t3(), Mc.M.c(2), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H, 2, {==}, ppn.lt(s, Mc.R.t3(), hn, {==}),
          ppn.fin(funcs, x, u, s, b, Q, H, fl, ta, tb, rs, vs, ea, hw, hn, ec, ei, 2, {==}, Inr{(False{}, (ppn.two(fl), np))}, k)),
        +h => K.bool.ff(Lg.Tot.with(funcs, Mc.M.set(Mc.R.t3(), Mc.M.c(0)), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H), Equal.sym(Bool, True{}, False{}, h)))
    case False{}:
      PP.pp.if_b(funcs, ppn.mix(), Mc.M.set(Mc.R.t3(), Mc.M.c(2)), Mc.M.set(Mc.R.t3(), Mc.M.c(0)), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H, False{}, hm,
        +h => K.bool.ff(Lg.Tot.with(funcs, Mc.M.set(Mc.R.t3(), Mc.M.c(2)), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H), h),
        +_ => MvC.cl.tot_set(funcs, Mc.R.t3(), Mc.M.c(0), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H, 0, {==}, ppn.lt(s, Mc.R.t3(), hn, {==}),
          ppn.fin(funcs, x, u, s, b, Q, H, fl, ta, tb, rs, vs, ea, hw, hn, ec, ei, 0, {==}, Inl{{==}}, k)))

# the nn test: both are Nil
def ppn.nn_go(cn: Bool, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gf: Nat, +gy: Nat, +fl: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, Mc.R.t1()) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, Mc.R.t2()) == Some{a2} : Maybe<&2, U32>}, +h3: {Lg.Reg(s, Mc.R.t3()) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  +rs: List<&2, Nat>, +vs: List<&2, U32>, +ea: {s == ppn.app(u, rs, vs) : Cr.Cir.State}, +hw: {ppn.okw(rs) == True{} : Bool},
  +hn: {Lg.St.nregs(s) == Mc.Mach.regs() : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {ppn.Ifn(s) == ppn.Ifn(u) : List<&2, U32>},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +ic1: {Lg.St.is_cell(u, a1) == True{} : Bool}, +ic2: {Lg.St.is_cell(u, a2) == True{} : Bool},
  +oz: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), 1n+gf, a1, ta), +oy: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, a2, tb),
  +hnn: {Cr.Cir.eval(ppn.nn(), s) == Some{Bool.to_u32(cn)} : Maybe<&2, U32>},
  +hcn: {cn == Bool.and(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(a2, Mc.I.nil())) : Bool},
  k: ppn.K(x, u, Q, fl, ta, tb)) ->
  Lg.Tot.with(funcs, ppn.rest(), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H):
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
      +hep = PP.pp.ev_pick(Mc.M.eq(Mc.M.g(Mc.R.t3()), Mc.M.c(1)), Mc.M.c(3), Mc.M.c(2), s, U32.is_eq(Bool.pick(U32, fl, 1, 4), 1), 3, 2,
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t3()), Mc.M.c(1), s, Bool.pick(U32, fl, 1, 4), 1, h3, {==}), {==}, {==})
      PP.pp.if_b(funcs, ppn.nn(), ppn.nnb(), Mc.M.if(ppn.mix(), Mc.M.set(Mc.R.t3(), Mc.M.c(2)), Mc.M.set(Mc.R.t3(), Mc.M.c(0))), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H, True{}, hnn,
        +_ => MvC.cl.tot_set(funcs, Mc.R.t3(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.t3()), Mc.M.c(1)), Mc.M.c(3), Mc.M.c(2)), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H, v0, hep,
          ppn.lt(s, Mc.R.t3(), hn, {==}),
          ppn.fin(funcs, x, u, s, b, Q, H, fl, ta, tb, rs, vs, ea, hw, hn, ec, ei, v0, ppn.nn_z(fl),
            Inr{(True{}, (ppn.nn_v(fl), Pr.NamePair.NilNil{ena, enb, {==}}))}, k)),
        +h => K.bool.ff(Lg.Tot.with(funcs, Mc.M.if(ppn.mix(), Mc.M.set(Mc.R.t3(), Mc.M.c(2)), Mc.M.set(Mc.R.t3(), Mc.M.c(0))), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H), Equal.sym(Bool, True{}, False{}, h)))
    case False{}:
      +hm = PP.pp.ev_or(Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t2())), Mc.M.c(Mc.T.con()))), Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t1())), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.I.nil()))), s, Bool.and(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con())), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(a2, Mc.I.nil())),
        PP.pp.ev_and(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t2())), Mc.M.c(Mc.T.con())), s, U32.is_eq(a1, Mc.I.nil()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con()), MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.I.nil()), s, a1, Mc.I.nil(), h1, {==}), MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.t2())), Mc.M.c(Mc.T.con()), s, Hp.Tg(Lg.St.cells(u), a2), Mc.T.con(), ppn.ev_tg(Mc.M.g(Mc.R.t2()), s, u, a2, h2, ppn.ic(s, u, a2, ei, ic2), ec), {==})),
        PP.pp.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t1())), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.I.nil())), s, U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(a2, Mc.I.nil()), MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.t1())), Mc.M.c(Mc.T.con()), s, Hp.Tg(Lg.St.cells(u), a1), Mc.T.con(), ppn.ev_tg(Mc.M.g(Mc.R.t1()), s, u, a1, h1, ppn.ic(s, u, a1, ei, ic1), ec), {==}), MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.I.nil()), s, a2, Mc.I.nil(), h2, {==})))
      PP.pp.if_b(funcs, ppn.nn(), ppn.nnb(), Mc.M.if(ppn.mix(), Mc.M.set(Mc.R.t3(), Mc.M.c(2)), Mc.M.set(Mc.R.t3(), Mc.M.c(0))), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H, False{}, hnn,
        +h => K.bool.ff(Lg.Tot.with(funcs, ppn.nnb(), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H), h),
        +_ => ppn.mix_go(Bool.or(Bool.and(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con())), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(a2, Mc.I.nil()))), funcs, x, u, s, a1, a2, ta, tb, gf, gy, fl, b, Q, H, h1, h2, h3, rs, vs, ea, hw, hn, ec, ei, hi, ic1, ic2, oz, oy, hm, {==}, k))

# the cc test: both are Cons
def ppn.cc_go(cb: Bool, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gf: Nat, +gy: Nat, +fl: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, Mc.R.t1()) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, Mc.R.t2()) == Some{a2} : Maybe<&2, U32>}, +h3: {Lg.Reg(s, Mc.R.t3()) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  +rs: List<&2, Nat>, +vs: List<&2, U32>, +ea: {s == ppn.app(u, rs, vs) : Cr.Cir.State}, +hw: {ppn.okw(rs) == True{} : Bool},
  +hn: {Lg.St.nregs(s) == Mc.Mach.regs() : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {ppn.Ifn(s) == ppn.Ifn(u) : List<&2, U32>},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +ic1: {Lg.St.is_cell(u, a1) == True{} : Bool}, +ic2: {Lg.St.is_cell(u, a2) == True{} : Bool},
  +oz: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), 1n+gf, a1, ta), +oy: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, a2, tb),
  +he: {Cr.Cir.eval(ppn.cc(), s) == Some{Bool.to_u32(cb)} : Maybe<&2, U32>},
  +hcb: {cb == Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con())) : Bool},
  k: ppn.K(x, u, Q, fl, ta, tb),
  rec: @+s5: Cr.Cir.State -> @+n1: U32 -> @+n2: U32 -> @+t1: Bk.Term -> @+t2: Bk.Term -> @+gy2: Nat -> @+fl2: Bool ->
    @+h1x: {Lg.Reg(s5, Mc.R.t1()) == Some{n1} : Maybe<&2, U32>} -> @+h2x: {Lg.Reg(s5, Mc.R.t2()) == Some{n2} : Maybe<&2, U32>} -> @+h3x: {Lg.Reg(s5, Mc.R.t3()) == Some{Bool.pick(U32, fl2, 1, 4)} : Maybe<&2, U32>} ->
    @+rsx: List<&2, Nat> -> @+vsx: List<&2, U32> -> @+eax: {s5 == ppn.app(u, rsx, vsx) : Cr.Cir.State} -> @+hwx: {ppn.okw(rsx) == True{} : Bool} ->
    @+hnx: {Lg.St.nregs(s5) == Mc.Mach.regs() : Nat} -> @+ecx: {Lg.St.cells(s5) == Lg.St.cells(u) : Cr.Cir.Cells} ->
    @+eix: {ppn.Ifn(s5) == ppn.Ifn(u) : List<&2, U32>} ->
    @+ozx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gf, n1, t1) -> @+oyx: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy2, n2, t2) ->
    @kx: ppn.K(x, u, Q, fl2, t1, t2) -> Lg.Tot.with(funcs, ppn.while(), s5, b, Q, H)) ->
  Lg.Tot.with(funcs, ppn.body(), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H):
  match cb:
    case True{}:
      +hc = Equal.sym(Bool, True{}, Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con())), hcb)
      +e1 = MvC.cl.u32_eq_ok(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con(), K.bool.and_l(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con()), hc))
      +e2 = MvC.cl.u32_eq_ok(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con(), K.bool.and_r(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con()), hc))
      PP.pp.if_b(funcs, ppn.cc(), ppn.ccb(), ppn.rest(), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H, True{}, he,
        +_ => RO.out.ok_con_kids(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), 1n+gf, a1, ta, oz, e1, Lg.Tot.with(funcs, ppn.ccb(), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H),
          +f1 => +eg1 => +hh1 => +tl1 => +et1 => +hoh1 => +hotl1 =>
          RO.out.ok_con_kids(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, a2, tb, oy, e2, Lg.Tot.with(funcs, ppn.ccb(), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H),
            +f2 => +eg2 => +hh2 => +tl2 => +et2 => +hoh2 => +hotl2 =>
            ppn.b_cc2(funcs, x, u, s, a1, a2, ta, tb, gf, f1, f2, hh1, hh2, tl1, tl2, fl, b, Q, H, h1, h2, h3, rs, vs, ea, hw, hn, ec, ei, ic1, ic2,
              eg1, et1, hoh1, hotl1, et2, hoh2, hotl2, k, rec))),
        +h => K.bool.ff(Lg.Tot.with(funcs, ppn.rest(), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H), Equal.sym(Bool, True{}, False{}, h)))
    case False{}:
      +hnn = PP.pp.ev_and(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.I.nil())), Mc.M.eq(Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.I.nil())), s, U32.is_eq(a1, Mc.I.nil()), U32.is_eq(a2, Mc.I.nil()), MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.I.nil()), s, a1, Mc.I.nil(), h1, {==}), MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t2()), Mc.M.c(Mc.I.nil()), s, a2, Mc.I.nil(), h2, {==}))
      PP.pp.if_b(funcs, ppn.cc(), ppn.ccb(), ppn.rest(), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H, False{}, he,
        +h => K.bool.ff(Lg.Tot.with(funcs, ppn.ccb(), s, b, s9 => Lg.Tot.with(funcs, ppn.while(), s9, b, Q, H), H), h),
        +_ => ppn.nn_go(Bool.and(U32.is_eq(a1, Mc.I.nil()), U32.is_eq(a2, Mc.I.nil())), funcs, x, u, s, a1, a2, ta, tb, gf, gy, fl, b, Q, H, h1, h2, h3, rs, vs, ea, hw, hn, ec, ei, hi, ic1, ic2, oz, oy, hnn, {==}, k))

# the loop, by the fuel of the first list
def ppn.lp(gz: Nat, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +s: Cr.Cir.State, +a1: U32, +a2: U32, +ta: Bk.Term, +tb: Bk.Term,
  +gy: Nat, +fl: Bool, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(s, Mc.R.t1()) == Some{a1} : Maybe<&2, U32>}, +h2: {Lg.Reg(s, Mc.R.t2()) == Some{a2} : Maybe<&2, U32>}, +h3: {Lg.Reg(s, Mc.R.t3()) == Some{Bool.pick(U32, fl, 1, 4)} : Maybe<&2, U32>},
  +rs: List<&2, Nat>, +vs: List<&2, U32>, +ea: {s == ppn.app(u, rs, vs) : Cr.Cir.State}, +hw: {ppn.okw(rs) == True{} : Bool},
  +hn: {Lg.St.nregs(s) == Mc.Mach.regs() : Nat},
  +ec: {Lg.St.cells(s) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ei: {ppn.Ifn(s) == ppn.Ifn(u) : List<&2, U32>},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +oz: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, a1, ta), +oy: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, a2, tb),
  k: ppn.K(x, u, Q, fl, ta, tb)) ->
  Lg.Tot.with(funcs, ppn.while(), s, b, Q, H):
  match gz:
    case 0n:
      (htm, _) = oz
      MvC.cl.none_ne_some(Bk.Term, Lg.Tot.with(funcs, ppn.while(), s, b, Q, H), ta, htm)
    case 1n+(+gf):
      +ic1 = RO.out.ok_is_cell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), 1n+gf, a1, ta, oz)
      +ic2 = RO.out.ok_is_cell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, a2, tb, oy)
      +he = PP.pp.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t1())), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t2())), Mc.M.c(Mc.T.con())), s, U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con()), MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.t1())), Mc.M.c(Mc.T.con()), s, Hp.Tg(Lg.St.cells(u), a1), Mc.T.con(), ppn.ev_tg(Mc.M.g(Mc.R.t1()), s, u, a1, h1, ppn.ic(s, u, a1, ei, ic1), ec), {==}), MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.t2())), Mc.M.c(Mc.T.con()), s, Hp.Tg(Lg.St.cells(u), a2), Mc.T.con(), ppn.ev_tg(Mc.M.g(Mc.R.t2()), s, u, a2, h2, ppn.ic(s, u, a2, ei, ic2), ec), {==}))
      ppn.step(funcs, s, b, Q, H, fl, h3,
        ppn.cc_go(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), a1), Mc.T.con()), U32.is_eq(Hp.Tg(Lg.St.cells(u), a2), Mc.T.con())), funcs, x, u, s, a1, a2, ta, tb, gf, gy, fl, b, Q, H, h1, h2, h3, rs, vs, ea, hw, hn, ec, ei, hi, ic1, ic2, oz, oy, he, {==}, k,
          +s5 => +n1 => +n2 => +t1 => +t2 => +gy2 => +fl2 => +h1x => +h2x => +h3x => +rsx => +vsx => +eax => +hwx => +hnx => +ecx => +eix =>
            +ozx => +oyx => kx =>
            ppn.lp(gf, funcs, x, u, s5, n1, n2, t1, t2, gy2, fl2, b, Q, H, h1x, h2x, h3x, rsx, vsx, eax, hwx, hnx, ecx, eix, hi, ozx, oyx, kx)))

# the name_is_eq loop of M.prim2 (for prim2.bend)
def ppn.loop(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +cz: U32, +cy: U32, +tz: Bk.Term, +ty: Bk.Term, +gz: Nat, +gy: Nat, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +h1: {Lg.Reg(u, Mc.R.t1()) == Some{cz} : Maybe<&2, U32>}, +h2: {Lg.Reg(u, Mc.R.t2()) == Some{cy} : Maybe<&2, U32>}, +h3: {Lg.Reg(u, Mc.R.t3()) == Some{1} : Maybe<&2, U32>},
  +hn: {Lg.St.nregs(u) == Mc.Mach.regs() : Nat},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +oz: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, tz),
  +oy: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gy, cy, ty),
  k: ppn.K(x, u, Q, True{}, tz, ty)) ->
  Lg.Tot.with(funcs, ppn.while(), u, b, Q, H):
  ppn.lp(gz, funcs, x, u, u, cz, cy, tz, ty, gy, True{}, b, Q, H, h1, h2, h3, [], [], {==}, {==}, hn, {==}, {==}, hi, oz, oy, k)
