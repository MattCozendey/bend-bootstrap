# compiler: M.prim2's fast path (pp.prim2), proven as pp2.prim2_impl
# ================================================================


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
import ../routines/input.bend as RIn
import ./ret.bend as Ret
import ./call.bend as MvC
import ../prims/impl.bend as PrP
import ../../Codegen/sem_inline_prims.bend as IPr
import ../routines/out.bend as RO
import ./prim_paths.bend as PP

def pp2.file() -> Unit:
  Unit{}

# M.prim2's parts (as impl.bend writes them)
# -----------------------------------------

def pp2.mku(+e: Cr.Cir.Expr) -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.u32()), e, Mc.M.c(0)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))])

def pp2.setb(+e: Cr.Cir.Expr) -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.pick(e, Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))), Mc.M.set(Mc.R.wok(), Mc.M.c(1))])

def pp2.uu_cases() -> List<&2, Cr.Cir.Stmt>:
  [
    pp2.mku(Mc.M.add(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
    pp2.mku(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
    pp2.mku(Mc.M.and(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
    pp2.mku(Mc.M.or(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
    pp2.mku(Mc.M.max(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
    Mc.M.nop(), Mc.M.nop(),
    Mc.M.do([
      Mc.M.set(Mc.R.n(), Mc.M.pick(Mc.M.lt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.c(Mc.I.lt()),
        Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.c(Mc.I.eq()), Mc.M.c(Mc.I.gt())))),
      Mc.M.set(Mc.R.wok(), Mc.M.c(1))]),
    pp2.setb(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
    pp2.setb(Mc.M.ne(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
    pp2.setb(Mc.M.lt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
    pp2.setb(Mc.M.le(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
    pp2.setb(Mc.M.gt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
    pp2.setb(Mc.M.ge(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())))]

def pp2.uu_sw() -> Cr.Cir.Stmt:
  Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.p()), Mc.M.c(12)), pp2.uu_cases(), Mc.M.nop())

def pp2.uu() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.t1(), Mc.M.f(2n, Mc.M.g(Mc.R.z()))),
    Mc.M.set(Mc.R.t2(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))),
    pp2.uu_sw()])

def pp2.shn(+e: Cr.Cir.Expr) -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.u32()), Mc.M.pick(Mc.M.ge(Mc.M.g(Mc.R.t2()), Mc.M.c(32)), Mc.M.c(0), e), Mc.M.c(0)),
    Mc.M.set(Mc.R.wok(), Mc.M.c(1))])

def pp2.un_in() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_shrn())), pp2.shn(Mc.M.shr(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
    Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_shln())), pp2.shn(Mc.M.shl(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())))))

def pp2.un() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.t1(), Mc.M.f(2n, Mc.M.g(Mc.R.z()))),
    Mc.M.set(Mc.R.t2(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))),
    pp2.un_in()])

def pp2.wtn_c() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.word_to_nat())),
    Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.z())), Mc.M.c(Mc.T.nat())),
      Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.z()))))))

def pp2.wtn() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
    PP.pp.natz(Mc.R.t1()),
    Mc.M.set(Mc.R.wok(), Mc.M.c(1))])

def pp2.nm_while() -> Cr.Cir.Stmt:
  Mc.M.while(Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.t3()), Mc.M.c(1)), Mc.M.eq(Mc.M.g(Mc.R.t3()), Mc.M.c(4))),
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
      Mc.M.set(Mc.R.t3(), Mc.M.c(0))))))

def pp2.nm_end() -> Cr.Cir.Stmt:
  Mc.M.when(Mc.M.ge(Mc.M.g(Mc.R.t3()), Mc.M.c(2)), pp2.setb(Mc.M.eq(Mc.M.g(Mc.R.t3()), Mc.M.c(3))))

def pp2.nm() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.t1(), Mc.M.g(Mc.R.z())),
    Mc.M.set(Mc.R.t2(), Mc.M.g(Mc.R.y())),
    Mc.M.set(Mc.R.t3(), Mc.M.c(1)),
    pp2.nm_while(),
    pp2.nm_end()])

def pp2.by_c() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_is_eq())),
    Mc.M.and(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.z())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.z())), Mc.M.c(8))),
      Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8)))))

def pp2.by() -> Cr.Cir.Stmt:
  pp2.setb(Mc.M.eq(Mc.M.f(3n, Mc.M.g(Mc.R.z())), Mc.M.f(3n, Mc.M.g(Mc.R.y()))))

def pp2.natz_w(+r: Nat) -> Cr.Cir.Stmt:
  Mc.M.do([PP.pp.natz(r), Mc.M.set(Mc.R.wok(), Mc.M.c(1))])

def pp2.nn_cases() -> List<&2, Cr.Cir.Stmt>:
  [
    Mc.M.do([
      Mc.M.set(Mc.R.t3(), Mc.M.add(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
      Mc.M.when(Mc.M.ge(Mc.M.g(Mc.R.t3()), Mc.M.g(Mc.R.t1())), pp2.natz_w(Mc.R.t3()))]),
    Mc.M.do([
      Mc.M.if(Mc.M.le(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.set(Mc.R.n(), Mc.M.c(Mc.I.zero())),
        Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.nat()), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.c(0))),
      Mc.M.set(Mc.R.wok(), Mc.M.c(1))]),
    pp2.setb(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
    pp2.setb(Mc.M.lt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
    pp2.setb(Mc.M.ge(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
    Mc.M.do([
      Mc.M.set(Mc.R.t3(), Mc.M.max(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
      PP.pp.natz(Mc.R.t3()),
      Mc.M.set(Mc.R.wok(), Mc.M.c(1))])]

def pp2.nn_sw() -> Cr.Cir.Stmt:
  Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.p()), Mc.M.c(27)), pp2.nn_cases(), Mc.M.nop())

def pp2.nn() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.t1(), Mc.M.f(2n, Mc.M.g(Mc.R.z()))),
    Mc.M.set(Mc.R.t2(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))),
    pp2.nn_sw()])

def pp2.bl_in() -> Cr.Cir.Stmt:
  Mc.M.when(Mc.M.and(Mc.M.lt(Mc.M.g(Mc.R.t1()), Mc.M.c(2)), Mc.M.lt(Mc.M.g(Mc.R.t2()), Mc.M.c(2))), Mc.M.do([
    Mc.M.set(Mc.R.t3(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.bool_and())), Mc.M.and(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.or(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())))),
    Mc.M.set(Mc.R.n(), Mc.M.pick(Mc.M.g(Mc.R.t3()), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
    Mc.M.set(Mc.R.wok(), Mc.M.c(1))]))

def pp2.bl() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.read_bool(Mc.R.z(), Mc.R.t1()),
    Mc.M.read_bool(Mc.R.y(), Mc.R.t2()),
    pp2.bl_in()])

def pp2.tt(+A: U32, +B: U32) -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.z())), Mc.M.c(A)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(B)))

def pp2.c6() -> Cr.Cir.Expr:
  Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.bool_and())), Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.bool_or())))

def pp2.r6() -> Cr.Cir.Stmt:
  Mc.M.when(pp2.c6(), pp2.bl())

def pp2.r5() -> Cr.Cir.Stmt:
  Mc.M.if(pp2.tt(Mc.T.nat(), Mc.T.nat()), pp2.nn(), pp2.r6())

def pp2.r4() -> Cr.Cir.Stmt:
  Mc.M.if(pp2.by_c(), pp2.by(), pp2.r5())

def pp2.c3() -> Cr.Cir.Expr:
  Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.name_is_eq()))

def pp2.r3() -> Cr.Cir.Stmt:
  Mc.M.if(pp2.c3(), pp2.nm(), pp2.r4())

def pp2.r2() -> Cr.Cir.Stmt:
  Mc.M.if(pp2.wtn_c(), pp2.wtn(), pp2.r3())

def pp2.r1() -> Cr.Cir.Stmt:
  Mc.M.if(pp2.tt(Mc.T.u32(), Mc.T.nat()), pp2.un(), pp2.r2())

def pp2.big() -> Cr.Cir.Stmt:
  Mc.M.if(pp2.tt(Mc.T.u32(), Mc.T.u32()), pp2.uu(), pp2.r1())

def pp2.P0() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.c(255))

def pp2.eq() -> {Mc.M.prim2() == Mc.M.do([Mc.M.set(Mc.R.p(), pp2.P0()), Mc.M.set(Mc.R.z(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), pp2.big(), PP.pp.tail_stmt()]) : Cr.Cir.Stmt}:
  {==}

