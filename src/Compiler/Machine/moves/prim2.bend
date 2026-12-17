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

# Generic facts
# -------------

# z's OkCell survives a register set
def pp2.oks(+x: Hp.Cx, +u: Cr.Cir.State, +r: Nat, +v: U32, +gz: Nat, +cz: U32, +zt: Bk.Term,
  +ho: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, zt)) ->
  RO.Out.OkCell(x, Lg.St.cells(Lg.St.set(u, r, v)), Lg.St.next(Lg.St.set(u, r, v)), Lg.St.first(Lg.St.set(u, r, v)), Lg.St.image(Lg.St.set(u, r, v)), gz, cz, zt):
  +s = Lg.St.set(u, r, v)
  +h1 = RO.out.tr(Cr.Cir.Cells, m => RO.Out.OkCell(x, m, Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, zt),
    Lg.St.cells(u), Lg.St.cells(s), Equal.sym(Cr.Cir.Cells, Lg.St.cells(s), Lg.St.cells(u), PP.pp.cells_set(u, r, v)), ho)
  +h2 = RO.out.tr(U32, n => RO.Out.OkCell(x, Lg.St.cells(s), n, Lg.St.first(u), Lg.St.image(u), gz, cz, zt),
    Lg.St.next(u), Lg.St.next(s), Equal.sym(U32, Lg.St.next(s), Lg.St.next(u), Lg.next.set(u, r, v)), h1)
  +h3 = RO.out.tr(U32, n => RO.Out.OkCell(x, Lg.St.cells(s), Lg.St.next(s), n, Lg.St.image(u), gz, cz, zt),
    Lg.St.first(u), Lg.St.first(s), Equal.sym(U32, Lg.St.first(s), Lg.St.first(u), MvC.cl.st_first_set(u, r, v)), h2)
  RO.out.tr(U32, n => RO.Out.OkCell(x, Lg.St.cells(s), Lg.St.next(s), Lg.St.first(s), n, gz, cz, zt),
    Lg.St.image(u), Lg.St.image(s), Equal.sym(U32, Lg.St.image(s), Lg.St.image(u), MvC.cl.st_image_set(u, r, v)), h3)

# an OkCell's cell is a cell of the state
def pp2.okc_cell(+x: Hp.Cx, +u: Cr.Cir.State, +gz: Nat, +cz: U32, +zt: Bk.Term,
  +ho: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, zt)) ->
  {Lg.St.is_cell(u, cz) == True{} : Bool}:
  RO.out.ok_is_cell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, zt, ho)

def pp2.app_elim(t: Bk.Term, +h: {Hp.V.tag(t) == 8 : U32}, -G: Type,
  cont: @+q1: Bk.Quan -> @+f: Bk.Term -> @+z: Bk.Term -> @+e: {t == Bk.Term.App{q1, f, z} : Bk.Term} -> G) -> G:
  match t:
    case Bk.Term.Var{_}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 0, 8, h))
    case Bk.Term.Ref{_}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 1, 8, h))
    case Bk.Term.Ann{_, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 2, 8, h))
    case Bk.Term.Let{_, _, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 3, 8, h))
    case Bk.Term.Typ{_}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 4, 8, h))
    case Bk.Term.Min{_, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 5, 8, h))
    case Bk.Term.All{_, _, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 6, 8, h))
    case Bk.Term.Lam{_, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 7, 8, h))
    case Bk.Term.App{+q1, +f, +z}: cont(q1, f, z, {==})
    case Bk.Term.Sig{_, _, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 9, 8, h))
    case Bk.Term.Tup{_, _, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 10, 8, h))
    case Bk.Term.Prj{_}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 11, 8, h))
    case Bk.Term.Enu{_}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 12, 8, h))
    case Bk.Term.Lab{_}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 13, 8, h))
    case Bk.Term.Mat{_, _, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 14, 8, h))
    case Bk.Term.Efq{}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 15, 8, h))
    case Bk.Term.Eql{_, _, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 16, 8, h))
    case Bk.Term.Rfl{}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 17, 8, h))
    case Bk.Term.Rwt{_, _, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 8), 18, 8, h))

# an App cell's OkCell gives its kids' OkCells, one level down (out.ok_tup_kids, for tag 8)
def pp2.ok_app_kids(+x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +fi: U32, +im: U32, g: Nat, +c: U32, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +ho: RO.Out.OkCell(x, m, nx, fi, im, g, c, Bk.Term.App{q, a, b}),
  +etg: {Hp.Tg(m, c) == 8 : U32},
  -G: Type,
  cont: @+f: Nat -> @+eg: {g == 1n+f : Nat} ->
        @+hoa: RO.Out.OkCell(x, m, nx, fi, im, f, Hp.Fd(2n, m, c), a) ->
        @+hob: RO.Out.OkCell(x, m, nx, fi, im, f, Hp.Fd(3n, m, c), b) -> G) -> G:
  match g:
    case 0n:
      (htm, _) = ho
      Empty.absurd(G, (%htm : K.maybe.T(Bk.Term, _); Unit{}))
    case 1n+(+f):
      (htm, hac) = ho
      +hchk = Hp.view.chk(1n+f, x, m, c, 0n, Bk.Term.App{q, a, b}, htm)
      +hnb = K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
        RO.out.and8_1(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(Bk.Term.App{q, a, b})),
          Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.App{q, a, b}, False{}),
          Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()),
          Hp.V.q.ok(Hp.Qn(m, c), Bk.Term.App{q, a, b}),
          Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), 0n, Bk.Term.App{q, a, b}),
          Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hchk))
      +emask = RO.out.tr(Bool, fl => {Bool.pick(U32, fl, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
          Hs.Tbl.mask(Hp.Tg(m, c))) == 3 : U32},
        False{}, Hp.Fl(m, c, Mc.F.build()), Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hnb),
        RO.out.tr(U32, tg => {Hs.Tbl.mask(tg) == 3 : U32}, 8, Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), 8, etg), {==}))
      +mk = Hp.V.mask(m, c)
      +hac_rest = K.bool.and_r(Cr.Cir.is_cell(c, im, fi, nx),
        RO.Out.AllCell(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), im, fi, nx), hac)
      +hac_app = RO.out.tr(U32, mk2 => {RO.Out.AllCell(Hp.V.app(U32.and(mk2, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk2, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), im, fi, nx) == True{} : Bool},
        Hp.V.mask(m, c), 3, emask, hac_rest)
      +hac2 = RO.out.all_cell_app_l(Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), im, fi, nx, hac_app)
      +hac3 = RO.out.all_cell_app_l(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [], im, fi, nx,
        RO.out.all_cell_app_r(Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), im, fi, nx, hac_app))
      +hk2 = RO.out.tr(U32, tg => {U32.is_zero(U32.and(Hs.Tbl.mask(tg), Hp.V.bit(2n))) == False{} : Bool}, 8, Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), 8, etg), {==})
      +hd2 = RO.out.tr(U32, tg => {Bool.not(U32.is_eq(tg, Mc.T.con())) && Bool.not(Nat.is_eq(2n, 3n) && Hp.V.has_aux(tg)) == True{} : Bool}, 8, Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), 8, etg), {==})
      +tm2 = RO.out.tr(U32, tg => {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(0n, Hs.Tbl.bind(tg, 2n))) == Some{a} : Maybe<&2, Bk.Term>},
        Hp.Tg(m, c), 8, etg, Hp.view.kid(f, x, m, c, 0n, 2n, Bk.Term.App{q, a, b}, htm, hk2, hd2))
      +hk3 = RO.out.tr(U32, tg => {U32.is_zero(U32.and(Hs.Tbl.mask(tg), Hp.V.bit(3n))) == False{} : Bool}, 8, Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), 8, etg), {==})
      +hd3 = RO.out.tr(U32, tg => {Bool.not(U32.is_eq(tg, Mc.T.con())) && Bool.not(Nat.is_eq(3n, 3n) && Hp.V.has_aux(tg)) == True{} : Bool}, 8, Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), 8, etg), {==})
      +tm3 = RO.out.tr(U32, tg => {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(0n, Hs.Tbl.bind(tg, 3n))) == Some{b} : Maybe<&2, Bk.Term>},
        Hp.Tg(m, c), 8, etg, Hp.view.kid(f, x, m, c, 0n, 3n, Bk.Term.App{q, a, b}, htm, hk3, hd3))
      cont(f, {==}, (tm2, hac2), (tm3, hac3))

# Steps of the prim's law, read at App{q, g, a}
def pp2.st2(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +q1: Bk.Quan, +k: List<&2, Word(8n)>, +zt: Bk.Term,
  +Z1: Bk.Term, +A1: Bk.Term, +r: Bk.Term,
  +eg: {g == Bk.Term.App{q1, Bk.Term.Ref{k}, zt} : Bk.Term}, +ez: {zt == Z1 : Bk.Term}, +ea: {a == A1 : Bk.Term},
  h: Pr.Steps(ds, Bk.Term.App{q, Bk.Term.App{q1, Bk.Term.Ref{k}, Z1}, A1}, r)) -> Pr.Steps(ds, Bk.Term.App{q, g, a}, r):
  %Equal.sym(Bk.Term, g, Bk.Term.App{q1, Bk.Term.Ref{k}, zt}, eg) : Pr.Steps(ds, Bk.Term.App{q, _, a}, r)
  %Equal.sym(Bk.Term, zt, Z1, ez) : Pr.Steps(ds, Bk.Term.App{q, Bk.Term.App{q1, Bk.Term.Ref{k}, _}, a}, r)
  %Equal.sym(Bk.Term, a, A1, ea) : Pr.Steps(ds, Bk.Term.App{q, Bk.Term.App{q1, Bk.Term.Ref{k}, Z1}, _}, r)
  h

# the prim id p as a literal C, and its PrimOk
def pp2.okc(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +pv: U32, +C: U32,
  +en: {U32.to_nat(pv) == U32.to_nat(C) : Nat},
  +href: {Bool.or(U32.is_zero(pv), U32.is_eq(pv, Mc.Img.trie.find(Mc.Img.prims(ds, Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{})), k))) == True{} : Bool},
  +hz: {U32.is_zero(C) == False{} : Bool}) -> Pr.PrimOk(ds, k, C):
  +refs = Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{})
  +fnd = Mc.Img.trie.find(Mc.Img.prims(ds, refs), k)
  +e = IPr.ip.u32_to_nat_inj(pv, C, en)
  +href2 = RO.out.tr(U32, v => {Bool.or(U32.is_zero(v), U32.is_eq(v, fnd)) == True{} : Bool}, pv, C, e, href)
  +heq = MvC.cl.or_elim_f(U32.is_zero(C), U32.is_eq(C, fnd), hz, href2)
  Pr.prims.body_ok(ds, refs, k, C, Equal.sym(U32, C, fnd, MvC.cl.u32_eq_ok(C, fnd, heq)), hz)

# The chain of ifs
# ----------------

def pp2.ev_tt(+u: Cr.Cir.State, +cz: U32, +cy: U32, +A: U32, +B: U32,
  +hrz: {Lg.Reg(u, Mc.R.z()) == Some{cz} : Maybe<&2, U32>}, +hcz: {Lg.St.is_cell(u, cz) == True{} : Bool},
  +hry: {Lg.Reg(u, Mc.R.y()) == Some{cy} : Maybe<&2, U32>}, +hcy: {Lg.St.is_cell(u, cy) == True{} : Bool}) ->
  {Cr.Cir.eval(pp2.tt(A, B), u) == Some{Bool.to_u32(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), A), U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), B)))} : Maybe<&2, U32>}:
  PP.pp.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.z())), Mc.M.c(A)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(B)), u,
    U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), A), U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), B),
    MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.z())), Mc.M.c(A), u, Hp.Tg(Lg.St.cells(u), cz), A, PP.pp.ev_tag(Mc.M.g(Mc.R.z()), u, cz, hrz, hcz), {==}),
    MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(B), u, Hp.Tg(Lg.St.cells(u), cy), B, PP.pp.ev_tag(Mc.M.g(Mc.R.y()), u, cy, hry, hcy), {==}))

def pp2.ev_eqp(+u: Cr.Cir.State, +C: U32, +W: U32, +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(W)), u) == Some{Bool.to_u32(U32.is_eq(C, W))} : Maybe<&2, U32>}:
  MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(W), u, C, W, hrp, {==})

def pp2.ev_wtn(+u: Cr.Cir.State, +C: U32, +cz: U32, +cy: U32, +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +hrz: {Lg.Reg(u, Mc.R.z()) == Some{cz} : Maybe<&2, U32>}, +hcz: {Lg.St.is_cell(u, cz) == True{} : Bool},
  +hry: {Lg.Reg(u, Mc.R.y()) == Some{cy} : Maybe<&2, U32>}, +hcy: {Lg.St.is_cell(u, cy) == True{} : Bool}) ->
  {Cr.Cir.eval(pp2.wtn_c(), u) == Some{Bool.to_u32(Bool.and(U32.is_eq(C, Mc.P.word_to_nat()), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.nat()), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), cy), Hp.Fd(2n, Lg.St.cells(u), cz))))))} : Maybe<&2, U32>}:
  +m = Lg.St.cells(u)
  PP.pp.ev_and(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.word_to_nat())),
    Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.z())), Mc.M.c(Mc.T.nat())),
      Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.z()))))), u,
    U32.is_eq(C, Mc.P.word_to_nat()),
    Bool.and(U32.is_eq(Hp.Tg(m, cz), Mc.T.nat()), Bool.and(U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), Hp.Fd(2n, m, cz)))),
    pp2.ev_eqp(u, C, Mc.P.word_to_nat(), hrp),
    PP.pp.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.z())), Mc.M.c(Mc.T.nat())),
      Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.z())))), u,
      U32.is_eq(Hp.Tg(m, cz), Mc.T.nat()), Bool.and(U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), Hp.Fd(2n, m, cz))),
      MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.z())), Mc.M.c(Mc.T.nat()), u, Hp.Tg(m, cz), Mc.T.nat(), PP.pp.ev_tag(Mc.M.g(Mc.R.z()), u, cz, hrz, hcz), {==}),
      PP.pp.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.z()))), u,
        U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), Hp.Fd(2n, m, cz)),
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word()), u, Hp.Tg(m, cy), Mc.T.word(), PP.pp.ev_tag(Mc.M.g(Mc.R.y()), u, cy, hry, hcy), {==}),
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.z())), u, Hp.Fd(2n, m, cy), Hp.Fd(2n, m, cz),
          MvC.cl.eval_field(2n, Mc.M.g(Mc.R.y()), u, cy, hry, hcy), MvC.cl.eval_field(2n, Mc.M.g(Mc.R.z()), u, cz, hrz, hcz)))))

def pp2.ev_w8(+u: Cr.Cir.State, +r: Nat, +c: U32, +hr: {Lg.Reg(u, r) == Some{c} : Maybe<&2, U32>}, +hc: {Lg.St.is_cell(u, c) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(8))), u) ==
    Some{Bool.to_u32(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), c), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), c), 8)))} : Maybe<&2, U32>}:
  PP.pp.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(8)), u,
    U32.is_eq(Hp.Tg(Lg.St.cells(u), c), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), c), 8),
    MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.word()), u, Hp.Tg(Lg.St.cells(u), c), Mc.T.word(), PP.pp.ev_tag(Mc.M.g(r), u, c, hr, hc), {==}),
    MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(8), u, Hp.Fd(2n, Lg.St.cells(u), c), 8, MvC.cl.eval_field(2n, Mc.M.g(r), u, c, hr, hc), {==}))

def pp2.ev_by(+u: Cr.Cir.State, +C: U32, +cz: U32, +cy: U32, +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +hrz: {Lg.Reg(u, Mc.R.z()) == Some{cz} : Maybe<&2, U32>}, +hcz: {Lg.St.is_cell(u, cz) == True{} : Bool},
  +hry: {Lg.Reg(u, Mc.R.y()) == Some{cy} : Maybe<&2, U32>}, +hcy: {Lg.St.is_cell(u, cy) == True{} : Bool}) ->
  {Cr.Cir.eval(pp2.by_c(), u) == Some{Bool.to_u32(Bool.and(U32.is_eq(C, Mc.P.byte_is_eq()), Bool.and(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), cz), 8)), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), cy), 8)))))} : Maybe<&2, U32>}:
  +m = Lg.St.cells(u)
  PP.pp.ev_and(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_is_eq())),
    Mc.M.and(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.z())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.z())), Mc.M.c(8))),
      Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8)))), u,
    U32.is_eq(C, Mc.P.byte_is_eq()),
    Bool.and(Bool.and(U32.is_eq(Hp.Tg(m, cz), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cz), 8)), Bool.and(U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), 8))),
    pp2.ev_eqp(u, C, Mc.P.byte_is_eq(), hrp),
    PP.pp.ev_and(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.z())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.z())), Mc.M.c(8))),
      Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8))), u,
      Bool.and(U32.is_eq(Hp.Tg(m, cz), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cz), 8)), Bool.and(U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), 8)),
      pp2.ev_w8(u, Mc.R.z(), cz, hrz, hcz), pp2.ev_w8(u, Mc.R.y(), cy, hry, hcy)))

def pp2.chain(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +C: U32, +cz: U32, f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +hrz: {Lg.Reg(u, Mc.R.z()) == Some{cz} : Maybe<&2, U32>}, +hcz: {Lg.St.is_cell(u, cz) == True{} : Bool},
  kuu: @+h: {Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.u32()), U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.u32())) == True{} : Bool} -> PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u) -> Lg.Tot.with(funcs, pp2.uu(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
  kun: @+h: {Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.u32()), U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.nat())) == True{} : Bool} -> PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u) -> Lg.Tot.with(funcs, pp2.un(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
  kwtn: @+h: {Bool.and(U32.is_eq(C, Mc.P.word_to_nat()), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.nat()), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), cy), Hp.Fd(2n, Lg.St.cells(u), cz))))) == True{} : Bool} -> PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u) -> Lg.Tot.with(funcs, pp2.wtn(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
  knm: @+h: {U32.is_eq(C, Mc.P.name_is_eq()) == True{} : Bool} -> PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u) -> Lg.Tot.with(funcs, pp2.nm(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
  kby: @+h: {Bool.and(U32.is_eq(C, Mc.P.byte_is_eq()), Bool.and(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), cz), 8)), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), cy), 8)))) == True{} : Bool} -> PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u) -> Lg.Tot.with(funcs, pp2.by(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
  knn: @+h: {Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.nat()), U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.nat())) == True{} : Bool} -> PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u) -> Lg.Tot.with(funcs, pp2.nn(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
  kbl: @+h: {Bool.or(U32.is_eq(C, Mc.P.bool_and()), U32.is_eq(C, Mc.P.bool_or())) == True{} : Bool} -> PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u) -> Lg.Tot.with(funcs, pp2.bl(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No)) ->
  Lg.Tot.with(funcs, pp2.big(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  PP.pp.yf(x, st, q, g, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, pp2.big(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
    +hry => +hcy => +eat => +hin => f1 =>
      PP.pp.if_bf(funcs, pp2.tt(Mc.T.u32(), Mc.T.u32()), pp2.uu(), pp2.r1(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.u32()), U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.u32())),
        pp2.ev_tt(u, cz, cy, Mc.T.u32(), Mc.T.u32(), hrz, hcz, hry, hcy), PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u), kuu,
        +_ => f2 => PP.pp.if_bf(funcs, pp2.tt(Mc.T.u32(), Mc.T.nat()), pp2.un(), pp2.r2(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.u32()), U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.nat())),
          pp2.ev_tt(u, cz, cy, Mc.T.u32(), Mc.T.nat(), hrz, hcz, hry, hcy), PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u), kun,
          +_ => f3 => PP.pp.if_bf(funcs, pp2.wtn_c(), pp2.wtn(), pp2.r3(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, Bool.and(U32.is_eq(C, Mc.P.word_to_nat()), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.nat()), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), cy), Hp.Fd(2n, Lg.St.cells(u), cz))))),
            pp2.ev_wtn(u, C, cz, cy, hrp, hrz, hcz, hry, hcy), PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u), kwtn,
            +_ => f4 => PP.pp.if_bf(funcs, pp2.c3(), pp2.nm(), pp2.r4(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, U32.is_eq(C, Mc.P.name_is_eq()),
              pp2.ev_eqp(u, C, Mc.P.name_is_eq(), hrp), PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u), knm,
              +_ => f5 => PP.pp.if_bf(funcs, pp2.by_c(), pp2.by(), pp2.r5(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, Bool.and(U32.is_eq(C, Mc.P.byte_is_eq()), Bool.and(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), cz), 8)), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), cy), 8)))),
                pp2.ev_by(u, C, cz, cy, hrp, hrz, hcz, hry, hcy), PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u), kby,
                +_ => f6 => PP.pp.if_bf(funcs, pp2.tt(Mc.T.nat(), Mc.T.nat()), pp2.nn(), pp2.r6(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.nat()), U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.nat())),
                  pp2.ev_tt(u, cz, cy, Mc.T.nat(), Mc.T.nat(), hrz, hcz, hry, hcy), PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u), knn,
                  +_ => f7 => PP.pp.if_bf(funcs, pp2.c6(), pp2.bl(), Cr.Cir.Stmt.nop{}, u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, Bool.or(U32.is_eq(C, Mc.P.bool_and()), U32.is_eq(C, Mc.P.bool_or())),
                    PP.pp.ev_or(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.bool_and())), Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.bool_or())), u,
                      U32.is_eq(C, Mc.P.bool_and()), U32.is_eq(C, Mc.P.bool_or()),
                      pp2.ev_eqp(u, C, Mc.P.bool_and(), hrp), pp2.ev_eqp(u, C, Mc.P.bool_or(), hrp)),
                    PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u), kbl,
                    +_ => f8 => PP.pp.nop_fm(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u, f8), f7), f6), f5), f4), f3), f2), f1))

# Generic steps
# -------------

# set t1 = field 2 of z, t2 = field 2 of y, then rest
def pp2.pre(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +rest: Cr.Cir.Stmt, +u: Cr.Cir.State, +C: U32, +cz: U32, f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +hrz: {Lg.Reg(u, Mc.R.z()) == Some{cz} : Maybe<&2, U32>}, +hcz: {Lg.St.is_cell(u, cz) == True{} : Bool},
  arm: @+u2: Cr.Cir.State -> PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u2) -> @+hrp2: {Lg.Reg(u2, Mc.R.p()) == Some{C} : Maybe<&2, U32>} ->
    @+hrt1: {Lg.Reg(u2, Mc.R.t1()) == Some{Hp.Fd(2n, Lg.St.cells(u), cz)} : Maybe<&2, U32>} ->
    @+hrt2: {Lg.Reg(u2, Mc.R.t2()) == Some{Hp.Fd(2n, Lg.St.cells(u), cy)} : Maybe<&2, U32>} ->
    @+hc2: {Lg.St.cells(u2) == Lg.St.cells(u) : Cr.Cir.Cells} ->
    Lg.Tot.with(funcs, Mc.M.do([rest]), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No)) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.t1(), Mc.M.f(2n, Mc.M.g(Mc.R.z()))), Mc.M.set(Mc.R.t2(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), rest]), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +m = Lg.St.cells(u)
  +w1 = Hp.Fd(2n, m, cz)
  +w2 = Hp.Fd(2n, m, cy)
  PP.pp.yf(x, st, q, g, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.t1(), Mc.M.f(2n, Mc.M.g(Mc.R.z()))), Mc.M.set(Mc.R.t2(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), rest]), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
    +hry => +hcy => +eat => +hin => f1 =>
      PP.pp.set_fail(funcs, x, st, q, g, a, fs, Lr, cx, cy, Mc.R.t1(), Mc.M.f(2n, Mc.M.g(Mc.R.z())), Mc.M.do([Mc.M.set(Mc.R.t2(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), rest]),
        u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, w1, MvC.cl.eval_field(2n, Mc.M.g(Mc.R.z()), u, cz, hrz, hcz), {==}, {==}, {==}, {==}, {==}, {==}, f1,
        +lt => f2 =>
          +u1 = Lg.St.set(u, Mc.R.t1(), w1)
          +hry1 = PP.pp.reg_keep(u, Mc.R.t1(), w1, Mc.R.y(), cy, lt, {==}, hry)
          +hcy1 = Equal.trans(Bool, Lg.St.is_cell(u1, cy), Lg.St.is_cell(u, cy), True{}, MvC.cl.st_is_cell_set(u, Mc.R.t1(), w1, cy), hcy)
          +he2 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.y())), u1), Some{Hp.Fd(2n, Lg.St.cells(u1), cy)}, Some{w2},
            MvC.cl.eval_field(2n, Mc.M.g(Mc.R.y()), u1, cy, hry1, hcy1),
            Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, mm => Some{Hp.Fd(2n, mm, cy)}, Lg.St.cells(u1), m, PP.pp.cells_set(u, Mc.R.t1(), w1)))
          PP.pp.set_fail(funcs, x, st, q, g, a, fs, Lr, cx, cy, Mc.R.t2(), Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.do([rest]),
            u1, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, w2, he2, {==}, {==}, {==}, {==}, {==}, {==}, f2,
            +lt2 => f3 =>
              +u2 = Lg.St.set(u1, Mc.R.t2(), w2)
              arm(u2, f3,
                PP.pp.reg_keep(u1, Mc.R.t2(), w2, Mc.R.p(), C, lt2, {==}, PP.pp.reg_keep(u, Mc.R.t1(), w1, Mc.R.p(), C, lt, {==}, hrp)),
                PP.pp.reg_keep(u1, Mc.R.t2(), w2, Mc.R.t1(), w1, lt2, {==}, MvC.cl.reg_set_eq(u, Mc.R.t1(), w1, lt)),
                MvC.cl.reg_set_eq(u1, Mc.R.t2(), w2, lt2),
                Equal.trans(Cr.Cir.Cells, Lg.St.cells(u2), Lg.St.cells(u1), m, PP.pp.cells_set(u1, Mc.R.t2(), w2), PP.pp.cells_set(u, Mc.R.t1(), w1))))))

def pp2.sw_def(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +cases: List<&2, Cr.Cir.Stmt>, +base: U32, +u: Cr.Cir.State, +C: U32, f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +htgt: {Cr.Cir.br_table.target(List.length(&2, Cr.Cir.Stmt, cases), U32.sub(C, base), 0n) == List.length(&2, Cr.Cir.Stmt, cases) : Nat}) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.p()), Mc.M.c(base)), cases, Mc.M.nop())]), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  PP.pp.seq_nop(funcs, Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.p()), Mc.M.c(base)), cases, Mc.M.nop()), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
    MvC.cl.tot_switch_default(funcs, False{}, Mc.M.sub(Mc.M.g(Mc.R.p()), Mc.M.c(base)), cases, Mc.M.nop(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
      U32.sub(C, base), MvC.cl.eval_op(Cr.Cir.Op.sub{}, Mc.M.g(Mc.R.p()), Mc.M.c(base), u, C, base, hrp, {==}), htgt,
      PP.pp.nop_fm(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u, f)))

def pp2.sw_arm(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +cases: List<&2, Cr.Cir.Stmt>, +base: U32, +u: Cr.Cir.State, +C: U32, +d: Nat, +body: Cr.Cir.Stmt,
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +htgt: {Cr.Cir.br_table.target(List.length(&2, Cr.Cir.Stmt, cases), U32.sub(C, base), 0n) == d : Nat},
  +hg: {List.get(&2, Cr.Cir.Stmt, cases, d) == Some{body} : Maybe<&2, Cr.Cir.Stmt>},
  tb: Lg.Tot.with(funcs, body, u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No)) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.p()), Mc.M.c(base)), cases, Mc.M.nop())]), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  PP.pp.seq_nop(funcs, Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.p()), Mc.M.c(base)), cases, Mc.M.nop()), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
    MvC.cl.tot_switch_arm(funcs, False{}, Mc.M.sub(Mc.M.g(Mc.R.p()), Mc.M.c(base)), cases, Mc.M.nop(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
      U32.sub(C, base), d, body, MvC.cl.eval_op(Cr.Cir.Op.sub{}, Mc.M.g(Mc.R.p()), Mc.M.c(base), u, C, base, hrp, {==}), htgt, hg, tb))

# un's inner if when C is neither shift
def pp2.un_fail(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +C: U32, f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +h18: {U32.is_eq(C, Mc.P.u32_shrn()) == False{} : Bool},
  +h17: {U32.is_eq(C, Mc.P.u32_shln()) == False{} : Bool}) ->
  Lg.Tot.with(funcs, Mc.M.do([pp2.un_in()]), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  PP.pp.seq_nop(funcs, pp2.un_in(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
    PP.pp.if_b(funcs, Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_shrn())), pp2.shn(Mc.M.shr(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
      Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_shln())), pp2.shn(Mc.M.shl(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())))),
      u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, U32.is_eq(C, Mc.P.u32_shrn()), pp2.ev_eqp(u, C, Mc.P.u32_shrn(), hrp),
      +h => K.bool.tf2(Lg.Tot.with(funcs, pp2.shn(Mc.M.shr(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No), U32.is_eq(C, Mc.P.u32_shrn()), h, h18),
      +_ => PP.pp.when_no(funcs, Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_shln())), pp2.shn(Mc.M.shl(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
        u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, U32.is_eq(C, Mc.P.u32_shln()), pp2.ev_eqp(u, C, Mc.P.u32_shln(), hrp), h17, Inl{f})))

# whole branches that do nothing
def pp2.uu_f(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +C: U32, +cz: U32, f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +hrz: {Lg.Reg(u, Mc.R.z()) == Some{cz} : Maybe<&2, U32>}, +hcz: {Lg.St.is_cell(u, cz) == True{} : Bool},
  +htgt: {Cr.Cir.br_table.target(14n, U32.sub(C, 12), 0n) == 14n : Nat}) -> Lg.Tot.with(funcs, pp2.uu(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  pp2.pre(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.uu_sw(), u, C, cz, f, hrp, hrz, hcz,
    +u2 => f2 => +hrp2 => +_ => +_ => +_ => pp2.sw_def(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.uu_cases(), 12, u2, C, f2, hrp2, htgt))

def pp2.uu_nop(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +C: U32, +cz: U32, +d: Nat, f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +hrz: {Lg.Reg(u, Mc.R.z()) == Some{cz} : Maybe<&2, U32>}, +hcz: {Lg.St.is_cell(u, cz) == True{} : Bool},
  +htgt: {Cr.Cir.br_table.target(14n, U32.sub(C, 12), 0n) == d : Nat},
  +hg: {List.get(&2, Cr.Cir.Stmt, pp2.uu_cases(), d) == Some{Mc.M.nop()} : Maybe<&2, Cr.Cir.Stmt>}) -> Lg.Tot.with(funcs, pp2.uu(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  pp2.pre(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.uu_sw(), u, C, cz, f, hrp, hrz, hcz,
    +u2 => f2 => +hrp2 => +_ => +_ => +_ => pp2.sw_arm(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.uu_cases(), 12, u2, C, d, Mc.M.nop(), hrp2, htgt, hg, PP.pp.nop_fm(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u2, f2)))

def pp2.un_f(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +C: U32, +cz: U32, f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +hrz: {Lg.Reg(u, Mc.R.z()) == Some{cz} : Maybe<&2, U32>}, +hcz: {Lg.St.is_cell(u, cz) == True{} : Bool},
  +h18: {U32.is_eq(C, Mc.P.u32_shrn()) == False{} : Bool},
  +h17: {U32.is_eq(C, Mc.P.u32_shln()) == False{} : Bool}) -> Lg.Tot.with(funcs, pp2.un(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  pp2.pre(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.un_in(), u, C, cz, f, hrp, hrz, hcz,
    +u2 => f2 => +hrp2 => +_ => +_ => +_ => pp2.un_fail(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u2, C, f2, hrp2, h18, h17))

def pp2.nn_f(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +C: U32, +cz: U32, f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +hrz: {Lg.Reg(u, Mc.R.z()) == Some{cz} : Maybe<&2, U32>}, +hcz: {Lg.St.is_cell(u, cz) == True{} : Bool},
  +htgt: {Cr.Cir.br_table.target(6n, U32.sub(C, 27), 0n) == 6n : Nat}) -> Lg.Tot.with(funcs, pp2.nn(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  pp2.pre(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.nn_sw(), u, C, cz, f, hrp, hrz, hcz,
    +u2 => f2 => +hrp2 => +_ => +_ => +_ => pp2.sw_def(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.nn_cases(), 27, u2, C, f2, hrp2, htgt))

# The views of z and y on a tag-matched path
# -------------------------------------------

def pp2.uu_go(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +k: List<&2, Word(8n)>, +q1: Bk.Quan, +zt: Bk.Term, +gz: Nat, +cz: U32, +u: Cr.Cir.State, +iv: {R.MInv(x, st, s0) == True{} : Bool}, +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}, +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}, +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}, +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}, +hlq: {El.Quan.live(q) == True{} : Bool}, +hlq1: {El.Quan.live(q1) == True{} : Bool}, +eg: {g == Bk.Term.App{q1, Bk.Term.Ref{k}, zt} : Bk.Term}, +hrz: {Lg.Reg(u, Mc.R.z()) == Some{cz} : Maybe<&2, U32>}, +hoz: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, zt), f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u), +C: U32,
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +h: {Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.u32()), U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.u32())) == True{} : Bool},
  armk: @+u2: Cr.Cir.State -> PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u2) -> @+hrp2: {Lg.Reg(u2, Mc.R.p()) == Some{C} : Maybe<&2, U32>} ->
    @+hrt1: {Lg.Reg(u2, Mc.R.t1()) == Some{Hp.Fd(2n, Lg.St.cells(u), cz)} : Maybe<&2, U32>} ->
    @+hrt2: {Lg.Reg(u2, Mc.R.t2()) == Some{Hp.Fd(2n, Lg.St.cells(u), cy)} : Maybe<&2, U32>} ->
    @+ezt: {zt == Pr.T.u32(Hp.Fd(2n, Lg.St.cells(u), cz)) : Bk.Term} ->
    @+ea: {a == Pr.T.u32(Hp.Fd(2n, Lg.St.cells(u), cy)) : Bk.Term} ->
    Lg.Tot.with(funcs, Mc.M.do([pp2.uu_sw()]), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No)) -> Lg.Tot.with(funcs, pp2.uu(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +m = Lg.St.cells(u)
  +hcz = pp2.okc_cell(x, u, gz, cz, zt, hoz)
  +hzt = RO.out.ok_tm(x, m, Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, zt, hoz)
  +htz = K.bool.and_l(U32.is_eq(Hp.Tg(m, cz), Mc.T.u32()), U32.is_eq(Hp.Tg(m, cy), Mc.T.u32()), h)
  +hty = K.bool.and_r(U32.is_eq(Hp.Tg(m, cz), Mc.T.u32()), U32.is_eq(Hp.Tg(m, cy), Mc.T.u32()), h)
  PP.pp.yf(x, st, q, g, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, pp2.uu(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
    +hry => +hcy => +eat => +hin => f1 =>
      +ezt = Equal.trans(Bk.Term, zt, Hp.V.u32(Hp.Fd(2n, m, cz)), Pr.T.u32(Hp.Fd(2n, m, cz)),
        Hp.view.u32(gz, x, m, cz, 0n, zt, hzt, MvC.cl.u32_eq_ok(Hp.Tg(m, cz), Mc.T.u32(), htz)), IPr.ip.v_u32_eq(Hp.Fd(2n, m, cz)))
      +ea = Equal.trans(Bk.Term, a, Hp.V.u32(Hp.Fd(2n, m, cy)), Pr.T.u32(Hp.Fd(2n, m, cy)),
        Hp.view.u32(U32.to_nat(Lg.St.next(u)), x, m, cy, 0n, a, eat, MvC.cl.u32_eq_ok(Hp.Tg(m, cy), Mc.T.u32(), hty)), IPr.ip.v_u32_eq(Hp.Fd(2n, m, cy)))
      pp2.pre(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.uu_sw(), u, C, cz, f1, hrp, hrz, hcz,
        +u2 => f2 => +hrp2 => +hrt1 => +hrt2 => +_ => armk(u2, f2, hrp2, hrt1, hrt2, ezt, ea)))

def pp2.un_go(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +k: List<&2, Word(8n)>, +q1: Bk.Quan, +zt: Bk.Term, +gz: Nat, +cz: U32, +u: Cr.Cir.State, +iv: {R.MInv(x, st, s0) == True{} : Bool}, +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}, +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}, +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}, +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}, +hlq: {El.Quan.live(q) == True{} : Bool}, +hlq1: {El.Quan.live(q1) == True{} : Bool}, +eg: {g == Bk.Term.App{q1, Bk.Term.Ref{k}, zt} : Bk.Term}, +hrz: {Lg.Reg(u, Mc.R.z()) == Some{cz} : Maybe<&2, U32>}, +hoz: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, zt), f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u), +C: U32,
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +h: {Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.u32()), U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.nat())) == True{} : Bool},
  armk: @+u2: Cr.Cir.State -> PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u2) -> @+hrp2: {Lg.Reg(u2, Mc.R.p()) == Some{C} : Maybe<&2, U32>} ->
    @+hrt1: {Lg.Reg(u2, Mc.R.t1()) == Some{Hp.Fd(2n, Lg.St.cells(u), cz)} : Maybe<&2, U32>} ->
    @+hrt2: {Lg.Reg(u2, Mc.R.t2()) == Some{Hp.Fd(2n, Lg.St.cells(u), cy)} : Maybe<&2, U32>} ->
    @+ezt: {zt == Pr.T.u32(Hp.Fd(2n, Lg.St.cells(u), cz)) : Bk.Term} ->
    @+ea: {a == Pr.T.nat(U32.to_nat(Hp.Fd(2n, Lg.St.cells(u), cy))) : Bk.Term} ->
    Lg.Tot.with(funcs, Mc.M.do([pp2.un_in()]), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No)) -> Lg.Tot.with(funcs, pp2.un(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +m = Lg.St.cells(u)
  +hcz = pp2.okc_cell(x, u, gz, cz, zt, hoz)
  +hzt = RO.out.ok_tm(x, m, Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, zt, hoz)
  +htz = K.bool.and_l(U32.is_eq(Hp.Tg(m, cz), Mc.T.u32()), U32.is_eq(Hp.Tg(m, cy), Mc.T.nat()), h)
  +hty = K.bool.and_r(U32.is_eq(Hp.Tg(m, cz), Mc.T.u32()), U32.is_eq(Hp.Tg(m, cy), Mc.T.nat()), h)
  PP.pp.yf(x, st, q, g, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, pp2.un(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
    +hry => +hcy => +eat => +hin => f1 =>
      +ezt = Equal.trans(Bk.Term, zt, Hp.V.u32(Hp.Fd(2n, m, cz)), Pr.T.u32(Hp.Fd(2n, m, cz)),
        Hp.view.u32(gz, x, m, cz, 0n, zt, hzt, MvC.cl.u32_eq_ok(Hp.Tg(m, cz), Mc.T.u32(), htz)), IPr.ip.v_u32_eq(Hp.Fd(2n, m, cz)))
      +ea = Equal.trans(Bk.Term, a, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, cy))), Pr.T.nat(U32.to_nat(Hp.Fd(2n, m, cy))),
        Hp.view.nat(U32.to_nat(Lg.St.next(u)), x, m, cy, 0n, a, eat, MvC.cl.u32_eq_ok(Hp.Tg(m, cy), Mc.T.nat(), hty)), IPr.ip.v_nat_eq(U32.to_nat(Hp.Fd(2n, m, cy))))
      pp2.pre(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.un_in(), u, C, cz, f1, hrp, hrz, hcz,
        +u2 => f2 => +hrp2 => +hrt1 => +hrt2 => +_ => armk(u2, f2, hrp2, hrt1, hrt2, ezt, ea)))

def pp2.nn_go(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +k: List<&2, Word(8n)>, +q1: Bk.Quan, +zt: Bk.Term, +gz: Nat, +cz: U32, +u: Cr.Cir.State, +iv: {R.MInv(x, st, s0) == True{} : Bool}, +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}, +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}, +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}, +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}, +hlq: {El.Quan.live(q) == True{} : Bool}, +hlq1: {El.Quan.live(q1) == True{} : Bool}, +eg: {g == Bk.Term.App{q1, Bk.Term.Ref{k}, zt} : Bk.Term}, +hrz: {Lg.Reg(u, Mc.R.z()) == Some{cz} : Maybe<&2, U32>}, +hoz: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, zt), f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u), +C: U32,
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +h: {Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.nat()), U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.nat())) == True{} : Bool},
  armk: @+u2: Cr.Cir.State -> PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u2) -> @+hrp2: {Lg.Reg(u2, Mc.R.p()) == Some{C} : Maybe<&2, U32>} ->
    @+hrt1: {Lg.Reg(u2, Mc.R.t1()) == Some{Hp.Fd(2n, Lg.St.cells(u), cz)} : Maybe<&2, U32>} ->
    @+hrt2: {Lg.Reg(u2, Mc.R.t2()) == Some{Hp.Fd(2n, Lg.St.cells(u), cy)} : Maybe<&2, U32>} ->
    @+ezt: {zt == Pr.T.nat(U32.to_nat(Hp.Fd(2n, Lg.St.cells(u), cz))) : Bk.Term} ->
    @+ea: {a == Pr.T.nat(U32.to_nat(Hp.Fd(2n, Lg.St.cells(u), cy))) : Bk.Term} ->
    Lg.Tot.with(funcs, Mc.M.do([pp2.nn_sw()]), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No)) -> Lg.Tot.with(funcs, pp2.nn(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +m = Lg.St.cells(u)
  +hcz = pp2.okc_cell(x, u, gz, cz, zt, hoz)
  +hzt = RO.out.ok_tm(x, m, Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, zt, hoz)
  +htz = K.bool.and_l(U32.is_eq(Hp.Tg(m, cz), Mc.T.nat()), U32.is_eq(Hp.Tg(m, cy), Mc.T.nat()), h)
  +hty = K.bool.and_r(U32.is_eq(Hp.Tg(m, cz), Mc.T.nat()), U32.is_eq(Hp.Tg(m, cy), Mc.T.nat()), h)
  PP.pp.yf(x, st, q, g, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, pp2.nn(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
    +hry => +hcy => +eat => +hin => f1 =>
      +ezt = Equal.trans(Bk.Term, zt, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, cz))), Pr.T.nat(U32.to_nat(Hp.Fd(2n, m, cz))),
        Hp.view.nat(gz, x, m, cz, 0n, zt, hzt, MvC.cl.u32_eq_ok(Hp.Tg(m, cz), Mc.T.nat(), htz)), IPr.ip.v_nat_eq(U32.to_nat(Hp.Fd(2n, m, cz))))
      +ea = Equal.trans(Bk.Term, a, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, cy))), Pr.T.nat(U32.to_nat(Hp.Fd(2n, m, cy))),
        Hp.view.nat(U32.to_nat(Lg.St.next(u)), x, m, cy, 0n, a, eat, MvC.cl.u32_eq_ok(Hp.Tg(m, cy), Mc.T.nat(), hty)), IPr.ip.v_nat_eq(U32.to_nat(Hp.Fd(2n, m, cy))))
      pp2.pre(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.nn_sw(), u, C, cz, f1, hrp, hrz, hcz,
        +u2 => f2 => +hrp2 => +hrt1 => +hrt2 => +_ => armk(u2, f2, hrp2, hrt1, hrt2, ezt, ea)))

# R.Ev of pick and max
# --------------------

def pp2.rev_pick(+c: Cr.Cir.Expr, +ea: Cr.Cir.Expr, +eb: Cr.Cir.Expr, +x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +cb: Bool, +va: U32, +vb: U32,
  +hc: {R.Ev(c, x, s, L, []) == Some{Bool.to_u32(cb)} : Maybe<&2, U32>},
  +ha: {R.Ev(ea, x, s, L, []) == Some{va} : Maybe<&2, U32>},
  +hb: {R.Ev(eb, x, s, L, []) == Some{vb} : Maybe<&2, U32>}) ->
  {R.Ev(Mc.M.pick(c, ea, eb), x, s, L, []) == Some{Bool.pick(U32, cb, va, vb)} : Maybe<&2, U32>}:
  +e1 = MvC.cl.ev_op(Cr.Cir.Op.or{}, Mc.M.and(ea, Mc.M.sub(Mc.M.c(0), c)), Mc.M.and(eb, Mc.M.sub(c, Mc.M.c(1))), x, s, L, [],
    U32.and(va, U32.sub(0, Bool.to_u32(cb))), U32.and(vb, U32.sub(Bool.to_u32(cb), 1)),
    MvC.cl.ev_op(Cr.Cir.Op.and{}, ea, Mc.M.sub(Mc.M.c(0), c), x, s, L, [], va, U32.sub(0, Bool.to_u32(cb)), ha,
      MvC.cl.ev_op(Cr.Cir.Op.sub{}, Mc.M.c(0), c, x, s, L, [], 0, Bool.to_u32(cb), {==}, hc)),
    MvC.cl.ev_op(Cr.Cir.Op.and{}, eb, Mc.M.sub(c, Mc.M.c(1)), x, s, L, [], vb, U32.sub(Bool.to_u32(cb), 1), hb,
      MvC.cl.ev_op(Cr.Cir.Op.sub{}, c, Mc.M.c(1), x, s, L, [], Bool.to_u32(cb), 1, hc, {==})))
  Equal.trans(Maybe<&2, U32>, R.Ev(Mc.M.pick(c, ea, eb), x, s, L, []),
    Some{U32.or(U32.and(va, U32.sub(0, Bool.to_u32(cb))), U32.and(vb, U32.sub(Bool.to_u32(cb), 1)))},
    Some{Bool.pick(U32, cb, va, vb)},
    e1, Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
      U32.or(U32.and(va, U32.sub(0, Bool.to_u32(cb))), U32.and(vb, U32.sub(Bool.to_u32(cb), 1))),
      Bool.pick(U32, cb, va, vb), IPr.ip.pick_eval(cb, va, vb)))

def pp2.rev_max(+ea: Cr.Cir.Expr, +eb: Cr.Cir.Expr, +x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +va: U32, +vb: U32,
  +ha: {R.Ev(ea, x, s, L, []) == Some{va} : Maybe<&2, U32>},
  +hb: {R.Ev(eb, x, s, L, []) == Some{vb} : Maybe<&2, U32>}) ->
  {R.Ev(Mc.M.max(ea, eb), x, s, L, []) == Some{U32.max(va, vb)} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, R.Ev(Mc.M.max(ea, eb), x, s, L, []),
    Some{Bool.pick(U32, U32.is_gt(va, vb), va, vb)}, Some{U32.max(va, vb)},
    pp2.rev_pick(Mc.M.gt(ea, eb), ea, eb, x, s, L, U32.is_gt(va, vb), va, vb,
      MvC.cl.ev_op(Cr.Cir.Op.gt_u{}, ea, eb, x, s, L, [], va, vb, ha, hb), ha, hb),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Bool.pick(U32, U32.is_gt(va, vb), va, vb), U32.max(va, vb), IPr.ip.u32_max_pick(va, vb)))

# Arms of the switches
# --------------------

# u32 arm: n = a new U32 of op o
def pp2.ub(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u2: Cr.Cir.State, +w1: U32, +w2: U32, +o: Cr.Cir.Op, +C: U32, +d: Nat, +iv: {R.MInv(x, st, s0) == True{} : Bool}, +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}, +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}, +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}, +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}, f2: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u2),
  +hrp2: {Lg.Reg(u2, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +hrt1: {Lg.Reg(u2, Mc.R.t1()) == Some{w1} : Maybe<&2, U32>},
  +hrt2: {Lg.Reg(u2, Mc.R.t2()) == Some{w2} : Maybe<&2, U32>},
  +htgt: {Cr.Cir.br_table.target(14n, U32.sub(C, 12), 0n) == d : Nat},
  +hg: {List.get(&2, Cr.Cir.Stmt, pp2.uu_cases(), d) == Some{pp2.mku(Cr.Cir.Expr.op{o, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())})} : Maybe<&2, Cr.Cir.Stmt>},
  hst: Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{q, g, a}, Pr.T.u32(Cr.Cir.op.eval(o, w1, w2)))) ->
  Lg.Tot.with(funcs, Mc.M.do([pp2.uu_sw()]), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  pp2.sw_arm(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.uu_cases(), 12, u2, C, d, pp2.mku(Cr.Cir.Expr.op{o, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())}), hrp2, htgt, hg,
    PP.pp.case_u32(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u2, Cr.Cir.Expr.op{o, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())}, Cr.Cir.op.eval(o, w1, w2), iv, hlr, et, ok, hfs, f2,
      MvC.cl.ev_op(o, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()), x, u2, Lr, [], w1, w2,
        MvC.cl.ev_get(Mc.R.t1(), x, u2, Lr, [], w1, {==}, hrt1), MvC.cl.ev_get(Mc.R.t2(), x, u2, Lr, [], w2, {==}, hrt2)), hst))

def pp2.umax(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u2: Cr.Cir.State, +w1: U32, +w2: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool}, +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}, +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}, +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}, +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}, f2: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u2),
  +hrp2: {Lg.Reg(u2, Mc.R.p()) == Some{16} : Maybe<&2, U32>},
  +hrt1: {Lg.Reg(u2, Mc.R.t1()) == Some{w1} : Maybe<&2, U32>},
  +hrt2: {Lg.Reg(u2, Mc.R.t2()) == Some{w2} : Maybe<&2, U32>},
  hst: Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{q, g, a}, Pr.T.u32(U32.max(w1, w2)))) ->
  Lg.Tot.with(funcs, Mc.M.do([pp2.uu_sw()]), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  pp2.sw_arm(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.uu_cases(), 12, u2, 16, 4n, pp2.mku(Mc.M.max(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))), hrp2, {==}, {==},
    PP.pp.case_u32(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u2, Mc.M.max(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), U32.max(w1, w2), iv, hlr, et, ok, hfs, f2,
      pp2.rev_max(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()), x, u2, Lr, w1, w2,
        MvC.cl.ev_get(Mc.R.t1(), x, u2, Lr, [], w1, {==}, hrt1), MvC.cl.ev_get(Mc.R.t2(), x, u2, Lr, [], w2, {==}, hrt2)), hst))

def pp2.sb_hc(+o: Cr.Cir.Op, +u2: Cr.Cir.State, +w1: U32, +w2: U32, +cb: Bool,
  +hrt1: {Lg.Reg(u2, Mc.R.t1()) == Some{w1} : Maybe<&2, U32>},
  +hrt2: {Lg.Reg(u2, Mc.R.t2()) == Some{w2} : Maybe<&2, U32>},
  +he: {Cr.Cir.op.eval(o, w1, w2) == Bool.to_u32(cb) : U32}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.op{o, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())}, u2) == Some{Bool.to_u32(cb)} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Cr.Cir.Expr.op{o, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())}, u2), Some{Cr.Cir.op.eval(o, w1, w2)}, Some{Bool.to_u32(cb)},
    MvC.cl.eval_op(o, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()), u2, w1, w2, hrt1, hrt2),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Cr.Cir.op.eval(o, w1, w2), Bool.to_u32(cb), he))

# bool arm: n = True or False by op o
def pp2.sb(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +cases: List<&2, Cr.Cir.Stmt>, +base: U32, +u2: Cr.Cir.State, +w1: U32, +w2: U32, +o: Cr.Cir.Op, +C: U32, +d: Nat, +cb: Bool, +iv: {R.MInv(x, st, s0) == True{} : Bool}, +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}, +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}, +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}, +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  f2: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u2),
  +hrp2: {Lg.Reg(u2, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +hrt1: {Lg.Reg(u2, Mc.R.t1()) == Some{w1} : Maybe<&2, U32>},
  +hrt2: {Lg.Reg(u2, Mc.R.t2()) == Some{w2} : Maybe<&2, U32>},
  +htgt: {Cr.Cir.br_table.target(List.length(&2, Cr.Cir.Stmt, cases), U32.sub(C, base), 0n) == d : Nat},
  +hg: {List.get(&2, Cr.Cir.Stmt, cases, d) == Some{pp2.setb(Cr.Cir.Expr.op{o, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())})} : Maybe<&2, Cr.Cir.Stmt>},
  +he: {Cr.Cir.op.eval(o, w1, w2) == Bool.to_u32(cb) : U32},
  hst: Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{q, g, a}, Pr.T.bool(cb))) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.p()), Mc.M.c(base)), cases, Mc.M.nop())]), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +E : Cr.Cir.Expr = Cr.Cir.Expr.op{o, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())}
  pp2.sw_arm(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, cases, base, u2, C, d, pp2.setb(E), hrp2, htgt, hg,
    PP.pp.case_bool(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u2, Mc.M.pick(E, Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), cb, iv, et, ok, hfs, f2,
      PP.pp.ev_pick(E, Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), u2, cb, Mc.I.true(), Mc.I.false(), pp2.sb_hc(o, u2, w1, w2, cb, hrt1, hrt2, he), {==}, {==}), hst))

def pp2.cmp_e() -> Cr.Cir.Expr:
  Mc.M.pick(Mc.M.lt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.c(Mc.I.lt()),
    Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.c(Mc.I.eq()), Mc.M.c(Mc.I.gt())))

def pp2.cmp_body() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(Mc.R.n(), pp2.cmp_e()), Mc.M.set(Mc.R.wok(), Mc.M.c(1))])

def pp2.ucmp_k(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u2: Cr.Cir.State, c: Cmp, +iv: {R.MInv(x, st, s0) == True{} : Bool}, +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}, +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}, +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}, +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}, f2: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u2),
  +hrp2: {Lg.Reg(u2, Mc.R.p()) == Some{19} : Maybe<&2, U32>},
  +hev: {Cr.Cir.eval(pp2.cmp_e(), u2) == Some{Bool.pick(U32, Cmp.is_lt(c), Mc.I.lt(), Bool.pick(U32, Cmp.is_eq(c), Mc.I.eq(), Mc.I.gt()))} : Maybe<&2, U32>},
  hst: Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{q, g, a}, Pr.T.cmp(c))) ->
  Lg.Tot.with(funcs, Mc.M.do([pp2.uu_sw()]), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  match c:
    case LT{}:
      pp2.sw_arm(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.uu_cases(), 12, u2, 19, 7n, pp2.cmp_body(), hrp2, {==}, {==},
        PP.pp.case_ctor(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u2, pp2.cmp_e(), Mc.I.lt(), Mc.Img.name.lt(), iv, et, ok, hfs, f2, hev,
          +hi => PP.pp.img_ats(x, Lg.St.cells(u2), hi, {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(u2), Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])) == True{} : Bool},
            +_ => +_ => +_ => +h1 => +_ => +_ => +_ => h1), {==}, hst))
    case EQ{}:
      pp2.sw_arm(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.uu_cases(), 12, u2, 19, 7n, pp2.cmp_body(), hrp2, {==}, {==},
        PP.pp.case_ctor(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u2, pp2.cmp_e(), Mc.I.eq(), Mc.Img.name.eq(), iv, et, ok, hfs, f2, hev,
          +hi => PP.pp.img_ats(x, Lg.St.cells(u2), hi, {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(u2), Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])) == True{} : Bool},
            +_ => +_ => +_ => +_ => +h1 => +_ => +_ => h1), {==}, hst))
    case GT{}:
      pp2.sw_arm(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.uu_cases(), 12, u2, 19, 7n, pp2.cmp_body(), hrp2, {==}, {==},
        PP.pp.case_ctor(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u2, pp2.cmp_e(), Mc.I.gt(), Mc.Img.name.gt(), iv, et, ok, hfs, f2, hev,
          +hi => PP.pp.img_ats(x, Lg.St.cells(u2), hi, {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(u2), Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])) == True{} : Bool},
            +_ => +_ => +_ => +_ => +_ => +h1 => +_ => h1), {==}, hst))

def pp2.ucmp(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u2: Cr.Cir.State, +w1: U32, +w2: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool}, +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}, +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}, +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}, +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}, f2: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u2),
  +hrp2: {Lg.Reg(u2, Mc.R.p()) == Some{19} : Maybe<&2, U32>},
  +hrt1: {Lg.Reg(u2, Mc.R.t1()) == Some{w1} : Maybe<&2, U32>},
  +hrt2: {Lg.Reg(u2, Mc.R.t2()) == Some{w2} : Maybe<&2, U32>},
  hst: Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{q, g, a}, Pr.T.cmp(U32.cmp(w1, w2)))) ->
  Lg.Tot.with(funcs, Mc.M.do([pp2.uu_sw()]), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +hev0 = PP.pp.ev_pick(Mc.M.lt(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.c(Mc.I.lt()),
    Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.c(Mc.I.eq()), Mc.M.c(Mc.I.gt())), u2,
    U32.is_lt(w1, w2), Mc.I.lt(), Bool.pick(U32, U32.is_eq(w1, w2), Mc.I.eq(), Mc.I.gt()),
    MvC.cl.eval_op(Cr.Cir.Op.lt_u{}, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()), u2, w1, w2, hrt1, hrt2), {==},
    PP.pp.ev_pick(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.c(Mc.I.eq()), Mc.M.c(Mc.I.gt()), u2,
      U32.is_eq(w1, w2), Mc.I.eq(), Mc.I.gt(),
      MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()), u2, w1, w2, hrt1, hrt2), {==}, {==}))
  pp2.ucmp_k(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u2, U32.cmp(w1, w2), iv, hlr, et, ok, hfs, f2, hrp2, hev0, hst)

# the shifts (un's inner if)
def pp2.ush_e(+o: Cr.Cir.Op) -> Cr.Cir.Expr:
  Mc.M.pick(Mc.M.ge(Mc.M.g(Mc.R.t2()), Mc.M.c(32)), Mc.M.c(0), Cr.Cir.Expr.op{o, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())})

def pp2.ush_ev(+o: Cr.Cir.Op, +x: Hp.Cx, +u2: Cr.Cir.State, +Lr: List<&2, U32>, +w1: U32, +w2: U32,
  +hrt1: {Lg.Reg(u2, Mc.R.t1()) == Some{w1} : Maybe<&2, U32>},
  +hrt2: {Lg.Reg(u2, Mc.R.t2()) == Some{w2} : Maybe<&2, U32>}) ->
  {R.Ev(pp2.ush_e(o), x, u2, Lr, []) == Some{Bool.pick(U32, U32.is_ge(w2, 32), 0, Cr.Cir.op.eval(o, w1, w2))} : Maybe<&2, U32>}:
  pp2.rev_pick(Mc.M.ge(Mc.M.g(Mc.R.t2()), Mc.M.c(32)), Mc.M.c(0), Cr.Cir.Expr.op{o, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())}, x, u2, Lr,
    U32.is_ge(w2, 32), 0, Cr.Cir.op.eval(o, w1, w2),
    MvC.cl.ev_op(Cr.Cir.Op.ge_u{}, Mc.M.g(Mc.R.t2()), Mc.M.c(32), x, u2, Lr, [], w2, 32, MvC.cl.ev_get(Mc.R.t2(), x, u2, Lr, [], w2, {==}, hrt2), {==}),
    {==},
    MvC.cl.ev_op(o, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()), x, u2, Lr, [], w1, w2,
      MvC.cl.ev_get(Mc.R.t1(), x, u2, Lr, [], w1, {==}, hrt1), MvC.cl.ev_get(Mc.R.t2(), x, u2, Lr, [], w2, {==}, hrt2)))

def pp2.ushr(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u2: Cr.Cir.State, +w1: U32, +w2: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool}, +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}, +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}, +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}, +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}, f2: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u2),
  +hrp2: {Lg.Reg(u2, Mc.R.p()) == Some{18} : Maybe<&2, U32>},
  +hrt1: {Lg.Reg(u2, Mc.R.t1()) == Some{w1} : Maybe<&2, U32>},
  +hrt2: {Lg.Reg(u2, Mc.R.t2()) == Some{w2} : Maybe<&2, U32>},
  hst: Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{q, g, a}, Pr.T.u32(U32.shrn(w1, U32.to_nat(w2))))) ->
  Lg.Tot.with(funcs, Mc.M.do([pp2.un_in()]), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +hea = Equal.trans(Maybe<&2, U32>, R.Ev(pp2.ush_e(Cr.Cir.Op.shr_u{}), x, u2, Lr, []),
    Some{Bool.pick(U32, U32.is_ge(w2, 32), 0, U32.shrn(w1, U32.to_nat(U32.and(w2, 31))))}, Some{U32.shrn(w1, U32.to_nat(w2))},
    pp2.ush_ev(Cr.Cir.Op.shr_u{}, x, u2, Lr, w1, w2, hrt1, hrt2),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Bool.pick(U32, U32.is_ge(w2, 32), 0, U32.shrn(w1, U32.to_nat(U32.and(w2, 31)))),
      U32.shrn(w1, U32.to_nat(w2)), IPr.ip.u32_shrn_op(w1, w2)))
  PP.pp.seq_nop(funcs, pp2.un_in(), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
    MvC.cl.tot_if_t(funcs, Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_shrn())), pp2.shn(Mc.M.shr(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
      Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_shln())), pp2.shn(Mc.M.shl(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())))),
      u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, 1, pp2.ev_eqp(u2, 18, Mc.P.u32_shrn(), hrp2), {==},
      PP.pp.case_u32(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u2, pp2.ush_e(Cr.Cir.Op.shr_u{}), U32.shrn(w1, U32.to_nat(w2)), iv, hlr, et, ok, hfs, f2, hea, hst)))

def pp2.ushl(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u2: Cr.Cir.State, +w1: U32, +w2: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool}, +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}, +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}, +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}, +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}, f2: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u2),
  +hrp2: {Lg.Reg(u2, Mc.R.p()) == Some{17} : Maybe<&2, U32>},
  +hrt1: {Lg.Reg(u2, Mc.R.t1()) == Some{w1} : Maybe<&2, U32>},
  +hrt2: {Lg.Reg(u2, Mc.R.t2()) == Some{w2} : Maybe<&2, U32>},
  hst: Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{q, g, a}, Pr.T.u32(U32.shln(w1, U32.to_nat(w2))))) ->
  Lg.Tot.with(funcs, Mc.M.do([pp2.un_in()]), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +hea = Equal.trans(Maybe<&2, U32>, R.Ev(pp2.ush_e(Cr.Cir.Op.shl{}), x, u2, Lr, []),
    Some{Bool.pick(U32, U32.is_ge(w2, 32), 0, U32.shln(w1, U32.to_nat(U32.and(w2, 31))))}, Some{U32.shln(w1, U32.to_nat(w2))},
    pp2.ush_ev(Cr.Cir.Op.shl{}, x, u2, Lr, w1, w2, hrt1, hrt2),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Bool.pick(U32, U32.is_ge(w2, 32), 0, U32.shln(w1, U32.to_nat(U32.and(w2, 31)))),
      U32.shln(w1, U32.to_nat(w2)), IPr.ip.u32_shln_op(w1, w2)))
  PP.pp.seq_nop(funcs, pp2.un_in(), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
    MvC.cl.tot_if_f(funcs, Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_shrn())), pp2.shn(Mc.M.shr(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
      Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_shln())), pp2.shn(Mc.M.shl(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())))),
      u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, 0, pp2.ev_eqp(u2, 17, Mc.P.u32_shrn(), hrp2), {==},
      MvC.cl.tot_if_t(funcs, Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_shln())), pp2.shn(Mc.M.shl(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))),
        Cr.Cir.Stmt.nop{}, u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, 1, pp2.ev_eqp(u2, 17, Mc.P.u32_shln(), hrp2), {==},
        PP.pp.case_u32(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u2, pp2.ush_e(Cr.Cir.Op.shl{}), U32.shln(w1, U32.to_nat(w2)), iv, hlr, et, ok, hfs, f2, hea, hst))))

# What Fail gives
# ---------------

def pp2.fail_h(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +s: Cr.Cir.State, f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(s)) ->
  {Hp.H(x, s, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}:
  PP.pp.fail_elim(x, st, q, g, a, fs, Lr, cx, cy, s, f, {Hp.H(x, s, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
    +_ => +_ => +_ => +_ => +_ => +_ => +_ => +hH => hH)

def pp2.fail_ry(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +s: Cr.Cir.State, f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(s)) ->
  {Lg.Reg(s, Mc.R.y()) == Some{cy} : Maybe<&2, U32>}:
  PP.pp.fail_elim(x, st, q, g, a, fs, Lr, cx, cy, s, f, {Lg.Reg(s, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
    +_ => +_ => +_ => +_ => +_ => +hry => +_ => +_ => hry)

def pp2.fail_fix(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +s: Cr.Cir.State, f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(s)) ->
  {Hp.Fix(x, s) == True{} : Bool}:
  MvC.cl.h_fix(x, s, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], pp2.fail_h(x, st, q, g, a, fs, Lr, cx, cy, s, f))

def pp2.fail_oy(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +s: Cr.Cir.State, f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(s)) ->
  RO.Out.OkCell(x, Lg.St.cells(s), Lg.St.next(s), Lg.St.first(s), Lg.St.image(s), U32.to_nat(Lg.St.next(s)), cy, a):
  Ret.rt.tp.out_ok(x, s, Lr, [Hp.Rt{cx, 0n, g}], fs, [], cy, a,
    Hp.h.rts_swap(x, s, Lr, [], Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}, [], fs, [], pp2.fail_h(x, st, q, g, a, fs, Lr, cx, cy, s, f)))

# Nat arms
# --------

def pp2.nadd(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u2: Cr.Cir.State, +w1: U32, +w2: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool}, +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}, +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}, +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}, +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}, f2: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u2),
  +hrp2: {Lg.Reg(u2, Mc.R.p()) == Some{27} : Maybe<&2, U32>},
  +hrt1: {Lg.Reg(u2, Mc.R.t1()) == Some{w1} : Maybe<&2, U32>},
  +hrt2: {Lg.Reg(u2, Mc.R.t2()) == Some{w2} : Maybe<&2, U32>},
  hmf: @+hge: {U32.is_ge(U32.add(w1, w2), w1) == True{} : Bool} ->
    A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, Hp.V.nat(U32.to_nat(U32.add(w1, w2))), fs}})) ->
  Lg.Tot.with(funcs, Mc.M.do([pp2.nn_sw()]), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +s = U32.add(w1, w2)
  +W = Mc.M.when(Mc.M.ge(Mc.M.g(Mc.R.t3()), Mc.M.g(Mc.R.t1())), pp2.natz_w(Mc.R.t3()))
  pp2.sw_arm(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.nn_cases(), 27, u2, 27, 0n, Mc.M.do([Mc.M.set(Mc.R.t3(), Mc.M.add(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))), W]), hrp2, {==}, {==},
    PP.pp.set_fail(funcs, x, st, q, g, a, fs, Lr, cx, cy, Mc.R.t3(), Mc.M.add(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.do([W]), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, s,
      MvC.cl.eval_op(Cr.Cir.Op.add{}, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()), u2, w1, w2, hrt1, hrt2), {==}, {==}, {==}, {==}, {==}, {==}, f2,
      +lt => f3 =>
        +u3 = Lg.St.set(u2, Mc.R.t3(), s)
        +hrt3 = MvC.cl.reg_set_eq(u2, Mc.R.t3(), s, lt)
        +hrt1b = PP.pp.reg_keep(u2, Mc.R.t3(), s, Mc.R.t1(), w1, lt, {==}, hrt1)
        PP.pp.seq_nop(funcs, W, u3, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
          PP.pp.if_bf(funcs, Mc.M.ge(Mc.M.g(Mc.R.t3()), Mc.M.g(Mc.R.t1())), pp2.natz_w(Mc.R.t3()), Cr.Cir.Stmt.nop{}, u3, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
            U32.is_ge(s, w1), MvC.cl.eval_op(Cr.Cir.Op.ge_u{}, Mc.M.g(Mc.R.t3()), Mc.M.g(Mc.R.t1()), u3, s, w1, hrt3, hrt1b),
            PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u3),
            +hge => f4 => PP.pp.case_natz(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u3, Mc.R.t3(), s, iv, hlr, f4, hrt3, hmf(hge)),
            +_ => f4 => PP.pp.nop_fm(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u3, f4), f3))))

def pp2.nsub_if() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.le(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.set(Mc.R.n(), Mc.M.c(Mc.I.zero())),
    Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.nat()), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.c(0)))

def pp2.nsub(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u2: Cr.Cir.State, +w1: U32, +w2: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool}, +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}, +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}, +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}, +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}, f2: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u2),
  +hrp2: {Lg.Reg(u2, Mc.R.p()) == Some{28} : Maybe<&2, U32>},
  +hrt1: {Lg.Reg(u2, Mc.R.t1()) == Some{w1} : Maybe<&2, U32>},
  +hrt2: {Lg.Reg(u2, Mc.R.t2()) == Some{w2} : Maybe<&2, U32>},
  hm0: @+hle: {U32.is_le(w1, w2) == True{} : Bool} -> A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, Hp.V.nat(U32.to_nat(0)), fs}}),
  hm1: @+hle: {U32.is_le(w1, w2) == False{} : Bool} -> A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, Hp.V.nat(U32.to_nat(U32.sub(w1, w2))), fs}})) ->
  Lg.Tot.with(funcs, Mc.M.do([pp2.nn_sw()]), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +d = U32.sub(w1, w2)
  +hev = MvC.cl.ev_op(Cr.Cir.Op.sub{}, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()), x, u2, Lr, [], w1, w2,
    MvC.cl.ev_get(Mc.R.t1(), x, u2, Lr, [], w1, {==}, hrt1), MvC.cl.ev_get(Mc.R.t2(), x, u2, Lr, [], w2, {==}, hrt2))
  +he : {R.Evs([Mc.M.c(Mc.M.h.nat()), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.c(0)], x, u2, Lr, []) == Some{[Mc.M.h.nat(), d, 0]} : Maybe<&2, List<&2, U32>>} =
    (%Equal.sym(Maybe<&2, U32>, R.Ev(Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), x, u2, Lr, []), Some{d}, hev) :
      {R.Evs.con(Some{Mc.M.h.nat()}, R.Evs.con(_, R.Evs.con(Some{0}, Some{[]}))) == Some{[Mc.M.h.nat(), d, 0]} : Maybe<&2, List<&2, U32>>}; {==})
  pp2.sw_arm(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.nn_cases(), 27, u2, 28, 1n, Mc.M.do([pp2.nsub_if(), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), hrp2, {==}, {==},
    PP.pp.seq(funcs, pp2.nsub_if(), Mc.M.do([Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
      PP.pp.if_bf(funcs, Mc.M.le(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.set(Mc.R.n(), Mc.M.c(Mc.I.zero())),
        Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.nat()), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.c(0)),
        u2, Me.Budget(x, st, s0), (s => Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), s, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No)), Lg.No, U32.is_le(w1, w2), MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()), u2, w1, w2, hrt1, hrt2),
        PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u2),
        +hle => f3 => PP.pp.wkq(funcs, Mc.M.set(Mc.R.n(), Mc.M.c(Mc.I.zero())), u2, Me.Budget(x, st, s0), PP.pp.Res(x, st, s0, g, a, fs, cx, cy, Hp.V.nat(U32.to_nat(0))),
          (s => Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), s, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No)), Lg.No, Lg.No, s6 => res => PP.pp.res_wok(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, Hp.V.nat(U32.to_nat(0)), s6, res), k2 => s6 => e2 => e2,
          PP.pp.natz_z(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u2, 0, iv, f3, {==}, hm0(hle))),
        +hle => f3 => PP.pp.wkq(funcs, Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.nat()), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.c(0)), u2, Me.Budget(x, st, s0),
          PP.pp.Res(x, st, s0, g, a, fs, cx, cy, Hp.V.nat(U32.to_nat(d))),
          (s => Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), s, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No)), Lg.No, Lg.No, s6 => res => PP.pp.res_wok(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, Hp.V.nat(U32.to_nat(d)), s6, res), k2 => s6 => e2 => e2,
          PP.pp.mk_res(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, Hp.V.nat(U32.to_nat(d)), u2, Mc.M.c(Mc.M.h.nat()), Mc.M.sub(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.c(0), Mc.M.h.nat(), d, 0,
            iv, hlr, f3, he, {==}, +hroom => PP.pp.mk_node_nat(x, u2, Lr, d, hroom), hm1(hle))),
        f2)))

def pp2.nmax(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u2: Cr.Cir.State, +w1: U32, +w2: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool}, +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}, +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}, +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}, +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}, f2: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u2),
  +hrp2: {Lg.Reg(u2, Mc.R.p()) == Some{32} : Maybe<&2, U32>},
  +hrt1: {Lg.Reg(u2, Mc.R.t1()) == Some{w1} : Maybe<&2, U32>},
  +hrt2: {Lg.Reg(u2, Mc.R.t2()) == Some{w2} : Maybe<&2, U32>},
  hm: A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, Hp.V.nat(U32.to_nat(U32.max(w1, w2))), fs}})) ->
  Lg.Tot.with(funcs, Mc.M.do([pp2.nn_sw()]), u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +s = U32.max(w1, w2)
  pp2.sw_arm(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, pp2.nn_cases(), 27, u2, 32, 5n,
    Mc.M.do([Mc.M.set(Mc.R.t3(), Mc.M.max(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()))), PP.pp.natz(Mc.R.t3()), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), hrp2, {==}, {==},
    PP.pp.set_fail(funcs, x, st, q, g, a, fs, Lr, cx, cy, Mc.R.t3(), Mc.M.max(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())), Mc.M.do([PP.pp.natz(Mc.R.t3()), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]),
      u2, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, s, PP.pp.ev_max(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()), u2, w1, w2, hrt1, hrt2), {==}, {==}, {==}, {==}, {==}, {==}, f2,
      +lt => f3 => PP.pp.case_natz(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, Lg.St.set(u2, Mc.R.t3(), s), Mc.R.t3(), s, iv, hlr, f3, MvC.cl.reg_set_eq(u2, Mc.R.t3(), s, lt), hm)))

# word_to_nat (33)
# ----------------

def pp2.wtn_leaf(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +k: List<&2, Word(8n)>, +q1: Bk.Quan, +zt: Bk.Term, +gz: Nat, +cz: U32, +u: Cr.Cir.State, +iv: {R.MInv(x, st, s0) == True{} : Bool}, +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}, +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}, +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}, +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}, +hlq: {El.Quan.live(q) == True{} : Bool}, +hlq1: {El.Quan.live(q1) == True{} : Bool}, +eg: {g == Bk.Term.App{q1, Bk.Term.Ref{k}, zt} : Bk.Term}, +hrz: {Lg.Reg(u, Mc.R.z()) == Some{cz} : Maybe<&2, U32>}, +hoz: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, zt), f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +C: U32, +h0: {Bool.and(U32.is_eq(C, Mc.P.word_to_nat()), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.nat()), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), cy), Hp.Fd(2n, Lg.St.cells(u), cz))))) == True{} : Bool},
  okp: Pr.Ok.word_to_nat(Hp.Cx.ds(x), k)) -> Lg.Tot.with(funcs, pp2.wtn(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +h = K.bool.and_r(U32.is_eq(C, Mc.P.word_to_nat()), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.nat()), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), cy), Hp.Fd(2n, Lg.St.cells(u), cz)))), h0)
  +m = Lg.St.cells(u)
  +ds = Hp.Cx.ds(x)
  +hzt = RO.out.ok_tm(x, m, Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, zt, hoz)
  +htz = K.bool.and_l(U32.is_eq(Hp.Tg(m, cz), Mc.T.nat()), Bool.and(U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), Hp.Fd(2n, m, cz))), h)
  +h2 = K.bool.and_r(U32.is_eq(Hp.Tg(m, cz), Mc.T.nat()), Bool.and(U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), Hp.Fd(2n, m, cz))), h)
  +hty = K.bool.and_l(U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), Hp.Fd(2n, m, cz)), h2)
  +efe = MvC.cl.u32_eq_ok(Hp.Fd(2n, m, cy), Hp.Fd(2n, m, cz), K.bool.and_r(U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), Hp.Fd(2n, m, cz)), h2))
  +N = U32.to_nat(Hp.Fd(2n, m, cz))
  +v = Hp.Fd(3n, m, cy)
  +ezt = Equal.trans(Bk.Term, zt, Hp.V.nat(N), Pr.T.nat(N),
    Hp.view.nat(gz, x, m, cz, 0n, zt, hzt, MvC.cl.u32_eq_ok(Hp.Tg(m, cz), Mc.T.nat(), htz)), IPr.ip.v_nat_eq(N))
  PP.pp.yf(x, st, q, g, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, pp2.wtn(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
    +hry => +hcy => +eat => +hin => f1 =>
      +hwok = Pair.fst({Hp.V.word.ok(Hp.Fd(2n, m, cy), v) == True{} : Bool}, {a == Hp.V.word(U32.to_nat(Hp.Fd(2n, m, cy)), v) : Bk.Term}, Hp.view.word(U32.to_nat(Lg.St.next(u)), x, m, cy, 0n, a, eat, MvC.cl.u32_eq_ok(Hp.Tg(m, cy), Mc.T.word(), hty)))
      +ea0 = Pair.snd({Hp.V.word.ok(Hp.Fd(2n, m, cy), v) == True{} : Bool}, {a == Hp.V.word(U32.to_nat(Hp.Fd(2n, m, cy)), v) : Bk.Term}, Hp.view.word(U32.to_nat(Lg.St.next(u)), x, m, cy, 0n, a, eat, MvC.cl.u32_eq_ok(Hp.Tg(m, cy), Mc.T.word(), hty)))
      +ea1 = Equal.trans(Bk.Term, a, Hp.V.word(U32.to_nat(Hp.Fd(2n, m, cy)), v), Pr.T.word(U32.to_nat(Hp.Fd(2n, m, cy)), IPr.ip.word_take(U32.to_nat(Hp.Fd(2n, m, cy)), v)),
        ea0, IPr.ip.v_word_is_take(U32.to_nat(Hp.Fd(2n, m, cy)), v))
      +ea = RO.out.tr(U32, w => {a == Pr.T.word(U32.to_nat(w), IPr.ip.word_take(U32.to_nat(w), v)) : Bk.Term}, Hp.Fd(2n, m, cy), Hp.Fd(2n, m, cz), efe, ea1)
      +hz0 = K.bool.and_r(U32.is_le(Hp.Fd(2n, m, cy), 32), U32.is_zero(U32.shrn(v, U32.to_nat(Hp.Fd(2n, m, cy)))), hwok)
      +hz = RO.out.tr(U32, w => {U32.is_zero(U32.shrn(v, U32.to_nat(w))) == True{} : Bool}, Hp.Fd(2n, m, cy), Hp.Fd(2n, m, cz), efe, hz0)
      hst0 = Pr.eval.word_to_nat(ds, k, q1, q, N, IPr.ip.word_take(N, v), hlq1, hlq, okp)
      hst = PP.pp.st_res(ds, Bk.Term.App{q, g, a}, Pr.T.nat(Word.to_nat(N, IPr.ip.word_take(N, v))), Pr.T.nat(U32.to_nat(v)),
        Equal.cong(Nat, Bk.Term, n => Pr.T.nat(n), Word.to_nat(N, IPr.ip.word_take(N, v)), U32.to_nat(v), IPr.ip.word_take_to_nat(N, v, hz)),
        pp2.st2(ds, q, g, a, q1, k, zt, Pr.T.nat(N), Pr.T.word(N, IPr.ip.word_take(N, v)), Pr.T.nat(Word.to_nat(N, IPr.ip.word_take(N, v))), eg, ezt, ea, hst0))
      PP.pp.set_fail(funcs, x, st, q, g, a, fs, Lr, cx, cy, Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.y())), Mc.M.do([PP.pp.natz(Mc.R.t1()), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]),
        u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, v, MvC.cl.eval_field(3n, Mc.M.g(Mc.R.y()), u, cy, hry, hcy), {==}, {==}, {==}, {==}, {==}, {==}, f1,
        +lt => f2 => PP.pp.case_natz(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, Lg.St.set(u, Mc.R.t1(), v), Mc.R.t1(), v, iv, hlr, f2, MvC.cl.reg_set_eq(u, Mc.R.t1(), v, lt),
          PP.pp.hm_nat(x, s0, q, g, a, fs, U32.to_nat(v), et, ok, hfs, hst))))

# a word cell of width 8 reads as a byte, whose bits above 8 are 0
def pp2.by_w(+x: Hp.Cx, +m: Cr.Cir.Cells, +gl: Nat, +c: U32, +t: Bk.Term,
  +htm: {Hp.V.tm(gl, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +h: {Bool.and(U32.is_eq(Hp.Tg(m, c), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, c), 8)) == True{} : Bool},
  -G: Type,
  k: @+et: {t == Pr.T.byte(IPr.ip.word_take(8n, Hp.Fd(3n, m, c))) : Bk.Term} -> @+hz: {U32.is_zero(U32.shrn(Hp.Fd(3n, m, c), 8n)) == True{} : Bool} -> G) -> G:
  +h19 = K.bool.and_l(U32.is_eq(Hp.Tg(m, c), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, c), 8), h)
  +e8 = MvC.cl.u32_eq_ok(Hp.Fd(2n, m, c), 8, K.bool.and_r(U32.is_eq(Hp.Tg(m, c), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, c), 8), h))
  +v = Hp.Fd(3n, m, c)
  +hwok = Pair.fst({Hp.V.word.ok(Hp.Fd(2n, m, c), v) == True{} : Bool}, {t == Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), v) : Bk.Term}, Hp.view.word(gl, x, m, c, 0n, t, htm, MvC.cl.u32_eq_ok(Hp.Tg(m, c), Mc.T.word(), h19)))
  +et0 = Pair.snd({Hp.V.word.ok(Hp.Fd(2n, m, c), v) == True{} : Bool}, {t == Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), v) : Bk.Term}, Hp.view.word(gl, x, m, c, 0n, t, htm, MvC.cl.u32_eq_ok(Hp.Tg(m, c), Mc.T.word(), h19)))
  +et1 = RO.out.tr(U32, w => {t == Hp.V.word(U32.to_nat(w), v) : Bk.Term}, Hp.Fd(2n, m, c), 8, e8, et0)
  +hok8 = RO.out.tr(U32, w => {Hp.V.word.ok(w, v) == True{} : Bool}, Hp.Fd(2n, m, c), 8, e8, hwok)
  k(Equal.trans(Bk.Term, t, Hp.V.word(8n, v), Pr.T.word(8n, IPr.ip.word_take(8n, v)), et1, IPr.ip.v_word_is_take(8n, v)),
    K.bool.and_r(U32.is_le(8, 32), U32.is_zero(U32.shrn(v, 8n)), hok8))

# byte_is_eq (26)
# ---------------

def pp2.by_leaf(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +k: List<&2, Word(8n)>, +q1: Bk.Quan, +zt: Bk.Term, +gz: Nat, +cz: U32, +u: Cr.Cir.State, +iv: {R.MInv(x, st, s0) == True{} : Bool}, +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}, +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}, +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}, +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}, +hlq: {El.Quan.live(q) == True{} : Bool}, +hlq1: {El.Quan.live(q1) == True{} : Bool}, +eg: {g == Bk.Term.App{q1, Bk.Term.Ref{k}, zt} : Bk.Term}, +hrz: {Lg.Reg(u, Mc.R.z()) == Some{cz} : Maybe<&2, U32>}, +hoz: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, zt), f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +C: U32, +h0: {Bool.and(U32.is_eq(C, Mc.P.byte_is_eq()), Bool.and(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), cz), 8)), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), cy), 8)))) == True{} : Bool},
  okp: Pr.Ok.byte_is_eq(Hp.Cx.ds(x), k)) -> Lg.Tot.with(funcs, pp2.by(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +h = K.bool.and_r(U32.is_eq(C, Mc.P.byte_is_eq()), Bool.and(Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cz), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), cz), 8)), Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), cy), 8))), h0)
  +m = Lg.St.cells(u)
  +ds = Hp.Cx.ds(x)
  +hcz = pp2.okc_cell(x, u, gz, cz, zt, hoz)
  +hzt = RO.out.ok_tm(x, m, Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, zt, hoz)
  +hz8 = K.bool.and_l(Bool.and(U32.is_eq(Hp.Tg(m, cz), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cz), 8)), Bool.and(U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), 8)), h)
  +hy8 = K.bool.and_r(Bool.and(U32.is_eq(Hp.Tg(m, cz), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cz), 8)), Bool.and(U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), 8)), h)
  +vz = Hp.Fd(3n, m, cz)
  +vy = Hp.Fd(3n, m, cy)
  PP.pp.yf(x, st, q, g, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, pp2.by(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
    +hry => +hcy => +eat => +hin => f1 =>
      pp2.by_w(x, m, gz, cz, zt, hzt, hz8, Lg.Tot.with(funcs, pp2.by(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No), +ez => +hzz =>
        pp2.by_w(x, m, U32.to_nat(Lg.St.next(u)), cy, a, eat, hy8, Lg.Tot.with(funcs, pp2.by(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No), +ea => +hzy =>
          +cb = U32.is_eq(vz, vy)
          hst0 = Pr.eval.byte_is_eq(ds, k, q1, q, IPr.ip.word_take(8n, vz), IPr.ip.word_take(8n, vy), hlq1, hlq, okp)
          hst = PP.pp.st_res(ds, Bk.Term.App{q, g, a}, Pr.T.bool(Sd.Byte.is_eq(IPr.ip.word_take(8n, vz), IPr.ip.word_take(8n, vy))), Pr.T.bool(cb),
            Equal.cong(Bool, Bk.Term, b => Pr.T.bool(b), Sd.Byte.is_eq(IPr.ip.word_take(8n, vz), IPr.ip.word_take(8n, vy)), cb,
              Equal.sym(Bool, cb, Sd.Byte.is_eq(IPr.ip.word_take(8n, vz), IPr.ip.word_take(8n, vy)), IPr.ip.u32_eq_byte(vz, vy, hzz, hzy))),
            pp2.st2(ds, q, g, a, q1, k, zt, Pr.T.byte(IPr.ip.word_take(8n, vz)), Pr.T.byte(IPr.ip.word_take(8n, vy)),
              Pr.T.bool(Sd.Byte.is_eq(IPr.ip.word_take(8n, vz), IPr.ip.word_take(8n, vy))), eg, ez, ea, hst0))
          PP.pp.case_bool(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u, Mc.M.pick(Mc.M.eq(Mc.M.f(3n, Mc.M.g(Mc.R.z())), Mc.M.f(3n, Mc.M.g(Mc.R.y()))), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())),
            cb, iv, et, ok, hfs, f1,
            PP.pp.ev_pick(Mc.M.eq(Mc.M.f(3n, Mc.M.g(Mc.R.z())), Mc.M.f(3n, Mc.M.g(Mc.R.y()))), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), u, cb, Mc.I.true(), Mc.I.false(),
              MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.f(3n, Mc.M.g(Mc.R.z())), Mc.M.f(3n, Mc.M.g(Mc.R.y())), u, vz, vy,
                MvC.cl.eval_field(3n, Mc.M.g(Mc.R.z()), u, cz, hrz, hcz), MvC.cl.eval_field(3n, Mc.M.g(Mc.R.y()), u, cy, hry, hcy)), {==}, {==}),
            hst))))

# Main
# ----

# big, after p = C and z = the cell of zt (the App's arg), with g = App{q1, Ref{k}, zt}
def pp2.core(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +k: List<&2, Word(8n)>, +q1: Bk.Quan, +zt: Bk.Term, +gz: Nat, +cz: U32, +u: Cr.Cir.State, +pv: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool}, +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}, +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}, +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool}, +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +hlq1: {El.Quan.live(q1) == True{} : Bool},
  +eg: {g == Bk.Term.App{q1, Bk.Term.Ref{k}, zt} : Bk.Term},
  +href: {Bool.or(U32.is_zero(pv), U32.is_eq(pv, Mc.Img.trie.find(Mc.Img.prims(Hp.Cx.ds(x), Mc.Img.refs(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), Mc.Img.Trie.none{})), k))) == True{} : Bool},
  +hp12: {U32.is_le(12, pv) == True{} : Bool},
  f: PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{pv} : Maybe<&2, U32>},
  +hrz: {Lg.Reg(u, Mc.R.z()) == Some{cz} : Maybe<&2, U32>},
  +hoz: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gz, cz, zt)) ->
  Lg.Tot.with(funcs, pp2.big(), u, Me.Budget(x, st, s0), PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  ?TODO

def pp2.prim2_impl(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hwok: {Lg.Reg(sr, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  +hq: {U32.is_eq(Mc.Img.quan(q), 0) == False{} : Bool},
  +htag: {U32.is_eq(Hp.Tg(Lg.St.cells(sr), cx), Mc.T.app()) == True{} : Bool},
  +hqx: {U32.is_eq(Hp.Qn(Lg.St.cells(sr), cx), 0) == False{} : Bool},
  +htag2: {U32.is_eq(Hp.Tg(Lg.St.cells(sr), Hp.Fd(2n, Lg.St.cells(sr), cx)), Mc.T.ref()) == True{} : Bool},
  +hp12: {U32.is_le(12, U32.and(Hp.Fd(3n, Lg.St.cells(sr), Hp.Fd(2n, Lg.St.cells(sr), cx)), 255)) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.prim2(), sr, Me.Budget(x, st, s0), PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H):
  +funcs = R.Funcs(extra)
  +ds = Hp.Cx.ds(x)
  +m = Lg.St.cells(sr)
  +nx = Lg.St.next(sr)
  +fi = Lg.St.first(sr)
  +im = Lg.St.image(sr)
  +bud = Me.Budget(x, st, s0)
  +hlq = PP.pp.live_q(q, hq)
  +gx = U32.to_nat(nx)
  +ox = Ret.rt.tp.out_ok(x, sr, Lr, [Hp.Rt{cy, 0n, a}], fs, [], cx, g, hHr)
  +htm = RO.out.ok_tm(x, m, nx, fi, im, gx, cx, g, ox)
  +hcx = pp2.okc_cell(x, sr, gx, cx, g, ox)
  +etg = MvC.cl.u32_eq_ok(Hp.Tg(m, cx), Mc.T.app(), htag)
  +etag : {Hp.V.tag(g) == 8 : U32} = Equal.trans(U32, Hp.V.tag(g), Hp.V.tag.of(Hp.Tg(m, cx)), 8,
    Equal.sym(U32, Hp.V.tag.of(Hp.Tg(m, cx)), Hp.V.tag(g), Hp.view.tag(gx, x, m, cx, 0n, g, htm)),
    Equal.cong(U32, U32, z => Hp.V.tag.of(z), Hp.Tg(m, cx), 8, etg))
  pp2.app_elim(g, etag, Lg.Tot.with(funcs, Mc.M.prim2(), sr, bud, PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H),
    +q1 => +f => +zt => +e =>
      +ox2 = RO.out.tr(Bk.Term, t => RO.Out.OkCell(x, m, nx, fi, im, gx, cx, t), g, Bk.Term.App{q1, f, zt}, e, ox)
      +htm2 = RO.out.ok_tm(x, m, nx, fi, im, gx, cx, Bk.Term.App{q1, f, zt}, ox2)
      +hchkx = Hp.view.chk(gx, x, m, cx, 0n, Bk.Term.App{q1, f, zt}, htm2)
      +hq5 : {U32.is_eq(Hp.Qn(m, cx), Mc.Img.quan(q1)) == True{} : Bool} =
        RO.out.and8_5(Bool.not(Hp.Fl(m, cx, Mc.F.build())), Hp.V.beq(Hp.Fl(m, cx, Mc.F.data()), El.Term.is_data(Bk.Term.App{q1, f, zt})),
          Bool.not(Hp.Fl(m, cx, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.App{q1, f, zt}, False{}),
          Bool.not(U32.is_eq(Hp.Tg(m, cx), Mc.T.con())) || Hp.Fl(m, cx, Mc.F.value()),
          Hp.V.q.ok(Hp.Qn(m, cx), Bk.Term.App{q1, f, zt}),
          Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, cx)), Hp.Fd(2n, m, cx), Hp.Fd(3n, m, cx), 0n, Bk.Term.App{q1, f, zt}),
          Hp.V.fv.ok(m, cx), Hp.V.st.ok(m, cx), hchkx)
      +hq1z = RO.out.tr(U32, v => {U32.is_eq(v, 0) == False{} : Bool}, Hp.Qn(m, cx), Mc.Img.quan(q1),
        MvC.cl.u32_eq_ok(Hp.Qn(m, cx), Mc.Img.quan(q1), hq5), hqx)
      +hlq1 = PP.pp.live_q(q1, hq1z)
      pp2.ok_app_kids(x, m, nx, fi, im, gx, cx, q1, f, zt, ox2, etg, Lg.Tot.with(funcs, Mc.M.prim2(), sr, bud, PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H),
        +gp => +egp => +hof => +hoz =>
          +cf = Hp.Fd(2n, m, cx)
          +cz = Hp.Fd(3n, m, cx)
          +tmf = RO.out.ok_tm(x, m, nx, fi, im, gp, cf, f, hof)
          +hcf = pp2.okc_cell(x, sr, gp, cf, f, hof)
          +etgf = MvC.cl.u32_eq_ok(Hp.Tg(m, cf), Mc.T.ref(), htag2)
          +etagf : {Hp.V.tag(f) == 1 : U32} = Equal.trans(U32, Hp.V.tag(f), Hp.V.tag.of(Hp.Tg(m, cf)), 1,
            Equal.sym(U32, Hp.V.tag.of(Hp.Tg(m, cf)), Hp.V.tag(f), Hp.view.tag(gp, x, m, cf, 0n, f, tmf)),
            Equal.cong(U32, U32, z => Hp.V.tag.of(z), Hp.Tg(m, cf), 1, etgf))
          PP.pp.ref_elim(f, etagf, Lg.Tot.with(funcs, Mc.M.prim2(), sr, bud, PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H),
            +k => +ef =>
              +tmk = RO.out.tr(Bk.Term, t => {Hp.V.tm(gp, x, m, cf, 0n) == Some{t} : Maybe<&2, Bk.Term>}, f, Bk.Term.Ref{k}, ef, tmf)
              +hleaf = HpV.view.chk.leaf(x, m, cf, 0n, Bk.Term.Ref{k}, Hp.view.chk(gp, x, m, cf, 0n, Bk.Term.Ref{k}, tmk))
              +href = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, cf), Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), k)), Hp.V.ref.prim(x, Hp.Fd(3n, m, cf), k), hleaf)
              +pv = U32.and(Hp.Fd(3n, m, cf), 255)
              +eg : {g == Bk.Term.App{q1, Bk.Term.Ref{k}, zt} : Bk.Term} = Equal.trans(Bk.Term, g, Bk.Term.App{q1, f, zt}, Bk.Term.App{q1, Bk.Term.Ref{k}, zt}, e,
                Equal.cong(Bk.Term, Bk.Term, t => Bk.Term.App{q1, t, zt}, f, Bk.Term.Ref{k}, ef))
              %Equal.sym(Cr.Cir.Stmt, Mc.M.prim2(), Mc.M.do([Mc.M.set(Mc.R.p(), pp2.P0()), Mc.M.set(Mc.R.z(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), pp2.big(), PP.pp.tail_stmt()]), pp2.eq()) :
                Lg.Tot.with(funcs, _, sr, bud, PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H)
              PP.pp.set_fail(funcs, x, st, q, g, a, fs, Lr, cx, cy, Mc.R.p(), pp2.P0(),
                Mc.M.do([Mc.M.set(Mc.R.z(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), pp2.big(), PP.pp.tail_stmt()]), sr, bud,
                PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H, pv,
                MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.c(255), sr, Hp.Fd(3n, m, cf), 255,
                  MvC.cl.eval_field(3n, Mc.M.f(2n, Mc.M.g(Mc.R.x())), sr, cf, MvC.cl.eval_field(2n, Mc.M.g(Mc.R.x()), sr, cx, hrx, hcx), hcf), {==}),
                {==}, {==}, {==}, {==}, {==}, {==},
                PP.pp.fail_mk(x, st, q, g, a, fs, Lr, cx, cy, sr, hwok, efr, enxr, hstatr, hrx, hry, hrq, hHr),
                +lt => f1 =>
                  +s1 = Lg.St.set(sr, Mc.R.p(), pv)
                  +hrx1 = PP.pp.reg_keep(sr, Mc.R.p(), pv, Mc.R.x(), cx, lt, {==}, hrx)
                  +hcx1 = Equal.trans(Bool, Lg.St.is_cell(s1, cx), Lg.St.is_cell(sr, cx), True{}, MvC.cl.st_is_cell_set(sr, Mc.R.p(), pv, cx), hcx)
                  +hez = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(3n, Mc.M.g(Mc.R.x())), s1), Some{Hp.Fd(3n, Lg.St.cells(s1), cx)}, Some{cz},
                    MvC.cl.eval_field(3n, Mc.M.g(Mc.R.x()), s1, cx, hrx1, hcx1),
                    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, mm => Some{Hp.Fd(3n, mm, cx)}, Lg.St.cells(s1), m, PP.pp.cells_set(sr, Mc.R.p(), pv)))
                  PP.pp.set_fail(funcs, x, st, q, g, a, fs, Lr, cx, cy, Mc.R.z(), Mc.M.f(3n, Mc.M.g(Mc.R.x())),
                    Mc.M.do([pp2.big(), PP.pp.tail_stmt()]), s1, bud, PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H, cz,
                    hez, {==}, {==}, {==}, {==}, {==}, {==}, f1,
                    +lt2 => f2 =>
                      +s2 = Lg.St.set(s1, Mc.R.z(), cz)
                      +hrp2 = PP.pp.reg_keep(s1, Mc.R.z(), cz, Mc.R.p(), pv, lt2, {==}, MvC.cl.reg_set_eq(sr, Mc.R.p(), pv, lt))
                      +hrz2 = MvC.cl.reg_set_eq(s1, Mc.R.z(), cz, lt2)
                      +hoz2 = pp2.oks(x, s1, Mc.R.z(), cz, gp, cz, zt, pp2.oks(x, sr, Mc.R.p(), pv, gp, cz, zt, hoz))
                      PP.pp.seq(funcs, pp2.big(), Mc.M.do([PP.pp.tail_stmt()]), s2, bud, PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H,
                        PP.pp.wkq(funcs, pp2.big(), s2, bud, PP.pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy),
                          s => Lg.Tot.with(funcs, Mc.M.do([PP.pp.tail_stmt()]), s, bud, PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H), Lg.No, H,
                          s => o => PP.pp.lo_k(extra, x, st, s0, q, g, a, fs, Lr, cx, cy, H, ef1, s, o),
                          k2 => s => e2 => Empty.absurd(H(k2, s), e2),
                          pp2.core(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, k, q1, zt, gp, cz, s2, pv, iv, hlr, eterm, ok, hfs,
                            hlq, hlq1, eg, href, hp12, f2, hrp2, hrz2, hoz2))))))))

