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
