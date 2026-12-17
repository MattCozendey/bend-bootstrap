# compiler: layer B4, the build loop of FN.copy_slow
# =================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../../Cir/simulation_numbers.bend as Z
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ./spec.bend as R
import ../logic/impl.bend as LgP
import ../header/impl.bend as HsP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC
import ../image/impl.bend as IP
import ./nth.bend as RN
import ./prims.bend as PR
import ./copy.bend as P

# =============================================================================
# Section 1: the loop's pieces
# =============================================================================

def lp.Wc() -> Cr.Cir.Expr:
  Mc.M.ne(Mc.M.g(4n), Mc.M.c(0))

def lp.Fin() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(4n, Mc.M.f(1n, Mc.M.g(8n))),
    Mc.Fn.copy.finish(),
    Mc.M.when(Mc.M.ne(Mc.M.g(4n), Mc.M.c(0)),
      Mc.M.set(6n, Mc.M.sub(Mc.M.g(6n), Mc.M.bump(Mc.M.g(4n), Mc.M.todo.last(Mc.M.g(4n))))))])

def lp.Fld() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(7n, Mc.M.todo.first(Mc.M.g(8n))),
    Mc.M.st(0n, Mc.M.g(8n), Mc.M.sub(Mc.M.f(0n, Mc.M.g(8n)), Mc.M.todo.bit(Mc.M.g(7n)))),
    Mc.M.set(5n, Mc.M.get(Mc.M.g(8n), Mc.M.g(7n))),
    Mc.M.set(9n, Mc.M.add(Mc.M.g(6n), Mc.M.bump(Mc.M.g(8n), Mc.M.g(7n)))),
    Mc.Fn.copy.part()])

def lp.Bd() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(8n, Mc.M.g(4n)),
    Mc.M.if(Mc.M.eq(Mc.M.todo(Mc.M.g(8n)), Mc.M.c(0)), lp.Fin(), lp.Fld())])

def lp.W() -> Cr.Cir.Stmt:
  Mc.M.while(lp.Wc(), lp.Bd())

def lp.Tail() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(3n, Mc.M.f(2n, Mc.M.g(10n))), Mc.M.release(10n)])

def lp.Init() -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.make{10n, Mc.M.c(U32.or(U32.or(Mc.T.prj(), Mc.F.build()), 8192)), Mc.M.c(0), Mc.M.g(0n), Mc.M.c(0)}

def lp.body_eq() -> {Mc.M.do([lp.Init(), Mc.M.set(4n, Mc.M.g(10n)), Mc.M.set(6n, Mc.M.c(0)), lp.W(),
    Mc.M.set(3n, Mc.M.f(2n, Mc.M.g(10n))), Mc.M.release(10n)]) ==
  Cr.Cir.Stmt.seq{lp.Init(), Cr.Cir.Stmt.seq{Mc.M.set(4n, Mc.M.g(10n)), Cr.Cir.Stmt.seq{Mc.M.set(6n, Mc.M.c(0)),
    Cr.Cir.Stmt.seq{lp.W(), lp.Tail()}}}} : Cr.Cir.Stmt}:
  {==}

# =============================================================================
# Section 2: the loop's constants, states and invariants
# =============================================================================

# the constants of a copy's build loop: the machine's state st0 at the call
# (its live cells L0, roots rs, frames fs, other chains chs), the source c of
# the term t (read at the depth d0), the locals es in the chain from ce, and
# the root cell croot
type lp.E is Data:
  lp.E{x: Hp.Cx, st0: Cr.Cir.State, L0: List<&2, U32>, rs: List<&2, Hp.Rt>, fs: List<&2, A.AF>,
    chs: List<&2, Hp.Ch>, t: Bk.Term, ce: U32, es: List<&2, A.Ag>, d0: Nat, c: U32, croot: U32}

def lp.x(e: lp.E) -> Hp.Cx:
  match e:
    case lp.E{x, _, _, _, _, _, _, _, _, _, _, _}:
      x

def lp.st0(e: lp.E) -> Cr.Cir.State:
  match e:
    case lp.E{_, st0, _, _, _, _, _, _, _, _, _, _}:
      st0

def lp.L0(e: lp.E) -> List<&2, U32>:
  match e:
    case lp.E{_, _, L0, _, _, _, _, _, _, _, _, _}:
      L0

def lp.rs(e: lp.E) -> List<&2, Hp.Rt>:
  match e:
    case lp.E{_, _, _, rs, _, _, _, _, _, _, _, _}:
      rs

def lp.fs(e: lp.E) -> List<&2, A.AF>:
  match e:
    case lp.E{_, _, _, _, fs, _, _, _, _, _, _, _}:
      fs

def lp.chs(e: lp.E) -> List<&2, Hp.Ch>:
  match e:
    case lp.E{_, _, _, _, _, chs, _, _, _, _, _, _}:
      chs

def lp.t(e: lp.E) -> Bk.Term:
  match e:
    case lp.E{_, _, _, _, _, _, t, _, _, _, _, _}:
      t

def lp.ce(e: lp.E) -> U32:
  match e:
    case lp.E{_, _, _, _, _, _, _, ce, _, _, _, _}:
      ce

def lp.es(e: lp.E) -> List<&2, A.Ag>:
  match e:
    case lp.E{_, _, _, _, _, _, _, _, es, _, _, _}:
      es

def lp.d0(e: lp.E) -> Nat:
  match e:
    case lp.E{_, _, _, _, _, _, _, _, _, d0, _, _}:
      d0

def lp.c(e: lp.E) -> U32:
  match e:
    case lp.E{_, _, _, _, _, _, _, _, _, _, c, _}:
      c

def lp.croot(e: lp.E) -> U32:
  match e:
    case lp.E{_, _, _, _, _, _, _, _, _, _, _, croot}:
      croot

def lp.cl(+e: lp.E) -> U32:
  U32.from_nat(List.length(&2, A.Ag, lp.es(e)))

def lp.ts(+e: lp.E) -> List<&2, Bk.Term>:
  A.Ag.terms(lp.es(e))

def lp.m0(+e: lp.E) -> Cr.Cir.Cells:
  Lg.St.cells(lp.st0(e))

def lp.N0(+e: lp.E) -> Nat:
  U32.to_nat(Lg.St.next(lp.st0(e)))

# all the chains at the call
def lp.chf(+e: lp.E) -> List<&2, Hp.Ch>:
  Con{Hp.Ch{lp.ce(e), lp.es(e)}, lp.chs(e)}

# the frame and chain cells at the call (their field 1 never changes)
def lp.ns(+e: lp.E) -> List<&2, U32>:
  P.cp.outer_nodes(lp.fs(e), lp.chf(e), lp.st0(e))

def lp.b(+e: lp.E) -> Nat:
  R.Copy.budget(lp.x(e), lp.L0(e), lp.t(e), lp.es(e))

# the most own cells: those at the call, the root and the copy's
def lp.Bmax(+e: lp.E) -> Nat:
  Nat.add(List.length(&2, U32, lp.L0(e)), Nat.add(1n, R.Copy.cells(lp.t(e))))

# the copy of a part t at the depth j: canonical, with the locals put in
def lp.out(+e: lp.E, t: Bk.Term, +j: Nat) -> Bk.Term:
  C.Canon.term(El.Term.subst(t, lp.ts(e), j), j)

# a state of the loop: the registers rg, the cells m, the free list fr, next
# nx, the pages pg; the rest as at the call
def lp.S(+e: lp.E, +rg: List<&2, U32>, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32) -> Cr.Cir.State:
  Cr.Cir.State{rg, m, fr, nx, Lg.St.first(lp.st0(e)), Lg.St.image(lp.st0(e)), pg, Lg.St.limit(lp.st0(e)),
    Lg.St.input(lp.st0(e)), Lg.St.out(lp.st0(e)), Lg.St.outn(lp.st0(e))}

# the same, under the machine's registers (what H reads)
def lp.Sv(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32) -> Cr.Cir.State:
  lp.S(e, Lg.St.regs(lp.st0(e)), m, fr, nx, pg)

# the registers of FN.copy_slow in the loop: 4 the current cell, 6 its depth
def lp.R(+e: lp.E, +a4: U32, +a5: U32, +a6: U32, +a7: U32, +a8: U32, +a9: U32, +a11: U32, +a12: U32,
  +a13: U32) -> List<&2, U32>:
  [lp.c(e), lp.ce(e), lp.cl(e), 0, a4, a5, a6, a7, a8, a9, lp.croot(e), a11, a12, a13]

def lp.Q(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E) -> Cr.Cir.State -> Type:
  sx => Lg.Tot.go(funcs, True{}, lp.Tail(), sx, lp.b(e),
    st2 => P.cp.FPost(lp.x(e), lp.st0(e), lp.L0(e), lp.rs(e), lp.fs(e), lp.chs(e), lp.t(e), lp.ce(e), lp.es(e), st2), Lg.No)

# the loop runs from st to the end of the copy
def lp.TW(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +st: Cr.Cir.State) -> Type:
  Lg.Tot.go(funcs, True{}, lp.W(), st, lp.b(e), lp.Q(funcs, e), Lg.No)

# the copy's cells Nw before the cells at the call
def lp.Lx(+e: lp.E, +nw: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, nw, lp.L0(e))

# all live cells: the root, the copy's, the cells at the call
def lp.LA(+e: lp.E, +nw: List<&2, U32>) -> List<&2, U32>:
  Con{lp.croot(e), lp.Lx(e, nw)}

# Cnt, where a BUILD cell has one pointer
def lp.CntB(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+z, rest}:
      (Bool.not(Hp.V.counted(m, z)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, z)), Nat.add(Hp.V.refs(L, m, z), Hp.Rt.count(rs, z)))) &&
        (Bool.not(Hp.Fl(m, z, Mc.F.build())) || Nat.is_eq(Nat.add(Hp.V.refs(L, m, z), Hp.Rt.count(rs, z)), 1n)) &&
        lp.CntB(rest, m, L, rs)

# no cell of cs is STATIC
def lp.NS(cs: List<&2, U32>, +m: Cr.Cir.Cells) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{z, rest}:
      Bool.not(Hp.Fl(m, z, Mc.F.static())) && lp.NS(rest, m)

# the loop's invariant on the heap (m, fr, nx, pg) with the copy's cells nw
def lp.GI(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw: List<&2, U32>) -> Bool:
  Hp.Room(lp.x(e), lp.Sv(e, m, fr, nx, pg), lp.LA(e, nw)) &&
    lp.CntB(lp.Lx(e, nw), m, lp.LA(e, nw), lp.rs(e)) &&
    Hp.Clo(lp.x(e), lp.Sv(e, m, fr, nx, pg), lp.LA(e, nw)) &&
    U32.is_le(Lg.St.next(lp.st0(e)), nx) &&
    Nat.is_le(R.Stat(lp.Sv(e, m, fr, nx, pg)), R.Stat(lp.st0(e))) &&
    R.Hw(lp.st0(e), lp.Sv(e, m, fr, nx, pg), Hp.Cx.fi(lp.x(e)), lp.Bmax(e)) &&
    lp.NS(nw, m)

# the cells at the call and the image keep their fields 0, 2, 3; the frame and
# chain cells their field 1
def lp.GD(+e: lp.E, +m: Cr.Cir.Cells) -> Type:
  P.cp.SameIn(lp.L0(e), lp.x(e), lp.m0(e), m) & P.cp.SameF1(lp.ns(e), lp.m0(e), m)
