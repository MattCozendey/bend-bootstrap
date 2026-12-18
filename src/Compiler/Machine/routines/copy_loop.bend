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
import ./copy_out.bend as CO
import ./copy_sem.bend as CS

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

# all live cells: the copy's, the root, the cells at the call
def lp.LA(+e: lp.E, +nw: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, nw, Con{lp.croot(e), lp.L0(e)})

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

# the copy's cells and the root (those whose field 1 only the loop writes)
def lp.LN(+e: lp.E, +nw: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, nw, Con{lp.croot(e), Nil{}})

# the cells at the call and the image keep their fields 0, 2, 3; the frame and
# chain cells their field 1; and the machine's invariant held at the call
def lp.GD(+e: lp.E, +m: Cr.Cir.Cells) -> Data:
  {Bool.and(Bool.and(Hp.Agree(P.cp.in_cells(lp.L0(e), lp.x(e)), lp.m0(e), m), P.cp.same_f1(lp.ns(e), lp.m0(e), m)),
    Bool.and(Hp.H(lp.x(e), lp.st0(e), lp.L0(e), lp.rs(e), lp.fs(e), lp.chf(e)), Nat.is_le(List.length(&2, Hp.Rt, lp.rs(e)), 64n))) == True{} : Bool}

# at most 64 roots at the call (so a field 1 count never wraps)
def lp.gd_rs(+e: lp.E, +m: Cr.Cir.Cells, +h: lp.GD(e, m)) -> {Nat.is_le(List.length(&2, Hp.Rt, lp.rs(e)), 64n) == True{} : Bool}:
  +A1 = Hp.Agree(P.cp.in_cells(lp.L0(e), lp.x(e)), lp.m0(e), m)
  +B1 = P.cp.same_f1(lp.ns(e), lp.m0(e), m)
  +Hh = Hp.H(lp.x(e), lp.st0(e), lp.L0(e), lp.rs(e), lp.fs(e), lp.chf(e))
  K.bool.and_r(Hh, Nat.is_le(List.length(&2, Hp.Rt, lp.rs(e)), 64n), K.bool.and_r(Bool.and(A1, B1), Bool.and(Hh, Nat.is_le(List.length(&2, Hp.Rt, lp.rs(e)), 64n)), h))


# =============================================================================
# Section 2b: pairs of facts
# =============================================================================

def lp.u2(-A: Data, -B: Data, -G: Type, p: A & B, k: @+a: A -> @+b: B -> G) -> G:
  match p:
    case Tuple{+a, +b}:
      k(a, b)

def lp.u2t(-A: Data, -B: Type, -G: Type, p: A & B, k: @+a: A -> @b: B -> G) -> G:
  match p:
    case Tuple{+a, b}:
      k(a, b)

def lp.u3(-A: Data, -B: Data, -C: Data, -G: Type, p: A & (B & C), k: @+a: A -> @+b: B -> @+c: C -> G) -> G:
  lp.u2t(A, B & C, G, p, +a => bc => lp.u2(B, C, G, bc, +b => +c => k(a, b, c)))

def lp.u4(-A: Data, -B: Data, -C: Data, -D: Data, -G: Type, p: A & (B & (C & D)),
  k: @+a: A -> @+b: B -> @+c: C -> @+d: D -> G) -> G:
  lp.u2t(A, B & (C & D), G, p, +a => bcd => lp.u3(B, C, D, G, bcd, +b => +c => +d => k(a, b, c, d)))

# =============================================================================
# Section 3: pieces, their sources and their copies; the node law's type
# =============================================================================

# tuples of reads, so that a fact on several reads is one equation
type lp.T2 is Data:
  lp.T2{a: Maybe<&2, Bk.Term>, b: Bool}

type lp.T3 is Data:
  lp.T3{a: Bool, b: Maybe<&2, Bk.Term>, c: Maybe<&2, Bk.Term>}

type lp.T4 is Data:
  lp.T4{a: Bool, b: Maybe<&2, Bk.Term>, c: Maybe<&2, Bk.Term>, d: Bool}

type lp.KP is Data:
  lp.KP{a: U32, b: List<&2, U32>}

# a piece of the source that the loop copies into one new cell: a term, or
# the auxiliary pair of a Mat/Eql/Rwt (its tag and its two subterms)
type lp.Pc is Data:
  lp.Pc.t{u: Bk.Term}
  lp.Pc.a{tg: U32, a: Bk.Term, b: Bk.Term}

# the most new cells that a piece's copy makes
def lp.tc(P: lp.Pc) -> Nat:
  match P:
    case lp.Pc.t{u}:
      P.cp.tcells(u)
    case lp.Pc.a{_, a, b}:
      1n+Nat.add(P.cp.tcells(a), P.cp.tcells(b))

# the source depth of the output depth cj
def lp.D(+e: lp.E, +cj: Nat) -> Nat:
  Nat.add(cj, lp.d0(e))

# the binders above the field k of a cell of the tag (as a number), by cases
# (Tbl.bind, so that each tag's case computes)
def lp.bk(tag: Nat, k: Nat) -> Nat:
  match tag k:
    case 3n 3n:
      1n
    case 6n 3n:
      1n
    case 7n 2n:
      1n
    case 9n 3n:
      1n
    case 24n 2n:
      2n
    case _ _:
      0n

# d under b more binders
def lp.dk(b: Nat, +d: Nat) -> Nat:
  match b:
    case 0n:
      d
    case 1n+c:
      1n+lp.dk(c, d)

# an auxiliary pair cell's tag (T.pair or T.rwt_pf)
def lp.axt(+tg: U32) -> Bool:
  U32.is_eq(tg, 23) || U32.is_eq(tg, 24)

def lp.k.axt_lt(+tg: U32, +h: {lp.axt(tg) == True{} : Bool}) -> {U32.is_lt(tg, 25) == True{} : Bool}:
  P.cp.or_elim(U32.is_eq(tg, 23), U32.is_eq(tg, 24), {U32.is_lt(tg, 25) == True{} : Bool}, h,
    h23 => (%Equal.sym(U32, tg, 23, P.cp.u32_is_eq_ok(tg, 23, h23)) : {U32.is_lt(_, 25) == True{} : Bool}; {==}),
    h24 => (%Equal.sym(U32, tg, 24, P.cp.u32_is_eq_ok(tg, 24, h24)) : {U32.is_lt(_, 25) == True{} : Bool}; {==}))

def lp.k.axt_bk3(+tg: U32, +h: {lp.axt(tg) == True{} : Bool}) -> {lp.bk(U32.to_nat(tg), 3n) == 0n : Nat}:
  P.cp.or_elim(U32.is_eq(tg, 23), U32.is_eq(tg, 24), {lp.bk(U32.to_nat(tg), 3n) == 0n : Nat}, h,
    h23 => (%Equal.sym(U32, tg, 23, P.cp.u32_is_eq_ok(tg, 23, h23)) : {lp.bk(U32.to_nat(_), 3n) == 0n : Nat}; {==}),
    h24 => (%Equal.sym(U32, tg, 24, P.cp.u32_is_eq_ok(tg, 24, h24)) : {lp.bk(U32.to_nat(_), 3n) == 0n : Nat}; {==}))

# the cell s holds the piece P in the cells at the call, read g levels deep,
# at the output depth cj
def lp.Src(+e: lp.E, P: lp.Pc, g: Nat, +s: U32, +cj: Nat) -> Data:
  match P:
    case lp.Pc.t{u}:
      {Hp.V.tm(g, lp.x(e), lp.m0(e), s, lp.D(e, cj)) == Some{u} : Maybe<&2, Bk.Term>}
    case lp.Pc.a{tg, a, b}:
      match g:
        case 0n:
          {True{} == False{} : Bool}
        case 1n+f:
          {lp.T3{Bool.and(Hp.V.aux.chk(lp.m0(e), s, tg), lp.axt(tg)), Hp.V.tm(f, lp.x(e), lp.m0(e), Hp.Fd(2n, lp.m0(e), s), lp.D(e, lp.dk(lp.bk(U32.to_nat(tg), 2n), cj))),
            Hp.V.tm(f, lp.x(e), lp.m0(e), Hp.Fd(3n, lp.m0(e), s), lp.D(e, cj))} == lp.T3{True{}, Some{a}, Some{b}} : lp.T3}

# the cell o of the cells m holds the copy of the piece P, read G levels deep,
# at the depth cj
def lp.Out(+e: lp.E, P: lp.Pc, G: Nat, +o: U32, +cj: Nat, +m: Cr.Cir.Cells) -> Data:
  match P:
    case lp.Pc.t{u}:
      {lp.T2{Hp.V.tm(G, lp.x(e), m, o, cj), Hp.V.rc(G, m, o, cj)} == lp.T2{Some{lp.out(e, u, cj)}, True{}} : lp.T2}
    case lp.Pc.a{tg, a, b}:
      match G:
        case 0n:
          {True{} == False{} : Bool}
        case 1n+F:
          {lp.T4{Hp.V.aux.chk(m, o, tg), Hp.V.tm(F, lp.x(e), m, Hp.Fd(2n, m, o), lp.dk(lp.bk(U32.to_nat(tg), 2n), cj)),
            Hp.V.tm(F, lp.x(e), m, Hp.Fd(3n, m, o), cj), Hp.V.rc(1n+F, m, o, cj)} ==
            lp.T4{True{}, Some{lp.out(e, a, lp.dk(lp.bk(U32.to_nat(tg), 2n), cj))}, Some{lp.out(e, b, cj)}, True{}} : lp.T4}

# a cell that a copy's read may visit: one of the copy's, one at the call, or
# a STATIC one of the image
def lp.InW(+e: lp.E, +nw: List<&2, U32>, +z: U32) -> Bool:
  K.Mem(lp.Lx(e, nw), z) || Hp.V.img(lp.x(e), lp.m0(e), z)

def lp.AllW(cs: List<&2, U32>, +e: lp.E, +nw: List<&2, U32>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{z, rest}:
      lp.InW(e, nw, z) && lp.AllW(rest, e, nw)

# the header of the new cell of the source s, with the parts td still to copy
def lp.Hd(+m0: Cr.Cir.Cells, +s: U32, +td: U32) -> U32:
  Mc.Img.header(Hp.Tg(m0, s), Hp.Qn(m0, s), Mc.F.build(), td)

# what M.todo.last gives for the cell p
def lp.TL(+m: Cr.Cir.Cells, +p: U32) -> U32:
  Bool.pick(U32, U32.is_eq(U32.and(U32.sub(Hp.Fd(1n, m, U32.add(Mc.I.table(), Hp.Tg(m, p))),
    U32.shrn(U32.and(Hp.Fd(0n, m, p), 24576), U32.to_nat(U32.and(13, 31)))), 2), 2), 3, 2)

# the binders above the field k of the cell c by the table (M.bump)
def lp.BU(+m: Cr.Cir.Cells, +c: U32, +k: U32) -> U32:
  U32.and(U32.shrn(Hp.Fd(2n, m, U32.add(Mc.I.table(), Hp.Tg(m, c))),
    U32.to_nat(U32.and(U32.shln(U32.sub(k, 2), U32.to_nat(U32.and(1, 31))), 31))), 3)

# the binders above the field that the BUILD cell p copied last (what the
# loop subtracts from the depth when it returns to p)
def lp.BL(+m: Cr.Cir.Cells, +p: U32) -> U32:
  lp.BU(m, p, lp.TL(m, p))

# the state of the loop at the new cell n (register 4), of the depth cj
# (register 6)
def lp.St(+e: lp.E, +n: U32, +cj: Nat, +a5: U32, +a7: U32, +a8: U32, +a9: U32, +a11: U32, +a12: U32, +a13: U32,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32) -> Cr.Cir.State:
  lp.S(e, lp.R(e, n, a5, U32.from_nat(cj), a7, a8, a9, a11, a12, a13), m, fr, nx, pg)

# what M.todo.last gives for a cell of the header h, by the table's masks
def lp.TLh(+h: U32) -> U32:
  Bool.pick(U32, U32.is_eq(U32.and(U32.sub(Hs.Tbl.mask(U32.and(h, 63)), U32.shrn(U32.and(h, 24576), 13n)), 2), 2), 3, 2)

# the binders above the field that a cell of the header h copied last
def lp.BLh(+h: U32) -> U32:
  U32.from_nat(Hs.Tbl.bind(U32.and(h, 63), U32.to_nat(lp.TLh(h))))

# the depth cjp of the parent p, from the depth cj of its field, on any later
# heap that keeps p
def lp.PB(+e: lp.E, +p: U32, +cj: Nat, +cjp: Nat, +nw0: List<&2, U32>, +m: Cr.Cir.Cells) -> Type:
  @+m2: Cr.Cir.Cells -> @+ha: {Hp.Agree(lp.LA(e, nw0), m, m2) == True{} : Bool} ->
  @+hio: {Hp.ImgOK(lp.x(e), m2) == True{} : Bool} ->
  {U32.sub(U32.from_nat(cj), lp.BL(m2, p)) == U32.from_nat(cjp) : U32} & {U32.is_lt(Hp.Tg(m2, p), 25) == True{} : Bool}

# what the loop gives once the new cell n, of the parent p, holds the copy of
# the piece P: the loop runs on from p (at the depth cjp) to the end
def lp.KT(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat, P: lp.Pc, +n: U32, +p: U32, +cj: Nat, +cjp: Nat,
  +m: Cr.Cir.Cells, +nw0: List<&2, U32>, +rsv: Nat) -> Type:
  @+m2: Cr.Cir.Cells -> @+fr2: U32 -> @+nx2: U32 -> @+pg2: U32 -> @+Ns: List<&2, U32> ->
  @+b5: U32 -> @+b7: U32 -> @+b8: U32 -> @+b9: U32 -> @+b11: U32 -> @+b12: U32 -> @+b13: U32 ->
  @+hgi2: {lp.GI(e, m2, fr2, nx2, pg2, List.append(&2, U32, Ns, Con{n, nw0})) == True{} : Bool} ->
  @+hgd2: lp.GD(e, m2) ->
  @+hfr: {Hp.Agree(lp.LA(e, nw0), m, m2) == True{} : Bool} ->
  @+hout: lp.Out(e, P, Nat.add(g, lp.N0(e)), n, cj, m2) ->
  @+hf1s: P.cp.SameF1(lp.LN(e, nw0), m, m2) ->
  @+hw: {lp.AllW(Hp.V.cells(Nat.add(g, lp.N0(e)), m2, n), e, Con{n, Ns}) == True{} : Bool} ->
  @+hcv: {HpC.cnt.sub(Con{n, Ns}, Hp.V.cells(Nat.add(g, lp.N0(e)), m2, n)) == True{} : Bool} ->
  @+hbud2: {Nat.is_le(Nat.add(List.length(&2, U32, List.append(&2, U32, Ns, Con{n, nw0})), rsv), P.cp.tcells(lp.t(e))) == True{} : Bool} ->
  lp.TW(funcs, e, lp.St(e, p, cjp, b5, b7, b8, b9, b11, b12, b13, m2, fr2, nx2, pg2))

# the node law: from the state where n is the new cell of the source s that
# holds the piece P, read g levels deep, the loop copies P into n and returns
# to n's parent p
def lp.NT(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, g: Nat) -> Type:
  @+P: lp.Pc -> @+s: U32 -> @+n: U32 -> @+p: U32 -> @+cj: Nat -> @+cjp: Nat ->
  @+m: Cr.Cir.Cells -> @+fr: U32 -> @+nx: U32 -> @+pg: U32 -> @+nw0: List<&2, U32> -> @+rsv: Nat ->
  @+a5: U32 -> @+a7: U32 -> @+a8: U32 -> @+a9: U32 -> @+a11: U32 -> @+a12: U32 -> @+a13: U32 ->
  @+hgi: {lp.GI(e, m, fr, nx, pg, Con{n, nw0}) == True{} : Bool} ->
  @+hgd: lp.GD(e, m) ->
  @+hsrc: lp.Src(e, P, g, s, cj) ->
  @+hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool} ->
  @+hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool} ->
  @+hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool} ->
  @+hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) : U32} ->
  @+hf1: {Hp.Fd(1n, m, n) == p : U32} ->
  @+hf2: {Hp.Fd(2n, m, n) == Hp.Fd(2n, lp.m0(e), s) : U32} ->
  @+hf3: {Hp.Fd(3n, m, n) == Hp.Fd(3n, lp.m0(e), s) : U32} ->
  @+hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool} ->
  @hpb: lp.PB(e, p, cj, cjp, nw0, m) ->
  @+hcj: {Nat.is_le(Nat.add(cj, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool} ->
  @+hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw0), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool} ->
  @k: lp.KT(funcs, e, g, P, n, p, cj, cjp, m, nw0, rsv) ->
  lp.TW(funcs, e, lp.St(e, n, cj, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg))

# =============================================================================
# Section 4: the copy of a node's read, part by part
# =============================================================================

def lp.mk2o(+E0: lp.E, k: Bk.Term -> Bk.Term -> Bk.Term, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  +s1: Maybe<&2, Bk.Term>, +s2: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat, +d1: Nat, +d2: Nat,
  hc: @a: Bk.Term -> @b: Bk.Term -> {lp.out(E0, k(a, b), d) == k(lp.out(E0, a, d1), lp.out(E0, b, d2)) : Bk.Term},
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {s1 == Some{lp.out(E0, a, d1)} : Maybe<&2, Bk.Term>},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {s2 == Some{lp.out(E0, b, d2)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk2(k, r1, r2) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk2(k, s1, s2) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>}:
  match r1 r2:
    case Some{+a} Some{+b}:
      +et = P.cp.some_eq(Bk.Term, k(a, b), t, e)
      %et : {Hp.V.mk2(k, s1, s2) == Some{lp.out(E0, _, d)} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bk.Term, lp.out(E0, k(a, b), d), k(lp.out(E0, a, d1), lp.out(E0, b, d2)), hc(a, b)) :
        {Hp.V.mk2(k, s1, s2) == Some{_} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s1, Some{lp.out(E0, a, d1)}, ih1(a, {==})) :
        {Hp.V.mk2(k, _, s2) == Some{k(lp.out(E0, a, d1), lp.out(E0, b, d2))} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s2, Some{lp.out(E0, b, d2)}, ih2(b, {==})) :
        {Hp.V.mk2(k, Some{lp.out(E0, a, d1)}, _) == Some{k(lp.out(E0, a, d1), lp.out(E0, b, d2))} : Maybe<&2, Bk.Term>}
      {==}
    case None{} _:
      P.cp.none_ne_some(Bk.Term, {Hp.V.mk2(k, s1, s2) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{}:
      P.cp.none_ne_some(Bk.Term, {Hp.V.mk2(k, s1, s2) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>}, t, e)

def lp.mk1o(+E0: lp.E, k: Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, +s: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat, +d1: Nat,
  hc: @a: Bk.Term -> {lp.out(E0, k(a), d) == k(lp.out(E0, a, d1)) : Bk.Term},
  ih: @a: Bk.Term -> {r == Some{a} : Maybe<&2, Bk.Term>} -> {s == Some{lp.out(E0, a, d1)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk1(k, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk1(k, s) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+a}:
      +et = P.cp.some_eq(Bk.Term, k(a), t, e)
      %et : {Hp.V.mk1(k, s) == Some{lp.out(E0, _, d)} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bk.Term, lp.out(E0, k(a), d), k(lp.out(E0, a, d1)), hc(a)) : {Hp.V.mk1(k, s) == Some{_} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s, Some{lp.out(E0, a, d1)}, ih(a, {==})) : {Hp.V.mk1(k, _) == Some{k(lp.out(E0, a, d1))} : Maybe<&2, Bk.Term>}
      {==}
    case None{}:
      P.cp.none_ne_some(Bk.Term, {Hp.V.mk1(k, s) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>}, t, e)

def lp.auxo(+E0: lp.E, +m: Cr.Cir.Cells, +p: U32, +tg: U32, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  +s1: Maybe<&2, Bk.Term>, +s2: Maybe<&2, Bk.Term>,
  k: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat, +d1: Nat, +d2: Nat,
  hk: @a: Bk.Term -> @b: Bk.Term -> {k(a, b) == Some{t} : Maybe<&2, Bk.Term>} ->
    {k(lp.out(E0, a, d1), lp.out(E0, b, d2)) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>},
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {s1 == Some{lp.out(E0, a, d1)} : Maybe<&2, Bk.Term>},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {s2 == Some{lp.out(E0, b, d2)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.aux(m, p, tg, r1, r2, k) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.aux(m, p, tg, s1, s2, k) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>}:
  match r1 r2:
    case Some{+a} Some{+b}:
      K.bool.case(Hp.V.aux.chk(m, p, tg),
        {Hp.V.aux(m, p, tg, s1, s2, k) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>},
        ht => (
          +ek = {(%ht : {Bool.pick(Maybe<&2, Bk.Term>, _, k(a, b), None{}) == Some{t} : Maybe<&2, Bk.Term>}; e) : {k(a, b) == Some{t} : Maybe<&2, Bk.Term>}}
          %Equal.sym(Maybe<&2, Bk.Term>, s1, Some{lp.out(E0, a, d1)}, ih1(a, {==})) :
            {Hp.V.aux(m, p, tg, _, s2, k) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>}
          %Equal.sym(Maybe<&2, Bk.Term>, s2, Some{lp.out(E0, b, d2)}, ih2(b, {==})) :
            {Hp.V.aux(m, p, tg, Some{lp.out(E0, a, d1)}, _, k) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>}
          %Equal.sym(Bool, Hp.V.aux.chk(m, p, tg), True{}, ht) :
            {Bool.pick(Maybe<&2, Bk.Term>, _, k(lp.out(E0, a, d1), lp.out(E0, b, d2)), None{}) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>}
          hk(a, b, ek)),
        hf => P.cp.none_ne_some(Bk.Term, {Hp.V.aux(m, p, tg, s1, s2, k) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>}, t,
          (%hf : {Bool.pick(Maybe<&2, Bk.Term>, _, k(a, b), None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)))
    case None{} _:
      P.cp.none_ne_some(Bk.Term, {Hp.V.aux(m, p, tg, s1, s2, k) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{}:
      P.cp.none_ne_some(Bk.Term, {Hp.V.aux(m, p, tg, s1, s2, k) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>}, t, e)

def lp.bindo(+E0: lp.E, r: Maybe<&2, Bk.Term>, +s: Maybe<&2, Bk.Term>,
  k1: Bk.Term -> Maybe<&2, Bk.Term>, k2: Bk.Term -> Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat, +d1: Nat,
  ih: @+a: Bk.Term -> @+e1: {r == Some{a} : Maybe<&2, Bk.Term>} -> {s == Some{lp.out(E0, a, d1)} : Maybe<&2, Bk.Term>},
  hk: @+a: Bk.Term -> @+e2: {k1(a) == Some{t} : Maybe<&2, Bk.Term>} -> {k2(lp.out(E0, a, d1)) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.bind(r, k1) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.bind(s, k2) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+a}:
      %Equal.sym(Maybe<&2, Bk.Term>, s, Some{lp.out(E0, a, d1)}, ih(a, {==})) :
        {Hp.V.bind(_, k2) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>}
      hk(a, e)
    case None{}:
      P.cp.none_ne_some(Bk.Term, {Hp.V.bind(s, k2) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>}, t, e)

def lp.vmato(+E0: lp.E, n: Maybe<&2, List<&2, Word(8n)>>, +a: Bk.Term, +b: Bk.Term, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.mat(n, Some{a}, Some{b}) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mat(n, Some{lp.out(E0, a, d)}, Some{lp.out(E0, b, d)}) == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>}:
  match n:
    case Some{+k}:
      +et = P.cp.some_eq(Bk.Term, Bk.Term.Mat{k, a, b}, t, e)
      %et : {Some{Bk.Term.Mat{k, lp.out(E0, a, d), lp.out(E0, b, d)}} == Some{lp.out(E0, _, d)} : Maybe<&2, Bk.Term>}
      {==}
    case None{}:
      P.cp.none_ne_some(Bk.Term, {None{} == Some{lp.out(E0, t, d)} : Maybe<&2, Bk.Term>}, t, e)

# an auxiliary pair read: its copy, from its parts' copies
def lp.auxs(+E0: lp.E, +ps: U32, +po: U32, +mo: Cr.Cir.Cells, +tgA: U32, +cj: Nat, +d1: Nat,
  r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>, +s1: Maybe<&2, Bk.Term>, +s2: Maybe<&2, Bk.Term>,
  k: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>, ko: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>, +t: Bk.Term, +o: Bk.Term,
  hk: @+a: Bk.Term -> @+b: Bk.Term -> @+ek: {k(a, b) == Some{t} : Maybe<&2, Bk.Term>} ->
    {ko(lp.out(E0, a, d1), lp.out(E0, b, cj)) == Some{o} : Maybe<&2, Bk.Term>},
  iha: @+a: Bk.Term -> @+b: Bk.Term -> @+e1: {r1 == Some{a} : Maybe<&2, Bk.Term>} -> @+e2: {r2 == Some{b} : Maybe<&2, Bk.Term>} ->
    @+hc: {Hp.V.aux.chk(lp.m0(E0), ps, tgA) == True{} : Bool} ->
    ({Hp.V.aux.chk(mo, po, tgA) == True{} : Bool} & ({s1 == Some{lp.out(E0, a, d1)} : Maybe<&2, Bk.Term>} & {s2 == Some{lp.out(E0, b, cj)} : Maybe<&2, Bk.Term>})),
  +e: {Hp.V.aux(lp.m0(E0), ps, tgA, r1, r2, k) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.aux(mo, po, tgA, s1, s2, ko) == Some{o} : Maybe<&2, Bk.Term>}:
  match r1 r2:
    case Some{+a} Some{+b}:
      K.bool.case(Hp.V.aux.chk(lp.m0(E0), ps, tgA),
        {Hp.V.aux(mo, po, tgA, s1, s2, ko) == Some{o} : Maybe<&2, Bk.Term>},
        hc => (
          +ek = {(%hc : {Bool.pick(Maybe<&2, Bk.Term>, _, k(a, b), None{}) == Some{t} : Maybe<&2, Bk.Term>}; e) : {k(a, b) == Some{t} : Maybe<&2, Bk.Term>}}
          lp.u3({Hp.V.aux.chk(mo, po, tgA) == True{} : Bool}, {s1 == Some{lp.out(E0, a, d1)} : Maybe<&2, Bk.Term>}, {s2 == Some{lp.out(E0, b, cj)} : Maybe<&2, Bk.Term>},
            {Hp.V.aux(mo, po, tgA, s1, s2, ko) == Some{o} : Maybe<&2, Bk.Term>}, iha(a, b, {==}, {==}, hc),
            hco => es1 => es2 => (
              %Equal.sym(Maybe<&2, Bk.Term>, s1, Some{lp.out(E0, a, d1)}, es1) :
                {Hp.V.aux(mo, po, tgA, _, s2, ko) == Some{o} : Maybe<&2, Bk.Term>}
              %Equal.sym(Maybe<&2, Bk.Term>, s2, Some{lp.out(E0, b, cj)}, es2) :
                {Hp.V.aux(mo, po, tgA, Some{lp.out(E0, a, d1)}, _, ko) == Some{o} : Maybe<&2, Bk.Term>}
              %Equal.sym(Bool, Hp.V.aux.chk(mo, po, tgA), True{}, hco) :
                {Bool.pick(Maybe<&2, Bk.Term>, _, ko(lp.out(E0, a, d1), lp.out(E0, b, cj)), None{}) == Some{o} : Maybe<&2, Bk.Term>}
              hk(a, b, ek)))),
        hf => P.cp.none_ne_some(Bk.Term, {Hp.V.aux(mo, po, tgA, s1, s2, ko) == Some{o} : Maybe<&2, Bk.Term>}, t,
          (%hf : {Bool.pick(Maybe<&2, Bk.Term>, _, k(a, b), None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)))
    case None{} _:
      P.cp.none_ne_some(Bk.Term, {Hp.V.aux(mo, po, tgA, s1, s2, ko) == Some{o} : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{}:
      P.cp.none_ne_some(Bk.Term, {Hp.V.aux(mo, po, tgA, s1, s2, ko) == Some{o} : Maybe<&2, Bk.Term>}, t, e)

# the copy of a node's read (the source s, at the source depth of cj), by its
# tag, from its parts' copies: the new cell n of mo reads as its copy at cj
def lp.vb0(tag: Nat, +E0: lp.E, +f: Nat, +F: Nat, +s: U32, +mo: Cr.Cir.Cells, +n: U32, +cj: Nat, +q: Bk.Quan, +u: Bk.Term,
  +etg: {U32.to_nat(Hp.Tg(lp.m0(E0), s)) == tag : Nat},
  e2: @+h14: {tag == 14n : Nat} -> {Hp.Fd(2n, mo, n) == Hp.Fd(2n, lp.m0(E0), s) : U32},
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(E0), s))) == False{} : Bool},
  ih2: @+a: Bk.Term -> @+h: {Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, lp.dk(lp.bk(tag, 2n), cj))) == Some{a} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), lp.dk(lp.bk(tag, 2n), cj)) == Some{lp.out(E0, a, lp.dk(lp.bk(tag, 2n), cj))} : Maybe<&2, Bk.Term>},
  ih3: @+a: Bk.Term -> @+h: {Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), lp.D(E0, lp.dk(lp.bk(tag, 3n), cj))) == Some{a} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), lp.dk(lp.bk(tag, 3n), cj)) == Some{lp.out(E0, a, lp.dk(lp.bk(tag, 3n), cj))} : Maybe<&2, Bk.Term>},
  iha: @+tgA: U32 -> @+a: Bk.Term -> @+b: Bk.Term -> @+e1: {Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, lp.dk(lp.bk(U32.to_nat(tgA), 2n), cj))) == Some{a} : Maybe<&2, Bk.Term>} ->
    @+e2: {Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)) == Some{b} : Maybe<&2, Bk.Term>} -> @+hc: {Hp.V.aux.chk(lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), tgA) == True{} : Bool} ->
    ({Hp.V.aux.chk(mo, Hp.Fd(3n, mo, n), tgA) == True{} : Bool} & ({Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), lp.dk(lp.bk(U32.to_nat(tgA), 2n), cj)) == Some{lp.out(E0, a, lp.dk(lp.bk(U32.to_nat(tgA), 2n), cj))} : Maybe<&2, Bk.Term>} & {Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), cj) == Some{lp.out(E0, b, cj)} : Maybe<&2, Bk.Term>})),
  +eb: {Hp.V.build(tag, lp.x(E0), lp.m0(E0), s, lp.D(E0, cj), q, e => Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), e), e => Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), e), tg => e1 => e2 => k => Hp.V.aux(lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), tg, Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), e1), Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), e2), k)) == Some{u} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>}:
  match tag:
    case 0n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 0, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 1n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 1, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 2n:
      lp.mk2o(E0, a => b => Bk.Term.Ann{a, b}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), lp.D(E0, cj)),
        Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), cj), u, cj, cj, cj,
        a => b => {==}, a => ev => ih2(a, ev), b => ev => ih3(b, ev), eb)
    case 3n:
      lp.mk2o(E0, a => b => Bk.Term.Let{q, a, b}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), 1n+lp.D(E0, cj)),
        Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), 1n+cj), u, cj, cj, 1n+cj,
        a => b => {==}, a => ev => ih2(a, ev), b => ev => ih3(b, ev), eb)
    case 4n:
      lp.mk1o(E0, a => Bk.Term.Typ{a}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), u, cj, cj,
        a => {==}, a => ev => ih2(a, ev), eb)
    case 5n:
      lp.mk2o(E0, a => b => Bk.Term.Min{a, b}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), lp.D(E0, cj)),
        Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), cj), u, cj, cj, cj,
        a => b => {==}, a => ev => ih2(a, ev), b => ev => ih3(b, ev), eb)
    case 6n:
      lp.mk2o(E0, a => b => Bk.Term.All{q, a, b}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), 1n+lp.D(E0, cj)),
        Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), 1n+cj), u, cj, cj, 1n+cj,
        a => b => {==}, a => ev => ih2(a, ev), b => ev => ih3(b, ev), eb)
    case 7n:
      lp.mk1o(E0, a => Bk.Term.Lam{q, a}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), 1n+lp.D(E0, cj)), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), 1n+cj), u, cj, 1n+cj,
        a => {==}, a => ev => ih2(a, ev), eb)
    case 8n:
      lp.mk2o(E0, a => b => Bk.Term.App{q, a, b}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), lp.D(E0, cj)),
        Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), cj), u, cj, cj, cj,
        a => b => {==}, a => ev => ih2(a, ev), b => ev => ih3(b, ev), eb)
    case 9n:
      lp.mk2o(E0, a => b => Bk.Term.Sig{q, a, b}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), 1n+lp.D(E0, cj)),
        Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), 1n+cj), u, cj, cj, 1n+cj,
        a => b => {==}, a => ev => ih2(a, ev), b => ev => ih3(b, ev), eb)
    case 10n:
      lp.mk2o(E0, a => b => Bk.Term.Tup{q, a, b}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), lp.D(E0, cj)),
        Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), cj), u, cj, cj, cj,
        a => b => {==}, a => ev => ih2(a, ev), b => ev => ih3(b, ev), eb)
    case 11n:
      lp.mk1o(E0, a => Bk.Term.Prj{a}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), u, cj, cj,
        a => {==}, a => ev => ih2(a, ev), eb)
    case 12n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 12, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 13n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 13, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 14n:
      %Equal.sym(U32, Hp.Fd(2n, mo, n), Hp.Fd(2n, lp.m0(E0), s), e2({==})) : {Hp.V.aux(mo, Hp.Fd(3n, mo, n), Mc.T.pair(), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), cj), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), cj),
        h => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(lp.x(E0)), _), Some{h}, Some{ml})) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>}
      lp.auxs(E0, Hp.Fd(3n, lp.m0(E0), s), Hp.Fd(3n, mo, n), mo, Mc.T.pair(), cj, cj, Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)), Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), cj), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), cj),
        h => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(lp.x(E0)), Hp.Fd(2n, lp.m0(E0), s)), Some{h}, Some{ml}), h => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(lp.x(E0)), Hp.Fd(2n, lp.m0(E0), s)), Some{h}, Some{ml}), u, lp.out(E0, u, cj),
        h => ml => ek => lp.vmato(E0, Hp.V.name(Hp.Cx.ks(lp.x(E0)), Hp.Fd(2n, lp.m0(E0), s)), h, ml, u, cj, ek),
        a => b => e1 => e2 => hc => iha(Mc.T.pair(), a, b, e1, e2, hc), eb)
    case 15n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 15, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 16n:
      lp.bindo(E0, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj),
        a => Hp.V.aux(lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), Mc.T.pair(), Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)), Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)), b => w => Some{Bk.Term.Eql{a, b, w}}),
        a => Hp.V.aux(mo, Hp.Fd(3n, mo, n), Mc.T.pair(), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), cj), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), cj), b => w => Some{Bk.Term.Eql{a, b, w}}),
        u, cj, cj, a => ev => ih2(a, ev),
        a => ea => lp.auxs(E0, Hp.Fd(3n, lp.m0(E0), s), Hp.Fd(3n, mo, n), mo, Mc.T.pair(), cj, cj, Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)), Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), cj), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), cj),
          b => w => Some{Bk.Term.Eql{a, b, w}}, b => w => Some{Bk.Term.Eql{lp.out(E0, a, cj), b, w}}, u, lp.out(E0, u, cj),
          b => w => ek => (%P.cp.some_eq(Bk.Term, Bk.Term.Eql{a, b, w}, u, ek) :
            {Some{Bk.Term.Eql{lp.out(E0, a, cj), lp.out(E0, b, cj), lp.out(E0, w, cj)}} == Some{lp.out(E0, _, cj)} : Maybe<&2, Bk.Term>}; {==}),
          b => w => e1 => e2 => hc => iha(Mc.T.pair(), b, w, e1, e2, hc), ea), eb)
    case 17n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 17, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 18n:
      lp.bindo(E0, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj),
        a => Hp.V.aux(lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), Mc.T.rwt_pf(), Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), 2n+lp.D(E0, cj)), Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)), b => w => Some{Bk.Term.Rwt{a, b, w}}),
        a => Hp.V.aux(mo, Hp.Fd(3n, mo, n), Mc.T.rwt_pf(), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), 2n+cj), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), cj), b => w => Some{Bk.Term.Rwt{a, b, w}}),
        u, cj, cj, a => ev => ih2(a, ev),
        a => ea => lp.auxs(E0, Hp.Fd(3n, lp.m0(E0), s), Hp.Fd(3n, mo, n), mo, Mc.T.rwt_pf(), cj, 2n+cj, Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), 2n+lp.D(E0, cj)), Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), 2n+cj), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), cj),
          b => w => Some{Bk.Term.Rwt{a, b, w}}, b => w => Some{Bk.Term.Rwt{lp.out(E0, a, cj), b, w}}, u, lp.out(E0, u, cj),
          b => w => ek => (%P.cp.some_eq(Bk.Term, Bk.Term.Rwt{a, b, w}, u, ek) :
            {Some{Bk.Term.Rwt{lp.out(E0, a, cj), lp.out(E0, b, 2n+cj), lp.out(E0, w, cj)}} == Some{lp.out(E0, _, cj)} : Maybe<&2, Bk.Term>}; {==}),
          b => w => e1 => e2 => hc => iha(Mc.T.rwt_pf(), b, w, e1, e2, hc), ea), eb)
    case 19n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 19, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 20n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 20, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 21n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 21, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 22n:
      lp.mk2o(E0, h => tl => Hp.V.con(h, tl), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), lp.D(E0, cj)),
        Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), cj), u, cj, cj, cj,
        a => b => {==}, a => ev => ih2(a, ev), b => ev => ih3(b, ev), eb)
    case 23n+_:
      P.cp.none_ne_some(Bk.Term, {Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>}, u, eb)

# =============================================================================
# Section 5: the laws of one field, of a finish, of a node; the whole loop
# =============================================================================

# the other field
def lp.ko(k: Nat) -> Nat:
  match k:
    case 2n:
      3n
    case _:
      2n

# the todo bit of the field k (M.todo.bit)
def lp.tb(k: Nat) -> U32:
  match k:
    case 2n:
      8192
    case _:
      16384

# what M.todo.first gives for the header h
def lp.tf(+h: U32) -> U32:
  Bool.pick(U32, U32.is_ne(U32.and(h, 8192), 0), 2, 3)

# what the loop gives once the field k of the cell n holds the copy o of the
# piece P (its new cells Ns): the loop runs on from n
def lp.KF(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat, +P: lp.Pc, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +A: List<&2, U32>, +B: List<&2, U32>, +nw: List<&2, U32>, +rsv: Nat) -> Type:
  @+m2: Cr.Cir.Cells -> @+fr2: U32 -> @+nx2: U32 -> @+pg2: U32 -> @+Ns: List<&2, U32> -> @+o: U32 ->
  @+b5: U32 -> @+b7: U32 -> @+b8: U32 -> @+b9: U32 -> @+b11: U32 -> @+b12: U32 -> @+b13: U32 ->
  @+hgi2: {lp.GI(e, m2, fr2, nx2, pg2, List.append(&2, U32, Ns, nw)) == True{} : Bool} ->
  @+hgd2: lp.GD(e, m2) ->
  @+hA: {Hp.Agree(A, m, m2) == True{} : Bool} ->
  @+hB: {Hp.Agree(B, m, m2) == True{} : Bool} ->
  @+hf1s: P.cp.SameF1(lp.LN(e, nw), m, m2) ->
  @+h0: {Hp.Fd(0n, m2, n) == U32.sub(Hp.Fd(0n, m, n), lp.tb(k)) : U32} ->
  @+hk2: {Hp.Fd(k, m2, n) == o : U32} ->
  @+hko: {Hp.Fd(lp.ko(k), m2, n) == Hp.Fd(lp.ko(k), m, n) : U32} ->
  @+hout: lp.Out(e, P, Nat.add(g, lp.N0(e)), o, cjk, m2) ->
  @+hw: {lp.AllW(Hp.V.cells(Nat.add(g, lp.N0(e)), m2, o), e, Ns) == True{} : Bool} ->
  @+hcv: {HpC.cnt.sub(Ns, Hp.V.cells(Nat.add(g, lp.N0(e)), m2, o)) == True{} : Bool} ->
  @+hbud2: {Nat.is_le(Nat.add(List.length(&2, U32, List.append(&2, U32, Ns, nw)), rsv), P.cp.tcells(lp.t(e))) == True{} : Bool} ->
  lp.TW(funcs, e, lp.St(e, n, cj, b5, b7, b8, b9, b11, b12, b13, m2, fr2, nx2, pg2))

# the field law: from the state at the BUILD cell n (register 4), whose first
# field still to copy is k, which holds the source s of the piece P, the loop
# copies P into field k and runs on from n
def lp.FT(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, g: Nat) -> Type:
  @+P: lp.Pc -> @+s: U32 -> @+n: U32 -> @+k: Nat -> @+cj: Nat -> @+cjk: Nat ->
  @+m: Cr.Cir.Cells -> @+fr: U32 -> @+nx: U32 -> @+pg: U32 -> @+A: List<&2, U32> -> @+B: List<&2, U32> ->
  @+nw: List<&2, U32> -> @+rsv: Nat ->
  @+a5: U32 -> @+a7: U32 -> @+a8: U32 -> @+a9: U32 -> @+a11: U32 -> @+a12: U32 -> @+a13: U32 ->
  @+hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool} ->
  @+hgd: lp.GD(e, m) ->
  @+hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>} ->
  @+hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool} ->
  @+hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool} ->
  @+htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool} ->
  @+hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32} ->
  @+hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool} ->
  @+hfk: {Hp.Fd(k, m, n) == s : U32} ->
  @+hbk: {U32.add(U32.from_nat(cj), lp.BU(m, n, U32.from_nat(k))) == U32.from_nat(cjk) : U32} ->
  @+htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool} ->
  @+hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool} ->
  @+hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32} ->
  @+hsrc: lp.Src(e, P, g, s, cjk) ->
  @+hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool} ->
  @+hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool} ->
  @+hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool} ->
  @+hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool} ->
  @k: lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv) ->
  lp.TW(funcs, e, lp.St(e, n, cj, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg))

# the piece of the field k of a node of the tag, whose term is u
def lp.kpa(u: Bk.Term) -> lp.Pc:
  match u:
    case Bk.Term.Mat{_, h, ml}:
      lp.Pc.a{Mc.T.pair(), h, ml}
    case Bk.Term.Eql{_, b, w}:
      lp.Pc.a{Mc.T.pair(), b, w}
    case Bk.Term.Rwt{_, b, w}:
      lp.Pc.a{Mc.T.rwt_pf(), b, w}
    case w:
      lp.Pc.t{w}

def lp.kpk(r: Maybe<&2, Bk.Term>) -> lp.Pc:
  match r:
    case Some{a}:
      lp.Pc.t{a}
    case None{}:
      lp.Pc.t{Bk.Term.Efq{}}

def lp.kpc(u: Bk.Term, k: Nat) -> lp.Pc:
  match u k:
    case Bk.Term.Tup{_, _, Bk.Term.Tup{_, h, _}} 2n:
      lp.Pc.t{h}
    case Bk.Term.Tup{_, _, Bk.Term.Tup{_, _, Bk.Term.Tup{_, tl, _}}} 3n:
      lp.Pc.t{tl}
    case _ _:
      lp.Pc.t{Bk.Term.Efq{}}

def lp.kp(tag: Nat, u: Bk.Term, k: Nat) -> lp.Pc:
  match tag k:
    case 14n 3n:
      lp.kpa(u)
    case 16n 3n:
      lp.kpa(u)
    case 18n 3n:
      lp.kpa(u)
    case 22n _:
      lp.kpc(u, k)
    case _ _:
      lp.kpk(Hp.V.kid(u, k))

def lp.kpP(+P: lp.Pc, tag: Nat, k: Nat) -> lp.Pc:
  match P:
    case lp.Pc.t{u}:
      lp.kp(tag, u, k)
    case lp.Pc.a{_, a, b}:
      match k:
        case 2n:
          lp.Pc.t{a}
        case _:
          lp.Pc.t{b}

# the field k of the cell n (of the source s) after the loop copied it: the
# source's, when the tag has no such pointer; else the copy of the piece Pk,
# whose new cells are Nk
def lp.Kid(z: Bool, +e: lp.E, +Pk: lp.Pc, +k: Nat, +f: Nat, +s: U32, +n: U32, +cj: Nat, +m: Cr.Cir.Cells,
  +Nk: List<&2, U32>) -> Type:
  match z:
    case True{}:
      {lp.KP{Hp.Fd(k, m, n), Nk} == lp.KP{Hp.Fd(k, lp.m0(e), s), Nil{}} : lp.KP}
    case False{}:
      (lp.Src(e, Pk, f, Hp.Fd(k, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj)) &
        (lp.Out(e, Pk, Nat.add(f, lp.N0(e)), Hp.Fd(k, m, n), lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj), m) &
          {lp.AllW(Hp.V.cells(Nat.add(f, lp.N0(e)), m, Hp.Fd(k, m, n)), e, Nk) &&
            HpC.cnt.sub(Nk, Hp.V.cells(Nat.add(f, lp.N0(e)), m, Hp.Fd(k, m, n))) == True{} : Bool}))

def lp.Kids(+e: lp.E, +P: lp.Pc, +f: Nat, +s: U32, +n: U32, +cj: Nat, +m: Cr.Cir.Cells, +N2: List<&2, U32>,
  +N3: List<&2, U32>) -> Type:
  (lp.Kid(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, f, s, n, cj, m, N2) &
    lp.Kid(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, f, s, n, cj, m, N3))

# the new cells after the fields 2 (N2) and 3 (N3) of n
def lp.N23(+n: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, N3, List.append(&2, U32, N2, Con{n, nw0}))

# the finish law: from the state at the BUILD cell n of the source s, with no
# field left to copy, the loop makes n the copy of the piece P and returns to
# n's parent p
def lp.FinT(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, f: Nat) -> Type:
  @+P: lp.Pc -> @+s: U32 -> @+n: U32 -> @+p: U32 -> @+cj: Nat -> @+cjp: Nat ->
  @+m: Cr.Cir.Cells -> @+fr: U32 -> @+nx: U32 -> @+pg: U32 -> @+nw0: List<&2, U32> -> @+N2: List<&2, U32> ->
  @+N3: List<&2, U32> -> @+rsv: Nat ->
  @+a5: U32 -> @+a7: U32 -> @+a8: U32 -> @+a9: U32 -> @+a11: U32 -> @+a12: U32 -> @+a13: U32 ->
  @+hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool} ->
  @+hgd: lp.GD(e, m) ->
  @+hsrc: lp.Src(e, P, 1n+f, s, cj) ->
  @+hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool} ->
  @+hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool} ->
  @+hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool} ->
  @+hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32} ->
  @+hf1: {Hp.Fd(1n, m, n) == p : U32} ->
  @+hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool} ->
  @hpb: lp.PB(e, p, cj, cjp, nw0, m) ->
  @hkids: lp.Kids(e, P, f, s, n, cj, m, N2, N3) ->
  @+hbud: {Nat.is_le(Nat.add(List.length(&2, U32, lp.N23(n, nw0, N2, N3)), rsv), P.cp.tcells(lp.t(e))) == True{} : Bool} ->
  @k: lp.KT(funcs, e, 1n+f, P, n, p, cj, cjp, m, nw0, rsv) ->
  lp.TW(funcs, e, lp.St(e, n, cj, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg))

# -----------------------------------------------------------------------------
# 5b: the node law from the field and finish laws
# -----------------------------------------------------------------------------

def lp.mem_hd(+z: U32, +xs: List<&2, U32>) -> {K.Mem(Con{z, xs}, z) == True{} : Bool}:
  K.bool.or_l(U32.is_eq(z, z), K.Mem(xs, z), HpV.agree.u32.eq.refl(z))

def lp.app_assoc(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>) ->
  {List.append(&2, U32, List.append(&2, U32, xs, ys), zs) == List.append(&2, U32, xs, List.append(&2, U32, ys, zs)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, List.append(&2, U32, List.append(&2, U32, rest, ys), zs),
        List.append(&2, U32, rest, List.append(&2, U32, ys, zs)), lp.app_assoc(rest, ys, zs))

# the parts of a node's copy at most a piece's
def lp.tcz(z: Bool, +P: lp.Pc) -> Nat:
  match z:
    case True{}:
      0n
    case False{}:
      lp.tc(P)

def lp.src0(-G: Type, +e: lp.E, +P: lp.Pc, +s: U32, +cj: Nat, +hsrc: lp.Src(e, P, 0n, s, cj)) -> G:
  match P:
    case lp.Pc.t{u}:
      P.cp.none_ne_some(Bk.Term, G, u, hsrc)
    case lp.Pc.a{_, _, _}:
      K.bool.tf(G, hsrc)

# the kid of a node's source: its piece, read one level less deep
def lp.dk_add(+b: Nat, +d: Nat) -> {lp.dk(b, d) == Nat.add(b, d) : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+c:
      Equal.cong(Nat, Nat, v => 1n+v, lp.dk(c, d), Nat.add(c, d), lp.dk_add(c, d))

def lp.bk_le(+tag: Nat, +k: Nat) -> N.Le(lp.bk(tag, k), 2n):
  match tag:
    case 0n:
      match k:
        case 0n:
          Unit{}
        case 1n+k0:
          match k0:
            case 0n:
              Unit{}
            case 1n+k1:
              match k1:
                case 0n:
                  Unit{}
                case 1n+k2:
                  match k2:
                    case 0n:
                      Unit{}
                    case 1n+k3:
                      Unit{}
    case 1n+t0:
      match t0:
        case 0n:
          match k:
            case 0n:
              Unit{}
            case 1n+k0:
              match k0:
                case 0n:
                  Unit{}
                case 1n+k1:
                  match k1:
                    case 0n:
                      Unit{}
                    case 1n+k2:
                      match k2:
                        case 0n:
                          Unit{}
                        case 1n+k3:
                          Unit{}
        case 1n+t1:
          match t1:
            case 0n:
              match k:
                case 0n:
                  Unit{}
                case 1n+k0:
                  match k0:
                    case 0n:
                      Unit{}
                    case 1n+k1:
                      match k1:
                        case 0n:
                          Unit{}
                        case 1n+k2:
                          match k2:
                            case 0n:
                              Unit{}
                            case 1n+k3:
                              Unit{}
            case 1n+t2:
              match t2:
                case 0n:
                  match k:
                    case 0n:
                      Unit{}
                    case 1n+k0:
                      match k0:
                        case 0n:
                          Unit{}
                        case 1n+k1:
                          match k1:
                            case 0n:
                              Unit{}
                            case 1n+k2:
                              match k2:
                                case 0n:
                                  Unit{}
                                case 1n+k3:
                                  Unit{}
                case 1n+t3:
                  match t3:
                    case 0n:
                      match k:
                        case 0n:
                          Unit{}
                        case 1n+k0:
                          match k0:
                            case 0n:
                              Unit{}
                            case 1n+k1:
                              match k1:
                                case 0n:
                                  Unit{}
                                case 1n+k2:
                                  match k2:
                                    case 0n:
                                      Unit{}
                                    case 1n+k3:
                                      Unit{}
                    case 1n+t4:
                      match t4:
                        case 0n:
                          match k:
                            case 0n:
                              Unit{}
                            case 1n+k0:
                              match k0:
                                case 0n:
                                  Unit{}
                                case 1n+k1:
                                  match k1:
                                    case 0n:
                                      Unit{}
                                    case 1n+k2:
                                      match k2:
                                        case 0n:
                                          Unit{}
                                        case 1n+k3:
                                          Unit{}
                        case 1n+t5:
                          match t5:
                            case 0n:
                              match k:
                                case 0n:
                                  Unit{}
                                case 1n+k0:
                                  match k0:
                                    case 0n:
                                      Unit{}
                                    case 1n+k1:
                                      match k1:
                                        case 0n:
                                          Unit{}
                                        case 1n+k2:
                                          match k2:
                                            case 0n:
                                              Unit{}
                                            case 1n+k3:
                                              Unit{}
                            case 1n+t6:
                              match t6:
                                case 0n:
                                  match k:
                                    case 0n:
                                      Unit{}
                                    case 1n+k0:
                                      match k0:
                                        case 0n:
                                          Unit{}
                                        case 1n+k1:
                                          match k1:
                                            case 0n:
                                              Unit{}
                                            case 1n+k2:
                                              match k2:
                                                case 0n:
                                                  Unit{}
                                                case 1n+k3:
                                                  Unit{}
                                case 1n+t7:
                                  match t7:
                                    case 0n:
                                      match k:
                                        case 0n:
                                          Unit{}
                                        case 1n+k0:
                                          match k0:
                                            case 0n:
                                              Unit{}
                                            case 1n+k1:
                                              match k1:
                                                case 0n:
                                                  Unit{}
                                                case 1n+k2:
                                                  match k2:
                                                    case 0n:
                                                      Unit{}
                                                    case 1n+k3:
                                                      Unit{}
                                    case 1n+t8:
                                      match t8:
                                        case 0n:
                                          match k:
                                            case 0n:
                                              Unit{}
                                            case 1n+k0:
                                              match k0:
                                                case 0n:
                                                  Unit{}
                                                case 1n+k1:
                                                  match k1:
                                                    case 0n:
                                                      Unit{}
                                                    case 1n+k2:
                                                      match k2:
                                                        case 0n:
                                                          Unit{}
                                                        case 1n+k3:
                                                          Unit{}
                                        case 1n+t9:
                                          match t9:
                                            case 0n:
                                              match k:
                                                case 0n:
                                                  Unit{}
                                                case 1n+k0:
                                                  match k0:
                                                    case 0n:
                                                      Unit{}
                                                    case 1n+k1:
                                                      match k1:
                                                        case 0n:
                                                          Unit{}
                                                        case 1n+k2:
                                                          match k2:
                                                            case 0n:
                                                              Unit{}
                                                            case 1n+k3:
                                                              Unit{}
                                            case 1n+t10:
                                              match t10:
                                                case 0n:
                                                  match k:
                                                    case 0n:
                                                      Unit{}
                                                    case 1n+k0:
                                                      match k0:
                                                        case 0n:
                                                          Unit{}
                                                        case 1n+k1:
                                                          match k1:
                                                            case 0n:
                                                              Unit{}
                                                            case 1n+k2:
                                                              match k2:
                                                                case 0n:
                                                                  Unit{}
                                                                case 1n+k3:
                                                                  Unit{}
                                                case 1n+t11:
                                                  match t11:
                                                    case 0n:
                                                      match k:
                                                        case 0n:
                                                          Unit{}
                                                        case 1n+k0:
                                                          match k0:
                                                            case 0n:
                                                              Unit{}
                                                            case 1n+k1:
                                                              match k1:
                                                                case 0n:
                                                                  Unit{}
                                                                case 1n+k2:
                                                                  match k2:
                                                                    case 0n:
                                                                      Unit{}
                                                                    case 1n+k3:
                                                                      Unit{}
                                                    case 1n+t12:
                                                      match t12:
                                                        case 0n:
                                                          match k:
                                                            case 0n:
                                                              Unit{}
                                                            case 1n+k0:
                                                              match k0:
                                                                case 0n:
                                                                  Unit{}
                                                                case 1n+k1:
                                                                  match k1:
                                                                    case 0n:
                                                                      Unit{}
                                                                    case 1n+k2:
                                                                      match k2:
                                                                        case 0n:
                                                                          Unit{}
                                                                        case 1n+k3:
                                                                          Unit{}
                                                        case 1n+t13:
                                                          match t13:
                                                            case 0n:
                                                              match k:
                                                                case 0n:
                                                                  Unit{}
                                                                case 1n+k0:
                                                                  match k0:
                                                                    case 0n:
                                                                      Unit{}
                                                                    case 1n+k1:
                                                                      match k1:
                                                                        case 0n:
                                                                          Unit{}
                                                                        case 1n+k2:
                                                                          match k2:
                                                                            case 0n:
                                                                              Unit{}
                                                                            case 1n+k3:
                                                                              Unit{}
                                                            case 1n+t14:
                                                              match t14:
                                                                case 0n:
                                                                  match k:
                                                                    case 0n:
                                                                      Unit{}
                                                                    case 1n+k0:
                                                                      match k0:
                                                                        case 0n:
                                                                          Unit{}
                                                                        case 1n+k1:
                                                                          match k1:
                                                                            case 0n:
                                                                              Unit{}
                                                                            case 1n+k2:
                                                                              match k2:
                                                                                case 0n:
                                                                                  Unit{}
                                                                                case 1n+k3:
                                                                                  Unit{}
                                                                case 1n+t15:
                                                                  match t15:
                                                                    case 0n:
                                                                      match k:
                                                                        case 0n:
                                                                          Unit{}
                                                                        case 1n+k0:
                                                                          match k0:
                                                                            case 0n:
                                                                              Unit{}
                                                                            case 1n+k1:
                                                                              match k1:
                                                                                case 0n:
                                                                                  Unit{}
                                                                                case 1n+k2:
                                                                                  match k2:
                                                                                    case 0n:
                                                                                      Unit{}
                                                                                    case 1n+k3:
                                                                                      Unit{}
                                                                    case 1n+t16:
                                                                      match t16:
                                                                        case 0n:
                                                                          match k:
                                                                            case 0n:
                                                                              Unit{}
                                                                            case 1n+k0:
                                                                              match k0:
                                                                                case 0n:
                                                                                  Unit{}
                                                                                case 1n+k1:
                                                                                  match k1:
                                                                                    case 0n:
                                                                                      Unit{}
                                                                                    case 1n+k2:
                                                                                      match k2:
                                                                                        case 0n:
                                                                                          Unit{}
                                                                                        case 1n+k3:
                                                                                          Unit{}
                                                                        case 1n+t17:
                                                                          match t17:
                                                                            case 0n:
                                                                              match k:
                                                                                case 0n:
                                                                                  Unit{}
                                                                                case 1n+k0:
                                                                                  match k0:
                                                                                    case 0n:
                                                                                      Unit{}
                                                                                    case 1n+k1:
                                                                                      match k1:
                                                                                        case 0n:
                                                                                          Unit{}
                                                                                        case 1n+k2:
                                                                                          match k2:
                                                                                            case 0n:
                                                                                              Unit{}
                                                                                            case 1n+k3:
                                                                                              Unit{}
                                                                            case 1n+t18:
                                                                              match t18:
                                                                                case 0n:
                                                                                  match k:
                                                                                    case 0n:
                                                                                      Unit{}
                                                                                    case 1n+k0:
                                                                                      match k0:
                                                                                        case 0n:
                                                                                          Unit{}
                                                                                        case 1n+k1:
                                                                                          match k1:
                                                                                            case 0n:
                                                                                              Unit{}
                                                                                            case 1n+k2:
                                                                                              match k2:
                                                                                                case 0n:
                                                                                                  Unit{}
                                                                                                case 1n+k3:
                                                                                                  Unit{}
                                                                                case 1n+t19:
                                                                                  match t19:
                                                                                    case 0n:
                                                                                      match k:
                                                                                        case 0n:
                                                                                          Unit{}
                                                                                        case 1n+k0:
                                                                                          match k0:
                                                                                            case 0n:
                                                                                              Unit{}
                                                                                            case 1n+k1:
                                                                                              match k1:
                                                                                                case 0n:
                                                                                                  Unit{}
                                                                                                case 1n+k2:
                                                                                                  match k2:
                                                                                                    case 0n:
                                                                                                      Unit{}
                                                                                                    case 1n+k3:
                                                                                                      Unit{}
                                                                                    case 1n+t20:
                                                                                      match t20:
                                                                                        case 0n:
                                                                                          match k:
                                                                                            case 0n:
                                                                                              Unit{}
                                                                                            case 1n+k0:
                                                                                              match k0:
                                                                                                case 0n:
                                                                                                  Unit{}
                                                                                                case 1n+k1:
                                                                                                  match k1:
                                                                                                    case 0n:
                                                                                                      Unit{}
                                                                                                    case 1n+k2:
                                                                                                      match k2:
                                                                                                        case 0n:
                                                                                                          Unit{}
                                                                                                        case 1n+k3:
                                                                                                          Unit{}
                                                                                        case 1n+t21:
                                                                                          match t21:
                                                                                            case 0n:
                                                                                              match k:
                                                                                                case 0n:
                                                                                                  Unit{}
                                                                                                case 1n+k0:
                                                                                                  match k0:
                                                                                                    case 0n:
                                                                                                      Unit{}
                                                                                                    case 1n+k1:
                                                                                                      match k1:
                                                                                                        case 0n:
                                                                                                          Unit{}
                                                                                                        case 1n+k2:
                                                                                                          match k2:
                                                                                                            case 0n:
                                                                                                              Unit{}
                                                                                                            case 1n+k3:
                                                                                                              Unit{}
                                                                                            case 1n+t22:
                                                                                              match t22:
                                                                                                case 0n:
                                                                                                  match k:
                                                                                                    case 0n:
                                                                                                      Unit{}
                                                                                                    case 1n+k0:
                                                                                                      match k0:
                                                                                                        case 0n:
                                                                                                          Unit{}
                                                                                                        case 1n+k1:
                                                                                                          match k1:
                                                                                                            case 0n:
                                                                                                              Unit{}
                                                                                                            case 1n+k2:
                                                                                                              match k2:
                                                                                                                case 0n:
                                                                                                                  Unit{}
                                                                                                                case 1n+k3:
                                                                                                                  Unit{}
                                                                                                case 1n+t23:
                                                                                                  match t23:
                                                                                                    case 0n:
                                                                                                      match k:
                                                                                                        case 0n:
                                                                                                          Unit{}
                                                                                                        case 1n+k0:
                                                                                                          match k0:
                                                                                                            case 0n:
                                                                                                              Unit{}
                                                                                                            case 1n+k1:
                                                                                                              match k1:
                                                                                                                case 0n:
                                                                                                                  Unit{}
                                                                                                                case 1n+k2:
                                                                                                                  match k2:
                                                                                                                    case 0n:
                                                                                                                      Unit{}
                                                                                                                    case 1n+k3:
                                                                                                                      Unit{}
                                                                                                    case 1n+t24:
                                                                                                      match k:
                                                                                                        case 0n:
                                                                                                          Unit{}
                                                                                                        case 1n+k0:
                                                                                                          match k0:
                                                                                                            case 0n:
                                                                                                              Unit{}
                                                                                                            case 1n+k1:
                                                                                                              match k1:
                                                                                                                case 0n:
                                                                                                                  Unit{}
                                                                                                                case 1n+k2:
                                                                                                                  match k2:
                                                                                                                    case 0n:
                                                                                                                      Unit{}
                                                                                                                    case 1n+k3:
                                                                                                                      Unit{}

def lp.kidcj(+cj: Nat, +f: Nat, +tag: Nat, +k: Nat,
  +hcj: {Nat.is_le(Nat.add(cj, Nat.add(1n+f, 1n+f)), N.D(30n, 1n)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(lp.dk(lp.bk(tag, k), cj), Nat.add(f, f)), N.D(30n, 1n)) == True{} : Bool}:
  +b = lp.bk(tag, k)
  +ff = Nat.add(f, f)
  +L1 = N.add_mono(b, 2n, cj, cj, lp.bk_le(tag, k), N.le_refl(cj))
  +L2 = N.add_mono(Nat.add(b, cj), 2n+cj, ff, ff, L1, N.le_refl(ff))
  +L3 = N.le_rw_l(Nat.add(Nat.add(b, cj), ff), Nat.add(lp.dk(b, cj), ff), 2n+Nat.add(cj, ff),
    Equal.cong(Nat, Nat, v => Nat.add(v, ff), Nat.add(b, cj), lp.dk(b, cj), Equal.sym(Nat, lp.dk(b, cj), Nat.add(b, cj), lp.dk_add(b, cj))), L2)
  +e1 : {Nat.add(cj, Nat.add(1n+f, 1n+f)) == 2n+Nat.add(cj, ff) : Nat} =
    Equal.trans(Nat, Nat.add(cj, Nat.add(1n+f, 1n+f)), Nat.add(cj, 2n+ff), 2n+Nat.add(cj, ff),
      Equal.cong(Nat, Nat, v => Nat.add(cj, 1n+v), Nat.add(f, 1n+f), 1n+ff, N.add_succ_r(f, f)),
      Equal.trans(Nat, Nat.add(cj, 2n+ff), 1n+Nat.add(cj, 1n+ff), 2n+Nat.add(cj, ff),
        N.add_succ_r(cj, 1n+ff),
        Equal.cong(Nat, Nat, v => 1n+v, Nat.add(cj, 1n+ff), 1n+Nat.add(cj, ff), N.add_succ_r(cj, ff))))
  +L4 = N.le_rw_l(Nat.add(cj, Nat.add(1n+f, 1n+f)), 2n+Nat.add(cj, ff), N.D(30n, 1n), e1, N.toLe(Nat.add(cj, Nat.add(1n+f, 1n+f)), N.D(30n, 1n), hcj))
  HpV.view.nat.le_from_T(Nat.add(lp.dk(b, cj), ff), N.D(30n, 1n),
    N.le_trans(Nat.add(lp.dk(b, cj), ff), 2n+Nat.add(cj, ff), N.D(30n, 1n), L3, L4))

def lp.bud(+a: Nat, +tp: Nat, +r: Nat, +T: Nat, +x: Nat, +y: Nat,
  +h1: {Nat.is_le(Nat.add(a, Nat.add(tp, r)), T) == True{} : Bool},
  +h2: {Nat.is_le(1n+Nat.add(x, y), tp) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(1n+a, Nat.add(x, Nat.add(y, r))), T) == True{} : Bool}:
  +L1 = N.toLe(1n+Nat.add(x, y), tp, h2)
  +L2 = N.add_mono(1n+Nat.add(x, y), tp, r, r, L1, N.le_refl(r))
  +L3 = N.le_rw_l(1n+Nat.add(Nat.add(x, y), r), 1n+Nat.add(x, Nat.add(y, r)), Nat.add(tp, r),
    Equal.cong(Nat, Nat, v => 1n+v, Nat.add(Nat.add(x, y), r), Nat.add(x, Nat.add(y, r)), N.add_assoc(x, y, r)), L2)
  +L4 = N.add_mono(a, a, 1n+Nat.add(x, Nat.add(y, r)), Nat.add(tp, r), N.le_refl(a), L3)
  +L5 = N.le_rw_l(Nat.add(a, 1n+Nat.add(x, Nat.add(y, r))), 1n+Nat.add(a, Nat.add(x, Nat.add(y, r))), Nat.add(a, Nat.add(tp, r)),
    N.add_succ_r(a, Nat.add(x, Nat.add(y, r))), L4)
  HpV.view.nat.le_from_T(Nat.add(1n+a, Nat.add(x, Nat.add(y, r))), T,
    N.le_trans(1n+Nat.add(a, Nat.add(x, Nat.add(y, r))), Nat.add(a, Nat.add(tp, r)), T, L5, N.toLe(Nat.add(a, Nat.add(tp, r)), T, h1)))

# the masks of the table: below 4, and one without field 2 is field 3's alone
def lp.Pm(+v: U32) -> Bool:
  Bool.and(U32.is_lt(v, 4), Bool.or(Bool.not(U32.is_zero(U32.and(v, 1))), U32.is_eq(v, U32.and(v, 2))))

def lp.tbl_pm(+n: Nat) -> {lp.Pm(Cr.Cir.Cell.get(1n, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), n), Cr.Cir.Cell.zero()))) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+n0:
      match n0:
        case 0n:
          {==}
        case 1n+n1:
          match n1:
            case 0n:
              {==}
            case 1n+n2:
              match n2:
                case 0n:
                  {==}
                case 1n+n3:
                  match n3:
                    case 0n:
                      {==}
                    case 1n+n4:
                      match n4:
                        case 0n:
                          {==}
                        case 1n+n5:
                          match n5:
                            case 0n:
                              {==}
                            case 1n+n6:
                              match n6:
                                case 0n:
                                  {==}
                                case 1n+n7:
                                  match n7:
                                    case 0n:
                                      {==}
                                    case 1n+n8:
                                      match n8:
                                        case 0n:
                                          {==}
                                        case 1n+n9:
                                          match n9:
                                            case 0n:
                                              {==}
                                            case 1n+n10:
                                              match n10:
                                                case 0n:
                                                  {==}
                                                case 1n+n11:
                                                  match n11:
                                                    case 0n:
                                                      {==}
                                                    case 1n+n12:
                                                      match n12:
                                                        case 0n:
                                                          {==}
                                                        case 1n+n13:
                                                          match n13:
                                                            case 0n:
                                                              {==}
                                                            case 1n+n14:
                                                              match n14:
                                                                case 0n:
                                                                  {==}
                                                                case 1n+n15:
                                                                  match n15:
                                                                    case 0n:
                                                                      {==}
                                                                    case 1n+n16:
                                                                      match n16:
                                                                        case 0n:
                                                                          {==}
                                                                        case 1n+n17:
                                                                          match n17:
                                                                            case 0n:
                                                                              {==}
                                                                            case 1n+n18:
                                                                              match n18:
                                                                                case 0n:
                                                                                  {==}
                                                                                case 1n+n19:
                                                                                  match n19:
                                                                                    case 0n:
                                                                                      {==}
                                                                                    case 1n+n20:
                                                                                      match n20:
                                                                                        case 0n:
                                                                                          {==}
                                                                                        case 1n+n21:
                                                                                          match n21:
                                                                                            case 0n:
                                                                                              {==}
                                                                                            case 1n+n22:
                                                                                              match n22:
                                                                                                case 0n:
                                                                                                  {==}
                                                                                                case 1n+n23:
                                                                                                  match n23:
                                                                                                    case 0n:
                                                                                                      {==}
                                                                                                    case 1n+n24:
                                                                                                      {==}

def lp.cell_pm(b: Bool, +n: Nat) ->
  {lp.Pm(Cr.Cir.Cell.get(1n, Bool.pick(Cr.Cir.Cell, b, Maybe.default(&2, Cr.Cir.Cell, List.get(&2, Cr.Cir.Cell, Mc.Img.table([]), n), Cr.Cir.Cell.zero()), Cr.Cir.Cell.zero()))) == True{} : Bool}:
  match b:
    case True{}:
      lp.tbl_pm(n)
    case False{}:
      {==}

def lp.ppm(b: Bool, +x: U32, +y: U32, +hx: {lp.Pm(x) == True{} : Bool}, +hy: {lp.Pm(y) == True{} : Bool}) ->
  {lp.Pm(Bool.pick(U32, b, x, y)) == True{} : Bool}:
  match b:
    case True{}:
      hx
    case False{}:
      hy

def lp.mask_pm(+t: U32) -> {lp.Pm(Hs.Tbl.mask(t)) == True{} : Bool}:
  lp.ppm(U32.is_lt(t, 25), Cr.Cir.Cell.get(1n, Hs.Tbl.cell(t)),
    Bool.pick(U32, U32.is_eq(t, Mc.K.rwt()), 3,
      Bool.pick(U32, U32.is_le(Mc.K.app_arg(), t) && U32.is_le(t, Mc.K.arg()), 1, 0)),
    lp.cell_pm(U32.is_lt(t, 25), U32.to_nat(t)),
    lp.ppm(U32.is_eq(t, Mc.K.rwt()), 3, Bool.pick(U32, U32.is_le(Mc.K.app_arg(), t) && U32.is_le(t, Mc.K.arg()), 1, 0), {==},
      lp.ppm(U32.is_le(Mc.K.app_arg(), t) && U32.is_le(t, Mc.K.arg()), 1, 0, {==}, {==})))

def lp.and_t(+b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def lp.and2_w(+b0: Bool, +b1: Bool, +rest: Word(30n)) ->
  {U32.and(U32{WCon{b0, WCon{b1, rest}}}, 2) == U32{WCon{False{}, WCon{b1, K.word.zero(30n)}}} : U32}:
  %Equal.sym(Bool, Bool.and(b0, False{}), False{}, P.cp.and_r_false(b0)) :
    {U32{WCon{_, WCon{Bool.and(b1, True{}), Word.and(30n, rest, K.word.zero(30n))}}} == U32{WCon{False{}, WCon{b1, K.word.zero(30n)}}} : U32}
  %Equal.sym(Word(30n), Word.and(30n, rest, K.word.zero(30n)), K.word.zero(30n), P.cp.word_and_zero(30n, rest)) :
    {U32{WCon{False{}, WCon{Bool.and(b1, True{}), _}}} == U32{WCon{False{}, WCon{b1, K.word.zero(30n)}}} : U32}
  %Equal.sym(Bool, Bool.and(b1, True{}), b1, lp.and_t(b1)) :
    {U32{WCon{False{}, WCon{_, K.word.zero(30n)}}} == U32{WCon{False{}, WCon{b1, K.word.zero(30n)}}} : U32}
  {==}

def lp.and2_b(+b1: Bool, +h: {U32.is_zero(U32{WCon{False{}, WCon{b1, K.word.zero(30n)}}}) == False{} : Bool}) ->
  {U32{WCon{False{}, WCon{b1, K.word.zero(30n)}}} == 2 : U32}:
  match b1:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({U32{WCon{False{}, WCon{False{}, K.word.zero(30n)}}} == 2 : U32}, N.true_ne_false(h))

def lp.and2_l(+b1: Bool) -> {U32.is_lt(U32{WCon{False{}, WCon{b1, K.word.zero(30n)}}}, 4) == True{} : Bool}:
  match b1:
    case True{}:
      {==}
    case False{}:
      {==}

# the masks of the table are below 4
def lp.mask_lt4(+t: U32) -> {U32.is_lt(Hs.Tbl.mask(t), 4) == True{} : Bool}:
  K.bool.and_l(U32.is_lt(Hs.Tbl.mask(t), 4),
    Bool.or(Bool.not(U32.is_zero(U32.and(Hs.Tbl.mask(t), 1))), U32.is_eq(Hs.Tbl.mask(t), U32.and(Hs.Tbl.mask(t), 2))), lp.mask_pm(t))

def lp.and2_lt4(+x: U32) -> {U32.is_lt(U32.and(x, 2), 4) == True{} : Bool}:
  match x:
    case U32{WCon{+b0, WCon{+b1, +rest}}}:
      %Equal.sym(U32, U32.and(U32{WCon{b0, WCon{b1, rest}}}, 2), U32{WCon{False{}, WCon{b1, K.word.zero(30n)}}}, lp.and2_w(b0, b1, rest)) :
        {U32.is_lt(_, 4) == True{} : Bool}
      lp.and2_l(b1)

def lp.and2_eq(+x: U32, +h: {U32.is_zero(U32.and(x, 2)) == False{} : Bool}) -> {U32.and(x, 2) == 2 : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, +rest}}}:
      +E = lp.and2_w(b0, b1, rest)
      +h2 : {U32.is_zero(U32{WCon{False{}, WCon{b1, K.word.zero(30n)}}}) == False{} : Bool} =
        (%E : {U32.is_zero(_) == False{} : Bool}; h)
      %Equal.sym(U32, U32.and(U32{WCon{b0, WCon{b1, rest}}}, 2), U32{WCon{False{}, WCon{b1, K.word.zero(30n)}}}, E) :
        {_ == 2 : U32}
      lp.and2_b(b1, h2)

def lp.and63(+x: U32) -> {U32.is_lt(U32.and(x, 63), 64) == True{} : Bool}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, +rest}}}}}}}:
      %Equal.sym(Bool, Bool.and(b0, True{}), b0, lp.and_t(b0)) :
        {U32.is_lt(U32{WCon{_, WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), Word.and(26n, rest, K.word.zero(26n))}}}}}}}, 64) == True{} : Bool}
      %Equal.sym(Bool, Bool.and(b1, True{}), b1, lp.and_t(b1)) :
        {U32.is_lt(U32{WCon{b0, WCon{_, WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), Word.and(26n, rest, K.word.zero(26n))}}}}}}}, 64) == True{} : Bool}
      %Equal.sym(Bool, Bool.and(b2, True{}), b2, lp.and_t(b2)) :
        {U32.is_lt(U32{WCon{b0, WCon{b1, WCon{_, WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), Word.and(26n, rest, K.word.zero(26n))}}}}}}}, 64) == True{} : Bool}
      %Equal.sym(Bool, Bool.and(b3, True{}), b3, lp.and_t(b3)) :
        {U32.is_lt(U32{WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), Word.and(26n, rest, K.word.zero(26n))}}}}}}}, 64) == True{} : Bool}
      %Equal.sym(Bool, Bool.and(b4, True{}), b4, lp.and_t(b4)) :
        {U32.is_lt(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.and(b5, True{}), Word.and(26n, rest, K.word.zero(26n))}}}}}}}, 64) == True{} : Bool}
      %Equal.sym(Bool, Bool.and(b5, True{}), b5, lp.and_t(b5)) :
        {U32.is_lt(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, Word.and(26n, rest, K.word.zero(26n))}}}}}}}, 64) == True{} : Bool}
      %Equal.sym(Word(26n), Word.and(26n, rest, K.word.zero(26n)), K.word.zero(26n), P.cp.word_and_zero(26n, rest)) :
        {U32.is_lt(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, _}}}}}}}, 64) == True{} : Bool}
      {==}

def lp.and3(+x: U32) -> {U32.is_lt(U32.and(x, 3), 4) == True{} : Bool}:
  match x:
    case U32{WCon{+b0, WCon{+b1, +rest}}}:
      %Equal.sym(Bool, Bool.and(b0, True{}), b0, lp.and_t(b0)) :
        {U32.is_lt(U32{WCon{_, WCon{Bool.and(b1, True{}), Word.and(30n, rest, K.word.zero(30n))}}}, 4) == True{} : Bool}
      %Equal.sym(Bool, Bool.and(b1, True{}), b1, lp.and_t(b1)) :
        {U32.is_lt(U32{WCon{b0, WCon{_, Word.and(30n, rest, K.word.zero(30n))}}}, 4) == True{} : Bool}
      %Equal.sym(Word(30n), Word.and(30n, rest, K.word.zero(30n)), K.word.zero(30n), P.cp.word_and_zero(30n, rest)) :
        {U32.is_lt(U32{WCon{b0, WCon{b1, _}}}, 4) == True{} : Bool}
      {==}

def lp.lt4n(+td: U32, +hl: {U32.is_lt(td, 4) == True{} : Bool}) -> N.Le(1n+U32.to_nat(td), 4n):
  N.rel_lt(U32.cmp(td, 4), U32.to_nat(td), U32.to_nat(4), N.U32.rel(td, 4), hl)

def lp.td4.go(n: Nat, +td: U32, -G: U32 -> Type, +e: {U32.to_nat(td) == n : Nat}, h: N.Le(1n+n, 4n),
  g0: G(0), g1: G(1), g2: G(2), g3: G(3)) -> G(td):
  match n:
    case 0n:
      %Equal.sym(U32, td, 0, P.cp.u32_to_nat_inj(td, 0, e)) : G(_)
      g0
    case 1n+n1:
      match n1:
        case 0n:
          %Equal.sym(U32, td, 1, P.cp.u32_to_nat_inj(td, 1, e)) : G(_)
          g1
        case 1n+n2:
          match n2:
            case 0n:
              %Equal.sym(U32, td, 2, P.cp.u32_to_nat_inj(td, 2, e)) : G(_)
              g2
            case 1n+n3:
              match n3:
                case 0n:
                  %Equal.sym(U32, td, 3, P.cp.u32_to_nat_inj(td, 3, e)) : G(_)
                  g3
                case 1n+n4:
                  Empty.absurd(G(td), h)

def lp.td4(+td: U32, +hl: {U32.is_lt(td, 4) == True{} : Bool}, -G: U32 -> Type,
  g0: G(0), g1: G(1), g2: G(2), g3: G(3)) -> G(td):
  lp.td4.go(U32.to_nat(td), td, G, {==}, lp.lt4n(td, hl), g0, g1, g2, g3)

# a BUILD header of a cell's tag and quantity, and todo bits below 4, fits
def lp.fits(+m0: Cr.Cir.Cells, +s: U32, +td: U32, +hl: {U32.is_lt(td, 4) == True{} : Bool}) ->
  {Hs.Hd.fits(Hp.Tg(m0, s), Hp.Qn(m0, s), Mc.F.build(), td) == True{} : Bool}:
  +h2 = K.bool.and_i(U32.is_lt(Hp.Tg(m0, s), 64), U32.is_lt(Hp.Qn(m0, s), 4),
    lp.and63(Hp.Fd(0n, m0, s)), lp.and3(U32.shrn(Hp.Fd(0n, m0, s), 6n)))
  +h3 = K.bool.and_i(U32.is_lt(Hp.Tg(m0, s), 64) && U32.is_lt(Hp.Qn(m0, s), 4), U32.is_eq(U32.and(Mc.F.build(), 4294959359), 0), h2, {==})
  K.bool.and_i(U32.is_lt(Hp.Tg(m0, s), 64) && U32.is_lt(Hp.Qn(m0, s), 4) && U32.is_eq(U32.and(Mc.F.build(), 4294959359), 0),
    U32.is_lt(td, 524288), h3, lp.td4(td, hl, v => {U32.is_lt(v, 524288) == True{} : Bool}, {==}, {==}, {==}, {==}))

def lp.hd_and(+m0: Cr.Cir.Cells, +s: U32, +td: U32, +hl: {U32.is_lt(td, 4) == True{} : Bool}, +bit: U32,
  +hsub: {U32.and(24576, bit) == bit : U32}) ->
  {U32.and(lp.Hd(m0, s, td), bit) == U32.and(U32.shln(U32.and(td, 3), 13n), bit) : U32}:
  +h = lp.Hd(m0, s, td)
  Equal.trans(U32, U32.and(h, bit), U32.and(U32.and(h, 24576), bit), U32.and(U32.shln(U32.and(td, 3), 13n), bit),
    Equal.trans(U32, U32.and(h, bit), U32.and(h, U32.and(24576, bit)), U32.and(U32.and(h, 24576), bit),
      Equal.cong(U32, U32, z => U32.and(h, z), bit, U32.and(24576, bit), Equal.sym(U32, U32.and(24576, bit), bit, hsub)),
      Equal.sym(U32, U32.and(U32.and(h, 24576), bit), U32.and(h, U32.and(24576, bit)), Hs.mask.and_and(h, 24576, bit))),
    Equal.cong(U32, U32, z => U32.and(z, bit), U32.and(h, 24576), U32.shln(U32.and(td, 3), 13n),
      Hs.hd.todo_of(Hp.Tg(m0, s), Hp.Qn(m0, s), Mc.F.build(), td, lp.fits(m0, s, td, hl))))

def lp.tf3b(+b1: Bool) ->
  {Bool.pick(U32, U32.is_ne(U32.and(U32.shln(U32.and(U32{WCon{False{}, WCon{b1, K.word.zero(30n)}}}, 3), 13n), 8192), 0), 2, 3) == U32.from_nat(3n) : U32}:
  match b1:
    case True{}:
      {==}
    case False{}:
      {==}

def lp.tf3w(+mk: U32) ->
  {Bool.pick(U32, U32.is_ne(U32.and(U32.shln(U32.and(U32.and(mk, 2), 3), 13n), 8192), 0), 2, 3) == U32.from_nat(3n) : U32}:
  match mk:
    case U32{WCon{+b0, WCon{+b1, +rest}}}:
      %Equal.sym(U32, U32.and(U32{WCon{b0, WCon{b1, rest}}}, 2), U32{WCon{False{}, WCon{b1, K.word.zero(30n)}}}, lp.and2_w(b0, b1, rest)) :
        {Bool.pick(U32, U32.is_ne(U32.and(U32.shln(U32.and(_, 3), 13n), 8192), 0), 2, 3) == U32.from_nat(3n) : U32}
      lp.tf3b(b1)

# the header of a BUILD copy
def lp.hd_bld(+m0: Cr.Cir.Cells, +s: U32, +td: U32, +hl: {U32.is_lt(td, 4) == True{} : Bool}) ->
  {U32.is_ne(U32.and(lp.Hd(m0, s, td), Mc.F.build()), 0) == True{} : Bool}:
  Hs.hd.has_of(Hp.Tg(m0, s), Hp.Qn(m0, s), Mc.F.build(), td, Mc.F.build(), lp.fits(m0, s, td, hl), {==})

def lp.hd_td(+m0: Cr.Cir.Cells, +s: U32, +td: U32, +hl: {U32.is_lt(td, 4) == True{} : Bool},
  +hz: {U32.is_zero(td) == False{} : Bool}) ->
  {U32.is_zero(U32.and(lp.Hd(m0, s, td), 24576)) == False{} : Bool}:
  %Equal.sym(U32, U32.and(lp.Hd(m0, s, td), 24576), U32.shln(U32.and(td, 3), 13n),
    Hs.hd.todo_of(Hp.Tg(m0, s), Hp.Qn(m0, s), Mc.F.build(), td, lp.fits(m0, s, td, hl))) : {U32.is_zero(_) == False{} : Bool}
  lp.td4(td, hl, v => {U32.is_zero(v) == False{} : Bool} -> {U32.is_zero(U32.shln(U32.and(v, 3), 13n)) == False{} : Bool},
    h => h, h => {==}, h => {==}, h => {==})(hz)

def lp.hd_tf2(+m0: Cr.Cir.Cells, +s: U32, +td: U32, +hl: {U32.is_lt(td, 4) == True{} : Bool},
  +hb: {U32.is_zero(U32.and(td, 1)) == False{} : Bool}) ->
  {lp.tf(lp.Hd(m0, s, td)) == U32.from_nat(2n) : U32}:
  %Equal.sym(U32, U32.and(lp.Hd(m0, s, td), 8192), U32.and(U32.shln(U32.and(td, 3), 13n), 8192),
    lp.hd_and(m0, s, td, hl, 8192, {==})) : {Bool.pick(U32, U32.is_ne(_, 0), 2, 3) == U32.from_nat(2n) : U32}
  lp.td4(td, hl, v => {U32.is_zero(U32.and(v, 1)) == False{} : Bool} ->
      {Bool.pick(U32, U32.is_ne(U32.and(U32.shln(U32.and(v, 3), 13n), 8192), 0), 2, 3) == U32.from_nat(2n) : U32},
    h => K.bool.tf({Bool.pick(U32, U32.is_ne(U32.and(U32.shln(U32.and(0, 3), 13n), 8192), 0), 2, 3) == U32.from_nat(2n) : U32}, h),
    h => {==},
    h => K.bool.tf({Bool.pick(U32, U32.is_ne(U32.and(U32.shln(U32.and(2, 3), 13n), 8192), 0), 2, 3) == U32.from_nat(2n) : U32}, h),
    h => {==})(hb)

def lp.hd_tf3(+m0: Cr.Cir.Cells, +s: U32, +mk: U32) ->
  {lp.tf(lp.Hd(m0, s, U32.and(mk, 2))) == U32.from_nat(3n) : U32}:
  %Equal.sym(U32, U32.and(lp.Hd(m0, s, U32.and(mk, 2)), 8192), U32.and(U32.shln(U32.and(U32.and(mk, 2), 3), 13n), 8192),
    lp.hd_and(m0, s, U32.and(mk, 2), lp.and2_lt4(mk), 8192, {==})) : {Bool.pick(U32, U32.is_ne(_, 0), 2, 3) == U32.from_nat(3n) : U32}
  lp.tf3w(mk)

def lp.hd_sub2(+m0: Cr.Cir.Cells, +s: U32, +td: U32, +hl: {U32.is_lt(td, 4) == True{} : Bool},
  +hb: {U32.is_zero(U32.and(td, 1)) == False{} : Bool}) ->
  {U32.sub(lp.Hd(m0, s, td), lp.tb(2n)) == lp.Hd(m0, s, U32.and(td, 2)) : U32}:
  +tg = Hp.Tg(m0, s)
  +qn = Hp.Qn(m0, s)
  +ht = lp.and63(Hp.Fd(0n, m0, s))
  +hq = lp.and3(U32.shrn(Hp.Fd(0n, m0, s), 6n))
  lp.td4(td, hl, v => {U32.is_zero(U32.and(v, 1)) == False{} : Bool} ->
      {U32.sub(Mc.Img.header(tg, qn, Mc.F.build(), v), 8192) == Mc.Img.header(tg, qn, Mc.F.build(), U32.and(v, 2)) : U32},
    h => K.bool.tf({U32.sub(Mc.Img.header(tg, qn, Mc.F.build(), 0), 8192) == Mc.Img.header(tg, qn, Mc.F.build(), U32.and(0, 2)) : U32}, h),
    h => P.cp.sub_todo_bit(tg, qn, 1, 1, ht, hq, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}),
    h => K.bool.tf({U32.sub(Mc.Img.header(tg, qn, Mc.F.build(), 2), 8192) == Mc.Img.header(tg, qn, Mc.F.build(), U32.and(2, 2)) : U32}, h),
    h => P.cp.sub_todo_bit(tg, qn, 3, 1, ht, hq, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}))(hb)

def lp.hd_sub3(+m0: Cr.Cir.Cells, +s: U32, +mk: U32, +hz: {U32.is_zero(U32.and(mk, 2)) == False{} : Bool}) ->
  {U32.sub(lp.Hd(m0, s, U32.and(mk, 2)), lp.tb(3n)) == lp.Hd(m0, s, 0) : U32}:
  %Equal.sym(U32, U32.and(mk, 2), 2, lp.and2_eq(mk, hz)) : {U32.sub(lp.Hd(m0, s, _), lp.tb(3n)) == lp.Hd(m0, s, 0) : U32}
  P.cp.sub_todo_bit(Hp.Tg(m0, s), Hp.Qn(m0, s), 2, 2, lp.and63(Hp.Fd(0n, m0, s)), lp.and3(U32.shrn(Hp.Fd(0n, m0, s), 6n)),
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

# the tag of a header
def lp.hd_tg(+m0: Cr.Cir.Cells, +s: U32, +td: U32, +hl: {U32.is_lt(td, 4) == True{} : Bool}) ->
  {U32.and(lp.Hd(m0, s, td), 63) == Hp.Tg(m0, s) : U32}:
  Hs.hd.tag_of(Hp.Tg(m0, s), Hp.Qn(m0, s), Mc.F.build(), td, lp.fits(m0, s, td, hl))

def lp.k23(+k: Nat, +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, -G: Nat -> Type, g2: G(2n), g3: G(3n)) -> G(k):
  match k:
    case 0n:
      K.bool.ff(G(0n), hk)
    case 1n+k1:
      match k1:
        case 0n:
          K.bool.ff(G(1n), hk)
        case 1n+k2:
          match k2:
            case 0n:
              g2
            case 1n+k3:
              match k3:
                case 0n:
                  g3
                case 1n+k4:
                  K.bool.ff(G(4n+k4), hk)

# what M.todo.last gives for a cell of the tag t and the todo bits y (in place)
def lp.TLx(+t: U32, +y: U32) -> U32:
  Bool.pick(U32, U32.is_eq(U32.and(U32.sub(Hs.Tbl.mask(t), U32.shrn(y, 13n)), 2), 2), 3, 2)

def lp.f_bk2(n: Nat, h: N.Le(1n+n, 25n)) -> {lp.bk(U32.to_nat(U32.from_nat(n)), 2n) == Hs.Tbl.bind(U32.from_nat(n), 2n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+n0:
      match n0:
        case 0n:
          {==}
        case 1n+n1:
          match n1:
            case 0n:
              {==}
            case 1n+n2:
              match n2:
                case 0n:
                  {==}
                case 1n+n3:
                  match n3:
                    case 0n:
                      {==}
                    case 1n+n4:
                      match n4:
                        case 0n:
                          {==}
                        case 1n+n5:
                          match n5:
                            case 0n:
                              {==}
                            case 1n+n6:
                              match n6:
                                case 0n:
                                  {==}
                                case 1n+n7:
                                  match n7:
                                    case 0n:
                                      {==}
                                    case 1n+n8:
                                      match n8:
                                        case 0n:
                                          {==}
                                        case 1n+n9:
                                          match n9:
                                            case 0n:
                                              {==}
                                            case 1n+n10:
                                              match n10:
                                                case 0n:
                                                  {==}
                                                case 1n+n11:
                                                  match n11:
                                                    case 0n:
                                                      {==}
                                                    case 1n+n12:
                                                      match n12:
                                                        case 0n:
                                                          {==}
                                                        case 1n+n13:
                                                          match n13:
                                                            case 0n:
                                                              {==}
                                                            case 1n+n14:
                                                              match n14:
                                                                case 0n:
                                                                  {==}
                                                                case 1n+n15:
                                                                  match n15:
                                                                    case 0n:
                                                                      {==}
                                                                    case 1n+n16:
                                                                      match n16:
                                                                        case 0n:
                                                                          {==}
                                                                        case 1n+n17:
                                                                          match n17:
                                                                            case 0n:
                                                                              {==}
                                                                            case 1n+n18:
                                                                              match n18:
                                                                                case 0n:
                                                                                  {==}
                                                                                case 1n+n19:
                                                                                  match n19:
                                                                                    case 0n:
                                                                                      {==}
                                                                                    case 1n+n20:
                                                                                      match n20:
                                                                                        case 0n:
                                                                                          {==}
                                                                                        case 1n+n21:
                                                                                          match n21:
                                                                                            case 0n:
                                                                                              {==}
                                                                                            case 1n+n22:
                                                                                              match n22:
                                                                                                case 0n:
                                                                                                  {==}
                                                                                                case 1n+n23:
                                                                                                  match n23:
                                                                                                    case 0n:
                                                                                                      {==}
                                                                                                    case 1n+n24:
                                                                                                      Empty.absurd({lp.bk(U32.to_nat(U32.from_nat(25n+n24)), 2n) == Hs.Tbl.bind(U32.from_nat(25n+n24), 2n) : Nat}, h)

def lp.f_bk3(n: Nat, h: N.Le(1n+n, 25n)) -> {lp.bk(U32.to_nat(U32.from_nat(n)), 3n) == Hs.Tbl.bind(U32.from_nat(n), 3n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+n0:
      match n0:
        case 0n:
          {==}
        case 1n+n1:
          match n1:
            case 0n:
              {==}
            case 1n+n2:
              match n2:
                case 0n:
                  {==}
                case 1n+n3:
                  match n3:
                    case 0n:
                      {==}
                    case 1n+n4:
                      match n4:
                        case 0n:
                          {==}
                        case 1n+n5:
                          match n5:
                            case 0n:
                              {==}
                            case 1n+n6:
                              match n6:
                                case 0n:
                                  {==}
                                case 1n+n7:
                                  match n7:
                                    case 0n:
                                      {==}
                                    case 1n+n8:
                                      match n8:
                                        case 0n:
                                          {==}
                                        case 1n+n9:
                                          match n9:
                                            case 0n:
                                              {==}
                                            case 1n+n10:
                                              match n10:
                                                case 0n:
                                                  {==}
                                                case 1n+n11:
                                                  match n11:
                                                    case 0n:
                                                      {==}
                                                    case 1n+n12:
                                                      match n12:
                                                        case 0n:
                                                          {==}
                                                        case 1n+n13:
                                                          match n13:
                                                            case 0n:
                                                              {==}
                                                            case 1n+n14:
                                                              match n14:
                                                                case 0n:
                                                                  {==}
                                                                case 1n+n15:
                                                                  match n15:
                                                                    case 0n:
                                                                      {==}
                                                                    case 1n+n16:
                                                                      match n16:
                                                                        case 0n:
                                                                          {==}
                                                                        case 1n+n17:
                                                                          match n17:
                                                                            case 0n:
                                                                              {==}
                                                                            case 1n+n18:
                                                                              match n18:
                                                                                case 0n:
                                                                                  {==}
                                                                                case 1n+n19:
                                                                                  match n19:
                                                                                    case 0n:
                                                                                      {==}
                                                                                    case 1n+n20:
                                                                                      match n20:
                                                                                        case 0n:
                                                                                          {==}
                                                                                        case 1n+n21:
                                                                                          match n21:
                                                                                            case 0n:
                                                                                              {==}
                                                                                            case 1n+n22:
                                                                                              match n22:
                                                                                                case 0n:
                                                                                                  {==}
                                                                                                case 1n+n23:
                                                                                                  match n23:
                                                                                                    case 0n:
                                                                                                      {==}
                                                                                                    case 1n+n24:
                                                                                                      Empty.absurd({lp.bk(U32.to_nat(U32.from_nat(25n+n24)), 3n) == Hs.Tbl.bind(U32.from_nat(25n+n24), 3n) : Nat}, h)

def lp.f_tl2(n: Nat, h: N.Le(1n+n, 25n)) -> {lp.TLx(U32.from_nat(n), U32.shln(U32.and(U32.and(Hs.Tbl.mask(U32.from_nat(n)), 2), 3), 13n)) == 2 : U32}:
  match n:
    case 0n:
      {==}
    case 1n+n0:
      match n0:
        case 0n:
          {==}
        case 1n+n1:
          match n1:
            case 0n:
              {==}
            case 1n+n2:
              match n2:
                case 0n:
                  {==}
                case 1n+n3:
                  match n3:
                    case 0n:
                      {==}
                    case 1n+n4:
                      match n4:
                        case 0n:
                          {==}
                        case 1n+n5:
                          match n5:
                            case 0n:
                              {==}
                            case 1n+n6:
                              match n6:
                                case 0n:
                                  {==}
                                case 1n+n7:
                                  match n7:
                                    case 0n:
                                      {==}
                                    case 1n+n8:
                                      match n8:
                                        case 0n:
                                          {==}
                                        case 1n+n9:
                                          match n9:
                                            case 0n:
                                              {==}
                                            case 1n+n10:
                                              match n10:
                                                case 0n:
                                                  {==}
                                                case 1n+n11:
                                                  match n11:
                                                    case 0n:
                                                      {==}
                                                    case 1n+n12:
                                                      match n12:
                                                        case 0n:
                                                          {==}
                                                        case 1n+n13:
                                                          match n13:
                                                            case 0n:
                                                              {==}
                                                            case 1n+n14:
                                                              match n14:
                                                                case 0n:
                                                                  {==}
                                                                case 1n+n15:
                                                                  match n15:
                                                                    case 0n:
                                                                      {==}
                                                                    case 1n+n16:
                                                                      match n16:
                                                                        case 0n:
                                                                          {==}
                                                                        case 1n+n17:
                                                                          match n17:
                                                                            case 0n:
                                                                              {==}
                                                                            case 1n+n18:
                                                                              match n18:
                                                                                case 0n:
                                                                                  {==}
                                                                                case 1n+n19:
                                                                                  match n19:
                                                                                    case 0n:
                                                                                      {==}
                                                                                    case 1n+n20:
                                                                                      match n20:
                                                                                        case 0n:
                                                                                          {==}
                                                                                        case 1n+n21:
                                                                                          match n21:
                                                                                            case 0n:
                                                                                              {==}
                                                                                            case 1n+n22:
                                                                                              match n22:
                                                                                                case 0n:
                                                                                                  {==}
                                                                                                case 1n+n23:
                                                                                                  match n23:
                                                                                                    case 0n:
                                                                                                      {==}
                                                                                                    case 1n+n24:
                                                                                                      Empty.absurd({lp.TLx(U32.from_nat(25n+n24), U32.shln(U32.and(U32.and(Hs.Tbl.mask(U32.from_nat(25n+n24)), 2), 3), 13n)) == 2 : U32}, h)

def lp.f_tl3(n: Nat, h: N.Le(1n+n, 25n)) -> {Bool.or(U32.is_zero(U32.and(Hs.Tbl.mask(U32.from_nat(n)), 2)), U32.is_eq(lp.TLx(U32.from_nat(n), U32.shln(U32.and(0, 3), 13n)), 3)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+n0:
      match n0:
        case 0n:
          {==}
        case 1n+n1:
          match n1:
            case 0n:
              {==}
            case 1n+n2:
              match n2:
                case 0n:
                  {==}
                case 1n+n3:
                  match n3:
                    case 0n:
                      {==}
                    case 1n+n4:
                      match n4:
                        case 0n:
                          {==}
                        case 1n+n5:
                          match n5:
                            case 0n:
                              {==}
                            case 1n+n6:
                              match n6:
                                case 0n:
                                  {==}
                                case 1n+n7:
                                  match n7:
                                    case 0n:
                                      {==}
                                    case 1n+n8:
                                      match n8:
                                        case 0n:
                                          {==}
                                        case 1n+n9:
                                          match n9:
                                            case 0n:
                                              {==}
                                            case 1n+n10:
                                              match n10:
                                                case 0n:
                                                  {==}
                                                case 1n+n11:
                                                  match n11:
                                                    case 0n:
                                                      {==}
                                                    case 1n+n12:
                                                      match n12:
                                                        case 0n:
                                                          {==}
                                                        case 1n+n13:
                                                          match n13:
                                                            case 0n:
                                                              {==}
                                                            case 1n+n14:
                                                              match n14:
                                                                case 0n:
                                                                  {==}
                                                                case 1n+n15:
                                                                  match n15:
                                                                    case 0n:
                                                                      {==}
                                                                    case 1n+n16:
                                                                      match n16:
                                                                        case 0n:
                                                                          {==}
                                                                        case 1n+n17:
                                                                          match n17:
                                                                            case 0n:
                                                                              {==}
                                                                            case 1n+n18:
                                                                              match n18:
                                                                                case 0n:
                                                                                  {==}
                                                                                case 1n+n19:
                                                                                  match n19:
                                                                                    case 0n:
                                                                                      {==}
                                                                                    case 1n+n20:
                                                                                      match n20:
                                                                                        case 0n:
                                                                                          {==}
                                                                                        case 1n+n21:
                                                                                          match n21:
                                                                                            case 0n:
                                                                                              {==}
                                                                                            case 1n+n22:
                                                                                              match n22:
                                                                                                case 0n:
                                                                                                  {==}
                                                                                                case 1n+n23:
                                                                                                  match n23:
                                                                                                    case 0n:
                                                                                                      {==}
                                                                                                    case 1n+n24:
                                                                                                      Empty.absurd({Bool.or(U32.is_zero(U32.and(Hs.Tbl.mask(U32.from_nat(25n+n24)), 2)), U32.is_eq(lp.TLx(U32.from_nat(25n+n24), U32.shln(U32.and(0, 3), 13n)), 3)) == True{} : Bool}, h)

def lp.tr25(+t: U32, +ht: {U32.is_lt(t, 25) == True{} : Bool}, -S: U32 -> Type,
  f: @+n: Nat -> @h: N.Le(1n+n, 25n) -> S(U32.from_nat(n))) -> S(t):
  %Z.from.to(t) : S(_)
  f(U32.to_nat(t), Z.lt.of(t, 25, ht))

# bk is the table's bind
def lp.bk_bind(+t: U32, +ht: {U32.is_lt(t, 25) == True{} : Bool}, +k: Nat,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}) -> {lp.bk(U32.to_nat(t), k) == Hs.Tbl.bind(t, k) : Nat}:
  lp.k23(k, hk, kk => {lp.bk(U32.to_nat(t), kk) == Hs.Tbl.bind(t, kk) : Nat},
    lp.tr25(t, ht, w => {lp.bk(U32.to_nat(w), 2n) == Hs.Tbl.bind(w, 2n) : Nat}, n => h => lp.f_bk2(n, h)),
    lp.tr25(t, ht, w => {lp.bk(U32.to_nat(w), 3n) == Hs.Tbl.bind(w, 3n) : Nat}, n => h => lp.f_bk3(n, h)))

def lp.bk_le3(+t: U32, +k: Nat) -> N.Le(lp.bk(U32.to_nat(t), k), 3n):
  N.le_trans(lp.bk(U32.to_nat(t), k), 2n, 3n, lp.bk_le(U32.to_nat(t), k), Unit{})

def lp.word_adc_sub(n: Nat, a: Word(n), b: Word(n), c: Bool) ->
  {Word.adc(n, Word.adc(n, a, b, False{}, c), a, True{}, Bool.not(c)) == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b c:
        case WCon{False{}, +ta} WCon{False{}, +tb} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, Word.adc(p, ta, tb, False{}, False{}), ta, True{}, True{}), tb,
            lp.word_adc_sub(p, ta, tb, False{}))
        case WCon{False{}, +ta} WCon{False{}, +tb} True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, Word.adc(p, ta, tb, False{}, False{}), ta, True{}, True{}), tb,
            lp.word_adc_sub(p, ta, tb, False{}))
        case WCon{False{}, +ta} WCon{True{}, +tb} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, Word.adc(p, ta, tb, False{}, False{}), ta, True{}, True{}), tb,
            lp.word_adc_sub(p, ta, tb, False{}))
        case WCon{False{}, +ta} WCon{True{}, +tb} True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, Word.adc(p, ta, tb, False{}, True{}), ta, True{}, False{}), tb,
            lp.word_adc_sub(p, ta, tb, True{}))
        case WCon{True{}, +ta} WCon{False{}, +tb} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, Word.adc(p, ta, tb, False{}, False{}), ta, True{}, True{}), tb,
            lp.word_adc_sub(p, ta, tb, False{}))
        case WCon{True{}, +ta} WCon{False{}, +tb} True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, Word.adc(p, ta, tb, False{}, True{}), ta, True{}, False{}), tb,
            lp.word_adc_sub(p, ta, tb, True{}))
        case WCon{True{}, +ta} WCon{True{}, +tb} False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, Word.adc(p, ta, tb, False{}, True{}), ta, True{}, False{}), tb,
            lp.word_adc_sub(p, ta, tb, True{}))
        case WCon{True{}, +ta} WCon{True{}, +tb} True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, Word.adc(p, ta, tb, False{}, True{}), ta, True{}, False{}), tb,
            lp.word_adc_sub(p, ta, tb, True{}))

def lp.u32_sub_add(+a: U32, +b: U32) -> {U32.sub(U32.add(a, b), a) == b : U32}:
  match a b:
    case U32{wa} U32{wb}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.sub(32n, Word.add(32n, wa, wb), wa), wb,
        lp.word_adc_sub(32n, wa, wb, False{}))

# from cj, b binders more, then b less
def lp.sub_fn(+b: Nat, +cj: Nat) -> {U32.sub(U32.from_nat(lp.dk(b, cj)), U32.from_nat(b)) == U32.from_nat(cj) : U32}:
  %Equal.sym(Nat, lp.dk(b, cj), Nat.add(b, cj), lp.dk_add(b, cj)) : {U32.sub(U32.from_nat(_), U32.from_nat(b)) == U32.from_nat(cj) : U32}
  %Z.add.from(b, cj) : {U32.sub(_, U32.from_nat(b)) == U32.from_nat(cj) : U32}
  lp.u32_sub_add(U32.from_nat(b), U32.from_nat(cj))

# the tag of n is its source's
def lp.etg(+m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +n: U32, +s: U32, +td: U32, +hl: {U32.is_lt(td, 4) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(m0, s, td) : U32}) -> {Hp.Tg(m, n) == Hp.Tg(m0, s) : U32}:
  Equal.trans(U32, Hp.Tg(m, n), U32.and(lp.Hd(m0, s, td), 63), Hp.Tg(m0, s),
    Equal.cong(U32, U32, w => U32.and(w, 63), Hp.Fd(0n, m, n), lp.Hd(m0, s, td), hhd), lp.hd_tg(m0, s, td, hl))

# the binders above the field k, by the table, from the new cell's header
def lp.bu(+e: lp.E, +m: Cr.Cir.Cells, +n: U32, +s: U32, +td: U32, +k: Nat, +cj: Nat,
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, td) : U32},
  +hgd: lp.GD(e, m),
  +hio: {Hp.ImgOK(lp.x(e), m) == True{} : Bool},
  +htg: {U32.is_lt(Hp.Tg(lp.m0(e), s), 25) == True{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hcj: {Nat.is_le(cj, N.D(30n, 1n)) == True{} : Bool},
  +hl: {U32.is_lt(td, 4) == True{} : Bool}) ->
  {U32.add(U32.from_nat(cj), lp.BU(m, n, U32.from_nat(k))) == U32.from_nat(lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj)) : U32}:
  +T = Hp.Tg(lp.m0(e), s)
  +et = lp.etg(lp.m0(e), m, n, s, td, hl, hhd)
  +tgn = Hp.Tg(m, n)
  +htg2 : {U32.is_lt(tgn, 25) == True{} : Bool} = (%Equal.sym(U32, tgn, T, et) : {U32.is_lt(_, 25) == True{} : Bool}; htg)
  +tbl = I.img.table(lp.x(e), m, tgn, hio, htg2)
  +c = U32.add(Mc.I.table(), tgn)
  +F2 = Hp.Fd(2n, m, c)
  +A1 = U32.is_eq(Hp.Fd(1n, m, c), Hs.Tbl.mask(tgn))
  +A2 = Nat.is_eq(U32.to_nat(U32.and(F2, 3)), Hs.Tbl.bind(tgn, 2n))
  +A3 = Nat.is_eq(U32.to_nat(U32.and(U32.shrn(F2, 2n), 3)), Hs.Tbl.bind(tgn, 3n))
  +A4 = Hp.V.beq(U32.is_ne(Hp.Fd(3n, m, c), 0), Hs.Tbl.former(tgn))
  +h123 = K.bool.and_l(A1 && A2 && A3, A4, tbl)
  +h12 = K.bool.and_l(A1 && A2, A3, h123)
  +e3 = K.nat.is_eq_ok(U32.to_nat(U32.and(U32.shrn(F2, 2n), 3)), Hs.Tbl.bind(tgn, 3n), K.bool.and_r(A1 && A2, A3, h123))
  +e2 = K.nat.is_eq_ok(U32.to_nat(U32.and(F2, 3)), Hs.Tbl.bind(tgn, 2n), K.bool.and_r(A1, A2, h12))
  +ebu : {U32.to_nat(lp.BU(m, n, U32.from_nat(k))) == Hs.Tbl.bind(tgn, k) : Nat} =
    lp.k23(k, hk, kk => {U32.to_nat(lp.BU(m, n, U32.from_nat(kk))) == Hs.Tbl.bind(tgn, kk) : Nat}, e2, e3)
  +b = lp.bk(U32.to_nat(T), k)
  +BU = lp.BU(m, n, U32.from_nat(k))
  +eb : {U32.to_nat(BU) == b : Nat} =
    Equal.trans(Nat, U32.to_nat(BU), Hs.Tbl.bind(tgn, k), b, ebu,
      Equal.trans(Nat, Hs.Tbl.bind(tgn, k), Hs.Tbl.bind(T, k), b, Equal.cong(U32, Nat, w => Hs.Tbl.bind(w, k), tgn, T, et),
        Equal.sym(Nat, b, Hs.Tbl.bind(T, k), lp.bk_bind(T, htg, k, hk))))
  +eB : {BU == U32.from_nat(b) : U32} =
    Equal.trans(U32, BU, U32.from_nat(U32.to_nat(BU)), U32.from_nat(b), Equal.sym(U32, U32.from_nat(U32.to_nat(BU)), BU, Z.from.to(BU)),
      Equal.cong(Nat, U32, w => U32.from_nat(w), U32.to_nat(BU), b, eb))
  %Equal.sym(U32, BU, U32.from_nat(b), eB) : {U32.add(U32.from_nat(cj), _) == U32.from_nat(lp.dk(b, cj)) : U32}
  Equal.trans(U32, U32.add(U32.from_nat(cj), U32.from_nat(b)), U32.from_nat(Nat.add(cj, b)), U32.from_nat(lp.dk(b, cj)), Z.add.from(cj, b),
    Equal.cong(Nat, U32, w => U32.from_nat(w), Nat.add(cj, b), lp.dk(b, cj),
      Equal.trans(Nat, Nat.add(cj, b), Nat.add(b, cj), lp.dk(b, cj), Z.add.comm(cj, b), Equal.sym(Nat, lp.dk(b, cj), Nat.add(b, cj), lp.dk_add(b, cj)))))

def lp.kt_tr(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat, +Pc: lp.Pc, +n: U32, +p: U32, +cj: Nat, +cjp: Nat,
  +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +nw0: List<&2, U32>, +rsv: Nat,
  +ha: {Hp.Agree(lp.LA(e, nw0), m1, m2) == True{} : Bool}, +hs: P.cp.SameF1(lp.LN(e, nw0), m1, m2),
  k: lp.KT(funcs, e, g, Pc, n, p, cj, cjp, m1, nw0, rsv)) -> lp.KT(funcs, e, g, Pc, n, p, cj, cjp, m2, nw0, rsv):
  m3 => fr3 => nx3 => pg3 => Ns => b5 => b7 => b8 => b9 => b11 => b12 => b13 => hgi2 => hgd2 => hfr => hout => hf1s =>
    hw => hcv => hbud2 =>
    k(m3, fr3, nx3, pg3, Ns, b5, b7, b8, b9, b11, b12, b13, hgi2, hgd2,
      Hp.agree.trans(lp.LA(e, nw0), m1, m2, m3, ha, hfr), hout, P.cp.same_f1_trans(lp.LN(e, nw0), m1, m2, m3, hs, hf1s), hw, hcv, hbud2)

def lp.pb_tr(+e: lp.E, +p: U32, +cj: Nat, +cjp: Nat, +nw0: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha: {Hp.Agree(lp.LA(e, nw0), m1, m2) == True{} : Bool}, h: lp.PB(e, p, cj, cjp, nw0, m1)) -> lp.PB(e, p, cj, cjp, nw0, m2):
  m3 => ha3 => hio => h(m3, Hp.agree.trans(lp.LA(e, nw0), m1, m2, m3, ha, ha3), hio)

def lp.sf1_suf(xs: List<&2, U32>, +ys: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: P.cp.SameF1(List.append(&2, U32, xs, ys), m1, m2)) -> P.cp.SameF1(ys, m1, m2):
  match xs:
    case Nil{}:
      h
    case Con{+z, rest}:
      lp.sf1_suf(rest, ys, m1, m2, K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, z), Hp.Fd(1n, m1, z)),
        P.cp.same_f1(List.append(&2, U32, rest, ys), m1, m2), h))

def lp.ag_suf(xs: List<&2, U32>, +ys: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(List.append(&2, U32, xs, ys), m1, m2) == True{} : Bool}) -> {Hp.Agree(ys, m1, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+z, rest}:
      lp.ag_suf(rest, ys, m1, m2, K.bool.and_r(Hp.V.same(m1, m2, z), Hp.Agree(List.append(&2, U32, rest, ys), m1, m2), h))

def lp.mem_app_mid(xs: List<&2, U32>, +z: U32, +ys: List<&2, U32>) ->
  {K.Mem(List.append(&2, U32, xs, Con{z, ys}), z) == True{} : Bool}:
  match xs:
    case Nil{}:
      lp.mem_hd(z, ys)
    case Con{+h, rest}:
      K.bool.or_r(U32.is_eq(h, z), K.Mem(List.append(&2, U32, rest, Con{z, ys}), z), lp.mem_app_mid(rest, z, ys))

# the LN of the cells after a node's field: the node's
def lp.sf1_ln(+e: lp.E, +N2: List<&2, U32>, +n: U32, +nw0: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: P.cp.SameF1(lp.LN(e, List.append(&2, U32, N2, Con{n, nw0})), m1, m2)) -> P.cp.SameF1(Con{n, lp.LN(e, nw0)}, m1, m2):
  lp.sf1_suf(N2, Con{n, lp.LN(e, nw0)}, m1, m2,
    (%lp.app_assoc(N2, Con{n, nw0}, Con{lp.croot(e), Nil{}}) : P.cp.SameF1(_, m1, m2); h))

def lp.la_eq(+e: lp.E, +N2: List<&2, U32>, +n: U32, +nw0: List<&2, U32>) ->
  {lp.LA(e, List.append(&2, U32, N2, Con{n, nw0})) == List.append(&2, U32, N2, Con{n, lp.LA(e, nw0)}) : List<&2, U32>}:
  lp.app_assoc(N2, Con{n, nw0}, Con{lp.croot(e), lp.L0(e)})

def lp.ln_mem(+e: lp.E, +N2: List<&2, U32>, +n: U32, +nw0: List<&2, U32>) ->
  {K.Mem(lp.LN(e, List.append(&2, U32, N2, Con{n, nw0})), n) == True{} : Bool}:
  (%Equal.sym(List<&2, U32>, lp.LN(e, List.append(&2, U32, N2, Con{n, nw0})), List.append(&2, U32, N2, Con{n, lp.LN(e, nw0)}),
      lp.app_assoc(N2, Con{n, nw0}, Con{lp.croot(e), Nil{}})) : {K.Mem(_, n) == True{} : Bool};
    lp.mem_app_mid(N2, n, lp.LN(e, nw0)))

# the Kid of a field from what the field law gives
def lp.mk_kid(+e: lp.E, +Pk: lp.Pc, +k: Nat, +f: Nat, +s: U32, +n: U32, +cj: Nat, +m: Cr.Cir.Cells, +Nk: List<&2, U32>, +o: U32,
  +hk2: {Hp.Fd(k, m, n) == o : U32},
  +hsrc: lp.Src(e, Pk, f, Hp.Fd(k, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj)),
  +hout: lp.Out(e, Pk, Nat.add(f, lp.N0(e)), o, lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj), m),
  +hw: {lp.AllW(Hp.V.cells(Nat.add(f, lp.N0(e)), m, o), e, Nk) == True{} : Bool},
  +hcv: {HpC.cnt.sub(Nk, Hp.V.cells(Nat.add(f, lp.N0(e)), m, o)) == True{} : Bool}) ->
  lp.Kid(False{}, e, Pk, k, f, s, n, cj, m, Nk):
  %Equal.sym(U32, Hp.Fd(k, m, n), o, hk2) :
    (lp.Src(e, Pk, f, Hp.Fd(k, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj)) &
      (lp.Out(e, Pk, Nat.add(f, lp.N0(e)), _, lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj), m) &
        {lp.AllW(Hp.V.cells(Nat.add(f, lp.N0(e)), m, _), e, Nk) && HpC.cnt.sub(Nk, Hp.V.cells(Nat.add(f, lp.N0(e)), m, _)) == True{} : Bool}))
  Tuple{hsrc, Tuple{hout, K.bool.and_i(lp.AllW(Hp.V.cells(Nat.add(f, lp.N0(e)), m, o), e, Nk),
    HpC.cnt.sub(Nk, Hp.V.cells(Nat.add(f, lp.N0(e)), m, o)), hw, hcv)}}

# a copied field keeps its copy while the loop copies the next field
# a node's source is a term cell (or an auxiliary one)
# -----------------------------------------------------------------------------
# a kid's copy survives later stores (lp.k.*)
# -----------------------------------------------------------------------------

def lp.k.same_sym(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.V.same(m2, m, c) == True{} : Bool}:
  +e0 = HpV.agree.same.f0(m, m2, c, h)
  +e2 = HpV.agree.same.f2(m, m2, c, h)
  +e3 = HpV.agree.same.f3(m, m2, c, h)
  K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m2, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m2, c)),
    U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m2, c)),
    K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m2, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m2, c)),
      HpV.agree.u32.eq.of(Hp.Fd(0n, m, c), Hp.Fd(0n, m2, c), Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)),
      HpV.agree.u32.eq.of(Hp.Fd(2n, m, c), Hp.Fd(2n, m2, c), Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2))),
    HpV.agree.u32.eq.of(Hp.Fd(3n, m, c), Hp.Fd(3n, m2, c), Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3)))

def lp.k.gd_ag(+e: lp.E, +m: Cr.Cir.Cells, +h: lp.GD(e, m)) ->
  {Hp.Agree(P.cp.in_cells(lp.L0(e), lp.x(e)), lp.m0(e), m) == True{} : Bool}:
  +A1 = Hp.Agree(P.cp.in_cells(lp.L0(e), lp.x(e)), lp.m0(e), m)
  +B1 = P.cp.same_f1(lp.ns(e), lp.m0(e), m)
  K.bool.and_l(A1, B1, K.bool.and_l(Bool.and(A1, B1), Bool.and(Hp.H(lp.x(e), lp.st0(e), lp.L0(e), lp.rs(e), lp.fs(e), lp.chf(e)), Nat.is_le(List.length(&2, Hp.Rt, lp.rs(e)), 64n)), h))

def lp.k.via0(+e: lp.E, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells, +z: U32,
  +ha2: {Hp.Agree(P.cp.in_cells(lp.L0(e), lp.x(e)), lp.m0(e), m2) == True{} : Bool},
  +ha3: {Hp.Agree(P.cp.in_cells(lp.L0(e), lp.x(e)), lp.m0(e), m3) == True{} : Bool},
  +hm: {K.Mem(P.cp.in_cells(lp.L0(e), lp.x(e)), z) == True{} : Bool}) -> {Hp.V.same(m2, m3, z) == True{} : Bool}:
  +ic = P.cp.in_cells(lp.L0(e), lp.x(e))
  +m0 = lp.m0(e)
  HpV.agree.same.trans(m2, m0, m3, z, lp.k.same_sym(m0, m2, z, P.cp.agree_mem(ic, m0, m2, z, ha2, hm)),
    P.cp.agree_mem(ic, m0, m3, z, ha3, hm))

# the cells that a copy's read visits agree on two heaps that agree on the
# copy's cells and on the cells at the call
def lp.k.fr_agree(cs: List<&2, U32>, +e: lp.E, +Nk: List<&2, U32>, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +hw: {lp.AllW(cs, e, Nk) == True{} : Bool}, +hA: {Hp.Agree(Nk, m2, m3) == True{} : Bool},
  +ha2: {Hp.Agree(P.cp.in_cells(lp.L0(e), lp.x(e)), lp.m0(e), m2) == True{} : Bool},
  +ha3: {Hp.Agree(P.cp.in_cells(lp.L0(e), lp.x(e)), lp.m0(e), m3) == True{} : Bool}) ->
  {Hp.Agree(cs, m2, m3) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+z, rest}:
      +L0 = lp.L0(e)
      +x = lp.x(e)
      +m0 = lp.m0(e)
      +hz = K.bool.and_l(lp.InW(e, Nk, z), lp.AllW(rest, e, Nk), hw)
      +hr = K.bool.and_r(lp.InW(e, Nk, z), lp.AllW(rest, e, Nk), hw)
      +hs = P.cp.or_elim(K.Mem(lp.Lx(e, Nk), z), Hp.V.img(x, m0, z), {Hp.V.same(m2, m3, z) == True{} : Bool}, hz,
        hm => P.cp.or_elim(K.Mem(Nk, z), K.Mem(L0, z), {Hp.V.same(m2, m3, z) == True{} : Bool},
          (%HpC.cnt.mem.append(Nk, L0, z) : {_ == True{} : Bool}; hm),
          hn => P.cp.agree_mem(Nk, m2, m3, z, hA, hn),
          hl => lp.k.via0(e, m2, m3, z, ha2, ha3,
            P.cp.in_cells_mem(L0, x, z, K.bool.or_l(K.Mem(L0, z), U32.is_le(z, Hp.Cx.im(x)), hl)))),
        hi => lp.k.via0(e, m2, m3, z, ha2, ha3,
          P.cp.in_cells_mem(L0, x, z, K.bool.or_r(K.Mem(L0, z), U32.is_le(z, Hp.Cx.im(x)),
            K.bool.and_r(Bool.not(U32.is_zero(z)), U32.is_le(z, Hp.Cx.im(x)),
              K.bool.and_l(Bool.not(U32.is_zero(z)) && U32.is_le(z, Hp.Cx.im(x)), Hp.Fl(m0, z, Mc.F.static()), hi))))))
      K.bool.and_i(Hp.V.same(m2, m3, z), Hp.Agree(rest, m2, m3), hs, lp.k.fr_agree(rest, e, Nk, m2, m3, hr, hA, ha2, ha3))

def lp.k.t3a(t: lp.T3) -> Bool:
  match t:
    case lp.T3{a, _, _}:
      a

def lp.k.t3b(t: lp.T3) -> Maybe<&2, Bk.Term>:
  match t:
    case lp.T3{_, b, _}:
      b

def lp.k.t3c(t: lp.T3) -> Maybe<&2, Bk.Term>:
  match t:
    case lp.T3{_, _, c}:
      c

# the facts of an auxiliary piece's source
def lp.k.asrc(+e: lp.E, +tg: U32, +a: Bk.Term, +b: Bk.Term, +f: Nat, +s: U32, +cj: Nat,
  +hsrc: lp.Src(e, lp.Pc.a{tg, a, b}, 1n+f, s, cj)) ->
  ({Bool.and(Hp.V.aux.chk(lp.m0(e), s, tg), lp.axt(tg)) == True{} : Bool} &
    ({Hp.V.tm(f, lp.x(e), lp.m0(e), Hp.Fd(2n, lp.m0(e), s), lp.D(e, lp.dk(lp.bk(U32.to_nat(tg), 2n), cj))) == Some{a} : Maybe<&2, Bk.Term>} &
      {Hp.V.tm(f, lp.x(e), lp.m0(e), Hp.Fd(3n, lp.m0(e), s), lp.D(e, cj)) == Some{b} : Maybe<&2, Bk.Term>})):
  +m0 = lp.m0(e)
  +T : lp.T3 = lp.T3{Bool.and(Hp.V.aux.chk(m0, s, tg), lp.axt(tg)), Hp.V.tm(f, lp.x(e), m0, Hp.Fd(2n, m0, s), lp.D(e, lp.dk(lp.bk(U32.to_nat(tg), 2n), cj))),
    Hp.V.tm(f, lp.x(e), m0, Hp.Fd(3n, m0, s), lp.D(e, cj))}
  +U : lp.T3 = lp.T3{True{}, Some{a}, Some{b}}
  (Equal.cong(lp.T3, Bool, lp.k.t3a, T, U, hsrc),
    (Equal.cong(lp.T3, Maybe<&2, Bk.Term>, lp.k.t3b, T, U, hsrc), Equal.cong(lp.T3, Maybe<&2, Bk.Term>, lp.k.t3c, T, U, hsrc)))

# an auxiliary piece's tag is T.pair or T.rwt_pf
def lp.k.pa(P: lp.Pc) -> Bool:
  match P:
    case lp.Pc.t{_}:
      True{}
    case lp.Pc.a{tg, _, _}:
      lp.axt(tg)

def lp.k.src_pa(+e: lp.E, P: lp.Pc, g: Nat, +s: U32, +cj: Nat, +hsrc: lp.Src(e, P, g, s, cj)) -> {lp.k.pa(P) == True{} : Bool}:
  match P:
    case lp.Pc.t{_}:
      {==}
    case lp.Pc.a{+tg, +a, +b}:
      match g:
        case 0n:
          K.bool.tf({lp.axt(tg) == True{} : Bool}, hsrc)
        case 1n++f:
          +m0 = lp.m0(e)
          lp.u3({Bool.and(Hp.V.aux.chk(m0, s, tg), lp.axt(tg)) == True{} : Bool},
            {Hp.V.tm(f, lp.x(e), m0, Hp.Fd(2n, m0, s), lp.D(e, lp.dk(lp.bk(U32.to_nat(tg), 2n), cj))) == Some{a} : Maybe<&2, Bk.Term>},
            {Hp.V.tm(f, lp.x(e), m0, Hp.Fd(3n, m0, s), lp.D(e, cj)) == Some{b} : Maybe<&2, Bk.Term>},
            {lp.axt(tg) == True{} : Bool},
            lp.k.asrc(e, tg, a, b, f, s, cj, hsrc),
            h1 => _ => _ => K.bool.and_r(Hp.V.aux.chk(m0, s, tg), lp.axt(tg), h1))

def lp.k.axt_mask(+tg: U32, +h: {lp.axt(tg) == True{} : Bool}) -> {Hs.Tbl.mask(tg) == 3 : U32}:
  P.cp.or_elim(U32.is_eq(tg, 23), U32.is_eq(tg, 24), {Hs.Tbl.mask(tg) == 3 : U32}, h,
    h23 => (%Equal.sym(U32, tg, 23, P.cp.u32_is_eq_ok(tg, 23, h23)) : {Hs.Tbl.mask(_) == 3 : U32}; {==}),
    h24 => (%Equal.sym(U32, tg, 24, P.cp.u32_is_eq_ok(tg, 24, h24)) : {Hs.Tbl.mask(_) == 3 : U32}; {==}))

def lp.k.t4a(t: lp.T4) -> Bool:
  match t:
    case lp.T4{a, _, _, _}:
      a

def lp.k.t4b(t: lp.T4) -> Maybe<&2, Bk.Term>:
  match t:
    case lp.T4{_, b, _, _}:
      b

# the copy of an auxiliary piece keeps its read on a heap that agrees on its cells
def lp.k.out_fra(F: Nat, +e: lp.E, +tg: U32, +a: Bk.Term, +b: Bk.Term, +o: U32, +cj: Nat, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +hax: {lp.axt(tg) == True{} : Bool},
  +ha: {Hp.Agree(Hp.V.cells(1n+F, m2, o), m2, m3) == True{} : Bool},
  +hout: lp.Out(e, lp.Pc.a{tg, a, b}, 1n+F, o, cj, m2)) -> lp.Out(e, lp.Pc.a{tg, a, b}, 1n+F, o, cj, m3):
  match F:
    case 0n:
      +x = lp.x(e)
      +d2 = lp.dk(lp.bk(U32.to_nat(tg), 2n), cj)
      +R : lp.T4 = lp.T4{True{}, Some{lp.out(e, a, d2)}, Some{lp.out(e, b, cj)}, True{}}
      +L : lp.T4 = lp.T4{Hp.V.aux.chk(m2, o, tg), Hp.V.tm(0n, x, m2, Hp.Fd(2n, m2, o), d2), Hp.V.tm(0n, x, m2, Hp.Fd(3n, m2, o), cj), Hp.V.rc(1n, m2, o, cj)}
      P.cp.none_ne_some(Bk.Term, lp.Out(e, lp.Pc.a{tg, a, b}, 1n, o, cj, m3), lp.out(e, a, d2),
        Equal.cong(lp.T4, Maybe<&2, Bk.Term>, lp.k.t4b, L, R, hout))
    case 1n++fp:
      +x = lp.x(e)
      +d2 = lp.dk(lp.bk(U32.to_nat(tg), 2n), cj)
      +R : lp.T4 = lp.T4{True{}, Some{lp.out(e, a, d2)}, Some{lp.out(e, b, cj)}, True{}}
      +F1 : Nat = 1n+fp
      +C2 = Hp.V.cells(F1, m2, Hp.Fd(2n, m2, o))
      +C3 = Hp.V.cells(F1, m2, Hp.Fd(3n, m2, o))
      +L : lp.T4 = lp.T4{Hp.V.aux.chk(m2, o, tg), Hp.V.tm(F1, x, m2, Hp.Fd(2n, m2, o), d2), Hp.V.tm(F1, x, m2, Hp.Fd(3n, m2, o), cj), Hp.V.rc(1n+F1, m2, o, cj)}
      +hchk = Equal.cong(lp.T4, Bool, lp.k.t4a, L, R, hout)
      lp.u2({Hp.Tg(m2, o) == tg : U32}, {Hp.Fl(m2, o, Mc.F.build()) == False{} : Bool},
        lp.Out(e, lp.Pc.a{tg, a, b}, 1n+F1, o, cj, m3),
        P.cp.vaux_chk_not_build(m2, o, tg, hchk),
        etg => hnb => (
          +emk : {Hp.V.mask(m2, o) == 3 : U32} = Equal.trans(U32, Hp.V.mask(m2, o), Hs.Tbl.mask(Hp.Tg(m2, o)), 3,
            P.cp.vmask_not_build(m2, o, hnb),
            Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m2, o)), Hs.Tbl.mask(tg), 3,
              Equal.cong(U32, U32, w => Hs.Tbl.mask(w), Hp.Tg(m2, o), tg, etg), lp.k.axt_mask(tg, hax)))
          +RS = Hp.V.app(U32.and(Hp.V.mask(m2, o), 1), C2, Hp.V.app(U32.and(Hp.V.mask(m2, o), 2), C3, []))
          +hso = K.bool.and_l(Hp.V.same(m2, m3, o), Hp.Agree(RS, m2, m3), ha)
          +hrest = K.bool.and_r(Hp.V.same(m2, m3, o), Hp.Agree(RS, m2, m3), ha)
          +hr3 = {(%emk : {Hp.Agree(Hp.V.app(U32.and(_, 1), C2, Hp.V.app(U32.and(_, 2), C3, [])), m2, m3) == True{} : Bool}; hrest) :
            {Hp.Agree(Hp.V.app(U32.and(3, 1), C2, Hp.V.app(U32.and(3, 2), C3, [])), m2, m3) == True{} : Bool}}
          +ha2 = HpV.agree.app.l(U32.and(3, 1), C2, Hp.V.app(U32.and(3, 2), C3, []), m2, m3, {==}, hr3)
          +ha3 = HpV.agree.app.l(U32.and(3, 2), C3, [], m2, m3, {==},
            HpV.agree.app.r(U32.and(3, 1), C2, Hp.V.app(U32.and(3, 2), C3, []), m2, m3, hr3))
          +e0 = HpV.agree.same.f0(m2, m3, o, hso)
          +e2 = HpV.agree.same.f2(m2, m3, o, hso)
          +e3 = HpV.agree.same.f3(m2, m3, o, hso)
          +echk = HpV.view.frame.aux_chk_eq(m2, m3, o, tg, e0, e2, e3, hnb,
            HpV.view.frame.cells_head_f0(fp, m2, m3, Hp.Fd(2n, m2, o), ha2),
            HpV.view.frame.cells_head_f0(fp, m2, m3, Hp.Fd(3n, m2, o), ha3))
          +et2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(F1, x, m3, Hp.Fd(2n, m3, o), d2), Hp.V.tm(F1, x, m3, Hp.Fd(2n, m2, o), d2),
            Hp.V.tm(F1, x, m2, Hp.Fd(2n, m2, o), d2),
            Equal.cong(U32, Maybe<&2, Bk.Term>, c => Hp.V.tm(F1, x, m3, c, d2), Hp.Fd(2n, m3, o), Hp.Fd(2n, m2, o), e2),
            Hp.view.frame(F1, x, m2, m3, Hp.Fd(2n, m2, o), d2, ha2))
          +et3 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(F1, x, m3, Hp.Fd(3n, m3, o), cj), Hp.V.tm(F1, x, m3, Hp.Fd(3n, m2, o), cj),
            Hp.V.tm(F1, x, m2, Hp.Fd(3n, m2, o), cj),
            Equal.cong(U32, Maybe<&2, Bk.Term>, c => Hp.V.tm(F1, x, m3, c, cj), Hp.Fd(3n, m3, o), Hp.Fd(3n, m2, o), e3),
            Hp.view.frame(F1, x, m2, m3, Hp.Fd(3n, m2, o), cj, ha3))
          +erc = Hp.view.rc_frame(1n+F1, m2, m3, o, cj, ha)
          %Equal.sym(Bool, Hp.V.aux.chk(m3, o, tg), Hp.V.aux.chk(m2, o, tg), echk) :
            {lp.T4{_, Hp.V.tm(F1, x, m3, Hp.Fd(2n, m3, o), d2), Hp.V.tm(F1, x, m3, Hp.Fd(3n, m3, o), cj), Hp.V.rc(1n+F1, m3, o, cj)} == R : lp.T4}
          %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(F1, x, m3, Hp.Fd(2n, m3, o), d2), Hp.V.tm(F1, x, m2, Hp.Fd(2n, m2, o), d2), et2) :
            {lp.T4{Hp.V.aux.chk(m2, o, tg), _, Hp.V.tm(F1, x, m3, Hp.Fd(3n, m3, o), cj), Hp.V.rc(1n+F1, m3, o, cj)} == R : lp.T4}
          %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(F1, x, m3, Hp.Fd(3n, m3, o), cj), Hp.V.tm(F1, x, m2, Hp.Fd(3n, m2, o), cj), et3) :
            {lp.T4{Hp.V.aux.chk(m2, o, tg), Hp.V.tm(F1, x, m2, Hp.Fd(2n, m2, o), d2), _, Hp.V.rc(1n+F1, m3, o, cj)} == R : lp.T4}
          %Equal.sym(Bool, Hp.V.rc(1n+F1, m3, o, cj), Hp.V.rc(1n+F1, m2, o, cj), erc) :
            {lp.T4{Hp.V.aux.chk(m2, o, tg), Hp.V.tm(F1, x, m2, Hp.Fd(2n, m2, o), d2), Hp.V.tm(F1, x, m2, Hp.Fd(3n, m2, o), cj), _} == R : lp.T4}
          hout))

def lp.k.out_frg(G: Nat, +e: lp.E, +tg: U32, +a: Bk.Term, +b: Bk.Term, +o: U32, +cj: Nat, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +hax: {lp.axt(tg) == True{} : Bool},
  +ha: {Hp.Agree(Hp.V.cells(G, m2, o), m2, m3) == True{} : Bool},
  +hout: lp.Out(e, lp.Pc.a{tg, a, b}, G, o, cj, m2)) -> lp.Out(e, lp.Pc.a{tg, a, b}, G, o, cj, m3):
  match G:
    case 0n:
      K.bool.tf(lp.Out(e, lp.Pc.a{tg, a, b}, 0n, o, cj, m3), hout)
    case 1n++F:
      lp.k.out_fra(F, e, tg, a, b, o, cj, m2, m3, hax, ha, hout)

def lp.k.out_fr(+e: lp.E, P: lp.Pc, +G: Nat, +o: U32, +cj: Nat, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +hpa: {lp.k.pa(P) == True{} : Bool},
  +ha: {Hp.Agree(Hp.V.cells(G, m2, o), m2, m3) == True{} : Bool},
  +hout: lp.Out(e, P, G, o, cj, m2)) -> lp.Out(e, P, G, o, cj, m3):
  match P:
    case lp.Pc.t{u}:
      +x = lp.x(e)
      +R : lp.T2 = lp.T2{Some{lp.out(e, u, cj)}, True{}}
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(G, x, m3, o, cj), Hp.V.tm(G, x, m2, o, cj), Hp.view.frame(G, x, m2, m3, o, cj, ha)) :
        {lp.T2{_, Hp.V.rc(G, m3, o, cj)} == R : lp.T2}
      %Equal.sym(Bool, Hp.V.rc(G, m3, o, cj), Hp.V.rc(G, m2, o, cj), Hp.view.rc_frame(G, m2, m3, o, cj, ha)) :
        {lp.T2{Hp.V.tm(G, x, m2, o, cj), _} == R : lp.T2}
      hout
    case lp.Pc.a{+tg, +a, +b}:
      lp.k.out_frg(G, e, tg, a, b, o, cj, m2, m3, hpa, ha, hout)

def lp.kid_fr(z: Bool, +e: lp.E, +Pk: lp.Pc, +k: Nat, +f: Nat, +s: U32, +n: U32, +cj: Nat, +m2: Cr.Cir.Cells,
  +m3: Cr.Cir.Cells, +Nk: List<&2, U32>, +nw0: List<&2, U32>,
  hkid: lp.Kid(z, e, Pk, k, f, s, n, cj, m2, Nk),
  +hfd: {Hp.Fd(k, m3, n) == Hp.Fd(k, m2, n) : U32},
  +hA: {Hp.Agree(Nk, m2, m3) == True{} : Bool},
  +hB: {Hp.Agree(lp.LA(e, nw0), m2, m3) == True{} : Bool},
  +hgd2: lp.GD(e, m2), +hgd3: lp.GD(e, m3)) ->
  lp.Kid(z, e, Pk, k, f, s, n, cj, m3, Nk):
  match z:
    case True{}:
      %Equal.sym(U32, Hp.Fd(k, m3, n), Hp.Fd(k, m2, n), hfd) : {lp.KP{_, Nk} == lp.KP{Hp.Fd(k, lp.m0(e), s), Nil{}} : lp.KP}
      hkid
    case False{}:
      +m0 = lp.m0(e)
      +sk = Hp.Fd(k, m0, s)
      +cjk = lp.dk(lp.bk(U32.to_nat(Hp.Tg(m0, s)), k), cj)
      +G = Nat.add(f, lp.N0(e))
      +o = Hp.Fd(k, m2, n)
      %Equal.sym(U32, Hp.Fd(k, m3, n), o, hfd) :
        (lp.Src(e, Pk, f, sk, cjk) & (lp.Out(e, Pk, G, _, cjk, m3) &
          {lp.AllW(Hp.V.cells(G, m3, _), e, Nk) && HpC.cnt.sub(Nk, Hp.V.cells(G, m3, _)) == True{} : Bool}))
      lp.u2t(lp.Src(e, Pk, f, sk, cjk),
        (lp.Out(e, Pk, G, o, cjk, m2) & {lp.AllW(Hp.V.cells(G, m2, o), e, Nk) && HpC.cnt.sub(Nk, Hp.V.cells(G, m2, o)) == True{} : Bool}),
        (lp.Src(e, Pk, f, sk, cjk) & (lp.Out(e, Pk, G, o, cjk, m3) &
          {lp.AllW(Hp.V.cells(G, m3, o), e, Nk) && HpC.cnt.sub(Nk, Hp.V.cells(G, m3, o)) == True{} : Bool})),
        hkid,
        hs => rest => lp.u2(lp.Out(e, Pk, G, o, cjk, m2),
          {lp.AllW(Hp.V.cells(G, m2, o), e, Nk) && HpC.cnt.sub(Nk, Hp.V.cells(G, m2, o)) == True{} : Bool},
          (lp.Src(e, Pk, f, sk, cjk) & (lp.Out(e, Pk, G, o, cjk, m3) &
            {lp.AllW(Hp.V.cells(G, m3, o), e, Nk) && HpC.cnt.sub(Nk, Hp.V.cells(G, m3, o)) == True{} : Bool})),
          rest,
          hout => hwc => (
            +hw = K.bool.and_l(lp.AllW(Hp.V.cells(G, m2, o), e, Nk), HpC.cnt.sub(Nk, Hp.V.cells(G, m2, o)), hwc)
            +ha = lp.k.fr_agree(Hp.V.cells(G, m2, o), e, Nk, m2, m3, hw, hA, lp.k.gd_ag(e, m2, hgd2), lp.k.gd_ag(e, m3, hgd3))
            +ec = P.cp.vcells_frame(G, m2, m3, o, ha)
            Tuple{hs, Tuple{lp.k.out_fr(e, Pk, G, o, cjk, m2, m3, lp.k.src_pa(e, Pk, f, sk, cjk, hs), ha, hout),
              (%Equal.sym(List<&2, U32>, Hp.V.cells(G, m3, o), Hp.V.cells(G, m2, o), ec) :
                {lp.AllW(_, e, Nk) && HpC.cnt.sub(Nk, _) == True{} : Bool}; hwc)}})))

def lp.t3a(t: lp.T3) -> Bool:
  match t:
    case lp.T3{a, _, _}:
      a

def lp.tagof_lt(+tg: U32, +h: {U32.is_lt(Hp.V.tag.of(tg), 25) == True{} : Bool}) -> {U32.is_lt(tg, 25) == True{} : Bool}:
  K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22),
    {U32.is_lt(Bool.pick(U32, U32.is_le(19, tg) && U32.is_le(tg, 22), 10, tg), 25) == True{} : Bool} -> {U32.is_lt(tg, 25) == True{} : Bool},
    hc => h2 => P.cp.u32_lt_of_le_lt(tg, 22, 25, K.bool.and_r(U32.is_le(19, tg), U32.is_le(tg, 22), hc), {==}),
    hc => h2 => (%hc : {U32.is_lt(Bool.pick(U32, _, 10, tg), 25) == True{} : Bool}; h2))(h)

def lp.src_tg(+e: lp.E, +P: lp.Pc, +f: Nat, +s: U32, +cj: Nat, +hsrc: lp.Src(e, P, 1n+f, s, cj)) ->
  {U32.is_lt(Hp.Tg(lp.m0(e), s), 25) == True{} : Bool}:
  match P:
    case lp.Pc.t{u}:
      lp.tagof_lt(Hp.Tg(lp.m0(e), s),
        (%Equal.sym(U32, Hp.V.tag.of(Hp.Tg(lp.m0(e), s)), Hp.V.tag(u), Hp.view.tag(1n+f, lp.x(e), lp.m0(e), s, lp.D(e, cj), u, hsrc)) :
          {U32.is_lt(_, 25) == True{} : Bool}; PR.pr.vtag_lt25(u)))
    case lp.Pc.a{tg, a, b}:
      +m0 = lp.m0(e)
      +h1 = Equal.cong(lp.T3, Bool, lp.t3a,
        lp.T3{Bool.and(Hp.V.aux.chk(m0, s, tg), lp.axt(tg)), Hp.V.tm(f, lp.x(e), m0, Hp.Fd(2n, m0, s), lp.D(e, lp.dk(lp.bk(U32.to_nat(tg), 2n), cj))),
          Hp.V.tm(f, lp.x(e), m0, Hp.Fd(3n, m0, s), lp.D(e, cj))}, lp.T3{True{}, Some{a}, Some{b}}, hsrc)
      +hc = K.bool.and_l(Hp.V.aux.chk(m0, s, tg), lp.axt(tg), h1)
      +hl = K.bool.and_r(Hp.V.aux.chk(m0, s, tg), lp.axt(tg), h1)
      +A = Bool.not(U32.is_zero(s))
      +B = U32.is_eq(Hp.Tg(m0, s), tg)
      +C = Bool.not(Hp.Fl(m0, s, Mc.F.build()))
      +D = Hp.V.fv.ok(m0, s)
      +E = Hp.V.st.ok(m0, s)
      +h4 = K.bool.and_l(A && B && C && D, E, hc)
      +h3 = K.bool.and_l(A && B && C, D, h4)
      +h2 = K.bool.and_l(A && B, C, h3)
      +hb = K.bool.and_r(A, B, h2)
      %Equal.sym(U32, Hp.Tg(m0, s), tg, P.cp.u32_is_eq_ok(Hp.Tg(m0, s), tg, hb)) : {U32.is_lt(_, 25) == True{} : Bool}
      lp.k.axt_lt(tg, hl)

# -----------------------------------------------------------------------------
# the kids of a node's source (lp.k.*)
# -----------------------------------------------------------------------------

# a node's source is no BUILD cell, and its STATIC check holds
def lp.k.nbst(+e: lp.E, +P: lp.Pc, +f: Nat, +s: U32, +cj: Nat, +hsrc: lp.Src(e, P, 1n+f, s, cj)) ->
  ({Hp.Fl(lp.m0(e), s, Mc.F.build()) == False{} : Bool} & {Hp.V.st.ok(lp.m0(e), s) == True{} : Bool}):
  match P:
    case lp.Pc.t{u}:
      +m = lp.m0(e)
      +x = lp.x(e)
      +d = lp.D(e, cj)
      +c = s
      +t = u
      +hc = Hp.view.chk(1n+f, x, m, s, d, u, hsrc)
      (P.cp.chk_not_build(x, m, s, d, u, hc),
        K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
          (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
          (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
          Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) && Hp.V.fv.ok(m, c),
          Hp.V.st.ok(m, c), hc))
    case lp.Pc.a{tg, a, b}:
      +m0 = lp.m0(e)
      lp.u3({Bool.and(Hp.V.aux.chk(m0, s, tg), lp.axt(tg)) == True{} : Bool},
        {Hp.V.tm(f, lp.x(e), m0, Hp.Fd(2n, m0, s), lp.D(e, lp.dk(lp.bk(U32.to_nat(tg), 2n), cj))) == Some{a} : Maybe<&2, Bk.Term>},
        {Hp.V.tm(f, lp.x(e), m0, Hp.Fd(3n, m0, s), lp.D(e, cj)) == Some{b} : Maybe<&2, Bk.Term>},
        ({Hp.Fl(m0, s, Mc.F.build()) == False{} : Bool} & {Hp.V.st.ok(m0, s) == True{} : Bool}),
        lp.k.asrc(e, tg, a, b, f, s, cj, hsrc),
        h1 => _ => _ => (
          +hac = K.bool.and_l(Hp.V.aux.chk(m0, s, tg), lp.axt(tg), h1)
          lp.u2({Hp.Tg(m0, s) == tg : U32}, {Hp.Fl(m0, s, Mc.F.build()) == False{} : Bool},
            ({Hp.Fl(m0, s, Mc.F.build()) == False{} : Bool} & {Hp.V.st.ok(m0, s) == True{} : Bool}),
            P.cp.vaux_chk_not_build(m0, s, tg, hac),
            _ => nb => (nb, P.cp.aux_chk_st(m0, s, tg, hac)))))

def lp.k.vapp_l(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hb: {U32.is_zero(b) == False{} : Bool}, +h: {Hp.V.all.in(Hp.V.app(b, xs, rest), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(xs, x, st, L) == True{} : Bool}:
  +h1 = {(%hb :
    {Hp.V.all.in(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), x, st, L) == True{} : Bool}; h) :
    {Hp.V.all.in(List.append(&2, U32, xs, rest), x, st, L) == True{} : Bool}}
  P.cp.all_in_append_l(xs, rest, x, st, L, h1)

def lp.k.vapp_r(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(Hp.V.app(b, xs, rest), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(rest, x, st, L) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.V.all.in(rest, x, st, L) == True{} : Bool},
    ht => (%ht :
      {Hp.V.all.in(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), x, st, L) == True{} : Bool}; h),
    hf => P.cp.all_in_append_r(xs, rest, x, st, L,
      (%hf :
        {Hp.V.all.in(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), x, st, L) == True{} : Bool}; h)))

def lp.k.kci_k(k: Nat, +f: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +mk: U32,
  +hk: {U32.is_zero(U32.and(mk, Hp.V.bit(k))) == False{} : Bool},
  +htl: {Hp.V.all.in(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)),
    Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), [])), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  match k:
    case 0n:
      K.bool.tf({Hp.V.all.in(Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(0n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool},
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(mk, 0)), False{},
          Equal.cong(U32, Bool, z => U32.is_zero(z), 0, U32.and(mk, 0), Equal.sym(U32, U32.and(mk, 0), 0, Hs.mask.and_zero(mk))), hk))
    case 1n:
      K.bool.tf({Hp.V.all.in(Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool},
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(mk, 0)), False{},
          Equal.cong(U32, Bool, z => U32.is_zero(z), 0, U32.and(mk, 0), Equal.sym(U32, U32.and(mk, 0), 0, Hs.mask.and_zero(mk))), hk))
    case 2n:
      +m = Lg.St.cells(st)
      lp.k.vapp_l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), x, st, L, hk, htl)
    case 3n:
      +m = Lg.St.cells(st)
      +hr1 = lp.k.vapp_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), x, st, L, htl)
      lp.k.vapp_l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [], x, st, L, hk, hr1)
    case 4n+p:
      K.bool.tf({Hp.V.all.in(Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(4n+p, Lg.St.cells(st), c)), x, st, L) == True{} : Bool},
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(mk, 0)), False{},
          Equal.cong(U32, Bool, z => U32.is_zero(z), 0, U32.and(mk, 0), Equal.sym(U32, U32.and(mk, 0), 0, Hs.mask.and_zero(mk))), hk))

def lp.k.kci(+k: Nat, +f: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +mk: U32,
  +emk: {Hp.V.mask(Lg.St.cells(st), c) == mk : U32},
  +hk: {U32.is_zero(U32.and(mk, Hp.V.bit(k))) == False{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(1n+f, Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +h0 = {(%emk : {Hp.V.all.in(Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
    Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))}, x, st, L) == True{} : Bool}; hall) :
    {Hp.V.all.in(Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))}, x, st, L) == True{} : Bool}}
  +htl = K.bool.and_r(Hp.V.in(x, st, L, c),
    Hp.V.all.in(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), x, st, L), h0)
  lp.k.kci_k(k, f, x, st, L, c, mk, hk, htl)

# a STATIC cell's counted part in field k is STATIC
def lp.k.stk(k: Nat, +m: Cr.Cir.Cells, +s: U32, +M: U32,
  +hb: {U32.is_zero(U32.and(M, Hp.V.bit(k))) == False{} : Bool},
  +h: {Hp.V.all.static(Hp.V.opt(U32.and(M, 1), Hp.Fd(2n, m, s), Hp.V.opt(U32.and(M, 2), Hp.Fd(3n, m, s), [])), m) == True{} : Bool}) ->
  {Hp.Fl(m, Hp.Fd(k, m, s), Mc.F.static()) == True{} : Bool}:
  match k:
    case 0n:
      K.bool.tf({Hp.Fl(m, Hp.Fd(0n, m, s), Mc.F.static()) == True{} : Bool},
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(M, 0)), False{},
          Equal.cong(U32, Bool, z => U32.is_zero(z), 0, U32.and(M, 0), Equal.sym(U32, U32.and(M, 0), 0, Hs.mask.and_zero(M))), hb))
    case 1n:
      K.bool.tf({Hp.Fl(m, Hp.Fd(1n, m, s), Mc.F.static()) == True{} : Bool},
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(M, 0)), False{},
          Equal.cong(U32, Bool, z => U32.is_zero(z), 0, U32.and(M, 0), Equal.sym(U32, U32.and(M, 0), 0, Hs.mask.and_zero(M))), hb))
    case 2n:
      +r = Hp.V.opt(U32.and(M, 2), Hp.Fd(3n, m, s), [])
      +h1 = {(%hb : {Hp.V.all.static(Bool.pick(List<&2, U32>, _, r, Con{Hp.Fd(2n, m, s), r}), m) == True{} : Bool}; h) :
        {Hp.V.all.static(Con{Hp.Fd(2n, m, s), r}, m) == True{} : Bool}}
      K.bool.and_l(Hp.Fl(m, Hp.Fd(2n, m, s), Mc.F.static()), Hp.V.all.static(r, m), h1)
    case 3n:
      +r = Hp.V.opt(U32.and(M, 2), Hp.Fd(3n, m, s), [])
      +h2 = K.bool.case(U32.is_zero(U32.and(M, 1)), {Hp.V.all.static(r, m) == True{} : Bool},
        hz => (%hz : {Hp.V.all.static(Bool.pick(List<&2, U32>, _, r, Con{Hp.Fd(2n, m, s), r}), m) == True{} : Bool}; h),
        hn => K.bool.and_r(Hp.Fl(m, Hp.Fd(2n, m, s), Mc.F.static()), Hp.V.all.static(r, m),
          (%hn : {Hp.V.all.static(Bool.pick(List<&2, U32>, _, r, Con{Hp.Fd(2n, m, s), r}), m) == True{} : Bool}; h)))
      +h3 = {(%hb : {Hp.V.all.static(Bool.pick(List<&2, U32>, _, [], Con{Hp.Fd(3n, m, s), []}), m) == True{} : Bool}; h2) :
        {Hp.V.all.static(Con{Hp.Fd(3n, m, s), []}, m) == True{} : Bool}}
      K.bool.and_l(Hp.Fl(m, Hp.Fd(3n, m, s), Mc.F.static()), Hp.V.all.static([], m), h3)
    case 4n+p:
      K.bool.tf({Hp.Fl(m, Hp.Fd(4n+p, m, s), Mc.F.static()) == True{} : Bool},
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(M, 0)), False{},
          Equal.cong(U32, Bool, z => U32.is_zero(z), 0, U32.and(M, 0), Equal.sym(U32, U32.and(M, 0), 0, Hs.mask.and_zero(M))), hb))

def lp.k.rwu(-a: U32, -b: U32, -F: U32 -> Type, e: {a == b : U32}, x: F(a)) -> F(b):
  %e : F(_)
  x

def lp.k.dd(b: Nat, +cj: Nat, +d0: Nat) -> {Nat.add(lp.dk(b, cj), d0) == Nat.add(Nat.add(cj, d0), b) : Nat}:
  match b:
    case 0n:
      Equal.sym(Nat, Nat.add(Nat.add(cj, d0), 0n), Nat.add(cj, d0), N.add_zero(Nat.add(cj, d0)))
    case 1n++c:
      Equal.trans(Nat, 1n+Nat.add(lp.dk(c, cj), d0), 1n+Nat.add(Nat.add(cj, d0), c), Nat.add(Nat.add(cj, d0), 1n+c),
        Equal.cong(Nat, Nat, v => 1n+v, Nat.add(lp.dk(c, cj), d0), Nat.add(Nat.add(cj, d0), c), lp.k.dd(c, cj, d0)),
        Equal.sym(Nat, Nat.add(Nat.add(cj, d0), 1n+c), 1n+Nat.add(Nat.add(cj, d0), c), N.add_succ_r(Nat.add(cj, d0), c)))

# a read under the table's binders is a read at the depth lp.dk
def lp.k.kdepth(+e: lp.E, +f: Nat, +c: U32, +cj: Nat, +k: Nat, +T: U32, +htl: {U32.is_lt(T, 25) == True{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +r: Maybe<&2, Bk.Term>,
  +ekid: {Hp.V.tm(f, lp.x(e), lp.m0(e), c, Nat.add(lp.D(e, cj), Hs.Tbl.bind(T, k))) == r : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(f, lp.x(e), lp.m0(e), c, lp.D(e, lp.dk(lp.bk(U32.to_nat(T), k), cj))) == r : Maybe<&2, Bk.Term>}:
  +b = lp.bk(U32.to_nat(T), k)
  +d0 = lp.d0(e)
  +e1 = lp.k.dd(b, cj, d0)
  +e2 = lp.bk_bind(T, htl, k, hk)
  +E : {Nat.add(lp.dk(b, cj), d0) == Nat.add(Nat.add(cj, d0), Hs.Tbl.bind(T, k)) : Nat} =
    Equal.trans(Nat, Nat.add(lp.dk(b, cj), d0), Nat.add(Nat.add(cj, d0), b), Nat.add(Nat.add(cj, d0), Hs.Tbl.bind(T, k)), e1,
      Equal.cong(Nat, Nat, v => Nat.add(Nat.add(cj, d0), v), b, Hs.Tbl.bind(T, k), e2))
  %Equal.sym(Nat, Nat.add(lp.dk(b, cj), d0), Nat.add(Nat.add(cj, d0), Hs.Tbl.bind(T, k)), E) :
    {Hp.V.tm(f, lp.x(e), lp.m0(e), c, _) == r : Maybe<&2, Bk.Term>}
  ekid

def lp.k.t3eq(+A: Bool, +B: Maybe<&2, Bk.Term>, +C: Maybe<&2, Bk.Term>, +b: Bk.Term, +c: Bk.Term,
  +eA: {A == True{} : Bool}, +eB: {B == Some{b} : Maybe<&2, Bk.Term>}, +eC: {C == Some{c} : Maybe<&2, Bk.Term>}) ->
  {lp.T3{A, B, C} == lp.T3{True{}, Some{b}, Some{c}} : lp.T3}:
  %Equal.sym(Bool, A, True{}, eA) : {lp.T3{_, B, C} == lp.T3{True{}, Some{b}, Some{c}} : lp.T3}
  %Equal.sym(Maybe<&2, Bk.Term>, B, Some{b}, eB) : {lp.T3{True{}, _, C} == lp.T3{True{}, Some{b}, Some{c}} : lp.T3}
  %Equal.sym(Maybe<&2, Bk.Term>, C, Some{c}, eC) : {lp.T3{True{}, Some{b}, _} == lp.T3{True{}, Some{b}, Some{c}} : lp.T3}
  {==}

# the auxiliary piece of a Mat/Eql/Rwt read
def lp.k.auxL(u: Bk.Term, +e: lp.E, +f2: Nat, +p: U32, +cj: Nat,
  +hau: {Hp.V.has_aux(Hp.V.tag(u)) == True{} : Bool},
  +hc: {Hp.V.aux.chk(lp.m0(e), p, Hp.V.aux.tag(u)) == True{} : Bool},
  +ea: {Hp.V.tm(f2, lp.x(e), lp.m0(e), Hp.Fd(2n, lp.m0(e), p), Nat.add(lp.D(e, cj), Hs.Tbl.bind(Hp.V.aux.tag(u), 2n))) == Hp.V.aux.a(u) : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.tm(f2, lp.x(e), lp.m0(e), Hp.Fd(3n, lp.m0(e), p), lp.D(e, cj)) == Hp.V.aux.b(u) : Maybe<&2, Bk.Term>}) ->
  lp.Src(e, lp.kpa(u), 1n+f2, p, cj):
  match u:
    case Bk.Term.Mat{_, +q1, +q2}:
      +m0 = lp.m0(e)
      +tg = Mc.T.pair()
      lp.k.t3eq(Bool.and(Hp.V.aux.chk(m0, p, tg), lp.axt(tg)),
        Hp.V.tm(f2, lp.x(e), m0, Hp.Fd(2n, m0, p), lp.D(e, lp.dk(lp.bk(U32.to_nat(tg), 2n), cj))),
        Hp.V.tm(f2, lp.x(e), m0, Hp.Fd(3n, m0, p), lp.D(e, cj)), q1, q2,
        K.bool.and_i(Hp.V.aux.chk(m0, p, tg), lp.axt(tg), hc, {==}),
        lp.k.kdepth(e, f2, Hp.Fd(2n, m0, p), cj, 2n, tg, {==}, {==}, Some{q1}, ea), eb)
    case Bk.Term.Eql{_, +q1, +q2}:
      +m0 = lp.m0(e)
      +tg = Mc.T.pair()
      lp.k.t3eq(Bool.and(Hp.V.aux.chk(m0, p, tg), lp.axt(tg)),
        Hp.V.tm(f2, lp.x(e), m0, Hp.Fd(2n, m0, p), lp.D(e, lp.dk(lp.bk(U32.to_nat(tg), 2n), cj))),
        Hp.V.tm(f2, lp.x(e), m0, Hp.Fd(3n, m0, p), lp.D(e, cj)), q1, q2,
        K.bool.and_i(Hp.V.aux.chk(m0, p, tg), lp.axt(tg), hc, {==}),
        lp.k.kdepth(e, f2, Hp.Fd(2n, m0, p), cj, 2n, tg, {==}, {==}, Some{q1}, ea), eb)
    case Bk.Term.Rwt{_, +q1, +q2}:
      +m0 = lp.m0(e)
      +tg = Mc.T.rwt_pf()
      lp.k.t3eq(Bool.and(Hp.V.aux.chk(m0, p, tg), lp.axt(tg)),
        Hp.V.tm(f2, lp.x(e), m0, Hp.Fd(2n, m0, p), lp.D(e, lp.dk(lp.bk(U32.to_nat(tg), 2n), cj))),
        Hp.V.tm(f2, lp.x(e), m0, Hp.Fd(3n, m0, p), lp.D(e, cj)), q1, q2,
        K.bool.and_i(Hp.V.aux.chk(m0, p, tg), lp.axt(tg), hc, {==}),
        lp.k.kdepth(e, f2, Hp.Fd(2n, m0, p), cj, 2n, tg, {==}, {==}, Some{q1}, ea), eb)
    case Bk.Term.Var{i}:
      K.bool.ff(lp.Src(e, lp.kpa(Bk.Term.Var{i}), 1n+f2, p, cj), hau)
    case Bk.Term.Ref{i}:
      K.bool.ff(lp.Src(e, lp.kpa(Bk.Term.Ref{i}), 1n+f2, p, cj), hau)
    case Bk.Term.Ann{q1, q2}:
      K.bool.ff(lp.Src(e, lp.kpa(Bk.Term.Ann{q1, q2}), 1n+f2, p, cj), hau)
    case Bk.Term.Let{q0, q1, q2}:
      K.bool.ff(lp.Src(e, lp.kpa(Bk.Term.Let{q0, q1, q2}), 1n+f2, p, cj), hau)
    case Bk.Term.Typ{q1}:
      K.bool.ff(lp.Src(e, lp.kpa(Bk.Term.Typ{q1}), 1n+f2, p, cj), hau)
    case Bk.Term.Min{q1, q2}:
      K.bool.ff(lp.Src(e, lp.kpa(Bk.Term.Min{q1, q2}), 1n+f2, p, cj), hau)
    case Bk.Term.All{q0, q1, q2}:
      K.bool.ff(lp.Src(e, lp.kpa(Bk.Term.All{q0, q1, q2}), 1n+f2, p, cj), hau)
    case Bk.Term.Lam{q0, q1}:
      K.bool.ff(lp.Src(e, lp.kpa(Bk.Term.Lam{q0, q1}), 1n+f2, p, cj), hau)
    case Bk.Term.App{q0, q1, q2}:
      K.bool.ff(lp.Src(e, lp.kpa(Bk.Term.App{q0, q1, q2}), 1n+f2, p, cj), hau)
    case Bk.Term.Sig{q0, q1, q2}:
      K.bool.ff(lp.Src(e, lp.kpa(Bk.Term.Sig{q0, q1, q2}), 1n+f2, p, cj), hau)
    case Bk.Term.Tup{q0, q1, q2}:
      K.bool.ff(lp.Src(e, lp.kpa(Bk.Term.Tup{q0, q1, q2}), 1n+f2, p, cj), hau)
    case Bk.Term.Prj{q1}:
      K.bool.ff(lp.Src(e, lp.kpa(Bk.Term.Prj{q1}), 1n+f2, p, cj), hau)
    case Bk.Term.Enu{q1}:
      K.bool.ff(lp.Src(e, lp.kpa(Bk.Term.Enu{q1}), 1n+f2, p, cj), hau)
    case Bk.Term.Lab{q1}:
      K.bool.ff(lp.Src(e, lp.kpa(Bk.Term.Lab{q1}), 1n+f2, p, cj), hau)
    case Bk.Term.Efq{}:
      K.bool.ff(lp.Src(e, lp.kpa(Bk.Term.Efq{}), 1n+f2, p, cj), hau)
    case Bk.Term.Rfl{}:
      K.bool.ff(lp.Src(e, lp.kpa(Bk.Term.Rfl{}), 1n+f2, p, cj), hau)

def lp.k.auxsrc(f: Nat, +e: lp.E, +u: Bk.Term, +s: U32, +cj: Nat,
  +hsrc: {Hp.V.tm(1n+f, lp.x(e), lp.m0(e), s, lp.D(e, cj)) == Some{u} : Maybe<&2, Bk.Term>},
  +ha: {Hp.V.has_aux(Hp.Tg(lp.m0(e), s)) == True{} : Bool},
  +hau: {Hp.V.has_aux(Hp.V.tag(u)) == True{} : Bool}) -> lp.Src(e, lp.kpa(u), f, Hp.Fd(3n, lp.m0(e), s), cj):
  match f:
    case 0n:
      Empty.absurd(lp.Src(e, lp.kpa(u), 0n, Hp.Fd(3n, lp.m0(e), s), cj), Hp.view.aux_deep(lp.x(e), lp.m0(e), s, lp.D(e, cj), u, hsrc, ha))
    case 1n++f2:
      +m0 = lp.m0(e)
      +p = Hp.Fd(3n, m0, s)
      lp.u3({Hp.V.aux.chk(m0, p, Hp.V.aux.tag(u)) == True{} : Bool},
        {Hp.V.tm(f2, lp.x(e), m0, Hp.Fd(2n, m0, p), Nat.add(lp.D(e, cj), Hs.Tbl.bind(Hp.V.aux.tag(u), 2n))) == Hp.V.aux.a(u) : Maybe<&2, Bk.Term>},
        {Hp.V.tm(f2, lp.x(e), m0, Hp.Fd(3n, m0, p), lp.D(e, cj)) == Hp.V.aux.b(u) : Maybe<&2, Bk.Term>},
        lp.Src(e, lp.kpa(u), 1n+f2, p, cj),
        Hp.view.aux(f2, lp.x(e), m0, s, lp.D(e, cj), u, hsrc, ha),
        hc => ea => eb => lp.k.auxL(u, e, f2, p, cj, hau, hc, ea, eb))

# the kid's source by the term's former
def lp.k.srcL2(u: Bk.Term, +e: lp.E, +f: Nat, +s: U32, +cj: Nat,
  +hb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(u)), 1)) == False{} : Bool},
  fkid: @+hna: {Nat.is_eq(2n, 3n) && Hp.V.has_aux(Hp.V.tag(u)) == False{} : Bool} ->
    {Hp.V.tm(f, lp.x(e), lp.m0(e), Hp.Fd(2n, lp.m0(e), s), lp.D(e, lp.dk(lp.bk(U32.to_nat(Hp.V.tag(u)), 2n), cj))) == Hp.V.kid(u, 2n) : Maybe<&2, Bk.Term>}) ->
  lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(u)), u, 2n), f, Hp.Fd(2n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(u)), 2n), cj)):
  match u:
    case Bk.Term.Var{i}:
      K.bool.tf(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(Bk.Term.Var{i})), Bk.Term.Var{i}, 2n), f, Hp.Fd(2n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(Bk.Term.Var{i})), 2n), cj)), hb)
    case Bk.Term.Ref{i}:
      K.bool.tf(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(Bk.Term.Ref{i})), Bk.Term.Ref{i}, 2n), f, Hp.Fd(2n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(Bk.Term.Ref{i})), 2n), cj)), hb)
    case Bk.Term.Ann{q1, q2}:
      fkid({==})
    case Bk.Term.Let{q0, q1, q2}:
      fkid({==})
    case Bk.Term.Typ{q1}:
      fkid({==})
    case Bk.Term.Min{q1, q2}:
      fkid({==})
    case Bk.Term.All{q0, q1, q2}:
      fkid({==})
    case Bk.Term.Lam{q0, q1}:
      fkid({==})
    case Bk.Term.App{q0, q1, q2}:
      fkid({==})
    case Bk.Term.Sig{q0, q1, q2}:
      fkid({==})
    case Bk.Term.Tup{q0, q1, q2}:
      fkid({==})
    case Bk.Term.Prj{q1}:
      fkid({==})
    case Bk.Term.Enu{i}:
      K.bool.tf(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(Bk.Term.Enu{i})), Bk.Term.Enu{i}, 2n), f, Hp.Fd(2n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(Bk.Term.Enu{i})), 2n), cj)), hb)
    case Bk.Term.Lab{i}:
      K.bool.tf(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(Bk.Term.Lab{i})), Bk.Term.Lab{i}, 2n), f, Hp.Fd(2n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(Bk.Term.Lab{i})), 2n), cj)), hb)
    case Bk.Term.Mat{q0, q1, q2}:
      K.bool.tf(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(Bk.Term.Mat{q0, q1, q2})), Bk.Term.Mat{q0, q1, q2}, 2n), f, Hp.Fd(2n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(Bk.Term.Mat{q0, q1, q2})), 2n), cj)), hb)
    case Bk.Term.Efq{}:
      K.bool.tf(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(Bk.Term.Efq{})), Bk.Term.Efq{}, 2n), f, Hp.Fd(2n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(Bk.Term.Efq{})), 2n), cj)), hb)
    case Bk.Term.Eql{q0, q1, q2}:
      fkid({==})
    case Bk.Term.Rfl{}:
      K.bool.tf(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(Bk.Term.Rfl{})), Bk.Term.Rfl{}, 2n), f, Hp.Fd(2n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(Bk.Term.Rfl{})), 2n), cj)), hb)
    case Bk.Term.Rwt{q0, q1, q2}:
      fkid({==})

def lp.k.srcL3(u: Bk.Term, +e: lp.E, +f: Nat, +s: U32, +cj: Nat,
  +hb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(u)), 2)) == False{} : Bool},
  fkid: @+hna: {Nat.is_eq(3n, 3n) && Hp.V.has_aux(Hp.V.tag(u)) == False{} : Bool} ->
    {Hp.V.tm(f, lp.x(e), lp.m0(e), Hp.Fd(3n, lp.m0(e), s), lp.D(e, lp.dk(lp.bk(U32.to_nat(Hp.V.tag(u)), 3n), cj))) == Hp.V.kid(u, 3n) : Maybe<&2, Bk.Term>},
  faux: @+ha: {Hp.V.has_aux(Hp.V.tag(u)) == True{} : Bool} -> lp.Src(e, lp.kpa(u), f, Hp.Fd(3n, lp.m0(e), s), cj)) ->
  lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(u)), u, 3n), f, Hp.Fd(3n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(u)), 3n), cj)):
  match u:
    case Bk.Term.Var{i}:
      K.bool.tf(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(Bk.Term.Var{i})), Bk.Term.Var{i}, 3n), f, Hp.Fd(3n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(Bk.Term.Var{i})), 3n), cj)), hb)
    case Bk.Term.Ref{i}:
      K.bool.tf(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(Bk.Term.Ref{i})), Bk.Term.Ref{i}, 3n), f, Hp.Fd(3n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(Bk.Term.Ref{i})), 3n), cj)), hb)
    case Bk.Term.Ann{q1, q2}:
      fkid({==})
    case Bk.Term.Let{q0, q1, q2}:
      fkid({==})
    case Bk.Term.Typ{q1}:
      K.bool.tf(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(Bk.Term.Typ{q1})), Bk.Term.Typ{q1}, 3n), f, Hp.Fd(3n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(Bk.Term.Typ{q1})), 3n), cj)), hb)
    case Bk.Term.Min{q1, q2}:
      fkid({==})
    case Bk.Term.All{q0, q1, q2}:
      fkid({==})
    case Bk.Term.Lam{q0, q1}:
      K.bool.tf(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(Bk.Term.Lam{q0, q1})), Bk.Term.Lam{q0, q1}, 3n), f, Hp.Fd(3n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(Bk.Term.Lam{q0, q1})), 3n), cj)), hb)
    case Bk.Term.App{q0, q1, q2}:
      fkid({==})
    case Bk.Term.Sig{q0, q1, q2}:
      fkid({==})
    case Bk.Term.Tup{q0, q1, q2}:
      fkid({==})
    case Bk.Term.Prj{q1}:
      K.bool.tf(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(Bk.Term.Prj{q1})), Bk.Term.Prj{q1}, 3n), f, Hp.Fd(3n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(Bk.Term.Prj{q1})), 3n), cj)), hb)
    case Bk.Term.Enu{i}:
      K.bool.tf(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(Bk.Term.Enu{i})), Bk.Term.Enu{i}, 3n), f, Hp.Fd(3n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(Bk.Term.Enu{i})), 3n), cj)), hb)
    case Bk.Term.Lab{i}:
      K.bool.tf(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(Bk.Term.Lab{i})), Bk.Term.Lab{i}, 3n), f, Hp.Fd(3n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(Bk.Term.Lab{i})), 3n), cj)), hb)
    case Bk.Term.Mat{q0, q1, q2}:
      faux({==})
    case Bk.Term.Efq{}:
      K.bool.tf(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(Bk.Term.Efq{})), Bk.Term.Efq{}, 3n), f, Hp.Fd(3n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(Bk.Term.Efq{})), 3n), cj)), hb)
    case Bk.Term.Eql{q0, q1, q2}:
      faux({==})
    case Bk.Term.Rfl{}:
      K.bool.tf(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(Bk.Term.Rfl{})), Bk.Term.Rfl{}, 3n), f, Hp.Fd(3n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(Bk.Term.Rfl{})), 3n), cj)), hb)
    case Bk.Term.Rwt{q0, q1, q2}:
      faux({==})

def lp.k.srcLk(k: Nat, u: Bk.Term, +e: lp.E, +f: Nat, +s: U32, +cj: Nat,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(u)), Hp.V.bit(k))) == False{} : Bool},
  fkid: @+hna: {Nat.is_eq(k, 3n) && Hp.V.has_aux(Hp.V.tag(u)) == False{} : Bool} ->
    {Hp.V.tm(f, lp.x(e), lp.m0(e), Hp.Fd(k, lp.m0(e), s), lp.D(e, lp.dk(lp.bk(U32.to_nat(Hp.V.tag(u)), k), cj))) == Hp.V.kid(u, k) : Maybe<&2, Bk.Term>},
  faux: @+ha: {Hp.V.has_aux(Hp.V.tag(u)) == True{} : Bool} -> lp.Src(e, lp.kpa(u), f, Hp.Fd(3n, lp.m0(e), s), cj)) ->
  lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(u)), u, k), f, Hp.Fd(k, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(u)), k), cj)):
  match k:
    case 0n:
      K.bool.ff(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(u)), u, 0n), f, Hp.Fd(0n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(u)), 0n), cj)), hk)
    case 1n:
      K.bool.ff(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(u)), u, 1n), f, Hp.Fd(1n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(u)), 1n), cj)), hk)
    case 2n:
      lp.k.srcL2(u, e, f, s, cj, hb, fkid)
    case 3n:
      lp.k.srcL3(u, e, f, s, cj, hb, fkid, faux)
    case 4n+q:
      K.bool.ff(lp.Src(e, lp.kp(U32.to_nat(Hp.V.tag(u)), u, 4n+q), f, Hp.Fd(4n+q, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.V.tag(u)), 4n+q), cj)), hk)

# a T.con node's kids
def lp.k.conL(k: Nat, +e: lp.E, +f: Nat, +s: U32, +cj: Nat, +h: Bk.Term, +tl: Bk.Term,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +eh: {Hp.V.tm(f, lp.x(e), lp.m0(e), Hp.Fd(2n, lp.m0(e), s), lp.D(e, cj)) == Some{h} : Maybe<&2, Bk.Term>},
  +etl: {Hp.V.tm(f, lp.x(e), lp.m0(e), Hp.Fd(3n, lp.m0(e), s), lp.D(e, cj)) == Some{tl} : Maybe<&2, Bk.Term>}) ->
  lp.Src(e, lp.kp(U32.to_nat(22), Hp.V.con(h, tl), k), f, Hp.Fd(k, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(22), k), cj)):
  match k:
    case 0n:
      K.bool.ff(lp.Src(e, lp.kp(U32.to_nat(22), Hp.V.con(h, tl), 0n), f, Hp.Fd(0n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(22), 0n), cj)), hk)
    case 1n:
      K.bool.ff(lp.Src(e, lp.kp(U32.to_nat(22), Hp.V.con(h, tl), 1n), f, Hp.Fd(1n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(22), 1n), cj)), hk)
    case 2n:
      eh
    case 3n:
      etl
    case 4n+q:
      K.bool.ff(lp.Src(e, lp.kp(U32.to_nat(22), Hp.V.con(h, tl), 4n+q), f, Hp.Fd(4n+q, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(22), 4n+q), cj)), hk)

def lp.k.conU(+e: lp.E, +f: Nat, +s: U32, +cj: Nat, +u: Bk.Term, +k: Nat,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  p: &h:Bk.Term -> &tl:Bk.Term -> Pair({u == Hp.V.con(h, tl) : Bk.Term}, Pair({Hp.V.tm(f, lp.x(e), lp.m0(e), Hp.Fd(2n, lp.m0(e), s), lp.D(e, cj)) == Some{h} : Maybe<&2, Bk.Term>}, {Hp.V.tm(f, lp.x(e), lp.m0(e), Hp.Fd(3n, lp.m0(e), s), lp.D(e, cj)) == Some{tl} : Maybe<&2, Bk.Term>}))) ->
  lp.Src(e, lp.kp(U32.to_nat(22), u, k), f, Hp.Fd(k, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(22), k), cj)):
  match p:
    case Tuple{h, Tuple{tl, Tuple{eu, Tuple{eh, etl}}}}:
      %Equal.sym(Bk.Term, u, Hp.V.con(h, tl), eu) : lp.Src(e, lp.kp(U32.to_nat(22), _, k), f, Hp.Fd(k, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(22), k), cj))
      lp.k.conL(k, e, f, s, cj, h, tl, hk, eh, etl)

def lp.k.auxP(k: Nat, +e: lp.E, +tg: U32, +a: Bk.Term, +b: Bk.Term, +f: Nat, +s: U32, +cj: Nat,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hax: {lp.axt(tg) == True{} : Bool},
  +ea: {Hp.V.tm(f, lp.x(e), lp.m0(e), Hp.Fd(2n, lp.m0(e), s), lp.D(e, lp.dk(lp.bk(U32.to_nat(tg), 2n), cj))) == Some{a} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.tm(f, lp.x(e), lp.m0(e), Hp.Fd(3n, lp.m0(e), s), lp.D(e, cj)) == Some{b} : Maybe<&2, Bk.Term>}) ->
  lp.Src(e, lp.kpP(lp.Pc.a{tg, a, b}, U32.to_nat(tg), k), f, Hp.Fd(k, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(tg), k), cj)):
  match k:
    case 0n:
      K.bool.ff(lp.Src(e, lp.kpP(lp.Pc.a{tg, a, b}, U32.to_nat(tg), 0n), f, Hp.Fd(0n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(tg), 0n), cj)), hk)
    case 1n:
      K.bool.ff(lp.Src(e, lp.kpP(lp.Pc.a{tg, a, b}, U32.to_nat(tg), 1n), f, Hp.Fd(1n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(tg), 1n), cj)), hk)
    case 2n:
      ea
    case 3n:
      %Equal.sym(Nat, lp.bk(U32.to_nat(tg), 3n), 0n, lp.k.axt_bk3(tg, hax)) :
        {Hp.V.tm(f, lp.x(e), lp.m0(e), Hp.Fd(3n, lp.m0(e), s), lp.D(e, lp.dk(_, cj))) == Some{b} : Maybe<&2, Bk.Term>}
      eb
    case 4n+q:
      K.bool.ff(lp.Src(e, lp.kpP(lp.Pc.a{tg, a, b}, U32.to_nat(tg), 4n+q), f, Hp.Fd(4n+q, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(tg), 4n+q), cj)), hk)

def lp.k.le_eq(+x: Nat, +y: Nat, +e: {x == y : Nat}) -> {Nat.is_le(x, y) == True{} : Bool}:
  %e : {Nat.is_le(x, _) == True{} : Bool}
  P.cp.nat_le_refl(x)

# a node's copy needs one cell more than its kids' copies
def lp.k.tcL(u: Bk.Term) ->
  {Nat.is_le(1n+Nat.add(lp.tcz(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(u)), 1)), lp.kp(U32.to_nat(Hp.V.tag(u)), u, 2n)), lp.tcz(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(u)), 2)), lp.kp(U32.to_nat(Hp.V.tag(u)), u, 3n))), P.cp.tcells(u)) == True{} : Bool}:
  match u:
    case Bk.Term.Var{i}:
      {==}
    case Bk.Term.Ref{i}:
      {==}
    case Bk.Term.Ann{+q1, +q2}:
      P.cp.nat_le_refl(1n+Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))
    case Bk.Term.Let{q0, +q1, +q2}:
      P.cp.nat_le_refl(1n+Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))
    case Bk.Term.Typ{+q1}:
      lp.k.le_eq(1n+Nat.add(P.cp.tcells(q1), 0n), 1n+P.cp.tcells(q1), Equal.cong(Nat, Nat, v => 1n+v, Nat.add(P.cp.tcells(q1), 0n), P.cp.tcells(q1), N.add_zero(P.cp.tcells(q1))))
    case Bk.Term.Min{+q1, +q2}:
      P.cp.nat_le_refl(1n+Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))
    case Bk.Term.All{q0, +q1, +q2}:
      P.cp.nat_le_refl(1n+Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))
    case Bk.Term.Lam{q0, +q1}:
      lp.k.le_eq(1n+Nat.add(P.cp.tcells(q1), 0n), 1n+P.cp.tcells(q1), Equal.cong(Nat, Nat, v => 1n+v, Nat.add(P.cp.tcells(q1), 0n), P.cp.tcells(q1), N.add_zero(P.cp.tcells(q1))))
    case Bk.Term.App{q0, +q1, +q2}:
      P.cp.nat_le_refl(1n+Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))
    case Bk.Term.Sig{q0, +q1, +q2}:
      P.cp.nat_le_refl(1n+Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))
    case Bk.Term.Tup{q0, +q1, +q2}:
      P.cp.nat_le_refl(1n+Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))
    case Bk.Term.Prj{+q1}:
      lp.k.le_eq(1n+Nat.add(P.cp.tcells(q1), 0n), 1n+P.cp.tcells(q1), Equal.cong(Nat, Nat, v => 1n+v, Nat.add(P.cp.tcells(q1), 0n), P.cp.tcells(q1), N.add_zero(P.cp.tcells(q1))))
    case Bk.Term.Enu{i}:
      {==}
    case Bk.Term.Lab{i}:
      {==}
    case Bk.Term.Mat{q0, +q1, +q2}:
      P.cp.nat_le_refl(2n+Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+q0, +q1, +q2}:
      lp.k.le_eq(1n+Nat.add(P.cp.tcells(q0), 1n+Nat.add(P.cp.tcells(q1), P.cp.tcells(q2))), 2n+Nat.add(P.cp.tcells(q0), Nat.add(P.cp.tcells(q1), P.cp.tcells(q2))), Equal.cong(Nat, Nat, v => 1n+v, Nat.add(P.cp.tcells(q0), 1n+Nat.add(P.cp.tcells(q1), P.cp.tcells(q2))), 1n+Nat.add(P.cp.tcells(q0), Nat.add(P.cp.tcells(q1), P.cp.tcells(q2))), N.add_succ_r(P.cp.tcells(q0), Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+q0, +q1, +q2}:
      lp.k.le_eq(1n+Nat.add(P.cp.tcells(q0), 1n+Nat.add(P.cp.tcells(q1), P.cp.tcells(q2))), 2n+Nat.add(P.cp.tcells(q0), Nat.add(P.cp.tcells(q1), P.cp.tcells(q2))), Equal.cong(Nat, Nat, v => 1n+v, Nat.add(P.cp.tcells(q0), 1n+Nat.add(P.cp.tcells(q1), P.cp.tcells(q2))), 1n+Nat.add(P.cp.tcells(q0), Nat.add(P.cp.tcells(q1), P.cp.tcells(q2))), N.add_succ_r(P.cp.tcells(q0), Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))))

def lp.k.tc1L(u: Bk.Term) -> N.Le(1n, P.cp.tcells(u)):
  match u:
    case Bk.Term.Var{i}:
      Unit{}
    case Bk.Term.Ref{i}:
      Unit{}
    case Bk.Term.Ann{q1, q2}:
      N.le_zero(Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))
    case Bk.Term.Let{q0, q1, q2}:
      N.le_zero(Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))
    case Bk.Term.Typ{q1}:
      N.le_zero(P.cp.tcells(q1))
    case Bk.Term.Min{q1, q2}:
      N.le_zero(Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))
    case Bk.Term.All{q0, q1, q2}:
      N.le_zero(Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))
    case Bk.Term.Lam{q0, q1}:
      N.le_zero(P.cp.tcells(q1))
    case Bk.Term.App{q0, q1, q2}:
      N.le_zero(Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))
    case Bk.Term.Sig{q0, q1, q2}:
      N.le_zero(Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))
    case Bk.Term.Tup{q0, q1, q2}:
      N.le_zero(Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))
    case Bk.Term.Prj{q1}:
      N.le_zero(P.cp.tcells(q1))
    case Bk.Term.Enu{i}:
      Unit{}
    case Bk.Term.Lab{i}:
      Unit{}
    case Bk.Term.Mat{q0, q1, q2}:
      N.le_zero(1n+Nat.add(P.cp.tcells(q1), P.cp.tcells(q2)))
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{q0, q1, q2}:
      N.le_zero(1n+Nat.add(P.cp.tcells(q0), Nat.add(P.cp.tcells(q1), P.cp.tcells(q2))))
    case Bk.Term.Rfl{}:
      Unit{}
    case Bk.Term.Rwt{q0, q1, q2}:
      N.le_zero(1n+Nat.add(P.cp.tcells(q0), Nat.add(P.cp.tcells(q1), P.cp.tcells(q2))))

def lp.k.tc_con(+h: Bk.Term, +tl: Bk.Term) ->
  {Nat.is_le(1n+Nat.add(P.cp.tcells(h), P.cp.tcells(tl)), P.cp.tcells(Hp.V.con(h, tl))) == True{} : Bool}:
  +a = P.cp.tcells(h)
  +b = P.cp.tcells(tl)
  +L1 = N.add_mono(a, a, b, 1n+Nat.add(b, 1n), N.le_refl(a), N.le_succ(b, Nat.add(b, 1n), N.le_add_r(b, 1n)))
  +L2 = N.le_succ(1n+Nat.add(a, b), 1n+Nat.add(a, 1n+Nat.add(b, 1n)), L1)
  +L3 = N.le_succ(1n+Nat.add(a, b), 2n+Nat.add(a, 1n+Nat.add(b, 1n)), L2)
  HpV.view.nat.le_from_T(1n+Nat.add(a, b), P.cp.tcells(Hp.V.con(h, tl)), L3)

def lp.k.tcconU(+u: Bk.Term, +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +s: U32, +d: Nat,
  p: &h:Bk.Term -> &tl:Bk.Term -> Pair({u == Hp.V.con(h, tl) : Bk.Term}, Pair({Hp.V.tm(f, x, m, Hp.Fd(2n, m, s), d) == Some{h} : Maybe<&2, Bk.Term>}, {Hp.V.tm(f, x, m, Hp.Fd(3n, m, s), d) == Some{tl} : Maybe<&2, Bk.Term>}))) ->
  {Nat.is_le(1n+Nat.add(lp.tcz(U32.is_zero(U32.and(Hs.Tbl.mask(22), 1)), lp.kp(U32.to_nat(22), u, 2n)), lp.tcz(U32.is_zero(U32.and(Hs.Tbl.mask(22), 2)), lp.kp(U32.to_nat(22), u, 3n))), P.cp.tcells(u)) == True{} : Bool}:
  match p:
    case Tuple{h, Tuple{tl, Tuple{eu, _}}}:
      %Equal.sym(Bk.Term, u, Hp.V.con(h, tl), eu) :
        {Nat.is_le(1n+Nat.add(lp.tcz(U32.is_zero(U32.and(Hs.Tbl.mask(22), 1)), lp.kp(U32.to_nat(22), _, 2n)), lp.tcz(U32.is_zero(U32.and(Hs.Tbl.mask(22), 2)), lp.kp(U32.to_nat(22), _, 3n))), P.cp.tcells(_)) == True{} : Bool}
      lp.k.tc_con(h, tl)

def lp.k.tcz_le(z: Bool, +Q: lp.Pc) -> N.Le(lp.tcz(z, Q), lp.tc(Q)):
  match z:
    case True{}:
      N.le_zero(lp.tc(Q))
    case False{}:
      N.le_refl(lp.tc(Q))

def lp.kidsrc(+e: lp.E, +P: lp.Pc, +f: Nat, +s: U32, +cj: Nat, +k: Nat, +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), Hp.V.bit(k))) == False{} : Bool}) ->
  lp.Src(e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), k), f, Hp.Fd(k, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj)):
  match P:
    case lp.Pc.t{u}:
      +m0 = lp.m0(e)
      +x = lp.x(e)
      +T = Hp.Tg(m0, s)
      +d = lp.D(e, cj)
      K.bool.case(U32.is_eq(T, 22), lp.Src(e, lp.kp(U32.to_nat(T), u, k), f, Hp.Fd(k, m0, s), lp.dk(lp.bk(U32.to_nat(T), k), cj)),
        hcon => (
          %Equal.sym(U32, T, 22, P.cp.u32_is_eq_ok(T, 22, hcon)) :
            lp.Src(e, lp.kp(U32.to_nat(_), u, k), f, Hp.Fd(k, m0, s), lp.dk(lp.bk(U32.to_nat(_), k), cj))
          lp.k.conU(e, f, s, cj, u, k, hk, Hp.view.con(f, x, m0, s, d, u, hsrc, P.cp.u32_is_eq_ok(T, 22, hcon)))),
        hncon => (
          +etg : {T == Hp.V.tag(u) : U32} = Equal.trans(U32, T, Hp.V.tag.of(T), Hp.V.tag(u),
            Equal.sym(U32, Hp.V.tag.of(T), T, HpV.view.tag_of.non_compact(T, Hp.V.bit(k), hb, hncon)),
            Hp.view.tag(1n+f, x, m0, s, d, u, hsrc))
          +htl = lp.src_tg(e, lp.Pc.t{u}, f, s, cj, hsrc)
          %Equal.sym(U32, T, Hp.V.tag(u), etg) :
            lp.Src(e, lp.kp(U32.to_nat(_), u, k), f, Hp.Fd(k, m0, s), lp.dk(lp.bk(U32.to_nat(_), k), cj))
          lp.k.srcLk(k, u, e, f, s, cj, hk,
            (%etg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), Hp.V.bit(k))) == False{} : Bool}; hb),
            lp.k.rwu(T, Hp.V.tag(u), w => (@+hna: {Nat.is_eq(k, 3n) && Hp.V.has_aux(w) == False{} : Bool} ->
                {Hp.V.tm(f, x, m0, Hp.Fd(k, m0, s), lp.D(e, lp.dk(lp.bk(U32.to_nat(w), k), cj))) == Hp.V.kid(u, k) : Maybe<&2, Bk.Term>}), etg,
              hna => lp.k.kdepth(e, f, Hp.Fd(k, m0, s), cj, k, T, htl, hk, Hp.V.kid(u, k),
                Hp.view.kid(f, x, m0, s, d, k, u, hsrc, hb,
                  K.bool.and_i(Bool.not(U32.is_eq(T, Mc.T.con())), Bool.not(Nat.is_eq(k, 3n) && Hp.V.has_aux(T)),
                    K.bool.not_f(U32.is_eq(T, Mc.T.con()), hncon), K.bool.not_f(Nat.is_eq(k, 3n) && Hp.V.has_aux(T), hna))))),
            lp.k.rwu(T, Hp.V.tag(u), w => (@+ha: {Hp.V.has_aux(w) == True{} : Bool} -> lp.Src(e, lp.kpa(u), f, Hp.Fd(3n, m0, s), cj)), etg,
              ha => lp.k.auxsrc(f, e, u, s, cj, hsrc, ha, (%etg : {Hp.V.has_aux(_) == True{} : Bool}; ha))))))
    case lp.Pc.a{tg, a, b}:
      +m0 = lp.m0(e)
      +T = Hp.Tg(m0, s)
      lp.u3({Bool.and(Hp.V.aux.chk(m0, s, tg), lp.axt(tg)) == True{} : Bool},
        {Hp.V.tm(f, lp.x(e), m0, Hp.Fd(2n, m0, s), lp.D(e, lp.dk(lp.bk(U32.to_nat(tg), 2n), cj))) == Some{a} : Maybe<&2, Bk.Term>},
        {Hp.V.tm(f, lp.x(e), m0, Hp.Fd(3n, m0, s), lp.D(e, cj)) == Some{b} : Maybe<&2, Bk.Term>},
        lp.Src(e, lp.kpP(lp.Pc.a{tg, a, b}, U32.to_nat(T), k), f, Hp.Fd(k, m0, s), lp.dk(lp.bk(U32.to_nat(T), k), cj)),
        lp.k.asrc(e, tg, a, b, f, s, cj, hsrc),
        h1 => ea => eb => (
          +hac = K.bool.and_l(Hp.V.aux.chk(m0, s, tg), lp.axt(tg), h1)
          +hax = K.bool.and_r(Hp.V.aux.chk(m0, s, tg), lp.axt(tg), h1)
          lp.u2({T == tg : U32}, {Hp.Fl(m0, s, Mc.F.build()) == False{} : Bool},
            lp.Src(e, lp.kpP(lp.Pc.a{tg, a, b}, U32.to_nat(T), k), f, Hp.Fd(k, m0, s), lp.dk(lp.bk(U32.to_nat(T), k), cj)),
            P.cp.vaux_chk_not_build(m0, s, tg, hac),
            et => _ => (
              %Equal.sym(U32, T, tg, et) :
                lp.Src(e, lp.kpP(lp.Pc.a{tg, a, b}, U32.to_nat(_), k), f, Hp.Fd(k, m0, s), lp.dk(lp.bk(U32.to_nat(_), k), cj))
              lp.k.auxP(k, e, tg, a, b, f, s, cj, hk, hax, ea, eb)))))

def lp.kidin(+e: lp.E, +P: lp.Pc, +f: Nat, +s: U32, +cj: Nat, +k: Nat, +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), Hp.V.bit(k))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.cells(f, lp.m0(e), Hp.Fd(k, lp.m0(e), s)), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool}:
  +m0 = lp.m0(e)
  lp.u2({Hp.Fl(m0, s, Mc.F.build()) == False{} : Bool}, {Hp.V.st.ok(m0, s) == True{} : Bool},
    {Hp.V.all.in(Hp.V.cells(f, m0, Hp.Fd(k, m0, s)), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
    lp.k.nbst(e, P, f, s, cj, hsrc),
    nb => _ => lp.k.kci(k, f, lp.x(e), lp.st0(e), lp.L0(e), s, Hs.Tbl.mask(Hp.Tg(m0, s)), P.cp.vmask_not_build(m0, s, nb), hb, hin))

def lp.kidds(+e: lp.E, +P: lp.Pc, +f: Nat, +s: U32, +cj: Nat, +k: Nat, +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), Hp.V.bit(k))) == False{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), Hp.Fd(k, lp.m0(e), s), Mc.F.static()) == True{} : Bool}:
  +m0 = lp.m0(e)
  +Ab = Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e))
  K.bool.case(Ab, {Ab || Hp.Fl(m0, Hp.Fd(k, m0, s), Mc.F.static()) == True{} : Bool},
    ha => K.bool.or_l(Ab, Hp.Fl(m0, Hp.Fd(k, m0, s), Mc.F.static()), ha),
    hn => (
      +hst = {(%hn : {_ || Hp.Fl(m0, s, Mc.F.static()) == True{} : Bool}; hds) : {Hp.Fl(m0, s, Mc.F.static()) == True{} : Bool}}
      lp.u2({Hp.Fl(m0, s, Mc.F.build()) == False{} : Bool}, {Hp.V.st.ok(m0, s) == True{} : Bool},
        {Ab || Hp.Fl(m0, Hp.Fd(k, m0, s), Mc.F.static()) == True{} : Bool},
        lp.k.nbst(e, P, f, s, cj, hsrc), nb => hok => (
      +Z = Bool.not(U32.is_zero(Hp.Tg(m0, s))) || Bool.not(U32.is_zero(Hp.Fv(m0, s)))
      +h1 = {(%hst : {Bool.not(_) || (Hp.V.all.static(Hp.Ptrs(m0, s), m0) && Z) == True{} : Bool}; hok) :
        {Hp.V.all.static(Hp.Ptrs(m0, s), m0) && Z == True{} : Bool}}
      +h2 = K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m0, s), m0), Z, h1)
      +emk = P.cp.vmask_not_build(m0, s, nb)
      +h3 = {(%emk : {Hp.V.all.static(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m0, s), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m0, s), [])), m0) == True{} : Bool}; h2) :
        {Hp.V.all.static(Hp.V.opt(U32.and(Hs.Tbl.mask(Hp.Tg(m0, s)), 1), Hp.Fd(2n, m0, s), Hp.V.opt(U32.and(Hs.Tbl.mask(Hp.Tg(m0, s)), 2), Hp.Fd(3n, m0, s), [])), m0) == True{} : Bool}}
      K.bool.or_r(Ab, Hp.Fl(m0, Hp.Fd(k, m0, s), Mc.F.static()), lp.k.stk(k, m0, s, Hs.Tbl.mask(Hp.Tg(m0, s)), hb, h3))))))

def lp.kidtc(+e: lp.E, +P: lp.Pc, +f: Nat, +s: U32, +cj: Nat, +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool}) ->
  {Nat.is_le(1n+Nat.add(lp.tcz(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n)),
     lp.tcz(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n))), lp.tc(P)) == True{} : Bool}:
  match P:
    case lp.Pc.t{u}:
      +m0 = lp.m0(e)
      +x = lp.x(e)
      +T = Hp.Tg(m0, s)
      +d = lp.D(e, cj)
      -Gw : U32 -> Type = w => {Nat.is_le(1n+Nat.add(lp.tcz(U32.is_zero(U32.and(Hs.Tbl.mask(w), 1)), lp.kp(U32.to_nat(w), u, 2n)), lp.tcz(U32.is_zero(U32.and(Hs.Tbl.mask(w), 2)), lp.kp(U32.to_nat(w), u, 3n))), P.cp.tcells(u)) == True{} : Bool}
      K.bool.case(U32.is_eq(T, 22), Gw(T),
        hcon => lp.k.rwu(22, T, Gw, Equal.sym(U32, T, 22, P.cp.u32_is_eq_ok(T, 22, hcon)),
          lp.k.tcconU(u, f, x, m0, s, d, Hp.view.con(f, x, m0, s, d, u, hsrc, P.cp.u32_is_eq_ok(T, 22, hcon)))),
        hncon => K.bool.case(U32.is_zero(U32.and(Hs.Tbl.mask(T), 1)), Gw(T),
          hz1 => K.bool.case(U32.is_zero(U32.and(Hs.Tbl.mask(T), 2)), Gw(T),
            hz2 => (
              %Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(T), 1)), True{}, hz1) :
                {Nat.is_le(1n+Nat.add(lp.tcz(_, lp.kp(U32.to_nat(T), u, 2n)), lp.tcz(U32.is_zero(U32.and(Hs.Tbl.mask(T), 2)), lp.kp(U32.to_nat(T), u, 3n))), P.cp.tcells(u)) == True{} : Bool}
              %Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(T), 2)), True{}, hz2) :
                {Nat.is_le(1n+Nat.add(lp.tcz(True{}, lp.kp(U32.to_nat(T), u, 2n)), lp.tcz(_, lp.kp(U32.to_nat(T), u, 3n))), P.cp.tcells(u)) == True{} : Bool}
              HpV.view.nat.le_from_T(1n, P.cp.tcells(u), lp.k.tc1L(u))),
            hn2 => lp.k.rwu(Hp.V.tag(u), T, Gw,
              Equal.sym(U32, T, Hp.V.tag(u), Equal.trans(U32, T, Hp.V.tag.of(T), Hp.V.tag(u),
                Equal.sym(U32, Hp.V.tag.of(T), T, HpV.view.tag_of.non_compact(T, 2, hn2, hncon)),
                Hp.view.tag(1n+f, x, m0, s, d, u, hsrc))),
              lp.k.tcL(u))),
          hn1 => lp.k.rwu(Hp.V.tag(u), T, Gw,
            Equal.sym(U32, T, Hp.V.tag(u), Equal.trans(U32, T, Hp.V.tag.of(T), Hp.V.tag(u),
              Equal.sym(U32, Hp.V.tag.of(T), T, HpV.view.tag_of.non_compact(T, 1, hn1, hncon)),
              Hp.view.tag(1n+f, x, m0, s, d, u, hsrc))),
            lp.k.tcL(u))))
    case lp.Pc.a{tg, a, b}:
      +T = Hp.Tg(lp.m0(e), s)
      +z2 = U32.is_zero(U32.and(Hs.Tbl.mask(T), 1))
      +z3 = U32.is_zero(U32.and(Hs.Tbl.mask(T), 2))
      +ta = P.cp.tcells(a)
      +tb = P.cp.tcells(b)
      HpV.view.nat.le_from_T(1n+Nat.add(lp.tcz(z2, lp.Pc.t{a}), lp.tcz(z3, lp.Pc.t{b})), 1n+Nat.add(ta, tb),
        N.add_mono(lp.tcz(z2, lp.Pc.t{a}), ta, lp.tcz(z3, lp.Pc.t{b}), tb, lp.k.tcz_le(z2, lp.Pc.t{a}), lp.k.tcz_le(z3, lp.Pc.t{b})))

def lp.hbl2(+e: lp.E, +m: Cr.Cir.Cells, +n: U32, +s: U32, +cj: Nat,
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) : U32},
  +hb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)) == False{} : Bool},
  +htg: {U32.is_lt(Hp.Tg(lp.m0(e), s), 25) == True{} : Bool},
  +hcj: {Nat.is_le(cj, N.D(30n, 1n)) == True{} : Bool}) ->
  {U32.sub(U32.from_nat(lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), cj)), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(2n)))) == U32.from_nat(cj) : U32}:
  +m0 = lp.m0(e)
  +T = Hp.Tg(m0, s)
  +M = Hs.Tbl.mask(T)
  +M2 = U32.and(M, 2)
  +H2 = lp.Hd(m0, s, M2)
  +hl2 = lp.and2_lt4(M)
  +F0 = Hp.Fd(0n, m, n)
  +E1 : {U32.sub(F0, lp.tb(2n)) == H2 : U32} = Equal.trans(U32, U32.sub(F0, lp.tb(2n)), U32.sub(lp.Hd(m0, s, M), lp.tb(2n)), H2,
    Equal.cong(U32, U32, w => U32.sub(w, lp.tb(2n)), F0, lp.Hd(m0, s, M), hhd), lp.hd_sub2(m0, s, M, lp.mask_lt4(T), hb))
  +etg2 = lp.hd_tg(m0, s, M2, hl2)
  +etd2 = Hs.hd.todo_of(T, Hp.Qn(m0, s), Mc.F.build(), M2, lp.fits(m0, s, M2, hl2))
  +Y = U32.shln(U32.and(M2, 3), 13n)
  +eTL : {lp.TLh(H2) == 2 : U32} = Equal.trans(U32, lp.TLx(U32.and(H2, 63), U32.and(H2, 24576)), lp.TLx(T, U32.and(H2, 24576)), 2,
    Equal.cong(U32, U32, w => lp.TLx(w, U32.and(H2, 24576)), U32.and(H2, 63), T, etg2),
    Equal.trans(U32, lp.TLx(T, U32.and(H2, 24576)), lp.TLx(T, Y), 2, Equal.cong(U32, U32, w => lp.TLx(T, w), U32.and(H2, 24576), Y, etd2),
      lp.tr25(T, htg, w => {lp.TLx(w, U32.shln(U32.and(U32.and(Hs.Tbl.mask(w), 2), 3), 13n)) == 2 : U32}, n => h => lp.f_tl2(n, h))))
  +b = lp.bk(U32.to_nat(T), 2n)
  +eBL : {lp.BLh(H2) == U32.from_nat(b) : U32} =
    Equal.trans(U32, U32.from_nat(Hs.Tbl.bind(U32.and(H2, 63), U32.to_nat(lp.TLh(H2)))), U32.from_nat(Hs.Tbl.bind(T, U32.to_nat(lp.TLh(H2)))), U32.from_nat(b),
      Equal.cong(U32, U32, w => U32.from_nat(Hs.Tbl.bind(w, U32.to_nat(lp.TLh(H2)))), U32.and(H2, 63), T, etg2),
      Equal.trans(U32, U32.from_nat(Hs.Tbl.bind(T, U32.to_nat(lp.TLh(H2)))), U32.from_nat(Hs.Tbl.bind(T, 2n)), U32.from_nat(b),
        Equal.cong(U32, U32, w => U32.from_nat(Hs.Tbl.bind(T, U32.to_nat(w))), lp.TLh(H2), 2, eTL),
        Equal.cong(Nat, U32, w => U32.from_nat(w), Hs.Tbl.bind(T, 2n), b, Equal.sym(Nat, b, Hs.Tbl.bind(T, 2n), lp.bk_bind(T, htg, 2n, {==})))))
  +eBL2 : {lp.BLh(U32.sub(F0, lp.tb(2n))) == U32.from_nat(b) : U32} =
    Equal.trans(U32, lp.BLh(U32.sub(F0, lp.tb(2n))), lp.BLh(H2), U32.from_nat(b),
      Equal.cong(U32, U32, w => lp.BLh(w), U32.sub(F0, lp.tb(2n)), H2, E1), eBL)
  %Equal.sym(U32, lp.BLh(U32.sub(F0, lp.tb(2n))), U32.from_nat(b), eBL2) : {U32.sub(U32.from_nat(lp.dk(b, cj)), _) == U32.from_nat(cj) : U32}
  lp.sub_fn(b, cj)

def lp.hbl3(+e: lp.E, +m: Cr.Cir.Cells, +n: U32, +s: U32, +cj: Nat,
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)) : U32},
  +hb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)) == False{} : Bool},
  +htg: {U32.is_lt(Hp.Tg(lp.m0(e), s), 25) == True{} : Bool},
  +hcj: {Nat.is_le(cj, N.D(30n, 1n)) == True{} : Bool}) ->
  {U32.sub(U32.from_nat(lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), cj)), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(3n)))) == U32.from_nat(cj) : U32}:
  +m0 = lp.m0(e)
  +T = Hp.Tg(m0, s)
  +M = Hs.Tbl.mask(T)
  +H0 = lp.Hd(m0, s, 0)
  +F0 = Hp.Fd(0n, m, n)
  +E1 : {U32.sub(F0, lp.tb(3n)) == H0 : U32} = Equal.trans(U32, U32.sub(F0, lp.tb(3n)), U32.sub(lp.Hd(m0, s, U32.and(M, 2)), lp.tb(3n)), H0,
    Equal.cong(U32, U32, w => U32.sub(w, lp.tb(3n)), F0, lp.Hd(m0, s, U32.and(M, 2)), hhd), lp.hd_sub3(m0, s, M, hb))
  +etg0 = lp.hd_tg(m0, s, 0, {==})
  +etd0 = Hs.hd.todo_of(T, Hp.Qn(m0, s), Mc.F.build(), 0, lp.fits(m0, s, 0, {==}))
  +Y = U32.shln(U32.and(0, 3), 13n)
  +ft = lp.tr25(T, htg, w => {Bool.or(U32.is_zero(U32.and(Hs.Tbl.mask(w), 2)), U32.is_eq(lp.TLx(w, U32.shln(U32.and(0, 3), 13n)), 3)) == True{} : Bool},
    n => h => lp.f_tl3(n, h))
  +ft2 : {U32.is_eq(lp.TLx(T, Y), 3) == True{} : Bool} = (%hb : {Bool.or(_, U32.is_eq(lp.TLx(T, Y), 3)) == True{} : Bool}; ft)
  +eTL : {lp.TLh(H0) == 3 : U32} = Equal.trans(U32, lp.TLx(U32.and(H0, 63), U32.and(H0, 24576)), lp.TLx(T, U32.and(H0, 24576)), 3,
    Equal.cong(U32, U32, w => lp.TLx(w, U32.and(H0, 24576)), U32.and(H0, 63), T, etg0),
    Equal.trans(U32, lp.TLx(T, U32.and(H0, 24576)), lp.TLx(T, Y), 3, Equal.cong(U32, U32, w => lp.TLx(T, w), U32.and(H0, 24576), Y, etd0),
      P.cp.u32_is_eq_ok(lp.TLx(T, Y), 3, ft2)))
  +b = lp.bk(U32.to_nat(T), 3n)
  +eBL : {lp.BLh(H0) == U32.from_nat(b) : U32} =
    Equal.trans(U32, U32.from_nat(Hs.Tbl.bind(U32.and(H0, 63), U32.to_nat(lp.TLh(H0)))), U32.from_nat(Hs.Tbl.bind(T, U32.to_nat(lp.TLh(H0)))), U32.from_nat(b),
      Equal.cong(U32, U32, w => U32.from_nat(Hs.Tbl.bind(w, U32.to_nat(lp.TLh(H0)))), U32.and(H0, 63), T, etg0),
      Equal.trans(U32, U32.from_nat(Hs.Tbl.bind(T, U32.to_nat(lp.TLh(H0)))), U32.from_nat(Hs.Tbl.bind(T, 3n)), U32.from_nat(b),
        Equal.cong(U32, U32, w => U32.from_nat(Hs.Tbl.bind(T, U32.to_nat(w))), lp.TLh(H0), 3, eTL),
        Equal.cong(Nat, U32, w => U32.from_nat(w), Hs.Tbl.bind(T, 3n), b, Equal.sym(Nat, b, Hs.Tbl.bind(T, 3n), lp.bk_bind(T, htg, 3n, {==})))))
  +eBL2 : {lp.BLh(U32.sub(F0, lp.tb(3n))) == U32.from_nat(b) : U32} =
    Equal.trans(U32, lp.BLh(U32.sub(F0, lp.tb(3n))), lp.BLh(H0), U32.from_nat(b),
      Equal.cong(U32, U32, w => lp.BLh(w), U32.sub(F0, lp.tb(3n)), H0, E1), eBL)
  %Equal.sym(U32, lp.BLh(U32.sub(F0, lp.tb(3n))), U32.from_nat(b), eBL2) : {U32.sub(U32.from_nat(lp.dk(b, cj)), _) == U32.from_nat(cj) : U32}
  lp.sub_fn(b, cj)

def lp.cj_le(+cj: Nat, +g: Nat, +hcj: {Nat.is_le(Nat.add(cj, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool}) ->
  {Nat.is_le(cj, N.D(30n, 1n)) == True{} : Bool}:
  HpV.view.nat.le_from_T(cj, N.D(30n, 1n),
    N.le_trans(cj, Nat.add(cj, Nat.add(g, g)), N.D(30n, 1n), N.le_add_r(cj, Nat.add(g, g)),
      N.toLe(Nat.add(cj, Nat.add(g, g)), N.D(30n, 1n), hcj)))

# the Room of the loop's invariant
def lp.gi_room(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw: List<&2, U32>,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool}) -> {Hp.Room(lp.x(e), lp.Sv(e, m, fr, nx, pg), lp.LA(e, nw)) == True{} : Bool}:
  +x = lp.x(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +L = lp.LA(e, nw)
  +c1 = Hp.Room(x, sv, L)
  +c2 = lp.CntB(lp.Lx(e, nw), m, L, lp.rs(e))
  +c3 = Hp.Clo(x, sv, L)
  +c4 = U32.is_le(Lg.St.next(lp.st0(e)), nx)
  +c5 = Nat.is_le(R.Stat(sv), R.Stat(lp.st0(e)))
  +c6 = R.Hw(lp.st0(e), sv, Hp.Cx.fi(x), lp.Bmax(e))
  +c7 = lp.NS(nw, m)
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hgi)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  +h2 = K.bool.and_l(c1 && c2, c3, h3)
  K.bool.and_l(c1, c2, h2)

# ImgOK of the heap, from the loop's invariant
def lp.gi_io(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw: List<&2, U32>,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool}) -> {Hp.ImgOK(lp.x(e), m) == True{} : Bool}:
  +hr = lp.gi_room(e, m, fr, nx, pg, nw, hgi)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +hf = K.bool.and_r(Hp.Part(lp.x(e), sv, lp.LA(e, nw)), Hp.Fix(lp.x(e), sv), hr)
  K.bool.and_l(Hp.ImgOK(lp.x(e), Lg.St.cells(sv)), U32.is_eq(Hp.Cx.im(lp.x(e)), Lg.St.image(sv)), HpC.cnt.fix.p2(lp.x(e), sv, hf))

# n's header with the todo bit of the field k cleared
def lp.m1(+m: Cr.Cir.Cells, +n: U32, +k: Nat) -> Cr.Cir.Cells:
  Cr.Cir.Cells.set(m, n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, n), U32.sub(Hp.Fd(0n, m, n), lp.tb(k))))

# the state where Fn.copy.part starts: 5 the source, 7 the field, 8 the cell,
# 9 the depth of the field
def lp.Sp(+e: lp.E, +n: U32, +cj: Nat, +s: U32, +k: Nat, +cjk: Nat, +a11: U32, +a12: U32, +a13: U32,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32) -> Cr.Cir.State:
  lp.St(e, n, cj, s, U32.from_nat(k), n, U32.from_nat(cjk), a11, a12, a13, lp.m1(m, n, k), fr, nx, pg)

# --- lp.p: statement steppers (in a helper function) ---
def lp.p.tset_seq(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +ex: Cr.Cir.Expr, +rest: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval.in(True{}, ex, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  t: Lg.Tot.go(funcs, True{}, rest, Lg.St.set(st, r, v), b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{r, ex}, rest}, st, b, Q, H):
  Lg.tot.seq.go(funcs, True{}, Cr.Cir.Stmt.set{r, ex}, rest, st, b, Q, H,
    Lg.tot.of_wp.go(funcs, True{}, Cr.Cir.Stmt.set{r, ex}, st, b, _ => x => Lg.Tot.go(funcs, True{}, rest, x, b, Q, H), H,
      P.cp.wp_set(funcs, True{}, r, ex, st, b, _ => x => Lg.Tot.go(funcs, True{}, rest, x, b, Q, H), H, v, he, hr, t)))

def lp.p.tstore_seq(+funcs: List<&2, Cr.Cir.Func>, +k: Nat, +ec: Cr.Cir.Expr, +ev: Cr.Cir.Expr, +rest: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +c: U32, +v: U32, +hc: {Cr.Cir.eval.in(True{}, ec, st) == Some{c} : Maybe<&2, U32>},
  +hv: {Cr.Cir.eval.in(True{}, ev, st) == Some{v} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c) == True{} : Bool},
  t: Lg.Tot.go(funcs, True{}, rest, Lg.St.store(st, k, c, v), b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.store{k, ec, ev}, rest}, st, b, Q, H):
  Lg.tot.seq.go(funcs, True{}, Cr.Cir.Stmt.store{k, ec, ev}, rest, st, b, Q, H,
    Lg.tot.of_wp.go(funcs, True{}, Cr.Cir.Stmt.store{k, ec, ev}, st, b, _ => x => Lg.Tot.go(funcs, True{}, rest, x, b, Q, H), H,
      P.cp.wp_store(funcs, True{}, k, ec, ev, st, b, _ => x => Lg.Tot.go(funcs, True{}, rest, x, b, Q, H), H, c, v, hc, hv, hi, t)))

def lp.p.tnop(+funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, q: Q(st)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, st, b, Q, H):
  Lg.tot.of_wp.go(funcs, True{}, Cr.Cir.Stmt.nop{}, st, b, _ => x => Q(x), H, q)

def lp.p.tlast(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, t: Lg.Tot.go(funcs, True{}, s, st, b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{s, Cr.Cir.Stmt.nop{}}, st, b, Q, H):
  Lg.tot.seq.go(funcs, True{}, s, Cr.Cir.Stmt.nop{}, st, b, Q, H,
    Lg.tot.wk.go(funcs, True{}, s, st, b, b, Q, x => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, x, b, Q, H), H, H,
      P.cp.nat_le_refl(b), x => q => lp.p.tnop(funcs, x, b, Q, H, q), j => x => h => h, t))

def lp.p.tif_f(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval.in(True{}, c, st) == Some{v} : Maybe<&2, U32>},
  +hz: {U32.is_zero(v) == True{} : Bool}, t: Lg.Tot.go(funcs, True{}, n, st, b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.if{c, y, n}, st, b, Q, H):
  Lg.tot.if.go(funcs, True{}, c, y, n, st, b, Q, H, v, he,
    (%Equal.sym(Bool, U32.is_zero(v), True{}, hz) : Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, _, n, y), st, b, Q, H); t))

def lp.p.tif_t(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval.in(True{}, c, st) == Some{v} : Maybe<&2, U32>},
  +hnz: {U32.is_zero(v) == False{} : Bool}, t: Lg.Tot.go(funcs, True{}, y, st, b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.if{c, y, n}, st, b, Q, H):
  Lg.tot.if.go(funcs, True{}, c, y, n, st, b, Q, H, v, he,
    (%Equal.sym(Bool, U32.is_zero(v), False{}, hnz) : Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, _, n, y), st, b, Q, H); t))

# a field other than 0 of n stays when the loop clears a todo bit
def lp.p.f_m1(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +j: Nat, +hj: {Nat.is_le(j, 3n) == True{} : Bool},
  +hj0: {Nat.is_eq(0n, j) == False{} : Bool}) -> {Hp.Fd(j, lp.m1(m, n, k), n) == Hp.Fd(j, m, n) : U32}:
  +z = Cr.Cir.Cells.get(m, n)
  +v = U32.sub(Hp.Fd(0n, m, n), lp.tb(k))
  +c1 = Cr.Cir.Cell.set(0n, z, v)
  Equal.trans(U32, Cr.Cir.Cell.get(j, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, c1), n)), Cr.Cir.Cell.get(j, c1), Cr.Cir.Cell.get(j, z),
    Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(j, w), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, c1), n), c1,
      PR.pr.cells_get_set_same(m, n, c1)),
    Equal.trans(U32, Cr.Cir.Cell.get(j, c1), Bool.pick(U32, Nat.is_eq(0n, j), v, Cr.Cir.Cell.get(j, z)), Cr.Cir.Cell.get(j, z),
      Lg.cell.get_set(0n, z, v, j, {==}, hj),
      Equal.cong(Bool, U32, w => Bool.pick(U32, w, v, Cr.Cir.Cell.get(j, z)), Nat.is_eq(0n, j), False{}, hj0)))

# what M.get reads at the field k of n, after the todo bit is cleared
def lp.p.get(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +s: U32,
  +hfk: {Hp.Fd(k, m, n) == s : U32}) ->
  {Bool.pick(U32, U32.is_eq(U32.from_nat(k), 2), Hp.Fd(2n, lp.m1(m, n, k), n), Hp.Fd(3n, lp.m1(m, n, k), n)) == s : U32}:
  lp.k23(k, hk, kk => {Hp.Fd(kk, m, n) == s : U32} ->
      {Bool.pick(U32, U32.is_eq(U32.from_nat(kk), 2), Hp.Fd(2n, lp.m1(m, n, kk), n), Hp.Fd(3n, lp.m1(m, n, kk), n)) == s : U32},
    h => Equal.trans(U32, Hp.Fd(2n, lp.m1(m, n, 2n), n), Hp.Fd(2n, m, n), s, lp.p.f_m1(m, n, 2n, 2n, {==}, {==}), h),
    h => Equal.trans(U32, Hp.Fd(3n, lp.m1(m, n, 3n), n), Hp.Fd(3n, m, n), s, lp.p.f_m1(m, n, 3n, 3n, {==}, {==}), h))(hfk)

# M.todo.bit of the field k
def lp.p.shb(+k: Nat, +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}) ->
  {U32.shln(2048, U32.to_nat(U32.and(U32.from_nat(k), 31))) == lp.tb(k) : U32}:
  lp.k23(k, hk, kk => {U32.shln(2048, U32.to_nat(U32.and(U32.from_nat(kk), 31))) == lp.tb(kk) : U32}, {==}, {==})

# the loop's step into a field: from the loop's test to Fn.copy.part
def lp.fhead(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat, +s: U32,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32,
  +a5: U32, +a7: U32, +a8: U32, +a9: U32, +a11: U32, +a12: U32, +a13: U32,
  +hcn: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), n) == True{} : Bool},
  +hnz: {U32.is_zero(n) == False{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +hbk: {U32.add(U32.from_nat(cj), lp.BU(lp.m1(m, n, k), n, U32.from_nat(k))) == U32.from_nat(cjk) : U32},
  +htc: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), U32.add(Mc.I.table(), Hp.Tg(lp.m1(m, n, k), n))) == True{} : Bool},
  t: Lg.Tot.go(funcs, True{}, Mc.Fn.copy.part(), lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg), lp.b(e),
    x => lp.TW(funcs, e, x), Lg.No)) ->
  lp.TW(funcs, e, lp.St(e, n, cj, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg)):
  +S0 = lp.St(e, n, cj, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg)
  +b = lp.b(e)
  +g8 = Mc.M.g(8n)
  +g7 = Mc.M.g(7n)
  +h0 = Hp.Fd(0n, m, n)
  +S1 = Lg.St.set(S0, 8n, n)
  +S2 = Lg.St.set(S1, 7n, U32.from_nat(k))
  +v0 = U32.sub(h0, lp.tb(k))
  +S3 = Lg.St.store(S2, 0n, n, v0)
  +m1 = lp.m1(m, n, k)
  +S4 = Lg.St.set(S3, 5n, s)
  +bu = lp.BU(m1, n, U32.from_nat(k))
  +ef1 = P.cp.eval_field(True{}, 0n, g8, S1, n, {==}, hcn)
  +hc1 = P.cp.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.todo(g8), Mc.M.c(0), S1, U32.and(h0, 24576), 0,
    P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, g8), Mc.M.c(24576), S1, h0, 24576, ef1, {==}), {==})
  +hz1 : {U32.is_zero(Bool.to_u32(U32.is_eq(U32.and(h0, 24576), 0))) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_zero(U32.and(h0, 24576)), False{}, htd) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==})
  +hb7 = P.cp.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.and(Mc.M.f(0n, g8), Mc.M.c(8192)), Mc.M.c(0), S1, U32.and(h0, 8192), 0,
    P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, g8), Mc.M.c(8192), S1, h0, 8192, ef1, {==}), {==})
  +h7 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.todo.first(g8), S1), Some{lp.tf(h0)}, Some{U32.from_nat(k)},
    P.cp.eval_pick(True{}, Mc.M.ne(Mc.M.and(Mc.M.f(0n, g8), Mc.M.c(8192)), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3), S1,
      U32.is_ne(U32.and(h0, 8192), 0), 2, 3, hb7, {==}, {==}),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, lp.tf(h0), U32.from_nat(k), hkf))
  +ef2 = P.cp.eval_field(True{}, 0n, g8, S2, n, {==}, hcn)
  +hsh : {Cr.Cir.eval.in(True{}, Mc.M.todo.bit(g7), S2) == Some{lp.tb(k)} : Maybe<&2, U32>} =
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.shln(2048, U32.to_nat(U32.and(U32.from_nat(k), 31))), lp.tb(k), lp.p.shb(k, hk))
  +hv0 = P.cp.eval_op(True{}, Cr.Cir.Op.sub{}, Mc.M.f(0n, g8), Mc.M.todo.bit(g7), S2, h0, lp.tb(k), ef2, hsh)
  +h5 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.get(g8, g7), S3),
    Some{Bool.pick(U32, U32.is_eq(U32.from_nat(k), 2), Hp.Fd(2n, m1, n), Hp.Fd(3n, m1, n))}, Some{s},
    P.cp.eval_pick(True{}, Mc.M.eq(g7, Mc.M.c(2)), Mc.M.f(2n, g8), Mc.M.f(3n, g8), S3,
      U32.is_eq(U32.from_nat(k), 2), Hp.Fd(2n, m1, n), Hp.Fd(3n, m1, n), {==},
      P.cp.eval_field(True{}, 2n, g8, S3, n, {==}, hcn), P.cp.eval_field(True{}, 3n, g8, S3, n, {==}, hcn)),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Bool.pick(U32, U32.is_eq(U32.from_nat(k), 2), Hp.Fd(2n, m1, n), Hp.Fd(3n, m1, n)), s,
      lp.p.get(m, n, k, hk, s, hfk)))
  +tcell = U32.add(Mc.I.table(), Hp.Tg(m1, n))
  +ea = P.cp.eval_op(True{}, Cr.Cir.Op.add{}, Mc.M.c(Mc.I.table()), Mc.M.tag(g8), S4, Mc.I.table(), Hp.Tg(m1, n), {==},
    P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, g8), Mc.M.c(63), S4, Hp.Fd(0n, m1, n), 63,
      P.cp.eval_field(True{}, 0n, g8, S4, n, {==}, hcn), {==}))
  +een = P.cp.eval_field(True{}, 2n, Mc.M.add(Mc.M.c(Mc.I.table()), Mc.M.tag(g8)), S4, tcell, ea, htc)
  +sh = U32.shln(U32.sub(U32.from_nat(k), 2), U32.to_nat(U32.and(1, 31)))
  +esr = P.cp.eval_op(True{}, Cr.Cir.Op.shr_u{}, Mc.M.entry(2n, g8), Mc.M.shl(Mc.M.sub(g7, Mc.M.c(2)), Mc.M.c(1)), S4,
    Hp.Fd(2n, m1, tcell), sh, een, {==})
  +ebu = P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.shr(Mc.M.entry(2n, g8), Mc.M.shl(Mc.M.sub(g7, Mc.M.c(2)), Mc.M.c(1))), Mc.M.c(3), S4,
    U32.shrn(Hp.Fd(2n, m1, tcell), U32.to_nat(U32.and(sh, 31))), 3, esr, {==})
  +h9 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.add(Mc.M.g(6n), Mc.M.bump(g8, g7)), S4),
    Some{U32.add(U32.from_nat(cj), bu)}, Some{U32.from_nat(cjk)},
    P.cp.eval_op(True{}, Cr.Cir.Op.add{}, Mc.M.g(6n), Mc.M.bump(g8, g7), S4, U32.from_nat(cj), bu, {==}, ebu),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.add(U32.from_nat(cj), bu), U32.from_nat(cjk), hbk))
  Lg.tot.while.step.go(funcs, True{}, lp.Wc(), lp.Bd(), S0, b, lp.Q(funcs, e), Lg.No, Bool.to_u32(U32.is_ne(n, 0)), {==},
    (%Equal.sym(Bool, U32.is_zero(n), False{}, hnz) : {U32.is_zero(Bool.to_u32(Bool.not(_))) == False{} : Bool}; {==}),
    lp.p.tset_seq(funcs, 8n, Mc.M.g(4n), Cr.Cir.Stmt.seq{Mc.M.if(Mc.M.eq(Mc.M.todo(g8), Mc.M.c(0)), lp.Fin(), lp.Fld()), Cr.Cir.Stmt.nop{}},
      S0, b, x => lp.TW(funcs, e, x), Lg.No, n, {==}, {==},
      lp.p.tlast(funcs, Mc.M.if(Mc.M.eq(Mc.M.todo(g8), Mc.M.c(0)), lp.Fin(), lp.Fld()), S1, b, x => lp.TW(funcs, e, x), Lg.No,
        lp.p.tif_f(funcs, Mc.M.eq(Mc.M.todo(g8), Mc.M.c(0)), lp.Fin(), lp.Fld(), S1, b, x => lp.TW(funcs, e, x), Lg.No,
          Bool.to_u32(U32.is_eq(U32.and(h0, 24576), 0)), hc1, hz1,
          lp.p.tset_seq(funcs, 7n, Mc.M.todo.first(g8),
            Mc.M.do([Mc.M.st(0n, g8, Mc.M.sub(Mc.M.f(0n, g8), Mc.M.todo.bit(g7))), Mc.M.set(5n, Mc.M.get(g8, g7)),
              Mc.M.set(9n, Mc.M.add(Mc.M.g(6n), Mc.M.bump(g8, g7))), Mc.Fn.copy.part()]),
            S1, b, x => lp.TW(funcs, e, x), Lg.No, U32.from_nat(k), h7, {==},
            lp.p.tstore_seq(funcs, 0n, g8, Mc.M.sub(Mc.M.f(0n, g8), Mc.M.todo.bit(g7)),
              Mc.M.do([Mc.M.set(5n, Mc.M.get(g8, g7)), Mc.M.set(9n, Mc.M.add(Mc.M.g(6n), Mc.M.bump(g8, g7))), Mc.Fn.copy.part()]),
              S2, b, x => lp.TW(funcs, e, x), Lg.No, n, v0, {==}, hv0, hcn,
              lp.p.tset_seq(funcs, 5n, Mc.M.get(g8, g7),
                Mc.M.do([Mc.M.set(9n, Mc.M.add(Mc.M.g(6n), Mc.M.bump(g8, g7))), Mc.Fn.copy.part()]),
                S3, b, x => lp.TW(funcs, e, x), Lg.No, s, h5, {==},
                lp.p.tset_seq(funcs, 9n, Mc.M.add(Mc.M.g(6n), Mc.M.bump(g8, g7)), Mc.M.do([Mc.Fn.copy.part()]),
                  S4, b, x => lp.TW(funcs, e, x), Lg.No, U32.from_nat(cjk), h9, {==},
                  lp.p.tlast(funcs, Mc.Fn.copy.part(), Lg.St.set(S4, 9n, U32.from_nat(cjk)), b, x => lp.TW(funcs, e, x), Lg.No, t)))))))))

def lp.w13(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +b8: Bool, +b9: Bool, +b10: Bool, +b11: Bool, +b12: Bool, +b13: Bool, +b14: Bool, +rest: Word(17n)) ->
  {U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, rest}}}}}}}}}}}}}}}}, 8192) == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}:
  %Equal.sym(Bool, Bool.and(b0, False{}), False{}, P.cp.and_r_false(b0)) :
    {U32{WCon{_, WCon{Bool.and(b1, False{}), WCon{Bool.and(b2, False{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, False{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b1, False{}), False{}, P.cp.and_r_false(b1)) :
    {U32{WCon{False{}, WCon{_, WCon{Bool.and(b2, False{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, False{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b2, False{}), False{}, P.cp.and_r_false(b2)) :
    {U32{WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, False{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b3, False{}), False{}, P.cp.and_r_false(b3)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, False{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b4, False{}), False{}, P.cp.and_r_false(b4)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, False{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b5, False{}), False{}, P.cp.and_r_false(b5)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, False{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b6, False{}), False{}, P.cp.and_r_false(b6)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, False{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b7, False{}), False{}, P.cp.and_r_false(b7)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, False{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b8, False{}), False{}, P.cp.and_r_false(b8)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, False{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b9, False{}), False{}, P.cp.and_r_false(b9)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, False{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b10, False{}), False{}, P.cp.and_r_false(b10)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, False{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b11, False{}), False{}, P.cp.and_r_false(b11)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, False{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b12, False{}), False{}, P.cp.and_r_false(b12)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, False{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b13, True{}), b13, lp.and_t(b13)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b14, False{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b14, False{}), False{}, P.cp.and_r_false(b14)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{_, Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Word(17n), Word.and(17n, rest, K.word.zero(17n)), K.word.zero(17n), P.cp.word_and_zero(17n, rest)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, _}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  {==}

def lp.w14(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +b8: Bool, +b9: Bool, +b10: Bool, +b11: Bool, +b12: Bool, +b13: Bool, +b14: Bool, +rest: Word(17n)) ->
  {U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, rest}}}}}}}}}}}}}}}}, 16384) == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}:
  %Equal.sym(Bool, Bool.and(b0, False{}), False{}, P.cp.and_r_false(b0)) :
    {U32{WCon{_, WCon{Bool.and(b1, False{}), WCon{Bool.and(b2, False{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, False{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b1, False{}), False{}, P.cp.and_r_false(b1)) :
    {U32{WCon{False{}, WCon{_, WCon{Bool.and(b2, False{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, False{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b2, False{}), False{}, P.cp.and_r_false(b2)) :
    {U32{WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, False{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b3, False{}), False{}, P.cp.and_r_false(b3)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, False{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b4, False{}), False{}, P.cp.and_r_false(b4)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, False{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b5, False{}), False{}, P.cp.and_r_false(b5)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, False{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b6, False{}), False{}, P.cp.and_r_false(b6)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, False{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b7, False{}), False{}, P.cp.and_r_false(b7)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, False{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b8, False{}), False{}, P.cp.and_r_false(b8)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, False{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b9, False{}), False{}, P.cp.and_r_false(b9)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, False{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b10, False{}), False{}, P.cp.and_r_false(b10)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, False{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b11, False{}), False{}, P.cp.and_r_false(b11)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, False{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b12, False{}), False{}, P.cp.and_r_false(b12)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b13, False{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b13, False{}), False{}, P.cp.and_r_false(b13)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b14, True{}), b14, lp.and_t(b14)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Word(17n), Word.and(17n, rest, K.word.zero(17n)), K.word.zero(17n), P.cp.word_and_zero(17n, rest)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, _}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  {==}

def lp.w24(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +b8: Bool, +b9: Bool, +b10: Bool, +b11: Bool, +b12: Bool, +b13: Bool, +b14: Bool, +rest: Word(17n)) ->
  {U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, rest}}}}}}}}}}}}}}}}, 24576) == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}:
  %Equal.sym(Bool, Bool.and(b0, False{}), False{}, P.cp.and_r_false(b0)) :
    {U32{WCon{_, WCon{Bool.and(b1, False{}), WCon{Bool.and(b2, False{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b1, False{}), False{}, P.cp.and_r_false(b1)) :
    {U32{WCon{False{}, WCon{_, WCon{Bool.and(b2, False{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b2, False{}), False{}, P.cp.and_r_false(b2)) :
    {U32{WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b3, False{}), False{}, P.cp.and_r_false(b3)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b4, False{}), False{}, P.cp.and_r_false(b4)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b5, False{}), False{}, P.cp.and_r_false(b5)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b6, False{}), False{}, P.cp.and_r_false(b6)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b7, False{}), False{}, P.cp.and_r_false(b7)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b8, False{}), False{}, P.cp.and_r_false(b8)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b9, False{}), WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b9, False{}), False{}, P.cp.and_r_false(b9)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b10, False{}), WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b10, False{}), False{}, P.cp.and_r_false(b10)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b11, False{}), WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b11, False{}), False{}, P.cp.and_r_false(b11)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b12, False{}), WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b12, False{}), False{}, P.cp.and_r_false(b12)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b13, True{}), WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b13, True{}), b13, lp.and_t(b13)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b14, True{}), Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b14, True{}), b14, lp.and_t(b14)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{_, Word.and(17n, rest, K.word.zero(17n))}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  %Equal.sym(Word(17n), Word.and(17n, rest, K.word.zero(17n)), K.word.zero(17n), P.cp.word_and_zero(17n, rest)) :
    {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, _}}}}}}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} : U32}
  {==}

def lp.b13_go(+b13: Bool, +h: {U32.is_ne(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}}, 0) == True{} : Bool}) -> {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} == 8192 : U32}:
  match b13:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} == 8192 : U32}, N.false_ne_true(h))

def lp.b13_set(+x: U32, +h: {U32.is_ne(U32.and(x, 8192), 0) == True{} : Bool}) -> {U32.and(x, 8192) == 8192 : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, +rest}}}}}}}}}}}}}}}}:
      +E = lp.w13(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, rest)
      +h2 : {U32.is_ne(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}}, 0) == True{} : Bool} = (%E : {U32.is_ne(_, 0) == True{} : Bool}; h)
      %Equal.sym(U32, U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, rest}}}}}}}}}}}}}}}}, 8192), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}}, E) : {_ == 8192 : U32}
      lp.b13_go(b13, h2)

def lp.b14_go(+b13: Bool, +b14: Bool, +h0: {U32.is_ne(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}}, 0) == False{} : Bool},
  +h1: {U32.is_zero(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}}) == False{} : Bool}) -> {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} == 16384 : U32}:
  match b13:
    case True{}:
      Empty.absurd({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}} == 16384 : U32}, N.true_ne_false(h0))
    case False{}:
      match b14:
        case True{}:
          {==}
        case False{}:
          Empty.absurd({U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}} == 16384 : U32}, N.true_ne_false(h1))

def lp.b14_set(+x: U32, +h0: {U32.is_ne(U32.and(x, 8192), 0) == False{} : Bool},
  +h1: {U32.is_zero(U32.and(x, 24576)) == False{} : Bool}) -> {U32.and(x, 16384) == 16384 : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, +rest}}}}}}}}}}}}}}}}:
      +E13 = lp.w13(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, rest)
      +E14 = lp.w14(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, rest)
      +E24 = lp.w24(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, rest)
      +g0 : {U32.is_ne(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{False{}, K.word.zero(17n)}}}}}}}}}}}}}}}}, 0) == False{} : Bool} = (%E13 : {U32.is_ne(_, 0) == False{} : Bool}; h0)
      +g1 : {U32.is_zero(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b13, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}}) == False{} : Bool} = (%E24 : {U32.is_zero(_) == False{} : Bool}; h1)
      %Equal.sym(U32, U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, rest}}}}}}}}}}}}}}}}, 16384), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b14, K.word.zero(17n)}}}}}}}}}}}}}}}}, E14) : {_ == 16384 : U32}
      lp.b14_go(b13, b14, g0, g1)

# the tag of n stays when the loop clears a set todo bit
def lp.tg_m1(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +hb: {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32},
  +hn: {U32.and(U32.not(lp.tb(k)), 63) == 63 : U32}) -> {Hp.Tg(lp.m1(m, n, k), n) == Hp.Tg(m, n) : U32}:
  +h = Hp.Fd(0n, m, n)
  +b = lp.tb(k)
  +v = U32.sub(h, b)
  +z = Cr.Cir.Cells.get(m, n)
  +e0 : {Hp.Fd(0n, lp.m1(m, n, k), n) == v : U32} =
    Equal.trans(U32, Cr.Cir.Cell.get(0n, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, Cr.Cir.Cell.set(0n, z, v)), n)),
      Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(0n, z, v)), v,
      Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(0n, w), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, Cr.Cir.Cell.set(0n, z, v)), n),
        Cr.Cir.Cell.set(0n, z, v), PR.pr.cells_get_set_same(m, n, Cr.Cir.Cell.set(0n, z, v))),
      Lg.cell.get_set(0n, z, v, 0n, {==}, {==}))
  Equal.trans(U32, U32.and(Hp.Fd(0n, lp.m1(m, n, k), n), 63), U32.and(v, 63), U32.and(h, 63),
    Equal.cong(U32, U32, w => U32.and(w, 63), Hp.Fd(0n, lp.m1(m, n, k), n), v, e0),
    Equal.trans(U32, U32.and(v, 63), U32.and(U32.and(h, U32.not(b)), 63), U32.and(h, 63),
      Equal.cong(U32, U32, w => U32.and(w, 63), v, U32.and(h, U32.not(b)), Hs.mask.sub_bit(h, b, hb)),
      Equal.trans(U32, U32.and(U32.and(h, U32.not(b)), 63), U32.and(h, U32.and(U32.not(b), 63)), U32.and(h, 63),
        Hs.mask.and_and(h, U32.not(b), 63),
        Equal.cong(U32, U32, w => U32.and(h, w), U32.and(U32.not(b), 63), 63, hn))))

# a cell of the loop is not a cell of the table
def lp.ne_tbl(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw: List<&2, U32>, +n: U32, +tg: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hn: {K.Mem(lp.LA(e, nw), n) == True{} : Bool},
  +htg: {U32.is_lt(tg, 25) == True{} : Bool}) ->
  {U32.is_eq(n, U32.add(Mc.I.table(), tg)) == False{} : Bool}:
  +x = lp.x(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +hr = lp.gi_room(e, m, fr, nx, pg, nw, hgi)
  +hf = K.bool.and_r(Hp.Part(x, sv, lp.LA(e, nw)), Hp.Fix(x, sv), hr)
  +ho = P.cp.room_mem_own(x, sv, lp.LA(e, nw), n, hr, hn)
  +c = U32.add(Mc.I.table(), tg)
  +hsum = P.cp.le_add_283(U32.to_nat(tg), Z.lt.of(tg, 25, htg))
  +eadd = P.cp.u32_add_nat(283, tg, 307, hsum)
  +L1 = N.le_rw_l(Nat.add(283n, U32.to_nat(tg)), U32.to_nat(c), 307n,
    Equal.sym(Nat, U32.to_nat(c), Nat.add(283n, U32.to_nat(tg)), eadd), hsum)
  +L2 = Z.le.of(307, Hp.Cx.im(x), P.cp.fix_im_ge_307(x, sv, hf))
  +L3 = Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), P.cp.fix_im_lt_fi(x, sv, hf))
  +L4 = Z.le.of(Hp.Cx.fi(x), n, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), n), U32.is_lt(n, Lg.St.next(sv)), ho))
  +Lci : N.Le(1n+U32.to_nat(c), 1n+U32.to_nat(Hp.Cx.im(x))) = N.le_trans(U32.to_nat(c), 307n, U32.to_nat(Hp.Cx.im(x)), L1, L2)
  +L5 = N.le_trans(1n+U32.to_nat(c), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(n),
    N.le_trans(1n+U32.to_nat(c), 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), Lci, L3), L4)
  P.cp.cmp_ne_of_gt(U32.cmp(n, c), P.cp.u32_gt_of_nat(n, c, L5))

# a cell of the loop's live cells is a cell
def lp.gi_cell(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw: List<&2, U32>, +z: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hz: {K.Mem(lp.LA(e, nw), z) == True{} : Bool}) ->
  {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), z) && Bool.not(U32.is_zero(z)) == True{} : Bool}:
  +hr = lp.gi_room(e, m, fr, nx, pg, nw, hgi)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +hf = K.bool.and_r(Hp.Part(lp.x(e), sv, lp.LA(e, nw)), Hp.Fix(lp.x(e), sv), hr)
  +ho = P.cp.room_mem_own(lp.x(e), sv, lp.LA(e, nw), z, hr, hz)
  K.bool.and_i(Lg.St.is_cell(sv, z), Bool.not(U32.is_zero(z)), P.cp.fix_is_cell_own(lp.x(e), sv, z, hf, ho),
    K.bool.not_f(U32.is_zero(z), P.cp.fix_own_nz(lp.x(e), sv, z, hf, ho)))

# the bump of n's field k does not see the cleared todo bit
def lp.bu_m1(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw: List<&2, U32>, +n: U32, +k: Nat,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hn: {K.Mem(lp.LA(e, nw), n) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool}) ->
  {lp.BU(lp.m1(m, n, k), n, U32.from_nat(k)) == lp.BU(m, n, U32.from_nat(k)) : U32}:
  +h = Hp.Fd(0n, m, n)
  +tg = Hp.Tg(m, n)
  +hne = lp.ne_tbl(e, m, fr, nx, pg, nw, n, tg, hgi, hn, htg)
  +c = U32.add(Mc.I.table(), tg)
  +hb = lp.k23(k, hk, kk => {lp.tf(h) == U32.from_nat(kk) : U32} -> {U32.and(h, lp.tb(kk)) == lp.tb(kk) : U32},
    hk2 => lp.b13_set(h, K.bool.case(U32.is_ne(U32.and(h, 8192), 0), {U32.is_ne(U32.and(h, 8192), 0) == True{} : Bool},
      t => t,
      f => K.bool.ff({U32.is_ne(U32.and(h, 8192), 0) == True{} : Bool},
        Equal.cong(U32, Bool, w => U32.is_eq(w, 2), 3, 2, (%f : {Bool.pick(U32, _, 2, 3) == U32.from_nat(2n) : U32}; hk2))))),
    hk3 => lp.b14_set(h, K.bool.case(U32.is_ne(U32.and(h, 8192), 0), {U32.is_ne(U32.and(h, 8192), 0) == False{} : Bool},
      t => K.bool.ff({U32.is_ne(U32.and(h, 8192), 0) == False{} : Bool},
        Equal.cong(U32, Bool, w => U32.is_eq(w, 3), 2, 3, (%t : {Bool.pick(U32, _, 2, 3) == U32.from_nat(3n) : U32}; hk3))),
      f => f), htd))(hkf)
  +hn63 = lp.k23(k, hk, kk => {U32.and(U32.not(lp.tb(kk)), 63) == 63 : U32}, {==}, {==})
  +eT = lp.tg_m1(m, n, k, hb, hn63)
  +m1 = lp.m1(m, n, k)
  +cell = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, n), U32.sub(h, lp.tb(k)))
  +SH = U32.to_nat(U32.and(U32.shln(U32.sub(U32.from_nat(k), 2), U32.to_nat(U32.and(1, 31))), 31))
  %Equal.sym(U32, Hp.Tg(m1, n), tg, eT) :
    {U32.and(U32.shrn(Hp.Fd(2n, m1, U32.add(Mc.I.table(), _)), SH), 3) == lp.BU(m, n, U32.from_nat(k)) : U32}
  Equal.cong(U32, U32, w => U32.and(U32.shrn(w, SH), 3), Hp.Fd(2n, m1, c), Hp.Fd(2n, m, c),
    Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(2n, w), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, cell), c), Cr.Cir.Cells.get(m, c),
      PR.pr.cells_get_set_ne(m, n, cell, c, hne)))

# the table cell of n's tag (after the todo bit is cleared) is a cell
def lp.p.tblc(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw: List<&2, U32>, +n: U32, +k: Nat,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool}) ->
  {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), U32.add(Mc.I.table(), Hp.Tg(lp.m1(m, n, k), n))) == True{} : Bool}:
  +h = Hp.Fd(0n, m, n)
  +hb = lp.k23(k, hk, kk => {lp.tf(h) == U32.from_nat(kk) : U32} -> {U32.and(h, lp.tb(kk)) == lp.tb(kk) : U32},
    hk2 => lp.b13_set(h, K.bool.case(U32.is_ne(U32.and(h, 8192), 0), {U32.is_ne(U32.and(h, 8192), 0) == True{} : Bool},
      t => t,
      f => K.bool.ff({U32.is_ne(U32.and(h, 8192), 0) == True{} : Bool},
        Equal.cong(U32, Bool, w => U32.is_eq(w, 2), 3, 2, (%f : {Bool.pick(U32, _, 2, 3) == U32.from_nat(2n) : U32}; hk2))))),
    hk3 => lp.b14_set(h, K.bool.case(U32.is_ne(U32.and(h, 8192), 0), {U32.is_ne(U32.and(h, 8192), 0) == False{} : Bool},
      t => K.bool.ff({U32.is_ne(U32.and(h, 8192), 0) == False{} : Bool},
        Equal.cong(U32, Bool, w => U32.is_eq(w, 3), 2, 3, (%t : {Bool.pick(U32, _, 2, 3) == U32.from_nat(3n) : U32}; hk3))),
      f => f), htd))(hkf)
  +hn63 = lp.k23(k, hk, kk => {U32.and(U32.not(lp.tb(kk)), 63) == 63 : U32}, {==}, {==})
  +eT = lp.tg_m1(m, n, k, hb, hn63)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +hr = lp.gi_room(e, m, fr, nx, pg, nw, hgi)
  +hf = K.bool.and_r(Hp.Part(lp.x(e), sv, lp.LA(e, nw)), Hp.Fix(lp.x(e), sv), hr)
  %Equal.sym(U32, Hp.Tg(lp.m1(m, n, k), n), Hp.Tg(m, n), eT) : {Lg.St.is_cell(sv, U32.add(Mc.I.table(), _)) == True{} : Bool}
  P.cp.imgok_table_cell(lp.x(e), sv, Hp.Tg(m, n), hf, htg)

# the source of a node's read is one of the cells at the call or of the image
def lp.p.s_in(+e: lp.E, g: Nat, +P: lp.Pc, +s: U32, +cj: Nat, +hsrc: lp.Src(e, P, g, s, cj),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool}) ->
  {Hp.V.in(lp.x(e), lp.st0(e), lp.L0(e), s) == True{} : Bool}:
  match g:
    case 0n:
      lp.src0({Hp.V.in(lp.x(e), lp.st0(e), lp.L0(e), s) == True{} : Bool}, e, P, s, cj, hsrc)
    case 1n+f:
      +m0 = lp.m0(e)
      K.bool.and_l(Hp.V.in(lp.x(e), lp.st0(e), lp.L0(e), s),
        Hp.V.all.in(Hp.V.app(U32.and(Hp.V.mask(m0, s), 1), Hp.V.cells(f, m0, Hp.Fd(2n, m0, s)),
          Hp.V.app(U32.and(Hp.V.mask(m0, s), 2), Hp.V.cells(f, m0, Hp.Fd(3n, m0, s)), [])), lp.x(e), lp.st0(e), lp.L0(e)),
        hin)

# a cell at the call is a live cell of the loop
def lp.p.mem_la(+e: lp.E, +nw: List<&2, U32>, +z: U32, +hm: {K.Mem(lp.L0(e), z) == True{} : Bool}) ->
  {K.Mem(lp.LA(e, nw), z) == True{} : Bool}:
  +ys = {Con{lp.croot(e), lp.L0(e)} : List<&2, U32>}
  %Equal.sym(Bool, K.Mem(List.append(&2, U32, nw, ys), z), Bool.or(K.Mem(nw, z), K.Mem(ys, z)), HpC.cnt.mem.append(nw, ys, z)) :
    {_ == True{} : Bool}
  K.bool.or_r(K.Mem(nw, z), K.Mem(ys, z), K.bool.or_r(U32.is_eq(lp.croot(e), z), K.Mem(lp.L0(e), z), hm))

# the source of a field is a cell
def lp.p.s_cell(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat,
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool}) ->
  {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool}:
  +hv = lp.p.s_in(e, g, P, s, cjk, hsrc, hin)
  +x = lp.x(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  P.cp.or_elim(K.Mem(lp.L0(e), s), Hp.V.img(x, lp.m0(e), s), {Lg.St.is_cell(sv, s) == True{} : Bool}, hv,
    hm => K.bool.and_l(Lg.St.is_cell(sv, s), Bool.not(U32.is_zero(s)),
      lp.gi_cell(e, m, fr, nx, pg, nw, s, hgi, lp.p.mem_la(e, nw, s, hm))),
    hi => (
      +hr = lp.gi_room(e, m, fr, nx, pg, nw, hgi)
      +hf = K.bool.and_r(Hp.Part(x, sv, lp.LA(e, nw)), Hp.Fix(x, sv), hr)
      +eim = HpC.cnt.fix.im(x, sv, hf)
      +h1 = K.bool.and_l(Bool.not(U32.is_zero(s)) && U32.is_le(s, Hp.Cx.im(x)), Hp.Fl(lp.m0(e), s, Mc.F.static()), hi)
      +h2 = {(%eim : {Bool.not(U32.is_zero(s)) && U32.is_le(s, _) == True{} : Bool}; h1) :
        {Bool.not(U32.is_zero(s)) && U32.is_le(s, Lg.St.image(sv)) == True{} : Bool}}
      K.bool.or_l(Bool.not(U32.is_zero(s)) && U32.is_le(s, Lg.St.image(sv)), U32.is_le(Lg.St.first(sv), s) && U32.is_lt(s, Lg.St.next(sv)), h2)))

def lp.p.andz(+a: Bool, +b: Bool) -> {U32.is_zero(U32.and(Bool.to_u32(a), Bool.to_u32(b))) == Bool.not(a && b) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def lp.p.nz_of(+a: Bool, +h: {a == True{} : Bool}) -> {U32.is_zero(Bool.to_u32(a)) == False{} : Bool}:
  (%Equal.sym(Bool, a, True{}, h) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==})

def lp.p.z_of(+a: Bool, +h: {a == False{} : Bool}) -> {U32.is_zero(Bool.to_u32(a)) == True{} : Bool}:
  (%Equal.sym(Bool, a, False{}, h) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==})

# FN.copy.part's inc of the source (register 5), from Sp
def lp.p.tinc(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +st: Cr.Cir.State, +s: U32, -X: Type, x0: X,
  +hreg: {Lg.Reg(st, 5n) == Some{s} : Maybe<&2, U32>},
  +hnz: {U32.is_zero(s) == False{} : Bool},
  +hcell: {Lg.St.is_cell(st, s) == True{} : Bool},
  q_st: @+hs: {Hp.Fl(Lg.St.cells(st), s, Mc.F.static()) == True{} : Bool} -> X -> lp.TW(funcs, e, st),
  q_dyn: @+hns: {Hp.Fl(Lg.St.cells(st), s, Mc.F.static()) == False{} : Bool} -> X ->
    lp.TW(funcs, e, Lg.St.store(st, 1n, s, U32.add(Hp.Fd(1n, Lg.St.cells(st), s), 1)))) ->
  Lg.Tot.go(funcs, True{}, Mc.M.inc(5n), st, lp.b(e), x => lp.TW(funcs, e, x), Lg.No):
  +fl = Hp.Fl(Lg.St.cells(st), s, Mc.F.static())
  +st2 = Lg.St.store(st, 1n, s, U32.add(Hp.Fd(1n, Lg.St.cells(st), s), 1))
  K.bool.case(fl, X -> Lg.Tot.go(funcs, True{}, Mc.M.inc(5n), st, lp.b(e), x => lp.TW(funcs, e, x), Lg.No),
    hs => x1 => Lg.tot.of_wp.go(funcs, True{}, Mc.M.inc(5n), st, lp.b(e), _ => x => lp.TW(funcs, e, x), Lg.No,
      P.cp.wp_inc_in(funcs, 5n, st, lp.b(e), s, _ => x => lp.TW(funcs, e, x), Lg.No, hreg, hnz, hcell,
        hs2 => q_st(hs2, x1),
        hns2 => K.bool.tf(lp.TW(funcs, e, st2), Equal.trans(Bool, True{}, fl, False{}, Equal.sym(Bool, fl, True{}, hs), hns2)))),
    hns => x1 => Lg.tot.of_wp.go(funcs, True{}, Mc.M.inc(5n), st, lp.b(e), _ => x => lp.TW(funcs, e, x), Lg.No,
      P.cp.wp_inc_in(funcs, 5n, st, lp.b(e), s, _ => x => lp.TW(funcs, e, x), Lg.No, hreg, hnz, hcell,
        hs2 => K.bool.tf(lp.TW(funcs, e, st), Equal.trans(Bool, True{}, fl, False{}, Equal.sym(Bool, fl, True{}, hs2), hns)),
        hns2 => q_dyn(hns2, x1))))(x0)

# the source of a field is not 0
def lp.p.s_nz(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat,
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool}) ->
  {U32.is_zero(s) == False{} : Bool}:
  +hv = lp.p.s_in(e, g, P, s, cjk, hsrc, hin)
  +x = lp.x(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  K.bool.not_t(U32.is_zero(s), P.cp.or_elim(K.Mem(lp.L0(e), s), Hp.V.img(x, lp.m0(e), s), {Bool.not(U32.is_zero(s)) == True{} : Bool}, hv,
    hm => K.bool.and_r(Lg.St.is_cell(sv, s), Bool.not(U32.is_zero(s)),
      lp.gi_cell(e, m, fr, nx, pg, nw, s, hgi, lp.p.mem_la(e, nw, s, hm))),
    hi => K.bool.and_l(Bool.not(U32.is_zero(s)), U32.is_le(s, Hp.Cx.im(x)),
      K.bool.and_l(Bool.not(U32.is_zero(s)) && U32.is_le(s, Hp.Cx.im(x)), Hp.Fl(lp.m0(e), s, Mc.F.static()), hi))))

# GI after a store into a live cell z: Room, next and Hw stay; the caller
# gives CntB, Clo, Stat and NS of the new cells
def lp.f.gi_store(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw: List<&2, U32>, +z: U32, +k: Nat, +v: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hz: {K.Mem(lp.LA(e, nw), z) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(lp.Sv(e, Cr.Cir.Cells.set(m, z, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, z), v)), fr, nx, pg)), R.Stat(lp.st0(e))) == True{} : Bool},
  +hcnt: {lp.CntB(lp.Lx(e, nw), Cr.Cir.Cells.set(m, z, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, z), v)), lp.LA(e, nw), lp.rs(e)) == True{} : Bool},
  +hclo: {Hp.Clo(lp.x(e), lp.Sv(e, Cr.Cir.Cells.set(m, z, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, z), v)), fr, nx, pg), lp.LA(e, nw)) == True{} : Bool},
  +hns: {lp.NS(nw, Cr.Cir.Cells.set(m, z, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, z), v))) == True{} : Bool}) ->
  {lp.GI(e, Cr.Cir.Cells.set(m, z, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, z), v)), fr, nx, pg, nw) == True{} : Bool}:
  +x = lp.x(e)
  +M2 = Cr.Cir.Cells.set(m, z, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, z), v))
  +sv = lp.Sv(e, m, fr, nx, pg)
  +sv2 = lp.Sv(e, M2, fr, nx, pg)
  +L = lp.LA(e, nw)
  +c1 = Hp.Room(x, sv, L)
  +c2 = lp.CntB(lp.Lx(e, nw), m, L, lp.rs(e))
  +c3 = Hp.Clo(x, sv, L)
  +c4 = U32.is_le(Lg.St.next(lp.st0(e)), nx)
  +c5 = Nat.is_le(R.Stat(sv), R.Stat(lp.st0(e)))
  +c6 = R.Hw(lp.st0(e), sv, Hp.Cx.fi(x), lp.Bmax(e))
  +c7 = lp.NS(nw, m)
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hgi)
  +hw = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, h6)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +hnx = K.bool.and_r(c1 && c2 && c3, c4, h4)
  +hr2 = P.cp.room_store_live(x, sv, L, z, k, v, lp.gi_room(e, m, fr, nx, pg, nw, hgi), hz)
  +d1 = Hp.Room(x, sv2, L)
  +d2 = lp.CntB(lp.Lx(e, nw), M2, L, lp.rs(e))
  +d3 = Hp.Clo(x, sv2, L)
  +d5 = Nat.is_le(R.Stat(sv2), R.Stat(lp.st0(e)))
  +d6 = R.Hw(lp.st0(e), sv2, Hp.Cx.fi(x), lp.Bmax(e))
  K.bool.and_i(d1 && d2 && d3 && c4 && d5 && d6, lp.NS(nw, M2),
    K.bool.and_i(d1 && d2 && d3 && c4 && d5, d6,
      K.bool.and_i(d1 && d2 && d3 && c4, d5,
        K.bool.and_i(d1 && d2 && d3, c4,
          K.bool.and_i(d1 && d2, d3, K.bool.and_i(d1, d2, hr2, hcnt), hclo), hnx), hst), hw), hns)

# U32 bits: the low two bits of a word
def lp.p.and3_w(+b0: Bool, +b1: Bool, +rest: Word(30n)) ->
  {U32.and(U32{WCon{b0, WCon{b1, rest}}}, 3) == U32{WCon{b0, WCon{b1, K.word.zero(30n)}}} : U32}:
  %Equal.sym(Bool, Bool.and(b0, True{}), b0, lp.and_t(b0)) :
    {U32{WCon{_, WCon{Bool.and(b1, True{}), Word.and(30n, rest, K.word.zero(30n))}}} == U32{WCon{b0, WCon{b1, K.word.zero(30n)}}} : U32}
  %Equal.sym(Word(30n), Word.and(30n, rest, K.word.zero(30n)), K.word.zero(30n), P.cp.word_and_zero(30n, rest)) :
    {U32{WCon{b0, WCon{Bool.and(b1, True{}), _}}} == U32{WCon{b0, WCon{b1, K.word.zero(30n)}}} : U32}
  %Equal.sym(Bool, Bool.and(b1, True{}), b1, lp.and_t(b1)) :
    {U32{WCon{b0, WCon{_, K.word.zero(30n)}}} == U32{WCon{b0, WCon{b1, K.word.zero(30n)}}} : U32}
  {==}

def lp.p.and1_w(+b0: Bool, +b1: Bool, +rest: Word(30n)) ->
  {U32.and(U32{WCon{b0, WCon{b1, rest}}}, 1) == U32{WCon{b0, WCon{False{}, K.word.zero(30n)}}} : U32}:
  %Equal.sym(Bool, Bool.and(b0, True{}), b0, lp.and_t(b0)) :
    {U32{WCon{_, WCon{Bool.and(b1, False{}), Word.and(30n, rest, K.word.zero(30n))}}} == U32{WCon{b0, WCon{False{}, K.word.zero(30n)}}} : U32}
  %Equal.sym(Word(30n), Word.and(30n, rest, K.word.zero(30n)), K.word.zero(30n), P.cp.word_and_zero(30n, rest)) :
    {U32{WCon{b0, WCon{Bool.and(b1, False{}), _}}} == U32{WCon{b0, WCon{False{}, K.word.zero(30n)}}} : U32}
  %Equal.sym(Bool, Bool.and(b1, False{}), False{}, P.cp.and_r_false(b1)) :
    {U32{WCon{b0, WCon{_, K.word.zero(30n)}}} == U32{WCon{b0, WCon{False{}, K.word.zero(30n)}}} : U32}
  {==}

type lp.p.U3 is Data:
  lp.p.U3{a: U32, b: U32, c: U32}

# the todo bits when bit 0 (k = 2) is set: what the masks keep of bits 0 and 1
def lp.p.h2go(+c0: Bool, +c1: Bool, +h: {U32{WCon{c0, WCon{False{}, K.word.zero(30n)}}} == 1 : U32}) ->
  {lp.p.U3{U32.and(U32.not(U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}), 1), U32.and(U32.not(U32{WCon{False{}, WCon{c1, K.word.zero(30n)}}}), 1), U32.and(U32.not(U32{WCon{False{}, WCon{c1, K.word.zero(30n)}}}), 2)} == lp.p.U3{0, 1, U32.and(U32.not(U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}), 2)} : lp.p.U3}:
  match c0 c1:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      Empty.absurd({lp.p.U3{U32.and(U32.not(U32{WCon{False{}, WCon{True{}, K.word.zero(30n)}}}), 1), U32.and(U32.not(U32{WCon{False{}, WCon{True{}, K.word.zero(30n)}}}), 1), U32.and(U32.not(U32{WCon{False{}, WCon{True{}, K.word.zero(30n)}}}), 2)} == lp.p.U3{0, 1, U32.and(U32.not(U32{WCon{False{}, WCon{True{}, K.word.zero(30n)}}}), 2)} : lp.p.U3}, N.true_ne_false(Equal.cong(U32, Bool, U32.is_zero, U32{WCon{False{}, WCon{False{}, K.word.zero(30n)}}}, 1, h)))
    case False{} False{}:
      Empty.absurd({lp.p.U3{U32.and(U32.not(U32{WCon{False{}, WCon{False{}, K.word.zero(30n)}}}), 1), U32.and(U32.not(U32{WCon{False{}, WCon{False{}, K.word.zero(30n)}}}), 1), U32.and(U32.not(U32{WCon{False{}, WCon{False{}, K.word.zero(30n)}}}), 2)} == lp.p.U3{0, 1, U32.and(U32.not(U32{WCon{False{}, WCon{False{}, K.word.zero(30n)}}}), 2)} : lp.p.U3}, N.true_ne_false(Equal.cong(U32, Bool, U32.is_zero, U32{WCon{False{}, WCon{False{}, K.word.zero(30n)}}}, 1, h)))

# the todo bits when bit 1 (k = 3) is set
def lp.p.h3go(+c0: Bool, +c1: Bool, +h: {U32{WCon{False{}, WCon{c1, K.word.zero(30n)}}} == 2 : U32}) ->
  {lp.p.U3{U32.and(U32.not(U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}), 2), U32.and(U32.not(U32{WCon{c0, WCon{False{}, K.word.zero(30n)}}}), 2), U32.and(U32.not(U32{WCon{c0, WCon{False{}, K.word.zero(30n)}}}), 1)} == lp.p.U3{0, 2, U32.and(U32.not(U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}), 1)} : lp.p.U3}:
  match c0 c1:
    case True{} True{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      Empty.absurd({lp.p.U3{U32.and(U32.not(U32{WCon{True{}, WCon{False{}, K.word.zero(30n)}}}), 2), U32.and(U32.not(U32{WCon{True{}, WCon{False{}, K.word.zero(30n)}}}), 2), U32.and(U32.not(U32{WCon{True{}, WCon{False{}, K.word.zero(30n)}}}), 1)} == lp.p.U3{0, 2, U32.and(U32.not(U32{WCon{True{}, WCon{False{}, K.word.zero(30n)}}}), 1)} : lp.p.U3}, N.true_ne_false(Equal.cong(U32, Bool, U32.is_zero, U32{WCon{False{}, WCon{False{}, K.word.zero(30n)}}}, 2, h)))
    case False{} False{}:
      Empty.absurd({lp.p.U3{U32.and(U32.not(U32{WCon{False{}, WCon{False{}, K.word.zero(30n)}}}), 2), U32.and(U32.not(U32{WCon{False{}, WCon{False{}, K.word.zero(30n)}}}), 2), U32.and(U32.not(U32{WCon{False{}, WCon{False{}, K.word.zero(30n)}}}), 1)} == lp.p.U3{0, 2, U32.and(U32.not(U32{WCon{False{}, WCon{False{}, K.word.zero(30n)}}}), 1)} : lp.p.U3}, N.true_ne_false(Equal.cong(U32, Bool, U32.is_zero, U32{WCon{False{}, WCon{False{}, K.word.zero(30n)}}}, 2, h)))


# k = 2: bit 0 of the todo bits H is set
def lp.p.H2(+H: U32, +hH: {U32.and(H, 1) == 1 : U32}) ->
  {lp.p.U3{U32.and(U32.not(U32.and(H, 3)), 1), U32.and(U32.not(U32.and(H, 2)), 1), U32.and(U32.not(U32.and(H, 2)), 2)} == lp.p.U3{0, 1, U32.and(U32.not(U32.and(H, 3)), 2)} : lp.p.U3}:
  match H:
    case U32{WCon{+c0, WCon{+c1, +r}}}:
      +h1 = Equal.trans(U32, U32{WCon{c0, WCon{False{}, K.word.zero(30n)}}}, U32.and(U32{WCon{c0, WCon{c1, r}}}, 1), 1, Equal.sym(U32, U32.and(U32{WCon{c0, WCon{c1, r}}}, 1), U32{WCon{c0, WCon{False{}, K.word.zero(30n)}}}, lp.p.and1_w(c0, c1, r)), hH)
      +e3 = lp.p.and3_w(c0, c1, r)
      +eB = lp.and2_w(c0, c1, r)
      Equal.trans(lp.p.U3, lp.p.U3{U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 3)), 1), U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 2)), 1), U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 2)), 2)}, lp.p.U3{U32.and(U32.not(U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}), 1), U32.and(U32.not(U32{WCon{False{}, WCon{c1, K.word.zero(30n)}}}), 1), U32.and(U32.not(U32{WCon{False{}, WCon{c1, K.word.zero(30n)}}}), 2)}, lp.p.U3{0, 1, U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 3)), 2)},
        Equal.trans(lp.p.U3, lp.p.U3{U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 3)), 1), U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 2)), 1), U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 2)), 2)}, lp.p.U3{U32.and(U32.not(U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}), 1), U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 2)), 1), U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 2)), 2)}, lp.p.U3{U32.and(U32.not(U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}), 1), U32.and(U32.not(U32{WCon{False{}, WCon{c1, K.word.zero(30n)}}}), 1), U32.and(U32.not(U32{WCon{False{}, WCon{c1, K.word.zero(30n)}}}), 2)},
          Equal.cong(U32, lp.p.U3, a => lp.p.U3{U32.and(U32.not(a), 1), U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 2)), 1), U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 2)), 2)}, U32.and(U32{WCon{c0, WCon{c1, r}}}, 3), U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}, e3),
          Equal.cong(U32, lp.p.U3, b => lp.p.U3{U32.and(U32.not(U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}), 1), U32.and(U32.not(b), 1), U32.and(U32.not(b), 2)}, U32.and(U32{WCon{c0, WCon{c1, r}}}, 2), U32{WCon{False{}, WCon{c1, K.word.zero(30n)}}}, eB)),
        Equal.trans(lp.p.U3, lp.p.U3{U32.and(U32.not(U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}), 1), U32.and(U32.not(U32{WCon{False{}, WCon{c1, K.word.zero(30n)}}}), 1), U32.and(U32.not(U32{WCon{False{}, WCon{c1, K.word.zero(30n)}}}), 2)}, lp.p.U3{0, 1, U32.and(U32.not(U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}), 2)}, lp.p.U3{0, 1, U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 3)), 2)},
          lp.p.h2go(c0, c1, h1),
          Equal.cong(U32, lp.p.U3, a => lp.p.U3{0, 1, U32.and(U32.not(a), 2)}, U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}, U32.and(U32{WCon{c0, WCon{c1, r}}}, 3), Equal.sym(U32, U32.and(U32{WCon{c0, WCon{c1, r}}}, 3), U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}, e3))))

# k = 3: bit 1 of the todo bits H is set
def lp.p.H3(+H: U32, +hH: {U32.and(H, 2) == 2 : U32}) ->
  {lp.p.U3{U32.and(U32.not(U32.and(H, 3)), 2), U32.and(U32.not(U32.and(H, 1)), 2), U32.and(U32.not(U32.and(H, 1)), 1)} == lp.p.U3{0, 2, U32.and(U32.not(U32.and(H, 3)), 1)} : lp.p.U3}:
  match H:
    case U32{WCon{+c0, WCon{+c1, +r}}}:
      +h1 = Equal.trans(U32, U32{WCon{False{}, WCon{c1, K.word.zero(30n)}}}, U32.and(U32{WCon{c0, WCon{c1, r}}}, 2), 2, Equal.sym(U32, U32.and(U32{WCon{c0, WCon{c1, r}}}, 2), U32{WCon{False{}, WCon{c1, K.word.zero(30n)}}}, lp.and2_w(c0, c1, r)), hH)
      +e3 = lp.p.and3_w(c0, c1, r)
      +eB = lp.p.and1_w(c0, c1, r)
      Equal.trans(lp.p.U3, lp.p.U3{U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 3)), 2), U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 1)), 2), U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 1)), 1)}, lp.p.U3{U32.and(U32.not(U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}), 2), U32.and(U32.not(U32{WCon{c0, WCon{False{}, K.word.zero(30n)}}}), 2), U32.and(U32.not(U32{WCon{c0, WCon{False{}, K.word.zero(30n)}}}), 1)}, lp.p.U3{0, 2, U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 3)), 1)},
        Equal.trans(lp.p.U3, lp.p.U3{U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 3)), 2), U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 1)), 2), U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 1)), 1)}, lp.p.U3{U32.and(U32.not(U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}), 2), U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 1)), 2), U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 1)), 1)}, lp.p.U3{U32.and(U32.not(U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}), 2), U32.and(U32.not(U32{WCon{c0, WCon{False{}, K.word.zero(30n)}}}), 2), U32.and(U32.not(U32{WCon{c0, WCon{False{}, K.word.zero(30n)}}}), 1)},
          Equal.cong(U32, lp.p.U3, a => lp.p.U3{U32.and(U32.not(a), 2), U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 1)), 2), U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 1)), 1)}, U32.and(U32{WCon{c0, WCon{c1, r}}}, 3), U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}, e3),
          Equal.cong(U32, lp.p.U3, b => lp.p.U3{U32.and(U32.not(U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}), 2), U32.and(U32.not(b), 2), U32.and(U32.not(b), 1)}, U32.and(U32{WCon{c0, WCon{c1, r}}}, 1), U32{WCon{c0, WCon{False{}, K.word.zero(30n)}}}, eB)),
        Equal.trans(lp.p.U3, lp.p.U3{U32.and(U32.not(U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}), 2), U32.and(U32.not(U32{WCon{c0, WCon{False{}, K.word.zero(30n)}}}), 2), U32.and(U32.not(U32{WCon{c0, WCon{False{}, K.word.zero(30n)}}}), 1)}, lp.p.U3{0, 2, U32.and(U32.not(U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}), 1)}, lp.p.U3{0, 2, U32.and(U32.not(U32.and(U32{WCon{c0, WCon{c1, r}}}, 3)), 1)},
          lp.p.h3go(c0, c1, h1),
          Equal.cong(U32, lp.p.U3, a => lp.p.U3{0, 2, U32.and(U32.not(a), 1)}, U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}, U32.and(U32{WCon{c0, WCon{c1, r}}}, 3), Equal.sym(U32, U32.and(U32{WCon{c0, WCon{c1, r}}}, 3), U32{WCon{c0, WCon{c1, K.word.zero(30n)}}}, e3))))

def lp.p.u3a(u: lp.p.U3) -> U32:
  match u:
    case lp.p.U3{a, _, _}:
      a

def lp.p.u3b(u: lp.p.U3) -> U32:
  match u:
    case lp.p.U3{_, b, _}:
      b

def lp.p.u3c(u: lp.p.U3) -> U32:
  match u:
    case lp.p.U3{_, _, c}:
      c

# n's set todo bit k, from the loop test's facts
def lp.p.hbk(+m: Cr.Cir.Cells, +n: U32, +k: Nat,
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}) ->
  {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32}:
  +h = Hp.Fd(0n, m, n)
  lp.k23(k, hk, kk => {lp.tf(h) == U32.from_nat(kk) : U32} -> {U32.and(h, lp.tb(kk)) == lp.tb(kk) : U32},
    hk2 => lp.b13_set(h, K.bool.case(U32.is_ne(U32.and(h, 8192), 0), {U32.is_ne(U32.and(h, 8192), 0) == True{} : Bool},
      t => t,
      f => K.bool.ff({U32.is_ne(U32.and(h, 8192), 0) == True{} : Bool},
        Equal.cong(U32, Bool, w => U32.is_eq(w, 2), 3, 2, (%f : {Bool.pick(U32, _, 2, 3) == U32.from_nat(2n) : U32}; hk2))))),
    hk3 => lp.b14_set(h, K.bool.case(U32.is_ne(U32.and(h, 8192), 0), {U32.is_ne(U32.and(h, 8192), 0) == False{} : Bool},
      t => K.bool.ff({U32.is_ne(U32.and(h, 8192), 0) == False{} : Bool},
        Equal.cong(U32, Bool, w => U32.is_eq(w, 3), 2, 3, (%t : {Bool.pick(U32, _, 2, 3) == U32.from_nat(3n) : U32}; hk3))),
      f => f), htd))(hkf)

# n's field 0 after the clear
def lp.p.f0n(+m: Cr.Cir.Cells, +n: U32, +k: Nat) ->
  {Hp.Fd(0n, lp.m1(m, n, k), n) == U32.sub(Hp.Fd(0n, m, n), lp.tb(k)) : U32}:
  +z = Cr.Cir.Cells.get(m, n)
  +v = U32.sub(Hp.Fd(0n, m, n), lp.tb(k))
  Equal.trans(U32, Cr.Cir.Cell.get(0n, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, Cr.Cir.Cell.set(0n, z, v)), n)),
    Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(0n, z, v)), v,
    Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(0n, w), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, Cr.Cir.Cell.set(0n, z, v)), n),
      Cr.Cir.Cell.set(0n, z, v), PR.pr.cells_get_set_same(m, n, Cr.Cir.Cell.set(0n, z, v))),
    Lg.cell.get_set(0n, z, v, 0n, {==}, {==}))

# the bits c of any cell's field 0 stay when the clear keeps them
def lp.p.f0c(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +p: U32, +c: U32,
  +hb: {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32},
  +hc: {U32.and(U32.not(lp.tb(k)), c) == c : U32}) ->
  {U32.and(Hp.Fd(0n, lp.m1(m, n, k), p), c) == U32.and(Hp.Fd(0n, m, p), c) : U32}:
  +h = Hp.Fd(0n, m, n)
  +b = lp.tb(k)
  +c1 = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, n), U32.sub(h, b))
  K.bool.case(U32.is_eq(p, n), {U32.and(Hp.Fd(0n, lp.m1(m, n, k), p), c) == U32.and(Hp.Fd(0n, m, p), c) : U32},
    heq => (%Equal.sym(U32, p, n, P.cp.u32_is_eq_ok(p, n, heq)) : {U32.and(Hp.Fd(0n, lp.m1(m, n, k), _), c) == U32.and(Hp.Fd(0n, m, _), c) : U32};
      Equal.trans(U32, U32.and(Hp.Fd(0n, lp.m1(m, n, k), n), c), U32.and(U32.and(h, U32.not(b)), c), U32.and(h, c),
        Equal.cong(U32, U32, w => U32.and(w, c), Hp.Fd(0n, lp.m1(m, n, k), n), U32.and(h, U32.not(b)),
          Equal.trans(U32, Hp.Fd(0n, lp.m1(m, n, k), n), U32.sub(h, b), U32.and(h, U32.not(b)), lp.p.f0n(m, n, k), Hs.mask.sub_bit(h, b, hb))),
        Equal.trans(U32, U32.and(U32.and(h, U32.not(b)), c), U32.and(h, U32.and(U32.not(b), c)), U32.and(h, c),
          Hs.mask.and_and(h, U32.not(b), c),
          Equal.cong(U32, U32, w => U32.and(h, w), U32.and(U32.not(b), c), c, hc)))),
    hne => (
      +hsm = P.cp.same_put_ne(m, n, c1, p, hne)
      +h0 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, lp.m1(m, n, k), p), Hp.Fd(0n, m, p)), U32.is_eq(Hp.Fd(2n, lp.m1(m, n, k), p), Hp.Fd(2n, m, p)),
        K.bool.and_l(U32.is_eq(Hp.Fd(0n, lp.m1(m, n, k), p), Hp.Fd(0n, m, p)) && U32.is_eq(Hp.Fd(2n, lp.m1(m, n, k), p), Hp.Fd(2n, m, p)),
          U32.is_eq(Hp.Fd(3n, lp.m1(m, n, k), p), Hp.Fd(3n, m, p)), hsm))
      Equal.cong(U32, U32, w => U32.and(w, c), Hp.Fd(0n, lp.m1(m, n, k), p), Hp.Fd(0n, m, p),
        P.cp.u32_is_eq_ok(Hp.Fd(0n, lp.m1(m, n, k), p), Hp.Fd(0n, m, p), h0))))

# a flag bit (STATIC, BUILD) of any cell stays
def lp.p.fl1(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +p: U32, +c: U32,
  +hb: {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32},
  +hc: {U32.and(U32.not(lp.tb(k)), c) == c : U32}) ->
  {Hp.Fl(lp.m1(m, n, k), p, c) == Hp.Fl(m, p, c) : Bool}:
  Equal.cong(U32, Bool, w => U32.is_ne(w, 0), U32.and(Hp.Fd(0n, lp.m1(m, n, k), p), c), U32.and(Hp.Fd(0n, m, p), c),
    lp.p.f0c(m, n, k, p, c, hb, hc))

def lp.p.ob(k: Nat) -> U32:
  match k:
    case 2n:
      2
    case _:
      1

# the mask of a BUILD cell, by its todo bits H
def lp.p.vm(+m: Cr.Cir.Cells, +n: U32, +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool}) ->
  {Hp.V.mask(m, n) == U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3))) : U32}:
  +h = Hp.Fd(0n, m, n)
  +T = Hs.Tbl.mask(Hp.Tg(m, n))
  %Equal.sym(Bool, Hp.Fl(m, n, Mc.F.build()), True{}, hnb) :
    {Bool.pick(U32, _, U32.and(T, U32.not(U32.shrn(U32.and(h, 24576), 13n))), T) == U32.and(T, U32.not(U32.and(U32.shrn(h, 13n), 3))) : U32}
  Equal.cong(U32, U32, w => U32.and(T, U32.not(w)), U32.shrn(U32.and(h, 24576), 13n), U32.and(U32.shrn(h, 13n), 3),
    Hs.mask.shr_and(h, 24576, 13n))

# the mask of n after the clear
def lp.p.vm1(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32}) ->
  {Hp.V.mask(lp.m1(m, n, k), n) == U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), lp.p.ob(k)))) : U32}:
  +h = Hp.Fd(0n, m, n)
  +m1 = lp.m1(m, n, k)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  +hb1 = Equal.trans(Bool, Hp.Fl(m1, n, Mc.F.build()), Hp.Fl(m, n, Mc.F.build()), True{},
    lp.p.fl1(m, n, k, n, Mc.F.build(), hb, lp.k23(k, hk, kk => {U32.and(U32.not(lp.tb(kk)), Mc.F.build()) == Mc.F.build() : U32}, {==}, {==})), hnb)
  +e1 = lp.p.vm(m1, n, hb1)
  +eT = lp.p.f0c(m, n, k, n, 63, hb, lp.k23(k, hk, kk => {U32.and(U32.not(lp.tb(kk)), 63) == 63 : U32}, {==}, {==}))
  +b = lp.tb(k)
  +etd : {U32.and(U32.shrn(Hp.Fd(0n, m1, n), 13n), 3) == U32.and(U32.shrn(h, 13n), lp.p.ob(k)) : U32} =
    Equal.trans(U32, U32.and(U32.shrn(Hp.Fd(0n, m1, n), 13n), 3), U32.shrn(U32.and(Hp.Fd(0n, m1, n), 24576), 13n), U32.and(U32.shrn(h, 13n), lp.p.ob(k)),
      Equal.sym(U32, U32.shrn(U32.and(Hp.Fd(0n, m1, n), 24576), 13n), U32.and(U32.shrn(Hp.Fd(0n, m1, n), 13n), 3), Hs.mask.shr_and(Hp.Fd(0n, m1, n), 24576, 13n)),
      Equal.trans(U32, U32.shrn(U32.and(Hp.Fd(0n, m1, n), 24576), 13n), U32.shrn(U32.and(h, U32.and(U32.not(b), 24576)), 13n), U32.and(U32.shrn(h, 13n), lp.p.ob(k)),
        Equal.cong(U32, U32, w => U32.shrn(w, 13n), U32.and(Hp.Fd(0n, m1, n), 24576), U32.and(h, U32.and(U32.not(b), 24576)),
          Equal.trans(U32, U32.and(Hp.Fd(0n, m1, n), 24576), U32.and(U32.and(h, U32.not(b)), 24576), U32.and(h, U32.and(U32.not(b), 24576)),
            Equal.cong(U32, U32, w => U32.and(w, 24576), Hp.Fd(0n, m1, n), U32.and(h, U32.not(b)),
              Equal.trans(U32, Hp.Fd(0n, m1, n), U32.sub(h, b), U32.and(h, U32.not(b)), lp.p.f0n(m, n, k), Hs.mask.sub_bit(h, b, hb))),
            Hs.mask.and_and(h, U32.not(b), 24576))),
        lp.k23(k, hk, kk => {U32.shrn(U32.and(h, U32.and(U32.not(lp.tb(kk)), 24576)), 13n) == U32.and(U32.shrn(h, 13n), lp.p.ob(kk)) : U32},
          Hs.mask.shr_and(h, 16384, 13n), Hs.mask.shr_and(h, 8192, 13n))))
  %eT :
    {Hp.V.mask(m1, n) == U32.and(Hs.Tbl.mask(_), U32.not(U32.and(U32.shrn(h, 13n), lp.p.ob(k)))) : U32}
  Equal.trans(U32, Hp.V.mask(m1, n), U32.and(Hs.Tbl.mask(Hp.Tg(m1, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m1, n), 13n), 3))),
    U32.and(Hs.Tbl.mask(Hp.Tg(m1, n)), U32.not(U32.and(U32.shrn(h, 13n), lp.p.ob(k)))),
    e1, Equal.cong(U32, U32, w => U32.and(Hs.Tbl.mask(Hp.Tg(m1, n)), U32.not(w)), U32.and(U32.shrn(Hp.Fd(0n, m1, n), 13n), 3),
      U32.and(U32.shrn(h, 13n), lp.p.ob(k)), etd))

type lp.p.L2 is Data:
  lp.p.L2{a: List<&2, U32>, b: List<&2, U32>}

def lp.p.amj(+Mx: U32, +T: U32, +Y: U32, +j: U32, +e: {Mx == U32.and(T, Y) : U32}) -> {U32.and(Mx, j) == U32.and(T, U32.and(Y, j)) : U32}:
  Equal.trans(U32, U32.and(Mx, j), U32.and(U32.and(T, Y), j), U32.and(T, U32.and(Y, j)),
    Equal.cong(U32, U32, w => U32.and(w, j), Mx, U32.and(T, Y), e), Hs.mask.and_and(T, Y, j))

# k = 2: n's pointers after the clear gain field 2 in front
def lp.p.ps2(+m: Cr.Cir.Cells, +n: U32,
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(2n) : U32},
  +hb: {U32.and(Hp.Fd(0n, m, n), 8192) == 8192 : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 1)) == False{} : Bool}) ->
  {Hp.Ptrs(lp.m1(m, n, 2n), n) == Con{Hp.Fd(2n, m, n), Hp.Ptrs(m, n)} : List<&2, U32>}:
  +hH = Equal.trans(U32, U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1), U32.shrn(U32.and(Hp.Fd(0n, m, n), 8192), 13n), 1,
    Equal.sym(U32, U32.shrn(U32.and(Hp.Fd(0n, m, n), 8192), 13n), U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1), Hs.mask.shr_and(Hp.Fd(0n, m, n), 8192, 13n)),
    Equal.cong(U32, U32, w => U32.shrn(w, 13n), U32.and(Hp.Fd(0n, m, n), 8192), 8192, hb))
  +E = lp.p.H2(U32.shrn(Hp.Fd(0n, m, n), 13n), hH)
  +eM = lp.p.vm(m, n, hnb)
  +eM1 = lp.p.vm1(m, n, 2n, {==}, hnb, htd, hkf)
  +ea = Equal.trans(U32, U32.and(Hp.V.mask(m, n), 1), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1)), 0,
    lp.p.amj(Hp.V.mask(m, n), Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1, eM),
    Equal.trans(U32, U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1)), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 0), 0,
      Equal.cong(U32, U32, w => U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), w), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1), 0, Equal.cong(lp.p.U3, U32, lp.p.u3a, lp.p.U3{U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 1), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 2)}, lp.p.U3{0, 1, U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2)}, E)),
      Hs.mask.and_zero(Hs.Tbl.mask(Hp.Tg(m, n)))))
  +eb = Equal.trans(U32, U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 1), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 1)), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 1),
    lp.p.amj(Hp.V.mask(lp.m1(m, n, 2n), n), Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 1, eM1),
    Equal.cong(U32, U32, w => U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), w), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 1), 1, Equal.cong(lp.p.U3, U32, lp.p.u3b, lp.p.U3{U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 1), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 2)}, lp.p.U3{0, 1, U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2)}, E)))
  +ec = Equal.trans(U32, U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 2), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 2)), U32.and(Hp.V.mask(m, n), 2),
    lp.p.amj(Hp.V.mask(lp.m1(m, n, 2n), n), Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 2, eM1),
    Equal.trans(U32, U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 2)), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2)), U32.and(Hp.V.mask(m, n), 2),
      Equal.cong(U32, U32, w => U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), w), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 2), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2), Equal.cong(lp.p.U3, U32, lp.p.u3c, lp.p.U3{U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 1), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 2)}, lp.p.U3{0, 1, U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2)}, E)),
      Equal.sym(U32, U32.and(Hp.V.mask(m, n), 2), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2)), lp.p.amj(Hp.V.mask(m, n), Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2, eM))))
  +f2 = lp.p.f_m1(m, n, 2n, 2n, {==}, {==})
  +f3 = lp.p.f_m1(m, n, 2n, 3n, {==}, {==})
  %Equal.sym(U32, U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 1), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 1), eb) :
    {Hp.V.opt(_, Hp.Fd(2n, lp.m1(m, n, 2n), n), Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 2), Hp.Fd(3n, lp.m1(m, n, 2n), n), [])) == Con{Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), []))} : List<&2, U32>}
  %Equal.sym(U32, U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 2), U32.and(Hp.V.mask(m, n), 2), ec) :
    {Hp.V.opt(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 1), Hp.Fd(2n, lp.m1(m, n, 2n), n), Hp.V.opt(_, Hp.Fd(3n, lp.m1(m, n, 2n), n), [])) == Con{Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), []))} : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(2n, lp.m1(m, n, 2n), n), Hp.Fd(2n, m, n), f2) :
    {Hp.V.opt(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 1), _, Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, lp.m1(m, n, 2n), n), [])) == Con{Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), []))} : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(3n, lp.m1(m, n, 2n), n), Hp.Fd(3n, m, n), f3) :
    {Hp.V.opt(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), _, [])) == Con{Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), []))} : List<&2, U32>}
  %Equal.sym(U32, U32.and(Hp.V.mask(m, n), 1), 0, ea) :
    {Hp.V.opt(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), [])) == Con{Hp.Fd(2n, m, n), Hp.V.opt(_, Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), []))} : List<&2, U32>}
  %Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 1)), False{}, hmb) :
    {Bool.pick(List<&2, U32>, _, Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), []), Con{Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), [])}) == Con{Hp.Fd(2n, m, n), Hp.V.opt(0, Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), []))} : List<&2, U32>}
  {==}

# k = 3: n's pointers after the clear gain field 3 at the end
def lp.p.ps3(+m: Cr.Cir.Cells, +n: U32,
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(3n) : U32},
  +hb: {U32.and(Hp.Fd(0n, m, n), 16384) == 16384 : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 2)) == False{} : Bool}) ->
  {lp.p.L2{Hp.Ptrs(lp.m1(m, n, 3n), n), Hp.Ptrs(m, n)} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [Hp.Fd(3n, m, n)]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}:
  +hH = Equal.trans(U32, U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2), U32.shrn(U32.and(Hp.Fd(0n, m, n), 16384), 13n), 2,
    Equal.sym(U32, U32.shrn(U32.and(Hp.Fd(0n, m, n), 16384), 13n), U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2), Hs.mask.shr_and(Hp.Fd(0n, m, n), 16384, 13n)),
    Equal.cong(U32, U32, w => U32.shrn(w, 13n), U32.and(Hp.Fd(0n, m, n), 16384), 16384, hb))
  +E = lp.p.H3(U32.shrn(Hp.Fd(0n, m, n), 13n), hH)
  +eM = lp.p.vm(m, n, hnb)
  +eM1 = lp.p.vm1(m, n, 3n, {==}, hnb, htd, hkf)
  +ea = Equal.trans(U32, U32.and(Hp.V.mask(m, n), 2), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2)), 0,
    lp.p.amj(Hp.V.mask(m, n), Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2, eM),
    Equal.trans(U32, U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2)), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 0), 0,
      Equal.cong(U32, U32, w => U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), w), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2), 0, Equal.cong(lp.p.U3, U32, lp.p.u3a, lp.p.U3{U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 2), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 1)}, lp.p.U3{0, 2, U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1)}, E)),
      Hs.mask.and_zero(Hs.Tbl.mask(Hp.Tg(m, n)))))
  +eb = Equal.trans(U32, U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 2), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 2)), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 2),
    lp.p.amj(Hp.V.mask(lp.m1(m, n, 3n), n), Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 2, eM1),
    Equal.cong(U32, U32, w => U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), w), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 2), 2, Equal.cong(lp.p.U3, U32, lp.p.u3b, lp.p.U3{U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 2), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 1)}, lp.p.U3{0, 2, U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1)}, E)))
  +ec = Equal.trans(U32, U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 1), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 1)), U32.and(Hp.V.mask(m, n), 1),
    lp.p.amj(Hp.V.mask(lp.m1(m, n, 3n), n), Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 1, eM1),
    Equal.trans(U32, U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 1)), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1)), U32.and(Hp.V.mask(m, n), 1),
      Equal.cong(U32, U32, w => U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), w), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 1), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1), Equal.cong(lp.p.U3, U32, lp.p.u3c, lp.p.U3{U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 2), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 1)}, lp.p.U3{0, 2, U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1)}, E)),
      Equal.sym(U32, U32.and(Hp.V.mask(m, n), 1), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1)), lp.p.amj(Hp.V.mask(m, n), Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1, eM))))
  +f2 = lp.p.f_m1(m, n, 3n, 2n, {==}, {==})
  +f3 = lp.p.f_m1(m, n, 3n, 3n, {==}, {==})
  %Equal.sym(U32, U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 1), U32.and(Hp.V.mask(m, n), 1), ec) :
    {lp.p.L2{Hp.V.opt(_, Hp.Fd(2n, lp.m1(m, n, 3n), n), Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 2), Hp.Fd(3n, lp.m1(m, n, 3n), n), [])), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), []))} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [Hp.Fd(3n, m, n)]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}
  %Equal.sym(U32, U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 2), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 2), eb) :
    {lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, lp.m1(m, n, 3n), n), Hp.V.opt(_, Hp.Fd(3n, lp.m1(m, n, 3n), n), [])), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), []))} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [Hp.Fd(3n, m, n)]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}
  %Equal.sym(U32, Hp.Fd(2n, lp.m1(m, n, 3n), n), Hp.Fd(2n, m, n), f2) :
    {lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), _, Hp.V.opt(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 2), Hp.Fd(3n, lp.m1(m, n, 3n), n), [])), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), []))} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [Hp.Fd(3n, m, n)]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}
  %Equal.sym(U32, Hp.Fd(3n, lp.m1(m, n, 3n), n), Hp.Fd(3n, m, n), f3) :
    {lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 2), _, [])), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), []))} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [Hp.Fd(3n, m, n)]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}
  %Equal.sym(U32, U32.and(Hp.V.mask(m, n), 2), 0, ea) :
    {lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 2), Hp.Fd(3n, m, n), [])), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(_, Hp.Fd(3n, m, n), []))} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [Hp.Fd(3n, m, n)]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}
  %Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 2)), False{}, hmb) :
    {lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Bool.pick(List<&2, U32>, _, [], Con{Hp.Fd(3n, m, n), []})), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(0, Hp.Fd(3n, m, n), []))} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [Hp.Fd(3n, m, n)]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}
  {==}

# the CntB fact of one cell, by its parts
def lp.p.clf(+c: Bool, +b: Bool, +f: U32, +r: Nat, +t: Nat) -> Bool:
  (Bool.not(c) || Nat.is_eq(U32.to_nat(f), Nat.add(r, t))) && (Bool.not(b) || Nat.is_eq(Nat.add(r, t), 1n))

def lp.p.cl(+m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +z: U32) -> Bool:
  lp.p.clf(Hp.V.counted(m, z), Hp.Fl(m, z, Mc.F.build()), Hp.Fd(1n, m, z), Hp.V.refs(L, m, z), Hp.Rt.count(rs, z))

# the CntB fact of a cell, from its parts
def lp.p.cl_eq(+m: Cr.Cir.Cells, +L: List<&2, U32>, +m2: Cr.Cir.Cells, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +z: U32,
  +ec: {Hp.V.counted(m2, z) == Hp.V.counted(m, z) : Bool},
  +eb: {Hp.Fl(m2, z, Mc.F.build()) == Hp.Fl(m, z, Mc.F.build()) : Bool},
  +ef: {Hp.Fd(1n, m2, z) == Hp.Fd(1n, m, z) : U32},
  +er: {Hp.V.refs(L2, m2, z) == Hp.V.refs(L, m, z) : Nat}) ->
  {lp.p.cl(m2, L2, rs, z) == lp.p.cl(m, L, rs, z) : Bool}:
  +t = Hp.Rt.count(rs, z)
  +c2 = Hp.V.counted(m2, z)
  +c1 = Hp.V.counted(m, z)
  +b2 = Hp.Fl(m2, z, Mc.F.build())
  +b1 = Hp.Fl(m, z, Mc.F.build())
  +f2 = Hp.Fd(1n, m2, z)
  +f1 = Hp.Fd(1n, m, z)
  +r2 = Hp.V.refs(L2, m2, z)
  +r1 = Hp.V.refs(L, m, z)
  Equal.trans(Bool, lp.p.clf(c2, b2, f2, r2, t), lp.p.clf(c1, b2, f2, r2, t), lp.p.clf(c1, b1, f1, r1, t),
    Equal.cong(Bool, Bool, w => lp.p.clf(w, b2, f2, r2, t), c2, c1, ec),
    Equal.trans(Bool, lp.p.clf(c1, b2, f2, r2, t), lp.p.clf(c1, b1, f2, r2, t), lp.p.clf(c1, b1, f1, r1, t),
      Equal.cong(Bool, Bool, w => lp.p.clf(c1, w, f2, r2, t), b2, b1, eb),
      Equal.trans(Bool, lp.p.clf(c1, b1, f2, r2, t), lp.p.clf(c1, b1, f1, r2, t), lp.p.clf(c1, b1, f1, r1, t),
        Equal.cong(U32, Bool, w => lp.p.clf(c1, b1, w, r2, t), f2, f1, ef),
        Equal.cong(Nat, Bool, w => lp.p.clf(c1, b1, f1, w, t), r2, r1, er))))

# a cell that neither counts nor is BUILD keeps CntB
def lp.p.cl_nc(+m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +z: U32,
  +hc: {Hp.V.counted(m, z) == False{} : Bool}, +hb: {Hp.Fl(m, z, Mc.F.build()) == False{} : Bool}) ->
  {lp.p.cl(m, L, rs, z) == True{} : Bool}:
  %Equal.sym(Bool, Hp.V.counted(m, z), False{}, hc) :
    {lp.p.clf(_, Hp.Fl(m, z, Mc.F.build()), Hp.Fd(1n, m, z), Hp.V.refs(L, m, z), Hp.Rt.count(rs, z)) == True{} : Bool}
  %Equal.sym(Bool, Hp.Fl(m, z, Mc.F.build()), False{}, hb) :
    {lp.p.clf(False{}, _, Hp.Fd(1n, m, z), Hp.V.refs(L, m, z), Hp.Rt.count(rs, z)) == True{} : Bool}
  {==}

# a STATIC cell does not count
def lp.p.nc_st(+m: Cr.Cir.Cells, +z: U32, +hs: {Hp.Fl(m, z, Mc.F.static()) == True{} : Bool}) ->
  {Hp.V.counted(m, z) == False{} : Bool}:
  HpC.cnt.bool.and_f_l(U32.is_lt(Hp.Tg(m, z), 25) && Bool.not(Hp.Fl(m, z, Mc.F.static())), Bool.not(Hp.Fl(m, z, Mc.F.build())),
    HpC.cnt.bool.and_f_r(U32.is_lt(Hp.Tg(m, z), 25), Bool.not(Hp.Fl(m, z, Mc.F.static())),
      Equal.cong(Bool, Bool, Bool.not, Hp.Fl(m, z, Mc.F.static()), True{}, hs)))

# the clear changes no cell but n
def lp.p.get_ne(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +z: U32, +hne: {U32.is_eq(n, z) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(lp.m1(m, n, k), z) == Cr.Cir.Cells.get(m, z) : Cr.Cir.Cell}:
  PR.pr.cells_get_set_ne(m, n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, n), U32.sub(Hp.Fd(0n, m, n), lp.tb(k))), z, hne)

# field 1 of any cell stays
def lp.p.f1(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +z: U32) -> {Hp.Fd(1n, lp.m1(m, n, k), z) == Hp.Fd(1n, m, z) : U32}:
  K.bool.case(U32.is_eq(n, z), {Hp.Fd(1n, lp.m1(m, n, k), z) == Hp.Fd(1n, m, z) : U32},
    heq => (%P.cp.u32_is_eq_ok(n, z, heq) : {Hp.Fd(1n, lp.m1(m, n, k), _) == Hp.Fd(1n, m, _) : U32};
      lp.p.f_m1(m, n, k, 1n, {==}, {==})),
    hne => Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(1n, w), Cr.Cir.Cells.get(lp.m1(m, n, k), z), Cr.Cir.Cells.get(m, z),
      lp.p.get_ne(m, n, k, z, hne)))

def lp.p.ctf(+a: U32, +b: U32, +c: U32) -> Bool:
  U32.is_lt(a, 25) && Bool.not(U32.is_ne(b, 0)) && Bool.not(U32.is_ne(c, 0))

# whether any cell counts stays
def lp.p.ctd1(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +z: U32, +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32}) ->
  {Hp.V.counted(lp.m1(m, n, k), z) == Hp.V.counted(m, z) : Bool}:
  +m1 = lp.m1(m, n, k)
  +a2 = U32.and(Hp.Fd(0n, m1, z), 63)
  +a1 = U32.and(Hp.Fd(0n, m, z), 63)
  +b2 = U32.and(Hp.Fd(0n, m1, z), Mc.F.static())
  +b1 = U32.and(Hp.Fd(0n, m, z), Mc.F.static())
  +c2 = U32.and(Hp.Fd(0n, m1, z), Mc.F.build())
  +c1 = U32.and(Hp.Fd(0n, m, z), Mc.F.build())
  Equal.trans(Bool, lp.p.ctf(a2, b2, c2), lp.p.ctf(a1, b2, c2), lp.p.ctf(a1, b1, c1),
    Equal.cong(U32, Bool, w => lp.p.ctf(w, b2, c2), a2, a1,
      lp.p.f0c(m, n, k, z, 63, hb, lp.k23(k, hk, kk => {U32.and(U32.not(lp.tb(kk)), 63) == 63 : U32}, {==}, {==}))),
    Equal.trans(Bool, lp.p.ctf(a1, b2, c2), lp.p.ctf(a1, b1, c2), lp.p.ctf(a1, b1, c1),
      Equal.cong(U32, Bool, w => lp.p.ctf(a1, w, c2), b2, b1,
        lp.p.f0c(m, n, k, z, Mc.F.static(), hb, lp.k23(k, hk, kk => {U32.and(U32.not(lp.tb(kk)), Mc.F.static()) == Mc.F.static() : U32}, {==}, {==}))),
      Equal.cong(U32, Bool, w => lp.p.ctf(a1, b1, w), c2, c1,
        lp.p.f0c(m, n, k, z, Mc.F.build(), hb, lp.k23(k, hk, kk => {U32.and(U32.not(lp.tb(kk)), Mc.F.build()) == Mc.F.build() : U32}, {==}, {==})))))

# the STATIC and BUILD flags of any cell stay
def lp.p.st1(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +z: U32, +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32}) ->
  {Hp.Fl(lp.m1(m, n, k), z, Mc.F.static()) == Hp.Fl(m, z, Mc.F.static()) : Bool}:
  lp.p.fl1(m, n, k, z, Mc.F.static(), hb, lp.k23(k, hk, kk => {U32.and(U32.not(lp.tb(kk)), Mc.F.static()) == Mc.F.static() : U32}, {==}, {==}))

def lp.p.bd1(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +z: U32, +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32}) ->
  {Hp.Fl(lp.m1(m, n, k), z, Mc.F.build()) == Hp.Fl(m, z, Mc.F.build()) : Bool}:
  lp.p.fl1(m, n, k, z, Mc.F.build(), hb, lp.k23(k, hk, kk => {U32.and(U32.not(lp.tb(kk)), Mc.F.build()) == Mc.F.build() : U32}, {==}, {==}))

# the times q is in a list with w added at the end
def lp.p.occ_pk(z: Bool, +v: U32, +w: U32, +q: U32) ->
  {Hp.V.occ(Bool.pick(List<&2, U32>, z, [w], Con{v, [w]}), q) ==
    Nat.add(Hp.V.occ(Bool.pick(List<&2, U32>, z, [], Con{v, []}), q), Bool.pick(Nat, U32.is_eq(w, q), 1n, 0n)) : Nat}:
  match z:
    case True{}:
      N.add_zero(Bool.pick(Nat, U32.is_eq(w, q), 1n, 0n))
    case False{}:
      +pw = Bool.pick(Nat, U32.is_eq(w, q), 1n, 0n)
      +pv = Bool.pick(Nat, U32.is_eq(v, q), 1n, 0n)
      Equal.trans(Nat, Nat.add(pv, Nat.add(pw, 0n)), Nat.add(pv, pw), Nat.add(Nat.add(pv, 0n), pw),
        Equal.cong(Nat, Nat, y => Nat.add(pv, y), Nat.add(pw, 0n), pw, N.add_zero(pw)),
        Equal.cong(Nat, Nat, y => Nat.add(y, pw), pv, Nat.add(pv, 0n), Equal.sym(Nat, Nat.add(pv, 0n), pv, N.add_zero(pv))))

def lp.p.l2a(u: lp.p.L2) -> List<&2, U32>:
  match u:
    case lp.p.L2{a, _}:
      a

def lp.p.l2b(u: lp.p.L2) -> List<&2, U32>:
  match u:
    case lp.p.L2{_, b}:
      b

# n's pointers after the clear: one more, the field k
def lp.p.occ1(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +q: U32, +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool}) ->
  {Hp.V.occ(Hp.Ptrs(lp.m1(m, n, k), n), q) == Nat.add(Hp.V.occ(Hp.Ptrs(m, n), q), Bool.pick(Nat, U32.is_eq(Hp.Fd(k, m, n), q), 1n, 0n)) : Nat}:
  +T = Hs.Tbl.mask(Hp.Tg(m, n))
  +M = Hp.V.mask(m, n)
  +F2 = Hp.Fd(2n, m, n)
  +F3 = Hp.Fd(3n, m, n)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  lp.k23(k, hk, kk => {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(kk) : U32} -> {U32.and(Hp.Fd(0n, m, n), lp.tb(kk)) == lp.tb(kk) : U32} -> {U32.is_zero(U32.and(T, Hp.V.bit(kk))) == False{} : Bool} ->
      {Hp.V.occ(Hp.Ptrs(lp.m1(m, n, kk), n), q) == Nat.add(Hp.V.occ(Hp.Ptrs(m, n), q), Bool.pick(Nat, U32.is_eq(Hp.Fd(kk, m, n), q), 1n, 0n)) : Nat},
    hk2 => hb2 => hm2 => (
      +e = lp.p.ps2(m, n, hnb, htd, hk2, hb2, hm2)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(lp.m1(m, n, 2n), n), Con{F2, Hp.Ptrs(m, n)}, e) :
        {Hp.V.occ(_, q) == Nat.add(Hp.V.occ(Hp.Ptrs(m, n), q), Bool.pick(Nat, U32.is_eq(F2, q), 1n, 0n)) : Nat}
      PR.pr.nat_add_comm(Bool.pick(Nat, U32.is_eq(F2, q), 1n, 0n), Hp.V.occ(Hp.Ptrs(m, n), q))),
    hk3 => hb3 => hm3 => (
      +E = lp.p.ps3(m, n, hnb, htd, hk3, hb3, hm3)
      +L1 = {lp.p.L2{Hp.Ptrs(lp.m1(m, n, 3n), n), Hp.Ptrs(m, n)} : lp.p.L2}
      +L2v = {lp.p.L2{Hp.V.opt(U32.and(M, 1), F2, [F3]), Hp.V.opt(U32.and(M, 1), F2, [])} : lp.p.L2}
      +ea = Equal.cong(lp.p.L2, List<&2, U32>, lp.p.l2a, L1, L2v, E)
      +eb = Equal.cong(lp.p.L2, List<&2, U32>, lp.p.l2b, L1, L2v, E)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(lp.m1(m, n, 3n), n), Hp.V.opt(U32.and(M, 1), F2, [F3]), ea) :
        {Hp.V.occ(_, q) == Nat.add(Hp.V.occ(Hp.Ptrs(m, n), q), Bool.pick(Nat, U32.is_eq(F3, q), 1n, 0n)) : Nat}
      %Equal.sym(List<&2, U32>, Hp.Ptrs(m, n), Hp.V.opt(U32.and(M, 1), F2, []), eb) :
        {Hp.V.occ(Hp.V.opt(U32.and(M, 1), F2, [F3]), q) == Nat.add(Hp.V.occ(_, q), Bool.pick(Nat, U32.is_eq(F3, q), 1n, 0n)) : Nat}
      lp.p.occ_pk(U32.is_zero(U32.and(M, 1)), F2, F3, q)))(hkf)(hb)(hmb)

# the pointers to q after the clear: one more if field k is q
def lp.p.refs1(+L: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +k: Nat, +q: U32,
  +hnd: {Hp.V.nodup(L) == True{} : Bool}, +hm: {K.Mem(L, n) == True{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool}) ->
  {Hp.V.refs(L, lp.m1(m, n, k), q) == Nat.add(Hp.V.refs(L, m, q), Bool.pick(Nat, U32.is_eq(Hp.Fd(k, m, n), q), 1n, 0n)) : Nat}:
  +m1 = lp.m1(m, n, k)
  +d = Bool.pick(Nat, U32.is_eq(Hp.Fd(k, m, n), q), 1n, 0n)
  +rm = PR.pr.rm_u32(L, n)
  +o1 = Hp.V.occ(Hp.Ptrs(m1, n), q)
  +o = Hp.V.occ(Hp.Ptrs(m, n), q)
  +R1 = Hp.V.refs(rm, m1, q)
  +R = Hp.V.refs(rm, m, q)
  +r1 = PR.pr.rm_refs(L, m1, n, q, hm)
  +r0 = PR.pr.rm_refs(L, m, n, q, hm)
  +rr = PR.pr.put_refs_eq(rm, m, m1, n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, n), U32.sub(Hp.Fd(0n, m, n), lp.tb(k))), q, {==},
    PR.pr.rm_not_mem(L, n, hnd))
  +eo = lp.p.occ1(m, n, k, q, hk, hnb, htd, hkf, hmb)
  Equal.trans(Nat, Hp.V.refs(L, m1, q), Nat.add(o1, R1), Nat.add(Hp.V.refs(L, m, q), d), r1,
    Equal.trans(Nat, Nat.add(o1, R1), Nat.add(Nat.add(o, d), R), Nat.add(Hp.V.refs(L, m, q), d),
      Equal.trans(Nat, Nat.add(o1, R1), Nat.add(Nat.add(o, d), R1), Nat.add(Nat.add(o, d), R),
        Equal.cong(Nat, Nat, y => Nat.add(y, R1), o1, Nat.add(o, d), eo),
        Equal.cong(Nat, Nat, y => Nat.add(Nat.add(o, d), y), R1, R, rr)),
      Equal.trans(Nat, Nat.add(Nat.add(o, d), R), Nat.add(Nat.add(o, R), d), Nat.add(Hp.V.refs(L, m, q), d),
        Equal.trans(Nat, Nat.add(Nat.add(o, d), R), Nat.add(o, Nat.add(d, R)), Nat.add(Nat.add(o, R), d),
          PR.pr.nat_add_assoc(o, d, R),
          Equal.trans(Nat, Nat.add(o, Nat.add(d, R)), Nat.add(o, Nat.add(R, d)), Nat.add(Nat.add(o, R), d),
            Equal.cong(Nat, Nat, y => Nat.add(o, y), Nat.add(d, R), Nat.add(R, d), PR.pr.nat_add_comm(d, R)),
            Equal.sym(Nat, Nat.add(Nat.add(o, R), d), Nat.add(o, Nat.add(R, d)), PR.pr.nat_add_assoc(o, R, d)))),
        Equal.cong(Nat, Nat, y => Nat.add(y, d), Nat.add(o, R), Hp.V.refs(L, m, q), Equal.sym(Nat, Hp.V.refs(L, m, q), Nat.add(o, R), r0)))))

# the CntB fact of one cell after the clear, when field k points to a STATIC
# source s
def lp.p.cl_st(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +s: U32, +z: U32,
  +hnd: {Hp.V.nodup(L) == True{} : Bool}, +hm: {K.Mem(L, n) == True{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +hss: {Hp.Fl(lp.m1(m, n, k), s, Mc.F.static()) == True{} : Bool},
  +hsb: {Hp.Fl(m, s, Mc.F.build()) == False{} : Bool},
  +hc: {lp.p.cl(m, L, rs, z) == True{} : Bool}) ->
  {lp.p.cl(lp.m1(m, n, k), L, rs, z) == True{} : Bool}:
  +m1 = lp.m1(m, n, k)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  K.bool.case(U32.is_eq(s, z), {lp.p.cl(m1, L, rs, z) == True{} : Bool},
    heq => (%P.cp.u32_is_eq_ok(s, z, heq) : {lp.p.cl(m1, L, rs, _) == True{} : Bool};
      lp.p.cl_nc(m1, L, rs, s, lp.p.nc_st(m1, s, hss),
        Equal.trans(Bool, Hp.Fl(m1, s, Mc.F.build()), Hp.Fl(m, s, Mc.F.build()), False{}, lp.p.bd1(m, n, k, s, hk, hb), hsb))),
    hne => (
      +r = Hp.V.refs(L, m, z)
      +er = Equal.trans(Nat, Hp.V.refs(L, m1, z), Nat.add(r, Bool.pick(Nat, U32.is_eq(Hp.Fd(k, m, n), z), 1n, 0n)), r,
        lp.p.refs1(L, m, n, k, z, hnd, hm, hk, hnb, htd, hkf, hmb),
        (%Equal.sym(U32, Hp.Fd(k, m, n), s, hfk) : {Nat.add(r, Bool.pick(Nat, U32.is_eq(_, z), 1n, 0n)) == r : Nat};
         %Equal.sym(Bool, U32.is_eq(s, z), False{}, hne) : {Nat.add(r, Bool.pick(Nat, _, 1n, 0n)) == r : Nat};
         N.add_zero(r)))
      Equal.trans(Bool, lp.p.cl(m1, L, rs, z), lp.p.cl(m, L, rs, z), True{},
        lp.p.cl_eq(m, L, m1, L, rs, z, lp.p.ctd1(m, n, k, z, hk, hb), lp.p.bd1(m, n, k, z, hk, hb), lp.p.f1(m, n, k, z), er), hc)))

def lp.p.cntb_st(cs: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +k: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +s: U32,
  +hnd: {Hp.V.nodup(L) == True{} : Bool}, +hm: {K.Mem(L, n) == True{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +hss: {Hp.Fl(lp.m1(m, n, k), s, Mc.F.static()) == True{} : Bool},
  +hsb: {Hp.Fl(m, s, Mc.F.build()) == False{} : Bool},
  +h: {lp.CntB(cs, m, L, rs) == True{} : Bool}) ->
  {lp.CntB(cs, lp.m1(m, n, k), L, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+z, rest}:
      K.bool.and_i(lp.p.cl(lp.m1(m, n, k), L, rs, z), lp.CntB(rest, lp.m1(m, n, k), L, rs),
        lp.p.cl_st(m, n, k, L, rs, s, z, hnd, hm, hk, hnb, htd, hkf, hmb, hfk, hss, hsb,
          K.bool.and_l(lp.p.cl(m, L, rs, z), lp.CntB(rest, m, L, rs), h)),
        lp.p.cntb_st(rest, m, n, k, L, rs, s, hnd, hm, hk, hnb, htd, hkf, hmb, hfk, hss, hsb,
          K.bool.and_r(lp.p.cl(m, L, rs, z), lp.CntB(rest, m, L, rs), h)))

# whether a cell is in (live, or a STATIC one of the image) stays
def lp.p.vin1(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +n: U32, +k: Nat, +L: List<&2, U32>, +p: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32}) ->
  {Hp.V.in(lp.x(e), lp.Sv(e, lp.m1(m, n, k), fr, nx, pg), L, p) == Hp.V.in(lp.x(e), lp.Sv(e, m, fr, nx, pg), L, p) : Bool}:
  Equal.cong(Bool, Bool, w => K.Mem(L, p) || (Bool.not(U32.is_zero(p)) && U32.is_le(p, Hp.Cx.im(lp.x(e))) && w),
    Hp.Fl(lp.m1(m, n, k), p, Mc.F.static()), Hp.Fl(m, p, Mc.F.static()), lp.p.st1(m, n, k, p, hk, hb))

def lp.p.allin_st(ps: List<&2, U32>, +e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +n: U32, +k: Nat, +L: List<&2, U32>,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32}) ->
  {Hp.V.all.in(ps, lp.x(e), lp.Sv(e, lp.m1(m, n, k), fr, nx, pg), L) == Hp.V.all.in(ps, lp.x(e), lp.Sv(e, m, fr, nx, pg), L) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, rest}:
      +x = lp.x(e)
      +s1 = lp.Sv(e, lp.m1(m, n, k), fr, nx, pg)
      +s0 = lp.Sv(e, m, fr, nx, pg)
      Equal.trans(Bool, Hp.V.in(x, s1, L, p) && Hp.V.all.in(rest, x, s1, L), Hp.V.in(x, s0, L, p) && Hp.V.all.in(rest, x, s1, L),
        Hp.V.in(x, s0, L, p) && Hp.V.all.in(rest, x, s0, L),
        Equal.cong(Bool, Bool, w => w && Hp.V.all.in(rest, x, s1, L), Hp.V.in(x, s1, L, p), Hp.V.in(x, s0, L, p),
          lp.p.vin1(e, m, fr, nx, pg, n, k, L, p, hk, hb)),
        Equal.cong(Bool, Bool, w => Hp.V.in(x, s0, L, p) && w, Hp.V.all.in(rest, x, s1, L), Hp.V.all.in(rest, x, s0, L),
          lp.p.allin_st(rest, e, m, fr, nx, pg, n, k, L, hk, hb)))

# the pointers of a cell other than n stay
def lp.p.ptrs_ne(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +l: U32, +hne: {U32.is_eq(n, l) == False{} : Bool}) ->
  {Hp.Ptrs(lp.m1(m, n, k), l) == Hp.Ptrs(m, l) : List<&2, U32>}:
  Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => PR.pr.cell_ptrs(z), Cr.Cir.Cells.get(lp.m1(m, n, k), l), Cr.Cir.Cells.get(m, l),
    lp.p.get_ne(m, n, k, l, hne))

def lp.p.allin_pk(z: Bool, +v: U32, +w: U32, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.V.all.in(Bool.pick(List<&2, U32>, z, [], Con{v, []}), x, st, L) == True{} : Bool},
  +hw: {Hp.V.in(x, st, L, w) == True{} : Bool}) ->
  {Hp.V.all.in(Bool.pick(List<&2, U32>, z, [w], Con{v, [w]}), x, st, L) == True{} : Bool}:
  match z:
    case True{}:
      K.bool.and_i(Hp.V.in(x, st, L, w), True{}, hw, {==})
    case False{}:
      K.bool.and_i(Hp.V.in(x, st, L, v), Hp.V.all.in([w], x, st, L), K.bool.and_l(Hp.V.in(x, st, L, v), True{}, hp),
        K.bool.and_i(Hp.V.in(x, st, L, w), True{}, hw, {==}))

# n's pointers after the clear are in, when its old ones and field k are
def lp.p.allin1(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hP: {Hp.V.all.in(Hp.Ptrs(m, n), x, st, L) == True{} : Bool},
  +hs: {Hp.V.in(x, st, L, Hp.Fd(k, m, n)) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.Ptrs(lp.m1(m, n, k), n), x, st, L) == True{} : Bool}:
  +T = Hs.Tbl.mask(Hp.Tg(m, n))
  +M = Hp.V.mask(m, n)
  +F2 = Hp.Fd(2n, m, n)
  +F3 = Hp.Fd(3n, m, n)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  lp.k23(k, hk, kk => {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(kk) : U32} -> {U32.and(Hp.Fd(0n, m, n), lp.tb(kk)) == lp.tb(kk) : U32} ->
      {U32.is_zero(U32.and(T, Hp.V.bit(kk))) == False{} : Bool} -> {Hp.V.in(x, st, L, Hp.Fd(kk, m, n)) == True{} : Bool} ->
      {Hp.V.all.in(Hp.Ptrs(lp.m1(m, n, kk), n), x, st, L) == True{} : Bool},
    hk2 => hb2 => hm2 => hs2 => (
      +e = lp.p.ps2(m, n, hnb, htd, hk2, hb2, hm2)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(lp.m1(m, n, 2n), n), Con{F2, Hp.Ptrs(m, n)}, e) : {Hp.V.all.in(_, x, st, L) == True{} : Bool}
      K.bool.and_i(Hp.V.in(x, st, L, F2), Hp.V.all.in(Hp.Ptrs(m, n), x, st, L), hs2, hP)),
    hk3 => hb3 => hm3 => hs3 => (
      +E = lp.p.ps3(m, n, hnb, htd, hk3, hb3, hm3)
      +L1 = {lp.p.L2{Hp.Ptrs(lp.m1(m, n, 3n), n), Hp.Ptrs(m, n)} : lp.p.L2}
      +L2v = {lp.p.L2{Hp.V.opt(U32.and(M, 1), F2, [F3]), Hp.V.opt(U32.and(M, 1), F2, [])} : lp.p.L2}
      +ea = Equal.cong(lp.p.L2, List<&2, U32>, lp.p.l2a, L1, L2v, E)
      +eb = Equal.cong(lp.p.L2, List<&2, U32>, lp.p.l2b, L1, L2v, E)
      +hP2 = {(%eb : {Hp.V.all.in(_, x, st, L) == True{} : Bool}; hP) : {Hp.V.all.in(Hp.V.opt(U32.and(M, 1), F2, []), x, st, L) == True{} : Bool}}
      %Equal.sym(List<&2, U32>, Hp.Ptrs(lp.m1(m, n, 3n), n), Hp.V.opt(U32.and(M, 1), F2, [F3]), ea) : {Hp.V.all.in(_, x, st, L) == True{} : Bool}
      lp.p.allin_pk(U32.is_zero(U32.and(M, 1)), F2, F3, x, st, L, hP2, hs3)))(hkf)(hb)(hmb)(hs)

# Clo after the clear, when field k's source is in
def lp.p.clo1(cs: List<&2, U32>, +e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +n: U32, +k: Nat, +L: List<&2, U32>, +s: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +hsin: {Hp.V.in(lp.x(e), lp.Sv(e, lp.m1(m, n, k), fr, nx, pg), L, s) == True{} : Bool},
  +h: {Hp.Clo.go(cs, lp.x(e), lp.Sv(e, m, fr, nx, pg), L) == True{} : Bool}) ->
  {Hp.Clo.go(cs, lp.x(e), lp.Sv(e, lp.m1(m, n, k), fr, nx, pg), L) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+l, rest}:
      +x = lp.x(e)
      +m1 = lp.m1(m, n, k)
      +s1 = lp.Sv(e, m1, fr, nx, pg)
      +s0 = lp.Sv(e, m, fr, nx, pg)
      +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
      +hP = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(m, l), x, s0, L), Hp.Clo.go(rest, x, s0, L), h)
      +hR = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(m, l), x, s0, L), Hp.Clo.go(rest, x, s0, L), h)
      +hd = K.bool.case(U32.is_eq(n, l), {Hp.V.all.in(Hp.Ptrs(m1, l), x, s1, L) == True{} : Bool},
        heq => (
          +enl = P.cp.u32_is_eq_ok(n, l, heq)
          +hPn = {(%Equal.sym(U32, n, l, enl) : {Hp.V.all.in(Hp.Ptrs(m, _), x, s0, L) == True{} : Bool}; hP) :
            {Hp.V.all.in(Hp.Ptrs(m, n), x, s0, L) == True{} : Bool}}
          +hP1 = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m, n), x, s1, L), Hp.V.all.in(Hp.Ptrs(m, n), x, s0, L), True{},
            lp.p.allin_st(Hp.Ptrs(m, n), e, m, fr, nx, pg, n, k, L, hk, hb), hPn)
          +hs1 = {(%Equal.sym(U32, Hp.Fd(k, m, n), s, hfk) : {Hp.V.in(x, s1, L, _) == True{} : Bool}; hsin) :
            {Hp.V.in(x, s1, L, Hp.Fd(k, m, n)) == True{} : Bool}}
          %enl : {Hp.V.all.in(Hp.Ptrs(m1, _), x, s1, L) == True{} : Bool}
          lp.p.allin1(m, n, k, x, s1, L, hk, hnb, htd, hkf, hmb, hP1, hs1)),
        hne => (
          %Equal.sym(List<&2, U32>, Hp.Ptrs(m1, l), Hp.Ptrs(m, l), lp.p.ptrs_ne(m, n, k, l, hne)) :
            {Hp.V.all.in(_, x, s1, L) == True{} : Bool}
          Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m, l), x, s1, L), Hp.V.all.in(Hp.Ptrs(m, l), x, s0, L), True{},
            lp.p.allin_st(Hp.Ptrs(m, l), e, m, fr, nx, pg, n, k, L, hk, hb), hP)))
      K.bool.and_i(Hp.V.all.in(Hp.Ptrs(m1, l), x, s1, L), Hp.Clo.go(rest, x, s1, L), hd,
        lp.p.clo1(rest, e, m, fr, nx, pg, n, k, L, s, hk, hnb, htd, hkf, hmb, hfk, hsin, hR))

# Stat and NS stay (the clear keeps every STATIC flag)
def lp.p.statgo(j: Nat, +m: Cr.Cir.Cells, +n: U32, +k: Nat, +c: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32}) ->
  {R.Stat.go(j, lp.m1(m, n, k), c) == R.Stat.go(j, m, c) : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+i:
      Equal.trans(Nat, Nat.add(Bool.pick(Nat, Hp.Fl(lp.m1(m, n, k), c, Mc.F.static()), 1n, 0n), R.Stat.go(i, lp.m1(m, n, k), U32.inc(c))),
        Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), R.Stat.go(i, lp.m1(m, n, k), U32.inc(c))),
        Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), R.Stat.go(i, m, U32.inc(c))),
        Equal.cong(Bool, Nat, w => Nat.add(Bool.pick(Nat, w, 1n, 0n), R.Stat.go(i, lp.m1(m, n, k), U32.inc(c))),
          Hp.Fl(lp.m1(m, n, k), c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), lp.p.st1(m, n, k, c, hk, hb)),
        Equal.cong(Nat, Nat, w => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), w),
          R.Stat.go(i, lp.m1(m, n, k), U32.inc(c)), R.Stat.go(i, m, U32.inc(c)), lp.p.statgo(i, m, n, k, U32.inc(c), hk, hb)))

def lp.p.nseq(cs: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +k: Nat,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32}) ->
  {lp.NS(cs, lp.m1(m, n, k)) == lp.NS(cs, m) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+z, rest}:
      Equal.trans(Bool, Bool.not(Hp.Fl(lp.m1(m, n, k), z, Mc.F.static())) && lp.NS(rest, lp.m1(m, n, k)),
        Bool.not(Hp.Fl(m, z, Mc.F.static())) && lp.NS(rest, lp.m1(m, n, k)), Bool.not(Hp.Fl(m, z, Mc.F.static())) && lp.NS(rest, m),
        Equal.cong(Bool, Bool, w => Bool.not(w) && lp.NS(rest, lp.m1(m, n, k)), Hp.Fl(lp.m1(m, n, k), z, Mc.F.static()), Hp.Fl(m, z, Mc.F.static()),
          lp.p.st1(m, n, k, z, hk, hb)),
        Equal.cong(Bool, Bool, w => Bool.not(Hp.Fl(m, z, Mc.F.static())) && w, lp.NS(rest, lp.m1(m, n, k)), lp.NS(rest, m),
          lp.p.nseq(rest, m, n, k, hk, hb)))

def lp.p.sf1eq(ns: List<&2, U32>, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +n: U32, +k: Nat) ->
  {P.cp.same_f1(ns, m0, lp.m1(m, n, k)) == P.cp.same_f1(ns, m0, m) : Bool}:
  match ns:
    case Nil{}:
      {==}
    case Con{+z, rest}:
      Equal.trans(Bool, U32.is_eq(Hp.Fd(1n, lp.m1(m, n, k), z), Hp.Fd(1n, m0, z)) && P.cp.same_f1(rest, m0, lp.m1(m, n, k)),
        U32.is_eq(Hp.Fd(1n, m, z), Hp.Fd(1n, m0, z)) && P.cp.same_f1(rest, m0, lp.m1(m, n, k)),
        U32.is_eq(Hp.Fd(1n, m, z), Hp.Fd(1n, m0, z)) && P.cp.same_f1(rest, m0, m),
        Equal.cong(U32, Bool, w => U32.is_eq(w, Hp.Fd(1n, m0, z)) && P.cp.same_f1(rest, m0, lp.m1(m, n, k)),
          Hp.Fd(1n, lp.m1(m, n, k), z), Hp.Fd(1n, m, z), lp.p.f1(m, n, k, z)),
        Equal.cong(Bool, Bool, w => U32.is_eq(Hp.Fd(1n, m, z), Hp.Fd(1n, m0, z)) && w,
          P.cp.same_f1(rest, m0, lp.m1(m, n, k)), P.cp.same_f1(rest, m0, m), lp.p.sf1eq(rest, m0, m, n, k)))

def lp.p.sf1r(ns: List<&2, U32>, +m: Cr.Cir.Cells) -> {P.cp.same_f1(ns, m, m) == True{} : Bool}:
  match ns:
    case Nil{}:
      {==}
    case Con{+z, rest}:
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, m, z), Hp.Fd(1n, m, z)), P.cp.same_f1(rest, m, m),
        HpV.agree.u32.eq.refl(Hp.Fd(1n, m, z)), lp.p.sf1r(rest, m))

# the live cells have no cell twice
def lp.p.nd(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw: List<&2, U32>,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool}) -> {Hp.V.nodup(lp.LA(e, nw)) == True{} : Bool}:
  +x = lp.x(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +hr = lp.gi_room(e, m, fr, nx, pg, nw, hgi)
  PR.pr.part_elim(Hp.V.free(sv), x, sv, lp.LA(e, nw), {Hp.V.nodup(lp.LA(e, nw)) == True{} : Bool},
    K.bool.and_l(Hp.Part(x, sv, lp.LA(e, nw)), Hp.Fix(x, sv), hr),
    F => er => hnd => hown => hlen => PR.pr.nodup_app_l(lp.LA(e, nw), F, hnd))

def lp.p.nA(+A: List<&2, U32>, +n: U32, +B: List<&2, U32>,
  +hnd: {Hp.V.nodup(List.append(&2, U32, A, Con{n, B})) == True{} : Bool}) -> {K.Mem(A, n) == False{} : Bool}:
  K.bool.case(K.Mem(A, n), {K.Mem(A, n) == False{} : Bool},
    ht => Empty.absurd({K.Mem(A, n) == False{} : Bool},
      PR.pr.nodup_app_disj(A, Con{n, B}, n, hnd, ht, K.bool.or_l(U32.is_eq(n, n), K.Mem(B, n), HpV.agree.u32.eq.refl(n)))),
    hf => hf)

def lp.p.nB(A: List<&2, U32>, +n: U32, +B: List<&2, U32>,
  +hnd: {Hp.V.nodup(List.append(&2, U32, A, Con{n, B})) == True{} : Bool}) -> {K.Mem(B, n) == False{} : Bool}:
  K.bool.not_t(K.Mem(B, n), K.bool.and_l(Bool.not(K.Mem(B, n)), Hp.V.nodup(B), PR.pr.nodup_app_r(A, Con{n, B}, hnd)))

# n is not a cell at the call: it is one of the copy's cells or the root
def lp.p.nl0(nw: List<&2, U32>, +c: U32, +L0: List<&2, U32>, +n: U32,
  +hnd: {Hp.V.nodup(List.append(&2, U32, nw, Con{c, L0})) == True{} : Bool},
  +hm: {K.Mem(List.append(&2, U32, nw, Con{c, Nil{}}), n) == True{} : Bool}) -> {K.Mem(L0, n) == False{} : Bool}:
  match nw:
    case Nil{}:
      P.cp.or_elim(U32.is_eq(c, n), False{}, {K.Mem(L0, n) == False{} : Bool}, hm,
        hq => (%P.cp.u32_is_eq_ok(c, n, hq) : {K.Mem(L0, _) == False{} : Bool};
          K.bool.not_t(K.Mem(L0, c), K.bool.and_l(Bool.not(K.Mem(L0, c)), Hp.V.nodup(L0), hnd))),
        hf => K.bool.ff({K.Mem(L0, n) == False{} : Bool}, hf))
    case Con{+h, +rest}:
      +R = List.append(&2, U32, rest, Con{c, L0})
      +hn1 = K.bool.not_t(K.Mem(R, h), K.bool.and_l(Bool.not(K.Mem(R, h)), Hp.V.nodup(R), hnd))
      +hn2 = K.bool.and_r(Bool.not(K.Mem(R, h)), Hp.V.nodup(R), hnd)
      P.cp.or_elim(U32.is_eq(h, n), K.Mem(List.append(&2, U32, rest, Con{c, Nil{}}), n), {K.Mem(L0, n) == False{} : Bool}, hm,
        hq => (%P.cp.u32_is_eq_ok(h, n, hq) : {K.Mem(L0, _) == False{} : Bool};
          HpV.agree.or.tail.false(U32.is_eq(c, h), K.Mem(L0, h), HpV.agree.or.tail.false(K.Mem(rest, h), K.Mem(Con{c, L0}, h),
            (%HpC.cnt.mem.append(rest, Con{c, L0}, h) : {_ == False{} : Bool}; hn1)))),
        hr => lp.p.nl0(rest, c, L0, n, hn2, hr))

# field 0 of a source cell is as at the call
def lp.p.f0s(+e: lp.E, g: Nat, +P: lp.Pc, +s: U32, +cj: Nat, +m: Cr.Cir.Cells, +hgd: lp.GD(e, m), +hsrc: lp.Src(e, P, g, s, cj),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool}) ->
  {Hp.Fd(0n, m, s) == Hp.Fd(0n, lp.m0(e), s) : U32}:
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +hv = lp.p.s_in(e, g, P, s, cj, hsrc, hin)
  +hor = P.cp.or_elim(K.Mem(lp.L0(e), s), Hp.V.img(x, m0, s), {K.Mem(lp.L0(e), s) || U32.is_le(s, Hp.Cx.im(x)) == True{} : Bool}, hv,
    hm => K.bool.or_l(K.Mem(lp.L0(e), s), U32.is_le(s, Hp.Cx.im(x)), hm),
    hi => K.bool.or_r(K.Mem(lp.L0(e), s), U32.is_le(s, Hp.Cx.im(x)),
      K.bool.and_r(Bool.not(U32.is_zero(s)), U32.is_le(s, Hp.Cx.im(x)),
        K.bool.and_l(Bool.not(U32.is_zero(s)) && U32.is_le(s, Hp.Cx.im(x)), Hp.Fl(m0, s, Mc.F.static()), hi))))
  +hsm = P.cp.same_in_at(lp.L0(e), x, m0, m, lp.k.gd_ag(e, m, hgd), s, hor)
  +h0 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m, s), Hp.Fd(0n, m0, s)), U32.is_eq(Hp.Fd(2n, m, s), Hp.Fd(2n, m0, s)),
    K.bool.and_l(U32.is_eq(Hp.Fd(0n, m, s), Hp.Fd(0n, m0, s)) && U32.is_eq(Hp.Fd(2n, m, s), Hp.Fd(2n, m0, s)),
      U32.is_eq(Hp.Fd(3n, m, s), Hp.Fd(3n, m0, s)), hsm))
  P.cp.u32_is_eq_ok(Hp.Fd(0n, m, s), Hp.Fd(0n, m0, s), h0)

# a source cell is not BUILD
def lp.p.nbs_go(+e: lp.E, g: Nat, +P: lp.Pc, +s: U32, +cj: Nat, +m: Cr.Cir.Cells, +hsrc: lp.Src(e, P, g, s, cj),
  +e0: {Hp.Fd(0n, m, s) == Hp.Fd(0n, lp.m0(e), s) : U32}) ->
  {Hp.Fl(m, s, Mc.F.build()) == False{} : Bool}:
  match g:
    case 0n:
      lp.src0({Hp.Fl(m, s, Mc.F.build()) == False{} : Bool}, e, P, s, cj, hsrc)
    case 1n+f:
      +m0 = lp.m0(e)
      %Equal.sym(U32, Hp.Fd(0n, m, s), Hp.Fd(0n, m0, s), e0) : {U32.is_ne(U32.and(_, Mc.F.build()), 0) == False{} : Bool}
      lp.u2({Hp.Fl(m0, s, Mc.F.build()) == False{} : Bool}, {Hp.V.st.ok(m0, s) == True{} : Bool},
        {Hp.Fl(m0, s, Mc.F.build()) == False{} : Bool}, lp.k.nbst(e, P, f, s, cj, hsrc), nb => _ => nb)

def lp.p.nbs(+e: lp.E, +g: Nat, +P: lp.Pc, +s: U32, +cj: Nat, +m: Cr.Cir.Cells, +hgd: lp.GD(e, m), +hsrc: lp.Src(e, P, g, s, cj),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool}) ->
  {Hp.Fl(m, s, Mc.F.build()) == False{} : Bool}:
  lp.p.nbs_go(e, g, P, s, cj, m, hsrc, lp.p.f0s(e, g, P, s, cj, m, hgd, hsrc, hin))

# a source cell, STATIC after the step, is in the loop's view
def lp.p.sin1(+e: lp.E, +nw: List<&2, U32>, +s: U32, +M: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32,
  +hv: {Hp.V.in(lp.x(e), lp.st0(e), lp.L0(e), s) == True{} : Bool},
  +hs: {Hp.Fl(M, s, Mc.F.static()) == True{} : Bool}) ->
  {Hp.V.in(lp.x(e), lp.Sv(e, M, fr, nx, pg), lp.LA(e, nw), s) == True{} : Bool}:
  +x = lp.x(e)
  +Z = Bool.not(U32.is_zero(s)) && U32.is_le(s, Hp.Cx.im(x))
  P.cp.or_elim(K.Mem(lp.L0(e), s), Hp.V.img(x, lp.m0(e), s), {K.Mem(lp.LA(e, nw), s) || Hp.V.img(x, M, s) == True{} : Bool}, hv,
    hm => K.bool.or_l(K.Mem(lp.LA(e, nw), s), Hp.V.img(x, M, s), lp.p.mem_la(e, nw, s, hm)),
    hi => K.bool.or_r(K.Mem(lp.LA(e, nw), s), Hp.V.img(x, M, s),
      K.bool.and_i(Z, Hp.Fl(M, s, Mc.F.static()), K.bool.and_l(Z, Hp.Fl(lp.m0(e), s, Mc.F.static()), hi), hs)))

# field k of n after the todo bit is cleared
def lp.p.fk1(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +s: U32,
  +hfk: {Hp.Fd(k, m, n) == s : U32}) -> {Hp.Fd(k, lp.m1(m, n, k), n) == s : U32}:
  lp.k23(k, hk, kk => {Hp.Fd(kk, m, n) == s : U32} -> {Hp.Fd(kk, lp.m1(m, n, kk), n) == s : U32},
    h => Equal.trans(U32, Hp.Fd(2n, lp.m1(m, n, 2n), n), Hp.Fd(2n, m, n), s, lp.p.f_m1(m, n, 2n, 2n, {==}, {==}), h),
    h => Equal.trans(U32, Hp.Fd(3n, lp.m1(m, n, 3n), n), Hp.Fd(3n, m, n), s, lp.p.f_m1(m, n, 3n, 3n, {==}, {==}), h))(hfk)

# the other field of n after the todo bit is cleared
def lp.p.fko(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}) ->
  {Hp.Fd(lp.ko(k), lp.m1(m, n, k), n) == Hp.Fd(lp.ko(k), m, n) : U32}:
  lp.k23(k, hk, kk => {Hp.Fd(lp.ko(kk), lp.m1(m, n, kk), n) == Hp.Fd(lp.ko(kk), m, n) : U32},
    lp.p.f_m1(m, n, 2n, 3n, {==}, {==}), lp.p.f_m1(m, n, 3n, 2n, {==}, {==}))

# the budget without the piece's cells
def lp.p.bud0(+a: Nat, +t: Nat, +r: Nat, +T: Nat, +h: {Nat.is_le(Nat.add(a, Nat.add(t, r)), T) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, r), T) == True{} : Bool}:
  +L = N.add_mono(a, a, r, Nat.add(t, r), N.le_refl(a), N.le_add_l(t, r))
  HpV.view.nat.le_from_T(Nat.add(a, r), T, N.le_trans(Nat.add(a, r), Nat.add(a, Nat.add(t, r)), T, L, N.toLe(Nat.add(a, Nat.add(t, r)), T, h)))

# GD after the todo bit of the copy's cell n is cleared
def lp.p.gd_m1(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw: List<&2, U32>, +n: U32, +k: Nat,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hn: {K.Mem(lp.LA(e, nw), n) == True{} : Bool},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool}) -> lp.GD(e, lp.m1(m, n, k)):
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +L0 = lp.L0(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +L = lp.LA(e, nw)
  +M = lp.m1(m, n, k)
  +cell = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, n), U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))
  +hr = lp.gi_room(e, m, fr, nx, pg, nw, hgi)
  +hf = K.bool.and_r(Hp.Part(x, sv, L), Hp.Fix(x, sv), hr)
  +ho = P.cp.room_mem_own(x, sv, L, n, hr, hn)
  +hfi = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), n), U32.is_lt(n, Lg.St.next(sv)), ho)
  +hlt = P.cp.fix_im_lt_fi(x, sv, hf)
  +hl0 = lp.p.nl0(nw, lp.croot(e), L0, n, lp.p.nd(e, m, fr, nx, pg, nw, hgi), hnl)
  +IC = P.cp.in_cells(L0, x)
  +ag = P.cp.same_in_trans(L0, x, m0, m, M, lp.k.gd_ag(e, m, hgd), P.cp.same_in_put_fresh(L0, x, m, n, cell, hlt, hfi, hl0))
  +A1 = Hp.Agree(IC, m0, m)
  +B1 = P.cp.same_f1(lp.ns(e), m0, m)
  +H2 = Bool.and(Hp.H(x, lp.st0(e), L0, lp.rs(e), lp.fs(e), lp.chf(e)), Nat.is_le(List.length(&2, Hp.Rt, lp.rs(e)), 64n))
  +sfm = K.bool.and_r(A1, B1, K.bool.and_l(Bool.and(A1, B1), H2, hgd))
  +sf = {(%Equal.sym(Bool, P.cp.same_f1(lp.ns(e), m0, M), B1, lp.p.sf1eq(lp.ns(e), m0, m, n, k)) : {_ == True{} : Bool}; sfm) :
    {P.cp.same_f1(lp.ns(e), m0, M) == True{} : Bool}}
  +hh = K.bool.and_r(Bool.and(A1, B1), H2, hgd)
  K.bool.and_i(Bool.and(Hp.Agree(IC, m0, M), P.cp.same_f1(lp.ns(e), m0, M)), H2,
    K.bool.and_i(Hp.Agree(IC, m0, M), P.cp.same_f1(lp.ns(e), m0, M), ag, sf), hh)

# the loop runs on once the field k of n shares the source s, STATIC (no inc)
def lp.p.k_st(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat,
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  kf: lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv),
  +hcs: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool},
  +hs: {Hp.Fl(lp.m1(m, n, k), s, Mc.F.static()) == True{} : Bool},
  +hO: lp.Out(e, P, Nat.add(g, lp.N0(e)), s, cjk, lp.m1(m, n, k)),
  +hW: {lp.AllW(Hp.V.cells(Nat.add(g, lp.N0(e)), lp.m1(m, n, k), s), e, Nil{}) == True{} : Bool}) ->
  lp.TW(funcs, e, lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg)):
  +x = lp.x(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +L = lp.LA(e, nw)
  +M = lp.m1(m, n, k)
  +c1 = Hp.Room(x, sv, L)
  +c2 = lp.CntB(lp.Lx(e, nw), m, L, lp.rs(e))
  +c3 = Hp.Clo(x, sv, L)
  +c4 = U32.is_le(Lg.St.next(lp.st0(e)), nx)
  +c5 = Nat.is_le(R.Stat(sv), R.Stat(lp.st0(e)))
  +c6 = R.Hw(lp.st0(e), sv, Hp.Cx.fi(x), lp.Bmax(e))
  +c7 = lp.NS(nw, m)
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hgi)
  +h7 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, hgi)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +hc5 = K.bool.and_r(c1 && c2 && c3 && c4, c5, h5)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  +hc3 = K.bool.and_r(c1 && c2, c3, h3)
  +h2 = K.bool.and_l(c1 && c2, c3, h3)
  +hc2 = K.bool.and_r(c1, c2, h2)
  +hn : {K.Mem(L, n) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, lp.LA(e, nw), List.append(&2, U32, A, Con{n, B}), hla) : {K.Mem(_, n) == True{} : Bool};
      lp.mem_app_mid(A, n, B))
  +nd = lp.p.nd(e, m, fr, nx, pg, nw, hgi)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  +hsb = lp.p.nbs(e, g, P, s, cjk, m, hgd, hsrc, hin)
  +hsin = lp.p.sin1(e, nw, s, M, fr, nx, pg, lp.p.s_in(e, g, P, s, cjk, hsrc, hin), hs)
  +hcnt = lp.p.cntb_st(lp.Lx(e, nw), m, n, k, L, lp.rs(e), s, nd, hn, hk, hnb, htd, hkf, hmb, hfk, hs, hsb, hc2)
  +hclo = lp.p.clo1(L, e, m, fr, nx, pg, n, k, L, s, hk, hnb, htd, hkf, hmb, hfk, hsin, hc3)
  +j = R.Mem.cells(sv)
  +c0 = Lg.St.first(lp.st0(e))
  +hst = {(%Equal.sym(Nat, R.Stat.go(j, M, c0), R.Stat.go(j, m, c0), lp.p.statgo(j, m, n, k, c0, hk, hb)) :
    {Nat.is_le(_, R.Stat(lp.st0(e))) == True{} : Bool}; hc5) :
    {Nat.is_le(R.Stat(lp.Sv(e, M, fr, nx, pg)), R.Stat(lp.st0(e))) == True{} : Bool}}
  +hns = {(%Equal.sym(Bool, lp.NS(nw, M), lp.NS(nw, m), lp.p.nseq(nw, m, n, k, hk, hb)) : {_ == True{} : Bool}; h7) :
    {lp.NS(nw, M) == True{} : Bool}}
  +hgi2 = lp.f.gi_store(e, m, fr, nx, pg, nw, n, 0n, U32.sub(Hp.Fd(0n, m, n), lp.tb(k)), hgi, hn, hst, hcnt, hclo, hns)
  +hnd2 : {Hp.V.nodup(List.append(&2, U32, A, Con{n, B})) == True{} : Bool} = (%hla : {Hp.V.nodup(_) == True{} : Bool}; nd)
  +cell = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, n), U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))
  +hA = Hp.agree.put(A, m, n, cell, lp.p.nA(A, n, B, hnd2))
  +hB = Hp.agree.put(B, m, n, cell, lp.p.nB(A, n, B, hnd2))
  +LN = lp.LN(e, nw)
  +hf1s = {(%Equal.sym(Bool, P.cp.same_f1(LN, m, M), P.cp.same_f1(LN, m, m), lp.p.sf1eq(LN, m, m, n, k)) : {_ == True{} : Bool};
    lp.p.sf1r(LN, m)) : P.cp.SameF1(LN, m, M)}
  +hgd2 = lp.p.gd_m1(e, m, fr, nx, pg, nw, n, k, hgi, hgd, hn, hnl)
  kf(M, fr, nx, pg, Nil{}, s, s, U32.from_nat(k), n, U32.from_nat(cjk), a11, a12, a13, hgi2, hgd2, hA, hB, hf1s,
    lp.p.f0n(m, n, k), lp.p.fk1(m, n, k, hk, s, hfk), lp.p.fko(m, n, k, hk), hO, hW, {==},
    lp.p.bud0(List.length(&2, U32, nw), lp.tc(P), rsv, P.cp.tcells(lp.t(e)), hbud))

# the cells after the inc of the source s
def lp.p.M2(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32) -> Cr.Cir.Cells:
  Cr.Cir.Cells.set(lp.m1(m, n, k), s, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(lp.m1(m, n, k), s), U32.add(Hp.Fd(1n, lp.m1(m, n, k), s), 1)))

def lp.p.clf_eq(+c2: Bool, +c1: Bool, +b2: Bool, +b1: Bool, +f2: U32, +f1: U32, +r2: Nat, +r1: Nat, +t: Nat,
  +ec: {c2 == c1 : Bool}, +eb: {b2 == b1 : Bool}, +ef: {f2 == f1 : U32}, +er: {r2 == r1 : Nat}) ->
  {lp.p.clf(c2, b2, f2, r2, t) == lp.p.clf(c1, b1, f1, r1, t) : Bool}:
  Equal.trans(Bool, lp.p.clf(c2, b2, f2, r2, t), lp.p.clf(c1, b2, f2, r2, t), lp.p.clf(c1, b1, f1, r1, t),
    Equal.cong(Bool, Bool, w => lp.p.clf(w, b2, f2, r2, t), c2, c1, ec),
    Equal.trans(Bool, lp.p.clf(c1, b2, f2, r2, t), lp.p.clf(c1, b1, f2, r2, t), lp.p.clf(c1, b1, f1, r1, t),
      Equal.cong(Bool, Bool, w => lp.p.clf(c1, w, f2, r2, t), b2, b1, eb),
      Equal.trans(Bool, lp.p.clf(c1, b1, f2, r2, t), lp.p.clf(c1, b1, f1, r2, t), lp.p.clf(c1, b1, f1, r1, t),
        Equal.cong(U32, Bool, w => lp.p.clf(c1, b1, w, r2, t), f2, f1, ef),
        Equal.cong(Nat, Bool, w => lp.p.clf(c1, b1, f1, w, t), r2, r1, er))))

# a + 1 is 1 + a
def lp.p.s1(+a: Nat) -> {Nat.add(a, 1n) == 1n+a : Nat}:
  Equal.trans(Nat, Nat.add(a, 1n), 1n+Nat.add(a, 0n), 1n+a, N.add_succ_r(a, 0n),
    Equal.cong(Nat, Nat, w => 1n+w, Nat.add(a, 0n), a, N.add_zero(a)))

# F + 1 does not wrap below a bound B
def lp.p.add1(+F: U32, +B: U32, +hlt: {U32.is_lt(F, B) == True{} : Bool}) -> {U32.to_nat(U32.add(F, 1)) == 1n+U32.to_nat(F) : Nat}:
  +a = U32.to_nat(F)
  +hle : N.Le(Nat.add(a, 1n), U32.to_nat(B)) = N.le_rw_l(1n+a, Nat.add(a, 1n), U32.to_nat(B),
    Equal.sym(Nat, Nat.add(a, 1n), 1n+a, lp.p.s1(a)), Z.lt.of(F, B, hlt))
  Equal.trans(Nat, U32.to_nat(U32.add(F, 1)), Nat.add(a, 1n), 1n+a, P.cp.u32_add_nat(F, 1, B, hle), lp.p.s1(a))

# the row of a counted cell after one more pointer and the inc of its field 1
def lp.p.cl_inc(+F: U32, +B: U32, +r: Nat, +t: Nat,
  +hlt: {U32.is_lt(F, B) == True{} : Bool},
  +h: {lp.p.clf(True{}, False{}, F, r, t) == True{} : Bool}) ->
  {lp.p.clf(True{}, False{}, U32.add(F, 1), Nat.add(r, 1n), t) == True{} : Bool}:
  +a = U32.to_nat(F)
  %Equal.sym(Nat, U32.to_nat(U32.add(F, 1)), 1n+a, lp.p.add1(F, B, hlt)) :
    {(Bool.not(True{}) || Nat.is_eq(_, Nat.add(Nat.add(r, 1n), t))) && (Bool.not(False{}) || Nat.is_eq(Nat.add(Nat.add(r, 1n), t), 1n)) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(r, 1n), 1n+r, lp.p.s1(r)) :
    {(Bool.not(True{}) || Nat.is_eq(1n+a, Nat.add(_, t))) && (Bool.not(False{}) || Nat.is_eq(Nat.add(_, t), 1n)) == True{} : Bool}
  h

# the row of a cell z other than s after the todo bit of n is cleared
def lp.p.cl_ne(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +s: U32, +z: U32,
  +hnd: {Hp.V.nodup(L) == True{} : Bool}, +hm: {K.Mem(L, n) == True{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +hne: {U32.is_eq(s, z) == False{} : Bool},
  +hc: {lp.p.cl(m, L, rs, z) == True{} : Bool}) ->
  {lp.p.cl(lp.m1(m, n, k), L, rs, z) == True{} : Bool}:
  +m1 = lp.m1(m, n, k)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  +r = Hp.V.refs(L, m, z)
  +er = Equal.trans(Nat, Hp.V.refs(L, m1, z), Nat.add(r, Bool.pick(Nat, U32.is_eq(Hp.Fd(k, m, n), z), 1n, 0n)), r,
    lp.p.refs1(L, m, n, k, z, hnd, hm, hk, hnb, htd, hkf, hmb),
    (%Equal.sym(U32, Hp.Fd(k, m, n), s, hfk) : {Nat.add(r, Bool.pick(Nat, U32.is_eq(_, z), 1n, 0n)) == r : Nat};
     %Equal.sym(Bool, U32.is_eq(s, z), False{}, hne) : {Nat.add(r, Bool.pick(Nat, _, 1n, 0n)) == r : Nat};
     N.add_zero(r)))
  Equal.trans(Bool, lp.p.cl(m1, L, rs, z), lp.p.cl(m, L, rs, z), True{},
    lp.p.cl_eq(m, L, m1, L, rs, z, lp.p.ctd1(m, n, k, z, hk, hb), lp.p.bd1(m, n, k, z, hk, hb), lp.p.f1(m, n, k, z), er), hc)

# a store to field 1 keeps whether a cell is counted
def lp.p.ct_s1(+M: Cr.Cir.Cells, +o: U32, +v: U32, +z: U32) ->
  {Hp.V.counted(Cr.Cir.Cells.set(M, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(M, o), v)), z) == Hp.V.counted(M, z) : Bool}:
  +M2 = Cr.Cir.Cells.set(M, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(M, o), v))
  Equal.cong(U32, Bool, w => lp.p.ctf(U32.and(w, 63), U32.and(w, Mc.F.static()), U32.and(w, Mc.F.build())),
    Hp.Fd(0n, M2, z), Hp.Fd(0n, M, z), PR.pr.store1_fd_ne(M, o, v, 0n, z, {==}))

# the row of the source s after the step: one more pointer, one more in field 1
def lp.p.cl_s(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +s: U32,
  +hnd: {Hp.V.nodup(L) == True{} : Bool}, +hm: {K.Mem(L, n) == True{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +hct: {Hp.V.counted(m, s) == True{} : Bool},
  +hsb: {Hp.Fl(m, s, Mc.F.build()) == False{} : Bool},
  +hlt: {U32.is_lt(Hp.Fd(1n, m, s), 2147483648) == True{} : Bool},
  +hc: {lp.p.cl(m, L, rs, s) == True{} : Bool}) ->
  {lp.p.cl(lp.p.M2(m, n, k, s), L, rs, s) == True{} : Bool}:
  +M = lp.m1(m, n, k)
  +v = U32.add(Hp.Fd(1n, M, s), 1)
  +M2 = lp.p.M2(m, n, k, s)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  +F = Hp.Fd(1n, m, s)
  +r = Hp.V.refs(L, m, s)
  +t = Hp.Rt.count(rs, s)
  +ec = Equal.trans(Bool, Hp.V.counted(M2, s), Hp.V.counted(M, s), True{}, lp.p.ct_s1(M, s, v, s),
    Equal.trans(Bool, Hp.V.counted(M, s), Hp.V.counted(m, s), True{}, lp.p.ctd1(m, n, k, s, hk, hb), hct))
  +eb = Equal.trans(Bool, Hp.Fl(M2, s, Mc.F.build()), Hp.Fl(M, s, Mc.F.build()), False{}, PR.pr.store1_fl(M, s, v, s, Mc.F.build()),
    Equal.trans(Bool, Hp.Fl(M, s, Mc.F.build()), Hp.Fl(m, s, Mc.F.build()), False{}, lp.p.bd1(m, n, k, s, hk, hb), hsb))
  +ef = Equal.trans(U32, Hp.Fd(1n, M2, s), v, U32.add(F, 1), PR.pr.store1_fd1_same(M, s, v),
    Equal.cong(U32, U32, w => U32.add(w, 1), Hp.Fd(1n, M, s), F, lp.p.f1(m, n, k, s)))
  +er = Equal.trans(Nat, Hp.V.refs(L, M2, s), Hp.V.refs(L, M, s), Nat.add(r, 1n), PR.pr.store1_refs(L, M, s, v, s),
    Equal.trans(Nat, Hp.V.refs(L, M, s), Nat.add(r, Bool.pick(Nat, U32.is_eq(Hp.Fd(k, m, n), s), 1n, 0n)), Nat.add(r, 1n),
      lp.p.refs1(L, m, n, k, s, hnd, hm, hk, hnb, htd, hkf, hmb),
      (%Equal.sym(U32, Hp.Fd(k, m, n), s, hfk) : {Nat.add(r, Bool.pick(Nat, U32.is_eq(_, s), 1n, 0n)) == Nat.add(r, 1n) : Nat};
       %Equal.sym(Bool, U32.is_eq(s, s), True{}, HpV.agree.u32.eq.refl(s)) : {Nat.add(r, Bool.pick(Nat, _, 1n, 0n)) == Nat.add(r, 1n) : Nat};
       {==})))
  +h0 = {(%hsb : {lp.p.clf(True{}, _, F, r, t) == True{} : Bool};
     %hct : {lp.p.clf(_, Hp.Fl(m, s, Mc.F.build()), F, r, t) == True{} : Bool}; hc) :
    {lp.p.clf(True{}, False{}, F, r, t) == True{} : Bool}}
  Equal.trans(Bool, lp.p.cl(M2, L, rs, s), lp.p.clf(True{}, False{}, U32.add(F, 1), Nat.add(r, 1n), t), True{},
    lp.p.clf_eq(Hp.V.counted(M2, s), True{}, Hp.Fl(M2, s, Mc.F.build()), False{}, Hp.Fd(1n, M2, s), U32.add(F, 1),
      Hp.V.refs(L, M2, s), Nat.add(r, 1n), t, ec, eb, ef, er),
    lp.p.cl_inc(F, 2147483648, r, t, hlt, h0))

# a row of CntB after the step that shares the dynamic source s
def lp.p.cl_dy(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +s: U32, +z: U32,
  +hnd: {Hp.V.nodup(L) == True{} : Bool}, +hm: {K.Mem(L, n) == True{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +hct: {Hp.V.counted(m, s) == True{} : Bool},
  +hsb: {Hp.Fl(m, s, Mc.F.build()) == False{} : Bool},
  +hlt: {U32.is_lt(Hp.Fd(1n, m, s), 2147483648) == True{} : Bool},
  +hcs: {lp.p.cl(m, L, rs, s) == True{} : Bool},
  +hc: {lp.p.cl(m, L, rs, z) == True{} : Bool}) ->
  {lp.p.cl(lp.p.M2(m, n, k, s), L, rs, z) == True{} : Bool}:
  +M = lp.m1(m, n, k)
  +v = U32.add(Hp.Fd(1n, M, s), 1)
  +M2 = lp.p.M2(m, n, k, s)
  K.bool.case(U32.is_eq(s, z), {lp.p.cl(M2, L, rs, z) == True{} : Bool},
    heq => (%P.cp.u32_is_eq_ok(s, z, heq) : {lp.p.cl(M2, L, rs, _) == True{} : Bool};
      lp.p.cl_s(m, n, k, L, rs, s, hnd, hm, hk, hnb, htd, hkf, hmb, hfk, hct, hsb, hlt, hcs)),
    hne => Equal.trans(Bool, lp.p.cl(M2, L, rs, z), lp.p.cl(M, L, rs, z), True{},
      lp.p.cl_eq(M, L, M2, L, rs, z, lp.p.ct_s1(M, s, v, z), PR.pr.store1_fl(M, s, v, z, Mc.F.build()),
        PR.pr.store1_fd1_ne(M, s, v, z, hne), PR.pr.store1_refs(L, M, s, v, z)),
      lp.p.cl_ne(m, n, k, L, rs, s, z, hnd, hm, hk, hnb, htd, hkf, hmb, hfk, hne, hc)))

# CntB after the step that shares the dynamic source s
def lp.p.cntb_dy(cs: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +k: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +s: U32,
  +hnd: {Hp.V.nodup(L) == True{} : Bool}, +hm: {K.Mem(L, n) == True{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +hct: {Hp.V.counted(m, s) == True{} : Bool},
  +hsb: {Hp.Fl(m, s, Mc.F.build()) == False{} : Bool},
  +hlt: {U32.is_lt(Hp.Fd(1n, m, s), 2147483648) == True{} : Bool},
  +hcs: {lp.p.cl(m, L, rs, s) == True{} : Bool},
  +h: {lp.CntB(cs, m, L, rs) == True{} : Bool}) ->
  {lp.CntB(cs, lp.p.M2(m, n, k, s), L, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+z, rest}:
      K.bool.and_i(lp.p.cl(lp.p.M2(m, n, k, s), L, rs, z), lp.CntB(rest, lp.p.M2(m, n, k, s), L, rs),
        lp.p.cl_dy(m, n, k, L, rs, s, z, hnd, hm, hk, hnb, htd, hkf, hmb, hfk, hct, hsb, hlt, hcs,
          K.bool.and_l(lp.p.cl(m, L, rs, z), lp.CntB(rest, m, L, rs), h)),
        lp.p.cntb_dy(rest, m, n, k, L, rs, s, hnd, hm, hk, hnb, htd, hkf, hmb, hfk, hct, hsb, hlt, hcs,
          K.bool.and_r(lp.p.cl(m, L, rs, z), lp.CntB(rest, m, L, rs), h)))

# the row of CntB at a cell of its list
def lp.p.cntb_at(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +z: U32,
  +h: {lp.CntB(cs, m, L, rs) == True{} : Bool}, +hm: {K.Mem(cs, z) == True{} : Bool}) ->
  {lp.p.cl(m, L, rs, z) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({lp.p.cl(m, L, rs, z) == True{} : Bool}, hm)
    case Con{+c, +rest}:
      P.cp.or_elim(U32.is_eq(c, z), K.Mem(rest, z), {lp.p.cl(m, L, rs, z) == True{} : Bool}, hm,
        hq => (%P.cp.u32_is_eq_ok(c, z, hq) : {lp.p.cl(m, L, rs, _) == True{} : Bool};
          K.bool.and_l(lp.p.cl(m, L, rs, c), lp.CntB(rest, m, L, rs), h)),
        hr => lp.p.cntb_at(rest, m, L, rs, z, K.bool.and_r(lp.p.cl(m, L, rs, c), lp.CntB(rest, m, L, rs), h), hr))

# field 1 of a counted cell, from its row
def lp.p.ef1(+m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +s: U32,
  +hct: {Hp.V.counted(m, s) == True{} : Bool}, +hc: {lp.p.cl(m, L, rs, s) == True{} : Bool}) ->
  {U32.to_nat(Hp.Fd(1n, m, s)) == Nat.add(Hp.V.refs(L, m, s), Hp.Rt.count(rs, s)) : Nat}:
  +X = Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, s)), Nat.add(Hp.V.refs(L, m, s), Hp.Rt.count(rs, s)))
  +h1 = K.bool.and_l(Bool.not(Hp.V.counted(m, s)) || X,
    Bool.not(Hp.Fl(m, s, Mc.F.build())) || Nat.is_eq(Nat.add(Hp.V.refs(L, m, s), Hp.Rt.count(rs, s)), 1n), hc)
  K.nat.is_eq_ok(U32.to_nat(Hp.Fd(1n, m, s)), Nat.add(Hp.V.refs(L, m, s), Hp.Rt.count(rs, s)),
    {(%hct : {Bool.not(_) || X == True{} : Bool}; h1) : {X == True{} : Bool}})

# a counted cell's field 1 is below 2^31
def lp.p.f1lt(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +c: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +ef1: {U32.to_nat(Hp.Fd(1n, Lg.St.cells(st), c)) == Nat.add(Hp.V.refs(L, Lg.St.cells(st), c), Hp.Rt.count(rs, c)) : Nat}) ->
  {U32.is_lt(Hp.Fd(1n, Lg.St.cells(st), c), 2147483648) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hnx = N.le_rw_r(U32.to_nat(Lg.St.next(st)), U32.to_nat(268435456), N.D(28n, 1n), HpC.cnt.val_268435456(),
    HpV.view.u32.le_to_nat(Lg.St.next(st), 268435456, HpC.cnt.fix.nx_le(x, st, hfix)))
  +hlen = N.le_trans(List.length(&2, U32, L), U32.to_nat(Lg.St.next(st)), N.D(28n, 1n),
    HpC.cnt.part.len_le(Hp.V.free(st), x, st, L, hpart), hnx)
  +hrefs = N.le_trans(Hp.V.refs(L, m, c), HpC.cnt.triple(List.length(&2, U32, L)), HpC.cnt.triple(N.D(28n, 1n)),
    HpC.cnt.refs.le(L, m, c), HpC.cnt.triple_mono(List.length(&2, U32, L), N.D(28n, 1n), hlen))
  +hrt0 = N.le_trans(Hp.Rt.count(rs, c), List.length(&2, Hp.Rt, rs), 64n,
    HpC.cnt.rt_count.le(rs, c), HpV.view.nat.le_to_T(List.length(&2, Hp.Rt, rs), 64n, hb))
  +hrt = HpC.cnt.le_to_D(Hp.Rt.count(rs, c), 28n, hrt0, Unit{})
  +hsum4 = HpC.cnt.bound_step(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c), 28n, hrefs, hrt)
  +hsum5 = N.le_rw_r(1n+Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), N.D(31n, 1n), U32.to_nat(2147483648),
    Equal.sym(Nat, U32.to_nat(2147483648), N.D(31n, 1n), HpC.cnt.val_2147483648()), hsum4)
  +hlt = N.le_rw_l(1n+Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), 1n+U32.to_nat(Hp.Fd(1n, m, c)), U32.to_nat(2147483648),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), U32.to_nat(Hp.Fd(1n, m, c)),
      Equal.sym(Nat, U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), ef1)),
    hsum5)
  HpV.view.u32.of_nat_lt(Hp.Fd(1n, m, c), 2147483648, hlt)

# a store to field 1 keeps NS
def lp.p.ns1(cs: List<&2, U32>, +M: Cr.Cir.Cells, +o: U32, +v: U32) ->
  {lp.NS(cs, Cr.Cir.Cells.set(M, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(M, o), v))) == lp.NS(cs, M) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      +M2 = Cr.Cir.Cells.set(M, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(M, o), v))
      Equal.trans(Bool, Bool.not(Hp.Fl(M2, z, Mc.F.static())) && lp.NS(rest, M2), Bool.not(Hp.Fl(M, z, Mc.F.static())) && lp.NS(rest, M2),
        Bool.not(Hp.Fl(M, z, Mc.F.static())) && lp.NS(rest, M),
        Equal.cong(Bool, Bool, w => Bool.not(w) && lp.NS(rest, M2), Hp.Fl(M2, z, Mc.F.static()), Hp.Fl(M, z, Mc.F.static()),
          PR.pr.store1_fl(M, o, v, z, Mc.F.static())),
        Equal.cong(Bool, Bool, w => Bool.not(Hp.Fl(M, z, Mc.F.static())) && w, lp.NS(rest, M2), lp.NS(rest, M), lp.p.ns1(rest, M, o, v)))

# GD after a store to field 1 of a cell of tag below 25
def lp.p.gd_s1(+e: lp.E, +M: Cr.Cir.Cells, +o: U32, +v: U32, +hgd: lp.GD(e, M),
  +hlt: {U32.is_lt(Hp.Tg(M, o), 25) == True{} : Bool}) ->
  lp.GD(e, Cr.Cir.Cells.set(M, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(M, o), v))):
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +L0 = lp.L0(e)
  +ns = lp.ns(e)
  +M2 = Cr.Cir.Cells.set(M, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(M, o), v))
  +IC = P.cp.in_cells(L0, x)
  +A1 = Hp.Agree(IC, m0, M)
  +B1 = P.cp.same_f1(ns, m0, M)
  +Hh = Hp.H(x, lp.st0(e), L0, lp.rs(e), lp.fs(e), lp.chf(e))
  +H2 = Bool.and(Hh, Nat.is_le(List.length(&2, Hp.Rt, lp.rs(e)), 64n))
  +agM = lp.k.gd_ag(e, M, hgd)
  +ag = P.cp.same_in_trans(L0, x, m0, M, M2, agM, P.cp.same_in_store1(L0, x, M, o, v))
  +sfm = K.bool.and_r(A1, B1, K.bool.and_l(Bool.and(A1, B1), H2, hgd))
  +hh = K.bool.and_r(Bool.and(A1, B1), H2, hgd)
  +hH = K.bool.and_l(Hh, Nat.is_le(List.length(&2, Hp.Rt, lp.rs(e)), 64n), hh)
  +sub = P.cp.outer_nodes_info.p1(x, lp.st0(e), L0, lp.rs(e), lp.fs(e), lp.chf(e), hH)
  +ge = P.cp.snd({HpC.cnt.sub(ns, L0) == True{} : Bool}, {P.cp.all_tg_ge25(ns, m0) == True{} : Bool},
    P.cp.outer_nodes_info(x, lp.st0(e), L0, lp.rs(e), lp.fs(e), lp.chf(e), hH))
  +sf = P.cp.same_f1_trans(ns, m0, M, M2, sfm, P.cp.same_f1_store1_term(L0, x, ns, m0, M, o, v, agM, sub, ge, hlt))
  K.bool.and_i(Bool.and(Hp.Agree(IC, m0, M2), P.cp.same_f1(ns, m0, M2)), H2,
    K.bool.and_i(Hp.Agree(IC, m0, M2), P.cp.same_f1(ns, m0, M2), ag, sf), hh)

# a cell at the call is not one of the copy's cells nor the root
def lp.p.nln(+nw: List<&2, U32>, +c: U32, +L0: List<&2, U32>, +s: U32,
  +hnd: {Hp.V.nodup(List.append(&2, U32, nw, Con{c, L0})) == True{} : Bool},
  +hm: {K.Mem(L0, s) == True{} : Bool}) -> {K.Mem(List.append(&2, U32, nw, Con{c, Nil{}}), s) == False{} : Bool}:
  K.bool.case(K.Mem(List.append(&2, U32, nw, Con{c, Nil{}}), s), {K.Mem(List.append(&2, U32, nw, Con{c, Nil{}}), s) == False{} : Bool},
    ht => K.bool.tf({K.Mem(List.append(&2, U32, nw, Con{c, Nil{}}), s) == False{} : Bool},
      Equal.trans(Bool, True{}, K.Mem(L0, s), False{}, Equal.sym(Bool, K.Mem(L0, s), True{}, hm), lp.p.nl0(nw, c, L0, s, hnd, ht))),
    hf => hf)

# a source that is not STATIC after the step is a cell at the call
def lp.p.sl0(+e: lp.E, +g: Nat, +P: lp.Pc, +s: U32, +cj: Nat, +m: Cr.Cir.Cells, +n: U32, +k: Nat,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32},
  +hgd: lp.GD(e, m), +hsrc: lp.Src(e, P, g, s, cj),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hns: {Hp.Fl(lp.m1(m, n, k), s, Mc.F.static()) == False{} : Bool}) -> {K.Mem(lp.L0(e), s) == True{} : Bool}:
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +M = lp.m1(m, n, k)
  +e0 = lp.p.f0s(e, g, P, s, cj, m, hgd, hsrc, hin)
  +hf : {Hp.Fl(m0, s, Mc.F.static()) == False{} : Bool} = Equal.trans(Bool, Hp.Fl(m0, s, Mc.F.static()), Hp.Fl(m, s, Mc.F.static()), False{},
    Equal.sym(Bool, Hp.Fl(m, s, Mc.F.static()), Hp.Fl(m0, s, Mc.F.static()),
      Equal.cong(U32, Bool, w => U32.is_ne(U32.and(w, Mc.F.static()), 0), Hp.Fd(0n, m, s), Hp.Fd(0n, m0, s), e0)),
    Equal.trans(Bool, Hp.Fl(m, s, Mc.F.static()), Hp.Fl(M, s, Mc.F.static()), False{},
      Equal.sym(Bool, Hp.Fl(M, s, Mc.F.static()), Hp.Fl(m, s, Mc.F.static()), lp.p.st1(m, n, k, s, hk, hb)), hns))
  +Z = Bool.not(U32.is_zero(s)) && U32.is_le(s, Hp.Cx.im(x))
  P.cp.or_elim(K.Mem(lp.L0(e), s), Hp.V.img(x, m0, s), {K.Mem(lp.L0(e), s) == True{} : Bool}, lp.p.s_in(e, g, P, s, cj, hsrc, hin),
    hm => hm,
    hi => K.bool.tf2({K.Mem(lp.L0(e), s) == True{} : Bool}, Hp.Fl(m0, s, Mc.F.static()), K.bool.and_r(Z, Hp.Fl(m0, s, Mc.F.static()), hi), hf))

# a source's tag is below 25
def lp.p.tgs(+e: lp.E, g: Nat, +P: lp.Pc, +s: U32, +cj: Nat, +hsrc: lp.Src(e, P, g, s, cj)) ->
  {U32.is_lt(Hp.Tg(lp.m0(e), s), 25) == True{} : Bool}:
  match g:
    case 0n:
      lp.src0({U32.is_lt(Hp.Tg(lp.m0(e), s), 25) == True{} : Bool}, e, P, s, cj, hsrc)
    case 1n+f:
      lp.src_tg(e, P, f, s, cj, hsrc)

# the loop runs on once the field k of n shares the source s, with one more pointer
def lp.p.k_dyn(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat,
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  kf: lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv),
  +hcs: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool},
  +hns: {Hp.Fl(lp.m1(m, n, k), s, Mc.F.static()) == False{} : Bool},
  +hO: lp.Out(e, P, Nat.add(g, lp.N0(e)), s, cjk, lp.m1(m, n, k)),
  +hW: {lp.AllW(Hp.V.cells(Nat.add(g, lp.N0(e)), lp.m1(m, n, k), s), e, Nil{}) == True{} : Bool}) ->
  lp.TW(funcs, e, lp.St(e, n, cj, s, U32.from_nat(k), n, U32.from_nat(cjk), a11, a12, a13, Cr.Cir.Cells.set(lp.m1(m, n, k), s, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(lp.m1(m, n, k), s), U32.add(Hp.Fd(1n, lp.m1(m, n, k), s), 1))), fr, nx, pg)):
  +x = lp.x(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +L = lp.LA(e, nw)
  +L0 = lp.L0(e)
  +rs = lp.rs(e)
  +M = lp.m1(m, n, k)
  +sv1 = lp.Sv(e, M, fr, nx, pg)
  +v = U32.add(Hp.Fd(1n, M, s), 1)
  +M2 = lp.p.M2(m, n, k, s)
  +c1 = Hp.Room(x, sv, L)
  +c2 = lp.CntB(lp.Lx(e, nw), m, L, rs)
  +c3 = Hp.Clo(x, sv, L)
  +c4 = U32.is_le(Lg.St.next(lp.st0(e)), nx)
  +c5 = Nat.is_le(R.Stat(sv), R.Stat(lp.st0(e)))
  +c6 = R.Hw(lp.st0(e), sv, Hp.Cx.fi(x), lp.Bmax(e))
  +c7 = lp.NS(nw, m)
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hgi)
  +h7 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, hgi)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +hw = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, h6)
  +hc5 = K.bool.and_r(c1 && c2 && c3 && c4, c5, h5)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +hnx = K.bool.and_r(c1 && c2 && c3, c4, h4)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  +hc3 = K.bool.and_r(c1 && c2, c3, h3)
  +h2 = K.bool.and_l(c1 && c2, c3, h3)
  +hc2 = K.bool.and_r(c1, c2, h2)
  +hn : {K.Mem(L, n) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, lp.LA(e, nw), List.append(&2, U32, A, Con{n, B}), hla) : {K.Mem(_, n) == True{} : Bool};
      lp.mem_app_mid(A, n, B))
  +nd = lp.p.nd(e, m, fr, nx, pg, nw, hgi)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  +hsb = lp.p.nbs(e, g, P, s, cjk, m, hgd, hsrc, hin)
  +hsL0 = lp.p.sl0(e, g, P, s, cjk, m, n, k, hk, hb, hgd, hsrc, hin, hns)
  +hsLA = lp.p.mem_la(e, nw, s, hsL0)
  +hsLx : {K.Mem(lp.Lx(e, nw), s) == True{} : Bool} =
    (%Equal.sym(Bool, K.Mem(List.append(&2, U32, nw, L0), s), Bool.or(K.Mem(nw, s), K.Mem(L0, s)), HpC.cnt.mem.append(nw, L0, s)) :
      {_ == True{} : Bool}; K.bool.or_r(K.Mem(nw, s), K.Mem(L0, s), hsL0))
  +htgm : {U32.is_lt(Hp.Tg(m, s), 25) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Tg(m, s), Hp.Tg(lp.m0(e), s), Equal.cong(U32, U32, w => U32.and(w, 63), Hp.Fd(0n, m, s), Hp.Fd(0n, lp.m0(e), s), lp.p.f0s(e, g, P, s, cjk, m, hgd, hsrc, hin))) : {U32.is_lt(_, 25) == True{} : Bool};
      lp.p.tgs(e, g, P, s, cjk, hsrc))
  +hstm = Equal.trans(Bool, Hp.Fl(m, s, Mc.F.static()), Hp.Fl(M, s, Mc.F.static()), False{},
    Equal.sym(Bool, Hp.Fl(M, s, Mc.F.static()), Hp.Fl(m, s, Mc.F.static()), lp.p.st1(m, n, k, s, hk, hb)), hns)
  +hct : {Hp.V.counted(m, s) == True{} : Bool} =
    K.bool.and_i(U32.is_lt(Hp.Tg(m, s), 25) && Bool.not(Hp.Fl(m, s, Mc.F.static())), Bool.not(Hp.Fl(m, s, Mc.F.build())),
      K.bool.and_i(U32.is_lt(Hp.Tg(m, s), 25), Bool.not(Hp.Fl(m, s, Mc.F.static())), htgm, K.bool.not_f(Hp.Fl(m, s, Mc.F.static()), hstm)),
      K.bool.not_f(Hp.Fl(m, s, Mc.F.build()), hsb))
  +hcs = lp.p.cntb_at(lp.Lx(e, nw), m, L, rs, s, hc2, hsLx)
  +hroom = lp.gi_room(e, m, fr, nx, pg, nw, hgi)
  +hlt = lp.p.f1lt(x, sv, L, rs, s, hroom, lp.gd_rs(e, m, hgd), lp.p.ef1(m, L, rs, s, hct, hcs))
  +hcnt = lp.p.cntb_dy(lp.Lx(e, nw), m, n, k, L, rs, s, nd, hn, hk, hnb, htd, hkf, hmb, hfk, hct, hsb, hlt, hcs, hc2)
  +hroomM = P.cp.room_store_live(x, sv, L, n, 0n, U32.sub(Hp.Fd(0n, m, n), lp.tb(k)), hroom, hn)
  +hroom2 = P.cp.room_store_live(x, sv1, L, s, 1n, v, hroomM, hsLA)
  +hsin = K.bool.or_l(K.Mem(L, s), Hp.V.img(x, M, s), hsLA)
  +hclo1 = lp.p.clo1(L, e, m, fr, nx, pg, n, k, L, s, hk, hnb, htd, hkf, hmb, hfk, hsin, hc3)
  +hclo = {(%Equal.sym(Bool, Hp.Clo.go(L, x, Lg.St.store(sv1, 1n, s, v), L), Hp.Clo.go(L, x, sv1, L), PR.pr.store1_clo_go(L, x, sv1, L, s, v)) :
      {_ == True{} : Bool}; hclo1) : {Hp.Clo(x, lp.Sv(e, M2, fr, nx, pg), L) == True{} : Bool}}
  +j = R.Mem.cells(sv)
  +c0 = Lg.St.first(lp.st0(e))
  +est = Equal.trans(Nat, R.Stat.go(j, M2, c0), R.Stat.go(j, M, c0), R.Stat.go(j, m, c0),
    PR.pr.store1_stat_go(j, M, s, v, c0), lp.p.statgo(j, m, n, k, c0, hk, hb))
  +hst = {(%Equal.sym(Nat, R.Stat.go(j, M2, c0), R.Stat.go(j, m, c0), est) : {Nat.is_le(_, R.Stat(lp.st0(e))) == True{} : Bool}; hc5) :
    {Nat.is_le(R.Stat(lp.Sv(e, M2, fr, nx, pg)), R.Stat(lp.st0(e))) == True{} : Bool}}
  +ens = Equal.trans(Bool, lp.NS(nw, M2), lp.NS(nw, M), lp.NS(nw, m), lp.p.ns1(nw, M, s, v), lp.p.nseq(nw, m, n, k, hk, hb))
  +hns2 = {(%Equal.sym(Bool, lp.NS(nw, M2), lp.NS(nw, m), ens) : {_ == True{} : Bool}; h7) : {lp.NS(nw, M2) == True{} : Bool}}
  +sv2 = lp.Sv(e, M2, fr, nx, pg)
  +d1 = Hp.Room(x, sv2, L)
  +d2 = lp.CntB(lp.Lx(e, nw), M2, L, rs)
  +d3 = Hp.Clo(x, sv2, L)
  +d5 = Nat.is_le(R.Stat(sv2), R.Stat(lp.st0(e)))
  +d6 = R.Hw(lp.st0(e), sv2, Hp.Cx.fi(x), lp.Bmax(e))
  +hgi2 : {lp.GI(e, M2, fr, nx, pg, nw) == True{} : Bool} = K.bool.and_i(d1 && d2 && d3 && c4 && d5 && d6, lp.NS(nw, M2),
    K.bool.and_i(d1 && d2 && d3 && c4 && d5, d6,
      K.bool.and_i(d1 && d2 && d3 && c4, d5,
        K.bool.and_i(d1 && d2 && d3, c4,
          K.bool.and_i(d1 && d2, d3, K.bool.and_i(d1, d2, hroom2, hcnt), hclo), hnx), hst), hw), hns2)
  +htgM = {(%Equal.sym(U32, Hp.Tg(M, s), Hp.Tg(m, s), lp.p.f0c(m, n, k, s, 63, hb, lp.k23(k, hk, kk => {U32.and(U32.not(lp.tb(kk)), 63) == 63 : U32}, {==}, {==}))) : {U32.is_lt(_, 25) == True{} : Bool}; htgm) :
    {U32.is_lt(Hp.Tg(M, s), 25) == True{} : Bool}}
  +hgd2 = lp.p.gd_s1(e, M, s, v, lp.p.gd_m1(e, m, fr, nx, pg, nw, n, k, hgi, hgd, hn, hnl), htgM)
  +hnd2 : {Hp.V.nodup(List.append(&2, U32, A, Con{n, B})) == True{} : Bool} = (%hla : {Hp.V.nodup(_) == True{} : Bool}; nd)
  +cell = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, n), U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))
  +hA = Hp.agree.trans(A, m, M, M2, Hp.agree.put(A, m, n, cell, lp.p.nA(A, n, B, hnd2)), Hp.agree.store1(A, M, s, v))
  +hB = Hp.agree.trans(B, m, M, M2, Hp.agree.put(B, m, n, cell, lp.p.nB(A, n, B, hnd2)), Hp.agree.store1(B, M, s, v))
  +LN = lp.LN(e, nw)
  +hf1M = {(%Equal.sym(Bool, P.cp.same_f1(LN, m, M), P.cp.same_f1(LN, m, m), lp.p.sf1eq(LN, m, m, n, k)) : {_ == True{} : Bool};
    lp.p.sf1r(LN, m)) : P.cp.SameF1(LN, m, M)}
  +hf1s = P.cp.same_f1_trans(LN, m, M, M2, hf1M,
    P.cp.same_f1_put_not_mem(LN, M, s, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(M, s), v), lp.p.nln(nw, lp.croot(e), L0, s, nd, hsL0)))
  +h0 = Equal.trans(U32, Hp.Fd(0n, M2, n), Hp.Fd(0n, M, n), U32.sub(Hp.Fd(0n, m, n), lp.tb(k)),
    PR.pr.store1_fd_ne(M, s, v, 0n, n, {==}), lp.p.f0n(m, n, k))
  +hk1 = lp.k23(k, hk, kk => {Nat.is_eq(kk, 1n) == False{} : Bool}, {==}, {==})
  +hk2 = Equal.trans(U32, Hp.Fd(k, M2, n), Hp.Fd(k, M, n), s, PR.pr.store1_fd_ne(M, s, v, k, n, hk1), lp.p.fk1(m, n, k, hk, s, hfk))
  +hko1 = lp.k23(k, hk, kk => {Nat.is_eq(lp.ko(kk), 1n) == False{} : Bool}, {==}, {==})
  +hko = Equal.trans(U32, Hp.Fd(lp.ko(k), M2, n), Hp.Fd(lp.ko(k), M, n), Hp.Fd(lp.ko(k), m, n),
    PR.pr.store1_fd_ne(M, s, v, lp.ko(k), n, hko1), lp.p.fko(m, n, k, hk))
  +G = Nat.add(g, lp.N0(e))
  +hout = lp.k.out_fr(e, P, G, s, cjk, M, M2, lp.k.src_pa(e, P, g, s, cjk, hsrc), Hp.agree.store1(Hp.V.cells(G, M, s), M, s, v), hO)
  +hw2 = {(%Equal.sym(List<&2, U32>, Hp.V.cells(G, M2, s), Hp.V.cells(G, M, s),
      PR.pr.vcells_frame(G, M, M2, s, Hp.agree.store1(Hp.V.cells(G, M, s), M, s, v))) : {lp.AllW(_, e, Nil{}) == True{} : Bool}; hW) :
    {lp.AllW(Hp.V.cells(G, M2, s), e, Nil{}) == True{} : Bool}}
  kf(M2, fr, nx, pg, Nil{}, s, s, U32.from_nat(k), n, U32.from_nat(cjk), a11, a12, a13, hgi2, hgd2, hA, hB, hf1s, h0, hk2, hko, hout, hw2, {==},
    lp.p.bud0(List.length(&2, U32, nw), lp.tc(P), rsv, P.cp.tcells(lp.t(e)), hbud))

# the cells that the read of a source visits are in the loop's view
def lp.p.allw_in(cs: List<&2, U32>, +e: lp.E, +h: {Hp.V.all.in(cs, lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool}) ->
  {lp.AllW(cs, e, Nil{}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      +x = lp.x(e)
      K.bool.and_i(lp.InW(e, Nil{}, z), lp.AllW(rest, e, Nil{}),
        K.bool.and_l(Hp.V.in(x, lp.st0(e), lp.L0(e), z), Hp.V.all.in(rest, x, lp.st0(e), lp.L0(e)), h),
        lp.p.allw_in(rest, e, K.bool.and_r(Hp.V.in(x, lp.st0(e), lp.L0(e), z), Hp.V.all.in(rest, x, lp.st0(e), lp.L0(e)), h)))

# a source's read, G levels deep, is the one g levels deep: it agrees on a
# heap with GD and stays in the loop's view
def lp.p.vw(+e: lp.E, +g: Nat, +G: Nat, +s: U32, +M: Cr.Cir.Cells, +hgd: lp.GD(e, M),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hmore: {Hp.V.cells(G, lp.m0(e), s) == Hp.V.cells(g, lp.m0(e), s) : List<&2, U32>}) ->
  {Hp.Agree(Hp.V.cells(G, lp.m0(e), s), lp.m0(e), M) == True{} : Bool} & {lp.AllW(Hp.V.cells(G, M, s), e, Nil{}) == True{} : Bool}:
  +m0 = lp.m0(e)
  +Cg = Hp.V.cells(g, m0, s)
  +CG = Hp.V.cells(G, m0, s)
  +ag = P.cp.agree_of_same_in(Cg, lp.L0(e), lp.x(e), lp.st0(e), M, hin, lp.k.gd_ag(e, M, hgd))
  +agG = {(%Equal.sym(List<&2, U32>, CG, Cg, hmore) : {Hp.Agree(_, m0, M) == True{} : Bool}; ag) : {Hp.Agree(CG, m0, M) == True{} : Bool}}
  +ec = P.cp.vcells_frame(G, m0, M, s, agG)
  +aw = lp.p.allw_in(Cg, e, hin)
  +ecM = Equal.trans(List<&2, U32>, Hp.V.cells(G, M, s), CG, Cg, ec, hmore)
  (agG, (%Equal.sym(List<&2, U32>, Hp.V.cells(G, M, s), Cg, ecM) : {lp.AllW(_, e, Nil{}) == True{} : Bool}; aw))

# a term piece's Out from its read and its V.rc
def lp.p.outt(+e: lp.E, +u: Bk.Term, +G: Nat, +o: U32, +cj: Nat, +m: Cr.Cir.Cells,
  +et: {Hp.V.tm(G, lp.x(e), m, o, cj) == Some{lp.out(e, u, cj)} : Maybe<&2, Bk.Term>},
  +er: {Hp.V.rc(G, m, o, cj) == True{} : Bool}) -> lp.Out(e, lp.Pc.t{u}, G, o, cj, m):
  +R : lp.T2 = lp.T2{Some{lp.out(e, u, cj)}, True{}}
  %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(G, lp.x(e), m, o, cj), Some{lp.out(e, u, cj)}, et) : {lp.T2{_, Hp.V.rc(G, m, o, cj)} == R : lp.T2}
  %Equal.sym(Bool, Hp.V.rc(G, m, o, cj), True{}, er) : {lp.T2{Some{lp.out(e, u, cj)}, _} == R : lp.T2}
  {==}

# a shared term piece, read at the call: its copy is itself
def lp.p.sh_t(+e: lp.E, +g: Nat, +u: Bk.Term, +s: U32, +cjk: Nat,
  +ev: {Hp.V.tm(g, lp.x(e), lp.m0(e), s, lp.D(e, cjk)) == Some{u} : Maybe<&2, Bk.Term>},
  +hfv: {U32.is_lt(Hp.Fv(lp.m0(e), s), 524287) == True{} : Bool},
  +hle: {Nat.is_le(U32.to_nat(Hp.Fv(lp.m0(e), s)), cjk) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool}) ->
  lp.Out(e, lp.Pc.t{u}, Nat.add(g, lp.N0(e)), s, cjk, lp.m0(e)):
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +d0 = lp.d0(e)
  +N0 = lp.N0(e)
  +ev2 = {(%Z.add.comm(cjk, d0) : {Hp.V.tm(g, x, m0, s, _) == Some{u} : Maybe<&2, Bk.Term>}; ev) :
    {Hp.V.tm(g, x, m0, s, Nat.add(d0, cjk)) == Some{u} : Maybe<&2, Bk.Term>}}
  +sv = P.cp.share_view(g, x, m0, s, d0, cjk, u, lp.es(e), hfv, hle, hds, ev2)
  +rc = Hp.view.rc_fv(g, x, m0, s, cjk, lp.D(e, cjk), u, hfv, hle, ev)
  lp.p.outt(e, u, Nat.add(g, N0), s, cjk, m0, Hp.view.more(g, N0, x, m0, s, cjk, lp.out(e, u, cjk), sv),
    Hp.view.rc_more(g, N0, m0, s, cjk, rc))

# a shared auxiliary piece, read at the call: its copy is itself
def lp.p.sh_a(+e: lp.E, +f: Nat, +tg: U32, +a: Bk.Term, +b: Bk.Term, +s: U32, +cjk: Nat,
  +hsrc: lp.Src(e, lp.Pc.a{tg, a, b}, 1n+f, s, cjk),
  +hfv: {U32.is_lt(Hp.Fv(lp.m0(e), s), 524287) == True{} : Bool},
  +hle: {Nat.is_le(U32.to_nat(Hp.Fv(lp.m0(e), s)), cjk) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool}) ->
  lp.Out(e, lp.Pc.a{tg, a, b}, Nat.add(1n+f, lp.N0(e)), s, cjk, lp.m0(e)) &
    {Hp.V.cells(Nat.add(1n+f, lp.N0(e)), lp.m0(e), s) == Hp.V.cells(1n+f, lp.m0(e), s) : List<&2, U32>}:
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +d0 = lp.d0(e)
  +N0 = lp.N0(e)
  +F = Nat.add(f, N0)
  +d2 = lp.dk(lp.bk(U32.to_nat(tg), 2n), cjk)
  +bk2 = Hs.Tbl.bind(tg, 2n)
  +s2 = Hp.Fd(2n, m0, s)
  +s3 = Hp.Fd(3n, m0, s)
  lp.u3({Bool.and(Hp.V.aux.chk(m0, s, tg), lp.axt(tg)) == True{} : Bool},
    {Hp.V.tm(f, x, m0, s2, lp.D(e, d2)) == Some{a} : Maybe<&2, Bk.Term>},
    {Hp.V.tm(f, x, m0, s3, lp.D(e, cjk)) == Some{b} : Maybe<&2, Bk.Term>},
    (lp.Out(e, lp.Pc.a{tg, a, b}, Nat.add(1n+f, N0), s, cjk, m0) &
      {Hp.V.cells(Nat.add(1n+f, N0), m0, s) == Hp.V.cells(1n+f, m0, s) : List<&2, U32>}),
    lp.k.asrc(e, tg, a, b, f, s, cjk, hsrc),
    h1 => ea => eb => (
      +hac = K.bool.and_l(Hp.V.aux.chk(m0, s, tg), lp.axt(tg), h1)
      +hax = K.bool.and_r(Hp.V.aux.chk(m0, s, tg), lp.axt(tg), h1)
      +ed2 = Equal.trans(Nat, d2, Nat.add(lp.bk(U32.to_nat(tg), 2n), cjk), Nat.add(cjk, bk2), lp.dk_add(lp.bk(U32.to_nat(tg), 2n), cjk),
        Equal.trans(Nat, Nat.add(lp.bk(U32.to_nat(tg), 2n), cjk), Nat.add(bk2, cjk), Nat.add(cjk, bk2),
          Equal.cong(Nat, Nat, z => Nat.add(z, cjk), lp.bk(U32.to_nat(tg), 2n), bk2, lp.bk_bind(tg, lp.k.axt_lt(tg, hax), 2n, {==})),
          Z.add.comm(bk2, cjk)))
      +eD2 = Equal.trans(Nat, Nat.add(d2, d0), Nat.add(d0, d2), Nat.add(d0, Nat.add(cjk, bk2)), Z.add.comm(d2, d0),
        Equal.cong(Nat, Nat, z => Nat.add(d0, z), d2, Nat.add(cjk, bk2), ed2))
      +ea2 = {(%eD2 : {Hp.V.tm(f, x, m0, s2, _) == Some{a} : Maybe<&2, Bk.Term>}; ea) :
        {Hp.V.tm(f, x, m0, s2, Nat.add(d0, Nat.add(cjk, bk2))) == Some{a} : Maybe<&2, Bk.Term>}}
      +eb2 = {(%Z.add.comm(cjk, d0) : {Hp.V.tm(f, x, m0, s3, _) == Some{b} : Maybe<&2, Bk.Term>}; eb) :
        {Hp.V.tm(f, x, m0, s3, Nat.add(d0, cjk)) == Some{b} : Maybe<&2, Bk.Term>}}
      lp.u2({Hp.V.tm(f, x, m0, s2, Nat.add(cjk, bk2)) == Some{C.Canon.term(El.Term.subst(a, lp.ts(e), Nat.add(cjk, bk2)), Nat.add(cjk, bk2))} : Maybe<&2, Bk.Term>},
        {Hp.V.tm(f, x, m0, s3, cjk) == Some{C.Canon.term(El.Term.subst(b, lp.ts(e), cjk), cjk)} : Maybe<&2, Bk.Term>},
        (lp.Out(e, lp.Pc.a{tg, a, b}, Nat.add(1n+f, N0), s, cjk, m0) &
          {Hp.V.cells(Nat.add(1n+f, N0), m0, s) == Hp.V.cells(1n+f, m0, s) : List<&2, U32>}),
        P.cp.share_aux_view(f, x, m0, s, tg, d0, cjk, a, b, lp.es(e), hax, hac, hfv, hle, hds, ea2, eb2),
        +p2 => +p3 => (
          +q2 = {(%Equal.sym(Nat, d2, Nat.add(cjk, bk2), ed2) :
              {Hp.V.tm(f, x, m0, s2, _) == Some{C.Canon.term(El.Term.subst(a, lp.ts(e), _), _)} : Maybe<&2, Bk.Term>}; p2) :
            {Hp.V.tm(f, x, m0, s2, d2) == Some{lp.out(e, a, d2)} : Maybe<&2, Bk.Term>}}
          +q3 = {p3 : {Hp.V.tm(f, x, m0, s3, cjk) == Some{lp.out(e, b, cjk)} : Maybe<&2, Bk.Term>}}
          +t2 = Hp.view.more(f, N0, x, m0, s2, d2, lp.out(e, a, d2), q2)
          +t3 = Hp.view.more(f, N0, x, m0, s3, cjk, lp.out(e, b, cjk), q3)
          +rc = CS.cs.aux_rc(F, x, m0, s, tg, cjk, d2, cjk, lp.out(e, a, d2), lp.out(e, b, cjk), hax, hac, hfv, hle, t2, t3)
          +R : lp.T4 = lp.T4{True{}, Some{lp.out(e, a, d2)}, Some{lp.out(e, b, cjk)}, True{}}
          +ho = {(%Equal.sym(Bool, Hp.V.aux.chk(m0, s, tg), True{}, hac) :
              {lp.T4{_, Hp.V.tm(F, x, m0, s2, d2), Hp.V.tm(F, x, m0, s3, cjk), Hp.V.rc(1n+F, m0, s, cjk)} == R : lp.T4};
            %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(F, x, m0, s2, d2), Some{lp.out(e, a, d2)}, t2) :
              {lp.T4{True{}, _, Hp.V.tm(F, x, m0, s3, cjk), Hp.V.rc(1n+F, m0, s, cjk)} == R : lp.T4};
            %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(F, x, m0, s3, cjk), Some{lp.out(e, b, cjk)}, t3) :
              {lp.T4{True{}, Some{lp.out(e, a, d2)}, _, Hp.V.rc(1n+F, m0, s, cjk)} == R : lp.T4};
            %Equal.sym(Bool, Hp.V.rc(1n+F, m0, s, cjk), True{}, rc) :
              {lp.T4{True{}, Some{lp.out(e, a, d2)}, Some{lp.out(e, b, cjk)}, _} == R : lp.T4};
            {==}) : lp.Out(e, lp.Pc.a{tg, a, b}, Nat.add(1n+f, N0), s, cjk, m0)}
          (ho, CS.cs.aux_cells_more(f, N0, x, m0, s, d2, cjk, lp.out(e, a, d2), lp.out(e, b, cjk), q2, q3))))))

# a shared piece's Out at the call, and its cells G levels deep
def lp.p.sh0(+e: lp.E, +P: lp.Pc, +g: Nat, +s: U32, +cjk: Nat, +hsrc: lp.Src(e, P, g, s, cjk),
  +hfv: {U32.is_lt(Hp.Fv(lp.m0(e), s), 524287) == True{} : Bool},
  +hle: {Nat.is_le(U32.to_nat(Hp.Fv(lp.m0(e), s)), cjk) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool}) ->
  lp.Out(e, P, Nat.add(g, lp.N0(e)), s, cjk, lp.m0(e)) & {Hp.V.cells(Nat.add(g, lp.N0(e)), lp.m0(e), s) == Hp.V.cells(g, lp.m0(e), s) : List<&2, U32>}:
  match P:
    case lp.Pc.t{+u}:
      (lp.p.sh_t(e, g, u, s, cjk, hsrc, hfv, hle, hds), P.cp.vcells_more(g, lp.N0(e), lp.x(e), lp.m0(e), s, lp.D(e, cjk), u, hsrc))
    case lp.Pc.a{+tg, +a, +b}:
      match g:
        case 0n:
          lp.src0(lp.Out(e, lp.Pc.a{tg, a, b}, Nat.add(0n, lp.N0(e)), s, cjk, lp.m0(e)) &
            {Hp.V.cells(Nat.add(0n, lp.N0(e)), lp.m0(e), s) == Hp.V.cells(0n, lp.m0(e), s) : List<&2, U32>},
            e, lp.Pc.a{tg, a, b}, s, cjk, hsrc)
        case 1n+f:
          lp.p.sh_a(e, f, tg, a, b, s, cjk, hsrc, hfv, hle, hds)

# from the Out at the call to the Out on M (a heap with GD), with AllW
def lp.p.fin(+e: lp.E, +P: lp.Pc, +g: Nat, +s: U32, +cjk: Nat, +M: Cr.Cir.Cells, +hgd: lp.GD(e, M),
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  pr: lp.Out(e, P, Nat.add(g, lp.N0(e)), s, cjk, lp.m0(e)) & {Hp.V.cells(Nat.add(g, lp.N0(e)), lp.m0(e), s) == Hp.V.cells(g, lp.m0(e), s) : List<&2, U32>}) ->
  lp.Out(e, P, Nat.add(g, lp.N0(e)), s, cjk, M) & {lp.AllW(Hp.V.cells(Nat.add(g, lp.N0(e)), M, s), e, Nil{}) == True{} : Bool}:
  (ho, hm) = pr
  +G = Nat.add(g, lp.N0(e))
  +m0 = lp.m0(e)
  -Gl = lp.Out(e, P, G, s, cjk, M) & {lp.AllW(Hp.V.cells(G, M, s), e, Nil{}) == True{} : Bool}
  lp.u2({Hp.Agree(Hp.V.cells(G, m0, s), m0, M) == True{} : Bool}, {lp.AllW(Hp.V.cells(G, M, s), e, Nil{}) == True{} : Bool}, Gl,
    lp.p.vw(e, g, G, s, M, hgd, hin, hm),
    +ha => +hw => (lp.k.out_fr(e, P, G, s, cjk, m0, M, lp.k.src_pa(e, P, g, s, cjk, hsrc), ha, ho), hw))

# the cell s agrees at the call and on M
def lp.p.sm(+e: lp.E, +g: Nat, +P: lp.Pc, +s: U32, +cj: Nat, +M: Cr.Cir.Cells, +hgd: lp.GD(e, M), +hsrc: lp.Src(e, P, g, s, cj),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool}) ->
  {Hp.V.same(lp.m0(e), M, s) == True{} : Bool}:
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +hv = lp.p.s_in(e, g, P, s, cj, hsrc, hin)
  +hor = P.cp.or_elim(K.Mem(lp.L0(e), s), Hp.V.img(x, m0, s), {K.Mem(lp.L0(e), s) || U32.is_le(s, Hp.Cx.im(x)) == True{} : Bool}, hv,
    hm => K.bool.or_l(K.Mem(lp.L0(e), s), U32.is_le(s, Hp.Cx.im(x)), hm),
    hi => K.bool.or_r(K.Mem(lp.L0(e), s), U32.is_le(s, Hp.Cx.im(x)),
      K.bool.and_r(Bool.not(U32.is_zero(s)), U32.is_le(s, Hp.Cx.im(x)),
        K.bool.and_l(Bool.not(U32.is_zero(s)) && U32.is_le(s, Hp.Cx.im(x)), Hp.Fl(m0, s, Mc.F.static()), hi))))
  P.cp.same_in_at(lp.L0(e), x, m0, M, lp.k.gd_ag(e, M, hgd), s, hor)

# a bound Var, read at the call: its copy is itself
def lp.p.bv0(+e: lp.E, +P: lp.Pc, +g: Nat, +s: U32, +cjk: Nat, +hsrc: lp.Src(e, P, g, s, cjk),
  +etg: {Hp.Tg(lp.m0(e), s) == 0 : U32},
  +hfv: {U32.is_zero(Hp.Fv(lp.m0(e), s)) == False{} : Bool},
  +hlt: {Nat.is_lt(U32.to_nat(Hp.Fd(2n, lp.m0(e), s)), cjk) == True{} : Bool}) ->
  lp.Out(e, P, Nat.add(g, lp.N0(e)), s, cjk, lp.m0(e)) & {Hp.V.cells(Nat.add(g, lp.N0(e)), lp.m0(e), s) == Hp.V.cells(g, lp.m0(e), s) : List<&2, U32>}:
  match P:
    case lp.Pc.t{+u}:
      match g:
        case 0n:
          lp.src0(lp.Out(e, lp.Pc.t{u}, Nat.add(0n, lp.N0(e)), s, cjk, lp.m0(e)) &
            {Hp.V.cells(Nat.add(0n, lp.N0(e)), lp.m0(e), s) == Hp.V.cells(0n, lp.m0(e), s) : List<&2, U32>},
            e, lp.Pc.t{u}, s, cjk, hsrc)
        case 1n+f:
          +x = lp.x(e)
          +m0 = lp.m0(e)
          +N0 = lp.N0(e)
          +D = lp.D(e, cjk)
          +i = U32.to_nat(Hp.Fd(2n, m0, s))
          +eu = P.cp.vtm_var(1n+f, x, m0, s, D, u, hsrc, etg, hfv)
          +et0 = CS.cs.var_depth(1n+f, x, m0, s, D, cjk, u, hsrc, etg, hfv)
          +eo = {(%Equal.sym(Bk.Term, u, Bk.Term.Var{i}, eu) : {lp.out(e, _, cjk) == _ : Bk.Term};
            P.cp.canon_subst_var_lt(i, lp.ts(e), cjk, hlt)) : {lp.out(e, u, cjk) == u : Bk.Term}}
          +et = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f, x, m0, s, cjk), Some{u}, Some{lp.out(e, u, cjk)}, et0,
            Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, lp.out(e, u, cjk), Equal.sym(Bk.Term, lp.out(e, u, cjk), u, eo)))
          +rc = CS.cs.rc_var(f, m0, s, cjk, etg, hlt)
          (lp.p.outt(e, u, Nat.add(1n+f, N0), s, cjk, m0, Hp.view.more(1n+f, N0, x, m0, s, cjk, lp.out(e, u, cjk), et),
              Hp.view.rc_more(1n+f, N0, m0, s, cjk, rc)),
            P.cp.vcells_more(1n+f, N0, x, m0, s, D, u, hsrc))
    case lp.Pc.a{+tg, +a, +b}:
      match g:
        case 0n:
          lp.src0(lp.Out(e, lp.Pc.a{tg, a, b}, Nat.add(0n, lp.N0(e)), s, cjk, lp.m0(e)) &
            {Hp.V.cells(Nat.add(0n, lp.N0(e)), lp.m0(e), s) == Hp.V.cells(0n, lp.m0(e), s) : List<&2, U32>},
            e, lp.Pc.a{tg, a, b}, s, cjk, hsrc)
        case 1n+f:
          -Gl = lp.Out(e, lp.Pc.a{tg, a, b}, Nat.add(1n+f, lp.N0(e)), s, cjk, lp.m0(e)) &
            {Hp.V.cells(Nat.add(1n+f, lp.N0(e)), lp.m0(e), s) == Hp.V.cells(1n+f, lp.m0(e), s) : List<&2, U32>}
          +m0 = lp.m0(e)
          lp.u3({Bool.and(Hp.V.aux.chk(m0, s, tg), lp.axt(tg)) == True{} : Bool},
            {Hp.V.tm(f, lp.x(e), m0, Hp.Fd(2n, m0, s), lp.D(e, lp.dk(lp.bk(U32.to_nat(tg), 2n), cjk))) == Some{a} : Maybe<&2, Bk.Term>},
            {Hp.V.tm(f, lp.x(e), m0, Hp.Fd(3n, m0, s), lp.D(e, cjk)) == Some{b} : Maybe<&2, Bk.Term>}, Gl,
            lp.k.asrc(e, tg, a, b, f, s, cjk, hsrc),
            h1 => _ => _ => (
              +hac = K.bool.and_l(Hp.V.aux.chk(m0, s, tg), lp.axt(tg), h1)
              +hax = K.bool.and_r(Hp.V.aux.chk(m0, s, tg), lp.axt(tg), h1)
              +e0 = Equal.trans(U32, 0, Hp.Tg(m0, s), tg, Equal.sym(U32, Hp.Tg(m0, s), 0, etg), P.cp.aux_chk_tg(m0, s, tg, hac))
              P.cp.or_elim(U32.is_eq(tg, 23), U32.is_eq(tg, 24), Gl, hax,
                h23 => K.bool.tf(Gl, Equal.cong(U32, Bool, z => U32.is_zero(z), 0, 23, Equal.trans(U32, 0, tg, 23, e0, P.cp.u32_is_eq_ok(tg, 23, h23)))),
                h24 => K.bool.tf(Gl, Equal.cong(U32, Bool, z => U32.is_zero(z), 0, 24, Equal.trans(U32, 0, tg, 24, e0, P.cp.u32_is_eq_ok(tg, 24, h24)))))))

# the copy of a shared source is the source itself, read at the depth cjk
def lp.p.sh_sem(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat,
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  +hcs: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool},
  +h1: {U32.is_lt(Hp.Fv(lp.m1(m, n, k), s), Mc.F.fv_max()) && U32.is_le(Hp.Fv(lp.m1(m, n, k), s), U32.from_nat(cjk)) == True{} : Bool}) ->
  lp.Out(e, P, Nat.add(g, lp.N0(e)), s, cjk, lp.m1(m, n, k)) & {lp.AllW(Hp.V.cells(Nat.add(g, lp.N0(e)), lp.m1(m, n, k), s), e, Nil{}) == True{} : Bool}:
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +M = lp.m1(m, n, k)
  +hn : {K.Mem(lp.LA(e, nw), n) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, lp.LA(e, nw), List.append(&2, U32, A, Con{n, B}), hla) : {K.Mem(_, n) == True{} : Bool};
      lp.mem_app_mid(A, n, B))
  +hgdM = lp.p.gd_m1(e, m, fr, nx, pg, nw, n, k, hgi, hgd, hn, hnl)
  +ef0 = lp.p.f0s(e, g, P, s, cjk, M, hgdM, hsrc, hin)
  +h1b = {(%ef0 : {U32.is_lt(U32.shrn(_, 13n), Mc.F.fv_max()) && U32.is_le(U32.shrn(_, 13n), U32.from_nat(cjk)) == True{} : Bool}; h1) :
    {U32.is_lt(Hp.Fv(m0, s), 524287) && U32.is_le(Hp.Fv(m0, s), U32.from_nat(cjk)) == True{} : Bool}}
  +hfv = K.bool.and_l(U32.is_lt(Hp.Fv(m0, s), 524287), U32.is_le(Hp.Fv(m0, s), U32.from_nat(cjk)), h1b)
  +hleu = K.bool.and_r(U32.is_lt(Hp.Fv(m0, s), 524287), U32.is_le(Hp.Fv(m0, s), U32.from_nat(cjk)), h1b)
  +hle = HpV.view.nat.le_from_T(U32.to_nat(Hp.Fv(m0, s)), cjk,
    N.le_trans(U32.to_nat(Hp.Fv(m0, s)), U32.to_nat(U32.from_nat(cjk)), cjk,
      HpV.view.u32.le_to_nat(Hp.Fv(m0, s), U32.from_nat(cjk), hleu), CS.cs.tn_le(cjk)))
  lp.p.fin(e, P, g, s, cjk, M, hgdM, hsrc, hin, lp.p.sh0(e, P, g, s, cjk, hsrc, hfv, hle, hds))

# the copy of a bound Var is the Var itself
def lp.p.bv_sem(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat,
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  +hcs: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool},
  +h1: {U32.is_lt(Hp.Fv(lp.m1(m, n, k), s), Mc.F.fv_max()) && U32.is_le(Hp.Fv(lp.m1(m, n, k), s), U32.from_nat(cjk)) == False{} : Bool},
  +h2: {U32.is_eq(Hp.Tg(lp.m1(m, n, k), s), Mc.T.var()) == True{} : Bool},
  +h3: {U32.is_lt(Hp.Fd(2n, lp.m1(m, n, k), s), U32.from_nat(cjk)) == True{} : Bool}) ->
  lp.Out(e, P, Nat.add(g, lp.N0(e)), s, cjk, lp.m1(m, n, k)) & {lp.AllW(Hp.V.cells(Nat.add(g, lp.N0(e)), lp.m1(m, n, k), s), e, Nil{}) == True{} : Bool}:
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +M = lp.m1(m, n, k)
  +hn : {K.Mem(lp.LA(e, nw), n) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, lp.LA(e, nw), List.append(&2, U32, A, Con{n, B}), hla) : {K.Mem(_, n) == True{} : Bool};
      lp.mem_app_mid(A, n, B))
  +hgdM = lp.p.gd_m1(e, m, fr, nx, pg, nw, n, k, hgi, hgd, hn, hnl)
  +ef0 = lp.p.f0s(e, g, P, s, cjk, M, hgdM, hsrc, hin)
  +hsm = lp.p.sm(e, g, P, s, cjk, M, hgdM, hsrc, hin)
  +ef2 = HpV.agree.same.f2(m0, M, s, hsm)
  +etgM = P.cp.u32_is_eq_ok(Hp.Tg(M, s), 0, h2)
  +etg = {(%ef0 : {U32.and(_, 63) == 0 : U32}; etgM) : {Hp.Tg(m0, s) == 0 : U32}}
  +fvM = Hp.Fv(M, s)
  +hfvM = K.bool.case(U32.is_zero(fvM), {U32.is_zero(fvM) == False{} : Bool},
    hz => (
      +ez = P.cp.u32_is_eq_ok(fvM, 0, hz)
      +ht = K.bool.and_i(U32.is_lt(fvM, Mc.F.fv_max()), U32.is_le(fvM, U32.from_nat(cjk)),
        (%Equal.sym(U32, fvM, 0, ez) : {U32.is_lt(_, Mc.F.fv_max()) == True{} : Bool}; {==}),
        (%Equal.sym(U32, fvM, 0, ez) : {U32.is_le(_, U32.from_nat(cjk)) == True{} : Bool};
          HpV.view.u32.of_nat_le(0, U32.from_nat(cjk), N.le_zero(U32.to_nat(U32.from_nat(cjk))))))
      K.bool.tf({U32.is_zero(fvM) == False{} : Bool},
        Equal.trans(Bool, True{}, U32.is_lt(fvM, Mc.F.fv_max()) && U32.is_le(fvM, U32.from_nat(cjk)), False{},
          Equal.sym(Bool, U32.is_lt(fvM, Mc.F.fv_max()) && U32.is_le(fvM, U32.from_nat(cjk)), True{}, ht), h1))),
    hnz => hnz)
  +hfv = {(%ef0 : {U32.is_zero(U32.shrn(_, 13n)) == False{} : Bool}; hfvM) : {U32.is_zero(Hp.Fv(m0, s)) == False{} : Bool}}
  +h3b = {(%ef2 : {U32.is_lt(_, U32.from_nat(cjk)) == True{} : Bool}; h3) : {U32.is_lt(Hp.Fd(2n, m0, s), U32.from_nat(cjk)) == True{} : Bool}}
  +hlt = P.cp.nat_lt_of_le_succ(U32.to_nat(Hp.Fd(2n, m0, s)), cjk,
    N.le_trans(1n+U32.to_nat(Hp.Fd(2n, m0, s)), U32.to_nat(U32.from_nat(cjk)), cjk,
      HpV.view.u32.lt_to_nat(Hp.Fd(2n, m0, s), U32.from_nat(cjk), h3b), CS.cs.tn_le(cjk)))
  lp.p.fin(e, P, g, s, cjk, M, hgdM, hsrc, hin, lp.p.bv0(e, P, g, s, cjk, hsrc, etg, hfv, hlt))

# the share case: the source is closed enough at the depth cjk
def lp.p.c_share(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat, ih: lp.NT(funcs, e, g),
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  kf: lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv),
  +hcs: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool},
  +h1: {U32.is_lt(Hp.Fv(lp.m1(m, n, k), s), Mc.F.fv_max()) && U32.is_le(Hp.Fv(lp.m1(m, n, k), s), U32.from_nat(cjk)) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.inc(5n), lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg), lp.b(e),
    x => lp.TW(funcs, e, x), Lg.No):
  +Sp = lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg)
  +hnz = lp.p.s_nz(funcs, e, g, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud)
  lp.u2(lp.Out(e, P, Nat.add(g, lp.N0(e)), s, cjk, lp.m1(m, n, k)), {lp.AllW(Hp.V.cells(Nat.add(g, lp.N0(e)), lp.m1(m, n, k), s), e, Nil{}) == True{} : Bool},
    Lg.Tot.go(funcs, True{}, Mc.M.inc(5n), Sp, lp.b(e), x => lp.TW(funcs, e, x), Lg.No), lp.p.sh_sem(funcs, e, g, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud, hcs, h1),
    hO => hW => lp.p.tinc(funcs, e, Sp, s, lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv), kf, {==}, hnz, hcs,
      hs => kf1 => lp.p.k_st(funcs, e, g, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud, kf1, hcs, hs, hO, hW),
      hns => kf1 => lp.p.k_dyn(funcs, e, g, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud, kf1, hcs, hns, hO, hW)))

# a Var bound inside the copy: shared
def lp.p.c_bvar(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat, ih: lp.NT(funcs, e, g),
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  kf: lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv),
  +hcs: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool},
  +h1: {U32.is_lt(Hp.Fv(lp.m1(m, n, k), s), Mc.F.fv_max()) && U32.is_le(Hp.Fv(lp.m1(m, n, k), s), U32.from_nat(cjk)) == False{} : Bool},
  +h2: {U32.is_eq(Hp.Tg(lp.m1(m, n, k), s), Mc.T.var()) == True{} : Bool},
  +h3: {U32.is_lt(Hp.Fd(2n, lp.m1(m, n, k), s), U32.from_nat(cjk)) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.inc(5n), lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg), lp.b(e),
    x => lp.TW(funcs, e, x), Lg.No):
  +Sp = lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg)
  +hnz = lp.p.s_nz(funcs, e, g, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud)
  lp.u2(lp.Out(e, P, Nat.add(g, lp.N0(e)), s, cjk, lp.m1(m, n, k)), {lp.AllW(Hp.V.cells(Nat.add(g, lp.N0(e)), lp.m1(m, n, k), s), e, Nil{}) == True{} : Bool},
    Lg.Tot.go(funcs, True{}, Mc.M.inc(5n), Sp, lp.b(e), x => lp.TW(funcs, e, x), Lg.No), lp.p.bv_sem(funcs, e, g, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud, hcs, h1, h2, h3),
    hO => hW => lp.p.tinc(funcs, e, Sp, s, lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv), kf, {==}, hnz, hcs,
      hs => kf1 => lp.p.k_st(funcs, e, g, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud, kf1, hcs, hs, hO, hW),
      hns => kf1 => lp.p.k_dyn(funcs, e, g, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud, kf1, hcs, hns, hO, hW)))

# M.put(8, 7, ev): the store into field k (2 or 3, register 7) of the cell c (register 8)
def lp.p.tput_seq(+funcs: List<&2, Cr.Cir.Func>, +ev: Cr.Cir.Expr, +rest: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +k: Nat, +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +c: U32, +v: U32,
  +h7: {Cr.Cir.eval.in(True{}, Mc.M.g(7n), st) == Some{U32.from_nat(k)} : Maybe<&2, U32>},
  +hc: {Cr.Cir.eval.in(True{}, Mc.M.g(8n), st) == Some{c} : Maybe<&2, U32>},
  +hv: {Cr.Cir.eval.in(True{}, ev, st) == Some{v} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c) == True{} : Bool},
  t: Lg.Tot.go(funcs, True{}, rest, Lg.St.store(st, k, c, v), b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.put(8n, 7n, ev), rest}, st, b, Q, H):
  lp.k23(k, hk, kk => {Cr.Cir.eval.in(True{}, Mc.M.g(7n), st) == Some{U32.from_nat(kk)} : Maybe<&2, U32>} ->
      Lg.Tot.go(funcs, True{}, rest, Lg.St.store(st, kk, c, v), b, Q, H) ->
      Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.put(8n, 7n, ev), rest}, st, b, Q, H),
    h7 => t2 => Lg.tot.seq.go(funcs, True{}, Mc.M.put(8n, 7n, ev), rest, st, b, Q, H,
      lp.p.tif_t(funcs, Mc.M.eq(Mc.M.g(7n), Mc.M.c(2)), Mc.M.st(2n, Mc.M.g(8n), ev), Mc.M.st(3n, Mc.M.g(8n), ev), st, b,
        x => Lg.Tot.go(funcs, True{}, rest, x, b, Q, H), H,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 2, 2), P.cp.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(7n), Mc.M.c(2), st, 2, 2, h7, {==}), {==},
        Lg.tot.of_wp.go(funcs, True{}, Cr.Cir.Stmt.store{2n, Mc.M.g(8n), ev}, st, b, _ => x => Lg.Tot.go(funcs, True{}, rest, x, b, Q, H), H,
          P.cp.wp_store(funcs, True{}, 2n, Mc.M.g(8n), ev, st, b, _ => x => Lg.Tot.go(funcs, True{}, rest, x, b, Q, H), H, c, v, hc, hv, hi, t2)))),
    h7 => t2 => Lg.tot.seq.go(funcs, True{}, Mc.M.put(8n, 7n, ev), rest, st, b, Q, H,
      lp.p.tif_f(funcs, Mc.M.eq(Mc.M.g(7n), Mc.M.c(2)), Mc.M.st(2n, Mc.M.g(8n), ev), Mc.M.st(3n, Mc.M.g(8n), ev), st, b,
        x => Lg.Tot.go(funcs, True{}, rest, x, b, Q, H), H,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 3, 2), P.cp.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(7n), Mc.M.c(2), st, 3, 2, h7, {==}), {==},
        Lg.tot.of_wp.go(funcs, True{}, Cr.Cir.Stmt.store{3n, Mc.M.g(8n), ev}, st, b, _ => x => Lg.Tot.go(funcs, True{}, rest, x, b, Q, H), H,
          P.cp.wp_store(funcs, True{}, 3n, Mc.M.g(8n), ev, st, b, _ => x => Lg.Tot.go(funcs, True{}, rest, x, b, Q, H), H, c, v, hc, hv, hi, t2)))))(h7, t)

# a cell not in L is not in a sublist of L
def lp.p.nsub(xs: List<&2, U32>, +L: List<&2, U32>, +o: U32,
  +hs: {HpC.cnt.sub(xs, L) == True{} : Bool}, +hl: {K.Mem(L, o) == False{} : Bool}) -> {K.Mem(xs, o) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      +hz = K.bool.and_l(K.Mem(L, z), HpC.cnt.sub(rest, L), hs)
      +hr = K.bool.and_r(K.Mem(L, z), HpC.cnt.sub(rest, L), hs)
      +hne : {U32.is_eq(z, o) == False{} : Bool} = K.bool.case(U32.is_eq(z, o), {U32.is_eq(z, o) == False{} : Bool},
        heq => K.bool.tf({U32.is_eq(z, o) == False{} : Bool}, Equal.trans(Bool, True{}, K.Mem(L, o), False{},
          Equal.sym(Bool, K.Mem(L, o), True{}, (%P.cp.u32_is_eq_ok(z, o, heq) : {K.Mem(L, _) == True{} : Bool}; hz)), hl)),
        hf => hf)
      +hn2 = lp.p.nsub(rest, L, o, hr, hl)
      %Equal.sym(Bool, U32.is_eq(z, o), False{}, hne) : {Bool.or(_, K.Mem(rest, o)) == False{} : Bool}
      %Equal.sym(Bool, K.Mem(rest, o), False{}, hn2) : {Bool.or(False{}, _) == False{} : Bool}
      {==}

# GD after a put into a fresh own cell o (not at the call, above the image)
def lp.p.gd_put(+e: lp.E, +M: Cr.Cir.Cells, +o: U32, +cell: Cr.Cir.Cell, +hgd: lp.GD(e, M),
  +hlt: {U32.is_lt(Hp.Cx.im(lp.x(e)), Hp.Cx.fi(lp.x(e))) == True{} : Bool},
  +hfi: {U32.is_le(Hp.Cx.fi(lp.x(e)), o) == True{} : Bool},
  +hl0: {K.Mem(lp.L0(e), o) == False{} : Bool}) -> lp.GD(e, Cr.Cir.Cells.set(M, o, cell)):
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +L0 = lp.L0(e)
  +ns = lp.ns(e)
  +M2 = Cr.Cir.Cells.set(M, o, cell)
  +IC = P.cp.in_cells(L0, x)
  +A1 = Hp.Agree(IC, m0, M)
  +B1 = P.cp.same_f1(ns, m0, M)
  +Hh = Hp.H(x, lp.st0(e), L0, lp.rs(e), lp.fs(e), lp.chf(e))
  +H2 = Bool.and(Hh, Nat.is_le(List.length(&2, Hp.Rt, lp.rs(e)), 64n))
  +ag = P.cp.same_in_trans(L0, x, m0, M, M2, lp.k.gd_ag(e, M, hgd), P.cp.same_in_put_fresh(L0, x, M, o, cell, hlt, hfi, hl0))
  +sfm = K.bool.and_r(A1, B1, K.bool.and_l(Bool.and(A1, B1), H2, hgd))
  +hh = K.bool.and_r(Bool.and(A1, B1), H2, hgd)
  +hH = K.bool.and_l(Hh, Nat.is_le(List.length(&2, Hp.Rt, lp.rs(e)), 64n), hh)
  +sub = P.cp.outer_nodes_info.p1(x, lp.st0(e), L0, lp.rs(e), lp.fs(e), lp.chf(e), hH)
  +sf = P.cp.same_f1_trans(ns, m0, M, M2, sfm, P.cp.same_f1_put_not_mem(ns, M, o, cell, lp.p.nsub(ns, L0, o, sub, hl0)))
  K.bool.and_i(Bool.and(Hp.Agree(IC, m0, M2), P.cp.same_f1(ns, m0, M2)), H2,
    K.bool.and_i(Hp.Agree(IC, m0, M2), P.cp.same_f1(ns, m0, M2), ag, sf), hh)

def lp.p.fvk_st(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat,
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32, +b5: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hsb: {Hp.Fl(m, s, Mc.F.build()) == False{} : Bool},
  +hsv: {Hp.V.in(lp.x(e), lp.st0(e), lp.L0(e), s) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  kf: lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv),
  +hs: {Hp.Fl(lp.m1(m, n, k), s, Mc.F.static()) == True{} : Bool},
  +hO: lp.Out(e, P, Nat.add(g, lp.N0(e)), s, cjk, lp.m1(m, n, k)),
  +hW: {lp.AllW(Hp.V.cells(Nat.add(g, lp.N0(e)), lp.m1(m, n, k), s), e, Nil{}) == True{} : Bool}) ->
  lp.TW(funcs, e, lp.St(e, n, cj, b5, U32.from_nat(k), n, U32.from_nat(cjk), a11, a12, a13, lp.m1(m, n, k), fr, nx, pg)):
  +x = lp.x(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +L = lp.LA(e, nw)
  +M = lp.m1(m, n, k)
  +c1 = Hp.Room(x, sv, L)
  +c2 = lp.CntB(lp.Lx(e, nw), m, L, lp.rs(e))
  +c3 = Hp.Clo(x, sv, L)
  +c4 = U32.is_le(Lg.St.next(lp.st0(e)), nx)
  +c5 = Nat.is_le(R.Stat(sv), R.Stat(lp.st0(e)))
  +c6 = R.Hw(lp.st0(e), sv, Hp.Cx.fi(x), lp.Bmax(e))
  +c7 = lp.NS(nw, m)
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hgi)
  +h7 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, hgi)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +hc5 = K.bool.and_r(c1 && c2 && c3 && c4, c5, h5)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  +hc3 = K.bool.and_r(c1 && c2, c3, h3)
  +h2 = K.bool.and_l(c1 && c2, c3, h3)
  +hc2 = K.bool.and_r(c1, c2, h2)
  +hn : {K.Mem(L, n) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, lp.LA(e, nw), List.append(&2, U32, A, Con{n, B}), hla) : {K.Mem(_, n) == True{} : Bool};
      lp.mem_app_mid(A, n, B))
  +nd = lp.p.nd(e, m, fr, nx, pg, nw, hgi)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  +hsin = lp.p.sin1(e, nw, s, M, fr, nx, pg, hsv, hs)
  +hcnt = lp.p.cntb_st(lp.Lx(e, nw), m, n, k, L, lp.rs(e), s, nd, hn, hk, hnb, htd, hkf, hmb, hfk, hs, hsb, hc2)
  +hclo = lp.p.clo1(L, e, m, fr, nx, pg, n, k, L, s, hk, hnb, htd, hkf, hmb, hfk, hsin, hc3)
  +j = R.Mem.cells(sv)
  +c0 = Lg.St.first(lp.st0(e))
  +hst = {(%Equal.sym(Nat, R.Stat.go(j, M, c0), R.Stat.go(j, m, c0), lp.p.statgo(j, m, n, k, c0, hk, hb)) :
    {Nat.is_le(_, R.Stat(lp.st0(e))) == True{} : Bool}; hc5) :
    {Nat.is_le(R.Stat(lp.Sv(e, M, fr, nx, pg)), R.Stat(lp.st0(e))) == True{} : Bool}}
  +hns = {(%Equal.sym(Bool, lp.NS(nw, M), lp.NS(nw, m), lp.p.nseq(nw, m, n, k, hk, hb)) : {_ == True{} : Bool}; h7) :
    {lp.NS(nw, M) == True{} : Bool}}
  +hgi2 = lp.f.gi_store(e, m, fr, nx, pg, nw, n, 0n, U32.sub(Hp.Fd(0n, m, n), lp.tb(k)), hgi, hn, hst, hcnt, hclo, hns)
  +hnd2 : {Hp.V.nodup(List.append(&2, U32, A, Con{n, B})) == True{} : Bool} = (%hla : {Hp.V.nodup(_) == True{} : Bool}; nd)
  +cell = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, n), U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))
  +hA = Hp.agree.put(A, m, n, cell, lp.p.nA(A, n, B, hnd2))
  +hB = Hp.agree.put(B, m, n, cell, lp.p.nB(A, n, B, hnd2))
  +LN = lp.LN(e, nw)
  +hf1s = {(%Equal.sym(Bool, P.cp.same_f1(LN, m, M), P.cp.same_f1(LN, m, m), lp.p.sf1eq(LN, m, m, n, k)) : {_ == True{} : Bool};
    lp.p.sf1r(LN, m)) : P.cp.SameF1(LN, m, M)}
  +hgd2 = lp.p.gd_m1(e, m, fr, nx, pg, nw, n, k, hgi, hgd, hn, hnl)
  kf(M, fr, nx, pg, Nil{}, s, b5, U32.from_nat(k), n, U32.from_nat(cjk), a11, a12, a13, hgi2, hgd2, hA, hB, hf1s,
    lp.p.f0n(m, n, k), lp.p.fk1(m, n, k, hk, s, hfk), lp.p.fko(m, n, k, hk), hO, hW, {==},
    lp.p.bud0(List.length(&2, U32, nw), lp.tc(P), rsv, P.cp.tcells(lp.t(e)), hbud))

def lp.p.fvk_dyn(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat,
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32, +b5: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hsb: {Hp.Fl(m, s, Mc.F.build()) == False{} : Bool},
  +hsL0: {K.Mem(lp.L0(e), s) == True{} : Bool},
  +htgm: {U32.is_lt(Hp.Tg(m, s), 25) == True{} : Bool},
  +hpa: {lp.k.pa(P) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  kf: lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv),
  +hns: {Hp.Fl(lp.m1(m, n, k), s, Mc.F.static()) == False{} : Bool},
  +hO: lp.Out(e, P, Nat.add(g, lp.N0(e)), s, cjk, lp.m1(m, n, k)),
  +hW: {lp.AllW(Hp.V.cells(Nat.add(g, lp.N0(e)), lp.m1(m, n, k), s), e, Nil{}) == True{} : Bool}) ->
  lp.TW(funcs, e, lp.St(e, n, cj, b5, U32.from_nat(k), n, U32.from_nat(cjk), a11, a12, a13, Cr.Cir.Cells.set(lp.m1(m, n, k), s, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(lp.m1(m, n, k), s), U32.add(Hp.Fd(1n, lp.m1(m, n, k), s), 1))), fr, nx, pg)):
  +x = lp.x(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +L = lp.LA(e, nw)
  +L0 = lp.L0(e)
  +rs = lp.rs(e)
  +M = lp.m1(m, n, k)
  +sv1 = lp.Sv(e, M, fr, nx, pg)
  +v = U32.add(Hp.Fd(1n, M, s), 1)
  +M2 = lp.p.M2(m, n, k, s)
  +c1 = Hp.Room(x, sv, L)
  +c2 = lp.CntB(lp.Lx(e, nw), m, L, rs)
  +c3 = Hp.Clo(x, sv, L)
  +c4 = U32.is_le(Lg.St.next(lp.st0(e)), nx)
  +c5 = Nat.is_le(R.Stat(sv), R.Stat(lp.st0(e)))
  +c6 = R.Hw(lp.st0(e), sv, Hp.Cx.fi(x), lp.Bmax(e))
  +c7 = lp.NS(nw, m)
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hgi)
  +h7 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, hgi)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +hw = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, h6)
  +hc5 = K.bool.and_r(c1 && c2 && c3 && c4, c5, h5)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +hnx = K.bool.and_r(c1 && c2 && c3, c4, h4)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  +hc3 = K.bool.and_r(c1 && c2, c3, h3)
  +h2 = K.bool.and_l(c1 && c2, c3, h3)
  +hc2 = K.bool.and_r(c1, c2, h2)
  +hn : {K.Mem(L, n) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, lp.LA(e, nw), List.append(&2, U32, A, Con{n, B}), hla) : {K.Mem(_, n) == True{} : Bool};
      lp.mem_app_mid(A, n, B))
  +nd = lp.p.nd(e, m, fr, nx, pg, nw, hgi)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  +hsLA = lp.p.mem_la(e, nw, s, hsL0)
  +hsLx : {K.Mem(lp.Lx(e, nw), s) == True{} : Bool} =
    (%Equal.sym(Bool, K.Mem(List.append(&2, U32, nw, L0), s), Bool.or(K.Mem(nw, s), K.Mem(L0, s)), HpC.cnt.mem.append(nw, L0, s)) :
      {_ == True{} : Bool}; K.bool.or_r(K.Mem(nw, s), K.Mem(L0, s), hsL0))
  +hstm = Equal.trans(Bool, Hp.Fl(m, s, Mc.F.static()), Hp.Fl(M, s, Mc.F.static()), False{},
    Equal.sym(Bool, Hp.Fl(M, s, Mc.F.static()), Hp.Fl(m, s, Mc.F.static()), lp.p.st1(m, n, k, s, hk, hb)), hns)
  +hct : {Hp.V.counted(m, s) == True{} : Bool} =
    K.bool.and_i(U32.is_lt(Hp.Tg(m, s), 25) && Bool.not(Hp.Fl(m, s, Mc.F.static())), Bool.not(Hp.Fl(m, s, Mc.F.build())),
      K.bool.and_i(U32.is_lt(Hp.Tg(m, s), 25), Bool.not(Hp.Fl(m, s, Mc.F.static())), htgm, K.bool.not_f(Hp.Fl(m, s, Mc.F.static()), hstm)),
      K.bool.not_f(Hp.Fl(m, s, Mc.F.build()), hsb))
  +hcs = lp.p.cntb_at(lp.Lx(e, nw), m, L, rs, s, hc2, hsLx)
  +hroom = lp.gi_room(e, m, fr, nx, pg, nw, hgi)
  +hlt = lp.p.f1lt(x, sv, L, rs, s, hroom, lp.gd_rs(e, m, hgd), lp.p.ef1(m, L, rs, s, hct, hcs))
  +hcnt = lp.p.cntb_dy(lp.Lx(e, nw), m, n, k, L, rs, s, nd, hn, hk, hnb, htd, hkf, hmb, hfk, hct, hsb, hlt, hcs, hc2)
  +hroomM = P.cp.room_store_live(x, sv, L, n, 0n, U32.sub(Hp.Fd(0n, m, n), lp.tb(k)), hroom, hn)
  +hroom2 = P.cp.room_store_live(x, sv1, L, s, 1n, v, hroomM, hsLA)
  +hsin = K.bool.or_l(K.Mem(L, s), Hp.V.img(x, M, s), hsLA)
  +hclo1 = lp.p.clo1(L, e, m, fr, nx, pg, n, k, L, s, hk, hnb, htd, hkf, hmb, hfk, hsin, hc3)
  +hclo = {(%Equal.sym(Bool, Hp.Clo.go(L, x, Lg.St.store(sv1, 1n, s, v), L), Hp.Clo.go(L, x, sv1, L), PR.pr.store1_clo_go(L, x, sv1, L, s, v)) :
      {_ == True{} : Bool}; hclo1) : {Hp.Clo(x, lp.Sv(e, M2, fr, nx, pg), L) == True{} : Bool}}
  +j = R.Mem.cells(sv)
  +c0 = Lg.St.first(lp.st0(e))
  +est = Equal.trans(Nat, R.Stat.go(j, M2, c0), R.Stat.go(j, M, c0), R.Stat.go(j, m, c0),
    PR.pr.store1_stat_go(j, M, s, v, c0), lp.p.statgo(j, m, n, k, c0, hk, hb))
  +hst = {(%Equal.sym(Nat, R.Stat.go(j, M2, c0), R.Stat.go(j, m, c0), est) : {Nat.is_le(_, R.Stat(lp.st0(e))) == True{} : Bool}; hc5) :
    {Nat.is_le(R.Stat(lp.Sv(e, M2, fr, nx, pg)), R.Stat(lp.st0(e))) == True{} : Bool}}
  +ens = Equal.trans(Bool, lp.NS(nw, M2), lp.NS(nw, M), lp.NS(nw, m), lp.p.ns1(nw, M, s, v), lp.p.nseq(nw, m, n, k, hk, hb))
  +hns2 = {(%Equal.sym(Bool, lp.NS(nw, M2), lp.NS(nw, m), ens) : {_ == True{} : Bool}; h7) : {lp.NS(nw, M2) == True{} : Bool}}
  +sv2 = lp.Sv(e, M2, fr, nx, pg)
  +d1 = Hp.Room(x, sv2, L)
  +d2 = lp.CntB(lp.Lx(e, nw), M2, L, rs)
  +d3 = Hp.Clo(x, sv2, L)
  +d5 = Nat.is_le(R.Stat(sv2), R.Stat(lp.st0(e)))
  +d6 = R.Hw(lp.st0(e), sv2, Hp.Cx.fi(x), lp.Bmax(e))
  +hgi2 : {lp.GI(e, M2, fr, nx, pg, nw) == True{} : Bool} = K.bool.and_i(d1 && d2 && d3 && c4 && d5 && d6, lp.NS(nw, M2),
    K.bool.and_i(d1 && d2 && d3 && c4 && d5, d6,
      K.bool.and_i(d1 && d2 && d3 && c4, d5,
        K.bool.and_i(d1 && d2 && d3, c4,
          K.bool.and_i(d1 && d2, d3, K.bool.and_i(d1, d2, hroom2, hcnt), hclo), hnx), hst), hw), hns2)
  +htgM = {(%Equal.sym(U32, Hp.Tg(M, s), Hp.Tg(m, s), lp.p.f0c(m, n, k, s, 63, hb, lp.k23(k, hk, kk => {U32.and(U32.not(lp.tb(kk)), 63) == 63 : U32}, {==}, {==}))) : {U32.is_lt(_, 25) == True{} : Bool}; htgm) :
    {U32.is_lt(Hp.Tg(M, s), 25) == True{} : Bool}}
  +hgd2 = lp.p.gd_s1(e, M, s, v, lp.p.gd_m1(e, m, fr, nx, pg, nw, n, k, hgi, hgd, hn, hnl), htgM)
  +hnd2 : {Hp.V.nodup(List.append(&2, U32, A, Con{n, B})) == True{} : Bool} = (%hla : {Hp.V.nodup(_) == True{} : Bool}; nd)
  +cell = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, n), U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))
  +hA = Hp.agree.trans(A, m, M, M2, Hp.agree.put(A, m, n, cell, lp.p.nA(A, n, B, hnd2)), Hp.agree.store1(A, M, s, v))
  +hB = Hp.agree.trans(B, m, M, M2, Hp.agree.put(B, m, n, cell, lp.p.nB(A, n, B, hnd2)), Hp.agree.store1(B, M, s, v))
  +LN = lp.LN(e, nw)
  +hf1M = {(%Equal.sym(Bool, P.cp.same_f1(LN, m, M), P.cp.same_f1(LN, m, m), lp.p.sf1eq(LN, m, m, n, k)) : {_ == True{} : Bool};
    lp.p.sf1r(LN, m)) : P.cp.SameF1(LN, m, M)}
  +hf1s = P.cp.same_f1_trans(LN, m, M, M2, hf1M,
    P.cp.same_f1_put_not_mem(LN, M, s, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(M, s), v), lp.p.nln(nw, lp.croot(e), L0, s, nd, hsL0)))
  +h0 = Equal.trans(U32, Hp.Fd(0n, M2, n), Hp.Fd(0n, M, n), U32.sub(Hp.Fd(0n, m, n), lp.tb(k)),
    PR.pr.store1_fd_ne(M, s, v, 0n, n, {==}), lp.p.f0n(m, n, k))
  +hk1 = lp.k23(k, hk, kk => {Nat.is_eq(kk, 1n) == False{} : Bool}, {==}, {==})
  +hk2 = Equal.trans(U32, Hp.Fd(k, M2, n), Hp.Fd(k, M, n), s, PR.pr.store1_fd_ne(M, s, v, k, n, hk1), lp.p.fk1(m, n, k, hk, s, hfk))
  +hko1 = lp.k23(k, hk, kk => {Nat.is_eq(lp.ko(kk), 1n) == False{} : Bool}, {==}, {==})
  +hko = Equal.trans(U32, Hp.Fd(lp.ko(k), M2, n), Hp.Fd(lp.ko(k), M, n), Hp.Fd(lp.ko(k), m, n),
    PR.pr.store1_fd_ne(M, s, v, lp.ko(k), n, hko1), lp.p.fko(m, n, k, hk))
  +G = Nat.add(g, lp.N0(e))
  +hout = lp.k.out_fr(e, P, G, s, cjk, M, M2, hpa, Hp.agree.store1(Hp.V.cells(G, M, s), M, s, v), hO)
  +hw2 = {(%Equal.sym(List<&2, U32>, Hp.V.cells(G, M2, s), Hp.V.cells(G, M, s),
      PR.pr.vcells_frame(G, M, M2, s, Hp.agree.store1(Hp.V.cells(G, M, s), M, s, v))) : {lp.AllW(_, e, Nil{}) == True{} : Bool}; hW) :
    {lp.AllW(Hp.V.cells(G, M2, s), e, Nil{}) == True{} : Bool}}
  kf(M2, fr, nx, pg, Nil{}, s, b5, U32.from_nat(k), n, U32.from_nat(cjk), a11, a12, a13, hgi2, hgd2, hA, hB, hf1s, h0, hk2, hko, hout, hw2, {==},
    lp.p.bud0(List.length(&2, U32, nw), lp.tc(P), rsv, P.cp.tcells(lp.t(e)), hbud))

# the rest of c_fvar after its if: the put, then the loop
def lp.p.fvQ(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E) -> Cr.Cir.State -> Type:
  x => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.put(8n, 7n, Mc.M.g(13n)), Cr.Cir.Stmt.nop{}}, x, lp.b(e), y => lp.TW(funcs, e, y), Lg.No)

# the register 12 of c_fvar: the local's number in the chain
def lp.p.fvJ(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +cjk: Nat) -> U32:
  U32.sub(Hp.Fd(2n, lp.m1(m, n, k), s), U32.from_nat(cjk))


# c_fvar's local: the chain's cell of number J, its value o, inc, then the put
def lp.p.fv_loc(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat,
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  kf: lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv),
  +hcs: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool},
  +h1: {U32.is_lt(Hp.Fv(lp.m1(m, n, k), s), Mc.F.fv_max()) && U32.is_le(Hp.Fv(lp.m1(m, n, k), s), U32.from_nat(cjk)) == False{} : Bool},
  +h2: {U32.is_eq(Hp.Tg(lp.m1(m, n, k), s), Mc.T.var()) == True{} : Bool},
  +h3: {U32.is_lt(Hp.Fd(2n, lp.m1(m, n, k), s), U32.from_nat(cjk)) == False{} : Bool},
  +hJ: {U32.is_lt(lp.p.fvJ(m, n, k, s, cjk), lp.cl(e)) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.do([
      Mc.M.set(13n, Mc.M.g(1n)),
      Mc.M.nth_in(12n, 13n),
      Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(13n))),
      Mc.M.inc(13n)]),
    lp.St(e, n, cj, s, U32.from_nat(k), n, U32.from_nat(cjk), a11, lp.p.fvJ(m, n, k, s, cjk), a13, lp.m1(m, n, k), fr, nx, pg),
    lp.b(e), lp.p.fvQ(funcs, e), Lg.No):
  ?TODO


# Fn.copy.part's make, as a step of a sequence
def lp.p.tmake_seq(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr,
  +rest: Cr.Cir.Stmt, +x: Hp.Cx, +st: Cr.Cir.State, +caller_regs: List<&2, U32>, +L: List<&2, U32>, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32,
  +h0: {Cr.Cir.eval.in(True{}, f0, st) == Some{v0} : Maybe<&2, U32>},
  +h1: {Cr.Cir.eval.in(True{}, f1, st) == Some{v1} : Maybe<&2, U32>},
  +h2: {Cr.Cir.eval.in(True{}, f2, st) == Some{v2} : Maybe<&2, U32>},
  +h3: {Cr.Cir.eval.in(True{}, f3, st) == Some{v3} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hroom: {Hp.Room(x, P.cp.with_regs(st, caller_regs), L) == True{} : Bool},
  +hns: {U32.is_ne(U32.and(v0, Mc.F.static()), 0) == False{} : Bool},
  +hb: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), b) == True{} : Bool},
  q: @+st2: Cr.Cir.State -> @+nc: U32 ->
    @+hregs: {Lg.St.regs(st2) == List.set(&2, U32, Lg.St.regs(st), r, nc) : List<&2, U32>} ->
    @+hcells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), nc, Cr.Cir.Cell{v0, v1, v2, v3}) : Cr.Cir.Cells} ->
    @+hroom2: {Hp.Room(x, P.cp.with_regs(st2, caller_regs), Con{nc, L}) == True{} : Bool} ->
    @+hfresh: {K.Mem(L, nc) == False{} : Bool} ->
    @+hown: {Hp.V.own(x, P.cp.with_regs(st2, caller_regs), nc) == True{} : Bool} ->
    @+hagr: {Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hnx: {U32.is_le(Lg.St.next(st), Lg.St.next(st2)) == True{} : Bool} ->
    @+hhw: {R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    @+hstat: {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool} ->
    @+hfix: {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed} ->
    @+hout: {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} ->
    @+houtn: {Lg.St.outn(st2) == Lg.St.outn(st) : U32} ->
    @+hnc: {nc == R.Alloc.cell(st) : U32} ->
    @+hfree2: {Lg.St.free(st2) == R.Alloc.free(st) : U32} ->
    @+hnext2: {Lg.St.next(st2) == Bool.pick(U32, U32.is_zero(Lg.St.free(st)), U32.inc(Lg.St.next(st)), Lg.St.next(st)) : U32} ->
    Lg.Tot.go(funcs, True{}, rest, st2, b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, rest}, st, b, Q, H):
  Lg.tot.seq.go(funcs, True{}, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, rest, st, b, Q, H,
    Lg.tot.of_wp.go(funcs, True{}, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, st, b, _ => y => Lg.Tot.go(funcs, True{}, rest, y, b, Q, H), H,
      P.cp.wp_make_room(funcs, r, f0, f1, f2, f3, x, st, caller_regs, L, b, _ => y => Lg.Tot.go(funcs, True{}, rest, y, b, Q, H), H,
        v0, v1, v2, v3, h0, h1, h2, h3, hr, hroom, hns, hb, q)))

# n's todo bit k is set, and clearing it keeps n's tag bits
def lp.p.hb_hn(+m: Cr.Cir.Cells, +n: U32, +k: Nat,
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}) ->
  {Hp.Tg(lp.m1(m, n, k), n) == Hp.Tg(m, n) : U32}:
  +h = Hp.Fd(0n, m, n)
  +hb = lp.k23(k, hk, kk => {lp.tf(h) == U32.from_nat(kk) : U32} -> {U32.and(h, lp.tb(kk)) == lp.tb(kk) : U32},
    hk2 => lp.b13_set(h, K.bool.case(U32.is_ne(U32.and(h, 8192), 0), {U32.is_ne(U32.and(h, 8192), 0) == True{} : Bool},
      t => t,
      f => K.bool.ff({U32.is_ne(U32.and(h, 8192), 0) == True{} : Bool},
        Equal.cong(U32, Bool, w => U32.is_eq(w, 2), 3, 2, (%f : {Bool.pick(U32, _, 2, 3) == U32.from_nat(2n) : U32}; hk2))))),
    hk3 => lp.b14_set(h, K.bool.case(U32.is_ne(U32.and(h, 8192), 0), {U32.is_ne(U32.and(h, 8192), 0) == False{} : Bool},
      t => K.bool.ff({U32.is_ne(U32.and(h, 8192), 0) == False{} : Bool},
        Equal.cong(U32, Bool, w => U32.is_eq(w, 3), 2, 3, (%t : {Bool.pick(U32, _, 2, 3) == U32.from_nat(3n) : U32}; hk3))),
      f => f), htd))(hkf)
  +hn63 = lp.k23(k, hk, kk => {U32.and(U32.not(lp.tb(kk)), 63) == 63 : U32}, {==}, {==})
  lp.tg_m1(m, n, k, hb, hn63)

# the tag of any cell s is kept when n's todo bit is cleared
def lp.p.tg1s(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32,
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}) ->
  {Hp.Tg(lp.m1(m, n, k), s) == Hp.Tg(m, s) : U32}:
  +c1 = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, n), U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))
  K.bool.case(U32.is_eq(s, n), {Hp.Tg(lp.m1(m, n, k), s) == Hp.Tg(m, s) : U32},
    heq => (%Equal.sym(U32, s, n, P.cp.u32_is_eq_ok(s, n, heq)) : {Hp.Tg(lp.m1(m, n, k), _) == Hp.Tg(m, _) : U32};
      lp.p.hb_hn(m, n, k, htd, hkf, hk)),
    hne => (
      +hsm = P.cp.same_put_ne(m, n, c1, s, hne)
      +h0 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, lp.m1(m, n, k), s), Hp.Fd(0n, m, s)), U32.is_eq(Hp.Fd(2n, lp.m1(m, n, k), s), Hp.Fd(2n, m, s)),
        K.bool.and_l(U32.is_eq(Hp.Fd(0n, lp.m1(m, n, k), s), Hp.Fd(0n, m, s)) && U32.is_eq(Hp.Fd(2n, lp.m1(m, n, k), s), Hp.Fd(2n, m, s)),
          U32.is_eq(Hp.Fd(3n, lp.m1(m, n, k), s), Hp.Fd(3n, m, s)), hsm))
      Equal.cong(U32, U32, w => U32.and(w, 63), Hp.Fd(0n, lp.m1(m, n, k), s), Hp.Fd(0n, m, s),
        P.cp.u32_is_eq_ok(Hp.Fd(0n, lp.m1(m, n, k), s), Hp.Fd(0n, m, s), h0))))

# a source cell keeps its tag from the call
def lp.p.tg0s(+e: lp.E, g: Nat, +P: lp.Pc, +s: U32, +cj: Nat, +m: Cr.Cir.Cells, +hgd: lp.GD(e, m), +hsrc: lp.Src(e, P, g, s, cj),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool}) ->
  {Hp.Tg(m, s) == Hp.Tg(lp.m0(e), s) : U32}:
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +hv = lp.p.s_in(e, g, P, s, cj, hsrc, hin)
  +ha = K.bool.and_l(Hp.Agree(P.cp.in_cells(lp.L0(e), x), m0, m), P.cp.same_f1(lp.ns(e), m0, m),
    K.bool.and_l(Bool.and(Hp.Agree(P.cp.in_cells(lp.L0(e), x), m0, m), P.cp.same_f1(lp.ns(e), m0, m)),
      Bool.and(Hp.H(x, lp.st0(e), lp.L0(e), lp.rs(e), lp.fs(e), lp.chf(e)), Nat.is_le(List.length(&2, Hp.Rt, lp.rs(e)), 64n)), hgd))
  +hor = P.cp.or_elim(K.Mem(lp.L0(e), s), Hp.V.img(x, m0, s), {K.Mem(lp.L0(e), s) || U32.is_le(s, Hp.Cx.im(x)) == True{} : Bool}, hv,
    hm => K.bool.or_l(K.Mem(lp.L0(e), s), U32.is_le(s, Hp.Cx.im(x)), hm),
    hi => K.bool.or_r(K.Mem(lp.L0(e), s), U32.is_le(s, Hp.Cx.im(x)),
      K.bool.and_r(Bool.not(U32.is_zero(s)), U32.is_le(s, Hp.Cx.im(x)),
        K.bool.and_l(Bool.not(U32.is_zero(s)) && U32.is_le(s, Hp.Cx.im(x)), Hp.Fl(m0, s, Mc.F.static()), hi))))
  +hsm = P.cp.same_in_at(lp.L0(e), x, m0, m, ha, s, hor)
  +h0 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m, s), Hp.Fd(0n, m0, s)), U32.is_eq(Hp.Fd(2n, m, s), Hp.Fd(2n, m0, s)),
    K.bool.and_l(U32.is_eq(Hp.Fd(0n, m, s), Hp.Fd(0n, m0, s)) && U32.is_eq(Hp.Fd(2n, m, s), Hp.Fd(2n, m0, s)),
      U32.is_eq(Hp.Fd(3n, m, s), Hp.Fd(3n, m0, s)), hsm))
  Equal.cong(U32, U32, w => U32.and(w, 63), Hp.Fd(0n, m, s), Hp.Fd(0n, m0, s), P.cp.u32_is_eq_ok(Hp.Fd(0n, m, s), Hp.Fd(0n, m0, s), h0))

# the table cell of the source's tag is a cell
def lp.p.tbls(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat,
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  +hcs: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool},
  +h1: {U32.is_lt(Hp.Fv(lp.m1(m, n, k), s), Mc.F.fv_max()) && U32.is_le(Hp.Fv(lp.m1(m, n, k), s), U32.from_nat(cjk)) == False{} : Bool},
  +h2: {U32.is_eq(Hp.Tg(lp.m1(m, n, k), s), Mc.T.var()) == False{} : Bool}) ->
  {Lg.St.is_cell(lp.Sv(e, lp.m1(m, n, k), fr, nx, pg), U32.add(Mc.I.table(), Hp.Tg(lp.m1(m, n, k), s))) == True{} : Bool}:
  match g:
    case 0n:
      lp.src0({Lg.St.is_cell(lp.Sv(e, lp.m1(m, n, k), fr, nx, pg), U32.add(Mc.I.table(), Hp.Tg(lp.m1(m, n, k), s))) == True{} : Bool}, e, P, s, cjk, hsrc)
    case 1n+f:
      +sv = lp.Sv(e, m, fr, nx, pg)
      +hr = lp.gi_room(e, m, fr, nx, pg, nw, hgi)
      +hf = K.bool.and_r(Hp.Part(lp.x(e), sv, lp.LA(e, nw)), Hp.Fix(lp.x(e), sv), hr)
      +eT = Equal.trans(U32, Hp.Tg(lp.m1(m, n, k), s), Hp.Tg(m, s), Hp.Tg(lp.m0(e), s),
        lp.p.tg1s(m, n, k, s, htd, hkf, hk), lp.p.tg0s(e, 1n+f, P, s, cjk, m, hgd, hsrc, hin))
      %Equal.sym(U32, Hp.Tg(lp.m1(m, n, k), s), Hp.Tg(lp.m0(e), s), eT) : {Lg.St.is_cell(lp.Sv(e, lp.m1(m, n, k), fr, nx, pg), U32.add(Mc.I.table(), _)) == True{} : Bool}
      P.cp.imgok_table_cell(lp.x(e), sv, Hp.Tg(lp.m0(e), s), hf, lp.src_tg(e, P, f, s, cjk, hsrc))

# a push's new header is not STATIC
def lp.p.pns(+a: U32, +c: U32) -> {U32.is_ne(U32.and(U32.or(U32.or(U32.and(a, 255), Mc.F.build()), U32.shln(c, U32.to_nat(U32.and(13, 31)))), Mc.F.static()), 0) == False{} : Bool}:
  +sh = U32.to_nat(U32.and(13, 31))
  +lo = U32.or(U32.and(a, 255), Mc.F.build())
  +hi = U32.shln(c, sh)
  %Equal.sym(U32, U32.and(U32.or(lo, hi), Mc.F.static()), U32.or(U32.and(lo, Mc.F.static()), U32.and(hi, Mc.F.static())),
    Hs.mask.and_or(lo, hi, Mc.F.static())) : {U32.is_ne(_, 0) == False{} : Bool}
  %Equal.sym(U32, U32.and(hi, Mc.F.static()), 0, Equal.trans(U32, U32.and(hi, Mc.F.static()), U32.shln(U32.and(c, U32.shrn(Mc.F.static(), sh)), sh), 0,
      Hs.mask.and_shl(c, sh, Mc.F.static()),
      Equal.cong(U32, U32, z => U32.shln(z, sh), U32.and(c, U32.shrn(Mc.F.static(), sh)), 0, Hs.mask.and_zero(c)))) :
    {U32.is_ne(U32.or(U32.and(lo, Mc.F.static()), _), 0) == False{} : Bool}
  %Equal.sym(U32, U32.and(lo, Mc.F.static()), U32.or(U32.and(U32.and(a, 255), Mc.F.static()), U32.and(Mc.F.build(), Mc.F.static())),
    Hs.mask.and_or(U32.and(a, 255), Mc.F.build(), Mc.F.static())) : {U32.is_ne(U32.or(_, 0), 0) == False{} : Bool}
  %Equal.sym(U32, U32.and(U32.and(a, 255), Mc.F.static()), 0,
    Equal.trans(U32, U32.and(U32.and(a, 255), Mc.F.static()), U32.and(a, U32.and(255, Mc.F.static())), 0,
      Hs.mask.and_and(a, 255, Mc.F.static()), Hs.mask.and_zero(a))) :
    {U32.is_ne(U32.or(U32.or(_, U32.and(Mc.F.build(), Mc.F.static())), 0), 0) == False{} : Bool}
  {==}

# the loop's room after the todo bit is cleared
def lp.p.room1(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat,
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool}) ->
  {Hp.Room(lp.x(e), lp.Sv(e, lp.m1(m, n, k), fr, nx, pg), lp.LA(e, nw)) == True{} : Bool}:
  +hn : {K.Mem(lp.LA(e, nw), n) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, lp.LA(e, nw), List.append(&2, U32, A, Con{n, B}), hla) : {K.Mem(_, n) == True{} : Bool};
      lp.mem_app_mid(A, n, B))
  P.cp.room_store_live(lp.x(e), lp.Sv(e, m, fr, nx, pg), lp.LA(e, nw), n, 0n, U32.sub(Hp.Fd(0n, m, n), lp.tb(k)),
    lp.gi_room(e, m, fr, nx, pg, nw, hgi), hn)

def lp.p.fromT(b: Bool, h: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, h)

def lp.p.tc1(P: lp.Pc) -> N.Le(1n, lp.tc(P)):
  match P:
    case lp.Pc.t{u}:
      lp.k.tc1L(u)
    case lp.Pc.a{_, a, b}:
      N.le_zero(Nat.add(P.cp.tcells(a), P.cp.tcells(b)))

def lp.p.add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      (%N.add_zero(b) : {_ == Nat.add(b, 0n) : Nat}; {==})
    case 1n+p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, v => 1n+v, Nat.add(p, b), Nat.add(b, p), lp.p.add_comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), N.add_succ_r(b, p)))

def lp.p.len_app(xs: List<&2, U32>, +ys: List<&2, U32>) ->
  {List.length(&2, U32, List.append(&2, U32, xs, ys)) == Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, U32, List.append(&2, U32, t, ys)),
        Nat.add(List.length(&2, U32, t), List.length(&2, U32, ys)), lp.p.len_app(t, ys))

# a node's copy fits the budget
def lp.p.bud1(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat,
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool}) ->
  {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(lp.x(e)), 1n+List.length(&2, U32, lp.LA(e, nw))), lp.b(e)) == True{} : Bool}:
  +ln = List.length(&2, U32, nw)
  +l0 = List.length(&2, U32, lp.L0(e))
  +cc = R.Copy.cells(lp.t(e))
  +tcP = lp.tc(P)
  +tt = P.cp.tcells(lp.t(e))
  +fi = U32.to_nat(Hp.Cx.fi(lp.x(e)))
  +h1 = N.le_trans(1n, tcP, Nat.add(tcP, rsv), lp.p.tc1(P), N.le_add_r(tcP, rsv))
  +h2 = N.add_mono(ln, ln, 1n, Nat.add(tcP, rsv), N.le_refl(ln), h1)
  +h3 = N.le_trans(1n+ln, Nat.add(ln, 1n), Nat.add(ln, Nat.add(tcP, rsv)), N.le_succ_add(ln), h2)
  +h4 = N.le_trans(1n+ln, Nat.add(ln, Nat.add(tcP, rsv)), tt, h3, N.toLe(Nat.add(ln, Nat.add(tcP, rsv)), tt, hbud))
  +h5 = N.le_trans(1n+ln, tt, cc, h4, P.cp.tcells_le_copy(lp.t(e)))
  +hB = N.add_mono(l0, l0, 1n+(1n+ln), Nat.add(1n, cc), N.le_refl(l0), h5)
  +eL = Equal.trans(Nat, Nat.add(l0, 1n+(1n+ln)), 1n+Nat.add(l0, 1n+ln), 1n+List.length(&2, U32, lp.LA(e, nw)),
    N.add_succ_r(l0, 1n+ln),
    Equal.cong(Nat, Nat, v => 1n+v, Nat.add(l0, 1n+ln), List.length(&2, U32, lp.LA(e, nw)),
      Equal.trans(Nat, Nat.add(l0, 1n+ln), 1n+Nat.add(l0, ln), List.length(&2, U32, lp.LA(e, nw)),
        N.add_succ_r(l0, ln),
        Equal.trans(Nat, 1n+Nat.add(l0, ln), 1n+Nat.add(ln, l0), List.length(&2, U32, lp.LA(e, nw)),
          Equal.cong(Nat, Nat, v => 1n+v, Nat.add(l0, ln), Nat.add(ln, l0), lp.p.add_comm(l0, ln)),
          Equal.sym(Nat, List.length(&2, U32, lp.LA(e, nw)), 1n+Nat.add(ln, l0),
            Equal.trans(Nat, List.length(&2, U32, lp.LA(e, nw)), Nat.add(ln, 1n+l0), 1n+Nat.add(ln, l0),
              lp.p.len_app(nw, Con{lp.croot(e), lp.L0(e)}), N.add_succ_r(ln, l0)))))))
  +hC = N.le_rw_l(Nat.add(l0, 1n+(1n+ln)), 1n+List.length(&2, U32, lp.LA(e, nw)), Nat.add(l0, Nat.add(1n, cc)), eL, hB)
  lp.p.fromT(Nat.is_le(Nat.mul(16n, Nat.add(fi, 1n+List.length(&2, U32, lp.LA(e, nw)))), Nat.mul(16n, Nat.add(fi, Nat.add(l0, Nat.add(1n, cc))))),
    N.mul_mono_r(16n, Nat.add(fi, 1n+List.length(&2, U32, lp.LA(e, nw))), Nat.add(fi, Nat.add(l0, Nat.add(1n, cc))),
      N.add_mono(fi, fi, 1n+List.length(&2, U32, lp.LA(e, nw)), Nat.add(l0, Nat.add(1n, cc)), N.le_refl(fi), hC)))

def lp.p.fxl(f: Lg.St.Fixed) -> U32:
  match f:
    case Lg.St.Fixed{l, _, _, _}:
      l

def lp.p.fxi(f: Lg.St.Fixed) -> List<&2, Word(8n)>:
  match f:
    case Lg.St.Fixed{_, i, _, _}:
      i

def lp.p.fxf(f: Lg.St.Fixed) -> U32:
  match f:
    case Lg.St.Fixed{_, _, a, _}:
      a

def lp.p.fxm(f: Lg.St.Fixed) -> U32:
  match f:
    case Lg.St.Fixed{_, _, _, a}:
      a

# a state with the loop's fixed parts is the loop's state of its regs, cells, free, next and pages
def lp.p.eta(+e: lp.E, st2: Cr.Cir.State, +rg: List<&2, U32>, +M: Cr.Cir.Cells,
  +hr: {Lg.St.regs(st2) == rg : List<&2, U32>},
  +hc: {Lg.St.cells(st2) == M : Cr.Cir.Cells},
  +hfix: {Lg.St.fixed(st2) == Lg.St.Fixed{Lg.St.limit(lp.st0(e)), Lg.St.input(lp.st0(e)), Lg.St.first(lp.st0(e)), Lg.St.image(lp.st0(e))} : Lg.St.Fixed},
  +hout: {Lg.St.out(st2) == Lg.St.out(lp.st0(e)) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(st2) == Lg.St.outn(lp.st0(e)) : U32}) ->
  {st2 == lp.S(e, rg, M, Lg.St.free(st2), Lg.St.next(st2), Lg.St.pages(st2)) : Cr.Cir.State}:
  match st2:
    case Cr.Cir.State{+r, +c, +fr, +nx, +fi, +im, +pg, +li, +inp, +o, +on}:
      +s0 = lp.st0(e)
      +F1 = {Lg.St.Fixed{li, inp, fi, im} : Lg.St.Fixed}
      +F0 = {Lg.St.Fixed{Lg.St.limit(s0), Lg.St.input(s0), Lg.St.first(s0), Lg.St.image(s0)} : Lg.St.Fixed}
      +eli = Equal.cong(Lg.St.Fixed, U32, lp.p.fxl, F1, F0, hfix)
      +ein = Equal.cong(Lg.St.Fixed, List<&2, Word(8n)>, lp.p.fxi, F1, F0, hfix)
      +efi = Equal.cong(Lg.St.Fixed, U32, lp.p.fxf, F1, F0, hfix)
      +eim = Equal.cong(Lg.St.Fixed, U32, lp.p.fxm, F1, F0, hfix)
      %hr : {Cr.Cir.State{r, c, fr, nx, fi, im, pg, li, inp, o, on} == Cr.Cir.State{_, M, fr, nx, Lg.St.first(s0), Lg.St.image(s0), pg, Lg.St.limit(s0), Lg.St.input(s0), Lg.St.out(s0), Lg.St.outn(s0)} : Cr.Cir.State}
      %hc : {Cr.Cir.State{r, c, fr, nx, fi, im, pg, li, inp, o, on} == Cr.Cir.State{r, _, fr, nx, Lg.St.first(s0), Lg.St.image(s0), pg, Lg.St.limit(s0), Lg.St.input(s0), Lg.St.out(s0), Lg.St.outn(s0)} : Cr.Cir.State}
      %efi : {Cr.Cir.State{r, c, fr, nx, fi, im, pg, li, inp, o, on} == Cr.Cir.State{r, c, fr, nx, _, Lg.St.image(s0), pg, Lg.St.limit(s0), Lg.St.input(s0), Lg.St.out(s0), Lg.St.outn(s0)} : Cr.Cir.State}
      %eim : {Cr.Cir.State{r, c, fr, nx, fi, im, pg, li, inp, o, on} == Cr.Cir.State{r, c, fr, nx, fi, _, pg, Lg.St.limit(s0), Lg.St.input(s0), Lg.St.out(s0), Lg.St.outn(s0)} : Cr.Cir.State}
      %eli : {Cr.Cir.State{r, c, fr, nx, fi, im, pg, li, inp, o, on} == Cr.Cir.State{r, c, fr, nx, fi, im, pg, _, Lg.St.input(s0), Lg.St.out(s0), Lg.St.outn(s0)} : Cr.Cir.State}
      %ein : {Cr.Cir.State{r, c, fr, nx, fi, im, pg, li, inp, o, on} == Cr.Cir.State{r, c, fr, nx, fi, im, pg, li, _, Lg.St.out(s0), Lg.St.outn(s0)} : Cr.Cir.State}
      %hout : {Cr.Cir.State{r, c, fr, nx, fi, im, pg, li, inp, o, on} == Cr.Cir.State{r, c, fr, nx, fi, im, pg, li, inp, _, Lg.St.outn(s0)} : Cr.Cir.State}
      %houtn : {Cr.Cir.State{r, c, fr, nx, fi, im, pg, li, inp, o, on} == Cr.Cir.State{r, c, fr, nx, fi, im, pg, li, inp, o, _} : Cr.Cir.State}
      {==}

# the source s is not the new cell n
def lp.p.sne(+e: lp.E, g: Nat, +P: lp.Pc, +s: U32, +cj: Nat, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32,
  +nw: List<&2, U32>, +n: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hn: {K.Mem(lp.LA(e, nw), n) == True{} : Bool},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hsrc: lp.Src(e, P, g, s, cj),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool}) ->
  {U32.is_eq(n, s) == False{} : Bool}:
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +L0 = lp.L0(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +L = lp.LA(e, nw)
  +hl0 = lp.p.nl0(nw, lp.croot(e), L0, n, lp.p.nd(e, m, fr, nx, pg, nw, hgi), hnl)
  +hr = lp.gi_room(e, m, fr, nx, pg, nw, hgi)
  +hf = K.bool.and_r(Hp.Part(x, sv, L), Hp.Fix(x, sv), hr)
  +ho = P.cp.room_mem_own(x, sv, L, n, hr, hn)
  +L3 = Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), P.cp.fix_im_lt_fi(x, sv, hf))
  +L4 = Z.le.of(Hp.Cx.fi(x), n, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), n), U32.is_lt(n, Lg.St.next(sv)), ho))
  P.cp.or_elim(K.Mem(L0, s), Hp.V.img(x, m0, s), {U32.is_eq(n, s) == False{} : Bool}, lp.p.s_in(e, g, P, s, cj, hsrc, hin),
    hm => K.bool.case(U32.is_eq(n, s), {U32.is_eq(n, s) == False{} : Bool},
      heq => K.bool.tf({U32.is_eq(n, s) == False{} : Bool}, Equal.trans(Bool, True{}, K.Mem(L0, s), False{}, Equal.sym(Bool, K.Mem(L0, s), True{}, hm),
        (%P.cp.u32_is_eq_ok(n, s, heq) : {K.Mem(L0, _) == False{} : Bool}; hl0))),
      hf2 => hf2),
    hi => (
      +hle : N.Le(1n+U32.to_nat(s), 1n+U32.to_nat(Hp.Cx.im(x))) = Z.le.of(s, Hp.Cx.im(x),
        K.bool.and_r(Bool.not(U32.is_zero(s)), U32.is_le(s, Hp.Cx.im(x)),
          K.bool.and_l(Bool.not(U32.is_zero(s)) && U32.is_le(s, Hp.Cx.im(x)), Hp.Fl(m0, s, Mc.F.static()), hi)))
      P.cp.cmp_ne_of_gt(U32.cmp(n, s), P.cp.u32_gt_of_nat(n, s,
        N.le_trans(1n+U32.to_nat(s), 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(n), hle,
          N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(n), L3, L4))))))

# the read of a source checks its fv
def lp.p.fvok(+e: lp.E, P: lp.Pc, g: Nat, +s: U32, +cj: Nat, +hsrc: lp.Src(e, P, g, s, cj)) ->
  {Hp.V.fv.ok(lp.m0(e), s) == True{} : Bool}:
  match P:
    case lp.Pc.t{+u}:
      HpV.view.chk.fv(lp.x(e), lp.m0(e), s, lp.D(e, cj), u, Hp.view.chk(g, lp.x(e), lp.m0(e), s, lp.D(e, cj), u, hsrc))
    case lp.Pc.a{+tg, +a, +b}:
      match g:
        case 0n:
          K.bool.tf({Hp.V.fv.ok(lp.m0(e), s) == True{} : Bool}, hsrc)
        case 1n+f:
          +m0 = lp.m0(e)
          +h1 = Equal.cong(lp.T3, Bool, lp.t3a,
            lp.T3{Bool.and(Hp.V.aux.chk(m0, s, tg), lp.axt(tg)), Hp.V.tm(f, lp.x(e), m0, Hp.Fd(2n, m0, s), lp.D(e, lp.dk(lp.bk(U32.to_nat(tg), 2n), cj))),
              Hp.V.tm(f, lp.x(e), m0, Hp.Fd(3n, m0, s), lp.D(e, cj))}, lp.T3{True{}, Some{a}, Some{b}}, hsrc)
          +hc = K.bool.and_l(Hp.V.aux.chk(m0, s, tg), lp.axt(tg), h1)
          +A = Bool.not(U32.is_zero(s))
          +B = U32.is_eq(Hp.Tg(m0, s), tg)
          +C = Bool.not(Hp.Fl(m0, s, Mc.F.build()))
          +D = Hp.V.fv.ok(m0, s)
          +E = Hp.V.st.ok(m0, s)
          K.bool.and_r(A && B && C, D, K.bool.and_l(A && B && C && D, E, hc))

# with no parts, a cell's fv by its parts is 0
def lp.p.kids0(+m: Cr.Cir.Cells, +c: U32, +hz: {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}) -> {Hp.V.fv.kids(m, c) == 0 : U32}:
  %Equal.sym(U32, Hs.Tbl.mask(Hp.Tg(m, c)), 0, hz) :
    {U32.max(Bool.pick(U32, U32.is_zero(U32.and(_, 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
      Bool.pick(U32, U32.is_zero(U32.and(_, 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == 0 : U32}
  {==}

# a pushed source has parts: with none its fv is 0, so the loop would have shared it
def lp.p.hmk(+e: lp.E, +g: Nat, +P: lp.Pc, +s: U32, +cj: Nat, +M: Cr.Cir.Cells,
  +hsM: {Hp.Fd(0n, M, s) == Hp.Fd(0n, lp.m0(e), s) : U32},
  +hsrc: lp.Src(e, P, g, s, cj),
  +h1: {U32.is_lt(Hp.Fv(M, s), Mc.F.fv_max()) && U32.is_le(Hp.Fv(M, s), U32.from_nat(cj)) == False{} : Bool},
  +h2: {U32.is_eq(Hp.Tg(M, s), Mc.T.var()) == False{} : Bool}) ->
  {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool}:
  +m0 = lp.m0(e)
  +et = Equal.cong(U32, U32, w => U32.and(w, 63), Hp.Fd(0n, M, s), Hp.Fd(0n, m0, s), hsM)
  +htz : {U32.is_zero(Hp.Tg(m0, s)) == False{} : Bool} = (%et : {U32.is_eq(_, 0) == False{} : Bool}; h2)
  +Av = U32.is_zero(Hp.Fv(m0, s)) || U32.is_eq(Hp.Fv(m0, s), Hp.V.fv.var(Hp.Fd(2n, m0, s)))
  +hk : {U32.is_eq(Hp.Fv(m0, s), Hp.V.fv.kids(m0, s)) == True{} : Bool} =
    (%htz : {Bool.pick(Bool, _, Av, U32.is_eq(Hp.Fv(m0, s), Hp.V.fv.kids(m0, s))) == True{} : Bool}; lp.p.fvok(e, P, g, s, cj, hsrc))
  K.bool.case(U32.is_zero(Hs.Tbl.mask(Hp.Tg(m0, s))), {U32.is_zero(Hs.Tbl.mask(Hp.Tg(m0, s))) == False{} : Bool},
    hz => (
      +efv0 = Equal.trans(U32, Hp.Fv(m0, s), Hp.V.fv.kids(m0, s), 0, P.cp.u32_is_eq_ok(Hp.Fv(m0, s), Hp.V.fv.kids(m0, s), hk),
        lp.p.kids0(m0, s, P.cp.u32_is_eq_ok(Hs.Tbl.mask(Hp.Tg(m0, s)), 0, hz)))
      +efv = Equal.trans(U32, Hp.Fv(M, s), Hp.Fv(m0, s), 0, Equal.cong(U32, U32, w => U32.shrn(w, 13n), Hp.Fd(0n, M, s), Hp.Fd(0n, m0, s), hsM), efv0)
      +Y = U32.is_lt(Hp.Fv(M, s), Mc.F.fv_max()) && U32.is_le(Hp.Fv(M, s), U32.from_nat(cj))
      +hX : {Y == True{} : Bool} = (%Equal.sym(U32, Hp.Fv(M, s), 0, efv) : {U32.is_lt(_, Mc.F.fv_max()) && U32.is_le(_, U32.from_nat(cj)) == True{} : Bool};
        K.bool.and_i(U32.is_lt(0, Mc.F.fv_max()), U32.is_le(0, U32.from_nat(cj)), {==},
          HpV.view.u32.of_nat_le(0, U32.from_nat(cj), N.le_zero(U32.to_nat(U32.from_nat(cj))))))
      K.bool.tf({U32.is_zero(Hs.Tbl.mask(Hp.Tg(m0, s))) == False{} : Bool}, Equal.trans(Bool, True{}, Y, False{}, Equal.sym(Bool, Y, True{}, hX), h1))),
    hf => hf)

# on a heap with the image, BL reads the table: it is BLh of the header
def lp.p.blh(+x: Hp.Cx, +m: Cr.Cir.Cells, +n: U32,
  +hio: {Hp.ImgOK(x, m) == True{} : Bool},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool}) ->
  {lp.BL(m, n) == lp.BLh(Hp.Fd(0n, m, n)) : U32}:
  +tgn = Hp.Tg(m, n)
  +h = Hp.Fd(0n, m, n)
  +tbl = I.img.table(x, m, tgn, hio, htg)
  +c = U32.add(Mc.I.table(), tgn)
  +F2 = Hp.Fd(2n, m, c)
  +A1 = U32.is_eq(Hp.Fd(1n, m, c), Hs.Tbl.mask(tgn))
  +A2 = Nat.is_eq(U32.to_nat(U32.and(F2, 3)), Hs.Tbl.bind(tgn, 2n))
  +A3 = Nat.is_eq(U32.to_nat(U32.and(U32.shrn(F2, 2n), 3)), Hs.Tbl.bind(tgn, 3n))
  +A4 = Hp.V.beq(U32.is_ne(Hp.Fd(3n, m, c), 0), Hs.Tbl.former(tgn))
  +h123 = K.bool.and_l(A1 && A2 && A3, A4, tbl)
  +h12 = K.bool.and_l(A1 && A2, A3, h123)
  +e3 = K.nat.is_eq_ok(U32.to_nat(U32.and(U32.shrn(F2, 2n), 3)), Hs.Tbl.bind(tgn, 3n), K.bool.and_r(A1 && A2, A3, h123))
  +e2 = K.nat.is_eq_ok(U32.to_nat(U32.and(F2, 3)), Hs.Tbl.bind(tgn, 2n), K.bool.and_r(A1, A2, h12))
  +e1 = P.cp.u32_is_eq_ok(Hp.Fd(1n, m, c), Hs.Tbl.mask(tgn), K.bool.and_l(A1, A2, h12))
  +y = U32.shrn(U32.and(h, 24576), 13n)
  +eTL : {lp.TL(m, n) == lp.TLh(h) : U32} =
    Equal.cong(U32, U32, w => Bool.pick(U32, U32.is_eq(U32.and(U32.sub(w, y), 2), 2), 3, 2), Hp.Fd(1n, m, c), Hs.Tbl.mask(tgn), e1)
  +q = U32.is_eq(U32.and(U32.sub(Hs.Tbl.mask(tgn), y), 2), 2)
  +BU3 = lp.BU(m, n, 3)
  +BU2 = lp.BU(m, n, 2)
  Equal.trans(U32, lp.BL(m, n), lp.BU(m, n, lp.TLh(h)), lp.BLh(h),
    Equal.cong(U32, U32, w => lp.BU(m, n, w), lp.TL(m, n), lp.TLh(h), eTL),
    K.bool.case(q, {lp.BU(m, n, lp.TLh(h)) == lp.BLh(h) : U32},
      ht => (%Equal.sym(Bool, q, True{}, ht) :
          {lp.BU(m, n, Bool.pick(U32, _, 3, 2)) == U32.from_nat(Hs.Tbl.bind(tgn, U32.to_nat(Bool.pick(U32, _, 3, 2)))) : U32};
        Equal.trans(U32, BU3, U32.from_nat(U32.to_nat(BU3)), U32.from_nat(Hs.Tbl.bind(tgn, 3n)),
          Equal.sym(U32, U32.from_nat(U32.to_nat(BU3)), BU3, Z.from.to(BU3)),
          Equal.cong(Nat, U32, w => U32.from_nat(w), U32.to_nat(BU3), Hs.Tbl.bind(tgn, 3n), e3))),
      hf => (%Equal.sym(Bool, q, False{}, hf) :
          {lp.BU(m, n, Bool.pick(U32, _, 3, 2)) == U32.from_nat(Hs.Tbl.bind(tgn, U32.to_nat(Bool.pick(U32, _, 3, 2)))) : U32};
        Equal.trans(U32, BU2, U32.from_nat(U32.to_nat(BU2)), U32.from_nat(Hs.Tbl.bind(tgn, 2n)),
          Equal.sym(U32, U32.from_nat(U32.to_nat(BU2)), BU2, Z.from.to(BU2)),
          Equal.cong(Nat, U32, w => U32.from_nat(w), U32.to_nat(BU2), Hs.Tbl.bind(tgn, 2n), e2)))))

# the parent's depth law for a parent n of header H
def lp.p.pbp(+e: lp.E, +n: U32, +cjk: Nat, +cj: Nat, +nw: List<&2, U32>, +M3: Cr.Cir.Cells, +H: U32,
  +hn: {K.Mem(lp.LA(e, nw), n) == True{} : Bool},
  +hh: {Hp.Fd(0n, M3, n) == H : U32},
  +htg: {U32.is_lt(U32.and(H, 63), 25) == True{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(H)) == U32.from_nat(cj) : U32}) -> lp.PB(e, n, cjk, cj, nw, M3):
  m2 => ha => hio => (
    +ef0 = Equal.trans(U32, Hp.Fd(0n, m2, n), Hp.Fd(0n, M3, n), H,
      HpV.agree.same.f0(M3, m2, n, P.cp.agree_mem(lp.LA(e, nw), M3, m2, n, ha, hn)), hh)
    +htg2 : {U32.is_lt(Hp.Tg(m2, n), 25) == True{} : Bool} =
      (%Equal.sym(U32, Hp.Fd(0n, m2, n), H, ef0) : {U32.is_lt(U32.and(_, 63), 25) == True{} : Bool}; htg)
    (Equal.trans(U32, U32.sub(U32.from_nat(cjk), lp.BL(m2, n)), U32.sub(U32.from_nat(cjk), lp.BLh(Hp.Fd(0n, m2, n))), U32.from_nat(cj),
        Equal.cong(U32, U32, w => U32.sub(U32.from_nat(cjk), w), lp.BL(m2, n), lp.BLh(Hp.Fd(0n, m2, n)), lp.p.blh(lp.x(e), m2, n, hio, htg2)),
        (%Equal.sym(U32, Hp.Fd(0n, m2, n), H, ef0) : {U32.sub(U32.from_nat(cjk), lp.BLh(_)) == U32.from_nat(cj) : U32}; hbl)),
      htg2))

# --- k_push: generic facts ---

# next's bound composes
def lp.p.hwt(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +s3: Cr.Cir.State, +fi: U32, +n1: Nat, +n2: Nat, +n: Nat,
  +h1: {R.Hw(s1, s2, fi, n1) == True{} : Bool}, +h2: {R.Hw(s2, s3, fi, n2) == True{} : Bool},
  hn1: N.Le(n1, n), hn2: N.Le(n2, n)) -> {R.Hw(s1, s3, fi, n) == True{} : Bool}:
  +f = U32.to_nat(fi)
  +x1 = U32.to_nat(Lg.St.next(s1))
  +x2 = U32.to_nat(Lg.St.next(s2))
  +x3 = U32.to_nat(Lg.St.next(s3))
  +mx = Nat.max(x1, Nat.add(f, n))
  +hfn : N.Le(Nat.add(f, n), mx) = N.toLe(Nat.add(f, n), mx, P.cp.nat_max_le_r(x1, Nat.add(f, n)))
  +hfn1 = HpV.view.nat.le_from_T(Nat.add(f, n1), mx, N.le_trans(Nat.add(f, n1), Nat.add(f, n), mx, N.add_mono(f, f, n1, n, N.le_refl(f), hn1), hfn))
  +hfn2 = HpV.view.nat.le_from_T(Nat.add(f, n2), mx, N.le_trans(Nat.add(f, n2), Nat.add(f, n), mx, N.add_mono(f, f, n2, n, N.le_refl(f), hn2), hfn))
  +hx2 = N.le_trans(x2, Nat.max(x1, Nat.add(f, n1)), mx, N.toLe(x2, Nat.max(x1, Nat.add(f, n1)), h1),
    N.toLe(Nat.max(x1, Nat.add(f, n1)), mx, P.cp.nat_max_lub(x1, Nat.add(f, n1), mx, P.cp.nat_max_le_l(x1, Nat.add(f, n)), hfn1)))
  HpV.view.nat.le_from_T(x3, mx, N.le_trans(x3, Nat.max(x2, Nat.add(f, n2)), mx, N.toLe(x3, Nat.max(x2, Nat.add(f, n2)), h2),
    N.toLe(Nat.max(x2, Nat.add(f, n2)), mx, P.cp.nat_max_lub(x2, Nat.add(f, n2), mx, HpV.view.nat.le_from_T(x2, mx, hx2), hfn2))))

def lp.p.orsw(+a: Bool, +b: Bool, +r: Bool) -> {a || (b || r) == b || (a || r) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def lp.p.mem_sw(Ns: List<&2, U32>, +c: U32, +L: List<&2, U32>, +z: U32) ->
  {K.Mem(List.append(&2, U32, Ns, Con{c, L}), z) == K.Mem(Con{c, List.append(&2, U32, Ns, L)}, z) : Bool}:
  match Ns:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      Equal.trans(Bool, U32.is_eq(h, z) || K.Mem(List.append(&2, U32, rest, Con{c, L}), z),
        U32.is_eq(h, z) || (U32.is_eq(c, z) || K.Mem(List.append(&2, U32, rest, L), z)),
        U32.is_eq(c, z) || (U32.is_eq(h, z) || K.Mem(List.append(&2, U32, rest, L), z)),
        Equal.cong(Bool, Bool, w => U32.is_eq(h, z) || w, K.Mem(List.append(&2, U32, rest, Con{c, L}), z),
          U32.is_eq(c, z) || K.Mem(List.append(&2, U32, rest, L), z), lp.p.mem_sw(rest, c, L, z)),
        lp.p.orsw(U32.is_eq(h, z), U32.is_eq(c, z), K.Mem(List.append(&2, U32, rest, L), z)))

def lp.p.lx_sw(+e: lp.E, +Ns: List<&2, U32>, +c: U32, +z: U32) ->
  {K.Mem(lp.Lx(e, List.append(&2, U32, Ns, Con{c, Nil{}})), z) == K.Mem(lp.Lx(e, Con{c, Ns}), z) : Bool}:
  Equal.trans(Bool, K.Mem(List.append(&2, U32, List.append(&2, U32, Ns, Con{c, Nil{}}), lp.L0(e)), z),
    K.Mem(List.append(&2, U32, Ns, Con{c, lp.L0(e)}), z), K.Mem(Con{c, List.append(&2, U32, Ns, lp.L0(e))}, z),
    Equal.cong(List<&2, U32>, Bool, l => K.Mem(l, z), List.append(&2, U32, List.append(&2, U32, Ns, Con{c, Nil{}}), lp.L0(e)),
      List.append(&2, U32, Ns, Con{c, lp.L0(e)}), lp.app_assoc(Ns, Con{c, Nil{}}, lp.L0(e))),
    lp.p.mem_sw(Ns, c, lp.L0(e), z))

# a read set inside the copy's cells with c first is inside them with c last
def lp.p.aw_sw(cs: List<&2, U32>, +e: lp.E, +Ns: List<&2, U32>, +c: U32,
  +h: {lp.AllW(cs, e, Con{c, Ns}) == True{} : Bool}) -> {lp.AllW(cs, e, List.append(&2, U32, Ns, Con{c, Nil{}})) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      +N1 = {Con{c, Ns} : List<&2, U32>}
      +N2 = List.append(&2, U32, Ns, Con{c, Nil{}})
      +h1 = K.bool.and_l(lp.InW(e, N1, z), lp.AllW(rest, e, N1), h)
      +h2 = K.bool.and_r(lp.InW(e, N1, z), lp.AllW(rest, e, N1), h)
      +i1 : {lp.InW(e, N2, z) == True{} : Bool} =
        (%Equal.sym(Bool, K.Mem(lp.Lx(e, N2), z), K.Mem(lp.Lx(e, N1), z), lp.p.lx_sw(e, Ns, c, z)) :
          {_ || Hp.V.img(lp.x(e), lp.m0(e), z) == True{} : Bool}; h1)
      K.bool.and_i(lp.InW(e, N2, z), lp.AllW(rest, e, N2), i1, lp.p.aw_sw(rest, e, Ns, c, h2))

def lp.p.sub_sw(Ns: List<&2, U32>, +c: U32, +L: List<&2, U32>, +hc: {K.Mem(L, c) == True{} : Bool},
  +hs: {HpC.cnt.sub(Ns, L) == True{} : Bool}) -> {HpC.cnt.sub(List.append(&2, U32, Ns, Con{c, Nil{}}), L) == True{} : Bool}:
  match Ns:
    case Nil{}:
      K.bool.and_i(K.Mem(L, c), HpC.cnt.sub(Nil{}, L), hc, {==})
    case Con{+h, +rest}:
      K.bool.and_i(K.Mem(L, h), HpC.cnt.sub(List.append(&2, U32, rest, Con{c, Nil{}}), L),
        K.bool.and_l(K.Mem(L, h), HpC.cnt.sub(rest, L), hs),
        lp.p.sub_sw(rest, c, L, hc, K.bool.and_r(K.Mem(L, h), HpC.cnt.sub(rest, L), hs)))

# a cell outside the view is not one of ps
def lp.p.ne_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +p: U32, +z: U32,
  +hp: {Hp.V.in(x, st, L, p) == True{} : Bool}, +hz: {Hp.V.in(x, st, L, z) == False{} : Bool}) -> {U32.is_eq(p, z) == False{} : Bool}:
  K.bool.case(U32.is_eq(p, z), {U32.is_eq(p, z) == False{} : Bool},
    heq => K.bool.tf({U32.is_eq(p, z) == False{} : Bool}, Equal.trans(Bool, True{}, Hp.V.in(x, st, L, z), False{},
      Equal.sym(Bool, Hp.V.in(x, st, L, z), True{}, (%P.cp.u32_is_eq_ok(p, z, heq) : {Hp.V.in(x, st, L, _) == True{} : Bool}; hp)), hz)),
    hf => hf)

def lp.p.occ0(ps: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +z: U32,
  +hin: {Hp.V.all.in(ps, x, st, L) == True{} : Bool}, +hz: {Hp.V.in(x, st, L, z) == False{} : Bool}) -> {Hp.V.occ(ps, z) == 0n : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +hp = K.bool.and_l(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hin)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hin)
      %Equal.sym(Bool, U32.is_eq(p, z), False{}, lp.p.ne_in(x, st, L, p, z, hp, hz)) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.occ(rest, z)) == 0n : Nat}
      lp.p.occ0(rest, x, st, L, z, hr, hz)

def lp.p.refs0(L: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +LL: List<&2, U32>, +z: U32,
  +hc: {Hp.Clo.go(L, x, st, LL) == True{} : Bool}, +hz: {Hp.V.in(x, st, LL, z) == False{} : Bool}) ->
  {Hp.V.refs(L, Lg.St.cells(st), z) == 0n : Nat}:
  match L:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +A1 = Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), l), x, st, LL)
      %Equal.sym(Nat, Hp.V.occ(Hp.Ptrs(Lg.St.cells(st), l), z), 0n,
        lp.p.occ0(Hp.Ptrs(Lg.St.cells(st), l), x, st, LL, z, K.bool.and_l(A1, Hp.Clo.go(rest, x, st, LL), hc), hz)) :
        {Nat.add(_, Hp.V.refs(rest, Lg.St.cells(st), z)) == 0n : Nat}
      lp.p.refs0(rest, x, st, LL, z, K.bool.and_r(A1, Hp.Clo.go(rest, x, st, LL), hc), hz)

def lp.p.rt0(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +z: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L) == True{} : Bool},
  +hz: {Hp.V.in(x, st, L, z) == False{} : Bool}) -> {Hp.Rt.count(rs, z) == 0n : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, _, _}, +rest}:
      +nx = U32.to_nat(Lg.St.next(st))
      +vc = Hp.V.cells(nx, Lg.St.cells(st), c)
      +hinc = PR.pr.all_in_app_l(vc, Hp.Rts.cells(rest, st), x, st, L, hin)
      +hinr = PR.pr.all_in_app_r(vc, Hp.Rts.cells(rest, st), x, st, L, hin)
      +hmemc = PR.pr.vcells_head_mem(nx, Lg.St.cells(st), c, PR.pr.next_pos(x, st, hfix))
      +hc = PR.pr.all_in_mem(vc, x, st, L, c, hinc, hmemc)
      %Equal.sym(Bool, U32.is_eq(c, z), False{}, lp.p.ne_in(x, st, L, c, z, hc, hz)) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.Rt.count(rest, z)) == 0n : Nat}
      lp.p.rt0(rest, x, st, L, z, hfix, hinr, hz)


# --- k_push: the new cell nc and the store of nc into n's field k ---

# the new cell's header (what the make writes)
def lp.p.HDR(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32) -> U32:
  U32.or(U32.or(U32.and(Hp.Fd(0n, lp.m1(m, n, k), s), 255), Mc.F.build()),
    U32.shln(Hp.Fd(1n, lp.m1(m, n, k), U32.add(Mc.I.table(), Hp.Tg(lp.m1(m, n, k), s))), U32.to_nat(U32.and(13, 31))))

def lp.p.CL(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32) -> Cr.Cir.Cell:
  Cr.Cir.Cell{lp.p.HDR(m, n, k, s), n, Hp.Fd(2n, lp.m1(m, n, k), s), Hp.Fd(3n, lp.m1(m, n, k), s)}

# the heap after the make
def lp.p.m2c(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32) -> Cr.Cir.Cells:
  Cr.Cir.Cells.set(lp.m1(m, n, k), nc, lp.p.CL(m, n, k, s))

# the heap after the put of nc into n's field k
def lp.p.m3(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32) -> Cr.Cir.Cells:
  Cr.Cir.Cells.set(lp.p.m2c(m, n, k, s, nc), n, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(lp.p.m2c(m, n, k, s, nc), n), nc))

def lp.p.g3o(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +z: U32,
  +hzn: {U32.is_eq(n, z) == False{} : Bool}, +hzc: {U32.is_eq(nc, z) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(lp.p.m3(m, n, k, s, nc), z) == Cr.Cir.Cells.get(m, z) : Cr.Cir.Cell}:
  +M2 = lp.p.m2c(m, n, k, s, nc)
  +m1 = lp.m1(m, n, k)
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(lp.p.m3(m, n, k, s, nc), z), Cr.Cir.Cells.get(M2, z), Cr.Cir.Cells.get(m, z),
    PR.pr.cells_get_set_ne(M2, n, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(M2, n), nc), z, hzn),
    Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(M2, z), Cr.Cir.Cells.get(m1, z), Cr.Cir.Cells.get(m, z),
      PR.pr.cells_get_set_ne(m1, nc, lp.p.CL(m, n, k, s), z, hzc), lp.p.get_ne(m, n, k, z, hzn)))

def lp.p.g3c(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +hnc: {U32.is_eq(n, nc) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(lp.p.m3(m, n, k, s, nc), nc) == lp.p.CL(m, n, k, s) : Cr.Cir.Cell}:
  +M2 = lp.p.m2c(m, n, k, s, nc)
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(lp.p.m3(m, n, k, s, nc), nc), Cr.Cir.Cells.get(M2, nc), lp.p.CL(m, n, k, s),
    PR.pr.cells_get_set_ne(M2, n, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(M2, n), nc), nc, hnc),
    PR.pr.cells_get_set_same(lp.m1(m, n, k), nc, lp.p.CL(m, n, k, s)))

def lp.p.f3n(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32,
  +hk3: {Nat.is_le(k, 3n) == True{} : Bool}, +hcn: {U32.is_eq(nc, n) == False{} : Bool},
  +j: Nat, +hj: {Nat.is_le(j, 3n) == True{} : Bool}) ->
  {Hp.Fd(j, lp.p.m3(m, n, k, s, nc), n) == Bool.pick(U32, Nat.is_eq(k, j), nc, Hp.Fd(j, lp.m1(m, n, k), n)) : U32}:
  +M2 = lp.p.m2c(m, n, k, s, nc)
  +m1 = lp.m1(m, n, k)
  +c3 = Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(M2, n), nc)
  +c1 = Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m1, n), nc)
  Equal.trans(U32, Cr.Cir.Cell.get(j, Cr.Cir.Cells.get(lp.p.m3(m, n, k, s, nc), n)), Cr.Cir.Cell.get(j, c1),
    Bool.pick(U32, Nat.is_eq(k, j), nc, Hp.Fd(j, m1, n)),
    Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(j, w), Cr.Cir.Cells.get(lp.p.m3(m, n, k, s, nc), n), c1,
      Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(lp.p.m3(m, n, k, s, nc), n), c3, c1, PR.pr.cells_get_set_same(M2, n, c3),
        Equal.cong(Cr.Cir.Cell, Cr.Cir.Cell, w => Cr.Cir.Cell.set(k, w, nc), Cr.Cir.Cells.get(M2, n), Cr.Cir.Cells.get(m1, n),
          PR.pr.cells_get_set_ne(m1, nc, lp.p.CL(m, n, k, s), n, hcn)))),
    Lg.cell.get_set(k, Cr.Cir.Cells.get(m1, n), nc, j, hk3, hj))

def lp.p.f3k(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +hcn: {U32.is_eq(nc, n) == False{} : Bool}) ->
  {Hp.Fd(k, lp.p.m3(m, n, k, s, nc), n) == nc : U32}:
  lp.k23(k, hk, kk => {Hp.Fd(kk, lp.p.m3(m, n, kk, s, nc), n) == nc : U32},
    lp.p.f3n(m, n, 2n, s, nc, {==}, hcn, 2n, {==}), lp.p.f3n(m, n, 3n, s, nc, {==}, hcn, 3n, {==}))

def lp.p.f3ko(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +hcn: {U32.is_eq(nc, n) == False{} : Bool}) ->
  {Hp.Fd(lp.ko(k), lp.p.m3(m, n, k, s, nc), n) == Hp.Fd(lp.ko(k), m, n) : U32}:
  lp.k23(k, hk, kk => {Hp.Fd(lp.ko(kk), lp.p.m3(m, n, kk, s, nc), n) == Hp.Fd(lp.ko(kk), m, n) : U32},
    Equal.trans(U32, Hp.Fd(3n, lp.p.m3(m, n, 2n, s, nc), n), Hp.Fd(3n, lp.m1(m, n, 2n), n), Hp.Fd(3n, m, n),
      lp.p.f3n(m, n, 2n, s, nc, {==}, hcn, 3n, {==}), lp.p.f_m1(m, n, 2n, 3n, {==}, {==})),
    Equal.trans(U32, Hp.Fd(2n, lp.p.m3(m, n, 3n, s, nc), n), Hp.Fd(2n, lp.m1(m, n, 3n), n), Hp.Fd(2n, m, n),
      lp.p.f3n(m, n, 3n, s, nc, {==}, hcn, 2n, {==}), lp.p.f_m1(m, n, 3n, 2n, {==}, {==})))

def lp.p.f30(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +hcn: {U32.is_eq(nc, n) == False{} : Bool}) ->
  {Hp.Fd(0n, lp.p.m3(m, n, k, s, nc), n) == U32.sub(Hp.Fd(0n, m, n), lp.tb(k)) : U32}:
  lp.k23(k, hk, kk => {Hp.Fd(0n, lp.p.m3(m, n, kk, s, nc), n) == U32.sub(Hp.Fd(0n, m, n), lp.tb(kk)) : U32},
    Equal.trans(U32, Hp.Fd(0n, lp.p.m3(m, n, 2n, s, nc), n), Hp.Fd(0n, lp.m1(m, n, 2n), n), U32.sub(Hp.Fd(0n, m, n), lp.tb(2n)),
      lp.p.f3n(m, n, 2n, s, nc, {==}, hcn, 0n, {==}), lp.p.f0n(m, n, 2n)),
    Equal.trans(U32, Hp.Fd(0n, lp.p.m3(m, n, 3n, s, nc), n), Hp.Fd(0n, lp.m1(m, n, 3n), n), U32.sub(Hp.Fd(0n, m, n), lp.tb(3n)),
      lp.p.f3n(m, n, 3n, s, nc, {==}, hcn, 0n, {==}), lp.p.f0n(m, n, 3n)))

# the new header is the copy's header, with all its parts still to copy
def lp.p.hdr_eq(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +m0: Cr.Cir.Cells,
  +eF: {Hp.Fd(0n, lp.m1(m, n, k), s) == Hp.Fd(0n, m0, s) : U32},
  +eT: {Hp.Fd(1n, lp.m1(m, n, k), U32.add(Mc.I.table(), Hp.Tg(lp.m1(m, n, k), s))) == Hs.Tbl.mask(Hp.Tg(m0, s)) : U32}) ->
  {lp.p.HDR(m, n, k, s) == lp.Hd(m0, s, Hs.Tbl.mask(Hp.Tg(m0, s))) : U32}:
  +m1 = lp.m1(m, n, k)
  +F = Hp.Fd(0n, m1, s)
  +F0 = Hp.Fd(0n, m0, s)
  +T1 = Hp.Fd(1n, m1, U32.add(Mc.I.table(), Hp.Tg(m1, s)))
  +MK = Hs.Tbl.mask(Hp.Tg(m0, s))
  +HD = lp.Hd(m0, s, MK)
  %Equal.sym(U32, T1, MK, eT) : {U32.or(U32.or(U32.and(F, 255), Mc.F.build()), U32.shln(_, U32.to_nat(U32.and(13, 31)))) == HD : U32}
  %Equal.sym(U32, F, F0, eF) : {U32.or(U32.or(U32.and(_, 255), Mc.F.build()), U32.shln(MK, U32.to_nat(U32.and(13, 31)))) == HD : U32}
  %Equal.sym(U32, U32.and(F0, 255), U32.or(U32.and(F0, 63), U32.shln(U32.and(U32.shrn(F0, 6n), 3), 6n)), P.cp.u32_and_255(F0)) :
    {U32.or(U32.or(_, Mc.F.build()), U32.shln(MK, U32.to_nat(U32.and(13, 31)))) == HD : U32}
  {==}

# field 1 of any cell but nc stays
def lp.p.f13(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +z: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +hzc: {U32.is_eq(nc, z) == False{} : Bool}) ->
  {Hp.Fd(1n, lp.p.m3(m, n, k, s, nc), z) == Hp.Fd(1n, m, z) : U32}:
  +M3 = lp.p.m3(m, n, k, s, nc)
  +hk3 = lp.k23(k, hk, kk => {Nat.is_le(kk, 3n) == True{} : Bool}, {==}, {==})
  +hk1 = lp.k23(k, hk, kk => {Nat.is_eq(kk, 1n) == False{} : Bool}, {==}, {==})
  K.bool.case(U32.is_eq(n, z), {Hp.Fd(1n, M3, z) == Hp.Fd(1n, m, z) : U32},
    heq => (
      +hcn : {U32.is_eq(nc, n) == False{} : Bool} = (%Equal.sym(U32, n, z, P.cp.u32_is_eq_ok(n, z, heq)) : {U32.is_eq(nc, _) == False{} : Bool}; hzc)
      %P.cp.u32_is_eq_ok(n, z, heq) : {Hp.Fd(1n, M3, _) == Hp.Fd(1n, m, _) : U32}
      Equal.trans(U32, Hp.Fd(1n, M3, n), Bool.pick(U32, Nat.is_eq(k, 1n), nc, Hp.Fd(1n, lp.m1(m, n, k), n)), Hp.Fd(1n, m, n),
        lp.p.f3n(m, n, k, s, nc, hk3, hcn, 1n, {==}),
        (%Equal.sym(Bool, Nat.is_eq(k, 1n), False{}, hk1) : {Bool.pick(U32, _, nc, Hp.Fd(1n, lp.m1(m, n, k), n)) == Hp.Fd(1n, m, n) : U32};
          lp.p.f1(m, n, k, n)))),
    hne => Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(1n, w), Cr.Cir.Cells.get(M3, z), Cr.Cir.Cells.get(m, z),
      lp.p.g3o(m, n, k, s, nc, z, hne, hzc)))

def lp.p.sf13(ns: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +hnm: {K.Mem(ns, nc) == False{} : Bool}) ->
  P.cp.SameF1(ns, m, lp.p.m3(m, n, k, s, nc)):
  match ns:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      +M3 = lp.p.m3(m, n, k, s, nc)
      +hzc = P.cp.u32_is_eq_sym_f(z, nc, P.cp.or_fl(U32.is_eq(z, nc), K.Mem(rest, nc), hnm))
      +hr = P.cp.or_fr(U32.is_eq(z, nc), K.Mem(rest, nc), hnm)
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, M3, z), Hp.Fd(1n, m, z)), P.cp.same_f1(rest, m, M3),
        (%Equal.sym(U32, Hp.Fd(1n, M3, z), Hp.Fd(1n, m, z), lp.p.f13(m, n, k, s, nc, z, hk, hzc)) :
          {U32.is_eq(_, Hp.Fd(1n, m, z)) == True{} : Bool}; HpV.agree.u32.eq.refl(Hp.Fd(1n, m, z))),
        lp.p.sf13(rest, m, n, k, s, nc, hk, hr))

def lp.p.nmL(+xs: List<&2, U32>, +ys: List<&2, U32>, +z: U32, +h: {K.Mem(List.append(&2, U32, xs, ys), z) == False{} : Bool}) ->
  {K.Mem(xs, z) == False{} : Bool}:
  P.cp.or_fl(K.Mem(xs, z), K.Mem(ys, z), (%HpC.cnt.mem.append(xs, ys, z) : {_ == False{} : Bool}; h))

def lp.p.nmR(+xs: List<&2, U32>, +ys: List<&2, U32>, +z: U32, +h: {K.Mem(List.append(&2, U32, xs, ys), z) == False{} : Bool}) ->
  {K.Mem(ys, z) == False{} : Bool}:
  P.cp.or_fr(K.Mem(xs, z), K.Mem(ys, z), (%HpC.cnt.mem.append(xs, ys, z) : {_ == False{} : Bool}; h))

def lp.p.nln2(+e: lp.E, +nw: List<&2, U32>, +z: U32, +h: {K.Mem(lp.LA(e, nw), z) == False{} : Bool}) ->
  {K.Mem(lp.LN(e, nw), z) == False{} : Bool}:
  +c = lp.croot(e)
  +h1 = lp.p.nmL(nw, Con{c, lp.L0(e)}, z, h)
  +h2 = P.cp.or_fl(U32.is_eq(c, z), K.Mem(lp.L0(e), z), lp.p.nmR(nw, Con{c, lp.L0(e)}, z, h))
  %Equal.sym(Bool, K.Mem(List.append(&2, U32, nw, Con{c, Nil{}}), z), Bool.or(K.Mem(nw, z), K.Mem(Con{c, Nil{}}, z)),
    HpC.cnt.mem.append(nw, Con{c, Nil{}}, z)) : {_ == False{} : Bool}
  %Equal.sym(Bool, K.Mem(nw, z), False{}, h1) : {Bool.or(_, K.Mem(Con{c, Nil{}}, z)) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(c, z), False{}, h2) : {Bool.or(False{}, Bool.or(_, False{})) == False{} : Bool}
  {==}


# the counted mask of a header h (V.mask, by field 0 alone)
def lp.p.VMh(+h: U32) -> U32:
  Bool.pick(U32, U32.is_ne(U32.and(h, Mc.F.build()), 0),
    U32.and(Hs.Tbl.mask(U32.and(h, 63)), U32.not(U32.shrn(U32.and(h, 24576), 13n))), Hs.Tbl.mask(U32.and(h, 63)))

# k = 2: n's pointers after the clear, with any value a in field 2
def lp.p.ps2n(+m: Cr.Cir.Cells, +n: U32, +a: U32,
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(2n) : U32},
  +hb: {U32.and(Hp.Fd(0n, m, n), 8192) == 8192 : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 1)) == False{} : Bool}) ->
  {Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 1), a, Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 2), Hp.Fd(3n, lp.m1(m, n, 2n), n), [])) == Con{a, Hp.Ptrs(m, n)} : List<&2, U32>}:
  +hH = Equal.trans(U32, U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1), U32.shrn(U32.and(Hp.Fd(0n, m, n), 8192), 13n), 1,
    Equal.sym(U32, U32.shrn(U32.and(Hp.Fd(0n, m, n), 8192), 13n), U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1), Hs.mask.shr_and(Hp.Fd(0n, m, n), 8192, 13n)),
    Equal.cong(U32, U32, w => U32.shrn(w, 13n), U32.and(Hp.Fd(0n, m, n), 8192), 8192, hb))
  +E = lp.p.H2(U32.shrn(Hp.Fd(0n, m, n), 13n), hH)
  +eM = lp.p.vm(m, n, hnb)
  +eM1 = lp.p.vm1(m, n, 2n, {==}, hnb, htd, hkf)
  +ea = Equal.trans(U32, U32.and(Hp.V.mask(m, n), 1), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1)), 0,
    lp.p.amj(Hp.V.mask(m, n), Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1, eM),
    Equal.trans(U32, U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1)), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 0), 0,
      Equal.cong(U32, U32, w => U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), w), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1), 0, Equal.cong(lp.p.U3, U32, lp.p.u3a, lp.p.U3{U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 1), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 2)}, lp.p.U3{0, 1, U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2)}, E)),
      Hs.mask.and_zero(Hs.Tbl.mask(Hp.Tg(m, n)))))
  +eb = Equal.trans(U32, U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 1), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 1)), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 1),
    lp.p.amj(Hp.V.mask(lp.m1(m, n, 2n), n), Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 1, eM1),
    Equal.cong(U32, U32, w => U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), w), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 1), 1, Equal.cong(lp.p.U3, U32, lp.p.u3b, lp.p.U3{U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 1), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 2)}, lp.p.U3{0, 1, U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2)}, E)))
  +ec = Equal.trans(U32, U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 2), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 2)), U32.and(Hp.V.mask(m, n), 2),
    lp.p.amj(Hp.V.mask(lp.m1(m, n, 2n), n), Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 2, eM1),
    Equal.trans(U32, U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 2)), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2)), U32.and(Hp.V.mask(m, n), 2),
      Equal.cong(U32, U32, w => U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), w), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 2), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2), Equal.cong(lp.p.U3, U32, lp.p.u3c, lp.p.U3{U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 1), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2)), 2)}, lp.p.U3{0, 1, U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2)}, E)),
      Equal.sym(U32, U32.and(Hp.V.mask(m, n), 2), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2)), lp.p.amj(Hp.V.mask(m, n), Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2, eM))))
  +f3 = lp.p.f_m1(m, n, 2n, 3n, {==}, {==})
  %Equal.sym(U32, U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 1), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 1), eb) :
    {Hp.V.opt(_, a, Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 2), Hp.Fd(3n, lp.m1(m, n, 2n), n), [])) == Con{a, Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), []))} : List<&2, U32>}
  %Equal.sym(U32, U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 2), U32.and(Hp.V.mask(m, n), 2), ec) :
    {Hp.V.opt(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 1), a, Hp.V.opt(_, Hp.Fd(3n, lp.m1(m, n, 2n), n), [])) == Con{a, Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), []))} : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(3n, lp.m1(m, n, 2n), n), Hp.Fd(3n, m, n), f3) :
    {Hp.V.opt(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 1), a, Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), _, [])) == Con{a, Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), []))} : List<&2, U32>}
  %Equal.sym(U32, U32.and(Hp.V.mask(m, n), 1), 0, ea) :
    {Hp.V.opt(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 1), a, Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), [])) == Con{a, Hp.V.opt(_, Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), []))} : List<&2, U32>}
  %Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 1)), False{}, hmb) :
    {Bool.pick(List<&2, U32>, _, Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), []), Con{a, Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), [])}) == Con{a, Hp.V.opt(0, Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), []))} : List<&2, U32>}
  {==}

# k = 3: n's pointers after the clear, with any value b in field 3
def lp.p.ps3n(+m: Cr.Cir.Cells, +n: U32, +b: U32,
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(3n) : U32},
  +hb: {U32.and(Hp.Fd(0n, m, n), 16384) == 16384 : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 2)) == False{} : Bool}) ->
  {lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 1), Hp.Fd(2n, lp.m1(m, n, 3n), n), Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 2), b, [])), Hp.Ptrs(m, n)} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [b]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}:
  +hH = Equal.trans(U32, U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2), U32.shrn(U32.and(Hp.Fd(0n, m, n), 16384), 13n), 2,
    Equal.sym(U32, U32.shrn(U32.and(Hp.Fd(0n, m, n), 16384), 13n), U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 2), Hs.mask.shr_and(Hp.Fd(0n, m, n), 16384, 13n)),
    Equal.cong(U32, U32, w => U32.shrn(w, 13n), U32.and(Hp.Fd(0n, m, n), 16384), 16384, hb))
  +E = lp.p.H3(U32.shrn(Hp.Fd(0n, m, n), 13n), hH)
  +eM = lp.p.vm(m, n, hnb)
  +eM1 = lp.p.vm1(m, n, 3n, {==}, hnb, htd, hkf)
  +ea = Equal.trans(U32, U32.and(Hp.V.mask(m, n), 2), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2)), 0,
    lp.p.amj(Hp.V.mask(m, n), Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2, eM),
    Equal.trans(U32, U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2)), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 0), 0,
      Equal.cong(U32, U32, w => U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), w), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2), 0, Equal.cong(lp.p.U3, U32, lp.p.u3a, lp.p.U3{U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 2), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 1)}, lp.p.U3{0, 2, U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1)}, E)),
      Hs.mask.and_zero(Hs.Tbl.mask(Hp.Tg(m, n)))))
  +eb = Equal.trans(U32, U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 2), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 2)), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 2),
    lp.p.amj(Hp.V.mask(lp.m1(m, n, 3n), n), Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 2, eM1),
    Equal.cong(U32, U32, w => U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), w), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 2), 2, Equal.cong(lp.p.U3, U32, lp.p.u3b, lp.p.U3{U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 2), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 1)}, lp.p.U3{0, 2, U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1)}, E)))
  +ec = Equal.trans(U32, U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 1), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 1)), U32.and(Hp.V.mask(m, n), 1),
    lp.p.amj(Hp.V.mask(lp.m1(m, n, 3n), n), Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 1, eM1),
    Equal.trans(U32, U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 1)), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1)), U32.and(Hp.V.mask(m, n), 1),
      Equal.cong(U32, U32, w => U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), w), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 1), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1), Equal.cong(lp.p.U3, U32, lp.p.u3c, lp.p.U3{U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 2), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 2), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 1)), 1)}, lp.p.U3{0, 2, U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1)}, E)),
      Equal.sym(U32, U32.and(Hp.V.mask(m, n), 1), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.and(U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1)), lp.p.amj(Hp.V.mask(m, n), Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.and(U32.shrn(Hp.Fd(0n, m, n), 13n), 3)), 1, eM))))
  +f2 = lp.p.f_m1(m, n, 3n, 2n, {==}, {==})
  %Equal.sym(U32, U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 1), U32.and(Hp.V.mask(m, n), 1), ec) :
    {lp.p.L2{Hp.V.opt(_, Hp.Fd(2n, lp.m1(m, n, 3n), n), Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 2), b, [])), Hp.Ptrs(m, n)} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [b]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}
  %Equal.sym(U32, U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 2), U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 2), eb) :
    {lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, lp.m1(m, n, 3n), n), Hp.V.opt(_, b, [])), Hp.Ptrs(m, n)} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [b]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}
  %Equal.sym(U32, Hp.Fd(2n, lp.m1(m, n, 3n), n), Hp.Fd(2n, m, n), f2) :
    {lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), _, Hp.V.opt(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 2), b, [])), Hp.Ptrs(m, n)} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [b]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}
  %Equal.sym(U32, U32.and(Hp.V.mask(m, n), 2), 0, ea) :
    {lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 2), b, [])), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(_, Hp.Fd(3n, m, n), []))} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [b]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}
  %Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 2)), False{}, hmb) :
    {lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Bool.pick(List<&2, U32>, _, [], Con{b, []})), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(0, Hp.Fd(3n, m, n), []))} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [b]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}
  {==}

# k = 2: n's pointers in m3 are nc and its old ones
def lp.p.e32(+m: Cr.Cir.Cells, +n: U32, +s: U32, +nc: U32,
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(2n) : U32},
  +hb: {U32.and(Hp.Fd(0n, m, n), 8192) == 8192 : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 1)) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool}) ->
  {Hp.Ptrs(lp.p.m3(m, n, 2n, s, nc), n) == Con{nc, Hp.Ptrs(m, n)} : List<&2, U32>}:
  +em = Equal.cong(U32, U32, w => lp.p.VMh(w), Hp.Fd(0n, lp.p.m3(m, n, 2n, s, nc), n), Hp.Fd(0n, lp.m1(m, n, 2n), n),
    lp.p.f3n(m, n, 2n, s, nc, {==}, hcn, 0n, {==}))
  %Equal.sym(U32, Hp.V.mask(lp.p.m3(m, n, 2n, s, nc), n), Hp.V.mask(lp.m1(m, n, 2n), n), em) :
    {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, lp.p.m3(m, n, 2n, s, nc), n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, lp.p.m3(m, n, 2n, s, nc), n), [])) == Con{nc, Hp.Ptrs(m, n)} : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(2n, lp.p.m3(m, n, 2n, s, nc), n), nc, lp.p.f3n(m, n, 2n, s, nc, {==}, hcn, 2n, {==})) :
    {Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 1), _, Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 2), Hp.Fd(3n, lp.p.m3(m, n, 2n, s, nc), n), [])) == Con{nc, Hp.Ptrs(m, n)} : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(3n, lp.p.m3(m, n, 2n, s, nc), n), Hp.Fd(3n, lp.m1(m, n, 2n), n), lp.p.f3n(m, n, 2n, s, nc, {==}, hcn, 3n, {==})) :
    {Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 1), nc, Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 2), _, [])) == Con{nc, Hp.Ptrs(m, n)} : List<&2, U32>}
  lp.p.ps2n(m, n, nc, hnb, htd, hkf, hb, hmb)

# k = 3: n's pointers in m3 end with nc
def lp.p.e33(+m: Cr.Cir.Cells, +n: U32, +s: U32, +nc: U32,
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(3n) : U32},
  +hb: {U32.and(Hp.Fd(0n, m, n), 16384) == 16384 : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 2)) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool}) ->
  {lp.p.L2{Hp.Ptrs(lp.p.m3(m, n, 3n, s, nc), n), Hp.Ptrs(m, n)} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [nc]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}:
  +em = Equal.cong(U32, U32, w => lp.p.VMh(w), Hp.Fd(0n, lp.p.m3(m, n, 3n, s, nc), n), Hp.Fd(0n, lp.m1(m, n, 3n), n),
    lp.p.f3n(m, n, 3n, s, nc, {==}, hcn, 0n, {==}))
  %Equal.sym(U32, Hp.V.mask(lp.p.m3(m, n, 3n, s, nc), n), Hp.V.mask(lp.m1(m, n, 3n), n), em) :
    {lp.p.L2{Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, lp.p.m3(m, n, 3n, s, nc), n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, lp.p.m3(m, n, 3n, s, nc), n), [])), Hp.Ptrs(m, n)} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [nc]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}
  %Equal.sym(U32, Hp.Fd(2n, lp.p.m3(m, n, 3n, s, nc), n), Hp.Fd(2n, lp.m1(m, n, 3n), n), lp.p.f3n(m, n, 3n, s, nc, {==}, hcn, 2n, {==})) :
    {lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 1), _, Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 2), Hp.Fd(3n, lp.p.m3(m, n, 3n, s, nc), n), [])), Hp.Ptrs(m, n)} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [nc]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}
  %Equal.sym(U32, Hp.Fd(3n, lp.p.m3(m, n, 3n, s, nc), n), nc, lp.p.f3n(m, n, 3n, s, nc, {==}, hcn, 3n, {==})) :
    {lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 1), Hp.Fd(2n, lp.m1(m, n, 3n), n), Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 2), _, [])), Hp.Ptrs(m, n)} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [nc]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}
  lp.p.ps3n(m, n, nc, hnb, htd, hkf, hb, hmb)

# n's pointers in m3: one more, nc
def lp.p.occ3(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +q: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool}) ->
  {Hp.V.occ(Hp.Ptrs(lp.p.m3(m, n, k, s, nc), n), q) == Nat.add(Hp.V.occ(Hp.Ptrs(m, n), q), Bool.pick(Nat, U32.is_eq(nc, q), 1n, 0n)) : Nat}:
  +T = Hs.Tbl.mask(Hp.Tg(m, n))
  +M = Hp.V.mask(m, n)
  +F2 = Hp.Fd(2n, m, n)
  +d = Bool.pick(Nat, U32.is_eq(nc, q), 1n, 0n)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  lp.k23(k, hk, kk => {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(kk) : U32} -> {U32.and(Hp.Fd(0n, m, n), lp.tb(kk)) == lp.tb(kk) : U32} -> {U32.is_zero(U32.and(T, Hp.V.bit(kk))) == False{} : Bool} ->
      {Hp.V.occ(Hp.Ptrs(lp.p.m3(m, n, kk, s, nc), n), q) == Nat.add(Hp.V.occ(Hp.Ptrs(m, n), q), d) : Nat},
    hk2 => hb2 => hm2 => (
      +e = lp.p.e32(m, n, s, nc, hnb, htd, hk2, hb2, hm2, hcn)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(lp.p.m3(m, n, 2n, s, nc), n), Con{nc, Hp.Ptrs(m, n)}, e) :
        {Hp.V.occ(_, q) == Nat.add(Hp.V.occ(Hp.Ptrs(m, n), q), d) : Nat}
      PR.pr.nat_add_comm(d, Hp.V.occ(Hp.Ptrs(m, n), q))),
    hk3 => hb3 => hm3 => (
      +E = lp.p.e33(m, n, s, nc, hnb, htd, hk3, hb3, hm3, hcn)
      +L1 = {lp.p.L2{Hp.Ptrs(lp.p.m3(m, n, 3n, s, nc), n), Hp.Ptrs(m, n)} : lp.p.L2}
      +L2v = {lp.p.L2{Hp.V.opt(U32.and(M, 1), F2, [nc]), Hp.V.opt(U32.and(M, 1), F2, [])} : lp.p.L2}
      +ea = Equal.cong(lp.p.L2, List<&2, U32>, lp.p.l2a, L1, L2v, E)
      +eb = Equal.cong(lp.p.L2, List<&2, U32>, lp.p.l2b, L1, L2v, E)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(lp.p.m3(m, n, 3n, s, nc), n), Hp.V.opt(U32.and(M, 1), F2, [nc]), ea) :
        {Hp.V.occ(_, q) == Nat.add(Hp.V.occ(Hp.Ptrs(m, n), q), d) : Nat}
      %Equal.sym(List<&2, U32>, Hp.Ptrs(m, n), Hp.V.opt(U32.and(M, 1), F2, []), eb) :
        {Hp.V.occ(Hp.V.opt(U32.and(M, 1), F2, [nc]), q) == Nat.add(Hp.V.occ(_, q), d) : Nat}
      lp.p.occ_pk(U32.is_zero(U32.and(M, 1)), F2, nc, q)))(hkf)(hb)(hmb)

# the pointers to q in m3 from the live cells: one more if q is nc
def lp.p.rf3(+L: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +q: U32,
  +hnd: {Hp.V.nodup(L) == True{} : Bool}, +hm: {K.Mem(L, n) == True{} : Bool}, +hncL: {K.Mem(L, nc) == False{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool}) ->
  {Hp.V.refs(L, lp.p.m3(m, n, k, s, nc), q) == Nat.add(Hp.V.refs(L, m, q), Bool.pick(Nat, U32.is_eq(nc, q), 1n, 0n)) : Nat}:
  +M3 = lp.p.m3(m, n, k, s, nc)
  +M2 = lp.p.m2c(m, n, k, s, nc)
  +m1 = lp.m1(m, n, k)
  +d = Bool.pick(Nat, U32.is_eq(nc, q), 1n, 0n)
  +rm = PR.pr.rm_u32(L, n)
  +hrc = Equal.trans(Bool, K.Mem(rm, nc), K.Mem(L, nc), False{}, PR.pr.rm_mem_ne(L, n, nc, P.cp.u32_is_eq_sym_f(nc, n, hcn)), hncL)
  +o1 = Hp.V.occ(Hp.Ptrs(M3, n), q)
  +o = Hp.V.occ(Hp.Ptrs(m, n), q)
  +R1 = Hp.V.refs(rm, M3, q)
  +R = Hp.V.refs(rm, m, q)
  +r1 = PR.pr.rm_refs(L, M3, n, q, hm)
  +r0 = PR.pr.rm_refs(L, m, n, q, hm)
  +rr = Equal.trans(Nat, R1, Hp.V.refs(rm, M2, q), R,
    PR.pr.put_refs_eq(rm, M2, M3, n, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(M2, n), nc), q, {==}, PR.pr.rm_not_mem(L, n, hnd)),
    Equal.trans(Nat, Hp.V.refs(rm, M2, q), Hp.V.refs(rm, m1, q), R,
      PR.pr.put_refs_eq(rm, m1, M2, nc, lp.p.CL(m, n, k, s), q, {==}, hrc),
      PR.pr.put_refs_eq(rm, m, m1, n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, n), U32.sub(Hp.Fd(0n, m, n), lp.tb(k))), q, {==}, PR.pr.rm_not_mem(L, n, hnd))))
  +eo = lp.p.occ3(m, n, k, s, nc, q, hk, hnb, htd, hkf, hmb, hcn)
  Equal.trans(Nat, Hp.V.refs(L, M3, q), Nat.add(o1, R1), Nat.add(Hp.V.refs(L, m, q), d), r1,
    Equal.trans(Nat, Nat.add(o1, R1), Nat.add(Nat.add(o, d), R), Nat.add(Hp.V.refs(L, m, q), d),
      Equal.trans(Nat, Nat.add(o1, R1), Nat.add(Nat.add(o, d), R1), Nat.add(Nat.add(o, d), R),
        Equal.cong(Nat, Nat, y => Nat.add(y, R1), o1, Nat.add(o, d), eo),
        Equal.cong(Nat, Nat, y => Nat.add(Nat.add(o, d), y), R1, R, rr)),
      Equal.trans(Nat, Nat.add(Nat.add(o, d), R), Nat.add(Nat.add(o, R), d), Nat.add(Hp.V.refs(L, m, q), d),
        Equal.trans(Nat, Nat.add(Nat.add(o, d), R), Nat.add(o, Nat.add(d, R)), Nat.add(Nat.add(o, R), d),
          PR.pr.nat_add_assoc(o, d, R),
          Equal.trans(Nat, Nat.add(o, Nat.add(d, R)), Nat.add(o, Nat.add(R, d)), Nat.add(Nat.add(o, R), d),
            Equal.cong(Nat, Nat, y => Nat.add(o, y), Nat.add(d, R), Nat.add(R, d), PR.pr.nat_add_comm(d, R)),
            Equal.sym(Nat, Nat.add(Nat.add(o, R), d), Nat.add(o, Nat.add(R, d)), PR.pr.nat_add_assoc(o, R, d)))),
        Equal.cong(Nat, Nat, y => Nat.add(y, d), Nat.add(o, R), Hp.V.refs(L, m, q), Equal.sym(Nat, Hp.V.refs(L, m, q), Nat.add(o, R), r0)))))

# the counted mask of a new copy header is 0 (all its parts still to copy)
def lp.p.vm0(+m0: Cr.Cir.Cells, +s: U32) -> {lp.p.VMh(lp.Hd(m0, s, Hs.Tbl.mask(Hp.Tg(m0, s)))) == 0 : U32}:
  +MK = Hs.Tbl.mask(Hp.Tg(m0, s))
  +H = lp.Hd(m0, s, MK)
  +hl = lp.mask_lt4(Hp.Tg(m0, s))
  %Equal.sym(Bool, U32.is_ne(U32.and(H, Mc.F.build()), 0), True{}, lp.hd_bld(m0, s, MK, hl)) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(U32.and(H, 63)), U32.not(U32.shrn(U32.and(H, 24576), 13n))), Hs.Tbl.mask(U32.and(H, 63))) == 0 : U32}
  %Equal.sym(U32, U32.and(H, 63), Hp.Tg(m0, s), lp.hd_tg(m0, s, MK, hl)) :
    {U32.and(Hs.Tbl.mask(_), U32.not(U32.shrn(U32.and(H, 24576), 13n))) == 0 : U32}
  %Equal.sym(U32, U32.and(H, 24576), U32.shln(U32.and(MK, 3), 13n), Hs.hd.todo_of(Hp.Tg(m0, s), Hp.Qn(m0, s), Mc.F.build(), MK, lp.fits(m0, s, MK, hl))) :
    {U32.and(MK, U32.not(U32.shrn(_, 13n))) == 0 : U32}
  lp.td4(MK, hl, v => {U32.and(v, U32.not(U32.shrn(U32.shln(U32.and(v, 3), 13n), 13n))) == 0 : U32}, {==}, {==}, {==}, {==})

# a new copy cell has no counted pointers
def lp.p.pnc(+M: Cr.Cir.Cells, +c: U32, +m0: Cr.Cir.Cells, +s: U32,
  +eH: {Hp.Fd(0n, M, c) == lp.Hd(m0, s, Hs.Tbl.mask(Hp.Tg(m0, s))) : U32}) -> {Hp.Ptrs(M, c) == [] : List<&2, U32>}:
  +e1 : {Hp.V.mask(M, c) == 0 : U32} = Equal.trans(U32, lp.p.VMh(Hp.Fd(0n, M, c)), lp.p.VMh(lp.Hd(m0, s, Hs.Tbl.mask(Hp.Tg(m0, s)))), 0,
    Equal.cong(U32, U32, w => lp.p.VMh(w), Hp.Fd(0n, M, c), lp.Hd(m0, s, Hs.Tbl.mask(Hp.Tg(m0, s))), eH), lp.p.vm0(m0, s))
  %Equal.sym(U32, Hp.V.mask(M, c), 0, e1) :
    {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, M, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, M, c), [])) == [] : List<&2, U32>}
  {==}

def lp.p.af0(a: Bool, +c: Bool) -> {Bool.and(Bool.and(a, False{}), c) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# a cell at or above fi is no cell of the image
def lp.p.nimg(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32,
  +hlt: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hle: {U32.is_le(Hp.Cx.fi(x), c) == True{} : Bool}) -> {Hp.V.img(x, m, c) == False{} : Bool}:
  +hgt = N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(c), Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), hlt), Z.le.of(Hp.Cx.fi(x), c, hle))
  +hl2 : {U32.is_le(c, Hp.Cx.im(x)) == False{} : Bool} = K.bool.case(U32.is_le(c, Hp.Cx.im(x)), {U32.is_le(c, Hp.Cx.im(x)) == False{} : Bool},
    ht => Empty.absurd({U32.is_le(c, Hp.Cx.im(x)) == False{} : Bool}, N.not_succ_le(U32.to_nat(Hp.Cx.im(x)),
      N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(c), U32.to_nat(Hp.Cx.im(x)), hgt, Z.le.of(c, Hp.Cx.im(x), ht)))),
    hf => hf)
  %Equal.sym(Bool, U32.is_le(c, Hp.Cx.im(x)), False{}, hl2) : {Bool.not(U32.is_zero(c)) && _ && Hp.Fl(m, c, Mc.F.static()) == False{} : Bool}
  lp.p.af0(Bool.not(U32.is_zero(c)), Hp.Fl(m, c, Mc.F.static()))

# a cell at or below im is not c, at or above fi
def lp.p.ne_le(+x: Hp.Cx, +c: U32, +p: U32,
  +hlt: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hle: {U32.is_le(Hp.Cx.fi(x), c) == True{} : Bool},
  +hp: {U32.is_le(p, Hp.Cx.im(x)) == True{} : Bool}) -> {U32.is_eq(c, p) == False{} : Bool}:
  K.bool.case(U32.is_eq(c, p), {U32.is_eq(c, p) == False{} : Bool},
    heq => (
      +hc : {U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool} =
        (%Equal.sym(U32, c, p, P.cp.u32_is_eq_ok(c, p, heq)) : {U32.is_le(_, Hp.Cx.im(x)) == True{} : Bool}; hp)
      Empty.absurd({U32.is_eq(c, p) == False{} : Bool}, N.not_succ_le(U32.to_nat(Hp.Cx.im(x)),
        N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(c), U32.to_nat(Hp.Cx.im(x)),
          N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(c), Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), hlt), Z.le.of(Hp.Cx.fi(x), c, hle)),
          Z.le.of(c, Hp.Cx.im(x), hc))))),
    hf => hf)

# field 0 of any cell but nc is as after the clear
def lp.p.f03(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +z: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +hzc: {U32.is_eq(nc, z) == False{} : Bool}) ->
  {Hp.Fd(0n, lp.p.m3(m, n, k, s, nc), z) == Hp.Fd(0n, lp.m1(m, n, k), z) : U32}:
  +M3 = lp.p.m3(m, n, k, s, nc)
  +hk3 = lp.k23(k, hk, kk => {Nat.is_le(kk, 3n) == True{} : Bool}, {==}, {==})
  +hk0 = lp.k23(k, hk, kk => {Nat.is_eq(kk, 0n) == False{} : Bool}, {==}, {==})
  K.bool.case(U32.is_eq(n, z), {Hp.Fd(0n, M3, z) == Hp.Fd(0n, lp.m1(m, n, k), z) : U32},
    heq => (
      +hcn : {U32.is_eq(nc, n) == False{} : Bool} = (%Equal.sym(U32, n, z, P.cp.u32_is_eq_ok(n, z, heq)) : {U32.is_eq(nc, _) == False{} : Bool}; hzc)
      %P.cp.u32_is_eq_ok(n, z, heq) : {Hp.Fd(0n, M3, _) == Hp.Fd(0n, lp.m1(m, n, k), _) : U32}
      Equal.trans(U32, Hp.Fd(0n, M3, n), Bool.pick(U32, Nat.is_eq(k, 0n), nc, Hp.Fd(0n, lp.m1(m, n, k), n)), Hp.Fd(0n, lp.m1(m, n, k), n),
        lp.p.f3n(m, n, k, s, nc, hk3, hcn, 0n, {==}),
        (%Equal.sym(Bool, Nat.is_eq(k, 0n), False{}, hk0) : {Bool.pick(U32, _, nc, Hp.Fd(0n, lp.m1(m, n, k), n)) == Hp.Fd(0n, lp.m1(m, n, k), n) : U32}; {==}))),
    hne => Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(0n, w), Cr.Cir.Cells.get(M3, z), Cr.Cir.Cells.get(lp.m1(m, n, k), z),
      Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(M3, z), Cr.Cir.Cells.get(m, z), Cr.Cir.Cells.get(lp.m1(m, n, k), z),
        lp.p.g3o(m, n, k, s, nc, z, hne, hzc),
        Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(lp.m1(m, n, k), z), Cr.Cir.Cells.get(m, z), lp.p.get_ne(m, n, k, z, hne)))))

# the row of nc: BUILD, one pointer (from n)
def lp.p.clnc(+L: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +rs: List<&2, Hp.Rt>, +m0: Cr.Cir.Cells, +s0: U32,
  +hnd: {Hp.V.nodup(L) == True{} : Bool}, +hm: {K.Mem(L, n) == True{} : Bool}, +hncL: {K.Mem(L, nc) == False{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool},
  +eH: {Hp.Fd(0n, lp.p.m3(m, n, k, s, nc), nc) == lp.Hd(m0, s0, Hs.Tbl.mask(Hp.Tg(m0, s0))) : U32},
  +hr0: {Hp.V.refs(L, m, nc) == 0n : Nat},
  +ht0: {Hp.Rt.count(rs, nc) == 0n : Nat}) ->
  {lp.p.cl(lp.p.m3(m, n, k, s, nc), Con{nc, L}, rs, nc) == True{} : Bool}:
  +M3 = lp.p.m3(m, n, k, s, nc)
  +H = lp.Hd(m0, s0, Hs.Tbl.mask(Hp.Tg(m0, s0)))
  +hb : {Hp.Fl(M3, nc, Mc.F.build()) == True{} : Bool} = Equal.trans(Bool, Hp.Fl(M3, nc, Mc.F.build()), U32.is_ne(U32.and(H, Mc.F.build()), 0), True{},
    Equal.cong(U32, Bool, w => U32.is_ne(U32.and(w, Mc.F.build()), 0), Hp.Fd(0n, M3, nc), H, eH),
    lp.hd_bld(m0, s0, Hs.Tbl.mask(Hp.Tg(m0, s0)), lp.mask_lt4(Hp.Tg(m0, s0))))
  +hc : {Hp.V.counted(M3, nc) == False{} : Bool} = HpC.cnt.bool.and_f_r(U32.is_lt(Hp.Tg(M3, nc), 25) && Bool.not(Hp.Fl(M3, nc, Mc.F.static())), Bool.not(Hp.Fl(M3, nc, Mc.F.build())),
    Equal.cong(Bool, Bool, Bool.not, Hp.Fl(M3, nc, Mc.F.build()), True{}, hb))
  +R = Hp.V.refs(L, M3, nc)
  +er : {Hp.V.refs(Con{nc, L}, M3, nc) == 1n : Nat} = Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(M3, nc), nc), R), R, 1n,
    (%Equal.sym(List<&2, U32>, Hp.Ptrs(M3, nc), [], lp.p.pnc(M3, nc, m0, s0, eH)) : {Nat.add(Hp.V.occ(_, nc), R) == R : Nat}; {==}),
    Equal.trans(Nat, R, Nat.add(Hp.V.refs(L, m, nc), Bool.pick(Nat, U32.is_eq(nc, nc), 1n, 0n)), 1n,
      lp.p.rf3(L, m, n, k, s, nc, nc, hnd, hm, hncL, hk, hnb, htd, hkf, hmb, hcn),
      (%Equal.sym(Nat, Hp.V.refs(L, m, nc), 0n, hr0) : {Nat.add(_, Bool.pick(Nat, U32.is_eq(nc, nc), 1n, 0n)) == 1n : Nat};
       %Equal.sym(Bool, U32.is_eq(nc, nc), True{}, HpV.agree.u32.eq.refl(nc)) : {Nat.add(0n, Bool.pick(Nat, _, 1n, 0n)) == 1n : Nat};
       {==})))
  %Equal.sym(Bool, Hp.V.counted(M3, nc), False{}, hc) :
    {lp.p.clf(_, Hp.Fl(M3, nc, Mc.F.build()), Hp.Fd(1n, M3, nc), Hp.V.refs(Con{nc, L}, M3, nc), Hp.Rt.count(rs, nc)) == True{} : Bool}
  %Equal.sym(Bool, Hp.Fl(M3, nc, Mc.F.build()), True{}, hb) :
    {lp.p.clf(False{}, _, Hp.Fd(1n, M3, nc), Hp.V.refs(Con{nc, L}, M3, nc), Hp.Rt.count(rs, nc)) == True{} : Bool}
  %Equal.sym(Nat, Hp.V.refs(Con{nc, L}, M3, nc), 1n, er) :
    {lp.p.clf(False{}, True{}, Hp.Fd(1n, M3, nc), _, Hp.Rt.count(rs, nc)) == True{} : Bool}
  %Equal.sym(Nat, Hp.Rt.count(rs, nc), 0n, ht0) :
    {lp.p.clf(False{}, True{}, Hp.Fd(1n, M3, nc), 1n, _) == True{} : Bool}
  {==}

# the row of a cell z other than nc stays
def lp.p.cl3(+L: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +rs: List<&2, Hp.Rt>, +m0: Cr.Cir.Cells, +s0: U32, +z: U32,
  +hnd: {Hp.V.nodup(L) == True{} : Bool}, +hm: {K.Mem(L, n) == True{} : Bool}, +hncL: {K.Mem(L, nc) == False{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool},
  +eH: {Hp.Fd(0n, lp.p.m3(m, n, k, s, nc), nc) == lp.Hd(m0, s0, Hs.Tbl.mask(Hp.Tg(m0, s0))) : U32},
  +hzc: {U32.is_eq(nc, z) == False{} : Bool},
  +hc: {lp.p.cl(m, L, rs, z) == True{} : Bool}) ->
  {lp.p.cl(lp.p.m3(m, n, k, s, nc), Con{nc, L}, rs, z) == True{} : Bool}:
  +M3 = lp.p.m3(m, n, k, s, nc)
  +m1 = lp.m1(m, n, k)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  +e0 = lp.p.f03(m, n, k, s, nc, z, hk, hzc)
  +ec = Equal.trans(Bool, Hp.V.counted(M3, z), Hp.V.counted(m1, z), Hp.V.counted(m, z),
    Equal.cong(U32, Bool, w => lp.p.ctf(U32.and(w, 63), U32.and(w, Mc.F.static()), U32.and(w, Mc.F.build())), Hp.Fd(0n, M3, z), Hp.Fd(0n, m1, z), e0),
    lp.p.ctd1(m, n, k, z, hk, hb))
  +eb = Equal.trans(Bool, Hp.Fl(M3, z, Mc.F.build()), Hp.Fl(m1, z, Mc.F.build()), Hp.Fl(m, z, Mc.F.build()),
    Equal.cong(U32, Bool, w => U32.is_ne(U32.and(w, Mc.F.build()), 0), Hp.Fd(0n, M3, z), Hp.Fd(0n, m1, z), e0),
    lp.p.bd1(m, n, k, z, hk, hb))
  +R = Hp.V.refs(L, M3, z)
  +r = Hp.V.refs(L, m, z)
  +er = Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(M3, nc), z), R), R, r,
    (%Equal.sym(List<&2, U32>, Hp.Ptrs(M3, nc), [], lp.p.pnc(M3, nc, m0, s0, eH)) : {Nat.add(Hp.V.occ(_, z), R) == R : Nat}; {==}),
    Equal.trans(Nat, R, Nat.add(r, Bool.pick(Nat, U32.is_eq(nc, z), 1n, 0n)), r,
      lp.p.rf3(L, m, n, k, s, nc, z, hnd, hm, hncL, hk, hnb, htd, hkf, hmb, hcn),
      (%Equal.sym(Bool, U32.is_eq(nc, z), False{}, hzc) : {Nat.add(r, Bool.pick(Nat, _, 1n, 0n)) == r : Nat}; N.add_zero(r))))
  Equal.trans(Bool, lp.p.cl(M3, Con{nc, L}, rs, z), lp.p.cl(m, L, rs, z), True{},
    lp.p.cl_eq(m, L, M3, Con{nc, L}, rs, z, ec, eb, lp.p.f13(m, n, k, s, nc, z, hk, hzc), er), hc)

def lp.p.cntb3(cs: List<&2, U32>, +L: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +rs: List<&2, Hp.Rt>, +m0: Cr.Cir.Cells, +s0: U32,
  +hnd: {Hp.V.nodup(L) == True{} : Bool}, +hm: {K.Mem(L, n) == True{} : Bool}, +hncL: {K.Mem(L, nc) == False{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool},
  +eH: {Hp.Fd(0n, lp.p.m3(m, n, k, s, nc), nc) == lp.Hd(m0, s0, Hs.Tbl.mask(Hp.Tg(m0, s0))) : U32},
  +hcs: {K.Mem(cs, nc) == False{} : Bool},
  +h: {lp.CntB(cs, m, L, rs) == True{} : Bool}) ->
  {lp.CntB(cs, lp.p.m3(m, n, k, s, nc), Con{nc, L}, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      +M3 = lp.p.m3(m, n, k, s, nc)
      +hzc = P.cp.u32_is_eq_sym_f(z, nc, P.cp.or_fl(U32.is_eq(z, nc), K.Mem(rest, nc), hcs))
      +hr = P.cp.or_fr(U32.is_eq(z, nc), K.Mem(rest, nc), hcs)
      K.bool.and_i(lp.p.cl(M3, Con{nc, L}, rs, z), lp.CntB(rest, M3, Con{nc, L}, rs),
        lp.p.cl3(L, m, n, k, s, nc, rs, m0, s0, z, hnd, hm, hncL, hk, hnb, htd, hkf, hmb, hcn, eH, hzc,
          K.bool.and_l(lp.p.cl(m, L, rs, z), lp.CntB(rest, m, L, rs), h)),
        lp.p.cntb3(rest, L, m, n, k, s, nc, rs, m0, s0, hnd, hm, hncL, hk, hnb, htd, hkf, hmb, hcn, eH, hr,
          K.bool.and_r(lp.p.cl(m, L, rs, z), lp.CntB(rest, m, L, rs), h)))

# a cell not live is not among the copy's cells nor the cells at the call
def lp.p.nlx(+e: lp.E, +nw: List<&2, U32>, +z: U32, +h: {K.Mem(lp.LA(e, nw), z) == False{} : Bool}) ->
  {K.Mem(lp.Lx(e, nw), z) == False{} : Bool}:
  +L0 = lp.L0(e)
  +h1 = lp.p.nmL(nw, Con{lp.croot(e), L0}, z, h)
  +h2 = P.cp.or_fr(U32.is_eq(lp.croot(e), z), K.Mem(L0, z), lp.p.nmR(nw, Con{lp.croot(e), L0}, z, h))
  %Equal.sym(Bool, K.Mem(List.append(&2, U32, nw, L0), z), Bool.or(K.Mem(nw, z), K.Mem(L0, z)), HpC.cnt.mem.append(nw, L0, z)) : {_ == False{} : Bool}
  %Equal.sym(Bool, K.Mem(nw, z), False{}, h1) : {Bool.or(_, K.Mem(L0, z)) == False{} : Bool}
  %Equal.sym(Bool, K.Mem(L0, z), False{}, h2) : {Bool.or(False{}, _) == False{} : Bool}
  {==}

# a cell in the loop's view stays in it, with nc live
def lp.p.ain1(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +fr2: U32, +nx2: U32, +pg2: U32,
  +n: U32, +k: Nat, +s: U32, +nc: U32, +L: List<&2, U32>, +p: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32},
  +hlt: {U32.is_lt(Hp.Cx.im(lp.x(e)), Hp.Cx.fi(lp.x(e))) == True{} : Bool},
  +hle: {U32.is_le(Hp.Cx.fi(lp.x(e)), nc) == True{} : Bool},
  +h: {Hp.V.in(lp.x(e), lp.Sv(e, m, fr, nx, pg), L, p) == True{} : Bool}) ->
  {Hp.V.in(lp.x(e), lp.Sv(e, lp.p.m3(m, n, k, s, nc), fr2, nx2, pg2), Con{nc, L}, p) == True{} : Bool}:
  +x = lp.x(e)
  +M3 = lp.p.m3(m, n, k, s, nc)
  +Z = Bool.not(U32.is_zero(p)) && U32.is_le(p, Hp.Cx.im(x))
  P.cp.or_elim(K.Mem(L, p), Hp.V.img(x, m, p), {K.Mem(Con{nc, L}, p) || Hp.V.img(x, M3, p) == True{} : Bool}, h,
    hm => K.bool.or_l(K.Mem(Con{nc, L}, p), Hp.V.img(x, M3, p), K.bool.or_r(U32.is_eq(nc, p), K.Mem(L, p), hm)),
    hi => (
      +hz = K.bool.and_l(Z, Hp.Fl(m, p, Mc.F.static()), hi)
      +hs = K.bool.and_r(Z, Hp.Fl(m, p, Mc.F.static()), hi)
      +hpi = K.bool.and_r(Bool.not(U32.is_zero(p)), U32.is_le(p, Hp.Cx.im(x)), hz)
      +hpc = lp.p.ne_le(x, nc, p, hlt, hle, hpi)
      +ef = Equal.trans(Bool, Hp.Fl(M3, p, Mc.F.static()), Hp.Fl(lp.m1(m, n, k), p, Mc.F.static()), Hp.Fl(m, p, Mc.F.static()),
        Equal.cong(U32, Bool, w => U32.is_ne(U32.and(w, Mc.F.static()), 0), Hp.Fd(0n, M3, p), Hp.Fd(0n, lp.m1(m, n, k), p), lp.p.f03(m, n, k, s, nc, p, hk, hpc)),
        lp.p.st1(m, n, k, p, hk, hb))
      K.bool.or_r(K.Mem(Con{nc, L}, p), Hp.V.img(x, M3, p),
        K.bool.and_i(Z, Hp.Fl(M3, p, Mc.F.static()), hz,
          (%Equal.sym(Bool, Hp.Fl(M3, p, Mc.F.static()), Hp.Fl(m, p, Mc.F.static()), ef) : {_ == True{} : Bool}; hs)))))

def lp.p.ainl(ps: List<&2, U32>, +e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +fr2: U32, +nx2: U32, +pg2: U32,
  +n: U32, +k: Nat, +s: U32, +nc: U32, +L: List<&2, U32>,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32},
  +hlt: {U32.is_lt(Hp.Cx.im(lp.x(e)), Hp.Cx.fi(lp.x(e))) == True{} : Bool},
  +hle: {U32.is_le(Hp.Cx.fi(lp.x(e)), nc) == True{} : Bool},
  +h: {Hp.V.all.in(ps, lp.x(e), lp.Sv(e, m, fr, nx, pg), L) == True{} : Bool}) ->
  {Hp.V.all.in(ps, lp.x(e), lp.Sv(e, lp.p.m3(m, n, k, s, nc), fr2, nx2, pg2), Con{nc, L}) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, rest}:
      +x = lp.x(e)
      +s0 = lp.Sv(e, m, fr, nx, pg)
      +s3 = lp.Sv(e, lp.p.m3(m, n, k, s, nc), fr2, nx2, pg2)
      K.bool.and_i(Hp.V.in(x, s3, Con{nc, L}, p), Hp.V.all.in(rest, x, s3, Con{nc, L}),
        lp.p.ain1(e, m, fr, nx, pg, fr2, nx2, pg2, n, k, s, nc, L, p, hk, hb, hlt, hle, K.bool.and_l(Hp.V.in(x, s0, L, p), Hp.V.all.in(rest, x, s0, L), h)),
        lp.p.ainl(rest, e, m, fr, nx, pg, fr2, nx2, pg2, n, k, s, nc, L, hk, hb, hlt, hle, K.bool.and_r(Hp.V.in(x, s0, L, p), Hp.V.all.in(rest, x, s0, L), h)))

# n's pointers in m3 are in, when its old ones and nc are
def lp.p.allin3(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool},
  +hP: {Hp.V.all.in(Hp.Ptrs(m, n), x, st, L) == True{} : Bool},
  +hs: {Hp.V.in(x, st, L, nc) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.Ptrs(lp.p.m3(m, n, k, s, nc), n), x, st, L) == True{} : Bool}:
  +T = Hs.Tbl.mask(Hp.Tg(m, n))
  +M = Hp.V.mask(m, n)
  +F2 = Hp.Fd(2n, m, n)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  lp.k23(k, hk, kk => {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(kk) : U32} -> {U32.and(Hp.Fd(0n, m, n), lp.tb(kk)) == lp.tb(kk) : U32} ->
      {U32.is_zero(U32.and(T, Hp.V.bit(kk))) == False{} : Bool} -> {Hp.V.in(x, st, L, nc) == True{} : Bool} ->
      {Hp.V.all.in(Hp.Ptrs(lp.p.m3(m, n, kk, s, nc), n), x, st, L) == True{} : Bool},
    hk2 => hb2 => hm2 => hs2 => (
      +e = lp.p.e32(m, n, s, nc, hnb, htd, hk2, hb2, hm2, hcn)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(lp.p.m3(m, n, 2n, s, nc), n), Con{nc, Hp.Ptrs(m, n)}, e) : {Hp.V.all.in(_, x, st, L) == True{} : Bool}
      K.bool.and_i(Hp.V.in(x, st, L, nc), Hp.V.all.in(Hp.Ptrs(m, n), x, st, L), hs2, hP)),
    hk3 => hb3 => hm3 => hs3 => (
      +E = lp.p.e33(m, n, s, nc, hnb, htd, hk3, hb3, hm3, hcn)
      +L1 = {lp.p.L2{Hp.Ptrs(lp.p.m3(m, n, 3n, s, nc), n), Hp.Ptrs(m, n)} : lp.p.L2}
      +L2v = {lp.p.L2{Hp.V.opt(U32.and(M, 1), F2, [nc]), Hp.V.opt(U32.and(M, 1), F2, [])} : lp.p.L2}
      +ea = Equal.cong(lp.p.L2, List<&2, U32>, lp.p.l2a, L1, L2v, E)
      +eb = Equal.cong(lp.p.L2, List<&2, U32>, lp.p.l2b, L1, L2v, E)
      +hP2 = {(%eb : {Hp.V.all.in(_, x, st, L) == True{} : Bool}; hP) : {Hp.V.all.in(Hp.V.opt(U32.and(M, 1), F2, []), x, st, L) == True{} : Bool}}
      %Equal.sym(List<&2, U32>, Hp.Ptrs(lp.p.m3(m, n, 3n, s, nc), n), Hp.V.opt(U32.and(M, 1), F2, [nc]), ea) : {Hp.V.all.in(_, x, st, L) == True{} : Bool}
      lp.p.allin_pk(U32.is_zero(U32.and(M, 1)), F2, nc, x, st, L, hP2, hs3)))(hkf)(hb)(hmb)(hs)

# Clo in m3, with nc live
def lp.p.clo3(cs: List<&2, U32>, +e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +fr2: U32, +nx2: U32, +pg2: U32,
  +n: U32, +k: Nat, +s: U32, +nc: U32, +L: List<&2, U32>,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool},
  +hlt: {U32.is_lt(Hp.Cx.im(lp.x(e)), Hp.Cx.fi(lp.x(e))) == True{} : Bool},
  +hle: {U32.is_le(Hp.Cx.fi(lp.x(e)), nc) == True{} : Bool},
  +hcs: {K.Mem(cs, nc) == False{} : Bool},
  +h: {Hp.Clo.go(cs, lp.x(e), lp.Sv(e, m, fr, nx, pg), L) == True{} : Bool}) ->
  {Hp.Clo.go(cs, lp.x(e), lp.Sv(e, lp.p.m3(m, n, k, s, nc), fr2, nx2, pg2), Con{nc, L}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +x = lp.x(e)
      +M3 = lp.p.m3(m, n, k, s, nc)
      +s3 = lp.Sv(e, M3, fr2, nx2, pg2)
      +s0 = lp.Sv(e, m, fr, nx, pg)
      +L3 : List<&2, U32> = Con{nc, L}
      +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
      +hlc = P.cp.u32_is_eq_sym_f(l, nc, P.cp.or_fl(U32.is_eq(l, nc), K.Mem(rest, nc), hcs))
      +hr = P.cp.or_fr(U32.is_eq(l, nc), K.Mem(rest, nc), hcs)
      +hP = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(m, l), x, s0, L), Hp.Clo.go(rest, x, s0, L), h)
      +hR = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(m, l), x, s0, L), Hp.Clo.go(rest, x, s0, L), h)
      +hP3 = lp.p.ainl(Hp.Ptrs(m, l), e, m, fr, nx, pg, fr2, nx2, pg2, n, k, s, nc, L, hk, hb, hlt, hle, hP)
      +hd = K.bool.case(U32.is_eq(n, l), {Hp.V.all.in(Hp.Ptrs(M3, l), x, s3, L3) == True{} : Bool},
        heq => (
          +enl = P.cp.u32_is_eq_ok(n, l, heq)
          +hPn = {(%Equal.sym(U32, n, l, enl) : {Hp.V.all.in(Hp.Ptrs(m, _), x, s3, L3) == True{} : Bool}; hP3) :
            {Hp.V.all.in(Hp.Ptrs(m, n), x, s3, L3) == True{} : Bool}}
          +hin : {Hp.V.in(x, s3, L3, nc) == True{} : Bool} = K.bool.or_l(K.Mem(L3, nc), Hp.V.img(x, M3, nc),
            K.bool.or_l(U32.is_eq(nc, nc), K.Mem(L, nc), HpV.agree.u32.eq.refl(nc)))
          %enl : {Hp.V.all.in(Hp.Ptrs(M3, _), x, s3, L3) == True{} : Bool}
          lp.p.allin3(m, n, k, s, nc, x, s3, L3, hk, hnb, htd, hkf, hmb, hcn, hPn, hin)),
        hne => (
          %Equal.sym(List<&2, U32>, Hp.Ptrs(M3, l), Hp.Ptrs(m, l),
            Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => PR.pr.cell_ptrs(z), Cr.Cir.Cells.get(M3, l), Cr.Cir.Cells.get(m, l), lp.p.g3o(m, n, k, s, nc, l, hne, hlc))) :
            {Hp.V.all.in(_, x, s3, L3) == True{} : Bool}
          hP3))
      K.bool.and_i(Hp.V.all.in(Hp.Ptrs(M3, l), x, s3, L3), Hp.Clo.go(rest, x, s3, L3), hd,
        lp.p.clo3(rest, e, m, fr, nx, pg, fr2, nx2, pg2, n, k, s, nc, L, hk, hnb, htd, hkf, hmb, hcn, hlt, hle, hr, hR))

# a store to a field k other than 0 keeps the STATIC count
def lp.p.sgk(j: Nat, +M: Cr.Cir.Cells, +c: U32, +o: U32, +k: Nat, +v: U32,
  +hk3: {Nat.is_le(k, 3n) == True{} : Bool}, +hk0: {Nat.is_eq(k, 0n) == False{} : Bool}) ->
  {R.Stat.go(j, Cr.Cir.Cells.set(M, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(M, o), v)), c) == R.Stat.go(j, M, c) : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+i:
      +cell = Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(M, o), v)
      +M2 = Cr.Cir.Cells.set(M, o, cell)
      +ih = lp.p.sgk(i, M, U32.inc(c), o, k, v, hk3, hk0)
      +ef = K.bool.case(U32.is_eq(o, c), {Hp.Fl(M2, c, Mc.F.static()) == Hp.Fl(M, c, Mc.F.static()) : Bool},
        heq => (
          %P.cp.u32_is_eq_ok(o, c, heq) : {Hp.Fl(M2, _, Mc.F.static()) == Hp.Fl(M, _, Mc.F.static()) : Bool}
          Equal.cong(U32, Bool, w => U32.is_ne(U32.and(w, Mc.F.static()), 0), Hp.Fd(0n, M2, o), Hp.Fd(0n, M, o),
            Equal.trans(U32, Hp.Fd(0n, M2, o), Cr.Cir.Cell.get(0n, cell), Hp.Fd(0n, M, o),
              Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(0n, w), Cr.Cir.Cells.get(M2, o), cell, PR.pr.cells_get_set_same(M, o, cell)),
              Equal.trans(U32, Cr.Cir.Cell.get(0n, cell), Bool.pick(U32, Nat.is_eq(k, 0n), v, Hp.Fd(0n, M, o)), Hp.Fd(0n, M, o),
                Lg.cell.get_set(k, Cr.Cir.Cells.get(M, o), v, 0n, hk3, {==}),
                (%Equal.sym(Bool, Nat.is_eq(k, 0n), False{}, hk0) : {Bool.pick(U32, _, v, Hp.Fd(0n, M, o)) == Hp.Fd(0n, M, o) : U32}; {==}))))),
        hne => Equal.cong(Cr.Cir.Cell, Bool, w => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, w), Mc.F.static()), 0),
          Cr.Cir.Cells.get(M2, c), Cr.Cir.Cells.get(M, c), PR.pr.cells_get_set_ne(M, o, cell, c, hne)))
      %Equal.sym(Bool, Hp.Fl(M2, c, Mc.F.static()), Hp.Fl(M, c, Mc.F.static()), ef) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), R.Stat.go(i, M2, U32.inc(c))) == Nat.add(Bool.pick(Nat, Hp.Fl(M, c, Mc.F.static()), 1n, 0n), R.Stat.go(i, M, U32.inc(c))) : Nat}
      Equal.cong(Nat, Nat, w => Nat.add(Bool.pick(Nat, Hp.Fl(M, c, Mc.F.static()), 1n, 0n), w),
        R.Stat.go(i, M2, U32.inc(c)), R.Stat.go(i, M, U32.inc(c)), ih)

# NS in m3 of cells other than nc
def lp.p.ns3(cs: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32},
  +hcs: {K.Mem(cs, nc) == False{} : Bool},
  +h: {lp.NS(cs, m) == True{} : Bool}) -> {lp.NS(cs, lp.p.m3(m, n, k, s, nc)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      +M3 = lp.p.m3(m, n, k, s, nc)
      +hzc = P.cp.u32_is_eq_sym_f(z, nc, P.cp.or_fl(U32.is_eq(z, nc), K.Mem(rest, nc), hcs))
      +hr = P.cp.or_fr(U32.is_eq(z, nc), K.Mem(rest, nc), hcs)
      +ef = Equal.trans(Bool, Hp.Fl(M3, z, Mc.F.static()), Hp.Fl(lp.m1(m, n, k), z, Mc.F.static()), Hp.Fl(m, z, Mc.F.static()),
        Equal.cong(U32, Bool, w => U32.is_ne(U32.and(w, Mc.F.static()), 0), Hp.Fd(0n, M3, z), Hp.Fd(0n, lp.m1(m, n, k), z), lp.p.f03(m, n, k, s, nc, z, hk, hzc)),
        lp.p.st1(m, n, k, z, hk, hb))
      K.bool.and_i(Bool.not(Hp.Fl(M3, z, Mc.F.static())), lp.NS(rest, M3),
        (%Equal.sym(Bool, Hp.Fl(M3, z, Mc.F.static()), Hp.Fl(m, z, Mc.F.static()), ef) : {Bool.not(_) == True{} : Bool};
          K.bool.and_l(Bool.not(Hp.Fl(m, z, Mc.F.static())), lp.NS(rest, m), h)),
        lp.p.ns3(rest, m, n, k, s, nc, hk, hb, hr, K.bool.and_r(Bool.not(Hp.Fl(m, z, Mc.F.static())), lp.NS(rest, m), h)))

# the live cells and one more stay within the loop's bound
def lp.p.bmx(+e: lp.E, +P: lp.Pc, +nw: List<&2, U32>, +rsv: Nat,
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool}) ->
  N.Le(1n+List.length(&2, U32, lp.LA(e, nw)), lp.Bmax(e)):
  +ln = List.length(&2, U32, nw)
  +l0 = List.length(&2, U32, lp.L0(e))
  +cc = R.Copy.cells(lp.t(e))
  +tcP = lp.tc(P)
  +tt = P.cp.tcells(lp.t(e))
  +h1 = N.le_trans(1n, tcP, Nat.add(tcP, rsv), lp.p.tc1(P), N.le_add_r(tcP, rsv))
  +h2 = N.add_mono(ln, ln, 1n, Nat.add(tcP, rsv), N.le_refl(ln), h1)
  +h3 = N.le_trans(1n+ln, Nat.add(ln, 1n), Nat.add(ln, Nat.add(tcP, rsv)), N.le_succ_add(ln), h2)
  +h4 = N.le_trans(1n+ln, Nat.add(ln, Nat.add(tcP, rsv)), tt, h3, N.toLe(Nat.add(ln, Nat.add(tcP, rsv)), tt, hbud))
  +h5 = N.le_trans(1n+ln, tt, cc, h4, P.cp.tcells_le_copy(lp.t(e)))
  +hB = N.add_mono(l0, l0, 1n+(1n+ln), Nat.add(1n, cc), N.le_refl(l0), h5)
  +eL = Equal.trans(Nat, Nat.add(l0, 1n+(1n+ln)), 1n+Nat.add(l0, 1n+ln), 1n+List.length(&2, U32, lp.LA(e, nw)),
    N.add_succ_r(l0, 1n+ln),
    Equal.cong(Nat, Nat, v => 1n+v, Nat.add(l0, 1n+ln), List.length(&2, U32, lp.LA(e, nw)),
      Equal.trans(Nat, Nat.add(l0, 1n+ln), 1n+Nat.add(l0, ln), List.length(&2, U32, lp.LA(e, nw)),
        N.add_succ_r(l0, ln),
        Equal.trans(Nat, 1n+Nat.add(l0, ln), 1n+Nat.add(ln, l0), List.length(&2, U32, lp.LA(e, nw)),
          Equal.cong(Nat, Nat, v => 1n+v, Nat.add(l0, ln), Nat.add(ln, l0), lp.p.add_comm(l0, ln)),
          Equal.sym(Nat, List.length(&2, U32, lp.LA(e, nw)), 1n+Nat.add(ln, l0),
            Equal.trans(Nat, List.length(&2, U32, lp.LA(e, nw)), Nat.add(ln, 1n+l0), 1n+Nat.add(ln, l0),
              lp.p.len_app(nw, Con{lp.croot(e), lp.L0(e)}), N.add_succ_r(ln, l0)))))))
  N.le_rw_l(Nat.add(l0, 1n+(1n+ln)), 1n+List.length(&2, U32, lp.LA(e, nw)), Nat.add(l0, Nat.add(1n, cc)), eL, hB)

# no root at the call holds a cell at or above fi that is not at the call
def lp.p.rtnc(+e: lp.E, +m: Cr.Cir.Cells, +hgd: lp.GD(e, m), +z: U32,
  +hl0: {K.Mem(lp.L0(e), z) == False{} : Bool},
  +hlt: {U32.is_lt(Hp.Cx.im(lp.x(e)), Hp.Cx.fi(lp.x(e))) == True{} : Bool},
  +hle: {U32.is_le(Hp.Cx.fi(lp.x(e)), z) == True{} : Bool}) -> {Hp.Rt.count(lp.rs(e), z) == 0n : Nat}:
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +L0 = lp.L0(e)
  +st0 = lp.st0(e)
  +rs = lp.rs(e)
  +fs = lp.fs(e)
  +chs = lp.chf(e)
  +A1 = Hp.Agree(P.cp.in_cells(L0, x), m0, m)
  +B1 = P.cp.same_f1(lp.ns(e), m0, m)
  +Hh = Hp.H(x, st0, L0, rs, fs, chs)
  +H2 = Bool.and(Hh, Nat.is_le(List.length(&2, Hp.Rt, rs), 64n))
  +hH = K.bool.and_l(Hh, Nat.is_le(List.length(&2, Hp.Rt, rs), 64n), K.bool.and_r(Bool.and(A1, B1), H2, hgd))
  +hcov = HpC.cnt.h.cov(x, st0, L0, rs, fs, chs, hH)
  +HL = Hp.V.held(st0, rs, fs, chs)
  +CG = Hp.Cov.go(L0, Lg.St.cells(st0), HL)
  +AI = Hp.V.all.in(HL, x, st0, L0)
  +hin1 = K.bool.and_r(CG, AI, K.bool.and_l(CG && AI, Nat.is_le(Hp.V.stat(L0, Lg.St.cells(st0)), 6144n), hcov))
  +hin = PR.pr.all_in_app_l(Hp.Rts.cells(rs, st0),
    List.append(&2, U32, Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.Chs.cells(chs, st0)), x, st0, L0, hin1)
  +hfix = K.bool.and_r(Hp.Part(x, st0, L0), Hp.Fix(x, st0), HpC.cnt.h.room(x, st0, L0, rs, fs, chs, hH))
  +hz : {Hp.V.in(x, st0, L0, z) == False{} : Bool} =
    (%Equal.sym(Bool, K.Mem(L0, z), False{}, hl0) : {_ || Hp.V.img(x, Lg.St.cells(st0), z) == False{} : Bool};
     %Equal.sym(Bool, Hp.V.img(x, Lg.St.cells(st0), z), False{}, lp.p.nimg(x, Lg.St.cells(st0), z, hlt, hle)) : {False{} || _ == False{} : Bool};
     {==})
  lp.p.rt0(rs, x, st0, L0, z, hfix, hin, hz)

# GI after the push: nc is a new live cell, in field k of n
def lp.p.gi3(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +fr2: U32, +nx2: U32, +pg2: U32,
  +nw: List<&2, U32>, +n: U32, +k: Nat, +s: U32, +nc: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hn: {K.Mem(lp.LA(e, nw), n) == True{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool},
  +eH: {Hp.Fd(0n, lp.p.m3(m, n, k, s, nc), nc) == lp.Hd(lp.m0(e), s, Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) : U32},
  +hnsc: {Hp.Fl(lp.p.m3(m, n, k, s, nc), nc, Mc.F.static()) == False{} : Bool},
  +hroom2: {Hp.Room(lp.x(e), lp.Sv(e, lp.p.m2c(m, n, k, s, nc), fr2, nx2, pg2), Con{nc, lp.LA(e, nw)}) == True{} : Bool},
  +hfresh: {K.Mem(lp.LA(e, nw), nc) == False{} : Bool},
  +hle: {U32.is_le(Hp.Cx.fi(lp.x(e)), nc) == True{} : Bool},
  +hnx: {U32.is_le(nx, nx2) == True{} : Bool},
  +hhw: {R.Hw(lp.Sv(e, m, fr, nx, pg), lp.Sv(e, lp.p.m3(m, n, k, s, nc), fr2, nx2, pg2), Hp.Cx.fi(lp.x(e)), 1n+List.length(&2, U32, lp.LA(e, nw))) == True{} : Bool},
  +hstat: {Nat.is_le(R.Stat(lp.Sv(e, lp.p.m2c(m, n, k, s, nc), fr2, nx2, pg2)), R.Stat(lp.Sv(e, lp.m1(m, n, k), fr, nx, pg))) == True{} : Bool},
  +hbm: N.Le(1n+List.length(&2, U32, lp.LA(e, nw)), lp.Bmax(e)),
  +hrt0: {Hp.Rt.count(lp.rs(e), nc) == 0n : Nat}) ->
  {lp.GI(e, lp.p.m3(m, n, k, s, nc), fr2, nx2, pg2, Con{nc, nw}) == True{} : Bool}:
  +x = lp.x(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +L = lp.LA(e, nw)
  +L0 = lp.L0(e)
  +rs = lp.rs(e)
  +M3 = lp.p.m3(m, n, k, s, nc)
  +M2 = lp.p.m2c(m, n, k, s, nc)
  +m1 = lp.m1(m, n, k)
  +s3 = lp.Sv(e, M3, fr2, nx2, pg2)
  +L3 : List<&2, U32> = Con{nc, L}
  +c1 = Hp.Room(x, sv, L)
  +c2 = lp.CntB(lp.Lx(e, nw), m, L, rs)
  +c3 = Hp.Clo(x, sv, L)
  +c4 = U32.is_le(Lg.St.next(lp.st0(e)), nx)
  +c5 = Nat.is_le(R.Stat(sv), R.Stat(lp.st0(e)))
  +c6 = R.Hw(lp.st0(e), sv, Hp.Cx.fi(x), lp.Bmax(e))
  +c7 = lp.NS(nw, m)
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hgi)
  +h7 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, hgi)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +hw = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, h6)
  +hc5 = K.bool.and_r(c1 && c2 && c3 && c4, c5, h5)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +hnx0 = K.bool.and_r(c1 && c2 && c3, c4, h4)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  +hc3 = K.bool.and_r(c1 && c2, c3, h3)
  +h2 = K.bool.and_l(c1 && c2, c3, h3)
  +hc2 = K.bool.and_r(c1, c2, h2)
  +nd = lp.p.nd(e, m, fr, nx, pg, nw, hgi)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  +hroom = lp.gi_room(e, m, fr, nx, pg, nw, hgi)
  +hf = K.bool.and_r(Hp.Part(x, sv, L), Hp.Fix(x, sv), hroom)
  +hlt = P.cp.fix_im_lt_fi(x, sv, hf)
  +hz : {Hp.V.in(x, sv, L, nc) == False{} : Bool} =
    (%Equal.sym(Bool, K.Mem(L, nc), False{}, hfresh) : {_ || Hp.V.img(x, m, nc) == False{} : Bool};
     %Equal.sym(Bool, Hp.V.img(x, m, nc), False{}, lp.p.nimg(x, m, nc, hlt, hle)) : {False{} || _ == False{} : Bool};
     {==})
  +hr0 = lp.p.refs0(L, x, sv, L, nc, hc3, hz)
  +d1 = P.cp.room_store_live(x, lp.Sv(e, M2, fr2, nx2, pg2), L3, n, k, nc, hroom2, K.bool.or_r(U32.is_eq(nc, n), K.Mem(L, n), hn))
  +hrow = lp.p.clnc(L, m, n, k, s, nc, rs, lp.m0(e), s, nd, hn, hfresh, hk, hnb, htd, hkf, hmb, hcn, eH, hr0, hrt0)
  +d2 = K.bool.and_i(lp.p.cl(M3, L3, rs, nc), lp.CntB(lp.Lx(e, nw), M3, L3, rs), hrow,
    lp.p.cntb3(lp.Lx(e, nw), L, m, n, k, s, nc, rs, lp.m0(e), s, nd, hn, hfresh, hk, hnb, htd, hkf, hmb, hcn, eH, lp.p.nlx(e, nw, nc, hfresh), hc2))
  +d3 = K.bool.and_i(Hp.V.all.in(Hp.Ptrs(M3, nc), x, s3, L3), Hp.Clo.go(L, x, s3, L3),
    (%Equal.sym(List<&2, U32>, Hp.Ptrs(M3, nc), [], lp.p.pnc(M3, nc, lp.m0(e), s, eH)) : {Hp.V.all.in(_, x, s3, L3) == True{} : Bool}; {==}),
    lp.p.clo3(L, e, m, fr, nx, pg, fr2, nx2, pg2, n, k, s, nc, L, hk, hnb, htd, hkf, hmb, hcn, hlt, hle, hfresh, hc3))
  +d4 = PR.pr.u32_le_trans(Lg.St.next(lp.st0(e)), nx, nx2, hnx0, hnx)
  +c0 = Lg.St.first(lp.st0(e))
  +j3 = R.Mem.cells(s3)
  +j1 = R.Mem.cells(sv)
  +hk3 = lp.k23(k, hk, kk => {Nat.is_le(kk, 3n) == True{} : Bool}, {==}, {==})
  +hk0 = lp.k23(k, hk, kk => {Nat.is_eq(kk, 0n) == False{} : Bool}, {==}, {==})
  +ha : {Nat.is_le(R.Stat.go(j3, M3, c0), R.Stat.go(j3, M2, c0)) == True{} : Bool} =
    (%Equal.sym(Nat, R.Stat.go(j3, M3, c0), R.Stat.go(j3, M2, c0), lp.p.sgk(j3, M2, c0, n, k, nc, hk3, hk0)) :
      {Nat.is_le(_, R.Stat.go(j3, M2, c0)) == True{} : Bool}; P.cp.nat_le_refl(R.Stat.go(j3, M2, c0)))
  +hm1 : {Nat.is_le(R.Stat.go(j1, m1, c0), R.Stat.go(j1, m, c0)) == True{} : Bool} =
    (%Equal.sym(Nat, R.Stat.go(j1, m1, c0), R.Stat.go(j1, m, c0), lp.p.statgo(j1, m, n, k, c0, hk, hb)) :
      {Nat.is_le(_, R.Stat.go(j1, m, c0)) == True{} : Bool}; P.cp.nat_le_refl(R.Stat.go(j1, m, c0)))
  +S0 = R.Stat(lp.st0(e))
  +d5 = P.cp.nat_le_trans(R.Stat.go(j3, M3, c0), R.Stat.go(j3, M2, c0), S0, ha,
    P.cp.nat_le_trans(R.Stat.go(j3, M2, c0), R.Stat.go(j1, m1, c0), S0, hstat,
      P.cp.nat_le_trans(R.Stat.go(j1, m1, c0), R.Stat.go(j1, m, c0), S0, hm1, hc5)))
  +d6 = lp.p.hwt(lp.st0(e), sv, s3, Hp.Cx.fi(x), lp.Bmax(e), 1n+List.length(&2, U32, L), lp.Bmax(e), hw, hhw, N.le_refl(lp.Bmax(e)), hbm)
  +d7 = K.bool.and_i(Bool.not(Hp.Fl(M3, nc, Mc.F.static())), lp.NS(nw, M3), K.bool.not_f(Hp.Fl(M3, nc, Mc.F.static()), hnsc),
    lp.p.ns3(nw, m, n, k, s, nc, hk, hb, lp.p.nmL(nw, Con{lp.croot(e), L0}, nc, hfresh), h7))
  +D1 = Hp.Room(x, s3, L3)
  +D2 = lp.CntB(Con{nc, lp.Lx(e, nw)}, M3, L3, rs)
  +D3 = Hp.Clo(x, s3, L3)
  +D4 = U32.is_le(Lg.St.next(lp.st0(e)), nx2)
  +D5 = Nat.is_le(R.Stat(s3), R.Stat(lp.st0(e)))
  +D6 = R.Hw(lp.st0(e), s3, Hp.Cx.fi(x), lp.Bmax(e))
  K.bool.and_i(D1 && D2 && D3 && D4 && D5 && D6, lp.NS(Con{nc, nw}, M3),
    K.bool.and_i(D1 && D2 && D3 && D4 && D5, D6,
      K.bool.and_i(D1 && D2 && D3 && D4, D5,
        K.bool.and_i(D1 && D2 && D3, D4,
          K.bool.and_i(D1 && D2, D3, K.bool.and_i(D1, D2, d1, d2), d3), d4), d5), d6), d7)

type lp.p.U2 is Data:
  lp.p.U2{a: U32, b: U32}

# a cell not in L is not a cell of L
def lp.p.nmne(+L: List<&2, U32>, +a: U32, +b: U32,
  +ha: {K.Mem(L, a) == True{} : Bool}, +hb: {K.Mem(L, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  K.bool.case(U32.is_eq(b, a), {U32.is_eq(b, a) == False{} : Bool},
    heq => K.bool.tf({U32.is_eq(b, a) == False{} : Bool}, Equal.trans(Bool, True{}, K.Mem(L, b), False{},
      Equal.sym(Bool, K.Mem(L, b), True{}, (%Equal.sym(U32, b, a, P.cp.u32_is_eq_ok(b, a, heq)) : {K.Mem(L, _) == True{} : Bool}; ha)), hb)),
    hf => hf)

# fields 2 and 3 of a source cell are as at the call
def lp.p.f23s(+e: lp.E, g: Nat, +P: lp.Pc, +s: U32, +cj: Nat, +m: Cr.Cir.Cells, +hgd: lp.GD(e, m), +hsrc: lp.Src(e, P, g, s, cj),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool}) ->
  {lp.p.U2{Hp.Fd(2n, m, s), Hp.Fd(3n, m, s)} == lp.p.U2{Hp.Fd(2n, lp.m0(e), s), Hp.Fd(3n, lp.m0(e), s)} : lp.p.U2}:
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +hv = lp.p.s_in(e, g, P, s, cj, hsrc, hin)
  +hor = P.cp.or_elim(K.Mem(lp.L0(e), s), Hp.V.img(x, m0, s), {K.Mem(lp.L0(e), s) || U32.is_le(s, Hp.Cx.im(x)) == True{} : Bool}, hv,
    hm => K.bool.or_l(K.Mem(lp.L0(e), s), U32.is_le(s, Hp.Cx.im(x)), hm),
    hi => K.bool.or_r(K.Mem(lp.L0(e), s), U32.is_le(s, Hp.Cx.im(x)),
      K.bool.and_r(Bool.not(U32.is_zero(s)), U32.is_le(s, Hp.Cx.im(x)),
        K.bool.and_l(Bool.not(U32.is_zero(s)) && U32.is_le(s, Hp.Cx.im(x)), Hp.Fl(m0, s, Mc.F.static()), hi))))
  +hsm = P.cp.same_in_at(lp.L0(e), x, m0, m, lp.k.gd_ag(e, m, hgd), s, hor)
  +E0 = U32.is_eq(Hp.Fd(0n, m, s), Hp.Fd(0n, m0, s))
  +E2 = U32.is_eq(Hp.Fd(2n, m, s), Hp.Fd(2n, m0, s))
  +E3 = U32.is_eq(Hp.Fd(3n, m, s), Hp.Fd(3n, m0, s))
  +e2 = P.cp.u32_is_eq_ok(Hp.Fd(2n, m, s), Hp.Fd(2n, m0, s), K.bool.and_r(E0, E2, K.bool.and_l(E0 && E2, E3, hsm)))
  +e3 = P.cp.u32_is_eq_ok(Hp.Fd(3n, m, s), Hp.Fd(3n, m0, s), K.bool.and_r(E0 && E2, E3, hsm))
  %Equal.sym(U32, Hp.Fd(2n, m, s), Hp.Fd(2n, m0, s), e2) : {lp.p.U2{_, Hp.Fd(3n, m, s)} == lp.p.U2{Hp.Fd(2n, m0, s), Hp.Fd(3n, m0, s)} : lp.p.U2}
  %Equal.sym(U32, Hp.Fd(3n, m, s), Hp.Fd(3n, m0, s), e3) : {lp.p.U2{Hp.Fd(2n, m0, s), _} == lp.p.U2{Hp.Fd(2n, m0, s), Hp.Fd(3n, m0, s)} : lp.p.U2}
  {==}

def lp.p.u2a(u: lp.p.U2) -> U32:
  match u:
    case lp.p.U2{a, _}:
      a

def lp.p.u2b(u: lp.p.U2) -> U32:
  match u:
    case lp.p.U2{_, b}:
      b

# field k (and the other one) of n on a heap that agrees at n
def lp.p.agk(+M: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +n: U32, +k: Nat,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +hs: {Hp.V.same(M, m2, n) == True{} : Bool}) ->
  {Hp.Fd(k, m2, n) == Hp.Fd(k, M, n) : U32}:
  lp.k23(k, hk, kk => {Hp.Fd(kk, m2, n) == Hp.Fd(kk, M, n) : U32}, HpV.agree.same.f2(M, m2, n, hs), HpV.agree.same.f3(M, m2, n, hs))

def lp.p.agko(+M: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +n: U32, +k: Nat,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +hs: {Hp.V.same(M, m2, n) == True{} : Bool}) ->
  {Hp.Fd(lp.ko(k), m2, n) == Hp.Fd(lp.ko(k), M, n) : U32}:
  lp.k23(k, hk, kk => {Hp.Fd(lp.ko(kk), m2, n) == Hp.Fd(lp.ko(kk), M, n) : U32}, HpV.agree.same.f3(M, m2, n, hs), HpV.agree.same.f2(M, m2, n, hs))

# the push, after its make: n's field k gets the new cell nc, and the loop goes
# down into nc, then on from n
def lp.p.k_push(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat, ih: lp.NT(funcs, e, g),
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  kf: lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv),
  +hcs: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool},
  +h1: {U32.is_lt(Hp.Fv(lp.m1(m, n, k), s), Mc.F.fv_max()) && U32.is_le(Hp.Fv(lp.m1(m, n, k), s), U32.from_nat(cjk)) == False{} : Bool},
  +h2: {U32.is_eq(Hp.Tg(lp.m1(m, n, k), s), Mc.T.var()) == False{} : Bool},
  +st2: Cr.Cir.State,
  +nc: U32,
  +hregs: {Lg.St.regs(st2) == List.set(&2, U32, Lg.St.regs(lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg)), 13n, nc) : List<&2, U32>},
  +hcells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg)), nc, Cr.Cir.Cell{U32.or(U32.or(U32.and(Hp.Fd(0n, lp.m1(m, n, k), s), 255), Mc.F.build()), U32.shln(Hp.Fd(1n, lp.m1(m, n, k), U32.add(Mc.I.table(), Hp.Tg(lp.m1(m, n, k), s))), U32.to_nat(U32.and(13, 31)))), n, Hp.Fd(2n, lp.m1(m, n, k), s), Hp.Fd(3n, lp.m1(m, n, k), s)}) : Cr.Cir.Cells},
  +hroom2: {Hp.Room(lp.x(e), P.cp.with_regs(st2, Lg.St.regs(lp.st0(e))), Con{nc, lp.LA(e, nw)}) == True{} : Bool},
  +hfresh: {K.Mem(lp.LA(e, nw), nc) == False{} : Bool},
  +hown: {Hp.V.own(lp.x(e), P.cp.with_regs(st2, Lg.St.regs(lp.st0(e))), nc) == True{} : Bool},
  +hagr: {Hp.Agree(lp.LA(e, nw), Lg.St.cells(lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg)), Lg.St.cells(st2)) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg)), Lg.St.next(st2)) == True{} : Bool},
  +hhw: {R.Hw(lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg), st2, Hp.Cx.fi(lp.x(e)), 1n+List.length(&2, U32, lp.LA(e, nw))) == True{} : Bool},
  +hstat: {Nat.is_le(R.Stat(st2), R.Stat(lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg))) == True{} : Bool},
  +hfix: {Lg.St.fixed(st2) == Lg.St.fixed(lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg)) : Lg.St.Fixed},
  +hout: {Lg.St.out(st2) == Lg.St.out(lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg)) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(st2) == Lg.St.outn(lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg)) : U32},
  +hnc: {nc == R.Alloc.cell(lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg)) : U32},
  +hfree2: {Lg.St.free(st2) == R.Alloc.free(lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg)) : U32},
  +hnext2: {Lg.St.next(st2) == Bool.pick(U32, U32.is_zero(Lg.St.free(lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg))), U32.inc(Lg.St.next(lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg))), Lg.St.next(lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg))) : U32}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.put(8n, 7n, Mc.M.g(13n)), Mc.M.set(4n, Mc.M.g(13n)), Mc.M.set(6n, Mc.M.g(9n))]), st2, lp.b(e), x => lp.TW(funcs, e, x), Lg.No):
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +L0 = lp.L0(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +L = lp.LA(e, nw)
  +m1 = lp.m1(m, n, k)
  +M2 = lp.p.m2c(m, n, k, s, nc)
  +M3 = lp.p.m3(m, n, k, s, nc)
  +fr2 = Lg.St.free(st2)
  +nx2 = Lg.St.next(st2)
  +pg2 = Lg.St.pages(st2)
  +rg = lp.R(e, n, s, U32.from_nat(cj), U32.from_nat(k), n, U32.from_nat(cjk), a11, a12, nc)
  +S2 = lp.S(e, rg, M2, fr2, nx2, pg2)
  +he = lp.p.eta(e, st2, rg, M2, hregs, hcells, hfix, hout, houtn)
  +hn : {K.Mem(L, n) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, lp.LA(e, nw), List.append(&2, U32, A, Con{n, B}), hla) : {K.Mem(_, n) == True{} : Bool};
      lp.mem_app_mid(A, n, B))
  +nd = lp.p.nd(e, m, fr, nx, pg, nw, hgi)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  +hroom = lp.gi_room(e, m, fr, nx, pg, nw, hgi)
  +hf = K.bool.and_r(Hp.Part(x, sv, L), Hp.Fix(x, sv), hroom)
  +hlt = P.cp.fix_im_lt_fi(x, sv, hf)
  +hle = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), nc), U32.is_lt(nc, Lg.St.next(P.cp.with_regs(st2, Lg.St.regs(lp.st0(e))))), hown)
  +hcn = lp.p.nmne(L, n, nc, hn, hfresh)
  +hnc = P.cp.u32_is_eq_sym_f(nc, n, hcn)
  +hl0c = P.cp.or_fr(U32.is_eq(lp.croot(e), nc), K.Mem(L0, nc), lp.p.nmR(nw, Con{lp.croot(e), L0}, nc, hfresh))
  +hns = lp.p.sne(e, g, P, s, cjk, m, fr, nx, pg, nw, n, hgi, hn, hnl, hsrc, hin)
  +eF : {Hp.Fd(0n, m1, s) == Hp.Fd(0n, m0, s) : U32} = Equal.trans(U32, Hp.Fd(0n, m1, s), Hp.Fd(0n, m, s), Hp.Fd(0n, m0, s),
    Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(0n, w), Cr.Cir.Cells.get(m1, s), Cr.Cir.Cells.get(m, s), lp.p.get_ne(m, n, k, s, hns)),
    lp.p.f0s(e, g, P, s, cjk, m, hgd, hsrc, hin))
  +T0 = Hp.Tg(m0, s)
  +eTg : {Hp.Tg(m1, s) == T0 : U32} = Equal.cong(U32, U32, w => U32.and(w, 63), Hp.Fd(0n, m1, s), Hp.Fd(0n, m0, s), eF)
  +tbl = I.img.table(x, m, T0, lp.gi_io(e, m, fr, nx, pg, nw, hgi), lp.p.tgs(e, g, P, s, cjk, hsrc))
  +ct = U32.add(Mc.I.table(), T0)
  +F2t = Hp.Fd(2n, m, ct)
  +A1 = U32.is_eq(Hp.Fd(1n, m, ct), Hs.Tbl.mask(T0))
  +A2 = Nat.is_eq(U32.to_nat(U32.and(F2t, 3)), Hs.Tbl.bind(T0, 2n))
  +A3 = Nat.is_eq(U32.to_nat(U32.and(U32.shrn(F2t, 2n), 3)), Hs.Tbl.bind(T0, 3n))
  +A4 = Hp.V.beq(U32.is_ne(Hp.Fd(3n, m, ct), 0), Hs.Tbl.former(T0))
  +e1 = P.cp.u32_is_eq_ok(Hp.Fd(1n, m, ct), Hs.Tbl.mask(T0), K.bool.and_l(A1, A2, K.bool.and_l(A1 && A2, A3, K.bool.and_l(A1 && A2 && A3, A4, tbl))))
  +eT : {Hp.Fd(1n, m1, U32.add(Mc.I.table(), Hp.Tg(m1, s))) == Hs.Tbl.mask(T0) : U32} =
    Equal.trans(U32, Hp.Fd(1n, m1, U32.add(Mc.I.table(), Hp.Tg(m1, s))), Hp.Fd(1n, m1, ct), Hs.Tbl.mask(T0),
      Equal.cong(U32, U32, w => Hp.Fd(1n, m1, U32.add(Mc.I.table(), w)), Hp.Tg(m1, s), T0, eTg),
      Equal.trans(U32, Hp.Fd(1n, m1, ct), Hp.Fd(1n, m, ct), Hs.Tbl.mask(T0), lp.p.f1(m, n, k, ct), e1))
  +HD = lp.Hd(m0, s, Hs.Tbl.mask(T0))
  +CL = lp.p.CL(m, n, k, s)
  +eC : {Cr.Cir.Cells.get(M3, nc) == CL : Cr.Cir.Cell} = lp.p.g3c(m, n, k, s, nc, hnc)
  +eHDR : {Hp.Fd(0n, M3, nc) == lp.p.HDR(m, n, k, s) : U32} =
    Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(0n, w), Cr.Cir.Cells.get(M3, nc), CL, eC)
  +eH : {Hp.Fd(0n, M3, nc) == HD : U32} = Equal.trans(U32, Hp.Fd(0n, M3, nc), lp.p.HDR(m, n, k, s), HD, eHDR, lp.p.hdr_eq(m, n, k, s, m0, eF, eT))
  +hnsc : {Hp.Fl(M3, nc, Mc.F.static()) == False{} : Bool} =
    Equal.trans(Bool, Hp.Fl(M3, nc, Mc.F.static()), U32.is_ne(U32.and(lp.p.HDR(m, n, k, s), Mc.F.static()), 0), False{},
      Equal.cong(U32, Bool, w => U32.is_ne(U32.and(w, Mc.F.static()), 0), Hp.Fd(0n, M3, nc), lp.p.HDR(m, n, k, s), eHDR),
      lp.p.pns(Hp.Fd(0n, m1, s), Hp.Fd(1n, m1, U32.add(Mc.I.table(), Hp.Tg(m1, s)))))
  +hroomS : {Hp.Room(x, lp.Sv(e, M2, fr2, nx2, pg2), Con{nc, L}) == True{} : Bool} =
    (%he : {Hp.Room(x, P.cp.with_regs(_, Lg.St.regs(lp.st0(e))), Con{nc, L}) == True{} : Bool}; hroom2)
  +hstatS : {Nat.is_le(R.Stat(lp.Sv(e, M2, fr2, nx2, pg2)), R.Stat(lp.Sv(e, m1, fr, nx, pg))) == True{} : Bool} =
    (%he : {Nat.is_le(R.Stat(_), R.Stat(lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg))) == True{} : Bool}; hstat)
  +hrt0 = lp.p.rtnc(e, m, hgd, nc, hl0c, hlt, hle)
  +hgi3 = lp.p.gi3(e, m, fr, nx, pg, fr2, nx2, pg2, nw, n, k, s, nc, hgi, hn, hk, hnb, htd, hkf, hmb, hcn, eH, hnsc, hroomS, hfresh, hle,
    hnx, hhw, hstatS, lp.p.bmx(e, P, nw, rsv, hbud), hrt0)
  +hfin = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), n), U32.is_lt(n, Lg.St.next(sv)), P.cp.room_mem_own(x, sv, L, n, hroom, hn))
  +hl0n = lp.p.nl0(nw, lp.croot(e), L0, n, nd, hnl)
  +cell3 = Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(M2, n), nc)
  +hgd3 = lp.p.gd_put(e, M2, n, cell3,
    lp.p.gd_put(e, m1, nc, CL, lp.p.gd_m1(e, m, fr, nx, pg, nw, n, k, hgi, hgd, hn, hnl), hlt, hle, hl0c),
    hlt, hfin, hl0n)
  +hmk = lp.p.hmk(e, g, P, s, cjk, m1, eF, hsrc, h1, h2)
  +hf1 : {Hp.Fd(1n, M3, nc) == n : U32} = Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(1n, w), Cr.Cir.Cells.get(M3, nc), CL, eC)
  +E23 = lp.p.f23s(e, g, P, s, cjk, m, hgd, hsrc, hin)
  +U0 = {lp.p.U2{Hp.Fd(2n, m, s), Hp.Fd(3n, m, s)} : lp.p.U2}
  +U1 = {lp.p.U2{Hp.Fd(2n, m0, s), Hp.Fd(3n, m0, s)} : lp.p.U2}
  +gs = lp.p.get_ne(m, n, k, s, hns)
  +hf2 : {Hp.Fd(2n, M3, nc) == Hp.Fd(2n, m0, s) : U32} = Equal.trans(U32, Hp.Fd(2n, M3, nc), Hp.Fd(2n, m1, s), Hp.Fd(2n, m0, s),
    Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(2n, w), Cr.Cir.Cells.get(M3, nc), CL, eC),
    Equal.trans(U32, Hp.Fd(2n, m1, s), Hp.Fd(2n, m, s), Hp.Fd(2n, m0, s),
      Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(2n, w), Cr.Cir.Cells.get(m1, s), Cr.Cir.Cells.get(m, s), gs),
      Equal.cong(lp.p.U2, U32, lp.p.u2a, U0, U1, E23)))
  +hf3 : {Hp.Fd(3n, M3, nc) == Hp.Fd(3n, m0, s) : U32} = Equal.trans(U32, Hp.Fd(3n, M3, nc), Hp.Fd(3n, m1, s), Hp.Fd(3n, m0, s),
    Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(3n, w), Cr.Cir.Cells.get(M3, nc), CL, eC),
    Equal.trans(U32, Hp.Fd(3n, m1, s), Hp.Fd(3n, m, s), Hp.Fd(3n, m0, s),
      Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(3n, w), Cr.Cir.Cells.get(m1, s), Cr.Cir.Cells.get(m, s), gs),
      Equal.cong(lp.p.U2, U32, lp.p.u2b, U0, U1, E23)))
  +H = U32.sub(Hp.Fd(0n, m, n), lp.tb(k))
  +eA : {U32.and(H, 63) == Hp.Tg(m, n) : U32} = Equal.trans(U32, U32.and(H, 63), U32.and(Hp.Fd(0n, m1, n), 63), U32.and(Hp.Fd(0n, m, n), 63),
    Equal.cong(U32, U32, w => U32.and(w, 63), H, Hp.Fd(0n, m1, n), Equal.sym(U32, Hp.Fd(0n, m1, n), H, lp.p.f0n(m, n, k))),
    lp.p.f0c(m, n, k, n, 63, hb, lp.k23(k, hk, kk => {U32.and(U32.not(lp.tb(kk)), 63) == 63 : U32}, {==}, {==})))
  +htgH : {U32.is_lt(U32.and(H, 63), 25) == True{} : Bool} = (%Equal.sym(U32, U32.and(H, 63), Hp.Tg(m, n), eA) : {U32.is_lt(_, 25) == True{} : Bool}; htg)
  hpb = lp.p.pbp(e, n, cjk, cj, nw, M3, H, hn, lp.p.f30(m, n, k, s, nc, hk, hcn), htgH, hbl)
  +LN = lp.LN(e, nw)
  kt : lp.KT(funcs, e, g, P, nc, n, cjk, cj, M3, nw, rsv) = +m2 => +fr3 => +nx3 => +pg3 => +Ns => +b5 => +b7 => +b8 => +b9 => +b11 => +b12 => +b13 =>
    +hgi2 => +hgd2 => +hfr => +hout2 => +hf1s => +hw => +hcv => +hbud2 => (
      +ns1 : List<&2, U32> = List.append(&2, U32, Ns, Con{nc, Nil{}})
      +ea = lp.app_assoc(Ns, Con{nc, Nil{}}, nw)
      +hgi2b : {lp.GI(e, m2, fr3, nx3, pg3, List.append(&2, U32, ns1, nw)) == True{} : Bool} =
        (%Equal.sym(List<&2, U32>, List.append(&2, U32, ns1, nw), List.append(&2, U32, Ns, Con{nc, nw}), ea) :
          {lp.GI(e, m2, fr3, nx3, pg3, _) == True{} : Bool}; hgi2)
      +hbud2b : {Nat.is_le(Nat.add(List.length(&2, U32, List.append(&2, U32, ns1, nw)), rsv), P.cp.tcells(lp.t(e))) == True{} : Bool} =
        (%Equal.sym(List<&2, U32>, List.append(&2, U32, ns1, nw), List.append(&2, U32, Ns, Con{nc, nw}), ea) :
          {Nat.is_le(Nat.add(List.length(&2, U32, _), rsv), P.cp.tcells(lp.t(e))) == True{} : Bool}; hbud2)
      +hla2 : {K.Mem(List.append(&2, U32, A, Con{n, B}), nc) == False{} : Bool} = (%hla : {K.Mem(_, nc) == False{} : Bool}; hfresh)
      +hnd2 : {Hp.V.nodup(List.append(&2, U32, A, Con{n, B})) == True{} : Bool} = (%hla : {Hp.V.nodup(_) == True{} : Bool}; nd)
      +hfr2 : {Hp.Agree(List.append(&2, U32, A, Con{n, B}), M3, m2) == True{} : Bool} = (%hla : {Hp.Agree(_, M3, m2) == True{} : Bool}; hfr)
      +cell1 = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, n), U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))
      +hAn = lp.p.nA(A, n, B, hnd2)
      +hBn = lp.p.nB(A, n, B, hnd2)
      +hAc = lp.p.nmL(A, Con{n, B}, nc, hla2)
      +hBc = P.cp.or_fr(U32.is_eq(n, nc), K.Mem(B, nc), lp.p.nmR(A, Con{n, B}, nc, hla2))
      +hA3 = Hp.agree.trans(A, m, M2, M3,
        Hp.agree.trans(A, m, m1, M2, Hp.agree.put(A, m, n, cell1, hAn), Hp.agree.put(A, m1, nc, CL, hAc)),
        Hp.agree.put(A, M2, n, cell3, hAn))
      +hB3 = Hp.agree.trans(B, m, M2, M3,
        Hp.agree.trans(B, m, m1, M2, Hp.agree.put(B, m, n, cell1, hBn), Hp.agree.put(B, m1, nc, CL, hBc)),
        Hp.agree.put(B, M2, n, cell3, hBn))
      +hA = Hp.agree.trans(A, m, M3, m2, hA3, PR.pr.agree_app_l(A, Con{n, B}, M3, m2, hfr2))
      +hBnB = PR.pr.agree_app_r(A, Con{n, B}, M3, m2, hfr2)
      +hB = Hp.agree.trans(B, m, M3, m2, hB3, K.bool.and_r(Hp.V.same(M3, m2, n), Hp.Agree(B, M3, m2), hBnB))
      +hf1s3 = P.cp.same_f1_trans(LN, m, M3, m2, lp.p.sf13(LN, m, n, k, s, nc, hk, lp.p.nln2(e, nw, nc, hfresh)), hf1s)
      +hsm = P.cp.agree_mem(L, M3, m2, n, hfr, hn)
      +h0 = Equal.trans(U32, Hp.Fd(0n, m2, n), Hp.Fd(0n, M3, n), H, HpV.agree.same.f0(M3, m2, n, hsm), lp.p.f30(m, n, k, s, nc, hk, hcn))
      +hk2 = Equal.trans(U32, Hp.Fd(k, m2, n), Hp.Fd(k, M3, n), nc, lp.p.agk(M3, m2, n, k, hk, hsm), lp.p.f3k(m, n, k, s, nc, hk, hcn))
      +hko = Equal.trans(U32, Hp.Fd(lp.ko(k), m2, n), Hp.Fd(lp.ko(k), M3, n), Hp.Fd(lp.ko(k), m, n),
        lp.p.agko(M3, m2, n, k, hk, hsm), lp.p.f3ko(m, n, k, s, nc, hk, hcn))
      +CS = Hp.V.cells(Nat.add(g, lp.N0(e)), m2, nc)
      +hw2 = lp.p.aw_sw(CS, e, Ns, nc, hw)
      +hcv2 = lp.p.sub_sw(Ns, nc, CS, K.bool.and_l(K.Mem(CS, nc), HpC.cnt.sub(Ns, CS), hcv), K.bool.and_r(K.Mem(CS, nc), HpC.cnt.sub(Ns, CS), hcv))
      kf(m2, fr3, nx3, pg3, ns1, nc, b5, b7, b8, b9, b11, b12, b13, hgi2b, hgd2, hA, hB, hf1s3, h0, hk2, hko, hout2, hw2, hcv2, hbud2b))
  +hfS = K.bool.and_r(Hp.Part(x, lp.Sv(e, M2, fr2, nx2, pg2), Con{nc, L}), Hp.Fix(x, lp.Sv(e, M2, fr2, nx2, pg2)), hroomS)
  +hi = P.cp.fix_is_cell_own(x, lp.Sv(e, M2, fr2, nx2, pg2), n, hfS,
    P.cp.room_mem_own(x, lp.Sv(e, M2, fr2, nx2, pg2), Con{nc, L}, n, hroomS, K.bool.or_r(U32.is_eq(nc, n), K.Mem(L, n), hn)))
  +S3 = Lg.St.store(S2, k, n, nc)
  +S4 = Lg.St.set(S3, 4n, nc)
  +S5 = Lg.St.set(S4, 6n, U32.from_nat(cjk))
  %Equal.sym(Cr.Cir.State, st2, S2, he) :
    Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.put(8n, 7n, Mc.M.g(13n)), Mc.M.set(4n, Mc.M.g(13n)), Mc.M.set(6n, Mc.M.g(9n))]), _, lp.b(e), x => lp.TW(funcs, e, x), Lg.No)
  lp.p.tput_seq(funcs, Mc.M.g(13n), Mc.M.do([Mc.M.set(4n, Mc.M.g(13n)), Mc.M.set(6n, Mc.M.g(9n))]), S2, lp.b(e), x => lp.TW(funcs, e, x), Lg.No, k, hk, n, nc, {==}, {==}, {==}, hi,
    lp.p.tset_seq(funcs, 4n, Mc.M.g(13n), Mc.M.do([Mc.M.set(6n, Mc.M.g(9n))]), S3, lp.b(e), x => lp.TW(funcs, e, x), Lg.No, nc, {==}, {==},
      lp.p.tset_seq(funcs, 6n, Mc.M.g(9n), Cr.Cir.Stmt.nop{}, S4, lp.b(e), x => lp.TW(funcs, e, x), Lg.No, U32.from_nat(cjk), {==}, {==},
        lp.p.tnop(funcs, S5, lp.b(e), x => lp.TW(funcs, e, x), Lg.No,
          ih(P, s, nc, n, cjk, cj, M3, fr2, nx2, pg2, nw, rsv, s, U32.from_nat(k), n, U32.from_nat(cjk), a11, a12, nc,
            hgi3, hgd3, hsrc, hmk, hin, hds, eH, hf1, hf2, hf3, hn, hpb, hcj, hbud, kt)))))

# any other node: a new BUILD cell, and the loop goes down into it
def lp.p.c_push(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat, ih: lp.NT(funcs, e, g),
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  kf: lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv),
  +hcs: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool},
  +h1: {U32.is_lt(Hp.Fv(lp.m1(m, n, k), s), Mc.F.fv_max()) && U32.is_le(Hp.Fv(lp.m1(m, n, k), s), U32.from_nat(cjk)) == False{} : Bool},
  +h2: {U32.is_eq(Hp.Tg(lp.m1(m, n, k), s), Mc.T.var()) == False{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.do([
        Cr.Cir.Stmt.make{13n,
          Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(5n)), Mc.M.c(255)), Mc.M.c(Mc.F.build())), Mc.M.shl(Mc.M.entry(1n, Mc.M.g(5n)), Mc.M.c(13))),
          Mc.M.g(4n), Mc.M.f(2n, Mc.M.g(5n)), Mc.M.f(3n, Mc.M.g(5n))},
        Mc.M.put(8n, 7n, Mc.M.g(13n)),
        Mc.M.set(4n, Mc.M.g(13n)),
        Mc.M.set(6n, Mc.M.g(9n))]), lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg), lp.b(e),
    x => lp.TW(funcs, e, x), Lg.No):
  +Sp = lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg)
  +m1 = lp.m1(m, n, k)
  +g5 = Mc.M.g(5n)
  +ef0 = P.cp.eval_field(True{}, 0n, g5, Sp, s, {==}, hcs)
  +tcs = U32.add(Mc.I.table(), Hp.Tg(lp.m1(m, n, k), s))
  +ea = P.cp.eval_op(True{}, Cr.Cir.Op.add{}, Mc.M.c(Mc.I.table()), Mc.M.tag(g5), Sp, Mc.I.table(), Hp.Tg(m1, s), {==},
    P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, g5), Mc.M.c(63), Sp, Hp.Fd(0n, m1, s), 63, ef0, {==}))
  +een = P.cp.eval_field(True{}, 1n, Mc.M.add(Mc.M.c(Mc.I.table()), Mc.M.tag(g5)), Sp, tcs, ea, lp.p.tbls(funcs, e, g, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud, hcs, h1, h2))
  +eA = P.cp.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.and(Mc.M.f(0n, g5), Mc.M.c(255)), Mc.M.c(Mc.F.build()), Sp,
    U32.and(Hp.Fd(0n, m1, s), 255), Mc.F.build(),
    P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, g5), Mc.M.c(255), Sp, Hp.Fd(0n, m1, s), 255, ef0, {==}), {==})
  +eB = P.cp.eval_op(True{}, Cr.Cir.Op.shl{}, Mc.M.entry(1n, g5), Mc.M.c(13), Sp, Hp.Fd(1n, m1, tcs), 13, een, {==})
  +h0 = P.cp.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.or(Mc.M.and(Mc.M.f(0n, g5), Mc.M.c(255)), Mc.M.c(Mc.F.build())),
    Mc.M.shl(Mc.M.entry(1n, g5), Mc.M.c(13)), Sp,
    U32.or(U32.and(Hp.Fd(0n, m1, s), 255), Mc.F.build()), U32.shln(Hp.Fd(1n, m1, tcs), U32.to_nat(U32.and(13, 31))), eA, eB)
  lp.p.tmake_seq(funcs, 13n, Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(5n)), Mc.M.c(255)), Mc.M.c(Mc.F.build())), Mc.M.shl(Mc.M.entry(1n, Mc.M.g(5n)), Mc.M.c(13))), Mc.M.g(4n), Mc.M.f(2n, g5), Mc.M.f(3n, g5), Mc.M.do([Mc.M.put(8n, 7n, Mc.M.g(13n)), Mc.M.set(4n, Mc.M.g(13n)), Mc.M.set(6n, Mc.M.g(9n))]),
    lp.x(e), Sp, Lg.St.regs(lp.st0(e)), lp.LA(e, nw), lp.b(e), x => lp.TW(funcs, e, x), Lg.No,
    U32.or(U32.or(U32.and(Hp.Fd(0n, lp.m1(m, n, k), s), 255), Mc.F.build()), U32.shln(Hp.Fd(1n, lp.m1(m, n, k), U32.add(Mc.I.table(), Hp.Tg(lp.m1(m, n, k), s))), U32.to_nat(U32.and(13, 31)))), n, Hp.Fd(2n, m1, s), Hp.Fd(3n, m1, s), h0, {==},
    P.cp.eval_field(True{}, 2n, g5, Sp, s, {==}, hcs), P.cp.eval_field(True{}, 3n, g5, Sp, s, {==}, hcs), {==},
    lp.p.room1(funcs, e, g, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud), lp.p.pns(Hp.Fd(0n, m1, s), Hp.Fd(1n, m1, tcs)), lp.p.bud1(funcs, e, g, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud),
    st2 => nc => hregs => hcells => hroom2 => hfresh => hown => hagr => hnx => hhw => hstat => hfix => hout => houtn => hnc => hfree2 => hnext2 =>
      lp.p.k_push(funcs, e, g, ih, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud, kf, hcs, h1, h2, st2, nc, hregs, hcells, hroom2, hfresh, hown, hagr, hnx, hhw, hstat, hfix, hout, houtn, hnc, hfree2, hnext2))

# the mask of n's tag, from its header
def lp.p.hmb(+m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +n: U32, +s: U32, +td: U32, +hl: {U32.is_lt(td, 4) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(m0, s, td) : U32}, +b: U32,
  +hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m0, s)), b)) == False{} : Bool}) ->
  {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), b)) == False{} : Bool}:
  %Equal.sym(U32, Hp.Tg(m, n), Hp.Tg(m0, s), lp.etg(m0, m, n, s, td, hl, hhd)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), b)) == False{} : Bool}
  hz

# --- lp.p.fvp: helpers of lp.p.fv_poi ---

# the poison cell: a Var whose fv is 0, with one pointer to it
def lp.p.fvpCL(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32) -> Cr.Cir.Cell:
  Cr.Cir.Cell{Mc.T.var(), 1, 0, 0}

def lp.p.fvpm2c(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32) -> Cr.Cir.Cells:
  Cr.Cir.Cells.set(lp.m1(m, n, k), nc, lp.p.fvpCL(m, n, k, s))

def lp.p.fvpm3(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32) -> Cr.Cir.Cells:
  Cr.Cir.Cells.set(lp.p.fvpm2c(m, n, k, s, nc), n, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(lp.p.fvpm2c(m, n, k, s, nc), n), nc))

def lp.p.fvpg3o(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +z: U32,
  +hzn: {U32.is_eq(n, z) == False{} : Bool}, +hzc: {U32.is_eq(nc, z) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(lp.p.fvpm3(m, n, k, s, nc), z) == Cr.Cir.Cells.get(m, z) : Cr.Cir.Cell}:
  +M2 = lp.p.fvpm2c(m, n, k, s, nc)
  +m1 = lp.m1(m, n, k)
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(lp.p.fvpm3(m, n, k, s, nc), z), Cr.Cir.Cells.get(M2, z), Cr.Cir.Cells.get(m, z),
    PR.pr.cells_get_set_ne(M2, n, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(M2, n), nc), z, hzn),
    Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(M2, z), Cr.Cir.Cells.get(m1, z), Cr.Cir.Cells.get(m, z),
      PR.pr.cells_get_set_ne(m1, nc, lp.p.fvpCL(m, n, k, s), z, hzc), lp.p.get_ne(m, n, k, z, hzn)))

def lp.p.fvpg3c(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +hnc: {U32.is_eq(n, nc) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(lp.p.fvpm3(m, n, k, s, nc), nc) == lp.p.fvpCL(m, n, k, s) : Cr.Cir.Cell}:
  +M2 = lp.p.fvpm2c(m, n, k, s, nc)
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(lp.p.fvpm3(m, n, k, s, nc), nc), Cr.Cir.Cells.get(M2, nc), lp.p.fvpCL(m, n, k, s),
    PR.pr.cells_get_set_ne(M2, n, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(M2, n), nc), nc, hnc),
    PR.pr.cells_get_set_same(lp.m1(m, n, k), nc, lp.p.fvpCL(m, n, k, s)))

def lp.p.fvpf3n(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32,
  +hk3: {Nat.is_le(k, 3n) == True{} : Bool}, +hcn: {U32.is_eq(nc, n) == False{} : Bool},
  +j: Nat, +hj: {Nat.is_le(j, 3n) == True{} : Bool}) ->
  {Hp.Fd(j, lp.p.fvpm3(m, n, k, s, nc), n) == Bool.pick(U32, Nat.is_eq(k, j), nc, Hp.Fd(j, lp.m1(m, n, k), n)) : U32}:
  +M2 = lp.p.fvpm2c(m, n, k, s, nc)
  +m1 = lp.m1(m, n, k)
  +c3 = Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(M2, n), nc)
  +c1 = Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m1, n), nc)
  Equal.trans(U32, Cr.Cir.Cell.get(j, Cr.Cir.Cells.get(lp.p.fvpm3(m, n, k, s, nc), n)), Cr.Cir.Cell.get(j, c1),
    Bool.pick(U32, Nat.is_eq(k, j), nc, Hp.Fd(j, m1, n)),
    Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(j, w), Cr.Cir.Cells.get(lp.p.fvpm3(m, n, k, s, nc), n), c1,
      Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(lp.p.fvpm3(m, n, k, s, nc), n), c3, c1, PR.pr.cells_get_set_same(M2, n, c3),
        Equal.cong(Cr.Cir.Cell, Cr.Cir.Cell, w => Cr.Cir.Cell.set(k, w, nc), Cr.Cir.Cells.get(M2, n), Cr.Cir.Cells.get(m1, n),
          PR.pr.cells_get_set_ne(m1, nc, lp.p.fvpCL(m, n, k, s), n, hcn)))),
    Lg.cell.get_set(k, Cr.Cir.Cells.get(m1, n), nc, j, hk3, hj))

def lp.p.fvpf3k(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +hcn: {U32.is_eq(nc, n) == False{} : Bool}) ->
  {Hp.Fd(k, lp.p.fvpm3(m, n, k, s, nc), n) == nc : U32}:
  lp.k23(k, hk, kk => {Hp.Fd(kk, lp.p.fvpm3(m, n, kk, s, nc), n) == nc : U32},
    lp.p.fvpf3n(m, n, 2n, s, nc, {==}, hcn, 2n, {==}), lp.p.fvpf3n(m, n, 3n, s, nc, {==}, hcn, 3n, {==}))

def lp.p.fvpf3ko(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +hcn: {U32.is_eq(nc, n) == False{} : Bool}) ->
  {Hp.Fd(lp.ko(k), lp.p.fvpm3(m, n, k, s, nc), n) == Hp.Fd(lp.ko(k), m, n) : U32}:
  lp.k23(k, hk, kk => {Hp.Fd(lp.ko(kk), lp.p.fvpm3(m, n, kk, s, nc), n) == Hp.Fd(lp.ko(kk), m, n) : U32},
    Equal.trans(U32, Hp.Fd(3n, lp.p.fvpm3(m, n, 2n, s, nc), n), Hp.Fd(3n, lp.m1(m, n, 2n), n), Hp.Fd(3n, m, n),
      lp.p.fvpf3n(m, n, 2n, s, nc, {==}, hcn, 3n, {==}), lp.p.f_m1(m, n, 2n, 3n, {==}, {==})),
    Equal.trans(U32, Hp.Fd(2n, lp.p.fvpm3(m, n, 3n, s, nc), n), Hp.Fd(2n, lp.m1(m, n, 3n), n), Hp.Fd(2n, m, n),
      lp.p.fvpf3n(m, n, 3n, s, nc, {==}, hcn, 2n, {==}), lp.p.f_m1(m, n, 3n, 2n, {==}, {==})))

def lp.p.fvpf30(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +hcn: {U32.is_eq(nc, n) == False{} : Bool}) ->
  {Hp.Fd(0n, lp.p.fvpm3(m, n, k, s, nc), n) == U32.sub(Hp.Fd(0n, m, n), lp.tb(k)) : U32}:
  lp.k23(k, hk, kk => {Hp.Fd(0n, lp.p.fvpm3(m, n, kk, s, nc), n) == U32.sub(Hp.Fd(0n, m, n), lp.tb(kk)) : U32},
    Equal.trans(U32, Hp.Fd(0n, lp.p.fvpm3(m, n, 2n, s, nc), n), Hp.Fd(0n, lp.m1(m, n, 2n), n), U32.sub(Hp.Fd(0n, m, n), lp.tb(2n)),
      lp.p.fvpf3n(m, n, 2n, s, nc, {==}, hcn, 0n, {==}), lp.p.f0n(m, n, 2n)),
    Equal.trans(U32, Hp.Fd(0n, lp.p.fvpm3(m, n, 3n, s, nc), n), Hp.Fd(0n, lp.m1(m, n, 3n), n), U32.sub(Hp.Fd(0n, m, n), lp.tb(3n)),
      lp.p.fvpf3n(m, n, 3n, s, nc, {==}, hcn, 0n, {==}), lp.p.f0n(m, n, 3n)))

def lp.p.fvpf13(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +z: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +hzc: {U32.is_eq(nc, z) == False{} : Bool}) ->
  {Hp.Fd(1n, lp.p.fvpm3(m, n, k, s, nc), z) == Hp.Fd(1n, m, z) : U32}:
  +M3 = lp.p.fvpm3(m, n, k, s, nc)
  +hk3 = lp.k23(k, hk, kk => {Nat.is_le(kk, 3n) == True{} : Bool}, {==}, {==})
  +hk1 = lp.k23(k, hk, kk => {Nat.is_eq(kk, 1n) == False{} : Bool}, {==}, {==})
  K.bool.case(U32.is_eq(n, z), {Hp.Fd(1n, M3, z) == Hp.Fd(1n, m, z) : U32},
    heq => (
      +hcn : {U32.is_eq(nc, n) == False{} : Bool} = (%Equal.sym(U32, n, z, P.cp.u32_is_eq_ok(n, z, heq)) : {U32.is_eq(nc, _) == False{} : Bool}; hzc)
      %P.cp.u32_is_eq_ok(n, z, heq) : {Hp.Fd(1n, M3, _) == Hp.Fd(1n, m, _) : U32}
      Equal.trans(U32, Hp.Fd(1n, M3, n), Bool.pick(U32, Nat.is_eq(k, 1n), nc, Hp.Fd(1n, lp.m1(m, n, k), n)), Hp.Fd(1n, m, n),
        lp.p.fvpf3n(m, n, k, s, nc, hk3, hcn, 1n, {==}),
        (%Equal.sym(Bool, Nat.is_eq(k, 1n), False{}, hk1) : {Bool.pick(U32, _, nc, Hp.Fd(1n, lp.m1(m, n, k), n)) == Hp.Fd(1n, m, n) : U32};
          lp.p.f1(m, n, k, n)))),
    hne => Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(1n, w), Cr.Cir.Cells.get(M3, z), Cr.Cir.Cells.get(m, z),
      lp.p.fvpg3o(m, n, k, s, nc, z, hne, hzc)))

def lp.p.fvpsf13(ns: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +hnm: {K.Mem(ns, nc) == False{} : Bool}) ->
  P.cp.SameF1(ns, m, lp.p.fvpm3(m, n, k, s, nc)):
  match ns:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      +M3 = lp.p.fvpm3(m, n, k, s, nc)
      +hzc = P.cp.u32_is_eq_sym_f(z, nc, P.cp.or_fl(U32.is_eq(z, nc), K.Mem(rest, nc), hnm))
      +hr = P.cp.or_fr(U32.is_eq(z, nc), K.Mem(rest, nc), hnm)
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, M3, z), Hp.Fd(1n, m, z)), P.cp.same_f1(rest, m, M3),
        (%Equal.sym(U32, Hp.Fd(1n, M3, z), Hp.Fd(1n, m, z), lp.p.fvpf13(m, n, k, s, nc, z, hk, hzc)) :
          {U32.is_eq(_, Hp.Fd(1n, m, z)) == True{} : Bool}; HpV.agree.u32.eq.refl(Hp.Fd(1n, m, z))),
        lp.p.fvpsf13(rest, m, n, k, s, nc, hk, hr))

def lp.p.fvpe32(+m: Cr.Cir.Cells, +n: U32, +s: U32, +nc: U32,
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(2n) : U32},
  +hb: {U32.and(Hp.Fd(0n, m, n), 8192) == 8192 : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 1)) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool}) ->
  {Hp.Ptrs(lp.p.fvpm3(m, n, 2n, s, nc), n) == Con{nc, Hp.Ptrs(m, n)} : List<&2, U32>}:
  +em = Equal.cong(U32, U32, w => lp.p.VMh(w), Hp.Fd(0n, lp.p.fvpm3(m, n, 2n, s, nc), n), Hp.Fd(0n, lp.m1(m, n, 2n), n),
    lp.p.fvpf3n(m, n, 2n, s, nc, {==}, hcn, 0n, {==}))
  %Equal.sym(U32, Hp.V.mask(lp.p.fvpm3(m, n, 2n, s, nc), n), Hp.V.mask(lp.m1(m, n, 2n), n), em) :
    {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, lp.p.fvpm3(m, n, 2n, s, nc), n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, lp.p.fvpm3(m, n, 2n, s, nc), n), [])) == Con{nc, Hp.Ptrs(m, n)} : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(2n, lp.p.fvpm3(m, n, 2n, s, nc), n), nc, lp.p.fvpf3n(m, n, 2n, s, nc, {==}, hcn, 2n, {==})) :
    {Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 1), _, Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 2), Hp.Fd(3n, lp.p.fvpm3(m, n, 2n, s, nc), n), [])) == Con{nc, Hp.Ptrs(m, n)} : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(3n, lp.p.fvpm3(m, n, 2n, s, nc), n), Hp.Fd(3n, lp.m1(m, n, 2n), n), lp.p.fvpf3n(m, n, 2n, s, nc, {==}, hcn, 3n, {==})) :
    {Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 1), nc, Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 2n), n), 2), _, [])) == Con{nc, Hp.Ptrs(m, n)} : List<&2, U32>}
  lp.p.ps2n(m, n, nc, hnb, htd, hkf, hb, hmb)

def lp.p.fvpe33(+m: Cr.Cir.Cells, +n: U32, +s: U32, +nc: U32,
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(3n) : U32},
  +hb: {U32.and(Hp.Fd(0n, m, n), 16384) == 16384 : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), 2)) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool}) ->
  {lp.p.L2{Hp.Ptrs(lp.p.fvpm3(m, n, 3n, s, nc), n), Hp.Ptrs(m, n)} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [nc]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}:
  +em = Equal.cong(U32, U32, w => lp.p.VMh(w), Hp.Fd(0n, lp.p.fvpm3(m, n, 3n, s, nc), n), Hp.Fd(0n, lp.m1(m, n, 3n), n),
    lp.p.fvpf3n(m, n, 3n, s, nc, {==}, hcn, 0n, {==}))
  %Equal.sym(U32, Hp.V.mask(lp.p.fvpm3(m, n, 3n, s, nc), n), Hp.V.mask(lp.m1(m, n, 3n), n), em) :
    {lp.p.L2{Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, lp.p.fvpm3(m, n, 3n, s, nc), n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, lp.p.fvpm3(m, n, 3n, s, nc), n), [])), Hp.Ptrs(m, n)} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [nc]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}
  %Equal.sym(U32, Hp.Fd(2n, lp.p.fvpm3(m, n, 3n, s, nc), n), Hp.Fd(2n, lp.m1(m, n, 3n), n), lp.p.fvpf3n(m, n, 3n, s, nc, {==}, hcn, 2n, {==})) :
    {lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 1), _, Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 2), Hp.Fd(3n, lp.p.fvpm3(m, n, 3n, s, nc), n), [])), Hp.Ptrs(m, n)} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [nc]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}
  %Equal.sym(U32, Hp.Fd(3n, lp.p.fvpm3(m, n, 3n, s, nc), n), nc, lp.p.fvpf3n(m, n, 3n, s, nc, {==}, hcn, 3n, {==})) :
    {lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 1), Hp.Fd(2n, lp.m1(m, n, 3n), n), Hp.V.opt(U32.and(Hp.V.mask(lp.m1(m, n, 3n), n), 2), _, [])), Hp.Ptrs(m, n)} == lp.p.L2{Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [nc]), Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), [])} : lp.p.L2}
  lp.p.ps3n(m, n, nc, hnb, htd, hkf, hb, hmb)

def lp.p.fvpocc3(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +q: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool}) ->
  {Hp.V.occ(Hp.Ptrs(lp.p.fvpm3(m, n, k, s, nc), n), q) == Nat.add(Hp.V.occ(Hp.Ptrs(m, n), q), Bool.pick(Nat, U32.is_eq(nc, q), 1n, 0n)) : Nat}:
  +T = Hs.Tbl.mask(Hp.Tg(m, n))
  +M = Hp.V.mask(m, n)
  +F2 = Hp.Fd(2n, m, n)
  +d = Bool.pick(Nat, U32.is_eq(nc, q), 1n, 0n)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  lp.k23(k, hk, kk => {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(kk) : U32} -> {U32.and(Hp.Fd(0n, m, n), lp.tb(kk)) == lp.tb(kk) : U32} -> {U32.is_zero(U32.and(T, Hp.V.bit(kk))) == False{} : Bool} ->
      {Hp.V.occ(Hp.Ptrs(lp.p.fvpm3(m, n, kk, s, nc), n), q) == Nat.add(Hp.V.occ(Hp.Ptrs(m, n), q), d) : Nat},
    hk2 => hb2 => hm2 => (
      +e = lp.p.fvpe32(m, n, s, nc, hnb, htd, hk2, hb2, hm2, hcn)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(lp.p.fvpm3(m, n, 2n, s, nc), n), Con{nc, Hp.Ptrs(m, n)}, e) :
        {Hp.V.occ(_, q) == Nat.add(Hp.V.occ(Hp.Ptrs(m, n), q), d) : Nat}
      PR.pr.nat_add_comm(d, Hp.V.occ(Hp.Ptrs(m, n), q))),
    hk3 => hb3 => hm3 => (
      +E = lp.p.fvpe33(m, n, s, nc, hnb, htd, hk3, hb3, hm3, hcn)
      +L1 = {lp.p.L2{Hp.Ptrs(lp.p.fvpm3(m, n, 3n, s, nc), n), Hp.Ptrs(m, n)} : lp.p.L2}
      +L2v = {lp.p.L2{Hp.V.opt(U32.and(M, 1), F2, [nc]), Hp.V.opt(U32.and(M, 1), F2, [])} : lp.p.L2}
      +ea = Equal.cong(lp.p.L2, List<&2, U32>, lp.p.l2a, L1, L2v, E)
      +eb = Equal.cong(lp.p.L2, List<&2, U32>, lp.p.l2b, L1, L2v, E)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(lp.p.fvpm3(m, n, 3n, s, nc), n), Hp.V.opt(U32.and(M, 1), F2, [nc]), ea) :
        {Hp.V.occ(_, q) == Nat.add(Hp.V.occ(Hp.Ptrs(m, n), q), d) : Nat}
      %Equal.sym(List<&2, U32>, Hp.Ptrs(m, n), Hp.V.opt(U32.and(M, 1), F2, []), eb) :
        {Hp.V.occ(Hp.V.opt(U32.and(M, 1), F2, [nc]), q) == Nat.add(Hp.V.occ(_, q), d) : Nat}
      lp.p.occ_pk(U32.is_zero(U32.and(M, 1)), F2, nc, q)))(hkf)(hb)(hmb)

def lp.p.fvprf3(+L: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +q: U32,
  +hnd: {Hp.V.nodup(L) == True{} : Bool}, +hm: {K.Mem(L, n) == True{} : Bool}, +hncL: {K.Mem(L, nc) == False{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool}) ->
  {Hp.V.refs(L, lp.p.fvpm3(m, n, k, s, nc), q) == Nat.add(Hp.V.refs(L, m, q), Bool.pick(Nat, U32.is_eq(nc, q), 1n, 0n)) : Nat}:
  +M3 = lp.p.fvpm3(m, n, k, s, nc)
  +M2 = lp.p.fvpm2c(m, n, k, s, nc)
  +m1 = lp.m1(m, n, k)
  +d = Bool.pick(Nat, U32.is_eq(nc, q), 1n, 0n)
  +rm = PR.pr.rm_u32(L, n)
  +hrc = Equal.trans(Bool, K.Mem(rm, nc), K.Mem(L, nc), False{}, PR.pr.rm_mem_ne(L, n, nc, P.cp.u32_is_eq_sym_f(nc, n, hcn)), hncL)
  +o1 = Hp.V.occ(Hp.Ptrs(M3, n), q)
  +o = Hp.V.occ(Hp.Ptrs(m, n), q)
  +R1 = Hp.V.refs(rm, M3, q)
  +R = Hp.V.refs(rm, m, q)
  +r1 = PR.pr.rm_refs(L, M3, n, q, hm)
  +r0 = PR.pr.rm_refs(L, m, n, q, hm)
  +rr = Equal.trans(Nat, R1, Hp.V.refs(rm, M2, q), R,
    PR.pr.put_refs_eq(rm, M2, M3, n, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(M2, n), nc), q, {==}, PR.pr.rm_not_mem(L, n, hnd)),
    Equal.trans(Nat, Hp.V.refs(rm, M2, q), Hp.V.refs(rm, m1, q), R,
      PR.pr.put_refs_eq(rm, m1, M2, nc, lp.p.fvpCL(m, n, k, s), q, {==}, hrc),
      PR.pr.put_refs_eq(rm, m, m1, n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, n), U32.sub(Hp.Fd(0n, m, n), lp.tb(k))), q, {==}, PR.pr.rm_not_mem(L, n, hnd))))
  +eo = lp.p.fvpocc3(m, n, k, s, nc, q, hk, hnb, htd, hkf, hmb, hcn)
  Equal.trans(Nat, Hp.V.refs(L, M3, q), Nat.add(o1, R1), Nat.add(Hp.V.refs(L, m, q), d), r1,
    Equal.trans(Nat, Nat.add(o1, R1), Nat.add(Nat.add(o, d), R), Nat.add(Hp.V.refs(L, m, q), d),
      Equal.trans(Nat, Nat.add(o1, R1), Nat.add(Nat.add(o, d), R1), Nat.add(Nat.add(o, d), R),
        Equal.cong(Nat, Nat, y => Nat.add(y, R1), o1, Nat.add(o, d), eo),
        Equal.cong(Nat, Nat, y => Nat.add(Nat.add(o, d), y), R1, R, rr)),
      Equal.trans(Nat, Nat.add(Nat.add(o, d), R), Nat.add(Nat.add(o, R), d), Nat.add(Hp.V.refs(L, m, q), d),
        Equal.trans(Nat, Nat.add(Nat.add(o, d), R), Nat.add(o, Nat.add(d, R)), Nat.add(Nat.add(o, R), d),
          PR.pr.nat_add_assoc(o, d, R),
          Equal.trans(Nat, Nat.add(o, Nat.add(d, R)), Nat.add(o, Nat.add(R, d)), Nat.add(Nat.add(o, R), d),
            Equal.cong(Nat, Nat, y => Nat.add(o, y), Nat.add(d, R), Nat.add(R, d), PR.pr.nat_add_comm(d, R)),
            Equal.sym(Nat, Nat.add(Nat.add(o, R), d), Nat.add(o, Nat.add(R, d)), PR.pr.nat_add_assoc(o, R, d)))),
        Equal.cong(Nat, Nat, y => Nat.add(y, d), Nat.add(o, R), Hp.V.refs(L, m, q), Equal.sym(Nat, Hp.V.refs(L, m, q), Nat.add(o, R), r0)))))

def lp.p.fvpf03(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +z: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}, +hzc: {U32.is_eq(nc, z) == False{} : Bool}) ->
  {Hp.Fd(0n, lp.p.fvpm3(m, n, k, s, nc), z) == Hp.Fd(0n, lp.m1(m, n, k), z) : U32}:
  +M3 = lp.p.fvpm3(m, n, k, s, nc)
  +hk3 = lp.k23(k, hk, kk => {Nat.is_le(kk, 3n) == True{} : Bool}, {==}, {==})
  +hk0 = lp.k23(k, hk, kk => {Nat.is_eq(kk, 0n) == False{} : Bool}, {==}, {==})
  K.bool.case(U32.is_eq(n, z), {Hp.Fd(0n, M3, z) == Hp.Fd(0n, lp.m1(m, n, k), z) : U32},
    heq => (
      +hcn : {U32.is_eq(nc, n) == False{} : Bool} = (%Equal.sym(U32, n, z, P.cp.u32_is_eq_ok(n, z, heq)) : {U32.is_eq(nc, _) == False{} : Bool}; hzc)
      %P.cp.u32_is_eq_ok(n, z, heq) : {Hp.Fd(0n, M3, _) == Hp.Fd(0n, lp.m1(m, n, k), _) : U32}
      Equal.trans(U32, Hp.Fd(0n, M3, n), Bool.pick(U32, Nat.is_eq(k, 0n), nc, Hp.Fd(0n, lp.m1(m, n, k), n)), Hp.Fd(0n, lp.m1(m, n, k), n),
        lp.p.fvpf3n(m, n, k, s, nc, hk3, hcn, 0n, {==}),
        (%Equal.sym(Bool, Nat.is_eq(k, 0n), False{}, hk0) : {Bool.pick(U32, _, nc, Hp.Fd(0n, lp.m1(m, n, k), n)) == Hp.Fd(0n, lp.m1(m, n, k), n) : U32}; {==}))),
    hne => Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(0n, w), Cr.Cir.Cells.get(M3, z), Cr.Cir.Cells.get(lp.m1(m, n, k), z),
      Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(M3, z), Cr.Cir.Cells.get(m, z), Cr.Cir.Cells.get(lp.m1(m, n, k), z),
        lp.p.fvpg3o(m, n, k, s, nc, z, hne, hzc),
        Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(lp.m1(m, n, k), z), Cr.Cir.Cells.get(m, z), lp.p.get_ne(m, n, k, z, hne)))))

def lp.p.fvpcl3(+L: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +rs: List<&2, Hp.Rt>, +m0: Cr.Cir.Cells, +s0: U32, +z: U32,
  +hnd: {Hp.V.nodup(L) == True{} : Bool}, +hm: {K.Mem(L, n) == True{} : Bool}, +hncL: {K.Mem(L, nc) == False{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool},
  +eH: {Hp.Ptrs(lp.p.fvpm3(m, n, k, s, nc), nc) == [] : List<&2, U32>},
  +hzc: {U32.is_eq(nc, z) == False{} : Bool},
  +hc: {lp.p.cl(m, L, rs, z) == True{} : Bool}) ->
  {lp.p.cl(lp.p.fvpm3(m, n, k, s, nc), Con{nc, L}, rs, z) == True{} : Bool}:
  +M3 = lp.p.fvpm3(m, n, k, s, nc)
  +m1 = lp.m1(m, n, k)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  +e0 = lp.p.fvpf03(m, n, k, s, nc, z, hk, hzc)
  +ec = Equal.trans(Bool, Hp.V.counted(M3, z), Hp.V.counted(m1, z), Hp.V.counted(m, z),
    Equal.cong(U32, Bool, w => lp.p.ctf(U32.and(w, 63), U32.and(w, Mc.F.static()), U32.and(w, Mc.F.build())), Hp.Fd(0n, M3, z), Hp.Fd(0n, m1, z), e0),
    lp.p.ctd1(m, n, k, z, hk, hb))
  +eb = Equal.trans(Bool, Hp.Fl(M3, z, Mc.F.build()), Hp.Fl(m1, z, Mc.F.build()), Hp.Fl(m, z, Mc.F.build()),
    Equal.cong(U32, Bool, w => U32.is_ne(U32.and(w, Mc.F.build()), 0), Hp.Fd(0n, M3, z), Hp.Fd(0n, m1, z), e0),
    lp.p.bd1(m, n, k, z, hk, hb))
  +R = Hp.V.refs(L, M3, z)
  +r = Hp.V.refs(L, m, z)
  +er = Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(M3, nc), z), R), R, r,
    (%Equal.sym(List<&2, U32>, Hp.Ptrs(M3, nc), [], eH) : {Nat.add(Hp.V.occ(_, z), R) == R : Nat}; {==}),
    Equal.trans(Nat, R, Nat.add(r, Bool.pick(Nat, U32.is_eq(nc, z), 1n, 0n)), r,
      lp.p.fvprf3(L, m, n, k, s, nc, z, hnd, hm, hncL, hk, hnb, htd, hkf, hmb, hcn),
      (%Equal.sym(Bool, U32.is_eq(nc, z), False{}, hzc) : {Nat.add(r, Bool.pick(Nat, _, 1n, 0n)) == r : Nat}; N.add_zero(r))))
  Equal.trans(Bool, lp.p.cl(M3, Con{nc, L}, rs, z), lp.p.cl(m, L, rs, z), True{},
    lp.p.cl_eq(m, L, M3, Con{nc, L}, rs, z, ec, eb, lp.p.fvpf13(m, n, k, s, nc, z, hk, hzc), er), hc)

def lp.p.fvpcntb3(cs: List<&2, U32>, +L: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +rs: List<&2, Hp.Rt>, +m0: Cr.Cir.Cells, +s0: U32,
  +hnd: {Hp.V.nodup(L) == True{} : Bool}, +hm: {K.Mem(L, n) == True{} : Bool}, +hncL: {K.Mem(L, nc) == False{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool},
  +eH: {Hp.Ptrs(lp.p.fvpm3(m, n, k, s, nc), nc) == [] : List<&2, U32>},
  +hcs: {K.Mem(cs, nc) == False{} : Bool},
  +h: {lp.CntB(cs, m, L, rs) == True{} : Bool}) ->
  {lp.CntB(cs, lp.p.fvpm3(m, n, k, s, nc), Con{nc, L}, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      +M3 = lp.p.fvpm3(m, n, k, s, nc)
      +hzc = P.cp.u32_is_eq_sym_f(z, nc, P.cp.or_fl(U32.is_eq(z, nc), K.Mem(rest, nc), hcs))
      +hr = P.cp.or_fr(U32.is_eq(z, nc), K.Mem(rest, nc), hcs)
      K.bool.and_i(lp.p.cl(M3, Con{nc, L}, rs, z), lp.CntB(rest, M3, Con{nc, L}, rs),
        lp.p.fvpcl3(L, m, n, k, s, nc, rs, m0, s0, z, hnd, hm, hncL, hk, hnb, htd, hkf, hmb, hcn, eH, hzc,
          K.bool.and_l(lp.p.cl(m, L, rs, z), lp.CntB(rest, m, L, rs), h)),
        lp.p.fvpcntb3(rest, L, m, n, k, s, nc, rs, m0, s0, hnd, hm, hncL, hk, hnb, htd, hkf, hmb, hcn, eH, hr,
          K.bool.and_r(lp.p.cl(m, L, rs, z), lp.CntB(rest, m, L, rs), h)))

def lp.p.fvpain1(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +fr2: U32, +nx2: U32, +pg2: U32,
  +n: U32, +k: Nat, +s: U32, +nc: U32, +L: List<&2, U32>, +p: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32},
  +hlt: {U32.is_lt(Hp.Cx.im(lp.x(e)), Hp.Cx.fi(lp.x(e))) == True{} : Bool},
  +hle: {U32.is_le(Hp.Cx.fi(lp.x(e)), nc) == True{} : Bool},
  +h: {Hp.V.in(lp.x(e), lp.Sv(e, m, fr, nx, pg), L, p) == True{} : Bool}) ->
  {Hp.V.in(lp.x(e), lp.Sv(e, lp.p.fvpm3(m, n, k, s, nc), fr2, nx2, pg2), Con{nc, L}, p) == True{} : Bool}:
  +x = lp.x(e)
  +M3 = lp.p.fvpm3(m, n, k, s, nc)
  +Z = Bool.not(U32.is_zero(p)) && U32.is_le(p, Hp.Cx.im(x))
  P.cp.or_elim(K.Mem(L, p), Hp.V.img(x, m, p), {K.Mem(Con{nc, L}, p) || Hp.V.img(x, M3, p) == True{} : Bool}, h,
    hm => K.bool.or_l(K.Mem(Con{nc, L}, p), Hp.V.img(x, M3, p), K.bool.or_r(U32.is_eq(nc, p), K.Mem(L, p), hm)),
    hi => (
      +hz = K.bool.and_l(Z, Hp.Fl(m, p, Mc.F.static()), hi)
      +hs = K.bool.and_r(Z, Hp.Fl(m, p, Mc.F.static()), hi)
      +hpi = K.bool.and_r(Bool.not(U32.is_zero(p)), U32.is_le(p, Hp.Cx.im(x)), hz)
      +hpc = lp.p.ne_le(x, nc, p, hlt, hle, hpi)
      +ef = Equal.trans(Bool, Hp.Fl(M3, p, Mc.F.static()), Hp.Fl(lp.m1(m, n, k), p, Mc.F.static()), Hp.Fl(m, p, Mc.F.static()),
        Equal.cong(U32, Bool, w => U32.is_ne(U32.and(w, Mc.F.static()), 0), Hp.Fd(0n, M3, p), Hp.Fd(0n, lp.m1(m, n, k), p), lp.p.fvpf03(m, n, k, s, nc, p, hk, hpc)),
        lp.p.st1(m, n, k, p, hk, hb))
      K.bool.or_r(K.Mem(Con{nc, L}, p), Hp.V.img(x, M3, p),
        K.bool.and_i(Z, Hp.Fl(M3, p, Mc.F.static()), hz,
          (%Equal.sym(Bool, Hp.Fl(M3, p, Mc.F.static()), Hp.Fl(m, p, Mc.F.static()), ef) : {_ == True{} : Bool}; hs)))))

def lp.p.fvpainl(ps: List<&2, U32>, +e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +fr2: U32, +nx2: U32, +pg2: U32,
  +n: U32, +k: Nat, +s: U32, +nc: U32, +L: List<&2, U32>,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32},
  +hlt: {U32.is_lt(Hp.Cx.im(lp.x(e)), Hp.Cx.fi(lp.x(e))) == True{} : Bool},
  +hle: {U32.is_le(Hp.Cx.fi(lp.x(e)), nc) == True{} : Bool},
  +h: {Hp.V.all.in(ps, lp.x(e), lp.Sv(e, m, fr, nx, pg), L) == True{} : Bool}) ->
  {Hp.V.all.in(ps, lp.x(e), lp.Sv(e, lp.p.fvpm3(m, n, k, s, nc), fr2, nx2, pg2), Con{nc, L}) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, rest}:
      +x = lp.x(e)
      +s0 = lp.Sv(e, m, fr, nx, pg)
      +s3 = lp.Sv(e, lp.p.fvpm3(m, n, k, s, nc), fr2, nx2, pg2)
      K.bool.and_i(Hp.V.in(x, s3, Con{nc, L}, p), Hp.V.all.in(rest, x, s3, Con{nc, L}),
        lp.p.fvpain1(e, m, fr, nx, pg, fr2, nx2, pg2, n, k, s, nc, L, p, hk, hb, hlt, hle, K.bool.and_l(Hp.V.in(x, s0, L, p), Hp.V.all.in(rest, x, s0, L), h)),
        lp.p.fvpainl(rest, e, m, fr, nx, pg, fr2, nx2, pg2, n, k, s, nc, L, hk, hb, hlt, hle, K.bool.and_r(Hp.V.in(x, s0, L, p), Hp.V.all.in(rest, x, s0, L), h)))

def lp.p.fvpallin3(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool},
  +hP: {Hp.V.all.in(Hp.Ptrs(m, n), x, st, L) == True{} : Bool},
  +hs: {Hp.V.in(x, st, L, nc) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.Ptrs(lp.p.fvpm3(m, n, k, s, nc), n), x, st, L) == True{} : Bool}:
  +T = Hs.Tbl.mask(Hp.Tg(m, n))
  +M = Hp.V.mask(m, n)
  +F2 = Hp.Fd(2n, m, n)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  lp.k23(k, hk, kk => {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(kk) : U32} -> {U32.and(Hp.Fd(0n, m, n), lp.tb(kk)) == lp.tb(kk) : U32} ->
      {U32.is_zero(U32.and(T, Hp.V.bit(kk))) == False{} : Bool} -> {Hp.V.in(x, st, L, nc) == True{} : Bool} ->
      {Hp.V.all.in(Hp.Ptrs(lp.p.fvpm3(m, n, kk, s, nc), n), x, st, L) == True{} : Bool},
    hk2 => hb2 => hm2 => hs2 => (
      +e = lp.p.fvpe32(m, n, s, nc, hnb, htd, hk2, hb2, hm2, hcn)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(lp.p.fvpm3(m, n, 2n, s, nc), n), Con{nc, Hp.Ptrs(m, n)}, e) : {Hp.V.all.in(_, x, st, L) == True{} : Bool}
      K.bool.and_i(Hp.V.in(x, st, L, nc), Hp.V.all.in(Hp.Ptrs(m, n), x, st, L), hs2, hP)),
    hk3 => hb3 => hm3 => hs3 => (
      +E = lp.p.fvpe33(m, n, s, nc, hnb, htd, hk3, hb3, hm3, hcn)
      +L1 = {lp.p.L2{Hp.Ptrs(lp.p.fvpm3(m, n, 3n, s, nc), n), Hp.Ptrs(m, n)} : lp.p.L2}
      +L2v = {lp.p.L2{Hp.V.opt(U32.and(M, 1), F2, [nc]), Hp.V.opt(U32.and(M, 1), F2, [])} : lp.p.L2}
      +ea = Equal.cong(lp.p.L2, List<&2, U32>, lp.p.l2a, L1, L2v, E)
      +eb = Equal.cong(lp.p.L2, List<&2, U32>, lp.p.l2b, L1, L2v, E)
      +hP2 = {(%eb : {Hp.V.all.in(_, x, st, L) == True{} : Bool}; hP) : {Hp.V.all.in(Hp.V.opt(U32.and(M, 1), F2, []), x, st, L) == True{} : Bool}}
      %Equal.sym(List<&2, U32>, Hp.Ptrs(lp.p.fvpm3(m, n, 3n, s, nc), n), Hp.V.opt(U32.and(M, 1), F2, [nc]), ea) : {Hp.V.all.in(_, x, st, L) == True{} : Bool}
      lp.p.allin_pk(U32.is_zero(U32.and(M, 1)), F2, nc, x, st, L, hP2, hs3)))(hkf)(hb)(hmb)(hs)

def lp.p.fvpclo3(cs: List<&2, U32>, +e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +fr2: U32, +nx2: U32, +pg2: U32,
  +n: U32, +k: Nat, +s: U32, +nc: U32, +L: List<&2, U32>,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool},
  +hlt: {U32.is_lt(Hp.Cx.im(lp.x(e)), Hp.Cx.fi(lp.x(e))) == True{} : Bool},
  +hle: {U32.is_le(Hp.Cx.fi(lp.x(e)), nc) == True{} : Bool},
  +hcs: {K.Mem(cs, nc) == False{} : Bool},
  +h: {Hp.Clo.go(cs, lp.x(e), lp.Sv(e, m, fr, nx, pg), L) == True{} : Bool}) ->
  {Hp.Clo.go(cs, lp.x(e), lp.Sv(e, lp.p.fvpm3(m, n, k, s, nc), fr2, nx2, pg2), Con{nc, L}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +x = lp.x(e)
      +M3 = lp.p.fvpm3(m, n, k, s, nc)
      +s3 = lp.Sv(e, M3, fr2, nx2, pg2)
      +s0 = lp.Sv(e, m, fr, nx, pg)
      +L3 : List<&2, U32> = Con{nc, L}
      +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
      +hlc = P.cp.u32_is_eq_sym_f(l, nc, P.cp.or_fl(U32.is_eq(l, nc), K.Mem(rest, nc), hcs))
      +hr = P.cp.or_fr(U32.is_eq(l, nc), K.Mem(rest, nc), hcs)
      +hP = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(m, l), x, s0, L), Hp.Clo.go(rest, x, s0, L), h)
      +hR = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(m, l), x, s0, L), Hp.Clo.go(rest, x, s0, L), h)
      +hP3 = lp.p.fvpainl(Hp.Ptrs(m, l), e, m, fr, nx, pg, fr2, nx2, pg2, n, k, s, nc, L, hk, hb, hlt, hle, hP)
      +hd = K.bool.case(U32.is_eq(n, l), {Hp.V.all.in(Hp.Ptrs(M3, l), x, s3, L3) == True{} : Bool},
        heq => (
          +enl = P.cp.u32_is_eq_ok(n, l, heq)
          +hPn = {(%Equal.sym(U32, n, l, enl) : {Hp.V.all.in(Hp.Ptrs(m, _), x, s3, L3) == True{} : Bool}; hP3) :
            {Hp.V.all.in(Hp.Ptrs(m, n), x, s3, L3) == True{} : Bool}}
          +hin : {Hp.V.in(x, s3, L3, nc) == True{} : Bool} = K.bool.or_l(K.Mem(L3, nc), Hp.V.img(x, M3, nc),
            K.bool.or_l(U32.is_eq(nc, nc), K.Mem(L, nc), HpV.agree.u32.eq.refl(nc)))
          %enl : {Hp.V.all.in(Hp.Ptrs(M3, _), x, s3, L3) == True{} : Bool}
          lp.p.fvpallin3(m, n, k, s, nc, x, s3, L3, hk, hnb, htd, hkf, hmb, hcn, hPn, hin)),
        hne => (
          %Equal.sym(List<&2, U32>, Hp.Ptrs(M3, l), Hp.Ptrs(m, l),
            Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => PR.pr.cell_ptrs(z), Cr.Cir.Cells.get(M3, l), Cr.Cir.Cells.get(m, l), lp.p.fvpg3o(m, n, k, s, nc, l, hne, hlc))) :
            {Hp.V.all.in(_, x, s3, L3) == True{} : Bool}
          hP3))
      K.bool.and_i(Hp.V.all.in(Hp.Ptrs(M3, l), x, s3, L3), Hp.Clo.go(rest, x, s3, L3), hd,
        lp.p.fvpclo3(rest, e, m, fr, nx, pg, fr2, nx2, pg2, n, k, s, nc, L, hk, hnb, htd, hkf, hmb, hcn, hlt, hle, hr, hR))

def lp.p.fvpns3(cs: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32,
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hb: {U32.and(Hp.Fd(0n, m, n), lp.tb(k)) == lp.tb(k) : U32},
  +hcs: {K.Mem(cs, nc) == False{} : Bool},
  +h: {lp.NS(cs, m) == True{} : Bool}) -> {lp.NS(cs, lp.p.fvpm3(m, n, k, s, nc)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      +M3 = lp.p.fvpm3(m, n, k, s, nc)
      +hzc = P.cp.u32_is_eq_sym_f(z, nc, P.cp.or_fl(U32.is_eq(z, nc), K.Mem(rest, nc), hcs))
      +hr = P.cp.or_fr(U32.is_eq(z, nc), K.Mem(rest, nc), hcs)
      +ef = Equal.trans(Bool, Hp.Fl(M3, z, Mc.F.static()), Hp.Fl(lp.m1(m, n, k), z, Mc.F.static()), Hp.Fl(m, z, Mc.F.static()),
        Equal.cong(U32, Bool, w => U32.is_ne(U32.and(w, Mc.F.static()), 0), Hp.Fd(0n, M3, z), Hp.Fd(0n, lp.m1(m, n, k), z), lp.p.fvpf03(m, n, k, s, nc, z, hk, hzc)),
        lp.p.st1(m, n, k, z, hk, hb))
      K.bool.and_i(Bool.not(Hp.Fl(M3, z, Mc.F.static())), lp.NS(rest, M3),
        (%Equal.sym(Bool, Hp.Fl(M3, z, Mc.F.static()), Hp.Fl(m, z, Mc.F.static()), ef) : {Bool.not(_) == True{} : Bool};
          K.bool.and_l(Bool.not(Hp.Fl(m, z, Mc.F.static())), lp.NS(rest, m), h)),
        lp.p.fvpns3(rest, m, n, k, s, nc, hk, hb, hr, K.bool.and_r(Bool.not(Hp.Fl(m, z, Mc.F.static())), lp.NS(rest, m), h)))

# the poison cell has no counted pointers
def lp.p.fvppc(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +hnc: {U32.is_eq(n, nc) == False{} : Bool}) ->
  {Hp.Ptrs(lp.p.fvpm3(m, n, k, s, nc), nc) == [] : List<&2, U32>}:
  Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => PR.pr.cell_ptrs(z), Cr.Cir.Cells.get(lp.p.fvpm3(m, n, k, s, nc), nc), lp.p.fvpCL(m, n, k, s),
    lp.p.fvpg3c(m, n, k, s, nc, hnc))

# the row of the poison nc: counted, one pointer (from n)
def lp.p.fvpclnc(+L: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +k: Nat, +s: U32, +nc: U32, +rs: List<&2, Hp.Rt>, +m0: Cr.Cir.Cells, +s0: U32,
  +hnd: {Hp.V.nodup(L) == True{} : Bool}, +hm: {K.Mem(L, n) == True{} : Bool}, +hncL: {K.Mem(L, nc) == False{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool},
  +eH: {Hp.Ptrs(lp.p.fvpm3(m, n, k, s, nc), nc) == [] : List<&2, U32>},
  +hr0: {Hp.V.refs(L, m, nc) == 0n : Nat},
  +ht0: {Hp.Rt.count(rs, nc) == 0n : Nat}) ->
  {lp.p.cl(lp.p.fvpm3(m, n, k, s, nc), Con{nc, L}, rs, nc) == True{} : Bool}:
  +M3 = lp.p.fvpm3(m, n, k, s, nc)
  +CL = lp.p.fvpCL(m, n, k, s)
  +eC = lp.p.fvpg3c(m, n, k, s, nc, P.cp.u32_is_eq_sym_f(nc, n, hcn))
  +e0 : {Hp.Fd(0n, M3, nc) == Mc.T.var() : U32} = Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(0n, w), Cr.Cir.Cells.get(M3, nc), CL, eC)
  +e1 : {Hp.Fd(1n, M3, nc) == 1 : U32} = Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(1n, w), Cr.Cir.Cells.get(M3, nc), CL, eC)
  +hc : {Hp.V.counted(M3, nc) == True{} : Bool} = Equal.trans(Bool, Hp.V.counted(M3, nc),
    lp.p.ctf(U32.and(Mc.T.var(), 63), U32.and(Mc.T.var(), Mc.F.static()), U32.and(Mc.T.var(), Mc.F.build())), True{},
    Equal.cong(U32, Bool, w => lp.p.ctf(U32.and(w, 63), U32.and(w, Mc.F.static()), U32.and(w, Mc.F.build())), Hp.Fd(0n, M3, nc), Mc.T.var(), e0), {==})
  +hb : {Hp.Fl(M3, nc, Mc.F.build()) == False{} : Bool} = Equal.trans(Bool, Hp.Fl(M3, nc, Mc.F.build()), U32.is_ne(U32.and(Mc.T.var(), Mc.F.build()), 0), False{},
    Equal.cong(U32, Bool, w => U32.is_ne(U32.and(w, Mc.F.build()), 0), Hp.Fd(0n, M3, nc), Mc.T.var(), e0), {==})
  +R = Hp.V.refs(L, M3, nc)
  +er : {Hp.V.refs(Con{nc, L}, M3, nc) == 1n : Nat} = Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(M3, nc), nc), R), R, 1n,
    (%Equal.sym(List<&2, U32>, Hp.Ptrs(M3, nc), [], eH) : {Nat.add(Hp.V.occ(_, nc), R) == R : Nat}; {==}),
    Equal.trans(Nat, R, Nat.add(Hp.V.refs(L, m, nc), Bool.pick(Nat, U32.is_eq(nc, nc), 1n, 0n)), 1n,
      lp.p.fvprf3(L, m, n, k, s, nc, nc, hnd, hm, hncL, hk, hnb, htd, hkf, hmb, hcn),
      (%Equal.sym(Nat, Hp.V.refs(L, m, nc), 0n, hr0) : {Nat.add(_, Bool.pick(Nat, U32.is_eq(nc, nc), 1n, 0n)) == 1n : Nat};
       %Equal.sym(Bool, U32.is_eq(nc, nc), True{}, HpV.agree.u32.eq.refl(nc)) : {Nat.add(0n, Bool.pick(Nat, _, 1n, 0n)) == 1n : Nat};
       {==})))
  %Equal.sym(Bool, Hp.V.counted(M3, nc), True{}, hc) :
    {lp.p.clf(_, Hp.Fl(M3, nc, Mc.F.build()), Hp.Fd(1n, M3, nc), Hp.V.refs(Con{nc, L}, M3, nc), Hp.Rt.count(rs, nc)) == True{} : Bool}
  %Equal.sym(Bool, Hp.Fl(M3, nc, Mc.F.build()), False{}, hb) :
    {lp.p.clf(True{}, _, Hp.Fd(1n, M3, nc), Hp.V.refs(Con{nc, L}, M3, nc), Hp.Rt.count(rs, nc)) == True{} : Bool}
  %Equal.sym(U32, Hp.Fd(1n, M3, nc), 1, e1) :
    {lp.p.clf(True{}, False{}, _, Hp.V.refs(Con{nc, L}, M3, nc), Hp.Rt.count(rs, nc)) == True{} : Bool}
  %Equal.sym(Nat, Hp.V.refs(Con{nc, L}, M3, nc), 1n, er) :
    {lp.p.clf(True{}, False{}, 1, _, Hp.Rt.count(rs, nc)) == True{} : Bool}
  %Equal.sym(Nat, Hp.Rt.count(rs, nc), 0n, ht0) :
    {lp.p.clf(True{}, False{}, 1, 1n, _) == True{} : Bool}
  {==}

def lp.p.fvpgi3(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +fr2: U32, +nx2: U32, +pg2: U32,
  +nw: List<&2, U32>, +n: U32, +k: Nat, +s: U32, +nc: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hn: {K.Mem(lp.LA(e, nw), n) == True{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hcn: {U32.is_eq(nc, n) == False{} : Bool},
  +eH: {Hp.Ptrs(lp.p.fvpm3(m, n, k, s, nc), nc) == [] : List<&2, U32>},
  +hnsc: {Hp.Fl(lp.p.fvpm3(m, n, k, s, nc), nc, Mc.F.static()) == False{} : Bool},
  +hroom2: {Hp.Room(lp.x(e), lp.Sv(e, lp.p.fvpm2c(m, n, k, s, nc), fr2, nx2, pg2), Con{nc, lp.LA(e, nw)}) == True{} : Bool},
  +hfresh: {K.Mem(lp.LA(e, nw), nc) == False{} : Bool},
  +hle: {U32.is_le(Hp.Cx.fi(lp.x(e)), nc) == True{} : Bool},
  +hnx: {U32.is_le(nx, nx2) == True{} : Bool},
  +hhw: {R.Hw(lp.Sv(e, m, fr, nx, pg), lp.Sv(e, lp.p.fvpm3(m, n, k, s, nc), fr2, nx2, pg2), Hp.Cx.fi(lp.x(e)), 1n+List.length(&2, U32, lp.LA(e, nw))) == True{} : Bool},
  +hstat: {Nat.is_le(R.Stat(lp.Sv(e, lp.p.fvpm2c(m, n, k, s, nc), fr2, nx2, pg2)), R.Stat(lp.Sv(e, lp.m1(m, n, k), fr, nx, pg))) == True{} : Bool},
  +hbm: N.Le(1n+List.length(&2, U32, lp.LA(e, nw)), lp.Bmax(e)),
  +hrt0: {Hp.Rt.count(lp.rs(e), nc) == 0n : Nat}) ->
  {lp.GI(e, lp.p.fvpm3(m, n, k, s, nc), fr2, nx2, pg2, Con{nc, nw}) == True{} : Bool}:
  +x = lp.x(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +L = lp.LA(e, nw)
  +L0 = lp.L0(e)
  +rs = lp.rs(e)
  +M3 = lp.p.fvpm3(m, n, k, s, nc)
  +M2 = lp.p.fvpm2c(m, n, k, s, nc)
  +m1 = lp.m1(m, n, k)
  +s3 = lp.Sv(e, M3, fr2, nx2, pg2)
  +L3 : List<&2, U32> = Con{nc, L}
  +c1 = Hp.Room(x, sv, L)
  +c2 = lp.CntB(lp.Lx(e, nw), m, L, rs)
  +c3 = Hp.Clo(x, sv, L)
  +c4 = U32.is_le(Lg.St.next(lp.st0(e)), nx)
  +c5 = Nat.is_le(R.Stat(sv), R.Stat(lp.st0(e)))
  +c6 = R.Hw(lp.st0(e), sv, Hp.Cx.fi(x), lp.Bmax(e))
  +c7 = lp.NS(nw, m)
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hgi)
  +h7 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, hgi)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +hw = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, h6)
  +hc5 = K.bool.and_r(c1 && c2 && c3 && c4, c5, h5)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +hnx0 = K.bool.and_r(c1 && c2 && c3, c4, h4)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  +hc3 = K.bool.and_r(c1 && c2, c3, h3)
  +h2 = K.bool.and_l(c1 && c2, c3, h3)
  +hc2 = K.bool.and_r(c1, c2, h2)
  +nd = lp.p.nd(e, m, fr, nx, pg, nw, hgi)
  +hb = lp.p.hbk(m, n, k, htd, hkf, hk)
  +hroom = lp.gi_room(e, m, fr, nx, pg, nw, hgi)
  +hf = K.bool.and_r(Hp.Part(x, sv, L), Hp.Fix(x, sv), hroom)
  +hlt = P.cp.fix_im_lt_fi(x, sv, hf)
  +hz : {Hp.V.in(x, sv, L, nc) == False{} : Bool} =
    (%Equal.sym(Bool, K.Mem(L, nc), False{}, hfresh) : {_ || Hp.V.img(x, m, nc) == False{} : Bool};
     %Equal.sym(Bool, Hp.V.img(x, m, nc), False{}, lp.p.nimg(x, m, nc, hlt, hle)) : {False{} || _ == False{} : Bool};
     {==})
  +hr0 = lp.p.refs0(L, x, sv, L, nc, hc3, hz)
  +d1 = P.cp.room_store_live(x, lp.Sv(e, M2, fr2, nx2, pg2), L3, n, k, nc, hroom2, K.bool.or_r(U32.is_eq(nc, n), K.Mem(L, n), hn))
  +hrow = lp.p.fvpclnc(L, m, n, k, s, nc, rs, lp.m0(e), s, nd, hn, hfresh, hk, hnb, htd, hkf, hmb, hcn, eH, hr0, hrt0)
  +d2 = K.bool.and_i(lp.p.cl(M3, L3, rs, nc), lp.CntB(lp.Lx(e, nw), M3, L3, rs), hrow,
    lp.p.fvpcntb3(lp.Lx(e, nw), L, m, n, k, s, nc, rs, lp.m0(e), s, nd, hn, hfresh, hk, hnb, htd, hkf, hmb, hcn, eH, lp.p.nlx(e, nw, nc, hfresh), hc2))
  +d3 = K.bool.and_i(Hp.V.all.in(Hp.Ptrs(M3, nc), x, s3, L3), Hp.Clo.go(L, x, s3, L3),
    (%Equal.sym(List<&2, U32>, Hp.Ptrs(M3, nc), [], eH) : {Hp.V.all.in(_, x, s3, L3) == True{} : Bool}; {==}),
    lp.p.fvpclo3(L, e, m, fr, nx, pg, fr2, nx2, pg2, n, k, s, nc, L, hk, hnb, htd, hkf, hmb, hcn, hlt, hle, hfresh, hc3))
  +d4 = PR.pr.u32_le_trans(Lg.St.next(lp.st0(e)), nx, nx2, hnx0, hnx)
  +c0 = Lg.St.first(lp.st0(e))
  +j3 = R.Mem.cells(s3)
  +j1 = R.Mem.cells(sv)
  +hk3 = lp.k23(k, hk, kk => {Nat.is_le(kk, 3n) == True{} : Bool}, {==}, {==})
  +hk0 = lp.k23(k, hk, kk => {Nat.is_eq(kk, 0n) == False{} : Bool}, {==}, {==})
  +ha : {Nat.is_le(R.Stat.go(j3, M3, c0), R.Stat.go(j3, M2, c0)) == True{} : Bool} =
    (%Equal.sym(Nat, R.Stat.go(j3, M3, c0), R.Stat.go(j3, M2, c0), lp.p.sgk(j3, M2, c0, n, k, nc, hk3, hk0)) :
      {Nat.is_le(_, R.Stat.go(j3, M2, c0)) == True{} : Bool}; P.cp.nat_le_refl(R.Stat.go(j3, M2, c0)))
  +hm1 : {Nat.is_le(R.Stat.go(j1, m1, c0), R.Stat.go(j1, m, c0)) == True{} : Bool} =
    (%Equal.sym(Nat, R.Stat.go(j1, m1, c0), R.Stat.go(j1, m, c0), lp.p.statgo(j1, m, n, k, c0, hk, hb)) :
      {Nat.is_le(_, R.Stat.go(j1, m, c0)) == True{} : Bool}; P.cp.nat_le_refl(R.Stat.go(j1, m, c0)))
  +S0 = R.Stat(lp.st0(e))
  +d5 = P.cp.nat_le_trans(R.Stat.go(j3, M3, c0), R.Stat.go(j3, M2, c0), S0, ha,
    P.cp.nat_le_trans(R.Stat.go(j3, M2, c0), R.Stat.go(j1, m1, c0), S0, hstat,
      P.cp.nat_le_trans(R.Stat.go(j1, m1, c0), R.Stat.go(j1, m, c0), S0, hm1, hc5)))
  +d6 = lp.p.hwt(lp.st0(e), sv, s3, Hp.Cx.fi(x), lp.Bmax(e), 1n+List.length(&2, U32, L), lp.Bmax(e), hw, hhw, N.le_refl(lp.Bmax(e)), hbm)
  +d7 = K.bool.and_i(Bool.not(Hp.Fl(M3, nc, Mc.F.static())), lp.NS(nw, M3), K.bool.not_f(Hp.Fl(M3, nc, Mc.F.static()), hnsc),
    lp.p.fvpns3(nw, m, n, k, s, nc, hk, hb, lp.p.nmL(nw, Con{lp.croot(e), L0}, nc, hfresh), h7))
  +D1 = Hp.Room(x, s3, L3)
  +D2 = lp.CntB(Con{nc, lp.Lx(e, nw)}, M3, L3, rs)
  +D3 = Hp.Clo(x, s3, L3)
  +D4 = U32.is_le(Lg.St.next(lp.st0(e)), nx2)
  +D5 = Nat.is_le(R.Stat(s3), R.Stat(lp.st0(e)))
  +D6 = R.Hw(lp.st0(e), s3, Hp.Cx.fi(x), lp.Bmax(e))
  K.bool.and_i(D1 && D2 && D3 && D4 && D5 && D6, lp.NS(Con{nc, nw}, M3),
    K.bool.and_i(D1 && D2 && D3 && D4 && D5, D6,
      K.bool.and_i(D1 && D2 && D3 && D4, D5,
        K.bool.and_i(D1 && D2 && D3, D4,
          K.bool.and_i(D1 && D2, D3, K.bool.and_i(D1, D2, d1, d2), d3), d4), d5), d6), d7)

def lp.p.fvpWsa(+n: Nat, +x: Word(n), +p: Word(n), c: Bool) ->
  {Word.adc(n, Word.adc(n, x, p, True{}, c), p, False{}, Bool.not(c)) == x : Word(n)}:
  match n:
    case 0n:
      match x p:
        case WNil{} WNil{}:
          {==}
    case 1n+q:
      match x p c:
        case WCon{False{}, +xt} WCon{False{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, lp.p.fvpWsa(q, xt, pt, False{}))
        case WCon{False{}, +xt} WCon{False{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, lp.p.fvpWsa(q, xt, pt, True{}))
        case WCon{False{}, +xt} WCon{True{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, lp.p.fvpWsa(q, xt, pt, False{}))
        case WCon{False{}, +xt} WCon{True{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, lp.p.fvpWsa(q, xt, pt, False{}))
        case WCon{True{}, +xt} WCon{False{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, lp.p.fvpWsa(q, xt, pt, True{}))
        case WCon{True{}, +xt} WCon{False{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, lp.p.fvpWsa(q, xt, pt, True{}))
        case WCon{True{}, +xt} WCon{True{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, lp.p.fvpWsa(q, xt, pt, False{}))
        case WCon{True{}, +xt} WCon{True{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, lp.p.fvpWsa(q, xt, pt, True{}))

def lp.p.fvpUsa(+x: U32, +p: U32) -> {U32.add(U32.sub(x, p), p) == x : U32}:
  match x p:
    case U32{+xw} U32{+pw}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, Word.adc(32n, xw, pw, True{}, True{}), pw, False{}, False{}), xw, lp.p.fvpWsa(32n, xw, pw, True{}))

def lp.p.fvps0(x: Nat) -> {Nat.sub(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      {==}

def lp.p.fvpssl(+x: Nat, +f: Nat, h: N.Le(f, x)) -> {Nat.sub(1n+x, f) == 1n+Nat.sub(x, f) : Nat}:
  match x f:
    case _ 0n:
      Equal.cong(Nat, Nat, z => 1n+z, x, Nat.sub(x, 0n), Equal.sym(Nat, Nat.sub(x, 0n), x, lp.p.fvps0(x)))
    case 0n 1n+q:
      Empty.absurd({Nat.sub(1n, 1n+q) == 1n+Nat.sub(0n, 1n+q) : Nat}, h)
    case 1n+p 1n+q:
      lp.p.fvpssl(p, q, h)

def lp.p.fvpss(x: Nat) -> {Nat.sub(x, x) == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      lp.p.fvpss(p)

def lp.p.fvpasr(a: Nat, +b: Nat) -> {Nat.sub(Nat.add(a, b), b) == a : Nat}:
  match a:
    case 0n:
      lp.p.fvpss(b)
    case 1n+(+p):
      Equal.trans(Nat, Nat.sub(1n+Nat.add(p, b), b), 1n+Nat.sub(Nat.add(p, b), b), 1n+p,
        lp.p.fvpssl(Nat.add(p, b), b, N.le_add_l(p, b)), Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(Nat.add(p, b), b), p, lp.p.fvpasr(p, b)))

def lp.p.fvpsng(c: Bool, +X: Nat, +Y0: Nat, +D0: Nat, +T: Nat, eT: {N.D(32n, Z.H.bn(True{})) == T : Nat}, h: N.Le(Y0, X), hd: N.Le(1n+D0, T),
  e: {Nat.add(X, N.D(32n, Z.H.bn(c))) == Nat.add(D0, Y0) : Nat}) -> {D0 == Nat.sub(X, Y0) : Nat}:
  match c:
    case False{}:
      +e0 = Equal.trans(Nat, X, Nat.add(X, 0n), Nat.add(D0, Y0), Equal.sym(Nat, Nat.add(X, 0n), X, N.add_zero(X)), e)
      Equal.sym(Nat, Nat.sub(X, Y0), D0, Equal.trans(Nat, Nat.sub(X, Y0), Nat.sub(Nat.add(D0, Y0), Y0), D0,
        Equal.cong(Nat, Nat, z => Nat.sub(z, Y0), X, Nat.add(D0, Y0), e0), lp.p.fvpasr(D0, Y0)))
    case True{}:
      +e1 = {(%eT : {Nat.add(X, _) == Nat.add(D0, Y0) : Nat}; e) : {Nat.add(X, T) == Nat.add(D0, Y0) : Nat}}
      +l1 = N.le_rw_l(Nat.add(D0, Y0), Nat.add(X, T), Nat.add(D0, Y0), Equal.sym(Nat, Nat.add(X, T), Nat.add(D0, Y0), e1), N.le_refl(Nat.add(D0, Y0)))
      +l2 = N.add_mono(D0, D0, Y0, X, N.le_refl(D0), h)
      +l3 = N.le_rw_r(1n+Nat.add(D0, X), Nat.add(T, X), Nat.add(X, T), Z.add.comm(T, X), Z.le.add_r(1n+D0, T, X, hd))
      Empty.absurd({D0 == Nat.sub(X, Y0) : Nat}, N.not_succ_le(Nat.add(D0, X),
        N.le_trans(1n+Nat.add(D0, X), Nat.add(X, T), Nat.add(D0, X), l3, N.le_trans(Nat.add(X, T), Nat.add(D0, Y0), Nat.add(D0, X), l1, l2))))

def lp.p.fvpsn(+x: U32, +y: U32, h: N.Le(U32.to_nat(y), U32.to_nat(x))) -> {U32.to_nat(U32.sub(x, y)) == Nat.sub(U32.to_nat(x), U32.to_nat(y)) : Nat}:
  match x y:
    case U32{+xw} U32{+yw}:
      +d = Word.sub(32n, xw, yw)
      +X = Word.to_nat(32n, xw)
      +Y0 = Word.to_nat(32n, yw)
      +D0 = Word.to_nat(32n, d)
      +c = Z.H.cout(32n, d, yw, False{})
      +ea = Z.H.adc(32n, d, yw, False{})
      +es = Equal.cong(U32, Nat, z => U32.to_nat(z), U32.add(U32.sub(U32{xw}, U32{yw}), U32{yw}), U32{xw}, lp.p.fvpUsa(U32{xw}, U32{yw}))
      +es2 = {es : {Word.to_nat(32n, Word.adc(32n, d, yw, False{}, False{})) == X : Nat}}
      lp.p.fvpsng(c, X, Y0, D0, N.D(32n, 1n), Equal.cong(Nat, Nat, z => N.D(32n, z), Z.H.bn(True{}), 1n, {==}), h, Z.word.lt(32n, d),
        Equal.trans(Nat, Nat.add(X, N.D(32n, Z.H.bn(c))), Nat.add(Word.to_nat(32n, Word.adc(32n, d, yw, False{}, False{})), N.D(32n, Z.H.bn(c))),
          Nat.add(D0, Y0),
          Equal.cong(Nat, Nat, z => Nat.add(z, N.D(32n, Z.H.bn(c))), X, Word.to_nat(32n, Word.adc(32n, d, yw, False{}, False{})),
            Equal.sym(Nat, Word.to_nat(32n, Word.adc(32n, d, yw, False{}, False{})), X, es2)), ea))

# the cells that a read of a Var cell visits: itself
def lp.p.fvpvc(+f: Nat, +M: Cr.Cir.Cells, +c: U32, +h0: {Hp.Fd(0n, M, c) == Mc.T.var() : U32}) ->
  {Hp.V.cells(1n+f, M, c) == [c] : List<&2, U32>}:
  +emk : {Hp.V.mask(M, c) == 0 : U32} = Equal.trans(U32, lp.p.VMh(Hp.Fd(0n, M, c)), lp.p.VMh(Mc.T.var()), 0,
    Equal.cong(U32, U32, w => lp.p.VMh(w), Hp.Fd(0n, M, c), Mc.T.var(), h0), {==})
  %Equal.sym(U32, Hp.V.mask(M, c), 0, emk) :
    {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, M, Hp.Fd(2n, M, c)), Hp.V.app(U32.and(_, 2), Hp.V.cells(f, M, Hp.Fd(3n, M, c)), []))} == [c] : List<&2, U32>}
  {==}

def lp.p.fvpvcg(+e: lp.E, P: lp.Pc, g: Nat, +s: U32, +cjk: Nat, +M: Cr.Cir.Cells, +c: U32,
  +hsrc: lp.Src(e, P, g, s, cjk), +h0: {Hp.Fd(0n, M, c) == Mc.T.var() : U32}) ->
  {Hp.V.cells(Nat.add(g, lp.N0(e)), M, c) == [c] : List<&2, U32>}:
  match g:
    case 0n:
      lp.src0({Hp.V.cells(Nat.add(0n, lp.N0(e)), M, c) == [c] : List<&2, U32>}, e, P, s, cjk, hsrc)
    case 1n+f:
      lp.p.fvpvc(Nat.add(f, lp.N0(e)), M, c, h0)

# the copy of a poisoned Var is a poison: Var{cjk}
def lp.p.fvpout(+e: lp.E, P: lp.Pc, g: Nat, +s: U32, +cjk: Nat, +M: Cr.Cir.Cells, +c: U32,
  +hsrc: lp.Src(e, P, g, s, cjk),
  +etg: {Hp.Tg(lp.m0(e), s) == 0 : U32},
  +hfv: {U32.is_zero(Hp.Fv(lp.m0(e), s)) == False{} : Bool},
  +hle: {Nat.is_le(cjk, U32.to_nat(Hp.Fd(2n, lp.m0(e), s))) == True{} : Bool},
  +hp: {Nat.is_le(List.length(&2, Bk.Term, lp.ts(e)), Nat.sub(U32.to_nat(Hp.Fd(2n, lp.m0(e), s)), cjk)) == True{} : Bool},
  +hnz: {U32.is_zero(c) == False{} : Bool},
  +hf0: {Hp.Fd(0n, M, c) == 0 : U32},
  +hf2: {Hp.Fd(2n, M, c) == 0 : U32},
  +hf3: {Hp.Fd(3n, M, c) == 0 : U32}) ->
  lp.Out(e, P, Nat.add(g, lp.N0(e)), c, cjk, M):
  match P:
    case lp.Pc.t{+u}:
      match g:
        case 0n:
          P.cp.none_ne_some(Bk.Term, lp.Out(e, lp.Pc.t{u}, Nat.add(0n, lp.N0(e)), c, cjk, M), u, hsrc)
        case 1n+(+f):
          +x = lp.x(e)
          +m0 = lp.m0(e)
          +i = U32.to_nat(Hp.Fd(2n, m0, s))
          +F = Nat.add(f, lp.N0(e))
          +eu = P.cp.vtm_var(1n+f, x, m0, s, lp.D(e, cjk), u, hsrc, etg, hfv)
          +ec = P.cp.canon_subst_var_poison(i, lp.ts(e), cjk, hle, hp)
          P.cp.pair_use({Hp.V.tm(1n+F, x, M, c, cjk) == Some{Bk.Term.Var{cjk}} : Maybe<&2, Bk.Term>},
            {Hp.V.rc(1n+F, M, c, cjk) == True{} : Bool},
            lp.Out(e, lp.Pc.t{u}, Nat.add(1n+f, lp.N0(e)), c, cjk, M),
            P.cp.view_poison(F, x, M, c, cjk, hnz, hf0, hf2, hf3),
            etm => erc => (
              %Equal.sym(Bk.Term, u, Bk.Term.Var{i}, eu) :
                {lp.T2{Hp.V.tm(1n+F, x, M, c, cjk), Hp.V.rc(1n+F, M, c, cjk)} == lp.T2{Some{lp.out(e, _, cjk)}, True{}} : lp.T2}
              %Equal.sym(Bk.Term, C.Canon.term(El.Term.subst(Bk.Term.Var{i}, lp.ts(e), cjk), cjk), Bk.Term.Var{cjk}, ec) :
                {lp.T2{Hp.V.tm(1n+F, x, M, c, cjk), Hp.V.rc(1n+F, M, c, cjk)} == lp.T2{Some{_}, True{}} : lp.T2}
              %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+F, x, M, c, cjk), Some{Bk.Term.Var{cjk}}, etm) :
                {lp.T2{_, Hp.V.rc(1n+F, M, c, cjk)} == lp.T2{Some{Bk.Term.Var{cjk}}, True{}} : lp.T2}
              %Equal.sym(Bool, Hp.V.rc(1n+F, M, c, cjk), True{}, erc) :
                {lp.T2{Some{Bk.Term.Var{cjk}}, _} == lp.T2{Some{Bk.Term.Var{cjk}}, True{}} : lp.T2}
              {==}))
    case lp.Pc.a{+tg, +a, +b}:
      match g:
        case 0n:
          K.bool.tf(lp.Out(e, lp.Pc.a{tg, a, b}, Nat.add(0n, lp.N0(e)), c, cjk, M), hsrc)
        case 1n+(+f):
          +m0 = lp.m0(e)
          +h1 = Equal.cong(lp.T3, Bool, lp.t3a,
            lp.T3{Bool.and(Hp.V.aux.chk(m0, s, tg), lp.axt(tg)), Hp.V.tm(f, lp.x(e), m0, Hp.Fd(2n, m0, s), lp.D(e, lp.dk(lp.bk(U32.to_nat(tg), 2n), cjk))),
              Hp.V.tm(f, lp.x(e), m0, Hp.Fd(3n, m0, s), lp.D(e, cjk))}, lp.T3{True{}, Some{a}, Some{b}}, hsrc)
          +hc = K.bool.and_l(Hp.V.aux.chk(m0, s, tg), lp.axt(tg), h1)
          +hax = K.bool.and_r(Hp.V.aux.chk(m0, s, tg), lp.axt(tg), h1)
          +A = Bool.not(U32.is_zero(s))
          +B = U32.is_eq(Hp.Tg(m0, s), tg)
          +C = Bool.not(Hp.Fl(m0, s, Mc.F.build()))
          +D = Hp.V.fv.ok(m0, s)
          +E = Hp.V.st.ok(m0, s)
          +hB = K.bool.and_r(A, B, K.bool.and_l(A && B, C, K.bool.and_l(A && B && C, D, K.bool.and_l(A && B && C && D, E, hc))))
          +hB0 : {U32.is_eq(0, tg) == True{} : Bool} = (%etg : {U32.is_eq(_, tg) == True{} : Bool}; hB)
          P.cp.or_elim(U32.is_eq(tg, 23), U32.is_eq(tg, 24), lp.Out(e, lp.Pc.a{tg, a, b}, Nat.add(1n+f, lp.N0(e)), c, cjk, M), hax,
            h23 => K.bool.tf(lp.Out(e, lp.Pc.a{tg, a, b}, Nat.add(1n+f, lp.N0(e)), c, cjk, M), Equal.sym(Bool, U32.is_eq(0, 23), True{}, (%P.cp.u32_is_eq_ok(tg, 23, h23) : {U32.is_eq(0, _) == True{} : Bool}; hB0))),
            h24 => K.bool.tf(lp.Out(e, lp.Pc.a{tg, a, b}, Nat.add(1n+f, lp.N0(e)), c, cjk, M), Equal.sym(Bool, U32.is_eq(0, 24), True{}, (%P.cp.u32_is_eq_ok(tg, 24, h24) : {U32.is_eq(0, _) == True{} : Bool}; hB0))))

# a new cell is not the cell 0 (it is above the image)
def lp.p.fvpnz(+x: Hp.Cx, +c: U32,
  +hlt: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hle: {U32.is_le(Hp.Cx.fi(x), c) == True{} : Bool}) -> {U32.is_zero(c) == False{} : Bool}:
  K.bool.case(U32.is_zero(c), {U32.is_zero(c) == False{} : Bool},
    hz => Empty.absurd({U32.is_zero(c) == False{} : Bool},
      (%K.u32.is_zero_t(c, hz) : N.Le(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(_));
        N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(c), Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), hlt), Z.le.of(Hp.Cx.fi(x), c, hle)))),
    hf => hf)

# a poisoned source has a nonzero fv
def lp.p.fvpfv(+m1: Cr.Cir.Cells, +m0: Cr.Cir.Cells, +s: U32, +cjk: Nat,
  +eF: {Hp.Fd(0n, m1, s) == Hp.Fd(0n, m0, s) : U32},
  +h1: {U32.is_lt(Hp.Fv(m1, s), Mc.F.fv_max()) && U32.is_le(Hp.Fv(m1, s), U32.from_nat(cjk)) == False{} : Bool}) ->
  {U32.is_zero(Hp.Fv(m0, s)) == False{} : Bool}:
  +fc = U32.from_nat(cjk)
  +h1f : {U32.is_zero(Hp.Fv(m1, s)) == False{} : Bool} = K.bool.case(U32.is_zero(Hp.Fv(m1, s)), {U32.is_zero(Hp.Fv(m1, s)) == False{} : Bool},
    hz => (
      +h0 : {U32.is_lt(0, Mc.F.fv_max()) && U32.is_le(0, fc) == False{} : Bool} =
        (%K.u32.is_zero_t(Hp.Fv(m1, s), hz) : {U32.is_lt(_, Mc.F.fv_max()) && U32.is_le(_, fc) == False{} : Bool}; h1)
      +hl : {U32.is_le(0, fc) == True{} : Bool} = HpV.view.u32.of_nat_le(0, fc, N.le_zero(U32.to_nat(fc)))
      K.bool.tf({U32.is_zero(Hp.Fv(m1, s)) == False{} : Bool}, (%hl : {U32.is_lt(0, Mc.F.fv_max()) && _ == False{} : Bool}; h0))),
    hf => hf)
  (%eF : {U32.is_zero(U32.shrn(_, 13n)) == False{} : Bool}; h1f)

# cjk (at most 2^30) fits a U32
def lp.p.fvpcj(+n: Nat, +h: {Nat.is_le(n, N.D(30n, 1n)) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  +eb : {U32.to_nat(U32{N.bit(32n, 30n)}) == N.D(30n, 1n) : Nat} = Equal.trans(Nat, U32.to_nat(U32{N.bit(32n, 30n)}), Word.to_nat(32n, N.bit(32n, 30n)), N.D(30n, 1n),
    N.u32_to_nat(N.bit(32n, 30n)), N.bit_val(32n, 30n, Unit{}))
  P.cp.from_nat_to_nat(n, U32{N.bit(32n, 30n)}, N.le_rw_r(n, N.D(30n, 1n), U32.to_nat(U32{N.bit(32n, 30n)}),
    Equal.sym(Nat, U32.to_nat(U32{N.bit(32n, 30n)}), N.D(30n, 1n), eb), N.toLe(n, N.D(30n, 1n), h)))

# i - cjk, exact
def lp.p.fvpsub(+i: U32, +c: Nat, +hc: {U32.to_nat(U32.from_nat(c)) == c : Nat},
  +h3: {U32.is_lt(i, U32.from_nat(c)) == False{} : Bool}) ->
  {U32.to_nat(U32.sub(i, U32.from_nat(c))) == Nat.sub(U32.to_nat(i), c) : Nat}:
  %hc : {U32.to_nat(U32.sub(i, U32.from_nat(c))) == Nat.sub(U32.to_nat(i), _) : Nat}
  lp.p.fvpsn(i, U32.from_nat(c), P.cp.u32_not_lt_le(i, U32.from_nat(c), h3))

# the Var's index is at least cjk
def lp.p.fvple(+F: U32, +cjk: Nat, +g: Nat,
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +h3: {U32.is_lt(F, U32.from_nat(cjk)) == False{} : Bool}) -> N.Le(cjk, U32.to_nat(F)):
  N.le_rw_l(U32.to_nat(U32.from_nat(cjk)), cjk, U32.to_nat(F), lp.p.fvpcj(cjk, lp.cj_le(cjk, g, hcj)),
    P.cp.u32_not_lt_le(F, U32.from_nat(cjk), h3))

# the Var's index, less cjk, is past the chain
def lp.p.fvpar(+e: lp.E, +m: Cr.Cir.Cells, +F: U32, +cjk: Nat, +g: Nat, +hgd: lp.GD(e, m),
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +h3: {U32.is_lt(F, U32.from_nat(cjk)) == False{} : Bool},
  +hJ: {U32.is_lt(U32.sub(F, U32.from_nat(cjk)), lp.cl(e)) == False{} : Bool}) ->
  N.Le(List.length(&2, Bk.Term, lp.ts(e)), Nat.sub(U32.to_nat(F), cjk)):
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +L0 = lp.L0(e)
  +st0 = lp.st0(e)
  +rs = lp.rs(e)
  +fs = lp.fs(e)
  +es = lp.es(e)
  +chs = lp.chf(e)
  +A1 = Hp.Agree(P.cp.in_cells(L0, x), m0, m)
  +B1 = P.cp.same_f1(lp.ns(e), m0, m)
  +Hh = Hp.H(x, st0, L0, rs, fs, chs)
  +H2 = Bool.and(Hh, Nat.is_le(List.length(&2, Hp.Rt, rs), 64n))
  +hH = K.bool.and_l(Hh, Nat.is_le(List.length(&2, Hp.Rt, rs), 64n), K.bool.and_r(Bool.and(A1, B1), H2, hgd))
  +les = List.length(&2, A.Ag, es)
  +hes : {U32.to_nat(lp.cl(e)) == les : Nat} = P.cp.from_nat_to_nat(les, Lg.St.next(st0),
    P.cp.chs_len_le_next(x, st0, L0, rs, fs, lp.ce(e), es, lp.chs(e), hH))
  +fc = U32.from_nat(cjk)
  +hc = lp.p.fvpcj(cjk, lp.cj_le(cjk, g, hcj))
  +hJl = P.cp.u32_not_lt_le(U32.sub(F, fc), lp.cl(e), hJ)
  +h1 = N.le_rw_l(U32.to_nat(lp.cl(e)), les, U32.to_nat(U32.sub(F, fc)), hes, hJl)
  +h2 = N.le_rw_r(les, U32.to_nat(U32.sub(F, fc)), Nat.sub(U32.to_nat(F), cjk), lp.p.fvpsub(F, cjk, hc, h3), h1)
  N.le_rw_l(les, List.length(&2, Bk.Term, lp.ts(e)), Nat.sub(U32.to_nat(F), cjk),
    Equal.sym(Nat, List.length(&2, Bk.Term, lp.ts(e)), les, P.cp.ag_terms_len(es)), h2)

# the poison and one more cell fit the budget
def lp.p.fvpbud(+e: lp.E, +P: lp.Pc, +nc: U32, +nw: List<&2, U32>, +rsv: Nat,
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(List.length(&2, U32, List.append(&2, U32, Con{nc, Nil{}}, nw)), rsv), P.cp.tcells(lp.t(e))) == True{} : Bool}:
  +ln = List.length(&2, U32, nw)
  +tcP = lp.tc(P)
  +tt = P.cp.tcells(lp.t(e))
  +h1 = Z.le.add_r(1n, tcP, rsv, lp.p.tc1(P))
  +h2 = N.add_mono(ln, ln, Nat.add(1n, rsv), Nat.add(tcP, rsv), N.le_refl(ln), h1)
  +h3 = N.le_rw_l(Nat.add(ln, 1n+rsv), 1n+Nat.add(ln, rsv), Nat.add(ln, Nat.add(tcP, rsv)), N.add_succ_r(ln, rsv), h2)
  lp.p.fromT(Nat.is_le(1n+Nat.add(ln, rsv), tt),
    N.le_trans(1n+Nat.add(ln, rsv), Nat.add(ln, Nat.add(tcP, rsv)), tt, h3, N.toLe(Nat.add(ln, Nat.add(tcP, rsv)), tt, hbud)))

# the state of c_fvar at its poison
def lp.p.fvpS1(+e: lp.E, +n: U32, +cj: Nat, +s: U32, +k: Nat, +cjk: Nat, +a11: U32, +a13: U32,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32) -> Cr.Cir.State:
  lp.St(e, n, cj, s, U32.from_nat(k), n, U32.from_nat(cjk), a11, lp.p.fvJ(m, n, k, s, cjk), a13, lp.m1(m, n, k), fr, nx, pg)

# after the poison's make: the put of nc into n's field k, and the loop runs on
def lp.p.fvp_post(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat,
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  kf: lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv),
  +hcs: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool},
  +h1: {U32.is_lt(Hp.Fv(lp.m1(m, n, k), s), Mc.F.fv_max()) && U32.is_le(Hp.Fv(lp.m1(m, n, k), s), U32.from_nat(cjk)) == False{} : Bool},
  +h2: {U32.is_eq(Hp.Tg(lp.m1(m, n, k), s), Mc.T.var()) == True{} : Bool},
  +h3: {U32.is_lt(Hp.Fd(2n, lp.m1(m, n, k), s), U32.from_nat(cjk)) == False{} : Bool},
  +hJ: {U32.is_lt(lp.p.fvJ(m, n, k, s, cjk), lp.cl(e)) == False{} : Bool},
  +st2: Cr.Cir.State,
  +nc: U32,
  +hregs: {Lg.St.regs(st2) == List.set(&2, U32, Lg.St.regs(lp.p.fvpS1(e, n, cj, s, k, cjk, a11, a13, m, fr, nx, pg)), 13n, nc) : List<&2, U32>},
  +hcells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(lp.p.fvpS1(e, n, cj, s, k, cjk, a11, a13, m, fr, nx, pg)), nc, Cr.Cir.Cell{Mc.T.var(), 1, 0, 0}) : Cr.Cir.Cells},
  +hroom2: {Hp.Room(lp.x(e), P.cp.with_regs(st2, Lg.St.regs(lp.st0(e))), Con{nc, lp.LA(e, nw)}) == True{} : Bool},
  +hfresh: {K.Mem(lp.LA(e, nw), nc) == False{} : Bool},
  +hown: {Hp.V.own(lp.x(e), P.cp.with_regs(st2, Lg.St.regs(lp.st0(e))), nc) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(lp.p.fvpS1(e, n, cj, s, k, cjk, a11, a13, m, fr, nx, pg)), Lg.St.next(st2)) == True{} : Bool},
  +hhw: {R.Hw(lp.p.fvpS1(e, n, cj, s, k, cjk, a11, a13, m, fr, nx, pg), st2, Hp.Cx.fi(lp.x(e)), 1n+List.length(&2, U32, lp.LA(e, nw))) == True{} : Bool},
  +hstat: {Nat.is_le(R.Stat(st2), R.Stat(lp.p.fvpS1(e, n, cj, s, k, cjk, a11, a13, m, fr, nx, pg))) == True{} : Bool},
  +hfix: {Lg.St.fixed(st2) == Lg.St.fixed(lp.p.fvpS1(e, n, cj, s, k, cjk, a11, a13, m, fr, nx, pg)) : Lg.St.Fixed},
  +hout: {Lg.St.out(st2) == Lg.St.out(lp.p.fvpS1(e, n, cj, s, k, cjk, a11, a13, m, fr, nx, pg)) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(st2) == Lg.St.outn(lp.p.fvpS1(e, n, cj, s, k, cjk, a11, a13, m, fr, nx, pg)) : U32}) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.put(8n, 7n, Mc.M.g(13n)), Cr.Cir.Stmt.nop{}}, st2, lp.b(e), x => lp.TW(funcs, e, x), Lg.No):
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +L0 = lp.L0(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +L = lp.LA(e, nw)
  +m1 = lp.m1(m, n, k)
  +M2 = lp.p.fvpm2c(m, n, k, s, nc)
  +M3 = lp.p.fvpm3(m, n, k, s, nc)
  +fr2 = Lg.St.free(st2)
  +nx2 = Lg.St.next(st2)
  +pg2 = Lg.St.pages(st2)
  +J = lp.p.fvJ(m, n, k, s, cjk)
  +rg = lp.R(e, n, s, U32.from_nat(cj), U32.from_nat(k), n, U32.from_nat(cjk), a11, J, nc)
  +S2 = lp.S(e, rg, M2, fr2, nx2, pg2)
  +he = lp.p.eta(e, st2, rg, M2, hregs, hcells, hfix, hout, houtn)
  +hn : {K.Mem(L, n) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, lp.LA(e, nw), List.append(&2, U32, A, Con{n, B}), hla) : {K.Mem(_, n) == True{} : Bool};
      lp.mem_app_mid(A, n, B))
  +nd = lp.p.nd(e, m, fr, nx, pg, nw, hgi)
  +hroom = lp.gi_room(e, m, fr, nx, pg, nw, hgi)
  +hf = K.bool.and_r(Hp.Part(x, sv, L), Hp.Fix(x, sv), hroom)
  +hlt = P.cp.fix_im_lt_fi(x, sv, hf)
  +hle = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), nc), U32.is_lt(nc, Lg.St.next(P.cp.with_regs(st2, Lg.St.regs(lp.st0(e))))), hown)
  +hcn = lp.p.nmne(L, n, nc, hn, hfresh)
  +hnc = P.cp.u32_is_eq_sym_f(nc, n, hcn)
  +hl0c = P.cp.or_fr(U32.is_eq(lp.croot(e), nc), K.Mem(L0, nc), lp.p.nmR(nw, Con{lp.croot(e), L0}, nc, hfresh))
  +CL = lp.p.fvpCL(m, n, k, s)
  +eC : {Cr.Cir.Cells.get(M3, nc) == CL : Cr.Cir.Cell} = lp.p.fvpg3c(m, n, k, s, nc, hnc)
  +e0 : {Hp.Fd(0n, M3, nc) == Mc.T.var() : U32} = Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(0n, w), Cr.Cir.Cells.get(M3, nc), CL, eC)
  +ef2 : {Hp.Fd(2n, M3, nc) == 0 : U32} = Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(2n, w), Cr.Cir.Cells.get(M3, nc), CL, eC)
  +ef3 : {Hp.Fd(3n, M3, nc) == 0 : U32} = Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(3n, w), Cr.Cir.Cells.get(M3, nc), CL, eC)
  +hpc = lp.p.fvppc(m, n, k, s, nc, hnc)
  +hnsc : {Hp.Fl(M3, nc, Mc.F.static()) == False{} : Bool} =
    Equal.trans(Bool, Hp.Fl(M3, nc, Mc.F.static()), U32.is_ne(U32.and(Mc.T.var(), Mc.F.static()), 0), False{},
      Equal.cong(U32, Bool, w => U32.is_ne(U32.and(w, Mc.F.static()), 0), Hp.Fd(0n, M3, nc), Mc.T.var(), e0), {==})
  +hroomS : {Hp.Room(x, lp.Sv(e, M2, fr2, nx2, pg2), Con{nc, L}) == True{} : Bool} =
    (%he : {Hp.Room(x, P.cp.with_regs(_, Lg.St.regs(lp.st0(e))), Con{nc, L}) == True{} : Bool}; hroom2)
  +hstatS : {Nat.is_le(R.Stat(lp.Sv(e, M2, fr2, nx2, pg2)), R.Stat(lp.Sv(e, m1, fr, nx, pg))) == True{} : Bool} =
    (%he : {Nat.is_le(R.Stat(_), R.Stat(lp.p.fvpS1(e, n, cj, s, k, cjk, a11, a13, m, fr, nx, pg))) == True{} : Bool}; hstat)
  +hrt0 = lp.p.rtnc(e, m, hgd, nc, hl0c, hlt, hle)
  +hgi3 = lp.p.fvpgi3(e, m, fr, nx, pg, fr2, nx2, pg2, nw, n, k, s, nc, hgi, hn, hk, hnb, htd, hkf, hmb, hcn, hpc, hnsc, hroomS, hfresh, hle,
    hnx, hhw, hstatS, lp.p.bmx(e, P, nw, rsv, hbud), hrt0)
  +hfin = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), n), U32.is_lt(n, Lg.St.next(sv)), P.cp.room_mem_own(x, sv, L, n, hroom, hn))
  +hl0n = lp.p.nl0(nw, lp.croot(e), L0, n, nd, hnl)
  +cell3 = Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(M2, n), nc)
  +hgd3 = lp.p.gd_put(e, M2, n, cell3,
    lp.p.gd_put(e, m1, nc, CL, lp.p.gd_m1(e, m, fr, nx, pg, nw, n, k, hgi, hgd, hn, hnl), hlt, hle, hl0c),
    hlt, hfin, hl0n)
  +hla2 : {K.Mem(List.append(&2, U32, A, Con{n, B}), nc) == False{} : Bool} = (%hla : {K.Mem(_, nc) == False{} : Bool}; hfresh)
  +hnd2 : {Hp.V.nodup(List.append(&2, U32, A, Con{n, B})) == True{} : Bool} = (%hla : {Hp.V.nodup(_) == True{} : Bool}; nd)
  +cell1 = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, n), U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))
  +hAn = lp.p.nA(A, n, B, hnd2)
  +hBn = lp.p.nB(A, n, B, hnd2)
  +hAc = lp.p.nmL(A, Con{n, B}, nc, hla2)
  +hBc = P.cp.or_fr(U32.is_eq(n, nc), K.Mem(B, nc), lp.p.nmR(A, Con{n, B}, nc, hla2))
  +hA = Hp.agree.trans(A, m, M2, M3,
    Hp.agree.trans(A, m, m1, M2, Hp.agree.put(A, m, n, cell1, hAn), Hp.agree.put(A, m1, nc, CL, hAc)),
    Hp.agree.put(A, M2, n, cell3, hAn))
  +hB = Hp.agree.trans(B, m, M2, M3,
    Hp.agree.trans(B, m, m1, M2, Hp.agree.put(B, m, n, cell1, hBn), Hp.agree.put(B, m1, nc, CL, hBc)),
    Hp.agree.put(B, M2, n, cell3, hBn))
  +hf1s = lp.p.fvpsf13(lp.LN(e, nw), m, n, k, s, nc, hk, lp.p.nln2(e, nw, nc, hfresh))
  +hns = lp.p.sne(e, g, P, s, cjk, m, fr, nx, pg, nw, n, hgi, hn, hnl, hsrc, hin)
  +eF : {Hp.Fd(0n, m1, s) == Hp.Fd(0n, m0, s) : U32} = Equal.trans(U32, Hp.Fd(0n, m1, s), Hp.Fd(0n, m, s), Hp.Fd(0n, m0, s),
    Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(0n, w), Cr.Cir.Cells.get(m1, s), Cr.Cir.Cells.get(m, s), lp.p.get_ne(m, n, k, s, hns)),
    lp.p.f0s(e, g, P, s, cjk, m, hgd, hsrc, hin))
  +E23 = lp.p.f23s(e, g, P, s, cjk, m, hgd, hsrc, hin)
  +U0 = {lp.p.U2{Hp.Fd(2n, m, s), Hp.Fd(3n, m, s)} : lp.p.U2}
  +U1 = {lp.p.U2{Hp.Fd(2n, m0, s), Hp.Fd(3n, m0, s)} : lp.p.U2}
  +e2 : {Hp.Fd(2n, m1, s) == Hp.Fd(2n, m0, s) : U32} = Equal.trans(U32, Hp.Fd(2n, m1, s), Hp.Fd(2n, m, s), Hp.Fd(2n, m0, s),
    Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(2n, w), Cr.Cir.Cells.get(m1, s), Cr.Cir.Cells.get(m, s), lp.p.get_ne(m, n, k, s, hns)),
    Equal.cong(lp.p.U2, U32, lp.p.u2a, U0, U1, E23))
  +etg : {Hp.Tg(m0, s) == 0 : U32} = Equal.trans(U32, Hp.Tg(m0, s), Hp.Tg(m1, s), 0,
    Equal.cong(U32, U32, w => U32.and(w, 63), Hp.Fd(0n, m0, s), Hp.Fd(0n, m1, s), Equal.sym(U32, Hp.Fd(0n, m1, s), Hp.Fd(0n, m0, s), eF)),
    P.cp.u32_is_eq_ok(Hp.Tg(m1, s), Mc.T.var(), h2))
  +hfv = lp.p.fvpfv(m1, m0, s, cjk, eF, h1)
  +F1 = Hp.Fd(2n, m1, s)
  +hle2 = lp.p.fromT(Nat.is_le(cjk, U32.to_nat(Hp.Fd(2n, m0, s))),
    (%e2 : N.Le(cjk, U32.to_nat(_)); lp.p.fvple(F1, cjk, g, hcj, h3)))
  +hp2 = lp.p.fromT(Nat.is_le(List.length(&2, Bk.Term, lp.ts(e)), Nat.sub(U32.to_nat(Hp.Fd(2n, m0, s)), cjk)),
    (%e2 : N.Le(List.length(&2, Bk.Term, lp.ts(e)), Nat.sub(U32.to_nat(_), cjk)); lp.p.fvpar(e, m, F1, cjk, g, hgd, hcj, h3, hJ)))
  +hnz = lp.p.fvpnz(x, nc, hlt, hle)
  +ho = lp.p.fvpout(e, P, g, s, cjk, M3, nc, hsrc, etg, hfv, hle2, hp2, hnz, e0, ef2, ef3)
  +hvc = lp.p.fvpvcg(e, P, g, s, cjk, M3, nc, hsrc, e0)
  +CS = Hp.V.cells(Nat.add(g, lp.N0(e)), M3, nc)
  +Ns : List<&2, U32> = Con{nc, Nil{}}
  +hw : {lp.AllW(CS, e, Ns) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, CS, Ns, hvc) : {lp.AllW(_, e, Ns) == True{} : Bool};
      K.bool.and_i(lp.InW(e, Ns, nc), lp.AllW(Nil{}, e, Ns),
        K.bool.or_l(K.Mem(lp.Lx(e, Ns), nc), Hp.V.img(x, m0, nc), K.bool.or_l(U32.is_eq(nc, nc), K.Mem(L0, nc), HpV.agree.u32.eq.refl(nc))),
        {==}))
  +hcv : {HpC.cnt.sub(Ns, CS) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, CS, Ns, hvc) : {HpC.cnt.sub(Ns, _) == True{} : Bool};
      K.bool.and_i(K.Mem(Ns, nc), HpC.cnt.sub(Nil{}, Ns),
        K.bool.or_l(U32.is_eq(nc, nc), K.Mem(Nil{}, nc), HpV.agree.u32.eq.refl(nc)), {==}))
  +hbud2 = lp.p.fvpbud(e, P, nc, nw, rsv, hbud)
  +hfS = K.bool.and_r(Hp.Part(x, lp.Sv(e, M2, fr2, nx2, pg2), Con{nc, L}), Hp.Fix(x, lp.Sv(e, M2, fr2, nx2, pg2)), hroomS)
  +hi = P.cp.fix_is_cell_own(x, lp.Sv(e, M2, fr2, nx2, pg2), n, hfS,
    P.cp.room_mem_own(x, lp.Sv(e, M2, fr2, nx2, pg2), Con{nc, L}, n, hroomS, K.bool.or_r(U32.is_eq(nc, n), K.Mem(L, n), hn)))
  +S3 = Lg.St.store(S2, k, n, nc)
  %Equal.sym(Cr.Cir.State, st2, S2, he) :
    Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.put(8n, 7n, Mc.M.g(13n)), Cr.Cir.Stmt.nop{}}, _, lp.b(e), x => lp.TW(funcs, e, x), Lg.No)
  lp.p.tput_seq(funcs, Mc.M.g(13n), Cr.Cir.Stmt.nop{}, S2, lp.b(e), x => lp.TW(funcs, e, x), Lg.No, k, hk, n, nc, {==}, {==}, {==}, hi,
    lp.p.tnop(funcs, S3, lp.b(e), x => lp.TW(funcs, e, x), Lg.No,
      kf(M3, fr2, nx2, pg2, Ns, nc, s, U32.from_nat(k), n, U32.from_nat(cjk), a11, J, nc, hgi3, hgd3, hA, hB, hf1s,
        lp.p.fvpf30(m, n, k, s, nc, hk, hcn), lp.p.fvpf3k(m, n, k, s, nc, hk, hcn), lp.p.fvpf3ko(m, n, k, s, nc, hk, hcn),
        ho, hw, hcv, hbud2)))


# c_fvar's poison: a new Var cell, then the put
def lp.p.fv_poi(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat,
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  kf: lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv),
  +hcs: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool},
  +h1: {U32.is_lt(Hp.Fv(lp.m1(m, n, k), s), Mc.F.fv_max()) && U32.is_le(Hp.Fv(lp.m1(m, n, k), s), U32.from_nat(cjk)) == False{} : Bool},
  +h2: {U32.is_eq(Hp.Tg(lp.m1(m, n, k), s), Mc.T.var()) == True{} : Bool},
  +h3: {U32.is_lt(Hp.Fd(2n, lp.m1(m, n, k), s), U32.from_nat(cjk)) == False{} : Bool},
  +hJ: {U32.is_lt(lp.p.fvJ(m, n, k, s, cjk), lp.cl(e)) == False{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.poison(13n),
    lp.St(e, n, cj, s, U32.from_nat(k), n, U32.from_nat(cjk), a11, lp.p.fvJ(m, n, k, s, cjk), a13, lp.m1(m, n, k), fr, nx, pg),
    lp.b(e), lp.p.fvQ(funcs, e), Lg.No):
  +x = lp.x(e)
  +PUT : Cr.Cir.Stmt = Cr.Cir.Stmt.seq{Mc.M.put(8n, 7n, Mc.M.g(13n)), Cr.Cir.Stmt.nop{}}
  +S1 = lp.p.fvpS1(e, n, cj, s, k, cjk, a11, a13, m, fr, nx, pg)
  Lg.tot.of_wp.go(funcs, True{}, Mc.M.poison(13n), S1, lp.b(e),
    _ => y => Lg.Tot.go(funcs, True{}, PUT, y, lp.b(e), z => lp.TW(funcs, e, z), Lg.No), Lg.No,
    P.cp.wp_make_room(funcs, 13n, Mc.M.c(Mc.T.var()), Mc.M.c(1), Mc.M.c(0), Mc.M.c(0), x, S1, Lg.St.regs(lp.st0(e)), lp.LA(e, nw), lp.b(e),
      _ => y => Lg.Tot.go(funcs, True{}, PUT, y, lp.b(e), z => lp.TW(funcs, e, z), Lg.No), Lg.No,
      Mc.T.var(), 1, 0, 0, {==}, {==}, {==}, {==}, {==},
      lp.p.room1(funcs, e, g, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud),
      {==},
      lp.p.bud1(funcs, e, g, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud),
      st2 => nc => hregs => hcells => hroom2 => hfresh => hown => hagr => hnx => hhw => hstat => hfix => hout => houtn => hnc => hfree2 => hnext2 =>
        lp.p.fvp_post(funcs, e, g, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl,
          hsrc, hin, hds, hcj, hbud, kf, hcs, h1, h2, h3, hJ, st2, nc, hregs, hcells, hroom2, hfresh, hown, hnx, hhw, hstat, hfix, hout, houtn)))


# a Var free in the copy: a local of the chain, or a poison
def lp.p.c_fvar(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat, ih: lp.NT(funcs, e, g),
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  kf: lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv),
  +hcs: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool},
  +h1: {U32.is_lt(Hp.Fv(lp.m1(m, n, k), s), Mc.F.fv_max()) && U32.is_le(Hp.Fv(lp.m1(m, n, k), s), U32.from_nat(cjk)) == False{} : Bool},
  +h2: {U32.is_eq(Hp.Tg(lp.m1(m, n, k), s), Mc.T.var()) == True{} : Bool},
  +h3: {U32.is_lt(Hp.Fd(2n, lp.m1(m, n, k), s), U32.from_nat(cjk)) == False{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.do([
          Mc.M.set(12n, Mc.M.sub(Mc.M.f(2n, Mc.M.g(5n)), Mc.M.g(9n))),
          Mc.M.if(Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), Mc.M.do([
            Mc.M.set(13n, Mc.M.g(1n)),
            Mc.M.nth_in(12n, 13n),
            Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(13n))),
            Mc.M.inc(13n)]),
            Mc.M.poison(13n)),
          Mc.M.put(8n, 7n, Mc.M.g(13n))]), lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg), lp.b(e),
    x => lp.TW(funcs, e, x), Lg.No):
  +Sp = lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg)
  +M = lp.m1(m, n, k)
  +J = lp.p.fvJ(m, n, k, s, cjk)
  +S1 = lp.St(e, n, cj, s, U32.from_nat(k), n, U32.from_nat(cjk), a11, J, a13, M, fr, nx, pg)
  +cl = lp.cl(e)
  -Qp = lp.p.fvQ(funcs, e)
  +IF = Mc.M.if(Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), Mc.M.do([
      Mc.M.set(13n, Mc.M.g(1n)),
      Mc.M.nth_in(12n, 13n),
      Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(13n))),
      Mc.M.inc(13n)]),
      Mc.M.poison(13n))
  +hJe = P.cp.eval_op(True{}, Cr.Cir.Op.sub{}, Mc.M.f(2n, Mc.M.g(5n)), Mc.M.g(9n), Sp, Hp.Fd(2n, M, s), U32.from_nat(cjk),
    P.cp.eval_field(True{}, 2n, Mc.M.g(5n), Sp, s, {==}, hcs), {==})
  +hcond : {Cr.Cir.eval.in(True{}, Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), S1) == Some{Bool.to_u32(U32.is_lt(J, cl))} : Maybe<&2, U32>} =
    P.cp.eval_op(True{}, Cr.Cir.Op.lt_u{}, Mc.M.g(12n), Mc.M.g(2n), S1, J, cl, {==}, {==})
  +v = Bool.to_u32(U32.is_lt(J, cl))
  +hbz = P.cp.bool_to_u32_is_zero(U32.is_lt(J, cl))
  pick = K.bool.case(U32.is_zero(v),
    lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv) -> Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, U32.is_zero(v), Mc.M.poison(13n), Mc.M.do([
      Mc.M.set(13n, Mc.M.g(1n)),
      Mc.M.nth_in(12n, 13n),
      Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(13n))),
      Mc.M.inc(13n)])), S1, lp.b(e), Qp, Lg.No),
    hz => kf1 => (
      +hnf = Equal.trans(Bool, Bool.not(U32.is_lt(J, cl)), U32.is_zero(v), True{}, Equal.sym(Bool, U32.is_zero(v), Bool.not(U32.is_lt(J, cl)), hbz), hz)
      +hge : {U32.is_lt(J, cl) == False{} : Bool} = K.bool.not_t(U32.is_lt(J, cl), hnf)
      %Equal.sym(Bool, U32.is_zero(v), True{}, hz) :
        Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, _, Mc.M.poison(13n), Mc.M.do([
          Mc.M.set(13n, Mc.M.g(1n)),
          Mc.M.nth_in(12n, 13n),
          Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(13n))),
          Mc.M.inc(13n)])), S1, lp.b(e), Qp, Lg.No)
      lp.p.fv_poi(funcs, e, g, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud, kf1, hcs, h1, h2, h3, hge)),
    hf => kf1 => (
      +hnt = Equal.trans(Bool, Bool.not(U32.is_lt(J, cl)), U32.is_zero(v), False{}, Equal.sym(Bool, U32.is_zero(v), Bool.not(U32.is_lt(J, cl)), hbz), hf)
      +hlt = P.cp.not_f_inv(U32.is_lt(J, cl), hnt)
      %Equal.sym(Bool, U32.is_zero(v), False{}, hf) :
        Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, _, Mc.M.poison(13n), Mc.M.do([
          Mc.M.set(13n, Mc.M.g(1n)),
          Mc.M.nth_in(12n, 13n),
          Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(13n))),
          Mc.M.inc(13n)])), S1, lp.b(e), Qp, Lg.No)
      lp.p.fv_loc(funcs, e, g, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud, kf1, hcs, h1, h2, h3, hlt)))(kf)
  lp.p.tset_seq(funcs, 12n, Mc.M.sub(Mc.M.f(2n, Mc.M.g(5n)), Mc.M.g(9n)), Mc.M.do([IF, Mc.M.put(8n, 7n, Mc.M.g(13n))]), Sp, lp.b(e),
    x => lp.TW(funcs, e, x), Lg.No, J, hJe, {==},
    Lg.tot.seq.go(funcs, True{}, IF, Cr.Cir.Stmt.seq{Mc.M.put(8n, 7n, Mc.M.g(13n)), Cr.Cir.Stmt.nop{}}, S1, lp.b(e), x => lp.TW(funcs, e, x), Lg.No,
      Lg.tot.if.go(funcs, True{}, Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), Mc.M.do([
        Mc.M.set(13n, Mc.M.g(1n)),
        Mc.M.nth_in(12n, 13n),
        Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(13n))),
        Mc.M.inc(13n)]), Mc.M.poison(13n), S1, lp.b(e), Qp, Lg.No, v, hcond, pick)))

# the part law: Fn.copy.part copies the piece P of the source s into the field
# k of n, and the loop runs on (the field law, after its head)
def lp.part(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat, ih: lp.NT(funcs, e, g),
  +P: lp.Pc, +s: U32, +n: U32, +k: Nat, +cj: Nat, +cjk: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +A: List<&2, U32>, +B: List<&2, U32>,
  +nw: List<&2, U32>, +rsv: Nat, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hla: {lp.LA(e, nw) == List.append(&2, U32, A, Con{n, B}) : List<&2, U32>},
  +hnl: {K.Mem(lp.LN(e, nw), n) == True{} : Bool},
  +hnb: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +htd: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == False{} : Bool},
  +hkf: {lp.tf(Hp.Fd(0n, m, n)) == U32.from_nat(k) : U32},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool},
  +hfk: {Hp.Fd(k, m, n) == s : U32},
  +htg: {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool},
  +hmb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.bit(k))) == False{} : Bool},
  +hbl: {U32.sub(U32.from_nat(cjk), lp.BLh(U32.sub(Hp.Fd(0n, m, n), lp.tb(k)))) == U32.from_nat(cj) : U32},
  +hsrc: lp.Src(e, P, g, s, cjk),
  +hin: {Hp.V.all.in(Hp.V.cells(g, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  kf: lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv)) ->
  Lg.Tot.go(funcs, True{}, Mc.Fn.copy.part(), lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg), lp.b(e),
    x => lp.TW(funcs, e, x), Lg.No):
  +Sp = lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg)
  +m1 = lp.m1(m, n, k)
  +g5 = Mc.M.g(5n)
  +b = lp.b(e)
  +hcs = lp.p.s_cell(funcs, e, g, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud)
  +ef0 = P.cp.eval_field(True{}, 0n, g5, Sp, s, {==}, hcs)
  +fv = Hp.Fv(m1, s)
  +efv : {Cr.Cir.eval.in(True{}, Mc.M.fv(g5), Sp) == Some{fv} : Maybe<&2, U32>} =
    P.cp.eval_op(True{}, Cr.Cir.Op.shr_u{}, Mc.M.f(0n, g5), Mc.M.c(13), Sp, Hp.Fd(0n, m1, s), 13, ef0, {==})
  +b1 = U32.is_lt(fv, Mc.F.fv_max())
  +b2 = U32.is_le(fv, U32.from_nat(cjk))
  +ec1 = P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.lt(Mc.M.fv(g5), Mc.M.c(Mc.F.fv_max())), Mc.M.le(Mc.M.fv(g5), Mc.M.g(9n)), Sp,
    Bool.to_u32(b1), Bool.to_u32(b2),
    P.cp.eval_op(True{}, Cr.Cir.Op.lt_u{}, Mc.M.fv(g5), Mc.M.c(Mc.F.fv_max()), Sp, fv, Mc.F.fv_max(), efv, {==}),
    P.cp.eval_op(True{}, Cr.Cir.Op.le_u{}, Mc.M.fv(g5), Mc.M.g(9n), Sp, fv, U32.from_nat(cjk), efv, {==}))
  +v1 = U32.and(Bool.to_u32(b1), Bool.to_u32(b2))
  +tg = Hp.Tg(m1, s)
  +ec2 = P.cp.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(g5), Mc.M.c(Mc.T.var()), Sp, tg, Mc.T.var(),
    P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, g5), Mc.M.c(63), Sp, Hp.Fd(0n, m1, s), 63, ef0, {==}), {==})
  +b3 = U32.is_eq(tg, Mc.T.var())
  +ec3 = P.cp.eval_op(True{}, Cr.Cir.Op.lt_u{}, Mc.M.f(2n, g5), Mc.M.g(9n), Sp, Hp.Fd(2n, m1, s), U32.from_nat(cjk),
    P.cp.eval_field(True{}, 2n, g5, Sp, s, {==}, hcs), {==})
  +b4 = U32.is_lt(Hp.Fd(2n, m1, s), U32.from_nat(cjk))
  K.bool.case(b1 && b2, lp.NT(funcs, e, g) -> lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv) -> Lg.Tot.go(funcs, True{}, Mc.Fn.copy.part(), Sp, b, x => lp.TW(funcs, e, x), Lg.No),
    h1 => ih0 => kf0 => lp.p.tif_t(funcs, Mc.M.and(Mc.M.lt(Mc.M.fv(g5), Mc.M.c(Mc.F.fv_max())), Mc.M.le(Mc.M.fv(g5), Mc.M.g(9n))), Mc.M.inc(5n), Mc.M.if(Mc.M.eq(Mc.M.tag(g5), Mc.M.c(Mc.T.var())), Mc.M.if(Mc.M.lt(Mc.M.f(2n, g5), Mc.M.g(9n)), Mc.M.inc(5n), Mc.M.do([
          Mc.M.set(12n, Mc.M.sub(Mc.M.f(2n, Mc.M.g(5n)), Mc.M.g(9n))),
          Mc.M.if(Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), Mc.M.do([
            Mc.M.set(13n, Mc.M.g(1n)),
            Mc.M.nth_in(12n, 13n),
            Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(13n))),
            Mc.M.inc(13n)]),
            Mc.M.poison(13n)),
          Mc.M.put(8n, 7n, Mc.M.g(13n))])), Mc.M.do([
        Cr.Cir.Stmt.make{13n,
          Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(5n)), Mc.M.c(255)), Mc.M.c(Mc.F.build())), Mc.M.shl(Mc.M.entry(1n, Mc.M.g(5n)), Mc.M.c(13))),
          Mc.M.g(4n), Mc.M.f(2n, Mc.M.g(5n)), Mc.M.f(3n, Mc.M.g(5n))},
        Mc.M.put(8n, 7n, Mc.M.g(13n)),
        Mc.M.set(4n, Mc.M.g(13n)),
        Mc.M.set(6n, Mc.M.g(9n))])), Sp, b, x => lp.TW(funcs, e, x), Lg.No, v1, ec1,
      Equal.trans(Bool, U32.is_zero(v1), Bool.not(b1 && b2), False{}, lp.p.andz(b1, b2),
        Equal.cong(Bool, Bool, w => Bool.not(w), b1 && b2, True{}, h1)),
      lp.p.c_share(funcs, e, g, ih0, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud, kf0, hcs, h1)),
    h1 => ih0 => kf0 => lp.p.tif_f(funcs, Mc.M.and(Mc.M.lt(Mc.M.fv(g5), Mc.M.c(Mc.F.fv_max())), Mc.M.le(Mc.M.fv(g5), Mc.M.g(9n))), Mc.M.inc(5n), Mc.M.if(Mc.M.eq(Mc.M.tag(g5), Mc.M.c(Mc.T.var())), Mc.M.if(Mc.M.lt(Mc.M.f(2n, g5), Mc.M.g(9n)), Mc.M.inc(5n), Mc.M.do([
          Mc.M.set(12n, Mc.M.sub(Mc.M.f(2n, Mc.M.g(5n)), Mc.M.g(9n))),
          Mc.M.if(Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), Mc.M.do([
            Mc.M.set(13n, Mc.M.g(1n)),
            Mc.M.nth_in(12n, 13n),
            Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(13n))),
            Mc.M.inc(13n)]),
            Mc.M.poison(13n)),
          Mc.M.put(8n, 7n, Mc.M.g(13n))])), Mc.M.do([
        Cr.Cir.Stmt.make{13n,
          Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(5n)), Mc.M.c(255)), Mc.M.c(Mc.F.build())), Mc.M.shl(Mc.M.entry(1n, Mc.M.g(5n)), Mc.M.c(13))),
          Mc.M.g(4n), Mc.M.f(2n, Mc.M.g(5n)), Mc.M.f(3n, Mc.M.g(5n))},
        Mc.M.put(8n, 7n, Mc.M.g(13n)),
        Mc.M.set(4n, Mc.M.g(13n)),
        Mc.M.set(6n, Mc.M.g(9n))])), Sp, b, x => lp.TW(funcs, e, x), Lg.No, v1, ec1,
      Equal.trans(Bool, U32.is_zero(v1), Bool.not(b1 && b2), True{}, lp.p.andz(b1, b2),
        Equal.cong(Bool, Bool, w => Bool.not(w), b1 && b2, False{}, h1)),
      K.bool.case(b3, lp.NT(funcs, e, g) -> lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv) -> Lg.Tot.go(funcs, True{}, Mc.M.if(Mc.M.eq(Mc.M.tag(g5), Mc.M.c(Mc.T.var())), Mc.M.if(Mc.M.lt(Mc.M.f(2n, g5), Mc.M.g(9n)), Mc.M.inc(5n), Mc.M.do([
          Mc.M.set(12n, Mc.M.sub(Mc.M.f(2n, Mc.M.g(5n)), Mc.M.g(9n))),
          Mc.M.if(Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), Mc.M.do([
            Mc.M.set(13n, Mc.M.g(1n)),
            Mc.M.nth_in(12n, 13n),
            Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(13n))),
            Mc.M.inc(13n)]),
            Mc.M.poison(13n)),
          Mc.M.put(8n, 7n, Mc.M.g(13n))])), Mc.M.do([
        Cr.Cir.Stmt.make{13n,
          Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(5n)), Mc.M.c(255)), Mc.M.c(Mc.F.build())), Mc.M.shl(Mc.M.entry(1n, Mc.M.g(5n)), Mc.M.c(13))),
          Mc.M.g(4n), Mc.M.f(2n, Mc.M.g(5n)), Mc.M.f(3n, Mc.M.g(5n))},
        Mc.M.put(8n, 7n, Mc.M.g(13n)),
        Mc.M.set(4n, Mc.M.g(13n)),
        Mc.M.set(6n, Mc.M.g(9n))])), Sp, b, x => lp.TW(funcs, e, x), Lg.No),
        h2 => ih1 => kf1 => lp.p.tif_t(funcs, Mc.M.eq(Mc.M.tag(g5), Mc.M.c(Mc.T.var())), Mc.M.if(Mc.M.lt(Mc.M.f(2n, g5), Mc.M.g(9n)), Mc.M.inc(5n), Mc.M.do([
          Mc.M.set(12n, Mc.M.sub(Mc.M.f(2n, Mc.M.g(5n)), Mc.M.g(9n))),
          Mc.M.if(Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), Mc.M.do([
            Mc.M.set(13n, Mc.M.g(1n)),
            Mc.M.nth_in(12n, 13n),
            Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(13n))),
            Mc.M.inc(13n)]),
            Mc.M.poison(13n)),
          Mc.M.put(8n, 7n, Mc.M.g(13n))])), Mc.M.do([
        Cr.Cir.Stmt.make{13n,
          Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(5n)), Mc.M.c(255)), Mc.M.c(Mc.F.build())), Mc.M.shl(Mc.M.entry(1n, Mc.M.g(5n)), Mc.M.c(13))),
          Mc.M.g(4n), Mc.M.f(2n, Mc.M.g(5n)), Mc.M.f(3n, Mc.M.g(5n))},
        Mc.M.put(8n, 7n, Mc.M.g(13n)),
        Mc.M.set(4n, Mc.M.g(13n)),
        Mc.M.set(6n, Mc.M.g(9n))]), Sp, b, x => lp.TW(funcs, e, x), Lg.No,
          Bool.to_u32(b3), ec2, lp.p.nz_of(b3, h2),
          K.bool.case(b4, lp.NT(funcs, e, g) -> lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv) -> Lg.Tot.go(funcs, True{}, Mc.M.if(Mc.M.lt(Mc.M.f(2n, g5), Mc.M.g(9n)), Mc.M.inc(5n), Mc.M.do([
          Mc.M.set(12n, Mc.M.sub(Mc.M.f(2n, Mc.M.g(5n)), Mc.M.g(9n))),
          Mc.M.if(Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), Mc.M.do([
            Mc.M.set(13n, Mc.M.g(1n)),
            Mc.M.nth_in(12n, 13n),
            Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(13n))),
            Mc.M.inc(13n)]),
            Mc.M.poison(13n)),
          Mc.M.put(8n, 7n, Mc.M.g(13n))])), Sp, b, x => lp.TW(funcs, e, x), Lg.No),
            h3 => ih2 => kf2 => lp.p.tif_t(funcs, Mc.M.lt(Mc.M.f(2n, g5), Mc.M.g(9n)), Mc.M.inc(5n), Mc.M.do([
          Mc.M.set(12n, Mc.M.sub(Mc.M.f(2n, Mc.M.g(5n)), Mc.M.g(9n))),
          Mc.M.if(Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), Mc.M.do([
            Mc.M.set(13n, Mc.M.g(1n)),
            Mc.M.nth_in(12n, 13n),
            Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(13n))),
            Mc.M.inc(13n)]),
            Mc.M.poison(13n)),
          Mc.M.put(8n, 7n, Mc.M.g(13n))]), Sp, b, x => lp.TW(funcs, e, x), Lg.No,
              Bool.to_u32(b4), ec3, lp.p.nz_of(b4, h3),
              lp.p.c_bvar(funcs, e, g, ih2, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud, kf2, hcs, h1, h2, h3)),
            h3 => ih2 => kf2 => lp.p.tif_f(funcs, Mc.M.lt(Mc.M.f(2n, g5), Mc.M.g(9n)), Mc.M.inc(5n), Mc.M.do([
          Mc.M.set(12n, Mc.M.sub(Mc.M.f(2n, Mc.M.g(5n)), Mc.M.g(9n))),
          Mc.M.if(Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), Mc.M.do([
            Mc.M.set(13n, Mc.M.g(1n)),
            Mc.M.nth_in(12n, 13n),
            Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(13n))),
            Mc.M.inc(13n)]),
            Mc.M.poison(13n)),
          Mc.M.put(8n, 7n, Mc.M.g(13n))]), Sp, b, x => lp.TW(funcs, e, x), Lg.No,
              Bool.to_u32(b4), ec3, lp.p.z_of(b4, h3),
              lp.p.c_fvar(funcs, e, g, ih2, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud, kf2, hcs, h1, h2, h3)))(ih1, kf1)),
        h2 => ih1 => kf1 => lp.p.tif_f(funcs, Mc.M.eq(Mc.M.tag(g5), Mc.M.c(Mc.T.var())), Mc.M.if(Mc.M.lt(Mc.M.f(2n, g5), Mc.M.g(9n)), Mc.M.inc(5n), Mc.M.do([
          Mc.M.set(12n, Mc.M.sub(Mc.M.f(2n, Mc.M.g(5n)), Mc.M.g(9n))),
          Mc.M.if(Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), Mc.M.do([
            Mc.M.set(13n, Mc.M.g(1n)),
            Mc.M.nth_in(12n, 13n),
            Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(13n))),
            Mc.M.inc(13n)]),
            Mc.M.poison(13n)),
          Mc.M.put(8n, 7n, Mc.M.g(13n))])), Mc.M.do([
        Cr.Cir.Stmt.make{13n,
          Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(5n)), Mc.M.c(255)), Mc.M.c(Mc.F.build())), Mc.M.shl(Mc.M.entry(1n, Mc.M.g(5n)), Mc.M.c(13))),
          Mc.M.g(4n), Mc.M.f(2n, Mc.M.g(5n)), Mc.M.f(3n, Mc.M.g(5n))},
        Mc.M.put(8n, 7n, Mc.M.g(13n)),
        Mc.M.set(4n, Mc.M.g(13n)),
        Mc.M.set(6n, Mc.M.g(9n))]), Sp, b, x => lp.TW(funcs, e, x), Lg.No,
          Bool.to_u32(b3), ec2, lp.p.z_of(b3, h2),
          lp.p.c_push(funcs, e, g, ih1, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13, hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud, kf1, hcs, h1, h2)))(ih0, kf0)))(ih, kf)

def lp.fld(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +g: Nat, ih: lp.NT(funcs, e, g)) -> lp.FT(funcs, e, g):
  P => s => n => k => cj => cjk => m => fr => nx => pg => A => B => nw => rsv => a5 => a7 => a8 => a9 => a11 => a12 => a13 =>
    hgi => hgd => hla => hnl => hnb => htd => hkf => hk => hfk => hbk => htg => hmb => hbl => hsrc => hin => hds => hcj => hbud => kf => (
    +hn : {K.Mem(lp.LA(e, nw), n) == True{} : Bool} =
      (%Equal.sym(List<&2, U32>, lp.LA(e, nw), List.append(&2, U32, A, Con{n, B}), hla) : {K.Mem(_, n) == True{} : Bool};
        lp.mem_app_mid(A, n, B))
    +hc = lp.gi_cell(e, m, fr, nx, pg, nw, n, hgi, hn)
    lp.fhead(funcs, e, n, k, cj, cjk, s, m, fr, nx, pg, a5, a7, a8, a9, a11, a12, a13,
      K.bool.and_l(Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), n), Bool.not(U32.is_zero(n)), hc),
      K.bool.not_t(U32.is_zero(n), K.bool.and_r(Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), n), Bool.not(U32.is_zero(n)), hc)),
      htd, hkf, hk, hfk,
      Equal.trans(U32, U32.add(U32.from_nat(cj), lp.BU(lp.m1(m, n, k), n, U32.from_nat(k))),
        U32.add(U32.from_nat(cj), lp.BU(m, n, U32.from_nat(k))), U32.from_nat(cjk),
        Equal.cong(U32, U32, v => U32.add(U32.from_nat(cj), v), lp.BU(lp.m1(m, n, k), n, U32.from_nat(k)), lp.BU(m, n, U32.from_nat(k)),
          lp.bu_m1(e, m, fr, nx, pg, nw, n, k, hgi, hn, htd, hkf, hk, htg)), hbk),
      lp.p.tblc(e, m, fr, nx, pg, nw, n, k, hgi, htd, hkf, hk, htg),
      lp.part(funcs, e, g, ih, P, s, n, k, cj, cjk, m, fr, nx, pg, A, B, nw, rsv, a11, a12, a13,
        hgi, hgd, hla, hnl, hnb, htd, hkf, hk, hfk, htg, hmb, hbl, hsrc, hin, hds, hcj, hbud, kf)))

# --- lp.f: the finish of a node (Fn.copy.finish and the return to the parent) ---

type lp.f.R3 is Data:
  lp.f.R3{a: U32, b: U32, c: U32}

# the loop's state at the cell n (register 8), back at its parent p (register 4),
# with the registers 11, 12, 13 of r
def lp.f.S3(+e: lp.E, +p: U32, +cj: Nat, +a5: U32, +a7: U32, +n: U32, +a9: U32, r: lp.f.R3,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32) -> Cr.Cir.State:
  match r:
    case lp.f.R3{a11, a12, a13}:
      lp.St(e, p, cj, a5, a7, n, a9, a11, a12, a13, m, fr, nx, pg)

def lp.f.r11(r: lp.f.R3) -> U32:
  match r:
    case lp.f.R3{a, _, _}:
      a

def lp.f.r13(r: lp.f.R3) -> U32:
  match r:
    case lp.f.R3{_, _, c}:
      c

def lp.f.tset(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +ex: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval.in(True{}, ex, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}, q: Q(Lg.St.set(st, r, v))) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.set{r, ex}, st, b, Q, H):
  Lg.tot.of_wp.go(funcs, True{}, Cr.Cir.Stmt.set{r, ex}, st, b, _ => x => Q(x), H,
    P.cp.wp_set(funcs, True{}, r, ex, st, b, _ => x => Q(x), H, v, he, hr, q))

# a `when` that sets register 11, then rest
def lp.f.w11(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +p: U32, +cj: Nat, +a5: U32, +a7: U32, +n: U32, +a9: U32,
  +a11: U32, +a12: U32, +a13: U32, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32,
  +c: Cr.Cir.Expr, +ex: Cr.Cir.Expr, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval.in(True{}, c, lp.St(e, p, cj, a5, a7, n, a9, a11, a12, a13, m, fr, nx, pg)) == Some{v} : Maybe<&2, U32>},
  +w: U32,
  hw: @+hnz: {U32.is_zero(v) == False{} : Bool} ->
    {Cr.Cir.eval.in(True{}, ex, lp.St(e, p, cj, a5, a7, n, a9, a11, a12, a13, m, fr, nx, pg)) == Some{w} : Maybe<&2, U32>},
  q: Q(lp.St(e, p, cj, a5, a7, n, a9, Bool.pick(U32, U32.is_zero(v), a11, w), a12, a13, m, fr, nx, pg))) ->
  Lg.Tot.go(funcs, True{}, Mc.M.when(c, Mc.M.set(11n, ex)), lp.St(e, p, cj, a5, a7, n, a9, a11, a12, a13, m, fr, nx, pg), b, Q, H):
  +S = lp.St(e, p, cj, a5, a7, n, a9, a11, a12, a13, m, fr, nx, pg)
  -G = Q(lp.St(e, p, cj, a5, a7, n, a9, Bool.pick(U32, U32.is_zero(v), a11, w), a12, a13, m, fr, nx, pg)) ->
    Lg.Tot.go(funcs, True{}, Mc.M.when(c, Mc.M.set(11n, ex)), S, b, Q, H)
  K.bool.case(U32.is_zero(v), G,
    hz => q => lp.p.tif_f(funcs, c, Mc.M.set(11n, ex), Cr.Cir.Stmt.nop{}, S, b, Q, H, v, he, hz,
      lp.p.tnop(funcs, S, b, Q, H,
        (%hz : Q(lp.St(e, p, cj, a5, a7, n, a9, Bool.pick(U32, _, a11, w), a12, a13, m, fr, nx, pg)); q))),
    hnz => q => lp.p.tif_t(funcs, c, Mc.M.set(11n, ex), Cr.Cir.Stmt.nop{}, S, b, Q, H, v, he, hnz,
      lp.f.tset(funcs, 11n, ex, S, b, Q, H, w, hw(hnz), {==},
        (%hnz : Q(lp.St(e, p, cj, a5, a7, n, a9, Bool.pick(U32, _, a11, w), a12, a13, m, fr, nx, pg)); q))), q)

# a `when` that sets register 12, then rest
def lp.f.w12(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +p: U32, +cj: Nat, +a5: U32, +a7: U32, +n: U32, +a9: U32,
  +a11: U32, +a12: U32, +a13: U32, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32,
  +c: Cr.Cir.Expr, +ex: Cr.Cir.Expr, +rest: Cr.Cir.Stmt, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval.in(True{}, c, lp.St(e, p, cj, a5, a7, n, a9, a11, a12, a13, m, fr, nx, pg)) == Some{v} : Maybe<&2, U32>},
  +w: U32,
  hw: @+hnz: {U32.is_zero(v) == False{} : Bool} ->
    {Cr.Cir.eval.in(True{}, ex, lp.St(e, p, cj, a5, a7, n, a9, a11, a12, a13, m, fr, nx, pg)) == Some{w} : Maybe<&2, U32>},
  t: Lg.Tot.go(funcs, True{}, rest, lp.St(e, p, cj, a5, a7, n, a9, a11, Bool.pick(U32, U32.is_zero(v), a12, w), a13, m, fr, nx, pg), b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.when(c, Mc.M.set(12n, ex)), rest},
    lp.St(e, p, cj, a5, a7, n, a9, a11, a12, a13, m, fr, nx, pg), b, Q, H):
  +S = lp.St(e, p, cj, a5, a7, n, a9, a11, a12, a13, m, fr, nx, pg)
  -Q2 : Cr.Cir.State -> Type = x => Lg.Tot.go(funcs, True{}, rest, x, b, Q, H)
  -G = Lg.Tot.go(funcs, True{}, rest, lp.St(e, p, cj, a5, a7, n, a9, a11, Bool.pick(U32, U32.is_zero(v), a12, w), a13, m, fr, nx, pg), b, Q, H) ->
    Lg.Tot.go(funcs, True{}, Mc.M.when(c, Mc.M.set(12n, ex)), S, b, Q2, H)
  Lg.tot.seq.go(funcs, True{}, Mc.M.when(c, Mc.M.set(12n, ex)), rest, S, b, Q, H,
    K.bool.case(U32.is_zero(v), G,
      hz => t => lp.p.tif_f(funcs, c, Mc.M.set(12n, ex), Cr.Cir.Stmt.nop{}, S, b, Q2, H, v, he, hz,
        lp.p.tnop(funcs, S, b, Q2, H,
          (%hz : Lg.Tot.go(funcs, True{}, rest, lp.St(e, p, cj, a5, a7, n, a9, a11, Bool.pick(U32, _, a12, w), a13, m, fr, nx, pg), b, Q, H); t))),
      hnz => t => lp.p.tif_t(funcs, c, Mc.M.set(12n, ex), Cr.Cir.Stmt.nop{}, S, b, Q2, H, v, he, hnz,
        lp.f.tset(funcs, 12n, ex, S, b, Q2, H, w, hw(hnz), {==},
          (%hnz : Lg.Tot.go(funcs, True{}, rest, lp.St(e, p, cj, a5, a7, n, a9, a11, Bool.pick(U32, _, a12, w), a13, m, fr, nx, pg), b, Q, H); t))), t))

# the new fv of fv_part: c the fv so far, t1 the kid's fv, t2 the binders above it
def lp.f.e4(+c: U32, +t1: U32, +t2: U32) -> U32:
  Bool.pick(U32, U32.is_zero(Bool.to_u32(U32.is_ne(c, 524287))), c, U32.sub(t1, t2))

def lp.f.e3(+c: U32, +t1: U32, +t2: U32) -> U32:
  Bool.pick(U32, U32.is_zero(Bool.to_u32(U32.is_gt(U32.sub(t1, t2), c))), c, lp.f.e4(c, t1, t2))

def lp.f.e2(+c: U32, +t1: U32, +t2: U32) -> U32:
  Bool.pick(U32, U32.is_zero(Bool.to_u32(U32.is_gt(t1, t2))), c, lp.f.e3(c, t1, t2))

def lp.f.st11(+c: U32, +t1: U32, +t2: U32) -> U32:
  Bool.pick(U32, U32.is_zero(Bool.to_u32(U32.is_eq(t1, 524287))), lp.f.e2(c, t1, t2), 524287)

def lp.f.X4() -> Cr.Cir.Stmt:
  Mc.M.when(Mc.M.ne(Mc.M.g(11n), Mc.M.c(Mc.F.fv_max())), Mc.M.set(11n, Mc.M.sub(Mc.M.g(12n), Mc.M.g(13n))))

def lp.f.X3() -> Cr.Cir.Stmt:
  Mc.M.when(Mc.M.gt(Mc.M.sub(Mc.M.g(12n), Mc.M.g(13n)), Mc.M.g(11n)), lp.f.X4())

def lp.f.X2() -> Cr.Cir.Stmt:
  Mc.M.when(Mc.M.gt(Mc.M.g(12n), Mc.M.g(13n)), lp.f.X3())

def lp.f.X1() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.g(12n), Mc.M.c(Mc.F.fv_max())), Mc.M.set(11n, Mc.M.c(Mc.F.fv_max())), lp.f.X2())

# the `when`s under the inner `if` of fv_part
def lp.f.w2(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +p: U32, +cj: Nat, +a5: U32, +a7: U32, +n: U32, +a9: U32,
  +c: U32, +t1: U32, +t2: U32, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32,
  +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  q: Q(lp.St(e, p, cj, a5, a7, n, a9, lp.f.e2(c, t1, t2), t1, t2, m, fr, nx, pg))) ->
  Lg.Tot.go(funcs, True{}, lp.f.X2(), lp.St(e, p, cj, a5, a7, n, a9, c, t1, t2, m, fr, nx, pg), b, Q, H):
  +S = lp.St(e, p, cj, a5, a7, n, a9, c, t1, t2, m, fr, nx, pg)
  +v2 = Bool.to_u32(U32.is_gt(t1, t2))
  +v3 = Bool.to_u32(U32.is_gt(U32.sub(t1, t2), c))
  -G = Q(lp.St(e, p, cj, a5, a7, n, a9, lp.f.e2(c, t1, t2), t1, t2, m, fr, nx, pg)) -> Lg.Tot.go(funcs, True{}, lp.f.X2(), S, b, Q, H)
  K.bool.case(U32.is_zero(v2), G,
    hz2 => q => lp.p.tif_f(funcs, Mc.M.gt(Mc.M.g(12n), Mc.M.g(13n)), lp.f.X3(), Cr.Cir.Stmt.nop{}, S, b, Q, H, v2, {==}, hz2,
      lp.p.tnop(funcs, S, b, Q, H,
        (%hz2 : Q(lp.St(e, p, cj, a5, a7, n, a9, Bool.pick(U32, _, c, lp.f.e3(c, t1, t2)), t1, t2, m, fr, nx, pg)); q))),
    hnz2 => q => (
      q3 : Q(lp.St(e, p, cj, a5, a7, n, a9, lp.f.e3(c, t1, t2), t1, t2, m, fr, nx, pg)) =
        (%hnz2 : Q(lp.St(e, p, cj, a5, a7, n, a9, Bool.pick(U32, _, c, lp.f.e3(c, t1, t2)), t1, t2, m, fr, nx, pg)); q)
      lp.p.tif_t(funcs, Mc.M.gt(Mc.M.g(12n), Mc.M.g(13n)), lp.f.X3(), Cr.Cir.Stmt.nop{}, S, b, Q, H, v2, {==}, hnz2,
        K.bool.case(U32.is_zero(v3), Q(lp.St(e, p, cj, a5, a7, n, a9, lp.f.e3(c, t1, t2), t1, t2, m, fr, nx, pg)) -> Lg.Tot.go(funcs, True{}, lp.f.X3(), S, b, Q, H),
          hz3 => q3 => lp.p.tif_f(funcs, Mc.M.gt(Mc.M.sub(Mc.M.g(12n), Mc.M.g(13n)), Mc.M.g(11n)), lp.f.X4(), Cr.Cir.Stmt.nop{}, S, b, Q, H,
            v3, {==}, hz3,
            lp.p.tnop(funcs, S, b, Q, H,
              (%hz3 : Q(lp.St(e, p, cj, a5, a7, n, a9, Bool.pick(U32, _, c, lp.f.e4(c, t1, t2)), t1, t2, m, fr, nx, pg)); q3))),
          hnz3 => q3 => lp.p.tif_t(funcs, Mc.M.gt(Mc.M.sub(Mc.M.g(12n), Mc.M.g(13n)), Mc.M.g(11n)), lp.f.X4(), Cr.Cir.Stmt.nop{}, S, b, Q, H,
            v3, {==}, hnz3,
            lp.f.w11(funcs, e, p, cj, a5, a7, n, a9, c, t1, t2, m, fr, nx, pg,
              Mc.M.ne(Mc.M.g(11n), Mc.M.c(Mc.F.fv_max())), Mc.M.sub(Mc.M.g(12n), Mc.M.g(13n)), b, Q, H,
              Bool.to_u32(U32.is_ne(c, 524287)), {==}, U32.sub(t1, t2), hnz => {==},
              (%hnz3 : Q(lp.St(e, p, cj, a5, a7, n, a9, Bool.pick(U32, _, c, lp.f.e4(c, t1, t2)), t1, t2, m, fr, nx, pg)); q3))), q3))), q)

# the inner `if` of fv_part
def lp.f.ifx(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +p: U32, +cj: Nat, +a5: U32, +a7: U32, +n: U32, +a9: U32,
  +c: U32, +t1: U32, +t2: U32, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32,
  +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  q: Q(lp.St(e, p, cj, a5, a7, n, a9, lp.f.st11(c, t1, t2), t1, t2, m, fr, nx, pg))) ->
  Lg.Tot.go(funcs, True{}, lp.f.X1(), lp.St(e, p, cj, a5, a7, n, a9, c, t1, t2, m, fr, nx, pg), b, Q, H):
  +S = lp.St(e, p, cj, a5, a7, n, a9, c, t1, t2, m, fr, nx, pg)
  +v1 = Bool.to_u32(U32.is_eq(t1, 524287))
  +v2 = Bool.to_u32(U32.is_gt(t1, t2))
  +v3 = Bool.to_u32(U32.is_gt(U32.sub(t1, t2), c))
  +v4 = Bool.to_u32(U32.is_ne(c, 524287))
  -G = Q(lp.St(e, p, cj, a5, a7, n, a9, lp.f.st11(c, t1, t2), t1, t2, m, fr, nx, pg)) -> Lg.Tot.go(funcs, True{}, lp.f.X1(), S, b, Q, H)
  K.bool.case(U32.is_zero(v1), G,
    hz1 => q => (
      q2 : Q(lp.St(e, p, cj, a5, a7, n, a9, lp.f.e2(c, t1, t2), t1, t2, m, fr, nx, pg)) =
        (%hz1 : Q(lp.St(e, p, cj, a5, a7, n, a9, Bool.pick(U32, _, lp.f.e2(c, t1, t2), 524287), t1, t2, m, fr, nx, pg)); q)
      lp.p.tif_f(funcs, Mc.M.eq(Mc.M.g(12n), Mc.M.c(Mc.F.fv_max())), Mc.M.set(11n, Mc.M.c(Mc.F.fv_max())), lp.f.X2(), S, b, Q, H,
        v1, {==}, hz1,
        lp.f.w2(funcs, e, p, cj, a5, a7, n, a9, c, t1, t2, m, fr, nx, pg, b, Q, H, q2))),
    hnz1 => q => lp.p.tif_t(funcs, Mc.M.eq(Mc.M.g(12n), Mc.M.c(Mc.F.fv_max())), Mc.M.set(11n, Mc.M.c(Mc.F.fv_max())), lp.f.X2(), S, b, Q, H,
      v1, {==}, hnz1,
      lp.f.tset(funcs, 11n, Mc.M.c(Mc.F.fv_max()), S, b, Q, H, 524287, {==}, {==},
        (%hnz1 : Q(lp.St(e, p, cj, a5, a7, n, a9, Bool.pick(U32, _, lp.f.e2(c, t1, t2), 524287), t1, t2, m, fr, nx, pg)); q))), q)


# the table cell of n's tag
def lp.f.tc(+m: Cr.Cir.Cells, +n: U32) -> U32:
  U32.add(Mc.I.table(), Hp.Tg(m, n))

# M.entry(j, g8) reads the table's field j for the tag of the cell n in register 8
def lp.f.ent(+j: Nat, +st: Cr.Cir.State, +n: U32,
  +hg: {Cr.Cir.eval.in(True{}, Mc.M.g(8n), st) == Some{n} : Maybe<&2, U32>},
  +hcn: {Lg.St.is_cell(st, n) == True{} : Bool},
  +htc: {Lg.St.is_cell(st, lp.f.tc(Lg.St.cells(st), n)) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.entry(j, Mc.M.g(8n)), st) == Some{Hp.Fd(j, Lg.St.cells(st), lp.f.tc(Lg.St.cells(st), n))} : Maybe<&2, U32>}:
  +ef0 = P.cp.eval_field(True{}, 0n, Mc.M.g(8n), st, n, hg, hcn)
  +etag = P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(8n)), Mc.M.c(63), st, Hp.Fd(0n, Lg.St.cells(st), n), 63, ef0, {==})
  +etc = P.cp.eval_op(True{}, Cr.Cir.Op.add{}, Mc.M.c(Mc.I.table()), Mc.M.tag(Mc.M.g(8n)), st, Mc.I.table(), Hp.Tg(Lg.St.cells(st), n), {==}, etag)
  P.cp.eval_field(True{}, j, Mc.M.add(Mc.M.c(Mc.I.table()), Mc.M.tag(Mc.M.g(8n))), st, lp.f.tc(Lg.St.cells(st), n), etc, htc)

def lp.f.v0(+m: Cr.Cir.Cells, +n: U32, +bit: U32) -> U32:
  Bool.to_u32(U32.is_ne(U32.and(Hp.Fd(1n, m, lp.f.tc(m, n)), bit), 0))

def lp.f.t1(+m: Cr.Cir.Cells, +n: U32, +k: Nat) -> U32:
  U32.shrn(Hp.Fd(0n, m, Hp.Fd(k, m, n)), U32.to_nat(U32.and(13, 31)))

def lp.f.t2(+m: Cr.Cir.Cells, +n: U32, +shift: U32) -> U32:
  U32.and(U32.shrn(Hp.Fd(2n, m, lp.f.tc(m, n)), U32.to_nat(U32.and(shift, 31))), 3)

def lp.f.fvb(z: Bool, +m: Cr.Cir.Cells, +n: U32, +k: Nat, +shift: U32, r: lp.f.R3) -> lp.f.R3:
  match r:
    case lp.f.R3{+a, +b, +c}:
      Bool.pick(lp.f.R3, z, lp.f.R3{a, b, c}, lp.f.R3{lp.f.st11(a, lp.f.t1(m, n, k), lp.f.t2(m, n, shift)), lp.f.t1(m, n, k), lp.f.t2(m, n, shift)})

# the registers 11, 12, 13 after Fn.copy.fv_part(k, bit, shift)
def lp.f.fv3(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +bit: U32, +shift: U32, r: lp.f.R3) -> lp.f.R3:
  lp.f.fvb(U32.is_zero(lp.f.v0(m, n, bit)), m, n, k, shift, r)

def lp.f.fvp(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +p: U32, +cj: Nat, +a5: U32, +a7: U32, +n: U32, +a9: U32,
  r: lp.f.R3, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +k: Nat, +bit: U32, +shift: U32, +rest: Cr.Cir.Stmt,
  +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hcn: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), n) == True{} : Bool},
  +htc: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), lp.f.tc(m, n)) == True{} : Bool},
  hkc: @+h: {U32.is_zero(lp.f.v0(m, n, bit)) == False{} : Bool} -> {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), Hp.Fd(k, m, n)) == True{} : Bool},
  t: Lg.Tot.go(funcs, True{}, rest, lp.f.S3(e, p, cj, a5, a7, n, a9, lp.f.fv3(m, n, k, bit, shift, r), m, fr, nx, pg), b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.Fn.copy.fv_part(k, bit, shift), rest}, lp.f.S3(e, p, cj, a5, a7, n, a9, r, m, fr, nx, pg), b, Q, H):
  match r:
    case lp.f.R3{+a11, +a12, +a13}:
      +S = lp.St(e, p, cj, a5, a7, n, a9, a11, a12, a13, m, fr, nx, pg)
      +g8 = Mc.M.g(8n)
      +v0 = lp.f.v0(m, n, bit)
      +t1 = lp.f.t1(m, n, k)
      +t2 = lp.f.t2(m, n, shift)
      -Q2 : Cr.Cir.State -> Type = x => Lg.Tot.go(funcs, True{}, rest, x, b, Q, H)
      +cnd = Mc.M.ne(Mc.M.and(Mc.M.entry(1n, g8), Mc.M.c(bit)), Mc.M.c(0))
      +s12 = Mc.M.set(12n, Mc.M.fv(Mc.M.f(k, g8)))
      +s13 = Mc.M.set(13n, Mc.M.and(Mc.M.shr(Mc.M.entry(2n, g8), Mc.M.c(shift)), Mc.M.c(3)))
      +bdy = Mc.M.do([s12, s13, lp.f.X1()])
      +ee1 = lp.f.ent(1n, S, n, {==}, hcn, htc)
      +eand = P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.entry(1n, g8), Mc.M.c(bit), S, Hp.Fd(1n, m, lp.f.tc(m, n)), bit, ee1, {==})
      +ev0 = P.cp.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.and(Mc.M.entry(1n, g8), Mc.M.c(bit)), Mc.M.c(0), S,
        U32.and(Hp.Fd(1n, m, lp.f.tc(m, n)), bit), 0, eand, {==})
      -G = Lg.Tot.go(funcs, True{}, rest, lp.f.S3(e, p, cj, a5, a7, n, a9, lp.f.fvb(U32.is_zero(v0), m, n, k, shift, lp.f.R3{a11, a12, a13}), m, fr, nx, pg), b, Q, H) ->
        Lg.Tot.go(funcs, True{}, Mc.M.when(cnd, bdy), S, b, Q2, H)
      Lg.tot.seq.go(funcs, True{}, Mc.M.when(cnd, bdy), rest, S, b, Q, H,
        K.bool.case(U32.is_zero(v0), G,
          hz => t => lp.p.tif_f(funcs, cnd, bdy, Cr.Cir.Stmt.nop{}, S, b, Q2, H, v0, ev0, hz,
            lp.p.tnop(funcs, S, b, Q2, H,
              (%hz : Lg.Tot.go(funcs, True{}, rest, lp.f.S3(e, p, cj, a5, a7, n, a9, lp.f.fvb(_, m, n, k, shift, lp.f.R3{a11, a12, a13}), m, fr, nx, pg), b, Q, H); t))),
          hnz => t => (
            +ekid = P.cp.eval_field(True{}, k, g8, S, n, {==}, hcn)
            +ekf0 = P.cp.eval_field(True{}, 0n, Mc.M.f(k, g8), S, Hp.Fd(k, m, n), ekid, hkc(hnz))
            +et1 = P.cp.eval_op(True{}, Cr.Cir.Op.shr_u{}, Mc.M.f(0n, Mc.M.f(k, g8)), Mc.M.c(13), S, Hp.Fd(0n, m, Hp.Fd(k, m, n)), 13, ekf0, {==})
            +S1 = Lg.St.set(S, 12n, t1)
            +ee2 = lp.f.ent(2n, S1, n, {==}, hcn, htc)
            +esh = P.cp.eval_op(True{}, Cr.Cir.Op.shr_u{}, Mc.M.entry(2n, g8), Mc.M.c(shift), S1, Hp.Fd(2n, m, lp.f.tc(m, n)), shift, ee2, {==})
            +et2 = P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.shr(Mc.M.entry(2n, g8), Mc.M.c(shift)), Mc.M.c(3), S1,
              U32.shrn(Hp.Fd(2n, m, lp.f.tc(m, n)), U32.to_nat(U32.and(shift, 31))), 3, esh, {==})
            lp.p.tif_t(funcs, cnd, bdy, Cr.Cir.Stmt.nop{}, S, b, Q2, H, v0, ev0, hnz,
              lp.p.tset_seq(funcs, 12n, Mc.M.fv(Mc.M.f(k, g8)), Mc.M.do([s13, lp.f.X1()]), S, b, Q2, H, t1, et1, {==},
                lp.p.tset_seq(funcs, 13n, Mc.M.and(Mc.M.shr(Mc.M.entry(2n, g8), Mc.M.c(shift)), Mc.M.c(3)), Mc.M.do([lp.f.X1()]), S1, b, Q2, H,
                  t2, et2, {==},
                  lp.p.tlast(funcs, lp.f.X1(), Lg.St.set(S1, 13n, t2), b, Q2, H,
                    lp.f.ifx(funcs, e, p, cj, a5, a7, n, a9, a11, t1, t2, m, fr, nx, pg, b, Q2, H,
                      (%hnz : Lg.Tot.go(funcs, True{}, rest, lp.f.S3(e, p, cj, a5, a7, n, a9, lp.f.fvb(_, m, n, k, shift, lp.f.R3{a11, a12, a13}), m, fr, nx, pg), b, Q, H); t))))))), t))

# the DATA test of the finish: n is a Tup or a Con
def lp.f.vd(+m: Cr.Cir.Cells, +n: U32) -> U32:
  U32.or(Bool.to_u32(U32.is_eq(Hp.Tg(m, n), 10)), Bool.to_u32(U32.is_eq(Hp.Tg(m, n), 22)))

def lp.f.q(+m: Cr.Cir.Cells, +n: U32) -> U32:
  U32.and(U32.shrn(Hp.Fd(0n, m, n), U32.to_nat(U32.and(6, 31))), 3)

# M.data.of(f2, f3, q) at n
def lp.f.dof(+m: Cr.Cir.Cells, +n: U32) -> U32:
  U32.and(U32.and(Hp.Fd(0n, m, Hp.Fd(3n, m, n)), U32.or(Hp.Fd(0n, m, Hp.Fd(2n, m, n)), U32.sub(0, Bool.to_u32(U32.is_eq(lp.f.q(m, n), 0))))), 512)

def lp.f.D1(+m: Cr.Cir.Cells, +n: U32) -> U32:
  Bool.pick(U32, U32.is_zero(lp.f.vd(m, n)), 0, lp.f.dof(m, n))

# the flags (register 12) that the finish puts in n's header
def lp.f.D2(+m: Cr.Cir.Cells, +n: U32) -> U32:
  Bool.pick(U32, U32.is_zero(Bool.to_u32(U32.is_eq(Hp.Tg(m, n), 22))), lp.f.D1(m, n), U32.or(lp.f.D1(m, n), 256))

# n's final header, of the fv c11
def lp.f.HDR(+m: Cr.Cir.Cells, +n: U32, +c11: U32) -> U32:
  U32.or(U32.or(U32.and(Hp.Fd(0n, m, n), 255), lp.f.D2(m, n)), U32.shln(c11, U32.to_nat(U32.and(13, 31))))

def lp.f.M2(+m: Cr.Cir.Cells, +n: U32, +c11: U32) -> Cr.Cir.Cells:
  Cr.Cir.Cells.set(m, n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, n), lp.f.HDR(m, n, c11)))

def lp.f.TL() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(12n, Mc.M.c(0)),
    Mc.M.when(Mc.M.or(Mc.M.eq(Mc.M.tag(Mc.M.g(8n)), Mc.M.c(Mc.T.tup())), Mc.M.eq(Mc.M.tag(Mc.M.g(8n)), Mc.M.c(Mc.T.con()))),
      Mc.M.set(12n, Mc.M.data.of(Mc.M.f(2n, Mc.M.g(8n)), Mc.M.f(3n, Mc.M.g(8n)), Mc.M.q(Mc.M.g(8n))))),
    Mc.M.when(Mc.M.eq(Mc.M.tag(Mc.M.g(8n)), Mc.M.c(Mc.T.con())),
      Mc.M.set(12n, Mc.M.or(Mc.M.g(12n), Mc.M.c(Mc.F.value())))),
    Mc.M.st(0n, Mc.M.g(8n), Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(8n)), Mc.M.c(255)), Mc.M.g(12n)), Mc.M.shl(Mc.M.g(11n), Mc.M.c(13))))])

# the finish after its two fv_parts
def lp.f.ftl(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +p: U32, +cj: Nat, +a5: U32, +a7: U32, +n: U32, +a9: U32,
  r: lp.f.R3, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32,
  +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hcn: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), n) == True{} : Bool},
  hd2: @+h: {U32.is_zero(lp.f.vd(m, n)) == False{} : Bool} -> {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), Hp.Fd(2n, m, n)) == True{} : Bool},
  hd3: @+h: {U32.is_zero(lp.f.vd(m, n)) == False{} : Bool} -> {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), Hp.Fd(3n, m, n)) == True{} : Bool},
  q: Q(lp.St(e, p, cj, a5, a7, n, a9, lp.f.r11(r), lp.f.D2(m, n), lp.f.r13(r), lp.f.M2(m, n, lp.f.r11(r)), fr, nx, pg))) ->
  Lg.Tot.go(funcs, True{}, lp.f.TL(), lp.f.S3(e, p, cj, a5, a7, n, a9, r, m, fr, nx, pg), b, Q, H):
  match r:
    case lp.f.R3{+a11, +a12, +a13}:
      +g8 = Mc.M.g(8n)
      +S0 = lp.St(e, p, cj, a5, a7, n, a9, a11, 0, a13, m, fr, nx, pg)
      +ef0 = P.cp.eval_field(True{}, 0n, g8, S0, n, {==}, hcn)
      +etag = P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, g8), Mc.M.c(63), S0, Hp.Fd(0n, m, n), 63, ef0, {==})
      +eq1 = P.cp.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(g8), Mc.M.c(Mc.T.tup()), S0, Hp.Tg(m, n), 10, etag, {==})
      +eq2 = P.cp.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(g8), Mc.M.c(Mc.T.con()), S0, Hp.Tg(m, n), 22, etag, {==})
      +ev1 = P.cp.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.eq(Mc.M.tag(g8), Mc.M.c(Mc.T.tup())), Mc.M.eq(Mc.M.tag(g8), Mc.M.c(Mc.T.con())), S0,
        Bool.to_u32(U32.is_eq(Hp.Tg(m, n), 10)), Bool.to_u32(U32.is_eq(Hp.Tg(m, n), 22)), eq1, eq2)
      +f2 = Hp.Fd(2n, m, n)
      +f3 = Hp.Fd(3n, m, n)
      +esq = P.cp.eval_op(True{}, Cr.Cir.Op.shr_u{}, Mc.M.f(0n, g8), Mc.M.c(6), S0, Hp.Fd(0n, m, n), 6, ef0, {==})
      +eqv = P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.shr(Mc.M.f(0n, g8), Mc.M.c(6)), Mc.M.c(3), S0,
        U32.shrn(Hp.Fd(0n, m, n), U32.to_nat(U32.and(6, 31))), 3, esq, {==})
      +eqz = P.cp.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.q(g8), Mc.M.c(0), S0, lp.f.q(m, n), 0, eqv, {==})
      +esub = P.cp.eval_op(True{}, Cr.Cir.Op.sub{}, Mc.M.c(0), Mc.M.eq(Mc.M.q(g8), Mc.M.c(0)), S0, 0, Bool.to_u32(U32.is_eq(lp.f.q(m, n), 0)), {==}, eqz)
      +S1 = lp.St(e, p, cj, a5, a7, n, a9, a11, lp.f.D1(m, n), a13, m, fr, nx, pg)
      +S2 = lp.St(e, p, cj, a5, a7, n, a9, a11, lp.f.D2(m, n), a13, m, fr, nx, pg)
      +ef0b = P.cp.eval_field(True{}, 0n, g8, S1, n, {==}, hcn)
      +etagb = P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, g8), Mc.M.c(63), S1, Hp.Fd(0n, m, n), 63, ef0b, {==})
      +eq2b = P.cp.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(g8), Mc.M.c(Mc.T.con()), S1, Hp.Tg(m, n), 22, etagb, {==})
      +ef0c = P.cp.eval_field(True{}, 0n, g8, S2, n, {==}, hcn)
      +eand = P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, g8), Mc.M.c(255), S2, Hp.Fd(0n, m, n), 255, ef0c, {==})
      +eor1 = P.cp.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.and(Mc.M.f(0n, g8), Mc.M.c(255)), Mc.M.g(12n), S2,
        U32.and(Hp.Fd(0n, m, n), 255), lp.f.D2(m, n), eand, {==})
      +eshl = P.cp.eval_op(True{}, Cr.Cir.Op.shl{}, Mc.M.g(11n), Mc.M.c(13), S2, a11, 13, {==}, {==})
      +ehdr = P.cp.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.or(Mc.M.and(Mc.M.f(0n, g8), Mc.M.c(255)), Mc.M.g(12n)), Mc.M.shl(Mc.M.g(11n), Mc.M.c(13)), S2,
        U32.or(U32.and(Hp.Fd(0n, m, n), 255), lp.f.D2(m, n)), U32.shln(a11, U32.to_nat(U32.and(13, 31))), eor1, eshl)
      +hst = Mc.M.st(0n, g8, Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, g8), Mc.M.c(255)), Mc.M.g(12n)), Mc.M.shl(Mc.M.g(11n), Mc.M.c(13))))
      lp.p.tset_seq(funcs, 12n, Mc.M.c(0), Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.or(Mc.M.eq(Mc.M.tag(g8), Mc.M.c(Mc.T.tup())), Mc.M.eq(Mc.M.tag(g8), Mc.M.c(Mc.T.con()))),
          Mc.M.set(12n, Mc.M.data.of(Mc.M.f(2n, g8), Mc.M.f(3n, g8), Mc.M.q(g8)))),
          Mc.M.do([Mc.M.when(Mc.M.eq(Mc.M.tag(g8), Mc.M.c(Mc.T.con())), Mc.M.set(12n, Mc.M.or(Mc.M.g(12n), Mc.M.c(Mc.F.value())))), hst])},
        lp.St(e, p, cj, a5, a7, n, a9, a11, a12, a13, m, fr, nx, pg), b, Q, H, 0, {==}, {==},
        lp.f.w12(funcs, e, p, cj, a5, a7, n, a9, a11, 0, a13, m, fr, nx, pg,
          Mc.M.or(Mc.M.eq(Mc.M.tag(g8), Mc.M.c(Mc.T.tup())), Mc.M.eq(Mc.M.tag(g8), Mc.M.c(Mc.T.con()))),
          Mc.M.data.of(Mc.M.f(2n, g8), Mc.M.f(3n, g8), Mc.M.q(g8)),
          Mc.M.do([Mc.M.when(Mc.M.eq(Mc.M.tag(g8), Mc.M.c(Mc.T.con())), Mc.M.set(12n, Mc.M.or(Mc.M.g(12n), Mc.M.c(Mc.F.value())))), hst]),
          b, Q, H, lp.f.vd(m, n), ev1, lp.f.dof(m, n),
          hnz => (
            +e2 = P.cp.eval_field(True{}, 2n, g8, S0, n, {==}, hcn)
            +e3 = P.cp.eval_field(True{}, 3n, g8, S0, n, {==}, hcn)
            +e20 = P.cp.eval_field(True{}, 0n, Mc.M.f(2n, g8), S0, f2, e2, hd2(hnz))
            +e30 = P.cp.eval_field(True{}, 0n, Mc.M.f(3n, g8), S0, f3, e3, hd3(hnz))
            +eor2 = P.cp.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.f(0n, Mc.M.f(2n, g8)), Mc.M.sub(Mc.M.c(0), Mc.M.eq(Mc.M.q(g8), Mc.M.c(0))), S0,
              Hp.Fd(0n, m, f2), U32.sub(0, Bool.to_u32(U32.is_eq(lp.f.q(m, n), 0))), e20, esub)
            +ea1 = P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.f(3n, g8)),
              Mc.M.or(Mc.M.f(0n, Mc.M.f(2n, g8)), Mc.M.sub(Mc.M.c(0), Mc.M.eq(Mc.M.q(g8), Mc.M.c(0)))), S0,
              Hp.Fd(0n, m, f3), U32.or(Hp.Fd(0n, m, f2), U32.sub(0, Bool.to_u32(U32.is_eq(lp.f.q(m, n), 0)))), e30, eor2)
            P.cp.eval_op(True{}, Cr.Cir.Op.and{},
              Mc.M.and(Mc.M.f(0n, Mc.M.f(3n, g8)), Mc.M.or(Mc.M.f(0n, Mc.M.f(2n, g8)), Mc.M.sub(Mc.M.c(0), Mc.M.eq(Mc.M.q(g8), Mc.M.c(0))))),
              Mc.M.c(Mc.F.data()), S0,
              U32.and(Hp.Fd(0n, m, f3), U32.or(Hp.Fd(0n, m, f2), U32.sub(0, Bool.to_u32(U32.is_eq(lp.f.q(m, n), 0))))), 512, ea1, {==})),
          lp.f.w12(funcs, e, p, cj, a5, a7, n, a9, a11, lp.f.D1(m, n), a13, m, fr, nx, pg,
            Mc.M.eq(Mc.M.tag(g8), Mc.M.c(Mc.T.con())), Mc.M.or(Mc.M.g(12n), Mc.M.c(Mc.F.value())), Mc.M.do([hst]),
            b, Q, H, Bool.to_u32(U32.is_eq(Hp.Tg(m, n), 22)), eq2b, U32.or(lp.f.D1(m, n), 256),
            hnz => P.cp.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.g(12n), Mc.M.c(Mc.F.value()), S1, lp.f.D1(m, n), 256, {==}, {==}),
            lp.p.tstore_seq(funcs, 0n, g8, Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, g8), Mc.M.c(255)), Mc.M.g(12n)), Mc.M.shl(Mc.M.g(11n), Mc.M.c(13))),
              Cr.Cir.Stmt.nop{}, S2, b, Q, H, n, lp.f.HDR(m, n, a11), {==}, ehdr, hcn,
              lp.p.tnop(funcs, Lg.St.store(S2, 0n, n, lp.f.HDR(m, n, a11)), b, Q, H, q)))))

def lp.f.M1(+m: Cr.Cir.Cells, +n: U32) -> Cr.Cir.Cells:
  Cr.Cir.Cells.set(m, n, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, n), 1))

# the registers 11, 12, 13 after both fv_parts
def lp.f.r3(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32) -> lp.f.R3:
  lp.f.fv3(m, n, 3n, 2, 2, lp.f.fv3(m, n, 2n, 1, 0, lp.f.R3{0, a12, a13}))

# Fn.copy.finish at the cell n (register 8), then rest
def lp.f.fx(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +p: U32, +cj: Nat, +a5: U32, +a7: U32, +n: U32, +a9: U32,
  +a11: U32, +a12: U32, +a13: U32, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +rest: Cr.Cir.Stmt,
  +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hcn: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), n) == True{} : Bool},
  +htc: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), lp.f.tc(lp.f.M1(m, n), n)) == True{} : Bool},
  hk2: @+h: {U32.is_zero(lp.f.v0(lp.f.M1(m, n), n, 1)) == False{} : Bool} ->
    {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), Hp.Fd(2n, lp.f.M1(m, n), n)) == True{} : Bool},
  hk3: @+h: {U32.is_zero(lp.f.v0(lp.f.M1(m, n), n, 2)) == False{} : Bool} ->
    {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), Hp.Fd(3n, lp.f.M1(m, n), n)) == True{} : Bool},
  hd2: @+h: {U32.is_zero(lp.f.vd(lp.f.M1(m, n), n)) == False{} : Bool} ->
    {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), Hp.Fd(2n, lp.f.M1(m, n), n)) == True{} : Bool},
  hd3: @+h: {U32.is_zero(lp.f.vd(lp.f.M1(m, n), n)) == False{} : Bool} ->
    {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), Hp.Fd(3n, lp.f.M1(m, n), n)) == True{} : Bool},
  t: Lg.Tot.go(funcs, True{}, rest, lp.St(e, p, cj, a5, a7, n, a9, lp.f.r11(lp.f.r3(lp.f.M1(m, n), n, a12, a13)),
    lp.f.D2(lp.f.M1(m, n), n), lp.f.r13(lp.f.r3(lp.f.M1(m, n), n, a12, a13)),
    lp.f.M2(lp.f.M1(m, n), n, lp.f.r11(lp.f.r3(lp.f.M1(m, n), n, a12, a13))), fr, nx, pg), b, Q, H)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.Fn.copy.finish(), rest}, lp.St(e, p, cj, a5, a7, n, a9, a11, a12, a13, m, fr, nx, pg), b, Q, H):
  +g8 = Mc.M.g(8n)
  +M1 = lp.f.M1(m, n)
  +S = lp.St(e, p, cj, a5, a7, n, a9, a11, a12, a13, m, fr, nx, pg)
  -Q2 : Cr.Cir.State -> Type = x => Lg.Tot.go(funcs, True{}, rest, x, b, Q, H)
  +r2 = lp.f.fv3(M1, n, 2n, 1, 0, lp.f.R3{0, a12, a13})
  Lg.tot.seq.go(funcs, True{}, Mc.Fn.copy.finish(), rest, S, b, Q, H,
    lp.p.tstore_seq(funcs, 1n, g8, Mc.M.c(1),
      Cr.Cir.Stmt.seq{Mc.M.set(11n, Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.Fn.copy.fv_part(2n, 1, 0), Cr.Cir.Stmt.seq{Mc.Fn.copy.fv_part(3n, 2, 2), lp.f.TL()}}},
      S, b, Q2, H, n, 1, {==}, {==}, hcn,
      lp.p.tset_seq(funcs, 11n, Mc.M.c(0), Cr.Cir.Stmt.seq{Mc.Fn.copy.fv_part(2n, 1, 0), Cr.Cir.Stmt.seq{Mc.Fn.copy.fv_part(3n, 2, 2), lp.f.TL()}},
        Lg.St.store(S, 1n, n, 1), b, Q2, H, 0, {==}, {==},
        lp.f.fvp(funcs, e, p, cj, a5, a7, n, a9, lp.f.R3{0, a12, a13}, M1, fr, nx, pg, 2n, 1, 0,
          Cr.Cir.Stmt.seq{Mc.Fn.copy.fv_part(3n, 2, 2), lp.f.TL()}, b, Q2, H, hcn, htc, hk2,
          lp.f.fvp(funcs, e, p, cj, a5, a7, n, a9, r2, M1, fr, nx, pg, 3n, 2, 2, lp.f.TL(), b, Q2, H, hcn, htc, hk3,
            lp.f.ftl(funcs, e, p, cj, a5, a7, n, a9, lp.f.fv3(M1, n, 3n, 2, 2, r2), M1, fr, nx, pg, b, Q2, H, hcn, hd2, hd3, t))))))

# the registers 11, 12, 13 and the cells after the finish at n
def lp.f.V11(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32) -> U32:
  lp.f.r11(lp.f.r3(lp.f.M1(m, n), n, a12, a13))

def lp.f.V13(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32) -> U32:
  lp.f.r13(lp.f.r3(lp.f.M1(m, n), n, a12, a13))

def lp.f.Mf(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32) -> Cr.Cir.Cells:
  lp.f.M2(lp.f.M1(m, n), n, lp.f.V11(m, n, a12, a13))

# the loop's step at the cell n with nothing left to copy: the finish, then
# the return to the parent p at the depth cjp
def lp.f.run(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +n: U32, +p: U32, +cj: Nat, +cjp: Nat,
  +a5: U32, +a7: U32, +a8: U32, +a9: U32, +a11: U32, +a12: U32, +a13: U32, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32,
  +hcn: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), n) == True{} : Bool},
  +hnz: {U32.is_zero(n) == False{} : Bool},
  +htd0: {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == True{} : Bool},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +htc: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), lp.f.tc(lp.f.M1(m, n), n)) == True{} : Bool},
  hk2: @+h: {U32.is_zero(lp.f.v0(lp.f.M1(m, n), n, 1)) == False{} : Bool} ->
    {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), Hp.Fd(2n, lp.f.M1(m, n), n)) == True{} : Bool},
  hk3: @+h: {U32.is_zero(lp.f.v0(lp.f.M1(m, n), n, 2)) == False{} : Bool} ->
    {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), Hp.Fd(3n, lp.f.M1(m, n), n)) == True{} : Bool},
  hd2: @+h: {U32.is_zero(lp.f.vd(lp.f.M1(m, n), n)) == False{} : Bool} ->
    {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), Hp.Fd(2n, lp.f.M1(m, n), n)) == True{} : Bool},
  hd3: @+h: {U32.is_zero(lp.f.vd(lp.f.M1(m, n), n)) == False{} : Bool} ->
    {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), Hp.Fd(3n, lp.f.M1(m, n), n)) == True{} : Bool},
  +hp: {U32.is_zero(p) == False{} : Bool},
  +hpc: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), p) == True{} : Bool},
  +hptc: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), lp.f.tc(lp.f.Mf(m, n, a12, a13), p)) == True{} : Bool},
  +hpb: {U32.sub(U32.from_nat(cj), lp.BL(lp.f.Mf(m, n, a12, a13), p)) == U32.from_nat(cjp) : U32},
  k: lp.TW(funcs, e, lp.St(e, p, cjp, a5, a7, n, a9, lp.f.V11(m, n, a12, a13), lp.f.D2(lp.f.M1(m, n), n), lp.f.V13(m, n, a12, a13),
    lp.f.Mf(m, n, a12, a13), fr, nx, pg))) ->
  lp.TW(funcs, e, lp.St(e, n, cj, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg)):
  +S0 = lp.St(e, n, cj, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg)
  +b = lp.b(e)
  +g8 = Mc.M.g(8n)
  +g4 = Mc.M.g(4n)
  +h0 = Hp.Fd(0n, m, n)
  +S1 = Lg.St.set(S0, 8n, n)
  +Mf = lp.f.Mf(m, n, a12, a13)
  +S3 = lp.St(e, p, cj, a5, a7, n, a9, lp.f.V11(m, n, a12, a13), lp.f.D2(lp.f.M1(m, n), n), lp.f.V13(m, n, a12, a13), Mf, fr, nx, pg)
  -Qw : Cr.Cir.State -> Type = x => lp.TW(funcs, e, x)
  +ef1 = P.cp.eval_field(True{}, 0n, g8, S1, n, {==}, hcn)
  +hc1 = P.cp.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.todo(g8), Mc.M.c(0), S1, U32.and(h0, 24576), 0,
    P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, g8), Mc.M.c(24576), S1, h0, 24576, ef1, {==}), {==})
  +hz1 : {U32.is_zero(Bool.to_u32(U32.is_eq(U32.and(h0, 24576), 0))) == False{} : Bool} =
    (%Equal.sym(Bool, U32.is_zero(U32.and(h0, 24576)), True{}, htd0) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==})
  +ep1 : {Cr.Cir.eval.in(True{}, Mc.M.f(1n, g8), S1) == Some{p} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(1n, g8), S1), Some{Hp.Fd(1n, m, n)}, Some{p},
      P.cp.eval_field(True{}, 1n, g8, S1, n, {==}, hcn), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(1n, m, n), p, hf1))
  # the return: register 6 gets cj less the binders above p's last field
  +tcp = lp.f.tc(Mf, p)
  +hp0 = Hp.Fd(0n, Mf, p)
  +ep0 = P.cp.eval_field(True{}, 0n, g4, S3, p, {==}, hpc)
  +eptag = P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, g4), Mc.M.c(63), S3, hp0, 63, ep0, {==})
  +eptc = P.cp.eval_op(True{}, Cr.Cir.Op.add{}, Mc.M.c(Mc.I.table()), Mc.M.tag(g4), S3, Mc.I.table(), Hp.Tg(Mf, p), {==}, eptag)
  +ee1 = P.cp.eval_field(True{}, 1n, Mc.M.add(Mc.M.c(Mc.I.table()), Mc.M.tag(g4)), S3, tcp, eptc, hptc)
  +ee2 = P.cp.eval_field(True{}, 2n, Mc.M.add(Mc.M.c(Mc.I.table()), Mc.M.tag(g4)), S3, tcp, eptc, hptc)
  +etodo = P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, g4), Mc.M.c(24576), S3, hp0, 24576, ep0, {==})
  +eshr = P.cp.eval_op(True{}, Cr.Cir.Op.shr_u{}, Mc.M.todo(g4), Mc.M.c(13), S3, U32.and(hp0, 24576), 13, etodo, {==})
  +esub = P.cp.eval_op(True{}, Cr.Cir.Op.sub{}, Mc.M.entry(1n, g4), Mc.M.shr(Mc.M.todo(g4), Mc.M.c(13)), S3,
    Hp.Fd(1n, Mf, tcp), U32.shrn(U32.and(hp0, 24576), U32.to_nat(U32.and(13, 31))), ee1, eshr)
  +eand2 = P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.sub(Mc.M.entry(1n, g4), Mc.M.shr(Mc.M.todo(g4), Mc.M.c(13))), Mc.M.c(2), S3,
    U32.sub(Hp.Fd(1n, Mf, tcp), U32.shrn(U32.and(hp0, 24576), U32.to_nat(U32.and(13, 31)))), 2, esub, {==})
  +ecmp = P.cp.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.and(Mc.M.sub(Mc.M.entry(1n, g4), Mc.M.shr(Mc.M.todo(g4), Mc.M.c(13))), Mc.M.c(2)), Mc.M.c(2), S3,
    U32.and(U32.sub(Hp.Fd(1n, Mf, tcp), U32.shrn(U32.and(hp0, 24576), U32.to_nat(U32.and(13, 31)))), 2), 2, eand2, {==})
  +etl = P.cp.eval_pick(True{}, Mc.M.eq(Mc.M.and(Mc.M.sub(Mc.M.entry(1n, g4), Mc.M.shr(Mc.M.todo(g4), Mc.M.c(13))), Mc.M.c(2)), Mc.M.c(2)),
    Mc.M.c(3), Mc.M.c(2), S3,
    U32.is_eq(U32.and(U32.sub(Hp.Fd(1n, Mf, tcp), U32.shrn(U32.and(hp0, 24576), U32.to_nat(U32.and(13, 31)))), 2), 2), 3, 2, ecmp, {==}, {==})
  +TLp = lp.TL(Mf, p)
  +esk = P.cp.eval_op(True{}, Cr.Cir.Op.sub{}, Mc.M.todo.last(g4), Mc.M.c(2), S3, TLp, 2, etl, {==})
  +eshl = P.cp.eval_op(True{}, Cr.Cir.Op.shl{}, Mc.M.sub(Mc.M.todo.last(g4), Mc.M.c(2)), Mc.M.c(1), S3, U32.sub(TLp, 2), 1, esk, {==})
  +eshr2 = P.cp.eval_op(True{}, Cr.Cir.Op.shr_u{}, Mc.M.entry(2n, g4), Mc.M.shl(Mc.M.sub(Mc.M.todo.last(g4), Mc.M.c(2)), Mc.M.c(1)), S3,
    Hp.Fd(2n, Mf, tcp), U32.shln(U32.sub(TLp, 2), U32.to_nat(U32.and(1, 31))), ee2, eshl)
  +ebump = P.cp.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.shr(Mc.M.entry(2n, g4), Mc.M.shl(Mc.M.sub(Mc.M.todo.last(g4), Mc.M.c(2)), Mc.M.c(1))), Mc.M.c(3), S3,
    U32.shrn(Hp.Fd(2n, Mf, tcp), U32.to_nat(U32.and(U32.shln(U32.sub(TLp, 2), U32.to_nat(U32.and(1, 31))), 31))), 3, eshr2, {==})
  +eW : {Cr.Cir.eval.in(True{}, Mc.M.sub(Mc.M.g(6n), Mc.M.bump(g4, Mc.M.todo.last(g4))), S3) == Some{U32.from_nat(cjp)} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.sub(Mc.M.g(6n), Mc.M.bump(g4, Mc.M.todo.last(g4))), S3),
      Some{U32.sub(U32.from_nat(cj), lp.BL(Mf, p))}, Some{U32.from_nat(cjp)},
      P.cp.eval_op(True{}, Cr.Cir.Op.sub{}, Mc.M.g(6n), Mc.M.bump(g4, Mc.M.todo.last(g4)), S3, U32.from_nat(cj), lp.BL(Mf, p), {==}, ebump),
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.sub(U32.from_nat(cj), lp.BL(Mf, p)), U32.from_nat(cjp), hpb))
  +sW = Mc.M.when(Mc.M.ne(g4, Mc.M.c(0)), Mc.M.set(6n, Mc.M.sub(Mc.M.g(6n), Mc.M.bump(g4, Mc.M.todo.last(g4)))))
  Lg.tot.while.step.go(funcs, True{}, lp.Wc(), lp.Bd(), S0, b, lp.Q(funcs, e), Lg.No, Bool.to_u32(U32.is_ne(n, 0)), {==},
    (%Equal.sym(Bool, U32.is_zero(n), False{}, hnz) : {U32.is_zero(Bool.to_u32(Bool.not(_))) == False{} : Bool}; {==}),
    lp.p.tset_seq(funcs, 8n, g4, Cr.Cir.Stmt.seq{Mc.M.if(Mc.M.eq(Mc.M.todo(g8), Mc.M.c(0)), lp.Fin(), lp.Fld()), Cr.Cir.Stmt.nop{}},
      S0, b, Qw, Lg.No, n, {==}, {==},
      lp.p.tlast(funcs, Mc.M.if(Mc.M.eq(Mc.M.todo(g8), Mc.M.c(0)), lp.Fin(), lp.Fld()), S1, b, Qw, Lg.No,
        lp.p.tif_t(funcs, Mc.M.eq(Mc.M.todo(g8), Mc.M.c(0)), lp.Fin(), lp.Fld(), S1, b, Qw, Lg.No,
          Bool.to_u32(U32.is_eq(U32.and(h0, 24576), 0)), hc1, hz1,
          lp.p.tset_seq(funcs, 4n, Mc.M.f(1n, g8), Mc.M.do([Mc.Fn.copy.finish(), sW]), S1, b, Qw, Lg.No, p, ep1, {==},
            lp.f.fx(funcs, e, p, cj, a5, a7, n, a9, a11, a12, a13, m, fr, nx, pg, Mc.M.do([sW]), b, Qw, Lg.No,
              hcn, htc, hk2, hk3, hd2, hd3,
              lp.p.tlast(funcs, sW, S3, b, Qw, Lg.No,
                lp.p.tif_t(funcs, Mc.M.ne(g4, Mc.M.c(0)), Mc.M.set(6n, Mc.M.sub(Mc.M.g(6n), Mc.M.bump(g4, Mc.M.todo.last(g4)))),
                  Cr.Cir.Stmt.nop{}, S3, b, Qw, Lg.No, Bool.to_u32(U32.is_ne(p, 0)), {==},
                  (%Equal.sym(Bool, U32.is_zero(p), False{}, hp) : {U32.is_zero(Bool.to_u32(Bool.not(_))) == False{} : Bool}; {==}),
                  lp.f.tset(funcs, 6n, Mc.M.sub(Mc.M.g(6n), Mc.M.bump(g4, Mc.M.todo.last(g4))), S3, b, Qw, Lg.No,
                    U32.from_nat(cjp), eW, {==}, k)))))))))


# a kid's facts as data (lp.Kid, by cases)
type lp.f.KR<-e: lp.E, -Pk: lp.Pc, -k: Nat, -f: Nat, -s: U32, -n: U32, -cj: Nat, -m: Cr.Cir.Cells, -Nk: List<&2, U32>> is Data:
  lp.f.KR.v{hs: lp.Src(e, Pk, f, Hp.Fd(k, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj)), ho: lp.Out(e, Pk, Nat.add(f, lp.N0(e)), Hp.Fd(k, m, n), lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj), m), hw: {lp.AllW(Hp.V.cells(Nat.add(f, lp.N0(e)), m, Hp.Fd(k, m, n)), e, Nk) && HpC.cnt.sub(Nk, Hp.V.cells(Nat.add(f, lp.N0(e)), m, Hp.Fd(k, m, n))) == True{} : Bool}}

def lp.f.KD(z: Bool, +e: lp.E, +Pk: lp.Pc, +k: Nat, +f: Nat, +s: U32, +n: U32, +cj: Nat, +m: Cr.Cir.Cells,
  +Nk: List<&2, U32>) -> Data:
  match z:
    case True{}:
      {lp.KP{Hp.Fd(k, m, n), Nk} == lp.KP{Hp.Fd(k, lp.m0(e), s), Nil{}} : lp.KP}
    case False{}:
      lp.f.KR<e, Pk, k, f, s, n, cj, m, Nk>

def lp.f.kd(z: Bool, +e: lp.E, +Pk: lp.Pc, +k: Nat, +f: Nat, +s: U32, +n: U32, +cj: Nat, +m: Cr.Cir.Cells,
  +Nk: List<&2, U32>, h: lp.Kid(z, e, Pk, k, f, s, n, cj, m, Nk)) -> lp.f.KD(z, e, Pk, k, f, s, n, cj, m, Nk):
  match z:
    case True{}:
      h
    case False{}:
      lp.u3(lp.Src(e, Pk, f, Hp.Fd(k, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj)), lp.Out(e, Pk, Nat.add(f, lp.N0(e)), Hp.Fd(k, m, n), lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj), m), {lp.AllW(Hp.V.cells(Nat.add(f, lp.N0(e)), m, Hp.Fd(k, m, n)), e, Nk) && HpC.cnt.sub(Nk, Hp.V.cells(Nat.add(f, lp.N0(e)), m, Hp.Fd(k, m, n))) == True{} : Bool}, lp.f.KR<e, Pk, k, f, s, n, cj, m, Nk>, h, +a => +b => +c => lp.f.KR.v{a, b, c})

def lp.f.hd_td0(+m0: Cr.Cir.Cells, +s: U32) -> {U32.is_zero(U32.and(lp.Hd(m0, s, 0), 24576)) == True{} : Bool}:
  %Equal.sym(U32, U32.and(lp.Hd(m0, s, 0), 24576), U32.shln(U32.and(0, 3), 13n),
    Hs.hd.todo_of(Hp.Tg(m0, s), Hp.Qn(m0, s), Mc.F.build(), 0, lp.fits(m0, s, 0, {==}))) : {U32.is_zero(_) == True{} : Bool}
  {==}

# the store of field 1 keeps field 0
def lp.f.tg_m1(+m: Cr.Cir.Cells, +n: U32) -> {Hp.Tg(lp.f.M1(m, n), n) == Hp.Tg(m, n) : U32}:
  +z = Cr.Cir.Cells.get(m, n)
  +c1 = Cr.Cir.Cell.set(1n, z, 1)
  Equal.cong(U32, U32, w => U32.and(w, 63), Hp.Fd(0n, lp.f.M1(m, n), n), Hp.Fd(0n, m, n),
    Equal.trans(U32, Cr.Cir.Cell.get(0n, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, c1), n)), Cr.Cir.Cell.get(0n, c1), Cr.Cir.Cell.get(0n, z),
      Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(0n, w), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, c1), n), c1,
        PR.pr.cells_get_set_same(m, n, c1)),
      Lg.cell.get_set(1n, z, 1, 0n, {==}, {==})))

def lp.f.mem_app(xs: List<&2, U32>, +z: U32, +ys: List<&2, U32>, +c: U32, +h: {K.Mem(ys, c) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, xs, Con{z, ys}), c) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.or_r(U32.is_eq(z, c), K.Mem(ys, c), h)
    case Con{+w, rest}:
      K.bool.or_r(U32.is_eq(w, c), K.Mem(List.append(&2, U32, rest, Con{z, ys}), c), lp.f.mem_app(rest, z, ys, c, h))

def lp.f.mem_n(+e: lp.E, +n: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>) ->
  {K.Mem(lp.LA(e, lp.N23(n, nw0, N2, N3)), n) == True{} : Bool}:
  %lp.app_assoc(N3, N2, Con{n, nw0}) : {K.Mem(lp.LA(e, _), n) == True{} : Bool}
  %Equal.sym(List<&2, U32>, lp.LA(e, List.append(&2, U32, List.append(&2, U32, N3, N2), Con{n, nw0})),
    List.append(&2, U32, List.append(&2, U32, N3, N2), Con{n, lp.LA(e, nw0)}), lp.la_eq(e, List.append(&2, U32, N3, N2), n, nw0)) :
    {K.Mem(_, n) == True{} : Bool}
  lp.mem_app_mid(List.append(&2, U32, N3, N2), n, lp.LA(e, nw0))

def lp.f.mem_p(+e: lp.E, +n: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +p: U32,
  +h: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool}) -> {K.Mem(lp.LA(e, lp.N23(n, nw0, N2, N3)), p) == True{} : Bool}:
  %lp.app_assoc(N3, N2, Con{n, nw0}) : {K.Mem(lp.LA(e, _), p) == True{} : Bool}
  %Equal.sym(List<&2, U32>, lp.LA(e, List.append(&2, U32, List.append(&2, U32, N3, N2), Con{n, nw0})),
    List.append(&2, U32, List.append(&2, U32, N3, N2), Con{n, lp.LA(e, nw0)}), lp.la_eq(e, List.append(&2, U32, N3, N2), n, nw0)) :
    {K.Mem(_, p) == True{} : Bool}
  lp.f.mem_app(List.append(&2, U32, N3, N2), n, lp.LA(e, nw0), p, h)

# --- lp.f: frame facts of the finish (n is a new cell, apart from the rest) ---

def lp.f.or_ff(+a: Bool, +b: Bool, +ha: {a == False{} : Bool}, +hb: {b == False{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, ha) : {Bool.or(_, b) == False{} : Bool}
  %Equal.sym(Bool, b, False{}, hb) : {Bool.or(False{}, _) == False{} : Bool}
  {==}

def lp.f.nm_app_r(+xs: List<&2, U32>, +ys: List<&2, U32>, +z: U32,
  +h: {K.Mem(List.append(&2, U32, xs, ys), z) == False{} : Bool}) -> {K.Mem(ys, z) == False{} : Bool}:
  HpV.agree.or.tail.false(K.Mem(xs, z), K.Mem(ys, z),
    (%HpC.cnt.mem.append(xs, ys, z) : {_ == False{} : Bool}; h))

def lp.f.nm_app_l(+xs: List<&2, U32>, +ys: List<&2, U32>, +z: U32,
  +h: {K.Mem(List.append(&2, U32, xs, ys), z) == False{} : Bool}) -> {K.Mem(xs, z) == False{} : Bool}:
  HpV.agree.or.head.false(K.Mem(xs, z), K.Mem(ys, z),
    (%HpC.cnt.mem.append(xs, ys, z) : {_ == False{} : Bool}; h))

def lp.f.nm_sub(+xs: List<&2, U32>, +ys: List<&2, U32>, +z: U32,
  +hs: {HpC.cnt.sub(xs, ys) == True{} : Bool}, +hn: {K.Mem(ys, z) == False{} : Bool}) -> {K.Mem(xs, z) == False{} : Bool}:
  K.bool.case(K.Mem(xs, z), {K.Mem(xs, z) == False{} : Bool},
    ht => K.bool.ff({K.Mem(xs, z) == False{} : Bool}, (%hn : {_ == True{} : Bool}; HpC.cnt.sub.mem(xs, ys, z, hs, ht))),
    hf => hf)

# n, the cell being finished, is not among the live cells before it
def lp.f.ndn(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>,
  +N3: List<&2, U32>, +n: U32, +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool}) ->
  {K.Mem(lp.LA(e, nw0), n) == False{} : Bool}:
  +x = lp.x(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +L = lp.LA(e, lp.N23(n, nw0, N2, N3))
  +N32 = List.append(&2, U32, N3, N2)
  +hr = lp.gi_room(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3), hgi)
  +nd = P.cp.part_nodup_L_of(Hp.V.free(sv), x, sv, L, K.bool.and_l(Hp.Part(x, sv, L), Hp.Fix(x, sv), hr))
  +nd1 : {Hp.V.nodup(lp.LA(e, List.append(&2, U32, N32, Con{n, nw0}))) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, List.append(&2, U32, N32, Con{n, nw0}), lp.N23(n, nw0, N2, N3), lp.app_assoc(N3, N2, Con{n, nw0})) :
      {Hp.V.nodup(lp.LA(e, _)) == True{} : Bool}; nd)
  +nd2 : {Hp.V.nodup(List.append(&2, U32, N32, Con{n, lp.LA(e, nw0)})) == True{} : Bool} =
    (%lp.la_eq(e, N32, n, nw0) : {Hp.V.nodup(_) == True{} : Bool}; nd1)
  +nd3 = PR.pr.nodup_app_r(N32, Con{n, lp.LA(e, nw0)}, nd2)
  K.bool.not_t(K.Mem(lp.LA(e, nw0), n), K.bool.and_l(Bool.not(K.Mem(lp.LA(e, nw0), n)), Hp.V.nodup(lp.LA(e, nw0)), nd3))

# n is an own cell, so above the image
def lp.f.ngt(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>,
  +N3: List<&2, U32>, +n: U32, +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool}) ->
  N.Le(1n+U32.to_nat(Hp.Cx.im(lp.x(e))), U32.to_nat(n)):
  +x = lp.x(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +L = lp.LA(e, lp.N23(n, nw0, N2, N3))
  +hr = lp.gi_room(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3), hgi)
  +hf = K.bool.and_r(Hp.Part(x, sv, L), Hp.Fix(x, sv), hr)
  +ho = P.cp.room_mem_own(x, sv, L, n, hr, lp.f.mem_n(e, n, nw0, N2, N3))
  +L3 = Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), P.cp.fix_im_lt_fi(x, sv, hf))
  +L4 = Z.le.of(Hp.Cx.fi(x), n, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), n), U32.is_lt(n, Lg.St.next(sv)), ho))
  N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(n), L3, L4)

def lp.f.nm_L0(+e: lp.E, +nw0: List<&2, U32>, +n: U32, +h: {K.Mem(lp.LA(e, nw0), n) == False{} : Bool}) ->
  {K.Mem(lp.L0(e), n) == False{} : Bool}:
  HpV.agree.or.tail.false(U32.is_eq(lp.croot(e), n), K.Mem(lp.L0(e), n), lp.f.nm_app_r(nw0, Con{lp.croot(e), lp.L0(e)}, n, h))

def lp.f.nm_ln(+e: lp.E, +nw0: List<&2, U32>, +n: U32, +h: {K.Mem(lp.LA(e, nw0), n) == False{} : Bool}) ->
  {K.Mem(lp.LN(e, nw0), n) == False{} : Bool}:
  +h1 = lp.f.nm_app_l(nw0, Con{lp.croot(e), lp.L0(e)}, n, h)
  +hq = HpV.agree.or.head.false(U32.is_eq(lp.croot(e), n), K.Mem(lp.L0(e), n), lp.f.nm_app_r(nw0, Con{lp.croot(e), lp.L0(e)}, n, h))
  %Equal.sym(Bool, K.Mem(List.append(&2, U32, nw0, Con{lp.croot(e), Nil{}}), n), Bool.or(K.Mem(nw0, n), K.Mem(Con{lp.croot(e), Nil{}}, n)),
    HpC.cnt.mem.append(nw0, Con{lp.croot(e), Nil{}}, n)) : {_ == False{} : Bool}
  lp.f.or_ff(K.Mem(nw0, n), K.Mem(Con{lp.croot(e), Nil{}}, n), h1, lp.f.or_ff(U32.is_eq(lp.croot(e), n), False{}, hq, {==}))

# --- lp.f: the cell n after the finish (only n changes: field 1 to 1, field 0 to HDR) ---

def lp.f.fdn(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32, +j: Nat, +hj: {Nat.is_le(j, 3n) == True{} : Bool}) ->
  {Hp.Fd(j, lp.f.Mf(m, n, a12, a13), n) == Bool.pick(U32, Nat.is_eq(0n, j), lp.f.HDR(lp.f.M1(m, n), n, lp.f.V11(m, n, a12, a13)),
    Bool.pick(U32, Nat.is_eq(1n, j), 1, Hp.Fd(j, m, n))) : U32}:
  +M1 = lp.f.M1(m, n)
  +H = lp.f.HDR(M1, n, lp.f.V11(m, n, a12, a13))
  +z = Cr.Cir.Cells.get(m, n)
  +c1 = Cr.Cir.Cell.set(1n, z, 1)
  +c2 = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(M1, n), H)
  +e1 : {Hp.Fd(j, lp.f.Mf(m, n, a12, a13), n) == Cr.Cir.Cell.get(j, c2) : U32} =
    Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(j, w), Cr.Cir.Cells.get(Cr.Cir.Cells.set(M1, n, c2), n), c2, PR.pr.cells_get_set_same(M1, n, c2))
  +e2 = Lg.cell.get_set(0n, Cr.Cir.Cells.get(M1, n), H, j, {==}, hj)
  +e3 : {Cr.Cir.Cell.get(j, Cr.Cir.Cells.get(M1, n)) == Cr.Cir.Cell.get(j, c1) : U32} =
    Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(j, w), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, c1), n), c1, PR.pr.cells_get_set_same(m, n, c1))
  +e4 = Lg.cell.get_set(1n, z, 1, j, {==}, hj)
  +e34 = Equal.trans(U32, Cr.Cir.Cell.get(j, Cr.Cir.Cells.get(M1, n)), Cr.Cir.Cell.get(j, c1), Bool.pick(U32, Nat.is_eq(1n, j), 1, Cr.Cir.Cell.get(j, z)), e3, e4)
  +e5 = Equal.cong(U32, U32, w => Bool.pick(U32, Nat.is_eq(0n, j), H, w), Cr.Cir.Cell.get(j, Cr.Cir.Cells.get(M1, n)),
    Bool.pick(U32, Nat.is_eq(1n, j), 1, Cr.Cir.Cell.get(j, z)), e34)
  Equal.trans(U32, Hp.Fd(j, lp.f.Mf(m, n, a12, a13), n), Cr.Cir.Cell.get(j, c2), Bool.pick(U32, Nat.is_eq(0n, j), H, Bool.pick(U32, Nat.is_eq(1n, j), 1, Cr.Cir.Cell.get(j, z))),
    e1, Equal.trans(U32, Cr.Cir.Cell.get(j, c2), Bool.pick(U32, Nat.is_eq(0n, j), H, Cr.Cir.Cell.get(j, Cr.Cir.Cells.get(M1, n))),
      Bool.pick(U32, Nat.is_eq(0n, j), H, Bool.pick(U32, Nat.is_eq(1n, j), 1, Cr.Cir.Cell.get(j, z))), e2, e5))

def lp.f.get_ne(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32, +c: U32, +hne: {U32.is_eq(n, c) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(lp.f.Mf(m, n, a12, a13), c) == Cr.Cir.Cells.get(m, c) : Cr.Cir.Cell}:
  +M1 = lp.f.M1(m, n)
  +H = lp.f.HDR(M1, n, lp.f.V11(m, n, a12, a13))
  +c1 = Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, n), 1)
  +c2 = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(M1, n), H)
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(M1, n, c2), c), Cr.Cir.Cells.get(M1, c), Cr.Cir.Cells.get(m, c),
    PR.pr.cells_get_set_ne(M1, n, c2, c, hne), PR.pr.cells_get_set_ne(m, n, c1, c, hne))

# and over a pick, and over an or, that are 0
def lp.f.pk_and(c: Bool, +x: U32, +y: U32, +b: U32, +hx: {U32.and(x, b) == 0 : U32}, +hy: {U32.and(y, b) == 0 : U32}) ->
  {U32.and(Bool.pick(U32, c, x, y), b) == 0 : U32}:
  match c:
    case True{}:
      hx
    case False{}:
      hy

def lp.f.or_and(+x: U32, +y: U32, +b: U32, +hx: {U32.and(x, b) == 0 : U32}, +hy: {U32.and(y, b) == 0 : U32}) ->
  {U32.and(U32.or(x, y), b) == 0 : U32}:
  %Equal.sym(U32, U32.and(U32.or(x, y), b), U32.or(U32.and(x, b), U32.and(y, b)), Hs.mask.and_or(x, y, b)) : {_ == 0 : U32}
  %Equal.sym(U32, U32.and(x, b), 0, hx) : {U32.or(_, U32.and(y, b)) == 0 : U32}
  %Equal.sym(U32, U32.and(y, b), 0, hy) : {U32.or(0, _) == 0 : U32}
  {==}

def lp.f.d2_and(+m: Cr.Cir.Cells, +n: U32, +b: U32, +h5: {U32.and(512, b) == 0 : U32}, +h2: {U32.and(256, b) == 0 : U32}) ->
  {U32.and(lp.f.D2(m, n), b) == 0 : U32}:
  +A = U32.and(Hp.Fd(0n, m, Hp.Fd(3n, m, n)), U32.or(Hp.Fd(0n, m, Hp.Fd(2n, m, n)), U32.sub(0, Bool.to_u32(U32.is_eq(lp.f.q(m, n), 0)))))
  +hdof : {U32.and(lp.f.dof(m, n), b) == 0 : U32} =
    Equal.trans(U32, U32.and(U32.and(A, 512), b), U32.and(A, U32.and(512, b)), 0, Hs.mask.and_and(A, 512, b),
      (%Equal.sym(U32, U32.and(512, b), 0, h5) : {U32.and(A, _) == 0 : U32}; Hs.mask.and_zero(A)))
  +hd1 = lp.f.pk_and(U32.is_zero(lp.f.vd(m, n)), 0, lp.f.dof(m, n), b, Hs.mask.zero_and(b), hdof)
  lp.f.pk_and(U32.is_zero(Bool.to_u32(U32.is_eq(Hp.Tg(m, n), 22))), lp.f.D1(m, n), U32.or(lp.f.D1(m, n), 256), b, hd1,
    lp.f.or_and(lp.f.D1(m, n), 256, b, hd1, h2))

# a bit test b of the finish's header is the test of n's old low byte
def lp.f.hdr_and(+m: Cr.Cir.Cells, +n: U32, +c: U32, +b: U32, +h5: {U32.and(512, b) == 0 : U32}, +h2: {U32.and(256, b) == 0 : U32},
  +hs: {U32.shrn(b, U32.to_nat(U32.and(13, 31))) == 0 : U32}) ->
  {U32.and(lp.f.HDR(m, n, c), b) == U32.and(Hp.Fd(0n, m, n), U32.and(255, b)) : U32}:
  +sh = U32.to_nat(U32.and(13, 31))
  +f0 = Hp.Fd(0n, m, n)
  +lo = U32.and(f0, 255)
  +D = lp.f.D2(m, n)
  +hi = U32.shln(c, sh)
  +R = U32.and(f0, U32.and(255, b))
  +ehi : {U32.and(hi, b) == 0 : U32} =
    Equal.trans(U32, U32.and(hi, b), U32.shln(U32.and(c, U32.shrn(b, sh)), sh), 0, Hs.mask.and_shl(c, sh, b),
      (%Equal.sym(U32, U32.shrn(b, sh), 0, hs) : {U32.shln(U32.and(c, _), sh) == 0 : U32};
       Equal.cong(U32, U32, z => U32.shln(z, sh), U32.and(c, 0), 0, Hs.mask.and_zero(c))))
  %Equal.sym(U32, U32.and(U32.or(U32.or(lo, D), hi), b), U32.or(U32.and(U32.or(lo, D), b), U32.and(hi, b)), Hs.mask.and_or(U32.or(lo, D), hi, b)) : {_ == R : U32}
  %Equal.sym(U32, U32.and(U32.or(lo, D), b), U32.or(U32.and(lo, b), U32.and(D, b)), Hs.mask.and_or(lo, D, b)) : {U32.or(_, U32.and(hi, b)) == R : U32}
  %Equal.sym(U32, U32.and(lo, b), R, Hs.mask.and_and(f0, 255, b)) : {U32.or(U32.or(_, U32.and(D, b)), U32.and(hi, b)) == R : U32}
  %Equal.sym(U32, U32.and(D, b), 0, lp.f.d2_and(m, n, b, h5, h2)) : {U32.or(U32.or(R, _), U32.and(hi, b)) == R : U32}
  %Equal.sym(U32, U32.and(hi, b), 0, ehi) : {U32.or(U32.or(R, 0), _) == R : U32}
  %Equal.sym(U32, U32.or(R, 0), R, Hs.mask.or_zero(R)) : {U32.or(_, 0) == R : U32}
  Hs.mask.or_zero(R)

# n after the finish: its fields, tag and flags
def lp.f.n_f0(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32) ->
  {Hp.Fd(0n, lp.f.Mf(m, n, a12, a13), n) == lp.f.HDR(lp.f.M1(m, n), n, lp.f.V11(m, n, a12, a13)) : U32}:
  lp.f.fdn(m, n, a12, a13, 0n, {==})

def lp.f.n_f1(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32) -> {Hp.Fd(1n, lp.f.Mf(m, n, a12, a13), n) == 1 : U32}:
  lp.f.fdn(m, n, a12, a13, 1n, {==})

def lp.f.n_f2(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32) -> {Hp.Fd(2n, lp.f.Mf(m, n, a12, a13), n) == Hp.Fd(2n, m, n) : U32}:
  lp.f.fdn(m, n, a12, a13, 2n, {==})

def lp.f.n_f3(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32) -> {Hp.Fd(3n, lp.f.Mf(m, n, a12, a13), n) == Hp.Fd(3n, m, n) : U32}:
  lp.f.fdn(m, n, a12, a13, 3n, {==})

def lp.f.n_tg(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32) -> {Hp.Tg(lp.f.Mf(m, n, a12, a13), n) == Hp.Tg(m, n) : U32}:
  +M1 = lp.f.M1(m, n)
  +H = lp.f.HDR(M1, n, lp.f.V11(m, n, a12, a13))
  Equal.trans(U32, U32.and(Hp.Fd(0n, lp.f.Mf(m, n, a12, a13), n), 63), U32.and(H, 63), Hp.Tg(m, n),
    Equal.cong(U32, U32, w => U32.and(w, 63), Hp.Fd(0n, lp.f.Mf(m, n, a12, a13), n), H, lp.f.n_f0(m, n, a12, a13)),
    Equal.trans(U32, U32.and(H, 63), Hp.Tg(M1, n), Hp.Tg(m, n), lp.f.hdr_and(M1, n, lp.f.V11(m, n, a12, a13), 63, {==}, {==}, {==}), lp.f.tg_m1(m, n)))

def lp.f.n_fl(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32, +b: U32, +h5: {U32.and(512, b) == 0 : U32}, +h2: {U32.and(256, b) == 0 : U32},
  +hs: {U32.shrn(b, U32.to_nat(U32.and(13, 31))) == 0 : U32}, +h255: {U32.and(255, b) == 0 : U32}) ->
  {Hp.Fl(lp.f.Mf(m, n, a12, a13), n, b) == False{} : Bool}:
  +M1 = lp.f.M1(m, n)
  +H = lp.f.HDR(M1, n, lp.f.V11(m, n, a12, a13))
  %Equal.sym(U32, Hp.Fd(0n, lp.f.Mf(m, n, a12, a13), n), H, lp.f.n_f0(m, n, a12, a13)) : {U32.is_ne(U32.and(_, b), 0) == False{} : Bool}
  %Equal.sym(U32, U32.and(H, b), U32.and(Hp.Fd(0n, M1, n), U32.and(255, b)), lp.f.hdr_and(M1, n, lp.f.V11(m, n, a12, a13), b, h5, h2, hs)) :
    {U32.is_ne(_, 0) == False{} : Bool}
  %Equal.sym(U32, U32.and(255, b), 0, h255) : {U32.is_ne(U32.and(Hp.Fd(0n, M1, n), _), 0) == False{} : Bool}
  %Equal.sym(U32, U32.and(Hp.Fd(0n, M1, n), 0), 0, Hs.mask.and_zero(Hp.Fd(0n, M1, n))) : {U32.is_ne(_, 0) == False{} : Bool}
  {==}

def lp.f.n_nb(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32) -> {Hp.Fl(lp.f.Mf(m, n, a12, a13), n, Mc.F.build()) == False{} : Bool}:
  lp.f.n_fl(m, n, a12, a13, 4096, {==}, {==}, {==}, {==})

def lp.f.n_ns(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32) -> {Hp.Fl(lp.f.Mf(m, n, a12, a13), n, Mc.F.static()) == False{} : Bool}:
  lp.f.n_fl(m, n, a12, a13, 1024, {==}, {==}, {==}, {==})

# n is BUILD with no todo at m, so its mask is its table's
def lp.f.hbm(+m0: Cr.Cir.Cells, +s: U32, +m: Cr.Cir.Cells, +n: U32, +hhd: {Hp.Fd(0n, m, n) == lp.Hd(m0, s, 0) : U32}) ->
  {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool}:
  %Equal.sym(U32, Hp.Fd(0n, m, n), lp.Hd(m0, s, 0), hhd) : {U32.is_ne(U32.and(_, Mc.F.build()), 0) == True{} : Bool}
  Hs.hd.has_of(Hp.Tg(m0, s), Hp.Qn(m0, s), Mc.F.build(), 0, 4096, lp.fits(m0, s, 0, {==}), {==})

def lp.f.htd(+m0: Cr.Cir.Cells, +s: U32, +m: Cr.Cir.Cells, +n: U32, +hhd: {Hp.Fd(0n, m, n) == lp.Hd(m0, s, 0) : U32}) ->
  {U32.and(Hp.Fd(0n, m, n), 24576) == 0 : U32}:
  %Equal.sym(U32, Hp.Fd(0n, m, n), lp.Hd(m0, s, 0), hhd) : {U32.and(_, 24576) == 0 : U32}
  Hs.hd.todo_of(Hp.Tg(m0, s), Hp.Qn(m0, s), Mc.F.build(), 0, lp.fits(m0, s, 0, {==}))

def lp.f.mask_m(+m0: Cr.Cir.Cells, +s: U32, +m: Cr.Cir.Cells, +n: U32, +hhd: {Hp.Fd(0n, m, n) == lp.Hd(m0, s, 0) : U32}) ->
  {Hp.V.mask(m, n) == Hs.Tbl.mask(Hp.Tg(m, n)) : U32}:
  +T = Hs.Tbl.mask(Hp.Tg(m, n))
  %Equal.sym(Bool, Hp.Fl(m, n, Mc.F.build()), True{}, lp.f.hbm(m0, s, m, n, hhd)) :
    {Bool.pick(U32, _, U32.and(T, U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, n), 24576), 13n))), T) == T : U32}
  %Equal.sym(U32, U32.and(Hp.Fd(0n, m, n), 24576), 0, lp.f.htd(m0, s, m, n, hhd)) :
    {Bool.pick(U32, True{}, U32.and(T, U32.not(U32.shrn(_, 13n))), T) == T : U32}
  P.cp.u32_and_ones(T)

# n's pointers are the same after the finish
def lp.f.pn(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32, +m0: Cr.Cir.Cells, +s: U32,
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(m0, s, 0) : U32}) -> {Hp.Ptrs(lp.f.Mf(m, n, a12, a13), n) == Hp.Ptrs(m, n) : List<&2, U32>}:
  +Mf = lp.f.Mf(m, n, a12, a13)
  +emk = Equal.trans(U32, Hp.V.mask(Mf, n), Hs.Tbl.mask(Hp.Tg(Mf, n)), Hp.V.mask(m, n),
    P.cp.vmask_not_build(Mf, n, lp.f.n_nb(m, n, a12, a13)),
    Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(Mf, n)), Hs.Tbl.mask(Hp.Tg(m, n)), Hp.V.mask(m, n),
      Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(Mf, n), Hp.Tg(m, n), lp.f.n_tg(m, n, a12, a13)),
      Equal.sym(U32, Hp.V.mask(m, n), Hs.Tbl.mask(Hp.Tg(m, n)), lp.f.mask_m(m0, s, m, n, hhd))))
  %Equal.sym(U32, Hp.V.mask(Mf, n), Hp.V.mask(m, n), emk) :
    {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, Mf, n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, Mf, n), [])) ==
     Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), [])) : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(2n, Mf, n), Hp.Fd(2n, m, n), lp.f.n_f2(m, n, a12, a13)) :
    {Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), _, Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, Mf, n), [])) ==
     Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), [])) : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(3n, Mf, n), Hp.Fd(3n, m, n), lp.f.n_f3(m, n, a12, a13)) :
    {Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), _, [])) ==
     Hp.V.opt(U32.and(Hp.V.mask(m, n), 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(Hp.V.mask(m, n), 2), Hp.Fd(3n, m, n), [])) : List<&2, U32>}
  {==}

def lp.f.pc(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32, +c: U32,
  +hpn: {Hp.Ptrs(lp.f.Mf(m, n, a12, a13), n) == Hp.Ptrs(m, n) : List<&2, U32>}) ->
  {Hp.Ptrs(lp.f.Mf(m, n, a12, a13), c) == Hp.Ptrs(m, c) : List<&2, U32>}:
  +Mf = lp.f.Mf(m, n, a12, a13)
  K.bool.case(U32.is_eq(n, c), {Hp.Ptrs(Mf, c) == Hp.Ptrs(m, c) : List<&2, U32>},
    ht => (%P.cp.u32_is_eq_ok(n, c, ht) : {Hp.Ptrs(Mf, _) == Hp.Ptrs(m, _) : List<&2, U32>}; hpn),
    hf => P.cp.ptrs_of_same(m, Mf, c, HpV.agree.same.of_cell(m, Mf, c, lp.f.get_ne(m, n, a12, a13, c, hf))))

def lp.f.refs(L: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32, +u: U32,
  +hpn: {Hp.Ptrs(lp.f.Mf(m, n, a12, a13), n) == Hp.Ptrs(m, n) : List<&2, U32>}) ->
  {Hp.V.refs(L, lp.f.Mf(m, n, a12, a13), u) == Hp.V.refs(L, m, u) : Nat}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +Mf = lp.f.Mf(m, n, a12, a13)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(Mf, c), Hp.Ptrs(m, c), lp.f.pc(m, n, a12, a13, c, hpn)) :
        {Nat.add(Hp.V.occ(_, u), Hp.V.refs(rest, Mf, u)) == Nat.add(Hp.V.occ(Hp.Ptrs(m, c), u), Hp.V.refs(rest, m, u)) : Nat}
      %Equal.sym(Nat, Hp.V.refs(rest, Mf, u), Hp.V.refs(rest, m, u), lp.f.refs(rest, m, n, a12, a13, u, hpn)) :
        {Nat.add(Hp.V.occ(Hp.Ptrs(m, c), u), _) == Nat.add(Hp.V.occ(Hp.Ptrs(m, c), u), Hp.V.refs(rest, m, u)) : Nat}
      {==}

# CntB's test of one cell, as a whole and by its cell
def lp.f.HC(+m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +z: U32) -> Bool:
  (Bool.not(Hp.V.counted(m, z)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, z)), Nat.add(Hp.V.refs(L, m, z), Hp.Rt.count(rs, z)))) &&
    (Bool.not(Hp.Fl(m, z, Mc.F.build())) || Nat.is_eq(Nat.add(Hp.V.refs(L, m, z), Hp.Rt.count(rs, z)), 1n))

def lp.f.hc(+cl: Cr.Cir.Cell, +r: Nat) -> Bool:
  (Bool.not(U32.is_lt(U32.and(Cr.Cir.Cell.get(0n, cl), 63), 25) && Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cl), Mc.F.static()), 0)) &&
    Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cl), Mc.F.build()), 0))) || Nat.is_eq(U32.to_nat(Cr.Cir.Cell.get(1n, cl)), r)) &&
    (Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cl), Mc.F.build()), 0)) || Nat.is_eq(r, 1n))

# n's test after the finish: field 1 is 1, its one reference
def lp.f.hcn(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +hpn: {Hp.Ptrs(lp.f.Mf(m, n, a12, a13), n) == Hp.Ptrs(m, n) : List<&2, U32>},
  +hbm: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +h: {lp.f.HC(m, L, rs, n) == True{} : Bool}) -> {lp.f.HC(lp.f.Mf(m, n, a12, a13), L, rs, n) == True{} : Bool}:
  +Mf = lp.f.Mf(m, n, a12, a13)
  +rm = Nat.add(Hp.V.refs(L, m, n), Hp.Rt.count(rs, n))
  +rf = Nat.add(Hp.V.refs(L, Mf, n), Hp.Rt.count(rs, n))
  +er : {rf == rm : Nat} = Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs, n)), Hp.V.refs(L, Mf, n), Hp.V.refs(L, m, n),
    lp.f.refs(L, m, n, a12, a13, n, hpn))
  +h2 = K.bool.and_r(Bool.not(Hp.V.counted(m, n)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, n)), rm),
    Bool.not(Hp.Fl(m, n, Mc.F.build())) || Nat.is_eq(rm, 1n), h)
  +h3 : {Nat.is_eq(rm, 1n) == True{} : Bool} = (%hbm : {Bool.not(_) || Nat.is_eq(rm, 1n) == True{} : Bool}; h2)
  +erf = Equal.trans(Nat, rf, rm, 1n, er, PR.pr.nat_eq_ok(rm, 1n, h3))
  +p1 : {Nat.is_eq(U32.to_nat(Hp.Fd(1n, Mf, n)), rf) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Fd(1n, Mf, n), 1, lp.f.n_f1(m, n, a12, a13)) : {Nat.is_eq(U32.to_nat(_), rf) == True{} : Bool};
     %Equal.sym(Nat, rf, 1n, erf) : {Nat.is_eq(U32.to_nat(1), _) == True{} : Bool};
     {==})
  +p2 : {Bool.not(Hp.Fl(Mf, n, Mc.F.build())) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.Fl(Mf, n, Mc.F.build()), False{}, lp.f.n_nb(m, n, a12, a13)) : {Bool.not(_) == True{} : Bool}; {==})
  K.bool.and_i(Bool.not(Hp.V.counted(Mf, n)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, Mf, n)), rf),
    Bool.not(Hp.Fl(Mf, n, Mc.F.build())) || Nat.is_eq(rf, 1n),
    K.bool.or_r(Bool.not(Hp.V.counted(Mf, n)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, Mf, n)), rf), p1),
    K.bool.or_l(Bool.not(Hp.Fl(Mf, n, Mc.F.build())), Nat.is_eq(rf, 1n), p2))

def lp.f.cntb(cs: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +hpn: {Hp.Ptrs(lp.f.Mf(m, n, a12, a13), n) == Hp.Ptrs(m, n) : List<&2, U32>},
  +hbm: {Hp.Fl(m, n, Mc.F.build()) == True{} : Bool},
  +h: {lp.CntB(cs, m, L, rs) == True{} : Bool}) -> {lp.CntB(cs, lp.f.Mf(m, n, a12, a13), L, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +Mf = lp.f.Mf(m, n, a12, a13)
      +hc : {lp.f.HC(m, L, rs, c) == True{} : Bool} = K.bool.and_l(lp.f.HC(m, L, rs, c), lp.CntB(rest, m, L, rs), h)
      +hr = K.bool.and_r(lp.f.HC(m, L, rs, c), lp.CntB(rest, m, L, rs), h)
      +rm = Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))
      +rf = Nat.add(Hp.V.refs(L, Mf, c), Hp.Rt.count(rs, c))
      +hh = K.bool.case(U32.is_eq(n, c), {lp.f.HC(Mf, L, rs, c) == True{} : Bool},
        ht => (
          +ec = P.cp.u32_is_eq_ok(n, c, ht)
          +hcn : {lp.f.HC(m, L, rs, n) == True{} : Bool} = (%Equal.sym(U32, n, c, ec) : {lp.f.HC(m, L, rs, _) == True{} : Bool}; hc)
          %ec : {lp.f.HC(Mf, L, rs, _) == True{} : Bool}
          lp.f.hcn(m, n, a12, a13, L, rs, hpn, hbm, hcn)),
        hf => (
          +eg = lp.f.get_ne(m, n, a12, a13, c, hf)
          +er : {rf == rm : Nat} = Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs, c)), Hp.V.refs(L, Mf, c), Hp.V.refs(L, m, c),
            lp.f.refs(L, m, n, a12, a13, c, hpn))
          +hcm : {lp.f.hc(Cr.Cir.Cells.get(m, c), rm) == True{} : Bool} = hc
          +r : {lp.f.hc(Cr.Cir.Cells.get(Mf, c), rf) == True{} : Bool} =
            (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Mf, c), Cr.Cir.Cells.get(m, c), eg) : {lp.f.hc(_, rf) == True{} : Bool};
             %Equal.sym(Nat, rf, rm, er) : {lp.f.hc(Cr.Cir.Cells.get(m, c), _) == True{} : Bool};
             hcm)
          r))
      K.bool.and_i(lp.f.HC(Mf, L, rs, c), lp.CntB(rest, Mf, L, rs), hh, lp.f.cntb(rest, m, n, a12, a13, L, rs, hpn, hbm, hr))

def lp.f.nsc(+cl: Cr.Cir.Cell) -> Bool:
  Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cl), Mc.F.static()), 0))

def lp.f.ns(cs: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32,
  +h: {lp.NS(cs, m) == True{} : Bool}) -> {lp.NS(cs, lp.f.Mf(m, n, a12, a13)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+z, rest}:
      +Mf = lp.f.Mf(m, n, a12, a13)
      +hz = K.bool.and_l(Bool.not(Hp.Fl(m, z, Mc.F.static())), lp.NS(rest, m), h)
      +hr = K.bool.and_r(Bool.not(Hp.Fl(m, z, Mc.F.static())), lp.NS(rest, m), h)
      +hh = K.bool.case(U32.is_eq(n, z), {Bool.not(Hp.Fl(Mf, z, Mc.F.static())) == True{} : Bool},
        ht => (%P.cp.u32_is_eq_ok(n, z, ht) : {Bool.not(Hp.Fl(Mf, _, Mc.F.static())) == True{} : Bool};
          %Equal.sym(Bool, Hp.Fl(Mf, n, Mc.F.static()), False{}, lp.f.n_ns(m, n, a12, a13)) : {Bool.not(_) == True{} : Bool};
          {==}),
        hf => (
          +hzm : {lp.f.nsc(Cr.Cir.Cells.get(m, z)) == True{} : Bool} = hz
          +r : {lp.f.nsc(Cr.Cir.Cells.get(Mf, z)) == True{} : Bool} =
            (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Mf, z), Cr.Cir.Cells.get(m, z), lp.f.get_ne(m, n, a12, a13, z, hf)) : {lp.f.nsc(_) == True{} : Bool}; hzm)
          r))
      K.bool.and_i(Bool.not(Hp.Fl(Mf, z, Mc.F.static())), lp.NS(rest, Mf), hh, lp.f.ns(rest, m, n, a12, a13, hr))

# reads of the image are unchanged
def lp.f.vin(+L: List<&2, U32>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32,
  +hs: P.cp.SameIn(Nil{}, x, Lg.St.cells(st1), Lg.St.cells(st2)),
  +h: {Hp.V.in(x, st1, L, c) == True{} : Bool}) -> {Hp.V.in(x, st2, L, c) == True{} : Bool}:
  P.cp.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st1), c), {Hp.V.in(x, st2, L, c) == True{} : Bool}, h,
    hm => K.bool.or_l(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st2), c), hm),
    hi => K.bool.or_r(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st2), c), P.cp.vimg_of_same_in(Nil{}, x, Lg.St.cells(st1), Lg.St.cells(st2), c, hs, hi)))

def lp.f.allin(ps: List<&2, U32>, +L: List<&2, U32>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +hs: P.cp.SameIn(Nil{}, x, Lg.St.cells(st1), Lg.St.cells(st2)),
  +h: {Hp.V.all.in(ps, x, st1, L) == True{} : Bool}) -> {Hp.V.all.in(ps, x, st2, L) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +h1 = K.bool.and_l(Hp.V.in(x, st1, L, c), Hp.V.all.in(rest, x, st1, L), h)
      +h2 = K.bool.and_r(Hp.V.in(x, st1, L, c), Hp.V.all.in(rest, x, st1, L), h)
      K.bool.and_i(Hp.V.in(x, st2, L, c), Hp.V.all.in(rest, x, st2, L), lp.f.vin(L, x, st1, st2, c, hs, h1),
        lp.f.allin(rest, L, x, st1, st2, hs, h2))

def lp.f.clo(cs: List<&2, U32>, +e: lp.E, +m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32, +fr: U32, +nx: U32, +pg: U32,
  +L: List<&2, U32>,
  +hpn: {Hp.Ptrs(lp.f.Mf(m, n, a12, a13), n) == Hp.Ptrs(m, n) : List<&2, U32>},
  +hs: P.cp.SameIn(Nil{}, lp.x(e), m, lp.f.Mf(m, n, a12, a13)),
  +h: {Hp.Clo.go(cs, lp.x(e), lp.Sv(e, m, fr, nx, pg), L) == True{} : Bool}) ->
  {Hp.Clo.go(cs, lp.x(e), lp.Sv(e, lp.f.Mf(m, n, a12, a13), fr, nx, pg), L) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +x = lp.x(e)
      +Mf = lp.f.Mf(m, n, a12, a13)
      +s1 = lp.Sv(e, m, fr, nx, pg)
      +s2 = lp.Sv(e, Mf, fr, nx, pg)
      +h1 = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(m, c), x, s1, L), Hp.Clo.go(rest, x, s1, L), h)
      +h2 = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(m, c), x, s1, L), Hp.Clo.go(rest, x, s1, L), h)
      +a : {Hp.V.all.in(Hp.Ptrs(Mf, c), x, s2, L) == True{} : Bool} =
        (%Equal.sym(List<&2, U32>, Hp.Ptrs(Mf, c), Hp.Ptrs(m, c), lp.f.pc(m, n, a12, a13, c, hpn)) : {Hp.V.all.in(_, x, s2, L) == True{} : Bool};
         lp.f.allin(Hp.Ptrs(m, c), L, x, s1, s2, hs, h1))
      K.bool.and_i(Hp.V.all.in(Hp.Ptrs(Mf, c), x, s2, L), Hp.Clo.go(rest, x, s2, L), a,
        lp.f.clo(rest, e, m, n, a12, a13, fr, nx, pg, L, hpn, hs, h2))

def lp.f.sin(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>,
  +N3: List<&2, U32>, +n: U32, +a12: U32, +a13: U32, +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool}) ->
  P.cp.SameIn(Nil{}, lp.x(e), m, lp.f.Mf(m, n, a12, a13)):
  +x = lp.x(e)
  +M1 = lp.f.M1(m, n)
  +IC : List<&2, U32> = P.cp.in_cells(Nil{}, x)
  +hIC : {K.Mem(IC, n) == False{} : Bool} = P.cp.upto_not_mem(U32.to_nat(Hp.Cx.im(x)), n, lp.f.ngt(e, m, fr, nx, pg, nw0, N2, N3, n, hgi))
  Hp.agree.trans(IC, m, M1, lp.f.Mf(m, n, a12, a13), Hp.agree.store1(IC, m, n, 1),
    Hp.agree.store(IC, M1, n, 0n, lp.f.HDR(M1, n, lp.f.V11(m, n, a12, a13)), hIC))

def lp.f.stat(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +n: U32, +a12: U32, +a13: U32, +m0: Cr.Cir.Cells, +s: U32,
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(m0, s, 0) : U32}) ->
  N.Le(R.Stat(lp.Sv(e, lp.f.Mf(m, n, a12, a13), fr, nx, pg)), R.Stat(lp.Sv(e, m, fr, nx, pg))):
  +k = R.Mem.cells(lp.Sv(e, m, fr, nx, pg))
  +fi = Lg.St.first(lp.st0(e))
  +M1 = lp.f.M1(m, n)
  +Mf = lp.f.Mf(m, n, a12, a13)
  +z = Cr.Cir.Cells.get(m, n)
  +c1 = Cr.Cir.Cell.set(1n, z, 1)
  +H = lp.f.HDR(M1, n, lp.f.V11(m, n, a12, a13))
  +c2 = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(M1, n), H)
  +hns1 : {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, c1), Mc.F.static()), 0) == False{} : Bool} =
    (%Equal.sym(U32, Cr.Cir.Cell.get(0n, c1), Hp.Fd(0n, m, n), Lg.cell.get_set(1n, z, 1, 0n, {==}, {==})) :
       {U32.is_ne(U32.and(_, Mc.F.static()), 0) == False{} : Bool};
     %Equal.sym(U32, Hp.Fd(0n, m, n), lp.Hd(m0, s, 0), hhd) : {U32.is_ne(U32.and(_, Mc.F.static()), 0) == False{} : Bool};
     Hs.hd.has_of(Hp.Tg(m0, s), Hp.Qn(m0, s), Mc.F.build(), 0, 1024, lp.fits(m0, s, 0, {==}), {==}))
  +hns2 : {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, c2), Mc.F.static()), 0) == False{} : Bool} =
    (%Equal.sym(U32, Cr.Cir.Cell.get(0n, c2), H, Lg.cell.get_set(0n, Cr.Cir.Cells.get(M1, n), H, 0n, {==}, {==})) :
       {U32.is_ne(U32.and(_, Mc.F.static()), 0) == False{} : Bool};
     %lp.f.n_f0(m, n, a12, a13) : {U32.is_ne(U32.and(_, Mc.F.static()), 0) == False{} : Bool};
     lp.f.n_ns(m, n, a12, a13))
  +l1 = PR.pr.stat_go_le_put(k, M1, n, c2, fi, hns2)
  +l2 = PR.pr.stat_go_le_put(k, m, n, c1, fi, hns1)
  N.le_trans(R.Stat.go(k, Mf, fi), R.Stat.go(k, M1, fi), R.Stat.go(k, m, fi), l1, l2)

# --- lp.f: the kids of n are cells ---

def lp.f.bz(b: Bool, +h: {U32.is_zero(Bool.to_u32(b)) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, N.true_ne_false(h))

def lp.f.t2a(t: lp.T2) -> Bool:
  match t:
    case lp.T2{a, _}:
      match a:
        case Some{_}:
          True{}
        case None{}:
          False{}

# a kid's copy is read at least one level deep, so its cell is in the walk
def lp.f.win(G: Nat, Pk: lp.Pc, +e: lp.E, +o: U32, +cj: Nat, +m: Cr.Cir.Cells, +Nk: List<&2, U32>, +X: Bool,
  +ho: lp.Out(e, Pk, G, o, cj, m),
  +hw: {lp.AllW(Hp.V.cells(G, m, o), e, Nk) && X == True{} : Bool}) -> {lp.InW(e, Nk, o) == True{} : Bool}:
  match G:
    case 0n:
      match Pk:
        case lp.Pc.t{u}:
          Empty.absurd({lp.InW(e, Nk, o) == True{} : Bool}, N.false_ne_true(Equal.cong(lp.T2, Bool, lp.f.t2a,
            lp.T2{Hp.V.tm(0n, lp.x(e), m, o, cj), Hp.V.rc(0n, m, o, cj)}, lp.T2{Some{lp.out(e, u, cj)}, True{}}, ho)))
        case lp.Pc.a{tg, a, b}:
          Empty.absurd({lp.InW(e, Nk, o) == True{} : Bool}, N.true_ne_false(ho))
    case 1n++g:
      +mk = Hp.V.mask(m, o)
      +R = Hp.V.app(U32.and(mk, 1), Hp.V.cells(g, m, Hp.Fd(2n, m, o)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(g, m, Hp.Fd(3n, m, o)), []))
      +ha = K.bool.and_l(lp.AllW(Con{o, R}, e, Nk), X, hw)
      K.bool.and_l(lp.InW(e, Nk, o), lp.AllW(R, e, Nk), ha)

def lp.f.ml(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32, +h: {K.Mem(xs, c) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, xs, ys), c) == True{} : Bool}:
  %Equal.sym(Bool, K.Mem(List.append(&2, U32, xs, ys), c), Bool.or(K.Mem(xs, c), K.Mem(ys, c)), HpC.cnt.mem.append(xs, ys, c)) : {_ == True{} : Bool}
  K.bool.or_l(K.Mem(xs, c), K.Mem(ys, c), h)

def lp.f.mr(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32, +h: {K.Mem(ys, c) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, xs, ys), c) == True{} : Bool}:
  %Equal.sym(Bool, K.Mem(List.append(&2, U32, xs, ys), c), Bool.or(K.Mem(xs, c), K.Mem(ys, c)), HpC.cnt.mem.append(xs, ys, c)) : {_ == True{} : Bool}
  K.bool.or_r(K.Mem(xs, c), K.Mem(ys, c), h)

def lp.f.mo(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32, +h: {K.Mem(List.append(&2, U32, xs, ys), c) == True{} : Bool}) ->
  {Bool.or(K.Mem(xs, c), K.Mem(ys, c)) == True{} : Bool}:
  (%HpC.cnt.mem.append(xs, ys, c) : {_ == True{} : Bool}; h)

def lp.f.m_l0(+e: lp.E, +nw: List<&2, U32>, +c: U32, +h: {K.Mem(lp.L0(e), c) == True{} : Bool}) -> {K.Mem(lp.LA(e, nw), c) == True{} : Bool}:
  lp.f.mr(nw, Con{lp.croot(e), lp.L0(e)}, c, K.bool.or_r(U32.is_eq(lp.croot(e), c), K.Mem(lp.L0(e), c), h))

def lp.f.lx2(+e: lp.E, +n: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +c: U32,
  +h: {K.Mem(lp.Lx(e, N2), c) == True{} : Bool}) -> {K.Mem(lp.LA(e, lp.N23(n, nw0, N2, N3)), c) == True{} : Bool}:
  +nw = lp.N23(n, nw0, N2, N3)
  P.cp.or_elim(K.Mem(N2, c), K.Mem(lp.L0(e), c), {K.Mem(lp.LA(e, nw), c) == True{} : Bool}, lp.f.mo(N2, lp.L0(e), c, h),
    h2 => lp.f.ml(nw, Con{lp.croot(e), lp.L0(e)}, c, lp.f.mr(N3, List.append(&2, U32, N2, Con{n, nw0}), c, lp.f.ml(N2, Con{n, nw0}, c, h2))),
    h0 => lp.f.m_l0(e, nw, c, h0))

def lp.f.lx3(+e: lp.E, +n: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +c: U32,
  +h: {K.Mem(lp.Lx(e, N3), c) == True{} : Bool}) -> {K.Mem(lp.LA(e, lp.N23(n, nw0, N2, N3)), c) == True{} : Bool}:
  +nw = lp.N23(n, nw0, N2, N3)
  P.cp.or_elim(K.Mem(N3, c), K.Mem(lp.L0(e), c), {K.Mem(lp.LA(e, nw), c) == True{} : Bool}, lp.f.mo(N3, lp.L0(e), c, h),
    h3 => lp.f.ml(nw, Con{lp.croot(e), lp.L0(e)}, c, lp.f.ml(N3, List.append(&2, U32, N2, Con{n, nw0}), c, h3)),
    h0 => lp.f.m_l0(e, nw, c, h0))

# a cell of the walk is a cell
def lp.f.inw_cell(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw: List<&2, U32>, +Nk: List<&2, U32>, +c: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  hsub: @+h: {K.Mem(lp.Lx(e, Nk), c) == True{} : Bool} -> {K.Mem(lp.LA(e, nw), c) == True{} : Bool},
  +h: {lp.InW(e, Nk, c) == True{} : Bool}) -> {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), c) == True{} : Bool}:
  +x = lp.x(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  P.cp.or_elim(K.Mem(lp.Lx(e, Nk), c), Hp.V.img(x, lp.m0(e), c), {Lg.St.is_cell(sv, c) == True{} : Bool}, h,
    hm => K.bool.and_l(Lg.St.is_cell(sv, c), Bool.not(U32.is_zero(c)), lp.gi_cell(e, m, fr, nx, pg, nw, c, hgi, hsub(hm))),
    hi => (
      +hr = lp.gi_room(e, m, fr, nx, pg, nw, hgi)
      +hf = K.bool.and_r(Hp.Part(x, sv, lp.LA(e, nw)), Hp.Fix(x, sv), hr)
      +eim = HpC.cnt.fix.im(x, sv, hf)
      +h1 = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(lp.m0(e), c, Mc.F.static()), hi)
      +h2 = {(%eim : {Bool.not(U32.is_zero(c)) && U32.is_le(c, _) == True{} : Bool}; h1) :
        {Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(sv)) == True{} : Bool}}
      K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(sv)), U32.is_le(Lg.St.first(sv), c) && U32.is_lt(c, Lg.St.next(sv)), h2)))

# field k (not 1) of M1 at n is m's
def lp.f.m1k(+m: Cr.Cir.Cells, +n: U32, +k: Nat, +hk: {Nat.is_le(k, 3n) == True{} : Bool}, +hne: {Nat.is_eq(1n, k) == False{} : Bool}) ->
  {Hp.Fd(k, lp.f.M1(m, n), n) == Hp.Fd(k, m, n) : U32}:
  +z = Cr.Cir.Cells.get(m, n)
  +c1 = Cr.Cir.Cell.set(1n, z, 1)
  +e1 : {Hp.Fd(k, lp.f.M1(m, n), n) == Cr.Cir.Cell.get(k, c1) : U32} =
    Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(k, w), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, c1), n), c1, PR.pr.cells_get_set_same(m, n, c1))
  +e2 = Lg.cell.get_set(1n, z, 1, k, {==}, hk)
  +e3 : {Bool.pick(U32, Nat.is_eq(1n, k), 1, Cr.Cir.Cell.get(k, z)) == Hp.Fd(k, m, n) : U32} =
    (%Equal.sym(Bool, Nat.is_eq(1n, k), False{}, hne) : {Bool.pick(U32, _, 1, Cr.Cir.Cell.get(k, z)) == Hp.Fd(k, m, n) : U32}; {==})
  Equal.trans(U32, Hp.Fd(k, lp.f.M1(m, n), n), Cr.Cir.Cell.get(k, c1), Hp.Fd(k, m, n), e1,
    Equal.trans(U32, Cr.Cir.Cell.get(k, c1), Bool.pick(U32, Nat.is_eq(1n, k), 1, Cr.Cir.Cell.get(k, z)), Hp.Fd(k, m, n), e2, e3))

def lp.f.kcr(+e: lp.E, +Pk: lp.Pc, +k: Nat, +f: Nat, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw: List<&2, U32>, +Nk: List<&2, U32>,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  hsub: @+h: {K.Mem(lp.Lx(e, Nk), Hp.Fd(k, m, n)) == True{} : Bool} -> {K.Mem(lp.LA(e, nw), Hp.Fd(k, m, n)) == True{} : Bool},
  +hkr: lp.f.KR<e, Pk, k, f, s, n, cj, m, Nk>) ->
  {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), Hp.Fd(k, m, n)) == True{} : Bool}:
  match hkr:
    case lp.f.KR.v{hs, ho, hw}:
      lp.f.inw_cell(e, m, fr, nx, pg, nw, Nk, Hp.Fd(k, m, n), hgi, hsub,
        lp.f.win(Nat.add(f, lp.N0(e)), Pk, e, Hp.Fd(k, m, n), lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj), m, Nk,
          HpC.cnt.sub(Nk, Hp.V.cells(Nat.add(f, lp.N0(e)), m, Hp.Fd(k, m, n))), ho, hw))

# the kid k of n, wanted by the mask, is a cell
def lp.f.kc(+e: lp.E, +f: Nat, +P: lp.Pc, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw: List<&2, U32>, +k: Nat, +Nk: List<&2, U32>,
  +hgi: {lp.GI(e, m, fr, nx, pg, nw) == True{} : Bool},
  hsub: @+h: {K.Mem(lp.Lx(e, Nk), Hp.Fd(k, m, n)) == True{} : Bool} -> {K.Mem(lp.LA(e, nw), Hp.Fd(k, m, n)) == True{} : Bool},
  +hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), Hp.V.bit(k))) == False{} : Bool},
  +hkd: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), Hp.V.bit(k))), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), k), k, f, s, n, cj, m, Nk)) ->
  {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), Hp.Fd(k, m, n)) == True{} : Bool}:
  +Pk = lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), k)
  lp.f.kcr(e, Pk, k, f, s, n, cj, m, fr, nx, pg, nw, Nk, hgi, hsub,
    (%hz : lp.f.KD(_, e, Pk, k, f, s, n, cj, m, Nk); hkd))

# the table's mask of n's tag, read at M1
def lp.f.v0m(+e: lp.E, +f: Nat, +P: lp.Pc, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32}) ->
  {Hp.Fd(1n, lp.f.M1(m, n), lp.f.tc(lp.f.M1(m, n), n)) == Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)) : U32}:
  +nw = lp.N23(n, nw0, N2, N3)
  +T = Hp.Tg(lp.m0(e), s)
  +tgn = Hp.Tg(m, n)
  +M1 = lp.f.M1(m, n)
  +et = lp.etg(lp.m0(e), m, n, s, 0, {==}, hhd)
  +htg2 : {U32.is_lt(tgn, 25) == True{} : Bool} = (%Equal.sym(U32, tgn, T, et) : {U32.is_lt(_, 25) == True{} : Bool}; lp.src_tg(e, P, f, s, cj, hsrc))
  +c = U32.add(Mc.I.table(), tgn)
  +tbl = I.img.table(lp.x(e), m, tgn, lp.gi_io(e, m, fr, nx, pg, nw, hgi), htg2)
  +F2 = Hp.Fd(2n, m, c)
  +A1 = U32.is_eq(Hp.Fd(1n, m, c), Hs.Tbl.mask(tgn))
  +A2 = Nat.is_eq(U32.to_nat(U32.and(F2, 3)), Hs.Tbl.bind(tgn, 2n))
  +A3 = Nat.is_eq(U32.to_nat(U32.and(U32.shrn(F2, 2n), 3)), Hs.Tbl.bind(tgn, 3n))
  +A4 = Hp.V.beq(U32.is_ne(Hp.Fd(3n, m, c), 0), Hs.Tbl.former(tgn))
  +h123 = K.bool.and_l(A1 && A2 && A3, A4, tbl)
  +h12 = K.bool.and_l(A1 && A2, A3, h123)
  +e1 = P.cp.u32_is_eq_ok(Hp.Fd(1n, m, c), Hs.Tbl.mask(tgn), K.bool.and_l(A1, A2, h12))
  +hne = lp.ne_tbl(e, m, fr, nx, pg, nw, n, tgn, hgi, lp.f.mem_n(e, n, nw0, N2, N3), htg2)
  +e0 : {Hp.Fd(1n, M1, c) == Hp.Fd(1n, m, c) : U32} =
    Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(1n, w), Cr.Cir.Cells.get(M1, c), Cr.Cir.Cells.get(m, c),
      PR.pr.cells_get_set_ne(m, n, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, n), 1), c, hne))
  %Equal.sym(U32, Hp.Tg(M1, n), Hp.Tg(m, n), lp.f.tg_m1(m, n)) : {Hp.Fd(1n, M1, U32.add(Mc.I.table(), _)) == Hs.Tbl.mask(T) : U32}
  Equal.trans(U32, Hp.Fd(1n, M1, c), Hp.Fd(1n, m, c), Hs.Tbl.mask(T), e0,
    Equal.trans(U32, Hp.Fd(1n, m, c), Hs.Tbl.mask(tgn), Hs.Tbl.mask(T), e1, Equal.cong(U32, U32, w => Hs.Tbl.mask(w), tgn, T, et)))

# a Tup or Con has both kids
def lp.f.vdt(+t: U32, +h: {U32.is_zero(U32.or(Bool.to_u32(U32.is_eq(t, 10)), Bool.to_u32(U32.is_eq(t, 22)))) == False{} : Bool}) ->
  {Hs.Tbl.mask(t) == 3 : U32}:
  K.bool.case(U32.is_eq(t, 10), {Hs.Tbl.mask(t) == 3 : U32},
    h10 => (%Equal.sym(U32, t, 10, P.cp.u32_is_eq_ok(t, 10, h10)) : {Hs.Tbl.mask(_) == 3 : U32}; {==}),
    n10 => K.bool.case(U32.is_eq(t, 22), {Hs.Tbl.mask(t) == 3 : U32},
      h22 => (%Equal.sym(U32, t, 22, P.cp.u32_is_eq_ok(t, 22, h22)) : {Hs.Tbl.mask(_) == 3 : U32}; {==}),
      n22 => Empty.absurd({Hs.Tbl.mask(t) == 3 : U32}, N.true_ne_false(
        (%n22 : {U32.is_zero(U32.or(Bool.to_u32(False{}), Bool.to_u32(_))) == False{} : Bool};
         %n10 : {U32.is_zero(U32.or(Bool.to_u32(_), Bool.to_u32(U32.is_eq(t, 22)))) == False{} : Bool};
         h)))))

# --- lp.f: the cells of the finished node ---

def lp.f.mkf(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32, +m0: Cr.Cir.Cells, +s: U32,
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(m0, s, 0) : U32}) -> {Hp.V.mask(lp.f.Mf(m, n, a12, a13), n) == Hs.Tbl.mask(Hp.Tg(m0, s)) : U32}:
  +Mf = lp.f.Mf(m, n, a12, a13)
  Equal.trans(U32, Hp.V.mask(Mf, n), Hs.Tbl.mask(Hp.Tg(Mf, n)), Hs.Tbl.mask(Hp.Tg(m0, s)),
    P.cp.vmask_not_build(Mf, n, lp.f.n_nb(m, n, a12, a13)),
    Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(Mf, n), Hp.Tg(m0, s),
      Equal.trans(U32, Hp.Tg(Mf, n), Hp.Tg(m, n), Hp.Tg(m0, s), lp.f.n_tg(m, n, a12, a13), lp.etg(m0, m, n, s, 0, {==}, hhd))))

def lp.f.cn(+g: Nat, +m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32, +m0: Cr.Cir.Cells, +s: U32,
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(m0, s, 0) : U32}) ->
  {Hp.V.cells(1n+g, lp.f.Mf(m, n, a12, a13), n) == Con{n, Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m0, s)), 1), Hp.V.cells(g, lp.f.Mf(m, n, a12, a13), Hp.Fd(2n, m, n)),
    Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m0, s)), 2), Hp.V.cells(g, lp.f.Mf(m, n, a12, a13), Hp.Fd(3n, m, n)), []))} : List<&2, U32>}:
  +Mf = lp.f.Mf(m, n, a12, a13)
  +TM = Hs.Tbl.mask(Hp.Tg(m0, s))
  +RHS : List<&2, U32> = Con{n, Hp.V.app(U32.and(TM, 1), Hp.V.cells(g, Mf, Hp.Fd(2n, m, n)), Hp.V.app(U32.and(TM, 2), Hp.V.cells(g, Mf, Hp.Fd(3n, m, n)), []))}
  %Equal.sym(U32, Hp.V.mask(Mf, n), TM, lp.f.mkf(m, n, a12, a13, m0, s, hhd)) :
    {Con{n, Hp.V.app(U32.and(_, 1), Hp.V.cells(g, Mf, Hp.Fd(2n, Mf, n)), Hp.V.app(U32.and(_, 2), Hp.V.cells(g, Mf, Hp.Fd(3n, Mf, n)), []))} == RHS : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(2n, Mf, n), Hp.Fd(2n, m, n), lp.f.n_f2(m, n, a12, a13)) :
    {Con{n, Hp.V.app(U32.and(TM, 1), Hp.V.cells(g, Mf, _), Hp.V.app(U32.and(TM, 2), Hp.V.cells(g, Mf, Hp.Fd(3n, Mf, n)), []))} == RHS : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(3n, Mf, n), Hp.Fd(3n, m, n), lp.f.n_f3(m, n, a12, a13)) :
    {Con{n, Hp.V.app(U32.and(TM, 1), Hp.V.cells(g, Mf, Hp.Fd(2n, m, n)), Hp.V.app(U32.and(TM, 2), Hp.V.cells(g, Mf, _), []))} == RHS : List<&2, U32>}
  {==}

def lp.f.af(a: Bool, +c: Bool) -> {Bool.and(Bool.and(a, False{}), c) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# n is no cell of the image
def lp.f.nimg(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>,
  +N3: List<&2, U32>, +n: U32, +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool}) ->
  {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool}:
  +x = lp.x(e)
  +hgt = lp.f.ngt(e, m, fr, nx, pg, nw0, N2, N3, n, hgi)
  +hle : {U32.is_le(n, Hp.Cx.im(x)) == False{} : Bool} = K.bool.case(U32.is_le(n, Hp.Cx.im(x)), {U32.is_le(n, Hp.Cx.im(x)) == False{} : Bool},
    ht => Empty.absurd({U32.is_le(n, Hp.Cx.im(x)) == False{} : Bool}, N.not_succ_le(U32.to_nat(Hp.Cx.im(x)),
      N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(n), U32.to_nat(Hp.Cx.im(x)), hgt, Z.le.of(n, Hp.Cx.im(x), ht)))),
    hf => hf)
  %Equal.sym(Bool, U32.is_le(n, Hp.Cx.im(x)), False{}, hle) : {Bool.not(U32.is_zero(n)) && _ && Hp.Fl(lp.m0(e), n, Mc.F.static()) == False{} : Bool}
  lp.f.af(Bool.not(U32.is_zero(n)), Hp.Fl(lp.m0(e), n, Mc.F.static()))

# n is not among the copy's cells before it
def lp.f.nd_nm(xs: List<&2, U32>, +n: U32, +ys: List<&2, U32>,
  +h: {Hp.V.nodup(List.append(&2, U32, xs, Con{n, ys})) == True{} : Bool}) -> {K.Mem(xs, n) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +R = List.append(&2, U32, rest, Con{n, ys})
      +h1 = K.bool.and_l(Bool.not(K.Mem(R, x)), Hp.V.nodup(R), h)
      +h2 = K.bool.and_r(Bool.not(K.Mem(R, x)), Hp.V.nodup(R), h)
      +hx = K.bool.case(U32.is_eq(x, n), {U32.is_eq(x, n) == False{} : Bool},
        ht => (
          +ex = P.cp.u32_is_eq_ok(x, n, ht)
          +hm : {K.Mem(R, x) == True{} : Bool} = (%Equal.sym(U32, x, n, ex) : {K.Mem(R, _) == True{} : Bool};
            lp.f.mr(rest, Con{n, ys}, n, K.bool.or_l(U32.is_eq(n, n), K.Mem(ys, n), HpV.agree.u32.eq.refl(n))))
          K.bool.ff({U32.is_eq(x, n) == False{} : Bool}, (%hm : {Bool.not(_) == True{} : Bool}; h1))),
        hf => hf)
      lp.f.or_ff(U32.is_eq(x, n), K.Mem(rest, n), hx, lp.f.nd_nm(rest, n, ys, h2))

def lp.f.nd32(+e: lp.E, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>,
  +N3: List<&2, U32>, +n: U32, +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, N3, N2), n) == False{} : Bool}:
  +x = lp.x(e)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +L = lp.LA(e, lp.N23(n, nw0, N2, N3))
  +N32 = List.append(&2, U32, N3, N2)
  +hr = lp.gi_room(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3), hgi)
  +nd = P.cp.part_nodup_L_of(Hp.V.free(sv), x, sv, L, K.bool.and_l(Hp.Part(x, sv, L), Hp.Fix(x, sv), hr))
  +nd1 : {Hp.V.nodup(lp.LA(e, List.append(&2, U32, N32, Con{n, nw0}))) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, List.append(&2, U32, N32, Con{n, nw0}), lp.N23(n, nw0, N2, N3), lp.app_assoc(N3, N2, Con{n, nw0})) :
      {Hp.V.nodup(lp.LA(e, _)) == True{} : Bool}; nd)
  +nd2 : {Hp.V.nodup(List.append(&2, U32, N32, Con{n, lp.LA(e, nw0)})) == True{} : Bool} =
    (%lp.la_eq(e, N32, n, nw0) : {Hp.V.nodup(_) == True{} : Bool}; nd1)
  lp.f.nd_nm(N32, n, lp.LA(e, nw0), nd2)

# n is not in the walk of a kid
def lp.f.nlx(+e: lp.E, +Nk: List<&2, U32>, +n: U32, +h1: {K.Mem(Nk, n) == False{} : Bool}, +h2: {K.Mem(lp.L0(e), n) == False{} : Bool}) ->
  {K.Mem(lp.Lx(e, Nk), n) == False{} : Bool}:
  %Equal.sym(Bool, K.Mem(List.append(&2, U32, Nk, lp.L0(e)), n), Bool.or(K.Mem(Nk, n), K.Mem(lp.L0(e), n)), HpC.cnt.mem.append(Nk, lp.L0(e), n)) :
    {_ == False{} : Bool}
  lp.f.or_ff(K.Mem(Nk, n), K.Mem(lp.L0(e), n), h1, h2)

def lp.f.aw_nm(cs: List<&2, U32>, +e: lp.E, +Nk: List<&2, U32>, +n: U32,
  +hnl: {K.Mem(lp.Lx(e, Nk), n) == False{} : Bool}, +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool},
  +h: {lp.AllW(cs, e, Nk) == True{} : Bool}) -> {K.Mem(cs, n) == False{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +h1 = K.bool.and_l(lp.InW(e, Nk, c), lp.AllW(rest, e, Nk), h)
      +h2 = K.bool.and_r(lp.InW(e, Nk, c), lp.AllW(rest, e, Nk), h)
      +hc = K.bool.case(U32.is_eq(c, n), {U32.is_eq(c, n) == False{} : Bool},
        ht => (
          +hn : {lp.InW(e, Nk, n) == True{} : Bool} = (%P.cp.u32_is_eq_ok(c, n, ht) : {lp.InW(e, Nk, _) == True{} : Bool}; h1)
          K.bool.ff({U32.is_eq(c, n) == False{} : Bool},
            (%hni : {Bool.or(False{}, _) == True{} : Bool}; %hnl : {Bool.or(_, Hp.V.img(lp.x(e), lp.m0(e), n)) == True{} : Bool}; hn))),
        hf => hf)
      lp.f.or_ff(U32.is_eq(c, n), K.Mem(rest, n), hc, lp.f.aw_nm(rest, e, Nk, n, hnl, hni, h2))

# the walk of a kid at Mf is its walk at m
def lp.f.kfr(+e: lp.E, +Pk: lp.Pc, +k: Nat, +f: Nat, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +a12: U32, +a13: U32, +Nk: List<&2, U32>,
  +hnl: {K.Mem(lp.Lx(e, Nk), n) == False{} : Bool}, +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool},
  +hkr: lp.f.KR<e, Pk, k, f, s, n, cj, m, Nk>) ->
  {lp.AllW(Hp.V.cells(Nat.add(f, lp.N0(e)), lp.f.Mf(m, n, a12, a13), Hp.Fd(k, m, n)), e, Nk) &&
    HpC.cnt.sub(Nk, Hp.V.cells(Nat.add(f, lp.N0(e)), lp.f.Mf(m, n, a12, a13), Hp.Fd(k, m, n))) == True{} : Bool}:
  match hkr:
    case lp.f.KR.v{hs, ho, hw}:
      +g = Nat.add(f, lp.N0(e))
      +c = Hp.Fd(k, m, n)
      +M1 = lp.f.M1(m, n)
      +Mf = lp.f.Mf(m, n, a12, a13)
      +cs = Hp.V.cells(g, m, c)
      +hnm = lp.f.aw_nm(cs, e, Nk, n, hnl, hni, K.bool.and_l(lp.AllW(cs, e, Nk), HpC.cnt.sub(Nk, cs), hw))
      +ha = Hp.agree.trans(cs, m, M1, Mf, Hp.agree.store1(cs, m, n, 1),
        Hp.agree.store(cs, M1, n, 0n, lp.f.HDR(M1, n, lp.f.V11(m, n, a12, a13)), hnm))
      %Equal.sym(List<&2, U32>, Hp.V.cells(g, Mf, c), cs, P.cp.vcells_frame(g, m, Mf, c, ha)) : {lp.AllW(_, e, Nk) && HpC.cnt.sub(Nk, _) == True{} : Bool}
      hw

# list facts
def lp.f.sub_l(+xs: List<&2, U32>, +ys: List<&2, U32>) -> {HpC.cnt.sub(xs, List.append(&2, U32, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.bool.and_i(U32.is_eq(x, x) || K.Mem(List.append(&2, U32, rest, ys), x), HpC.cnt.sub(rest, Con{x, List.append(&2, U32, rest, ys)}),
        K.bool.or_l(U32.is_eq(x, x), K.Mem(List.append(&2, U32, rest, ys), x), HpV.agree.u32.eq.refl(x)),
        HpC.cnt.sub.cons_r(rest, x, List.append(&2, U32, rest, ys), lp.f.sub_l(rest, ys)))

def lp.f.sub_r(+xs: List<&2, U32>, +ys: List<&2, U32>) -> {HpC.cnt.sub(ys, List.append(&2, U32, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      HpC.cnt.sub.refl(ys)
    case Con{+x, +rest}:
      HpC.cnt.sub.cons_r(ys, x, List.append(&2, U32, rest, ys), lp.f.sub_r(rest, ys))

def lp.f.sub_tr(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +h1: {HpC.cnt.sub(xs, ys) == True{} : Bool}, +h2: {HpC.cnt.sub(ys, zs) == True{} : Bool}) -> {HpC.cnt.sub(xs, zs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      +a = K.bool.and_l(K.Mem(ys, x), HpC.cnt.sub(rest, ys), h1)
      +b = K.bool.and_r(K.Mem(ys, x), HpC.cnt.sub(rest, ys), h1)
      K.bool.and_i(K.Mem(zs, x), HpC.cnt.sub(rest, zs), HpC.cnt.sub.mem(ys, zs, x, h2, a), lp.f.sub_tr(rest, ys, zs, b, h2))

def lp.f.sub_cat(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +h1: {HpC.cnt.sub(xs, zs) == True{} : Bool}, +h2: {HpC.cnt.sub(ys, zs) == True{} : Bool}) ->
  {HpC.cnt.sub(List.append(&2, U32, xs, ys), zs) == True{} : Bool}:
  match xs:
    case Nil{}:
      h2
    case Con{+x, rest}:
      +a = K.bool.and_l(K.Mem(zs, x), HpC.cnt.sub(rest, zs), h1)
      +b = K.bool.and_r(K.Mem(zs, x), HpC.cnt.sub(rest, zs), h1)
      K.bool.and_i(K.Mem(zs, x), HpC.cnt.sub(List.append(&2, U32, rest, ys), zs), a, lp.f.sub_cat(rest, ys, zs, b, h2))

def lp.f.sub_appr(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>) -> {HpC.cnt.sub(rest, Hp.V.app(b, xs, rest)) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {HpC.cnt.sub(rest, Hp.V.app(b, xs, rest)) == True{} : Bool},
    ht => (%Equal.sym(Bool, U32.is_zero(b), True{}, ht) : {HpC.cnt.sub(rest, Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest))) == True{} : Bool};
      HpC.cnt.sub.refl(rest)),
    hf => (%Equal.sym(Bool, U32.is_zero(b), False{}, hf) : {HpC.cnt.sub(rest, Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest))) == True{} : Bool};
      lp.f.sub_r(xs, rest)))

def lp.f.sub_appl(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +hb: {U32.is_zero(b) == False{} : Bool}) ->
  {HpC.cnt.sub(xs, Hp.V.app(b, xs, rest)) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_zero(b), False{}, hb) : {HpC.cnt.sub(xs, Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest))) == True{} : Bool}
  lp.f.sub_l(xs, rest)

def lp.f.aw_cat(xs: List<&2, U32>, +ys: List<&2, U32>, +e: lp.E, +W: List<&2, U32>,
  +h1: {lp.AllW(xs, e, W) == True{} : Bool}, +h2: {lp.AllW(ys, e, W) == True{} : Bool}) ->
  {lp.AllW(List.append(&2, U32, xs, ys), e, W) == True{} : Bool}:
  match xs:
    case Nil{}:
      h2
    case Con{+x, rest}:
      +a = K.bool.and_l(lp.InW(e, W, x), lp.AllW(rest, e, W), h1)
      +b = K.bool.and_r(lp.InW(e, W, x), lp.AllW(rest, e, W), h1)
      K.bool.and_i(lp.InW(e, W, x), lp.AllW(List.append(&2, U32, rest, ys), e, W), a, lp.f.aw_cat(rest, ys, e, W, b, h2))

def lp.f.aw_app(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +e: lp.E, +W: List<&2, U32>,
  hx: @+h: {U32.is_zero(b) == False{} : Bool} -> {lp.AllW(xs, e, W) == True{} : Bool},
  +hr: {lp.AllW(rest, e, W) == True{} : Bool}) -> {lp.AllW(Hp.V.app(b, xs, rest), e, W) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {lp.AllW(Hp.V.app(b, xs, rest), e, W) == True{} : Bool},
    ht => (%Equal.sym(Bool, U32.is_zero(b), True{}, ht) : {lp.AllW(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), e, W) == True{} : Bool}; hr),
    hf => (%Equal.sym(Bool, U32.is_zero(b), False{}, hf) : {lp.AllW(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), e, W) == True{} : Bool};
      lp.f.aw_cat(xs, rest, e, W, hx(hf), hr)))

def lp.f.aw_mono(cs: List<&2, U32>, +e: lp.E, +Nk: List<&2, U32>, +W: List<&2, U32>,
  +hs: {HpC.cnt.sub(Nk, W) == True{} : Bool}, +h: {lp.AllW(cs, e, Nk) == True{} : Bool}) -> {lp.AllW(cs, e, W) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +a = K.bool.and_l(lp.InW(e, Nk, c), lp.AllW(rest, e, Nk), h)
      +b = K.bool.and_r(lp.InW(e, Nk, c), lp.AllW(rest, e, Nk), h)
      +x = lp.x(e)
      +a2 = P.cp.or_elim(K.Mem(lp.Lx(e, Nk), c), Hp.V.img(x, lp.m0(e), c), {lp.InW(e, W, c) == True{} : Bool}, a,
        hm => K.bool.or_l(K.Mem(lp.Lx(e, W), c), Hp.V.img(x, lp.m0(e), c),
          P.cp.or_elim(K.Mem(Nk, c), K.Mem(lp.L0(e), c), {K.Mem(lp.Lx(e, W), c) == True{} : Bool}, lp.f.mo(Nk, lp.L0(e), c, hm),
            hn => lp.f.ml(W, lp.L0(e), c, HpC.cnt.sub.mem(Nk, W, c, hs, hn)),
            h0 => lp.f.mr(W, lp.L0(e), c, h0))),
        hi => K.bool.or_r(K.Mem(lp.Lx(e, W), c), Hp.V.img(x, lp.m0(e), c), hi))
      K.bool.and_i(lp.InW(e, W, c), lp.AllW(rest, e, W), a2, lp.f.aw_mono(rest, e, Nk, W, hs, b))

def lp.f.kpb(t: lp.KP) -> List<&2, U32>:
  match t:
    case lp.KP{_, b}:
      b

# one kid's part of the walk and of the cover, by the kid's case
def lp.f.kaw(+e: lp.E, +P: lp.Pc, +k: Nat, +f: Nat, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +a12: U32, +a13: U32, +Nk: List<&2, U32>, +W: List<&2, U32>,
  +hsw: {HpC.cnt.sub(Nk, W) == True{} : Bool},
  +hnl: {K.Mem(lp.Lx(e, Nk), n) == False{} : Bool}, +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool},
  +hkd: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), Hp.V.bit(k))), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), k), k, f, s, n, cj, m, Nk),
  +hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), Hp.V.bit(k))) == False{} : Bool}) ->
  {lp.AllW(Hp.V.cells(Nat.add(f, lp.N0(e)), lp.f.Mf(m, n, a12, a13), Hp.Fd(k, m, n)), e, W) == True{} : Bool}:
  +Pk = lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), k)
  +K2 = Hp.V.cells(Nat.add(f, lp.N0(e)), lp.f.Mf(m, n, a12, a13), Hp.Fd(k, m, n))
  +r = lp.f.kfr(e, Pk, k, f, s, n, cj, m, a12, a13, Nk, hnl, hni, (%hz : lp.f.KD(_, e, Pk, k, f, s, n, cj, m, Nk); hkd))
  lp.f.aw_mono(K2, e, Nk, W, hsw, K.bool.and_l(lp.AllW(K2, e, Nk), HpC.cnt.sub(Nk, K2), r))

def lp.f.kcv(+e: lp.E, +P: lp.Pc, +k: Nat, +f: Nat, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +a12: U32, +a13: U32, +Nk: List<&2, U32>, +Z: List<&2, U32>,
  +hnl: {K.Mem(lp.Lx(e, Nk), n) == False{} : Bool}, +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool},
  +hkd: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), Hp.V.bit(k))), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), k), k, f, s, n, cj, m, Nk),
  hin: @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), Hp.V.bit(k))) == False{} : Bool} ->
    {HpC.cnt.sub(Hp.V.cells(Nat.add(f, lp.N0(e)), lp.f.Mf(m, n, a12, a13), Hp.Fd(k, m, n)), Z) == True{} : Bool}) ->
  {HpC.cnt.sub(Nk, Z) == True{} : Bool}:
  +Pk = lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), k)
  +zb = U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), Hp.V.bit(k)))
  +K2 = Hp.V.cells(Nat.add(f, lp.N0(e)), lp.f.Mf(m, n, a12, a13), Hp.Fd(k, m, n))
  K.bool.case(zb, {HpC.cnt.sub(Nk, Z) == True{} : Bool},
    ht => (
      +hq : {lp.KP{Hp.Fd(k, m, n), Nk} == lp.KP{Hp.Fd(k, lp.m0(e), s), Nil{}} : lp.KP} = (%ht : lp.f.KD(_, e, Pk, k, f, s, n, cj, m, Nk); hkd)
      +en : {Nk == Nil{} : List<&2, U32>} = Equal.cong(lp.KP, List<&2, U32>, lp.f.kpb, lp.KP{Hp.Fd(k, m, n), Nk}, lp.KP{Hp.Fd(k, lp.m0(e), s), Nil{}}, hq)
      (%Equal.sym(List<&2, U32>, Nk, Nil{}, en) : {HpC.cnt.sub(_, Z) == True{} : Bool}; {==})),
    hf => (
      +r = lp.f.kfr(e, Pk, k, f, s, n, cj, m, a12, a13, Nk, hnl, hni, (%hf : lp.f.KD(_, e, Pk, k, f, s, n, cj, m, Nk); hkd))
      lp.f.sub_tr(Nk, K2, Z, K.bool.and_r(lp.AllW(K2, e, Nk), HpC.cnt.sub(Nk, K2), r), hin(hf))))

# a kid read by fv_part(2) is a cell
def lp.f.hk2(+e: lp.E, +f: Nat, +P: lp.Pc, +s: U32, +n: U32, +p: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, f, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, f, s, n, cj, m, N3),
  +h: {U32.is_zero(lp.f.v0(lp.f.M1(m, n), n, 1)) == False{} : Bool}) ->
  {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), Hp.Fd(2n, lp.f.M1(m, n), n)) == True{} : Bool}:
  +T = Hp.Tg(lp.m0(e), s)
  +ev = lp.f.v0m(e, f, P, s, n, cj, m, fr, nx, pg, nw0, N2, N3, hgi, hsrc, hhd)
  +hb = lp.f.bz(U32.is_ne(U32.and(Hp.Fd(1n, lp.f.M1(m, n), lp.f.tc(lp.f.M1(m, n), n)), 1), 0), h)
  +hz = K.bool.not_t(U32.is_zero(U32.and(Hs.Tbl.mask(T), 1)), (%ev : {Bool.not(U32.is_zero(U32.and(_, 1))) == True{} : Bool}; hb))
  %Equal.sym(U32, Hp.Fd(2n, lp.f.M1(m, n), n), Hp.Fd(2n, m, n), lp.f.m1k(m, n, 2n, {==}, {==})) : {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), _) == True{} : Bool}
  lp.f.kc(e, f, P, s, n, cj, m, fr, nx, pg, lp.N23(n, nw0, N2, N3), 2n, N2, hgi, hm => lp.f.lx2(e, n, nw0, N2, N3, Hp.Fd(2n, m, n), hm), hz, hkd2)

# a kid read by fv_part(3) is a cell
def lp.f.hk3(+e: lp.E, +f: Nat, +P: lp.Pc, +s: U32, +n: U32, +p: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, f, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, f, s, n, cj, m, N3),
  +h: {U32.is_zero(lp.f.v0(lp.f.M1(m, n), n, 2)) == False{} : Bool}) ->
  {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), Hp.Fd(3n, lp.f.M1(m, n), n)) == True{} : Bool}:
  +T = Hp.Tg(lp.m0(e), s)
  +ev = lp.f.v0m(e, f, P, s, n, cj, m, fr, nx, pg, nw0, N2, N3, hgi, hsrc, hhd)
  +hb = lp.f.bz(U32.is_ne(U32.and(Hp.Fd(1n, lp.f.M1(m, n), lp.f.tc(lp.f.M1(m, n), n)), 2), 0), h)
  +hz = K.bool.not_t(U32.is_zero(U32.and(Hs.Tbl.mask(T), 2)), (%ev : {Bool.not(U32.is_zero(U32.and(_, 2))) == True{} : Bool}; hb))
  %Equal.sym(U32, Hp.Fd(3n, lp.f.M1(m, n), n), Hp.Fd(3n, m, n), lp.f.m1k(m, n, 3n, {==}, {==})) : {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), _) == True{} : Bool}
  lp.f.kc(e, f, P, s, n, cj, m, fr, nx, pg, lp.N23(n, nw0, N2, N3), 3n, N3, hgi, hm => lp.f.lx3(e, n, nw0, N2, N3, Hp.Fd(3n, m, n), hm), hz, hkd3)

# the field 2 of a Tup or Con is a cell
def lp.f.hd2(+e: lp.E, +f: Nat, +P: lp.Pc, +s: U32, +n: U32, +p: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, f, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, f, s, n, cj, m, N3),
  +h: {U32.is_zero(lp.f.vd(lp.f.M1(m, n), n)) == False{} : Bool}) ->
  {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), Hp.Fd(2n, lp.f.M1(m, n), n)) == True{} : Bool}:
  +T = Hp.Tg(lp.m0(e), s)
  +et = Equal.trans(U32, Hp.Tg(lp.f.M1(m, n), n), Hp.Tg(m, n), T, lp.f.tg_m1(m, n), lp.etg(lp.m0(e), m, n, s, 0, {==}, hhd))
  +em = lp.f.vdt(T, (%et : {U32.is_zero(U32.or(Bool.to_u32(U32.is_eq(_, 10)), Bool.to_u32(U32.is_eq(_, 22)))) == False{} : Bool}; h))
  +hz : {U32.is_zero(U32.and(Hs.Tbl.mask(T), 1)) == False{} : Bool} = (%Equal.sym(U32, Hs.Tbl.mask(T), 3, em) : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; {==})
  %Equal.sym(U32, Hp.Fd(2n, lp.f.M1(m, n), n), Hp.Fd(2n, m, n), lp.f.m1k(m, n, 2n, {==}, {==})) : {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), _) == True{} : Bool}
  lp.f.kc(e, f, P, s, n, cj, m, fr, nx, pg, lp.N23(n, nw0, N2, N3), 2n, N2, hgi, hm => lp.f.lx2(e, n, nw0, N2, N3, Hp.Fd(2n, m, n), hm), hz, hkd2)

# the field 3 of a Tup or Con is a cell
def lp.f.hd3(+e: lp.E, +f: Nat, +P: lp.Pc, +s: U32, +n: U32, +p: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, f, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, f, s, n, cj, m, N3),
  +h: {U32.is_zero(lp.f.vd(lp.f.M1(m, n), n)) == False{} : Bool}) ->
  {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), Hp.Fd(3n, lp.f.M1(m, n), n)) == True{} : Bool}:
  +T = Hp.Tg(lp.m0(e), s)
  +et = Equal.trans(U32, Hp.Tg(lp.f.M1(m, n), n), Hp.Tg(m, n), T, lp.f.tg_m1(m, n), lp.etg(lp.m0(e), m, n, s, 0, {==}, hhd))
  +em = lp.f.vdt(T, (%et : {U32.is_zero(U32.or(Bool.to_u32(U32.is_eq(_, 10)), Bool.to_u32(U32.is_eq(_, 22)))) == False{} : Bool}; h))
  +hz : {U32.is_zero(U32.and(Hs.Tbl.mask(T), 2)) == False{} : Bool} = (%Equal.sym(U32, Hs.Tbl.mask(T), 3, em) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; {==})
  %Equal.sym(U32, Hp.Fd(3n, lp.f.M1(m, n), n), Hp.Fd(3n, m, n), lp.f.m1k(m, n, 3n, {==}, {==})) : {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), _) == True{} : Bool}
  lp.f.kc(e, f, P, s, n, cj, m, fr, nx, pg, lp.N23(n, nw0, N2, N3), 3n, N3, hgi, hm => lp.f.lx3(e, n, nw0, N2, N3, Hp.Fd(3n, m, n), hm), hz, hkd3)

# the loop's invariant after the finish
def lp.f.gi(+e: lp.E, +f: Nat, +P: lp.Pc, +s: U32, +n: U32, +p: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, f, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, f, s, n, cj, m, N3)) ->
  {lp.GI(e, lp.f.Mf(m, n, a12, a13), fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool}:
  +x = lp.x(e)
  +nw = lp.N23(n, nw0, N2, N3)
  +M1 = lp.f.M1(m, n)
  +Mf = lp.f.Mf(m, n, a12, a13)
  +H = lp.f.HDR(M1, n, lp.f.V11(m, n, a12, a13))
  +sv = lp.Sv(e, m, fr, nx, pg)
  +sv1 = lp.Sv(e, M1, fr, nx, pg)
  +svf = lp.Sv(e, Mf, fr, nx, pg)
  +L = lp.LA(e, nw)
  +c1 = Hp.Room(x, sv, L)
  +c2 = lp.CntB(lp.Lx(e, nw), m, L, lp.rs(e))
  +c3 = Hp.Clo(x, sv, L)
  +c4 = U32.is_le(Lg.St.next(lp.st0(e)), nx)
  +c5 = Nat.is_le(R.Stat(sv), R.Stat(lp.st0(e)))
  +c6 = R.Hw(lp.st0(e), sv, Hp.Cx.fi(x), lp.Bmax(e))
  +c7 = lp.NS(nw, m)
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hgi)
  +hns = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, hgi)
  +hw = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, h6)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +hst = K.bool.and_r(c1 && c2 && c3 && c4, c5, h5)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +hnx = K.bool.and_r(c1 && c2 && c3, c4, h4)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  +hclo = K.bool.and_r(c1 && c2, c3, h3)
  +h2 = K.bool.and_l(c1 && c2, c3, h3)
  +hcnt = K.bool.and_r(c1, c2, h2)
  +hroom = K.bool.and_l(c1, c2, h2)
  +hz = lp.f.mem_n(e, n, nw0, N2, N3)
  +hr1 = P.cp.room_store_live(x, sv, L, n, 1n, 1, hroom, hz)
  +hrf = P.cp.room_store_live(x, sv1, L, n, 0n, H, hr1, hz)
  +hpn = lp.f.pn(m, n, a12, a13, lp.m0(e), s, hhd)
  +hbm = lp.f.hbm(lp.m0(e), s, m, n, hhd)
  +d1 = Hp.Room(x, svf, L)
  +d2 = lp.CntB(lp.Lx(e, nw), Mf, L, lp.rs(e))
  +d3 = Hp.Clo(x, svf, L)
  +d5 = Nat.is_le(R.Stat(svf), R.Stat(lp.st0(e)))
  +d6 = R.Hw(lp.st0(e), svf, Hp.Cx.fi(x), lp.Bmax(e))
  +p2 = lp.f.cntb(lp.Lx(e, nw), m, n, a12, a13, L, lp.rs(e), hpn, hbm, hcnt)
  +p3 = lp.f.clo(L, e, m, n, a12, a13, fr, nx, pg, L, hpn, lp.f.sin(e, m, fr, nx, pg, nw0, N2, N3, n, a12, a13, hgi), hclo)
  +p5 = PR.pr.nat_le_from_T(R.Stat(svf), R.Stat(lp.st0(e)),
    N.le_trans(R.Stat(svf), R.Stat(sv), R.Stat(lp.st0(e)), lp.f.stat(e, m, fr, nx, pg, n, a12, a13, lp.m0(e), s, hhd),
      N.toLe(R.Stat(sv), R.Stat(lp.st0(e)), hst)))
  +p7 = lp.f.ns(nw, m, n, a12, a13, hns)
  K.bool.and_i(d1 && d2 && d3 && c4 && d5 && d6, lp.NS(nw, Mf),
    K.bool.and_i(d1 && d2 && d3 && c4 && d5, d6,
      K.bool.and_i(d1 && d2 && d3 && c4, d5,
        K.bool.and_i(d1 && d2 && d3, c4,
          K.bool.and_i(d1 && d2, d3, K.bool.and_i(d1, d2, hrf, p2), p3), hnx), p5), hw), p7)

# the finish writes only n, which is not in LA(e, nw0)
def lp.f.ag(+e: lp.E, +f: Nat, +P: lp.Pc, +s: U32, +n: U32, +p: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, f, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, f, s, n, cj, m, N3)) ->
  {Hp.Agree(lp.LA(e, nw0), m, lp.f.Mf(m, n, a12, a13)) == True{} : Bool}:
  +M1 = lp.f.M1(m, n)
  Hp.agree.trans(lp.LA(e, nw0), m, M1, lp.f.Mf(m, n, a12, a13), Hp.agree.store1(lp.LA(e, nw0), m, n, 1),
    Hp.agree.store(lp.LA(e, nw0), M1, n, 0n, lp.f.HDR(M1, n, lp.f.V11(m, n, a12, a13)), lp.f.ndn(e, m, fr, nx, pg, nw0, N2, N3, n, hgi)))

# the finish keeps the cells at the call
def lp.f.gd(+e: lp.E, +f: Nat, +P: lp.Pc, +s: U32, +n: U32, +p: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, f, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, f, s, n, cj, m, N3)) ->
  lp.GD(e, lp.f.Mf(m, n, a12, a13)):
  +M1 = lp.f.M1(m, n)
  +Mf = lp.f.Mf(m, n, a12, a13)
  +m0 = lp.m0(e)
  +x = lp.x(e)
  +IC = P.cp.in_cells(lp.L0(e), x)
  +ns = lp.ns(e)
  +A1 = Hp.Agree(IC, m0, m)
  +B1 = P.cp.same_f1(ns, m0, m)
  +Hh0 = Hp.H(x, lp.st0(e), lp.L0(e), lp.rs(e), lp.fs(e), lp.chf(e))
  +Hh = Bool.and(Hh0, Nat.is_le(List.length(&2, Hp.Rt, lp.rs(e)), 64n))
  +hAB = K.bool.and_l(Bool.and(A1, B1), Hh, hgd)
  +hHR = K.bool.and_r(Bool.and(A1, B1), Hh, hgd)
  +hH = K.bool.and_l(Hh0, Nat.is_le(List.length(&2, Hp.Rt, lp.rs(e)), 64n), hHR)
  +a0 = K.bool.and_l(A1, B1, hAB)
  +b0 = K.bool.and_r(A1, B1, hAB)
  +nla = lp.f.ndn(e, m, fr, nx, pg, nw0, N2, N3, n, hgi)
  +nL0 = lp.f.nm_L0(e, nw0, n, nla)
  +up = P.cp.upto(U32.to_nat(Hp.Cx.im(x)))
  +hIC : {K.Mem(IC, n) == False{} : Bool} =
    (%Equal.sym(Bool, K.Mem(List.append(&2, U32, lp.L0(e), up), n), Bool.or(K.Mem(lp.L0(e), n), K.Mem(up, n)),
      HpC.cnt.mem.append(lp.L0(e), up, n)) : {_ == False{} : Bool};
      lp.f.or_ff(K.Mem(lp.L0(e), n), K.Mem(up, n), nL0,
        P.cp.upto_not_mem(U32.to_nat(Hp.Cx.im(x)), n, lp.f.ngt(e, m, fr, nx, pg, nw0, N2, N3, n, hgi))))
  +HDR = lp.f.HDR(M1, n, lp.f.V11(m, n, a12, a13))
  +aF = Hp.agree.trans(IC, m0, m, Mf, a0,
    Hp.agree.trans(IC, m, M1, Mf, Hp.agree.store1(IC, m, n, 1), Hp.agree.store(IC, M1, n, 0n, HDR, hIC)))
  +hns = lp.f.nm_sub(ns, lp.L0(e), n, P.cp.outer_nodes_info.p1(x, lp.st0(e), lp.L0(e), lp.rs(e), lp.fs(e), lp.chf(e), hH), nL0)
  +bF = P.cp.same_f1_trans(ns, m0, m, Mf, b0,
    P.cp.same_f1_trans(ns, m, M1, Mf, P.cp.same_f1_put_not_mem(ns, m, n, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, n), 1), hns),
      P.cp.same_f1_put_not_mem(ns, M1, n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(M1, n), HDR), hns)))
  K.bool.and_i(Bool.and(Hp.Agree(IC, m0, Mf), P.cp.same_f1(ns, m0, Mf)), Hh,
    K.bool.and_i(Hp.Agree(IC, m0, Mf), P.cp.same_f1(ns, m0, Mf), aF, bF), hHR)

# n holds the copy of P
# --- lp.o: the copy of the finished node (lp.f.out) ---

def lp.o.kpa(t: lp.KP) -> U32:
  match t:
    case lp.KP{a, _}:
      a

def lp.o.t2a(t: lp.T2) -> Maybe<&2, Bk.Term>:
  match t:
    case lp.T2{a, _}:
      a

def lp.o.t2b(t: lp.T2) -> Bool:
  match t:
    case lp.T2{_, b}:
      b

def lp.o.t4c(t: lp.T4) -> Maybe<&2, Bk.Term>:
  match t:
    case lp.T4{_, _, c, _}:
      c

def lp.o.t4d(t: lp.T4) -> Bool:
  match t:
    case lp.T4{_, _, _, d}:
      d

# the read of a term piece's copy
def lp.o.otm(+e: lp.E, +u: Bk.Term, +G: Nat, +o: U32, +cj: Nat, +M: Cr.Cir.Cells, +hout: lp.Out(e, lp.Pc.t{u}, G, o, cj, M)) ->
  {Hp.V.tm(G, lp.x(e), M, o, cj) == Some{lp.out(e, u, cj)} : Maybe<&2, Bk.Term>}:
  Equal.cong(lp.T2, Maybe<&2, Bk.Term>, lp.o.t2a, lp.T2{Hp.V.tm(G, lp.x(e), M, o, cj), Hp.V.rc(G, M, o, cj)},
    lp.T2{Some{lp.out(e, u, cj)}, True{}}, hout)

# a piece's copy has its variables bound
def lp.o.orca(G: Nat, +e: lp.E, +tg: U32, +a: Bk.Term, +b: Bk.Term, +o: U32, +cj: Nat, +M: Cr.Cir.Cells,
  +hout: lp.Out(e, lp.Pc.a{tg, a, b}, G, o, cj, M)) -> {Hp.V.rc(G, M, o, cj) == True{} : Bool}:
  match G:
    case 0n:
      K.bool.tf({Hp.V.rc(0n, M, o, cj) == True{} : Bool}, hout)
    case 1n++F:
      +d2 = lp.dk(lp.bk(U32.to_nat(tg), 2n), cj)
      Equal.cong(lp.T4, Bool, lp.o.t4d,
        lp.T4{Hp.V.aux.chk(M, o, tg), Hp.V.tm(F, lp.x(e), M, Hp.Fd(2n, M, o), d2), Hp.V.tm(F, lp.x(e), M, Hp.Fd(3n, M, o), cj), Hp.V.rc(1n+F, M, o, cj)},
        lp.T4{True{}, Some{lp.out(e, a, d2)}, Some{lp.out(e, b, cj)}, True{}}, hout)

def lp.o.orc(+e: lp.E, P: lp.Pc, +G: Nat, +o: U32, +cj: Nat, +M: Cr.Cir.Cells, +hout: lp.Out(e, P, G, o, cj, M)) ->
  {Hp.V.rc(G, M, o, cj) == True{} : Bool}:
  match P:
    case lp.Pc.t{+u}:
      Equal.cong(lp.T2, Bool, lp.o.t2b, lp.T2{Hp.V.tm(G, lp.x(e), M, o, cj), Hp.V.rc(G, M, o, cj)},
        lp.T2{Some{lp.out(e, u, cj)}, True{}}, hout)
    case lp.Pc.a{+tg, +a, +b}:
      lp.o.orca(G, e, tg, a, b, o, cj, M, hout)

# an auxiliary cell is no term cell
def lp.o.axn(+m: Cr.Cir.Cells, +c: U32, +tg: U32, -G: Type,
  +hc: {Hp.V.aux.chk(m, c, tg) == True{} : Bool}, +hx: {lp.axt(tg) == True{} : Bool},
  +hlt: {U32.is_lt(Hp.Tg(m, c), 23) == True{} : Bool}) -> G:
  K.bool.ff(G, (%CO.co.ax_ge(tg, hx) : {_ == True{} : Bool}; (%P.cp.aux_chk_tg(m, c, tg, hc) : {U32.is_lt(_, 23) == True{} : Bool}; hlt)))

def lp.o.uqa0(g: Nat, +e: lp.E, +tg: U32, +a1: Bk.Term, +b1: Bk.Term, +c: U32, +d: Nat, +a: Bk.Term, -G: Type,
  +hs: lp.Src(e, lp.Pc.a{tg, a1, b1}, g, c, d),
  +hv: {Hp.V.tm(g, lp.x(e), lp.m0(e), c, lp.D(e, d)) == Some{a} : Maybe<&2, Bk.Term>}) -> G:
  match g:
    case 0n:
      K.bool.tf(G, hs)
    case 1n++f:
      +m0 = lp.m0(e)
      lp.u3({Bool.and(Hp.V.aux.chk(m0, c, tg), lp.axt(tg)) == True{} : Bool},
        {Hp.V.tm(f, lp.x(e), m0, Hp.Fd(2n, m0, c), lp.D(e, lp.dk(lp.bk(U32.to_nat(tg), 2n), d))) == Some{a1} : Maybe<&2, Bk.Term>},
        {Hp.V.tm(f, lp.x(e), m0, Hp.Fd(3n, m0, c), lp.D(e, d)) == Some{b1} : Maybe<&2, Bk.Term>},
        G, lp.k.asrc(e, tg, a1, b1, f, c, d, hs),
        h1 => _ => _ => lp.o.axn(m0, c, tg, G, K.bool.and_l(Hp.V.aux.chk(m0, c, tg), lp.axt(tg), h1),
          K.bool.and_r(Hp.V.aux.chk(m0, c, tg), lp.axt(tg), h1), CO.co.tm_lt23(1n+f, lp.x(e), m0, c, lp.D(e, d), a, hv)))

# a source read as a term is a term piece
def lp.o.uq(+e: lp.E, Pk: lp.Pc, +g: Nat, +c: U32, +d: Nat, +a: Bk.Term, +G: Nat, +o: U32, +M: Cr.Cir.Cells,
  +hs: lp.Src(e, Pk, g, c, d),
  +hv: {Hp.V.tm(g, lp.x(e), lp.m0(e), c, lp.D(e, d)) == Some{a} : Maybe<&2, Bk.Term>},
  +ho: lp.Out(e, Pk, G, o, d, M)) -> lp.Out(e, lp.Pc.t{a}, G, o, d, M):
  match Pk:
    case lp.Pc.t{+w}:
      +r = Hp.V.tm(g, lp.x(e), lp.m0(e), c, lp.D(e, d))
      +ew = P.cp.some_eq(Bk.Term, w, a, Equal.trans(Maybe<&2, Bk.Term>, Some{w}, r, Some{a}, Equal.sym(Maybe<&2, Bk.Term>, r, Some{w}, hs), hv))
      (%ew : lp.Out(e, lp.Pc.t{_}, G, o, d, M); ho)
    case lp.Pc.a{+tg, +a1, +b1}:
      lp.o.uqa0(g, e, tg, a1, b1, c, d, a, lp.Out(e, lp.Pc.t{a}, G, o, d, M), hs, hv)

# a source read as an auxiliary pair is that pair's piece
def lp.o.uqa(+e: lp.E, Pk: lp.Pc, +f2: Nat, +c: U32, +d: Nat, +tgA: U32, +a: Bk.Term, +b: Bk.Term, +F: Nat, +o: U32, +M: Cr.Cir.Cells,
  +hs: lp.Src(e, Pk, 1n+f2, c, d),
  +hx: {lp.axt(tgA) == True{} : Bool},
  +hc: {Hp.V.aux.chk(lp.m0(e), c, tgA) == True{} : Bool},
  +e1: {Hp.V.tm(f2, lp.x(e), lp.m0(e), Hp.Fd(2n, lp.m0(e), c), lp.D(e, lp.dk(lp.bk(U32.to_nat(tgA), 2n), d))) == Some{a} : Maybe<&2, Bk.Term>},
  +e2: {Hp.V.tm(f2, lp.x(e), lp.m0(e), Hp.Fd(3n, lp.m0(e), c), lp.D(e, d)) == Some{b} : Maybe<&2, Bk.Term>},
  +ho: lp.Out(e, Pk, 1n+F, o, d, M)) -> lp.Out(e, lp.Pc.a{tgA, a, b}, 1n+F, o, d, M):
  match Pk:
    case lp.Pc.t{+w}:
      lp.o.axn(lp.m0(e), c, tgA, lp.Out(e, lp.Pc.a{tgA, a, b}, 1n+F, o, d, M), hc, hx, CO.co.tm_lt23(1n+f2, lp.x(e), lp.m0(e), c, lp.D(e, d), w, hs))
    case lp.Pc.a{+tg, +a1, +b1}:
      +m0 = lp.m0(e)
      +x = lp.x(e)
      lp.u3({Bool.and(Hp.V.aux.chk(m0, c, tg), lp.axt(tg)) == True{} : Bool},
        {Hp.V.tm(f2, x, m0, Hp.Fd(2n, m0, c), lp.D(e, lp.dk(lp.bk(U32.to_nat(tg), 2n), d))) == Some{a1} : Maybe<&2, Bk.Term>},
        {Hp.V.tm(f2, x, m0, Hp.Fd(3n, m0, c), lp.D(e, d)) == Some{b1} : Maybe<&2, Bk.Term>},
        lp.Out(e, lp.Pc.a{tgA, a, b}, 1n+F, o, d, M), lp.k.asrc(e, tg, a1, b1, f2, c, d, hs),
        h1 => ha1 => hb1 => (
          +eg = Equal.trans(U32, tg, Hp.Tg(m0, c), tgA,
            Equal.sym(U32, Hp.Tg(m0, c), tg, P.cp.aux_chk_tg(m0, c, tg, K.bool.and_l(Hp.V.aux.chk(m0, c, tg), lp.axt(tg), h1))),
            P.cp.aux_chk_tg(m0, c, tgA, hc))
          +r2 = Hp.V.tm(f2, x, m0, Hp.Fd(2n, m0, c), lp.D(e, lp.dk(lp.bk(U32.to_nat(tgA), 2n), d)))
          +r3 = Hp.V.tm(f2, x, m0, Hp.Fd(3n, m0, c), lp.D(e, d))
          +ha2 : {r2 == Some{a1} : Maybe<&2, Bk.Term>} =
            (%eg : {Hp.V.tm(f2, x, m0, Hp.Fd(2n, m0, c), lp.D(e, lp.dk(lp.bk(U32.to_nat(_), 2n), d))) == Some{a1} : Maybe<&2, Bk.Term>}; ha1)
          +ea = P.cp.some_eq(Bk.Term, a1, a, Equal.trans(Maybe<&2, Bk.Term>, Some{a1}, r2, Some{a}, Equal.sym(Maybe<&2, Bk.Term>, r2, Some{a1}, ha2), e1))
          +eb = P.cp.some_eq(Bk.Term, b1, b, Equal.trans(Maybe<&2, Bk.Term>, Some{b1}, r3, Some{b}, Equal.sym(Maybe<&2, Bk.Term>, r3, Some{b1}, hb1), e2))
          %eb : lp.Out(e, lp.Pc.a{tgA, a, _}, 1n+F, o, d, M)
          %ea : lp.Out(e, lp.Pc.a{tgA, _, b1}, 1n+F, o, d, M)
          %eg : lp.Out(e, lp.Pc.a{_, a1, b1}, 1n+F, o, d, M)
          ho))

# a copied kid's source, its copy at Mf, and that it is not n
def lp.o.ksrc(+e: lp.E, +Pk: lp.Pc, +k: Nat, +f: Nat, +s: U32, +n: U32, +cj: Nat, +m: Cr.Cir.Cells, +Nk: List<&2, U32>,
  +hkr: lp.f.KR<e, Pk, k, f, s, n, cj, m, Nk>) ->
  lp.Src(e, Pk, f, Hp.Fd(k, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj)):
  match hkr:
    case lp.f.KR.v{hs, ho, hw}:
      hs

def lp.o.kfo(+e: lp.E, +Pk: lp.Pc, +k: Nat, +f: Nat, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +a12: U32, +a13: U32, +Nk: List<&2, U32>,
  +hnl: {K.Mem(lp.Lx(e, Nk), n) == False{} : Bool}, +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool},
  +hkr: lp.f.KR<e, Pk, k, f, s, n, cj, m, Nk>) ->
  lp.Out(e, Pk, Nat.add(f, lp.N0(e)), Hp.Fd(k, m, n), lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj), lp.f.Mf(m, n, a12, a13)):
  match hkr:
    case lp.f.KR.v{hs, ho, hw}:
      +g = Nat.add(f, lp.N0(e))
      +c = Hp.Fd(k, m, n)
      +cjk = lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj)
      +M1 = lp.f.M1(m, n)
      +Mf = lp.f.Mf(m, n, a12, a13)
      +cs = Hp.V.cells(g, m, c)
      +hnm = lp.f.aw_nm(cs, e, Nk, n, hnl, hni, K.bool.and_l(lp.AllW(cs, e, Nk), HpC.cnt.sub(Nk, cs), hw))
      +ha = Hp.agree.trans(cs, m, M1, Mf, Hp.agree.store1(cs, m, n, 1),
        Hp.agree.store(cs, M1, n, 0n, lp.f.HDR(M1, n, lp.f.V11(m, n, a12, a13)), hnm))
      lp.k.out_fr(e, Pk, g, c, cjk, m, Mf, lp.k.src_pa(e, Pk, f, Hp.Fd(k, lp.m0(e), s), cjk, hs), ha, ho)

def lp.o.kne(+e: lp.E, +Pk: lp.Pc, +k: Nat, +f2: Nat, +s: U32, +n: U32, +cj: Nat, +m: Cr.Cir.Cells, +Nk: List<&2, U32>,
  +hnl: {K.Mem(lp.Lx(e, Nk), n) == False{} : Bool}, +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool},
  +hkr: lp.f.KR<e, Pk, k, 1n+f2, s, n, cj, m, Nk>) -> {U32.is_eq(n, Hp.Fd(k, m, n)) == False{} : Bool}:
  match hkr:
    case lp.f.KR.v{hs, ho, hw}:
      +c = Hp.Fd(k, m, n)
      +g = Nat.add(f2, lp.N0(e))
      +cs = Hp.V.cells(1n+g, m, c)
      +hnm = lp.f.aw_nm(cs, e, Nk, n, hnl, hni, K.bool.and_l(lp.AllW(cs, e, Nk), HpC.cnt.sub(Nk, cs), hw))
      P.cp.u32_is_eq_sym_f(c, n, P.cp.or_fl(U32.is_eq(c, n),
        K.Mem(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(g, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(g, m, Hp.Fd(3n, m, c)), [])), n), hnm))

# a copied kid reads, at Mf, as the copy of its source's read
def lp.o.ih(+e: lp.E, +P: lp.Pc, +k: Nat, +f2: Nat, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +a12: U32, +a13: U32, +Nk: List<&2, U32>,
  +hnl: {K.Mem(lp.Lx(e, Nk), n) == False{} : Bool}, +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool},
  +hkd: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), Hp.V.bit(k))), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), k), k, 1n+f2, s, n, cj, m, Nk),
  +hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), Hp.V.bit(k))) == False{} : Bool},
  +hfk: {Hp.Fd(k, lp.f.Mf(m, n, a12, a13), n) == Hp.Fd(k, m, n) : U32},
  +a: Bk.Term,
  +h: {Hp.V.tm(1n+f2, lp.x(e), lp.m0(e), Hp.Fd(k, lp.m0(e), s), lp.D(e, lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj))) == Some{a} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(1n+Nat.add(f2, lp.N0(e)), lp.x(e), lp.f.Mf(m, n, a12, a13), Hp.Fd(k, lp.f.Mf(m, n, a12, a13), n), lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj)) ==
    Some{lp.out(e, a, lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj))} : Maybe<&2, Bk.Term>}:
  +Pk = lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), k)
  +cjk = lp.dk(lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k), cj)
  +Mf = lp.f.Mf(m, n, a12, a13)
  +F1 : Nat = 1n+Nat.add(f2, lp.N0(e))
  +hkr : lp.f.KR<e, Pk, k, 1n+f2, s, n, cj, m, Nk> = (%hz : lp.f.KD(_, e, Pk, k, 1n+f2, s, n, cj, m, Nk); hkd)
  +hs = lp.o.ksrc(e, Pk, k, 1n+f2, s, n, cj, m, Nk, hkr)
  +ho = lp.o.kfo(e, Pk, k, 1n+f2, s, n, cj, m, a12, a13, Nk, hnl, hni, hkr)
  +hq = lp.o.uq(e, Pk, 1n+f2, Hp.Fd(k, lp.m0(e), s), cjk, a, F1, Hp.Fd(k, m, n), Mf, hs, h, ho)
  %Equal.sym(U32, Hp.Fd(k, Mf, n), Hp.Fd(k, m, n), hfk) : {Hp.V.tm(F1, lp.x(e), Mf, _, cjk) == Some{lp.out(e, a, cjk)} : Maybe<&2, Bk.Term>}
  lp.o.otm(e, a, F1, Hp.Fd(k, m, n), cjk, Mf, hq)

# the auxiliary pair of a Mat/Eql/Rwt reads, at Mf, as the copy of its source's
def lp.o.iha(+e: lp.E, +P: lp.Pc, +f2: Nat, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +a12: U32, +a13: U32, +N3: List<&2, U32>,
  +hnl: {K.Mem(lp.Lx(e, N3), n) == False{} : Bool}, +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool},
  +hkd: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, 1n+f2, s, n, cj, m, N3),
  +hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)) == False{} : Bool},
  +hb: {lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n) == 0n : Nat},
  +tgA: U32, +a: Bk.Term, +b: Bk.Term,
  +e1: {Hp.V.tm(f2, lp.x(e), lp.m0(e), Hp.Fd(2n, lp.m0(e), Hp.Fd(3n, lp.m0(e), s)), lp.D(e, lp.dk(lp.bk(U32.to_nat(tgA), 2n), cj))) == Some{a} : Maybe<&2, Bk.Term>},
  +e2: {Hp.V.tm(f2, lp.x(e), lp.m0(e), Hp.Fd(3n, lp.m0(e), Hp.Fd(3n, lp.m0(e), s)), lp.D(e, cj)) == Some{b} : Maybe<&2, Bk.Term>},
  +hc: {Hp.V.aux.chk(lp.m0(e), Hp.Fd(3n, lp.m0(e), s), tgA) == True{} : Bool},
  +hx: {lp.axt(tgA) == True{} : Bool}) ->
  ({Hp.V.aux.chk(lp.f.Mf(m, n, a12, a13), Hp.Fd(3n, lp.f.Mf(m, n, a12, a13), n), tgA) == True{} : Bool} &
    ({Hp.V.tm(Nat.add(f2, lp.N0(e)), lp.x(e), lp.f.Mf(m, n, a12, a13), Hp.Fd(2n, lp.f.Mf(m, n, a12, a13), Hp.Fd(3n, lp.f.Mf(m, n, a12, a13), n)),
       lp.dk(lp.bk(U32.to_nat(tgA), 2n), cj)) == Some{lp.out(e, a, lp.dk(lp.bk(U32.to_nat(tgA), 2n), cj))} : Maybe<&2, Bk.Term>} &
     {Hp.V.tm(Nat.add(f2, lp.N0(e)), lp.x(e), lp.f.Mf(m, n, a12, a13), Hp.Fd(3n, lp.f.Mf(m, n, a12, a13), Hp.Fd(3n, lp.f.Mf(m, n, a12, a13), n)), cj) ==
       Some{lp.out(e, b, cj)} : Maybe<&2, Bk.Term>})):
  +T = Hp.Tg(lp.m0(e), s)
  +Pk = lp.kpP(P, U32.to_nat(T), 3n)
  +Mf = lp.f.Mf(m, n, a12, a13)
  +F = Nat.add(f2, lp.N0(e))
  +x = lp.x(e)
  +o = Hp.Fd(3n, m, n)
  +d2 = lp.dk(lp.bk(U32.to_nat(tgA), 2n), cj)
  +hkr : lp.f.KR<e, Pk, 3n, 1n+f2, s, n, cj, m, N3> = (%hz : lp.f.KD(_, e, Pk, 3n, 1n+f2, s, n, cj, m, N3); hkd)
  +hs0 = lp.o.ksrc(e, Pk, 3n, 1n+f2, s, n, cj, m, N3, hkr)
  +ho0 = lp.o.kfo(e, Pk, 3n, 1n+f2, s, n, cj, m, a12, a13, N3, hnl, hni, hkr)
  +hs : lp.Src(e, Pk, 1n+f2, Hp.Fd(3n, lp.m0(e), s), cj) = (%hb : lp.Src(e, Pk, 1n+f2, Hp.Fd(3n, lp.m0(e), s), lp.dk(_, cj)); hs0)
  +ho : lp.Out(e, Pk, 1n+F, o, cj, Mf) = (%hb : lp.Out(e, Pk, 1n+F, o, lp.dk(_, cj), Mf); ho0)
  +hq = lp.o.uqa(e, Pk, f2, Hp.Fd(3n, lp.m0(e), s), cj, tgA, a, b, F, o, Mf, hs, hx, hc, e1, e2, ho)
  +L : lp.T4 = lp.T4{Hp.V.aux.chk(Mf, o, tgA), Hp.V.tm(F, x, Mf, Hp.Fd(2n, Mf, o), d2), Hp.V.tm(F, x, Mf, Hp.Fd(3n, Mf, o), cj), Hp.V.rc(1n+F, Mf, o, cj)}
  +R : lp.T4 = lp.T4{True{}, Some{lp.out(e, a, d2)}, Some{lp.out(e, b, cj)}, True{}}
  %Equal.sym(U32, Hp.Fd(3n, Mf, n), o, lp.f.n_f3(m, n, a12, a13)) :
    ({Hp.V.aux.chk(Mf, _, tgA) == True{} : Bool} &
      ({Hp.V.tm(F, x, Mf, Hp.Fd(2n, Mf, _), d2) == Some{lp.out(e, a, d2)} : Maybe<&2, Bk.Term>} &
       {Hp.V.tm(F, x, Mf, Hp.Fd(3n, Mf, _), cj) == Some{lp.out(e, b, cj)} : Maybe<&2, Bk.Term>}))
  (Equal.cong(lp.T4, Bool, lp.k.t4a, L, R, hq), (Equal.cong(lp.T4, Maybe<&2, Bk.Term>, lp.k.t4b, L, R, hq), Equal.cong(lp.T4, Maybe<&2, Bk.Term>, lp.o.t4c, L, R, hq)))

def lp.o.vb(tag: Nat, +E0: lp.E, +f: Nat, +F: Nat, +s: U32, +mo: Cr.Cir.Cells, +n: U32, +cj: Nat, +q: Bk.Quan, +u: Bk.Term,
  +etg: {U32.to_nat(Hp.Tg(lp.m0(E0), s)) == tag : Nat},
  e2: @+h14: {tag == 14n : Nat} -> {Hp.Fd(2n, mo, n) == Hp.Fd(2n, lp.m0(E0), s) : U32},
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(E0), s))) == False{} : Bool},
  ih2: @+a: Bk.Term -> @+h: {Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, lp.dk(lp.bk(tag, 2n), cj))) == Some{a} : Maybe<&2, Bk.Term>} -> @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(E0), s)), 1)) == False{} : Bool} ->
    {Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), lp.dk(lp.bk(tag, 2n), cj)) == Some{lp.out(E0, a, lp.dk(lp.bk(tag, 2n), cj))} : Maybe<&2, Bk.Term>},
  ih3: @+a: Bk.Term -> @+h: {Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), lp.D(E0, lp.dk(lp.bk(tag, 3n), cj))) == Some{a} : Maybe<&2, Bk.Term>} -> @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(E0), s)), 2)) == False{} : Bool} ->
    {Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), lp.dk(lp.bk(tag, 3n), cj)) == Some{lp.out(E0, a, lp.dk(lp.bk(tag, 3n), cj))} : Maybe<&2, Bk.Term>},
  iha: @+tgA: U32 -> @+a: Bk.Term -> @+b: Bk.Term -> @+e1: {Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, lp.dk(lp.bk(U32.to_nat(tgA), 2n), cj))) == Some{a} : Maybe<&2, Bk.Term>} ->
    @+e2: {Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)) == Some{b} : Maybe<&2, Bk.Term>} -> @+hc: {Hp.V.aux.chk(lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), tgA) == True{} : Bool} -> @+hx: {lp.axt(tgA) == True{} : Bool} -> @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(E0), s)), 2)) == False{} : Bool} -> @+hb: {lp.bk(tag, 3n) == 0n : Nat} ->
    ({Hp.V.aux.chk(mo, Hp.Fd(3n, mo, n), tgA) == True{} : Bool} & ({Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), lp.dk(lp.bk(U32.to_nat(tgA), 2n), cj)) == Some{lp.out(E0, a, lp.dk(lp.bk(U32.to_nat(tgA), 2n), cj))} : Maybe<&2, Bk.Term>} & {Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), cj) == Some{lp.out(E0, b, cj)} : Maybe<&2, Bk.Term>})),
  +eb: {Hp.V.build(tag, lp.x(E0), lp.m0(E0), s, lp.D(E0, cj), q, e => Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), e), e => Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), e), tg => e1 => e2 => k => Hp.V.aux(lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), tg, Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), e1), Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), e2), k)) == Some{u} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>}:
  match tag:
    case 0n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 0, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 1n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 1, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 2n:
      lp.mk2o(E0, a => b => Bk.Term.Ann{a, b}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), lp.D(E0, cj)),
        Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), cj), u, cj, cj, cj,
        a => b => {==}, a => ev => ih2(a, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 2, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 2, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})), b => ev => ih3(b, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 2, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 2, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})), eb)
    case 3n:
      lp.mk2o(E0, a => b => Bk.Term.Let{q, a, b}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), 1n+lp.D(E0, cj)),
        Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), 1n+cj), u, cj, cj, 1n+cj,
        a => b => {==}, a => ev => ih2(a, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 3, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 3, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})), b => ev => ih3(b, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 3, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 3, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})), eb)
    case 4n:
      lp.mk1o(E0, a => Bk.Term.Typ{a}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), u, cj, cj,
        a => {==}, a => ev => ih2(a, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 4, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 4, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})), eb)
    case 5n:
      lp.mk2o(E0, a => b => Bk.Term.Min{a, b}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), lp.D(E0, cj)),
        Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), cj), u, cj, cj, cj,
        a => b => {==}, a => ev => ih2(a, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 5, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 5, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})), b => ev => ih3(b, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 5, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 5, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})), eb)
    case 6n:
      lp.mk2o(E0, a => b => Bk.Term.All{q, a, b}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), 1n+lp.D(E0, cj)),
        Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), 1n+cj), u, cj, cj, 1n+cj,
        a => b => {==}, a => ev => ih2(a, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 6, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 6, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})), b => ev => ih3(b, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 6, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 6, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})), eb)
    case 7n:
      lp.mk1o(E0, a => Bk.Term.Lam{q, a}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), 1n+lp.D(E0, cj)), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), 1n+cj), u, cj, 1n+cj,
        a => {==}, a => ev => ih2(a, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 7, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 7, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})), eb)
    case 8n:
      lp.mk2o(E0, a => b => Bk.Term.App{q, a, b}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), lp.D(E0, cj)),
        Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), cj), u, cj, cj, cj,
        a => b => {==}, a => ev => ih2(a, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 8, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 8, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})), b => ev => ih3(b, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 8, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 8, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})), eb)
    case 9n:
      lp.mk2o(E0, a => b => Bk.Term.Sig{q, a, b}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), 1n+lp.D(E0, cj)),
        Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), 1n+cj), u, cj, cj, 1n+cj,
        a => b => {==}, a => ev => ih2(a, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 9, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 9, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})), b => ev => ih3(b, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 9, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 9, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})), eb)
    case 10n:
      lp.mk2o(E0, a => b => Bk.Term.Tup{q, a, b}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), lp.D(E0, cj)),
        Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), cj), u, cj, cj, cj,
        a => b => {==}, a => ev => ih2(a, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 10, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 10, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})), b => ev => ih3(b, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 10, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 10, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})), eb)
    case 11n:
      lp.mk1o(E0, a => Bk.Term.Prj{a}, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), u, cj, cj,
        a => {==}, a => ev => ih2(a, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 11, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 11, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})), eb)
    case 12n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 12, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 13n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 13, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 14n:
      %Equal.sym(U32, Hp.Fd(2n, mo, n), Hp.Fd(2n, lp.m0(E0), s), e2({==})) : {Hp.V.aux(mo, Hp.Fd(3n, mo, n), Mc.T.pair(), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), cj), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), cj),
        h => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(lp.x(E0)), _), Some{h}, Some{ml})) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>}
      lp.auxs(E0, Hp.Fd(3n, lp.m0(E0), s), Hp.Fd(3n, mo, n), mo, Mc.T.pair(), cj, cj, Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)), Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), cj), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), cj),
        h => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(lp.x(E0)), Hp.Fd(2n, lp.m0(E0), s)), Some{h}, Some{ml}), h => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(lp.x(E0)), Hp.Fd(2n, lp.m0(E0), s)), Some{h}, Some{ml}), u, lp.out(E0, u, cj),
        h => ml => ek => lp.vmato(E0, Hp.V.name(Hp.Cx.ks(lp.x(E0)), Hp.Fd(2n, lp.m0(E0), s)), h, ml, u, cj, ek),
        a => b => e1 => e2 => hc => iha(Mc.T.pair(), a, b, e1, e2, hc, {==}, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 14, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 14, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), {==}), eb)
    case 15n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 15, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 16n:
      lp.bindo(E0, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj),
        a => Hp.V.aux(lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), Mc.T.pair(), Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)), Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)), b => w => Some{Bk.Term.Eql{a, b, w}}),
        a => Hp.V.aux(mo, Hp.Fd(3n, mo, n), Mc.T.pair(), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), cj), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), cj), b => w => Some{Bk.Term.Eql{a, b, w}}),
        u, cj, cj, a => ev => ih2(a, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 16, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 16, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})),
        a => ea => lp.auxs(E0, Hp.Fd(3n, lp.m0(E0), s), Hp.Fd(3n, mo, n), mo, Mc.T.pair(), cj, cj, Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)), Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), cj), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), cj),
          b => w => Some{Bk.Term.Eql{a, b, w}}, b => w => Some{Bk.Term.Eql{lp.out(E0, a, cj), b, w}}, u, lp.out(E0, u, cj),
          b => w => ek => (%P.cp.some_eq(Bk.Term, Bk.Term.Eql{a, b, w}, u, ek) :
            {Some{Bk.Term.Eql{lp.out(E0, a, cj), lp.out(E0, b, cj), lp.out(E0, w, cj)}} == Some{lp.out(E0, _, cj)} : Maybe<&2, Bk.Term>}; {==}),
          b => w => e1 => e2 => hc => iha(Mc.T.pair(), b, w, e1, e2, hc, {==}, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 16, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 16, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), {==}), ea), eb)
    case 17n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 17, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 18n:
      lp.bindo(E0, Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj),
        a => Hp.V.aux(lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), Mc.T.rwt_pf(), Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), 2n+lp.D(E0, cj)), Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)), b => w => Some{Bk.Term.Rwt{a, b, w}}),
        a => Hp.V.aux(mo, Hp.Fd(3n, mo, n), Mc.T.rwt_pf(), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), 2n+cj), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), cj), b => w => Some{Bk.Term.Rwt{a, b, w}}),
        u, cj, cj, a => ev => ih2(a, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 18, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 18, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})),
        a => ea => lp.auxs(E0, Hp.Fd(3n, lp.m0(E0), s), Hp.Fd(3n, mo, n), mo, Mc.T.rwt_pf(), cj, 2n+cj, Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), 2n+lp.D(E0, cj)), Hp.V.tm(f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s)), lp.D(E0, cj)), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), 2n+cj), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), cj),
          b => w => Some{Bk.Term.Rwt{a, b, w}}, b => w => Some{Bk.Term.Rwt{lp.out(E0, a, cj), b, w}}, u, lp.out(E0, u, cj),
          b => w => ek => (%P.cp.some_eq(Bk.Term, Bk.Term.Rwt{a, b, w}, u, ek) :
            {Some{Bk.Term.Rwt{lp.out(E0, a, cj), lp.out(E0, b, 2n+cj), lp.out(E0, w, cj)}} == Some{lp.out(E0, _, cj)} : Maybe<&2, Bk.Term>}; {==}),
          b => w => e1 => e2 => hc => iha(Mc.T.rwt_pf(), b, w, e1, e2, hc, {==}, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 18, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 18, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), {==}), ea), eb)
    case 19n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 19, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 20n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 20, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 21n:
      K.bool.tf({Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>},
        (%P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 21, etg) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk))
    case 22n:
      lp.mk2o(E0, h => tl => Hp.V.con(h, tl), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(2n, lp.m0(E0), s), lp.D(E0, cj)), Hp.V.tm(1n+f, lp.x(E0), lp.m0(E0), Hp.Fd(3n, lp.m0(E0), s), lp.D(E0, cj)),
        Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), cj), Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), cj), u, cj, cj, cj,
        a => b => {==}, a => ev => ih2(a, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 22, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 22, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})), b => ev => ih3(b, ev, (%Equal.sym(U32, Hp.Tg(lp.m0(E0), s), 22, P.cp.tg_eq_from_nat(Hp.Tg(lp.m0(E0), s), 22, etg)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})), eb)
    case 23n+_:
      P.cp.none_ne_some(Bk.Term, {Hp.V.build(tag, lp.x(E0), mo, n, cj, q, e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(2n, mo, n), e), e => Hp.V.tm(1n+F, lp.x(E0), mo, Hp.Fd(3n, mo, n), e), tg => e1 => e2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), e1), Hp.V.tm(F, lp.x(E0), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), e2), k)) == Some{lp.out(E0, u, cj)} : Maybe<&2, Bk.Term>}, u, eb)

# --- lp.o: the finished cell's header ---

def lp.o.tgf(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32, +m0: Cr.Cir.Cells, +s: U32,
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(m0, s, 0) : U32}) -> {Hp.Tg(lp.f.Mf(m, n, a12, a13), n) == Hp.Tg(m0, s) : U32}:
  Equal.trans(U32, Hp.Tg(lp.f.Mf(m, n, a12, a13), n), Hp.Tg(m, n), Hp.Tg(m0, s), lp.f.n_tg(m, n, a12, a13), lp.etg(m0, m, n, s, 0, {==}, hhd))

def lp.o.tm1(+m: Cr.Cir.Cells, +n: U32, +m0: Cr.Cir.Cells, +s: U32,
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(m0, s, 0) : U32}) -> {Hp.Tg(lp.f.M1(m, n), n) == Hp.Tg(m0, s) : U32}:
  Equal.trans(U32, Hp.Tg(lp.f.M1(m, n), n), Hp.Tg(m, n), Hp.Tg(m0, s), lp.f.tg_m1(m, n), lp.etg(m0, m, n, s, 0, {==}, hhd))

# a tag with pointers is no poison
def lp.o.hzT(+T: U32, +hmk: {U32.is_zero(Hs.Tbl.mask(T)) == False{} : Bool}) -> {U32.is_zero(T) == False{} : Bool}:
  K.bool.case(U32.is_zero(T), {U32.is_zero(T) == False{} : Bool},
    ht => K.bool.tf({U32.is_zero(T) == False{} : Bool}, (%P.cp.u32_is_eq_ok(T, 0, ht) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; hmk)),
    hf => hf)

# the finish keeps field 0 of the cells other than n
def lp.o.f0c(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32, +c: U32, +hne: {U32.is_eq(n, c) == False{} : Bool}) ->
  {Hp.Fd(0n, lp.f.M1(m, n), c) == Hp.Fd(0n, lp.f.Mf(m, n, a12, a13), c) : U32}:
  Equal.trans(U32, Hp.Fd(0n, lp.f.M1(m, n), c), Hp.Fd(0n, m, c), Hp.Fd(0n, lp.f.Mf(m, n, a12, a13), c),
    Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(0n, w), Cr.Cir.Cells.get(lp.f.M1(m, n), c), Cr.Cir.Cells.get(m, c),
      PR.pr.cells_get_set_ne(m, n, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, n), 1), c, hne)),
    Equal.sym(U32, Hp.Fd(0n, lp.f.Mf(m, n, a12, a13), c), Hp.Fd(0n, m, c),
      Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(0n, w), Cr.Cir.Cells.get(lp.f.Mf(m, n, a12, a13), c), Cr.Cir.Cells.get(m, c),
        lp.f.get_ne(m, n, a12, a13, c, hne))))

def lp.o.qn1(+m: Cr.Cir.Cells, +n: U32, +m0: Cr.Cir.Cells, +s: U32,
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(m0, s, 0) : U32}) -> {Hp.Qn(lp.f.M1(m, n), n) == Hp.Qn(m0, s) : U32}:
  Equal.trans(U32, Hp.Qn(lp.f.M1(m, n), n), U32.and(U32.shrn(lp.Hd(m0, s, 0), 6n), 3), Hp.Qn(m0, s),
    Equal.cong(U32, U32, w => U32.and(U32.shrn(w, 6n), 3), Hp.Fd(0n, lp.f.M1(m, n), n), lp.Hd(m0, s, 0),
      Equal.trans(U32, Hp.Fd(0n, lp.f.M1(m, n), n), Hp.Fd(0n, m, n), lp.Hd(m0, s, 0), lp.f.m1k(m, n, 0n, {==}, {==}), hhd)),
    Hs.hd.q_of(Hp.Tg(m0, s), Hp.Qn(m0, s), Mc.F.build(), 0, lp.fits(m0, s, 0, {==})))

def lp.o.qn(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32, +m0: Cr.Cir.Cells, +s: U32,
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(m0, s, 0) : U32}) -> {Hp.Qn(lp.f.Mf(m, n, a12, a13), n) == Hp.Qn(m0, s) : U32}:
  +H = Hp.Fd(0n, lp.f.Mf(m, n, a12, a13), n)
  +M1 = lp.f.M1(m, n)
  +f0 = Hp.Fd(0n, M1, n)
  +e1 = Equal.sym(U32, U32.shrn(U32.and(H, 192), 6n), U32.and(U32.shrn(H, 6n), U32.shrn(192, 6n)), Hs.mask.shr_and(H, 192, 6n))
  +e2 = Equal.trans(U32, U32.and(H, 192), U32.and(lp.f.HDR(M1, n, lp.f.V11(m, n, a12, a13)), 192), U32.and(f0, U32.and(255, 192)),
    Equal.cong(U32, U32, w => U32.and(w, 192), H, lp.f.HDR(M1, n, lp.f.V11(m, n, a12, a13)), lp.f.n_f0(m, n, a12, a13)),
    lp.f.hdr_and(M1, n, lp.f.V11(m, n, a12, a13), 192, {==}, {==}, {==}))
  +e3 = Equal.cong(U32, U32, w => U32.shrn(w, 6n), U32.and(H, 192), U32.and(f0, 192), e2)
  +e4 = Hs.mask.shr_and(f0, 192, 6n)
  Equal.trans(U32, Hp.Qn(lp.f.Mf(m, n, a12, a13), n), U32.shrn(U32.and(H, 192), 6n), Hp.Qn(m0, s), e1,
    Equal.trans(U32, U32.shrn(U32.and(H, 192), 6n), U32.shrn(U32.and(f0, 192), 6n), Hp.Qn(m0, s), e3,
      Equal.trans(U32, U32.shrn(U32.and(f0, 192), 6n), Hp.Qn(M1, n), Hp.Qn(m0, s), e4, lp.o.qn1(m, n, m0, s, hhd))))

def lp.o.fvf(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32,
  +hle: {U32.is_le(lp.f.V11(m, n, a12, a13), 524287) == True{} : Bool}) ->
  {Hp.Fv(lp.f.Mf(m, n, a12, a13), n) == lp.f.V11(m, n, a12, a13) : U32}:
  +M1 = lp.f.M1(m, n)
  Equal.trans(U32, Hp.Fv(lp.f.Mf(m, n, a12, a13), n), U32.shrn(lp.f.HDR(M1, n, lp.f.V11(m, n, a12, a13)), 13n), lp.f.V11(m, n, a12, a13),
    Equal.cong(U32, U32, w => U32.shrn(w, 13n), Hp.Fd(0n, lp.f.Mf(m, n, a12, a13), n), lp.f.HDR(M1, n, lp.f.V11(m, n, a12, a13)), lp.f.n_f0(m, n, a12, a13)),
    CO.co.fvh(Hp.Fd(0n, M1, n), lp.f.D2(M1, n), lp.f.V11(m, n, a12, a13), lp.f.d2_and(M1, n, 4294959104, {==}, {==}), hle))

# register 11 after both fv_parts is co.F
def lp.o.v11g(z2: Bool, z3: Bool, +M1: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32) ->
  {lp.f.r11(lp.f.fvb(z3, M1, n, 3n, 2, lp.f.fvb(z2, M1, n, 2n, 0, lp.f.R3{0, a12, a13}))) ==
    CO.co.F(z2, z3, lp.f.t1(M1, n, 2n), lp.f.t2(M1, n, 0), lp.f.t1(M1, n, 3n), lp.f.t2(M1, n, 2)) : U32}:
  match z2 z3:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# the binders that the fv_parts read from the table
def lp.o.tbx(+m: Cr.Cir.Cells, +n: U32, +m0: Cr.Cir.Cells, +s: U32, +sh: U32, +k: Nat,
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(m0, s, 0) : U32},
  +hne: {U32.is_eq(n, U32.add(Mc.I.table(), Hp.Tg(m, n))) == False{} : Bool},
  +hA: {U32.to_nat(U32.and(U32.shrn(Hp.Fd(2n, m, U32.add(Mc.I.table(), Hp.Tg(m, n))), U32.to_nat(U32.and(sh, 31))), 3)) == Hs.Tbl.bind(Hp.Tg(m, n), k) : Nat}) ->
  {lp.f.t2(lp.f.M1(m, n), n, sh) == U32.from_nat(Hs.Tbl.bind(Hp.Tg(m0, s), k)) : U32}:
  +M1 = lp.f.M1(m, n)
  +c = U32.add(Mc.I.table(), Hp.Tg(m, n))
  +sn = U32.to_nat(U32.and(sh, 31))
  +X = U32.and(U32.shrn(Hp.Fd(2n, m, c), sn), 3)
  +e0 : {Hp.Fd(2n, M1, c) == Hp.Fd(2n, m, c) : U32} =
    Equal.cong(Cr.Cir.Cell, U32, w => Cr.Cir.Cell.get(2n, w), Cr.Cir.Cells.get(M1, c), Cr.Cir.Cells.get(m, c),
      PR.pr.cells_get_set_ne(m, n, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, n), 1), c, hne))
  %Equal.sym(U32, Hp.Tg(M1, n), Hp.Tg(m, n), lp.f.tg_m1(m, n)) :
    {U32.and(U32.shrn(Hp.Fd(2n, M1, U32.add(Mc.I.table(), _)), sn), 3) == U32.from_nat(Hs.Tbl.bind(Hp.Tg(m0, s), k)) : U32}
  %Equal.sym(U32, Hp.Fd(2n, M1, c), Hp.Fd(2n, m, c), e0) : {U32.and(U32.shrn(_, sn), 3) == U32.from_nat(Hs.Tbl.bind(Hp.Tg(m0, s), k)) : U32}
  %lp.etg(m0, m, n, s, 0, {==}, hhd) : {X == U32.from_nat(Hs.Tbl.bind(_, k)) : U32}
  Equal.trans(U32, X, U32.from_nat(U32.to_nat(X)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, n), k)),
    Equal.sym(U32, U32.from_nat(U32.to_nat(X)), X, Z.from.to(X)),
    Equal.cong(Nat, U32, w => U32.from_nat(w), U32.to_nat(X), Hs.Tbl.bind(Hp.Tg(m, n), k), hA))

def lp.o.tb(+e: lp.E, +f2: Nat, +P: lp.Pc, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hsrc: lp.Src(e, P, 2n+f2, s, cj),
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32}) ->
  ({lp.f.t2(lp.f.M1(m, n), n, 0) == U32.from_nat(Hs.Tbl.bind(Hp.Tg(lp.m0(e), s), 2n)) : U32} &
    {lp.f.t2(lp.f.M1(m, n), n, 2) == U32.from_nat(Hs.Tbl.bind(Hp.Tg(lp.m0(e), s), 3n)) : U32}):
  +nw = lp.N23(n, nw0, N2, N3)
  +T = Hp.Tg(lp.m0(e), s)
  +tgn = Hp.Tg(m, n)
  +et = lp.etg(lp.m0(e), m, n, s, 0, {==}, hhd)
  +htg2 : {U32.is_lt(tgn, 25) == True{} : Bool} = (%Equal.sym(U32, tgn, T, et) : {U32.is_lt(_, 25) == True{} : Bool}; lp.src_tg(e, P, 1n+f2, s, cj, hsrc))
  +c = U32.add(Mc.I.table(), tgn)
  +tbl = I.img.table(lp.x(e), m, tgn, lp.gi_io(e, m, fr, nx, pg, nw, hgi), htg2)
  +F2 = Hp.Fd(2n, m, c)
  +A1 = U32.is_eq(Hp.Fd(1n, m, c), Hs.Tbl.mask(tgn))
  +A2 = Nat.is_eq(U32.to_nat(U32.and(F2, 3)), Hs.Tbl.bind(tgn, 2n))
  +A3 = Nat.is_eq(U32.to_nat(U32.and(U32.shrn(F2, 2n), 3)), Hs.Tbl.bind(tgn, 3n))
  +A4 = Hp.V.beq(U32.is_ne(Hp.Fd(3n, m, c), 0), Hs.Tbl.former(tgn))
  +h123 = K.bool.and_l(A1 && A2 && A3, A4, tbl)
  +h12 = K.bool.and_l(A1 && A2, A3, h123)
  +h3 = K.bool.and_r(A1 && A2, A3, h123)
  +h2 = K.bool.and_r(A1, A2, h12)
  +hne = lp.ne_tbl(e, m, fr, nx, pg, nw, n, tgn, hgi, lp.f.mem_n(e, n, nw0, N2, N3), htg2)
  (lp.o.tbx(m, n, lp.m0(e), s, 0, 2n, hhd, hne, K.nat.is_eq_ok(U32.to_nat(U32.and(F2, 3)), Hs.Tbl.bind(tgn, 2n), h2)),
    lp.o.tbx(m, n, lp.m0(e), s, 2, 3n, hhd, hne, K.nat.is_eq_ok(U32.to_nat(U32.and(U32.shrn(F2, 2n), 3)), Hs.Tbl.bind(tgn, 3n), h3)))

# the fv_part's test of a kid is the table's mask
def lp.o.zk(+e: lp.E, +f2: Nat, +P: lp.Pc, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hsrc: lp.Src(e, P, 2n+f2, s, cj),
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32}, +bit: U32) ->
  {U32.is_zero(lp.f.v0(lp.f.M1(m, n), n, bit)) == U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), bit)) : Bool}:
  +M1 = lp.f.M1(m, n)
  +y = Hp.Fd(1n, M1, lp.f.tc(M1, n))
  Equal.trans(Bool, U32.is_zero(lp.f.v0(M1, n, bit)), U32.is_zero(U32.and(y, bit)), U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), bit)),
    CO.co.zb(U32.and(y, bit)),
    Equal.cong(U32, Bool, w => U32.is_zero(U32.and(w, bit)), y, Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)),
      lp.f.v0m(e, 1n+f2, P, s, n, cj, m, fr, nx, pg, nw0, N2, N3, hgi, hsrc, hhd)))

# the fv_part's fv of a kid is the view's
def lp.o.a2(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32, +k: Nat, +hk: {Nat.is_le(k, 3n) == True{} : Bool},
  +h1k: {Nat.is_eq(1n, k) == False{} : Bool}, +hfk: {Hp.Fd(k, lp.f.Mf(m, n, a12, a13), n) == Hp.Fd(k, m, n) : U32},
  +hne: {U32.is_eq(n, Hp.Fd(k, m, n)) == False{} : Bool}) ->
  {lp.f.t1(lp.f.M1(m, n), n, k) == Hp.Fv(lp.f.Mf(m, n, a12, a13), Hp.Fd(k, lp.f.Mf(m, n, a12, a13), n)) : U32}:
  +M1 = lp.f.M1(m, n)
  +Mf = lp.f.Mf(m, n, a12, a13)
  +c = Hp.Fd(k, m, n)
  %Equal.sym(U32, Hp.Fd(k, Mf, n), c, hfk) : {lp.f.t1(M1, n, k) == U32.shrn(Hp.Fd(0n, Mf, _), 13n) : U32}
  %Equal.sym(U32, Hp.Fd(k, M1, n), c, lp.f.m1k(m, n, k, hk, h1k)) :
    {U32.shrn(Hp.Fd(0n, M1, _), U32.to_nat(U32.and(13, 31))) == U32.shrn(Hp.Fd(0n, Mf, c), 13n) : U32}
  Equal.cong(U32, U32, w => U32.shrn(w, 13n), Hp.Fd(0n, M1, c), Hp.Fd(0n, Mf, c), lp.o.f0c(m, n, a12, a13, c, hne))

# STATIC is off at n
def lp.o.st(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32) -> {Hp.V.st.ok(lp.f.Mf(m, n, a12, a13), n) == True{} : Bool}:
  +Mf = lp.f.Mf(m, n, a12, a13)
  %Equal.sym(Bool, Hp.Fl(Mf, n, Mc.F.static()), False{}, lp.f.n_ns(m, n, a12, a13)) :
    {Bool.not(_) || (Hp.V.all.static(Hp.Ptrs(Mf, n), Mf) && (Bool.not(U32.is_zero(Hp.Tg(Mf, n))) || Bool.not(U32.is_zero(Hp.Fv(Mf, n))))) == True{} : Bool}
  {==}

# the fv of n is its kids'
def lp.o.fv(+e: lp.E, +f2: Nat, +P: lp.Pc, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hsrc: lp.Src(e, P, 2n+f2, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, 1n+f2, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, 1n+f2, s, n, cj, m, N3),
  +hnl2: {K.Mem(lp.Lx(e, N2), n) == False{} : Bool}, +hnl3: {K.Mem(lp.Lx(e, N3), n) == False{} : Bool},
  +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool}) ->
  {Hp.V.fv.ok(lp.f.Mf(m, n, a12, a13), n) == True{} : Bool}:
  +T = Hp.Tg(lp.m0(e), s)
  +TM = Hs.Tbl.mask(T)
  +M1 = lp.f.M1(m, n)
  +Mf = lp.f.Mf(m, n, a12, a13)
  +V11 = lp.f.V11(m, n, a12, a13)
  +Tf = Hp.Tg(Mf, n)
  +Z2 = U32.is_zero(lp.f.v0(M1, n, 1))
  +Z3 = U32.is_zero(lp.f.v0(M1, n, 2))
  +A2 = lp.f.t1(M1, n, 2n)
  +B2 = lp.f.t2(M1, n, 0)
  +A3 = lp.f.t1(M1, n, 3n)
  +B3 = lp.f.t2(M1, n, 2)
  +Z2v = U32.is_zero(U32.and(Hs.Tbl.mask(Tf), 1))
  +Z3v = U32.is_zero(U32.and(Hs.Tbl.mask(Tf), 2))
  +A2v = Hp.Fv(Mf, Hp.Fd(2n, Mf, n))
  +A3v = Hp.Fv(Mf, Hp.Fd(3n, Mf, n))
  +B2v = U32.from_nat(Hs.Tbl.bind(Tf, 2n))
  +B3v = U32.from_nat(Hs.Tbl.bind(Tf, 3n))
  +tgf = lp.o.tgf(m, n, a12, a13, lp.m0(e), s, hhd)
  +ha2 = P.cp.u32_shrn_13_le_max(Hp.Fd(0n, M1, Hp.Fd(2n, M1, n)))
  +ha3 = P.cp.u32_shrn_13_le_max(Hp.Fd(0n, M1, Hp.Fd(3n, M1, n)))
  +zk2 = lp.o.zk(e, f2, P, s, n, cj, m, fr, nx, pg, nw0, N2, N3, hgi, hsrc, hhd, 1)
  +zk3 = lp.o.zk(e, f2, P, s, n, cj, m, fr, nx, pg, nw0, N2, N3, hgi, hsrc, hhd, 2)
  +ez2 = Equal.trans(Bool, Z2, U32.is_zero(U32.and(TM, 1)), Z2v, zk2,
    Equal.sym(Bool, Z2v, U32.is_zero(U32.and(TM, 1)), Equal.cong(U32, Bool, w => U32.is_zero(U32.and(Hs.Tbl.mask(w), 1)), Tf, T, tgf)))
  +ez3 = Equal.trans(Bool, Z3, U32.is_zero(U32.and(TM, 2)), Z3v, zk3,
    Equal.sym(Bool, Z3v, U32.is_zero(U32.and(TM, 2)), Equal.cong(U32, Bool, w => U32.is_zero(U32.and(Hs.Tbl.mask(w), 2)), Tf, T, tgf)))
  +eb2 = Equal.trans(U32, B2, U32.from_nat(Hs.Tbl.bind(T, 2n)), B2v,
    P.cp.fst({B2 == U32.from_nat(Hs.Tbl.bind(T, 2n)) : U32}, {B3 == U32.from_nat(Hs.Tbl.bind(T, 3n)) : U32}, lp.o.tb(e, f2, P, s, n, cj, m, fr, nx, pg, nw0, N2, N3, hgi, hsrc, hhd)),
    Equal.sym(U32, B2v, U32.from_nat(Hs.Tbl.bind(T, 2n)), Equal.cong(U32, U32, w => U32.from_nat(Hs.Tbl.bind(w, 2n)), Tf, T, tgf)))
  +eb3 = Equal.trans(U32, B3, U32.from_nat(Hs.Tbl.bind(T, 3n)), B3v,
    P.cp.snd({B2 == U32.from_nat(Hs.Tbl.bind(T, 2n)) : U32}, {B3 == U32.from_nat(Hs.Tbl.bind(T, 3n)) : U32}, lp.o.tb(e, f2, P, s, n, cj, m, fr, nx, pg, nw0, N2, N3, hgi, hsrc, hhd)),
    Equal.sym(U32, B3v, U32.from_nat(Hs.Tbl.bind(T, 3n)), Equal.cong(U32, U32, w => U32.from_nat(Hs.Tbl.bind(w, 3n)), Tf, T, tgf)))
  +Pk2 = lp.kpP(P, U32.to_nat(T), 2n)
  +Pk3 = lp.kpP(P, U32.to_nat(T), 3n)
  +eF = lp.o.v11g(Z2, Z3, M1, n, a12, a13)
  +eG = CO.co.fvalg(Z2, Z3, A2, B2, A3, B3, ha2, ha3)
  +eGq = CO.co.G_eq(Z2, Z3, A2, A2v, B2, A3, A3v, B3,
    h => (
      +hz : {U32.is_zero(U32.and(TM, 1)) == False{} : Bool} = Equal.trans(Bool, U32.is_zero(U32.and(TM, 1)), Z2, False{}, Equal.sym(Bool, Z2, U32.is_zero(U32.and(TM, 1)), zk2), h)
      +hkr : lp.f.KR<e, Pk2, 2n, 1n+f2, s, n, cj, m, N2> = (%hz : lp.f.KD(_, e, Pk2, 2n, 1n+f2, s, n, cj, m, N2); hkd2)
      lp.o.a2(m, n, a12, a13, 2n, {==}, {==}, lp.f.n_f2(m, n, a12, a13), lp.o.kne(e, Pk2, 2n, f2, s, n, cj, m, N2, hnl2, hni, hkr))),
    h => (
      +hz : {U32.is_zero(U32.and(TM, 2)) == False{} : Bool} = Equal.trans(Bool, U32.is_zero(U32.and(TM, 2)), Z3, False{}, Equal.sym(Bool, Z3, U32.is_zero(U32.and(TM, 2)), zk3), h)
      +hkr : lp.f.KR<e, Pk3, 3n, 1n+f2, s, n, cj, m, N3> = (%hz : lp.f.KD(_, e, Pk3, 3n, 1n+f2, s, n, cj, m, N3); hkd3)
      lp.o.a2(m, n, a12, a13, 3n, {==}, {==}, lp.f.n_f3(m, n, a12, a13), lp.o.kne(e, Pk3, 3n, f2, s, n, cj, m, N3, hnl3, hni, hkr))))
  +eG4 = CO.co.g4(Z2, Z2v, Z3, Z3v, A2v, B2, B2v, A3v, B3, B3v, ez2, ez3, eb2, eb3)
  +Gm = CO.co.G(Z2, Z3, A2, B2, A3, B3)
  +eFG : {V11 == Gm : U32} = Equal.trans(U32, V11, CO.co.F(Z2, Z3, A2, B2, A3, B3), Gm, eF, eG)
  +ch : {V11 == CO.co.G(Z2v, Z3v, A2v, B2v, A3v, B3v) : U32} = Equal.trans(U32, V11, Gm, CO.co.G(Z2v, Z3v, A2v, B2v, A3v, B3v), eFG,
    Equal.trans(U32, Gm, CO.co.G(Z2, Z3, A2v, B2, A3v, B3), CO.co.G(Z2v, Z3v, A2v, B2v, A3v, B3v), eGq, eG4))
  +hle : {U32.is_le(V11, 524287) == True{} : Bool} = (%Equal.sym(U32, V11, Gm, eFG) : {U32.is_le(_, 524287) == True{} : Bool};
    CO.co.G_le(Z2, Z3, A2, B2, A3, B3, ha2, ha3))
  +eFv = lp.o.fvf(m, n, a12, a13, hle)
  +hzt : {U32.is_zero(Tf) == False{} : Bool} = (%Equal.sym(U32, Tf, T, tgf) : {U32.is_zero(_) == False{} : Bool}; lp.o.hzT(T, hmk))
  %Equal.sym(Bool, U32.is_zero(Tf), False{}, hzt) :
    {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(Mf, n)) || U32.is_eq(Hp.Fv(Mf, n), Hp.V.fv.var(Hp.Fd(2n, Mf, n))), U32.is_eq(Hp.Fv(Mf, n), Hp.V.fv.kids(Mf, n))) == True{} : Bool}
  %Equal.sym(U32, Hp.Fv(Mf, n), V11, eFv) : {U32.is_eq(_, Hp.V.fv.kids(Mf, n)) == True{} : Bool}
  %ch : {U32.is_eq(V11, _) == True{} : Bool}
  P.cp.u32_is_eq_refl(V11)

# a kid of n has its variables bound
def lp.o.krc(+e: lp.E, +P: lp.Pc, +k: Nat, +f2: Nat, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +a12: U32, +a13: U32, +Nk: List<&2, U32>,
  +hnl: {K.Mem(lp.Lx(e, Nk), n) == False{} : Bool}, +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool},
  +hkd: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), Hp.V.bit(k))), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), k), k, 1n+f2, s, n, cj, m, Nk),
  +hfk: {Hp.Fd(k, lp.f.Mf(m, n, a12, a13), n) == Hp.Fd(k, m, n) : U32},
  +hmf: {Hp.V.mask(lp.f.Mf(m, n, a12, a13), n) == Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)) : U32},
  +htf: {Hp.Tg(lp.f.Mf(m, n, a12, a13), n) == Hp.Tg(lp.m0(e), s) : U32},
  +ht25: {U32.is_lt(Hp.Tg(lp.m0(e), s), 25) == True{} : Bool},
  +hk: {Nat.is_eq(k, 2n) || Nat.is_eq(k, 3n) == True{} : Bool}) ->
  {Hp.V.rc.kid(U32.and(Hp.V.mask(lp.f.Mf(m, n, a12, a13), n), Hp.V.bit(k)), Hp.V.rc(1n+Nat.add(f2, lp.N0(e)), lp.f.Mf(m, n, a12, a13),
    Hp.Fd(k, lp.f.Mf(m, n, a12, a13), n), Nat.add(cj, Hs.Tbl.bind(Hp.Tg(lp.f.Mf(m, n, a12, a13), n), k)))) == True{} : Bool}:
  +T = Hp.Tg(lp.m0(e), s)
  +TM = Hs.Tbl.mask(T)
  +Mf = lp.f.Mf(m, n, a12, a13)
  +F1 : Nat = 1n+Nat.add(f2, lp.N0(e))
  +c = Hp.Fd(k, m, n)
  +Pk = lp.kpP(P, U32.to_nat(T), k)
  +cjk = lp.dk(lp.bk(U32.to_nat(T), k), cj)
  %Equal.sym(U32, Hp.V.mask(Mf, n), TM, hmf) :
    {Hp.V.rc.kid(U32.and(_, Hp.V.bit(k)), Hp.V.rc(F1, Mf, Hp.Fd(k, Mf, n), Nat.add(cj, Hs.Tbl.bind(Hp.Tg(Mf, n), k)))) == True{} : Bool}
  %Equal.sym(U32, Hp.Tg(Mf, n), T, htf) :
    {Hp.V.rc.kid(U32.and(TM, Hp.V.bit(k)), Hp.V.rc(F1, Mf, Hp.Fd(k, Mf, n), Nat.add(cj, Hs.Tbl.bind(_, k)))) == True{} : Bool}
  %Equal.sym(U32, Hp.Fd(k, Mf, n), c, hfk) :
    {Hp.V.rc.kid(U32.and(TM, Hp.V.bit(k)), Hp.V.rc(F1, Mf, _, Nat.add(cj, Hs.Tbl.bind(T, k)))) == True{} : Bool}
  +R = Hp.V.rc(F1, Mf, c, Nat.add(cj, Hs.Tbl.bind(T, k)))
  K.bool.case(U32.is_zero(U32.and(TM, Hp.V.bit(k))), {U32.is_zero(U32.and(TM, Hp.V.bit(k))) || R == True{} : Bool},
    ht => K.bool.or_l(U32.is_zero(U32.and(TM, Hp.V.bit(k))), R, ht),
    hf => (
      +hkr : lp.f.KR<e, Pk, k, 1n+f2, s, n, cj, m, Nk> = (%hf : lp.f.KD(_, e, Pk, k, 1n+f2, s, n, cj, m, Nk); hkd)
      +ho = lp.o.kfo(e, Pk, k, 1n+f2, s, n, cj, m, a12, a13, Nk, hnl, hni, hkr)
      +hr = lp.o.orc(e, Pk, F1, c, cjk, Mf, ho)
      +ed : {cjk == Nat.add(cj, Hs.Tbl.bind(T, k)) : Nat} =
        Equal.trans(Nat, cjk, Nat.add(lp.bk(U32.to_nat(T), k), cj), Nat.add(cj, Hs.Tbl.bind(T, k)), lp.dk_add(lp.bk(U32.to_nat(T), k), cj),
          Equal.trans(Nat, Nat.add(lp.bk(U32.to_nat(T), k), cj), Nat.add(Hs.Tbl.bind(T, k), cj), Nat.add(cj, Hs.Tbl.bind(T, k)),
            Equal.cong(Nat, Nat, w => Nat.add(w, cj), lp.bk(U32.to_nat(T), k), Hs.Tbl.bind(T, k), lp.bk_bind(T, ht25, k, hk)),
            Z.add.comm(Hs.Tbl.bind(T, k), cj)))
      K.bool.or_r(U32.is_zero(U32.and(TM, Hp.V.bit(k))), R, (%ed : {Hp.V.rc(F1, Mf, c, _) == True{} : Bool}; hr))))

# n's copy has its variables bound
def lp.o.rc(+e: lp.E, +f2: Nat, +P: lp.Pc, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hsrc: lp.Src(e, P, 2n+f2, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, 1n+f2, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, 1n+f2, s, n, cj, m, N3),
  +hnl2: {K.Mem(lp.Lx(e, N2), n) == False{} : Bool}, +hnl3: {K.Mem(lp.Lx(e, N3), n) == False{} : Bool},
  +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool}) ->
  {Hp.V.rc(2n+Nat.add(f2, lp.N0(e)), lp.f.Mf(m, n, a12, a13), n, cj) == True{} : Bool}:
  +T = Hp.Tg(lp.m0(e), s)
  +Mf = lp.f.Mf(m, n, a12, a13)
  +Tf = Hp.Tg(Mf, n)
  +F1 : Nat = 1n+Nat.add(f2, lp.N0(e))
  +tgf = lp.o.tgf(m, n, a12, a13, lp.m0(e), s, hhd)
  +hmf = lp.f.mkf(m, n, a12, a13, lp.m0(e), s, hhd)
  +ht25 = lp.src_tg(e, P, 1n+f2, s, cj, hsrc)
  +hzt : {U32.is_zero(Tf) == False{} : Bool} = (%Equal.sym(U32, Tf, T, tgf) : {U32.is_zero(_) == False{} : Bool}; lp.o.hzT(T, hmk))
  +K2 = Hp.V.rc.kid(U32.and(Hp.V.mask(Mf, n), 1), Hp.V.rc(F1, Mf, Hp.Fd(2n, Mf, n), Nat.add(cj, Hs.Tbl.bind(Tf, 2n))))
  +K3 = Hp.V.rc.kid(U32.and(Hp.V.mask(Mf, n), 2), Hp.V.rc(F1, Mf, Hp.Fd(3n, Mf, n), Nat.add(cj, Hs.Tbl.bind(Tf, 3n))))
  %Equal.sym(Bool, U32.is_zero(Tf), False{}, hzt) :
    {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(Mf, n)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, Mf, n)), cj), K2 && K3) == True{} : Bool}
  K.bool.and_i(K2, K3,
    lp.o.krc(e, P, 2n, f2, s, n, cj, m, a12, a13, N2, hnl2, hni, hkd2, lp.f.n_f2(m, n, a12, a13), hmf, tgf, ht25, {==}),
    lp.o.krc(e, P, 3n, f2, s, n, cj, m, a12, a13, N3, hnl3, hni, hkd3, lp.f.n_f3(m, n, a12, a13), hmf, tgf, ht25, {==}))

# a Mat's name field is the source's
def lp.o.e2t(+e: lp.E, +P: lp.Pc, +f2: Nat, +s: U32, +n: U32, +cj: Nat, +m: Cr.Cir.Cells, +a12: U32, +a13: U32, +N2: List<&2, U32>,
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, 1n+f2, s, n, cj, m, N2),
  +eT: {Hp.Tg(lp.m0(e), s) == 14 : U32}) -> {Hp.Fd(2n, lp.f.Mf(m, n, a12, a13), n) == Hp.Fd(2n, lp.m0(e), s) : U32}:
  +T = Hp.Tg(lp.m0(e), s)
  +hq : {lp.KP{Hp.Fd(2n, m, n), N2} == lp.KP{Hp.Fd(2n, lp.m0(e), s), Nil{}} : lp.KP} =
    (%eT : lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)), e, lp.kpP(P, U32.to_nat(T), 2n), 2n, 1n+f2, s, n, cj, m, N2); hkd2)
  Equal.trans(U32, Hp.Fd(2n, lp.f.Mf(m, n, a12, a13), n), Hp.Fd(2n, m, n), Hp.Fd(2n, lp.m0(e), s), lp.f.n_f2(m, n, a12, a13),
    Equal.cong(lp.KP, U32, lp.o.kpa, lp.KP{Hp.Fd(2n, m, n), N2}, lp.KP{Hp.Fd(2n, lp.m0(e), s), Nil{}}, hq))

# the DATA and VALUE bits of n's header
def lp.o.fd(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32) ->
  {Hp.Fl(lp.f.Mf(m, n, a12, a13), n, Mc.F.data()) == U32.is_ne(U32.and(lp.f.D1(lp.f.M1(m, n), n), 512), 0) : Bool}:
  +M1 = lp.f.M1(m, n)
  +V11 = lp.f.V11(m, n, a12, a13)
  +R = U32.is_ne(U32.and(lp.f.D1(M1, n), 512), 0)
  %Equal.sym(U32, Hp.Fd(0n, lp.f.Mf(m, n, a12, a13), n), lp.f.HDR(M1, n, V11), lp.f.n_f0(m, n, a12, a13)) : {U32.is_ne(U32.and(_, 512), 0) == R : Bool}
  %Equal.sym(U32, U32.and(lp.f.HDR(M1, n, V11), 512), U32.and(lp.f.D2(M1, n), 512), CO.co.hdrd(Hp.Fd(0n, M1, n), lp.f.D2(M1, n), V11, 512, {==}, {==})) :
    {U32.is_ne(_, 0) == R : Bool}
  %Equal.sym(U32, U32.and(lp.f.D2(M1, n), 512), U32.and(lp.f.D1(M1, n), 512),
    CO.co.d512(U32.is_zero(Bool.to_u32(U32.is_eq(Hp.Tg(M1, n), 22))), lp.f.D1(M1, n))) : {U32.is_ne(_, 0) == R : Bool}
  {==}

def lp.o.fval(+m: Cr.Cir.Cells, +n: U32, +a12: U32, +a13: U32, +m0: Cr.Cir.Cells, +s: U32,
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(m0, s, 0) : U32}) ->
  {Hp.Fl(lp.f.Mf(m, n, a12, a13), n, Mc.F.value()) == U32.is_eq(Hp.Tg(m0, s), 22) : Bool}:
  +M1 = lp.f.M1(m, n)
  +V11 = lp.f.V11(m, n, a12, a13)
  +c22 = U32.is_zero(Bool.to_u32(U32.is_eq(Hp.Tg(M1, n), 22)))
  +A = U32.and(Hp.Fd(0n, M1, Hp.Fd(3n, M1, n)), U32.or(Hp.Fd(0n, M1, Hp.Fd(2n, M1, n)), U32.sub(0, Bool.to_u32(U32.is_eq(lp.f.q(M1, n), 0)))))
  +hdof : {U32.and(lp.f.dof(M1, n), 256) == 0 : U32} =
    Equal.trans(U32, U32.and(U32.and(A, 512), 256), U32.and(A, U32.and(512, 256)), 0, Hs.mask.and_and(A, 512, 256), Hs.mask.and_zero(A))
  +hd1 = lp.f.pk_and(U32.is_zero(lp.f.vd(M1, n)), 0, lp.f.dof(M1, n), 256, Hs.mask.zero_and(256), hdof)
  +R = U32.is_eq(Hp.Tg(m0, s), 22)
  +e2 : {Bool.not(c22) == R : Bool} = Equal.trans(Bool, Bool.not(c22), U32.is_eq(Hp.Tg(M1, n), 22), R, CO.co.nzb(U32.is_eq(Hp.Tg(M1, n), 22)),
    Equal.cong(U32, Bool, w => U32.is_eq(w, 22), Hp.Tg(M1, n), Hp.Tg(m0, s), lp.o.tm1(m, n, m0, s, hhd)))
  %Equal.sym(U32, Hp.Fd(0n, lp.f.Mf(m, n, a12, a13), n), lp.f.HDR(M1, n, V11), lp.f.n_f0(m, n, a12, a13)) : {U32.is_ne(U32.and(_, 256), 0) == R : Bool}
  %Equal.sym(U32, U32.and(lp.f.HDR(M1, n, V11), 256), U32.and(lp.f.D2(M1, n), 256), CO.co.hdrd(Hp.Fd(0n, M1, n), lp.f.D2(M1, n), V11, 256, {==}, {==})) :
    {U32.is_ne(_, 0) == R : Bool}
  Equal.trans(Bool, U32.is_ne(U32.and(lp.f.D2(M1, n), 256), 0), Bool.not(c22), R, CO.co.dv(c22, lp.f.D1(M1, n), hd1), e2)

# at the level 0 nothing has pointers
def lp.o.f0(+e: lp.E, +P: lp.Pc, +s: U32, +n: U32, +cj: Nat, +m: Cr.Cir.Cells, +N2: List<&2, U32>, +N3: List<&2, U32>, -G: Type,
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, 0n, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, 0n, s, n, cj, m, N3)) -> G:
  +T = Hp.Tg(lp.m0(e), s)
  +TM = Hs.Tbl.mask(T)
  +Pk2 = lp.kpP(P, U32.to_nat(T), 2n)
  +Pk3 = lp.kpP(P, U32.to_nat(T), 3n)
  K.bool.case(U32.is_zero(U32.and(TM, 1)), G,
    ht => (
      +pm = lp.mask_pm(T)
      +hor = K.bool.and_r(U32.is_lt(TM, 4), Bool.or(Bool.not(U32.is_zero(U32.and(TM, 1))), U32.is_eq(TM, U32.and(TM, 2))), pm)
      +hor2 : {U32.is_eq(TM, U32.and(TM, 2)) == True{} : Bool} =
        (%ht : {Bool.or(Bool.not(_), U32.is_eq(TM, U32.and(TM, 2))) == True{} : Bool}; hor)
      +hz3 : {U32.is_zero(U32.and(TM, 2)) == False{} : Bool} = (%P.cp.u32_is_eq_ok(TM, U32.and(TM, 2), hor2) : {U32.is_zero(_) == False{} : Bool}; hmk)
      +hkr : lp.f.KR<e, Pk3, 3n, 0n, s, n, cj, m, N3> = (%hz3 : lp.f.KD(_, e, Pk3, 3n, 0n, s, n, cj, m, N3); hkd3)
      lp.src0(G, e, Pk3, Hp.Fd(3n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(T), 3n), cj), lp.o.ksrc(e, Pk3, 3n, 0n, s, n, cj, m, N3, hkr))),
    hf => (
      +hkr : lp.f.KR<e, Pk2, 2n, 0n, s, n, cj, m, N2> = (%hf : lp.f.KD(_, e, Pk2, 2n, 0n, s, n, cj, m, N2); hkd2)
      lp.src0(G, e, Pk2, Hp.Fd(2n, lp.m0(e), s), lp.dk(lp.bk(U32.to_nat(T), 2n), cj), lp.o.ksrc(e, Pk2, 2n, 0n, s, n, cj, m, N2, hkr))))

# --- lp.o: the finished cell's read ---

# the build of a node's read at the source s, and at the new cell n
def lp.o.bs(tag: Nat, +e: lp.E, +f2: Nat, +s: U32, +cj: Nat, q: Bk.Quan) -> Maybe<&2, Bk.Term>:
  Hp.V.build(tag, lp.x(e), lp.m0(e), s, lp.D(e, cj), q, d => Hp.V.tm(1n+f2, lp.x(e), lp.m0(e), Hp.Fd(2n, lp.m0(e), s), d),
    d => Hp.V.tm(1n+f2, lp.x(e), lp.m0(e), Hp.Fd(3n, lp.m0(e), s), d),
    tg => d1 => d2 => k => Hp.V.aux(lp.m0(e), Hp.Fd(3n, lp.m0(e), s), tg, Hp.V.tm(f2, lp.x(e), lp.m0(e), Hp.Fd(2n, lp.m0(e), Hp.Fd(3n, lp.m0(e), s)), d1),
      Hp.V.tm(f2, lp.x(e), lp.m0(e), Hp.Fd(3n, lp.m0(e), Hp.Fd(3n, lp.m0(e), s)), d2), k))

def lp.o.bo(tag: Nat, +e: lp.E, +F: Nat, +mo: Cr.Cir.Cells, +n: U32, +cj: Nat, q: Bk.Quan) -> Maybe<&2, Bk.Term>:
  Hp.V.build(tag, lp.x(e), mo, n, cj, q, d => Hp.V.tm(1n+F, lp.x(e), mo, Hp.Fd(2n, mo, n), d),
    d => Hp.V.tm(1n+F, lp.x(e), mo, Hp.Fd(3n, mo, n), d),
    tg => d1 => d2 => k => Hp.V.aux(mo, Hp.Fd(3n, mo, n), tg, Hp.V.tm(F, lp.x(e), mo, Hp.Fd(2n, mo, Hp.Fd(3n, mo, n)), d1),
      Hp.V.tm(F, lp.x(e), mo, Hp.Fd(3n, mo, Hp.Fd(3n, mo, n)), d2), k))

# the DATA test of the finish, by the tag
def lp.o.vdt(+X: U32) -> U32:
  U32.or(Bool.to_u32(U32.is_eq(X, 10)), Bool.to_u32(U32.is_eq(X, 22)))

# a kid's DATA bit is its copy's
def lp.o.kd(+e: lp.E, +P: lp.Pc, +k: Nat, +f2: Nat, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +a12: U32, +a13: U32, +Nk: List<&2, U32>,
  +hnl: {K.Mem(lp.Lx(e, Nk), n) == False{} : Bool}, +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool},
  +hkd: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), Hp.V.bit(k))), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), k), k, 1n+f2, s, n, cj, m, Nk),
  +hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), Hp.V.bit(k))) == False{} : Bool},
  +hfk: {Hp.Fd(k, lp.f.Mf(m, n, a12, a13), n) == Hp.Fd(k, m, n) : U32},
  +hk: {Nat.is_le(k, 3n) == True{} : Bool}, +h1k: {Nat.is_eq(1n, k) == False{} : Bool},
  +hb: {lp.bk(U32.to_nat(Hp.Tg(lp.m0(e), s)), k) == 0n : Nat},
  +a: Bk.Term,
  +h: {Hp.V.tm(1n+f2, lp.x(e), lp.m0(e), Hp.Fd(k, lp.m0(e), s), lp.D(e, cj)) == Some{a} : Maybe<&2, Bk.Term>}) ->
  {U32.is_ne(U32.and(Hp.Fd(0n, lp.f.M1(m, n), Hp.Fd(k, lp.f.M1(m, n), n)), 512), 0) == El.Term.is_data(lp.out(e, a, cj)) : Bool}:
  +T = Hp.Tg(lp.m0(e), s)
  +M1 = lp.f.M1(m, n)
  +Mf = lp.f.Mf(m, n, a12, a13)
  +F1 : Nat = 1n+Nat.add(f2, lp.N0(e))
  +c = Hp.Fd(k, m, n)
  +Pk = lp.kpP(P, U32.to_nat(T), k)
  +bk = lp.bk(U32.to_nat(T), k)
  +hh : {Hp.V.tm(1n+f2, lp.x(e), lp.m0(e), Hp.Fd(k, lp.m0(e), s), lp.D(e, lp.dk(bk, cj))) == Some{a} : Maybe<&2, Bk.Term>} =
    (%Equal.sym(Nat, bk, 0n, hb) : {Hp.V.tm(1n+f2, lp.x(e), lp.m0(e), Hp.Fd(k, lp.m0(e), s), lp.D(e, lp.dk(_, cj))) == Some{a} : Maybe<&2, Bk.Term>}; h)
  +r = lp.o.ih(e, P, k, f2, s, n, cj, m, a12, a13, Nk, hnl, hni, hkd, hz, hfk, a, hh)
  +r0 : {Hp.V.tm(F1, lp.x(e), Mf, Hp.Fd(k, Mf, n), cj) == Some{lp.out(e, a, cj)} : Maybe<&2, Bk.Term>} =
    (%hb : {Hp.V.tm(F1, lp.x(e), Mf, Hp.Fd(k, Mf, n), lp.dk(_, cj)) == Some{lp.out(e, a, lp.dk(_, cj))} : Maybe<&2, Bk.Term>}; r)
  +dq = CO.co.deq(F1, lp.x(e), Mf, Hp.Fd(k, Mf, n), cj, lp.out(e, a, cj), r0)
  +hkr : lp.f.KR<e, Pk, k, 1n+f2, s, n, cj, m, Nk> = (%hz : lp.f.KD(_, e, Pk, k, 1n+f2, s, n, cj, m, Nk); hkd)
  +hne = lp.o.kne(e, Pk, k, f2, s, n, cj, m, Nk, hnl, hni, hkr)
  %Equal.sym(U32, Hp.Fd(k, M1, n), c, lp.f.m1k(m, n, k, hk, h1k)) :
    {U32.is_ne(U32.and(Hp.Fd(0n, M1, _), 512), 0) == El.Term.is_data(lp.out(e, a, cj)) : Bool}
  %Equal.sym(U32, Hp.Fd(0n, M1, c), Hp.Fd(0n, Mf, c), lp.o.f0c(m, n, a12, a13, c, hne)) :
    {U32.is_ne(U32.and(_, 512), 0) == El.Term.is_data(lp.out(e, a, cj)) : Bool}
  %hfk : {U32.is_ne(U32.and(Hp.Fd(0n, Mf, _), 512), 0) == El.Term.is_data(lp.out(e, a, cj)) : Bool}
  dq

# the quantity bit of the finish is the source's
def lp.o.eq0(+m: Cr.Cir.Cells, +n: U32, +m0: Cr.Cir.Cells, +s: U32,
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(m0, s, 0) : U32}) ->
  {U32.is_eq(lp.f.q(lp.f.M1(m, n), n), 0) == Bool.not(El.Quan.live(Hp.V.quan(Hp.Qn(m0, s)))) : Bool}:
  Equal.trans(Bool, U32.is_eq(Hp.Qn(lp.f.M1(m, n), n), 0), U32.is_eq(Hp.Qn(m0, s), 0), Bool.not(El.Quan.live(Hp.V.quan(Hp.Qn(m0, s)))),
    Equal.cong(U32, Bool, w => U32.is_eq(w, 0), Hp.Qn(lp.f.M1(m, n), n), Hp.Qn(m0, s), lp.o.qn1(m, n, m0, s, hhd)),
    Equal.sym(Bool, Bool.not(El.Quan.live(Hp.V.quan(Hp.Qn(m0, s)))), U32.is_eq(Hp.Qn(m0, s), 0), CO.co.ql(Hp.Qn(m0, s))))

# a Tup's DATA bit
def lp.o.dd10(+e: lp.E, +P: lp.Pc, +f2: Nat, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +a12: U32, +a13: U32, +N2: List<&2, U32>, +N3: List<&2, U32>,
  +hnl2: {K.Mem(lp.Lx(e, N2), n) == False{} : Bool}, +hnl3: {K.Mem(lp.Lx(e, N3), n) == False{} : Bool},
  +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, 1n+f2, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, 1n+f2, s, n, cj, m, N3),
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +u: Bk.Term,
  +eb: {lp.o.bs(U32.to_nat(Hp.Tg(lp.m0(e), s)), e, f2, s, cj, Hp.V.quan(Hp.Qn(lp.m0(e), s))) == Some{u} : Maybe<&2, Bk.Term>},
  +eT: {Hp.Tg(lp.m0(e), s) == 10 : U32}) ->
  {U32.is_ne(U32.and(lp.f.D1(lp.f.M1(m, n), n), 512), 0) == El.Term.is_data(lp.out(e, u, cj)) : Bool}:
  +T = Hp.Tg(lp.m0(e), s)
  +M1 = lp.f.M1(m, n)
  +Q = Hp.Qn(lp.m0(e), s)
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +eX : {Hp.Tg(M1, n) == 10 : U32} = Equal.trans(U32, Hp.Tg(M1, n), T, 10, lp.o.tm1(m, n, m0, s, hhd), eT)
  +eb10 : {lp.o.bs(10n, e, f2, s, cj, Hp.V.quan(Q)) == Some{u} : Maybe<&2, Bk.Term>} =
    (%eT : {lp.o.bs(U32.to_nat(_), e, f2, s, cj, Hp.V.quan(Q)) == Some{u} : Maybe<&2, Bk.Term>}; eb)
  +H2 = Hp.Fd(0n, M1, Hp.Fd(2n, M1, n))
  +H3 = Hp.Fd(0n, M1, Hp.Fd(3n, M1, n))
  +q = lp.f.q(M1, n)
  +c = (U32.is_eq(q, 0) || U32.is_ne(U32.and(H2, 512), 0)) && U32.is_ne(U32.and(H3, 512), 0)
  CO.co.mk2_inv(a => b => Bk.Term.Tup{Hp.V.quan(Q), a, b}, Hp.V.tm(1n+f2, x, m0, Hp.Fd(2n, m0, s), lp.D(e, cj)),
    Hp.V.tm(1n+f2, x, m0, Hp.Fd(3n, m0, s), lp.D(e, cj)), u,
    {U32.is_ne(U32.and(lp.f.D1(M1, n), 512), 0) == El.Term.is_data(lp.out(e, u, cj)) : Bool}, eb10,
    a => b => e1 => e2 => et => (
      +hz2 : {U32.is_zero(U32.and(Hs.Tbl.mask(T), 1)) == False{} : Bool} = (%Equal.sym(U32, T, 10, eT) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})
      +hz3 : {U32.is_zero(U32.and(Hs.Tbl.mask(T), 2)) == False{} : Bool} = (%Equal.sym(U32, T, 10, eT) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})
      +hb2 : {lp.bk(U32.to_nat(T), 2n) == 0n : Nat} = (%Equal.sym(U32, T, 10, eT) : {lp.bk(U32.to_nat(_), 2n) == 0n : Nat}; {==})
      +hb3 : {lp.bk(U32.to_nat(T), 3n) == 0n : Nat} = (%Equal.sym(U32, T, 10, eT) : {lp.bk(U32.to_nat(_), 3n) == 0n : Nat}; {==})
      +k2 = lp.o.kd(e, P, 2n, f2, s, n, cj, m, a12, a13, N2, hnl2, hni, hkd2, hz2, lp.f.n_f2(m, n, a12, a13), {==}, {==}, hb2, a, e1)
      +k3 = lp.o.kd(e, P, 3n, f2, s, n, cj, m, a12, a13, N3, hnl3, hni, hkd3, hz3, lp.f.n_f3(m, n, a12, a13), {==}, {==}, hb3, b, e2)
      +da = El.Term.is_data(lp.out(e, a, cj))
      +db = El.Term.is_data(lp.out(e, b, cj))
      +lq = Bool.not(El.Quan.live(Hp.V.quan(Q)))
      %Equal.sym(U32, Hp.Tg(M1, n), 10, eX) :
        {U32.is_ne(U32.and(Bool.pick(U32, U32.is_zero(lp.o.vdt(_)), 0, lp.f.dof(M1, n)), 512), 0) == El.Term.is_data(lp.out(e, u, cj)) : Bool}
      %Equal.sym(U32, lp.f.dof(M1, n), Bool.pick(U32, c, 512, 0), P.cp.data_of_val(H2, H3, q)) :
        {U32.is_ne(U32.and(_, 512), 0) == El.Term.is_data(lp.out(e, u, cj)) : Bool}
      %Equal.sym(Bool, U32.is_ne(U32.and(Bool.pick(U32, c, 512, 0), 512), 0), c, CO.co.pk512(c)) : {_ == El.Term.is_data(lp.out(e, u, cj)) : Bool}
      %et : {c == El.Term.is_data(lp.out(e, _, cj)) : Bool}
      %Equal.sym(Bool, U32.is_ne(U32.and(H2, 512), 0), da, k2) : {(U32.is_eq(q, 0) || _) && U32.is_ne(U32.and(H3, 512), 0) == (lq || da) && db : Bool}
      %Equal.sym(Bool, U32.is_ne(U32.and(H3, 512), 0), db, k3) : {(U32.is_eq(q, 0) || da) && _ == (lq || da) && db : Bool}
      %Equal.sym(Bool, U32.is_eq(q, 0), lq, lp.o.eq0(m, n, m0, s, hhd)) : {(_ || da) && db == (lq || da) && db : Bool}
      {==}))

# a Con's DATA bit
def lp.o.dd22(+e: lp.E, +P: lp.Pc, +f2: Nat, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +a12: U32, +a13: U32, +N2: List<&2, U32>, +N3: List<&2, U32>,
  +hnl2: {K.Mem(lp.Lx(e, N2), n) == False{} : Bool}, +hnl3: {K.Mem(lp.Lx(e, N3), n) == False{} : Bool},
  +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, 1n+f2, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, 1n+f2, s, n, cj, m, N3),
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +u: Bk.Term,
  +eb: {lp.o.bs(U32.to_nat(Hp.Tg(lp.m0(e), s)), e, f2, s, cj, Hp.V.quan(Hp.Qn(lp.m0(e), s))) == Some{u} : Maybe<&2, Bk.Term>},
  +h5: {Hp.V.q.ok(Hp.Qn(lp.m0(e), s), u) == True{} : Bool},
  +eT: {Hp.Tg(lp.m0(e), s) == 22 : U32}) ->
  {U32.is_ne(U32.and(lp.f.D1(lp.f.M1(m, n), n), 512), 0) == El.Term.is_data(lp.out(e, u, cj)) : Bool}:
  +T = Hp.Tg(lp.m0(e), s)
  +M1 = lp.f.M1(m, n)
  +Q = Hp.Qn(lp.m0(e), s)
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +eX : {Hp.Tg(M1, n) == 22 : U32} = Equal.trans(U32, Hp.Tg(M1, n), T, 22, lp.o.tm1(m, n, m0, s, hhd), eT)
  +eb10 : {lp.o.bs(22n, e, f2, s, cj, Hp.V.quan(Q)) == Some{u} : Maybe<&2, Bk.Term>} =
    (%eT : {lp.o.bs(U32.to_nat(_), e, f2, s, cj, Hp.V.quan(Q)) == Some{u} : Maybe<&2, Bk.Term>}; eb)
  +H2 = Hp.Fd(0n, M1, Hp.Fd(2n, M1, n))
  +H3 = Hp.Fd(0n, M1, Hp.Fd(3n, M1, n))
  +q = lp.f.q(M1, n)
  +c = (U32.is_eq(q, 0) || U32.is_ne(U32.and(H2, 512), 0)) && U32.is_ne(U32.and(H3, 512), 0)
  CO.co.mk2_inv(a => b => Hp.V.con(a, b), Hp.V.tm(1n+f2, x, m0, Hp.Fd(2n, m0, s), lp.D(e, cj)),
    Hp.V.tm(1n+f2, x, m0, Hp.Fd(3n, m0, s), lp.D(e, cj)), u,
    {U32.is_ne(U32.and(lp.f.D1(M1, n), 512), 0) == El.Term.is_data(lp.out(e, u, cj)) : Bool}, eb10,
    a => b => e1 => e2 => et => (
      +hz2 : {U32.is_zero(U32.and(Hs.Tbl.mask(T), 1)) == False{} : Bool} = (%Equal.sym(U32, T, 22, eT) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==})
      +hz3 : {U32.is_zero(U32.and(Hs.Tbl.mask(T), 2)) == False{} : Bool} = (%Equal.sym(U32, T, 22, eT) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==})
      +hb2 : {lp.bk(U32.to_nat(T), 2n) == 0n : Nat} = (%Equal.sym(U32, T, 22, eT) : {lp.bk(U32.to_nat(_), 2n) == 0n : Nat}; {==})
      +hb3 : {lp.bk(U32.to_nat(T), 3n) == 0n : Nat} = (%Equal.sym(U32, T, 22, eT) : {lp.bk(U32.to_nat(_), 3n) == 0n : Nat}; {==})
      +k2 = lp.o.kd(e, P, 2n, f2, s, n, cj, m, a12, a13, N2, hnl2, hni, hkd2, hz2, lp.f.n_f2(m, n, a12, a13), {==}, {==}, hb2, a, e1)
      +k3 = lp.o.kd(e, P, 3n, f2, s, n, cj, m, a12, a13, N3, hnl3, hni, hkd3, hz3, lp.f.n_f3(m, n, a12, a13), {==}, {==}, hb3, b, e2)
      +da = El.Term.is_data(lp.out(e, a, cj))
      +db = El.Term.is_data(lp.out(e, b, cj))
      +hq1 : {U32.is_eq(Q, 1) == True{} : Bool} = (%Equal.sym(Bk.Term, Hp.V.con(a, b), u, et) : {Hp.V.q.ok(Q, _) == True{} : Bool}; h5)
      +eq0 : {U32.is_eq(q, 0) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Qn(M1, n), 1, Equal.trans(U32, Hp.Qn(M1, n), Q, 1, lp.o.qn1(m, n, m0, s, hhd), P.cp.u32_is_eq_ok(Q, 1, hq1))) :
          {U32.is_eq(_, 0) == False{} : Bool}; {==})
      %Equal.sym(U32, Hp.Tg(M1, n), 22, eX) :
        {U32.is_ne(U32.and(Bool.pick(U32, U32.is_zero(lp.o.vdt(_)), 0, lp.f.dof(M1, n)), 512), 0) == El.Term.is_data(lp.out(e, u, cj)) : Bool}
      %Equal.sym(U32, lp.f.dof(M1, n), Bool.pick(U32, c, 512, 0), P.cp.data_of_val(H2, H3, q)) :
        {U32.is_ne(U32.and(_, 512), 0) == El.Term.is_data(lp.out(e, u, cj)) : Bool}
      %Equal.sym(Bool, U32.is_ne(U32.and(Bool.pick(U32, c, 512, 0), 512), 0), c, CO.co.pk512(c)) : {_ == El.Term.is_data(lp.out(e, u, cj)) : Bool}
      %et : {c == El.Term.is_data(lp.out(e, _, cj)) : Bool}
      %Equal.sym(Bool, El.Term.is_data(Hp.V.con(lp.out(e, a, cj), lp.out(e, b, cj))), Bool.and(da, db), P.cp.is_data_con(lp.out(e, a, cj), lp.out(e, b, cj))) :
        {c == _ : Bool}
      %Equal.sym(Bool, U32.is_ne(U32.and(H2, 512), 0), da, k2) : {(U32.is_eq(q, 0) || _) && U32.is_ne(U32.and(H3, 512), 0) == Bool.and(da, db) : Bool}
      %Equal.sym(Bool, U32.is_ne(U32.and(H3, 512), 0), db, k3) : {(U32.is_eq(q, 0) || da) && _ == Bool.and(da, db) : Bool}
      %Equal.sym(Bool, U32.is_eq(q, 0), False{}, eq0) : {(_ || da) && db == Bool.and(da, db) : Bool}
      {==}))

# the view's tag of the source is its cell's
def lp.o.evt(+e: lp.E, +f2: Nat, +s: U32, +cj: Nat, +u: Bk.Term,
  +hsv: {Hp.V.tm(2n+f2, lp.x(e), lp.m0(e), s, lp.D(e, cj)) == Some{u} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tag.of(Hp.Tg(lp.m0(e), s)) == Hp.V.tag(u) : U32}:
  Hp.view.tag(2n+f2, lp.x(e), lp.m0(e), s, lp.D(e, cj), u, hsv)

def lp.o.mku(+e: lp.E, +f2: Nat, +s: U32, +cj: Nat, +u: Bk.Term,
  +hsv: {Hp.V.tm(2n+f2, lp.x(e), lp.m0(e), s, lp.D(e, cj)) == Some{u} : Maybe<&2, Bk.Term>},
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool}) ->
  {U32.is_zero(Hs.Tbl.mask(Hp.V.tag(u))) == False{} : Bool}:
  (%lp.o.evt(e, f2, s, cj, u, hsv) : {U32.is_zero(Hs.Tbl.mask(_)) == False{} : Bool}; CO.co.mko(Hp.Tg(lp.m0(e), s), hmk))

# another tag's DATA bit is 0
def lp.o.ddo(+e: lp.E, +f2: Nat, +s: U32, +n: U32, +cj: Nat, +m: Cr.Cir.Cells,
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +u: Bk.Term,
  +hsv: {Hp.V.tm(2n+f2, lp.x(e), lp.m0(e), s, lp.D(e, cj)) == Some{u} : Maybe<&2, Bk.Term>},
  +hf: {U32.is_eq(Hp.Tg(lp.m0(e), s), 10) == False{} : Bool},
  +hf2: {U32.is_eq(Hp.Tg(lp.m0(e), s), 22) == False{} : Bool}) ->
  {U32.is_ne(U32.and(lp.f.D1(lp.f.M1(m, n), n), 512), 0) == El.Term.is_data(lp.out(e, u, cj)) : Bool}:
  +T = Hp.Tg(lp.m0(e), s)
  +M1 = lp.f.M1(m, n)
  +R = El.Term.is_data(lp.out(e, u, cj))
  +hnz : {U32.is_zero(U32.and(Hs.Tbl.mask(T), 4294967295)) == False{} : Bool} =
    (%Equal.sym(U32, U32.and(Hs.Tbl.mask(T), 4294967295), Hs.Tbl.mask(T), P.cp.u32_and_ones(Hs.Tbl.mask(T))) : {U32.is_zero(_) == False{} : Bool}; hmk)
  +eVT : {Hp.V.tag(u) == T : U32} = Equal.trans(U32, Hp.V.tag(u), Hp.V.tag.of(T), T,
    Equal.sym(U32, Hp.V.tag.of(T), Hp.V.tag(u), lp.o.evt(e, f2, s, cj, u, hsv)), PR.pr.vtag_of_eq_of_mask_nz(T, 4294967295, hf2, hnz))
  +h10 : {U32.is_eq(Hp.V.tag(u), 10) == False{} : Bool} = (%Equal.sym(U32, Hp.V.tag(u), T, eVT) : {U32.is_eq(_, 10) == False{} : Bool}; hf)
  %Equal.sym(U32, Hp.Tg(M1, n), T, lp.o.tm1(m, n, lp.m0(e), s, hhd)) :
    {U32.is_ne(U32.and(Bool.pick(U32, U32.is_zero(lp.o.vdt(_)), 0, lp.f.dof(M1, n)), 512), 0) == R : Bool}
  %Equal.sym(Bool, U32.is_eq(T, 10), False{}, hf) :
    {U32.is_ne(U32.and(Bool.pick(U32, U32.is_zero(U32.or(Bool.to_u32(_), Bool.to_u32(U32.is_eq(T, 22)))), 0, lp.f.dof(M1, n)), 512), 0) == R : Bool}
  %Equal.sym(Bool, U32.is_eq(T, 22), False{}, hf2) :
    {U32.is_ne(U32.and(Bool.pick(U32, U32.is_zero(U32.or(Bool.to_u32(False{}), Bool.to_u32(_))), 0, lp.f.dof(M1, n)), 512), 0) == R : Bool}
  Equal.sym(Bool, R, False{}, CO.co.dat_out(u, lp.ts(e), cj, lp.o.mku(e, f2, s, cj, u, hsv, hmk), h10))

# n's DATA bit is its copy's
def lp.o.dd(+e: lp.E, +P: lp.Pc, +f2: Nat, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +a12: U32, +a13: U32, +N2: List<&2, U32>, +N3: List<&2, U32>,
  +hnl2: {K.Mem(lp.Lx(e, N2), n) == False{} : Bool}, +hnl3: {K.Mem(lp.Lx(e, N3), n) == False{} : Bool},
  +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, 1n+f2, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, 1n+f2, s, n, cj, m, N3),
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +u: Bk.Term,
  +hsv: {Hp.V.tm(2n+f2, lp.x(e), lp.m0(e), s, lp.D(e, cj)) == Some{u} : Maybe<&2, Bk.Term>},
  +eb: {lp.o.bs(U32.to_nat(Hp.Tg(lp.m0(e), s)), e, f2, s, cj, Hp.V.quan(Hp.Qn(lp.m0(e), s))) == Some{u} : Maybe<&2, Bk.Term>},
  +h5: {Hp.V.q.ok(Hp.Qn(lp.m0(e), s), u) == True{} : Bool}) ->
  {U32.is_ne(U32.and(lp.f.D1(lp.f.M1(m, n), n), 512), 0) == El.Term.is_data(lp.out(e, u, cj)) : Bool}:
  +T = Hp.Tg(lp.m0(e), s)
  K.bool.case(U32.is_eq(T, 10), {U32.is_ne(U32.and(lp.f.D1(lp.f.M1(m, n), n), 512), 0) == El.Term.is_data(lp.out(e, u, cj)) : Bool},
    ht => lp.o.dd10(e, P, f2, s, n, cj, m, a12, a13, N2, N3, hnl2, hnl3, hni, hkd2, hkd3, hhd, u, eb, P.cp.u32_is_eq_ok(T, 10, ht)),
    hf => K.bool.case(U32.is_eq(T, 22), {U32.is_ne(U32.and(lp.f.D1(lp.f.M1(m, n), n), 512), 0) == El.Term.is_data(lp.out(e, u, cj)) : Bool},
      ht2 => lp.o.dd22(e, P, f2, s, n, cj, m, a12, a13, N2, N3, hnl2, hnl3, hni, hkd2, hkd3, hhd, u, eb, h5, P.cp.u32_is_eq_ok(T, 22, ht2)),
      hf2 => lp.o.ddo(e, f2, s, n, cj, m, hhd, hmk, u, hsv, hf, hf2)))

# n is no null cell
def lp.o.nz(+e: lp.E, +n: U32, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool}) -> {U32.is_zero(n) == False{} : Bool}:
  K.bool.not_t(U32.is_zero(n), K.bool.and_r(Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), n), Bool.not(U32.is_zero(n)),
    lp.gi_cell(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3), n, hgi, lp.f.mem_n(e, n, nw0, N2, N3))))

# the VALUE condition of the copy
def lp.o.c3(+e: lp.E, +s: U32, +u: Bk.Term, +O: Bk.Term, +V: Bool,
  hv: @+h: {El.Eval.vals(Hp.Cx.ds(lp.x(e)), u, False{}) == True{} : Bool} -> {V == True{} : Bool},
  +h3: {Bool.not(Hp.Fl(lp.m0(e), s, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(lp.x(e)), u, False{}) == True{} : Bool},
  +h4: {Bool.not(U32.is_eq(Hp.Tg(lp.m0(e), s), Mc.T.con())) || Hp.Fl(lp.m0(e), s, Mc.F.value()) == True{} : Bool}) ->
  {Bool.not(U32.is_eq(Hp.Tg(lp.m0(e), s), 22)) || V == True{} : Bool}:
  +T = Hp.Tg(lp.m0(e), s)
  +m0 = lp.m0(e)
  +W = El.Eval.vals(Hp.Cx.ds(lp.x(e)), u, False{})
  K.bool.case(U32.is_eq(T, 22), {Bool.not(U32.is_eq(T, 22)) || V == True{} : Bool},
    ht => (
      +hvl : {Hp.Fl(m0, s, Mc.F.value()) == True{} : Bool} = (%ht : {Bool.not(_) || Hp.Fl(m0, s, Mc.F.value()) == True{} : Bool}; h4)
      +hw : {W == True{} : Bool} = (%hvl : {Bool.not(_) || W == True{} : Bool}; h3)
      K.bool.or_r(Bool.not(U32.is_eq(T, 22)), V, hv(hw))),
    hf => K.bool.or_l(Bool.not(U32.is_eq(T, 22)), V, (%Equal.sym(Bool, U32.is_eq(T, 22), False{}, hf) : {Bool.not(_) == True{} : Bool}; {==})))

# the copy of a term piece, its source's checks given
def lp.o.ott2(+e: lp.E, +f2: Nat, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +u: Bk.Term,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hsrc: {Hp.V.tm(2n+f2, lp.x(e), lp.m0(e), s, lp.D(e, cj)) == Some{u} : Maybe<&2, Bk.Term>},
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(lp.Pc.t{u}, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, 1n+f2, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(lp.Pc.t{u}, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, 1n+f2, s, n, cj, m, N3),
  +hnl2: {K.Mem(lp.Lx(e, N2), n) == False{} : Bool}, +hnl3: {K.Mem(lp.Lx(e, N3), n) == False{} : Bool},
  +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool},
  +eb: {lp.o.bs(U32.to_nat(Hp.Tg(lp.m0(e), s)), e, f2, s, cj, Hp.V.quan(Hp.Qn(lp.m0(e), s))) == Some{u} : Maybe<&2, Bk.Term>},
  +h3: {Bool.not(Hp.Fl(lp.m0(e), s, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(lp.x(e)), u, False{}) == True{} : Bool},
  +h4: {Bool.not(U32.is_eq(Hp.Tg(lp.m0(e), s), Mc.T.con())) || Hp.Fl(lp.m0(e), s, Mc.F.value()) == True{} : Bool},
  +h5: {Hp.V.q.ok(Hp.Qn(lp.m0(e), s), u) == True{} : Bool},
  +h6: {Hp.V.leaf.ok(lp.x(e), U32.is_zero(Hp.Fv(lp.m0(e), s)), Hp.Fd(2n, lp.m0(e), s), Hp.Fd(3n, lp.m0(e), s), lp.D(e, cj), u) == True{} : Bool}) ->
  lp.Out(e, lp.Pc.t{u}, Nat.add(2n+f2, lp.N0(e)), n, cj, lp.f.Mf(m, n, a12, a13)):
  +P : lp.Pc = lp.Pc.t{u}
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +T = Hp.Tg(m0, s)
  +Q = Hp.Qn(m0, s)
  +Mf = lp.f.Mf(m, n, a12, a13)
  +F = Nat.add(f2, lp.N0(e))
  +O = lp.out(e, u, cj)
  +tgf = lp.o.tgf(m, n, a12, a13, m0, s, hhd)
  +qnf = lp.o.qn(m, n, a12, a13, m0, s, hhd)
  +evt = lp.o.evt(e, f2, s, cj, u, hsrc)
  +hmkU = lp.o.mku(e, f2, s, cj, u, hsrc, hmk)
  +vb : {lp.o.bo(U32.to_nat(T), e, F, Mf, n, cj, Hp.V.quan(Q)) == Some{O} : Maybe<&2, Bk.Term>} =
    lp.o.vb(U32.to_nat(T), e, f2, F, s, Mf, n, cj, Hp.V.quan(Q), u, {==},
      h14 => lp.o.e2t(e, P, f2, s, n, cj, m, a12, a13, N2, hkd2, P.cp.tg_eq_from_nat(T, 14, h14)),
      hmk,
      a => h => hz => lp.o.ih(e, P, 2n, f2, s, n, cj, m, a12, a13, N2, hnl2, hni, hkd2, hz, lp.f.n_f2(m, n, a12, a13), a, h),
      a => h => hz => lp.o.ih(e, P, 3n, f2, s, n, cj, m, a12, a13, N3, hnl3, hni, hkd3, hz, lp.f.n_f3(m, n, a12, a13), a, h),
      tgA => a => b => e1 => e2 => hc => hx => hz => hb => lp.o.iha(e, P, f2, s, n, cj, m, a12, a13, N3, hnl3, hni, hkd3, hz, hb, tgA, a, b, e1, e2, hc, hx),
      eb)
  +hr : {lp.o.bo(U32.to_nat(Hp.Tg(Mf, n)), e, F, Mf, n, cj, Hp.V.quan(Hp.Qn(Mf, n))) == Some{O} : Maybe<&2, Bk.Term>} =
    (%Equal.sym(U32, Hp.Tg(Mf, n), T, tgf) : {lp.o.bo(U32.to_nat(_), e, F, Mf, n, cj, Hp.V.quan(Hp.Qn(Mf, n))) == Some{O} : Maybe<&2, Bk.Term>};
      (%Equal.sym(U32, Hp.Qn(Mf, n), Q, qnf) : {lp.o.bo(U32.to_nat(T), e, F, Mf, n, cj, Hp.V.quan(_)) == Some{O} : Maybe<&2, Bk.Term>}; vb))
  +ev = lp.o.fval(m, n, a12, a13, m0, s, hhd)
  +eD : {Hp.Fl(Mf, n, Mc.F.data()) == El.Term.is_data(O) : Bool} =
    Equal.trans(Bool, Hp.Fl(Mf, n, Mc.F.data()), U32.is_ne(U32.and(lp.f.D1(lp.f.M1(m, n), n), 512), 0), El.Term.is_data(O),
      lp.o.fd(m, n, a12, a13), lp.o.dd(e, P, f2, s, n, cj, m, a12, a13, N2, N3, hnl2, hnl3, hni, hkd2, hkd3, hhd, hmk, u, hsrc, eb, h5))
  +c1 : {Bool.not(Hp.Fl(Mf, n, Mc.F.build())) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.Fl(Mf, n, Mc.F.build()), False{}, lp.f.n_nb(m, n, a12, a13)) : {Bool.not(_) == True{} : Bool}; {==})
  +c2 : {Hp.V.beq(Hp.Fl(Mf, n, Mc.F.data()), El.Term.is_data(O)) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.Fl(Mf, n, Mc.F.data()), El.Term.is_data(O), eD) : {Hp.V.beq(_, El.Term.is_data(O)) == True{} : Bool}; P.cp.beq_refl(El.Term.is_data(O)))
  +VO = El.Eval.vals(Hp.Cx.ds(x), O, False{})
  +c3 : {Bool.not(Hp.Fl(Mf, n, Mc.F.value())) || VO == True{} : Bool} =
    (%Equal.sym(Bool, Hp.Fl(Mf, n, Mc.F.value()), U32.is_eq(T, 22), ev) : {Bool.not(_) || VO == True{} : Bool};
      lp.o.c3(e, s, u, O, VO, hw => P.cp.vals_canon_subst(Hp.Cx.ds(x), u, lp.ts(e), cj, hw), h3, h4))
  +c4x : {Bool.not(U32.is_eq(Hp.Tg(Mf, n), Mc.T.con())) || U32.is_eq(T, 22) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Tg(Mf, n), T, tgf) : {Bool.not(U32.is_eq(_, Mc.T.con())) || U32.is_eq(T, 22) == True{} : Bool}; CO.co.nor(U32.is_eq(T, 22)))
  +c4 : {Bool.not(U32.is_eq(Hp.Tg(Mf, n), Mc.T.con())) || Hp.Fl(Mf, n, Mc.F.value()) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.Fl(Mf, n, Mc.F.value()), U32.is_eq(T, 22), ev) : {Bool.not(U32.is_eq(Hp.Tg(Mf, n), Mc.T.con())) || _ == True{} : Bool}; c4x)
  +c5q : {Hp.V.q.ok(Q, O) == True{} : Bool} = Equal.trans(Bool, Hp.V.q.ok(Q, O), Hp.V.q.ok(Q, u), True{}, CO.co.q_out(Q, u, lp.ts(e), cj, hmkU), h5)
  +c5 : {Hp.V.q.ok(Hp.Qn(Mf, n), O) == True{} : Bool} = (%Equal.sym(U32, Hp.Qn(Mf, n), Q, qnf) : {Hp.V.q.ok(_, O) == True{} : Bool}; c5q)
  +c6 = CO.co.leaf_out(x, U32.is_zero(Hp.Fv(m0, s)), U32.is_zero(Hp.Fv(Mf, n)), Hp.Fd(2n, m0, s), Hp.Fd(2n, Mf, n), Hp.Fd(3n, m0, s), Hp.Fd(3n, Mf, n),
    lp.D(e, cj), cj, u, lp.ts(e), hmkU,
    h14 => lp.o.e2t(e, P, f2, s, n, cj, m, a12, a13, N2, hkd2,
      CO.co.tof14(T, Equal.trans(U32, Hp.V.tag.of(T), Hp.V.tag(u), 14, evt, P.cp.u32_is_eq_ok(Hp.V.tag(u), 14, h14)))),
    h6)
  +c7 = lp.o.fv(e, f2, P, s, n, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hsrc, hmk, hhd, hkd2, hkd3, hnl2, hnl3, hni)
  +hc = CO.co.chk_i(x, Mf, n, cj, O, c1, c2, c3, c4, c5, c6, c7, lp.o.st(m, n, a12, a13))
  +htm : {Hp.V.tm(2n+F, x, Mf, n, cj) == Some{O} : Maybe<&2, Bk.Term>} =
    P.cp.vkeep_intro(U32.is_zero(n), lp.o.bo(U32.to_nat(Hp.Tg(Mf, n)), e, F, Mf, n, cj, Hp.V.quan(Hp.Qn(Mf, n))), x, Mf, n, cj, O,
      lp.o.nz(e, n, m, fr, nx, pg, nw0, N2, N3, hgi), hr, hc)
  +hrc = lp.o.rc(e, f2, P, s, n, cj, m, N2, N3, a12, a13, hsrc, hmk, hhd, hkd2, hkd3, hnl2, hnl3, hni)
  %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(2n+F, x, Mf, n, cj), Some{O}, htm) : {lp.T2{_, Hp.V.rc(2n+F, Mf, n, cj)} == lp.T2{Some{O}, True{}} : lp.T2}
  %Equal.sym(Bool, Hp.V.rc(2n+F, Mf, n, cj), True{}, hrc) : {lp.T2{Some{O}, _} == lp.T2{Some{O}, True{}} : lp.T2}
  {==}

# the copy of a term piece
def lp.o.ott(+e: lp.E, +f2: Nat, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +u: Bk.Term,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hsrc: {Hp.V.tm(2n+f2, lp.x(e), lp.m0(e), s, lp.D(e, cj)) == Some{u} : Maybe<&2, Bk.Term>},
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(lp.Pc.t{u}, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, 1n+f2, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(lp.Pc.t{u}, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, 1n+f2, s, n, cj, m, N3),
  +hnl2: {K.Mem(lp.Lx(e, N2), n) == False{} : Bool}, +hnl3: {K.Mem(lp.Lx(e, N3), n) == False{} : Bool},
  +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool}) ->
  lp.Out(e, lp.Pc.t{u}, Nat.add(2n+f2, lp.N0(e)), n, cj, lp.f.Mf(m, n, a12, a13)):
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +d = lp.D(e, cj)
  P.cp.vkeep_inv(U32.is_zero(s), lp.o.bs(U32.to_nat(Hp.Tg(m0, s)), e, f2, s, cj, Hp.V.quan(Hp.Qn(m0, s))), x, m0, s, d, u,
    lp.Out(e, lp.Pc.t{u}, Nat.add(2n+f2, lp.N0(e)), n, cj, lp.f.Mf(m, n, a12, a13)), hsrc,
    hz => eb => hc => CO.co.chk_e(x, m0, s, d, u, lp.Out(e, lp.Pc.t{u}, Nat.add(2n+f2, lp.N0(e)), n, cj, lp.f.Mf(m, n, a12, a13)), hc,
      h1 => h2 => h3 => h4 => h5 => h6 => h7 => h8 =>
        lp.o.ott2(e, f2, s, n, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, u, hgi, hsrc, hmk, hhd, hkd2, hkd3, hnl2, hnl3, hni, eb, h3, h4, h5, h6)))

# the copy of an auxiliary pair piece
def lp.o.ota(+e: lp.E, +f2: Nat, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +tgA: U32, +a: Bk.Term, +b: Bk.Term,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hsrc: lp.Src(e, lp.Pc.a{tgA, a, b}, 2n+f2, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(lp.Pc.a{tgA, a, b}, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, 1n+f2, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(lp.Pc.a{tgA, a, b}, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, 1n+f2, s, n, cj, m, N3),
  +hnl2: {K.Mem(lp.Lx(e, N2), n) == False{} : Bool}, +hnl3: {K.Mem(lp.Lx(e, N3), n) == False{} : Bool},
  +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool}) ->
  lp.Out(e, lp.Pc.a{tgA, a, b}, Nat.add(2n+f2, lp.N0(e)), n, cj, lp.f.Mf(m, n, a12, a13)):
  +P : lp.Pc = lp.Pc.a{tgA, a, b}
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +T = Hp.Tg(m0, s)
  +Mf = lp.f.Mf(m, n, a12, a13)
  +F = Nat.add(f2, lp.N0(e))
  +d2 = lp.dk(lp.bk(U32.to_nat(tgA), 2n), cj)
  lp.u3({Bool.and(Hp.V.aux.chk(m0, s, tgA), lp.axt(tgA)) == True{} : Bool},
    {Hp.V.tm(1n+f2, x, m0, Hp.Fd(2n, m0, s), lp.D(e, d2)) == Some{a} : Maybe<&2, Bk.Term>},
    {Hp.V.tm(1n+f2, x, m0, Hp.Fd(3n, m0, s), lp.D(e, cj)) == Some{b} : Maybe<&2, Bk.Term>},
    lp.Out(e, P, Nat.add(2n+f2, lp.N0(e)), n, cj, Mf), lp.k.asrc(e, tgA, a, b, 1n+f2, s, cj, hsrc),
    h1 => ha => hb => (
      +hac = K.bool.and_l(Hp.V.aux.chk(m0, s, tgA), lp.axt(tgA), h1)
      +hx = K.bool.and_r(Hp.V.aux.chk(m0, s, tgA), lp.axt(tgA), h1)
      +eT : {T == tgA : U32} = P.cp.aux_chk_tg(m0, s, tgA, hac)
      +hm3 = lp.k.axt_mask(tgA, hx)
      +hz2 : {U32.is_zero(U32.and(Hs.Tbl.mask(T), 1)) == False{} : Bool} =
        (%Equal.sym(U32, T, tgA, eT) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool};
          (%Equal.sym(U32, Hs.Tbl.mask(tgA), 3, hm3) : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; {==}))
      +hz3 : {U32.is_zero(U32.and(Hs.Tbl.mask(T), 2)) == False{} : Bool} =
        (%Equal.sym(U32, T, tgA, eT) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool};
          (%Equal.sym(U32, Hs.Tbl.mask(tgA), 3, hm3) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; {==}))
      +hb3 : {lp.bk(U32.to_nat(T), 3n) == 0n : Nat} =
        (%Equal.sym(U32, T, tgA, eT) : {lp.bk(U32.to_nat(_), 3n) == 0n : Nat}; lp.k.axt_bk3(tgA, hx))
      +ha2 : {Hp.V.tm(1n+f2, x, m0, Hp.Fd(2n, m0, s), lp.D(e, lp.dk(lp.bk(U32.to_nat(T), 2n), cj))) == Some{a} : Maybe<&2, Bk.Term>} =
        (%Equal.sym(U32, T, tgA, eT) : {Hp.V.tm(1n+f2, x, m0, Hp.Fd(2n, m0, s), lp.D(e, lp.dk(lp.bk(U32.to_nat(_), 2n), cj))) == Some{a} : Maybe<&2, Bk.Term>}; ha)
      +hb2 : {Hp.V.tm(1n+f2, x, m0, Hp.Fd(3n, m0, s), lp.D(e, lp.dk(lp.bk(U32.to_nat(T), 3n), cj))) == Some{b} : Maybe<&2, Bk.Term>} =
        (%Equal.sym(Nat, lp.bk(U32.to_nat(T), 3n), 0n, hb3) : {Hp.V.tm(1n+f2, x, m0, Hp.Fd(3n, m0, s), lp.D(e, lp.dk(_, cj))) == Some{b} : Maybe<&2, Bk.Term>}; hb)
      +k2 = lp.o.ih(e, P, 2n, f2, s, n, cj, m, a12, a13, N2, hnl2, hni, hkd2, hz2, lp.f.n_f2(m, n, a12, a13), a, ha2)
      +k3 = lp.o.ih(e, P, 3n, f2, s, n, cj, m, a12, a13, N3, hnl3, hni, hkd3, hz3, lp.f.n_f3(m, n, a12, a13), b, hb2)
      +t2 : {Hp.V.tm(1n+F, x, Mf, Hp.Fd(2n, Mf, n), d2) == Some{lp.out(e, a, d2)} : Maybe<&2, Bk.Term>} =
        (%eT : {Hp.V.tm(1n+F, x, Mf, Hp.Fd(2n, Mf, n), lp.dk(lp.bk(U32.to_nat(_), 2n), cj)) == Some{lp.out(e, a, lp.dk(lp.bk(U32.to_nat(_), 2n), cj))} : Maybe<&2, Bk.Term>}; k2)
      +t3 : {Hp.V.tm(1n+F, x, Mf, Hp.Fd(3n, Mf, n), cj) == Some{lp.out(e, b, cj)} : Maybe<&2, Bk.Term>} =
        (%hb3 : {Hp.V.tm(1n+F, x, Mf, Hp.Fd(3n, Mf, n), lp.dk(_, cj)) == Some{lp.out(e, b, lp.dk(_, cj))} : Maybe<&2, Bk.Term>}; k3)
      +A1 = Bool.not(U32.is_zero(n))
      +A2 = U32.is_eq(Hp.Tg(Mf, n), tgA)
      +A3 = Bool.not(Hp.Fl(Mf, n, Mc.F.build()))
      +A4 = Hp.V.fv.ok(Mf, n)
      +A5 = Hp.V.st.ok(Mf, n)
      +c1 : {A1 == True{} : Bool} = K.bool.not_f(U32.is_zero(n), lp.o.nz(e, n, m, fr, nx, pg, nw0, N2, N3, hgi))
      +c2 : {A2 == True{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(Mf, n), tgA, Equal.trans(U32, Hp.Tg(Mf, n), T, tgA, lp.o.tgf(m, n, a12, a13, m0, s, hhd), eT)) :
          {U32.is_eq(_, tgA) == True{} : Bool}; P.cp.u32_is_eq_refl(tgA))
      +c3 : {A3 == True{} : Bool} =
        (%Equal.sym(Bool, Hp.Fl(Mf, n, Mc.F.build()), False{}, lp.f.n_nb(m, n, a12, a13)) : {Bool.not(_) == True{} : Bool}; {==})
      +c4 = lp.o.fv(e, f2, P, s, n, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hsrc, hmk, hhd, hkd2, hkd3, hnl2, hnl3, hni)
      +hac2 : {Hp.V.aux.chk(Mf, n, tgA) == True{} : Bool} =
        K.bool.and_i(A1 && A2 && A3 && A4, A5,
          K.bool.and_i(A1 && A2 && A3, A4, K.bool.and_i(A1 && A2, A3, K.bool.and_i(A1, A2, c1, c2), c3), c4), lp.o.st(m, n, a12, a13))
      +hrc = lp.o.rc(e, f2, P, s, n, cj, m, N2, N3, a12, a13, hsrc, hmk, hhd, hkd2, hkd3, hnl2, hnl3, hni)
      +R : lp.T4 = lp.T4{True{}, Some{lp.out(e, a, d2)}, Some{lp.out(e, b, cj)}, True{}}
      %Equal.sym(Bool, Hp.V.aux.chk(Mf, n, tgA), True{}, hac2) :
        {lp.T4{_, Hp.V.tm(1n+F, x, Mf, Hp.Fd(2n, Mf, n), d2), Hp.V.tm(1n+F, x, Mf, Hp.Fd(3n, Mf, n), cj), Hp.V.rc(2n+F, Mf, n, cj)} == R : lp.T4}
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+F, x, Mf, Hp.Fd(2n, Mf, n), d2), Some{lp.out(e, a, d2)}, t2) :
        {lp.T4{True{}, _, Hp.V.tm(1n+F, x, Mf, Hp.Fd(3n, Mf, n), cj), Hp.V.rc(2n+F, Mf, n, cj)} == R : lp.T4}
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+F, x, Mf, Hp.Fd(3n, Mf, n), cj), Some{lp.out(e, b, cj)}, t3) :
        {lp.T4{True{}, Some{lp.out(e, a, d2)}, _, Hp.V.rc(2n+F, Mf, n, cj)} == R : lp.T4}
      %Equal.sym(Bool, Hp.V.rc(2n+F, Mf, n, cj), True{}, hrc) :
        {lp.T4{True{}, Some{lp.out(e, a, d2)}, Some{lp.out(e, b, cj)}, _} == R : lp.T4}
      {==}))

def lp.o.otc(P: lp.Pc, +e: lp.E, +f2: Nat, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hsrc: lp.Src(e, P, 2n+f2, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, 1n+f2, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, 1n+f2, s, n, cj, m, N3),
  +hnl2: {K.Mem(lp.Lx(e, N2), n) == False{} : Bool}, +hnl3: {K.Mem(lp.Lx(e, N3), n) == False{} : Bool},
  +hni: {Hp.V.img(lp.x(e), lp.m0(e), n) == False{} : Bool}) ->
  lp.Out(e, P, Nat.add(2n+f2, lp.N0(e)), n, cj, lp.f.Mf(m, n, a12, a13)):
  match P:
    case lp.Pc.t{+u}:
      lp.o.ott(e, f2, s, n, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, u, hgi, hsrc, hmk, hhd, hkd2, hkd3, hnl2, hnl3, hni)
    case lp.Pc.a{+tg, +a, +b}:
      lp.o.ota(e, f2, s, n, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, tg, a, b, hgi, hsrc, hmk, hhd, hkd2, hkd3, hnl2, hnl3, hni)

# the copy of a piece, at least two levels deep
def lp.o.ot(+P: lp.Pc, +e: lp.E, +f2: Nat, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hsrc: lp.Src(e, P, 2n+f2, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, 1n+f2, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, 1n+f2, s, n, cj, m, N3)) ->
  lp.Out(e, P, Nat.add(2n+f2, lp.N0(e)), n, cj, lp.f.Mf(m, n, a12, a13)):
  +hni = lp.f.nimg(e, m, fr, nx, pg, nw0, N2, N3, n, hgi)
  +h32 = lp.f.nd32(e, m, fr, nx, pg, nw0, N2, N3, n, hgi)
  +hL0 = lp.f.nm_L0(e, nw0, n, lp.f.ndn(e, m, fr, nx, pg, nw0, N2, N3, n, hgi))
  +hl2 = lp.f.nlx(e, N2, n, lp.f.nm_app_r(N3, N2, n, h32), hL0)
  +hl3 = lp.f.nlx(e, N3, n, lp.f.nm_app_l(N3, N2, n, h32), hL0)
  lp.o.otc(P, e, f2, s, n, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hsrc, hmk, hhd, hkd2, hkd3, hl2, hl3, hni)

# the copy of the finished node: none at the level 1, as it has pointers
def lp.o.out(f: Nat, +e: lp.E, +P: lp.Pc, +s: U32, +n: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, f, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, f, s, n, cj, m, N3)) ->
  lp.Out(e, P, Nat.add(1n+f, lp.N0(e)), n, cj, lp.f.Mf(m, n, a12, a13)):
  match f:
    case 0n:
      lp.o.f0(e, P, s, n, cj, m, N2, N3, lp.Out(e, P, Nat.add(1n, lp.N0(e)), n, cj, lp.f.Mf(m, n, a12, a13)), hmk, hkd2, hkd3)
    case 1n++f2:
      lp.o.ot(P, e, f2, s, n, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hsrc, hmk, hhd, hkd2, hkd3)

def lp.f.out(+e: lp.E, +f: Nat, +P: lp.Pc, +s: U32, +n: U32, +p: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, f, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, f, s, n, cj, m, N3)) ->
  lp.Out(e, P, Nat.add(1n+f, lp.N0(e)), n, cj, lp.f.Mf(m, n, a12, a13)):
  lp.o.out(f, e, P, s, n, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hsrc, hmk, hhd, hkd2, hkd3)

# the finish keeps the field 1 of the cells other than n
def lp.f.sf1(+e: lp.E, +f: Nat, +P: lp.Pc, +s: U32, +n: U32, +p: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, f, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, f, s, n, cj, m, N3)) ->
  P.cp.SameF1(lp.LN(e, nw0), m, lp.f.Mf(m, n, a12, a13)):
  +M1 = lp.f.M1(m, n)
  +hln = lp.f.nm_ln(e, nw0, n, lp.f.ndn(e, m, fr, nx, pg, nw0, N2, N3, n, hgi))
  P.cp.same_f1_trans(lp.LN(e, nw0), m, M1, lp.f.Mf(m, n, a12, a13),
    P.cp.same_f1_put_not_mem(lp.LN(e, nw0), m, n, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, n), 1), hln),
    P.cp.same_f1_put_not_mem(lp.LN(e, nw0), M1, n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(M1, n), lp.f.HDR(M1, n, lp.f.V11(m, n, a12, a13))), hln))

# the copy's reads visit only new cells, cells at the call and STATIC image cells
def lp.f.aw(+e: lp.E, +f: Nat, +P: lp.Pc, +s: U32, +n: U32, +p: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, f, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, f, s, n, cj, m, N3)) ->
  {lp.AllW(Hp.V.cells(Nat.add(1n+f, lp.N0(e)), lp.f.Mf(m, n, a12, a13), n), e, Con{n, List.append(&2, U32, N3, N2)}) == True{} : Bool}:
  +g = Nat.add(f, lp.N0(e))
  +Mf = lp.f.Mf(m, n, a12, a13)
  +T = Hp.Tg(lp.m0(e), s)
  +TM = Hs.Tbl.mask(T)
  +K2 = Hp.V.cells(g, Mf, Hp.Fd(2n, m, n))
  +K3 = Hp.V.cells(g, Mf, Hp.Fd(3n, m, n))
  +A3 = Hp.V.app(U32.and(TM, 2), K3, [])
  +A2 = Hp.V.app(U32.and(TM, 1), K2, A3)
  +N32 = List.append(&2, U32, N3, N2)
  +W : List<&2, U32> = Con{n, N32}
  +ecn = lp.f.cn(g, m, n, a12, a13, lp.m0(e), s, hhd)
  +hni = lp.f.nimg(e, m, fr, nx, pg, nw0, N2, N3, n, hgi)
  +h32 = lp.f.nd32(e, m, fr, nx, pg, nw0, N2, N3, n, hgi)
  +hL0 = lp.f.nm_L0(e, nw0, n, lp.f.ndn(e, m, fr, nx, pg, nw0, N2, N3, n, hgi))
  +hl2 = lp.f.nlx(e, N2, n, lp.f.nm_app_r(N3, N2, n, h32), hL0)
  +hl3 = lp.f.nlx(e, N3, n, lp.f.nm_app_l(N3, N2, n, h32), hL0)
  +sw2 = HpC.cnt.sub.cons_r(N2, n, N32, lp.f.sub_r(N3, N2))
  +sw3 = HpC.cnt.sub.cons_r(N3, n, N32, lp.f.sub_l(N3, N2))
  +hn = K.bool.or_l(K.Mem(lp.Lx(e, W), n), Hp.V.img(lp.x(e), lp.m0(e), n),
    lp.f.ml(W, lp.L0(e), n, K.bool.or_l(U32.is_eq(n, n), K.Mem(N32, n), HpV.agree.u32.eq.refl(n))))
  +hA = lp.f.aw_app(U32.and(TM, 1), K2, A3, e, W, hz => lp.f.kaw(e, P, 2n, f, s, n, cj, m, a12, a13, N2, W, sw2, hl2, hni, hkd2, hz),
    lp.f.aw_app(U32.and(TM, 2), K3, [], e, W, hz => lp.f.kaw(e, P, 3n, f, s, n, cj, m, a12, a13, N3, W, sw3, hl3, hni, hkd3, hz), {==}))
  %Equal.sym(List<&2, U32>, Hp.V.cells(1n+g, Mf, n), Con{n, A2}, ecn) : {lp.AllW(_, e, W) == True{} : Bool}
  K.bool.and_i(lp.InW(e, W, n), lp.AllW(A2, e, W), hn, hA)

# the copy's new cells are counted in its reads
def lp.f.cv(+e: lp.E, +f: Nat, +P: lp.Pc, +s: U32, +n: U32, +p: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, f, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, f, s, n, cj, m, N3)) ->
  {HpC.cnt.sub(Con{n, List.append(&2, U32, N3, N2)}, Hp.V.cells(Nat.add(1n+f, lp.N0(e)), lp.f.Mf(m, n, a12, a13), n)) == True{} : Bool}:
  +g = Nat.add(f, lp.N0(e))
  +Mf = lp.f.Mf(m, n, a12, a13)
  +T = Hp.Tg(lp.m0(e), s)
  +TM = Hs.Tbl.mask(T)
  +K2 = Hp.V.cells(g, Mf, Hp.Fd(2n, m, n))
  +K3 = Hp.V.cells(g, Mf, Hp.Fd(3n, m, n))
  +A3 = Hp.V.app(U32.and(TM, 2), K3, [])
  +A2 = Hp.V.app(U32.and(TM, 1), K2, A3)
  +N32 = List.append(&2, U32, N3, N2)
  +W : List<&2, U32> = Con{n, N32}
  +ecn = lp.f.cn(g, m, n, a12, a13, lp.m0(e), s, hhd)
  +hni = lp.f.nimg(e, m, fr, nx, pg, nw0, N2, N3, n, hgi)
  +h32 = lp.f.nd32(e, m, fr, nx, pg, nw0, N2, N3, n, hgi)
  +hL0 = lp.f.nm_L0(e, nw0, n, lp.f.ndn(e, m, fr, nx, pg, nw0, N2, N3, n, hgi))
  +hl2 = lp.f.nlx(e, N2, n, lp.f.nm_app_r(N3, N2, n, h32), hL0)
  +hl3 = lp.f.nlx(e, N3, n, lp.f.nm_app_l(N3, N2, n, h32), hL0)
  +Z : List<&2, U32> = Con{n, A2}
  +hZ = HpC.cnt.sub.cons_r(A2, n, A2, HpC.cnt.sub.refl(A2))
  +s2 = lp.f.kcv(e, P, 2n, f, s, n, cj, m, a12, a13, N2, Z, hl2, hni, hkd2,
    hz => lp.f.sub_tr(K2, A2, Z, lp.f.sub_appl(U32.and(TM, 1), K2, A3, hz), hZ))
  +s3 = lp.f.kcv(e, P, 3n, f, s, n, cj, m, a12, a13, N3, Z, hl3, hni, hkd3,
    hz => lp.f.sub_tr(K3, A3, Z, lp.f.sub_appl(U32.and(TM, 2), K3, [], hz), lp.f.sub_tr(A3, A2, Z, lp.f.sub_appr(U32.and(TM, 1), K2, A3), hZ)))
  %Equal.sym(List<&2, U32>, Hp.V.cells(1n+g, Mf, n), Z, ecn) : {HpC.cnt.sub(W, _) == True{} : Bool}
  K.bool.and_i(K.Mem(Z, n), HpC.cnt.sub(N32, Z), K.bool.or_l(U32.is_eq(n, n), K.Mem(A2, n), HpV.agree.u32.eq.refl(n)),
    lp.f.sub_cat(N3, N2, Z, s3, s2))

# lp.fin with the kids' facts as data
def lp.f.go2(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +f: Nat, +P: lp.Pc, +s: U32, +n: U32, +p: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool},
  +hkd2: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, f, s, n, cj, m, N2),
  +hkd3: lp.f.KD(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, f, s, n, cj, m, N3),
  +cjp: Nat, +rsv: Nat, +a5: U32, +a7: U32, +a8: U32, +a9: U32, +a11: U32,
  hpb: lp.PB(e, p, cj, cjp, nw0, m),
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, lp.N23(n, nw0, N2, N3)), rsv), P.cp.tcells(lp.t(e))) == True{} : Bool},
  k: lp.KT(funcs, e, 1n+f, P, n, p, cj, cjp, m, nw0, rsv)) ->
  lp.TW(funcs, e, lp.St(e, n, cj, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg)):
  +nwA = lp.N23(n, nw0, N2, N3)
  +sv = lp.Sv(e, m, fr, nx, pg)
  +x = lp.x(e)
  +m0 = lp.m0(e)
  +M1 = lp.f.M1(m, n)
  +Mf = lp.f.Mf(m, n, a12, a13)
  +hc = lp.gi_cell(e, m, fr, nx, pg, nwA, n, hgi, lp.f.mem_n(e, n, nw0, N2, N3))
  +hcn = K.bool.and_l(Lg.St.is_cell(sv, n), Bool.not(U32.is_zero(n)), hc)
  +hnz = K.bool.not_t(U32.is_zero(n), K.bool.and_r(Lg.St.is_cell(sv, n), Bool.not(U32.is_zero(n)), hc))
  +hpq = lp.gi_cell(e, m, fr, nx, pg, nwA, p, hgi, lp.f.mem_p(e, n, nw0, N2, N3, p, hpm))
  +hpc = K.bool.and_l(Lg.St.is_cell(sv, p), Bool.not(U32.is_zero(p)), hpq)
  +hp = K.bool.not_t(U32.is_zero(p), K.bool.and_r(Lg.St.is_cell(sv, p), Bool.not(U32.is_zero(p)), hpq))
  +hr = lp.gi_room(e, m, fr, nx, pg, nwA, hgi)
  +hfx = K.bool.and_r(Hp.Part(x, sv, lp.LA(e, nwA)), Hp.Fix(x, sv), hr)
  +htd0 : {U32.is_zero(U32.and(Hp.Fd(0n, m, n), 24576)) == True{} : Bool} = (%Equal.sym(U32, Hp.Fd(0n, m, n), lp.Hd(m0, s, 0), hhd) : {U32.is_zero(U32.and(_, 24576)) == True{} : Bool};
    lp.f.hd_td0(m0, s))
  +htg0 = lp.src_tg(e, P, f, s, cj, hsrc)
  +htgn : {U32.is_lt(Hp.Tg(M1, n), 25) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Tg(M1, n), Hp.Tg(m, n), lp.f.tg_m1(m, n)) : {U32.is_lt(_, 25) == True{} : Bool};
      (%Equal.sym(U32, Hp.Fd(0n, m, n), lp.Hd(m0, s, 0), hhd) : {U32.is_lt(U32.and(_, 63), 25) == True{} : Bool};
        (%Equal.sym(U32, U32.and(lp.Hd(m0, s, 0), 63), Hp.Tg(m0, s), lp.hd_tg(m0, s, 0, {==})) : {U32.is_lt(_, 25) == True{} : Bool};
          htg0)))
  +htc = P.cp.imgok_table_cell(x, sv, Hp.Tg(M1, n), hfx, htgn)
  +hgi2 = lp.f.gi(e, f, P, s, n, p, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hgd, hsrc, hmk, hin, hds, hhd, hf1, hpm, hkd2, hkd3)
  +hag = lp.f.ag(e, f, P, s, n, p, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hgd, hsrc, hmk, hin, hds, hhd, hf1, hpm, hkd2, hkd3)
  +hio = lp.gi_io(e, Mf, fr, nx, pg, nwA, hgi2)
  +eA = Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, N3, N2), Con{n, nw0}), nwA, lp.app_assoc(N3, N2, Con{n, nw0}))
  -G = lp.TW(funcs, e, lp.St(e, n, cj, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg))
  lp.u2({U32.sub(U32.from_nat(cj), lp.BL(Mf, p)) == U32.from_nat(cjp) : U32}, {U32.is_lt(Hp.Tg(Mf, p), 25) == True{} : Bool}, G,
    hpb(Mf, hag, hio), +hpb1 => +hptg =>
    lp.f.run(funcs, e, n, p, cj, cjp, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg, hcn, hnz, htd0, hf1, htc,
      h => lp.f.hk2(e, f, P, s, n, p, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hgd, hsrc, hmk, hin, hds, hhd, hf1, hpm, hkd2, hkd3, h), h => lp.f.hk3(e, f, P, s, n, p, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hgd, hsrc, hmk, hin, hds, hhd, hf1, hpm, hkd2, hkd3, h), h => lp.f.hd2(e, f, P, s, n, p, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hgd, hsrc, hmk, hin, hds, hhd, hf1, hpm, hkd2, hkd3, h), h => lp.f.hd3(e, f, P, s, n, p, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hgd, hsrc, hmk, hin, hds, hhd, hf1, hpm, hkd2, hkd3, h),
      hp, hpc, P.cp.imgok_table_cell(x, sv, Hp.Tg(Mf, p), hfx, hptg), hpb1,
      k(Mf, fr, nx, pg, List.append(&2, U32, N3, N2), a5, a7, n, a9, lp.f.V11(m, n, a12, a13), lp.f.D2(M1, n), lp.f.V13(m, n, a12, a13),
        (%eA : {lp.GI(e, Mf, fr, nx, pg, _) == True{} : Bool}; hgi2),
        lp.f.gd(e, f, P, s, n, p, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hgd, hsrc, hmk, hin, hds, hhd, hf1, hpm, hkd2, hkd3), hag, lp.f.out(e, f, P, s, n, p, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hgd, hsrc, hmk, hin, hds, hhd, hf1, hpm, hkd2, hkd3), lp.f.sf1(e, f, P, s, n, p, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hgd, hsrc, hmk, hin, hds, hhd, hf1, hpm, hkd2, hkd3), lp.f.aw(e, f, P, s, n, p, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hgd, hsrc, hmk, hin, hds, hhd, hf1, hpm, hkd2, hkd3), lp.f.cv(e, f, P, s, n, p, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hgd, hsrc, hmk, hin, hds, hhd, hf1, hpm, hkd2, hkd3),
        (%eA : {Nat.is_le(Nat.add(List.length(&2, U32, _), rsv), P.cp.tcells(lp.t(e))) == True{} : Bool}; hbud))))

# lp.fin, with its kids split
def lp.f.go(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +f: Nat, +P: lp.Pc, +s: U32, +n: U32, +p: U32, +cj: Nat,
  +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>, +N3: List<&2, U32>, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool},
  +cjp: Nat, +rsv: Nat, +a5: U32, +a7: U32, +a8: U32, +a9: U32, +a11: U32,
  hpb: lp.PB(e, p, cj, cjp, nw0, m),
  hkids: lp.Kids(e, P, f, s, n, cj, m, N2, N3),
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, lp.N23(n, nw0, N2, N3)), rsv), P.cp.tcells(lp.t(e))) == True{} : Bool},
  k: lp.KT(funcs, e, 1n+f, P, n, p, cj, cjp, m, nw0, rsv)) ->
  lp.TW(funcs, e, lp.St(e, n, cj, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg)):
  match hkids:
    case Tuple{k2, k3}:
      lp.f.go2(funcs, e, f, P, s, n, p, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hgd, hsrc, hmk, hin, hds, hhd, hf1, hpm,
        lp.f.kd(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, f, s, n, cj, m, N2, k2),
        lp.f.kd(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n), 3n, f, s, n, cj, m, N3, k3),
        cjp, rsv, a5, a7, a8, a9, a11, hpb, hbud, k)

def lp.fin(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +f: Nat) -> lp.FinT(funcs, e, f):
  P => s => n => p => cj => cjp => m => fr => nx => pg => nw0 => N2 => N3 => rsv => a5 => a7 => a8 => a9 => a11 => a12 => a13 =>
    hgi => hgd => hsrc => hmk => hin => hds => hhd => hf1 => hpm => hpb => hkids => hbud => k =>
    lp.f.go(funcs, e, f, P, s, n, p, cj, m, fr, nx, pg, nw0, N2, N3, a12, a13, hgi, hgd, hsrc, hmk, hin, hds, hhd, hf1, hpm,
      cjp, rsv, a5, a7, a8, a9, a11, hpb, hkids, hbud, k)


def lp.nfin(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +f: Nat, +P: lp.Pc, +s: U32, +n: U32, +p: U32, +cj: Nat, +cjp: Nat,
  +me: Cr.Cir.Cells, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +N2: List<&2, U32>,
  +N3: List<&2, U32>, +rsv: Nat,
  +a5: U32, +a7: U32, +a8: U32, +a9: U32, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, lp.N23(n, nw0, N2, N3)) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, 0) : U32},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool},
  hpb: lp.PB(e, p, cj, cjp, nw0, me),
  hkids: lp.Kids(e, P, f, s, n, cj, m, N2, N3),
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, lp.N23(n, nw0, N2, N3)), rsv), P.cp.tcells(lp.t(e))) == True{} : Bool},
  +hfe: {Hp.Agree(lp.LA(e, nw0), me, m) == True{} : Bool},
  +hfe1: P.cp.SameF1(lp.LN(e, nw0), me, m),
  k: lp.KT(funcs, e, 1n+f, P, n, p, cj, cjp, me, nw0, rsv)) ->
  lp.TW(funcs, e, lp.St(e, n, cj, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg)):
  lp.fin(funcs, e, f, P, s, n, p, cj, cjp, m, fr, nx, pg, nw0, N2, N3, rsv, a5, a7, a8, a9, a11, a12, a13,
    hgi, hgd, hsrc, hmk, hin, hds, hhd, hf1, hpm, lp.pb_tr(e, p, cj, cjp, nw0, me, m, hfe, hpb), hkids, hbud,
    lp.kt_tr(funcs, e, 1n+f, P, n, p, cj, cjp, me, m, nw0, rsv, hfe, hfe1, k))

# the node after its field 2: field 3, if any, then the finish
def lp.nf3(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +f: Nat, ih: lp.NT(funcs, e, f), +P: lp.Pc, +s: U32, +n: U32, +p: U32,
  +cj: Nat, +cjp: Nat, +me: Cr.Cir.Cells, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>,
  +N2: List<&2, U32>, +rsv: Nat,
  +a5: U32, +a7: U32, +a8: U32, +a9: U32, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, List.append(&2, U32, N2, Con{n, nw0})) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)) : U32},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +hf3: {Hp.Fd(3n, m, n) == Hp.Fd(3n, lp.m0(e), s) : U32},
  +hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool},
  hpb: lp.PB(e, p, cj, cjp, nw0, me),
  +hcj: {Nat.is_le(Nat.add(cj, Nat.add(1n+f, 1n+f)), N.D(30n, 1n)) == True{} : Bool},
  hk2: lp.Kid(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)), e, lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 2n), 2n, f, s, n, cj, m, N2),
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, List.append(&2, U32, N2, Con{n, nw0})),
    Nat.add(lp.tcz(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 2)), lp.kpP(P, U32.to_nat(Hp.Tg(lp.m0(e), s)), 3n)), rsv)),
    P.cp.tcells(lp.t(e))) == True{} : Bool},
  +hfe: {Hp.Agree(lp.LA(e, nw0), me, m) == True{} : Bool},
  +hfe1: P.cp.SameF1(lp.LN(e, nw0), me, m),
  k: lp.KT(funcs, e, 1n+f, P, n, p, cj, cjp, me, nw0, rsv)) ->
  lp.TW(funcs, e, lp.St(e, n, cj, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg)):
  +tg = Hp.Tg(lp.m0(e), s)
  +mk = Hs.Tbl.mask(tg)
  +z3 = U32.is_zero(U32.and(mk, 2))
  +P3 = lp.kpP(P, U32.to_nat(tg), 3n)
  +cj3 = lp.dk(lp.bk(U32.to_nat(tg), 3n), cj)
  +nw = List.append(&2, U32, N2, Con{n, nw0})
  -G = lp.TW(funcs, e, lp.St(e, n, cj, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg))
  -G3 = lp.PB(e, p, cj, cjp, nw0, me) -> lp.Kid(U32.is_zero(U32.and(mk, 1)), e, lp.kpP(P, U32.to_nat(tg), 2n), 2n, f, s, n, cj, m, N2) ->
    lp.KT(funcs, e, 1n+f, P, n, p, cj, cjp, me, nw0, rsv) -> lp.NT(funcs, e, f) -> G
  K.bool.case(z3, G3,
    hz => hpb => hk2 => k => ih => (
      +e3 = K.u32.is_zero_t(U32.and(mk, 2), hz)
      lp.nfin(funcs, e, f, P, s, n, p, cj, cjp, me, m, fr, nx, pg, nw0, N2, Nil{}, rsv, a5, a7, a8, a9, a11, a12, a13,
        hgi, hgd, hsrc, hmk, hin, hds,
        (%e3 : {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, _) : U32}; hhd),
        hf1, hpm, hpb,
        Tuple{hk2, (%Equal.sym(Bool, z3, True{}, hz) : lp.Kid(_, e, P3, 3n, f, s, n, cj, m, Nil{});
          Equal.cong(U32, lp.KP, v => lp.KP{v, Nil{}}, Hp.Fd(3n, m, n), Hp.Fd(3n, lp.m0(e), s), hf3))},
        (%hz : {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tcz(_, P3), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool}; hbud),
        hfe, hfe1, k)),
    hz => hpb => hk2 => k => ih => (
      +htg = lp.src_tg(e, P, f, s, cj, hsrc)
      +hl3 = lp.and2_lt4(mk)
      +htgn : {U32.is_lt(Hp.Tg(m, n), 25) == True{} : Bool} =
        (%Equal.sym(U32, Hp.Fd(0n, m, n), lp.Hd(lp.m0(e), s, U32.and(mk, 2)), hhd) : {U32.is_lt(U32.and(_, 63), 25) == True{} : Bool};
          (%Equal.sym(U32, U32.and(lp.Hd(lp.m0(e), s, U32.and(mk, 2)), 63), tg, lp.hd_tg(lp.m0(e), s, U32.and(mk, 2), hl3)) :
            {U32.is_lt(_, 25) == True{} : Bool}; htg))
      +hcjl = lp.cj_le(cj, 1n+f, hcj)
      lp.fld(funcs, e, f, ih, P3, Hp.Fd(3n, lp.m0(e), s), n, 3n, cj, cj3, m, fr, nx, pg, N2, lp.LA(e, nw0), nw, rsv,
        a5, a7, a8, a9, a11, a12, a13, hgi, hgd, lp.la_eq(e, N2, n, nw0), lp.ln_mem(e, N2, n, nw0),
        (%Equal.sym(U32, Hp.Fd(0n, m, n), lp.Hd(lp.m0(e), s, U32.and(mk, 2)), hhd) : {U32.is_ne(U32.and(_, Mc.F.build()), 0) == True{} : Bool};
          lp.hd_bld(lp.m0(e), s, U32.and(mk, 2), hl3)),
        (%Equal.sym(U32, Hp.Fd(0n, m, n), lp.Hd(lp.m0(e), s, U32.and(mk, 2)), hhd) : {U32.is_zero(U32.and(_, 24576)) == False{} : Bool};
          lp.hd_td(lp.m0(e), s, U32.and(mk, 2), hl3, hz)),
        (%Equal.sym(U32, Hp.Fd(0n, m, n), lp.Hd(lp.m0(e), s, U32.and(mk, 2)), hhd) : {lp.tf(_) == U32.from_nat(3n) : U32};
          lp.hd_tf3(lp.m0(e), s, mk)),
        {==}, hf3,
        lp.bu(e, m, n, s, U32.and(mk, 2), 3n, cj, hhd, hgd, lp.gi_io(e, m, fr, nx, pg, nw, hgi), htg, {==}, hcjl, lp.and2_lt4(mk)),
        htgn,
        lp.p.hmb(lp.m0(e), m, n, s, U32.and(mk, 2), lp.and2_lt4(mk), hhd, 2, hz),
        lp.hbl3(e, m, n, s, cj, hhd, hz, htg, hcjl),
        lp.kidsrc(e, P, f, s, cj, 3n, hsrc, {==}, hz),
        lp.kidin(e, P, f, s, cj, 3n, hsrc, {==}, hz, hin),
        lp.kidds(e, P, f, s, cj, 3n, hsrc, {==}, hz, hds),
        lp.kidcj(cj, f, U32.to_nat(tg), 3n, hcj),
        (%hz : {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tcz(_, P3), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool}; hbud),
        m3 => fr3 => nx3 => pg3 => N3 => o => b5 => b7 => b8 => b9 => b11 => b12 => b13 => hgi3 => hgd3 => hA => hB => hf1s =>
          h0 => hk3 => hko => hout => hw => hcv => hbud3 =>
          lp.nfin(funcs, e, f, P, s, n, p, cj, cjp, me, m3, fr3, nx3, pg3, nw0, N2, N3, rsv, b5, b7, b8, b9, b11, b12, b13,
            hgi3, hgd3, hsrc, hmk, hin, hds,
            Equal.trans(U32, Hp.Fd(0n, m3, n), U32.sub(Hp.Fd(0n, m, n), lp.tb(3n)), lp.Hd(lp.m0(e), s, 0), h0,
              (%Equal.sym(U32, Hp.Fd(0n, m, n), lp.Hd(lp.m0(e), s, U32.and(mk, 2)), hhd) :
                {U32.sub(_, lp.tb(3n)) == lp.Hd(lp.m0(e), s, 0) : U32}; lp.hd_sub3(lp.m0(e), s, mk, hz))),
            Equal.trans(U32, Hp.Fd(1n, m3, n), Hp.Fd(1n, m, n), p,
              P.cp.same_f1_at(lp.LN(e, nw), m, m3, hf1s, n, lp.ln_mem(e, N2, n, nw0)), hf1),
            hpm, hpb,
            Tuple{lp.kid_fr(U32.is_zero(U32.and(mk, 1)), e, lp.kpP(P, U32.to_nat(tg), 2n), 2n, f, s, n, cj, m, m3, N2, nw0, hk2,
                hko, hA, hB, hgd, hgd3),
              (%Equal.sym(Bool, z3, False{}, hz) : lp.Kid(_, e, P3, 3n, f, s, n, cj, m3, N3);
                lp.mk_kid(e, P3, 3n, f, s, n, cj, m3, N3, o, hk3, lp.kidsrc(e, P, f, s, cj, 3n, hsrc, {==}, hz), hout, hw, hcv))},
            hbud3,
            Hp.agree.trans(lp.LA(e, nw0), me, m, m3, hfe, hB),
            P.cp.same_f1_trans(lp.LN(e, nw0), me, m, m3, hfe1,
              K.bool.and_r(U32.is_eq(Hp.Fd(1n, m3, n), Hp.Fd(1n, m, n)), P.cp.same_f1(lp.LN(e, nw0), m, m3),
                lp.sf1_ln(e, N2, n, nw0, m, m3, hf1s))),
            k))), hpb, hk2, k, ih)

def lp.and1z(+mk: U32, +hz: {U32.is_zero(U32.and(mk, 1)) == True{} : Bool}, +hl: {lp.Pm(mk) == True{} : Bool}) ->
  {mk == U32.and(mk, 2) : U32}:
  +hp2 = K.bool.and_r(U32.is_lt(mk, 4), Bool.or(Bool.not(U32.is_zero(U32.and(mk, 1))), U32.is_eq(mk, U32.and(mk, 2))), hl)
  +he : {U32.is_eq(mk, U32.and(mk, 2)) == True{} : Bool} =
    (%hz : {Bool.or(Bool.not(_), U32.is_eq(mk, U32.and(mk, 2))) == True{} : Bool}; hp2)
  P.cp.u32_is_eq_ok(mk, U32.and(mk, 2), he)

# a node whose field 2 is to copy
def lp.nf2(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +f: Nat, ih: lp.NT(funcs, e, f), ih3: lp.NT(funcs, e, f), +P: lp.Pc, +s: U32, +n: U32, +p: U32,
  +cj: Nat, +cjp: Nat, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +rsv: Nat,
  +a5: U32, +a7: U32, +a8: U32, +a9: U32, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, Con{n, nw0}) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) : U32},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +hf2: {Hp.Fd(2n, m, n) == Hp.Fd(2n, lp.m0(e), s) : U32},
  +hf3: {Hp.Fd(3n, m, n) == Hp.Fd(3n, lp.m0(e), s) : U32},
  +hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool},
  hpb: lp.PB(e, p, cj, cjp, nw0, m),
  +hcj: {Nat.is_le(Nat.add(cj, Nat.add(1n+f, 1n+f)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw0), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  +hz2: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s)), 1)) == False{} : Bool},
  k: lp.KT(funcs, e, 1n+f, P, n, p, cj, cjp, m, nw0, rsv)) ->
  lp.TW(funcs, e, lp.St(e, n, cj, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg)):
  +tg = Hp.Tg(lp.m0(e), s)
  +mk = Hs.Tbl.mask(tg)
  +z2 = U32.is_zero(U32.and(mk, 1))
  +z3 = U32.is_zero(U32.and(mk, 2))
  +P2 = lp.kpP(P, U32.to_nat(tg), 2n)
  +P3 = lp.kpP(P, U32.to_nat(tg), 3n)
  +cj2 = lp.dk(lp.bk(U32.to_nat(tg), 2n), cj)
  +hl = lp.mask_lt4(tg)
  +htg = lp.src_tg(e, P, f, s, cj, hsrc)
  +hcjl = lp.cj_le(cj, 1n+f, hcj)
  +htc : {Nat.is_le(1n+Nat.add(lp.tc(P2), lp.tcz(z3, P3)), lp.tc(P)) == True{} : Bool} = (%hz2 : {Nat.is_le(1n+Nat.add(lp.tcz(_, P2), lp.tcz(z3, P3)), lp.tc(P)) == True{} : Bool}; lp.kidtc(e, P, f, s, cj, hsrc, hmk))
  lp.fld(funcs, e, f, ih, P2, Hp.Fd(2n, lp.m0(e), s), n, 2n, cj, cj2, m, fr, nx, pg, Nil{}, lp.LA(e, nw0), Con{n, nw0},
    Nat.add(lp.tcz(z3, P3), rsv), a5, a7, a8, a9, a11, a12, a13, hgi, hgd, {==}, lp.mem_hd(n, lp.LN(e, nw0)),
    (%Equal.sym(U32, Hp.Fd(0n, m, n), lp.Hd(lp.m0(e), s, mk), hhd) : {U32.is_ne(U32.and(_, Mc.F.build()), 0) == True{} : Bool};
      lp.hd_bld(lp.m0(e), s, mk, hl)),
    (%Equal.sym(U32, Hp.Fd(0n, m, n), lp.Hd(lp.m0(e), s, mk), hhd) : {U32.is_zero(U32.and(_, 24576)) == False{} : Bool};
      lp.hd_td(lp.m0(e), s, mk, hl, hmk)),
    (%Equal.sym(U32, Hp.Fd(0n, m, n), lp.Hd(lp.m0(e), s, mk), hhd) : {lp.tf(_) == U32.from_nat(2n) : U32};
      lp.hd_tf2(lp.m0(e), s, mk, hl, hz2)),
    {==}, hf2,
    lp.bu(e, m, n, s, mk, 2n, cj, hhd, hgd, lp.gi_io(e, m, fr, nx, pg, Con{n, nw0}, hgi), htg, {==}, hcjl, lp.mask_lt4(tg)),
    (%Equal.sym(U32, Hp.Fd(0n, m, n), lp.Hd(lp.m0(e), s, mk), hhd) : {U32.is_lt(U32.and(_, 63), 25) == True{} : Bool};
      (%Equal.sym(U32, U32.and(lp.Hd(lp.m0(e), s, mk), 63), tg, lp.hd_tg(lp.m0(e), s, mk, hl)) :
        {U32.is_lt(_, 25) == True{} : Bool}; htg)),
    lp.p.hmb(lp.m0(e), m, n, s, mk, lp.mask_lt4(tg), hhd, 1, hz2),
    lp.hbl2(e, m, n, s, cj, hhd, hz2, htg, hcjl),
    lp.kidsrc(e, P, f, s, cj, 2n, hsrc, {==}, hz2),
    lp.kidin(e, P, f, s, cj, 2n, hsrc, {==}, hz2, hin),
    lp.kidds(e, P, f, s, cj, 2n, hsrc, {==}, hz2, hds),
    lp.kidcj(cj, f, U32.to_nat(tg), 2n, hcj),
    lp.bud(List.length(&2, U32, nw0), lp.tc(P), rsv, P.cp.tcells(lp.t(e)), lp.tc(P2), lp.tcz(z3, P3), hbud, htc),
    m2 => fr2 => nx2 => pg2 => N2 => o => b5 => b7 => b8 => b9 => b11 => b12 => b13 => hgi2 => hgd2 => hA => hB => hf1s =>
      h0 => hk2 => hko => hout => hw => hcv => hbud2 =>
      lp.nf3(funcs, e, f, ih3, P, s, n, p, cj, cjp, m, m2, fr2, nx2, pg2, nw0, N2, rsv, b5, b7, b8, b9, b11, b12, b13,
        hgi2, hgd2, hsrc, hmk, hin, hds,
        Equal.trans(U32, Hp.Fd(0n, m2, n), U32.sub(Hp.Fd(0n, m, n), lp.tb(2n)), lp.Hd(lp.m0(e), s, U32.and(mk, 2)), h0,
          (%Equal.sym(U32, Hp.Fd(0n, m, n), lp.Hd(lp.m0(e), s, mk), hhd) :
            {U32.sub(_, lp.tb(2n)) == lp.Hd(lp.m0(e), s, U32.and(mk, 2)) : U32}; lp.hd_sub2(lp.m0(e), s, mk, hl, hz2))),
        Equal.trans(U32, Hp.Fd(1n, m2, n), Hp.Fd(1n, m, n), p,
          P.cp.same_f1_at(lp.LN(e, Con{n, nw0}), m, m2, hf1s, n, lp.mem_hd(n, lp.LN(e, nw0))), hf1),
        Equal.trans(U32, Hp.Fd(3n, m2, n), Hp.Fd(3n, m, n), Hp.Fd(3n, lp.m0(e), s), hko, hf3),
        hpm, hpb, hcj,
        (%Equal.sym(Bool, z2, False{}, hz2) : lp.Kid(_, e, P2, 2n, f, s, n, cj, m2, N2);
          lp.mk_kid(e, P2, 2n, f, s, n, cj, m2, N2, o, hk2, lp.kidsrc(e, P, f, s, cj, 2n, hsrc, {==}, hz2), hout, hw, hcv)),
        hbud2, hB,
        K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, n), Hp.Fd(1n, m, n)), P.cp.same_f1(lp.LN(e, nw0), m, m2), hf1s),
        k))

def lp.node1(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, +f: Nat, ih: lp.NT(funcs, e, f), ih3: lp.NT(funcs, e, f), +P: lp.Pc, +s: U32, +n: U32, +p: U32,
  +cj: Nat, +cjp: Nat, +m: Cr.Cir.Cells, +fr: U32, +nx: U32, +pg: U32, +nw0: List<&2, U32>, +rsv: Nat,
  +a5: U32, +a7: U32, +a8: U32, +a9: U32, +a11: U32, +a12: U32, +a13: U32,
  +hgi: {lp.GI(e, m, fr, nx, pg, Con{n, nw0}) == True{} : Bool},
  +hgd: lp.GD(e, m),
  +hsrc: lp.Src(e, P, 1n+f, s, cj),
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(1n+f, lp.m0(e), s), lp.x(e), lp.st0(e), lp.L0(e)) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, lp.es(e)), lp.d0(e)) || Hp.Fl(lp.m0(e), s, Mc.F.static()) == True{} : Bool},
  +hhd: {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, Hs.Tbl.mask(Hp.Tg(lp.m0(e), s))) : U32},
  +hf1: {Hp.Fd(1n, m, n) == p : U32},
  +hf2: {Hp.Fd(2n, m, n) == Hp.Fd(2n, lp.m0(e), s) : U32},
  +hf3: {Hp.Fd(3n, m, n) == Hp.Fd(3n, lp.m0(e), s) : U32},
  +hpm: {K.Mem(lp.LA(e, nw0), p) == True{} : Bool},
  hpb: lp.PB(e, p, cj, cjp, nw0, m),
  +hcj: {Nat.is_le(Nat.add(cj, Nat.add(1n+f, 1n+f)), N.D(30n, 1n)) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw0), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  k: lp.KT(funcs, e, 1n+f, P, n, p, cj, cjp, m, nw0, rsv)) ->
  lp.TW(funcs, e, lp.St(e, n, cj, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg)):
  +tg = Hp.Tg(lp.m0(e), s)
  +mk = Hs.Tbl.mask(tg)
  +z2 = U32.is_zero(U32.and(mk, 1))
  +z3 = U32.is_zero(U32.and(mk, 2))
  +P2 = lp.kpP(P, U32.to_nat(tg), 2n)
  +P3 = lp.kpP(P, U32.to_nat(tg), 3n)
  -G = lp.TW(funcs, e, lp.St(e, n, cj, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg))
  -G2 = lp.PB(e, p, cj, cjp, nw0, m) -> lp.KT(funcs, e, 1n+f, P, n, p, cj, cjp, m, nw0, rsv) -> lp.NT(funcs, e, f) -> lp.NT(funcs, e, f) -> G
  K.bool.case(z2, G2,
    hz2 => hpb => k => ih => ih3 => lp.nf3(funcs, e, f, ih, P, s, n, p, cj, cjp, m, m, fr, nx, pg, nw0, Nil{}, rsv, a5, a7, a8, a9, a11, a12, a13,
      hgi, hgd, hsrc, hmk, hin, hds,
      (%lp.and1z(mk, hz2, lp.mask_pm(tg)) : {Hp.Fd(0n, m, n) == lp.Hd(lp.m0(e), s, _) : U32}; hhd),
      hf1, hf3, hpm, hpb, hcj,
      (%Equal.sym(Bool, z2, True{}, hz2) : lp.Kid(_, e, P2, 2n, f, s, n, cj, m, Nil{});
        Equal.cong(U32, lp.KP, v => lp.KP{v, Nil{}}, Hp.Fd(2n, m, n), Hp.Fd(2n, lp.m0(e), s), hf2)),
      (%hz2 : {Nat.is_le(Nat.add(1n+List.length(&2, U32, nw0), Nat.add(lp.tcz(_, P2), Nat.add(lp.tcz(z3, P3), rsv))),
          P.cp.tcells(lp.t(e))) == True{} : Bool};
        lp.bud(List.length(&2, U32, nw0), lp.tc(P), rsv, P.cp.tcells(lp.t(e)), lp.tcz(z2, P2), lp.tcz(z3, P3), hbud,
          lp.kidtc(e, P, f, s, cj, hsrc, hmk))),
      Hp.agree.refl(lp.LA(e, nw0), m), P.cp.same_f1_refl(lp.LN(e, nw0), m), k),
    hz2 => hpb => k => ih => ih3 => lp.nf2(funcs, e, f, ih, ih3, P, s, n, p, cj, cjp, m, fr, nx, pg, nw0, rsv, a5, a7, a8, a9, a11, a12, a13,
      hgi, hgd, hsrc, hmk, hin, hds, hhd, hf1, hf2, hf3, hpm, hpb, hcj, hbud, hz2, k), hpb, k, ih, ih3)

def lp.node(+funcs: List<&2, Cr.Cir.Func>, +e: lp.E, g: Nat) -> lp.NT(funcs, e, g):
  match g:
    case 0n:
      P => s => n => p => cj => cjp => m => fr => nx => pg => nw0 => rsv => a5 => a7 => a8 => a9 => a11 => a12 => a13 =>
        hgi => hgd => hsrc => hmk => hin => hds => hhd => hf1 => hf2 => hf3 => hpm => hpb => hcj => hbud => k =>
        lp.src0(lp.TW(funcs, e, lp.St(e, n, cj, a5, a7, a8, a9, a11, a12, a13, m, fr, nx, pg)), e, P, s, cj, hsrc)
    case 1n++f:
      P => s => n => p => cj => cjp => m => fr => nx => pg => nw0 => rsv => a5 => a7 => a8 => a9 => a11 => a12 => a13 =>
        hgi => hgd => hsrc => hmk => hin => hds => hhd => hf1 => hf2 => hf3 => hpm => hpb => hcj => hbud => k =>
        lp.node1(funcs, e, f, lp.node(funcs, e, f), lp.node(funcs, e, f), P, s, n, p, cj, cjp, m, fr, nx, pg, nw0, rsv, a5, a7, a8, a9, a11, a12, a13,
          hgi, hgd, hsrc, hmk, hin, hds, hhd, hf1, hf2, hf3, hpm, hpb, hcj, hbud, k)

def lp.body() -> Cr.Cir.Stmt:
  Mc.M.do([lp.Init(), Mc.M.set(4n, Mc.M.g(10n)), Mc.M.set(6n, Mc.M.c(0)), lp.W(),
    Mc.M.set(3n, Mc.M.f(2n, Mc.M.g(10n))), Mc.M.release(10n)])

# the build loop of FN.copy_slow, from its start to its end
def lp.top(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>, +c: U32, +d0: Nat,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool},
  +hheld: {Hp.V.Held(x, st, L, c, d0, t) == True{} : Bool},
  +hcell: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hds: {Nat.is_le(List.length(&2, A.Ag, es), d0) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hfv: {U32.is_eq(Hp.Fv(Lg.St.cells(st), c), 0) == False{} : Bool},
  +hf: {U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.T.var()) == False{} : Bool},
  +hbytes: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), R.Copy.budget(x, L, t, es)) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, lp.body(),
    P.cp.with_regs(st, [c, ce, U32.from_nat(List.length(&2, A.Ag, es)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    R.Copy.budget(x, L, t, es), st2 => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No):
  ?TODO
