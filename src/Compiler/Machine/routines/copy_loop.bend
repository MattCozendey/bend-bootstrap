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
    Hp.H(lp.x(e), lp.st0(e), lp.L0(e), lp.rs(e), lp.fs(e), lp.chf(e))) == True{} : Bool}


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
  @+hcj: {Nat.is_le(Nat.add(cj, Nat.add(g, g)), 1073741824n) == True{} : Bool} ->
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
  @+hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), 1073741824n) == True{} : Bool} ->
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
  +hcj: {Nat.is_le(Nat.add(cj, Nat.add(1n+f, 1n+f)), 1073741824n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(lp.dk(lp.bk(tag, k), cj), Nat.add(f, f)), 1073741824n) == True{} : Bool}:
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
  +L4 = N.le_rw_l(Nat.add(cj, Nat.add(1n+f, 1n+f)), 2n+Nat.add(cj, ff), 1073741824n, e1, N.toLe(Nat.add(cj, Nat.add(1n+f, 1n+f)), 1073741824n, hcj))
  HpV.view.nat.le_from_T(Nat.add(lp.dk(b, cj), ff), 1073741824n,
    N.le_trans(Nat.add(lp.dk(b, cj), ff), 2n+Nat.add(cj, ff), 1073741824n, L3, L4))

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
  +hcj: {Nat.is_le(cj, 1073741824n) == True{} : Bool},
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
  K.bool.and_l(A1, B1, K.bool.and_l(Bool.and(A1, B1), Hp.H(lp.x(e), lp.st0(e), lp.L0(e), lp.rs(e), lp.fs(e), lp.chf(e)), h))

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
  +hcj: {Nat.is_le(cj, 1073741824n) == True{} : Bool}) ->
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
  +hcj: {Nat.is_le(cj, 1073741824n) == True{} : Bool}) ->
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

def lp.cj_le(+cj: Nat, +g: Nat, +hcj: {Nat.is_le(Nat.add(cj, Nat.add(g, g)), 1073741824n) == True{} : Bool}) ->
  {Nat.is_le(cj, 1073741824n) == True{} : Bool}:
  HpV.view.nat.le_from_T(cj, 1073741824n,
    N.le_trans(cj, Nat.add(cj, Nat.add(g, g)), 1073741824n, N.le_add_r(cj, Nat.add(g, g)),
      N.toLe(Nat.add(cj, Nat.add(g, g)), 1073741824n, hcj)))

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
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), 1073741824n) == True{} : Bool},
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
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), 1073741824n) == True{} : Bool},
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
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), 1073741824n) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  kf: lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv),
  +hcs: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool},
  +hs: {Hp.Fl(lp.m1(m, n, k), s, Mc.F.static()) == True{} : Bool},
  +hO: lp.Out(e, P, Nat.add(g, lp.N0(e)), s, cjk, lp.m1(m, n, k)),
  +hW: {lp.AllW(Hp.V.cells(Nat.add(g, lp.N0(e)), lp.m1(m, n, k), s), e, Nil{}) == True{} : Bool}) ->
  lp.TW(funcs, e, lp.Sp(e, n, cj, s, k, cjk, a11, a12, a13, m, fr, nx, pg)):
  ?TODO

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
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), 1073741824n) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  kf: lp.KF(funcs, e, g, P, n, k, cj, cjk, m, A, B, nw, rsv),
  +hcs: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool},
  +hns: {Hp.Fl(lp.m1(m, n, k), s, Mc.F.static()) == False{} : Bool},
  +hO: lp.Out(e, P, Nat.add(g, lp.N0(e)), s, cjk, lp.m1(m, n, k)),
  +hW: {lp.AllW(Hp.V.cells(Nat.add(g, lp.N0(e)), lp.m1(m, n, k), s), e, Nil{}) == True{} : Bool}) ->
  lp.TW(funcs, e, lp.St(e, n, cj, s, U32.from_nat(k), n, U32.from_nat(cjk), a11, a12, a13, Cr.Cir.Cells.set(lp.m1(m, n, k), s, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(lp.m1(m, n, k), s), U32.add(Hp.Fd(1n, lp.m1(m, n, k), s), 1))), fr, nx, pg)):
  ?TODO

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
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), 1073741824n) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  +hcs: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool},
  +h1: {U32.is_lt(Hp.Fv(lp.m1(m, n, k), s), Mc.F.fv_max()) && U32.is_le(Hp.Fv(lp.m1(m, n, k), s), U32.from_nat(cjk)) == True{} : Bool}) ->
  lp.Out(e, P, Nat.add(g, lp.N0(e)), s, cjk, lp.m1(m, n, k)) & {lp.AllW(Hp.V.cells(Nat.add(g, lp.N0(e)), lp.m1(m, n, k), s), e, Nil{}) == True{} : Bool}:
  ?TODO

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
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), 1073741824n) == True{} : Bool},
  +hbud: {Nat.is_le(Nat.add(List.length(&2, U32, nw), Nat.add(lp.tc(P), rsv)), P.cp.tcells(lp.t(e))) == True{} : Bool},
  +hcs: {Lg.St.is_cell(lp.Sv(e, m, fr, nx, pg), s) == True{} : Bool},
  +h1: {U32.is_lt(Hp.Fv(lp.m1(m, n, k), s), Mc.F.fv_max()) && U32.is_le(Hp.Fv(lp.m1(m, n, k), s), U32.from_nat(cjk)) == False{} : Bool},
  +h2: {U32.is_eq(Hp.Tg(lp.m1(m, n, k), s), Mc.T.var()) == True{} : Bool},
  +h3: {U32.is_lt(Hp.Fd(2n, lp.m1(m, n, k), s), U32.from_nat(cjk)) == True{} : Bool}) ->
  lp.Out(e, P, Nat.add(g, lp.N0(e)), s, cjk, lp.m1(m, n, k)) & {lp.AllW(Hp.V.cells(Nat.add(g, lp.N0(e)), lp.m1(m, n, k), s), e, Nil{}) == True{} : Bool}:
  ?TODO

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
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), 1073741824n) == True{} : Bool},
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
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), 1073741824n) == True{} : Bool},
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
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), 1073741824n) == True{} : Bool},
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
      Hp.H(x, lp.st0(e), lp.L0(e), lp.rs(e), lp.fs(e), lp.chf(e)), hgd))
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
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), 1073741824n) == True{} : Bool},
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
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), 1073741824n) == True{} : Bool},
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
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), 1073741824n) == True{} : Bool},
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
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), 1073741824n) == True{} : Bool},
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
  ?TODO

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
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), 1073741824n) == True{} : Bool},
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
  +hcj: {Nat.is_le(Nat.add(cjk, Nat.add(g, g)), 1073741824n) == True{} : Bool},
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
  ?TODO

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
  ?TODO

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
  ?TODO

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
  ?TODO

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
  ?TODO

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
  ?TODO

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
  ?TODO

# n holds the copy of P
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
  ?TODO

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
  ?TODO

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
  ?TODO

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
  ?TODO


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
  +hcj: {Nat.is_le(Nat.add(cj, Nat.add(1n+f, 1n+f)), 1073741824n) == True{} : Bool},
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
  +hcj: {Nat.is_le(Nat.add(cj, Nat.add(1n+f, 1n+f)), 1073741824n) == True{} : Bool},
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
  +hcj: {Nat.is_le(Nat.add(cj, Nat.add(1n+f, 1n+f)), 1073741824n) == True{} : Bool},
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
