# compiler: the tree theorem — Cg.tree's output follows ST.TreePost
# =================================================================
#
# stm.go proves stm.TaskOk for every node of Cg.tree's recursion, by induction on
# fuel. Each Cg.tree branch is one case def (stm.case.*); the IH for the children
# comes in a Data box (STM.IH). stm.top turns the root into ST.BodyOk.
#
# The semantic invariant of a node (stm.SOk): the node's term t, under the
# environment's terms, walked on the scrutinees' args then the params not yet
# consumed, walks as the def body on all the params.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/logic/impl.bend as LgP
import ../Machine/canon/spec.bend as C
import ../Machine/canon/impl.bend as CP
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/image/impl.bend as IP
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./spec.bend as CgS
import ./proof.bend as Prf
import ./sem_spec.bend as SS
import ./sem_tree.bend as ST
import ./sem_expr.bend as SE
import ./sem_expr_main.bend as SX
import ./sem_expr_main2.bend as SX2
import ./sem_prims.bend as SP
import ./sem_tree_bail.bend as STB
import ./sem_tree_makeapp.bend as SMA
import ./sem_img_root.bend as SIR
import ./sem_tree_g5s.bend as SG
import ./sem_unit_root.bend as UR
import ./sem_bit_root.bend as SBR
import ./sem_vm.bend as VM

# =============================================================================
# 1. Scrutinee items, names, the node precondition
# =============================================================================

# a scrutinee with the quantity and term of the arg it stands for
type STM.Sc is Data:
  STM.Sc{s: Cg.Cg.Scrut, q: Bk.Quan, v: Bk.Term}

def stm.scs(ss: List<&2, STM.Sc>) -> List<&2, Cg.Cg.Scrut>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{STM.Sc{s, _, _}, rest}:
      Con{s, stm.scs(rest)}

def stm.args(ss: List<&2, STM.Sc>) -> List<&2, El.Arg>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{STM.Sc{_, q, v}, rest}:
      Con{El.Arg{q, v}, stm.args(rest)}

# a cell scrutinee may stand for a dead param (then its term need not be a value);
# every other scrutinee is live and its term is a value
def stm.ScOk(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  s: Cg.Cg.Scrut, +q: Bk.Quan, +v: Bk.Term) -> Bool:
  match s:
    case Cg.Cg.Scrut.cell{+r}:
      +c = Lg.St.reg(st, r)
      SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, c) &&
        SS.V.held.at(x, meta, st, c, 0n, v) &&
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
    case Cg.Cg.Scrut.nat_rem{+r, +sub}:
      +c = Lg.St.reg(st, r)
      SS.ScrutValOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.nat_rem{r, sub}, v) && El.Quan.live(q) &&
        SS.V.held.at(x, meta, st, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), c)))) &&
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
    case other:
      SS.ScrutValOk(x, meta, k, nr, st, L, other, v) && El.Quan.live(q)

def stm.ScsOk(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  ss: List<&2, STM.Sc>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{STM.Sc{s, +q, +v}, rest}:
      stm.ScOk(x, meta, k, nr, st, L, s, q, v) && stm.ScsOk(x, meta, k, nr, st, L, rest)

# c is in the cells of a root (the Bool form of se.RtIn)
def stm.RtInB(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32) -> Bool:
  match rs:
    case Nil{}:
      False{}
    case Con{Hp.Rt{+c0, _, _}, rest}:
      SE.se.Sub(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c0)) || stm.RtInB(rest, st, c)

def stm.rtin_of_b.c(a: Bool, +c0: U32, +d0: Nat, +t0: Bk.Term, +rest: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32,
  +ea: {SE.se.Sub(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c),
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c0)) == a : Bool},
  +h: {a || stm.RtInB(rest, st, c) == True{} : Bool},
  rec: {stm.RtInB(rest, st, c) == True{} : Bool} -> SE.se.RtIn(rest, st, c)) -> SE.se.RtIn(Con{Hp.Rt{c0, d0, t0}, rest}, st, c):
  match a:
    case True{}:
      Inl{ea}
    case False{}:
      Inr{rec(h)}

def stm.rtin_of_b(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32,
  +h: {stm.RtInB(rs, st, c) == True{} : Bool}) -> SE.se.RtIn(rs, st, c):
  match rs:
    case Nil{}:
      K.bool.ff(SE.se.RtIn(Nil{}, st, c), h)
    case Con{Hp.Rt{+c0, +d0, +t0}, +rest}:
      stm.rtin_of_b.c(SE.se.Sub(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c0)), c0, d0, t0, rest, st, c, {==}, h,
        hb => stm.rtin_of_b(rest, st, c, hb))

# the registers that a bind node puts in the env (cell and nat_rem heads) hold rooted cells
# V7f: a cell outside the roots is the unit image cell LU, or lies under a bit image cell (sbr.Rts)
def stm.StB(+st: Cr.Cir.State, +c: U32) -> Bool:
  U32.is_eq(c, Mc.I.lab(Mc.N.unit())) || stm.RtInB(SBR.sbr.Rts(), st, c)

def stm.ScRt1(s: Cg.Cg.Scrut, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>) -> Bool:
  match s:
    case Cg.Cg.Scrut.cell{+r}:
      stm.RtInB(rs, st, Lg.St.reg(st, r)) || stm.StB(st, Lg.St.reg(st, r))
    case Cg.Cg.Scrut.nat_rem{+r, _}:
      stm.RtInB(rs, st, Lg.St.reg(st, r))
    case Cg.Cg.Scrut.con_pair{+rh, +rt}:
      stm.RtInB(rs, st, Lg.St.reg(st, rh)) && stm.RtInB(rs, st, Lg.St.reg(st, rt))
    case Cg.Cg.Scrut.con_tail{+rt}:
      stm.RtInB(rs, st, Lg.St.reg(st, rt))
    case Cg.Cg.Scrut.word_tail{+r, _}:
      stm.RtInB(rs, st, Lg.St.reg(st, r))
    case Cg.Cg.Scrut.word_val{+r, _}:
      stm.RtInB(rs, st, Lg.St.reg(st, r))
    case _:
      True{}

def stm.ScRt(ss: List<&2, STM.Sc>, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{STM.Sc{s, _, _}, rest}:
      stm.ScRt1(s, st, rs) && stm.ScRt(rest, st, rs)

# RtIn back to its Bool form
def stm.rtinb_of(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, h: SE.se.RtIn(rs, st, c)) ->
  {stm.RtInB(rs, st, c) == True{} : Bool}:
  match rs:
    case Nil{}:
      Empty.absurd({stm.RtInB(Nil{}, st, c) == True{} : Bool}, h)
    case Con{Hp.Rt{+c0, +d0, +t0}, +rest}:
      match h:
        case Inl{e}:
          K.bool.or_l(SE.se.Sub(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c),
            Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c0)), stm.RtInB(rest, st, c), e)
        case Inr{h2}:
          K.bool.or_r(SE.se.Sub(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c),
            Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c0)), stm.RtInB(rest, st, c), stm.rtinb_of(rest, st, c, h2))

# V7e: a cell scrutinee may be the unit image cell LU (an env var bound to unit); then its term is unit
def stm.vis_det(r: Maybe<&2, Bk.Term>, +t1: Bk.Term, +t2: Bk.Term,
  +h1: {Hp.V.is(r, t1) == True{} : Bool}, +h2: {Hp.V.is(r, t2) == True{} : Bool}) -> {t1 == t2 : Bk.Term}:
  match r:
    case None{}:
      K.bool.ff({t1 == t2 : Bk.Term}, h1)
    case Some{+u}:
      Equal.trans(Bk.Term, t1, u, t2, Equal.sym(Bk.Term, u, t1, C.term.is_eq_ok(u, t1, h1)), C.term.is_eq_ok(u, t2, h2))

def stm.held_det(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +c: U32, +d: Nat, +t1: Bk.Term, +t2: Bk.Term,
  +h1: {SS.V.held.at(x, meta, st, c, d, t1) == True{} : Bool},
  +h2: {SS.V.held.at(x, meta, st, c, d, t2) == True{} : Bool}) -> {t1 == t2 : Bk.Term}:
  +rc = Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d)
  stm.vis_det(SS.V.at(x, meta, st, c, d), t1, t2,
    K.bool.and_l(Hp.V.is(SS.V.at(x, meta, st, c, d), t1), rc, h1), K.bool.and_l(Hp.V.is(SS.V.at(x, meta, st, c, d), t2), rc, h2))

def stm.lu_term(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +c: U32, +v: Bk.Term,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool},
  +hc: {U32.is_eq(c, Mc.I.lab(Mc.N.unit())) == True{} : Bool},
  +hv: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool}) -> {v == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}:
  +LU = Mc.I.lab(Mc.N.unit())
  +LTm : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
  +UI = Hp.V.img(x, Lg.St.cells(st), LU)
  +UH = SS.V.held.at(x, meta, st, LU, 0n, LTm)
  +UA = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), LU), x, st, L)
  +hu = K.bool.and_r(UI, UH, K.bool.and_l(UI && UH, UA, UR.ur.unit(x, meta, nregs, st, L, rs, sp, fs, hh)))
  +e = SG.tg5.u32_eq_ok(c, LU, hc)
  +hv2 : {SS.V.held.at(x, meta, st, LU, 0n, v) == True{} : Bool} = (%e : {SS.V.held.at(x, meta, st, _, 0n, v) == True{} : Bool}; hv)
  stm.held_det(x, meta, st, LU, 0n, v, LTm, hv2, hu)

# the Bool of ScRt1(cell r) back to the env item's RtOr (for a node that binds the cell)
def stm.rtor_of.f(u: Bool, +rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, +v: Bk.Term,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +L: List<&2, U32>, +rsH: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rsH, sp, fs, []) == True{} : Bool},
  +hv: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +eu: {u == U32.is_eq(c, Mc.I.lab(Mc.N.unit())) : Bool},
  +h: {u || stm.RtInB(SBR.sbr.Rts(), st, c) == True{} : Bool}) -> SE.se.RtOr(rs, st, c, v):
  match u:
    case True{}:
      +hc = Equal.sym(Bool, True{}, U32.is_eq(c, Mc.I.lab(Mc.N.unit())), eu)
      q : SE.se.RtU(c, v) = (SG.tg5.u32_eq_ok(c, Mc.I.lab(Mc.N.unit()), hc), stm.lu_term(x, meta, nregs, st, L, rsH, sp, fs, c, v, hh, hc, hv))
      Inr{Inl{q}}
    case False{}:
      Inr{Inr{stm.rtin_of_b(SBR.sbr.Rts(), st, c, h)}}

def stm.rtor_of(b: Bool, +rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, +v: Bk.Term,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +L: List<&2, U32>, +rsH: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rsH, sp, fs, []) == True{} : Bool},
  +hv: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +eb: {b == stm.RtInB(rs, st, c) : Bool},
  +h: {b || stm.StB(st, c) == True{} : Bool}) -> SE.se.RtOr(rs, st, c, v):
  match b:
    case True{}:
      Inl{stm.rtin_of_b(rs, st, c, Equal.sym(Bool, True{}, stm.RtInB(rs, st, c), eb))}
    case False{}:
      stm.rtor_of.f(U32.is_eq(c, Mc.I.lab(Mc.N.unit())), rs, st, c, v, x, meta, nregs, L, rsH, sp, fs, hh, hv, {==}, h)

# a Tup is not a Lab (rules out the LU case on a tuple-tagged cell)
def stm.is_tup(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Tup{_, _, _}:
      True{}
    case _:
      False{}

def stm.tup_lab(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +k: List<&2, Word(8n)>, -G: Type,
  e: {Bk.Term.Tup{q, a, b} == Bk.Term.Lab{k} : Bk.Term}) -> G:
  K.bool.ff(G, Equal.sym(Bool, True{}, False{}, Equal.cong(Bk.Term, Bool, t => stm.is_tup(t), Bk.Term.Tup{q, a, b}, Bk.Term.Lab{k}, e)))

# V7f: a cell that holds a Tup is not LU, so the ScRt1 cell disjunction gives RtInB of the roots or of the bit roots
def stm.rtinb_tup2.f(u: Bool, +rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, +v: Bk.Term,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +L: List<&2, U32>, +rsH: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rsH, sp, fs, []) == True{} : Bool},
  +hv: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +ht: {stm.is_tup(v) == True{} : Bool},
  +eu: {u == U32.is_eq(c, Mc.I.lab(Mc.N.unit())) : Bool},
  +h: {u || stm.RtInB(SBR.sbr.Rts(), st, c) == True{} : Bool}) ->
  {stm.RtInB(rs, st, c) || stm.RtInB(SBR.sbr.Rts(), st, c) == True{} : Bool}:
  match u:
    case True{}:
      +hc = Equal.sym(Bool, True{}, U32.is_eq(c, Mc.I.lab(Mc.N.unit())), eu)
      +e2 = stm.lu_term(x, meta, nregs, st, L, rsH, sp, fs, c, v, hh, hc, hv)
      K.bool.ff({stm.RtInB(rs, st, c) || stm.RtInB(SBR.sbr.Rts(), st, c) == True{} : Bool}, (%e2 : {stm.is_tup(_) == True{} : Bool}; ht))
    case False{}:
      K.bool.or_r(stm.RtInB(rs, st, c), stm.RtInB(SBR.sbr.Rts(), st, c), h)

def stm.rtinb_tup2(b: Bool, +rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, +v: Bk.Term,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +L: List<&2, U32>, +rsH: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rsH, sp, fs, []) == True{} : Bool},
  +hv: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +ht: {stm.is_tup(v) == True{} : Bool},
  +eb: {b == stm.RtInB(rs, st, c) : Bool},
  +h: {b || stm.StB(st, c) == True{} : Bool}) ->
  {stm.RtInB(rs, st, c) || stm.RtInB(SBR.sbr.Rts(), st, c) == True{} : Bool}:
  match b:
    case True{}:
      K.bool.or_l(stm.RtInB(rs, st, c), stm.RtInB(SBR.sbr.Rts(), st, c), Equal.sym(Bool, True{}, stm.RtInB(rs, st, c), eb))
    case False{}:
      stm.rtinb_tup2.f(U32.is_eq(c, Mc.I.lab(Mc.N.unit())), rs, st, c, v, x, meta, nregs, L, rsH, sp, fs, hh, hv, ht, {==}, h)

# a cell whose cells lie inside ys is in ys (at gas >= 1)
def stm.mem_of_sub(g: Nat, +m: Cr.Cir.Cells, +c: U32, +ys: List<&2, U32>, hg: N.Le(1n, g),
  +h: {SE.se.Sub(Hp.V.cells(g, m, c), ys) == True{} : Bool}) -> {K.Mem(ys, c) == True{} : Bool}:
  match g hg:
    case 0n h0:
      Empty.absurd({K.Mem(ys, c) == True{} : Bool}, h0)
    case 1n+f _:
      K.bool.and_l(K.Mem(ys, c), SE.se.Sub(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), ys), h)

# a cell under a bit root holds a bit or a Lab (sbr.BS)
def stm.bs_of_rtinb(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rsH: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +c: U32, +v: Bk.Term,
  +hh: {SS.CgH(x, meta, nregs, st, L, rsH, sp, fs, []) == True{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  +hv: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +h: {stm.RtInB(SBR.sbr.Rts(), st, c) == True{} : Bool}) -> {SBR.sbr.BS(v) == True{} : Bool}:
  +g = U32.to_nat(Lg.St.next(st))
  +m = Lg.St.cells(st)
  +hg = SBR.sbr.le1(x, meta, nregs, st, L, rsH, sp, fs, hh)
  +sT = SE.se.Sub(Hp.V.cells(g, m, c), Hp.V.cells(g, m, Mc.I.true()))
  +sF = SE.se.Sub(Hp.V.cells(g, m, c), Hp.V.cells(g, m, Mc.I.false()))
  K.bool.case(sT, {SBR.sbr.BS(v) == True{} : Bool},
    hT => SBR.sbr.mem_bs(x, meta, nregs, st, L, rsH, sp, fs, True{}, c, v, hh, mp, hv,
      stm.mem_of_sub(g, m, c, Hp.V.cells(g, m, Mc.I.true()), hg, hT)),
    nT =>
      +h1 = {(%nT : {_ || (sF || False{}) == True{} : Bool}; h) : {sF || False{} == True{} : Bool}}
      K.bool.case(sF, {SBR.sbr.BS(v) == True{} : Bool},
        hF => SBR.sbr.mem_bs(x, meta, nregs, st, L, rsH, sp, fs, False{}, c, v, hh, mp, hv,
          stm.mem_of_sub(g, m, c, Hp.V.cells(g, m, Mc.I.false()), hg, hF)),
        nF => K.bool.ff({SBR.sbr.BS(v) == True{} : Bool}, (%nF : {_ || False{} == True{} : Bool}; h1))))

# a cell that holds a non-BS Tup (a Nat, a List.Con, a Word.Con) is in the roots
def stm.rtinb_tup(b: Bool, +rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, +v: Bk.Term,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +L: List<&2, U32>, +rsH: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rsH, sp, fs, []) == True{} : Bool},
  +hv: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +ht: {stm.is_tup(v) == True{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  +hnb: {SBR.sbr.BS(v) == False{} : Bool},
  +eb: {b == stm.RtInB(rs, st, c) : Bool},
  +h: {b || stm.StB(st, c) == True{} : Bool}) -> {stm.RtInB(rs, st, c) == True{} : Bool}:
  +h2 = stm.rtinb_tup2(b, rs, st, c, v, x, meta, nregs, L, rsH, sp, fs, hh, hv, ht, eb, h)
  K.bool.case(stm.RtInB(rs, st, c), {stm.RtInB(rs, st, c) == True{} : Bool},
    hr => hr,
    nr =>
      +hb = {(%nr : {_ || stm.RtInB(SBR.sbr.Rts(), st, c) == True{} : Bool}; h2) : {stm.RtInB(SBR.sbr.Rts(), st, c) == True{} : Bool}}
      +hbs = stm.bs_of_rtinb(x, meta, nregs, st, L, rsH, sp, fs, c, v, hh, mp, hv, hb)
      K.bool.ff({stm.RtInB(rs, st, c) == True{} : Bool}, (%hnb : {_ == True{} : Bool}; hbs)))

def stm.nat_tup(n: Nat) -> {stm.is_tup(Hp.V.nat(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

# a live cell scrutinee holds a value (a cell may stand for a dead param)
def stm.ScVal1(+ds: List<&2, Bk.Def>, s: Cg.Cg.Scrut, +q: Bk.Quan, +v: Bk.Term) -> Bool:
  match s:
    case Cg.Cg.Scrut.cell{_}:
      Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, v, False{})
    case _:
      True{}

def stm.ScVals(+ds: List<&2, Bk.Def>, ss: List<&2, STM.Sc>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{STM.Sc{s, +q, +v}, rest}:
      stm.ScVal1(ds, s, q, v) && stm.ScVals(ds, rest)

# the names of a case tree (ExprNamesOk at the leaves, and the labels of the Mat keys)
def stm.NamesOk(+ks: List<&2, List<&2, Word(8n)>>, t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lam{_, f}:
      stm.NamesOk(ks, f)
    case Bk.Term.Prj{h}:
      stm.NamesOk(ks, h)
    case Bk.Term.Mat{k, h, m}:
      SE.LabOk(ks, k) && stm.NamesOk(ks, h) && stm.NamesOk(ks, m)
    case Bk.Term.Ann{a, _}:
      stm.NamesOk(ks, a)
    case Bk.Term.Let{_, v, b}:
      SE.ExprNamesOk(ks, v) && stm.NamesOk(ks, b)
    case Bk.Term.App{_, f, a}:
      stm.NamesOk(ks, f) && SE.ExprNamesOk(ks, a)
    case other:
      SE.ExprNamesOk(ks, other)

# the Bool facts of a node: the expression precondition (with m0 = the node's own cells),
# the scrutinees, the params consumed so far
def stm.Pre(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term
) -> Bool:
  SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) &&
    Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) &&
    ((SS.LiveVarsOk(es, t, 0n) && stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.Sc, ss))) &&
    stm.NamesOk(Hp.Cx.ks(x), t) &&
    (SG.tg5.Sg(t, List.length(&2, STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)) &&
    stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller))

# r2 (a node's walk) is r1 (the body's walk), or r1's leaf runs on (>= 1 Eval step) to r2's
# leaf, or gets stuck where r2 has no walk (the leaf Ann/Let of a walk is a node of Cg.tree);
# a waiting r2 (below an Ann) asks nothing: no leaf of Cg.tree has a waiting walk

# VmF out of Pre
def stm.pre_vm(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term,
  +hp: {stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}) ->
  {SX.sx.VmF(x, meta, st) == True{} : Bool}:
  +P1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +P2 = stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss)
  +P3 = Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx))
  +P4 = (SS.LiveVarsOk(es, t, 0n) && stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.Sc, ss))
  +P5 = stm.NamesOk(Hp.Cx.ks(x), t)
  +P6 = SG.tg5.Sg(t, List.length(&2, STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)
  +P7 = stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller))
  +hsx = K.bool.and_l(P1, P2, K.bool.and_l(P1 && P2, P3, K.bool.and_l(P1 && P2 && P3, P4,
    K.bool.and_l(P1 && P2 && P3 && P4, P5, K.bool.and_l(P1 && P2 && P3 && P4 && P5, P6,
      K.bool.and_l(P1 && P2 && P3 && P4 && P5 && P6, P7, hp))))))
  SX.sx.pp.vm(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hsx)

def stm.Rch1(+ds: List<&2, Bk.Def>, r1: Maybe<Maybe<Bk.Term>>, r2: Maybe<Maybe<Bk.Term>>) -> Type:
  match r1 r2:
    case Some{Some{+u1}} Some{Some{+u2}}:
      Pr.Steps(ds, u1, u2)
    case Some{Some{+u1}} None{}:
      SS.Eval.stuck(ds, u1)
    case Some{Some{_}} Some{None{}}:
      Unit
    case _ _:
      Empty

def stm.Rch(+ds: List<&2, Bk.Def>, r1: Maybe<Maybe<Bk.Term>>, r2: Maybe<Maybe<Bk.Term>>) -> Type:
  Or({r2 == r1 : Maybe<Maybe<Bk.Term>>}, stm.Rch1(ds, r1, r2))

# the walk of a node is reached from the walk of the def body
def stm.W(+ds: List<&2, Bk.Def>, +t: Bk.Term, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.Sc>, +next_p: Nat,
  +p_args: List<&2, El.Arg>, +sbody: Bk.Term) -> Type:
  stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args),
    El.Eval.walk(t, SS.EnvItems.terms(es), List.append(&2, El.Arg, stm.args(ss), SS.ArgsDrop(next_p, p_args))))

# the call runs (>= 1 Eval step) to the node's own term (below an Ann, a Let or an App that
# Cg.tree goes on into, where the walk has stopped)
def stm.Fwd(+ds: List<&2, Bk.Def>, +t: Bk.Term, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.Sc>, +next_p: Nat,
  +p_args: List<&2, El.Arg>, +sk: List<&2, Word(8n)>) -> Type:
  Pr.Steps(ds, SS.CallTerm(sk, p_args),
    El.Term.spine(List.append(&2, El.Arg, stm.args(ss), SS.ArgsDrop(next_p, p_args)), El.Term.subst(t, SS.EnvItems.terms(es), 0n)))

# a node's walk premise: W or Fwd, with the Eval facts of the env and scrutinees (LiveVarsOk, ScVals);
# or (in a sub-tree that sig.go reads as `any`) the call is stuck
def stm.W2(+ds: List<&2, Bk.Def>, +t: Bk.Term, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.Sc>, +next_p: Nat,
  +p_args: List<&2, El.Arg>, +sbody: Bk.Term, +sk: List<&2, Word(8n)>) -> Type:
  Or(Or(stm.W(ds, t, es, ss, next_p, p_args, sbody), stm.Fwd(ds, t, es, ss, next_p, p_args, sk)) &
      {SS.LiveVarsOk(es, t, 0n) && stm.ScVals(ds, ss) == True{} : Bool},
    SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)) & {SG.tg5.Ef(t, List.length(&2, STM.Sc, ss)) == True{} : Bool})

# =============================================================================
# 2. What a node promises
# =============================================================================

# every scrutinee is live
def stm.AllLive(ss: List<&2, STM.Sc>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{STM.Sc{_, q, _}, rest}:
      El.Quan.live(q) && stm.AllLive(rest)

# a tree node's scrutinees are all live (only a bind node's head, a param, may be dead)
def stm.HeadOk(t: Bk.Term, ss: List<&2, STM.Sc>) -> Bool:
  stm.AllLive(ss)

# a bind node (Lam on its head scrutinee): the head lives as the binder, a dead binder is unused,
# and the other scrutinees are live
def stm.BindOk(t: Bk.Term, ss: List<&2, STM.Sc>) -> Bool:
  match t ss:
    case Bk.Term.Lam{+q, b} Con{STM.Sc{_, q2, _}, rest}:
      El.Quan.lives_as(q, q2) && (El.Quan.live(q) || Bool.not(Cg.Cg.free_in(b, 0n))) && stm.AllLive(rest)
    case _ _:
      True{}

def stm.SOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +t: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool, +hb: Bool
) -> Type:
  @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+es:List<&2, SS.EnvItem> -> @+ss:List<&2, STM.Sc> ->
  @+os:List<&2, SS.OwnItem> -> @+p_args:List<&2, El.Arg> -> @+rs_caller:List<&2, Hp.Rt> -> @+sp:U32 ->
  @+fs:List<&2, A.AF> -> @+bd:SS.Bound -> @+loop_in:Bool ->
  {SS.EnvItems.regs(es) == env : List<&2, Nat>} ->
  {stm.scs(ss) == scruts : List<&2, Cg.Cg.Scrut>} ->
  {SS.OwnItems.regs(os) == owned : List<&2, Nat>} ->
  {stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool} ->
  {Bool.pick(Bool, hb, stm.BindOk(t, ss), stm.HeadOk(t, ss)) || SG.tg5.Ef(t, List.length(&2, STM.Sc, ss)) == True{} : Bool} ->
  stm.W2(Hp.Cx.ds(x), t, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) ->
  SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta) ->
  SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd) ->
  SS.FRoom(x, rs_caller, fs, bd) ->
  SS.ERoom(L, t, bd) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2))

def stm.MOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +t: Bk.Term, +hb: Bool, m: Maybe<&2, Cg.Cg.Out>
) -> Type:
  match m:
    case None{}:
      Unit
    case Some{Cg.Cg.Out{+s, +mr, _, _, _, +ul, _}}:
      stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, s, mr, ul, hb)

# nat arms: each arm's statement for its term, under the arms' joint mr and ul
def stm.AOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  arms: List<&2, Bk.Term>, stmts: List<&2, Cr.Cir.Stmt>, +mr: Nat, +ul: Bool
) -> Type:
  match arms stmts:
    case Con{+a, ra} Con{+s, rs}:
      stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, a, s, mr, ul, False{}) &
        stm.AOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, ra, rs, mr, ul)
    case _ _:
      Unit

def stm.AMOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +arms: List<&2, Bk.Term>, m: Maybe<&2, Cg.Cg.ArmsOut>
) -> Type:
  match m:
    case None{}:
      Unit
    case Some{Cg.Cg.ArmsOut{+ss, +mr, _, _, _, +ul, _}}:
      stm.AOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, arms, ss, mr, ul)

# a match chain on a label cell rlab (id in rlid) and its payload cell rpay: for any
# term t whose Mat chain collects to (arms, miss), the node of t on the label and payload
def stm.ChainOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rlab: Nat, +rpay: Nat, +rlid: Nat, +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool
) -> Type:
  @+t:Bk.Term -> {Cg.Cg.collect_mats(t, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats} ->
  @+j:List<&2, Word(8n)> -> @+q1:Bk.Quan -> @+q2:Bk.Quan -> @+pay:Bk.Term ->
  @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+es:List<&2, SS.EnvItem> -> @+ss:List<&2, STM.Sc> ->
  @+os:List<&2, SS.OwnItem> -> @+p_args:List<&2, El.Arg> -> @+rs_caller:List<&2, Hp.Rt> -> @+sp:U32 ->
  @+fs:List<&2, A.AF> -> @+bd:SS.Bound -> @+loop_in:Bool ->
  {SS.EnvItems.regs(es) == env : List<&2, Nat>} ->
  {stm.scs(ss) == scruts : List<&2, Cg.Cg.Scrut>} ->
  {SS.OwnItems.regs(os) == owned : List<&2, Nat>} ->
  {Lg.St.reg(st, rlid) == Mc.Img.id(Hp.Cx.ks(x), j, 0) : U32} ->
  {Nat.is_lt(rlid, nr) == True{} : Bool} ->
  {Hp.V.name(Hp.Cx.ks(x), Mc.Img.id(Hp.Cx.ks(x), j, 0)) == Some{j} : Maybe<&2, List<&2, Word(8n)>>} ->
  {stm.AllLive(Con{STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}) ||
    SG.tg5.Ef(t, 2n+List.length(&2, STM.Sc, ss)) == True{} : Bool} ->
  {stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es,
     Con{STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}},
     os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool} ->
  stm.W2(Hp.Cx.ds(x), t, es, Con{STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}},
    next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) ->
  SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta) ->
  SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd) ->
  SS.FRoom(x, rs_caller, fs, bd) ->
  SS.ERoom(L, t, bd) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2))

def stm.CMOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rlab: Nat, +rpay: Nat, +rlid: Nat, +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term, m: Maybe<&2, Cg.Cg.Out>
) -> Type:
  match m:
    case None{}:
      Unit
    case Some{Cg.Cg.Out{+s, +mr, _, _, _, +ul, _}}:
      stm.ChainOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, rlab, rpay, rlid, arms, miss, s, mr, ul)

# a task: tree is its term; bind and prj are the Lam / Prj node with the scrutinee pushed back
def stm.TaskOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  task: Cg.Cg.TTask, r: Cg.Cg.TRes
) -> Type:
  match task:
    case Cg.Cg.TTask.tree{+t}:
      stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, False{}, Cg.Cg.tres.out(r))
    case Cg.Cg.TTask.nat_arms{+arms}:
      stm.AMOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, arms, Cg.Cg.tres.arms(r))
    case Cg.Cg.TTask.mat_chain{+rlab, +rpay, +rlid, _, +arms, +miss}:
      stm.CMOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, rlab, rpay, rlid, arms, miss, Cg.Cg.tres.out(r))
    case Cg.Cg.TTask.bind{+q, +s, +body}:
      stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{s, scruts}, owned, next_p, nr, Bk.Term.Lam{q, body}, True{}, Cg.Cg.tres.out(r))
    case Cg.Cg.TTask.prj{+s, +body}:
      stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{s, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, False{}, Cg.Cg.tres.out(r))

# =============================================================================
# 3. Fixed data of a body, and the induction hypothesis
# =============================================================================

# the per-state resources of the expression theorem, for any CgH state of the body
type STM.Kit<+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx> is Data:
  STM.Kit{fn: @+st0:Cr.Cir.State -> @+nregs:Nat -> @+L:List<&2, U32> -> @+rs:List<&2, Hp.Rt> -> @+sp:U32 ->
    @+fs:List<&2, A.AF> -> @+hh:{SS.CgH(x, meta, nregs, st0, L, rs, sp, fs, []) == True{} : Bool} ->
    @+hvm:{SX.sx.VmF(x, meta, st0) == True{} : Bool} ->
    SX.sx.Op(x, meta, extra, Lg.St.cells(st0), ctx)}

# the def being compiled, and the kit
type STM.Fx<+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term> is Data:
  STM.Fx{n: List<&2, Word(8n)>, T: Bk.Term, o: Bool,
    hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
    har4: {Nat.is_le(Cg.Cg.ctx.arity(ctx), 4n) == True{} : Bool},
    hnm: {stm.NamesOk(Hp.Cx.ks(x), sbody) == True{} : Bool},
    kb: STM.Kit<x, meta, extra, ctx>}

type STM.IH<+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +f: Nat> is Data:
  STM.IH{fn: @+env:List<&2, Nat> -> @+scruts:List<&2, Cg.Cg.Scrut> -> @+owned:List<&2, Nat> -> @+next_p:Nat ->
    @+nr:Nat -> @+task:Cg.Cg.TTask ->
    stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, task,
      Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, task))}

def stm.is_var(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Var{_}:
      True{}
    case _:
      False{}

def stm.is_leaf(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lam{_, _}:
      False{}
    case Bk.Term.Prj{_}:
      False{}
    case Bk.Term.Mat{_, _, _}:
      False{}
    case Bk.Term.Efq{}:
      False{}
    case Bk.Term.Ann{_, _}:
      False{}
    case Bk.Term.Let{_, _, _}:
      False{}
    case Bk.Term.App{_, _, _}:
      False{}
    case _:
      True{}

# =============================================================================
# 3b. The parts of a node's precondition, and Cg.bail at a node
# =============================================================================

def stm.le_to_bool(+a: Nat, +b: Nat, +h: N.Le(a, b)) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 1n+p 1n+q:
      stm.le_to_bool(p, q, h)

# the facts of ExprPre
type STM.EP<+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>> is Data:
  STM.EP{
    har: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
    hnr: {Nat.is_le(nr, nregs) == True{} : Bool},
    hst: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
    hloop: {SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) == True{} : Bool},
    hlr: {SS.LoopRefOk(loop_in, ctx) == True{} : Bool},
    hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
    hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
    henv: {SS.EnvOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, es) == True{} : Bool},
    hh: {SS.CgH(x, meta, nregs, st, L,
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)),
      sp, fs, []) == True{} : Bool}}

def stm.ep(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}
) -> STM.EP<x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs>:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      +c1 = Nat.is_le(Cg.Cg.r.first(ar), nr)
      +c2 = Nat.is_le(nr, nregs)
      +c3 = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
      +c4 = SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args)
      +c5 = SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg})
      +c6 = SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args)
      +c7 = SS.OwnedOk(ar, nr, os)
      +c8 = SS.EnvOk(x, meta, ar, nr, st, L, es)
      +c9 = SS.CgH(x, meta, nregs, st, L,
        List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)),
        sp, fs, [])
      +g8 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9, h)
      +g7 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, g8)
      +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, g7)
      +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
      +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
      +g3 = K.bool.and_l(c1 && c2 && c3, c4, g4)
      +g2 = K.bool.and_l(c1 && c2, c3, g3)
      +g1 = K.bool.and_l(c1, c2, g2)
      STM.EP{g1, K.bool.and_r(c1, c2, g2), K.bool.and_r(c1 && c2, c3, g3),
        K.bool.and_r(c1 && c2 && c3, c4, g4), K.bool.and_r(c1 && c2 && c3 && c4, c5, g5),
        K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, g6), K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, g7),
        K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, g8),
        K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9, h)}

# the facts of sx.Pre
type STM.PP<+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound> is Data:
  STM.PP{
    ep: STM.EP<x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs>,
    hmr: {Nat.is_le(mr, nregs) == True{} : Bool},
    hag: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)) == True{} : Bool},
    him: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
    hrm: {SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) == True{} : Bool},
    hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
    hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool}}

# the facts of a node's Pre
type STM.NP<+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term> is Data:
  STM.NP{
    pp: STM.PP<x, meta, nregs, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd>,
    hss: {stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) == True{} : Bool},
    hnp: {Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
    hlv: {(SS.LiveVarsOk(es, t, 0n) && stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.Sc, ss)) == True{} : Bool},
    hnm: {stm.NamesOk(Hp.Cx.ks(x), t) == True{} : Bool},
    hsg: {SG.tg5.Sg(t, List.length(&2, STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p) == True{} : Bool},
    hsr: {stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}}

def stm.np(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term,
  +h: {stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}
) -> STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t>:
  +ar = Cg.Cg.ctx.arity(ctx)
  +e = SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs)
  +q2 = Nat.is_le(mr, nregs)
  +q3 = I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st))
  +q4 = U32.is_le(307, Hp.Cx.im(x))
  +q5 = SX.sx.Room(os, ar, rs_caller, nregs, nr)
  +q6 = SS.MemOk(x, st, st, L, bd)
  +q7 = SX.sx.VmF(x, meta, st)
  +p1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +p2 = stm.ScsOk(x, meta, ar, nr, st, L, ss)
  +p3 = Nat.is_le(next_p, ar)
  +p4 = (SS.LiveVarsOk(es, t, 0n) && stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.Sc, ss))
  +p5 = stm.NamesOk(Hp.Cx.ks(x), t)
  +p6 = SG.tg5.Sg(t, List.length(&2, STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(ar, next_p)
  +p7 = stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller))
  +g6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h)
  +g5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, g6)
  +g4 = K.bool.and_l(p1 && p2 && p3 && p4, p5, g5)
  +g3 = K.bool.and_l(p1 && p2 && p3, p4, g4)
  +g2 = K.bool.and_l(p1 && p2, p3, g3)
  +h1 = K.bool.and_l(p1, p2, g2)
  +f6 = K.bool.and_l(e && q2 && q3 && q4 && q5 && q6, q7, h1)
  +f5 = K.bool.and_l(e && q2 && q3 && q4 && q5, q6, f6)
  +f4 = K.bool.and_l(e && q2 && q3 && q4, q5, f5)
  +f3 = K.bool.and_l(e && q2 && q3, q4, f4)
  +f2 = K.bool.and_l(e && q2, q3, f3)
  +f1 = K.bool.and_l(e, q2, f2)
  STM.NP{
    STM.PP{stm.ep(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, f1), K.bool.and_r(e, q2, f2), K.bool.and_r(e && q2, q3, f3),
      K.bool.and_r(e && q2 && q3, q4, f4), K.bool.and_r(e && q2 && q3 && q4, q5, f5),
      K.bool.and_r(e && q2 && q3 && q4 && q5, q6, f6), K.bool.and_r(e && q2 && q3 && q4 && q5 && q6, q7, h1)},
    K.bool.and_r(p1, p2, g2), K.bool.and_r(p1 && p2, p3, g3), K.bool.and_r(p1 && p2 && p3, p4, g4),
    K.bool.and_r(p1 && p2 && p3 && p4, p5, g5), K.bool.and_r(p1 && p2 && p3 && p4 && p5, p6, g6),
    K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, h)}

# room for the bail's apps (ar <= 4 cells) from the node's room
def stm.bdroom(+x: Hp.Cx, +ar: Nat, +L: List<&2, U32>, +t: Bk.Term, bd: SS.Bound,
  +h4: {Nat.is_le(ar, 4n) == True{} : Bool}, her: SS.ERoom(L, t, bd)) -> SE.BdRoom(x, ar, L, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      +sz = Pg.Term.size(t)
      +l = List.length(&2, U32, L)
      +m4 = Nat.mul(4n, sz)
      +h1 : N.Le(ar, m4) = N.le_trans(ar, 4n, m4, N.toLe(ar, 4n, h4), N.mul_mono_r(4n, 1n, sz, SP.sp.tm_size_pos(t)))
      +h2 : N.Le(Nat.add(ar, l), Nat.add(m4, l)) = N.add_mono(ar, m4, l, l, h1, N.le_refl(l))
      +h3 : N.Le(Nat.add(m4, l), cap) =
        (%SE.se.nat_add_comm(l, m4) : N.Le(_, cap); N.toLe(Nat.add(l, m4), cap, her))
      stm.le_to_bool(Nat.add(ar, l), cap, N.le_trans(Nat.add(ar, l), Nat.add(m4, l), cap, h2, h3))

def stm.bail_post.of(code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +ul: Bool, +loop_in: Bool, +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +st2: Cr.Cir.State,
  h: STB.stb.Post.of(code_n, x, meta, nregs, sk, ar, qm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)
) -> ST.TreePost.of(code_n, x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2):
  match code_n:
    case 0n:
      Empty.absurd(ST.TreePost.of(0n, x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), h)
    case 1n:
      Empty.absurd(ST.TreePost.of(1n, x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), h)
    case 2n:
      (L2, (u, (+hb, +he))) = h
      (L2, (u, (hb, Inr{he})))
    case 3n:
      Empty.absurd(ST.TreePost.of(3n, x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), h)
    case 4n:
      h
    case 5n+c:
      Empty.absurd(ST.TreePost.of(5n+c, x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), h)

def stm.bail_post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +ul: Bool, +loop_in: Bool, +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +st2: Cr.Cir.State,
  h: STB.stb.Post(x, meta, nregs, sk, ar, qm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)
) -> ST.TreePost(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2):
  (+hf, ho) = h
  (hf, stm.bail_post.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args,
    rs_caller, sp, fs, bd, st2, ho))

def stm.root_ss() -> STB.stb.RootSS():
  x => meta => nregs => st => L => rs => sp => fs => c => k => +hh => +hat =>
    SIR.sir.img.root(x, meta, nregs, st, L, rs, sp, fs, c, Bk.Term.Ref{k}, hh, hat, {==})

def stm.node_bail.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +nr: Nat, +mr: Nat, +next_p: Nat, +owned: List<&2, Nat>, +loop_in: Bool, +ul: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.Sc>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +t: Bk.Term,
  +eo: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +np: STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t>,
  her: SS.ERoom(L, t, bd)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.bail(ctx, owned), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      match fx:
        case STM.Fx{_, _, _, _, +har4, _, +kb}:
          match kb:
            case STM.Kit{+kf}:
              match np:
                case STM.NP{+pp, _, _, _, _, _, _}:
                  match pp:
                    case STM.PP{+ep, _, _, _, _, +hmem, +hvm}:
                      match ep:
                        case STM.EP{+har, +hnr, _, +hloop, +hlr, +hpo, +hos, _, +hh}:
                          +c0 : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}
                          +rs0 : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os),
                            List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
                          +m = Lg.St.cells(st)
                          ST.st.pair_elim(SE.IncSS(extra), SE.DecSS(extra) & SE.MakeSS(extra) & SS.CtxOk(x, meta, extra, m, c0),
                            SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.bail(c0, owned), st,
                              st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
                            kf(st, nregs, L, rs0, sp, fs, hh, hvm), _ => r1 =>
                            ST.st.pair_elim(SE.DecSS(extra), SE.MakeSS(extra) & SS.CtxOk(x, meta, extra, m, c0),
                              SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.bail(c0, owned), st,
                                st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
                              r1, dec => r2 =>
                              ST.st.pair_elim(SE.MakeSS(extra), SS.CtxOk(x, meta, extra, m, c0),
                                SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.bail(c0, owned), st,
                                  st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
                                r2, _ => cok =>
                                ST.st.exec.wk(x, bd, R.Funcs(extra), Cg.Cg.bail(c0, owned), st,
                                  st2 => STB.stb.Post(x, meta, nregs, sk, ar, qm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2),
                                  st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2),
                                  st2 => h => stm.bail_post(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2, h),
                                  STB.stb.bail(x, meta, extra, nregs, sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg,
                                    nr, owned, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd,
                                    eo, har, hnr, hloop, hlr, hpo, hos, hh, hmem,
                                    SX.sx.vm.mp(x, meta, st, hvm), SX.sx.vm.rm(x, meta, st, hvm), SX.sx.vm.ic(x, meta, st, hvm),
                                    SX2.sx2.ctx.rc(x, meta, extra, m, c0, cok),
                                    stm.bdroom(x, ar, L, t, bd, har4, her),
                                    STB.stb.Kit{dec, SMA.sma.make_app(extra)},
                                    stm.root_ss())))))

# Cg.bail at any node, from the node's facts
def stm.node_bail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +nr: Nat, +mr: Nat, +next_p: Nat, +owned: List<&2, Nat>, +loop_in: Bool, +ul: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.Sc>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +t: Bk.Term,
  +eo: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool},
  her: SS.ERoom(L, t, bd)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.bail(ctx, owned), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  stm.node_bail.go(x, meta, extra, nregs, ctx, sbody, fx, nr, mr, next_p, owned, loop_in, ul, st, L, es, ss, os, p_args,
    rs_caller, sp, fs, bd, t, eo,
    stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t, hpre), her)

# =============================================================================
# 4. The cases (one per Cg.tree branch). All share these parameters:
#    +x +meta +extra +nregs +ctx +sbody +fx +f +env +scruts +owned +next_p +nr, the task's
#    fields, +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
# =============================================================================
def stm.case.nat_arms_cons(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +arm: Bk.Term,
  +rest: List<&2, Bk.Term>,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{Con{arm, rest}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{Con{arm, rest}})):
  ?TODO

def stm.case.mat_chain_nil(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rlab: Nat,
  +rpay: Nat,
  +rlid: Nat,
  +sm: U32,
  +miss: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Nil{}, miss},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Nil{}, miss})):
  ?TODO

def stm.case.mat_chain_cons(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rlab: Nat,
  +rpay: Nat,
  +rlid: Nat,
  +sm: U32,
  +aid: U32,
  +body: Bk.Term,
  +rest: List<&2, Cg.Cg.MatArm>,
  +miss: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Con{Cg.Cg.MatArm{aid, body}, rest}, miss},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Con{Cg.Cg.MatArm{aid, body}, rest}, miss})):
  ?TODO

def stm.case.bind_cell(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{r}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{r}, body})):
  ?TODO

def stm.case.bind_nat_rem(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +sub: U32,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.nat_rem{r, sub}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.nat_rem{r, sub}, body})):
  ?TODO

def stm.case.bind_unit(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.unit{}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.unit{}, body})):
  ?TODO

def stm.case.bind_con_tail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +rt: Nat,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_tail{rt}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_tail{rt}, body})):
  ?TODO

def stm.case.bind_word_val(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +sh: U32,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_val{r, sh}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_val{r, sh}, body})):
  ?TODO

# bail
def stm.case.bind_word_tail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +sh: U32,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_tail{r, sh}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_tail{r, sh}, body})):
  ?TODO

# bail
def stm.case.bind_con_pair(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +rh: Nat,
  +rt: Nat,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_pair{rh, rt}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_pair{rh, rt}, body})):
  ?TODO

def stm.case.prj_con_pair(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rh: Nat,
  +rt: Nat,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_pair{rh, rt}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_pair{rh, rt}, body})):
  ?TODO

def stm.case.prj_con_tail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rt: Nat,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_tail{rt}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_tail{rt}, body})):
  ?TODO

def stm.case.prj_word_tail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +sh: U32,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_tail{r, sh}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_tail{r, sh}, body})):
  ?TODO

# nat switch (peel_nat), Mat chains (con / word / tuple), plain projection
def stm.case.prj_cell(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{r}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{r}, body})):
  ?TODO

# bail
def stm.case.prj_nat_rem(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +sub: U32,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.nat_rem{r, sub}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.nat_rem{r, sub}, body})):
  ?TODO

# bail
def stm.case.prj_unit(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.unit{}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.unit{}, body})):
  ?TODO

# bail
def stm.case.prj_word_val(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +sh: U32,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_val{r, sh}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_val{r, sh}, body})):
  ?TODO

def stm.case.lam(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Lam{q, body}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Lam{q, body}})):
  ?TODO

def stm.case.prj(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Prj{body}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Prj{body}})):
  ?TODO

def stm.case.mat(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +mk: List<&2, Word(8n)>,
  +h: Bk.Term,
  +m: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}})):
  ?TODO

def stm.case.efq(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Efq{}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Efq{}})):
  ?TODO

def stm.case.ann(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +a: Bk.Term,
  +aT: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Ann{a, aT}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Ann{a, aT}})):
  ?TODO

def stm.case.let(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +v: Bk.Term,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Let{q, v, body}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Let{q, v, body}})):
  ?TODO

def stm.case.app_var(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan,
  +fn: Bk.Term,
  +vi: Nat,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Var{vi}}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Var{vi}}})):
  ?TODO

# App whose arg is not a Var. Cg.tree's branch for it:
#   one{tbr.bool(scruts empty && next_p == ar,
#     _ => tbr.bool(live aq && takes_term fn, _ => [expr arg into nr; tree fn on scrut cell{nr}, owned nr::owned, 1+nr; seq_bounded],
#                   _ => [tail expr of App{aq, fn, arg}]),
#     _ => None)}
def stm.case.app(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan,
  +fn: Bk.Term,
  +arg: Bk.Term,
  +hnv: {stm.is_var(arg) == False{} : Bool},
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, arg}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, arg}})):
  ?TODO

# a leaf term (every Term but Lam, Prj, Mat, Efq, Ann, Let, App). Cg.tree's branch:
#   one{tbr.bool(scruts empty && next_p == ar, _ => eres.out(expr(128n, ctx, env, owned, 1+nr, ETask.expr{True, t, nr})), _ => None)}
def stm.case.leaf(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +t: Bk.Term,
  +hlf: {stm.is_leaf(t) == True{} : Bool},
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{t},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{t})):
  ?TODO

# =============================================================================
# 5. The induction
# =============================================================================

def stm.go(
  +fuel: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +task: Cg.Cg.TTask
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, task,
    Cg.Cg.tree(fuel, ctx, env, scruts, owned, next_p, nr, task)):
  match fuel task:
    case 0n Cg.Cg.TTask.tree{_}:
      Unit{}
    case 0n Cg.Cg.TTask.nat_arms{_}:
      Unit{}
    case 0n Cg.Cg.TTask.mat_chain{_, _, _, _, _, _}:
      Unit{}
    case 0n Cg.Cg.TTask.bind{_, _, _}:
      Unit{}
    case 0n Cg.Cg.TTask.prj{_, _}:
      Unit{}
    case 1n+f Cg.Cg.TTask.nat_arms{Nil{}}:
      Unit{}
    case 1n+f Cg.Cg.TTask.nat_arms{Con{+arm, +rest}}:
      stm.case.nat_arms_cons(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, arm, rest, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.mat_chain{+rlab, +rpay, +rlid, +sm, Nil{}, +miss}:
      stm.case.mat_chain_nil(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, rlab, rpay, rlid, sm, miss, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.mat_chain{+rlab, +rpay, +rlid, +sm, Con{Cg.Cg.MatArm{+aid, +body}, +rest}, +miss}:
      stm.case.mat_chain_cons(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, rlab, rpay, rlid, sm, aid, body, rest, miss, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.cell{+r}, +body}:
      stm.case.bind_cell(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, r, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.nat_rem{+r, +sub}, +body}:
      stm.case.bind_nat_rem(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, r, sub, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.unit{}, +body}:
      stm.case.bind_unit(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.con_tail{+rt}, +body}:
      stm.case.bind_con_tail(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, rt, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.word_val{+r, +sh}, +body}:
      stm.case.bind_word_val(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, r, sh, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.word_tail{+r, +sh}, +body}:
      stm.case.bind_word_tail(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, r, sh, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.con_pair{+rh, +rt}, +body}:
      stm.case.bind_con_pair(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, rh, rt, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_pair{+rh, +rt}, +body}:
      stm.case.prj_con_pair(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, rh, rt, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_tail{+rt}, +body}:
      stm.case.prj_con_tail(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, rt, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_tail{+r, +sh}, +body}:
      stm.case.prj_word_tail(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, sh, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{+r}, +body}:
      stm.case.prj_cell(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.nat_rem{+r, +sub}, +body}:
      stm.case.prj_nat_rem(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, sub, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.unit{}, +body}:
      stm.case.prj_unit(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_val{+r, +sh}, +body}:
      stm.case.prj_word_val(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, sh, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Lam{+q, +body}}:
      stm.case.lam(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Prj{+body}}:
      stm.case.prj(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Mat{+mk, +h, +m}}:
      stm.case.mat(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, mk, h, m, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Efq{}}:
      stm.case.efq(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Ann{+a, +aT}}:
      stm.case.ann(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, a, aT, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Let{+q, +v, +body}}:
      stm.case.let(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, v, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Var{+vi}}}:
      stm.case.app_var(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, vi, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Ref{+zk}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Ref{zk}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Ann{+za, +zb}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Ann{za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Let{+zq, +za, +zb}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Let{zq, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Typ{+za}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Typ{za}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Min{+za, +zb}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Min{za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.All{+zq, +za, +zb}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.All{zq, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Lam{+zq, +za}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Lam{zq, za}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.App{+zq, +za, +zb}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.App{zq, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Sig{+zq, +za, +zb}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Sig{zq, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Tup{+zq, +za, +zb}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Tup{zq, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Prj{+za}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Prj{za}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Enu{+zks}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Enu{zks}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Lab{+zk}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Lab{zk}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Mat{+zk, +za, +zb}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Mat{zk, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Efq{}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Efq{}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Eql{+za, +zb, +zc}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Eql{za, zb, zc}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Rfl{}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Rfl{}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Rwt{+za, +zb, +zc}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Rwt{za, zb, zc}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Var{+zi}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Var{zi}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Ref{+zk}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Ref{zk}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Typ{+za}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Typ{za}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Min{+za, +zb}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Min{za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.All{+zq, +za, +zb}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.All{zq, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Sig{+zq, +za, +zb}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Sig{zq, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Tup{+zq, +za, +zb}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Tup{zq, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Enu{+zks}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Enu{zks}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Lab{+zk}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Lab{zk}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Eql{+za, +zb, +zc}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Eql{za, zb, zc}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Rfl{}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Rfl{}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Rwt{+za, +zb, +zc}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Rwt{za, zb, zc}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})

# =============================================================================
# 6. The root: ST.BodyOk
# =============================================================================

# the root's node facts from BodyOk's premises (open: see INTERFACES "tree" for the gaps)
def stm.top.pre(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +mr: Nat, +ul: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hh: {SS.CgH(x, meta, Cg.Cg.nat_max(mr, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx))), st, L,
     List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) == True{} : Bool},
  +hst: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +hloop: {Bool.not(U32.is_ne(Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), 0)) || ul == True{} : Bool}
) -> {stm.Pre(x, meta, Cg.Cg.nat_max(mr, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx))), ctx, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), mr, 0n,
       U32.is_ne(Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), 0), st, L, Nil{}, Nil{}, Nil{}, p_args, rs_caller, sp, fs, bd,
       sbody) == True{} : Bool}:
  ?TODO

def stm.top(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>,
  +body: Cr.Cir.Stmt, +mr: Nat, +dp: U32, +cf: Bool, +ue: Bool, +ul: Bool, +hnt: Bool,
  +htree: {Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), Cg.Cg.TTask.tree{sbody})) ==
    Some{Cg.Cg.Out{body, mr, dp, cf, ue, ul, hnt}} : Maybe<&2, Cg.Cg.Out>}
) -> ST.BodyOk(x, meta, extra, Cg.Cg.nat_max(mr, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx))), SE.se.ctx.self_k(ctx),
      Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, body):
  ?TODO
