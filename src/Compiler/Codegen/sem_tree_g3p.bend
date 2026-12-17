# compiler: the tree theorem, the plain projection of a cell (helper treeG3p)
# ============================================================================
#
# tg3p.plain.sem has exactly the statement of G3.tg3.plain.sem. Generic pieces (reused by
# other tree cases): tg3p.tup_kids (the fields of a held tuple cell), tg3p.post_set (TreePost
# across a register set at or above r.first), tg3p.pre_set (a node's Pre across such a set).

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
import ../Machine/header/spec.bend as Hs
import ../Machine/canon/spec.bend as C
import ../Machine/canon/impl.bend as CP
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/image/impl.bend as IP
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ../Machine/routines/unpack.bend as UP
import ./impl.bend as Cg
import ./spec.bend as CgS
import ./proof.bend as Prf
import ./sem_spec.bend as SS
import ./sem_tree.bend as ST
import ./sem_expr.bend as SE
import ./sem_expr_main.bend as SX
import ./sem_vm.bend as VM
import ./sem_tree_main.bend as STM
import ./sem_tree_g3.bend as G3

# =============================================================================
# 1. The fields of a held tuple cell
# =============================================================================

def tg3p.tag_ne(-G: Type, +a: U32, +b: U32, +e: {a == b : U32}, +h: {U32.is_eq(a, b) == False{} : Bool}) -> G:
  K.bool.tf(G, Equal.trans(Bool, True{}, U32.is_eq(a, b), False{},
    Equal.sym(Bool, U32.is_eq(a, b), True{}, (%e : {U32.is_eq(a, _) == True{} : Bool}; UP.up.u32_eq_refl(a))), h))

# kid k of a stripped-state read, back on the state
def tg3p.kid_back(+x: Hp.Cx, +meta: Mc.Img.Trie, +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32, +first: U32,
  +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +L: List<&2, U32>, +c2: U32, +a: Bk.Term,
  +rm: VM.RefMetaOk(x, meta, cells),
  +r: {Hp.V.Held(x, Cr.Cir.State{regs, VM.StripCells(cells), free, next, first, image, pages, limit, input, out, outn}, L, c2, 0n, a) &&
    Hp.V.rc(U32.to_nat(next), VM.StripCells(cells), c2, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(next), VM.StripCells(cells), c2), x,
      Cr.Cir.State{regs, VM.StripCells(cells), free, next, first, image, pages, limit, input, out, outn}, L) == True{} : Bool}) ->
  {Hp.V.in(x, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, L, c2) &&
    SS.V.held.at(x, meta, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, c2, 0n, a) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, c2), x, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, L) == True{} : Bool}:
  +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
  +S0 : Cr.Cir.State = Cr.Cir.State{regs, VM.StripCells(cells), free, next, first, image, pages, limit, input, out, outn}
  +g = U32.to_nat(next)
  +Sm = VM.StripCells(cells)
  +a1 = Hp.V.in(x, S0, L, c2)
  +a2 = Hp.V.is(Hp.V.tm(g, x, Sm, c2, 0n), a)
  +a3 = Hp.V.rc(g, Sm, c2, 0n)
  +a4 = Hp.V.all.in(Hp.V.cells(g, Sm, c2), x, S0, L)
  +r123 = K.bool.and_l(a1 && a2 && a3, a4, r)
  +p4 = K.bool.and_r(a1 && a2 && a3, a4, r)
  +r12 = K.bool.and_l(a1 && a2, a3, r123)
  +p3 = K.bool.and_r(a1 && a2, a3, r123)
  +p1 = K.bool.and_l(a1, a2, r12)
  +p2 = K.bool.and_r(a1, a2, r12)
  +q1 : {Hp.V.in(x, S, L, c2) == True{} : Bool} =
    Equal.trans(Bool, Hp.V.in(x, S, L, c2), a1, True{}, Equal.sym(Bool, a1, Hp.V.in(x, S, L, c2), VM.vm.strip_v_in(x, regs, S, L, c2)), p1)
  +q2 = VM.vm.v_tm.from_strip_is(g, x, meta, cells, c2, 0n, a, rm, p2)
  +q3 : {Hp.V.rc(g, cells, c2, 0n) == True{} : Bool} =
    Equal.trans(Bool, Hp.V.rc(g, cells, c2, 0n), a3, True{}, Equal.sym(Bool, a3, Hp.V.rc(g, cells, c2, 0n), VM.vm.strip_v_rc(g, cells, c2, 0n)), p3)
  +p4b : {Hp.V.all.in(Hp.V.cells(g, cells, c2), x, S0, L) == True{} : Bool} =
    (%VM.vm.strip_v_cells(g, cells, c2) : {Hp.V.all.in(_, x, S0, L) == True{} : Bool}; p4)
  +q4 : {Hp.V.all.in(Hp.V.cells(g, cells, c2), x, S, L) == True{} : Bool} =
    Equal.trans(Bool, Hp.V.all.in(Hp.V.cells(g, cells, c2), x, S, L), Hp.V.all.in(Hp.V.cells(g, cells, c2), x, S0, L), True{},
      Equal.sym(Bool, Hp.V.all.in(Hp.V.cells(g, cells, c2), x, S0, L), Hp.V.all.in(Hp.V.cells(g, cells, c2), x, S, L),
        VM.vm.strip_v_all_in(Hp.V.cells(g, cells, c2), x, regs, S, L)), p4b)
  +b2 = Hp.V.is(SS.V.tm(g, x, meta, cells, c2, 0n), a)
  +b3 = Hp.V.rc(g, cells, c2, 0n)
  K.bool.and_i(Hp.V.in(x, S, L, c2) && (b2 && b3), Hp.V.all.in(Hp.V.cells(g, cells, c2), x, S, L),
    K.bool.and_i(Hp.V.in(x, S, L, c2), b2 && b3, q1, K.bool.and_i(b2, b3, q2, q3)), q4)

def tg3p.tup_kids.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32, +first: U32,
  +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +L: List<&2, U32>, +c: U32, v: Bk.Term,
  +rm: VM.RefMetaOk(x, meta, cells),
  +et10: {10 == Hp.V.tag(v) : U32},
  +e0: {Hp.V.tm(U32.to_nat(next), x, VM.StripCells(cells), c, 0n) == Some{v} : Maybe<&2, Bk.Term>},
  +hrc0: {Hp.V.rc(U32.to_nat(next), VM.StripCells(cells), c, 0n) == True{} : Bool},
  +hall0: {Hp.V.all.in(Hp.V.cells(U32.to_nat(next), VM.StripCells(cells), c), x,
    Cr.Cir.State{regs, VM.StripCells(cells), free, next, first, image, pages, limit, input, out, outn}, L) == True{} : Bool},
  +etg: {Hp.Tg(cells, c) == 10 : U32},
  -G: Type,
  k: @+qt: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> @+ev: {v == Bk.Term.Tup{qt, a, b} : Bk.Term} ->
    @+eq: {U32.is_eq(Hp.Qn(cells, c), Mc.Img.quan(qt)) == True{} : Bool} ->
    @+h2: {Hp.V.in(x, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, L, Hp.Fd(2n, cells, c)) &&
      SS.V.held.at(x, meta, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, Hp.Fd(2n, cells, c), 0n, a) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, Hp.Fd(2n, cells, c)), x, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, L) == True{} : Bool} ->
    @+h3: {Hp.V.in(x, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, L, Hp.Fd(3n, cells, c)) &&
      SS.V.held.at(x, meta, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, Hp.Fd(3n, cells, c), 0n, b) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, Hp.Fd(3n, cells, c)), x, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, L) == True{} : Bool} -> G
) -> G:
  match v:
    case Bk.Term.Tup{+qt, +a, +b}:
      +S0 : Cr.Cir.State = Cr.Cir.State{regs, VM.StripCells(cells), free, next, first, image, pages, limit, input, out, outn}
      +Sm = VM.StripCells(cells)
      +g = U32.to_nat(next)
      +t : Bk.Term = Bk.Term.Tup{qt, a, b}
      +etg0 : {Hp.Tg(Sm, c) == 10 : U32} = Equal.trans(U32, Hp.Tg(Sm, c), Hp.Tg(cells, c), 10, VM.vm.strip_tg(cells, c), etg)
      +r2 = UP.up.cl_kid_held_rc.aux(g, x, S0, L, c, t, 2n, a, 0n, {==}, e0, hrc0, hall0, etg0, {==}, {==}, {==}, {==}, {==})
      +r3 = UP.up.cl_kid_held_rc.aux(g, x, S0, L, c, t, 3n, b, 0n, {==}, e0, hrc0, hall0, etg0, {==}, {==}, {==}, {==}, {==})
      +r2b : {Hp.V.Held(x, S0, L, Hp.Fd(2n, cells, c), 0n, a) && Hp.V.rc(g, Sm, Hp.Fd(2n, cells, c), 0n) &&
        Hp.V.all.in(Hp.V.cells(g, Sm, Hp.Fd(2n, cells, c)), x, S0, L) == True{} : Bool} = (%VM.vm.strip_fd2(cells, c) : {Hp.V.Held(x, S0, L, _, 0n, a) && Hp.V.rc(g, Sm, _, 0n) &&
        Hp.V.all.in(Hp.V.cells(g, Sm, _), x, S0, L) == True{} : Bool}; r2)
      +hnr : {U32.is_eq(Hp.Tg(cells, c), Mc.T.ref()) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(cells, c), 10, etg) : {U32.is_eq(_, Mc.T.ref()) == False{} : Bool}; {==})
      +hnf : {U32.is_eq(Hp.Tg(cells, c), Mc.K.free()) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(cells, c), 10, etg) : {U32.is_eq(_, Mc.K.free()) == False{} : Bool}; {==})
      +r3b : {Hp.V.Held(x, S0, L, Hp.Fd(3n, cells, c), 0n, b) && Hp.V.rc(g, Sm, Hp.Fd(3n, cells, c), 0n) &&
        Hp.V.all.in(Hp.V.cells(g, Sm, Hp.Fd(3n, cells, c)), x, S0, L) == True{} : Bool} = (%VM.vm.strip_fd3_non_ref(cells, c, hnr, hnf) : {Hp.V.Held(x, S0, L, _, 0n, b) && Hp.V.rc(g, Sm, _, 0n) &&
        Hp.V.all.in(Hp.V.cells(g, Sm, _), x, S0, L) == True{} : Bool}; r3)
      +hck = Hp.view.chk(g, x, Sm, c, 0n, t, e0)
      +c1 = Bool.not(Hp.Fl(Sm, c, Mc.F.build()))
      +c2 = Hp.V.beq(Hp.Fl(Sm, c, Mc.F.data()), El.Term.is_data(t))
      +c3 = Bool.not(Hp.Fl(Sm, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
      +c4 = Bool.not(U32.is_eq(Hp.Tg(Sm, c), Mc.T.con())) || Hp.Fl(Sm, c, Mc.F.value())
      +c5 = Hp.V.q.ok(Hp.Qn(Sm, c), t)
      +c6 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(Sm, c)), Hp.Fd(2n, Sm, c), Hp.Fd(3n, Sm, c), 0n, t)
      +c7 = Hp.V.fv.ok(Sm, c)
      +c8 = Hp.V.st.ok(Sm, c)
      +k7 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, hck)
      +k6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, k7)
      +k5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, k6)
      +hq5 = K.bool.and_r(c1 && c2 && c3 && c4, c5, k5)
      +hq : {U32.is_eq(Hp.Qn(cells, c), Mc.Img.quan(qt)) == True{} : Bool} =
        (%VM.vm.strip_qn(cells, c) : {U32.is_eq(_, Mc.Img.quan(qt)) == True{} : Bool}; hq5)
      k(qt, a, b, {==}, hq,
        tg3p.kid_back(x, meta, regs, cells, free, next, first, image, pages, limit, input, out, outn, L, Hp.Fd(2n, cells, c), a, rm, r2b),
        tg3p.kid_back(x, meta, regs, cells, free, next, first, image, pages, limit, input, out, outn, L, Hp.Fd(3n, cells, c), b, rm, r3b))
    case Bk.Term.Var{+z0}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.Var{z0}), et10, {==})
    case Bk.Term.Ref{+z0}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.Ref{z0}), et10, {==})
    case Bk.Term.Ann{+z0, +z1}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.Ann{z0, z1}), et10, {==})
    case Bk.Term.Let{+z0, +z1, +z2}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.Let{z0, z1, z2}), et10, {==})
    case Bk.Term.Typ{+z0}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.Typ{z0}), et10, {==})
    case Bk.Term.Min{+z0, +z1}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.Min{z0, z1}), et10, {==})
    case Bk.Term.All{+z0, +z1, +z2}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.All{z0, z1, z2}), et10, {==})
    case Bk.Term.Lam{+z0, +z1}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.Lam{z0, z1}), et10, {==})
    case Bk.Term.App{+z0, +z1, +z2}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.App{z0, z1, z2}), et10, {==})
    case Bk.Term.Sig{+z0, +z1, +z2}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.Sig{z0, z1, z2}), et10, {==})
    case Bk.Term.Prj{+z0}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.Prj{z0}), et10, {==})
    case Bk.Term.Enu{+z0}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.Enu{z0}), et10, {==})
    case Bk.Term.Lab{+z0}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.Lab{z0}), et10, {==})
    case Bk.Term.Mat{+z0, +z1, +z2}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.Mat{z0, z1, z2}), et10, {==})
    case Bk.Term.Efq{}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.Efq{}), et10, {==})
    case Bk.Term.Eql{+z0, +z1, +z2}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.Eql{z0, z1, z2}), et10, {==})
    case Bk.Term.Rfl{}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.Rfl{}), et10, {==})
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      tg3p.tag_ne(G, 10, Hp.V.tag(Bk.Term.Rwt{z0, z1, z2}), et10, {==})

# the fields of a held cell whose tag is T.tup: the term is a Tup of the cell's quantity,
# and each field cell holds its part
def tg3p.tup_kids(+x: Hp.Cx, +meta: Mc.Img.Trie, st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +v: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta), +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hh: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(st), c) == 10 : U32},
  -G: Type,
  k: @+qt: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> @+ev: {v == Bk.Term.Tup{qt, a, b} : Bk.Term} ->
    @+eq: {U32.is_eq(Hp.Qn(Lg.St.cells(st), c), Mc.Img.quan(qt)) == True{} : Bool} ->
    @+h2: {Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), c)) &&
      SS.V.held.at(x, meta, st, Hp.Fd(2n, Lg.St.cells(st), c), 0n, a) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool} ->
    @+h3: {Hp.V.in(x, st, L, Hp.Fd(3n, Lg.St.cells(st), c)) &&
      SS.V.held.at(x, meta, st, Hp.Fd(3n, Lg.St.cells(st), c), 0n, b) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool} -> G
) -> G:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      +S0 : Cr.Cir.State = Cr.Cir.State{regs, VM.StripCells(cells), free, next, first, image, pages, limit, input, out, outn}
      +Sm = VM.StripCells(cells)
      +g = U32.to_nat(next)
      +h1 = K.bool.and_l(Hp.V.is(SS.V.tm(g, x, meta, cells, c, 0n), v), Hp.V.rc(g, cells, c, 0n), hh)
      +h1r = K.bool.and_r(Hp.V.is(SS.V.tm(g, x, meta, cells, c, 0n), v), Hp.V.rc(g, cells, c, 0n), hh)
      +is0 = VM.vm.v_tm.to_strip_is(g, x, meta, cells, c, 0n, v, mp, h1)
      +e0 = UP.up.v_is_some(Hp.V.tm(g, x, Sm, c, 0n), v, is0)
      +etg0 : {Hp.Tg(Sm, c) == 10 : U32} = Equal.trans(U32, Hp.Tg(Sm, c), Hp.Tg(cells, c), 10, VM.vm.strip_tg(cells, c), etg)
      +etag = Hp.view.tag(g, x, Sm, c, 0n, v, e0)
      +et10 : {10 == Hp.V.tag(v) : U32} = (%etg0 : {Hp.V.tag.of(_) == Hp.V.tag(v) : U32}; etag)
      +hrc0 : {Hp.V.rc(g, Sm, c, 0n) == True{} : Bool} =
        Equal.trans(Bool, Hp.V.rc(g, Sm, c, 0n), Hp.V.rc(g, cells, c, 0n), True{}, VM.vm.strip_v_rc(g, cells, c, 0n), h1r)
      +hall1 : {Hp.V.all.in(Hp.V.cells(g, cells, c), x, S0, L) == True{} : Bool} =
        Equal.trans(Bool, Hp.V.all.in(Hp.V.cells(g, cells, c), x, S0, L), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), True{},
          VM.vm.strip_v_all_in(Hp.V.cells(g, cells, c), x, regs, S, L), hall)
      +hall0 : {Hp.V.all.in(Hp.V.cells(g, Sm, c), x, S0, L) == True{} : Bool} =
        (%Equal.sym(List<&2, U32>, Hp.V.cells(g, Sm, c), Hp.V.cells(g, cells, c), VM.vm.strip_v_cells(g, cells, c)) :
          {Hp.V.all.in(_, x, S0, L) == True{} : Bool}; hall1)
      tg3p.tup_kids.go(x, meta, regs, cells, free, next, first, image, pages, limit, input, out, outn, L, c, v, rm, et10, e0, hrc0, hall0, etg, G, k)

# =============================================================================
# TreePost across a register set past the params
# =============================================================================

def tg3p.post_set.of(st: Cr.Cir.State, code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +ul: Bool, +loop_in: Bool, +r: Nat, +v: U32, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +st2: Cr.Cir.State,
  +hlen: {Nat.is_le(List.length(&2, El.Arg, p_args), r) == True{} : Bool},
  h: ST.TreePost.of(code_n, x, meta, nregs, sk, ar, qm, ul, loop_in, Lg.St.set(st, r, v), p_args, rs_caller, sp, fs, bd, st2)) ->
  ST.TreePost.of(code_n, x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      match code_n:
        case 0n:
          (+L2, p1) = h
          (+pa2, p2) = p1
          (+hb, rel) = p2
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +P = ul && U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1) && SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), pa2) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, pa2) && SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, pa2), rs_caller), sp, fs, [])
          +M1 = SS.MemOk(x, Lg.St.set(S, r, v), st2, L2, bd)
          +hb2 : {P && SS.MemOk(x, S, st2, L2, bd) == True{} : Bool} = K.bool.and_i(P, SS.MemOk(x, S, st2, L2, bd), K.bool.and_l(P, M1, hb),
            ST.st.memok_set_l(x, S, r, v, st2, L2, bd, K.bool.and_r(P, M1, hb)))
          (L2, (pa2, (hb2, rel)))
        case 1n:
          (+L2, p1) = h
          (+vv, p2) = p1
          (+hb, rel) = p2
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +P = U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, vv}, rs_caller}, sp, fs, []) && El.Eval.vals(Hp.Cx.ds(x), vv, False{})
          +M1 = SS.MemOk(x, Lg.St.set(S, r, v), st2, L2, bd)
          +hb2 : {P && SS.MemOk(x, S, st2, L2, bd) == True{} : Bool} = K.bool.and_i(P, SS.MemOk(x, S, st2, L2, bd), K.bool.and_l(P, M1, hb),
            ST.st.memok_set_l(x, S, r, v, st2, L2, bd, K.bool.and_r(P, M1, hb)))
          (L2, (vv, (hb2, rel)))
        case 2n:
          (+L2, p1) = h
          (+u, p2) = p1
          (+hb, rel) = p2
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +P = U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, [])
          +M1 = SS.MemOk(x, Lg.St.set(S, r, v), st2, L2, bd)
          +hb2 : {P && SS.MemOk(x, S, st2, L2, bd) == True{} : Bool} = K.bool.and_i(P, SS.MemOk(x, S, st2, L2, bd), K.bool.and_l(P, M1, hb),
            ST.st.memok_set_l(x, S, r, v, st2, L2, bd, K.bool.and_r(P, M1, hb)))
          (L2, (u, (hb2, rel)))
        case 3n:
          (+L2, p1) = h
          (+hb, rel) = p1
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +P = U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, [])
          +M1 = SS.MemOk(x, Lg.St.set(S, r, v), st2, L2, bd)
          +hb2 : {P && SS.MemOk(x, S, st2, L2, bd) == True{} : Bool} = K.bool.and_i(P, SS.MemOk(x, S, st2, L2, bd), K.bool.and_l(P, M1, hb),
            ST.st.memok_set_l(x, S, r, v, st2, L2, bd, K.bool.and_r(P, M1, hb)))
          (L2, (hb2, rel))
        case 4n:
          (+L2, +hb0) = h
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +ep = SE.se.prts.set_miss(p_args, 0n, r, v, S, hlen)
          +P = Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(S, p_args), rs_caller), sp, fs, [])
          +M1 = SS.MemOk(x, Lg.St.set(S, r, v), st2, L2, bd)
          +hb : {P && M1 == True{} : Bool} = (%ep : {Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
              SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) && M1 == True{} : Bool}; hb0)
          +hb2 : {P && SS.MemOk(x, S, st2, L2, bd) == True{} : Bool} = K.bool.and_i(P, SS.MemOk(x, S, st2, L2, bd), K.bool.and_l(P, M1, hb),
            ST.st.memok_set_l(x, S, r, v, st2, L2, bd, K.bool.and_r(P, M1, hb)))
          (L2, hb2)
        case 5n+_:
          h

# TreePost across a register set at r >= |p_args| (the code result reads only st2 and the param regs of st)
def tg3p.post_set(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +ul: Bool, +loop_in: Bool, st: Cr.Cir.State, +r: Nat, +v: U32, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +st2: Cr.Cir.State,
  +hlen: {Nat.is_le(List.length(&2, El.Arg, p_args), r) == True{} : Bool},
  h: ST.TreePost(x, meta, nregs, sk, ar, qm, ul, loop_in, Lg.St.set(st, r, v), p_args, rs_caller, sp, fs, bd, st2)) ->
  ST.TreePost(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      (+hs, hof) = h
      (hs, tg3p.post_set.of(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, sk, ar, qm, ul, loop_in, r, v, p_args,
        rs_caller, sp, fs, bd, st2, hlen, hof))

# =============================================================================
# A node's Pre across a register set at a fresh register k >= nr
# =============================================================================

# k is not a register below nr
def tg3p.erv_ne(+ar: Nat, +nr: Nat, +k: Nat, +r: Nat,
  +ha: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hk: {Nat.is_le(nr, k) == True{} : Bool},
  +h: {SS.EnvRegValid(ar, nr, r) == True{} : Bool}) -> {Nat.is_eq(k, r) == False{} : Bool}:
  SE.se.nat_ne_gt(k, r, SE.se.nat_lt_of_succ_le(r, k,
    SE.se.nat_le_trans(1n+r, nr, k, SE.se.nat_succ_le_of_lt(r, nr, SE.se.env_reg_lt(ar, nr, r, h, ha)), hk)))

# EnvOk across the set, nr up to nr2
def tg3p.env_set(es: List<&2, SS.EnvItem>, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +nr2: Nat,
  st: Cr.Cir.State, +L: List<&2, U32>, +k: Nat, +w: U32,
  +ha: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hk: {Nat.is_le(nr, k) == True{} : Bool},
  +hle: {Nat.is_le(nr, nr2) == True{} : Bool},
  +he: {SS.EnvOk(x, meta, ar, nr, st, L, es) == True{} : Bool}) ->
  {SS.EnvOk(x, meta, ar, nr2, Lg.St.set(st, k, w), L, es) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{+r, live, +t}, +rest}:
      match st:
        case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +S1 : Cr.Cir.State = Cr.Cir.State{List.set(&2, U32, regs, k, w), cells, free, next, first, image, pages, limit, input, out, outn}
          +g = U32.to_nat(next)
          +c = Lg.St.reg(S, r)
          +c1 = Lg.St.reg(S1, r)
          +A = SS.EnvRegValid(ar, nr, r)
          +A2 = SS.EnvRegValid(ar, nr2, r)
          +B = Hp.V.in(x, S, L, c)
          +C = SS.V.held.at(x, meta, S, c, 0n, t)
          +D = Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L)
          +E = Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
          +F = SS.EnvOk(x, meta, ar, nr, S, L, rest)
          +hA = K.bool.and_l(A, B, K.bool.and_l(A && B, C, K.bool.and_l(A && B && C, D, K.bool.and_l(A && B && C && D, E, K.bool.and_l(A && B && C && D && E, F, he)))))
          +hF = K.bool.and_r(A && B && C && D && E, F, he)
          +h5 = K.bool.and_l(A && B && C && D && E, F, he)
          +hne = tg3p.erv_ne(ar, nr, k, r, ha, hk, hA)
          +ereg : {c1 == c : U32} = SE.se.tr.st_set_reg_miss(S, k, r, w, hne)
          +h51 : {A && Hp.V.in(x, S1, L, c1) && SS.V.held.at(x, meta, S1, c1, 0n, t) &&
              Hp.V.all.in(Hp.V.cells(g, cells, c1), x, S1, L) && E == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ereg) : {A && Hp.V.in(x, S1, L, _) && SS.V.held.at(x, meta, S1, _, 0n, t) &&
              Hp.V.all.in(Hp.V.cells(g, cells, _), x, S1, L) && E == True{} : Bool}; h5)
          +h52 : {True{} && Hp.V.in(x, S1, L, c1) && SS.V.held.at(x, meta, S1, c1, 0n, t) &&
              Hp.V.all.in(Hp.V.cells(g, cells, c1), x, S1, L) && E == True{} : Bool} =
            (%hA : {_ && Hp.V.in(x, S1, L, c1) && SS.V.held.at(x, meta, S1, c1, 0n, t) &&
              Hp.V.all.in(Hp.V.cells(g, cells, c1), x, S1, L) && E == True{} : Bool}; h51)
          +hA2 : {A2 == True{} : Bool} = SE.se.erv.weaken(ar, nr, nr2, r, hle, hA)
          +h53 : {A2 && Hp.V.in(x, S1, L, c1) && SS.V.held.at(x, meta, S1, c1, 0n, t) &&
              Hp.V.all.in(Hp.V.cells(g, cells, c1), x, S1, L) && E == True{} : Bool} =
            (%Equal.sym(Bool, A2, True{}, hA2) : {_ && Hp.V.in(x, S1, L, c1) && SS.V.held.at(x, meta, S1, c1, 0n, t) &&
              Hp.V.all.in(Hp.V.cells(g, cells, c1), x, S1, L) && E == True{} : Bool}; h52)
          K.bool.and_i(A2 && Hp.V.in(x, S1, L, c1) && SS.V.held.at(x, meta, S1, c1, 0n, t) &&
              Hp.V.all.in(Hp.V.cells(g, cells, c1), x, S1, L) && E, SS.EnvOk(x, meta, ar, nr2, S1, L, rest),
            h53, tg3p.env_set(rest, x, meta, ar, nr, nr2, S, L, k, w, ha, hk, hle, hF))

def tg3p.zz_vin(+x: Hp.Cx, s: Cr.Cir.State, +k: Nat, +w: U32, +L: List<&2, U32>, +c: U32,
  +h: {Hp.V.in(x, s, L, c) == True{} : Bool}) -> {Hp.V.in(x, Lg.St.set(s, k, w), L, c) == True{} : Bool}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def tg3p.zz_held(+x: Hp.Cx, +meta: Mc.Img.Trie, s: Cr.Cir.State, +k: Nat, +w: U32, +c: U32, +t: Bk.Term,
  +h: {SS.V.held.at(x, meta, s, c, 0n, t) == True{} : Bool}) -> {SS.V.held.at(x, meta, Lg.St.set(s, k, w), c, 0n, t) == True{} : Bool}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def tg3p.zz_mem(+x: Hp.Cx, s: Cr.Cir.State, +k: Nat, +w: U32, +st2: Cr.Cir.State, +L: List<&2, U32>, +bd: SS.Bound,
  +h: {SS.MemOk(x, s, st2, L, bd) == True{} : Bool}) -> {SS.MemOk(x, Lg.St.set(s, k, w), st2, L, bd) == True{} : Bool}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h
