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
import ./sem_bit_root.bend as SBR
import ./sem_tree_g3.bend as G3
import ./sem_tree_g5s.bend as SG
import ./sem_tree_eval.bend as STE
import ../Machine/routines/prims.bend as RP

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
          (+L2, hb00) = h
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +ep = SE.se.prts.set_miss(p_args, 0n, r, v, S, hlen)
          +A = Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar)))
          +C1 = SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(Lg.St.set(S, r, v), p_args), rs_caller), sp, fs, [])
          +C0 = SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(S, p_args), rs_caller), sp, fs, [])
          +M1 = SS.MemOk(x, Lg.St.set(S, r, v), st2, L2, bd)
          +M0 = SS.MemOk(x, S, st2, L2, bd)
          +hb0 : {A && C1 && M1 == True{} : Bool} = hb00
          +hA = K.bool.and_l(A, C1, K.bool.and_l(A && C1, M1, hb0))
          +hC1 = K.bool.and_r(A, C1, K.bool.and_l(A && C1, M1, hb0))
          +hM1 = K.bool.and_r(A && C1, M1, hb0)
          +hC0 : {C0 == True{} : Bool} = (%ep : {SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) == True{} : Bool}; hC1)
          (L2, K.bool.and_i(A && C0, M0, K.bool.and_i(A, C0, hA, hC0), ST.st.memok_set_l(x, S, r, v, st2, L2, bd, hM1)))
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

# all.in, con_tail, con_pair across a register set
def tg3p.allin_set(s: Cr.Cir.State, ps: List<&2, U32>, +x: Hp.Cx, +k: Nat, +w: U32, +L: List<&2, U32>,
  +h: {Hp.V.all.in(ps, x, s, L) == True{} : Bool}) -> {Hp.V.all.in(ps, x, Lg.St.set(s, k, w), L) == True{} : Bool}:
  match s:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      match ps:
        case Nil{}:
          {==}
        case Con{+p, +rest}:
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          K.bool.and_i(Hp.V.in(x, Lg.St.set(S, k, w), L, p), Hp.V.all.in(rest, x, Lg.St.set(S, k, w), L),
            K.bool.and_l(Hp.V.in(x, S, L, p), Hp.V.all.in(rest, x, S, L), h),
            tg3p.allin_set(S, rest, x, k, w, L, K.bool.and_r(Hp.V.in(x, S, L, p), Hp.V.all.in(rest, x, S, L), h)))

def tg3p.ctail_set(s: Cr.Cir.State, m: Maybe<&2, Bk.Term>, +ds: List<&2, Bk.Def>, +c: U32, +v: Bk.Term, +k: Nat, +w: U32,
  +h: {SS.ScrutValOk.con_tail(m, ds, s, c, v) == True{} : Bool}) ->
  {SS.ScrutValOk.con_tail(m, ds, Lg.St.set(s, k, w), c, v) == True{} : Bool}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      match m:
        case Some{_}:
          h
        case None{}:
          h

def tg3p.cpair_set(s: Cr.Cir.State, mh: Maybe<&2, Bk.Term>, mt: Maybe<&2, Bk.Term>, +ds: List<&2, Bk.Def>, +ch: U32, +ct: U32,
  +v: Bk.Term, +k: Nat, +w: U32,
  +h: {SS.ScrutValOk.con_pair(mh, mt, ds, s, ch, ct, v) == True{} : Bool}) ->
  {SS.ScrutValOk.con_pair(mh, mt, ds, Lg.St.set(s, k, w), ch, ct, v) == True{} : Bool}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      match mh mt:
        case Some{_} Some{_}:
          h
        case Some{_} None{}:
          h
        case None{} Some{_}:
          h
        case None{} None{}:
          h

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
    case Con{SS.EnvItem{+r, +live, +t}, +rest}:
      match st:
        case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +g = U32.to_nat(next)
          +c = Lg.St.reg(S, r)
          +c1 = Lg.St.reg(Lg.St.set(S, k, w), r)
          +hF = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && SS.V.held.at(x, meta, S, c, 0n, t) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L) && (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), SS.EnvOk(x, meta, ar, nr, S, L, rest), he)
          +h : {SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && SS.V.held.at(x, meta, S, c, 0n, t) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L) && (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) == True{} : Bool} = K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && SS.V.held.at(x, meta, S, c, 0n, t) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L) && (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), SS.EnvOk(x, meta, ar, nr, S, L, rest), he)
          +hA0 : {SS.EnvRegValid(ar, nr, r) == True{} : Bool} = K.bool.and_l(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, S, L, c), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c), SS.V.held.at(x, meta, S, c, 0n, t), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && SS.V.held.at(x, meta, S, c, 0n, t), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && SS.V.held.at(x, meta, S, c, 0n, t) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), h))))
          +hn0 = tg3p.erv_ne(ar, nr, k, r, ha, hk, hA0)
          +ec : {c1 == c : U32} = SE.se.tr.st_set_reg_miss(S, k, r, w, hn0)
          +q0 : {SS.EnvRegValid(ar, nr2, r) == True{} : Bool} = SE.se.erv.weaken(ar, nr, nr2, r, hle, hA0)
          +p1 : {Hp.V.in(x, S, L, c) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, S, L, c), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c), SS.V.held.at(x, meta, S, c, 0n, t), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && SS.V.held.at(x, meta, S, c, 0n, t), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && SS.V.held.at(x, meta, S, c, 0n, t) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), h))))
          +q1_0 : {Hp.V.in(x, Lg.St.set(S, k, w), L, c1) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {Hp.V.in(x, Lg.St.set(S, k, w), L, _) == True{} : Bool}; p1)
          +q1 = q1_0
          +p2 : {SS.V.held.at(x, meta, S, c, 0n, t) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c), SS.V.held.at(x, meta, S, c, 0n, t), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && SS.V.held.at(x, meta, S, c, 0n, t), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && SS.V.held.at(x, meta, S, c, 0n, t) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), h)))
          +q2_0 : {SS.V.held.at(x, meta, Lg.St.set(S, k, w), c1, 0n, t) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {SS.V.held.at(x, meta, Lg.St.set(S, k, w), _, 0n, t) == True{} : Bool}; p2)
          +q2 = q2_0
          +p3 : {Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && SS.V.held.at(x, meta, S, c, 0n, t), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && SS.V.held.at(x, meta, S, c, 0n, t) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), h))
          +a3 = tg3p.allin_set(S, Hp.V.cells(g, cells, c), x, k, w, L, p3)
          +q3_0 : {Hp.V.all.in(Hp.V.cells(g, cells, c1), x, Lg.St.set(S, k, w), L) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {Hp.V.all.in(Hp.V.cells(g, cells, _), x, Lg.St.set(S, k, w), L) == True{} : Bool}; a3)
          +q3 = q3_0
          +p4 : {(Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && SS.V.held.at(x, meta, S, c, 0n, t) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), h)
          +q4_x : {(Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) == True{} : Bool} = p4
          +q4 = q4_x
          K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && SS.V.held.at(x, meta, Lg.St.set(S, k, w), c1, 0n, t) && Hp.V.all.in(Hp.V.cells(g, cells, c1), x, Lg.St.set(S, k, w), L) && (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), SS.EnvOk(x, meta, ar, nr2, Lg.St.set(S, k, w), L, rest), K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && SS.V.held.at(x, meta, Lg.St.set(S, k, w), c1, 0n, t) && Hp.V.all.in(Hp.V.cells(g, cells, c1), x, Lg.St.set(S, k, w), L), (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && SS.V.held.at(x, meta, Lg.St.set(S, k, w), c1, 0n, t), Hp.V.all.in(Hp.V.cells(g, cells, c1), x, Lg.St.set(S, k, w), L), K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1), SS.V.held.at(x, meta, Lg.St.set(S, k, w), c1, 0n, t), K.bool.and_i(SS.EnvRegValid(ar, nr2, r), Hp.V.in(x, Lg.St.set(S, k, w), L, c1), q0, q1), q2), q3), q4), tg3p.env_set(rest, x, meta, ar, nr, nr2, S, L, k, w, ha, hk, hle, hF))

# one scrutinee's ScOk across the set, nr up to nr2
def tg3p.sc_set(s: Cg.Cg.Scrut, +q: Bk.Quan, +v: Bk.Term, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +nr2: Nat,
  st: Cr.Cir.State, +L: List<&2, U32>, +k: Nat, +w: U32,
  +ha: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hk: {Nat.is_le(nr, k) == True{} : Bool},
  +hle: {Nat.is_le(nr, nr2) == True{} : Bool},
  +h: {STM.stm.ScOk(x, meta, ar, nr, st, L, s, q, v) == True{} : Bool}) ->
  {STM.stm.ScOk(x, meta, ar, nr2, Lg.St.set(st, k, w), L, s, q, v) == True{} : Bool}:
  match s:
    case Cg.Cg.Scrut.cell{+r}:
      match st:
        case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +g = U32.to_nat(next)
          +c = Lg.St.reg(S, r)
          +c1 = Lg.St.reg(Lg.St.set(S, k, w), r)
          +hA0 : {SS.EnvRegValid(ar, nr, r) == True{} : Bool} = K.bool.and_l(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, S, L, c), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c), SS.V.held.at(x, meta, S, c, 0n, v), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && SS.V.held.at(x, meta, S, c, 0n, v), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), h)))
          +hn0 = tg3p.erv_ne(ar, nr, k, r, ha, hk, hA0)
          +ec : {c1 == c : U32} = SE.se.tr.st_set_reg_miss(S, k, r, w, hn0)
          +q0 : {SS.EnvRegValid(ar, nr2, r) == True{} : Bool} = SE.se.erv.weaken(ar, nr, nr2, r, hle, hA0)
          +p1 : {Hp.V.in(x, S, L, c) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, S, L, c), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c), SS.V.held.at(x, meta, S, c, 0n, v), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && SS.V.held.at(x, meta, S, c, 0n, v), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), h)))
          +q1_0 : {Hp.V.in(x, Lg.St.set(S, k, w), L, c1) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {Hp.V.in(x, Lg.St.set(S, k, w), L, _) == True{} : Bool}; p1)
          +q1 = q1_0
          +p2 : {SS.V.held.at(x, meta, S, c, 0n, v) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c), SS.V.held.at(x, meta, S, c, 0n, v), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && SS.V.held.at(x, meta, S, c, 0n, v), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), h))
          +q2_0 : {SS.V.held.at(x, meta, Lg.St.set(S, k, w), c1, 0n, v) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {SS.V.held.at(x, meta, Lg.St.set(S, k, w), _, 0n, v) == True{} : Bool}; p2)
          +q2 = q2_0
          +p3 : {Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && SS.V.held.at(x, meta, S, c, 0n, v), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), h)
          +a3 = tg3p.allin_set(S, Hp.V.cells(g, cells, c), x, k, w, L, p3)
          +q3_0 : {Hp.V.all.in(Hp.V.cells(g, cells, c1), x, Lg.St.set(S, k, w), L) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {Hp.V.all.in(Hp.V.cells(g, cells, _), x, Lg.St.set(S, k, w), L) == True{} : Bool}; a3)
          +q3 = q3_0
          K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && SS.V.held.at(x, meta, Lg.St.set(S, k, w), c1, 0n, v), Hp.V.all.in(Hp.V.cells(g, cells, c1), x, Lg.St.set(S, k, w), L), K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1), SS.V.held.at(x, meta, Lg.St.set(S, k, w), c1, 0n, v), K.bool.and_i(SS.EnvRegValid(ar, nr2, r), Hp.V.in(x, Lg.St.set(S, k, w), L, c1), q0, q1), q2), q3)
    case Cg.Cg.Scrut.unit{}:
      h
    case Cg.Cg.Scrut.nat_rem{+r, +sub}:
      match st:
        case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +g = U32.to_nat(next)
          +c = Lg.St.reg(S, r)
          +c1 = Lg.St.reg(Lg.St.set(S, k, w), r)
          +hA0 : {SS.EnvRegValid(ar, nr, r) == True{} : Bool} = K.bool.and_l(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, S, L, c), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c), U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()), U32.is_le(sub, Hp.Fd(2n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))), El.Quan.live(q), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))) && El.Quan.live(q), SS.V.held.at(x, meta, S, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))) && El.Quan.live(q) && SS.V.held.at(x, meta, S, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c)))), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), h)))))))
          +hn0 = tg3p.erv_ne(ar, nr, k, r, ha, hk, hA0)
          +ec : {c1 == c : U32} = SE.se.tr.st_set_reg_miss(S, k, r, w, hn0)
          +q0 : {SS.EnvRegValid(ar, nr2, r) == True{} : Bool} = SE.se.erv.weaken(ar, nr, nr2, r, hle, hA0)
          +p1 : {Hp.V.in(x, S, L, c) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, S, L, c), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c), U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()), U32.is_le(sub, Hp.Fd(2n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))), El.Quan.live(q), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))) && El.Quan.live(q), SS.V.held.at(x, meta, S, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))) && El.Quan.live(q) && SS.V.held.at(x, meta, S, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c)))), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), h)))))))
          +q1_0 : {Hp.V.in(x, Lg.St.set(S, k, w), L, c1) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {Hp.V.in(x, Lg.St.set(S, k, w), L, _) == True{} : Bool}; p1)
          +q1 = q1_0
          +p2 : {U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c), U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()), U32.is_le(sub, Hp.Fd(2n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))), El.Quan.live(q), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))) && El.Quan.live(q), SS.V.held.at(x, meta, S, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))) && El.Quan.live(q) && SS.V.held.at(x, meta, S, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c)))), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), h))))))
          +q2_0 : {U32.is_eq(Hp.Tg(cells, c1), Mc.T.nat()) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {U32.is_eq(Hp.Tg(cells, _), Mc.T.nat()) == True{} : Bool}; p2)
          +q2 = q2_0
          +p3 : {U32.is_le(sub, Hp.Fd(2n, cells, c)) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()), U32.is_le(sub, Hp.Fd(2n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))), El.Quan.live(q), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))) && El.Quan.live(q), SS.V.held.at(x, meta, S, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))) && El.Quan.live(q) && SS.V.held.at(x, meta, S, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c)))), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), h)))))
          +q3_0 : {U32.is_le(sub, Hp.Fd(2n, cells, c1)) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {U32.is_le(sub, Hp.Fd(2n, cells, _)) == True{} : Bool}; p3)
          +q3 = q3_0
          +p4 : {C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))), El.Quan.live(q), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))) && El.Quan.live(q), SS.V.held.at(x, meta, S, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))) && El.Quan.live(q) && SS.V.held.at(x, meta, S, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c)))), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), h))))
          +q4_0 : {C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c1), sub)))) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, _), sub)))) == True{} : Bool}; p4)
          +q4 = q4_0
          +p5 : {El.Quan.live(q) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))), El.Quan.live(q), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))) && El.Quan.live(q), SS.V.held.at(x, meta, S, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))) && El.Quan.live(q) && SS.V.held.at(x, meta, S, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c)))), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), h)))
          +q5_x : {El.Quan.live(q) == True{} : Bool} = p5
          +q5 = q5_x
          +p6 : {SS.V.held.at(x, meta, S, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c)))) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))) && El.Quan.live(q), SS.V.held.at(x, meta, S, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))) && El.Quan.live(q) && SS.V.held.at(x, meta, S, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c)))), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), h))
          +q6_0 : {SS.V.held.at(x, meta, Lg.St.set(S, k, w), c1, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c1)))) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {SS.V.held.at(x, meta, Lg.St.set(S, k, w), _, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, _)))) == True{} : Bool}; p6)
          +q6 = q6_0
          +p7 : {Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))) && El.Quan.live(q) && SS.V.held.at(x, meta, S, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c)))), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), h)
          +a7 = tg3p.allin_set(S, Hp.V.cells(g, cells, c), x, k, w, L, p7)
          +q7_0 : {Hp.V.all.in(Hp.V.cells(g, cells, c1), x, Lg.St.set(S, k, w), L) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {Hp.V.all.in(Hp.V.cells(g, cells, _), x, Lg.St.set(S, k, w), L) == True{} : Bool}; a7)
          +q7 = q7_0
          K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && U32.is_eq(Hp.Tg(cells, c1), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c1)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c1), sub)))) && El.Quan.live(q) && SS.V.held.at(x, meta, Lg.St.set(S, k, w), c1, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c1)))), Hp.V.all.in(Hp.V.cells(g, cells, c1), x, Lg.St.set(S, k, w), L), K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && U32.is_eq(Hp.Tg(cells, c1), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c1)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c1), sub)))) && El.Quan.live(q), SS.V.held.at(x, meta, Lg.St.set(S, k, w), c1, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c1)))), K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && U32.is_eq(Hp.Tg(cells, c1), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c1)) && C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c1), sub)))), El.Quan.live(q), K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && U32.is_eq(Hp.Tg(cells, c1), Mc.T.nat()) && U32.is_le(sub, Hp.Fd(2n, cells, c1)), C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c1), sub)))), K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && U32.is_eq(Hp.Tg(cells, c1), Mc.T.nat()), U32.is_le(sub, Hp.Fd(2n, cells, c1)), K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1), U32.is_eq(Hp.Tg(cells, c1), Mc.T.nat()), K.bool.and_i(SS.EnvRegValid(ar, nr2, r), Hp.V.in(x, Lg.St.set(S, k, w), L, c1), q0, q1), q2), q3), q4), q5), q6), q7)
    case Cg.Cg.Scrut.con_tail{+rt}:
      match st:
        case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +g = U32.to_nat(next)
          +c = Lg.St.reg(S, rt)
          +c1 = Lg.St.reg(Lg.St.set(S, k, w), rt)
          +hA0 : {SS.EnvRegValid(ar, nr, rt) == True{} : Bool} = K.bool.and_l(SS.EnvRegValid(ar, nr, rt), Hp.V.in(x, S, L, c), K.bool.and_l(SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, c), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, c) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), SS.ScrutValOk.con_tail(SS.V.at(x, meta, S, c, 0n), Hp.Cx.ds(x), S, c, v), K.bool.and_l(SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, c) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L) && SS.ScrutValOk.con_tail(SS.V.at(x, meta, S, c, 0n), Hp.Cx.ds(x), S, c, v), El.Quan.live(q), h))))
          +hn0 = tg3p.erv_ne(ar, nr, k, rt, ha, hk, hA0)
          +ec : {c1 == c : U32} = SE.se.tr.st_set_reg_miss(S, k, rt, w, hn0)
          +q0 : {SS.EnvRegValid(ar, nr2, rt) == True{} : Bool} = SE.se.erv.weaken(ar, nr, nr2, rt, hle, hA0)
          +p1 : {Hp.V.in(x, S, L, c) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, rt), Hp.V.in(x, S, L, c), K.bool.and_l(SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, c), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, c) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), SS.ScrutValOk.con_tail(SS.V.at(x, meta, S, c, 0n), Hp.Cx.ds(x), S, c, v), K.bool.and_l(SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, c) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L) && SS.ScrutValOk.con_tail(SS.V.at(x, meta, S, c, 0n), Hp.Cx.ds(x), S, c, v), El.Quan.live(q), h))))
          +q1_0 : {Hp.V.in(x, Lg.St.set(S, k, w), L, c1) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {Hp.V.in(x, Lg.St.set(S, k, w), L, _) == True{} : Bool}; p1)
          +q1 = q1_0
          +p2 : {Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, c), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, c) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), SS.ScrutValOk.con_tail(SS.V.at(x, meta, S, c, 0n), Hp.Cx.ds(x), S, c, v), K.bool.and_l(SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, c) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L) && SS.ScrutValOk.con_tail(SS.V.at(x, meta, S, c, 0n), Hp.Cx.ds(x), S, c, v), El.Quan.live(q), h)))
          +a2 = tg3p.allin_set(S, Hp.V.cells(g, cells, c), x, k, w, L, p2)
          +q2_0 : {Hp.V.all.in(Hp.V.cells(g, cells, c1), x, Lg.St.set(S, k, w), L) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {Hp.V.all.in(Hp.V.cells(g, cells, _), x, Lg.St.set(S, k, w), L) == True{} : Bool}; a2)
          +q2 = q2_0
          +p3 : {SS.ScrutValOk.con_tail(SS.V.at(x, meta, S, c, 0n), Hp.Cx.ds(x), S, c, v) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, c) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), SS.ScrutValOk.con_tail(SS.V.at(x, meta, S, c, 0n), Hp.Cx.ds(x), S, c, v), K.bool.and_l(SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, c) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L) && SS.ScrutValOk.con_tail(SS.V.at(x, meta, S, c, 0n), Hp.Cx.ds(x), S, c, v), El.Quan.live(q), h))
          +a3 = tg3p.ctail_set(S, SS.V.at(x, meta, S, c, 0n), Hp.Cx.ds(x), c, v, k, w, p3)
          +q3_0 : {SS.ScrutValOk.con_tail(SS.V.at(x, meta, Lg.St.set(S, k, w), c1, 0n), Hp.Cx.ds(x), Lg.St.set(S, k, w), c1, v) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {SS.ScrutValOk.con_tail(SS.V.at(x, meta, Lg.St.set(S, k, w), _, 0n), Hp.Cx.ds(x), Lg.St.set(S, k, w), _, v) == True{} : Bool}; a3)
          +q3 = q3_0
          +p4 : {El.Quan.live(q) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, c) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L) && SS.ScrutValOk.con_tail(SS.V.at(x, meta, S, c, 0n), Hp.Cx.ds(x), S, c, v), El.Quan.live(q), h)
          +q4_x : {El.Quan.live(q) == True{} : Bool} = p4
          +q4 = q4_x
          K.bool.and_i(SS.EnvRegValid(ar, nr2, rt) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && Hp.V.all.in(Hp.V.cells(g, cells, c1), x, Lg.St.set(S, k, w), L) && SS.ScrutValOk.con_tail(SS.V.at(x, meta, Lg.St.set(S, k, w), c1, 0n), Hp.Cx.ds(x), Lg.St.set(S, k, w), c1, v), El.Quan.live(q), K.bool.and_i(SS.EnvRegValid(ar, nr2, rt) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && Hp.V.all.in(Hp.V.cells(g, cells, c1), x, Lg.St.set(S, k, w), L), SS.ScrutValOk.con_tail(SS.V.at(x, meta, Lg.St.set(S, k, w), c1, 0n), Hp.Cx.ds(x), Lg.St.set(S, k, w), c1, v), K.bool.and_i(SS.EnvRegValid(ar, nr2, rt) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1), Hp.V.all.in(Hp.V.cells(g, cells, c1), x, Lg.St.set(S, k, w), L), K.bool.and_i(SS.EnvRegValid(ar, nr2, rt), Hp.V.in(x, Lg.St.set(S, k, w), L, c1), q0, q1), q2), q3), q4)
    case Cg.Cg.Scrut.con_pair{+rh, +rt}:
      match st:
        case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +g = U32.to_nat(next)
          +ch = Lg.St.reg(S, rh)
          +ch1 = Lg.St.reg(Lg.St.set(S, k, w), rh)
          +ct = Lg.St.reg(S, rt)
          +ct1 = Lg.St.reg(Lg.St.set(S, k, w), rt)
          +hA0 : {SS.EnvRegValid(ar, nr, rh) == True{} : Bool} = K.bool.and_l(SS.EnvRegValid(ar, nr, rh), SS.EnvRegValid(ar, nr, rt), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt), Hp.V.in(x, S, L, ch), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch), Hp.V.in(x, S, L, ct), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct), Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L), Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L) && Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L), SS.ScrutValOk.con_pair(SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), S, ch, ct, v), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L) && Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L) && SS.ScrutValOk.con_pair(SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), S, ch, ct, v), El.Quan.live(q), h)))))))
          +hn0 = tg3p.erv_ne(ar, nr, k, rh, ha, hk, hA0)
          +ech : {ch1 == ch : U32} = SE.se.tr.st_set_reg_miss(S, k, rh, w, hn0)
          +hA1 : {SS.EnvRegValid(ar, nr, rt) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, rh), SS.EnvRegValid(ar, nr, rt), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt), Hp.V.in(x, S, L, ch), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch), Hp.V.in(x, S, L, ct), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct), Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L), Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L) && Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L), SS.ScrutValOk.con_pair(SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), S, ch, ct, v), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L) && Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L) && SS.ScrutValOk.con_pair(SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), S, ch, ct, v), El.Quan.live(q), h)))))))
          +hn1 = tg3p.erv_ne(ar, nr, k, rt, ha, hk, hA1)
          +ect : {ct1 == ct : U32} = SE.se.tr.st_set_reg_miss(S, k, rt, w, hn1)
          +q0 : {SS.EnvRegValid(ar, nr2, rh) == True{} : Bool} = SE.se.erv.weaken(ar, nr, nr2, rh, hle, hA0)
          +q1 : {SS.EnvRegValid(ar, nr2, rt) == True{} : Bool} = SE.se.erv.weaken(ar, nr, nr2, rt, hle, hA1)
          +p2 : {Hp.V.in(x, S, L, ch) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt), Hp.V.in(x, S, L, ch), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch), Hp.V.in(x, S, L, ct), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct), Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L), Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L) && Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L), SS.ScrutValOk.con_pair(SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), S, ch, ct, v), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L) && Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L) && SS.ScrutValOk.con_pair(SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), S, ch, ct, v), El.Quan.live(q), h))))))
          +q2_0 : {Hp.V.in(x, Lg.St.set(S, k, w), L, ch1) == True{} : Bool} =
            (%Equal.sym(U32, ch1, ch, ech) : {Hp.V.in(x, Lg.St.set(S, k, w), L, _) == True{} : Bool}; p2)
          +q2 = q2_0
          +p3 : {Hp.V.in(x, S, L, ct) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch), Hp.V.in(x, S, L, ct), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct), Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L), Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L) && Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L), SS.ScrutValOk.con_pair(SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), S, ch, ct, v), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L) && Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L) && SS.ScrutValOk.con_pair(SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), S, ch, ct, v), El.Quan.live(q), h)))))
          +q3_0 : {Hp.V.in(x, Lg.St.set(S, k, w), L, ct1) == True{} : Bool} =
            (%Equal.sym(U32, ct1, ct, ect) : {Hp.V.in(x, Lg.St.set(S, k, w), L, _) == True{} : Bool}; p3)
          +q3 = q3_0
          +p4 : {Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct), Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L), Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L) && Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L), SS.ScrutValOk.con_pair(SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), S, ch, ct, v), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L) && Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L) && SS.ScrutValOk.con_pair(SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), S, ch, ct, v), El.Quan.live(q), h))))
          +a4 = tg3p.allin_set(S, Hp.V.cells(g, cells, ch), x, k, w, L, p4)
          +q4_0 : {Hp.V.all.in(Hp.V.cells(g, cells, ch1), x, Lg.St.set(S, k, w), L) == True{} : Bool} =
            (%Equal.sym(U32, ch1, ch, ech) : {Hp.V.all.in(Hp.V.cells(g, cells, _), x, Lg.St.set(S, k, w), L) == True{} : Bool}; a4)
          +q4 = q4_0
          +p5 : {Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L), Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L) && Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L), SS.ScrutValOk.con_pair(SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), S, ch, ct, v), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L) && Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L) && SS.ScrutValOk.con_pair(SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), S, ch, ct, v), El.Quan.live(q), h)))
          +a5 = tg3p.allin_set(S, Hp.V.cells(g, cells, ct), x, k, w, L, p5)
          +q5_0 : {Hp.V.all.in(Hp.V.cells(g, cells, ct1), x, Lg.St.set(S, k, w), L) == True{} : Bool} =
            (%Equal.sym(U32, ct1, ct, ect) : {Hp.V.all.in(Hp.V.cells(g, cells, _), x, Lg.St.set(S, k, w), L) == True{} : Bool}; a5)
          +q5 = q5_0
          +p6 : {SS.ScrutValOk.con_pair(SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), S, ch, ct, v) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L) && Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L), SS.ScrutValOk.con_pair(SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), S, ch, ct, v), K.bool.and_l(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L) && Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L) && SS.ScrutValOk.con_pair(SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), S, ch, ct, v), El.Quan.live(q), h))
          +a6 = tg3p.cpair_set(S, SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), ch, ct, v, k, w, p6)
          +q6_0 : {SS.ScrutValOk.con_pair(SS.V.at(x, meta, Lg.St.set(S, k, w), ch1, 0n), SS.V.at(x, meta, Lg.St.set(S, k, w), ct, 0n), Hp.Cx.ds(x), Lg.St.set(S, k, w), ch1, ct, v) == True{} : Bool} =
            (%Equal.sym(U32, ch1, ch, ech) : {SS.ScrutValOk.con_pair(SS.V.at(x, meta, Lg.St.set(S, k, w), _, 0n), SS.V.at(x, meta, Lg.St.set(S, k, w), ct, 0n), Hp.Cx.ds(x), Lg.St.set(S, k, w), _, ct, v) == True{} : Bool}; a6)
          +q6_1 : {SS.ScrutValOk.con_pair(SS.V.at(x, meta, Lg.St.set(S, k, w), ch1, 0n), SS.V.at(x, meta, Lg.St.set(S, k, w), ct1, 0n), Hp.Cx.ds(x), Lg.St.set(S, k, w), ch1, ct1, v) == True{} : Bool} =
            (%Equal.sym(U32, ct1, ct, ect) : {SS.ScrutValOk.con_pair(SS.V.at(x, meta, Lg.St.set(S, k, w), ch1, 0n), SS.V.at(x, meta, Lg.St.set(S, k, w), _, 0n), Hp.Cx.ds(x), Lg.St.set(S, k, w), ch1, _, v) == True{} : Bool}; q6_0)
          +q6 = q6_1
          +p7 : {El.Quan.live(q) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, rh) && SS.EnvRegValid(ar, nr, rt) && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L) && Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L) && SS.ScrutValOk.con_pair(SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), S, ch, ct, v), El.Quan.live(q), h)
          +q7_x : {El.Quan.live(q) == True{} : Bool} = p7
          +q7 = q7_x
          K.bool.and_i(SS.EnvRegValid(ar, nr2, rh) && SS.EnvRegValid(ar, nr2, rt) && Hp.V.in(x, Lg.St.set(S, k, w), L, ch1) && Hp.V.in(x, Lg.St.set(S, k, w), L, ct1) && Hp.V.all.in(Hp.V.cells(g, cells, ch1), x, Lg.St.set(S, k, w), L) && Hp.V.all.in(Hp.V.cells(g, cells, ct1), x, Lg.St.set(S, k, w), L) && SS.ScrutValOk.con_pair(SS.V.at(x, meta, Lg.St.set(S, k, w), ch1, 0n), SS.V.at(x, meta, Lg.St.set(S, k, w), ct1, 0n), Hp.Cx.ds(x), Lg.St.set(S, k, w), ch1, ct1, v), El.Quan.live(q), K.bool.and_i(SS.EnvRegValid(ar, nr2, rh) && SS.EnvRegValid(ar, nr2, rt) && Hp.V.in(x, Lg.St.set(S, k, w), L, ch1) && Hp.V.in(x, Lg.St.set(S, k, w), L, ct1) && Hp.V.all.in(Hp.V.cells(g, cells, ch1), x, Lg.St.set(S, k, w), L) && Hp.V.all.in(Hp.V.cells(g, cells, ct1), x, Lg.St.set(S, k, w), L), SS.ScrutValOk.con_pair(SS.V.at(x, meta, Lg.St.set(S, k, w), ch1, 0n), SS.V.at(x, meta, Lg.St.set(S, k, w), ct1, 0n), Hp.Cx.ds(x), Lg.St.set(S, k, w), ch1, ct1, v), K.bool.and_i(SS.EnvRegValid(ar, nr2, rh) && SS.EnvRegValid(ar, nr2, rt) && Hp.V.in(x, Lg.St.set(S, k, w), L, ch1) && Hp.V.in(x, Lg.St.set(S, k, w), L, ct1) && Hp.V.all.in(Hp.V.cells(g, cells, ch1), x, Lg.St.set(S, k, w), L), Hp.V.all.in(Hp.V.cells(g, cells, ct1), x, Lg.St.set(S, k, w), L), K.bool.and_i(SS.EnvRegValid(ar, nr2, rh) && SS.EnvRegValid(ar, nr2, rt) && Hp.V.in(x, Lg.St.set(S, k, w), L, ch1) && Hp.V.in(x, Lg.St.set(S, k, w), L, ct1), Hp.V.all.in(Hp.V.cells(g, cells, ch1), x, Lg.St.set(S, k, w), L), K.bool.and_i(SS.EnvRegValid(ar, nr2, rh) && SS.EnvRegValid(ar, nr2, rt) && Hp.V.in(x, Lg.St.set(S, k, w), L, ch1), Hp.V.in(x, Lg.St.set(S, k, w), L, ct1), K.bool.and_i(SS.EnvRegValid(ar, nr2, rh) && SS.EnvRegValid(ar, nr2, rt), Hp.V.in(x, Lg.St.set(S, k, w), L, ch1), K.bool.and_i(SS.EnvRegValid(ar, nr2, rh), SS.EnvRegValid(ar, nr2, rt), q0, q1), q2), q3), q4), q5), q6), q7)
    case Cg.Cg.Scrut.word_tail{+r, +sh}:
      match st:
        case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +g = U32.to_nat(next)
          +c = Lg.St.reg(S, r)
          +c1 = Lg.St.reg(Lg.St.set(S, k, w), r)
          +hA0 : {SS.EnvRegValid(ar, nr, r) == True{} : Bool} = K.bool.and_l(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, S, L, c), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c), U32.is_eq(Hp.Tg(cells, c), Mc.T.word()), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()), Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), U32.is_le(sh, Hp.Fd(2n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}), El.Quan.live(q), h))))))
          +hn0 = tg3p.erv_ne(ar, nr, k, r, ha, hk, hA0)
          +ec : {c1 == c : U32} = SE.se.tr.st_set_reg_miss(S, k, r, w, hn0)
          +q0 : {SS.EnvRegValid(ar, nr2, r) == True{} : Bool} = SE.se.erv.weaken(ar, nr, nr2, r, hle, hA0)
          +p1 : {Hp.V.in(x, S, L, c) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, S, L, c), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c), U32.is_eq(Hp.Tg(cells, c), Mc.T.word()), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()), Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), U32.is_le(sh, Hp.Fd(2n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}), El.Quan.live(q), h))))))
          +q1_0 : {Hp.V.in(x, Lg.St.set(S, k, w), L, c1) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {Hp.V.in(x, Lg.St.set(S, k, w), L, _) == True{} : Bool}; p1)
          +q1 = q1_0
          +p2 : {U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c), U32.is_eq(Hp.Tg(cells, c), Mc.T.word()), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()), Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), U32.is_le(sh, Hp.Fd(2n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}), El.Quan.live(q), h)))))
          +q2_0 : {U32.is_eq(Hp.Tg(cells, c1), Mc.T.word()) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {U32.is_eq(Hp.Tg(cells, _), Mc.T.word()) == True{} : Bool}; p2)
          +q2 = q2_0
          +p3 : {Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()), Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), U32.is_le(sh, Hp.Fd(2n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}), El.Quan.live(q), h))))
          +q3_0 : {Hp.V.word.ok(Hp.Fd(2n, cells, c1), Hp.Fd(3n, cells, c1)) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {Hp.V.word.ok(Hp.Fd(2n, cells, _), Hp.Fd(3n, cells, _)) == True{} : Bool}; p3)
          +q3 = q3_0
          +p4 : {U32.is_le(sh, Hp.Fd(2n, cells, c)) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), U32.is_le(sh, Hp.Fd(2n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}), El.Quan.live(q), h)))
          +q4_0 : {U32.is_le(sh, Hp.Fd(2n, cells, c1)) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {U32.is_le(sh, Hp.Fd(2n, cells, _)) == True{} : Bool}; p4)
          +q4 = q4_0
          +p5 : {C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}), El.Quan.live(q), h))
          +q5_0 : {C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c1), sh)), U32.shrn(Hp.Fd(3n, cells, c1), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, _), sh)), U32.shrn(Hp.Fd(3n, cells, _), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}) == True{} : Bool}; p5)
          +q5 = q5_0
          +p6 : {El.Quan.live(q) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}), El.Quan.live(q), h)
          +q6_x : {El.Quan.live(q) == True{} : Bool} = p6
          +q6 = q6_x
          K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && U32.is_eq(Hp.Tg(cells, c1), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c1), Hp.Fd(3n, cells, c1)) && U32.is_le(sh, Hp.Fd(2n, cells, c1)) && C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c1), sh)), U32.shrn(Hp.Fd(3n, cells, c1), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}), El.Quan.live(q), K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && U32.is_eq(Hp.Tg(cells, c1), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c1), Hp.Fd(3n, cells, c1)) && U32.is_le(sh, Hp.Fd(2n, cells, c1)), C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c1), sh)), U32.shrn(Hp.Fd(3n, cells, c1), U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}), K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && U32.is_eq(Hp.Tg(cells, c1), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c1), Hp.Fd(3n, cells, c1)), U32.is_le(sh, Hp.Fd(2n, cells, c1)), K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && U32.is_eq(Hp.Tg(cells, c1), Mc.T.word()), Hp.V.word.ok(Hp.Fd(2n, cells, c1), Hp.Fd(3n, cells, c1)), K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1), U32.is_eq(Hp.Tg(cells, c1), Mc.T.word()), K.bool.and_i(SS.EnvRegValid(ar, nr2, r), Hp.V.in(x, Lg.St.set(S, k, w), L, c1), q0, q1), q2), q3), q4), q5), q6)
    case Cg.Cg.Scrut.word_val{+r, +sh}:
      match st:
        case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +g = U32.to_nat(next)
          +c = Lg.St.reg(S, r)
          +c1 = Lg.St.reg(Lg.St.set(S, k, w), r)
          +hA0 : {SS.EnvRegValid(ar, nr, r) == True{} : Bool} = K.bool.and_l(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, S, L, c), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c), U32.is_eq(Hp.Tg(cells, c), Mc.T.word()), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()), Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), U32.is_le(sh, Hp.Fd(2n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh)))), El.Quan.live(q), h))))))
          +hn0 = tg3p.erv_ne(ar, nr, k, r, ha, hk, hA0)
          +ec : {c1 == c : U32} = SE.se.tr.st_set_reg_miss(S, k, r, w, hn0)
          +q0 : {SS.EnvRegValid(ar, nr2, r) == True{} : Bool} = SE.se.erv.weaken(ar, nr, nr2, r, hle, hA0)
          +p1 : {Hp.V.in(x, S, L, c) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, S, L, c), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c), U32.is_eq(Hp.Tg(cells, c), Mc.T.word()), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()), Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), U32.is_le(sh, Hp.Fd(2n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh)))), El.Quan.live(q), h))))))
          +q1_0 : {Hp.V.in(x, Lg.St.set(S, k, w), L, c1) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {Hp.V.in(x, Lg.St.set(S, k, w), L, _) == True{} : Bool}; p1)
          +q1 = q1_0
          +p2 : {U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c), U32.is_eq(Hp.Tg(cells, c), Mc.T.word()), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()), Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), U32.is_le(sh, Hp.Fd(2n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh)))), El.Quan.live(q), h)))))
          +q2_0 : {U32.is_eq(Hp.Tg(cells, c1), Mc.T.word()) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {U32.is_eq(Hp.Tg(cells, _), Mc.T.word()) == True{} : Bool}; p2)
          +q2 = q2_0
          +p3 : {Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()), Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), U32.is_le(sh, Hp.Fd(2n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh)))), El.Quan.live(q), h))))
          +q3_0 : {Hp.V.word.ok(Hp.Fd(2n, cells, c1), Hp.Fd(3n, cells, c1)) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {Hp.V.word.ok(Hp.Fd(2n, cells, _), Hp.Fd(3n, cells, _)) == True{} : Bool}; p3)
          +q3 = q3_0
          +p4 : {U32.is_le(sh, Hp.Fd(2n, cells, c)) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)), U32.is_le(sh, Hp.Fd(2n, cells, c)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh)))), El.Quan.live(q), h)))
          +q4_0 : {U32.is_le(sh, Hp.Fd(2n, cells, c1)) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {U32.is_le(sh, Hp.Fd(2n, cells, _)) == True{} : Bool}; p4)
          +q4 = q4_0
          +p5 : {C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh)))) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh)))), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh)))), El.Quan.live(q), h))
          +q5_0 : {C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c1), sh)), U32.shrn(Hp.Fd(3n, cells, c1), U32.to_nat(sh)))) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, _), sh)), U32.shrn(Hp.Fd(3n, cells, _), U32.to_nat(sh)))) == True{} : Bool}; p5)
          +q5 = q5_0
          +p6 : {El.Quan.live(q) == True{} : Bool} = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, S, L, c) && U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)) && U32.is_le(sh, Hp.Fd(2n, cells, c)) && C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sh)), U32.shrn(Hp.Fd(3n, cells, c), U32.to_nat(sh)))), El.Quan.live(q), h)
          +q6_x : {El.Quan.live(q) == True{} : Bool} = p6
          +q6 = q6_x
          K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && U32.is_eq(Hp.Tg(cells, c1), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c1), Hp.Fd(3n, cells, c1)) && U32.is_le(sh, Hp.Fd(2n, cells, c1)) && C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c1), sh)), U32.shrn(Hp.Fd(3n, cells, c1), U32.to_nat(sh)))), El.Quan.live(q), K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && U32.is_eq(Hp.Tg(cells, c1), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c1), Hp.Fd(3n, cells, c1)) && U32.is_le(sh, Hp.Fd(2n, cells, c1)), C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c1), sh)), U32.shrn(Hp.Fd(3n, cells, c1), U32.to_nat(sh)))), K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && U32.is_eq(Hp.Tg(cells, c1), Mc.T.word()) && Hp.V.word.ok(Hp.Fd(2n, cells, c1), Hp.Fd(3n, cells, c1)), U32.is_le(sh, Hp.Fd(2n, cells, c1)), K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1) && U32.is_eq(Hp.Tg(cells, c1), Mc.T.word()), Hp.V.word.ok(Hp.Fd(2n, cells, c1), Hp.Fd(3n, cells, c1)), K.bool.and_i(SS.EnvRegValid(ar, nr2, r) && Hp.V.in(x, Lg.St.set(S, k, w), L, c1), U32.is_eq(Hp.Tg(cells, c1), Mc.T.word()), K.bool.and_i(SS.EnvRegValid(ar, nr2, r), Hp.V.in(x, Lg.St.set(S, k, w), L, c1), q0, q1), q2), q3), q4), q5), q6)

# rebuild ExprPre / a node's Pre from parts (copies of tg1a.ep_mk / tg1a.pre_mk)
def tg3p.ep_mk(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +g1: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +g2: {Nat.is_le(nr, nregs) == True{} : Bool},
  +g3: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +g4: {SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) == True{} : Bool},
  +g5: {SS.LoopRefOk(loop_in, ctx) == True{} : Bool},
  +g6: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +g7: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +g8: {SS.EnvOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, es) == True{} : Bool},
  +g9: {SS.CgH(x, meta, nregs, st, L,
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)),
      sp, fs, []) == True{} : Bool}
) -> {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}:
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
      K.bool.and_i(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9,
        K.bool.and_i(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8,
          K.bool.and_i(c1 && c2 && c3 && c4 && c5 && c6, c7,
            K.bool.and_i(c1 && c2 && c3 && c4 && c5, c6,
              K.bool.and_i(c1 && c2 && c3 && c4, c5,
                K.bool.and_i(c1 && c2 && c3, c4,
                  K.bool.and_i(c1 && c2, c3, K.bool.and_i(c1, c2, g1, g2), g3), g4), g5), g6), g7), g8), g9)

# rebuild a node's Pre from its parts
def tg3p.pre_mk(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term,
  +he: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hmr: {Nat.is_le(mr, nregs) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)) == True{} : Bool},
  +him: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hrm: {SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool},
  +hss: {STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) == True{} : Bool},
  +hnp: {Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +hlv: {(SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  +hnm: {STM.stm.NamesOk(Hp.Cx.ks(x), t) == True{} : Bool},
  +hsg: {SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p) == True{} : Bool},
  +hsr: {STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}
) -> {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}:
  +ar = Cg.Cg.ctx.arity(ctx)
  +e = SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs)
  +q2 = Nat.is_le(mr, nregs)
  +q3 = I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st))
  +q4 = U32.is_le(307, Hp.Cx.im(x))
  +q5 = SX.sx.Room(os, ar, rs_caller, nregs, nr)
  +q6 = SS.MemOk(x, st, st, L, bd)
  +q7 = SX.sx.VmF(x, meta, st)
  +p1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +p2 = STM.stm.ScsOk(x, meta, ar, nr, st, L, ss)
  +p3 = Nat.is_le(next_p, ar)
  +p4 = (SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))
  +p5 = STM.stm.NamesOk(Hp.Cx.ks(x), t)
  +h1 : {p1 == True{} : Bool} =
    K.bool.and_i(e && q2 && q3 && q4 && q5 && q6, q7,
      K.bool.and_i(e && q2 && q3 && q4 && q5, q6,
        K.bool.and_i(e && q2 && q3 && q4, q5,
          K.bool.and_i(e && q2 && q3, q4,
            K.bool.and_i(e && q2, q3, K.bool.and_i(e, q2, he, hmr), hag), him), hrm), hmem), hvm)
  +p6 = SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(ar, next_p)
  +p7 = STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller))
  K.bool.and_i(p1 && p2 && p3 && p4 && p5 && p6, p7,
    K.bool.and_i(p1 && p2 && p3 && p4 && p5, p6, K.bool.and_i(p1 && p2 && p3 && p4, p5,
      K.bool.and_i(p1 && p2 && p3, p4,
        K.bool.and_i(p1 && p2, p3, K.bool.and_i(p1, p2, h1, hss), hnp), hlv), hnm), hsg), hsr)


# the rest of a node's Pre across the set
def tg3p.agree_set(+x: Hp.Cx, s: Cr.Cir.State, +k: Nat, +w: U32,
  +h: {I.ImgOK.agree(x, Lg.St.cells(s), Lg.St.cells(s)) == True{} : Bool}) ->
  {I.ImgOK.agree(x, Lg.St.cells(Lg.St.set(s, k, w)), Lg.St.cells(Lg.St.set(s, k, w))) == True{} : Bool}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def tg3p.mem_set(+x: Hp.Cx, s: Cr.Cir.State, +k: Nat, +w: U32, +L: List<&2, U32>, bd: SS.Bound,
  +h: {SS.MemOk(x, s, s, L, bd) == True{} : Bool}) ->
  {SS.MemOk(x, Lg.St.set(s, k, w), Lg.St.set(s, k, w), L, bd) == True{} : Bool}:
  match s bd:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} SS.Bound.any{}:
      h
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} SS.Bound.fin{_, _, _}:
      h

def tg3p.vm_set(+x: Hp.Cx, +meta: Mc.Img.Trie, s: Cr.Cir.State, +k: Nat, +w: U32,
  +h: {SX.sx.VmF(x, meta, s) == True{} : Bool}) -> {SX.sx.VmF(x, meta, Lg.St.set(s, k, w)) == True{} : Bool}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def tg3p.scs_set(ss: List<&2, STM.STM.Sc>, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +nr2: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +k: Nat, +w: U32,
  +ha: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hk: {Nat.is_le(nr, k) == True{} : Bool},
  +hle: {Nat.is_le(nr, nr2) == True{} : Bool},
  +h: {STM.stm.ScsOk(x, meta, ar, nr, st, L, ss) == True{} : Bool}) ->
  {STM.stm.ScsOk(x, meta, ar, nr2, Lg.St.set(st, k, w), L, ss) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case Con{STM.STM.Sc{+s, +q, +v}, +rest}:
      +A = STM.stm.ScOk(x, meta, ar, nr, st, L, s, q, v)
      +B = STM.stm.ScsOk(x, meta, ar, nr, st, L, rest)
      K.bool.and_i(STM.stm.ScOk(x, meta, ar, nr2, Lg.St.set(st, k, w), L, s, q, v), STM.stm.ScsOk(x, meta, ar, nr2, Lg.St.set(st, k, w), L, rest),
        tg3p.sc_set(s, q, v, x, meta, ar, nr, nr2, st, L, k, w, ha, hk, hle, K.bool.and_l(A, B, h)),
        tg3p.scs_set(rest, x, meta, ar, nr, nr2, st, L, k, w, ha, hk, hle, K.bool.and_r(A, B, h)))

def tg3p.rts_set(os: List<&2, SS.OwnItem>, +st: Cr.Cir.State, +k: Nat, +w: U32, +lo: Nat, +hi: Nat,
  +hk: {Nat.is_le(hi, k) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), lo, hi) == True{} : Bool}) ->
  {SS.OwnItems.rts(Lg.St.set(st, k, w), os) == SS.OwnItems.rts(st, os) : List<&2, Hp.Rt>}:
  match os:
    case Nil{}:
      {==}
    case Con{SS.OwnItem{+r, +t}, +rest}:
      +R = SS.RegsInRange(SS.OwnItems.regs(rest), lo, hi)
      +hr = K.bool.and_l(Nat.is_le(lo, r) && Nat.is_lt(r, hi), R, hin)
      +hlt = K.bool.and_r(Nat.is_le(lo, r), Nat.is_lt(r, hi), hr)
      +hne = SE.se.nat_ne_gt(k, r, SE.se.nat_lt_of_succ_le(r, k, SE.se.nat_le_trans(1n+r, hi, k, SE.se.nat_succ_le_of_lt(r, hi, hlt), hk)))
      +er = SE.se.tr.st_set_reg_miss(st, k, r, w, hne)
      +rec = tg3p.rts_set(rest, st, k, w, lo, hi, hk, K.bool.and_r(Nat.is_le(lo, r) && Nat.is_lt(r, hi), R, hin))
      +S1 = Lg.St.set(st, k, w)
      Equal.trans(List<&2, Hp.Rt>, Con{Hp.Rt{Lg.St.reg(S1, r), 0n, t}, SS.OwnItems.rts(S1, rest)},
        Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, SS.OwnItems.rts(S1, rest)}, Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, SS.OwnItems.rts(st, rest)},
        Equal.cong(U32, List<&2, Hp.Rt>, z => Con{Hp.Rt{z, 0n, t}, SS.OwnItems.rts(S1, rest)}, Lg.St.reg(S1, r), Lg.St.reg(st, r), er),
        Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{Hp.Rt{Lg.St.reg(st, r), 0n, t}, z}, SS.OwnItems.rts(S1, rest), SS.OwnItems.rts(st, rest), rec))

# the roots of a node across the set (owned regs < nr <= k, params < ar)
def tg3p.roots_set(+st: Cr.Cir.State, +k: Nat, +w: U32, +ar: Nat, +nr: Nat, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs: List<&2, Hp.Rt>,
  +ha: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hk: {Nat.is_le(nr, k) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nr, os) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool}) ->
  {SX.sx.Roots(Lg.St.set(st, k, w), os, p_args, rs) == SX.sx.Roots(st, os, p_args, rs) : List<&2, Hp.Rt>}:
  +S1 = Lg.St.set(st, k, w)
  +hin : {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool} =
    K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), hos)
  +e_rts = tg3p.rts_set(os, st, k, w, Cg.Cg.r.first(ar), nr, hk, hin)
  +len = List.length(&2, El.Arg, p_args)
  +el = K.nat.is_eq_ok(len, ar, hpl)
  +hfk : {Nat.is_le(Cg.Cg.r.first(ar), k) == True{} : Bool} = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, k, ha, hk)
  +hlen : {Nat.is_le(len, k) == True{} : Bool} =
    (%Equal.sym(Nat, len, ar, el) : {Nat.is_le(_, k) == True{} : Bool};
      SE.se.nat_le_trans(ar, Cg.Cg.r.first(ar), k, SE.se.nat_le_add_l(7n, ar), hfk))
  +e_prts = SE.se.prts.set_miss(p_args, 0n, k, w, st, hlen)
  Equal.trans(List<&2, Hp.Rt>, SX.sx.Roots(S1, os, p_args, rs),
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(S1, p_args), rs)),
    SX.sx.Roots(st, os, p_args, rs),
    Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => List.append(&2, Hp.Rt, z, List.append(&2, Hp.Rt, SS.ParamRts(S1, p_args), rs)),
      SS.OwnItems.rts(S1, os), SS.OwnItems.rts(st, os), e_rts),
    Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, z, rs)),
      SS.ParamRts.go(S1, p_args, 0n), SS.ParamRts.go(st, p_args, 0n), e_prts))

# a || b carries over to a || b2 when b gives b2
def tg3p.or_r_map(a: Bool, +b: Bool, +b2: Bool, f: {b == True{} : Bool} -> {b2 == True{} : Bool},
  +h: {a || b == True{} : Bool}) -> {a || b2 == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      f(h)

# a || b carries over to a2 || b when a gives a2
def tg3p.or_l_map(a: Bool, +b: Bool, +a2: Bool, f: {a == True{} : Bool} -> {a2 == True{} : Bool},
  +h: {a || b == True{} : Bool}) -> {a2 || b == True{} : Bool}:
  match a:
    case True{}:
      K.bool.or_l(a2, b, f({==}))
    case False{}:
      K.bool.or_r(a2, b, h)

# RtInB across a register set (it reads only cells and next)
def tg3p.rtinb_set(s: Cr.Cir.State, rs: List<&2, Hp.Rt>, +c: U32, +k: Nat, +w: U32,
  +h: {STM.stm.RtInB(rs, s, c) == True{} : Bool}) -> {STM.stm.RtInB(rs, Lg.St.set(s, k, w), c) == True{} : Bool}:
  match s:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      match rs:
        case Nil{}:
          h
        case Con{Hp.Rt{+c0, +d0, +t0}, +rest}:
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          tg3p.or_r_map(SE.se.Sub(Hp.V.cells(U32.to_nat(next), cells, c), Hp.V.cells(U32.to_nat(next), cells, c0)),
            STM.stm.RtInB(rest, S, c), STM.stm.RtInB(rest, Lg.St.set(S, k, w), c),
            hb => tg3p.rtinb_set(S, rest, c, k, w, hb), h)

def tg3p.fst4(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +h: {a && b && c && d == True{} : Bool}) -> {a == True{} : Bool}:
  K.bool.and_l(a, b, K.bool.and_l(a && b, c, K.bool.and_l(a && b && c, d, h)))

def tg3p.fst5(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +h: {a && b && c && d && e == True{} : Bool}) -> {a == True{} : Bool}:
  tg3p.fst4(a, b, c, d, K.bool.and_l(a && b && c && d, e, h))

def tg3p.fst6(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +h: {a && b && c && d && e && f == True{} : Bool}) -> {a == True{} : Bool}:
  tg3p.fst5(a, b, c, d, e, K.bool.and_l(a && b && c && d && e, f, h))

def tg3p.or_map(b1: Bool, +b2: Bool, e1: Bool, +e2: Bool, f: {b1 == True{} : Bool} -> {b2 == True{} : Bool},
  g: {e1 == True{} : Bool} -> {e2 == True{} : Bool},
  +h: {b1 || e1 == True{} : Bool}) -> {b2 || e2 == True{} : Bool}:
  match b1:
    case True{}:
      K.bool.or_l(b2, e2, f({==}))
    case False{}:
      K.bool.or_r(b2, e2, g(h))

def tg3p.or_mono(b1: Bool, +b2: Bool, +e: Bool, f: {b1 == True{} : Bool} -> {b2 == True{} : Bool},
  +h: {b1 || e == True{} : Bool}) -> {b2 || e == True{} : Bool}:
  match b1:
    case True{}:
      K.bool.or_l(b2, e, f({==}))
    case False{}:
      K.bool.or_r(b2, e, h)

# one scrutinee's ScRt1 across a set of k >= nr
def tg3p.scrt1_set(st: Cr.Cir.State, s: Cg.Cg.Scrut, +q: Bk.Quan, +v: Bk.Term, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +ar: Nat, +nr: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +k: Nat, +w: U32,
  +ha: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hk: {Nat.is_le(nr, k) == True{} : Bool},
  +hsc: {STM.stm.ScOk(x, meta, ar, nr, st, L, s, q, v) == True{} : Bool},
  +h: {STM.stm.ScRt1(s, st, rs) == True{} : Bool}) -> {STM.stm.ScRt1(s, Lg.St.set(st, k, w), rs) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      match s:
        case Cg.Cg.Scrut.cell{+r}:
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +c = Lg.St.reg(S, r)
          +hE = tg3p.fst4(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, S, L, c), SS.V.held.at(x, meta, S, c, 0n, v),
            Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, c), x, S, L), hsc)
          +ec = SE.se.tr.st_set_reg_miss(S, k, r, w, tg3p.erv_ne(ar, nr, k, r, ha, hk, hE))
          +LU = Mc.I.lab(Mc.N.unit())
          +S2 = Lg.St.set(S, k, w)
          +h1 = tg3p.or_map(STM.stm.RtInB(rs, S, c), STM.stm.RtInB(rs, S2, c), STM.stm.StB(S, c), STM.stm.StB(S2, c),
            hb => tg3p.rtinb_set(S, rs, c, k, w, hb),
            hs => tg3p.or_map(U32.is_eq(c, LU), U32.is_eq(c, LU), STM.stm.RtInB(SBR.sbr.Rts(), S, c), STM.stm.RtInB(SBR.sbr.Rts(), S2, c),
              hu => hu, hb2 => tg3p.rtinb_set(S, SBR.sbr.Rts(), c, k, w, hb2), hs), h)
          (%Equal.sym(U32, Lg.St.reg(S2, r), c, ec) : {STM.stm.RtInB(rs, S2, _) || STM.stm.StB(S2, _) == True{} : Bool}; h1)
        case Cg.Cg.Scrut.nat_rem{+r, +sub}:
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +c = Lg.St.reg(S, r)
          +hv = tg3p.fst4(SS.ScrutValOk(x, meta, ar, nr, S, L, Cg.Cg.Scrut.nat_rem{r, sub}, v), El.Quan.live(q),
            SS.V.held.at(x, meta, S, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, cells, c)))),
            Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, c), x, S, L), hsc)
          +hE = tg3p.fst5(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, S, L, c), U32.is_eq(Hp.Tg(cells, c), Mc.T.nat()),
            U32.is_le(sub, Hp.Fd(2n, cells, c)), C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, cells, c), sub)))), hv)
          +ec = SE.se.tr.st_set_reg_miss(S, k, r, w, tg3p.erv_ne(ar, nr, k, r, ha, hk, hE))
          +h1 = tg3p.rtinb_set(S, rs, c, k, w, h)
          (%Equal.sym(U32, Lg.St.reg(Lg.St.set(S, k, w), r), c, ec) : {STM.stm.RtInB(rs, Lg.St.set(S, k, w), _) == True{} : Bool}; h1)
        case Cg.Cg.Scrut.unit{}:
          {==}
        case Cg.Cg.Scrut.con_tail{+rt}:
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +c = Lg.St.reg(S, rt)
          +hv = K.bool.and_l(SS.ScrutValOk(x, meta, ar, nr, S, L, Cg.Cg.Scrut.con_tail{rt}, v), El.Quan.live(q), hsc)
          +hE = tg3p.fst4(SS.EnvRegValid(ar, nr, rt), Hp.V.in(x, S, L, c), Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, c), x, S, L),
            SS.ScrutValOk.con_tail(SS.V.at(x, meta, S, c, 0n), Hp.Cx.ds(x), S, c, v), hv)
          +ec = SE.se.tr.st_set_reg_miss(S, k, rt, w, tg3p.erv_ne(ar, nr, k, rt, ha, hk, hE))
          +h1 = tg3p.rtinb_set(S, rs, c, k, w, h)
          (%Equal.sym(U32, Lg.St.reg(Lg.St.set(S, k, w), rt), c, ec) : {STM.stm.RtInB(rs, Lg.St.set(S, k, w), _) == True{} : Bool}; h1)
        case Cg.Cg.Scrut.con_pair{+rh, +rt}:
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +S1 = Lg.St.set(S, k, w)
          +ch = Lg.St.reg(S, rh)
          +ct = Lg.St.reg(S, rt)
          +g = U32.to_nat(next)
          +hv = K.bool.and_l(SS.ScrutValOk(x, meta, ar, nr, S, L, Cg.Cg.Scrut.con_pair{rh, rt}, v), El.Quan.live(q), hsc)
          +A1 = SS.EnvRegValid(ar, nr, rh)
          +A2 = SS.EnvRegValid(ar, nr, rt)
          +hAA = tg3p.fst5(A1 && A2, Hp.V.in(x, S, L, ch), Hp.V.in(x, S, L, ct), Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L),
            Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L),
            K.bool.and_l(A1 && A2 && Hp.V.in(x, S, L, ch) && Hp.V.in(x, S, L, ct) && Hp.V.all.in(Hp.V.cells(g, cells, ch), x, S, L) &&
              Hp.V.all.in(Hp.V.cells(g, cells, ct), x, S, L),
              SS.ScrutValOk.con_pair(SS.V.at(x, meta, S, ch, 0n), SS.V.at(x, meta, S, ct, 0n), Hp.Cx.ds(x), S, ch, ct, v), hv))
          +ech = SE.se.tr.st_set_reg_miss(S, k, rh, w, tg3p.erv_ne(ar, nr, k, rh, ha, hk, K.bool.and_l(A1, A2, hAA)))
          +ect = SE.se.tr.st_set_reg_miss(S, k, rt, w, tg3p.erv_ne(ar, nr, k, rt, ha, hk, K.bool.and_r(A1, A2, hAA)))
          +B1 = STM.stm.RtInB(rs, S, ch)
          +B2 = STM.stm.RtInB(rs, S, ct)
          +h1 = tg3p.rtinb_set(S, rs, ch, k, w, K.bool.and_l(B1, B2, h))
          +h2 = tg3p.rtinb_set(S, rs, ct, k, w, K.bool.and_r(B1, B2, h))
          +j1 : {STM.stm.RtInB(rs, S1, Lg.St.reg(S1, rh)) == True{} : Bool} =
            (%Equal.sym(U32, Lg.St.reg(S1, rh), ch, ech) : {STM.stm.RtInB(rs, S1, _) == True{} : Bool}; h1)
          +j2 : {STM.stm.RtInB(rs, S1, Lg.St.reg(S1, rt)) == True{} : Bool} =
            (%Equal.sym(U32, Lg.St.reg(S1, rt), ct, ect) : {STM.stm.RtInB(rs, S1, _) == True{} : Bool}; h2)
          K.bool.and_i(STM.stm.RtInB(rs, S1, Lg.St.reg(S1, rh)), STM.stm.RtInB(rs, S1, Lg.St.reg(S1, rt)), j1, j2)
        case Cg.Cg.Scrut.word_tail{+r, +sh}:
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +c = Lg.St.reg(S, r)
          +w0 = Hp.Fd(2n, cells, c)
          +bits = Hp.Fd(3n, cells, c)
          +hv = K.bool.and_l(SS.ScrutValOk(x, meta, ar, nr, S, L, Cg.Cg.Scrut.word_tail{r, sh}, v), El.Quan.live(q), hsc)
          +hE = tg3p.fst6(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, S, L, c), U32.is_eq(Hp.Tg(cells, c), Mc.T.word()),
            Hp.V.word.ok(w0, bits), U32.is_le(sh, w0), C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(w0, sh)), U32.shrn(bits, U32.to_nat(sh))), Bk.Term.Lab{Pg.Program.name.unit()}}), hv)
          +ec = SE.se.tr.st_set_reg_miss(S, k, r, w, tg3p.erv_ne(ar, nr, k, r, ha, hk, hE))
          +h1 = tg3p.rtinb_set(S, rs, c, k, w, h)
          (%Equal.sym(U32, Lg.St.reg(Lg.St.set(S, k, w), r), c, ec) : {STM.stm.RtInB(rs, Lg.St.set(S, k, w), _) == True{} : Bool}; h1)
        case Cg.Cg.Scrut.word_val{+r, +sh}:
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +c = Lg.St.reg(S, r)
          +w0 = Hp.Fd(2n, cells, c)
          +bits = Hp.Fd(3n, cells, c)
          +hv = K.bool.and_l(SS.ScrutValOk(x, meta, ar, nr, S, L, Cg.Cg.Scrut.word_val{r, sh}, v), El.Quan.live(q), hsc)
          +hE = tg3p.fst6(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, S, L, c), U32.is_eq(Hp.Tg(cells, c), Mc.T.word()),
            Hp.V.word.ok(w0, bits), U32.is_le(sh, w0), C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(w0, sh)), U32.shrn(bits, U32.to_nat(sh)))), hv)
          +ec = SE.se.tr.st_set_reg_miss(S, k, r, w, tg3p.erv_ne(ar, nr, k, r, ha, hk, hE))
          +h1 = tg3p.rtinb_set(S, rs, c, k, w, h)
          (%Equal.sym(U32, Lg.St.reg(Lg.St.set(S, k, w), r), c, ec) : {STM.stm.RtInB(rs, Lg.St.set(S, k, w), _) == True{} : Bool}; h1)

# ScRt across a set of k >= nr
def tg3p.scrt_set(ss: List<&2, STM.STM.Sc>, +st: Cr.Cir.State, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +ar: Nat, +nr: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +k: Nat, +w: U32,
  +ha: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hk: {Nat.is_le(nr, k) == True{} : Bool},
  +hss: {STM.stm.ScsOk(x, meta, ar, nr, st, L, ss) == True{} : Bool},
  +h: {STM.stm.ScRt(ss, st, rs) == True{} : Bool}) -> {STM.stm.ScRt(ss, Lg.St.set(st, k, w), rs) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case Con{STM.STM.Sc{+s, +q, +v}, +rest}:
      +S1 = Lg.St.set(st, k, w)
      +o1 = STM.stm.ScOk(x, meta, ar, nr, st, L, s, q, v)
      +o2 = STM.stm.ScsOk(x, meta, ar, nr, st, L, rest)
      +r1 = STM.stm.ScRt1(s, st, rs)
      +r2 = STM.stm.ScRt(rest, st, rs)
      K.bool.and_i(STM.stm.ScRt1(s, S1, rs), STM.stm.ScRt(rest, S1, rs),
        tg3p.scrt1_set(st, s, q, v, x, meta, ar, nr, L, rs, k, w, ha, hk, K.bool.and_l(o1, o2, hss), K.bool.and_l(r1, r2, h)),
        tg3p.scrt_set(rest, st, x, meta, ar, nr, L, rs, k, w, ha, hk, K.bool.and_r(o1, o2, hss), K.bool.and_r(r1, r2, h)))

def tg3p.pre_set.go(st: Cr.Cir.State, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +mr2: Nat,
  +next_p: Nat, +loop_in: Bool, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term, +k: Nat, +w: U32,
  +hk: {Nat.is_le(nr, k) == True{} : Bool},
  +hkn: {Nat.is_lt(k, nregs) == True{} : Bool},
  +hmr2: {Nat.is_le(mr2, nregs) == True{} : Bool},
  np: STM.STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t>) ->
  {STM.stm.Pre(x, meta, nregs, ctx, 1n+k, mr2, next_p, loop_in, Lg.St.set(st, k, w), L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      match np:
        case STM.STM.NP{pp, +hss, +hnp, +hlv, +hnm, +hsg, +hsr}:
          match pp:
            case STM.STM.PP{ep, +hmr, +hag, +him, +hrm, +hmem, +hvm}:
              match ep:
                case STM.STM.EP{+har, +hnr, +hst, +hloop, +hlr, +hpo, +hos, +henv, +hh}:
                  +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
                  +S1 = Lg.St.set(S, k, w)
                  +ar = Cg.Cg.ctx.arity(ctx)
                  +hnr2 : {Nat.is_le(nr, 1n+k) == True{} : Bool} = SE.se.nat_le_succ_r(nr, k, hk)
                  +hfk : {Nat.is_le(Cg.Cg.r.first(ar), k) == True{} : Bool} = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, k, har, hk)
                  +g1 : {Nat.is_le(Cg.Cg.r.first(ar), 1n+k) == True{} : Bool} = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, 1n+k, har, hnr2)
                  +g2 : {Nat.is_le(1n+k, nregs) == True{} : Bool} = SE.se.nat_succ_le_of_lt(k, nregs, hkn)
                  +hne_st : {Nat.is_eq(k, ar) == False{} : Bool} = SE.se.nat_ne_gt(k, ar, SE.se.nat_lt_of_succ_le(ar, k,
                    SE.se.nat_le_trans(1n+ar, Cg.Cg.r.first(ar), k, SE.se.nat_le_add_l(6n, ar), hfk)))
                  +hne_lp : {Nat.is_eq(k, 3n+ar) == False{} : Bool} = SE.se.nat_ne_gt(k, 3n+ar, SE.se.nat_lt_of_succ_le(3n+ar, k,
                    SE.se.nat_le_trans(4n+ar, Cg.Cg.r.first(ar), k, SE.se.nat_le_add_l(3n, ar), hfk)))
                  +e_st = SE.se.tr.st_set_reg_miss(S, k, ar, w, hne_st)
                  +e_lp = SE.se.tr.st_set_reg_miss(S, k, 3n+ar, w, hne_lp)
                  +g3 : {U32.is_zero(Lg.St.reg(S1, Cg.Cg.r.st(ar))) == True{} : Bool} =
                    (%Equal.sym(U32, Lg.St.reg(S1, ar), Lg.St.reg(S, ar), e_st) : {U32.is_zero(_) == True{} : Bool}; hst)
                  +g4 : {SS.LoopOk(loop_in, Lg.St.reg(S1, Cg.Cg.r.loop(ar)), p_args) == True{} : Bool} =
                    (%Equal.sym(U32, Lg.St.reg(S1, 3n+ar), Lg.St.reg(S, 3n+ar), e_lp) : {SS.LoopOk(loop_in, _, p_args) == True{} : Bool}; hloop)
                  +g7 = SE.se.owned_ok.weaken(ar, nr, 1n+k, os, hnr2, hos)
                  +g8 = tg3p.env_set(es, x, meta, ar, nr, 1n+k, S, L, k, w, har, hk, hnr2, henv)
                  +hin : {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool} =
                    K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), hos)
                  +e_rts = tg3p.rts_set(os, S, k, w, Cg.Cg.r.first(ar), nr, hk, hin)
                  +len = List.length(&2, El.Arg, p_args)
                  +hpl = K.bool.and_l(Nat.is_eq(len, ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpo)
                  +el = K.nat.is_eq_ok(len, ar, hpl)
                  +hlen : {Nat.is_le(len, k) == True{} : Bool} =
                    (%Equal.sym(Nat, len, ar, el) : {Nat.is_le(_, k) == True{} : Bool};
                      SE.se.nat_le_trans(ar, Cg.Cg.r.first(ar), k, SE.se.nat_le_add_l(7n, ar), hfk))
                  +e_prts = SE.se.prts.set_miss(p_args, 0n, k, w, S, hlen)
                  +hh1 = ST.st.cgh_set(x, meta, nregs, S, k, w, L,
                    List.append(&2, Hp.Rt, SS.OwnItems.rts(S, os), List.append(&2, Hp.Rt, SS.ParamRts(S, p_args), rs_caller)), sp, fs, [], hh)
                  +hh2 : {SS.CgH(x, meta, nregs, S1, L,
                      List.append(&2, Hp.Rt, SS.OwnItems.rts(S1, os), List.append(&2, Hp.Rt, SS.ParamRts(S, p_args), rs_caller)), sp, fs, []) == True{} : Bool} =
                    (%Equal.sym(List<&2, Hp.Rt>, SS.OwnItems.rts(S1, os), SS.OwnItems.rts(S, os), e_rts) :
                      {SS.CgH(x, meta, nregs, S1, L, List.append(&2, Hp.Rt, _, List.append(&2, Hp.Rt, SS.ParamRts(S, p_args), rs_caller)), sp, fs, []) == True{} : Bool}; hh1)
                  +g9 : {SS.CgH(x, meta, nregs, S1, L,
                      List.append(&2, Hp.Rt, SS.OwnItems.rts(S1, os), List.append(&2, Hp.Rt, SS.ParamRts(S1, p_args), rs_caller)), sp, fs, []) == True{} : Bool} =
                    (%Equal.sym(List<&2, Hp.Rt>, SS.ParamRts.go(S1, p_args, 0n), SS.ParamRts.go(S, p_args, 0n), e_prts) :
                      {SS.CgH(x, meta, nregs, S1, L, List.append(&2, Hp.Rt, SS.OwnItems.rts(S1, os), List.append(&2, Hp.Rt, _, rs_caller)), sp, fs, []) == True{} : Bool}; hh2)
                  +he1 = tg3p.ep_mk(x, meta, nregs, ctx, 1n+k, loop_in, S1, L, es, os, p_args, rs_caller, sp, fs,
                    g1, g2, g3, g4, hlr, hpo, g7, g8, g9)
                  +X = Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, os), ar), List.length(&2, Hp.Rt, rs_caller)), nregs)
                  +hrm2 : {SX.sx.Room(os, ar, rs_caller, nregs, 1n+k) == True{} : Bool} =
                    SE.se.nat_le_trans(X, Nat.add(64n, nr), Nat.add(64n, 1n+k), hrm, hnr2)
                  +hss2 = tg3p.scs_set(ss, x, meta, ar, nr, 1n+k, S, L, k, w, har, hk, hnr2, hss)
                  +hsr1 = tg3p.scrt_set(ss, S, x, meta, ar, nr, L, SX.sx.Roots(S, os, p_args, rs_caller), k, w, har, hk, hss, hsr)
                  +er = tg3p.roots_set(S, k, w, ar, nr, os, p_args, rs_caller, har, hk, hos, hpl)
                  +hsr2 : {STM.stm.ScRt(ss, S1, SX.sx.Roots(S1, os, p_args, rs_caller)) == True{} : Bool} =
                    (%Equal.sym(List<&2, Hp.Rt>, SX.sx.Roots(S1, os, p_args, rs_caller), SX.sx.Roots(S, os, p_args, rs_caller), er) :
                      {STM.stm.ScRt(ss, S1, _) == True{} : Bool}; hsr1)
                  tg3p.pre_mk(x, meta, nregs, ctx, 1n+k, mr2, next_p, loop_in, S1, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t,
                    he1, hmr2, tg3p.agree_set(x, S, k, w, hag), him, hrm2, tg3p.mem_set(x, S, k, w, L, bd, hmem), tg3p.vm_set(x, meta, S, k, w, hvm),
                    hss2, hnp, hlv, hnm, hsg, hsr2)

# a node's Pre across a set of a fresh register k (nr <= k < nregs): nr goes to 1 + k, mr to any mr2 <= nregs;
# the scrutinees, env, owned items, params and t stay
def tg3p.pre_set(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +mr2: Nat,
  +next_p: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term, +k: Nat, +w: U32,
  +hk: {Nat.is_le(nr, k) == True{} : Bool},
  +hkn: {Nat.is_lt(k, nregs) == True{} : Bool},
  +hmr2: {Nat.is_le(mr2, nregs) == True{} : Bool},
  +h: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}) ->
  {STM.stm.Pre(x, meta, nregs, ctx, 1n+k, mr2, next_p, loop_in, Lg.St.set(st, k, w), L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}:
  tg3p.pre_set.go(st, x, meta, nregs, ctx, nr, mr, mr2, next_p, loop_in, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t, k, w, hk, hkn, hmr2,
    STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t, h))

# EnvRooted across the set
def tg3p.rtin_set(s: Cr.Cir.State, rs: List<&2, Hp.Rt>, +c: U32, +k: Nat, +w: U32,
  h: SE.se.RtIn(rs, s, c)) -> SE.se.RtIn(rs, Lg.St.set(s, k, w), c):
  match s:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      match rs:
        case Nil{}:
          h
        case Con{Hp.Rt{+c0, +d0, +t0}, +rest}:
          match h:
            case Inl{+e}:
              Inl{e}
            case Inr{r}:
              Inr{tg3p.rtin_set(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, rest, c, k, w, r)}

# V7e: RtOr across a register set
def tg3p.rtor_set(s: Cr.Cir.State, rs: List<&2, Hp.Rt>, +c: U32, +c1: U32, +t: Bk.Term, +k: Nat, +w: U32,
  +ec: {c1 == c : U32}, h: SE.se.RtOr(rs, s, c, t)) -> SE.se.RtOr(rs, Lg.St.set(s, k, w), c1, t):
  match h:
    case Inl{r}:
      in1 = tg3p.rtin_set(s, rs, c, k, w, r)
      Inl{(%Equal.sym(U32, c1, c, ec) : SE.se.RtIn(rs, Lg.St.set(s, k, w), _); in1)}
    case Inr{bu}:
      match bu:
        case Inl{u}:
          (+e0, et) = u
          u2 : SE.se.RtU(c1, t) = (Equal.trans(U32, c1, c, Mc.I.lab(Mc.N.unit()), ec, e0), et)
          Inr{Inl{u2}}
        case Inr{bb}:
          in1 = tg3p.rtin_set(s, SBR.sbr.Rts(), c, k, w, bb)
          Inr{Inr{(%Equal.sym(U32, c1, c, ec) : SE.se.RtIn(SBR.sbr.Rts(), Lg.St.set(s, k, w), _); in1)}}

# V7e: a cell that holds a Tup is not LU, so its ScRt1 disjunction gives RtInB
def tg3p.rt_cell(b: Bool, +rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, +v: Bk.Term,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +L: List<&2, U32>, +rsH: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rsH, sp, fs, []) == True{} : Bool},
  +hv: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +qt: Bk.Quan, +a: Bk.Term, +bb: Bk.Term, +ev: {v == Bk.Term.Tup{qt, a, bb} : Bk.Term},
  +eb: {b == STM.stm.RtInB(rs, st, c) : Bool},
  +h: {b || U32.is_eq(c, Mc.I.lab(Mc.N.unit())) == True{} : Bool}) -> {STM.stm.RtInB(rs, st, c) == True{} : Bool}:
  match b:
    case True{}:
      Equal.sym(Bool, True{}, STM.stm.RtInB(rs, st, c), eb)
    case False{}:
      +e2 = STM.stm.lu_term(x, meta, nregs, st, L, rsH, sp, fs, c, v, hh, h, hv)
      STM.stm.tup_lab(qt, a, bb, Pg.Program.name.unit(), {STM.stm.RtInB(rs, st, c) == True{} : Bool},
        Equal.trans(Bk.Term, Bk.Term.Tup{qt, a, bb}, v, Bk.Term.Lab{Pg.Program.name.unit()}, Equal.sym(Bk.Term, v, Bk.Term.Tup{qt, a, bb}, ev), e2))

def tg3p.er_set(es: List<&2, SS.EnvItem>, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat,
  st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +k: Nat, +w: U32,
  +ha: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hk: {Nat.is_le(nr, k) == True{} : Bool},
  +he: {SS.EnvOk(x, meta, ar, nr, st, L, es) == True{} : Bool},
  h: SE.se.EnvRooted(es, st, rs, x, meta)) -> SE.se.EnvRooted(es, Lg.St.set(st, k, w), rs, x, meta):
  match es:
    case Nil{}:
      Unit{}
    case Con{SS.EnvItem{+r, +live, +t}, +rest}:
      match st:
        case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
          (hin, hp) = h
          (+hh, hr) = hp
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +g = U32.to_nat(next)
          +c = Lg.St.reg(S, r)
          +c1 = Lg.St.reg(Lg.St.set(S, k, w), r)
          +A = SS.EnvRegValid(ar, nr, r)
          +B = Hp.V.in(x, S, L, c)
          +C = SS.V.held.at(x, meta, S, c, 0n, t)
          +D = Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L)
          +E = Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
          +F = SS.EnvOk(x, meta, ar, nr, S, L, rest)
          +hA = K.bool.and_l(A, B, K.bool.and_l(A && B, C, K.bool.and_l(A && B && C, D, K.bool.and_l(A && B && C && D, E, K.bool.and_l(A && B && C && D && E, F, he)))))
          +hF = K.bool.and_r(A && B && C && D && E, F, he)
          +hne = tg3p.erv_ne(ar, nr, k, r, ha, hk, hA)
          +ec : {c1 == c : U32} = SE.se.tr.st_set_reg_miss(S, k, r, w, hne)
          in2 = tg3p.rtor_set(S, rs, c, c1, t, k, w, ec, hin)
          +hh2 : {SS.V.held.at(x, meta, Lg.St.set(S, k, w), c1, 0n, t) == True{} : Bool} =
            (%Equal.sym(U32, c1, c, ec) : {SS.V.held.at(x, meta, Lg.St.set(S, k, w), _, 0n, t) == True{} : Bool}; hh)
          (in2, (hh2, tg3p.er_set(rest, x, meta, ar, nr, S, L, rs, k, w, ha, hk, hF, hr)))

def tg3p.er_pre.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +next_p: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term, +k: Nat, +w: U32,
  +hk: {Nat.is_le(nr, k) == True{} : Bool},
  np: STM.STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t>,
  h: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta)) ->
  SX.sx.ER(es, Lg.St.set(st, k, w), SX.sx.Roots(Lg.St.set(st, k, w), os, p_args, rs_caller), x, meta):
  match np:
    case STM.STM.NP{pp, _, _, _, _, _, _}:
      match pp:
        case STM.STM.PP{ep, _, _, _, _, _, _}:
          match ep:
            case STM.STM.EP{+har, _, _, _, _, +hpo, +hos, +henv, _}:
              +ar = Cg.Cg.ctx.arity(ctx)
              +R0 = SX.sx.Roots(st, os, p_args, rs_caller)
              +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpo)
              +er = tg3p.roots_set(st, k, w, ar, nr, os, p_args, rs_caller, har, hk, hos, hpl)
              h1 = tg3p.er_set(es, x, meta, ar, nr, st, L, R0, k, w, har, hk, henv, h)
              (%Equal.sym(List<&2, Hp.Rt>, SX.sx.Roots(Lg.St.set(st, k, w), os, p_args, rs_caller), R0, er) :
                SE.se.EnvRooted(es, Lg.St.set(st, k, w), _, x, meta); h1)

# EnvRooted of a node across a set of a fresh register k >= nr (same es, os, params)
def tg3p.er_pre(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +next_p: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term, +k: Nat, +w: U32,
  +hk: {Nat.is_le(nr, k) == True{} : Bool},
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool},
  h: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta)) ->
  SX.sx.ER(es, Lg.St.set(st, k, w), SX.sx.Roots(Lg.St.set(st, k, w), os, p_args, rs_caller), x, meta):
  tg3p.er_pre.go(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t, k, w, hk,
    STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t, hpre), h)

# =============================================================================
# tg3p.plain.sem
# =============================================================================

def tg3p.mul_le(+n: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(n, a), Nat.mul(n, b)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      SE.se.nat_le_add_both(a, b, Nat.mul(p, a), Nat.mul(p, b), h, tg3p.mul_le(p, a, b, h))

# ERoom for a smaller term
def tg3p.eroom_le(+L: List<&2, U32>, +t: Bk.Term, +b: Bk.Term, bd: SS.Bound,
  +hs: {Nat.is_le(Pg.Term.size(b), Pg.Term.size(t)) == True{} : Bool},
  h: SS.ERoom(L, t, bd)) -> SS.ERoom(L, b, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      +n = List.length(&2, U32, L)
      SE.se.nat_le_trans(Nat.add(n, Nat.mul(4n, Pg.Term.size(b))), Nat.add(n, Nat.mul(4n, Pg.Term.size(t))), cap,
        SE.se.nat_le_add_both(n, n, Nat.mul(4n, Pg.Term.size(b)), Nat.mul(4n, Pg.Term.size(t)), SE.se.nat_le_refl(n),
          tg3p.mul_le(4n, Pg.Term.size(b), Pg.Term.size(t), hs)), h)

def tg3p.hd(xs: List<&2, Cg.Cg.Scrut>) -> Cg.Cg.Scrut:
  match xs:
    case Nil{}:
      Cg.Cg.Scrut.unit{}
    case Con{h, _}:
      h

def tg3p.tl(xs: List<&2, Cg.Cg.Scrut>) -> List<&2, Cg.Cg.Scrut>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, t}:
      t

def tg3p.is_nil(xs: List<&2, Cg.Cg.Scrut>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# the scrutinee items of a node whose scrutinees are Con{s, scruts}
def tg3p.Sh(+ss: List<&2, STM.STM.Sc>, +s: Cg.Cg.Scrut, +scruts: List<&2, Cg.Cg.Scrut>) -> Type:
  &q2:Bk.Quan -> &v:Bk.Term -> &ss2:List<&2, STM.STM.Sc> ->
    {ss == Con{STM.STM.Sc{s, q2, v}, ss2} : List<&2, STM.STM.Sc>} & {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>}

def tg3p.sh(ss: List<&2, STM.STM.Sc>, +s: Cg.Cg.Scrut, +scruts: List<&2, Cg.Cg.Scrut>,
  +e: {STM.stm.scs(ss) == Con{s, scruts} : List<&2, Cg.Cg.Scrut>}) -> tg3p.Sh(ss, s, scruts):
  match ss:
    case Nil{}:
      K.bool.tf(tg3p.Sh(Nil{}, s, scruts),
        Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg3p.is_nil(z), Nil{}, Con{s, scruts}, e))
    case Con{STM.STM.Sc{+s1, +q2, +v}, +ss2}:
      +e1 : {s1 == s : Cg.Cg.Scrut} =
        Equal.cong(List<&2, Cg.Cg.Scrut>, Cg.Cg.Scrut, z => tg3p.hd(z), Con{s1, STM.stm.scs(ss2)}, Con{s, scruts}, e)
      +e2 : {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>} =
        Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => tg3p.tl(z), Con{s1, STM.stm.scs(ss2)}, Con{s, scruts}, e)
      +e3 = Equal.cong(Cg.Cg.Scrut, List<&2, STM.STM.Sc>, z => Con{STM.STM.Sc{z, q2, v}, ss2}, s1, s, e1)
      (q2, (v, (ss2, (e3, e2))))


# a cell in L or in the image is a cell of the state
def tg3p.in_is_cell(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +c: U32,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) -> {Lg.St.is_cell(st, c) == True{} : Bool}:
  +room = SS.Room(x, meta, nregs, st, L)
  +cnt = Hp.Cnt(Lg.St.cells(st), L, rs)
  +clo = Hp.Clo(x, st, L)
  +rts = SS.Rts(rs, x, meta, st)
  +frs = SS.Frs(fs, x, meta, st, sp)
  +chs = SS.Chs([], x, meta, st)
  +cov = SS.Cov(x, st, L, rs, sp, fs, [])
  +h1 = K.bool.and_l(room && cnt && clo && rts && frs && chs, cov, hh)
  +h2 = K.bool.and_l(room && cnt && clo && rts && frs, chs, h1)
  +h3 = K.bool.and_l(room && cnt && clo && rts, frs, h2)
  +h4 = K.bool.and_l(room && cnt && clo, rts, h3)
  +h5 = K.bool.and_l(room && cnt, clo, h4)
  +h6 = K.bool.and_l(room, cnt, h5)
  +hp = K.bool.and_l(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), h6)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), h6)
  +f1 = SS.ImgOK(x, meta, Lg.St.cells(st))
  +f2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +f3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +f4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +f5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +f6 = U32.is_le(Lg.St.next(st), 268435456)
  +f7 = Nat.is_le(nregs, Lg.St.nregs(st))
  +f8 = U32.is_zero(Lg.St.outn(st))
  +f9 = Hp.V.no_out(Lg.St.out(st))
  +f10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +g9 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, hfix)
  +g8 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9, g9)
  +g7 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8, g8)
  +g6 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6, f7, g7)
  +g5 = K.bool.and_l(f1 && f2 && f3 && f4 && f5, f6, g6)
  +g4 = K.bool.and_l(f1 && f2 && f3 && f4, f5, g5)
  +g3 = K.bool.and_l(f1 && f2 && f3, f4, g4)
  +efi : {Hp.Cx.fi(x) == Lg.St.first(st) : U32} = SE.se.u32_eq_ok(Hp.Cx.fi(x), Lg.St.first(st), K.bool.and_r(f1 && f2, f3, g3))
  +eim : {Hp.Cx.im(x) == Lg.St.image(st) : U32} = SE.se.fix_im(x, meta, nregs, st, hfix)
  RP.pr.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {Lg.St.is_cell(st, c) == True{} : Bool}, hin,
    hmL =>
      RP.pr.part_elim(Hp.V.free(st), x, st, L, {Lg.St.is_cell(st, c) == True{} : Bool}, hp,
        F => efree => hnd => hown => hlen => (
          +ho = RP.pr.all_own_mem(List.append(&2, U32, L, F), x, st, c, hown, RP.pr.mem_app_l(L, F, c, hmL))
          +k1 = Equal.trans(Bool, U32.is_le(Lg.St.first(st), c), U32.is_le(Hp.Cx.fi(x), c), True{},
            Equal.cong(U32, Bool, z => U32.is_le(z, c), Lg.St.first(st), Hp.Cx.fi(x),
              Equal.sym(U32, Hp.Cx.fi(x), Lg.St.first(st), efi)),
            K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), ho))
          +k2 = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), ho)
          K.bool.or_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
            U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)),
            K.bool.and_i(U32.is_le(Lg.St.first(st), c), U32.is_lt(c, Lg.St.next(st)), k1, k2)))),
    himg => (
      +h12 = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), himg)
      +k1 = K.bool.and_l(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), h12)
      +k2 = Equal.trans(Bool, U32.is_le(c, Lg.St.image(st)), U32.is_le(c, Hp.Cx.im(x)), True{},
        Equal.cong(U32, Bool, z => U32.is_le(c, z), Lg.St.image(st), Hp.Cx.im(x),
          Equal.sym(U32, Hp.Cx.im(x), Lg.St.image(st), eim)),
        K.bool.and_r(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), h12))
      K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
        U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)),
        K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Lg.St.image(st)), k1, k2))))

def tg3p.stuck_step(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term,
  +e: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}, h: SS.Eval.stuck(ds, u)) -> SS.Eval.stuck(ds, t):
  (+k, r1) = h
  (+v, r2) = r1
  (+es, r3) = r2
  (1n+k, (v, ((%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) : {El.Eval.run(k, ds, _) == Some{v} : Maybe<Bk.Term>}; es), r3)))

def tg3p.stuck_of(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool},
  r1: Maybe<Maybe<Bk.Term>>, +e: {El.Eval.walk(sbody, Nil{}, p_args) == r1 : Maybe<Maybe<Bk.Term>>},
  h: STM.stm.Rch1(ds, r1, None{})) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)):
  match r1:
    case None{}:
      Empty.absurd(SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)), h)
    case Some{None{}}:
      Empty.absurd(SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)), h)
    case Some{Some{+u1}}:
      tg3p.stuck_step(ds, SS.CallTerm(sk, p_args), u1, STE.ste.call_step(ds, sk, n, T, sbody, o, p_args, u1, hg, hv, e), h)

# the def body's walk reaches no walk: the call is stuck
def tg3p.stk_none(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +ar: Nat, +qm: U32, +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hpo: {SS.ParamsOk(ds, ar, qm, p_args) == True{} : Bool},
  hw: STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), None{})) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)):
  match hw:
    case Inl{+e}:
      +hamm = K.bool.and_r(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
      +hv = STE.ste.ct_vals(ds, sk, p_args, qm, hamm)
      STE.ste.call_stuck(ds, sk, n, T, sbody, o, p_args, hg, hv,
        Equal.sym(Maybe<Maybe<Bk.Term>>, None{}, El.Eval.walk(sbody, Nil{}, p_args), e))
    case Inr{r}:
      +hamm = K.bool.and_r(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
      +hv = STE.ste.ct_vals(ds, sk, p_args, qm, hamm)
      tg3p.stuck_of(ds, sk, n, T, sbody, o, p_args, hg, hv, El.Eval.walk(sbody, Nil{}, p_args), {==}, r)


def tg3p.lvo_prj(es: List<&2, SS.EnvItem>, +b: Bk.Term, +d: Nat) ->
  {SS.LiveVarsOk(es, Bk.Term.Prj{b}, d) == SS.LiveVarsOk(es, b, d) : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{_, live, _}, +rest}:
      Equal.cong(Bool, Bool, z => (live || Bool.not(Cg.Cg.free_in(b, d))) && z,
        SS.LiveVarsOk(rest, Bk.Term.Prj{b}, 1n+d), SS.LiveVarsOk(rest, b, 1n+d), tg3p.lvo_prj(rest, b, 1n+d))

def tg3p.sg_or(a: Bool, +b: Bool, +h: {a || (a || b) == True{} : Bool}) -> {a || b == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def tg3p.sg_or2(a: Bool, +b: Bool, +c: Bool, +h: {(a || (a || b)) || c == True{} : Bool}) -> {(a || b) || c == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def tg3p.qt_live.go(qt: Bk.Quan, +h: {U32.is_ne(Mc.Img.quan(qt), 0) == True{} : Bool}) -> {El.Quan.live(qt) == True{} : Bool}:
  match qt:
    case Bk.Quan.Q0{}:
      K.bool.ff({El.Quan.live(Bk.Quan.Q0{}) == True{} : Bool}, h)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# the tuple's quantity is the cell's, and the cell's is not 0: the tuple is live
def tg3p.qt_live(+qt: Bk.Quan, +n: U32,
  +heq: {U32.is_eq(n, Mc.Img.quan(qt)) == True{} : Bool},
  +hne: {U32.is_ne(n, 0) == True{} : Bool}) -> {El.Quan.live(qt) == True{} : Bool}:
  +e = UP.up.u32_eq_ok(n, Mc.Img.quan(qt), heq)
  tg3p.qt_live.go(qt, (%e : {U32.is_ne(_, 0) == True{} : Bool}; hne))

# the quantity of the field scrutinee: the field's own, or Q0 under a dead projection
def tg3p.fq(qt: Bk.Quan, q2: Bk.Quan) -> Bk.Quan:
  match q2:
    case Bk.Quan.Q0{}:
      Bk.Quan.Q0{}
    case Bk.Quan.Q1{}:
      El.Quan.fld(qt, Bk.Quan.Q1{})
    case Bk.Quan.Q2{}:
      El.Quan.fld(qt, Bk.Quan.Q2{})

def tg3p.kva(q2: Bk.Quan, qt: Bk.Quan, +ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term,
  +hqt: {El.Quan.live(qt) == True{} : Bool},
  +hv: {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, Bk.Term.Tup{qt, a, b}, False{}) == True{} : Bool}) ->
  {Bool.not(El.Quan.live(tg3p.fq(qt, q2))) || El.Eval.vals(ds, a, False{}) == True{} : Bool}:
  match q2 qt:
    case Bk.Quan.Q0{} _:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.bool.ff({True{} == True{} : Bool}, hqt)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      K.bool.or_r(False{}, El.Eval.vals(ds, a, False{}), K.bool.and_l(El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), hv))
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.bool.and_l(El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), hv)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.bool.ff({True{} == True{} : Bool}, hqt)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.bool.and_l(El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), hv)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      K.bool.and_l(El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), hv)

def tg3p.kvb(q2: Bk.Quan, +qt: Bk.Quan, +ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term,
  +hv: {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, Bk.Term.Tup{qt, a, b}, False{}) == True{} : Bool}) ->
  {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, b, False{}) == True{} : Bool}:
  match q2:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      K.bool.and_r(Bool.not(El.Quan.live(qt)) || El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), hv)
    case Bk.Quan.Q2{}:
      K.bool.and_r(Bool.not(El.Quan.live(qt)) || El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), hv)

# the child's head facts
def tg3p.hd2(q2: Bk.Quan, qt: Bk.Quan, +A2: Bool, +E: Bool,
  +hqt: {El.Quan.live(qt) == True{} : Bool},
  +h: {(El.Quan.live(q2) && A2) || E == True{} : Bool}) ->
  {(El.Quan.live(tg3p.fq(qt, q2)) && (El.Quan.live(q2) && A2)) || E == True{} : Bool}:
  match q2 qt:
    case Bk.Quan.Q0{} _:
      h
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.bool.ff({(False{} && (True{} && A2)) || E == True{} : Bool}, hqt)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      h
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.bool.ff({(False{} && (True{} && A2)) || E == True{} : Bool}, hqt)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      h

# the guard: both Bools true runs t, else e
def tg3p.gsel(b1: Bool, b2: Bool, -P: Cr.Cir.Stmt -> Type, +e: Cr.Cir.Stmt, +t: Cr.Cir.Stmt,
  ht: {b1 == True{} : Bool} -> {b2 == True{} : Bool} -> P(t), he: P(e)) ->
  P(Bool.pick(Cr.Cir.Stmt, U32.is_zero(U32.and(Bool.to_u32(b1), Bool.to_u32(b2))), e, t)):
  match b1 b2:
    case True{} True{}:
      ht({==}, {==})
    case True{} False{}:
      he
    case False{} True{}:
      he
    case False{} False{}:
      he

# a new cell scrutinee at the state after two sets
def tg3p.kid_sc(st: Cr.Cir.State, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr2: Nat, +L: List<&2, U32>,
  +n1: Nat, +w1: U32, +n2: Nat, +w2: U32, +j: Nat, +c: U32, +qk: Bk.Quan, +a: Bk.Term,
  +herv: {SS.EnvRegValid(ar, nr2, j) == True{} : Bool},
  +hc: {Lg.St.reg(Lg.St.set(Lg.St.set(st, n1, w1), n2, w2), j) == c : U32},
  +h3: {Hp.V.in(x, st, L, c) && SS.V.held.at(x, meta, st, c, 0n, a) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {STM.stm.ScOk(x, meta, ar, nr2, Lg.St.set(Lg.St.set(st, n1, w1), n2, w2), L, Cg.Cg.Scrut.cell{j}, qk, a) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      +S2 = Lg.St.set(Lg.St.set(S, n1, w1), n2, w2)
      +g = U32.to_nat(next)
      +ps = Hp.V.cells(g, cells, c)
      +P1 = Hp.V.in(x, S, L, c)
      +P2 = SS.V.held.at(x, meta, S, c, 0n, a)
      +P3 = Hp.V.all.in(ps, x, S, L)
      +hp12 = K.bool.and_l(P1 && P2, P3, h3)
      +t1 : {Hp.V.in(x, S2, L, c) == True{} : Bool} = K.bool.and_l(P1, P2, hp12)
      +t2 : {SS.V.held.at(x, meta, S2, c, 0n, a) == True{} : Bool} = K.bool.and_r(P1, P2, hp12)
      +t3 : {Hp.V.all.in(ps, x, S2, L) == True{} : Bool} =
        tg3p.allin_set(Lg.St.set(S, n1, w1), ps, x, n2, w2, L, tg3p.allin_set(S, ps, x, n1, w1, L, K.bool.and_r(P1 && P2, P3, h3)))
      +A = SS.EnvRegValid(ar, nr2, j)
      +body : {A && Hp.V.in(x, S2, L, c) && SS.V.held.at(x, meta, S2, c, 0n, a) && Hp.V.all.in(Hp.V.cells(g, cells, c), x, S2, L) == True{} : Bool} =
        K.bool.and_i(A && Hp.V.in(x, S2, L, c) && SS.V.held.at(x, meta, S2, c, 0n, a), Hp.V.all.in(ps, x, S2, L),
          K.bool.and_i(A && Hp.V.in(x, S2, L, c), SS.V.held.at(x, meta, S2, c, 0n, a),
            K.bool.and_i(A, Hp.V.in(x, S2, L, c), herv, t1), t2), t3)
      %Equal.sym(U32, Lg.St.reg(S2, j), c, hc) :
        {A && Hp.V.in(x, S2, L, _) && SS.V.held.at(x, meta, S2, _, 0n, a) && Hp.V.all.in(Hp.V.cells(g, cells, _), x, S2, L) == True{} : Bool}
      body

# the Bool form of se.RtIn, back
def tg3p.b_of_rtin(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, h: SE.se.RtIn(rs, st, c)) ->
  {STM.stm.RtInB(rs, st, c) == True{} : Bool}:
  match rs:
    case Nil{}:
      Empty.absurd({STM.stm.RtInB(Nil{}, st, c) == True{} : Bool}, h)
    case Con{Hp.Rt{+c0, +d0, +t0}, +rest}:
      match h:
        case Inl{+e}:
          K.bool.or_l(SE.se.Sub(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c0)), STM.stm.RtInB(rest, st, c), e)
        case Inr{h2}:
          K.bool.or_r(SE.se.Sub(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c0)), STM.stm.RtInB(rest, st, c), tg3p.b_of_rtin(rest, st, c, h2))

# (copy of ops3.mask_nb) a cell not under build has its tag's mask
def tg3p.mask_nb(+m: Cr.Cir.Cells, +c: U32, +hnb: {Bool.not(Hp.Fl(m, c, Mc.F.build())) == True{} : Bool}) ->
  {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}:
  K.bool.case(Hp.Fl(m, c, Mc.F.build()), {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32},
    +ht => K.bool.ff({Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}, (%ht : {Bool.not(_) == True{} : Bool}; hnb)),
    +hf => (%Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hf) :
      {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
        Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}; {==}))

# a held tuple cell has the tuple's field mask
def tg3p.tup_mask(+x: Hp.Cx, +meta: Mc.Img.Trie, st: Cr.Cir.State, +c: U32, +v: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta),
  +hh: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(st), c) == 10 : U32}) -> {Hp.V.mask(Lg.St.cells(st), c) == Hs.Tbl.mask(10) : U32}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +Sm = VM.StripCells(cells)
      +g = U32.to_nat(next)
      +h1 = K.bool.and_l(Hp.V.is(SS.V.tm(g, x, meta, cells, c, 0n), v), Hp.V.rc(g, cells, c, 0n), hh)
      +is0 = VM.vm.v_tm.to_strip_is(g, x, meta, cells, c, 0n, v, mp, h1)
      +e0 = UP.up.v_is_some(Hp.V.tm(g, x, Sm, c, 0n), v, is0)
      +etg0 : {Hp.Tg(Sm, c) == 10 : U32} = Equal.trans(U32, Hp.Tg(Sm, c), Hp.Tg(cells, c), 10, VM.vm.strip_tg(cells, c), etg)
      +hck = Hp.view.chk(g, x, Sm, c, 0n, v, e0)
      +c1 = Bool.not(Hp.Fl(Sm, c, Mc.F.build()))
      +c2 = Hp.V.beq(Hp.Fl(Sm, c, Mc.F.data()), El.Term.is_data(v))
      +c3 = Bool.not(Hp.Fl(Sm, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), v, False{})
      +c4 = Bool.not(U32.is_eq(Hp.Tg(Sm, c), Mc.T.con())) || Hp.Fl(Sm, c, Mc.F.value())
      +c5 = Hp.V.q.ok(Hp.Qn(Sm, c), v)
      +c6 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(Sm, c)), Hp.Fd(2n, Sm, c), Hp.Fd(3n, Sm, c), 0n, v)
      +c7 = Hp.V.fv.ok(Sm, c)
      +c8 = Hp.V.st.ok(Sm, c)
      +hc1 = tg3p.fst5(c1, c2, c3, c4, c5, tg3p.fst4(c1 && c2 && c3 && c4 && c5, c6, c7, c8, hck))
      Equal.trans(U32, Hp.V.mask(cells, c), Hp.V.mask(Sm, c), Hs.Tbl.mask(10),
        Equal.sym(U32, Hp.V.mask(Sm, c), Hp.V.mask(cells, c), VM.vm.strip_mask(cells, c)),
        Equal.trans(U32, Hp.V.mask(Sm, c), Hs.Tbl.mask(Hp.Tg(Sm, c)), Hs.Tbl.mask(10), tg3p.mask_nb(Sm, c, hc1),
          Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(Sm, c), 10, etg0)))

# the child's Pre: the head cell scrutinee becomes the two field scrutinees, the term the body
def tg3p.prj_pre.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>,
  +s0: Cg.Cg.Scrut, +q0: Bk.Quan, +v0: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +body: Bk.Term,
  +sA: Cg.Cg.Scrut, +qA: Bk.Quan, +vA: Bk.Term, +sB: Cg.Cg.Scrut, +qB: Bk.Quan, +vB: Bk.Term,
  +hA: {STM.stm.ScOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, sA, qA, vA) == True{} : Bool},
  +hB: {STM.stm.ScOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, sB, qB, vB) == True{} : Bool},
  +hRA: {STM.stm.ScRt1(sA, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hRB: {STM.stm.ScRt1(sB, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  hVAB: {STM.stm.ScVal1(Hp.Cx.ds(x), s0, q0, v0) == True{} : Bool} ->
    {STM.stm.ScVal1(Hp.Cx.ds(x), sA, qA, vA) && STM.stm.ScVal1(Hp.Cx.ds(x), sB, qB, vB) == True{} : Bool},
  np: STM.STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{s0, q0, v0}, ss2}, os, p_args, rs_caller, sp, fs,
    bd, Bk.Term.Prj{body}>) ->
  {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es,
    Con{STM.STM.Sc{sA, qA, vA}, Con{STM.STM.Sc{sB, qB, vB}, ss2}}, os, p_args, rs_caller, sp, fs, bd, body) == True{} : Bool}:
  match np:
    case STM.STM.NP{pp, +hss, +hnp, +hlv, +hnm, +hsg, +hsr}:
      match pp:
        case STM.STM.PP{ep, +hmr, +hag, +him, +hrm, +hmem, +hvm}:
          match ep:
            case STM.STM.EP{+g1, +g2, +g3, +g4, +g5, +g6, +g7, +g8, +g9}:
              +ar = Cg.Cg.ctx.arity(ctx)
              +he = tg3p.ep_mk(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, g1, g2, g3, g4, g5, g6, g7, g8, g9)
              +X0 = STM.stm.ScOk(x, meta, ar, nr, st, L, s0, q0, v0)
              +X2 = STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2)
              +XB = STM.stm.ScOk(x, meta, ar, nr, st, L, sB, qB, vB)
              +hss1 = K.bool.and_i(STM.stm.ScOk(x, meta, ar, nr, st, L, sA, qA, vA), XB && X2, hA, K.bool.and_i(XB, X2, hB, K.bool.and_r(X0, X2, hss)))
              +n = List.length(&2, STM.STM.Sc, ss2)
              +ds = Hp.Cx.ds(x)
              +V0 = STM.stm.ScVal1(ds, s0, q0, v0)
              +VA = STM.stm.ScVal1(ds, sA, qA, vA)
              +VB = STM.stm.ScVal1(ds, sB, qB, vB)
              +V2 = STM.stm.ScVals(ds, ss2)
              +LP = SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n)
              +LB = SS.LiveVarsOk(es, body, 0n)
              +hlv1 = tg3p.or_l_map(LP && (V0 && V2), SG.tg5.Ef(body, 2n+n), LB && (VA && (VB && V2)),
                +hx => (
                  +l0 = K.bool.and_l(LP, V0 && V2, hx)
                  +lv : {LB == True{} : Bool} = (%tg3p.lvo_prj(es, body, 0n) : {_ == True{} : Bool}; l0)
                  +vv = K.bool.and_r(LP, V0 && V2, hx)
                  +vab = hVAB(K.bool.and_l(V0, V2, vv))
                  K.bool.and_i(LB, VA && (VB && V2), lv, K.bool.and_i(VA, VB && V2, K.bool.and_l(VA, VB, vab),
                    K.bool.and_i(VB, V2, K.bool.and_r(VA, VB, vab), K.bool.and_r(V0, V2, vv))))),
                hlv)
              +AD = SS.ArgsDrop(next_p, p_args)
              +hsg1 = tg3p.sg_or2(SG.tg5.Ef(body, 2n+n), SG.tg5.Sg1(body, 2n+n, AD), Nat.is_le(ar, next_p), hsg)
              +R = SX.sx.Roots(st, os, p_args, rs_caller)
              +hsr1 = K.bool.and_i(STM.stm.ScRt1(sA, st, R), STM.stm.ScRt1(sB, st, R) && STM.stm.ScRt(ss2, st, R), hRA,
                K.bool.and_i(STM.stm.ScRt1(sB, st, R), STM.stm.ScRt(ss2, st, R), hRB,
                  K.bool.and_r(STM.stm.ScRt1(s0, st, R), STM.stm.ScRt(ss2, st, R), hsr)))
              tg3p.pre_mk(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es,
                Con{STM.STM.Sc{sA, qA, vA}, Con{STM.STM.Sc{sB, qB, vB}, ss2}}, os, p_args, rs_caller, sp, fs, bd, body,
                he, hmr, hag, him, hrm, hmem, hvm, hss1, hnp, hlv1, hnm, hsg1, hsr1)

def tg3p.prj_pre(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>,
  +s0: Cg.Cg.Scrut, +q0: Bk.Quan, +v0: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +body: Bk.Term,
  +sA: Cg.Cg.Scrut, +qA: Bk.Quan, +vA: Bk.Term, +sB: Cg.Cg.Scrut, +qB: Bk.Quan, +vB: Bk.Term,
  +hA: {STM.stm.ScOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, sA, qA, vA) == True{} : Bool},
  +hB: {STM.stm.ScOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, sB, qB, vB) == True{} : Bool},
  +hRA: {STM.stm.ScRt1(sA, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hRB: {STM.stm.ScRt1(sB, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  hVAB: {STM.stm.ScVal1(Hp.Cx.ds(x), s0, q0, v0) == True{} : Bool} ->
    {STM.stm.ScVal1(Hp.Cx.ds(x), sA, qA, vA) && STM.stm.ScVal1(Hp.Cx.ds(x), sB, qB, vB) == True{} : Bool},
  +h: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{s0, q0, v0}, ss2}, os, p_args, rs_caller, sp, fs,
    bd, Bk.Term.Prj{body}) == True{} : Bool}) ->
  {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es,
    Con{STM.STM.Sc{sA, qA, vA}, Con{STM.STM.Sc{sB, qB, vB}, ss2}}, os, p_args, rs_caller, sp, fs, bd, body) == True{} : Bool}:
  tg3p.prj_pre.go(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, s0, q0, v0, ss2, os, p_args, rs_caller, sp, fs, bd, body,
    sA, qA, vA, sB, qB, vB, hA, hB, hRA, hRB, hVAB,
    STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{s0, q0, v0}, ss2}, os, p_args, rs_caller, sp, fs,
      bd, Bk.Term.Prj{body}, h))

# a dead projection on a tuple is stuck, under any spine
def tg3p.q0_stuck(+ds: List<&2, Bk.Def>, R: List<&2, El.Arg>, +h: Bk.Term, +qt: Bk.Quan, +a: Bk.Term, +b: Bk.Term) ->
  SS.Eval.stuck(ds, El.Term.spine(R, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Prj{h}, Bk.Term.Tup{qt, a, b}})):
  +u : Bk.Term = Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Prj{h}, Bk.Term.Tup{qt, a, b}}
  SE.se.stuck.spine_head(R, ds, u, (0n, (u, ({==}, ({==}, {==})))))

# a live projection on a tuple value steps to the fields applied to the body
def tg3p.fwd_prj(+ds: List<&2, Bk.Def>, +C: Bk.Term, +R: List<&2, El.Arg>, +q2: Bk.Quan, +h: Bk.Term,
  +qt: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +hl: {El.Quan.live(q2) == True{} : Bool},
  +hv: {El.Eval.vals(ds, Bk.Term.Tup{qt, a, b}, False{}) == True{} : Bool},
  fw: Pr.Steps(ds, C, El.Term.spine(R, Bk.Term.App{q2, Bk.Term.Prj{h}, Bk.Term.Tup{qt, a, b}}))) ->
  Pr.Steps(ds, C, El.Term.spine(R, Bk.Term.App{q2, Bk.Term.App{El.Quan.fld(qt, q2), h, a}, b})):
  (+k, e) = fw
  +X : Bk.Term = Bk.Term.Tup{qt, a, b}
  +P : Bk.Term = Bk.Term.Prj{h}
  +U : Bk.Term = Bk.Term.App{q2, Bk.Term.App{El.Quan.fld(qt, q2), h, a}, b}
  +T0 = El.Term.spine(R, Bk.Term.App{q2, P, X})
  +T1 = El.Term.spine(R, U)
  +ens = ST.st.vals_no_step(ds, X, hv)
  +hs : {El.Eval.step(ds, Bk.Term.App{q2, P, X}) == Some{U} : Maybe<Bk.Term>} =
    (%Equal.sym(Bool, El.Eval.vals(ds, X, False{}), True{}, hv) :
      {El.Eval.step.app(q2, P, X, None{}, True{}, El.Quan.live(q2), El.Eval.step(ds, X), _, El.Eval.redex.if(El.Quan.live(q2), U)) == Some{U} : Maybe<Bk.Term>};
      (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, X), None{}, ens) :
        {El.Eval.step.app(q2, P, X, None{}, True{}, El.Quan.live(q2), _, True{}, El.Eval.redex.if(El.Quan.live(q2), U)) == Some{U} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, El.Quan.live(q2), True{}, hl) :
          {El.Eval.step.app(q2, P, X, None{}, True{}, _, None{}, True{}, El.Eval.redex.if(_, U)) == Some{U} : Maybe<Bk.Term>};
          {==})))
  +h1 : {El.Eval.steps(1n, ds, T0) == Some{T1} : Maybe<Bk.Term>} = SE.se.step.spine_head(R, ds, Bk.Term.App{q2, P, X}, U, hs)
  (Nat.add(k, 1n), SE.se.eval_steps.add(1n+k, 1n, ds, C, T0, T1, e, h1))

# the child's Eval facts (LiveVarsOk, ScVals) from the projection's
def tg3p.lv_child(+q2: Bk.Quan, +ds: List<&2, Bk.Def>, +es: List<&2, SS.EnvItem>, +body: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +v: Bk.Term, +qt: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +ev: {v == Bk.Term.Tup{qt, a, b} : Bk.Term},
  +hqt: {El.Quan.live(qt) == True{} : Bool},
  +h: {SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n) && ((Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{})) && STM.stm.ScVals(ds, ss2)) == True{} : Bool}) ->
  {SS.LiveVarsOk(es, body, 0n) && ((Bool.not(El.Quan.live(tg3p.fq(qt, q2))) || El.Eval.vals(ds, a, False{})) &&
    ((Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, b, False{})) && STM.stm.ScVals(ds, ss2))) == True{} : Bool}:
  +LP = SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n)
  +LB = SS.LiveVarsOk(es, body, 0n)
  +V0 = Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{})
  +V2 = STM.stm.ScVals(ds, ss2)
  +VA = Bool.not(El.Quan.live(tg3p.fq(qt, q2))) || El.Eval.vals(ds, a, False{})
  +VB = Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, b, False{})
  +l0 = K.bool.and_l(LP, V0 && V2, h)
  +lv : {LB == True{} : Bool} = (%tg3p.lvo_prj(es, body, 0n) : {_ == True{} : Bool}; l0)
  +vv = K.bool.and_r(LP, V0 && V2, h)
  +hv1 : {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, Bk.Term.Tup{qt, a, b}, False{}) == True{} : Bool} =
    (%ev : {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, _, False{}) == True{} : Bool}; K.bool.and_l(V0, V2, vv))
  K.bool.and_i(LB, VA && (VB && V2), lv, K.bool.and_i(VA, VB && V2, tg3p.kva(q2, qt, ds, a, b, hqt, hv1),
    K.bool.and_i(VB, V2, tg3p.kvb(q2, qt, ds, a, b, hv1), K.bool.and_r(V0, V2, vv))))

# the child's walk premise from the projection's
def tg3p.hw2(q2: Bk.Quan, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>, +next_p: Nat, +p_args: List<&2, El.Arg>, +body: Bk.Term,
  +r: Nat, +nr: Nat, +v: Bk.Term, +qt: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +ev: {v == Bk.Term.Tup{qt, a, b} : Bk.Term},
  +hqt: {El.Quan.live(qt) == True{} : Bool},
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hhd: {(El.Quan.live(q2) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool}) ->
  STM.stm.W2(Hp.Cx.ds(x), body, es,
    Con{STM.STM.Sc{Cg.Cg.Scrut.cell{nr}, tg3p.fq(qt, q2), a}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{1n+nr}, q2, b}, ss2}},
    next_p, p_args, sbody, SE.se.ctx.self_k(ctx)):
  match q2:
    case Bk.Quan.Q0{}:
      match hw1:
        case Inl{pr}:
          (h1, _) = pr
          match h1:
            case Inl{w}:
              match fx:
                case STM.STM.Fx{+fn, +fT, +fo, +hdef, _, _}:
                  +ds = Hp.Cx.ds(x)
                  +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
                  wa : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), None{}) =
                    (%ev : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args),
                      El.Eval.walk(Bk.Term.Prj{body}, SS.EnvItems.terms(es), Con{El.Arg{Bk.Quan.Q0{}, _}, R})); w)
                  Inr{(tg3p.stk_none(ds, SE.se.ctx.self_k(ctx), fn, fT, sbody, fo, Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args, hdef, hpo, wa), hhd)}
            case Inr{fw}:
              (+k, e) = fw
              +ds = Hp.Cx.ds(x)
              +C = SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)
              +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
              +hb = El.Term.subst(body, SS.EnvItems.terms(es), 0n)
              +e1 : {El.Eval.steps(1n+k, ds, C) == Some{El.Term.spine(R, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Prj{hb}, Bk.Term.Tup{qt, a, b}})} : Maybe<Bk.Term>} =
                (%ev : {El.Eval.steps(1n+k, ds, C) == Some{El.Term.spine(R, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Prj{hb}, _})} : Maybe<Bk.Term>}; e)
              Inr{(SE.se.eval_stuck.of_steps0(ds, C, El.Term.spine(R, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Prj{hb}, Bk.Term.Tup{qt, a, b}}),
                (1n+k, e1), tg3p.q0_stuck(ds, R, hb, qt, a, b)), hhd)}
        case Inr{p}:
          Inr{p}
    case Bk.Quan.Q1{}:
      match hw1:
        case Inl{pr}:
          (h1, hl0) = pr
          match h1:
            case Inl{w}:
              +ds = Hp.Cx.ds(x)
              +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
              Inl{(Inl{(%ev : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args),
                El.Eval.walk(Bk.Term.Prj{body}, SS.EnvItems.terms(es), Con{El.Arg{Bk.Quan.Q1{}, _}, R})); w)},
                tg3p.lv_child(Bk.Quan.Q1{}, ds, es, body, ss2, v, qt, a, b, ev, hqt, hl0))}
            case Inr{fw}:
              +ds = Hp.Cx.ds(x)
              +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
              +hb = El.Term.subst(body, SS.EnvItems.terms(es), 0n)
              +LP = SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n)
              +V0 = El.Eval.vals(ds, v, False{})
              +V2 = STM.stm.ScVals(ds, ss2)
              +hl1 : {LP && (V0 && V2) == True{} : Bool} = hl0
              +hvv : {El.Eval.vals(ds, Bk.Term.Tup{qt, a, b}, False{}) == True{} : Bool} =
                (%ev : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; K.bool.and_l(V0, V2, K.bool.and_r(LP, V0 && V2, hl1)))
              fwt : Pr.Steps(ds, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), El.Term.spine(R, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Prj{hb}, Bk.Term.Tup{qt, a, b}})) =
                (%ev : Pr.Steps(ds, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), El.Term.spine(R, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Prj{hb}, _})); fw)
              Inl{(Inr{tg3p.fwd_prj(ds, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), R, Bk.Quan.Q1{}, hb, qt, a, b, {==}, hvv, fwt)},
                tg3p.lv_child(Bk.Quan.Q1{}, ds, es, body, ss2, v, qt, a, b, ev, hqt, hl1))}
        case Inr{p}:
          Inr{p}
    case Bk.Quan.Q2{}:
      match hw1:
        case Inl{pr}:
          (h1, hl0) = pr
          match h1:
            case Inl{w}:
              +ds = Hp.Cx.ds(x)
              +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
              Inl{(Inl{(%ev : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args),
                El.Eval.walk(Bk.Term.Prj{body}, SS.EnvItems.terms(es), Con{El.Arg{Bk.Quan.Q2{}, _}, R})); w)},
                tg3p.lv_child(Bk.Quan.Q2{}, ds, es, body, ss2, v, qt, a, b, ev, hqt, hl0))}
            case Inr{fw}:
              +ds = Hp.Cx.ds(x)
              +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
              +hb = El.Term.subst(body, SS.EnvItems.terms(es), 0n)
              +LP = SS.LiveVarsOk(es, Bk.Term.Prj{body}, 0n)
              +V0 = El.Eval.vals(ds, v, False{})
              +V2 = STM.stm.ScVals(ds, ss2)
              +hl1 : {LP && (V0 && V2) == True{} : Bool} = hl0
              +hvv : {El.Eval.vals(ds, Bk.Term.Tup{qt, a, b}, False{}) == True{} : Bool} =
                (%ev : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; K.bool.and_l(V0, V2, K.bool.and_r(LP, V0 && V2, hl1)))
              fwt : Pr.Steps(ds, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), El.Term.spine(R, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.Prj{hb}, Bk.Term.Tup{qt, a, b}})) =
                (%ev : Pr.Steps(ds, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), El.Term.spine(R, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.Prj{hb}, _})); fw)
              Inl{(Inr{tg3p.fwd_prj(ds, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), R, Bk.Quan.Q2{}, hb, qt, a, b, {==}, hvv, fwt)},
                tg3p.lv_child(Bk.Quan.Q2{}, ds, es, body, ss2, v, qt, a, b, ev, hqt, hl1))}
        case Inr{p}:
          Inr{p}

# V7f: the two field cells of a rooted Tup cell are rooted in the same root list, after the two register sets
def tg3p.kid_b(+RR: List<&2, Hp.Rt>, +S: Cr.Cir.State, +nr: Nat, +c: U32,
  +hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(S)), Lg.St.cells(S), c, 0n) == True{} : Bool},
  +hb2: {U32.is_zero(U32.and(Hp.V.mask(Lg.St.cells(S), c), Hp.V.bit(2n))) == False{} : Bool},
  +hb3: {U32.is_zero(U32.and(Hp.V.mask(Lg.St.cells(S), c), Hp.V.bit(3n))) == False{} : Bool},
  +h: {STM.stm.RtInB(RR, S, c) == True{} : Bool}) ->
  {STM.stm.RtInB(RR, Lg.St.set(Lg.St.set(S, nr, Hp.Fd(2n, Lg.St.cells(S), c)), 1n+nr, Hp.Fd(3n, Lg.St.cells(S), c)), Hp.Fd(2n, Lg.St.cells(S), c)) &&
    STM.stm.RtInB(RR, Lg.St.set(Lg.St.set(S, nr, Hp.Fd(2n, Lg.St.cells(S), c)), 1n+nr, Hp.Fd(3n, Lg.St.cells(S), c)), Hp.Fd(3n, Lg.St.cells(S), c)) == True{} : Bool}:
  +c2 = Hp.Fd(2n, Lg.St.cells(S), c)
  +c3 = Hp.Fd(3n, Lg.St.cells(S), c)
  +S1 = Lg.St.set(S, nr, c2)
  +S2 = Lg.St.set(S1, 1n+nr, c3)
  K.bool.and_i(STM.stm.RtInB(RR, S2, c2), STM.stm.RtInB(RR, S2, c3),
    tg3p.rtinb_set(S1, RR, c2, 1n+nr, c3, tg3p.rtinb_set(S, RR, c2, nr, c2,
      tg3p.b_of_rtin(RR, S, c2, SE.se.rtin.field(RR, S, c, 0n, 2n, hrc, hb2, STM.stm.rtin_of_b(RR, S, c, h))))),
    tg3p.rtinb_set(S1, RR, c3, 1n+nr, c3, tg3p.rtinb_set(S, RR, c3, nr, c2,
      tg3p.b_of_rtin(RR, S, c3, SE.se.rtin.field(RR, S, c, 0n, 3n, hrc, hb3, STM.stm.rtin_of_b(RR, S, c, h))))))

def tg3p.kids_rt(+S: Cr.Cir.State, +nr: Nat, +c: U32, +R0: List<&2, Hp.Rt>, +R2: List<&2, Hp.Rt>,
  +eR: {R2 == R0 : List<&2, Hp.Rt>},
  +hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(S)), Lg.St.cells(S), c, 0n) == True{} : Bool},
  +hb2: {U32.is_zero(U32.and(Hp.V.mask(Lg.St.cells(S), c), Hp.V.bit(2n))) == False{} : Bool},
  +hb3: {U32.is_zero(U32.and(Hp.V.mask(Lg.St.cells(S), c), Hp.V.bit(3n))) == False{} : Bool},
  +hcA: {Lg.St.reg(Lg.St.set(Lg.St.set(S, nr, Hp.Fd(2n, Lg.St.cells(S), c)), 1n+nr, Hp.Fd(3n, Lg.St.cells(S), c)), nr) == Hp.Fd(2n, Lg.St.cells(S), c) : U32},
  +hcB: {Lg.St.reg(Lg.St.set(Lg.St.set(S, nr, Hp.Fd(2n, Lg.St.cells(S), c)), 1n+nr, Hp.Fd(3n, Lg.St.cells(S), c)), 1n+nr) == Hp.Fd(3n, Lg.St.cells(S), c) : U32},
  +hR: {STM.stm.RtInB(R0, S, c) || STM.stm.RtInB(SBR.sbr.Rts(), S, c) == True{} : Bool}) ->
  {STM.stm.ScRt1(Cg.Cg.Scrut.cell{nr}, Lg.St.set(Lg.St.set(S, nr, Hp.Fd(2n, Lg.St.cells(S), c)), 1n+nr, Hp.Fd(3n, Lg.St.cells(S), c)), R2) &&
    STM.stm.ScRt1(Cg.Cg.Scrut.cell{1n+nr}, Lg.St.set(Lg.St.set(S, nr, Hp.Fd(2n, Lg.St.cells(S), c)), 1n+nr, Hp.Fd(3n, Lg.St.cells(S), c)), R2) == True{} : Bool}:
  +c2 = Hp.Fd(2n, Lg.St.cells(S), c)
  +c3 = Hp.Fd(3n, Lg.St.cells(S), c)
  +S2 = Lg.St.set(Lg.St.set(S, nr, c2), 1n+nr, c3)
  +SR = SBR.sbr.Rts()
  +rA = Lg.St.reg(S2, nr)
  +rB = Lg.St.reg(S2, 1n+nr)
  +GA = STM.stm.ScRt1(Cg.Cg.Scrut.cell{nr}, S2, R2)
  +GB = STM.stm.ScRt1(Cg.Cg.Scrut.cell{1n+nr}, S2, R2)
  K.bool.case(STM.stm.RtInB(R0, S, c), {GA && GB == True{} : Bool},
    h0 =>
      +p = tg3p.kid_b(R0, S, nr, c, hrc, hb2, hb3, h0)
      +bA = K.bool.and_l(STM.stm.RtInB(R0, S2, c2), STM.stm.RtInB(R0, S2, c3), p)
      +bB = K.bool.and_r(STM.stm.RtInB(R0, S2, c2), STM.stm.RtInB(R0, S2, c3), p)
      K.bool.and_i(GA, GB,
        K.bool.or_l(STM.stm.RtInB(R2, S2, rA), STM.stm.StB(S2, rA),
          (%Equal.sym(U32, rA, c2, hcA) : {STM.stm.RtInB(R2, S2, _) == True{} : Bool};
            (%Equal.sym(List<&2, Hp.Rt>, R2, R0, eR) : {STM.stm.RtInB(_, S2, c2) == True{} : Bool}; bA))),
        K.bool.or_l(STM.stm.RtInB(R2, S2, rB), STM.stm.StB(S2, rB),
          (%Equal.sym(U32, rB, c3, hcB) : {STM.stm.RtInB(R2, S2, _) == True{} : Bool};
            (%Equal.sym(List<&2, Hp.Rt>, R2, R0, eR) : {STM.stm.RtInB(_, S2, c3) == True{} : Bool}; bB)))),
    n0 =>
      +h1 = {(%n0 : {_ || STM.stm.RtInB(SBR.sbr.Rts(), S, c) == True{} : Bool}; hR) : {STM.stm.RtInB(SBR.sbr.Rts(), S, c) == True{} : Bool}}
      +p = tg3p.kid_b(SR, S, nr, c, hrc, hb2, hb3, h1)
      +bA = K.bool.and_l(STM.stm.RtInB(SR, S2, c2), STM.stm.RtInB(SR, S2, c3), p)
      +bB = K.bool.and_r(STM.stm.RtInB(SR, S2, c2), STM.stm.RtInB(SR, S2, c3), p)
      K.bool.and_i(GA, GB,
        K.bool.or_r(STM.stm.RtInB(R2, S2, rA), STM.stm.StB(S2, rA),
          K.bool.or_r(U32.is_eq(rA, Mc.I.lab(Mc.N.unit())), STM.stm.RtInB(SR, S2, rA),
            (%Equal.sym(U32, rA, c2, hcA) : {STM.stm.RtInB(SR, S2, _) == True{} : Bool}; bA))),
        K.bool.or_r(STM.stm.RtInB(R2, S2, rB), STM.stm.StB(S2, rB),
          K.bool.or_r(U32.is_eq(rB, Mc.I.lab(Mc.N.unit())), STM.stm.RtInB(SR, S2, rB),
            (%Equal.sym(U32, rB, c3, hcB) : {STM.stm.RtInB(SR, S2, _) == True{} : Bool}; bB)))))

# the then branch: two field sets, then the child
def tg3p.then_kids(st: Cr.Cir.State,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hih: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}},
    owned, next_p, 2n+nr, body, sb, mrb, ulb, False{}),
  +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hpre1: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 2n+nr), next_p, loop_in, st, L, es,
    Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool},
  +hhd1: {(El.Quan.live(q2) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  hER: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{body}, bd),
  +c: U32,
  +hreg: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hic: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hrlt: {Nat.is_lt(r, nr) == True{} : Bool},
  +hn: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hmr: {Nat.is_le(Cg.Cg.nat_max(mrb, 2n+nr), nregs) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +hR: {STM.stm.RtInB(SX.sx.Roots(st, os, p_args, rs_caller), st, c) || STM.stm.RtInB(SBR.sbr.Rts(), st, c) == True{} : Bool},
  +hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) == True{} : Bool},
  +hmk: {Hp.V.mask(Lg.St.cells(st), c) == Hs.Tbl.mask(10) : U32},
  +qt: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +ev: {v == Bk.Term.Tup{qt, a, b} : Bk.Term},
  +hqt: {El.Quan.live(qt) == True{} : Bool},
  +h2: {Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), c)) &&
      SS.V.held.at(x, meta, st, Hp.Fd(2n, Lg.St.cells(st), c), 0n, a) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool},
  +h3: {Hp.V.in(x, st, L, Hp.Fd(3n, Lg.St.cells(st), c)) &&
      SS.V.held.at(x, meta, st, Hp.Fd(3n, Lg.St.cells(st), c), 0n, b) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(nr, Mc.M.f(2n, Mc.M.g(r))), Mc.M.set(1n+nr, Mc.M.f(3n, Mc.M.g(r))), sb]), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      +ar = Cg.Cg.ctx.arity(ctx)
      +sk = SE.se.ctx.self_k(ctx)
      +qm = SE.se.ctx.qmask(ctx)
      +ds = Hp.Cx.ds(x)
      +funcs = R.Funcs(extra)
      Q : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulb, loop_in, S, p_args, rs_caller, sp, fs, bd, st2)
      +mr = Cg.Cg.nat_max(mrb, 2n+nr)
      +c2 = Hp.Fd(2n, cells, c)
      +c3 = Hp.Fd(3n, cells, c)
      +S1 = Lg.St.set(S, nr, c2)
      +S2 = Lg.St.set(S1, 1n+nr, c3)
      +sc0 : STM.STM.Sc = STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}
      +ss0 : List<&2, STM.STM.Sc> = Con{sc0, ss2}
      +hnr2 = SE.se.nat_max_le_r(mrb, 2n+nr, nregs, hmr)
      +hmrb = SE.se.nat_max_le_l(mrb, 2n+nr, nregs, hmr)
      +h12 : {Nat.is_le(1n+nr, 2n+nr) == True{} : Bool} = SE.se.nat_le_succ_r(1n+nr, 1n+nr, SE.se.nat_le_refl(1n+nr))
      +hk1lt : {Nat.is_lt(nr, nregs) == True{} : Bool} = SE.se.nat_lt_of_succ_le(nr, nregs, SE.se.nat_le_trans(1n+nr, 2n+nr, nregs, h12, hnr2))
      +hk2lt : {Nat.is_lt(1n+nr, nregs) == True{} : Bool} = SE.se.nat_lt_of_succ_le(1n+nr, nregs, hnr2)
      +hltS : {Nat.is_lt(nr, Lg.St.nregs(S)) == True{} : Bool} = SE.se.nat_lt_via(nr, nregs, Lg.St.nregs(S), hk1lt, hn)
      +hltS1 : {Nat.is_lt(1n+nr, Lg.St.nregs(S1)) == True{} : Bool} =
        (%Equal.sym(Nat, Lg.St.nregs(S1), Lg.St.nregs(S), SE.se.tr.st_set_nregs(S, nr, c2)) : {Nat.is_lt(1n+nr, _) == True{} : Bool};
          SE.se.nat_lt_via(1n+nr, nregs, Lg.St.nregs(S), hk2lt, hn))
      +ev2 = UP.up.eval_field(True{}, 2n, Mc.M.g(r), S, c, hreg, hic)
      +hne_r : {Nat.is_eq(nr, r) == False{} : Bool} = SE.se.nat_ne_gt(nr, r, hrlt)
      +hreg1 : {Lg.Reg(S1, r) == Some{c} : Maybe<&2, U32>} =
        Equal.trans(Maybe<&2, U32>, Lg.Reg(S1, r), Lg.Reg(S, r), Some{c}, UP.up.reg_set_ne(S, nr, c2, r, hltS, hne_r), hreg)
      +hic1 : {Lg.St.is_cell(S1, c) == True{} : Bool} = hic
      +ev3 = UP.up.eval_field(True{}, 3n, Mc.M.g(r), S1, c, hreg1, hic1)
      +hne_s : {Nat.is_eq(1n+nr, nr) == False{} : Bool} = SE.se.nat_ne_gt(1n+nr, nr, SX.sx.nat.lt_succ(nr))
      +hcA : {Lg.St.reg(S2, nr) == c2 : U32} = Equal.trans(U32, Lg.St.reg(S2, nr), Lg.St.reg(S1, nr), c2,
        SE.se.tr.st_set_reg_miss(S1, 1n+nr, nr, c3, hne_s), SE.se.tr.st_set_reg_hit(S, nr, c2, hltS))
      +hcB : {Lg.St.reg(S2, 1n+nr) == c3 : U32} = SE.se.tr.st_set_reg_hit(S1, 1n+nr, c3, hltS1)
      +F = Cg.Cg.r.first(ar)
      +ltA : {Nat.is_lt(nr, 2n+nr) == True{} : Bool} = SE.se.nat_lt_of_succ_le(nr, 2n+nr, h12)
      +herv1 : {SS.EnvRegValid(ar, 2n+nr, nr) == True{} : Bool} =
        K.bool.or_r(Nat.is_lt(nr, ar), Nat.is_le(F, nr) && Nat.is_lt(nr, 2n+nr), K.bool.and_i(Nat.is_le(F, nr), Nat.is_lt(nr, 2n+nr), har, ltA))
      +herv2 : {SS.EnvRegValid(ar, 2n+nr, 1n+nr) == True{} : Bool} =
        K.bool.or_r(Nat.is_lt(1n+nr, ar), Nat.is_le(F, 1n+nr) && Nat.is_lt(1n+nr, 2n+nr),
          K.bool.and_i(Nat.is_le(F, 1n+nr), Nat.is_lt(1n+nr, 2n+nr), SE.se.nat_le_succ_r(F, nr, har), SX.sx.nat.lt_succ(1n+nr)))
      +fqa = tg3p.fq(qt, q2)
      +ss1 : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.cell{nr}, fqa, a}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{1n+nr}, q2, b}, ss2}}
      +sc1 = tg3p.kid_sc(S, x, meta, ar, 2n+nr, L, nr, c2, 1n+nr, c3, nr, c2, fqa, a, herv1, hcA, h2)
      +sc2 = tg3p.kid_sc(S, x, meta, ar, 2n+nr, L, nr, c2, 1n+nr, c3, 1n+nr, c3, q2, b, herv2, hcB, h3)
      hVAB : {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
          {(Bool.not(El.Quan.live(fqa)) || El.Eval.vals(ds, a, False{})) && (Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, b, False{})) == True{} : Bool} =
        +hv0 => (
          +hv1 : {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, Bk.Term.Tup{qt, a, b}, False{}) == True{} : Bool} =
            (%ev : {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, _, False{}) == True{} : Bool}; hv0)
          K.bool.and_i(Bool.not(El.Quan.live(fqa)) || El.Eval.vals(ds, a, False{}), Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, b, False{}),
            tg3p.kva(q2, qt, ds, a, b, hqt, hv1), tg3p.kvb(q2, qt, ds, a, b, hv1)))
      +P1 = tg3p.pre_set(x, meta, nregs, ctx, nr, mr, mr, next_p, loop_in, S, L, es, ss0, os, p_args, rs_caller, sp, fs, bd,
        Bk.Term.Prj{body}, nr, c2, SE.se.nat_le_refl(nr), hk1lt, hmr, hpre1)
      +P2 = tg3p.pre_set(x, meta, nregs, ctx, 1n+nr, mr, mrb, next_p, loop_in, S1, L, es, ss0, os, p_args, rs_caller, sp, fs, bd,
        Bk.Term.Prj{body}, 1n+nr, c3, SE.se.nat_le_refl(1n+nr), hk2lt, hmrb, P1)
      +len = List.length(&2, El.Arg, p_args)
      +hpl = K.bool.and_l(Nat.is_eq(len, ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
      +R0 = SX.sx.Roots(S, os, p_args, rs_caller)
      +R2 = SX.sx.Roots(S2, os, p_args, rs_caller)
      +eR : {R2 == R0 : List<&2, Hp.Rt>} = Equal.trans(List<&2, Hp.Rt>, R2, SX.sx.Roots(S1, os, p_args, rs_caller), R0,
        tg3p.roots_set(S1, 1n+nr, c3, ar, nr, os, p_args, rs_caller, har, SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr)), hos, hpl),
        tg3p.roots_set(S, nr, c2, ar, nr, os, p_args, rs_caller, har, SE.se.nat_le_refl(nr), hos, hpl))
      +hb2 : {U32.is_zero(U32.and(Hp.V.mask(cells, c), Hp.V.bit(2n))) == False{} : Bool} =
        (%Equal.sym(U32, Hp.V.mask(cells, c), Hs.Tbl.mask(10), hmk) : {U32.is_zero(U32.and(_, Hp.V.bit(2n))) == False{} : Bool}; {==})
      +hb3 : {U32.is_zero(U32.and(Hp.V.mask(cells, c), Hp.V.bit(3n))) == False{} : Bool} =
        (%Equal.sym(U32, Hp.V.mask(cells, c), Hs.Tbl.mask(10), hmk) : {U32.is_zero(U32.and(_, Hp.V.bit(3n))) == False{} : Bool}; {==})
      +hRAB = tg3p.kids_rt(S, nr, c, R0, R2, eR, hrc, hb2, hb3, hcA, hcB, hR)
      +hRA = K.bool.and_l(STM.stm.ScRt1(Cg.Cg.Scrut.cell{nr}, S2, R2), STM.stm.ScRt1(Cg.Cg.Scrut.cell{1n+nr}, S2, R2), hRAB)
      +hRB = K.bool.and_r(STM.stm.ScRt1(Cg.Cg.Scrut.cell{nr}, S2, R2), STM.stm.ScRt1(Cg.Cg.Scrut.cell{1n+nr}, S2, R2), hRAB)
      +hpre2 = tg3p.prj_pre(x, meta, nregs, ctx, 2n+nr, mrb, next_p, loop_in, S2, L, es, Cg.Cg.Scrut.cell{r}, q2, v, ss2, os, p_args,
        rs_caller, sp, fs, bd, body, Cg.Cg.Scrut.cell{nr}, fqa, a, Cg.Cg.Scrut.cell{1n+nr}, q2, b, sc1, sc2, hRA, hRB, hVAB, P2)
      hER1 = tg3p.er_pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, S, L, es, ss0, os, p_args, rs_caller, sp, fs, bd,
        Bk.Term.Prj{body}, nr, c2, SE.se.nat_le_refl(nr), hpre1, hER)
      hER2 = tg3p.er_pre(x, meta, nregs, ctx, 1n+nr, mr, next_p, loop_in, S1, L, es, ss0, os, p_args, rs_caller, sp, fs, bd,
        Bk.Term.Prj{body}, 1n+nr, c3, SE.se.nat_le_refl(1n+nr), P1, hER1)
      +hhd2 = tg3p.hd2(q2, qt, STM.stm.AllLive(ss2), SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, ss2)), hqt, hhd1)
      hw2 = tg3p.hw2(q2, x, meta, extra, ctx, sbody, es, ss2, next_p, p_args, body, r, nr, v, qt, a, b, hw1, fx, ev, hqt, hpo, hhd1)
      +escr1 = Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, z}},
        STM.stm.scs(ss2), scruts, escr2)
      her1 = tg3p.eroom_le(L, Bk.Term.Prj{body}, body, bd,
        SE.se.nat_le_succ_r(Pg.Term.size(body), Pg.Term.size(body), SE.se.nat_le_refl(Pg.Term.size(body))), her)
      hc = hih(S2, L, es, ss1, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, escr1, eown, hpre2, hhd2, hw2, hER2, tb, hfr, her1)
      +el = K.nat.is_eq_ok(len, ar, hpl)
      +hlen0 : {Nat.is_le(len, nr) == True{} : Bool} =
        (%Equal.sym(Nat, len, ar, el) : {Nat.is_le(_, nr) == True{} : Bool};
          SE.se.nat_le_trans(ar, F, nr, SE.se.nat_le_add_l(7n, ar), har))
      +hlen1 : {Nat.is_le(len, 1n+nr) == True{} : Bool} = SE.se.nat_le_succ_r(len, nr, hlen0)
      Q2 : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulb, loop_in, S2, p_args, rs_caller, sp, fs, bd, st2)
      +nop : Cr.Cir.Stmt = Cr.Cir.Stmt.nop{}
      E2 : SS.Exec(x, bd, funcs, Cr.Cir.Stmt.seq{sb, nop}, S2, Q) =
        ST.st.exec.seq(x, bd, funcs, sb, nop, S2, Q,
          ST.st.exec.wk(x, bd, funcs, sb, S2, Q2, s3 => SS.Exec(x, bd, funcs, nop, s3, Q),
            +s3 => hp => ST.st.exec.nop(x, bd, funcs, s3, Q,
              tg3p.post_set(x, meta, nregs, sk, ar, qm, ulb, loop_in, S, nr, c2, p_args, rs_caller, sp, fs, bd, s3, hlen0,
                tg3p.post_set(x, meta, nregs, sk, ar, qm, ulb, loop_in, S1, 1n+nr, c3, p_args, rs_caller, sp, fs, bd, s3, hlen1, hp))),
            hc))
      +set2 : Cr.Cir.Stmt = Mc.M.set(1n+nr, Mc.M.f(3n, Mc.M.g(r)))
      E1 : SS.Exec(x, bd, funcs, Cr.Cir.Stmt.seq{set2, Cr.Cir.Stmt.seq{sb, nop}}, S1, Q) =
        ST.st.exec.seq(x, bd, funcs, set2, Cr.Cir.Stmt.seq{sb, nop}, S1, Q,
          ST.st.exec.set(x, bd, funcs, 1n+nr, Mc.M.f(3n, Mc.M.g(r)), S1, c3, s => SS.Exec(x, bd, funcs, Cr.Cir.Stmt.seq{sb, nop}, s, Q),
            ev3, hltS1, E2))
      ST.st.exec.seq(x, bd, funcs, Mc.M.set(nr, Mc.M.f(2n, Mc.M.g(r))), Cr.Cir.Stmt.seq{set2, Cr.Cir.Stmt.seq{sb, nop}}, S, Q,
        ST.st.exec.set(x, bd, funcs, nr, Mc.M.f(2n, Mc.M.g(r)), S, c2,
          s => SS.Exec(x, bd, funcs, Cr.Cir.Stmt.seq{set2, Cr.Cir.Stmt.seq{sb, nop}}, s, Q), ev2, hltS, E1))


# ERoom is a Bool fact (or Unit): use it twice
def tg3p.er_dup(+L: List<&2, U32>, +t: Bk.Term, bd: SS.Bound, h: SS.ERoom(L, t, bd), -G: Type,
  k: SS.ERoom(L, t, bd) -> SS.ERoom(L, t, bd) -> G) -> G:
  match bd:
    case SS.Bound.any{}:
      k(Unit{}, Unit{})
    case SS.Bound.fin{+a0, +a1, +cap}:
      +h2 : {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.mul(4n, Pg.Term.size(t))), cap) == True{} : Bool} = h
      k(h2, h2)

# the projection node, with the head scrutinee split and the node's facts unpacked
def tg3p.fin(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hih: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}},
    owned, next_p, 2n+nr, body, sb, mrb, ulb, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hpre1: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 2n+nr), next_p, loop_in, st, L, es,
    Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}) == True{} : Bool},
  +hhd1: {(El.Quan.live(q2) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  hER: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{body}, bd),
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 2n+nr), next_p, loop_in, st, L, es,
    Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}>,
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.tup())), Mc.M.ne(Mc.M.q(Mc.M.g(r)), Mc.M.c(0))),
      Mc.M.do([Mc.M.set(nr, Mc.M.f(2n, Mc.M.g(r))), Mc.M.set(1n+nr, Mc.M.f(3n, Mc.M.g(r))), sb]),
      Cg.Cg.bail(ctx, owned)), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match np:
    case STM.STM.NP{pp, +hss, +hnp, +hlv, +hnm, +hsg, +hsr}:
      match pp:
        case STM.STM.PP{ep, +hmr, +hag, +him, +hrm, +hmem, +hvm}:
          match ep:
            case STM.STM.EP{+g1, +g2, +g3, +g4, +g5, +g6, +g7, +g8, +g9}:
              +ar = Cg.Cg.ctx.arity(ctx)
              +funcs = R.Funcs(extra)
              +mr = Cg.Cg.nat_max(mrb, 2n+nr)
              +rs0 : List<&2, Hp.Rt> =
                List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
              +c = Lg.St.reg(st, r)
              +sok = STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.cell{r}, q2, v)
              +hsc = K.bool.and_l(sok, STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
              +a1 = SS.EnvRegValid(ar, nr, r)
              +a2 = Hp.V.in(x, st, L, c)
              +a3 = SS.V.held.at(x, meta, st, c, 0n, v)
              +a4 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
              +s3 = K.bool.and_l(a1 && a2 && a3, a4, hsc)
              +hall = K.bool.and_r(a1 && a2 && a3, a4, hsc)
              +s2 = K.bool.and_l(a1 && a2, a3, s3)
              +hheld = K.bool.and_r(a1 && a2, a3, s3)
              +hin = K.bool.and_r(a1, a2, s2)
              +herv = K.bool.and_l(a1, a2, s2)
              +hn = SE.se.op.cgh_nregs(x, meta, nregs, st, L, rs0, sp, fs, g9)
              +hrlt = SE.se.env_reg_lt(ar, nr, r, herv, g1)
              +hlt : {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool} =
                SE.se.nat_lt_via(r, nr, Lg.St.nregs(st), hrlt, SE.se.nat_le_trans(nr, nregs, Lg.St.nregs(st), g2, hn))
              +hreg = ST.st.reg_some(st, r, hlt)
              +hic = tg3p.in_is_cell(x, meta, nregs, st, L, rs0, sp, fs, c, g9, hin)
              +R0 = SX.sx.Roots(st, os, p_args, rs_caller)
              +hR = K.bool.and_l(STM.stm.ScRt1(Cg.Cg.Scrut.cell{r}, st, R0), STM.stm.ScRt(ss2, st, R0), hsr)
              +hrc = K.bool.and_r(Hp.V.is(SS.V.at(x, meta, st, c, 0n), v), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n), hheld)
              +mp = SX.sx.vm.mp(x, meta, st, hvm)
              +rm = SX.sx.vm.rm(x, meta, st, hvm)
              +Tg = Hp.Tg(Lg.St.cells(st), c)
              +Qn = Hp.Qn(Lg.St.cells(st), c)
              +gr = Mc.M.g(r)
              +et = UP.up.eval_tag(True{}, gr, st, c, hreg, hic)
              +eq0 = UP.up.eval_q(True{}, gr, st, c, hreg, hic)
              +e1 = UP.up.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(gr), Mc.M.c(Mc.T.tup()), st, Tg, Mc.T.tup(), et, {==})
              +e2 = UP.up.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.q(gr), Mc.M.c(0), st, Qn, 0, eq0, {==})
              +hev = UP.up.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(gr), Mc.M.c(Mc.T.tup())), Mc.M.ne(Mc.M.q(gr), Mc.M.c(0)), st,
                Cr.Cir.op.eval(Cr.Cir.Op.eq{}, Tg, Mc.T.tup()), Cr.Cir.op.eval(Cr.Cir.Op.ne{}, Qn, 0), e1, e2)
              Q : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), ulb, loop_in,
                st, p_args, rs_caller, sp, fs, bd, st2)
              +tst : Cr.Cir.Stmt = Mc.M.do([Mc.M.set(nr, Mc.M.f(2n, gr)), Mc.M.set(1n+nr, Mc.M.f(3n, gr)), sb])
              +bst : Cr.Cir.Stmt = Cg.Cg.bail(ctx, owned)
              +cond = Mc.M.and(Mc.M.eq(Mc.M.tag(gr), Mc.M.c(Mc.T.tup())), Mc.M.ne(Mc.M.q(gr), Mc.M.c(0)))
              hb : SS.ERoom(L, Bk.Term.Prj{body}, bd) -> SS.Exec(x, bd, funcs, bst, st, Q) = hx =>
                STM.stm.node_bail(x, meta, extra, nregs, ctx, sbody, fx, nr, mr, next_p, owned, loop_in, ulb, st, L, es,
                  Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{body}, eown, hpre1, hx, kb)
              ht : SS.ERoom(L, Bk.Term.Prj{body}, bd) -> {U32.is_eq(Tg, Mc.T.tup()) == True{} : Bool} -> {U32.is_ne(Qn, 0) == True{} : Bool} -> SS.Exec(x, bd, funcs, tst, st, Q) =
                hy => +e_tg => +e_q =>
                  +etg : {Tg == 10 : U32} = UP.up.u32_eq_ok(Tg, Mc.T.tup(), e_tg)
                  +hmk = tg3p.tup_mask(x, meta, st, c, v, mp, hheld, etg)
                  tg3p.tup_kids(x, meta, st, L, c, v, mp, rm, hheld, hall, etg, SS.Exec(x, bd, funcs, tst, st, Q),
                    +qt => +a => +b => +ev => +eqq => +h2 => +h3 =>
                      tg3p.then_kids(st, x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, sb, mrb, ulb, hih,
                        L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, hpre1, hhd1, hw1, hER, tb, hfr, hy,
                        c, hreg, hic, hrlt, hn, hmr, g1, g6, g7, STM.stm.rtinb_tup2(STM.stm.RtInB(R0, st, c), R0, st, c, v, x, meta, nregs, L, rs0, sp, fs, g9, hheld, (%Equal.sym(Bk.Term, v, Bk.Term.Tup{qt, a, b}, ev) : {STM.stm.is_tup(_) == True{} : Bool}; {==}), {==}, hR), hrc, hmk, qt, a, b, ev,
                        tg3p.qt_live(qt, Qn, eqq, e_q), h2, h3))
              tg3p.er_dup(L, Bk.Term.Prj{body}, bd, her, SS.Exec(x, bd, funcs, Mc.M.if(cond, tst, bst), st, Q),
                herA => herB => SE.se.exec.if(x, bd, funcs, cond, tst, bst, st,
                  U32.and(Bool.to_u32(U32.is_eq(Tg, Mc.T.tup())), Bool.to_u32(U32.is_ne(Qn, 0))), Q, hev,
                  tg3p.gsel(U32.is_eq(Tg, Mc.T.tup()), U32.is_ne(Qn, 0), z => SS.Exec(x, bd, funcs, z, st, Q), bst, tst, ht(herA), hb(herB))))

def tg3p.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hih: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}},
    owned, next_p, 2n+nr, body, sb, mrb, ulb, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +ss: List<&2, STM.STM.Sc>,
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 2n+nr), next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd,
    Bk.Term.Prj{body}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Prj{body}, ss), STM.stm.HeadOk(Bk.Term.Prj{body}, ss)) ||
    SG.tg5.Ef(Bk.Term.Prj{body}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{body}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  hER: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{body}, bd),
  shp: tg3p.Sh(ss, Cg.Cg.Scrut.cell{r}, scruts),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.tup())), Mc.M.ne(Mc.M.q(Mc.M.g(r)), Mc.M.c(0))),
      Mc.M.do([Mc.M.set(nr, Mc.M.f(2n, Mc.M.g(r))), Mc.M.set(1n+nr, Mc.M.f(3n, Mc.M.g(r))), sb]),
      Cg.Cg.bail(ctx, owned)), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  (+q2, r1) = shp
  (+v, r2) = r1
  (+ss2, r3) = r2
  (+ess, +escr2) = r3
  +mr = Cg.Cg.nat_max(mrb, 2n+nr)
  +sc0 : STM.STM.Sc = STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}
  +t : Bk.Term = Bk.Term.Prj{body}
  +hpre1 : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool} =
    (%ess : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, _, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}; hpre)
  +hhd1 : {(El.Quan.live(q2) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool} =
    (%ess : {Bool.pick(Bool, False{}, STM.stm.BindOk(t, _), STM.stm.HeadOk(t, _)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, _)) == True{} : Bool}; hhd)
  hw1 : STM.stm.W2(Hp.Cx.ds(x), t, es, Con{sc0, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
    (%ess : STM.stm.W2(Hp.Cx.ds(x), t, es, _, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
  tg3p.fin(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, sb, mrb, ulb, hih, st, L, es, os, p_args,
    rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, hpre1, hhd1, hw1, hER, tb, hfr, her,
    STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, t, hpre1), kb)

def tg3p.plain.sem(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +body: Bk.Term,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  hih: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}},
    owned, next_p, 2n+nr, body, sb, mrb, ulb, False{}),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, False{},
    Cg.Cg.out.plain_prj(ctx, owned, r, nr, 1n+nr, nr, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb})):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => hER => tb => hfr => her =>
    tg3p.go(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, sb, mrb, ulb, hih, st, L, es, os, p_args,
      rs_caller, sp, fs, bd, loop_in, eenv, eown, ss, hpre, hhd, hw, hER, tb, hfr, her,
      tg3p.sh(ss, Cg.Cg.Scrut.cell{r}, scruts, escr), kb)
