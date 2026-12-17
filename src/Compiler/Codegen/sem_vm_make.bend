# compiler: the CgH form of R.make.spec on the real function state
# =================================================================
#
# sem_expr's MakeSS, with the MetaPrimOk, RefMetaOk and ImgOK.cg premises
# that CgH does not give, and dst < nregs(st) (else the Cir make traps). It
# runs sem_prims' tot.make.fn on the real state, with the VM caller regs
# CallerRegs(sp) as the heap view, and moves CgH to the VM heap invariant and
# back through sem_vm_dec's vmd.cgh.fwd / vmd.cgh.bwd.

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
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ../Machine/routines/prims.bend as RP
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_prims.bend as SP
import ./sem_vm.bend as VM
import ./sem_vm_dec.bend as VD

# =============================================================================
# 1. The statement
# =============================================================================

# the post of MakeSSB (the body of sem_expr's MakeB)
def vmk.MakeB(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +dst: Nat, +t: Bk.Term, +A: U32, +s1: Cr.Cir.State) -> Bool:
  SS.CgH(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{A, 0n, t}, rs}, sp, fs, []) && SS.SameFixed(st, s1) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) &&
    Lg.St.kept(st, s1, [dst]) && U32.is_eq(Lg.St.reg(s1, dst), A) &&
    Nat.is_le(R.Stat(s1), R.Stat(st)) && R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) &&
    SS.Kept(st, s1, rs)

def MakeSSB(+extra: List<&2, Cr.Cir.Func>) -> Type:
  @+x:Hp.Cx -> @+meta:Mc.Img.Trie -> @+nregs:Nat -> @+st:Cr.Cir.State -> @+L:List<&2, U32> ->
  @+rs:List<&2, Hp.Rt> -> @+ps:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> ->
  @+dst:Nat -> @+h:Cr.Cir.Expr -> @+a:Cr.Cir.Expr -> @+b:Cr.Cir.Expr ->
  @+hv:U32 -> @+av:U32 -> @+bv:U32 -> @+t:Bk.Term ->
  @+mp:VM.MetaPrimOk(x, meta) ->
  @+rm:VM.RefMetaOk(x, meta, Lg.St.cells(st)) ->
  @+hic:{Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool} ->
  @+hdst:{Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool} ->
  {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool} ->
  {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, ps, rs), sp, fs, []) == True{} : Bool} ->
  {Cr.Cir.eval.in(True{}, h, st) == Some{hv} : Maybe<&2, U32>} ->
  {Cr.Cir.eval.in(True{}, a, st) == Some{av} : Maybe<&2, U32>} ->
  {Cr.Cir.eval.in(True{}, b, st) == Some{bv} : Maybe<&2, U32>} ->
  {U32.is_eq(U32.and(hv, 63), Mc.T.ref()) == False{} : Bool} ->
  {U32.is_eq(U32.and(hv, 63), Mc.K.free()) == False{} : Bool} ->
  {Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(st)) &&
    R.Node.ok(x, R.Make.st(st, 0n, Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(st), ps, t) == True{} : Bool} ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.make(dst, h, a, b), st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    s1 => {SS.CgH(x, meta, nregs, s1, Con{R.Alloc.cell(st), L}, Con{Hp.Rt{R.Alloc.cell(st), 0n, t}, rs}, sp, fs, []) &&
      SS.SameFixed(st, s1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) &&
      Lg.St.kept(st, s1, [dst]) && U32.is_eq(Lg.St.reg(s1, dst), R.Alloc.cell(st)) &&
      Nat.is_le(R.Stat(s1), R.Stat(st)) && R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) &&
      SS.Kept(st, s1, rs) == True{} : Bool}, Lg.No)

# =============================================================================
# 2. Small facts
# =============================================================================

def vmk.hst_reg_sp(+sp: U32, st: Cr.Cir.State) ->
  {Lg.St.reg(SP.HSt(VM.CallerRegs(sp), st), Mc.R.sp()) == sp : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# a make writes the same cells on st and on its VM view
def vmk.make_cells_of(z: Bool, +regs: List<&2, U32>, +crg: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32,
  +first: U32, +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32, +r: Nat, +r2: Nat, +c: Cr.Cir.Cell) ->
  {Lg.St.cells(R.Make.st.of(z, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, r, c)) ==
    Lg.St.cells(R.Make.st.of(z, Cr.Cir.State{crg, cells, free, next, first, image, pages, limit, input, out, outn}, r2, c)) : Cr.Cir.Cells}:
  match z:
    case False{}:
      {==}
    case True{}:
      {==}

def vmk.make_cells_hst(+crg: List<&2, U32>, st: Cr.Cir.State, +r: Nat, +r2: Nat, +c: Cr.Cir.Cell) ->
  {Lg.St.cells(R.Make.st(st, r, c)) == Lg.St.cells(R.Make.st(SP.HSt(crg, st), r2, c)) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      vmk.make_cells_of(U32.is_zero(free), regs, crg, cells, free, next, first, image, pages, limit, input, out, outn, r, r2, c)

# the cells that the roots rs read are all in (Cov), so the fresh cell is none of them
def vmk.rts_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ps: List<&2, Hp.Rt>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>,
  +hH: {Hp.H(x, st, L, List.append(&2, Hp.Rt, ps, rs), fs, []) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L) == True{} : Bool}:
  +prs = List.append(&2, Hp.Rt, ps, rs)
  +held = Hp.V.held(st, prs, fs, [])
  +hcov = VM.vm.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, prs) && Hp.Clo(x, st, L) && Hp.Rts(prs, x, st) &&
      Hp.Frs(fs, x, st) && Hp.Chs([], x, st),
    Hp.Cov(x, st, L, prs, fs, []), hH)
  +hc2 = VM.vm.and_l(Hp.Cov.go(L, Lg.St.cells(st), held) && Hp.V.all.in(held, x, st, L),
    Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov)
  +hin0 = VM.vm.and_r(Hp.Cov.go(L, Lg.St.cells(st), held), Hp.V.all.in(held, x, st, L), hc2)
  +hin1 = RP.pr.all_in_app_l(Hp.Rts.cells(prs, st),
    List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells([], st)), x, st, L, hin0)
  +hin2 : {Hp.V.all.in(List.append(&2, U32, Hp.Rts.cells(ps, st), Hp.Rts.cells(rs, st)), x, st, L) == True{} : Bool} =
    %RP.pr.rts_cells_app(ps, rs, st) : {Hp.V.all.in(_, x, st, L) == True{} : Bool}
    hin1
  RP.pr.all_in_app_r(Hp.Rts.cells(ps, st), Hp.Rts.cells(rs, st), x, st, L, hin2)

# make keeps the cells of the roots rs
def vmk.kept(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>, +ps: List<&2, Hp.Rt>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +dst: Nat, +c: Cr.Cir.Cell,
  +hH: {Hp.H(x, SP.HSt(crg, st), L, List.append(&2, Hp.Rt, ps, rs), fs, []) == True{} : Bool},
  +hle: {U32.is_le(Lg.St.next(st), Lg.St.next(R.Make.st(st, dst, c))) == True{} : Bool}) ->
  {SS.Kept(st, R.Make.st(st, dst, c), rs) == True{} : Bool}:
  +sv = SP.HSt(crg, st)
  +prs = List.append(&2, Hp.Rt, ps, rs)
  +s1 = R.Make.st(st, dst, c)
  +sv1 = R.Make.st(sv, Mc.R.n(), c)
  +hroom = SP.sp.h_room(x, sv, L, prs, fs, [], hH)
  +hin = vmk.rts_in(x, sv, L, ps, rs, fs, hH)
  +ha0 = RP.pr.fresh_agree(Hp.Rts.cells(rs, sv), x, sv, L, Mc.R.n(), c, hroom, hin)
  +ha : {Hp.Agree(Hp.Rts.cells(rs, st), Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool} =
    %VD.vmd.strip_rts_cells(rs, crg, st) : {Hp.Agree(_, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool}
    %SP.sp.hst_cells(crg, st) : {Hp.Agree(Hp.Rts.cells(rs, sv), _, Lg.St.cells(s1)) == True{} : Bool}
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s1), Lg.St.cells(sv1), vmk.make_cells_hst(crg, st, dst, Mc.R.n(), c)) :
      {Hp.Agree(Hp.Rts.cells(rs, sv), Lg.St.cells(sv), _) == True{} : Bool}
    ha0
  VM.vm.and_i(Hp.Agree(Hp.Rts.cells(rs, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(s1))),
    U32.is_le(Lg.St.next(st), Lg.St.next(s1)),
    VD.vmd.k.agree(Hp.Rts.cells(rs, st), Lg.St.cells(st), Lg.St.cells(s1), ha), hle)

def vmk.node_ok_hst(+x: Hp.Cx, +crg: List<&2, U32>, s: Cr.Cir.State, +n: U32, +ps: List<&2, Hp.Rt>, +t: Bk.Term) ->
  {R.Node.ok(x, SP.HSt(crg, s), n, ps, t) == R.Node.ok(x, s, n, ps, t) : Bool}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vmk.not_t(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.bool.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# R.Same, read as its register part and SameFixed
def vmk.and7_k(k: Bool, -a: Bool, -b: Bool, -c: Bool, -d: Bool, -e: Bool, -f: Bool,
  +h: {k && a && b && c && d && e && f == True{} : Bool}) -> {k == True{} : Bool}:
  match k:
    case True{}:
      {==}
    case False{}:
      K.bool.ff({False{} == True{} : Bool}, h)

def vmk.and7_r(k: Bool, +a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool,
  +h: {k && a && b && c && d && e && f == True{} : Bool}) -> {a && b && c && d && e && f == True{} : Bool}:
  match k:
    case True{}:
      h
    case False{}:
      K.bool.ff({a && b && c && d && e && f == True{} : Bool}, h)

def vmk.same_regs(+st: Cr.Cir.State, +s1: Cr.Cir.State, +ws: List<&2, Nat>,
  +h: {R.Same(st, s1, ws) == True{} : Bool}) ->
  {Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(s1), ws, 0n) == True{} : Bool}:
  vmk.and7_k(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(s1), ws, 0n), U32.is_eq(Lg.St.limit(s1), Lg.St.limit(st)),
    Sd.Name.is_eq(Lg.St.input(s1), Lg.St.input(st)), U32.is_eq(Lg.St.first(s1), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(s1), Lg.St.image(st)), U32.is_eq(Lg.St.outn(s1), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(s1), Lg.St.out(st)), h)

def vmk.same_fixed(+st: Cr.Cir.State, +s1: Cr.Cir.State, +ws: List<&2, Nat>,
  +h: {R.Same(st, s1, ws) == True{} : Bool}) ->
  {SS.SameFixed(st, s1) == True{} : Bool}:
  vmk.and7_r(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(s1), ws, 0n), U32.is_eq(Lg.St.limit(s1), Lg.St.limit(st)),
    Sd.Name.is_eq(Lg.St.input(s1), Lg.St.input(st)), U32.is_eq(Lg.St.first(s1), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(s1), Lg.St.image(st)), U32.is_eq(Lg.St.outn(s1), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(s1), Lg.St.out(st)), h)

# =============================================================================
# 3. The post, on s1 = R.Make.st(st, dst, c)
# =============================================================================

def vmk.post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +ps: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +dst: Nat,
  +hv: U32, +av: U32, +bv: U32, +t: Bk.Term,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnr: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hH: {Hp.H(x, SP.HSt(VM.CallerRegs(sp), st), L, List.append(&2, Hp.Rt, ps, rs), fs, []) == True{} : Bool},
  +hnode: {Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(st)) &&
    R.Node.ok(x, R.Make.st(st, 0n, Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(st), ps, t) == True{} : Bool},
  +hn: {U32.is_le(Lg.St.next(R.Make.st(st, dst, Cr.Cir.Cell{hv, 1, av, bv})), 268435456) == True{} : Bool}) ->
  {vmk.MakeB(x, meta, nregs, st, L, rs, sp, fs, dst, t, R.Alloc.cell(st), R.Make.st(st, dst, Cr.Cir.Cell{hv, 1, av, bv})) == True{} : Bool}:
  +crg = VM.CallerRegs(sp)
  +hlen = VM.vm.caller_regs_len(sp)
  +c : Cr.Cir.Cell = Cr.Cir.Cell{hv, 1, av, bv}
  +An = R.Alloc.cell(st)
  +m = Lg.St.cells(st)
  +s0 = R.Make.st(st, 0n, c)
  +s1 = R.Make.st(st, dst, c)
  +sv = SP.HSt(crg, st)
  +hcnt = VM.vm.and_l(Hp.V.counted(Cr.Cir.Cells.set(m, An, c), An), R.Node.ok(x, s0, An, ps, t), hnode)
  +hno0 = VM.vm.and_r(Hp.V.counted(Cr.Cir.Cells.set(m, An, c), An), R.Node.ok(x, s0, An, ps, t), hnode)
  # Node.ok on the VM view of s1
  +e1 : {SP.HSt(crg, s1) == SP.HSt(crg, s0) : Cr.Cir.State} =
    Equal.trans(Cr.Cir.State, SP.HSt(crg, s1),
      Lg.St.set(R.Make.st(sv, Mc.R.n(), c), Mc.R.n(), Lg.St.reg(sv, Mc.R.n())), SP.HSt(crg, s0),
      SP.sp.hst_make(crg, st, dst, c, hlen),
      Equal.sym(Cr.Cir.State, SP.HSt(crg, s0), Lg.St.set(R.Make.st(sv, Mc.R.n(), c), Mc.R.n(), Lg.St.reg(sv, Mc.R.n())),
        SP.sp.hst_make(crg, st, 0n, c, hlen)))
  +e2 = vmk.node_ok_hst(x, crg, s0, An, ps, t)
  +hno1 : {R.Node.ok(x, SP.HSt(crg, s1), An, ps, t) == True{} : Bool} =
    %Equal.sym(Cr.Cir.State, SP.HSt(crg, s1), SP.HSt(crg, s0), e1) : {R.Node.ok(x, _, An, ps, t) == True{} : Bool}
    %Equal.sym(Bool, R.Node.ok(x, SP.HSt(crg, s0), An, ps, t), R.Node.ok(x, s0, An, ps, t), e2) : {_ == True{} : Bool}
    hno0
  # the new cell is not STATIC
  +hcs = K.bool.and_l(U32.is_lt(Hp.Tg(Cr.Cir.Cells.set(m, An, c), An), 25) &&
      Bool.not(Hp.Fl(Cr.Cir.Cells.set(m, An, c), An, Mc.F.static())),
    Bool.not(Hp.Fl(Cr.Cir.Cells.set(m, An, c), An, Mc.F.build())), hcnt)
  +hns0 = vmk.not_t(Hp.Fl(Cr.Cir.Cells.set(m, An, c), An, Mc.F.static()),
    K.bool.and_r(U32.is_lt(Hp.Tg(Cr.Cir.Cells.set(m, An, c), An), 25),
      Bool.not(Hp.Fl(Cr.Cir.Cells.set(m, An, c), An, Mc.F.static())), hcs))
  +hns : {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, c), Mc.F.static()), 0) == False{} : Bool} =
    %SP.sp.u32_get_set_eq(m, An, c) : {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0) == False{} : Bool}
    hns0
  +hc : {U32.is_eq(Cr.Cir.Cell.get(1n, c), 1) && Hp.V.counted(Cr.Cir.Cells.set(m, An, c), An) &&
      R.Node.ok(x, SP.HSt(crg, s1), An, ps, t) == True{} : Bool} =
    VM.vm.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, c), 1) && Hp.V.counted(Cr.Cir.Cells.set(m, An, c), An),
      R.Node.ok(x, SP.HSt(crg, s1), An, ps, t),
      VM.vm.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, c), 1), Hp.V.counted(Cr.Cir.Cells.set(m, An, c), An), {==}, hcnt),
      hno1)
  +hroom = SP.sp.h_room(x, sv, L, List.append(&2, Hp.Rt, ps, rs), fs, [], hH)
  +ap = SP.sp.alloc_post_make(x, crg, st, L, rs, fs, [], dst, c, ps, t, hH, hn, hns, hc)
  SP.sp.alloc_post_elim(x, crg, st, s1, L, Con{An, L}, Con{Hp.Rt{An, 0n, t}, rs}, fs, [], [dst], 1n+List.length(&2, U32, L),
    {vmk.MakeB(x, meta, nregs, st, L, rs, sp, fs, dst, t, An, s1) == True{} : Bool}, ap,
    +hh2 => +hsm => +_ => +hhw => +hst => +him =>
      +rm1 = VM.vm.ref_meta.agree(x, meta, m, Lg.St.cells(s1), rm, him)
      +hnr1 : {Nat.is_le(nregs, Lg.St.nregs(s1)) == True{} : Bool} =
        %Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), RP.pr.make_nregs(st, dst, c)) : {Nat.is_le(nregs, _) == True{} : Bool}
        hnr
      +hcg1 = VD.vmd.cgh.bwd(x, meta, nregs, crg, s1, Con{An, L}, Con{Hp.Rt{An, 0n, t}, rs}, sp, fs, [], rm1, hnr1,
        vmk.hst_reg_sp(sp, s1), hh2)
      +hfx = vmk.same_fixed(st, s1, [dst], hsm)
      +hrk = vmk.same_regs(st, s1, [dst], hsm)
      # next only grows
      +sv2 = R.Make.st(sv, Mc.R.n(), c)
      +em = SP.sp.hst_make(crg, st, dst, c, hlen)
      +enx : {Lg.St.next(s1) == Lg.St.next(sv2) : U32} =
        Equal.trans(U32, Lg.St.next(s1), Lg.St.next(SP.HSt(crg, s1)), Lg.St.next(sv2),
          Equal.sym(U32, Lg.St.next(SP.HSt(crg, s1)), Lg.St.next(s1), SP.sp.hst_next(crg, s1)),
          Equal.trans(U32, Lg.St.next(SP.HSt(crg, s1)), Lg.St.next(Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n()))), Lg.St.next(sv2),
            Equal.cong(Cr.Cir.State, U32, z => Lg.St.next(z), SP.HSt(crg, s1), Lg.St.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n())), em),
            Lg.next.set(sv2, Mc.R.n(), Lg.St.reg(sv, Mc.R.n()))))
      +hle0 = RP.pr.fresh_next_le(x, sv, L, Mc.R.n(), c, hroom)
      +hle : {U32.is_le(Lg.St.next(st), Lg.St.next(s1)) == True{} : Bool} =
        %SP.sp.hst_next(crg, st) :
          {U32.is_le(_, Lg.St.next(s1)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.next(s1), Lg.St.next(sv2), enx) :
          {U32.is_le(Lg.St.next(sv), _) == True{} : Bool}
        hle0
      +hkept : {Lg.St.kept(st, s1, [dst]) == True{} : Bool} =
        VM.vm.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(s1), [dst], 0n), U32.is_le(Lg.St.next(st), Lg.St.next(s1)), hrk, hle)
      # dst holds the new cell
      +hreg : {U32.is_eq(Lg.St.reg(s1, dst), An) == True{} : Bool} =
        %Equal.sym(Maybe<&2, U32>, Lg.Reg(s1, dst), Some{An}, RP.pr.make_reg_self(st, dst, c, hdst)) :
          {U32.is_eq(Maybe.default(&2, U32, _, 0), An) == True{} : Bool}
        SP.sp.u32_eq_refl(An)
      VM.vm.and_i(SS.CgH(x, meta, nregs, s1, Con{An, L}, Con{Hp.Rt{An, 0n, t}, rs}, sp, fs, []) && SS.SameFixed(st, s1) &&
          I.ImgOK.agree(x, m, Lg.St.cells(s1)) && Lg.St.kept(st, s1, [dst]) && U32.is_eq(Lg.St.reg(s1, dst), An) &&
          Nat.is_le(R.Stat(s1), R.Stat(st)) && R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
        SS.Kept(st, s1, rs),
      VM.vm.and_i(SS.CgH(x, meta, nregs, s1, Con{An, L}, Con{Hp.Rt{An, 0n, t}, rs}, sp, fs, []) && SS.SameFixed(st, s1) &&
          I.ImgOK.agree(x, m, Lg.St.cells(s1)) && Lg.St.kept(st, s1, [dst]) && U32.is_eq(Lg.St.reg(s1, dst), An) &&
          Nat.is_le(R.Stat(s1), R.Stat(st)),
        R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
      VM.vm.and_i(SS.CgH(x, meta, nregs, s1, Con{An, L}, Con{Hp.Rt{An, 0n, t}, rs}, sp, fs, []) && SS.SameFixed(st, s1) &&
          I.ImgOK.agree(x, m, Lg.St.cells(s1)) && Lg.St.kept(st, s1, [dst]) && U32.is_eq(Lg.St.reg(s1, dst), An),
        Nat.is_le(R.Stat(s1), R.Stat(st)),
      VM.vm.and_i(SS.CgH(x, meta, nregs, s1, Con{An, L}, Con{Hp.Rt{An, 0n, t}, rs}, sp, fs, []) && SS.SameFixed(st, s1) &&
          I.ImgOK.agree(x, m, Lg.St.cells(s1)) && Lg.St.kept(st, s1, [dst]),
        U32.is_eq(Lg.St.reg(s1, dst), An),
      VM.vm.and_i(SS.CgH(x, meta, nregs, s1, Con{An, L}, Con{Hp.Rt{An, 0n, t}, rs}, sp, fs, []) && SS.SameFixed(st, s1) &&
          I.ImgOK.agree(x, m, Lg.St.cells(s1)),
        Lg.St.kept(st, s1, [dst]),
      VM.vm.and_i(SS.CgH(x, meta, nregs, s1, Con{An, L}, Con{Hp.Rt{An, 0n, t}, rs}, sp, fs, []) && SS.SameFixed(st, s1),
        I.ImgOK.agree(x, m, Lg.St.cells(s1)),
      VM.vm.and_i(SS.CgH(x, meta, nregs, s1, Con{An, L}, Con{Hp.Rt{An, 0n, t}, rs}, sp, fs, []), SS.SameFixed(st, s1),
        hcg1, hfx), him), hkept), hreg), hst), hhw),
      vmk.kept(x, crg, st, L, ps, rs, fs, dst, c, hH, hle)))

# the post of tot.make.fn gives the post of MakeSSB
def vmk.post_of(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +ps: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +dst: Nat,
  +hv: U32, +av: U32, +bv: U32, +t: Bk.Term,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnr: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hH: {Hp.H(x, SP.HSt(VM.CallerRegs(sp), st), L, List.append(&2, Hp.Rt, ps, rs), fs, []) == True{} : Bool},
  +hnode: {Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(st)) &&
    R.Node.ok(x, R.Make.st(st, 0n, Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(st), ps, t) == True{} : Bool},
  +s1: Cr.Cir.State,
  p: {s1 == R.Make.st(st, dst, Cr.Cir.Cell{hv, 1, av, bv}) : Cr.Cir.State} &
    {U32.is_le(Lg.St.next(s1), 268435456) == True{} : Bool}) ->
  {vmk.MakeB(x, meta, nregs, st, L, rs, sp, fs, dst, t, R.Alloc.cell(st), s1) == True{} : Bool}:
  match p:
    case (+e, +hn):
      +s1b = R.Make.st(st, dst, Cr.Cir.Cell{hv, 1, av, bv})
      +hn2 : {U32.is_le(Lg.St.next(s1b), 268435456) == True{} : Bool} =
        (%e : {U32.is_le(Lg.St.next(_), 268435456) == True{} : Bool}; hn)
      %Equal.sym(Cr.Cir.State, s1, s1b, e) :
        {vmk.MakeB(x, meta, nregs, st, L, rs, sp, fs, dst, t, R.Alloc.cell(st), _) == True{} : Bool}
      vmk.post(x, meta, nregs, st, L, rs, ps, sp, fs, dst, hv, av, bv, t, rm, hdst, hnr, hH, hnode, hn2)

# =============================================================================
# 4. The theorem
# =============================================================================

def vmk.make_ss_b(+extra: List<&2, Cr.Cir.Func>) -> MakeSSB(extra):
  x => meta => nregs => st => L => rs => ps => sp => fs => dst => h => a => b => hv => av => bv => t =>
  +mp => +rm => +hic => +hdst => +hnr => +hcg => +hh => +ha => +hb => +_ => +_ => +hnode =>
    +crg = VM.CallerRegs(sp)
    +prs = List.append(&2, Hp.Rt, ps, rs)
    +hH = VD.vmd.cgh.fwd(x, meta, nregs, crg, st, L, prs, sp, fs, [], mp, hic, VM.vm.caller_regs_len(sp), vmk.hst_reg_sp(sp, st), hcg)
    +hroom = SP.sp.h_room(x, SP.HSt(crg, st), L, prs, fs, [], hH)
    +c : Cr.Cir.Cell = Cr.Cir.Cell{hv, 1, av, bv}
    t1 = SP.tot.make.fn(R.Funcs(extra), x, crg, st, L, dst, h, a, b, hv, av, bv, hroom, hdst, hh, ha, hb)
    VM.vm.tot_mono(R.Funcs(extra), True{}, Mc.M.make(dst, h, a, b), st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
      st2 => {st2 == R.Make.st(st, dst, c) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool},
      s1 => {vmk.MakeB(x, meta, nregs, st, L, rs, sp, fs, dst, t, R.Alloc.cell(st), s1) == True{} : Bool},
      Lg.No, t1,
      s1 => p => vmk.post_of(x, meta, nregs, st, L, rs, ps, sp, fs, dst, hv, av, bv, t, rm, hdst, hnr, hH, hnode, s1, p))
