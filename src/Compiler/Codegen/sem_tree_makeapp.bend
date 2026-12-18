# compiler: sma.MakeAppSS (the App node of build_self_apps) from VK.MakeSSB
# =========================================================================
#
# The make of App{quan(w & 1), ta, tb} over the roots of dst and rb is MakeSSB
# with ps = [Rt{reg dst, 0, ta}, Rt{reg rb, 0, tb}]; its node facts are
# sem_prims' sp.node_ok_app, at q = Hp.V.quan(w & 1), whose image quantity is
# w & 1 again.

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
import ../Machine/routines/spec.bend as R
import ../Machine/routines/prims.bend as RP
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_prims.bend as SP
import ./sem_vm.bend as VM
import ./sem_vm_dec.bend as VD
import ./sem_vm_make.bend as VK
import ./sem_expr.bend as SE

# Functions
# ---------

def sma.wand_zero(n: Nat, w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), sma.wand_zero(p, t))
        case WCon{True{}, t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), sma.wand_zero(p, t))

def sma.quan_and1.go(b: Bool, +t: Word(31n)) ->
  {Mc.Img.quan(Hp.V.quan(U32.and(U32{WCon{b, t}}, 1))) == U32.and(U32{WCon{b, t}}, 1) : U32}:
  match b:
    case False{}:
      +ew = Equal.cong(Word(31n), U32, z => U32{WCon{False{}, z}}, Word.and(31n, t, Word.zero(31n)), Word.zero(31n), sma.wand_zero(31n, t))
      %Equal.sym(U32, U32.and(U32{WCon{False{}, t}}, 1), 0, ew) : {Mc.Img.quan(Hp.V.quan(_)) == _ : U32}
      {==}
    case True{}:
      +ew = Equal.cong(Word(31n), U32, z => U32{WCon{True{}, z}}, Word.and(31n, t, Word.zero(31n)), Word.zero(31n), sma.wand_zero(31n, t))
      %Equal.sym(U32, U32.and(U32{WCon{True{}, t}}, 1), 1, ew) : {Mc.Img.quan(Hp.V.quan(_)) == _ : U32}
      {==}

def sma.quan_and1(w: U32) -> {Mc.Img.quan(Hp.V.quan(U32.and(w, 1))) == U32.and(w, 1) : U32}:
  match w:
    case U32{wv}:
      match wv:
        case WCon{b, t}:
          sma.quan_and1.go(b, t)

# the App header's tag is App
def sma.app_tag(+q: Bk.Quan, +m: Cr.Cir.Cells, +cf: U32, +ca: U32) ->
  {U32.and(U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(m, cf), Hp.Fv(m, ca)), 13n)), 63) == Mc.T.app() : U32}:
  +qv = Mc.Img.quan(q)
  +fv = U32.max(Hp.Fv(m, cf), Hp.Fv(m, ca))
  +hv = U32.or(U32.or(Mc.T.app(), U32.shln(qv, 6n)), U32.shln(fv, 13n))
  +ehv : {hv == Mc.Img.header(Mc.T.app(), qv, 0, fv) : U32} =
    Equal.cong(U32, U32, z => U32.or(z, U32.shln(fv, 13n)), U32.or(Mc.T.app(), U32.shln(qv, 6n)), U32.or(U32.or(Mc.T.app(), U32.shln(qv, 6n)), 0),
      Equal.sym(U32, U32.or(U32.or(Mc.T.app(), U32.shln(qv, 6n)), 0), U32.or(Mc.T.app(), U32.shln(qv, 6n)), Hs.mask.or_zero(U32.or(Mc.T.app(), U32.shln(qv, 6n)))))
  +hfv_le = SP.sp.u32_max_le(Hp.Fv(m, cf), Hp.Fv(m, ca), 524287, SP.sp.fv_le_max(Hp.Fd(0n, m, cf)), SP.sp.fv_le_max(Hp.Fd(0n, m, ca)))
  +hfits : {Hs.Hd.fits(Mc.T.app(), qv, 0, fv) == True{} : Bool} =
    SP.sp.and_i(U32.is_lt(Mc.T.app(), 64) && U32.is_lt(qv, 4) && U32.is_eq(U32.and(0, 4294959359), 0), U32.is_lt(fv, 524288),
      SP.sp.and_i(U32.is_lt(Mc.T.app(), 64) && U32.is_lt(qv, 4), U32.is_eq(U32.and(0, 4294959359), 0),
        SP.sp.and_i(U32.is_lt(Mc.T.app(), 64), U32.is_lt(qv, 4), {==}, SP.sp.quan_lt4(q)), {==}),
      SP.sp.fv_lt_524288(fv, hfv_le))
  Equal.trans(U32, Hs.Hd.tag(hv), Hs.Hd.tag(Mc.Img.header(Mc.T.app(), qv, 0, fv)), Mc.T.app(),
    Equal.cong(U32, U32, z => Hs.Hd.tag(z), hv, Mc.Img.header(Mc.T.app(), qv, 0, fv), ehv),
    Hs.hd.tag_of(Mc.T.app(), qv, 0, fv, hfits))

# the App node made by build_self_apps
def sma.app_make(+dst: Nat, +rb: Nat, +q: Bk.Quan) -> Cr.Cir.Stmt:
  Mc.M.make(dst, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n))),
    Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(rb))), Mc.M.c(13))), Mc.M.g(dst), Mc.M.g(rb))

def sma.MakeAppSS(+extra: List<&2, Cr.Cir.Func>) -> Type:
  @+x:Hp.Cx -> @+meta:Mc.Img.Trie -> @+nregs:Nat -> @+st:Cr.Cir.State -> @+L:List<&2, U32> ->
  @+rs:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> -> @+dst:Nat -> @+rb:Nat -> @+q:Bk.Quan ->
  @+ta:Bk.Term -> @+tb:Bk.Term ->
  @+mp:VM.MetaPrimOk(x, meta) ->
  @+rm:VM.RefMetaOk(x, meta, Lg.St.cells(st)) ->
  @+hic:{Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool} ->
  @+hd:{Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool} ->
  @+hb:{Nat.is_lt(rb, Lg.St.nregs(st)) == True{} : Bool} ->
  @+hne:{Nat.is_eq(dst, rb) == False{} : Bool} ->
  @+hh:{SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, dst), 0n, ta}, Con{Hp.Rt{Lg.St.reg(st, rb), 0n, tb}, rs}}, sp, fs, []) == True{} : Bool} ->
  Lg.Tot.go(R.Funcs(extra), True{}, sma.app_make(dst, rb, q), st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    s1 => SE.MakePost(x, meta, nregs, st, L, rs, sp, fs, dst, 0, 0, 0,
      Bk.Term.App{q, ta, tb}, R.Alloc.cell(st), s1), Lg.No)

# MakeAppSS at the quantity value Img.quan(q), before the rewrite to w & 1
def sma.make_q(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +dst: Nat, +rb: Nat, +q: Bk.Quan,
  +ta: Bk.Term, +tb: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hd: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hb: {Nat.is_lt(rb, Lg.St.nregs(st)) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, dst), 0n, ta}, Con{Hp.Rt{Lg.St.reg(st, rb), 0n, tb}, rs}}, sp, fs, []) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{},
    Mc.M.make(dst, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n))),
      Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(rb))), Mc.M.c(13))), Mc.M.g(dst), Mc.M.g(rb)),
    st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    s1 => SE.MakePost(x, meta, nregs, st, L, rs, sp, fs, dst, 0, 0, 0,
      Bk.Term.App{q, ta, tb}, R.Alloc.cell(st), s1), Lg.No):
  +cf = Lg.St.reg(st, dst)
  +ca = Lg.St.reg(st, rb)
  +crg = VM.CallerRegs(sp)
  +ps : List<&2, Hp.Rt> = [Hp.Rt{cf, 0n, ta}, Hp.Rt{ca, 0n, tb}]
  +prs = List.append(&2, Hp.Rt, ps, rs)
  +hH = VD.vmd.cgh.fwd(x, meta, nregs, crg, st, L, prs, sp, fs, [], mp, hic, VM.vm.caller_regs_len(sp), VK.vmk.hst_reg_sp(sp, st), hh)
  +hnr = VM.vm.cgh_room(x, meta, nregs, st, L, prs, sp, fs, [], hh,
    {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool}, _ => hnr => _ => hnr)
  +sv = SP.HSt(crg, st)
  +hroom = SP.sp.h_room(x, sv, L, prs, fs, [], hH)
  +hnext_pos = RP.pr.next_pos(x, sv, SP.sp.room_fix(x, sv, L, hroom))
  +m = Lg.St.cells(st)
  +hv = U32.or(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n)), U32.shln(U32.max(Hp.Fv(m, cf), Hp.Fv(m, ca)), 13n))
  +v : Cr.Cir.Cell = Cr.Cir.Cell{hv, 1, cf, ca}
  +edst = RP.pr.reg_some(st, dst, hd)
  +erb = RP.pr.reg_some(st, rb, hb)
  SP.sp.p_elim({Hp.V.held.at(x, sv, cf, 0n, ta) == True{} : Bool},
    {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), cf), x, sv, L) == True{} : Bool}, Lg.Tot.go(R.Funcs(extra), True{},
    Mc.M.make(dst, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n))),
      Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(rb))), Mc.M.c(13))), Mc.M.g(dst), Mc.M.g(rb)),
    st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    s1 => SE.MakePost(x, meta, nregs, st, L, rs, sp, fs, dst, 0, 0, 0,
      Bk.Term.App{q, ta, tb}, R.Alloc.cell(st), s1), Lg.No),
    SP.sp.h_rts_head_in(x, sv, L, cf, ta, Con{Hp.Rt{ca, 0n, tb}, rs}, fs, [], hH), +_ => +hf_in =>
    SP.sp.p_elim({Hp.V.held.at(x, sv, ca, 0n, tb) == True{} : Bool},
      {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), ca), x, sv, L) == True{} : Bool}, Lg.Tot.go(R.Funcs(extra), True{},
    Mc.M.make(dst, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n))),
      Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(rb))), Mc.M.c(13))), Mc.M.g(dst), Mc.M.g(rb)),
    st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    s1 => SE.MakePost(x, meta, nregs, st, L, rs, sp, fs, dst, 0, 0, 0,
      Bk.Term.App{q, ta, tb}, R.Alloc.cell(st), s1), Lg.No),
      SP.sp.h_rts_head_in(x, sv, L, ca, tb, Con{Hp.Rt{cf, 0n, ta}, rs}, fs, [],
        Hp.h.rts_swap(x, sv, L, [], Hp.Rt{cf, 0n, ta}, Hp.Rt{ca, 0n, tb}, rs, fs, [], hH)), +_ => +ha_in =>
      +hicf_sv = RP.pr.in_is_cell(x, sv, L, cf, hroom, RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), cf), x, sv, L, cf, hf_in,
        RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), cf, hnext_pos)))
      +hica_sv = RP.pr.in_is_cell(x, sv, L, ca, hroom, RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), ca), x, sv, L, ca, ha_in,
        RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), ca, hnext_pos)))
      +hicf : {Lg.St.is_cell(st, cf) == True{} : Bool} = (%SP.sp.hst_is_cell(crg, st, cf) : {_ == True{} : Bool}; hicf_sv)
      +hica : {Lg.St.is_cell(st, ca) == True{} : Bool} = (%SP.sp.hst_is_cell(crg, st, ca) : {_ == True{} : Bool}; hica_sv)
      +ehd = SP.sp.eval_app_hd(st, dst, rb, cf, ca, Mc.Img.quan(q), edst, erb, hicf, hica)
      +egf = SP.sp.eval_get(st, dst, cf, edst)
      +ega = SP.sp.eval_get(st, rb, ca, erb)
      +etg = sma.app_tag(q, m, cf, ca)
      +hnref : {U32.is_eq(U32.and(hv, 63), Mc.T.ref()) == False{} : Bool} =
        (%Equal.sym(U32, U32.and(hv, 63), Mc.T.app(), etg) : {U32.is_eq(_, Mc.T.ref()) == False{} : Bool}; {==})
      +hnfree : {U32.is_eq(U32.and(hv, 63), Mc.K.free()) == False{} : Bool} =
        (%Equal.sym(U32, U32.and(hv, 63), Mc.T.app(), etg) : {U32.is_eq(_, Mc.K.free()) == False{} : Bool}; {==})
      +hno = SP.sp.node_ok_app(x, crg, st, L, rs, fs, [], 0n, q, cf, ca, ta, tb, hH)
      +s0 = R.Make.st(st, 0n, v)
      +t = {Bk.Term.App{q, ta, tb} : Bk.Term}
      +e2 = VK.vmk.node_ok_hst(x, crg, s0, R.Alloc.cell(st), ps, t)
      +hnode : {Hp.V.counted(Cr.Cir.Cells.set(m, R.Alloc.cell(st), v), R.Alloc.cell(st)) &&
          R.Node.ok(x, s0, R.Alloc.cell(st), ps, t) == True{} : Bool} =
        (%e2 : {Hp.V.counted(Cr.Cir.Cells.set(m, R.Alloc.cell(st), v), R.Alloc.cell(st)) && _ == True{} : Bool}; hno)
      VK.vmk.make_ss_b(extra, x, meta, nregs, st, L, rs, ps, sp, fs, dst,
        Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n))),
          Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(rb))), Mc.M.c(13))),
        Mc.M.g(dst), Mc.M.g(rb), hv, cf, ca, t,
        mp, rm, hic, hd, hnr, hh, ehd, egf, ega, hnref, hnfree, hnode)))

def sma.make_app(+extra: List<&2, Cr.Cir.Func>) -> sma.MakeAppSS(extra):
  x => meta => nregs => st => L => rs => sp => fs => dst => rb => q => ta => tb =>
  +mp => +rm => +hic => +hd => +hb => +_ => +hh =>
    sma.make_q(extra, x, meta, nregs, st, L, rs, sp, fs, dst, rb, q, ta, tb, mp, rm, hic, hd, hb, hh)
