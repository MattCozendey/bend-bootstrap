# compiler: fills of sem_expr's make laws (se.op.make_tup, se.op.make_con, se.op.make_succ)
# ========================================================================================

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
import ../Machine/am/impl.bend as AP
import ../Machine/heap/spec.bend as Hp
import ../Machine/heap/count.bend as HpC
import ../Machine/image/spec.bend as I
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./spec.bend as CS
import ./sem_spec.bend as SS
import ./sem_image.bend as Img
import ../Machine/routines/prims.bend as RP
import ./sem_expr.bend as SE
import ../Machine/moves/ret.bend as Ret
import ../Machine/image/impl.bend as IP
import ./sem_prims.bend as SP
import ./sem_vm.bend as VM
import ./sem_vm_dec.bend as VD
import ./sem_vm_make.bend as VMK
import ../Machine/routines/out.bend as RO

# (a local def, so that chkdefs finds this file's law fills)
def ops2.file() -> Unit:
  Unit{}

# Tup nodes in the codegen view
# -----------------------------

# a new Tup{q, ta, tb} cell, of two kids that read as ta and tb one level lower
def ops2.tp.node_held(G: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +n: U32, +ca: U32, +cb: U32, +ta: Bk.Term, +tb: Bk.Term, +q: Bk.Quan,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +etg: {Hp.Tg(m, n) == Mc.T.tup() : U32},
  +eqn: {Hp.Qn(m, n) == Mc.Img.quan(q) : U32},
  +hmk: {Hp.V.mask(m, n) == 3 : U32},
  +h2: {Hp.Fd(2n, m, n) == ca : U32},
  +h3: {Hp.Fd(3n, m, n) == cb : U32},
  +hchk: {SS.V.chk(x, meta, m, n, 0n, Bk.Term.Tup{q, ta, tb}) == True{} : Bool},
  +ha_tm: {SS.V.tm(G, x, meta, m, ca, 0n) == Some{ta} : Maybe<&2, Bk.Term>},
  +hb_tm: {SS.V.tm(G, x, meta, m, cb, 0n) == Some{tb} : Maybe<&2, Bk.Term>},
  +ha_rc: {Hp.V.rc(G, m, ca, 0n) == True{} : Bool},
  +hb_rc: {Hp.V.rc(G, m, cb, 0n) == True{} : Bool}) ->
  {Hp.V.is(SS.V.tm(1n+G, x, meta, m, n, 0n), Bk.Term.Tup{q, ta, tb}) && Hp.V.rc(1n+G, m, n, 0n) == True{} : Bool}:
  match G:
    case 0n: Ret.rt.sp.none_ne_some(Bk.Term, {Hp.V.is(SS.V.tm(1n, x, meta, m, n, 0n), Bk.Term.Tup{q, ta, tb}) && Hp.V.rc(1n, m, n, 0n) == True{} : Bool}, ta, ha_tm)
    case 1n++f2:
      +t = {Bk.Term.Tup{q, ta, tb} : Bk.Term}
      +htm : {SS.V.tm(2n+f2, x, meta, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>} =
        %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
          {SS.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
            e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, n), e), e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(3n, m, n), e),
            tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, meta, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
        %Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) :
          {SS.V.keep(False{}, Hp.V.build(U32.to_nat(_), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
            e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, n), e), e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(3n, m, n), e),
            tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, meta, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
        %Equal.sym(U32, Hp.Qn(m, n), Mc.Img.quan(q), eqn) : {SS.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{Hp.V.quan(_), a, b}, SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, n), 0n), SS.V.tm(1n+f2, x, meta, m, Hp.Fd(3n, m, n), 0n)), x, meta, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
        %Equal.sym(Bk.Quan, Hp.V.quan(Mc.Img.quan(q)), q, Ret.rt.tupa.v_quan(q)) : {SS.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{_, a, b}, SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, n), 0n), SS.V.tm(1n+f2, x, meta, m, Hp.Fd(3n, m, n), 0n)), x, meta, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
        %Equal.sym(U32, Hp.Fd(2n, m, n), ca, h2) : {SS.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, SS.V.tm(1n+f2, x, meta, m, _, 0n), SS.V.tm(1n+f2, x, meta, m, Hp.Fd(3n, m, n), 0n)), x, meta, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
        %Equal.sym(U32, Hp.Fd(3n, m, n), cb, h3) : {SS.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, SS.V.tm(1n+f2, x, meta, m, ca, 0n), SS.V.tm(1n+f2, x, meta, m, _, 0n)), x, meta, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
        %Equal.sym(Maybe<&2, Bk.Term>, SS.V.tm(1n+f2, x, meta, m, ca, 0n), Some{ta}, ha_tm) : {SS.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, _, SS.V.tm(1n+f2, x, meta, m, cb, 0n)), x, meta, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
        %Equal.sym(Maybe<&2, Bk.Term>, SS.V.tm(1n+f2, x, meta, m, cb, 0n), Some{tb}, hb_tm) : {SS.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, Some{ta}, _), x, meta, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
        %Equal.sym(Bool, SS.V.chk(x, meta, m, n, 0n, t), True{}, hchk) : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
        {==}
      +hrc : {Hp.V.rc(2n+f2, m, n, 0n) == True{} : Bool} =
        %Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) :
          {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, n)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, n)), 0n),
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, n), 1), Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, n), Hs.Tbl.bind(_, 2n))) &&
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, n), 2), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, n), Hs.Tbl.bind(_, 3n)))) == True{} : Bool}
        %Equal.sym(U32, Hp.V.mask(m, n), 3, hmk) :
          {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, n), 0n)) && Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, n), 0n)) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(2n, m, n), ca, h2) : {Hp.V.rc(1n+f2, m, _, 0n) && Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, n), 0n) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(3n, m, n), cb, h3) : {Hp.V.rc(1n+f2, m, ca, 0n) && Hp.V.rc(1n+f2, m, _, 0n) == True{} : Bool}
        K.bool.and_i(Hp.V.rc(1n+f2, m, ca, 0n), Hp.V.rc(1n+f2, m, cb, 0n), ha_rc, hb_rc)
      K.bool.and_i(Hp.V.is(SS.V.tm(2n+f2, x, meta, m, n, 0n), t), Hp.V.rc(2n+f2, m, n, 0n), (%Equal.sym(Maybe<&2, Bk.Term>, SS.V.tm(2n+f2, x, meta, m, n, 0n), Some{t}, htm) : {Hp.V.is(_, t) == True{} : Bool}; C.term.is_eq_refl(t)), hrc)

def ops2.tp.node(+G: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +n: U32, +ca: U32, +cb: U32, +ta: Bk.Term, +tb: Bk.Term, +q: Bk.Quan,
  +dflag: Bool, +fv: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hc: {Cr.Cir.Cells.get(m, n) == Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), U32.or(256, Bool.pick(U32, dflag, 512, 0)), fv), 1, ca, cb} : Cr.Cir.Cell},
  +hfv_lt: {U32.is_lt(fv, 524288) == True{} : Bool},
  +hfv_eq: {fv == U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb)) : U32},
  +hd_eq: {dflag == El.Term.is_data(Bk.Term.Tup{q, ta, tb}) : Bool},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Tup{q, ta, tb}, False{}) == True{} : Bool},
  +ha_tm: {SS.V.tm(G, x, meta, m, ca, 0n) == Some{ta} : Maybe<&2, Bk.Term>},
  +hb_tm: {SS.V.tm(G, x, meta, m, cb, 0n) == Some{tb} : Maybe<&2, Bk.Term>},
  +ha_rc: {Hp.V.rc(G, m, ca, 0n) == True{} : Bool},
  +hb_rc: {Hp.V.rc(G, m, cb, 0n) == True{} : Bool}) ->
  {Hp.V.is(SS.V.tm(1n+G, x, meta, m, n, 0n), Bk.Term.Tup{q, ta, tb}) && Hp.V.rc(1n+G, m, n, 0n) &&
    R.Cells.is_eq([ca, cb], Hp.Ptrs(m, n)) == True{} : Bool}:
  +fl = U32.or(256, Bool.pick(U32, dflag, 512, 0))
  +hdr = Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), fl, fv)
  +t = {Bk.Term.Tup{q, ta, tb} : Bk.Term}
  +hfits = Ret.rt.tupa.fits(q, dflag, fv, hfv_lt)
  +h0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{hdr, 1, ca, cb}, hc)
  +h2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{hdr, 1, ca, cb}, hc)
  +h3 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{hdr, 1, ca, cb}, hc)
  +etg = Equal.trans(U32, Hp.Tg(m, n), Hs.Hd.tag(hdr), Mc.T.tup(), Equal.cong(U32, U32, Hs.Hd.tag, Hp.Fd(0n, m, n), hdr, h0), Hs.hd.tag_of(Mc.T.tup(), Mc.Img.quan(q), fl, fv, hfits))
  +eqn = Equal.trans(U32, Hp.Qn(m, n), Hs.Hd.q(hdr), Mc.Img.quan(q), Equal.cong(U32, U32, Hs.Hd.q, Hp.Fd(0n, m, n), hdr, h0), Hs.hd.q_of(Mc.T.tup(), Mc.Img.quan(q), fl, fv, hfits))
  +efv = Equal.trans(U32, Hp.Fv(m, n), Hs.Hd.fv(hdr), fv, Equal.cong(U32, U32, Hs.Hd.fv, Hp.Fd(0n, m, n), hdr, h0), Hs.hd.fv_of(Mc.T.tup(), Mc.Img.quan(q), fl, fv, hfits))
  +ebld = Equal.trans(Bool, Hp.Fl(m, n, Mc.F.build()), Hs.Hd.has(fl, Mc.F.build()), False{},
    Equal.trans(Bool, Hp.Fl(m, n, Mc.F.build()), Hs.Hd.has(hdr, Mc.F.build()), Hs.Hd.has(fl, Mc.F.build()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.build()), Hp.Fd(0n, m, n), hdr, h0), Hs.hd.has_of(Mc.T.tup(), Mc.Img.quan(q), fl, fv, Mc.F.build(), hfits, {==})),
    Ret.rt.tupa.fl_build(dflag))
  +est = Equal.trans(Bool, Hp.Fl(m, n, Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()), False{},
    Equal.trans(Bool, Hp.Fl(m, n, Mc.F.static()), Hs.Hd.has(hdr, Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.static()), Hp.Fd(0n, m, n), hdr, h0), Hs.hd.has_of(Mc.T.tup(), Mc.Img.quan(q), fl, fv, Mc.F.static(), hfits, {==})),
    Ret.rt.tupa.fl_static(dflag))
  +edata = Equal.trans(Bool, Hp.Fl(m, n, Mc.F.data()), Hs.Hd.has(fl, Mc.F.data()), dflag,
    Equal.trans(Bool, Hp.Fl(m, n, Mc.F.data()), Hs.Hd.has(hdr, Mc.F.data()), Hs.Hd.has(fl, Mc.F.data()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.data()), Hp.Fd(0n, m, n), hdr, h0), Hs.hd.has_of(Mc.T.tup(), Mc.Img.quan(q), fl, fv, Mc.F.data(), hfits, {==})),
    Ret.rt.tupa.fl_data(dflag))
  +hmk : {Hp.V.mask(m, n) == 3 : U32} =
    %Equal.sym(Bool, Hp.Fl(m, n, Mc.F.build()), False{}, ebld) :
      {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, n), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, n))) == 3 : U32}
    %Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) : {Hs.Tbl.mask(_) == 3 : U32}
    {==}
  +hfv_ok : {Hp.V.fv.ok(m, n) == True{} : Bool} =
    %Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) :
      {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, n)) || U32.is_eq(Hp.Fv(m, n), Hp.V.fv.var(Hp.Fd(2n, m, n))),
        U32.is_eq(Hp.Fv(m, n), U32.max(
          Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, n)), U32.from_nat(Hs.Tbl.bind(_, 2n)))),
          Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, n)), U32.from_nat(Hs.Tbl.bind(_, 3n))))))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(2n, m, n), ca, h2) : {U32.is_eq(Hp.Fv(m, n), U32.max(Mc.Img.down(Hp.Fv(m, _), 0), Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, n)), 0))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(3n, m, n), cb, h3) : {U32.is_eq(Hp.Fv(m, n), U32.max(Mc.Img.down(Hp.Fv(m, ca), 0), Mc.Img.down(Hp.Fv(m, _), 0))) == True{} : Bool}
    %Equal.sym(U32, Mc.Img.down(Hp.Fv(m, ca), 0), Hp.Fv(m, ca), Ret.rt.u32.img_down_0(Hp.Fv(m, ca))) : {U32.is_eq(Hp.Fv(m, n), U32.max(_, Mc.Img.down(Hp.Fv(m, cb), 0))) == True{} : Bool}
    %Equal.sym(U32, Mc.Img.down(Hp.Fv(m, cb), 0), Hp.Fv(m, cb), Ret.rt.u32.img_down_0(Hp.Fv(m, cb))) : {U32.is_eq(Hp.Fv(m, n), U32.max(Hp.Fv(m, ca), _)) == True{} : Bool}
    %Equal.sym(U32, Hp.Fv(m, n), fv, efv) : {U32.is_eq(_, U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb))) == True{} : Bool}
    %Equal.sym(U32, fv, U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb)), hfv_eq) : {U32.is_eq(_, U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb))) == True{} : Bool}
    IP.img.u32.eq_refl(U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb)))
  +hb2 : {Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) == True{} : Bool} =
    %Equal.sym(Bool, Hp.Fl(m, n, Mc.F.data()), dflag, edata) : {Hp.V.beq(_, El.Term.is_data(t)) == True{} : Bool}
    %Equal.sym(Bool, dflag, El.Term.is_data(t), hd_eq) : {Hp.V.beq(_, El.Term.is_data(t)) == True{} : Bool}
    K.bool.case(El.Term.is_data(t),
      {Hp.V.beq(El.Term.is_data(t), El.Term.is_data(t)) == True{} : Bool},
      ht => (%Equal.sym(Bool, El.Term.is_data(t), True{}, ht) : {Hp.V.beq(_, _) == True{} : Bool}; {==}),
      hf => (%Equal.sym(Bool, El.Term.is_data(t), False{}, hf) : {Hp.V.beq(_, _) == True{} : Bool}; {==}))
  +hchk : {SS.V.chk(x, meta, m, n, 0n, t) == True{} : Bool} =
    K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value())) &&
      Hp.V.q.ok(Hp.Qn(m, n), t) && True{} && Hp.V.fv.ok(m, n), Hp.V.st.ok(m, n),
      K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, n), t) && True{}, Hp.V.fv.ok(m, n),
        K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
          (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
          (Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, n), t), True{},
          K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
            (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
            (Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value())), Hp.V.q.ok(Hp.Qn(m, n), t),
            K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
              (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
              Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value()),
              K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)),
                Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}),
                K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())), Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)),
                  K.bool.not_f(Hp.Fl(m, n, Mc.F.build()), ebld), hb2),
                K.bool.or_r(Bool.not(Hp.Fl(m, n, Mc.F.value())), El.Eval.vals(Hp.Cx.ds(x), t, False{}), hvt)),
              (%Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) : {Bool.not(U32.is_eq(_, Mc.T.con())) || Hp.Fl(m, n, Mc.F.value()) == True{} : Bool}; {==})),
            (%Equal.sym(U32, Hp.Qn(m, n), Mc.Img.quan(q), eqn) : {U32.is_eq(_, Mc.Img.quan(q)) == True{} : Bool}; IP.img.u32.eq_refl(Mc.Img.quan(q)))), {==}), hfv_ok),
      K.bool.or_l(Bool.not(Hp.Fl(m, n, Mc.F.static())),
        Hp.V.all.static(Hp.Ptrs(m, n), m) && (Bool.not(U32.is_zero(Hp.Tg(m, n))) || Bool.not(U32.is_zero(Hp.Fv(m, n)))),
        K.bool.not_f(Hp.Fl(m, n, Mc.F.static()), est)))
  +hptrs : {R.Cells.is_eq([ca, cb], Hp.Ptrs(m, n)) == True{} : Bool} =
    %Equal.sym(U32, Hp.V.mask(m, n), 3, hmk) :
      {R.Cells.is_eq([ca, cb], Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, n), []))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(2n, m, n), ca, h2) : {U32.is_eq(ca, _) && (U32.is_eq(cb, Hp.Fd(3n, m, n)) && True{}) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(3n, m, n), cb, h3) : {U32.is_eq(ca, ca) && (U32.is_eq(cb, _) && True{}) == True{} : Bool}
    K.bool.and_i(U32.is_eq(ca, ca), U32.is_eq(cb, cb) && True{}, IP.img.u32.eq_refl(ca), K.bool.and_i(U32.is_eq(cb, cb), True{}, IP.img.u32.eq_refl(cb), {==}))
  +hheld = ops2.tp.node_held(G, x, meta, m, n, ca, cb, ta, tb, q, hn0, etg, eqn, hmk, h2, h3, hchk, ha_tm, hb_tm, ha_rc, hb_rc)
  K.bool.and_i(Hp.V.is(SS.V.tm(1n+G, x, meta, m, n, 0n), t) && Hp.V.rc(1n+G, m, n, 0n), R.Cells.is_eq([ca, cb], Hp.Ptrs(m, n)), hheld, hptrs)

# The fresh cell of a make (SS.Room form of RP's fresh lemmas)
# ------------------------------------------------------------

def ops2.FixP(+x: Hp.Cx, +st: Cr.Cir.State) -> Bool:
  U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456)

def ops2.fresh_not_in_L(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hp: {Hp.Part(x, st, L) == True{} : Bool}) ->
  {K.Mem(L, R.Alloc.cell(st)) == False{} : Bool}:
  RP.pr.part_elim(Hp.V.free(st), x, st, L, {K.Mem(L, R.Alloc.cell(st)) == False{} : Bool}, hp,
    F => efree => hnd => hown => hlen =>
      K.bool.case(U32.is_zero(Lg.St.free(st)),
        {K.Mem(L, R.Alloc.cell(st)) == False{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_zero(Lg.St.free(st)), True{}, ht) :
            {K.Mem(L, Bool.pick(U32, _, Lg.St.next(st), Lg.St.free(st))) == False{} : Bool}
          K.bool.case(K.Mem(L, Lg.St.next(st)), {K.Mem(L, Lg.St.next(st)) == False{} : Bool},
            hm => (
              +ho = RP.pr.all_own_mem(List.append(&2, U32, L, F), x, st, Lg.St.next(st), hown, RP.pr.mem_app_l(L, F, Lg.St.next(st), hm))
              +hlt = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_lt(Lg.St.next(st), Lg.St.next(st)), ho)
              K.bool.tf2({K.Mem(L, Lg.St.next(st)) == False{} : Bool}, U32.is_eq(Lg.St.next(st), Lg.St.next(st)),
                RP.pr.u32_eq_refl(Lg.St.next(st)), RP.pr.u32_ne_of_lt(Lg.St.next(st), Lg.St.next(st), hlt))),
            hf => hf)),
        hf => (
          %Equal.sym(Bool, U32.is_zero(Lg.St.free(st)), False{}, hf) :
            {K.Mem(L, Bool.pick(U32, _, Lg.St.next(st), Lg.St.free(st))) == False{} : Bool}
          +f = Lg.St.free(st)
          RP.pr.free_list_head_elim(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), f, F, {K.Mem(L, f) == False{} : Bool}, hf, efree,
            k => F2 => ek => eF => htg => hr => (
              +hmF = Equal.trans(Bool, K.Mem(F, f), K.Mem(Con{f, F2}, f), True{},
                Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, f), F, Con{f, F2}, eF),
                K.bool.or_l(U32.is_eq(f, f), K.Mem(F2, f), RP.pr.u32_eq_refl(f)))
              K.bool.case(K.Mem(L, f), {K.Mem(L, f) == False{} : Bool},
                hmL => Empty.absurd({K.Mem(L, f) == False{} : Bool}, RP.pr.nodup_app_disj(L, F, f, hnd, hmL, hmF)),
                hfL => hfL))))))

def ops2.fresh_gt_im(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hp: {Hp.Part(x, st, L) == True{} : Bool},
  +hfp: {ops2.FixP(x, st) == True{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(st)) == True{} : Bool}:
  +h12 = K.bool.and_l(U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 268435456), hfp)
  +himfi = K.bool.and_l(U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), h12)
  +hfin = K.bool.and_r(U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), h12)
  K.bool.case(U32.is_zero(Lg.St.free(st)),
    {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(st)) == True{} : Bool},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.free(st)), True{}, ht) :
        {U32.is_lt(Hp.Cx.im(x), Bool.pick(U32, _, Lg.St.next(st), Lg.St.free(st))) == True{} : Bool}
      RP.pr.u32_lt_le_trans(Hp.Cx.im(x), Hp.Cx.fi(x), Lg.St.next(st), himfi, hfin)),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.free(st)), False{}, hf) :
        {U32.is_lt(Hp.Cx.im(x), Bool.pick(U32, _, Lg.St.next(st), Lg.St.free(st))) == True{} : Bool}
      +f = Lg.St.free(st)
      RP.pr.part_elim(Hp.V.free(st), x, st, L, {U32.is_lt(Hp.Cx.im(x), f) == True{} : Bool}, hp,
        F => efree => hnd => hown => hlen =>
          RP.pr.free_list_head_elim(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), f, F, {U32.is_lt(Hp.Cx.im(x), f) == True{} : Bool}, hf, efree,
            k => F2 => ek => eF => htg => hr => (
              +hmF = Equal.trans(Bool, K.Mem(F, f), K.Mem(Con{f, F2}, f), True{},
                Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, f), F, Con{f, F2}, eF),
                K.bool.or_l(U32.is_eq(f, f), K.Mem(F2, f), RP.pr.u32_eq_refl(f)))
              +ho = RP.pr.all_own_mem(List.append(&2, U32, L, F), x, st, f, hown, RP.pr.mem_app_r(L, F, f, hmF))
              +hfif = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), f), U32.is_lt(f, Lg.St.next(st)), ho)
              RP.pr.u32_lt_le_trans(Hp.Cx.im(x), Hp.Cx.fi(x), f, himfi, hfif))))))

def ops2.in_ne_fresh(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hp: {Hp.Part(x, st, L) == True{} : Bool}, +hfp: {ops2.FixP(x, st) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) ->
  {U32.is_eq(R.Alloc.cell(st), c) == False{} : Bool}:
  +n = R.Alloc.cell(st)
  K.bool.case(U32.is_eq(n, c), {U32.is_eq(n, c) == False{} : Bool},
    heq => (
      +ec = RP.pr.u32_eq_ok(n, c, heq)
      +hin2 = Equal.trans(Bool, Hp.V.in(x, st, L, n), Hp.V.in(x, st, L, c), True{},
        Equal.cong(U32, Bool, z => Hp.V.in(x, st, L, z), n, c, ec), hin)
      RP.pr.or_elim(K.Mem(L, n), Hp.V.img(x, Lg.St.cells(st), n), {U32.is_eq(n, c) == False{} : Bool}, hin2,
        hmL => K.bool.tf2({U32.is_eq(n, c) == False{} : Bool}, K.Mem(L, n), hmL, ops2.fresh_not_in_L(x, st, L, hp)),
        himg => (
          +hle = K.bool.and_r(Bool.not(U32.is_zero(n)), U32.is_le(n, Hp.Cx.im(x)),
            K.bool.and_l(Bool.not(U32.is_zero(n)) && U32.is_le(n, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), n, Mc.F.static()), himg))
          +h1 = RP.pr.u32_lt_nat(Hp.Cx.im(x), n, ops2.fresh_gt_im(x, st, L, hp, hfp))
          +h2 = RP.pr.u32_le_nat(n, Hp.Cx.im(x), hle)
          Empty.absurd({U32.is_eq(n, c) == False{} : Bool},
            N.not_succ_le(U32.to_nat(Hp.Cx.im(x)), N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(n), U32.to_nat(Hp.Cx.im(x)), h1, h2)))))),
    hf => hf)

def ops2.all_in_not_mem_fresh(+xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.Part(x, st, L) == True{} : Bool}, +hfp: {ops2.FixP(x, st) == True{} : Bool},
  +h: {Hp.V.all.in(xs, x, st, L) == True{} : Bool}) ->
  {K.Mem(xs, R.Alloc.cell(st)) == False{} : Bool}:
  +n = R.Alloc.cell(st)
  K.bool.case(K.Mem(xs, n), {K.Mem(xs, n) == False{} : Bool},
    hm => K.bool.tf2({K.Mem(xs, n) == False{} : Bool}, U32.is_eq(n, n), RP.pr.u32_eq_refl(n),
      ops2.in_ne_fresh(x, st, L, n, hp, hfp, RP.pr.all_in_mem(xs, x, st, L, n, h, hm))),
    hf => hf)

# The facts of the head root of a CgH
# -----------------------------------

def ops2.cgh_part(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {Hp.Part(x, st, L) == True{} : Bool}:
  +c1 = SS.Room(x, meta, nregs, st, L)
  +c2 = Hp.Cnt(Lg.St.cells(st), L, rs)
  +c3 = Hp.Clo(x, st, L)
  +c4 = SS.Rts(rs, x, meta, st)
  +c5 = SS.Frs(fs, x, meta, st, sp)
  +c6 = SS.Chs([], x, meta, st)
  +c7 = SS.Cov(x, st, L, rs, sp, fs, [])
  +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hh)
  +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
  +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
  +g3 = K.bool.and_l(c1 && c2 && c3, c4, g4)
  +g2 = K.bool.and_l(c1 && c2, c3, g3)
  +g1 = K.bool.and_l(c1, c2, g2)
  K.bool.and_l(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), g1)

def ops2.cgh_fixp(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {ops2.FixP(x, st) == True{} : Bool}:
  SE.se.mk.fix_parts(x, meta, nregs, st, SE.se.mk.room(x, meta, nregs, st, L, rs, sp, fs, hh))

def ops2.kid(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +c: U32, +t: Bk.Term, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c, 0n, t}, rs}, sp, fs, []) == True{} : Bool}) ->
  {SS.V.held.at(x, meta, st, c, 0n, t) && Lg.St.is_cell(st, c) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}:
  +r0 = {Con{Hp.Rt{c, 0n, t}, rs} : List<&2, Hp.Rt>}
  +m = Lg.St.cells(st)
  +c1 = SS.Room(x, meta, nregs, st, L)
  +c2 = Hp.Cnt(m, L, r0)
  +c3 = Hp.Clo(x, st, L)
  +c4 = SS.Rts(r0, x, meta, st)
  +c5 = SS.Frs(fs, x, meta, st, sp)
  +c6 = SS.Chs([], x, meta, st)
  +c7 = SS.Cov(x, st, L, r0, sp, fs, [])
  +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hh)
  +hcov = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, hh)
  +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
  +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
  +hrts = K.bool.and_r(c1 && c2 && c3, c4, g4)
  +o1 = Hp.V.own(x, st, c) || Hp.V.img(x, m, c)
  +o2 = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +o3 = SS.V.held.at(x, meta, st, c, 0n, t)
  +h1 = K.bool.and_l(o1 && o2 && o3, SS.Rts(rs, x, meta, st), hrts)
  +hheld = K.bool.and_r(o1 && o2, o3, h1)
  +hcell = K.bool.and_r(o1, o2, K.bool.and_l(o1 && o2, o3, h1))
  +hs = SS.V.held(st, r0, sp, fs, [])
  +hall = K.bool.and_r(Hp.Cov.go(L, m, hs), Hp.V.all.in(hs, x, st, L),
    K.bool.and_l(Hp.Cov.go(L, m, hs) && Hp.V.all.in(hs, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov))
  +hin0 = RP.pr.all_in_app_l(Hp.Rts.cells(r0, st), List.append(&2, U32, Hp.Frs.cells(fs, st, sp), Hp.Chs.cells([], st)), x, st, L, hall)
  +hin = RP.pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), Hp.Rts.cells(rs, st), x, st, L, hin0)
  K.bool.and_i(o3 && o2, Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L),
    K.bool.and_i(o3, o2, hheld, hcell), hin)

# a kid held at st reads the same at the fuel next(st) once the fresh cell is set
def ops2.kid_ready(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +L: List<&2, U32>, +cell: Cr.Cir.Cell,
  +c: U32, +t: Bk.Term,
  +hp: {Hp.Part(x, st, L) == True{} : Bool}, +hfp: {ops2.FixP(x, st) == True{} : Bool},
  +hheld: {SS.V.held.at(x, meta, st, c, 0n, t) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.is(SS.V.tm(U32.to_nat(Lg.St.next(st)), x, meta, Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), cell), c, 0n), t) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st)), Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), cell), c, 0n) == True{} : Bool}:
  +g = U32.to_nat(Lg.St.next(st))
  +m = Lg.St.cells(st)
  +m2 = Cr.Cir.Cells.set(m, R.Alloc.cell(st), cell)
  +hnm = ops2.all_in_not_mem_fresh(Hp.V.cells(g, m, c), x, st, L, hp, hfp, hin)
  +hag = Ret.rt.sp.agree_of_not_mem_set(Hp.V.cells(g, m, c), m, R.Alloc.cell(st), cell, hnm)
  +his = K.bool.and_l(Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t), Hp.V.rc(g, m, c, 0n), hheld)
  +hrc = K.bool.and_r(Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t), Hp.V.rc(g, m, c, 0n), hheld)
  +ef = Img.SI.vtm.frame(g, x, meta, m, m2, c, 0n, hag)
  +erc = Hp.view.rc_frame(g, m, m2, c, 0n, hag)
  K.bool.and_i(Hp.V.is(SS.V.tm(g, x, meta, m2, c, 0n), t), Hp.V.rc(g, m2, c, 0n),
    (%Equal.sym(Maybe<&2, Bk.Term>, SS.V.tm(g, x, meta, m2, c, 0n), SS.V.tm(g, x, meta, m, c, 0n), ef) : {Hp.V.is(_, t) == True{} : Bool}; his),
    (%Equal.sym(Bool, Hp.V.rc(g, m2, c, 0n), Hp.V.rc(g, m, c, 0n), erc) : {_ == True{} : Bool}; hrc))

# The header of a pair make (Tup or Con): M.or(M.or(M.header(k, q, VALUE), M.data.of(a, b, q)), fv << 13)
# ------------------------------------------------------------------------------------------------------

def ops2.hexpr(+k: U32, +qv: U32, +ra: Nat, +rb: Nat) -> Cr.Cir.Expr:
  Mc.M.or(Mc.M.or(Mc.M.header(k, Mc.M.c(qv), Mc.M.c(Mc.F.value())),
    Mc.M.data.of(Mc.M.g(ra), Mc.M.g(rb), Mc.M.c(qv))),
    Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(ra)), Mc.M.fv(Mc.M.g(rb))), Mc.M.c(13)))

def ops2.Hs(+k: U32, +qv: U32, +FA: Maybe<&2, U32>, +FB: Maybe<&2, U32>) -> Maybe<&2, U32>:
  +fa = Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, FA, Some{13})
  +fb = Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, FB, Some{13})
  +gt = Cr.Cir.eval.op(Cr.Cir.Op.gt_u{}, fa, fb)
  Cr.Cir.eval.op(Cr.Cir.Op.or{},
    Cr.Cir.eval.op(Cr.Cir.Op.or{},
      Cr.Cir.eval.op(Cr.Cir.Op.or{}, Cr.Cir.eval.op(Cr.Cir.Op.or{}, Some{k}, Cr.Cir.eval.op(Cr.Cir.Op.shl{}, Some{qv}, Some{6})), Some{Mc.F.value()}),
      Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.op(Cr.Cir.Op.and{}, FB,
        Cr.Cir.eval.op(Cr.Cir.Op.or{}, FA, Cr.Cir.eval.op(Cr.Cir.Op.sub{}, Some{0}, Cr.Cir.eval.op(Cr.Cir.Op.eq{}, Some{qv}, Some{0})))),
        Some{Mc.F.data()})),
    Cr.Cir.eval.op(Cr.Cir.Op.shl{},
      Cr.Cir.eval.op(Cr.Cir.Op.or{},
        Cr.Cir.eval.op(Cr.Cir.Op.and{}, fa, Cr.Cir.eval.op(Cr.Cir.Op.sub{}, Some{0}, gt)),
        Cr.Cir.eval.op(Cr.Cir.Op.and{}, fb, Cr.Cir.eval.op(Cr.Cir.Op.sub{}, gt, Some{1}))),
      Some{13}))

def ops2.hraw(+k: U32, +qv: U32, +ha: U32, +hv: U32) -> U32:
  +fva = U32.shrn(ha, 13n)
  +fvv = U32.shrn(hv, 13n)
  +dflag_raw = U32.and(U32.and(hv, U32.or(ha, U32.sub(0, Bool.to_u32(U32.is_eq(qv, 0))))), 512)
  +fvm_raw = U32.or(U32.and(fva, U32.sub(0, Bool.to_u32(U32.is_gt(fva, fvv)))), U32.and(fvv, U32.sub(Bool.to_u32(U32.is_gt(fva, fvv)), 1)))
  U32.or(U32.or(U32.or(U32.or(k, U32.shln(qv, 6n)), 256), dflag_raw), U32.shln(fvm_raw, 13n))

def ops2.ev_split(+st: Cr.Cir.State, +k: U32, +qv: U32, +ra: Nat, +rb: Nat) ->
  {Cr.Cir.eval.in(True{}, ops2.hexpr(k, qv, ra, rb), st) ==
    ops2.Hs(k, qv, Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(ra)), st), Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(rb)), st)) : Maybe<&2, U32>}:
  {==}

def ops2.hs_val(+k: U32, +qv: U32, +ha: U32, +hv: U32) ->
  {ops2.Hs(k, qv, Some{ha}, Some{hv}) == Some{ops2.hraw(k, qv, ha, hv)} : Maybe<&2, U32>}:
  {==}

def ops2.ev_f0(st: Cr.Cir.State, +r: Nat, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(r)), st) == Some{Hp.Fd(0n, Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      %Equal.sym(Maybe<&2, U32>, Lg.Reg(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, r), Some{c}, hr) :
        {Cr.Cir.eval.field(0n, _, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) ==
          Some{Hp.Fd(0n, cells, c)} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(c, image, first, next), True{}, hi) :
        {Cr.Cir.eval.field.if(_, 0n, cells, c) == Some{Hp.Fd(0n, cells, c)} : Maybe<&2, U32>}
      {==}

# the header expression's value, from the kids' cells
def ops2.ev_hdr(+st: Cr.Cir.State, +k: U32, +qv: U32, +ra: Nat, +rb: Nat, +ca: U32, +cb: U32,
  +hra: {Lg.Reg(st, ra) == Some{ca} : Maybe<&2, U32>},
  +hrb: {Lg.Reg(st, rb) == Some{cb} : Maybe<&2, U32>},
  +hia: {Lg.St.is_cell(st, ca) == True{} : Bool},
  +hib: {Lg.St.is_cell(st, cb) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, ops2.hexpr(k, qv, ra, rb), st) ==
    Some{ops2.hraw(k, qv, Hp.Fd(0n, Lg.St.cells(st), ca), Hp.Fd(0n, Lg.St.cells(st), cb))} : Maybe<&2, U32>}:
  +ha = Hp.Fd(0n, Lg.St.cells(st), ca)
  +hv = Hp.Fd(0n, Lg.St.cells(st), cb)
  +ea = ops2.ev_f0(st, ra, ca, hra, hia)
  +eb = ops2.ev_f0(st, rb, cb, hrb, hib)
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, ops2.hexpr(k, qv, ra, rb), st),
    ops2.Hs(k, qv, Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(ra)), st), Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(rb)), st)),
    ops2.ev_split(st, k, qv, ra, rb)) :
    {_ == Some{ops2.hraw(k, qv, ha, hv)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(ra)), st), Some{ha}, ea) :
    {ops2.Hs(k, qv, _, Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(rb)), st)) == Some{ops2.hraw(k, qv, ha, hv)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(rb)), st), Some{hv}, eb) :
    {ops2.Hs(k, qv, Some{ha}, _) == Some{ops2.hraw(k, qv, ha, hv)} : Maybe<&2, U32>}
  ops2.hs_val(k, qv, ha, hv)

# the raw header is Img.header(k, q, VALUE | DATA(d), max fv), d the pair's DATA flag
def ops2.hraw_eq(+k: U32, +q: Bk.Quan, +ha: U32, +hv: U32, +da: Bool, +dv: Bool,
  +eda: {U32.is_ne(U32.and(ha, 512), 0) == da : Bool},
  +edv: {U32.is_ne(U32.and(hv, 512), 0) == dv : Bool}) ->
  {ops2.hraw(k, Mc.Img.quan(q), ha, hv) ==
    Mc.Img.header(k, Mc.Img.quan(q), U32.or(256, Bool.pick(U32, Bool.and(Bool.or(Bool.not(El.Quan.live(q)), da), dv), 512, 0)),
      U32.max(U32.shrn(ha, 13n), U32.shrn(hv, 13n))) : U32}:
  +qv = Mc.Img.quan(q)
  +fva = U32.shrn(ha, 13n)
  +fvv = U32.shrn(hv, 13n)
  +dflag_raw = U32.and(U32.and(hv, U32.or(ha, U32.sub(0, Bool.to_u32(U32.is_eq(qv, 0))))), 512)
  +fvm_raw = U32.or(U32.and(fva, U32.sub(0, Bool.to_u32(U32.is_gt(fva, fvv)))), U32.and(fvv, U32.sub(Bool.to_u32(U32.is_gt(fva, fvv)), 1)))
  +dbool = Bool.and(Bool.or(Bool.not(El.Quan.live(q)), da), dv)
  +edflag = Equal.trans(U32, dflag_raw,
    Bool.pick(U32, Bool.and(Bool.or(Bool.not(El.Quan.live(q)), U32.is_ne(U32.and(ha, 512), 0)), U32.is_ne(U32.and(hv, 512), 0)), 512, 0),
    Bool.pick(U32, dbool, 512, 0),
    Ret.rt.u32.data_of_eq(ha, hv, q),
    Equal.cong(Bool, U32, z => Bool.pick(U32, z, 512, 0),
      Bool.and(Bool.or(Bool.not(El.Quan.live(q)), U32.is_ne(U32.and(ha, 512), 0)), U32.is_ne(U32.and(hv, 512), 0)), dbool,
      Equal.trans(Bool, Bool.and(Bool.or(Bool.not(El.Quan.live(q)), U32.is_ne(U32.and(ha, 512), 0)), U32.is_ne(U32.and(hv, 512), 0)),
        Bool.and(Bool.or(Bool.not(El.Quan.live(q)), da), U32.is_ne(U32.and(hv, 512), 0)), dbool,
        Equal.cong(Bool, Bool, z => Bool.and(Bool.or(Bool.not(El.Quan.live(q)), z), U32.is_ne(U32.and(hv, 512), 0)), U32.is_ne(U32.and(ha, 512), 0), da, eda),
        Equal.cong(Bool, Bool, z => Bool.and(Bool.or(Bool.not(El.Quan.live(q)), da), z), U32.is_ne(U32.and(hv, 512), 0), dv, edv))))
  +efvm = Ret.rt.u32.pick_max(fva, fvv)
  +hdr = U32.or(U32.or(U32.or(U32.or(k, U32.shln(qv, 6n)), 256), dflag_raw), U32.shln(fvm_raw, 13n))
  Equal.trans(U32, hdr,
    U32.or(U32.or(U32.or(k, U32.shln(qv, 6n)), U32.or(256, dflag_raw)), U32.shln(fvm_raw, 13n)),
    Mc.Img.header(k, qv, U32.or(256, Bool.pick(U32, dbool, 512, 0)), U32.max(fva, fvv)),
    Equal.cong(U32, U32, z => U32.or(z, U32.shln(fvm_raw, 13n)),
      U32.or(U32.or(U32.or(k, U32.shln(qv, 6n)), 256), dflag_raw), U32.or(U32.or(k, U32.shln(qv, 6n)), U32.or(256, dflag_raw)),
      Ret.rt.u32.or_assoc(U32.or(k, U32.shln(qv, 6n)), 256, dflag_raw)),
    Equal.trans(U32, U32.or(U32.or(U32.or(k, U32.shln(qv, 6n)), U32.or(256, dflag_raw)), U32.shln(fvm_raw, 13n)),
      U32.or(U32.or(U32.or(k, U32.shln(qv, 6n)), U32.or(256, Bool.pick(U32, dbool, 512, 0))), U32.shln(fvm_raw, 13n)),
      Mc.Img.header(k, qv, U32.or(256, Bool.pick(U32, dbool, 512, 0)), U32.max(fva, fvv)),
      Equal.cong(U32, U32, z => U32.or(U32.or(U32.or(k, U32.shln(qv, 6n)), U32.or(256, z)), U32.shln(fvm_raw, 13n)), dflag_raw, Bool.pick(U32, dbool, 512, 0), edflag),
      Equal.cong(U32, U32, z => Mc.Img.header(k, qv, U32.or(256, Bool.pick(U32, dbool, 512, 0)), z), fvm_raw, U32.max(fva, fvv), efvm)))

# Tup nodes in the VM view (rt.tp.mk_node, with more roots)
# ----------------------------------------------------------

def ops2.tp.mk_goal(+x: Hp.Cx, +s: Cr.Cir.State, +r: Nat, +ca: U32, +foc: U32, +a: Bk.Term, +v: Bk.Term, +q: Bk.Quan, +d: Bool) -> Type:
  {U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(s), ca), Hp.Fv(Lg.St.cells(s), foc))), 1, ca, foc}), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s), R.Alloc.cell(s), Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(s), ca), Hp.Fv(Lg.St.cells(s), foc))), 1, ca, foc}), R.Alloc.cell(s)) &&
    R.Node.ok(x, R.Make.st(s, r, Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(s), ca), Hp.Fv(Lg.St.cells(s), foc))), 1, ca, foc}),
      R.Alloc.cell(s), [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], Bk.Term.Tup{q, a, v}) == True{} : Bool}

# the fallback's new Tup{q, a, v} cell, of the kids ca and foc, is a node
def ops2.tp.mk_node(+x: Hp.Cx, +s: Cr.Cir.State, +Ls: List<&2, U32>, +fs: List<&2, A.AF>, +r: Nat, +rest: List<&2, Hp.Rt>,
  +ca: U32, +foc: U32, +a: Bk.Term, +v: Bk.Term, +q: Bk.Quan, +d: Bool,
  +hs: {Hp.H(x, s, Ls, Con{Hp.Rt{ca, 0n, a}, Con{Hp.Rt{foc, 0n, v}, rest}}, fs, []) == True{} : Bool},
  +hd_eq: {d == El.Term.is_data(Bk.Term.Tup{q, a, v}) : Bool},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Tup{q, a, v}, False{}) == True{} : Bool}) ->
  {U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(s), ca), Hp.Fv(Lg.St.cells(s), foc))), 1, ca, foc}), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s), R.Alloc.cell(s), Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(s), ca), Hp.Fv(Lg.St.cells(s), foc))), 1, ca, foc}), R.Alloc.cell(s)) &&
    R.Node.ok(x, R.Make.st(s, r, Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(s), ca), Hp.Fv(Lg.St.cells(s), foc))), 1, ca, foc}),
      R.Alloc.cell(s), [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], Bk.Term.Tup{q, a, v}) == True{} : Bool}:
  -G = ops2.tp.mk_goal(x, s, r, ca, foc, a, v, q, d)
  +m = Lg.St.cells(s)
  +qv = Mc.Img.quan(q)
  +fl = U32.or(256, Bool.pick(U32, d, 512, 0))
  +fv = U32.max(Hp.Fv(m, ca), Hp.Fv(m, foc))
  +hdr = Mc.Img.header(Mc.T.tup(), qv, fl, fv)
  +cell : Cr.Cir.Cell = Cr.Cir.Cell{hdr, 1, ca, foc}
  +n = R.Alloc.cell(s)
  +st2 = R.Make.st(s, r, cell)
  +m2 = Lg.St.cells(st2)
  +t = {Bk.Term.Tup{q, a, v} : Bk.Term}
  +hroom = Ret.rt.h.room(x, s, Ls, Con{Hp.Rt{ca, 0n, a}, Con{Hp.Rt{foc, 0n, v}, rest}}, fs, [], hs)
  +hfix = K.bool.and_r(Hp.Part(x, s, Ls), Hp.Fix(x, s), hroom)
  +hs_sw = Hp.h.rts_swap(x, s, Ls, [], Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}, rest, fs, [], hs)
  +hfv_lt = Ret.rt.sp.fv_lt_524288(fv, Ret.rt.sp.u32_max_le(Hp.Fv(m, ca), Hp.Fv(m, foc), 524287, Ret.rt.sp.fv_le_max(Hp.Fd(0n, m, ca)), Ret.rt.sp.fv_le_max(Hp.Fd(0n, m, foc))))
  +hfits = Ret.rt.tupa.fits(q, d, fv, hfv_lt)
  +em2 = RP.pr.put_alloc_cells(s, r, cell)
  +ecell : {Cr.Cir.Cells.get(m2, n) == cell : Cr.Cir.Cell} =
    Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, n), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, cell), n), cell,
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, mm => Cr.Cir.Cells.get(mm, n), m2, Cr.Cir.Cells.set(m, n, cell), em2),
      Ret.rt.sp.u32_get_set_eq(m, n, cell))
  +h0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, n), cell, ecell)
  +etg = Equal.trans(U32, Hp.Tg(m2, n), Hs.Hd.tag(hdr), Mc.T.tup(), Equal.cong(U32, U32, Hs.Hd.tag, Hp.Fd(0n, m2, n), hdr, h0), Hs.hd.tag_of(Mc.T.tup(), qv, fl, fv, hfits))
  +ebld = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.build()), Hs.Hd.has(fl, Mc.F.build()), False{},
    Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.build()), Hs.Hd.has(hdr, Mc.F.build()), Hs.Hd.has(fl, Mc.F.build()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.build()), Hp.Fd(0n, m2, n), hdr, h0), Hs.hd.has_of(Mc.T.tup(), qv, fl, fv, Mc.F.build(), hfits, {==})),
    Ret.rt.tupa.fl_build(d))
  +est = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()), False{},
    Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.static()), Hs.Hd.has(hdr, Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.static()), Hp.Fd(0n, m2, n), hdr, h0), Hs.hd.has_of(Mc.T.tup(), qv, fl, fv, Mc.F.static(), hfits, {==})),
    Ret.rt.tupa.fl_static(d))
  +hcnt : {Hp.V.counted(Cr.Cir.Cells.set(m, n, cell), n) == True{} : Bool} =
    %em2 : {Hp.V.counted(_, n) == True{} : Bool}
    %Equal.sym(U32, Hp.Tg(m2, n), Mc.T.tup(), etg) : {U32.is_lt(_, 25) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && Bool.not(Hp.Fl(m2, n, Mc.F.build())) == True{} : Bool}
    %Equal.sym(Bool, Hp.Fl(m2, n, Mc.F.static()), False{}, est) : {True{} && Bool.not(_) && Bool.not(Hp.Fl(m2, n, Mc.F.build())) == True{} : Bool}
    %Equal.sym(Bool, Hp.Fl(m2, n, Mc.F.build()), False{}, ebld) : {True{} && Bool.not(_) == True{} : Bool}
    {==}
  +hn0 = Ret.rt.sp.fresh_nz(x, s, Ls, hroom)
  +hnext_pos = RP.pr.next_pos(x, s, hfix)
  Ret.rt.sp.p_elim({Hp.V.held.at(x, s, ca, 0n, a) == True{} : Bool}, {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m, ca), x, s, Ls) == True{} : Bool}, G,
    Ret.rt.sp.h_rts_head_in(x, s, Ls, ca, a, Con{Hp.Rt{foc, 0n, v}, rest}, fs, [], hs), +ha_held => +ha_in =>
  Ret.rt.sp.p_elim({Hp.V.held.at(x, s, foc, 0n, v) == True{} : Bool}, {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m, foc), x, s, Ls) == True{} : Bool}, G,
    Ret.rt.sp.h_rts_head_in(x, s, Ls, foc, v, Con{Hp.Rt{ca, 0n, a}, rest}, fs, [], hs_sw), +hv_held => +hv_in =>
  Ret.rt.sp.p_elim({Hp.V.tm(U32.to_nat(Lg.St.next(s)), x, m, ca, 0n) == Some{a} : Maybe<&2, Bk.Term>}, {Hp.V.rc(U32.to_nat(Lg.St.next(s)), m, ca, 0n) == True{} : Bool}, G,
    Ret.rt.sp.v_held_at_parts(x, s, ca, a, ha_held), +ha_tm0 => +ha_rc0 =>
  Ret.rt.sp.p_elim({Hp.V.tm(U32.to_nat(Lg.St.next(s)), x, m, foc, 0n) == Some{v} : Maybe<&2, Bk.Term>}, {Hp.V.rc(U32.to_nat(Lg.St.next(s)), m, foc, 0n) == True{} : Bool}, G,
    Ret.rt.sp.v_held_at_parts(x, s, foc, v, hv_held), +hv_tm0 => +hv_rc0 =>
  Ret.rt.sp.elim(Nat, f => Pair({U32.to_nat(Lg.St.next(st2)) == 1n+f : Nat}, N.Le(List.length(&2, U32, Ret.rt.sp.S_of(x, Ls)), f)), G,
    Ret.rt.sp.make_next_succ(x, s, Ls, r, cell, hroom), +f => pf =>
  Ret.rt.sp.p_elim({U32.to_nat(Lg.St.next(st2)) == 1n+f : Nat}, N.Le(List.length(&2, U32, Ret.rt.sp.S_of(x, Ls)), f), G, pf, +ef => +hle =>
  +hin_a = RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m, ca), x, s, Ls, ca, ha_in, RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(s)), m, ca, hnext_pos))
  +hin_v = RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m, foc), x, s, Ls, foc, hv_in, RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(s)), m, foc, hnext_pos))
  +hne_a = RP.pr.in_ne_fresh(x, s, Ls, ca, hroom, hin_a)
  +hne_v = RP.pr.in_ne_fresh(x, s, Ls, foc, hroom, hin_v)
  +efva : {Hp.Fv(m2, ca) == Hp.Fv(m, ca) : U32} =
    Equal.cong(Cr.Cir.Cell, U32, z => Hs.Hd.fv(Cr.Cir.Cell.get(0n, z)), Cr.Cir.Cells.get(m2, ca), Cr.Cir.Cells.get(m, ca), RP.pr.fresh_get_ne(s, r, cell, ca, hne_a))
  +efvv : {Hp.Fv(m2, foc) == Hp.Fv(m, foc) : U32} =
    Equal.cong(Cr.Cir.Cell, U32, z => Hs.Hd.fv(Cr.Cir.Cell.get(0n, z)), Cr.Cir.Cells.get(m2, foc), Cr.Cir.Cells.get(m, foc), RP.pr.fresh_get_ne(s, r, cell, foc, hne_v))
  +hfv_eq : {fv == U32.max(Hp.Fv(m2, ca), Hp.Fv(m2, foc)) : U32} =
    %Equal.sym(U32, Hp.Fv(m2, ca), Hp.Fv(m, ca), efva) : {fv == U32.max(_, Hp.Fv(m2, foc)) : U32}
    %Equal.sym(U32, Hp.Fv(m2, foc), Hp.Fv(m, foc), efvv) : {fv == U32.max(Hp.Fv(m, ca), _) : U32}
    {==}
  Ret.rt.sp.p_elim({Hp.V.tm(f, x, m2, ca, 0n) == Some{a} : Maybe<&2, Bk.Term>}, {Hp.V.rc(f, m2, ca, 0n) == True{} : Bool}, G,
    Ret.rt.sp.make_kid_ready(x, s, Ls, r, cell, f, ca, a, hroom, hle, ha_tm0, ha_rc0, ha_in), +ha_tm => +ha_rc =>
  Ret.rt.sp.p_elim({Hp.V.tm(f, x, m2, foc, 0n) == Some{v} : Maybe<&2, Bk.Term>}, {Hp.V.rc(f, m2, foc, 0n) == True{} : Bool}, G,
    Ret.rt.sp.make_kid_ready(x, s, Ls, r, cell, f, foc, v, hroom, hle, hv_tm0, hv_rc0, hv_in), +hv_tm => +hv_rc =>
  +ef1 = Equal.sym(Nat, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), f,
    Equal.trans(Nat, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), Nat.sub(1n+f, 1n), f, Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), U32.to_nat(Lg.St.next(st2)), 1n+f, ef), Ret.rt.nat.sub_zero_r(f)))
  +hno = Ret.rt.tp.node(x, st2, n, ca, foc, a, v, q, d, fv, hn0, ecell, hfv_lt, hfv_eq, hd_eq, hvt,
    (%ef1 : {Hp.V.tm(_, x, m2, ca, 0n) == Some{a} : Maybe<&2, Bk.Term>}; ha_tm),
    (%ef1 : {Hp.V.tm(_, x, m2, foc, 0n) == Some{v} : Maybe<&2, Bk.Term>}; hv_tm),
    (%ef1 : {Hp.V.rc(_, m2, ca, 0n) == True{} : Bool}; ha_rc),
    (%ef1 : {Hp.V.rc(_, m2, foc, 0n) == True{} : Bool}; hv_rc))
  K.bool.and_i(U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, n, cell), n),
    R.Node.ok(x, st2, n, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], t),
    K.bool.and_i(U32.is_eq(1, 1), Hp.V.counted(Cr.Cir.Cells.set(m, n, cell), n), {==}, hcnt), hno)))))))))


# R.Node.ok after a make reads no register
def ops2.node_hst_of(zero: Bool, +x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell,
  +n: U32, +ps: List<&2, Hp.Rt>, +t: Bk.Term) ->
  {R.Node.ok(x, R.Make.st.of(zero, SP.HSt(crg, st), r, v), n, ps, t) == R.Node.ok(x, R.Make.st.of(zero, st, r, v), n, ps, t) : Bool}:
  match zero:
    case True{}:
      match st:
        case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
          {==}
    case False{}:
      match st:
        case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
          {==}

# a pair node on SP.HSt(crg, st) is the make premise on st
def ops2.mk_hst(+x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +k: U32, +qv: U32, +ca: U32, +foc: U32,
  +ps: List<&2, Hp.Rt>, +t: Bk.Term, +d: Bool,
  +h: {U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{Mc.Img.header(k, qv, U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(SP.HSt(crg, st)), ca), Hp.Fv(Lg.St.cells(SP.HSt(crg, st)), foc))), 1, ca, foc}), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(SP.HSt(crg, st)), R.Alloc.cell(SP.HSt(crg, st)), Cr.Cir.Cell{Mc.Img.header(k, qv, U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(SP.HSt(crg, st)), ca), Hp.Fv(Lg.St.cells(SP.HSt(crg, st)), foc))), 1, ca, foc}), R.Alloc.cell(SP.HSt(crg, st))) &&
    R.Node.ok(x, R.Make.st(SP.HSt(crg, st), 0n, Cr.Cir.Cell{Mc.Img.header(k, qv, U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(SP.HSt(crg, st)), ca), Hp.Fv(Lg.St.cells(SP.HSt(crg, st)), foc))), 1, ca, foc}),
      R.Alloc.cell(SP.HSt(crg, st)), ps, t) == True{} : Bool}) ->
  {Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), Cr.Cir.Cell{Mc.Img.header(k, qv, U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(st), ca), Hp.Fv(Lg.St.cells(st), foc))), 1, ca, foc}), R.Alloc.cell(st)) &&
    R.Node.ok(x, R.Make.st(st, 0n, Cr.Cir.Cell{Mc.Img.header(k, qv, U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(st), ca), Hp.Fv(Lg.St.cells(st), foc))), 1, ca, foc}),
      R.Alloc.cell(st), ps, t) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s1 = {Cr.Cir.State{crg, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +C = {Cr.Cir.Cell{Mc.Img.header(k, qv, U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(cells, ca), Hp.Fv(cells, foc))), 1, ca, foc} : Cr.Cir.Cell}
      +n = R.Alloc.cell(s0)
      +g1 = U32.is_eq(Cr.Cir.Cell.get(1n, C), 1)
      +g2 = Hp.V.counted(Cr.Cir.Cells.set(cells, n, C), n)
      +g3 = R.Node.ok(x, R.Make.st(s1, 0n, C), n, ps, t)
      +hc = K.bool.and_r(g1, g2, K.bool.and_l(g1 && g2, g3, h))
      +hn = K.bool.and_r(g1 && g2, g3, h)
      +e = ops2.node_hst_of(U32.is_zero(free), x, crg, s0, 0n, C, n, ps, t)
      K.bool.and_i(g2, R.Node.ok(x, R.Make.st(s0, 0n, C), n, ps, t), hc,
        (%e : {_ == True{} : Bool}; hn))

def ops2.and_true_sym(b: Bool) -> {b == Bool.and(b, True{}) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# make_succ
# ---------

# field k of the cell in register r
def ops2.ev_fk(st: Cr.Cir.State, +r: Nat, +c: U32, +k: Nat,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.f(k, Mc.M.g(r)), st) == Some{Hp.Fd(k, Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      %Equal.sym(Maybe<&2, U32>, Lg.Reg(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, r), Some{c}, hr) :
        {Cr.Cir.eval.field(k, _, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) ==
          Some{Hp.Fd(k, cells, c)} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(c, image, first, next), True{}, hi) :
        {Cr.Cir.eval.field.if(_, k, cells, c) == Some{Hp.Fd(k, cells, c)} : Maybe<&2, U32>}
      {==}

def ops2.ev_op(+st: Cr.Cir.State, +o: Cr.Cir.Op, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +va: U32, +vb: U32,
  +ha: {Cr.Cir.eval.in(True{}, a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval.in(True{}, b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Cr.Cir.Expr.op{o, a, b}, st) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, a, st), Some{va}, ha) :
    {Cr.Cir.eval.op(o, _, Cr.Cir.eval.in(True{}, b, st)) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, b, st), Some{vb}, hb) :
    {Cr.Cir.eval.op(o, Some{va}, _) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}
  {==}

# an if, with linear resources given to the branch that runs
def ops2.sc.pick4(b: Bool, +x: Hp.Cx, +bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt,
  +st: Cr.Cir.State, -Q: Cr.Cir.State -> Type, -A: Type, -B: Type, -C: Type, -D: Type, a: A, bb: B, c: C, d: D,
  kt: {b == True{} : Bool} -> A -> B -> C -> D -> SS.Exec(x, bd, funcs, t, st, Q),
  kf: {b == False{} : Bool} -> A -> B -> C -> D -> SS.Exec(x, bd, funcs, e, st, Q)) ->
  SS.Exec(x, bd, funcs, Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(b)), e, t), st, Q):
  match b:
    case True{}:
      kt({==}, a, bb, c, d)
    case False{}:
      kf({==}, a, bb, c, d)

# a register of states with the same registers
def ops2.reg_of_regs(+s2: Cr.Cir.State, +s1: Cr.Cir.State, +r: Nat,
  +e: {Lg.St.regs(s2) == Lg.St.regs(s1) : List<&2, U32>}) -> {Lg.St.reg(s2, r) == Lg.St.reg(s1, r) : U32}:
  +D2 : U32 = Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s2), r), 0)
  +D1 : U32 = Maybe.default(&2, U32, List.get(&2, U32, Lg.St.regs(s1), r), 0)
  Equal.trans(U32, Lg.St.reg(s2, r), D1, Lg.St.reg(s1, r),
    Equal.trans(U32, Lg.St.reg(s2, r), D2, D1, Equal.sym(U32, D2, Lg.St.reg(s2, r), SE.se.st_reg.regs(s2, r)),
      Equal.cong(List<&2, U32>, U32, z => Maybe.default(&2, U32, List.get(&2, U32, z, r), 0), Lg.St.regs(s2), Lg.St.regs(s1), e)),
    SE.se.st_reg.regs(s1, r))

# the kid's term in the Hp view, read on st
def ops2.hst_tm(+x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term,
  +rest: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +hH: {Hp.H(x, SP.HSt(crg, st), L, Con{Hp.Rt{c, 0n, t}, rest}, fs, []) == True{} : Bool}) ->
  {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n) == Some{t} : Maybe<&2, Bk.Term>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s1 = {Cr.Cir.State{crg, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      -G = {Hp.V.tm(U32.to_nat(next), x, cells, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      Ret.rt.sp.p_elim({Hp.V.held.at(x, s1, c, 0n, t) == True{} : Bool},
        {Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, c), x, s1, L) == True{} : Bool}, G,
        Ret.rt.sp.h_rts_head_in(x, s1, L, c, t, rest, fs, [], hH), +hheld => +_ =>
      Ret.rt.sp.p_elim({Hp.V.tm(U32.to_nat(next), x, cells, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
        {Hp.V.rc(U32.to_nat(next), cells, c, 0n) == True{} : Bool}, G,
        Ret.rt.sp.v_held_at_parts(x, s1, c, t, hheld), +htm => +_ => htm))

# a node of a fixed cell on SP.HSt(crg, st) is the make premise on st
def ops2.mk_hst_cell(+x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +C: Cr.Cir.Cell, +ps: List<&2, Hp.Rt>, +t: Bk.Term,
  +h: {U32.is_eq(Cr.Cir.Cell.get(1n, C), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(SP.HSt(crg, st)), R.Alloc.cell(SP.HSt(crg, st)), C), R.Alloc.cell(SP.HSt(crg, st))) &&
    R.Node.ok(x, R.Make.st(SP.HSt(crg, st), 0n, C), R.Alloc.cell(SP.HSt(crg, st)), ps, t) == True{} : Bool}) ->
  {Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), C), R.Alloc.cell(st)) &&
    R.Node.ok(x, R.Make.st(st, 0n, C), R.Alloc.cell(st), ps, t) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s1 = {Cr.Cir.State{crg, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +n = R.Alloc.cell(s0)
      +g1 = U32.is_eq(Cr.Cir.Cell.get(1n, C), 1)
      +g2 = Hp.V.counted(Cr.Cir.Cells.set(cells, n, C), n)
      +g3 = R.Node.ok(x, R.Make.st(s1, 0n, C), n, ps, t)
      +hc = K.bool.and_r(g1, g2, K.bool.and_l(g1 && g2, g3, h))
      +hn = K.bool.and_r(g1 && g2, g3, h)
      +e = ops2.node_hst_of(U32.is_zero(free), x, crg, s0, 0n, C, n, ps, t)
      K.bool.and_i(g2, R.Node.ok(x, R.Make.st(s0, 0n, C), n, ps, t), hc, (%e : {_ == True{} : Bool}; hn))

# BdRoom for two cells gives it for one
def ops2.room21(+x: Hp.Cx, +L: List<&2, U32>, bd: SS.Bound, hr: SE.BdRoom(x, 2n, L, bd)) -> SE.BdRoom(x, 1n, L, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      SE.se.nat_le_trans(1n+List.length(&2, U32, L), 2n+List.length(&2, U32, L), cap,
        SE.se.nat_le_succ_r(1n+List.length(&2, U32, L), 1n+List.length(&2, U32, L), SE.se.nat_le_refl(1n+List.length(&2, U32, L))), hr)

# MemOk after a make (one new cell) and a dec
def ops2.memok_dec(+x: Hp.Cx, +st: Cr.Cir.State, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +L: List<&2, U32>, +L2: List<&2, U32>,
  bd: SS.Bound, hr: SE.BdRoom(x, 1n, L, bd),
  +hst1: {Nat.is_le(R.Stat(s1), R.Stat(st)) == True{} : Bool},
  +hw1: {R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
  +hst2: {Nat.is_le(R.Stat(s2), R.Stat(s1)) == True{} : Bool},
  +hnx: {Lg.St.next(s2) == Lg.St.next(s1) : U32},
  +hlen: {Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) == True{} : Bool}) ->
  {SS.MemOk(x, st, s2, L2, bd) == True{} : Bool}:
  match bd:
    case SS.Bound.any{}:
      SE.se.nat_le_trans(R.Stat(s2), R.Stat(s1), R.Stat(st), hst2, hst1)
    case SS.Bound.fin{_, _, +cap}:
      +hs12 = SE.se.nat_le_trans(R.Stat(s2), R.Stat(s1), R.Stat(st), hst2, hst1)
      +n : Nat = 1n+List.length(&2, U32, L)
      +hrr : {Nat.is_le(n, cap) == True{} : Bool} = hr
      +hw2 : {R.Hw(st, s2, Hp.Cx.fi(x), n) == True{} : Bool} =
        (%Equal.sym(U32, Lg.St.next(s2), Lg.St.next(s1), hnx) :
          {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), n))) == True{} : Bool}; hw1)
      K.bool.and_i(Nat.is_le(List.length(&2, U32, L2), cap) && R.Hw(st, s2, Hp.Cx.fi(x), cap), Nat.is_le(R.Stat(s2), R.Stat(st)),
        K.bool.and_i(Nat.is_le(List.length(&2, U32, L2), cap), R.Hw(st, s2, Hp.Cx.fi(x), cap),
          SE.se.nat_le_trans(List.length(&2, U32, L2), n, cap, hlen, hrr),
          SE.se.mk.hw_wk(st, s2, Hp.Cx.fi(x), n, cap, hw2, hrr)),
        hs12)

# NonTailPost (code 0) from its parts
def ops2.ntp(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound, +s2: Cr.Cir.State, +L2: List<&2, U32>, +t: Bk.Term,
  +hcg: {SS.CgH(x, meta, nregs, s2, L2, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +hsf: {SS.SameFixed(st, s2) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) == True{} : Bool},
  +hkb: {SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s2), nr, Con{dst, SS.Scratch(ar)}, 0n) == True{} : Bool},
  +ecode: {U32.to_nat(Lg.St.reg(s2, ar)) == 0n : Nat},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool},
  +hm: {SS.MemOk(x, st, s2, L2, bd) == True{} : Bool},
  +hkp: {SS.Kept(st, s2, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), target, t, bd)) ->
  SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s2):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +ws : List<&2, Nat> = Con{dst, SS.Scratch(ar)}
  +g1 = SS.CgH(x, meta, nregs, s2, L2, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, RR}, sp, fs, [])
  +gf = SS.FrameBelow(st, s2, nr, ws)
  +gv = El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +gm = SS.MemOk(x, st, s2, L2, bd)
  +hfb = K.bool.and_i(SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s2), nr, ws, 0n), SS.SameFixed(st, s2), hkb, hsf)
  post0 : SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, s2) =
    (L2, (t, (K.bool.and_i(g1 && gf && gv, gm, K.bool.and_i(g1 && gf, gv, K.bool.and_i(g1, gf, hcg, hfb), hvt), hm), (hs, hkp))))
  (K.bool.and_i(SS.SameFixed(st, s2), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)), hsf, hag),
    (%Equal.sym(Nat, U32.to_nat(Lg.St.reg(s2, ar)), 0n, ecode) :
      SS.NonTailPost.of(_, x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, target, bd, s2); post0))

# the nat node (rt.tp.mk_node_nat, into register 0)
def ops2.mk_node_nat(+x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +k: U32,
  +hroom: {Hp.Room(x, s, L) == True{} : Bool}) ->
  {U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0}), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s), R.Alloc.cell(s), Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0}), R.Alloc.cell(s)) &&
    R.Node.ok(x, R.Make.st(s, 0n, Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0}), R.Alloc.cell(s), [], Hp.V.nat(U32.to_nat(k))) == True{} : Bool}:
  +hfix = K.bool.and_r(Hp.Part(x, s, L), Hp.Fix(x, s), hroom)
  +m = Lg.St.cells(s)
  +n = R.Alloc.cell(s)
  +cell = {Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0} : Cr.Cir.Cell}
  +s6 = R.Make.st(s, 0n, cell)
  +ecell = Ret.rt.tp.mk_get(s, 0n, cell)
  +ecell_set : {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, cell), n) == cell : Cr.Cir.Cell} = Ret.rt.sp.u32_get_set_eq(m, n, cell)
  +h0m = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, cell), n), cell, ecell_set)
  +hcounted = Ret.rt.tp.counted_new(Cr.Cir.Cells.set(m, n, cell), n, Mc.M.h.nat(), 21, h0m, {==}, {==}, {==}, {==})
  +hnx6 = RP.pr.u32_le_nat(Lg.St.next(s), Lg.St.next(s6), RP.pr.fresh_next_le(x, s, L, 0n, cell, hroom))
  +hnpos6 = N.le_trans(1n, U32.to_nat(Lg.St.next(s)), U32.to_nat(Lg.St.next(s6)), RP.pr.next_pos(x, s, hfix), hnx6)
  +hno = Ret.rt.u.node_nat(x, s6, n, k, Ret.rt.sp.fresh_nz(x, s, L, hroom), hnpos6, ecell)
  K.bool.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, cell), 1) && Hp.V.counted(Cr.Cir.Cells.set(m, n, cell), n),
    R.Node.ok(x, s6, n, [], Hp.V.nat(U32.to_nat(k))),
    K.bool.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, cell), 1), Hp.V.counted(Cr.Cir.Cells.set(m, n, cell), n), {==}, hcounted), hno)

# after the nat make: the dec of rn, and the post
def ops2.sc.nat_post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound, +t: Bk.Term, +A: U32,
  +s1: Cr.Cir.State, +s2: Cr.Cir.State,
  hr2: SE.BdRoom(x, 1n, L, bd),
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), target, t, bd),
  +hsf1: {SS.SameFixed(st, s1) == True{} : Bool},
  +hag1: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool},
  +hk1: {Lg.St.kept(st, s1, [dst]) == True{} : Bool},
  +hrd: {U32.is_eq(Lg.St.reg(s1, dst), A) == True{} : Bool},
  +hst1: {Nat.is_le(R.Stat(s1), R.Stat(st)) == True{} : Bool},
  +hw1: {R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
  +hkm: {SS.Kept(st, s1, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  dp: SE.se.DecPost(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{A, 0n, t}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, s2)) ->
  SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s2):
  match dp:
    case (+L2, (+hdb, +hregs)):
      +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
      +L1 = {Con{A, L} : List<&2, U32>}
      +d1 = SS.CgH(x, meta, nregs, s2, L2, Con{Hp.Rt{A, 0n, t}, RR}, sp, fs, [])
      +d2 = SS.SameFixed(s1, s2)
      +d3 = I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(s2))
      +d4 = R.Shrunk(L2, L1)
      +d5 = U32.is_eq(Lg.St.next(s2), Lg.St.next(s1))
      +d6 = Nat.is_le(R.Stat(s2), R.Stat(s1))
      +hdb6 = K.bool.and_l(d1 && d2 && d3 && d4 && d5 && d6, SS.Kept(s1, s2, Con{Hp.Rt{A, 0n, t}, RR}), hdb)
      +e5 = K.bool.and_l(d1 && d2 && d3 && d4 && d5, d6, hdb6)
      +hst2 = K.bool.and_r(d1 && d2 && d3 && d4 && d5, d6, hdb6)
      +e4 = K.bool.and_l(d1 && d2 && d3 && d4, d5, e5)
      +hnx = SE.se.u32_eq_ok(Lg.St.next(s2), Lg.St.next(s1), K.bool.and_r(d1 && d2 && d3 && d4, d5, e5))
      +e3 = K.bool.and_l(d1 && d2 && d3, d4, e4)
      +hshr = K.bool.and_r(d1 && d2 && d3, d4, e4)
      +hlen = K.bool.and_r(R.Live.sub(L2, L1), Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L1)), hshr)
      +e2 = K.bool.and_l(d1 && d2, d3, e3)
      +hag2 = K.bool.and_r(d1 && d2, d3, e3)
      +hcg = K.bool.and_l(d1, d2, e2)
      +hsf2 = K.bool.and_r(d1, d2, e2)
      +erd2 : {Lg.St.reg(s2, dst) == A : U32} = Equal.trans(U32, Lg.St.reg(s2, dst), Lg.St.reg(s1, dst), A,
        ops2.reg_of_regs(s2, s1, dst, hregs), SE.se.u32_eq_ok(Lg.St.reg(s1, dst), A, hrd))
      +hcg2 : {SS.CgH(x, meta, nregs, s2, L2, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, RR}, sp, fs, []) == True{} : Bool} = (%Equal.sym(U32, Lg.St.reg(s2, dst), A, erd2) :
        {SS.CgH(x, meta, nregs, s2, L2, Con{Hp.Rt{_, 0n, t}, RR}, sp, fs, []) == True{} : Bool}; hcg)
      +hsf = SE.se.same_fixed.trans(st, s1, s2, hsf1, hsf2)
      +hag = SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(s1), Lg.St.cells(s2), hag1, hag2)
      +hkr = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(s1), [dst], 0n), U32.is_le(Lg.St.next(st), Lg.St.next(s1)), hk1)
      +hkb1 = SE.se.mk.rkb(Lg.St.regs(st), Lg.St.regs(s1), nr, dst, SS.Scratch(ar), 0n, hkr)
      +hkb : {SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s2), nr, Con{dst, SS.Scratch(ar)}, 0n) == True{} : Bool} = (%Equal.sym(List<&2, U32>, Lg.St.regs(s2), Lg.St.regs(s1), hregs) :
        {SS.RegsKeptBelow(Lg.St.regs(st), _, nr, Con{dst, SS.Scratch(ar)}, 0n) == True{} : Bool}; hkb1)
      +ear : {Lg.St.reg(s2, ar) == Lg.St.reg(st, ar) : U32} = Equal.trans(U32, Lg.St.reg(s2, ar), Lg.St.reg(s1, ar), Lg.St.reg(st, ar),
        ops2.reg_of_regs(s2, s1, ar, hregs), SE.se.mk.kept_reg(st, s1, dst, ar, hk1, hne))
      +ecode : {U32.to_nat(Lg.St.reg(s2, ar)) == 0n : Nat} = (%Equal.sym(U32, Lg.St.reg(s2, ar), Lg.St.reg(st, ar), ear) : {U32.to_nat(_) == 0n : Nat};
        SE.se.u32_to_nat_zero(Lg.St.reg(st, ar), hz))
      +hm = ops2.memok_dec(x, st, s1, s2, L, L2, bd, hr2, hst1, hw1, hst2, hnx, hlen)
      ops2.ntp(x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s2, L2, t,
        hcg2, hsf, hag, hkb, ecode, hvt, hm,
        SE.se.kept.trans_r(x, meta, st, s1, s2, RR, hrts, hkm,
          SE.se.kept.tail(s1, s2, Hp.Rt{A, 0n, t}, RR,
            SE.se.gap.dec_kept(x, meta, nregs, s1, L1, L2, Con{Hp.Rt{A, 0n, t}, RR}, sp, fs, s2, hdb))), hs)

# the nat branch of make_succ: a nat cell of field 2 + 1, then the dec of rn
def ops2.sc.natb(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +rn: Nat, +dst: Nat, +vn: Bk.Term, +target: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State,
  +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{Lg.St.reg(st, rn), 0n, vn}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), target, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}}, bd),
  hr1: SE.BdRoom(x, 1n, L, bd), hr2: SE.BdRoom(x, 1n, L, bd),
  hmk: SE.MakeSS(extra), hdc: SE.DecSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), vn, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hrn: {Nat.is_lt(rn, nregs) == True{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdn: {Nat.is_eq(dst, rn) == False{} : Bool},
  +ern: {Lg.Reg(st, rn) == Some{Lg.St.reg(st, rn)} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, Lg.St.reg(st, rn)) == True{} : Bool},
  +etg21: {Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, rn)) == Mc.T.nat() : U32},
  +hlt: {U32.is_lt(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, rn)), 4294967295) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(1)), Mc.M.c(0)), Mc.M.dec(rn)]), st, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +cn = Lg.St.reg(st, rn)
  +m = Lg.St.cells(st)
  +F = R.Funcs(extra)
  +rs1 = {Con{Hp.Rt{cn, 0n, vn}, RR} : List<&2, Hp.Rt>}
  +T = {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}
  +w = Hp.Fd(2n, m, cn)
  +pv = U32.add(w, 1)
  +cell = {Cr.Cir.Cell{Mc.M.h.nat(), 1, pv, 0} : Cr.Cir.Cell}
  +A = R.Alloc.cell(st)
  +crg = VM.CallerRegs(sp)
  +hH = VD.vmd.cgh.fwd(x, meta, nregs, crg, st, L, rs1, sp, fs, [], mp, hic, VM.vm.caller_regs_len(sp), VMK.vmk.hst_reg_sp(sp, st), hh)
  +htm = ops2.hst_tm(x, crg, st, L, cn, vn, RR, fs, hH)
  +hw = Hp.view.nat(U32.to_nat(Lg.St.next(st)), x, m, cn, 0n, vn, htm, etg21)
  +en = Ret.rt.tp.u32_add1_nat(w, hlt)
  +eT : {Hp.V.nat(U32.to_nat(pv)) == T : Bk.Term} = Equal.trans(Bk.Term, Hp.V.nat(U32.to_nat(pv)), Hp.V.nat(1n+U32.to_nat(w)), T,
    Equal.cong(Nat, Bk.Term, z => Hp.V.nat(z), U32.to_nat(pv), 1n+U32.to_nat(w), en),
    Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, z, Bk.Term.Lab{Pg.Program.name.unit()}}},
      Hp.V.nat(U32.to_nat(w)), vn, Equal.sym(Bk.Term, vn, Hp.V.nat(U32.to_nat(w)), hw)))
  +hroomH = Ret.rt.h.room(x, SP.HSt(crg, st), L, rs1, fs, [], hH)
  +hn0 = ops2.mk_node_nat(x, SP.HSt(crg, st), L, pv, hroomH)
  +hn1 = ops2.mk_hst_cell(x, crg, st, cell, [], Hp.V.nat(U32.to_nat(pv)), hn0)
  +hnode : {Hp.V.counted(Cr.Cir.Cells.set(m, A, cell), A) && R.Node.ok(x, R.Make.st(st, 0n, cell), A, [], T) == True{} : Bool} =
    (%eT : {Hp.V.counted(Cr.Cir.Cells.set(m, A, cell), A) && R.Node.ok(x, R.Make.st(st, 0n, cell), A, [], _) == True{} : Bool}; hn1)
  +hea = ops2.ev_op(st, Cr.Cir.Op.add{}, Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(1), w, 1, ops2.ev_fk(st, rn, cn, 2n, ern, hi), {==})
  +hvT : {El.Eval.vals(Hp.Cx.ds(x), T, False{}) == True{} : Bool} = K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), vn, False{}), True{}, hv, {==})
  +MK = Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(1)), Mc.M.c(0))
  +S2 = {Cr.Cir.Stmt.seq{Mc.M.dec(rn), Cr.Cir.Stmt.nop{}} : Cr.Cir.Stmt}
  td = hmk(x, meta, nregs, st, L, rs1, [], sp, fs, dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(1)), Mc.M.c(0),
    Mc.M.h.nat(), pv, 0, T, mp, rm, hic, hdst, hnregs, hh, {==}, hea, {==}, {==}, {==}, hnode)
  ex1 = SE.se.exec.of_tot(x, bd, F, MK, st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    s1 => SE.MakePost(x, meta, nregs, st, L, rs1, sp, fs, dst, Mc.M.h.nat(), pv, 0, T, A, s1),
    SE.se.mk.bdle(x, L, bd, hr1), td)
  SE.se.exec.seq(x, bd, F, MK, S2, st, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
    SE.se.exec.wk(x, bd, F, MK, st,
      s1 => SE.MakePost(x, meta, nregs, st, L, rs1, sp, fs, dst, Mc.M.h.nat(), pv, 0, T, A, s1),
      s1 => SS.Exec(x, bd, F, S2, s1, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
      +s1 => mk0 => SE.se.mk.tt_k(SE.MakeB(x, meta, nregs, st, L, rs1, sp, fs, dst, Mc.M.h.nat(), pv, 0, T, A, s1), mk0,
        SS.Exec(x, bd, F, S2, s1, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), +mk1 => +mk1b =>
          +c1 = SS.CgH(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{A, 0n, T}, rs1}, sp, fs, [])
          +c2 = SS.SameFixed(st, s1)
          +c3 = I.ImgOK.agree(x, m, Lg.St.cells(s1))
          +c4 = Lg.St.kept(st, s1, [dst])
          +c5 = U32.is_eq(Lg.St.reg(s1, dst), A)
          +c6 = Nat.is_le(R.Stat(s1), R.Stat(st))
          +c7 = R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
          +ck8 = SS.Kept(st, s1, rs1)
          +mk1_k = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, ck8, mk1)
          +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, mk1_k)
          +hw1 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, mk1_k)
          +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
          +hst1 = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, g6)
          +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
          +hrd = K.bool.and_r(c1 && c2 && c3 && c4, c5, g5)
          +g3 = K.bool.and_l(c1 && c2 && c3, c4, g4)
          +hk1 = K.bool.and_r(c1 && c2 && c3, c4, g4)
          +g2 = K.bool.and_l(c1 && c2, c3, g3)
          +hag1 = K.bool.and_r(c1 && c2, c3, g3)
          +hcg1 = K.bool.and_l(c1, c2, g2)
          +hsf1 = K.bool.and_r(c1, c2, g2)
          +hsw = SE.se.cgh_rts_swap(x, meta, nregs, s1, Con{A, L}, [], Hp.Rt{A, 0n, T}, Hp.Rt{cn, 0n, vn}, RR, sp, fs, [], hcg1)
          +hn1r = SE.se.op.cgh_nregs(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{A, 0n, T}, rs1}, sp, fs, hcg1)
          +hrn1 = SE.se.nat_lt_of_succ_le(rn, Lg.St.nregs(s1), SE.se.nat_le_trans(1n+rn, nregs, Lg.St.nregs(s1), SE.se.nat_succ_le_of_lt(rn, nregs, hrn), hn1r))
          +ekr = SE.se.mk.kept_reg(st, s1, dst, rn, hk1, hdn)
          +hr0 : {Lg.Reg(s1, rn) == Some{cn} : Maybe<&2, U32>} = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, rn), Some{Lg.St.reg(s1, rn)}, Some{cn},
            RP.pr.reg_some(s1, rn, hrn1), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Lg.St.reg(s1, rn), cn, ekr))
          SE.se.g.move(x, meta, m, Lg.St.cells(s1), rm, hic, hag1, SS.Exec(x, bd, F, S2, s1, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), +rm1 => +hic1 =>
            SE.se.exec.seq(x, bd, F, Mc.M.dec(rn), Cr.Cir.Stmt.nop{}, s1, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
              SE.se.dec.exec(x, meta, extra, nregs, s1, Con{A, L}, Con{Hp.Rt{A, 0n, T}, RR}, sp, fs, rn, cn, 0n, vn, bd,
                hsw, hr0, mp, rm1, hic1, hdc,
                s2 => SS.Exec(x, bd, F, Cr.Cir.Stmt.nop{}, s2, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
                +s2 => dp => SE.se.exec.nop(x, bd, F, s2, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
                  ops2.sc.nat_post(x, meta, nregs, self_k, ar, nr, dst, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, T, A,
                    s1, s2, hr2, hne, hz, hvT, hs, hsf1, hag1, hk1, hrd, hst1, hw1,
                    SE.se.kept.tail(st, s1, Hp.Rt{cn, 0n, vn}, RR,
                      SE.se.gap.make_kept(x, meta, nregs, st, L, rs1, sp, fs, dst, Mc.M.h.nat(), pv, 0, T, s1, mk1b)),
                    SE.se.rts.tail(Hp.Rt{cn, 0n, vn}, RR, x, meta, st, SE.se.cgh.rts(x, meta, nregs, st, L, rs1, sp, fs, [], hh)),
                    dp)))))),
      ex1))

# the header of a Tup{Q1, .., ..} make whose DATA and fv come from register r
def ops2.hE(+r: Nat) -> Cr.Cir.Expr:
  Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(Mc.F.data()))),
    Mc.M.shl(Mc.M.fv(Mc.M.g(r)), Mc.M.c(13)))

def ops2.HE(+F: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Cr.Cir.eval.op(Cr.Cir.Op.or{},
    Cr.Cir.eval.op(Cr.Cir.Op.or{},
      Cr.Cir.eval.op(Cr.Cir.Op.or{}, Cr.Cir.eval.op(Cr.Cir.Op.or{}, Some{Mc.T.tup()}, Cr.Cir.eval.op(Cr.Cir.Op.shl{}, Some{1}, Some{6})), Some{Mc.F.value()}),
      Cr.Cir.eval.op(Cr.Cir.Op.and{}, F, Some{Mc.F.data()})),
    Cr.Cir.eval.op(Cr.Cir.Op.shl{}, Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, F, Some{13}), Some{13}))

def ops2.rawE(+h: U32) -> U32:
  U32.or(U32.or(U32.or(U32.or(10, U32.shln(1, 6n)), 256), U32.and(h, 512)), U32.shln(U32.shrn(h, 13n), 13n))

def ops2.ev_hE_split(+st: Cr.Cir.State, +r: Nat) ->
  {Cr.Cir.eval.in(True{}, ops2.hE(r), st) == ops2.HE(Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(r)), st)) : Maybe<&2, U32>}:
  {==}

def ops2.HE_val(+h: U32) -> {ops2.HE(Some{h}) == Some{ops2.rawE(h)} : Maybe<&2, U32>}:
  {==}

def ops2.ev_hE(+st: Cr.Cir.State, +r: Nat, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, ops2.hE(r), st) == Some{ops2.rawE(Hp.Fd(0n, Lg.St.cells(st), c))} : Maybe<&2, U32>}:
  +h = Hp.Fd(0n, Lg.St.cells(st), c)
  +e0 = ops2.ev_fk(st, r, c, 0n, hr, hi)
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, ops2.hE(r), st), ops2.HE(Some{h}), Some{ops2.rawE(h)},
    Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, ops2.hE(r), st), ops2.HE(Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(r)), st)), ops2.HE(Some{h}),
      ops2.ev_hE_split(st, r),
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => ops2.HE(z), Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(r)), st), Some{h}, e0)),
    ops2.HE_val(h))

def ops2.rawE_eq(+h: U32, +d: Bool, +fvx: U32,
  +eda: {U32.is_ne(U32.and(h, 512), 0) == d : Bool},
  +efv: {U32.shrn(h, 13n) == fvx : U32}) ->
  {ops2.rawE(h) == Mc.Img.header(Mc.T.tup(), 1, U32.or(256, Bool.pick(U32, d, 512, 0)), fvx) : U32}:
  +X = U32.or(10, U32.shln(1, 6n))
  +D = U32.and(h, 512)
  +P = Bool.pick(U32, d, 512, 0)
  +S = U32.shln(U32.shrn(h, 13n), 13n)
  +eD : {D == P : U32} = Equal.trans(U32, D, Bool.pick(U32, U32.is_ne(D, 0), 512, 0), P, Ret.rt.u32.and_512(h),
    Equal.cong(Bool, U32, z => Bool.pick(U32, z, 512, 0), U32.is_ne(D, 0), d, eda))
  Equal.trans(U32, ops2.rawE(h), U32.or(U32.or(X, U32.or(256, D)), S), Mc.Img.header(Mc.T.tup(), 1, U32.or(256, P), fvx),
    Equal.cong(U32, U32, z => U32.or(z, S), U32.or(U32.or(X, 256), D), U32.or(X, U32.or(256, D)), Ret.rt.u32.or_assoc(X, 256, D)),
    Equal.trans(U32, U32.or(U32.or(X, U32.or(256, D)), S), U32.or(U32.or(X, U32.or(256, P)), S), Mc.Img.header(Mc.T.tup(), 1, U32.or(256, P), fvx),
      Equal.cong(U32, U32, z => U32.or(U32.or(X, U32.or(256, z)), S), D, P, eD),
      Equal.cong(U32, U32, z => U32.or(U32.or(X, U32.or(256, P)), U32.shln(z, 13n)), U32.shrn(h, 13n), fvx, efv)))

def ops2.ne4(a: Nat) -> {Nat.is_eq(4n+a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      ops2.ne4(p)

def ops2.u32_eq_trans(+a: U32, +b: U32, +c: U32, +hab: {U32.is_eq(a, b) == True{} : Bool}, +hbc: {U32.is_eq(b, c) == True{} : Bool}) ->
  {U32.is_eq(a, c) == True{} : Bool}:
  (%Equal.sym(U32, a, b, SE.se.u32_eq_ok(a, b, hab)) : {U32.is_eq(_, c) == True{} : Bool}; hbc)

# two kept steps, [ta] then [dst], keep the registers below nr but dst and the scratch
def ops2.rkb2(r0: List<&2, U32>, r1: List<&2, U32>, r2: List<&2, U32>, +nr: Nat, +dst: Nat, +ta: Nat, +S: List<&2, Nat>, +i: Nat,
  +hk1: {Lg.Regs.kept(r0, r1, [ta], i) == True{} : Bool},
  +hk2: {Lg.Regs.kept(r1, r2, [dst], i) == True{} : Bool}) ->
  {SS.RegsKeptBelow(r0, r2, nr, Con{dst, Con{ta, S}}, i) == True{} : Bool}:
  match r0 r1:
    case Nil{} Nil{}:
      match r2:
        case Nil{}:
          {==}
        case Con{_, _}:
          K.bool.ff({SS.RegsKeptBelow([], r2, nr, Con{dst, Con{ta, S}}, i) == True{} : Bool}, hk2)
    case Con{+a, +ar} Con{+b, +br}:
      match r2:
        case Nil{}:
          K.bool.ff({SS.RegsKeptBelow(Con{a, ar}, [], nr, Con{dst, Con{ta, S}}, i) == True{} : Bool}, hk2)
        case Con{+c, +cr}:
          +W = {Con{dst, Con{ta, S}} : List<&2, Nat>}
          -G = {Nat.is_ge(i, nr) || K.Has(W, i) || U32.is_eq(a, c) == True{} : Bool}
          +hd1 = K.bool.and_l(K.Has([ta], i) || U32.is_eq(a, b), Lg.Regs.kept(ar, br, [ta], 1n+i), hk1)
          +tl1 = K.bool.and_r(K.Has([ta], i) || U32.is_eq(a, b), Lg.Regs.kept(ar, br, [ta], 1n+i), hk1)
          +hd2 = K.bool.and_l(K.Has([dst], i) || U32.is_eq(b, c), Lg.Regs.kept(br, cr, [dst], 1n+i), hk2)
          +tl2 = K.bool.and_r(K.Has([dst], i) || U32.is_eq(b, c), Lg.Regs.kept(br, cr, [dst], 1n+i), hk2)
          +g1 : G =
            SE.se.dc.or_elim(K.Has([dst], i), U32.is_eq(b, c), G, hd2,
              +hx => SE.se.dc.or_elim(Nat.is_eq(dst, i), K.Has([], i), G, hx,
                +h1 => K.bool.or_l(Nat.is_ge(i, nr) || K.Has(W, i), U32.is_eq(a, c),
                  K.bool.or_r(Nat.is_ge(i, nr), K.Has(W, i), K.bool.or_l(Nat.is_eq(dst, i), K.Has(Con{ta, S}, i), h1))),
                +h2 => K.bool.ff(G, h2)),
              +hbc => SE.se.dc.or_elim(K.Has([ta], i), U32.is_eq(a, b), G, hd1,
                +hy => SE.se.dc.or_elim(Nat.is_eq(ta, i), K.Has([], i), G, hy,
                  +h1 => K.bool.or_l(Nat.is_ge(i, nr) || K.Has(W, i), U32.is_eq(a, c),
                    K.bool.or_r(Nat.is_ge(i, nr), K.Has(W, i), K.bool.or_r(Nat.is_eq(dst, i), K.Has(Con{ta, S}, i),
                      K.bool.or_l(Nat.is_eq(ta, i), K.Has(S, i), h1)))),
                  +h2 => K.bool.ff(G, h2)),
                +hab => K.bool.or_r(Nat.is_ge(i, nr) || K.Has(W, i), U32.is_eq(a, c), ops2.u32_eq_trans(a, b, c, hab, hbc))))
          K.bool.and_i(Nat.is_ge(i, nr) || K.Has(W, i) || U32.is_eq(a, c), SS.RegsKeptBelow(ar, cr, nr, W, 1n+i),
            g1, ops2.rkb2(ar, br, cr, nr, dst, ta, S, 1n+i, tl1, tl2))
    case Nil{} Con{_, _}:
      K.bool.ff({SS.RegsKeptBelow([], r2, nr, Con{dst, Con{ta, S}}, i) == True{} : Bool}, hk1)
    case Con{+a, +ar} Nil{}:
      K.bool.ff({SS.RegsKeptBelow(Con{a, ar}, r2, nr, Con{dst, Con{ta, S}}, i) == True{} : Bool}, hk1)

# BdRoom for two cells is BdRoom for one more cell after one
def ops2.room2c(+x: Hp.Cx, +A: U32, +L: List<&2, U32>, bd: SS.Bound, hr: SE.BdRoom(x, 2n, L, bd)) -> SE.BdRoom(x, 1n, Con{A, L}, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      hr

# MemOk after two makes
def ops2.memok2(+x: Hp.Cx, +st: Cr.Cir.State, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +L: List<&2, U32>, +A1: U32, +A2: U32,
  bd: SS.Bound, hr: SE.BdRoom(x, 2n, L, bd),
  +hst1: {Nat.is_le(R.Stat(s1), R.Stat(st)) == True{} : Bool},
  +hw1: {R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
  +hst2: {Nat.is_le(R.Stat(s2), R.Stat(s1)) == True{} : Bool},
  +hw2: {R.Hw(s1, s2, Hp.Cx.fi(x), 2n+List.length(&2, U32, L)) == True{} : Bool}) ->
  {SS.MemOk(x, st, s2, Con{A2, Con{A1, L}}, bd) == True{} : Bool}:
  match bd:
    case SS.Bound.any{}:
      SE.se.nat_le_trans(R.Stat(s2), R.Stat(s1), R.Stat(st), hst2, hst1)
    case SS.Bound.fin{_, _, +cap}:
      +hrr : {Nat.is_le(2n+List.length(&2, U32, L), cap) == True{} : Bool} = hr
      +hs12 = SE.se.nat_le_trans(R.Stat(s2), R.Stat(s1), R.Stat(st), hst2, hst1)
      +a = U32.to_nat(Lg.St.next(st))
      +a1 = U32.to_nat(Lg.St.next(s1))
      +f = U32.to_nat(Hp.Cx.fi(x))
      +n1 : Nat = 1n+List.length(&2, U32, L)
      +n2 : Nat = 2n+List.length(&2, U32, L)
      +hn12 = SE.se.nat_le_succ_r(n1, n1, SE.se.nat_le_refl(n1))
      +h1a : {Nat.is_le(a1, Nat.max(a, Nat.add(f, n2))) == True{} : Bool} =
        SE.se.nat_le_trans(a1, Nat.max(a, Nat.add(f, n1)), Nat.max(a, Nat.add(f, n2)), hw1,
          SE.se.mk.max_mono(a, Nat.add(f, n1), a, Nat.add(f, n2), SE.se.nat_le_refl(a),
            SE.se.nat_le_add_both(f, f, n1, n2, SE.se.nat_le_refl(f), hn12)))
      +hw22 : {R.Hw(st, s2, Hp.Cx.fi(x), n2) == True{} : Bool} =
        SE.se.nat_le_trans(U32.to_nat(Lg.St.next(s2)), Nat.max(a1, Nat.add(f, n2)), Nat.max(a, Nat.add(f, n2)), hw2,
          SE.se.mk.max_le(a1, Nat.add(f, n2), Nat.max(a, Nat.add(f, n2)), h1a, SE.se.mk.le_max_r(a, Nat.add(f, n2))))
      K.bool.and_i(Nat.is_le(n2, cap) && R.Hw(st, s2, Hp.Cx.fi(x), cap), Nat.is_le(R.Stat(s2), R.Stat(st)),
        K.bool.and_i(Nat.is_le(n2, cap), R.Hw(st, s2, Hp.Cx.fi(x), cap), hrr,
          SE.se.mk.hw_wk(st, s2, Hp.Cx.fi(x), n2, cap, hw22, hrr)),
        hs12)

# the post after the two makes of the tup branch
def ops2.sc.tup_post(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +rn: Nat, +dst: Nat, +vn: Bk.Term, +target: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State,
  +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound, +A1: U32, +s1: Cr.Cir.State, +s2: Cr.Cir.State, +hv2: U32, +av2: U32, +bv2: U32,
  hrm: SE.BdRoom(x, 2n, L, bd),
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hta_ne: {Nat.is_eq(Cg.Cg.r.ta(ar), ar) == False{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}}, False{}) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), target, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}}, bd),
  +hsf1: {SS.SameFixed(st, s1) == True{} : Bool},
  +hag1: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool},
  +hk1: {Lg.St.kept(st, s1, [Cg.Cg.r.ta(ar)]) == True{} : Bool},
  +hst1: {Nat.is_le(R.Stat(s1), R.Stat(st)) == True{} : Bool},
  +hw1: {R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
  +hkm: {SS.Kept(st, s1, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +mk2: {SE.MakeB(x, meta, nregs, s1, Con{A1, L}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, dst, hv2, av2, bv2, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}}, R.Alloc.cell(s1), s2) == True{} : Bool}) ->
  SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s2):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +T = {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}
  +A2 = R.Alloc.cell(s1)
  +L1 = {Con{A1, L} : List<&2, U32>}
  +c1 = SS.CgH(x, meta, nregs, s2, Con{A2, L1}, Con{Hp.Rt{A2, 0n, T}, RR}, sp, fs, [])
  +c2 = SS.SameFixed(s1, s2)
  +c3 = I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(s2))
  +c4 = Lg.St.kept(s1, s2, [dst])
  +c5 = U32.is_eq(Lg.St.reg(s2, dst), A2)
  +c6 = Nat.is_le(R.Stat(s2), R.Stat(s1))
  +c7 = R.Hw(s1, s2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L1))
  +ck8 = SS.Kept(s1, s2, RR)
  +mk2_k = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, ck8, mk2)
  +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, mk2_k)
  +hw2 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, mk2_k)
  +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
  +hst2 = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, g6)
  +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
  +hrd = K.bool.and_r(c1 && c2 && c3 && c4, c5, g5)
  +g3 = K.bool.and_l(c1 && c2 && c3, c4, g4)
  +hk2 = K.bool.and_r(c1 && c2 && c3, c4, g4)
  +g2 = K.bool.and_l(c1 && c2, c3, g3)
  +hag2 = K.bool.and_r(c1 && c2, c3, g3)
  +hcg = K.bool.and_l(c1, c2, g2)
  +hsf2 = K.bool.and_r(c1, c2, g2)
  +erd = SE.se.u32_eq_ok(Lg.St.reg(s2, dst), A2, hrd)
  +hcg2 : {SS.CgH(x, meta, nregs, s2, Con{A2, L1}, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, T}, RR}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s2, dst), A2, erd) : {SS.CgH(x, meta, nregs, s2, Con{A2, L1}, Con{Hp.Rt{_, 0n, T}, RR}, sp, fs, []) == True{} : Bool}; hcg)
  +hsf = SE.se.same_fixed.trans(st, s1, s2, hsf1, hsf2)
  +hag = SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(s1), Lg.St.cells(s2), hag1, hag2)
  +hkr1 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(s1), [Cg.Cg.r.ta(ar)], 0n), U32.is_le(Lg.St.next(st), Lg.St.next(s1)), hk1)
  +hkr2 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), [dst], 0n), U32.is_le(Lg.St.next(s1), Lg.St.next(s2)), hk2)
  +hkb = ops2.rkb2(Lg.St.regs(st), Lg.St.regs(s1), Lg.St.regs(s2), nr, dst, Cg.Cg.r.ta(ar), [Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar)], 0n, hkr1, hkr2)
  +ear : {Lg.St.reg(s2, ar) == Lg.St.reg(st, ar) : U32} = Equal.trans(U32, Lg.St.reg(s2, ar), Lg.St.reg(s1, ar), Lg.St.reg(st, ar),
    SE.se.mk.kept_reg(s1, s2, dst, ar, hk2, hne), SE.se.mk.kept_reg(st, s1, Cg.Cg.r.ta(ar), ar, hk1, hta_ne))
  +ecode : {U32.to_nat(Lg.St.reg(s2, ar)) == 0n : Nat} = (%Equal.sym(U32, Lg.St.reg(s2, ar), Lg.St.reg(st, ar), ear) : {U32.to_nat(_) == 0n : Nat};
    SE.se.u32_to_nat_zero(Lg.St.reg(st, ar), hz))
  +hm = ops2.memok2(x, st, s1, s2, L, A1, A2, bd, hrm, hst1, hw1, hst2, hw2)
  ops2.ntp(x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s2, Con{A2, L1}, T,
    hcg2, hsf, hag, hkb, ecode, hvt, hm,
    SE.se.kept.trans_r(x, meta, st, s1, s2, RR, hrts, hkm,
      SE.se.gap.make_kept(x, meta, nregs, s1, L1, RR, sp, fs, dst, hv2, av2, bv2, T, s2, mk2)), hs)

# the second make of the tup branch, at s1
def ops2.sc.tup_mid(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +rn: Nat, +dst: Nat, +vn: Bk.Term, +target: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State,
  +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound, +s1: Cr.Cir.State, +hv1: U32, +av1: U32, +bv1: U32,
  hrA: SE.BdRoom(x, 2n, L, bd), hrB: SE.BdRoom(x, 2n, L, bd),
  hmk2: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hta_ne: {Nat.is_eq(Cg.Cg.r.ta(ar), ar) == False{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta_n: {Nat.is_lt(Cg.Cg.r.ta(ar), nregs) == True{} : Bool},
  +hdn: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hvt1: {El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}, False{}) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), target, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}}, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +mk1: {SE.MakeB(x, meta, nregs, st, L, Con{Hp.Rt{Mc.I.lab(Mc.N.succ()), 0n, Bk.Term.Lab{Mc.Img.name.succ()}}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, Cg.Cg.r.ta(ar), hv1, av1, bv1, Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}, R.Alloc.cell(st), s1) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.make(dst, ops2.hE(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(Cg.Cg.r.ta(ar))), Cr.Cir.Stmt.nop{}}, s1, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +F = R.Funcs(extra)
  +ta = Cg.Cg.r.ta(ar)
  +ls = Mc.I.lab(Mc.N.succ())
  +tsu = {Bk.Term.Lab{Mc.Img.name.succ()} : Bk.Term}
  +t1 = {Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term}
  +T = {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}
  +A1 = R.Alloc.cell(st)
  +L1 = {Con{A1, L} : List<&2, U32>}
  +rs1 = {Con{Hp.Rt{ls, 0n, tsu}, RR} : List<&2, Hp.Rt>}
  +ps2 = {[Hp.Rt{ls, 0n, tsu}, Hp.Rt{A1, 0n, t1}] : List<&2, Hp.Rt>}
  +m = Lg.St.cells(st)
  +m1 = Lg.St.cells(s1)
  +crg = VM.CallerRegs(sp)
  +c1 = SS.CgH(x, meta, nregs, s1, L1, Con{Hp.Rt{A1, 0n, t1}, rs1}, sp, fs, [])
  +c2 = SS.SameFixed(st, s1)
  +c3 = I.ImgOK.agree(x, m, m1)
  +c4 = Lg.St.kept(st, s1, [ta])
  +c5 = U32.is_eq(Lg.St.reg(s1, ta), A1)
  +c6 = Nat.is_le(R.Stat(s1), R.Stat(st))
  +c7 = R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
  +ck8 = SS.Kept(st, s1, rs1)
  +mk1_k = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, ck8, mk1)
  +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, mk1_k)
  +hw1 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, mk1_k)
  +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
  +hst1 = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, g6)
  +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
  +hrd = K.bool.and_r(c1 && c2 && c3 && c4, c5, g5)
  +g3 = K.bool.and_l(c1 && c2 && c3, c4, g4)
  +hk1 = K.bool.and_r(c1 && c2 && c3, c4, g4)
  +g2 = K.bool.and_l(c1 && c2, c3, g3)
  +hag1 = K.bool.and_r(c1 && c2, c3, g3)
  +hcg1 = K.bool.and_l(c1, c2, g2)
  +hsf1 = K.bool.and_r(c1, c2, g2)
  +kA = ops2.kid(x, meta, nregs, s1, L1, A1, t1, rs1, sp, fs, hcg1)
  +q1 = SS.V.held.at(x, meta, s1, A1, 0n, t1)
  +q2 = Lg.St.is_cell(s1, A1)
  +q3 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s1)), m1, A1), x, s1, L1)
  +q12 = K.bool.and_l(q1 && q2, q3, kA)
  +hiA = K.bool.and_r(q1, q2, q12)
  +heldA = K.bool.and_l(q1, q2, q12)
  +hsw = SE.se.cgh_rts_swap(x, meta, nregs, s1, L1, [], Hp.Rt{A1, 0n, t1}, Hp.Rt{ls, 0n, tsu}, RR, sp, fs, [], hcg1)
  +hn1r = SE.se.op.cgh_nregs(x, meta, nregs, s1, L1, Con{Hp.Rt{A1, 0n, t1}, rs1}, sp, fs, hcg1)
  +hta1 = SE.se.nat_lt_of_succ_le(ta, Lg.St.nregs(s1), SE.se.nat_le_trans(1n+ta, nregs, Lg.St.nregs(s1), SE.se.nat_succ_le_of_lt(ta, nregs, hta_n), hn1r))
  +hdst2 = SE.se.nat_lt_of_succ_le(dst, Lg.St.nregs(s1), SE.se.nat_le_trans(1n+dst, nregs, Lg.St.nregs(s1), SE.se.nat_succ_le_of_lt(dst, nregs, hdn), hn1r))
  +eta : {Lg.Reg(s1, ta) == Some{A1} : Maybe<&2, U32>} = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, ta), Some{Lg.St.reg(s1, ta)}, Some{A1},
    RP.pr.reg_some(s1, ta, hta1), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Lg.St.reg(s1, ta), A1, SE.se.u32_eq_ok(Lg.St.reg(s1, ta), A1, hrd)))
  +MK2 = Mc.M.make(dst, ops2.hE(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(Cg.Cg.r.ta(ar)))
  +hvT : {El.Eval.vals(Hp.Cx.ds(x), T, False{}) == True{} : Bool} = hvt1
  SE.se.g.move(x, meta, m, m1, rm, hic, hag1, SS.Exec(x, bd, F, Cr.Cir.Stmt.seq{MK2, Cr.Cir.Stmt.nop{}}, s1, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), +rm1 => +hic1 =>
    +hH1 = VD.vmd.cgh.fwd(x, meta, nregs, crg, s1, L1, Con{Hp.Rt{ls, 0n, tsu}, Con{Hp.Rt{A1, 0n, t1}, RR}}, sp, fs, [], mp, hic1,
      VM.vm.caller_regs_len(sp), VMK.vmk.hst_reg_sp(sp, s1), hsw)
    +ets = ops2.hst_tm(x, crg, s1, L1, ls, tsu, Con{Hp.Rt{A1, 0n, t1}, RR}, fs, hH1)
    +hfs = Ret.rt.tp.fv0_lab(x, m1, ls, U32.to_nat(Lg.St.next(s1)), Mc.Img.name.succ(), ets)
    +d2 = El.Term.is_data(t1)
    +eda2 = SE.se.cq.data_of_held(x, meta, s1, A1, 0n, t1, heldA)
    +fv2 = U32.max(Hp.Fv(m1, ls), Hp.Fv(m1, A1))
    +efv2 : {U32.shrn(Hp.Fd(0n, m1, A1), 13n) == fv2 : U32} = Equal.sym(U32, fv2, Hp.Fv(m1, A1),
      Equal.trans(U32, fv2, U32.max(0, Hp.Fv(m1, A1)), Hp.Fv(m1, A1),
        Equal.cong(U32, U32, z => U32.max(z, Hp.Fv(m1, A1)), Hp.Fv(m1, ls), 0, hfs), IP.st.u32.max0_l(Hp.Fv(m1, A1))))
    +fl2 = U32.or(256, Bool.pick(U32, d2, 512, 0))
    +hdr2 = Mc.Img.header(Mc.T.tup(), 1, fl2, fv2)
    +he2 : {Cr.Cir.eval.in(True{}, ops2.hE(ta), s1) == Some{hdr2} : Maybe<&2, U32>} =
      Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, ops2.hE(ta), s1), Some{ops2.rawE(Hp.Fd(0n, m1, A1))}, Some{hdr2},
        ops2.ev_hE(s1, ta, A1, eta, hiA),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, ops2.rawE(Hp.Fd(0n, m1, A1)), hdr2, ops2.rawE_eq(Hp.Fd(0n, m1, A1), d2, fv2, eda2, efv2)))
    +hfv_lt2 = Ret.rt.sp.fv_lt_524288(fv2, Ret.rt.sp.u32_max_le(Hp.Fv(m1, ls), Hp.Fv(m1, A1), 524287,
      Ret.rt.sp.fv_le_max(Hp.Fd(0n, m1, ls)), Ret.rt.sp.fv_le_max(Hp.Fd(0n, m1, A1))))
    +etg2 = Hs.hd.tag_of(Mc.T.tup(), 1, fl2, fv2, Ret.rt.tupa.fits(Bk.Quan.Q1{}, d2, fv2, hfv_lt2))
    +htr2 : {U32.is_eq(U32.and(hdr2, 63), Mc.T.ref()) == False{} : Bool} =
      (%Equal.sym(U32, Hs.Hd.tag(hdr2), Mc.T.tup(), etg2) : {U32.is_eq(_, Mc.T.ref()) == False{} : Bool}; {==})
    +htf2 : {U32.is_eq(U32.and(hdr2, 63), Mc.K.free()) == False{} : Bool} =
      (%Equal.sym(U32, Hs.Hd.tag(hdr2), Mc.T.tup(), etg2) : {U32.is_eq(_, Mc.K.free()) == False{} : Bool}; {==})
    +hmn2 = ops2.tp.mk_node(x, SP.HSt(crg, s1), L1, fs, 0n, RR, ls, A1, tsu, t1, Bk.Quan.Q1{}, d2, hH1, {==}, hvT)
    +hnode2 = ops2.mk_hst(x, crg, s1, Mc.T.tup(), 1, ls, A1, ps2, T, d2, hmn2)
    td2 = hmk2(x, meta, nregs, s1, L1, RR, ps2, sp, fs, dst, ops2.hE(ta), Mc.M.c(ls), Mc.M.g(ta), hdr2, ls, A1, T,
      mp, rm1, hic1, hdst2, hn1r, hsw, he2, {==}, eta, htr2, htf2, hnode2)
    ex2 = SE.se.exec.of_tot(x, bd, F, MK2, s1, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L1)),
      s2 => SE.MakePost(x, meta, nregs, s1, L1, RR, sp, fs, dst, hdr2, ls, A1, T, R.Alloc.cell(s1), s2),
      SE.se.mk.bdle(x, L1, bd, ops2.room2c(x, A1, L, bd, hrA)), td2)
    SE.se.exec.seq(x, bd, F, MK2, Cr.Cir.Stmt.nop{}, s1, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
      SE.se.exec.wk(x, bd, F, MK2, s1,
        s2 => SE.MakePost(x, meta, nregs, s1, L1, RR, sp, fs, dst, hdr2, ls, A1, T, R.Alloc.cell(s1), s2),
        s2 => SS.Exec(x, bd, F, Cr.Cir.Stmt.nop{}, s2, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
        +s2 => mq => SE.se.exec.nop(x, bd, F, s2, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
          ops2.sc.tup_post(x, meta, extra, nregs, self_k, ar, nr, rn, dst, vn, target, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd, A1, s1, s2, hdr2, ls, A1, hrB, hne, hta_ne, hz, hvT, hs,
            hsf1, hag1, hk1, hst1, hw1,
            SE.se.kept.tail(st, s1, Hp.Rt{ls, 0n, tsu}, RR,
              SE.se.gap.make_kept(x, meta, nregs, st, L, rs1, sp, fs, ta, hv1, av1, bv1, t1, s1, mk1)),
            hrts, mq)),
        ex2)))

# the other branch of make_succ: Tup{Q1, vn, Lab unit} into ta, then Tup{Q1, Lab succ, ta} into dst
def ops2.sc.tupb(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +rn: Nat, +dst: Nat, +vn: Bk.Term, +target: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State,
  +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{Lg.St.reg(st, rn), 0n, vn}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), target, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}}, bd),
  +hlu: {Hp.V.img(x, Lg.St.cells(st), Mc.I.lab(Mc.N.unit())) && SS.V.held.at(x, meta, st, Mc.I.lab(Mc.N.unit()), 0n, Bk.Term.Lab{Pg.Program.name.unit()}) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Mc.I.lab(Mc.N.unit())), x, st, L) == True{} : Bool},
  +hls: {Hp.V.img(x, Lg.St.cells(st), Mc.I.lab(Mc.N.succ())) && SS.V.held.at(x, meta, st, Mc.I.lab(Mc.N.succ()), 0n, Bk.Term.Lab{Mc.Img.name.succ()}) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Mc.I.lab(Mc.N.succ())), x, st, L) == True{} : Bool},
  hroom: SE.BdRoom(x, 2n, L, bd),
  hmk: SE.MakeSS(extra), hmk2: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), vn, False{}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hta_lt: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +hta_n: {Nat.is_lt(Cg.Cg.r.ta(ar), nregs) == True{} : Bool},
  +hdn: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +ern: {Lg.Reg(st, rn) == Some{Lg.St.reg(st, rn)} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, Lg.St.reg(st, rn)) == True{} : Bool},
  +heldn: {SS.V.held.at(x, meta, st, Lg.St.reg(st, rn), 0n, vn) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.make(Cg.Cg.r.ta(ar), ops2.hE(rn), Mc.M.g(rn), Mc.M.c(Mc.I.lab(Mc.N.unit()))), Mc.M.make(dst, ops2.hE(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(Cg.Cg.r.ta(ar)))]), st, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +cn = Lg.St.reg(st, rn)
  +m = Lg.St.cells(st)
  +F = R.Funcs(extra)
  +crg = VM.CallerRegs(sp)
  +ta = Cg.Cg.r.ta(ar)
  +lu = Mc.I.lab(Mc.N.unit())
  +ls = Mc.I.lab(Mc.N.succ())
  +tu = {Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}
  +tsu = {Bk.Term.Lab{Mc.Img.name.succ()} : Bk.Term}
  +t1 = {Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term}
  +rs1 = {Con{Hp.Rt{ls, 0n, tsu}, RR} : List<&2, Hp.Rt>}
  +ps1 = {[Hp.Rt{cn, 0n, vn}, Hp.Rt{lu, 0n, tu}] : List<&2, Hp.Rt>}
  +ha = SE.se.cgh_static_root(x, meta, nregs, st, L, Con{Hp.Rt{cn, 0n, vn}, RR}, sp, fs, [], ls, 0n, tsu, hh, hls)
  +hb = SE.se.cgh_static_root(x, meta, nregs, st, L, Con{Hp.Rt{ls, 0n, tsu}, Con{Hp.Rt{cn, 0n, vn}, RR}}, sp, fs, [], lu, 0n, tu, ha, hlu)
  +hc = SE.se.cgh_rts_swap(x, meta, nregs, st, L, [Hp.Rt{lu, 0n, tu}], Hp.Rt{ls, 0n, tsu}, Hp.Rt{cn, 0n, vn}, RR, sp, fs, [], hb)
  +hcg0 = SE.se.cgh_rts_swap(x, meta, nregs, st, L, [], Hp.Rt{lu, 0n, tu}, Hp.Rt{cn, 0n, vn}, rs1, sp, fs, [], hc)
  +hH = VD.vmd.cgh.fwd(x, meta, nregs, crg, st, L, Con{Hp.Rt{cn, 0n, vn}, Con{Hp.Rt{lu, 0n, tu}, rs1}}, sp, fs, [], mp, hic,
    VM.vm.caller_regs_len(sp), VMK.vmk.hst_reg_sp(sp, st), hcg0)
  +hHu = VD.vmd.cgh.fwd(x, meta, nregs, crg, st, L, Con{Hp.Rt{lu, 0n, tu}, Con{Hp.Rt{cn, 0n, vn}, rs1}}, sp, fs, [], mp, hic,
    VM.vm.caller_regs_len(sp), VMK.vmk.hst_reg_sp(sp, st), hc)
  +etu = ops2.hst_tm(x, crg, st, L, lu, tu, Con{Hp.Rt{cn, 0n, vn}, rs1}, fs, hHu)
  +hfu = Ret.rt.tp.fv0_lab(x, m, lu, U32.to_nat(Lg.St.next(st)), Pg.Program.name.unit(), etu)
  +d1 = El.Term.is_data(vn)
  +eda1 = SE.se.cq.data_of_held(x, meta, st, cn, 0n, vn, heldn)
  +fv1 = U32.max(Hp.Fv(m, cn), Hp.Fv(m, lu))
  +efv1 : {U32.shrn(Hp.Fd(0n, m, cn), 13n) == fv1 : U32} = Equal.sym(U32, fv1, Hp.Fv(m, cn),
    Equal.trans(U32, fv1, U32.max(Hp.Fv(m, cn), 0), Hp.Fv(m, cn),
      Equal.cong(U32, U32, z => U32.max(Hp.Fv(m, cn), z), Hp.Fv(m, lu), 0, hfu), Ret.rt.u32.max_zero_r(Hp.Fv(m, cn))))
  +fl1 = U32.or(256, Bool.pick(U32, d1, 512, 0))
  +hdr1 = Mc.Img.header(Mc.T.tup(), 1, fl1, fv1)
  +he1 : {Cr.Cir.eval.in(True{}, ops2.hE(rn), st) == Some{hdr1} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, ops2.hE(rn), st), Some{ops2.rawE(Hp.Fd(0n, m, cn))}, Some{hdr1},
      ops2.ev_hE(st, rn, cn, ern, hi),
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, ops2.rawE(Hp.Fd(0n, m, cn)), hdr1, ops2.rawE_eq(Hp.Fd(0n, m, cn), d1, fv1, eda1, efv1)))
  +hfv_lt1 = Ret.rt.sp.fv_lt_524288(fv1, Ret.rt.sp.u32_max_le(Hp.Fv(m, cn), Hp.Fv(m, lu), 524287,
    Ret.rt.sp.fv_le_max(Hp.Fd(0n, m, cn)), Ret.rt.sp.fv_le_max(Hp.Fd(0n, m, lu))))
  +etg1 = Hs.hd.tag_of(Mc.T.tup(), 1, fl1, fv1, Ret.rt.tupa.fits(Bk.Quan.Q1{}, d1, fv1, hfv_lt1))
  +htr1 : {U32.is_eq(U32.and(hdr1, 63), Mc.T.ref()) == False{} : Bool} =
    (%Equal.sym(U32, Hs.Hd.tag(hdr1), Mc.T.tup(), etg1) : {U32.is_eq(_, Mc.T.ref()) == False{} : Bool}; {==})
  +htf1 : {U32.is_eq(U32.and(hdr1, 63), Mc.K.free()) == False{} : Bool} =
    (%Equal.sym(U32, Hs.Hd.tag(hdr1), Mc.T.tup(), etg1) : {U32.is_eq(_, Mc.K.free()) == False{} : Bool}; {==})
  +hvt1 : {El.Eval.vals(Hp.Cx.ds(x), t1, False{}) == True{} : Bool} = K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), vn, False{}), True{}, hv, {==})
  +hmn1 = ops2.tp.mk_node(x, SP.HSt(crg, st), L, fs, 0n, rs1, cn, lu, vn, tu, Bk.Quan.Q1{}, d1, hH, ops2.and_true_sym(d1), hvt1)
  +hnode1 = ops2.mk_hst(x, crg, st, Mc.T.tup(), 1, cn, lu, ps1, t1, d1, hmn1)
  +hta_ne = ops2.ne4(ar)
  +MK1 = Mc.M.make(ta, ops2.hE(rn), Mc.M.g(rn), Mc.M.c(lu))
  +MK2 = Mc.M.make(dst, ops2.hE(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(Cg.Cg.r.ta(ar)))
  +S2 = {Cr.Cir.Stmt.seq{MK2, Cr.Cir.Stmt.nop{}} : Cr.Cir.Stmt}
  SE.se.mk.room2_k(x, 2n, L, bd, hroom, SS.Exec(x, bd, F, Cr.Cir.Stmt.seq{MK1, S2}, st, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), hr0 => hrX =>
  SE.se.mk.room2_k(x, 2n, L, bd, hrX, SS.Exec(x, bd, F, Cr.Cir.Stmt.seq{MK1, S2}, st, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), hrA => hrB =>
    td1 = hmk(x, meta, nregs, st, L, rs1, ps1, sp, fs, ta, ops2.hE(rn), Mc.M.g(rn), Mc.M.c(lu), hdr1, cn, lu, t1,
      mp, rm, hic, hta_lt, hnregs, hcg0, he1, ern, {==}, htr1, htf1, hnode1)
    ex1 = SE.se.exec.of_tot(x, bd, F, MK1, st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
      s1 => SE.MakePost(x, meta, nregs, st, L, rs1, sp, fs, ta, hdr1, cn, lu, t1, R.Alloc.cell(st), s1),
      SE.se.mk.bdle(x, L, bd, ops2.room21(x, L, bd, hr0)), td1)
    SE.se.exec.seq(x, bd, F, MK1, S2, st, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
      SE.se.exec.wk(x, bd, F, MK1, st,
        s1 => SE.MakePost(x, meta, nregs, st, L, rs1, sp, fs, ta, hdr1, cn, lu, t1, R.Alloc.cell(st), s1),
        s1 => SS.Exec(x, bd, F, S2, s1, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
        +s1 => mk1 => ops2.sc.tup_mid(x, meta, extra, nregs, self_k, ar, nr, rn, dst, vn, target, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd, s1, hdr1, cn, lu, hrA, hrB, hmk2, mp, rm, hic, hne, hta_ne, hz, hta_n, hdn,
          hvt1, hs,
          SE.se.rts.tail(Hp.Rt{cn, 0n, vn}, RR, x, meta, st,
            SE.se.cgh.rts(x, meta, nregs, st, L, Con{Hp.Rt{cn, 0n, vn}, RR}, sp, fs, [], hh)), mk1),
        ex1))))

# Fills
# -----

def SE.se.op.make_tup(x, meta, extra, nregs, self_k, ar, nr, q, ra, rb, dst, va, vb, target, loop_in, st, L, os,
  p_args, rs_caller, sp, fs, bd, hr, hd1, h0, hv, hh, hs, hmem, hmk, hroom, mp, rm, hic):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +ca = Lg.St.reg(st, ra)
  +cb = Lg.St.reg(st, rb)
  +m = Lg.St.cells(st)
  +NS = Lg.St.nregs(st)
  +hh2 = SE.se.cgh_rts_swap(x, meta, nregs, st, L, [], Hp.Rt{cb, 0n, vb}, Hp.Rt{ca, 0n, va}, RR, sp, fs, [], hh)
  +hnregs = SE.se.op.cgh_nregs(x, meta, nregs, st, L, Con{Hp.Rt{cb, 0n, vb}, Con{Hp.Rt{ca, 0n, va}, RR}}, sp, fs, hh)
  +p1 = Nat.is_lt(dst, nr)
  +p2 = Nat.is_le(nr, ra)
  +p3 = Nat.is_lt(ra, rb)
  +p4 = Nat.is_lt(rb, nregs)
  +h4 = K.bool.and_r(p1 && p2 && p3, p4, hr)
  +h123 = K.bool.and_l(p1 && p2 && p3, p4, hr)
  +h3 = K.bool.and_r(p1 && p2, p3, h123)
  +h12 = K.bool.and_l(p1 && p2, p3, h123)
  +h2 = K.bool.and_r(p1, p2, h12)
  +h1 = K.bool.and_l(p1, p2, h12)
  +hrb = SE.se.nat_lt_of_succ_le(rb, NS, SE.se.nat_le_trans(1n+rb, nregs, NS, SE.se.nat_succ_le_of_lt(rb, nregs, h4), hnregs))
  +hra = SE.se.nat_lt_of_succ_le(ra, NS, SE.se.nat_le_trans(1n+ra, rb, NS, SE.se.nat_succ_le_of_lt(ra, rb, h3), SE.se.nat_le_of_lt(rb, NS, hrb)))
  +hdst = SE.se.nat_lt_of_succ_le(dst, NS, SE.se.nat_le_trans(1n+dst, nr, NS, SE.se.nat_succ_le_of_lt(dst, nr, h1),
    SE.se.nat_le_trans(nr, ra, NS, h2, SE.se.nat_le_of_lt(ra, NS, hra))))
  +hne : {Nat.is_eq(dst, ar) == False{} : Bool} =
    K.bool.case(Nat.is_eq(dst, ar), {Nat.is_eq(dst, ar) == False{} : Bool},
      +eq => K.bool.ff({Nat.is_eq(dst, ar) == False{} : Bool},
        SE.se.nat_lt_irrefl_of(ar, 7n+ar, SE.se.nat_lt_add7(ar),
          (%K.nat.is_eq_ok(dst, ar, eq) : {Nat.is_le(7n+ar, _) == True{} : Bool}; hd1))),
      +hf => hf)
  +ea = RP.pr.reg_some(st, ra, hra)
  +eb = RP.pr.reg_some(st, rb, hrb)
  +ka = ops2.kid(x, meta, nregs, st, L, ca, va, Con{Hp.Rt{cb, 0n, vb}, RR}, sp, fs, hh2)
  +kb = ops2.kid(x, meta, nregs, st, L, cb, vb, Con{Hp.Rt{ca, 0n, va}, RR}, sp, fs, hh)
  +ka1 = SS.V.held.at(x, meta, st, ca, 0n, va)
  +ka2 = Lg.St.is_cell(st, ca)
  +ka3 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, ca), x, st, L)
  +kb1 = SS.V.held.at(x, meta, st, cb, 0n, vb)
  +kb2 = Lg.St.is_cell(st, cb)
  +kb3 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, cb), x, st, L)
  +ka12 = K.bool.and_l(ka1 && ka2, ka3, ka)
  +kb12 = K.bool.and_l(kb1 && kb2, kb3, kb)
  +hia = K.bool.and_r(ka1, ka2, ka12)
  +hib = K.bool.and_r(kb1, kb2, kb12)
  +eda = SE.se.cq.data_of_held(x, meta, st, ca, 0n, va, K.bool.and_l(ka1, ka2, ka12))
  +edb = SE.se.cq.data_of_held(x, meta, st, cb, 0n, vb, K.bool.and_l(kb1, kb2, kb12))
  +ha0 = Hp.Fd(0n, m, ca)
  +hb0 = Hp.Fd(0n, m, cb)
  +da = El.Term.is_data(va)
  +db = El.Term.is_data(vb)
  +d = Bool.and(Bool.or(Bool.not(El.Quan.live(q)), da), db)
  +qv = Mc.Img.quan(q)
  +fl = U32.or(256, Bool.pick(U32, d, 512, 0))
  +fv = U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb))
  +hdr = Mc.Img.header(Mc.T.tup(), qv, fl, fv)
  +he0 = ops2.ev_hdr(st, Mc.T.tup(), qv, ra, rb, ca, cb, ea, eb, hia, hib)
  +eh = ops2.hraw_eq(Mc.T.tup(), q, ha0, hb0, da, db, eda, edb)
  +he : {Cr.Cir.eval.in(True{}, ops2.hexpr(Mc.T.tup(), qv, ra, rb), st) == Some{hdr} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, ops2.hexpr(Mc.T.tup(), qv, ra, rb), st),
      Some{ops2.hraw(Mc.T.tup(), qv, ha0, hb0)}, Some{hdr}, he0,
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, ops2.hraw(Mc.T.tup(), qv, ha0, hb0), hdr, eh))
  +hfv_lt = Ret.rt.sp.fv_lt_524288(fv, Ret.rt.sp.u32_max_le(Hp.Fv(m, ca), Hp.Fv(m, cb), 524287, Ret.rt.sp.fv_le_max(ha0), Ret.rt.sp.fv_le_max(hb0)))
  +hfits = Ret.rt.tupa.fits(q, d, fv, hfv_lt)
  +etg = Hs.hd.tag_of(Mc.T.tup(), qv, fl, fv, hfits)
  +htr : {U32.is_eq(U32.and(hdr, 63), Mc.T.ref()) == False{} : Bool} =
    (%Equal.sym(U32, Hs.Hd.tag(hdr), Mc.T.tup(), etg) : {U32.is_eq(_, Mc.T.ref()) == False{} : Bool}; {==})
  +htf : {U32.is_eq(U32.and(hdr, 63), Mc.K.free()) == False{} : Bool} =
    (%Equal.sym(U32, Hs.Hd.tag(hdr), Mc.T.tup(), etg) : {U32.is_eq(_, Mc.K.free()) == False{} : Bool}; {==})
  +hva = K.bool.and_l(El.Eval.vals(Hp.Cx.ds(x), va, False{}), El.Eval.vals(Hp.Cx.ds(x), vb, False{}), hv)
  +hvb = K.bool.and_r(El.Eval.vals(Hp.Cx.ds(x), va, False{}), El.Eval.vals(Hp.Cx.ds(x), vb, False{}), hv)
  +hvt : {El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Tup{q, va, vb}, False{}) == True{} : Bool} =
    K.bool.and_i(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(Hp.Cx.ds(x), va, False{})), El.Eval.vals(Hp.Cx.ds(x), vb, False{}),
      K.bool.or_r(Bool.not(El.Quan.live(q)), El.Eval.vals(Hp.Cx.ds(x), va, False{}), hva), hvb)
  +crg = VM.CallerRegs(sp)
  +rs4 = {Con{Hp.Rt{ca, 0n, va}, Con{Hp.Rt{cb, 0n, vb}, RR}} : List<&2, Hp.Rt>}
  +hH = VD.vmd.cgh.fwd(x, meta, nregs, crg, st, L, rs4, sp, fs, [], mp, hic, VM.vm.caller_regs_len(sp), VMK.vmk.hst_reg_sp(sp, st), hh2)
  +hmn = ops2.tp.mk_node(x, SP.HSt(crg, st), L, fs, 0n, RR, ca, cb, va, vb, q, d, hH, {==}, hvt)
  +hnode = ops2.mk_hst(x, crg, st, Mc.T.tup(), qv, ca, cb, [Hp.Rt{ca, 0n, va}, Hp.Rt{cb, 0n, vb}], Bk.Term.Tup{q, va, vb}, d, hmn)
  SE.se.mk.exec(x, meta, extra, nregs, self_k, ar, nr, dst, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd,
    [Hp.Rt{ca, 0n, va}, Hp.Rt{cb, 0n, vb}], ops2.hexpr(Mc.T.tup(), qv, ra, rb), Mc.M.g(ra), Mc.M.g(rb),
    hdr, ca, cb, Bk.Term.Tup{q, va, vb}, target, hmk, hroom, hne, h0, hvt, hs, hh2, he, ea, eb, htr, htf,
    mp, rm, hic, hdst, hnode)

# Con nodes in the VM view (rt.cn.mk_node, with more roots)
def ops2.cn.mk_node(+x: Hp.Cx, +s: Cr.Cir.State, +Ls: List<&2, U32>, +fs: List<&2, A.AF>, +r: Nat, +rest: List<&2, Hp.Rt>,
  +ca: U32, +foc: U32, +a: Bk.Term, +v: Bk.Term, +d: Bool,
  +hs: {Hp.H(x, s, Ls, Con{Hp.Rt{ca, 0n, a}, Con{Hp.Rt{foc, 0n, v}, rest}}, fs, []) == True{} : Bool},
  +hd_eq: {d == El.Term.is_data(Hp.V.con(a, v)) : Bool},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), Hp.V.con(a, v), False{}) == True{} : Bool}) ->
  {U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{Mc.Img.header(Mc.T.con(), 1, U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(s), ca), Hp.Fv(Lg.St.cells(s), foc))), 1, ca, foc}), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s), R.Alloc.cell(s), Cr.Cir.Cell{Mc.Img.header(Mc.T.con(), 1, U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(s), ca), Hp.Fv(Lg.St.cells(s), foc))), 1, ca, foc}), R.Alloc.cell(s)) &&
    R.Node.ok(x, R.Make.st(s, r, Cr.Cir.Cell{Mc.Img.header(Mc.T.con(), 1, U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(s), ca), Hp.Fv(Lg.St.cells(s), foc))), 1, ca, foc}),
      R.Alloc.cell(s), [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], Hp.V.con(a, v)) == True{} : Bool}:
  -G = Ret.rt.cn.mk_goal(x, s, r, ca, foc, a, v, d)
  +m = Lg.St.cells(s)
  +qv : U32 = 1
  +fl = U32.or(256, Bool.pick(U32, d, 512, 0))
  +fv = U32.max(Hp.Fv(m, ca), Hp.Fv(m, foc))
  +hdr = Mc.Img.header(Mc.T.con(), qv, fl, fv)
  +cell : Cr.Cir.Cell = Cr.Cir.Cell{hdr, 1, ca, foc}
  +n = R.Alloc.cell(s)
  +st2 = R.Make.st(s, r, cell)
  +m2 = Lg.St.cells(st2)
  +t = {Hp.V.con(a, v) : Bk.Term}
  +hroom = Ret.rt.h.room(x, s, Ls, Con{Hp.Rt{ca, 0n, a}, Con{Hp.Rt{foc, 0n, v}, rest}}, fs, [], hs)
  +hfix = K.bool.and_r(Hp.Part(x, s, Ls), Hp.Fix(x, s), hroom)
  +hs_sw = Hp.h.rts_swap(x, s, Ls, [], Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}, rest, fs, [], hs)
  +hfv_lt = Ret.rt.sp.fv_lt_524288(fv, Ret.rt.sp.u32_max_le(Hp.Fv(m, ca), Hp.Fv(m, foc), 524287, Ret.rt.sp.fv_le_max(Hp.Fd(0n, m, ca)), Ret.rt.sp.fv_le_max(Hp.Fd(0n, m, foc))))
  +hfits = Ret.rt.cn.fits(d, fv, hfv_lt)
  +em2 = RP.pr.put_alloc_cells(s, r, cell)
  +ecell : {Cr.Cir.Cells.get(m2, n) == cell : Cr.Cir.Cell} =
    Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, n), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, cell), n), cell,
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, mm => Cr.Cir.Cells.get(mm, n), m2, Cr.Cir.Cells.set(m, n, cell), em2),
      Ret.rt.sp.u32_get_set_eq(m, n, cell))
  +h0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, n), cell, ecell)
  +etg = Equal.trans(U32, Hp.Tg(m2, n), Hs.Hd.tag(hdr), Mc.T.con(), Equal.cong(U32, U32, Hs.Hd.tag, Hp.Fd(0n, m2, n), hdr, h0), Hs.hd.tag_of(Mc.T.con(), qv, fl, fv, hfits))
  +ebld = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.build()), Hs.Hd.has(fl, Mc.F.build()), False{},
    Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.build()), Hs.Hd.has(hdr, Mc.F.build()), Hs.Hd.has(fl, Mc.F.build()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.build()), Hp.Fd(0n, m2, n), hdr, h0), Hs.hd.has_of(Mc.T.con(), qv, fl, fv, Mc.F.build(), hfits, {==})),
    Ret.rt.tupa.fl_build(d))
  +est = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()), False{},
    Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.static()), Hs.Hd.has(hdr, Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.static()), Hp.Fd(0n, m2, n), hdr, h0), Hs.hd.has_of(Mc.T.con(), qv, fl, fv, Mc.F.static(), hfits, {==})),
    Ret.rt.tupa.fl_static(d))
  +hcnt : {Hp.V.counted(Cr.Cir.Cells.set(m, n, cell), n) == True{} : Bool} =
    %em2 : {Hp.V.counted(_, n) == True{} : Bool}
    %Equal.sym(U32, Hp.Tg(m2, n), Mc.T.con(), etg) : {U32.is_lt(_, 25) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && Bool.not(Hp.Fl(m2, n, Mc.F.build())) == True{} : Bool}
    %Equal.sym(Bool, Hp.Fl(m2, n, Mc.F.static()), False{}, est) : {True{} && Bool.not(_) && Bool.not(Hp.Fl(m2, n, Mc.F.build())) == True{} : Bool}
    %Equal.sym(Bool, Hp.Fl(m2, n, Mc.F.build()), False{}, ebld) : {True{} && Bool.not(_) == True{} : Bool}
    {==}
  +hn0 = Ret.rt.sp.fresh_nz(x, s, Ls, hroom)
  +hnext_pos = RP.pr.next_pos(x, s, hfix)
  Ret.rt.sp.p_elim({Hp.V.held.at(x, s, ca, 0n, a) == True{} : Bool}, {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m, ca), x, s, Ls) == True{} : Bool}, G,
    Ret.rt.sp.h_rts_head_in(x, s, Ls, ca, a, Con{Hp.Rt{foc, 0n, v}, rest}, fs, [], hs), +ha_held => +ha_in =>
  Ret.rt.sp.p_elim({Hp.V.held.at(x, s, foc, 0n, v) == True{} : Bool}, {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m, foc), x, s, Ls) == True{} : Bool}, G,
    Ret.rt.sp.h_rts_head_in(x, s, Ls, foc, v, Con{Hp.Rt{ca, 0n, a}, rest}, fs, [], hs_sw), +hv_held => +hv_in =>
  Ret.rt.sp.p_elim({Hp.V.tm(U32.to_nat(Lg.St.next(s)), x, m, ca, 0n) == Some{a} : Maybe<&2, Bk.Term>}, {Hp.V.rc(U32.to_nat(Lg.St.next(s)), m, ca, 0n) == True{} : Bool}, G,
    Ret.rt.sp.v_held_at_parts(x, s, ca, a, ha_held), +ha_tm0 => +ha_rc0 =>
  Ret.rt.sp.p_elim({Hp.V.tm(U32.to_nat(Lg.St.next(s)), x, m, foc, 0n) == Some{v} : Maybe<&2, Bk.Term>}, {Hp.V.rc(U32.to_nat(Lg.St.next(s)), m, foc, 0n) == True{} : Bool}, G,
    Ret.rt.sp.v_held_at_parts(x, s, foc, v, hv_held), +hv_tm0 => +hv_rc0 =>
  Ret.rt.sp.elim(Nat, f => Pair({U32.to_nat(Lg.St.next(st2)) == 1n+f : Nat}, N.Le(List.length(&2, U32, Ret.rt.sp.S_of(x, Ls)), f)), G,
    Ret.rt.sp.make_next_succ(x, s, Ls, r, cell, hroom), +f => pf =>
  Ret.rt.sp.p_elim({U32.to_nat(Lg.St.next(st2)) == 1n+f : Nat}, N.Le(List.length(&2, U32, Ret.rt.sp.S_of(x, Ls)), f), G, pf, +ef => +hle =>
  +hin_a = RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m, ca), x, s, Ls, ca, ha_in, RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(s)), m, ca, hnext_pos))
  +hin_v = RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m, foc), x, s, Ls, foc, hv_in, RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(s)), m, foc, hnext_pos))
  +hne_a = RP.pr.in_ne_fresh(x, s, Ls, ca, hroom, hin_a)
  +hne_v = RP.pr.in_ne_fresh(x, s, Ls, foc, hroom, hin_v)
  +efva : {Hp.Fv(m2, ca) == Hp.Fv(m, ca) : U32} =
    Equal.cong(Cr.Cir.Cell, U32, z => Hs.Hd.fv(Cr.Cir.Cell.get(0n, z)), Cr.Cir.Cells.get(m2, ca), Cr.Cir.Cells.get(m, ca), RP.pr.fresh_get_ne(s, r, cell, ca, hne_a))
  +efvv : {Hp.Fv(m2, foc) == Hp.Fv(m, foc) : U32} =
    Equal.cong(Cr.Cir.Cell, U32, z => Hs.Hd.fv(Cr.Cir.Cell.get(0n, z)), Cr.Cir.Cells.get(m2, foc), Cr.Cir.Cells.get(m, foc), RP.pr.fresh_get_ne(s, r, cell, foc, hne_v))
  +hfv_eq : {fv == U32.max(Hp.Fv(m2, ca), Hp.Fv(m2, foc)) : U32} =
    %Equal.sym(U32, Hp.Fv(m2, ca), Hp.Fv(m, ca), efva) : {fv == U32.max(_, Hp.Fv(m2, foc)) : U32}
    %Equal.sym(U32, Hp.Fv(m2, foc), Hp.Fv(m, foc), efvv) : {fv == U32.max(Hp.Fv(m, ca), _) : U32}
    {==}
  Ret.rt.sp.p_elim({Hp.V.tm(f, x, m2, ca, 0n) == Some{a} : Maybe<&2, Bk.Term>}, {Hp.V.rc(f, m2, ca, 0n) == True{} : Bool}, G,
    Ret.rt.sp.make_kid_ready(x, s, Ls, r, cell, f, ca, a, hroom, hle, ha_tm0, ha_rc0, ha_in), +ha_tm => +ha_rc =>
  Ret.rt.sp.p_elim({Hp.V.tm(f, x, m2, foc, 0n) == Some{v} : Maybe<&2, Bk.Term>}, {Hp.V.rc(f, m2, foc, 0n) == True{} : Bool}, G,
    Ret.rt.sp.make_kid_ready(x, s, Ls, r, cell, f, foc, v, hroom, hle, hv_tm0, hv_rc0, hv_in), +hv_tm => +hv_rc =>
  +ef1 = Equal.sym(Nat, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), f,
    Equal.trans(Nat, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), Nat.sub(1n+f, 1n), f, Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), U32.to_nat(Lg.St.next(st2)), 1n+f, ef), Ret.rt.nat.sub_zero_r(f)))
  +hno = Ret.rt.cn.node(x, st2, n, ca, foc, a, v, d, fv, hn0, ecell, hfv_lt, hfv_eq, hd_eq, hvt,
    (%ef1 : {Hp.V.tm(_, x, m2, ca, 0n) == Some{a} : Maybe<&2, Bk.Term>}; ha_tm),
    (%ef1 : {Hp.V.tm(_, x, m2, foc, 0n) == Some{v} : Maybe<&2, Bk.Term>}; hv_tm),
    (%ef1 : {Hp.V.rc(_, m2, ca, 0n) == True{} : Bool}; ha_rc),
    (%ef1 : {Hp.V.rc(_, m2, foc, 0n) == True{} : Bool}; hv_rc))
  K.bool.and_i(U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, n, cell), n),
    R.Node.ok(x, st2, n, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], t),
    K.bool.and_i(U32.is_eq(1, 1), Hp.V.counted(Cr.Cir.Cells.set(m, n, cell), n), {==}, hcnt), hno)))))))))

def SE.se.op.make_con(x, meta, extra, nregs, self_k, ar, nr, rh, rt, dst, vh, vt, target, loop_in, st, L, os,
  p_args, rs_caller, sp, fs, bd, hr, hd1, h0, hv, hh, hs, hmem, hmk, hroom, mp, rm, hic):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +ca = Lg.St.reg(st, rh)
  +cb = Lg.St.reg(st, rt)
  +m = Lg.St.cells(st)
  +NS = Lg.St.nregs(st)
  +hh2 = SE.se.cgh_rts_swap(x, meta, nregs, st, L, [], Hp.Rt{cb, 0n, vt}, Hp.Rt{ca, 0n, vh}, RR, sp, fs, [], hh)
  +hnregs = SE.se.op.cgh_nregs(x, meta, nregs, st, L, Con{Hp.Rt{cb, 0n, vt}, Con{Hp.Rt{ca, 0n, vh}, RR}}, sp, fs, hh)
  +p1 = Nat.is_lt(dst, nr)
  +p2 = Nat.is_le(nr, rh)
  +p3 = Nat.is_lt(rh, rt)
  +p4 = Nat.is_lt(rt, nregs)
  +h4 = K.bool.and_r(p1 && p2 && p3, p4, hr)
  +h123 = K.bool.and_l(p1 && p2 && p3, p4, hr)
  +h3 = K.bool.and_r(p1 && p2, p3, h123)
  +h12 = K.bool.and_l(p1 && p2, p3, h123)
  +h2 = K.bool.and_r(p1, p2, h12)
  +h1 = K.bool.and_l(p1, p2, h12)
  +hrb = SE.se.nat_lt_of_succ_le(rt, NS, SE.se.nat_le_trans(1n+rt, nregs, NS, SE.se.nat_succ_le_of_lt(rt, nregs, h4), hnregs))
  +hra = SE.se.nat_lt_of_succ_le(rh, NS, SE.se.nat_le_trans(1n+rh, rt, NS, SE.se.nat_succ_le_of_lt(rh, rt, h3), SE.se.nat_le_of_lt(rt, NS, hrb)))
  +hdst = SE.se.nat_lt_of_succ_le(dst, NS, SE.se.nat_le_trans(1n+dst, nr, NS, SE.se.nat_succ_le_of_lt(dst, nr, h1),
    SE.se.nat_le_trans(nr, rh, NS, h2, SE.se.nat_le_of_lt(rh, NS, hra))))
  +hne : {Nat.is_eq(dst, ar) == False{} : Bool} =
    K.bool.case(Nat.is_eq(dst, ar), {Nat.is_eq(dst, ar) == False{} : Bool},
      +eq => K.bool.ff({Nat.is_eq(dst, ar) == False{} : Bool},
        SE.se.nat_lt_irrefl_of(ar, 7n+ar, SE.se.nat_lt_add7(ar),
          (%K.nat.is_eq_ok(dst, ar, eq) : {Nat.is_le(7n+ar, _) == True{} : Bool}; hd1))),
      +hf => hf)
  +ea = RP.pr.reg_some(st, rh, hra)
  +eb = RP.pr.reg_some(st, rt, hrb)
  +ka = ops2.kid(x, meta, nregs, st, L, ca, vh, Con{Hp.Rt{cb, 0n, vt}, RR}, sp, fs, hh2)
  +kb = ops2.kid(x, meta, nregs, st, L, cb, vt, Con{Hp.Rt{ca, 0n, vh}, RR}, sp, fs, hh)
  +ka1 = SS.V.held.at(x, meta, st, ca, 0n, vh)
  +ka2 = Lg.St.is_cell(st, ca)
  +ka3 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, ca), x, st, L)
  +kb1 = SS.V.held.at(x, meta, st, cb, 0n, vt)
  +kb2 = Lg.St.is_cell(st, cb)
  +kb3 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, cb), x, st, L)
  +ka12 = K.bool.and_l(ka1 && ka2, ka3, ka)
  +kb12 = K.bool.and_l(kb1 && kb2, kb3, kb)
  +hia = K.bool.and_r(ka1, ka2, ka12)
  +hib = K.bool.and_r(kb1, kb2, kb12)
  +eda = SE.se.cq.data_of_held(x, meta, st, ca, 0n, vh, K.bool.and_l(ka1, ka2, ka12))
  +edb = SE.se.cq.data_of_held(x, meta, st, cb, 0n, vt, K.bool.and_l(kb1, kb2, kb12))
  +ha0 = Hp.Fd(0n, m, ca)
  +hb0 = Hp.Fd(0n, m, cb)
  +da = El.Term.is_data(vh)
  +db = El.Term.is_data(vt)
  +d = Bool.and(da, db)
  +qv : U32 = 1
  +fl = U32.or(256, Bool.pick(U32, d, 512, 0))
  +fv = U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb))
  +hdr = Mc.Img.header(Mc.T.con(), qv, fl, fv)
  +he0 = ops2.ev_hdr(st, Mc.T.con(), qv, rh, rt, ca, cb, ea, eb, hia, hib)
  +eh = ops2.hraw_eq(Mc.T.con(), Bk.Quan.Q1{}, ha0, hb0, da, db, eda, edb)
  +he : {Cr.Cir.eval.in(True{}, ops2.hexpr(Mc.T.con(), qv, rh, rt), st) == Some{hdr} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, ops2.hexpr(Mc.T.con(), qv, rh, rt), st),
      Some{ops2.hraw(Mc.T.con(), qv, ha0, hb0)}, Some{hdr}, he0,
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, ops2.hraw(Mc.T.con(), qv, ha0, hb0), hdr, eh))
  +hfv_lt = Ret.rt.sp.fv_lt_524288(fv, Ret.rt.sp.u32_max_le(Hp.Fv(m, ca), Hp.Fv(m, cb), 524287, Ret.rt.sp.fv_le_max(ha0), Ret.rt.sp.fv_le_max(hb0)))
  +hfits = Ret.rt.cn.fits(d, fv, hfv_lt)
  +etg = Hs.hd.tag_of(Mc.T.con(), qv, fl, fv, hfits)
  +htr : {U32.is_eq(U32.and(hdr, 63), Mc.T.ref()) == False{} : Bool} =
    (%Equal.sym(U32, Hs.Hd.tag(hdr), Mc.T.con(), etg) : {U32.is_eq(_, Mc.T.ref()) == False{} : Bool}; {==})
  +htf : {U32.is_eq(U32.and(hdr, 63), Mc.K.free()) == False{} : Bool} =
    (%Equal.sym(U32, Hs.Hd.tag(hdr), Mc.T.con(), etg) : {U32.is_eq(_, Mc.K.free()) == False{} : Bool}; {==})
  +hva = K.bool.and_l(El.Eval.vals(Hp.Cx.ds(x), vh, False{}), El.Eval.vals(Hp.Cx.ds(x), vt, False{}), hv)
  +hvb = K.bool.and_r(El.Eval.vals(Hp.Cx.ds(x), vh, False{}), El.Eval.vals(Hp.Cx.ds(x), vt, False{}), hv)
  +hvt : {El.Eval.vals(Hp.Cx.ds(x), Hp.V.con(vh, vt), False{}) == True{} : Bool} =
    K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), vh, False{}), El.Eval.vals(Hp.Cx.ds(x), vt, False{}) && True{}, hva,
      K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), vt, False{}), True{}, hvb, {==}))
  +hd_eq : {d == El.Term.is_data(Hp.V.con(vh, vt)) : Bool} =
    Equal.cong(Bool, Bool, z => Bool.and(da, z), db, Bool.and(db, True{}), ops2.and_true_sym(db))
  +crg = VM.CallerRegs(sp)
  +rs4 = {Con{Hp.Rt{ca, 0n, vh}, Con{Hp.Rt{cb, 0n, vt}, RR}} : List<&2, Hp.Rt>}
  +hH = VD.vmd.cgh.fwd(x, meta, nregs, crg, st, L, rs4, sp, fs, [], mp, hic, VM.vm.caller_regs_len(sp), VMK.vmk.hst_reg_sp(sp, st), hh2)
  +hmn = ops2.cn.mk_node(x, SP.HSt(crg, st), L, fs, 0n, RR, ca, cb, vh, vt, d, hH, hd_eq, hvt)
  +hnode = ops2.mk_hst(x, crg, st, Mc.T.con(), qv, ca, cb, [Hp.Rt{ca, 0n, vh}, Hp.Rt{cb, 0n, vt}], Hp.V.con(vh, vt), d, hmn)
  SE.se.mk.exec(x, meta, extra, nregs, self_k, ar, nr, dst, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd,
    [Hp.Rt{ca, 0n, vh}, Hp.Rt{cb, 0n, vt}], ops2.hexpr(Mc.T.con(), qv, rh, rt), Mc.M.g(rh), Mc.M.g(rt),
    hdr, ca, cb, Hp.V.con(vh, vt), target, hmk, hroom, hne, h0, hvt, hs, hh2, he, ea, eb, htr, htf,
    mp, rm, hic, hdst, hnode)

# Con nodes in the VM view (rt.cn.mk_node, with more roots)

def SE.se.op.make_succ(x, meta, extra, nregs, self_k, ar, nr, rn, dst, vn, target, loop_in, st, L, os, p_args,
  rs_caller, sp, fs, bd, hr, hd1, h0, hv, hh, hs, hmem, hlu, hls, hmk, hmk2, hdc, hroom, mp, rm, hic):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +cn = Lg.St.reg(st, rn)
  +m = Lg.St.cells(st)
  +NS = Lg.St.nregs(st)
  +F = R.Funcs(extra)
  +hnregs = SE.se.op.cgh_nregs(x, meta, nregs, st, L, Con{Hp.Rt{cn, 0n, vn}, RR}, sp, fs, hh)
  +p1 = Nat.is_lt(dst, nr)
  +p2 = Nat.is_le(nr, rn)
  +p3 = Nat.is_lt(rn, nregs)
  +h3 = K.bool.and_r(p1 && p2, p3, hr)
  +h12 = K.bool.and_l(p1 && p2, p3, hr)
  +h2 = K.bool.and_r(p1, p2, h12)
  +h1 = K.bool.and_l(p1, p2, h12)
  +hrn = SE.se.nat_lt_of_succ_le(rn, NS, SE.se.nat_le_trans(1n+rn, nregs, NS, SE.se.nat_succ_le_of_lt(rn, nregs, h3), hnregs))
  +hdlt = SE.se.nat_lt_of_succ_le(dst, rn, SE.se.nat_le_trans(1n+dst, nr, rn, SE.se.nat_succ_le_of_lt(dst, nr, h1), h2))
  +hdst = SE.se.nat_lt_of_succ_le(dst, NS, SE.se.nat_le_trans(1n+dst, rn, NS, SE.se.nat_succ_le_of_lt(dst, rn, hdlt), SE.se.nat_le_of_lt(rn, NS, hrn)))
  +hdn = SE.se.nat_ne_of_lt(dst, rn, hdlt)
  +hne : {Nat.is_eq(dst, ar) == False{} : Bool} =
    K.bool.case(Nat.is_eq(dst, ar), {Nat.is_eq(dst, ar) == False{} : Bool},
      +eq => K.bool.ff({Nat.is_eq(dst, ar) == False{} : Bool},
        SE.se.nat_lt_irrefl_of(ar, 7n+ar, SE.se.nat_lt_add7(ar),
          (%K.nat.is_eq_ok(dst, ar, eq) : {Nat.is_le(7n+ar, _) == True{} : Bool}; hd1))),
      +hf => hf)
  +ern = RP.pr.reg_some(st, rn, hrn)
  +hdnn = SE.se.nat_lt_of_succ_le(dst, nregs, SE.se.nat_le_trans(1n+dst, rn, nregs, SE.se.nat_succ_le_of_lt(dst, rn, hdlt), SE.se.nat_le_of_lt(rn, nregs, h3)))
  +h47 = SE.se.nat_lt_of_succ_le(4n+ar, 7n+ar, SE.se.nat_le_add_l(2n, 5n+ar))
  +hta_n = SE.se.nat_lt_of_succ_le(4n+ar, nregs, SE.se.nat_le_trans(5n+ar, dst, nregs,
    SE.se.nat_le_trans(5n+ar, 7n+ar, dst, SE.se.nat_succ_le_of_lt(4n+ar, 7n+ar, h47), hd1), SE.se.nat_le_of_lt(dst, nregs, hdnn)))
  +hta_lt = SE.se.nat_lt_of_succ_le(4n+ar, NS, SE.se.nat_le_trans(5n+ar, nregs, NS, SE.se.nat_succ_le_of_lt(4n+ar, nregs, hta_n), hnregs))
  +kn = ops2.kid(x, meta, nregs, st, L, cn, vn, RR, sp, fs, hh)
  +k1 = SS.V.held.at(x, meta, st, cn, 0n, vn)
  +k2 = Lg.St.is_cell(st, cn)
  +k3 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, cn), x, st, L)
  +hi = K.bool.and_r(k1, k2, K.bool.and_l(k1 && k2, k3, kn))
  +heldn = K.bool.and_l(k1, k2, K.bool.and_l(k1 && k2, k3, kn))
  +b1 = U32.is_eq(Hp.Tg(m, cn), Mc.T.nat())
  +b2 = U32.is_lt(Hp.Fd(2n, m, cn), 4294967295)
  +ef0 = ops2.ev_fk(st, rn, cn, 0n, ern, hi)
  +ef2 = ops2.ev_fk(st, rn, cn, 2n, ern, hi)
  +etg = ops2.ev_op(st, Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(rn)), Mc.M.c(63), Hp.Fd(0n, m, cn), 63, ef0, {==})
  +eeq = ops2.ev_op(st, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(rn)), Mc.M.c(Mc.T.nat()), Hp.Tg(m, cn), Mc.T.nat(), etg, {==})
  +elt = ops2.ev_op(st, Cr.Cir.Op.lt_u{}, Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(4294967295), Hp.Fd(2n, m, cn), 4294967295, ef2, {==})
  +eand = ops2.ev_op(st, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(rn)), Mc.M.c(Mc.T.nat())),
    Mc.M.lt(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(4294967295)), Bool.to_u32(b1), Bool.to_u32(b2), eeq, elt)
  +econd : {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(rn)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(4294967295))), st) == Some{Bool.to_u32(Bool.and(b1, b2))} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(rn)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(4294967295))), st), Some{U32.and(Bool.to_u32(b1), Bool.to_u32(b2))},
      Some{Bool.to_u32(Bool.and(b1, b2))}, eand,
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Bool.to_u32(b1), Bool.to_u32(b2)), Bool.to_u32(Bool.and(b1, b2)),
        RO.out.bool_to_u32_and(b1, b2)))
  SE.se.mk.room2_k(x, 2n, L, bd, hroom, SS.Exec(x, bd, F, Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(rn)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(4294967295))), Mc.M.do([
        Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(1)), Mc.M.c(0)),
        Mc.M.dec(rn)]), Mc.M.do([
        Mc.M.make(Cg.Cg.r.ta(ar), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
          Mc.M.and(Mc.M.f(0n, Mc.M.g(rn)), Mc.M.c(Mc.F.data()))),
          Mc.M.shl(Mc.M.fv(Mc.M.g(rn)), Mc.M.c(13))), Mc.M.g(rn), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
        Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
          Mc.M.and(Mc.M.f(0n, Mc.M.g(Cg.Cg.r.ta(ar))), Mc.M.c(Mc.F.data()))),
          Mc.M.shl(Mc.M.fv(Mc.M.g(Cg.Cg.r.ta(ar))), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(Cg.Cg.r.ta(ar)))])), st, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), hrA => hrB =>
  SE.se.mk.room2_k(x, 1n, L, bd, ops2.room21(x, L, bd, hrA), SS.Exec(x, bd, F, Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(rn)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(4294967295))), Mc.M.do([
        Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(1)), Mc.M.c(0)),
        Mc.M.dec(rn)]), Mc.M.do([
        Mc.M.make(Cg.Cg.r.ta(ar), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
          Mc.M.and(Mc.M.f(0n, Mc.M.g(rn)), Mc.M.c(Mc.F.data()))),
          Mc.M.shl(Mc.M.fv(Mc.M.g(rn)), Mc.M.c(13))), Mc.M.g(rn), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
        Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
          Mc.M.and(Mc.M.f(0n, Mc.M.g(Cg.Cg.r.ta(ar))), Mc.M.c(Mc.F.data()))),
          Mc.M.shl(Mc.M.fv(Mc.M.g(Cg.Cg.r.ta(ar))), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(Cg.Cg.r.ta(ar)))])), st, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), hr1 => hr2 =>
  SE.se.exec.if(x, bd, F, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(rn)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(4294967295))), Mc.M.do([
        Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(1)), Mc.M.c(0)),
        Mc.M.dec(rn)]), Mc.M.do([
        Mc.M.make(Cg.Cg.r.ta(ar), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
          Mc.M.and(Mc.M.f(0n, Mc.M.g(rn)), Mc.M.c(Mc.F.data()))),
          Mc.M.shl(Mc.M.fv(Mc.M.g(rn)), Mc.M.c(13))), Mc.M.g(rn), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
        Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
          Mc.M.and(Mc.M.f(0n, Mc.M.g(Cg.Cg.r.ta(ar))), Mc.M.c(Mc.F.data()))),
          Mc.M.shl(Mc.M.fv(Mc.M.g(Cg.Cg.r.ta(ar))), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(Cg.Cg.r.ta(ar)))]), st, Bool.to_u32(Bool.and(b1, b2)), st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), econd,
    ops2.sc.pick4(Bool.and(b1, b2), x, bd, F, Mc.M.do([
        Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(1)), Mc.M.c(0)),
        Mc.M.dec(rn)]), Mc.M.do([
        Mc.M.make(Cg.Cg.r.ta(ar), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
          Mc.M.and(Mc.M.f(0n, Mc.M.g(rn)), Mc.M.c(Mc.F.data()))),
          Mc.M.shl(Mc.M.fv(Mc.M.g(rn)), Mc.M.c(13))), Mc.M.g(rn), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
        Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
          Mc.M.and(Mc.M.f(0n, Mc.M.g(Cg.Cg.r.ta(ar))), Mc.M.c(Mc.F.data()))),
          Mc.M.shl(Mc.M.fv(Mc.M.g(Cg.Cg.r.ta(ar))), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(Cg.Cg.r.ta(ar)))]), st, st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
      SS.Steps0B(Hp.Cx.ds(x), target, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}}, bd),
      SE.MakeSS(extra), SE.MakeSS(extra), SE.DecSS(extra), hs, hmk, hmk2, hdc,
      +hb => hs => hmk => hmk2 => hdc =>
        +etg21 = SE.se.u32_eq_ok(Hp.Tg(m, cn), Mc.T.nat(), K.bool.and_l(b1, b2, hb))
        +hlt = K.bool.and_r(b1, b2, hb)
        ops2.sc.natb(x, meta, extra, nregs, self_k, ar, nr, rn, dst, vn, target, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd,
          hh, hs, hr1, hr2, hmk, hdc, mp, rm, hic, hv, h0, hnregs, h3, hdst, hne, hdn, ern, hi, etg21, hlt),
      +hb => hs => hmk => hmk2 => hdc => ops2.sc.tupb(x, meta, extra, nregs, self_k, ar, nr, rn, dst, vn, target, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd,
        hh, hs, hlu, hls, hrB, hmk, hmk2, mp, rm, hic, hv, h0, hnregs, hta_lt, hta_n, hdnn, hne, ern, hi, heldn)))))
