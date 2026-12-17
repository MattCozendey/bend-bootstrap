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

