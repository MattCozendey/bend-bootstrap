# compiler: room for new cells of compiled code under Bound.fin (memroom)
# =======================================================================
#
# The live cells of a heap state are at most its STATIC ones and 3/2 of the
# nodes of the terms that its roots and frames hold (mr.live.hp, Me.live.le
# for many roots). With the room premise FRoom of a compiled function's entry,
# this gives room for CgNeed new cells at each entry and loop iteration
# (mr.entry). Bound.shrink runs a non-tail child with less cap, so that its
# continuation keeps its room. See the memroom entry of INTERFACES.txt.

import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/logic/impl.bend as LgP
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/routines/spec.bend as R
import ../Machine/memory/spec.bend as Me
import ../Machine/memory/impl.bend as MeI
import ./sem_spec.bend as SS

# Definitions (to move into sem_spec as SS.*)
# -------------------------------------------

# the new cells that one entry or loop iteration of a compiled body may need
def mr.CgNeed(+ds: List<&2, Bk.Def>) -> Nat:
  Nat.add(Nat.mul(4n, Me.Defs.big(ds)), 16n)

# the nodes of the roots' terms
def mr.Rts.size(rs: List<&2, Hp.Rt>) -> Nat:
  match rs:
    case Nil{}:
      0n
    case Con{Hp.Rt{_, _, t}, rest}:
      Nat.add(Pg.Term.size(t), mr.Rts.size(rest))

# the nodes of the frames (and 1 for the hole)
def mr.Frs.size(fs: List<&2, A.AF>) -> Nat:
  Pg.Term.size(A.AF.plugs(fs, Bk.Term.Rfl{}))

def mr.FRoom.b(+st: Cr.Cir.State, +ds: List<&2, Bk.Def>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +s: Nat, +cap: Nat) -> Bool:
  Nat.is_le(Nat.add(Nat.mul(2n, Nat.add(R.Stat(st), mr.CgNeed(ds))),
    Nat.mul(3n, Nat.add(Nat.add(mr.Rts.size(rs), mr.Frs.size(fs)), s))), Nat.mul(2n, cap))

# room premise of a compiled function's entry (FuncOk / DispatchSpec)
def mr.FRoom(+x: Hp.Cx, +st: Cr.Cir.State, +rs_caller: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, bd: SS.Bound) -> Type:
  match bd:
    case SS.Bound.any{}:
      Unit
    case SS.Bound.fin{_, +s, +cap}:
      {mr.FRoom.b(st, Hp.Cx.ds(x), rs_caller, fs, s, cap) == True{} : Bool}

# room of an expression (its source term e): 4 cells a node
def mr.ERoom(+L: List<&2, U32>, +e: Bk.Term, bd: SS.Bound) -> Type:
  match bd:
    case SS.Bound.any{}:
      Unit
    case SS.Bound.fin{_, _, +cap}:
      {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.mul(4n, Pg.Term.size(e))), cap) == True{} : Bool}

# less cap by k (a non-tail child, so that its continuation has room k)
def mr.shrink(bd: SS.Bound, +k: Nat) -> SS.Bound:
  match bd:
    case SS.Bound.any{}:
      SS.Bound.any{}
    case SS.Bound.fin{n, s, cap}:
      SS.Bound.fin{n, s, Nat.sub(cap, k)}

# Live cells bound
# ----------------

def mr.dbl_le3(+n: Nat, +s: Nat, h: N.Le(1n+Nat.double(n), Nat.mul(3n, s))) -> N.Le(Nat.double(n), Nat.mul(3n, s)):
  N.weaken(Nat.double(n), Nat.mul(3n, s), h)

def mr.mul3_add(+a: Nat, +b: Nat) -> {Nat.mul(3n, Nat.add(a, b)) == Nat.add(Nat.mul(3n, a), Nat.mul(3n, b)) : Nat}:
  MeI.lv.mul3_add(a, b)

def mr.rts.len(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Rts(rs, x, st) == True{} : Bool}) ->
  N.Le(Nat.double(List.length(&2, U32, Hp.Rts.cells(rs, st))), Nat.mul(3n, mr.Rts.size(rs))):
  match rs:
    case Nil{}:
      Unit{}
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +b1 = Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)
      +b2 = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +b3 = Hp.V.held.at(x, st, c, d, t)
      +hl = K.bool.and_l(b1 && b2 && b3, Hp.Rts(rest, x, st), h)
      +hr = K.bool.and_r(b1 && b2 && b3, Hp.Rts(rest, x, st), h)
      +h3 = K.bool.and_r(b1 && b2, b3, hl)
      +xs = Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c)
      +ys = Hp.Rts.cells(rest, st)
      +ha = mr.dbl_le3(List.length(&2, U32, xs), Pg.Term.size(t), MeI.lv.held_len(x, st, c, d, t, h3))
      +hb = mr.rts.len(rest, x, st, hr)
      +hs = N.add_mono(Nat.double(List.length(&2, U32, xs)), Nat.mul(3n, Pg.Term.size(t)),
        Nat.double(List.length(&2, U32, ys)), Nat.mul(3n, mr.Rts.size(rest)), ha, hb)
      +e1 = Equal.trans(Nat, Nat.double(List.length(&2, U32, List.append(&2, U32, xs, ys))),
        Nat.double(Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys))),
        Nat.add(Nat.double(List.length(&2, U32, xs)), Nat.double(List.length(&2, U32, ys))),
        Equal.cong(Nat, Nat, z => Nat.double(z), List.length(&2, U32, List.append(&2, U32, xs, ys)),
          Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys)), MeI.lv.len_app(U32, xs, ys)),
        N.double_add(List.length(&2, U32, xs), List.length(&2, U32, ys)))
      +h4 = N.le_rw_l(Nat.add(Nat.double(List.length(&2, U32, xs)), Nat.double(List.length(&2, U32, ys))),
        Nat.double(List.length(&2, U32, List.append(&2, U32, xs, ys))),
        Nat.add(Nat.mul(3n, Pg.Term.size(t)), Nat.mul(3n, mr.Rts.size(rest))),
        Equal.sym(Nat, Nat.double(List.length(&2, U32, List.append(&2, U32, xs, ys))),
          Nat.add(Nat.double(List.length(&2, U32, xs)), Nat.double(List.length(&2, U32, ys))), e1), hs)
      N.le_rw_r(Nat.double(List.length(&2, U32, List.append(&2, U32, xs, ys))),
        Nat.add(Nat.mul(3n, Pg.Term.size(t)), Nat.mul(3n, mr.Rts.size(rest))),
        Nat.mul(3n, Nat.add(Pg.Term.size(t), mr.Rts.size(rest))),
        Equal.sym(Nat, Nat.mul(3n, Nat.add(Pg.Term.size(t), mr.Rts.size(rest))),
          Nat.add(Nat.mul(3n, Pg.Term.size(t)), Nat.mul(3n, mr.Rts.size(rest))), mr.mul3_add(Pg.Term.size(t), mr.Rts.size(rest))),
        h4)

def mr.frs.len(+fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +h: {Hp.Frs.go(fs, x, st, c) == True{} : Bool}) ->
  N.Le(Nat.double(List.length(&2, U32, Hp.Frs.cells(fs, st, c))), Nat.mul(3n, mr.Frs.size(fs))):
  N.weaken(Nat.double(List.length(&2, U32, Hp.Frs.cells(fs, st, c))), Nat.mul(3n, mr.Frs.size(fs)),
    MeI.lv.frs.le(fs, x, st, c, Bk.Term.Rfl{}, 0n, h, Unit{}))

def mr.len_app(+xs: List<&2, U32>, +ys: List<&2, U32>) ->
  {Nat.double(List.length(&2, U32, List.append(&2, U32, xs, ys))) == Nat.add(Nat.double(List.length(&2, U32, xs)), Nat.double(List.length(&2, U32, ys))) : Nat}:
  Equal.trans(Nat, Nat.double(List.length(&2, U32, List.append(&2, U32, xs, ys))),
    Nat.double(Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys))),
    Nat.add(Nat.double(List.length(&2, U32, xs)), Nat.double(List.length(&2, U32, ys))),
    Equal.cong(Nat, Nat, z => Nat.double(z), List.length(&2, U32, List.append(&2, U32, xs, ys)),
      Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys)), MeI.lv.len_app(U32, xs, ys)),
    N.double_add(List.length(&2, U32, xs), List.length(&2, U32, ys)))

# 2 |L| <= 2 stat(L) + 3 (nodes of the roots' terms + nodes of the frames)
def mr.live.hp(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +hh: {Hp.H(x, st, L, rs, fs, []) == True{} : Bool}) ->
  N.Le(Nat.double(List.length(&2, U32, L)),
    Nat.add(Nat.double(Hp.V.stat(L, Lg.St.cells(st))), Nat.mul(3n, Nat.add(mr.Rts.size(rs), mr.Frs.size(fs))))):
  +m = Lg.St.cells(st)
  +c1 = Hp.Room(x, st, L)
  +c2 = Hp.Cnt(m, L, rs)
  +c3 = Hp.Clo(x, st, L)
  +c4 = Hp.Rts(rs, x, st)
  +c5 = Hp.Frs(fs, x, st)
  +c6 = Hp.Chs([], x, st)
  +c7 = Hp.Cov(x, st, L, rs, fs, [])
  +h6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hh)
  +hcov = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, hh)
  +h5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +h4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h5)
  +hfrs0 = K.bool.and_r(c1 && c2 && c3 && c4, c5, h5)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +hfrs = K.bool.and_l(Hp.Frs.go(fs, x, st, sp), Hp.V.nodup(Hp.Frs.nodes(fs, m, sp)), hfrs0)
  +h3 = K.bool.and_l(c1 && c2 && c3, c4, h4)
  +hrts = K.bool.and_r(c1 && c2 && c3, c4, h4)
  +h2 = K.bool.and_l(c1 && c2, c3, h3)
  +hrm = K.bool.and_l(c1, c2, h2)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  +hnd = MeI.lv.part_nodup(Hp.V.free(st), x, st, L, hpart)
  +hs = Hp.V.held(st, rs, fs, [])
  +hcg = K.bool.and_l(Hp.Cov.go(L, m, hs), Hp.V.all.in(hs, x, st, L),
    K.bool.and_l(Hp.Cov.go(L, m, hs) && Hp.V.all.in(hs, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov))
  +hpig = MeI.lv.pigeon(L, m, hs, hnd, hcg)
  +rc = Hp.Rts.cells(rs, st)
  +fc = List.append(&2, U32, Hp.Frs.cells(fs, st, sp), [])
  +fc0 = Hp.Frs.cells(fs, st, sp)
  +ef : {fc == fc0 : List<&2, U32>} = MeI.lv.app_nil(U32, fc0)
  +hr = mr.rts.len(rs, x, st, hrts)
  +hf0 = mr.frs.len(fs, x, st, sp, hfrs)
  +hf : N.Le(Nat.double(List.length(&2, U32, fc)), Nat.mul(3n, mr.Frs.size(fs))) =
    %Equal.sym(List<&2, U32>, fc, fc0, ef) : N.Le(Nat.double(List.length(&2, U32, _)), Nat.mul(3n, mr.Frs.size(fs)))
    hf0
  +hsum = N.add_mono(Nat.double(List.length(&2, U32, rc)), Nat.mul(3n, mr.Rts.size(rs)),
    Nat.double(List.length(&2, U32, fc)), Nat.mul(3n, mr.Frs.size(fs)), hr, hf)
  +hheld1 = N.le_rw_l(Nat.add(Nat.double(List.length(&2, U32, rc)), Nat.double(List.length(&2, U32, fc))),
    Nat.double(List.length(&2, U32, hs)), Nat.add(Nat.mul(3n, mr.Rts.size(rs)), Nat.mul(3n, mr.Frs.size(fs))),
    Equal.sym(Nat, Nat.double(List.length(&2, U32, hs)), Nat.add(Nat.double(List.length(&2, U32, rc)), Nat.double(List.length(&2, U32, fc))),
      mr.len_app(rc, fc)), hsum)
  +hheld = N.le_rw_r(Nat.double(List.length(&2, U32, hs)), Nat.add(Nat.mul(3n, mr.Rts.size(rs)), Nat.mul(3n, mr.Frs.size(fs))),
    Nat.mul(3n, Nat.add(mr.Rts.size(rs), mr.Frs.size(fs))),
    Equal.sym(Nat, Nat.mul(3n, Nat.add(mr.Rts.size(rs), mr.Frs.size(fs))), Nat.add(Nat.mul(3n, mr.Rts.size(rs)), Nat.mul(3n, mr.Frs.size(fs))),
      mr.mul3_add(mr.Rts.size(rs), mr.Frs.size(fs))), hheld1)
  +sl = Hp.V.stat(L, m)
  +hd = N.double_mono(List.length(&2, U32, L), Nat.add(sl, List.length(&2, U32, hs)), hpig)
  +hd2 = N.le_rw_r(Nat.double(List.length(&2, U32, L)), Nat.double(Nat.add(sl, List.length(&2, U32, hs))),
    Nat.add(Nat.double(sl), Nat.double(List.length(&2, U32, hs))), N.double_add(sl, List.length(&2, U32, hs)), hd)
  N.le_trans(Nat.double(List.length(&2, U32, L)), Nat.add(Nat.double(sl), Nat.double(List.length(&2, U32, hs))),
    Nat.add(Nat.double(sl), Nat.mul(3n, Nat.add(mr.Rts.size(rs), mr.Frs.size(fs)))), hd2,
    N.add_mono(Nat.double(sl), Nat.double(sl), Nat.double(List.length(&2, U32, hs)), Nat.mul(3n, Nat.add(mr.Rts.size(rs), mr.Frs.size(fs))),
      N.le_refl(Nat.double(sl)), hheld))
