# compiler: the live cells after a BAILOUT
# ========================================
#
# Under H with the call's arguments as roots and the frames fs, the live
# cells are at most the STATIC own cells and floor(3/2 * size) cells for the
# redex's whole term (the shape of memory's live.le). The BAILOUT arm of
# moves/call_redex.bend bounds its live cells with it.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Cir/impl.bend as Cr
import ../impl.bend as Mc
import ../../need_big.bend as N
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../routines/spec.bend as R
import ./spec.bend as Me
import ../moves/spec.bend as Mv
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC
import ./impl.bend as MeP

# STATIC live cells: at most the STATIC own cells
# -----------------------------------------------

# a nodup list inside a nodup list has at most its STATIC cells
def bl.stat_sub(A0: List<&2, U32>, +Rl: List<&2, U32>, +m: Cr.Cir.Cells,
  +hnA: {Hp.V.nodup(A0) == True{} : Bool},
  +hnR: {Hp.V.nodup(Rl) == True{} : Bool},
  +hs: {HpC.cnt.sub(A0, Rl) == True{} : Bool}) ->
  N.Le(Hp.V.stat(A0, m), Hp.V.stat(Rl, m)):
  match A0:
    case Nil{}:
      N.le_zero(Hp.V.stat(Rl, m))
    case Con{+a, +rest}:
      +hma = K.bool.and_l(K.Mem(Rl, a), HpC.cnt.sub(rest, Rl), hs)
      +hsr = K.bool.and_r(K.Mem(Rl, a), HpC.cnt.sub(rest, Rl), hs)
      +hna = K.bool.not_t(K.Mem(rest, a), K.bool.and_l(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest), hnA))
      +hnr = K.bool.and_r(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest), hnA)
      +R2 = HpC.cnt.rem(Rl, a)
      +ih = bl.stat_sub(rest, R2, m, hnr, HpC.cnt.rem.nodup(Rl, a, hnR), HpC.cnt.sub.rem_r(rest, Rl, a, hna, hnR, hsr))
      +b = Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n)
      +e = HpC.cnt.stat.rem(Rl, m, a, hma)
      N.le_rw_r(Nat.add(b, Hp.V.stat(rest, m)), Nat.add(b, Hp.V.stat(R2, m)), Hp.V.stat(Rl, m),
        Equal.sym(Nat, Hp.V.stat(Rl, m), Nat.add(b, Hp.V.stat(R2, m)), e),
        N.add_mono(b, b, Hp.V.stat(rest, m), Hp.V.stat(R2, m), N.le_refl(b), ih))

# the STATIC cells of a range are Stat.go's
def bl.stat_range(n: Nat, +m: Cr.Cir.Cells, +c: U32) -> {Hp.V.stat(HpC.cnt.range(n, c), m) == R.Stat.go(n, m, c) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
        Hp.V.stat(HpC.cnt.range(p, U32.inc(c)), m), R.Stat.go(p, m, U32.inc(c)), bl.stat_range(p, m, U32.inc(c)))

def bl.stat_le.of(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +er: {Hp.V.free(st) == r : Maybe<&2, List<&2, U32>>},
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  N.Le(Hp.V.stat(L, Lg.St.cells(st)), R.Stat(st)):
  match r:
    case None{}:
      +hroom = HpC.cnt.h.room(x, st, L, rs, fs, chs, h)
      +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      K.bool.ff(N.Le(Hp.V.stat(L, Lg.St.cells(st)), R.Stat(st)),
        (%er : {Hp.Part.of(_, x, st, L) == True{} : Bool}; hpart))
    case Some{+F}:
      +m = Lg.St.cells(st)
      +fi = Hp.Cx.fi(x)
      +nx = Lg.St.next(st)
      +n = Nat.sub(U32.to_nat(nx), U32.to_nat(fi))
      +hroom = HpC.cnt.h.room(x, st, L, rs, fs, chs, h)
      +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      +efi = HpC.cnt.fix.fi(x, st, hfix)
      +eadd = HpC.cnt.nat.add_sub(U32.to_nat(fi), U32.to_nat(nx), HpV.view.u32.le_to_nat(fi, nx, HpC.cnt.fix.fi_le_nx(x, st, hfix)))
      +hpf = {(%er : {Hp.Part.of(_, x, st, L) == True{} : Bool}; hpart) : {Hp.Part.of(Some{F}, x, st, L) == True{} : Bool}}
      +all = List.append(&2, U32, L, F)
      +hn_all = HpV.view.bool.and3_1(Hp.V.nodup(all), Hp.V.all.own(all, x, st), Nat.is_eq(List.length(&2, U32, all), n), hpf)
      +ho_all = HpV.view.bool.and3_2(Hp.V.nodup(all), Hp.V.all.own(all, x, st), Nat.is_eq(List.length(&2, U32, all), n), hpf)
      +hn_L = HpC.cnt.nodup.append_l(L, F, hn_all)
      +ho_L = HpC.cnt.all_own.append_l(L, F, x, st, ho_all)
      +rg = HpC.cnt.range(n, fi)
      +hsub = HpC.cnt.sub.all_own_rg(L, x, st, n, eadd, ho_L)
      +hnrg = HpC.cnt.range.nodup(n, fi, nx, eadd)
      +h1 = bl.stat_sub(L, rg, m, hn_L, hnrg, hsub)
      +h2 = N.le_rw_r(Hp.V.stat(L, m), Hp.V.stat(rg, m), R.Stat.go(n, m, fi), bl.stat_range(n, m, fi), h1)
      (%efi : N.Le(Hp.V.stat(L, m), R.Stat.go(Nat.sub(U32.to_nat(nx), U32.to_nat(_)), m, _)); h2)

# the STATIC live cells are at most the STATIC own cells
def bl.stat_le(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  N.Le(Hp.V.stat(L, Lg.St.cells(st)), R.Stat(st)):
  bl.stat_le.of(Hp.V.free(st), x, st, L, rs, fs, chs, {==}, h)

# The arguments' cells: their terms' sizes
# ----------------------------------------

def bl.le_one_add(+n: Nat) -> N.Le(1n, 1n+n):
  N.le_zero(n)

def bl.size_pos(t: Bk.Term) -> N.Le(1n, Pg.Term.size(t)):
  match t:
    case Bk.Term.Var{_}:
      N.le_refl(1n)
    case Bk.Term.Ref{_}:
      N.le_refl(1n)
    case Bk.Term.Ann{x, T}:
      bl.le_one_add(Nat.add(Pg.Term.size(x), Pg.Term.size(T)))
    case Bk.Term.Let{_, v, f}:
      bl.le_one_add(Nat.add(Pg.Term.size(v), Pg.Term.size(f)))
    case Bk.Term.Typ{q}:
      bl.le_one_add(Pg.Term.size(q))
    case Bk.Term.Min{a, b}:
      bl.le_one_add(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.All{_, A0, B}:
      bl.le_one_add(Nat.add(Pg.Term.size(A0), Pg.Term.size(B)))
    case Bk.Term.Lam{_, f}:
      bl.le_one_add(Pg.Term.size(f))
    case Bk.Term.App{_, f, x}:
      bl.le_one_add(Nat.add(Pg.Term.size(f), Pg.Term.size(x)))
    case Bk.Term.Sig{_, A0, B}:
      bl.le_one_add(Nat.add(Pg.Term.size(A0), Pg.Term.size(B)))
    case Bk.Term.Tup{_, a, b}:
      bl.le_one_add(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Prj{h}:
      bl.le_one_add(Pg.Term.size(h))
    case Bk.Term.Enu{_}:
      N.le_refl(1n)
    case Bk.Term.Lab{_}:
      N.le_refl(1n)
    case Bk.Term.Mat{_, h, m}:
      bl.le_one_add(Nat.add(Pg.Term.size(h), Pg.Term.size(m)))
    case Bk.Term.Efq{}:
      N.le_refl(1n)
    case Bk.Term.Eql{a, b, T}:
      bl.le_one_add(Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(T))))
    case Bk.Term.Rfl{}:
      N.le_refl(1n)
    case Bk.Term.Rwt{e, P, f}:
      bl.le_one_add(Nat.add(Pg.Term.size(e), Nat.add(Pg.Term.size(P), Pg.Term.size(f))))

# an App node and its argument's size, for each argument
def bl.TS(ys: List<&2, A.Ag>) -> Nat:
  match ys:
    case Nil{}:
      0n
    case Con{A.Ag{_, _, t}, rest}:
      1n+Nat.add(Pg.Term.size(t), bl.TS(rest))

def bl.args_base(+g: Bk.Term, +xs: List<&2, A.Ag>) -> N.Le(1n+bl.TS(xs), Nat.add(Pg.Term.size(g), bl.TS(xs))):
  N.add_mono(1n, Pg.Term.size(g), bl.TS(xs), bl.TS(xs), bl.size_pos(g), N.le_refl(bl.TS(xs)))

# the spine's arguments of g before xs take at most g's nodes
def bl.args_ts(g: Bk.Term, +xs: List<&2, A.Ag>) -> N.Le(1n+bl.TS(A.AM.args(g, xs)), Nat.add(Pg.Term.size(g), bl.TS(xs))):
  match g:
    case Bk.Term.App{+q, +f, +x0}:
      +sf = Pg.Term.size(f)
      +sx = Pg.Term.size(x0)
      +T0 = bl.TS(xs)
      +ih = bl.args_ts(f, Con{A.Ag{q, El.Quan.live(q), x0}, xs})
      +e = Equal.trans(Nat, Nat.add(sf, 1n+Nat.add(sx, T0)), 1n+Nat.add(sf, Nat.add(sx, T0)), 1n+Nat.add(Nat.add(sf, sx), T0),
        N.add_succ_r(sf, Nat.add(sx, T0)),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(sf, Nat.add(sx, T0)), Nat.add(Nat.add(sf, sx), T0),
          Equal.sym(Nat, Nat.add(Nat.add(sf, sx), T0), Nat.add(sf, Nat.add(sx, T0)), N.add_assoc(sf, sx, T0))))
      N.le_rw_r(1n+bl.TS(A.AM.args(f, Con{A.Ag{q, El.Quan.live(q), x0}, xs})), Nat.add(sf, 1n+Nat.add(sx, T0)),
        1n+Nat.add(Nat.add(sf, sx), T0), e, ih)
    case Bk.Term.Var{+i}:
      bl.args_base(Bk.Term.Var{i}, xs)
    case Bk.Term.Ref{+k}:
      bl.args_base(Bk.Term.Ref{k}, xs)
    case Bk.Term.Ann{+v, +T}:
      bl.args_base(Bk.Term.Ann{v, T}, xs)
    case Bk.Term.Let{+n, +v, +f}:
      bl.args_base(Bk.Term.Let{n, v, f}, xs)
    case Bk.Term.Typ{+v}:
      bl.args_base(Bk.Term.Typ{v}, xs)
    case Bk.Term.Min{+a, +b}:
      bl.args_base(Bk.Term.Min{a, b}, xs)
    case Bk.Term.All{+q, +A0, +B}:
      bl.args_base(Bk.Term.All{q, A0, B}, xs)
    case Bk.Term.Lam{+q, +f}:
      bl.args_base(Bk.Term.Lam{q, f}, xs)
    case Bk.Term.Sig{+q, +A0, +B}:
      bl.args_base(Bk.Term.Sig{q, A0, B}, xs)
    case Bk.Term.Tup{+q, +a, +b}:
      bl.args_base(Bk.Term.Tup{q, a, b}, xs)
    case Bk.Term.Prj{+h}:
      bl.args_base(Bk.Term.Prj{h}, xs)
    case Bk.Term.Enu{+l}:
      bl.args_base(Bk.Term.Enu{l}, xs)
    case Bk.Term.Lab{+l}:
      bl.args_base(Bk.Term.Lab{l}, xs)
    case Bk.Term.Mat{+q, +h, +m}:
      bl.args_base(Bk.Term.Mat{q, h, m}, xs)
    case Bk.Term.Efq{}:
      bl.args_base(Bk.Term.Efq{}, xs)
    case Bk.Term.Eql{+a, +b, +T}:
      bl.args_base(Bk.Term.Eql{a, b, T}, xs)
    case Bk.Term.Rfl{}:
      bl.args_base(Bk.Term.Rfl{}, xs)
    case Bk.Term.Rwt{+e, +P, +f}:
      bl.args_base(Bk.Term.Rwt{e, P, f}, xs)

# the roots of the arguments ys read their terms: their cells
def bl.rts_le(ys: List<&2, A.Ag>, +i: Nat, +x: Hp.Cx, +sd: Cr.Cir.State, +st: Cr.Cir.State,
  +hr: {Hp.Rts(Mv.Disp.rts(sd, ys, i), x, st) == True{} : Bool}) ->
  N.Le(1n+Nat.double(List.length(&2, U32, Hp.Rts.cells(Mv.Disp.rts(sd, ys, i), st))), Nat.mul(3n, 1n+bl.TS(ys))):
  match ys:
    case Nil{}:
      N.toLe(1n, 3n, {==})
    case Con{A.Ag{+q, +k, +t}, +rest}:
      +m = Lg.St.cells(st)
      +c0 = Lg.St.reg(sd, Mv.Disp.reg(i))
      +rr = Mv.Disp.rts(sd, rest, 1n+i)
      +a1 = Hp.V.own(x, st, c0) || Hp.V.img(x, m, c0)
      +a2 = Cr.Cir.is_cell(c0, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +a3 = Hp.V.held.at(x, st, c0, 0n, t)
      +a4 = Hp.Rts(rr, x, st)
      +h3 = K.bool.and_l(a1 && a2 && a3, a4, hr)
      +hrr = K.bool.and_r(a1 && a2 && a3, a4, hr)
      +hheld = K.bool.and_r(a1 && a2, a3, h3)
      +cs = Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c0)
      +cy = List.length(&2, U32, cs)
      +C = List.length(&2, U32, Hp.Rts.cells(rr, st))
      +s = Pg.Term.size(t)
      +T0 = bl.TS(rest)
      +hc = MeP.lv.held_len(x, st, c0, 0n, t, hheld)
      +ih = bl.rts_le(rest, 1n+i, x, sd, st, hrr)
      +hb2 = MeP.lv.bound_2(cy, C, s, 1n+T0, hc, ih)
      +eR = Equal.cong(Nat, Nat, z => Nat.mul(3n, 1n+z), Nat.add(s, 1n+T0), 1n+Nat.add(s, T0), N.add_succ_r(s, T0))
      +hb3 = N.le_rw_r(1n+Nat.double(1n+Nat.add(cy, C)), Nat.mul(3n, 1n+Nat.add(s, 1n+T0)), Nat.mul(3n, 2n+Nat.add(s, T0)), eR, hb2)
      +hb4 = N.le_trans(1n+Nat.double(Nat.add(cy, C)), 1n+Nat.double(1n+Nat.add(cy, C)), Nat.mul(3n, 2n+Nat.add(s, T0)),
        N.le_add_l(2n, 1n+Nat.double(Nat.add(cy, C))), hb3)
      +elen = Equal.cong(Nat, Nat, w => 1n+Nat.double(w), Nat.add(cy, C),
        List.length(&2, U32, List.append(&2, U32, cs, Hp.Rts.cells(rr, st))),
        Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, cs, Hp.Rts.cells(rr, st))), Nat.add(cy, C),
          MeP.lv.len_app(U32, cs, Hp.Rts.cells(rr, st))))
      N.le_rw_l(1n+Nat.double(Nat.add(cy, C)), 1n+Nat.double(List.length(&2, U32, List.append(&2, U32, cs, Hp.Rts.cells(rr, st)))),
        Nat.mul(3n, 2n+Nat.add(s, T0)), elen, hb4)

# Main
# ----

# H with the redex App q g a's spine arguments as roots and the frames fs:
# the live cells are at most the STATIC own cells and floor(3/2 * size) for
# the whole term
def bl.live(+x: Hp.Cx, +sd: Cr.Cir.State, +st: Cr.Cir.State, +L: List<&2, U32>,
  +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +hh: {Hp.H(x, st, L, Mv.Disp.rts(sd, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]), 0n), fs, []) == True{} : Bool}) ->
  N.Le(List.length(&2, U32, L), Nat.add(R.Stat(st), Me.Half(Nat.mul(3n, Pg.Term.size(A.AF.plugs(fs, Bk.Term.App{q, g, a})))))):
  +ys = A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}])
  +rs = Mv.Disp.rts(sd, ys, 0n)
  +m = Lg.St.cells(st)
  +app : Bk.Term = Bk.Term.App{q, g, a}
  +M3 = Nat.mul(3n, Pg.Term.size(A.AF.plugs(fs, app)))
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
  +hnd = MeP.lv.part_nodup(Hp.V.free(st), x, st, L, hpart)
  +hs = Hp.V.held(st, rs, fs, [])
  +hcg = K.bool.and_l(Hp.Cov.go(L, m, hs), Hp.V.all.in(hs, x, st, L),
    K.bool.and_l(Hp.Cov.go(L, m, hs) && Hp.V.all.in(hs, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov))
  +hpig = MeP.lv.pigeon(L, m, hs, hnd, hcg)
  +rc = Hp.Rts.cells(rs, st)
  +frc = Hp.Frs.cells(fs, st, sp)
  +TS = bl.TS(ys)
  +sa = Pg.Term.size(a)
  +sg = Pg.Term.size(g)
  +hrc = bl.rts_le(ys, 0n, x, sd, st, hrts)
  +eA = Equal.trans(Nat, Nat.add(sg, 1n+Nat.add(sa, 0n)), 1n+Nat.add(sg, Nat.add(sa, 0n)), 1n+Nat.add(sg, sa),
    N.add_succ_r(sg, Nat.add(sa, 0n)),
    Equal.cong(Nat, Nat, z => 1n+Nat.add(sg, z), Nat.add(sa, 0n), sa, N.add_zero(sa)))
  +hts = N.le_rw_r(1n+TS, Nat.add(sg, 1n+Nat.add(sa, 0n)), Pg.Term.size(app), eA, bl.args_ts(g, [A.Ag{q, El.Quan.live(q), a}]))
  +hrc2 = N.le_trans(1n+Nat.double(List.length(&2, U32, rc)), Nat.mul(3n, 1n+TS), Nat.mul(3n, Pg.Term.size(app)),
    hrc, N.mul_mono_r(3n, 1n+TS, Pg.Term.size(app), hts))
  +hfl = MeP.lv.frs.le(fs, x, st, sp, app, List.length(&2, U32, rc), hfrs, hrc2)
  +ehs = Equal.trans(Nat, List.length(&2, U32, hs),
    Nat.add(List.length(&2, U32, rc), List.length(&2, U32, List.append(&2, U32, frc, []))),
    Nat.add(List.length(&2, U32, rc), List.length(&2, U32, frc)),
    MeP.lv.len_app(U32, rc, List.append(&2, U32, frc, [])),
    Equal.cong(List<&2, U32>, Nat, z => Nat.add(List.length(&2, U32, rc), List.length(&2, U32, z)),
      List.append(&2, U32, frc, []), frc, MeP.lv.app_nil(U32, frc)))
  +hhs_2 = N.le_rw_l(1n+Nat.double(Nat.add(List.length(&2, U32, rc), List.length(&2, U32, frc))),
    1n+Nat.double(List.length(&2, U32, hs)), M3,
    Equal.cong(Nat, Nat, w => 1n+Nat.double(w), Nat.add(List.length(&2, U32, rc), List.length(&2, U32, frc)),
      List.length(&2, U32, hs), Equal.sym(Nat, List.length(&2, U32, hs), Nat.add(List.length(&2, U32, rc), List.length(&2, U32, frc)), ehs)),
    hfl)
  +hhs = MeP.lv.half_dbl(List.length(&2, U32, hs), M3, N.weaken(Nat.double(List.length(&2, U32, hs)), M3, hhs_2))
  N.le_trans(List.length(&2, U32, L), Nat.add(Hp.V.stat(L, m), List.length(&2, U32, hs)),
    Nat.add(R.Stat(st), Me.Half(M3)), hpig,
    N.add_mono(Hp.V.stat(L, m), R.Stat(st), List.length(&2, U32, hs), Me.Half(M3), bl.stat_le(x, st, L, rs, fs, [], hh), hhs))
