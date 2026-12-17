# compiler: layer B4, the proof of walk.spec, the App case with a variable argument
# ================================================================================
#
# wv.walk_app proves wk.Rec for Bk.Term.App{q, f, ax}: a variable argument
# makes a new argument cell (from the local, or a poison cell), then the walk
# goes on into f; any other argument ends the walk at the App (Wa.walk_app_leaf).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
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
import ./prims.bend as RP
import ./nth.bend as RN
import ./walk.bend as Wk
import ./walk_app.bend as WA
import ./walk_prj.bend as Wp

# the end of both variable branches: the new argument cell (in register 5:
# header HDR, chain ca, value c), then set 1, set 0 and the walk into f
def wv.arg_tail(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat,
  +q: Bk.Quan, +f: Bk.Term, +v: Nat,
  rf: Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, f),
  +ag: A.Ag, +e: List<&2, A.Ag>, +ys: List<&2, A.Ag>,
  +ew: {A.AM.walk(Hp.Cx.ds(x), f, e, Con{ag, ys}) == A.AM.walk(Hp.Cx.ds(x), Bk.Term.App{q, f, Bk.Term.Var{v}}, e, ys) : A.AW},
  +HDR: Cr.Cir.Expr,
  +Y0: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ca: U32, +ce: U32, +c: U32,
  +r5: U32, +r7: U32, +r8: U32, +r9: U32, +r10: U32, +r11: U32, +r12: U32, +r13: U32, +r14: U32, +r15: U32, +r16: U32,
  +hhdr: {Cr.Cir.eval.in(True{}, HDR, Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, r5, c, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16])) ==
    Some{R.Arg.header(ag)} : Maybe<&2, U32>},
  +hY: {Hp.H(x, Wk.wk.with_regs(Y0, cregs), L, Con{Hp.Rt{c, 0n, R.Arg.t(ag)}, rs}, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}}) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himgY: {Hp.V.img(x, Lg.St.cells(Y0), tc) == True{} : Bool},
  +hatY: {Hp.V.is(Hp.V.at(x, Y0, tc, 0n), Bk.Term.App{q, f, Bk.Term.Var{v}}) == True{} : Bool},
  +hwinY: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y0)), Lg.St.cells(Y0), tc), x) == True{} : Bool},
  +hB: {Nat.is_le(1n+List.length(&2, U32, L), N) == True{} : Bool},
  +hn_f: {Nat.is_le(Nat.add(1n+List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(f)), Wk.wk.pot(Con{ag, ys}))), 2n+N) == True{} : Bool},
  +hhwY: {R.Hw(st0, Y0, Hp.Cx.fi(x), N) == True{} : Bool},
  +hstY: {Nat.is_le(R.Stat(Y0), R.Stat(st0)) == True{} : Bool},
  +hfxY: {Lg.St.fixed(Y0) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +houtY: {Lg.St.out(Y0) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtnY: {Lg.St.outn(Y0) == Lg.St.outn(st0) : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.make{5n, HDR, Mc.M.g(1n), Mc.M.g(6n), Mc.M.c(0)}, Cr.Cir.Stmt.nop{}},
    Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, r5, c, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s => Lg.Tot.go(R.Funcs(extra), True{},
      Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{1n, Mc.M.g(5n)}, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{0n, Mc.M.f(2n, Mc.M.g(0n))}, Cr.Cir.Stmt.nop{}}},
      s, I.Cells.bytes(Hp.Cx.fi(x), N),
      s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
        s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.App{q, f, Bk.Term.Var{v}}, e, ys), s3), Lg.No), Lg.No), Lg.No):
  match Y0:
    case Cr.Cir.State{_, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +YR = {[tc, ca, ce, nn, 0, r5, c, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16] : List<&2, U32>}
      +Ys = {Cr.Cir.State{YR, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +swc = {Cr.Cir.State{cregs, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +app = {Bk.Term.App{q, f, Bk.Term.Var{v}} : Bk.Term}
      +cell = {Cr.Cir.Cell{R.Arg.header(ag), ca, c, 0} : Cr.Cir.Cell}
      +al = R.Alloc.cell(Ys)
      +ys2 = {Con{ag, ys} : List<&2, A.Ag>}
      +rts1 = {Con{Hp.Rt{c, 0n, R.Arg.t(ag)}, rs} : List<&2, Hp.Rt>}
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}} : List<&2, Hp.Ch>}
      +chs2 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{al, ys2}, chs}} : List<&2, Hp.Ch>}
      -Qa = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), app, e, ys), s3) : Cr.Cir.State -> Type}
      -K1 = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, B, Qa, Lg.No) : Cr.Cir.State -> Type}
      +REST = {Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{1n, Mc.M.g(5n)}, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{0n, Mc.M.f(2n, Mc.M.g(0n))}, Cr.Cir.Stmt.nop{}}} : Cr.Cir.Stmt}
      -K0 = {s => Lg.Tot.go(funcs, True{}, REST, s, B, K1, Lg.No) : Cr.Cir.State -> Type}
      +hroom = Wk.wk.h_room(x, swc, L, rts1, fs, chs1, hY)
      +hfixY = Wk.wk.h_fix(x, swc, L, rts1, fs, chs1, hY)
      +hsw = Hp.h.chs_swap(x, swc, L, rts1, fs, [], Hp.Ch{ce, e}, Hp.Ch{ca, ys}, chs, hY)
      +Y1 = R.Make.st(Ys, 5n, cell)
      +RS1 = {[tc, ca, ce, nn, 0, al, c, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16] : List<&2, U32>}
      +hle1 = Wk.wk.make_st_next_le(x, Ys, cregs, 5n, cell, hfixY)
      +hag1 = Wp.wp.p2({Hp.Agree(L, cy, Lg.St.cells(Y1)) == True{} : Bool}, {I.ImgOK.agree(x, cy, Lg.St.cells(Y1)) == True{} : Bool},
        Wk.wk.agree_make_in(x, Ys, cregs, L, 5n, cell, hroom))
      +hw1 = Wk.wk.hw_make_in(x, Ys, cregs, L, 5n, cell, hroom)
      +hhw1 = Wk.wk.hw_trans(st0, Ys, Y1, Hp.Cx.fi(x), N, 1n+List.length(&2, U32, L), N, hhwY, hw1, N.le_refl(N),
        N.toLe(1n+List.length(&2, U32, L), N, hB))
      +hst1 = Wk.wk.nat_le_trans(R.Stat(Y1), R.Stat(Ys), R.Stat(st0),
        Wk.wk.stat_make_in(x, Ys, cregs, 5n, cell, hfixY, Wp.wp.arg_hdr_nonstatic(ag)), hstY)
      +hfx1 = Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y1), Lg.St.fixed(Ys), Lg.St.fixed(st0), Wk.wk.make_st_fixed(Ys, 5n, cell), hfxY)
      +hout1 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(Y1), Lg.St.out(Ys), Lg.St.out(st0), Wk.wk.make_st_out(Ys, 5n, cell), houtY)
      +houtn1 = Equal.trans(U32, Lg.St.outn(Y1), Lg.St.outn(Ys), Lg.St.outn(st0), Wk.wk.make_st_outn(Ys, 5n, cell), houtnY)
      -IMT = {Hp.V.img(x, Lg.St.cells(Y1), tc) == True{} : Bool}
      -ATT = {Hp.V.is(Hp.V.at(x, Y1, tc, 0n), app) == True{} : Bool}
      -WNT = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y1)), Lg.St.cells(Y1), tc), x) == True{} : Bool}
      +himgT = Wp.wp.p1(IMT, ATT & WNT, Wk.wk.img_keep(x, Ys, Y1, tc, app, h307, himgY, hatY, hwinY, hag1, hle1))
      +hatT = Wp.wp.p1(ATT, WNT, Wp.wp.p2(IMT, ATT & WNT, Wk.wk.img_keep(x, Ys, Y1, tc, app, h307, himgY, hatY, hwinY, hag1, hle1)))
      +hwinT = Wp.wp.p2(ATT, WNT, Wp.wp.p2(IMT, ATT & WNT, Wk.wk.img_keep(x, Ys, Y1, tc, app, h307, himgY, hatY, hwinY, hag1, hle1)))
      +etg = Wk.wk.tag_of(x, Y1, tc, app, 8, {==}, hatT, {==})
      +hbit = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(Y1), tc), 8, etg) :
          {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(Y1), tc)), 1)) == False{} : Bool}}
      +hncon = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(Y1), tc), 8, etg) :
          {U32.is_eq(_, Mc.T.con()) == False{} : Bool}; {==}) :
        {U32.is_eq(Hp.Tg(Lg.St.cells(Y1), tc), Mc.T.con()) == False{} : Bool}}
      +tcf = Hp.Fd(2n, Lg.St.cells(Y1), tc)
      -IMF = {Hp.V.img(x, Lg.St.cells(Y1), tcf) == True{} : Bool}
      -ATF = {Hp.V.is(Hp.V.at(x, Y1, tcf, 0n), f) == True{} : Bool}
      -WNF = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y1)), Lg.St.cells(Y1), tcf), x) == True{} : Bool}
      +himgf = Wp.wp.p1(IMF, ATF & WNF, Wk.wk.img_child_2(x, Y1, tc, app, f, h307, himgT, hatT, hwinT, hbit, hncon, {==}))
      +hatf = Wp.wp.p1(ATF, WNF, Wp.wp.p2(IMF, ATF & WNF, Wk.wk.img_child_2(x, Y1, tc, app, f, h307, himgT, hatT, hwinT, hbit, hncon, {==})))
      +hwinf = Wp.wp.p2(ATF, WNF, Wp.wp.p2(IMF, ATF & WNF, Wk.wk.img_child_2(x, Y1, tc, app, f, h307, himgT, hatT, hwinT, hbit, hncon, {==})))
      tm = Wk.wk.make4_in(funcs, True{}, x, Ys, cregs, L, 5n, HDR, Mc.M.g(1n), Mc.M.g(6n), Mc.M.c(0),
        R.Arg.header(ag), ca, c, 0, K0, hroom, {==}, hhdr, {==}, {==}, {==},
        hcap => (
          +ha = Wk.wk.h_arg_in(x, Ys, cregs, L, rs, fs, Con{Hp.Ch{ce, e}, chs}, 5n, ag, c, ca, ys, hsw, hcap)
          +hb = Hp.h.chs_swap(x, Wk.wk.with_regs(Y1, cregs), Con{al, L}, rs, fs, [],
            Hp.Ch{al, ys2}, Hp.Ch{ce, e}, chs, ha)
          WA.wa.var_tail(extra, x, cregs, rs, fs, chs, st0, N, Y1, RS1, al, tc, tcf, f, ce, e,
            [al, c, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16], Con{al, L}, ys2,
            A.AM.walk(Hp.Cx.ds(x), app, e, ys), ew, hb, {==}, himgT, himgf, hatf, hwinf, hn_f, hhw1, hst1, hfx1, hout1, houtn1,
            rf, Wp.wp.regs_make(Ys, 5n, cell), {==}, {==}, {==}, {==}, {==})))
      tm2 = Lg.tot.wk.go(funcs, True{}, Cr.Cir.Stmt.make{5n, HDR, Mc.M.g(1n), Mc.M.g(6n), Mc.M.c(0)}, Ys,
        I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), B, K0, K0,
        Lg.No, Lg.No, Wp.wp.bytes_le(Hp.Cx.fi(x), 1n+List.length(&2, U32, L), N, hB), y => qq => qq, k0 => y => hh => hh, tm)
      Wp.wp.tot_then_nop(funcs, True{}, Cr.Cir.Stmt.make{5n, HDR, Mc.M.g(1n), Mc.M.g(6n), Mc.M.c(0)}, Ys, B, K0, tm2)
