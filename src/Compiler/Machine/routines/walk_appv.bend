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

# the header of the new argument cell from a local: its known flag is the chain cell's
def wv.hdr_in(+Ys: Cr.Cir.State, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +tc: U32, +loc: U32,
  +hg0: {Cr.Cir.eval.in(True{}, Mc.M.g(0n), Ys) == Some{tc} : Maybe<&2, U32>},
  +hg12: {Cr.Cir.eval.in(True{}, Mc.M.g(12n), Ys) == Some{loc} : Maybe<&2, U32>},
  +hctc: {Lg.St.is_cell(Ys, tc) == True{} : Bool},
  +hcl: {Lg.St.is_cell(Ys, loc) == True{} : Bool},
  +hqn: {Hp.Qn(Lg.St.cells(Ys), tc) == Mc.Img.quan(q) : U32},
  +hk: {Hp.Fl(Lg.St.cells(Ys), loc, Mc.F.known()) == k : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(0n)), Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.known()))), Ys) ==
    Some{R.Arg.header(A.Ag{q, k, t})} : Maybe<&2, U32>}:
  +h0 = Hp.Fd(0n, Lg.St.cells(Ys), loc)
  +qn = Hp.Qn(Lg.St.cells(Ys), tc)
  +eq0 = Wk.wk.eval_q(True{}, Mc.M.g(0n), Ys, tc, hg0, hctc)
  +eshl = Wk.wk.eval_op(True{}, Cr.Cir.Op.shl{}, Mc.M.q(Mc.M.g(0n)), Mc.M.c(6), Ys, qn, 6, eq0, {==})
  +eor1 = Wk.wk.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.c(Mc.K.arg()), Mc.M.shl(Mc.M.q(Mc.M.g(0n)), Mc.M.c(6)), Ys,
    Mc.K.arg(), Cr.Cir.op.eval(Cr.Cir.Op.shl{}, qn, 6), {==}, eshl)
  +ef0 = Wk.wk.eval_field(True{}, 0n, Mc.M.g(12n), Ys, loc, hg12, hcl)
  +eand = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.known()), Ys, h0, Mc.F.known(), ef0, {==})
  +eall = Wk.wk.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.or(Mc.M.c(Mc.K.arg()), Mc.M.shl(Mc.M.q(Mc.M.g(0n)), Mc.M.c(6))),
    Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.known())), Ys,
    U32.or(Mc.K.arg(), Cr.Cir.op.eval(Cr.Cir.Op.shl{}, qn, 6)), U32.and(h0, Mc.F.known()), eor1, eand)
  +E = Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(0n)), Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.known())))
  %hk : {Cr.Cir.eval.in(True{}, E, Ys) == Some{U32.or(U32.or(Mc.K.arg(), U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, _, Mc.F.known(), 0))} : Maybe<&2, U32>}
  %hqn : {Cr.Cir.eval.in(True{}, E, Ys) == Some{U32.or(U32.or(Mc.K.arg(), U32.shln(_, 6n)), Bool.pick(U32, Hp.Fl(Lg.St.cells(Ys), loc, Mc.F.known()), Mc.F.known(), 0))} : Maybe<&2, U32>}
  %Wp.wp.u32_and_known(h0) : {Cr.Cir.eval.in(True{}, E, Ys) == Some{U32.or(U32.or(Mc.K.arg(), U32.shln(qn, 6n)), _)} : Maybe<&2, U32>}
  eall

# the cell j steps down a chain is one of the chain's cells
def wv.nth_mem_cells(as: List<&2, A.Ag>, +j: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hgo: {Hp.Chs.go(as, x, st, c) == True{} : Bool},
  +hlt: {Nat.is_lt(j, List.length(&2, A.Ag, as)) == True{} : Bool}) ->
  {K.Mem(Hp.Chs.cells.go(as, st, c), R.Nth(j, Lg.St.cells(st), c)) == True{} : Bool}:
  match as j:
    case Nil{} 0n:
      K.bool.ff({K.Mem(Hp.Chs.cells.go([], st, c), R.Nth(0n, Lg.St.cells(st), c)) == True{} : Bool}, hlt)
    case Nil{} 1n+j2:
      K.bool.ff({K.Mem(Hp.Chs.cells.go([], st, c), R.Nth(1n+j2, Lg.St.cells(st), c)) == True{} : Bool}, hlt)
    case Con{_, +rest} 0n:
      K.bool.or_l(U32.is_eq(c, c), K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st),
        Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c))), c), Wk.wk.u32_eq_refl(c))
    case Con{+ag, +rest} 1n+j2:
      +c1 = Hp.Fd(1n, Lg.St.cells(st), c)
      +cn = R.Nth(j2, Lg.St.cells(st), c1)
      +ps = Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st)
      +hsub = wv.nth_mem_cells(rest, j2, x, st, c1, Wk.wk.chs_con_rest(x, st, ag, rest, c, hgo), hlt)
      +happ = Equal.trans(Bool, K.Mem(List.append(&2, U32, ps, Hp.Chs.cells.go(rest, st, c1)), cn),
        K.Mem(ps, cn) || K.Mem(Hp.Chs.cells.go(rest, st, c1), cn), True{},
        Wk.wk.mem_append(ps, Hp.Chs.cells.go(rest, st, c1), cn),
        K.bool.or_r(K.Mem(ps, cn), K.Mem(Hp.Chs.cells.go(rest, st, c1), cn), hsub))
      K.bool.or_r(U32.is_eq(c, cn), K.Mem(List.append(&2, U32, ps, Hp.Chs.cells.go(rest, st, c1)), cn), happ)

# the chain cell of the local v is one of L
def wv.loc_mem_L(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +ce: U32, +e: List<&2, A.Ag>, +chs: List<&2, Hp.Ch>, +v: Nat,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, chs}) == True{} : Bool},
  +hlt: {Nat.is_lt(v, List.length(&2, A.Ag, e)) == True{} : Bool},
  +hown: {Hp.V.own(x, st, R.Nth(v, Lg.St.cells(st), ce)) == True{} : Bool}) ->
  {K.Mem(L, R.Nth(v, Lg.St.cells(st), ce)) == True{} : Bool}:
  +nth = R.Nth(v, Lg.St.cells(st), ce)
  -GO = {Hp.Chs.go(e, x, st, ce) == True{} : Bool}
  -IN = {Hp.V.all.in(Hp.Chs.cells.go(e, st, ce), x, st, L) == True{} : Bool}
  +hgo = Wp.wp.p1(GO, IN, WA.wa.chs_head_in(x, st, L, rs, fs, ce, e, chs, hs))
  +hin = Wp.wp.p2(GO, IN, WA.wa.chs_head_in(x, st, L, rs, fs, ce, e, chs, hs))
  +hm = wv.nth_mem_cells(e, v, x, st, ce, hgo, hlt)
  +hvin = RP.pr.all_in_mem(Hp.Chs.cells.go(e, st, ce), x, st, L, nth, hin, hm)
  +hfix = Wk.wk.h_fix(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, chs}, hs)
  +hni = RP.pr.own_not_img(x, st, nth, hfix, hown)
  Wk.wk.or_elim(K.Mem(L, nth), Hp.V.img(x, Lg.St.cells(st), nth), {K.Mem(L, nth) == True{} : Bool}, hvin,
    h => h, h => K.bool.tf2({K.Mem(L, nth) == True{} : Bool}, Hp.V.img(x, Lg.St.cells(st), nth), h, hni))

# what the walk's App case leaves to the loop: the rest of FN.walk.app, then the loop
def wv.K0(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +q: Bk.Quan, +f: Bk.Term, +v: Nat,
  +e: List<&2, A.Ag>, +ys: List<&2, A.Ag>) -> Cr.Cir.State -> Type:
  s => Lg.Tot.go(R.Funcs(extra), True{},
    Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{1n, Mc.M.g(5n)}, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{0n, Mc.M.f(2n, Mc.M.g(0n))}, Cr.Cir.Stmt.nop{}}},
    s, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.App{q, f, Bk.Term.Var{v}}, e, ys), s3), Lg.No), Lg.No)

# after M.inc(6n) of the local's value wv: the new argument cell, then on
def wv.in_post(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat,
  +q: Bk.Quan, +f: Bk.Term, +v: Nat,
  rf: Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, f),
  +e: List<&2, A.Ag>, +ys: List<&2, A.Ag>, +kj: Bool, +tj: Bk.Term,
  +ew: {A.AM.walk(Hp.Cx.ds(x), f, e, Con{A.Ag{q, kj, tj}, ys}) == A.AM.walk(Hp.Cx.ds(x), Bk.Term.App{q, f, Bk.Term.Var{v}}, e, ys) : A.AW},
  +Sc: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ca: U32, +ce: U32, +wv: U32, +loc: U32,
  +b5: U32, +b7: U32, +r8: U32, +b9: U32, +ch: U32, +b13: U32, +b14: U32, +b15: U32, +b16: U32,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(Sc), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, Sc, tc, 0n), Bk.Term.App{q, f, Bk.Term.Var{v}}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Sc)), Lg.St.cells(Sc), tc), x) == True{} : Bool},
  +hB: {Nat.is_le(1n+List.length(&2, U32, L), N) == True{} : Bool},
  +hn_f: {Nat.is_le(Nat.add(1n+List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(f)), Wk.wk.pot(Con{A.Ag{q, kj, tj}, ys}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, Sc, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(Sc), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(Sc) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(Sc) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(Sc) == Lg.St.outn(st0) : U32},
  +hmemL: {K.Mem(L, loc) == True{} : Bool},
  +hkn: {Hp.Fl(Lg.St.cells(Sc), loc, Mc.F.known()) == kj : Bool},
  +st2: Cr.Cir.State,
  +hs2: {Hp.H(x, Wk.wk.with_regs(st2, cregs), L, Con{Hp.Rt{wv, 0n, tj}, rs}, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}}) == True{} : Bool},
  +eregs: {Lg.St.regs(st2) == [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, b5, wv, b7, r8, b9, ch, 0, loc, b13, b14, b15, b16] : List<&2, U32>},
  +enx: {Lg.St.next(st2) == Lg.St.next(Sc) : U32},
  +hag: {Hp.Agree(L, Lg.St.cells(Sc), Lg.St.cells(st2)) == True{} : Bool},
  +himgag: {I.ImgOK.agree(x, Lg.St.cells(Sc), Lg.St.cells(st2)) == True{} : Bool},
  +hsame: {R.Same(Wk.wk.with_regs(Sc, cregs), Wk.wk.with_regs(st2, cregs), []) == True{} : Bool},
  +hstat: {R.Stat(Wk.wk.with_regs(st2, cregs)) == R.Stat(Wk.wk.with_regs(Sc, cregs)) : Nat}) ->
  Lg.Tot.go(R.Funcs(extra), True{},
    Cr.Cir.Stmt.seq{Cr.Cir.Stmt.make{5n, Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(0n)), Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.known()))),
      Mc.M.g(1n), Mc.M.g(6n), Mc.M.c(0)}, Cr.Cir.Stmt.nop{}},
    st2, I.Cells.bytes(Hp.Cx.fi(x), N), wv.K0(extra, x, cregs, rs, fs, chs, st0, N, q, f, v, e, ys), Lg.No):
  match st2:
    case Cr.Cir.State{+r2, +c2, +fr2, +n2, +fi2, +im2, +pg2, +li2, +in2, +o2, +on2}:
      +S2 = {Cr.Cir.State{r2, c2, fr2, n2, fi2, im2, pg2, li2, in2, o2, on2} : Cr.Cir.State}
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +RSc = {[tc, ca, ce, nn, 0, b5, wv, b7, r8, b9, ch, 0, loc, b13, b14, b15, b16] : List<&2, U32>}
      +YS = Wk.wk.with_regs(S2, RSc)
      +app = {Bk.Term.App{q, f, Bk.Term.Var{v}} : Bk.Term}
      +HDR = Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(0n)), Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.known())))
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}} : List<&2, Hp.Ch>}
      +rts = {Con{Hp.Rt{wv, 0n, tj}, rs} : List<&2, Hp.Rt>}
      +sw2 = Wk.wk.with_regs(S2, cregs)
      +e2 = Wp.wp.state_of_regs(S2, RSc, eregs)
      +hnx = {(%Equal.sym(U32, Lg.St.next(S2), Lg.St.next(Sc), enx) : {U32.is_le(Lg.St.next(Sc), _) == True{} : Bool}; Wk.wk.u32_le_refl(Lg.St.next(Sc))) :
        {U32.is_le(Lg.St.next(Sc), Lg.St.next(S2)) == True{} : Bool}}
      -IMT = {Hp.V.img(x, Lg.St.cells(S2), tc) == True{} : Bool}
      -ATT = {Hp.V.is(Hp.V.at(x, S2, tc, 0n), app) == True{} : Bool}
      -WNT = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(S2)), Lg.St.cells(S2), tc), x) == True{} : Bool}
      +himg2 = Wp.wp.p1(IMT, ATT & WNT, Wk.wk.img_keep(x, Sc, S2, tc, app, h307, himg, hat, hwin, himgag, hnx))
      +hat2 = Wp.wp.p1(ATT, WNT, Wp.wp.p2(IMT, ATT & WNT, Wk.wk.img_keep(x, Sc, S2, tc, app, h307, himg, hat, hwin, himgag, hnx)))
      +hwin2 = Wp.wp.p2(ATT, WNT, Wp.wp.p2(IMT, ATT & WNT, Wk.wk.img_keep(x, Sc, S2, tc, app, h307, himg, hat, hwin, himgag, hnx)))
      +hqn = Wk.wk.u32_eq_ok(Hp.Qn(c2, tc), Mc.Img.quan(q),
        Wk.wk.chk_q(x, c2, tc, 0n, app,
          Hp.view.chk(U32.to_nat(n2), x, c2, tc, 0n, app, Wk.wk.v_is_some(Hp.V.at(x, S2, tc, 0n), app, hat2))))
      +hctc = Wk.wk.hic(x, S2, cregs, L, rts, fs, chs1, tc, hs2, himg2)
      +hroom2 = Wk.wk.h_room(x, sw2, L, rts, fs, chs1, hs2)
      +hcl = RP.pr.in_is_cell(x, sw2, L, loc, hroom2, K.bool.or_l(K.Mem(L, loc), Hp.V.img(x, c2, loc), hmemL))
      +hsm = Wk.wk.agree_mem(L, Lg.St.cells(Sc), c2, loc, hag, hmemL)
      +hf0 = Wk.wk.u32_eq_ok(Hp.Fd(0n, c2, loc), Hp.Fd(0n, Lg.St.cells(Sc), loc),
        K.bool.and_l(U32.is_eq(Hp.Fd(0n, c2, loc), Hp.Fd(0n, Lg.St.cells(Sc), loc)), U32.is_eq(Hp.Fd(2n, c2, loc), Hp.Fd(2n, Lg.St.cells(Sc), loc)),
          K.bool.and_l(U32.is_eq(Hp.Fd(0n, c2, loc), Hp.Fd(0n, Lg.St.cells(Sc), loc)) && U32.is_eq(Hp.Fd(2n, c2, loc), Hp.Fd(2n, Lg.St.cells(Sc), loc)),
            U32.is_eq(Hp.Fd(3n, c2, loc), Hp.Fd(3n, Lg.St.cells(Sc), loc)), hsm)))
      +hk = Equal.trans(Bool, Hp.Fl(c2, loc, Mc.F.known()), Hp.Fl(Lg.St.cells(Sc), loc, Mc.F.known()), kj,
        Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.known()), 0), Hp.Fd(0n, c2, loc), Hp.Fd(0n, Lg.St.cells(Sc), loc), hf0), hkn)
      +hhdr = wv.hdr_in(YS, q, kj, tj, tc, loc, Wk.wk.wr_g(True{}, S2, RSc, 0n), Wk.wk.wr_g(True{}, S2, RSc, 12n),
        hctc, hcl, hqn, hk)
      +hhw2 = Wk.wk.hw_trans(st0, Sc, S2, Hp.Cx.fi(x), N, N, N, hhw, Wk.wk.hw_same_next(Sc, S2, Hp.Cx.fi(x), N, enx),
        N.le_refl(N), N.le_refl(N))
      +est = Equal.trans(Nat, R.Stat(S2), R.Stat(Wk.wk.with_regs(S2, cregs)), R.Stat(Sc),
        Equal.sym(Nat, R.Stat(Wk.wk.with_regs(S2, cregs)), R.Stat(S2), Wk.wk.with_regs_stat(S2, cregs)),
        Equal.trans(Nat, R.Stat(Wk.wk.with_regs(S2, cregs)), R.Stat(Wk.wk.with_regs(Sc, cregs)), R.Stat(Sc), hstat,
          Wk.wk.with_regs_stat(Sc, cregs)))
      +hst2 = {(%Equal.sym(Nat, R.Stat(S2), R.Stat(Sc), est) : {Nat.is_le(_, R.Stat(st0)) == True{} : Bool}; hst) :
        {Nat.is_le(R.Stat(S2), R.Stat(st0)) == True{} : Bool}}
      +efx = Equal.trans(Lg.St.Fixed, Lg.St.fixed(S2), Lg.St.fixed(Wk.wk.with_regs(Sc, cregs)), Lg.St.fixed(st0),
        Wk.wk.same_fixed(Wk.wk.with_regs(Sc, cregs), Wk.wk.with_regs(S2, cregs), [], hsame),
        Equal.trans(Lg.St.Fixed, Lg.St.fixed(Wk.wk.with_regs(Sc, cregs)), Lg.St.fixed(Sc), Lg.St.fixed(st0),
          Wk.wk.with_regs_fixed(Sc, cregs), hfx))
      +eout = Equal.trans(List<&2, Word(8n)>, Lg.St.out(S2), Lg.St.out(Wk.wk.with_regs(Sc, cregs)), Lg.St.out(st0),
        Wk.wk.same_out(Wk.wk.with_regs(Sc, cregs), Wk.wk.with_regs(S2, cregs), [], hsame),
        Equal.trans(List<&2, Word(8n)>, Lg.St.out(Wk.wk.with_regs(Sc, cregs)), Lg.St.out(Sc), Lg.St.out(st0),
          Wk.wk.with_regs_out(Sc, cregs), hout))
      +eoutn = Equal.trans(U32, Lg.St.outn(S2), Lg.St.outn(Wk.wk.with_regs(Sc, cregs)), Lg.St.outn(st0),
        Wk.wk.same_outn(Wk.wk.with_regs(Sc, cregs), Wk.wk.with_regs(S2, cregs), [], hsame),
        Equal.trans(U32, Lg.St.outn(Wk.wk.with_regs(Sc, cregs)), Lg.St.outn(Sc), Lg.St.outn(st0),
          Wk.wk.with_regs_outn(Sc, cregs), houtn))
      t = wv.arg_tail(extra, x, cregs, rs, fs, chs, st0, N, q, f, v, rf, A.Ag{q, kj, tj}, e, ys, ew, HDR,
        S2, L, tc, ca, ce, wv, b5, b7, r8, b9, ch, 0, loc, b13, b14, b15, b16,
        hhdr, hs2, h307, himg2, hat2, hwin2, hB, hn_f, hhw2, hst2, efx, eout, eoutn)
      Wp.wp.tot_coerce(R.Funcs(extra), True{},
        Cr.Cir.Stmt.seq{Cr.Cir.Stmt.make{5n, HDR, Mc.M.g(1n), Mc.M.g(6n), Mc.M.c(0)}, Cr.Cir.Stmt.nop{}},
        S2, YS, I.Cells.bytes(Hp.Cx.fi(x), N), wv.K0(extra, x, cregs, rs, fs, chs, st0, N, q, f, v, e, ys), Lg.No,
        Equal.sym(Cr.Cir.State, YS, S2, e2), t)

# the local v exists (v below the length of e): the chain cell v down from ce,
# its value gains a pointer, then the new argument cell
def wv.app_in(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat,
  +q: Bk.Quan, +f: Bk.Term, +v: Nat,
  rf: Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, f),
  +hb64: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ca: U32, +ce: U32, +e: List<&2, A.Ag>, +ys: List<&2, A.Ag>,
  +b5: U32, +wx: U32, +b7: U32, +r8: U32, +b9: U32, +ch: U32, +u: U32, +b12: U32, +b13: U32, +b14: U32, +b15: U32, +b16: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}}) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.App{q, f, Bk.Term.Var{v}}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hB: {Nat.is_le(1n+List.length(&2, U32, L), N) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L),
    Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})), Wk.wk.pot(ys))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +htk: {El.Term.takes(El.Term.head(f)) == True{} : Bool},
  +eu: {U32.from_nat(v) == u : U32},
  +hlt: {Nat.is_lt(v, List.length(&2, A.Ag, e)) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{},
    Mc.M.do([Mc.M.set(12n, Mc.M.g(2n)), Mc.M.nth_in(11n, 12n), Mc.M.set(6n, Mc.M.f(2n, Mc.M.g(12n))), Mc.M.inc(6n),
      Cr.Cir.Stmt.make{5n, Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(0n)), Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.known()))),
        Mc.M.g(1n), Mc.M.g(6n), Mc.M.c(0)}]),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, b5, wx, b7, r8, b9, ch, u, b12, b13, b14, b15, b16]),
    I.Cells.bytes(Hp.Cx.fi(x), N), wv.K0(extra, x, cregs, rs, fs, chs, st0, N, q, f, v, e, ys), Lg.No):
  wv.app_in2(extra, x, cregs, rs, fs, chs, st0, N, q, f, v, rf, hb64, M, L, tc, ca, ce, e, ys,
    b5, wx, b7, r8, b9, ch, u, b12, b13, b14, b15, b16, hs, h307, himg, hat, hwin, hB, hn, hhw, hst, hfx, hout, houtn, htk, eu, hlt,
    Wk.wk.chs_nth(e, v, q, x, Wk.wk.with_regs(M, cregs), L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}}, ce, hs,
      Wp.wp.p1({Hp.Chs.go(e, x, Wk.wk.with_regs(M, cregs), ce) == True{} : Bool},
        {Hp.V.all.in(Hp.Chs.cells.go(e, Wk.wk.with_regs(M, cregs), ce), x, Wk.wk.with_regs(M, cregs), L) == True{} : Bool},
        WA.wa.chs_head_in(x, Wk.wk.with_regs(M, cregs), L, rs, fs, ce, e, Con{Hp.Ch{ca, ys}, chs}, hs)),
      Wp.wp.p2({Hp.Chs.go(e, x, Wk.wk.with_regs(M, cregs), ce) == True{} : Bool},
        {Hp.V.all.in(Hp.Chs.cells.go(e, Wk.wk.with_regs(M, cregs), ce), x, Wk.wk.with_regs(M, cregs), L) == True{} : Bool},
        WA.wa.chs_head_in(x, Wk.wk.with_regs(M, cregs), L, rs, fs, ce, e, Con{Hp.Ch{ca, ys}, chs}, hs)),
      hlt))

def wv.app_in2(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat,
  +q: Bk.Quan, +f: Bk.Term, +v: Nat,
  rf: Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, f),
  +hb64: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ca: U32, +ce: U32, +e: List<&2, A.Ag>, +ys: List<&2, A.Ag>,
  +b5: U32, +wx: U32, +b7: U32, +r8: U32, +b9: U32, +ch: U32, +u: U32, +b12: U32, +b13: U32, +b14: U32, +b15: U32, +b16: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}}) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.App{q, f, Bk.Term.Var{v}}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hB: {Nat.is_le(1n+List.length(&2, U32, L), N) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L),
    Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})), Wk.wk.pot(ys))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +htk: {El.Term.takes(El.Term.head(f)) == True{} : Bool},
  +eu: {U32.from_nat(v) == u : U32},
  +hlt: {Nat.is_lt(v, List.length(&2, A.Ag, e)) == True{} : Bool},
  p: &kj:Bool -> &tj:Bk.Term ->
    {A.AM.local(e, q, v) == A.Ag{q, kj, tj} : A.Ag} &
    ({Hp.V.own(x, Wk.wk.with_regs(M, cregs), R.Nth(v, Lg.St.cells(Wk.wk.with_regs(M, cregs)), ce)) == True{} : Bool} &
     ({Lg.St.is_cell(Wk.wk.with_regs(M, cregs), R.Nth(v, Lg.St.cells(Wk.wk.with_regs(M, cregs)), ce)) == True{} : Bool} &
      ({Hp.Fl(Lg.St.cells(Wk.wk.with_regs(M, cregs)), R.Nth(v, Lg.St.cells(Wk.wk.with_regs(M, cregs)), ce), Mc.F.known()) == kj : Bool} &
       ({Hp.V.held.at(x, Wk.wk.with_regs(M, cregs), Hp.Fd(2n, Lg.St.cells(Wk.wk.with_regs(M, cregs)), R.Nth(v, Lg.St.cells(Wk.wk.with_regs(M, cregs)), ce)), 0n, tj) == True{} : Bool} &
        ({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(Wk.wk.with_regs(M, cregs))), Lg.St.cells(Wk.wk.with_regs(M, cregs)), Hp.Fd(2n, Lg.St.cells(Wk.wk.with_regs(M, cregs)), R.Nth(v, Lg.St.cells(Wk.wk.with_regs(M, cregs)), ce))), x, Wk.wk.with_regs(M, cregs), L) == True{} : Bool} &
         {Hp.V.in(x, Wk.wk.with_regs(M, cregs), L, Hp.Fd(2n, Lg.St.cells(Wk.wk.with_regs(M, cregs)), R.Nth(v, Lg.St.cells(Wk.wk.with_regs(M, cregs)), ce))) == True{} : Bool})))))) ->
  Lg.Tot.go(R.Funcs(extra), True{},
    Mc.M.do([Mc.M.set(12n, Mc.M.g(2n)), Mc.M.nth_in(11n, 12n), Mc.M.set(6n, Mc.M.f(2n, Mc.M.g(12n))), Mc.M.inc(6n),
      Cr.Cir.Stmt.make{5n, Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(0n)), Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.known()))),
        Mc.M.g(1n), Mc.M.g(6n), Mc.M.c(0)}]),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, b5, wx, b7, r8, b9, ch, u, b12, b13, b14, b15, b16]),
    I.Cells.bytes(Hp.Cx.fi(x), N), wv.K0(extra, x, cregs, rs, fs, chs, st0, N, q, f, v, e, ys), Lg.No):
  match M:
    case Cr.Cir.State{+r0, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      (+kj, p1) = p
      (+tj, p2) = p1
      (+eloc, p3) = p2
      (+hown, p4) = p3
      (+hcl, p5) = p4
      (+hkn, p6) = p5
      (+hheldat, p7) = p6
      (+hallwv, hinwv) = p7
      +Mm = {Cr.Cir.State{r0, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +swc = {Cr.Cir.State{cregs, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +app = {Bk.Term.App{q, f, Bk.Term.Var{v}} : Bk.Term}
      +ag = {A.Ag{q, kj, tj} : A.Ag}
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}} : List<&2, Hp.Ch>}
      +loc = R.Nth(v, cy, ce)
      +wv = Hp.Fd(2n, cy, loc)
      +HDR = Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(0n)), Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.known())))
      +MK = {Cr.Cir.Stmt.seq{Cr.Cir.Stmt.make{5n, HDR, Mc.M.g(1n), Mc.M.g(6n), Mc.M.c(0)}, Cr.Cir.Stmt.nop{}} : Cr.Cir.Stmt}
      +RSI = {[tc, ca, ce, nn, 0, b5, wx, b7, r8, b9, ch, u, b12, b13, b14, b15, b16] : List<&2, U32>}
      +RSa = {[tc, ca, ce, nn, 0, b5, wx, b7, r8, b9, ch, u, ce, b13, b14, b15, b16] : List<&2, U32>}
      +RSb = {[tc, ca, ce, nn, 0, b5, wx, b7, r8, b9, ch, 0, loc, b13, b14, b15, b16] : List<&2, U32>}
      +RSc = {[tc, ca, ce, nn, 0, b5, wv, b7, r8, b9, ch, 0, loc, b13, b14, b15, b16] : List<&2, U32>}
      +Sa = Wk.wk.with_regs(Mm, RSa)
      +Sb = Wk.wk.with_regs(Mm, RSb)
      +Sc = Wk.wk.with_regs(Mm, RSc)
      -KK = wv.K0(extra, x, cregs, rs, fs, chs, st0, N, q, f, v, e, ys)
      +ew = Equal.sym(A.AW, A.AM.walk(Hp.Cx.ds(x), app, e, ys), A.AM.walk(Hp.Cx.ds(x), f, e, Con{ag, ys}),
        WA.wa.walk_app_var_eq_f(q, f, v, Hp.Cx.ds(x), e, ys, ag, htk, eloc))
      +hn_f = WA.wa.hn_new(q, f, v, ys, Con{ag, ys}, L, Con{0, L}, N, hn, {==}, Wk.wk.pot_le2(Con{ag, ys}))
      +hmemL = wv.loc_mem_L(x, swc, L, rs, fs, ce, e, Con{Hp.Ch{ca, ys}, chs}, v, hs, hlt, hown)
      +his = K.bool.and_l(Hp.V.is(Hp.V.at(x, swc, wv, 0n), tj), Hp.V.rc(U32.to_nat(ny), cy, wv, 0n), hheldat)
      +hrc = K.bool.and_r(Hp.V.is(Hp.V.at(x, swc, wv, 0n), tj), Hp.V.rc(U32.to_nat(ny), cy, wv, 0n), hheldat)
      +hninc = K.bool.and_i(Hp.V.Held(x, swc, L, wv, 0n, tj) && Hp.V.rc(U32.to_nat(ny), cy, wv, 0n),
        Hp.V.all.in(Hp.V.cells(U32.to_nat(ny), cy, wv), x, swc, L),
        K.bool.and_i(Hp.V.Held(x, swc, L, wv, 0n, tj), Hp.V.rc(U32.to_nat(ny), cy, wv, 0n),
          K.bool.and_i(Hp.V.in(x, swc, L, wv), Hp.V.is(Hp.V.at(x, swc, wv, 0n), tj), hinwv, his), hrc), hallwv)
      -KM = {s => Lg.Tot.go(funcs, True{}, MK, s, B, KK, Lg.No) : Cr.Cir.State -> Type}
      tinc = Wk.wk.inc_in_64(funcs, x, Sc, cregs, L, rs, fs, chs1, 6n, wv, tj, B, {==}, hs, hb64, hninc, KM,
        st2 => hs2 => eregs => enx => hag => himgag => hsame => hstat =>
          wv.in_post(extra, x, cregs, rs, fs, chs, st0, N, q, f, v, rf, e, ys, kj, tj, ew, Sc, L, tc, ca, ce, wv, loc,
            b5, b7, r8, b9, ch, b13, b14, b15, b16, h307, himg, hat, hwin, hB, hn_f, hhw, hst, hfx, hout, houtn, hmemL, hkn,
            st2, hs2, eregs, enx, hag, himgag, hsame, hstat))
      +INC = {Cr.Cir.Stmt.seq{Mc.M.inc(6n), MK} : Cr.Cir.Stmt}
      t_inc = Lg.tot.seq.go(funcs, True{}, Mc.M.inc(6n), MK, Sc, B, KK, Lg.No, tinc)
      +he6 = Wk.wk.eval_field(True{}, 2n, Mc.M.g(12n), Sb, loc, Wk.wk.wr_g(True{}, Mm, RSb, 12n), hcl)
      t_set6 = Wp.wp.set_seq_wr(funcs, True{}, 6n, Mc.M.f(2n, Mc.M.g(12n)), INC, Mm, RSb, B, KK, wv, he6, {==}, t_inc)
      +REST6 = {Cr.Cir.Stmt.seq{Mc.M.set(6n, Mc.M.f(2n, Mc.M.g(12n))), INC} : Cr.Cir.Stmt}
      +Sn = R.Nth.st(Sa, 11n, 12n, loc)
      -Qnth = {sx => Lg.Tot.go(funcs, True{}, REST6, sx, B, KK, Lg.No) : Cr.Cir.State -> Type}
      +hle0b = HpV.view.nat.le_from_T(0n, B, N.le_zero(B))
      +hcS = Equal.trans(Bool, Hp.Chs([Hp.Ch{ce, e}], x, Sa), Hp.Chs([Hp.Ch{ce, e}], x, swc), True{},
        WA.wa.chs_with_regs([Hp.Ch{ce, e}], x, swc, RSa),
        WA.wa.chs_head_only(x, swc, L, rs, fs, ce, e, Con{Hp.Ch{ca, ys}, chs}, hs))
      +hj = Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, u, U32.from_nat(v), Equal.sym(U32, U32.from_nat(v), u, eu))
      t_nth = Lg.tot.seq.go(funcs, True{}, Mc.M.nth_in(11n, 12n), REST6, Sa, B, KK, Lg.No,
        Lg.tot.wk.go(funcs, True{}, Mc.M.nth_in(11n, 12n), Sa, 0n, B,
          sx => {sx == Sn : Cr.Cir.State}, Qnth, Lg.No, Lg.No, hle0b,
          sx => eqSn => (
            %Equal.sym(Cr.Cir.State, sx, Sn, eqSn) : Lg.Tot.go(funcs, True{}, REST6, _, B, KK, Lg.No)
            t_set6),
          k => sx => h => h,
          R.nth.spec(funcs, True{}, x, Sa, 11n, 12n, ce, e, v, {==}, hcS, {==}, hj, hlt)))
      Wp.wp.set_seq_wr(funcs, True{}, 12n, Mc.M.g(2n), Cr.Cir.Stmt.seq{Mc.M.nth_in(11n, 12n), REST6}, Mm, RSI, B, KK, ce,
        Wk.wk.wr_g(True{}, Mm, RSI, 2n), {==}, t_nth)
