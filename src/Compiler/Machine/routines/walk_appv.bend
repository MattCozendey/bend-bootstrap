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


def wv.add_s2(+a: Nat, +b: Nat) -> {Nat.add(a, 2n+b) == 2n+Nat.add(a, b) : Nat}:
  Equal.trans(Nat, Nat.add(a, 1n+(1n+b)), 1n+Nat.add(a, 1n+b), 1n+(1n+Nat.add(a, b)), N.add_succ_r(a, 1n+b),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(a, 1n+b), 1n+Nat.add(a, b), N.add_succ_r(a, b)))

# the budget after two new cells (the poison and the argument)
def wv.hn_oob(+q: Bk.Quan, +f: Bk.Term, +v: Nat, +A: Nat, +P: Nat, +Q: Nat, +N: Nat,
  +hn: {Nat.is_le(Nat.add(A, Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})), P)), 2n+N) == True{} : Bool},
  +hq: {Nat.is_le(Q, 2n) == True{} : Bool}) ->
  N.Le(2n+Nat.add(A, Nat.add(Nat.mul(2n, Pg.Term.size(f)), Q)), 2n+N) & N.Le(2n+A, N):
  +S = Nat.mul(2n, Pg.Term.size(f))
  +X = Nat.add(S, P)
  +e_app = WA.wa.app_size_eq(q, f, v)
  +h0 = N.toLe(Nat.add(A, Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})), P)), 2n+N, hn)
  +h1 = N.le_rw_l(Nat.add(A, Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})), P)), Nat.add(A, 2n+(2n+X)), 2n+N,
    Equal.cong(Nat, Nat, z => Nat.add(A, Nat.add(z, P)), Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})), 1n+(1n+(1n+(1n+S))), e_app), h0)
  +e4 = Equal.trans(Nat, Nat.add(A, 2n+(2n+X)), 2n+Nat.add(A, 2n+X), 2n+(2n+Nat.add(A, X)), wv.add_s2(A, 2n+X),
    Equal.cong(Nat, Nat, z => 2n+z, Nat.add(A, 2n+X), 2n+Nat.add(A, X), wv.add_s2(A, X)))
  +h2 = N.le_rw_l(Nat.add(A, 2n+(2n+X)), 2n+(2n+Nat.add(A, X)), 2n+N, e4, h1)
  # h2 : 2+add(A, X) <= N
  +h2b : N.Le(2n+Nat.add(A, X), N) = h2
  +k1 = Wk.wk.nat_add_le_r(S, Q, 2n, N.toLe(Q, 2n, hq))
  +k2 = Wk.wk.nat_add_le_r(A, Nat.add(S, Q), Nat.add(S, 2n), k1)
  +e3 = Equal.trans(Nat, Nat.add(A, Nat.add(S, 2n)), Nat.add(A, 2n+S), 2n+Nat.add(A, S),
    Equal.cong(Nat, Nat, z => Nat.add(A, z), Nat.add(S, 2n), 2n+S, Wk.wk.nat_add_2(S)), wv.add_s2(A, S))
  +k3 = N.le_rw_r(Nat.add(A, Nat.add(S, Q)), Nat.add(A, Nat.add(S, 2n)), 2n+Nat.add(A, S), e3, k2)
  +k4 : N.Le(2n+Nat.add(A, S), 2n+Nat.add(A, X)) = Wk.wk.nat_add_le_r(A, S, X, N.le_add_r(S, P))
  +k5 = N.le_trans(Nat.add(A, Nat.add(S, Q)), 2n+Nat.add(A, S), N, k3, N.le_trans(2n+Nat.add(A, S), 2n+Nat.add(A, X), N, k4, h2b))
  +k6 : N.Le(2n+A, 2n+Nat.add(A, X)) = N.le_add_r(A, X)
  (k5, N.le_trans(2n+A, 2n+Nat.add(A, X), N, k6, h2b))

# the new cell is not 0 (it is above the image)
def wv.alloc_nz(+x: Hp.Cx, +cst: Cr.Cir.State, +cregs: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, Wk.wk.with_regs(cst, cregs), L, rs, fs, chs) == True{} : Bool}) ->
  {U32.is_zero(R.Alloc.cell(cst)) == False{} : Bool}:
  +sw = Wk.wk.with_regs(cst, cregs)
  +hroom = Wk.wk.h_room(x, sw, L, rs, fs, chs, hs)
  +eac = Equal.trans(U32, R.Alloc.cell(sw), R.Alloc.cell(cst), R.Alloc.cell(cst),
    Equal.trans(U32, Bool.pick(U32, U32.is_zero(Lg.St.free(sw)), Lg.St.next(sw), Lg.St.free(sw)),
      Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), Lg.St.next(sw), Lg.St.free(cst)),
      Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), Lg.St.next(cst), Lg.St.free(cst)),
      Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_zero(z), Lg.St.next(sw), z), Lg.St.free(sw), Lg.St.free(cst), Wk.wk.with_regs_free(cst, cregs)),
      Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), z, Lg.St.free(cst)), Lg.St.next(sw), Lg.St.next(cst), Wk.wk.with_regs_next(cst, cregs))),
    {==})
  Wk.wk.pair_elim({K.Mem(L, R.Alloc.cell(sw)) == False{} : Bool}, {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(sw)) == True{} : Bool},
    {U32.is_zero(R.Alloc.cell(cst)) == False{} : Bool}, Wk.wk.alloc_not_in_L(x, sw, L, hroom),
    hnm => hgt => (
      +hgtc = {(%eac : {U32.is_lt(Hp.Cx.im(x), _) == True{} : Bool}; hgt) : {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(cst)) == True{} : Bool}}
      +hpos = Z.lt.of(Hp.Cx.im(x), R.Alloc.cell(cst), hgtc)
      K.bool.case(U32.is_zero(R.Alloc.cell(cst)), {U32.is_zero(R.Alloc.cell(cst)) == False{} : Bool},
        hz => (
          +ez = K.u32.is_zero_t(R.Alloc.cell(cst), hz)
          +hle = N.le_rw_r(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(R.Alloc.cell(cst)), 0n,
            Equal.cong(U32, Nat, z => U32.to_nat(z), R.Alloc.cell(cst), 0, ez), hpos)
          Empty.absurd({U32.is_zero(R.Alloc.cell(cst)) == False{} : Bool},
            N.not_succ_le(U32.to_nat(Hp.Cx.im(x)), N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), 0n, U32.to_nat(Hp.Cx.im(x)), hle, N.le_zero(U32.to_nat(Hp.Cx.im(x))))))),
        hf => hf)))

# the header of the new argument cell of a poison: known is 0
def wv.hdr_oob(+Ys: Cr.Cir.State, +q: Bk.Quan, +t: Bk.Term, +tc: U32,
  +hg0: {Cr.Cir.eval.in(True{}, Mc.M.g(0n), Ys) == Some{tc} : Maybe<&2, U32>},
  +hctc: {Lg.St.is_cell(Ys, tc) == True{} : Bool},
  +hqn: {Hp.Qn(Lg.St.cells(Ys), tc) == Mc.Img.quan(q) : U32}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(0n)), Mc.M.c(0)), Ys) ==
    Some{R.Arg.header(A.Ag{q, False{}, t})} : Maybe<&2, U32>}:
  +qn = Hp.Qn(Lg.St.cells(Ys), tc)
  +eq0 = Wk.wk.eval_q(True{}, Mc.M.g(0n), Ys, tc, hg0, hctc)
  +eshl = Wk.wk.eval_op(True{}, Cr.Cir.Op.shl{}, Mc.M.q(Mc.M.g(0n)), Mc.M.c(6), Ys, qn, 6, eq0, {==})
  +eor1 = Wk.wk.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.c(Mc.K.arg()), Mc.M.shl(Mc.M.q(Mc.M.g(0n)), Mc.M.c(6)), Ys,
    Mc.K.arg(), Cr.Cir.op.eval(Cr.Cir.Op.shl{}, qn, 6), {==}, eshl)
  +eall = Wk.wk.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.or(Mc.M.c(Mc.K.arg()), Mc.M.shl(Mc.M.q(Mc.M.g(0n)), Mc.M.c(6))),
    Mc.M.c(0), Ys, U32.or(Mc.K.arg(), Cr.Cir.op.eval(Cr.Cir.Op.shl{}, qn, 6)), 0, eor1, {==})
  +E = Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(0n)), Mc.M.c(0))
  %hqn : {Cr.Cir.eval.in(True{}, E, Ys) == Some{U32.or(U32.or(Mc.K.arg(), U32.shln(_, 6n)), 0)} : Maybe<&2, U32>}
  eall

def wv.counted_set_hdr(+m: Cr.Cir.Cells, +n: U32, +v: Cr.Cir.Cell, +h0: U32,
  +e0: {Cr.Cir.Cell.get(0n, v) == h0 : U32},
  +h25: {U32.is_lt(U32.and(h0, 63), 25) == True{} : Bool},
  +hst: {U32.is_ne(U32.and(h0, Mc.F.static()), 0) == False{} : Bool},
  +hbld: {U32.is_ne(U32.and(h0, Mc.F.build()), 0) == False{} : Bool}) ->
  {Hp.V.counted(Cr.Cir.Cells.set(m, n, v), n) == True{} : Bool}:
  +m2 = Cr.Cir.Cells.set(m, n, v)
  +efd0 = Equal.trans(U32, Hp.Fd(0n, m2, n), Cr.Cir.Cell.get(0n, v), h0,
    Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, n), v, Wk.wk.cells_get_set_same(m, n, v)), e0)
  +hlt = {(%Equal.sym(U32, Hp.Fd(0n, m2, n), h0, efd0) : {U32.is_lt(U32.and(_, 63), 25) == True{} : Bool}; h25) : {U32.is_lt(Hp.Tg(m2, n), 25) == True{} : Bool}}
  +efls = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.static()), U32.is_ne(U32.and(h0, Mc.F.static()), 0), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, n), h0, efd0), hst)
  +eflb = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.build()), U32.is_ne(U32.and(h0, Mc.F.build()), 0), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m2, n), h0, efd0), hbld)
  K.bool.and_i(U32.is_lt(Hp.Tg(m2, n), 25) && Bool.not(Hp.Fl(m2, n, Mc.F.static())), Bool.not(Hp.Fl(m2, n, Mc.F.build())),
    K.bool.and_i(U32.is_lt(Hp.Tg(m2, n), 25), Bool.not(Hp.Fl(m2, n, Mc.F.static())), hlt,
      K.bool.not_f(Hp.Fl(m2, n, Mc.F.static()), efls)),
    K.bool.not_f(Hp.Fl(m2, n, Mc.F.build()), eflb))

# the local v does not exist: a poison cell, then the new argument cell (known 0)
def wv.app_oob(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat,
  +q: Bk.Quan, +f: Bk.Term, +v: Nat,
  rf: Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, f),
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ca: U32, +ce: U32, +e: List<&2, A.Ag>, +ys: List<&2, A.Ag>,
  +b5: U32, +wx: U32, +b7: U32, +r8: U32, +b9: U32, +ch: U32, +u: U32, +b12: U32, +b13: U32, +b14: U32, +b15: U32, +b16: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}}) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.App{q, f, Bk.Term.Var{v}}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L),
    Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})), Wk.wk.pot(ys))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +htk: {El.Term.takes(El.Term.head(f)) == True{} : Bool},
  +hge: {Nat.is_lt(v, List.length(&2, A.Ag, e)) == False{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{},
    Mc.M.do([Mc.M.poison(6n),
      Cr.Cir.Stmt.make{5n, Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(0n)), Mc.M.c(0)), Mc.M.g(1n), Mc.M.g(6n), Mc.M.c(0)}]),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, b5, wx, b7, r8, b9, ch, u, b12, b13, b14, b15, b16]),
    I.Cells.bytes(Hp.Cx.fi(x), N), wv.K0(extra, x, cregs, rs, fs, chs, st0, N, q, f, v, e, ys), Lg.No):
  match M:
    case Cr.Cir.State{+r0, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +swc = {Cr.Cir.State{cregs, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +app = {Bk.Term.App{q, f, Bk.Term.Var{v}} : Bk.Term}
      +ag = {A.Ag{q, False{}, Bk.Term.Var{0n}} : A.Ag}
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}} : List<&2, Hp.Ch>}
      +RSI = {[tc, ca, ce, nn, 0, b5, wx, b7, r8, b9, ch, u, b12, b13, b14, b15, b16] : List<&2, U32>}
      +Ys = {Cr.Cir.State{RSI, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +P = {Cr.Cir.Cell{Mc.T.var(), 1, 0, 0} : Cr.Cir.Cell}
      +pc = R.Alloc.cell(Ys)
      +Y1 = R.Make.st(Ys, 6n, P)
      +RS1 = {[tc, ca, ce, nn, 0, b5, pc, b7, r8, b9, ch, u, b12, b13, b14, b15, b16] : List<&2, U32>}
      +HDR = Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(0n)), Mc.M.c(0))
      +MK = {Cr.Cir.Stmt.seq{Cr.Cir.Stmt.make{5n, HDR, Mc.M.g(1n), Mc.M.g(6n), Mc.M.c(0)}, Cr.Cir.Stmt.nop{}} : Cr.Cir.Stmt}
      -KK = wv.K0(extra, x, cregs, rs, fs, chs, st0, N, q, f, v, e, ys)
      -KM = {s => Lg.Tot.go(funcs, True{}, MK, s, B, KK, Lg.No) : Cr.Cir.State -> Type}
      +hroom = Wk.wk.h_room(x, swc, L, rs, fs, chs1, hs)
      +hfix = Wk.wk.h_fix(x, swc, L, rs, fs, chs1, hs)
      +eloc = Wk.wk.local_oob(e, q, v, hge)
      +ew = Equal.sym(A.AW, A.AM.walk(Hp.Cx.ds(x), app, e, ys), A.AM.walk(Hp.Cx.ds(x), f, e, Con{ag, ys}),
        WA.wa.walk_app_var_eq_f(q, f, v, Hp.Cx.ds(x), e, ys, ag, htk, eloc))
      -LA = N.Le(2n+Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(f)), Wk.wk.pot(Con{ag, ys}))), 2n+N)
      -LB = N.Le(2n+List.length(&2, U32, L), N)
      +hn_f = Wk.wk.fromT(Nat.is_le(2n+Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(f)), Wk.wk.pot(Con{ag, ys}))), 2n+N),
        Wp.wp.p1(LA, LB, wv.hn_oob(q, f, v, List.length(&2, U32, L), Wk.wk.pot(ys), Wk.wk.pot(Con{ag, ys}), N, hn, Wk.wk.pot_le2(Con{ag, ys}))))
      +hB2 = Wk.wk.fromT(Nat.is_le(2n+List.length(&2, U32, L), N),
        Wp.wp.p2(LA, LB, wv.hn_oob(q, f, v, List.length(&2, U32, L), Wk.wk.pot(ys), Wk.wk.pot(Con{ag, ys}), N, hn, Wk.wk.pot_le2(Con{ag, ys}))))
      +hB1 = Wk.wk.fromT(Nat.is_le(1n+List.length(&2, U32, L), N),
        N.weaken(1n+List.length(&2, U32, L), N, N.toLe(2n+List.length(&2, U32, L), N, hB2)))
      +hle1 = Wk.wk.make_st_next_le(x, Ys, cregs, 6n, P, hfix)
      +hag1 = Wp.wp.p2({Hp.Agree(L, cy, Lg.St.cells(Y1)) == True{} : Bool}, {I.ImgOK.agree(x, cy, Lg.St.cells(Y1)) == True{} : Bool},
        Wk.wk.agree_make_in(x, Ys, cregs, L, 6n, P, hroom))
      -IMT = {Hp.V.img(x, Lg.St.cells(Y1), tc) == True{} : Bool}
      -ATT = {Hp.V.is(Hp.V.at(x, Y1, tc, 0n), app) == True{} : Bool}
      -WNT = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y1)), Lg.St.cells(Y1), tc), x) == True{} : Bool}
      +himg1 = Wp.wp.p1(IMT, ATT & WNT, Wk.wk.img_keep(x, Ys, Y1, tc, app, h307, himg, hat, hwin, hag1, hle1))
      +hat1 = Wp.wp.p1(ATT, WNT, Wp.wp.p2(IMT, ATT & WNT, Wk.wk.img_keep(x, Ys, Y1, tc, app, h307, himg, hat, hwin, hag1, hle1)))
      +hwin1 = Wp.wp.p2(ATT, WNT, Wp.wp.p2(IMT, ATT & WNT, Wk.wk.img_keep(x, Ys, Y1, tc, app, h307, himg, hat, hwin, hag1, hle1)))
      +hw1 = Wk.wk.hw_make_in(x, Ys, cregs, L, 6n, P, hroom)
      +hhw1 = Wk.wk.hw_trans(st0, Ys, Y1, Hp.Cx.fi(x), N, 1n+List.length(&2, U32, L), N, hhw, hw1, N.le_refl(N),
        N.toLe(1n+List.length(&2, U32, L), N, hB1))
      +hst1 = Wk.wk.nat_le_trans(R.Stat(Y1), R.Stat(Ys), R.Stat(st0), Wk.wk.stat_make_in(x, Ys, cregs, 6n, P, hfix, {==}), hst)
      +hfx1 = Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y1), Lg.St.fixed(Ys), Lg.St.fixed(st0), Wk.wk.make_st_fixed(Ys, 6n, P), hfx)
      +hout1 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(Y1), Lg.St.out(Ys), Lg.St.out(st0), Wk.wk.make_st_out(Ys, 6n, P), hout)
      +houtn1 = Equal.trans(U32, Lg.St.outn(Y1), Lg.St.outn(Ys), Lg.St.outn(st0), Wk.wk.make_st_outn(Ys, 6n, P), houtn)
      +eY1 = Wp.wp.state_of_regs(Y1, RS1, Wp.wp.regs_make(Ys, 6n, P))
      +hic0 = Wk.wk.hic(x, Ys, cregs, L, rs, fs, chs1, tc, hs, himg)
      +hctc = Wp.wp.cell_wr(Y1, RS1, tc, Wp.wp.is_cell_mk(Ys, 6n, P, tc, hle1, hic0))
      +hqn1 = Wk.wk.u32_eq_ok(Hp.Qn(Lg.St.cells(Y1), tc), Mc.Img.quan(q),
        Wk.wk.chk_q(x, Lg.St.cells(Y1), tc, 0n, app,
          Hp.view.chk(U32.to_nat(Lg.St.next(Y1)), x, Lg.St.cells(Y1), tc, 0n, app, Wk.wk.v_is_some(Hp.V.at(x, Y1, tc, 0n), app, hat1))))
      +hqn = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(Wk.wk.with_regs(Y1, RS1)), Lg.St.cells(Y1), Wk.wk.with_regs_cells(Y1, RS1)) : {Hp.Qn(_, tc) == Mc.Img.quan(q) : U32}; hqn1) :
        {Hp.Qn(Lg.St.cells(Wk.wk.with_regs(Y1, RS1)), tc) == Mc.Img.quan(q) : U32}}
      +hhdr = wv.hdr_oob(Wk.wk.with_regs(Y1, RS1), q, Bk.Term.Var{0n}, tc, Wk.wk.wr_g(True{}, Y1, RS1, 0n), hctc, hqn)
      +hnpos = N.le_trans(1n, U32.to_nat(ny), U32.to_nat(Lg.St.next(R.Make.st(swc, Mc.R.dx(), P))),
        Wk.wk.h_next_pos(x, swc, L, rs, fs, chs1, hs),
        Z.le.of(ny, Lg.St.next(R.Make.st(swc, Mc.R.dx(), P)), Wk.wk.make_st_next_le(x, swc, cregs, Mc.R.dx(), P, hfix)))
      +hcellP = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(swc, Mc.R.dx(), P)), pc),
        Cr.Cir.Cells.get(Cr.Cir.Cells.set(cy, pc, P), pc), P,
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, pc), Lg.St.cells(R.Make.st(swc, Mc.R.dx(), P)),
          Cr.Cir.Cells.set(cy, pc, P), Wk.wk.make_st_cells(swc, Mc.R.dx(), P)),
        Wk.wk.cells_get_set_same(cy, pc, P))
      +hnz = wv.alloc_nz(x, Ys, cregs, L, rs, fs, chs1, hs)
      +hnode = Wk.wk.node_poison(x, R.Make.st(swc, Mc.R.dx(), P), pc, hnz, hnpos, hcellP)
      +hcnt = wv.counted_set_hdr(cy, pc, P, 0, {==}, {==}, {==}, {==})
      +hcP = K.bool.and_i(U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(cy, pc, P), pc),
        R.Node.ok(x, R.Make.st(swc, Mc.R.dx(), P), pc, [], Bk.Term.Var{0n}),
        K.bool.and_i(U32.is_eq(1, 1), Hp.V.counted(Cr.Cir.Cells.set(cy, pc, P), pc), {==}, hcnt), hnode)
      tm = Wk.wk.make4_in(funcs, True{}, x, Ys, cregs, L, 6n, Mc.M.c(Mc.T.var()), Mc.M.c(1), Mc.M.c(0), Mc.M.c(0),
        Mc.T.var(), 1, 0, 0, KM, hroom, {==}, {==}, {==}, {==}, {==},
        hcap => (
          +hsP = Wk.wk.h_node_in(x, Ys, cregs, L, [], rs, fs, chs1, 6n, P, Bk.Term.Var{0n}, hs, hcap, hcP)
          t = wv.arg_tail(extra, x, cregs, rs, fs, chs, st0, N, q, f, v, rf, ag, e, ys, ew, HDR,
            Y1, Con{pc, L}, tc, ca, ce, pc, b5, b7, r8, b9, ch, u, b12, b13, b14, b15, b16,
            hhdr, hsP, h307, himg1, hat1, hwin1, hB2, hn_f, hhw1, hst1, hfx1, hout1, houtn1)
          Wp.wp.tot_coerce(funcs, True{}, MK, Y1, Wk.wk.with_regs(Y1, RS1), B, KK, Lg.No,
            Equal.sym(Cr.Cir.State, Wk.wk.with_regs(Y1, RS1), Y1, eY1), t)))
      tm2 = Lg.tot.wk.go(funcs, True{}, Mc.M.poison(6n), Ys,
        I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), B, KM, KM,
        Lg.No, Lg.No, Wp.wp.bytes_le(Hp.Cx.fi(x), 1n+List.length(&2, U32, L), N, hB1), y => qq => qq, k0 => y => hh => hh, tm)
      Lg.tot.seq.go(funcs, True{}, Mc.M.poison(6n), MK, Ys, B, KK, Lg.No, tm2)

# the statements of the variable branch of Fn.walk.app
def wv.s_in() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(12n, Mc.M.g(2n)), Mc.M.nth_in(11n, 12n), Mc.M.set(6n, Mc.M.f(2n, Mc.M.g(12n))), Mc.M.inc(6n),
    Cr.Cir.Stmt.make{5n, Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(0n)), Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.known()))),
      Mc.M.g(1n), Mc.M.g(6n), Mc.M.c(0)}])

def wv.s_oob() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.poison(6n),
    Cr.Cir.Stmt.make{5n, Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(0n)), Mc.M.c(0)), Mc.M.g(1n), Mc.M.g(6n), Mc.M.c(0)}])

def wv.s_k0() -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{1n, Mc.M.g(5n)}, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{0n, Mc.M.f(2n, Mc.M.g(0n))}, Cr.Cir.Stmt.nop{}}}

def wv.s_ifB() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.lt(Mc.M.g(11n), Mc.M.g(3n)), wv.s_in(), wv.s_oob())

def wv.s_else8() -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.seq{Mc.M.set(11n, Mc.M.f(2n, Mc.M.g(6n))), Cr.Cir.Stmt.seq{wv.s_ifB(), wv.s_k0()}}

def wv.s_if8() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.not(Mc.M.g(8n)), Mc.M.set(4n, Mc.M.c(1)), wv.s_else8())

def wv.s_rest8() -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.seq{Mc.M.set(8n, Mc.M.takes(Mc.M.tag(Mc.M.g(10n)))), Cr.Cir.Stmt.seq{wv.s_if8(), Cr.Cir.Stmt.nop{}}}

# from set 8 (takes of the head of f) to the end of the case
def wv.body8(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat,
  +q: Bk.Quan, +f: Bk.Term, +v: Nat,
  rf: Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, f),
  +hb64: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ca: U32, +ce: U32, +e: List<&2, A.Ag>, +ys: List<&2, A.Ag>,
  +b5: U32, +wx: U32, +b7: U32, +b8: U32, +b9: U32, +ch: U32, +b11: U32, +b12: U32, +b13: U32, +b14: U32, +b15: U32, +b16: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}}) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.App{q, f, Bk.Term.Var{v}}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L),
    Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})), Wk.wk.pot(ys))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +himg_wx: {Hp.V.img(x, Lg.St.cells(M), wx) == True{} : Bool},
  +et_wx: {Hp.V.at(x, M, wx, 0n) == Some{Bk.Term.Var{v}} : Maybe<&2, Bk.Term>},
  +hcell_wx: {Lg.St.is_cell(M, wx) == True{} : Bool},
  +hcell_ch: {Lg.St.is_cell(M, ch) == True{} : Bool},
  +htgof: {Hp.V.tag.of(Hp.Tg(Lg.St.cells(M), ch)) == Hp.V.tag(El.Term.head(f)) : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wv.s_rest8(),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, b5, wx, b7, b8, b9, ch, b11, b12, b13, b14, b15, b16]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s, I.Cells.bytes(Hp.Cx.fi(x), N),
      s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.App{q, f, Bk.Term.Var{v}}, e, ys), s2), Lg.No), Lg.No):
  +funcs = R.Funcs(extra)
  +B = I.Cells.bytes(Hp.Cx.fi(x), N)
  +n = List.length(&2, A.Ag, e)
  +nn = U32.from_nat(n)
  +sub = {Bk.Term.App{q, f, Bk.Term.Var{v}} : Bk.Term}
  -Qgoal = {s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), sub, e, ys), s2) : Cr.Cir.State -> Type}
  -KL = {s => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s, B, s2 => Qgoal(s2), Lg.No) : Cr.Cir.State -> Type}
  +RS4 = {[tc, ca, ce, nn, 0, b5, wx, b7, b8, b9, ch, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
  +S4 = Wk.wk.with_regs(M, RS4)
  +he_tk = WA.wa.eval_takes_tagof(M, RS4, 10n, ch, El.Term.head(f), {==}, WA.wa.cell_wr(M, RS4, ch, hcell_ch), htgof)
  K.bool.case(El.Term.takes(El.Term.head(f)), Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, f) -> Lg.Tot.go(funcs, True{}, wv.s_rest8(), S4, B, KL, Lg.No),
    ht => rf => (
      +RS6 = {[tc, ca, ce, nn, 0, b5, wx, b7, 1, b9, ch, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
      +S6 = Wk.wk.with_regs(M, RS6)
      +u = Hp.Fd(2n, Lg.St.cells(M), wx)
      +RS8 = {[tc, ca, ce, nn, 0, b5, wx, b7, 1, b9, ch, u, b12, b13, b14, b15, b16] : List<&2, U32>}
      +S8 = Wk.wk.with_regs(M, RS8)
      +he_f = WA.wa.f_eval(M, RS6, 2n, 6n, wx, {==}, WA.wa.cell_wr(M, RS6, wx, hcell_wx))
      +ec = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, wx), Lg.St.cells(S6), Lg.St.cells(M), Wk.wk.with_regs_cells(M, RS6))
      +he_u = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(6n)), S6),
        Some{Hp.Fd(2n, Lg.St.cells(S6), wx)}, Some{u}, he_f,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(2n, Lg.St.cells(S6), wx), u, ec))
      +eun = WA.wa.var_idx_eq(U32.to_nat(Lg.St.next(M)), x, Lg.St.cells(M), wx, v, himg_wx, et_wx)
      +eu = Equal.trans(U32, U32.from_nat(v), U32.from_nat(U32.to_nat(u)), u,
        Equal.cong(Nat, U32, z => U32.from_nat(z), v, U32.to_nat(u), Equal.sym(Nat, U32.to_nat(u), v, eun)),
        WA.wa.from_nat_of_to_nat(u))
      +hle = Wk.wk.chs_len_le_nx(x, Wk.wk.with_regs(M, cregs), L, rs, fs, Con{Hp.Ch{ca, ys}, chs}, ce, e, hs)
      +hlteq = WA.wa.var_lt_eq(u, v, n, Lg.St.next(Wk.wk.with_regs(M, cregs)), eun, hle)
      +he_lt = Wk.wk.eval_op(True{}, Cr.Cir.Op.lt_u{}, Mc.M.g(11n), Mc.M.g(3n), S8, u, nn,
        WA.wa.g_eval(M, RS8, 11n, u, {==}), WA.wa.g_eval(M, RS8, 3n, nn, {==}))
      +he_lt2 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.lt(Mc.M.g(11n), Mc.M.g(3n)), S8),
        Some{Bool.to_u32(U32.is_lt(u, nn))}, Some{Bool.to_u32(Nat.is_lt(v, n))}, he_lt,
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_lt(u, nn), Nat.is_lt(v, n), hlteq))
      -KK = wv.K0(extra, x, cregs, rs, fs, chs, st0, N, q, f, v, e, ys)
      t_ifB = K.bool.case(Nat.is_lt(v, n), Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, f) -> Lg.Tot.go(funcs, True{}, wv.s_ifB(), S8, B, KK, Lg.No),
        hlt => rf => Wk.wk.tot_if_t(funcs, True{}, Mc.M.lt(Mc.M.g(11n), Mc.M.g(3n)), wv.s_in(), wv.s_oob(), S8, B, KK, Lg.No, 1,
          Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.lt(Mc.M.g(11n), Mc.M.g(3n)), S8),
            Some{Bool.to_u32(Nat.is_lt(v, n))}, Some{1}, he_lt2,
            Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, Nat.is_lt(v, n), True{}, hlt)), {==},
          wv.app_in(extra, x, cregs, rs, fs, chs, st0, N, q, f, v, rf, hb64, M, L, tc, ca, ce, e, ys,
            b5, wx, b7, 1, b9, ch, u, b12, b13, b14, b15, b16, hs, h307, himg, hat, hwin,
            WA.wa.len_succ_le_N(q, f, v, L, ys, N, hn), hn, hhw, hst, hfx, hout, houtn, ht, eu, hlt)),
        hge => rf => Wk.wk.tot_if_f(funcs, True{}, Mc.M.lt(Mc.M.g(11n), Mc.M.g(3n)), wv.s_in(), wv.s_oob(), S8, B, KK, Lg.No, 0,
          Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.lt(Mc.M.g(11n), Mc.M.g(3n)), S8),
            Some{Bool.to_u32(Nat.is_lt(v, n))}, Some{0}, he_lt2,
            Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, Nat.is_lt(v, n), False{}, hge)), {==},
          wv.app_oob(extra, x, cregs, rs, fs, chs, st0, N, q, f, v, rf, M, L, tc, ca, ce, e, ys,
            b5, wx, b7, 1, b9, ch, u, b12, b13, b14, b15, b16, hs, h307, himg, hat, hwin,
            hn, hhw, hst, hfx, hout, houtn, ht, hge)))(rf)
      t11 = Lg.tot.seq.go(funcs, True{}, wv.s_ifB(), wv.s_k0(), S8, B, KL, Lg.No, t_ifB)
      t_else = Wk.wk.set_wr(funcs, True{}, 11n, Mc.M.f(2n, Mc.M.g(6n)), Cr.Cir.Stmt.seq{wv.s_ifB(), wv.s_k0()},
        M, RS6, B, KL, u, he_u, {==}, t11)
      +hnot = {Wk.wk.eval_eqz(True{}, Mc.M.g(8n), S6, 1, WA.wa.g_eval(M, RS6, 8n, 1, {==})) :
        {Cr.Cir.eval.in(True{}, Mc.M.not(Mc.M.g(8n)), S6) == Some{0} : Maybe<&2, U32>}}
      t_if = Wk.wk.tot_if_f(funcs, True{}, Mc.M.not(Mc.M.g(8n)), Mc.M.set(4n, Mc.M.c(1)), wv.s_else8(), S6, B, KL, Lg.No,
        0, hnot, {==}, t_else)
      t_n = WA.wa.tot_seq_nop(funcs, True{}, wv.s_if8(), S6, B, KL, Lg.No, t_if)
      +he1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.takes(Mc.M.tag(Mc.M.g(10n))), S4),
        Some{Bool.to_u32(El.Term.takes(El.Term.head(f)))}, Some{1}, he_tk,
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, El.Term.takes(El.Term.head(f)), True{}, ht))
      Wk.wk.set_wr(funcs, True{}, 8n, Mc.M.takes(Mc.M.tag(Mc.M.g(10n))), Cr.Cir.Stmt.seq{wv.s_if8(), Cr.Cir.Stmt.nop{}},
        M, RS4, B, KL, 1, he1, {==}, t_n)),
    hf => rf => (
      +RS6 = {[tc, ca, ce, nn, 0, b5, wx, b7, 0, b9, ch, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
      +S6 = Wk.wk.with_regs(M, RS6)
      +RS7 = {[tc, ca, ce, nn, 1, b5, wx, b7, 0, b9, ch, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
      +S7 = Wk.wk.with_regs(M, RS7)
      +sc_fin = {[b5, wx, b7, 0, b9, ch, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
      +hL = Wk.wk.le_of_hn(List.length(&2, U32, L), Pg.Term.size(sub), Wk.wk.pot(ys), N, hn, Wk.wk.size_pos(sub))
      +hres = Wk.wk.res_leaf(x, M, RS7, tc, sub, e, ys, {==}, {==}, himg, hat, hwin)
      q2l = WA.wa.fin_loop(funcs, x, M, B, cregs, rs, fs, chs, st0, N, A.AW.leaf{sub, e, ys}, L, tc, ce, e, ca, ys, sc_fin,
        hs, {==}, hL, hhw, hst, hfx, hout, houtn, hres)
      q2 = WA.wa.tot_q_w(funcs, True{}, Wk.wk.floop(), S7, B,
        {w => s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, w, s2) : A.AW -> Cr.Cir.State -> Type}, Lg.No,
        A.AW.leaf{sub, e, ys}, A.AM.walk(Hp.Cx.ds(x), sub, e, ys),
        Equal.sym(A.AW, A.AM.walk(Hp.Cx.ds(x), sub, e, ys), A.AW.leaf{sub, e, ys},
          WA.wa.walk_app_var_eq_leaf(q, f, v, Hp.Cx.ds(x), e, ys, hf)), q2l)
      +E7 = Equal.trans(Cr.Cir.State, Lg.St.set(S6, 4n, 1), Wk.wk.with_regs(M, List.set(&2, U32, RS6, 4n, 1)), S7,
        Wk.wk.with_regs_set_eq(M, RS6, 4n, 1),
        Equal.cong(List<&2, U32>, Cr.Cir.State, z => Wk.wk.with_regs(M, z), List.set(&2, U32, RS6, 4n, 1), RS7, {==}))
      q4 = WA.wa.tot_coerce(funcs, True{}, Wk.wk.floop(), Lg.St.set(S6, 4n, 1), S7, B, s2 => Qgoal(s2), Lg.No, E7, q2)
      t4 = WA.wa.tot_set_at(funcs, S6, B, KL, 4n, Mc.M.c(1), 1, {==}, WA.wa.wr_lt(M, RS6, 4n, {==}), q4)
      +hnot = {Wk.wk.eval_eqz(True{}, Mc.M.g(8n), S6, 0, WA.wa.g_eval(M, RS6, 8n, 0, {==})) :
        {Cr.Cir.eval.in(True{}, Mc.M.not(Mc.M.g(8n)), S6) == Some{1} : Maybe<&2, U32>}}
      t_if = Wk.wk.tot_if_t(funcs, True{}, Mc.M.not(Mc.M.g(8n)), Mc.M.set(4n, Mc.M.c(1)), wv.s_else8(), S6, B, KL, Lg.No,
        1, hnot, {==}, t4)
      t_n = WA.wa.tot_seq_nop(funcs, True{}, wv.s_if8(), S6, B, KL, Lg.No, t_if)
      +he0 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.takes(Mc.M.tag(Mc.M.g(10n))), S4),
        Some{Bool.to_u32(El.Term.takes(El.Term.head(f)))}, Some{0}, he_tk,
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, El.Term.takes(El.Term.head(f)), False{}, hf))
      Wk.wk.set_wr(funcs, True{}, 8n, Mc.M.takes(Mc.M.tag(Mc.M.g(10n))), Cr.Cir.Stmt.seq{wv.s_if8(), Cr.Cir.Stmt.nop{}},
        M, RS4, B, KL, 0, he0, {==}, t_n)))(rf)

# the App case with a variable argument
def wv.app_var(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat,
  +q: Bk.Quan, +f: Bk.Term, +v: Nat,
  rf: Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, f),
  +hb64: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool}) ->
  Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.App{q, f, Bk.Term.Var{v}}):
  Mrec => L => tc => ce => e => ca => ys => sc => hsR => hsc => himg => hat => hwin => hnR => hhw => hst => hfx => hout => houtn =>
  Wk.wk.sc12(sc, s =>
      Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(),
        Wk.wk.with_regs(Mrec, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, s)),
        I.Cells.bytes(Hp.Cx.fi(x), N),
        s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.App{q, f, Bk.Term.Var{v}}, e, ys), s2), Lg.No),
    hsc,
    b5 => b6 => b7 => b8 => b9 => b10 => b11 => b12 => b13 => b14 => b15 => b16 => (
      +funcs = R.Funcs(extra)
      +n = List.length(&2, A.Ag, e)
      +nn = U32.from_nat(n)
      +ax = {Bk.Term.Var{v} : Bk.Term}
      +sub = {Bk.Term.App{q, f, Bk.Term.Var{v}} : Bk.Term}
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +cm = Lg.St.cells(Mrec)
      +chs_old = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}} : List<&2, Hp.Ch>}
      +h307 = Wk.wk.imgok_im_ge(x, Lg.St.cells(Mrec), WA.wa.imgok_M(x, Mrec, cregs, L, rs, fs, chs_old, hsR))
      +htg_M = Wk.wk.tag_of(x, Mrec, tc, sub, 8, {==}, hat, {==})
      +hbit2 = {(%Equal.sym(U32, Hp.Tg(cm, tc), 8, htg_M) :
          {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(cm, tc)), 2)) == False{} : Bool}}
      +hbit1 = {(%Equal.sym(U32, Hp.Tg(cm, tc), 8, htg_M) :
          {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(cm, tc)), 1)) == False{} : Bool}}
      +hncon = {(%Equal.sym(U32, Hp.Tg(cm, tc), 8, htg_M) :
          {U32.is_eq(_, Mc.T.con()) == False{} : Bool}; {==}) :
        {U32.is_eq(Hp.Tg(cm, tc), Mc.T.con()) == False{} : Bool}}
      +hnaux = {(%Equal.sym(U32, Hp.Tg(cm, tc), 8, htg_M) :
          {Hp.V.has_aux(_) == False{} : Bool}; {==}) :
        {Hp.V.has_aux(Hp.Tg(cm, tc)) == False{} : Bool}}
      +hcell_tc = Wk.wk.hic(x, Mrec, cregs, L, rs, fs, chs_old, tc, hsR, himg)
      +wx = Hp.Fd(3n, cm, tc)
      +tcf = Hp.Fd(2n, cm, tc)
      -IW = {Hp.V.img(x, cm, wx) == True{} : Bool}
      -AW = {Hp.V.is(Hp.V.at(x, Mrec, wx, 0n), ax) == True{} : Bool}
      -WW = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Mrec)), cm, wx), x) == True{} : Bool}
      -IF = {Hp.V.img(x, cm, tcf) == True{} : Bool}
      -AF = {Hp.V.is(Hp.V.at(x, Mrec, tcf, 0n), f) == True{} : Bool}
      -WF = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Mrec)), cm, tcf), x) == True{} : Bool}
      +himg_wx = Wp.wp.p1(IW, AW & WW, Wk.wk.img_child_3(x, Mrec, tc, sub, ax, h307, himg, hat, hwin, hbit2, hncon, hnaux, {==}))
      +eat_wx = Wp.wp.p1(AW, WW, Wp.wp.p2(IW, AW & WW, Wk.wk.img_child_3(x, Mrec, tc, sub, ax, h307, himg, hat, hwin, hbit2, hncon, hnaux, {==})))
      +himg_f = Wp.wp.p1(IF, AF & WF, Wk.wk.img_child_2(x, Mrec, tc, sub, f, h307, himg, hat, hwin, hbit1, hncon, {==}))
      +hat_f = Wp.wp.p1(AF, WF, Wp.wp.p2(IF, AF & WF, Wk.wk.img_child_2(x, Mrec, tc, sub, f, h307, himg, hat, hwin, hbit1, hncon, {==})))
      +hwin_f = Wp.wp.p2(AF, WF, Wp.wp.p2(IF, AF & WF, Wk.wk.img_child_2(x, Mrec, tc, sub, f, h307, himg, hat, hwin, hbit1, hncon, {==})))
      +hcell_wx = Wk.wk.hic(x, Mrec, cregs, L, rs, fs, chs_old, wx, hsR, himg_wx)
      +et_wx = Wk.wk.v_is_some(Hp.V.at(x, Mrec, wx, 0n), ax, eat_wx)
      +htagof = Hp.view.tag(U32.to_nat(Lg.St.next(Mrec)), x, cm, wx, 0n, ax, et_wx)
      +raw0 = Wk.wk.v_tag_of_eq(Hp.Tg(cm, wx), 0, {==}, htagof)
      +RS0 = {[tc, ca, ce, nn, 0, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
      +S0 = Wk.wk.with_regs(Mrec, RS0)
      +RS1 = {[tc, ca, ce, nn, 0, b5, wx, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
      +S1 = Wk.wk.with_regs(Mrec, RS1)
      +RS3 = {[tc, ca, ce, nn, 0, b5, wx, b7, b8, b9, tcf, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
      +S3 = Wk.wk.with_regs(Mrec, RS3)
      -Qgoal = {s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), sub, e, ys), s2) : Cr.Cir.State -> Type}
      -KL = {s => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s, B, s2 => Qgoal(s2), Lg.No) : Cr.Cir.State -> Type}
      -Qw = {s => Lg.Tot.go(funcs, True{}, wv.s_rest8(), s, B, KL, Lg.No) : Cr.Cir.State -> Type}
      +he_f3 = WA.wa.f_eval(Mrec, RS0, 3n, 0n, tc, {==}, WA.wa.cell_wr(Mrec, RS0, tc, hcell_tc))
      +ec_f3 = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(3n, z, tc), Lg.St.cells(S0), cm, Wk.wk.with_regs_cells(Mrec, RS0))
      +he_wx = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(3n, Mc.M.g(0n)), S0),
        Some{Hp.Fd(3n, Lg.St.cells(S0), tc)}, Some{wx}, he_f3,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(3n, Lg.St.cells(S0), tc), wx, ec_f3))
      +he_f2 = WA.wa.f_eval(Mrec, RS1, 2n, 0n, tc, {==}, WA.wa.cell_wr(Mrec, RS1, tc, hcell_tc))
      +ec_f2 = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, tc), Lg.St.cells(S1), cm, Wk.wk.with_regs_cells(Mrec, RS1))
      +he_tcf = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(0n)), S1),
        Some{Hp.Fd(2n, Lg.St.cells(S1), tc)}, Some{tcf}, he_f2,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(2n, Lg.St.cells(S1), tc), tcf, ec_f2))
      +E1 = Equal.trans(Cr.Cir.State, Lg.St.set(S0, 6n, wx),
        Wk.wk.with_regs(Mrec, List.set(&2, U32, RS0, 6n, wx)), S1,
        Wk.wk.with_regs_set_eq(Mrec, RS0, 6n, wx),
        Equal.cong(List<&2, U32>, Cr.Cir.State, z => Wk.wk.with_regs(Mrec, z),
          List.set(&2, U32, RS0, 6n, wx), RS1, {==}))
      +htg_wx_S1 = Equal.trans(U32, Hp.Tg(Lg.St.cells(S1), wx), Hp.Tg(cm, wx), 0,
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Tg(z, wx), Lg.St.cells(S1), cm, Wk.wk.with_regs_cells(Mrec, RS1)), raw0)
      +htg6 = WA.wa.tag_eval(Mrec, RS1, 6n, wx, 0, {==}, WA.wa.cell_wr(Mrec, RS1, wx, hcell_wx), htg_wx_S1)
      +he_ne = {Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.tag(Mc.M.g(6n)), Mc.M.c(Mc.T.var()), S1, 0, Mc.T.var(), htg6, {==}) :
        {Cr.Cir.eval.in(True{}, Mc.M.ne(Mc.M.tag(Mc.M.g(6n)), Mc.M.c(Mc.T.var())), S1) == Some{0} : Maybe<&2, U32>}}
      +WHILE = Mc.M.while(Mc.M.eq(Mc.M.tag(Mc.M.g(10n)), Mc.M.c(Mc.T.app())), Mc.M.set(10n, Mc.M.f(2n, Mc.M.g(10n))))
      t_w = WA.wa.walk_head(extra, f, x, Mrec, cregs, RS3, {==}, L, rs, fs, chs_old, tcf, {==}, Qw, B,
        hsR, himg_f, hat_f, hwin_f,
        ch => hget => himg_ch => hat_ch => hwin_ch =>
          wv.body8(extra, x, cregs, rs, fs, chs, st0, N, q, f, v, rf, hb64, Mrec, L, tc, ca, ce, e, ys,
            b5, wx, b7, b8, b9, ch, b11, b12, b13, b14, b15, b16, hsR, h307, himg, hat, hwin, hnR, hhw, hst, hfx, hout, houtn,
            himg_wx, et_wx, hcell_wx, Wk.wk.hic(x, Mrec, cregs, L, rs, fs, chs_old, ch, hsR, himg_ch),
            Hp.view.tag(U32.to_nat(Lg.St.next(Mrec)), x, cm, ch, 0n, El.Term.head(f),
              Wk.wk.v_is_some(Hp.V.at(x, Mrec, ch, 0n), El.Term.head(f), hat_ch))))
      t_ws = Lg.tot.seq.go(funcs, True{}, WHILE, wv.s_rest8(), S3, B, KL, Lg.No, t_w)
      +INNER = {Cr.Cir.Stmt.seq{Mc.M.set(10n, Mc.M.f(2n, Mc.M.g(0n))), Cr.Cir.Stmt.seq{WHILE, wv.s_rest8()}} : Cr.Cir.Stmt}
      t_inner = Wk.wk.set_wr(funcs, True{}, 10n, Mc.M.f(2n, Mc.M.g(0n)), Cr.Cir.Stmt.seq{WHILE, wv.s_rest8()},
        Mrec, RS1, B, KL, tcf, he_tcf, {==}, t_ws)
      +restIf = Mc.M.if(Mc.M.ne(Mc.M.tag(Mc.M.g(6n)), Mc.M.c(Mc.T.var())), Mc.M.set(4n, Mc.M.c(1)), INNER)
      t_if = Wk.wk.tot_if_f(funcs, True{}, Mc.M.ne(Mc.M.tag(Mc.M.g(6n)), Mc.M.c(Mc.T.var())), Mc.M.set(4n, Mc.M.c(1)), INNER,
        S1, B, KL, Lg.No, 0, he_ne, {==}, t_inner)
      t_rest = WA.wa.tot_seq_nop(funcs, True{}, restIf, S1, B, KL, Lg.No, t_if)
      +restStmt : Cr.Cir.Stmt = Cr.Cir.Stmt.seq{restIf, Cr.Cir.Stmt.nop{}}
      restAtSet = WA.wa.tot_coerce(funcs, True{}, restStmt, Lg.St.set(S0, 6n, wx), S1, B, KL, Lg.No, E1, t_rest)
      t_body = Wk.wk.tot_set_seq(funcs, True{}, 6n, Mc.M.f(3n, Mc.M.g(0n)),
        restStmt, S0, B, KL, Lg.No, wx, he_wx, WA.wa.wr_lt(Mrec, RS0, 6n, {==}), restAtSet)
      +hpick : {Wk.wk.switch_pick(Wk.wk.cases(), Wk.wk.leaf(),
          Cr.Cir.br_table.target(9n, U32.sub(8, 7), 0n)) == Mc.Fn.walk.app() : Cr.Cir.Stmt} = {==}
      +hpk2 : {Mc.Fn.walk.app() == Cr.Cir.Stmt.seq{Mc.M.set(6n, Mc.M.f(3n, Mc.M.g(0n))), restStmt} : Cr.Cir.Stmt} = {==}
      t_sw = {(%Equal.sym(Cr.Cir.Stmt, Wk.wk.switch_pick(Wk.wk.cases(), Wk.wk.leaf(),
            Cr.Cir.br_table.target(9n, U32.sub(8, 7), 0n)), Cr.Cir.Stmt.seq{Mc.M.set(6n, Mc.M.f(3n, Mc.M.g(0n))), restStmt},
            Equal.trans(Cr.Cir.Stmt, Wk.wk.switch_pick(Wk.wk.cases(), Wk.wk.leaf(),
            Cr.Cir.br_table.target(9n, U32.sub(8, 7), 0n)), Mc.Fn.walk.app(),
            Cr.Cir.Stmt.seq{Mc.M.set(6n, Mc.M.f(3n, Mc.M.g(0n))), restStmt}, hpick, hpk2)) :
          Lg.Tot.go(funcs, True{},
            Wk.wk.switch_pick(Wk.wk.cases(), Wk.wk.leaf(), Cr.Cir.br_table.target(9n, U32.sub(8, 7), 0n)),
            S0, B, KL, Lg.No); t_body) :
        Lg.Tot.go(funcs, True{},
          Wk.wk.switch_pick(Wk.wk.cases(), Wk.wk.leaf(), Cr.Cir.br_table.target(9n, U32.sub(8, 7), 0n)),
          S0, B, KL, Lg.No)}
      Wk.wk.loop_step(funcs, Mrec, RS0, B, s2 => Qgoal(s2), tc, 8,
        {==}, {==}, hcell_tc, htg_M, t_sw)))

# the App case: a variable argument (wv.app_var), or any other (Wa.walk_app_leaf)
def wv.walk_app(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +q: Bk.Quan, +f: Bk.Term, ax: Bk.Term,
  +hb64: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.App{q, f, ax})) ->
  Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.App{q, f, ax}):
  match ax:
    case Bk.Term.Var{+v}:
      wv.app_var(extra, x, cregs, rs, fs, chs, st0, N, q, f, v,
        ih(f, Wk.wk.nat_lt_of_le_succ(Pg.Term.size(f), 1n+Nat.add(Pg.Term.size(f), Pg.Term.size(Bk.Term.Var{v})),
          N.add_mono(1n, 1n, Pg.Term.size(f), Nat.add(Pg.Term.size(f), Pg.Term.size(Bk.Term.Var{v})),
            N.le_refl(1n), N.le_add_r(Pg.Term.size(f), Pg.Term.size(Bk.Term.Var{v}))))), hb64)
    case Bk.Term.Ref{+a0}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.Ref{a0}, {==}, e => ys => {==}, ih)
    case Bk.Term.Ann{+a0, +a1}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.Ann{a0, a1}, {==}, e => ys => {==}, ih)
    case Bk.Term.Let{+a0, +a1, +a2}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.Let{a0, a1, a2}, {==}, e => ys => {==}, ih)
    case Bk.Term.Typ{+a0}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.Typ{a0}, {==}, e => ys => {==}, ih)
    case Bk.Term.Min{+a0, +a1}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.Min{a0, a1}, {==}, e => ys => {==}, ih)
    case Bk.Term.All{+a0, +a1, +a2}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.All{a0, a1, a2}, {==}, e => ys => {==}, ih)
    case Bk.Term.Lam{+a0, +a1}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.Lam{a0, a1}, {==}, e => ys => {==}, ih)
    case Bk.Term.App{+a0, +a1, +a2}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.App{a0, a1, a2}, {==}, e => ys => {==}, ih)
    case Bk.Term.Sig{+a0, +a1, +a2}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.Sig{a0, a1, a2}, {==}, e => ys => {==}, ih)
    case Bk.Term.Tup{+a0, +a1, +a2}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.Tup{a0, a1, a2}, {==}, e => ys => {==}, ih)
    case Bk.Term.Prj{+a0}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.Prj{a0}, {==}, e => ys => {==}, ih)
    case Bk.Term.Enu{+a0}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.Enu{a0}, {==}, e => ys => {==}, ih)
    case Bk.Term.Lab{+a0}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.Lab{a0}, {==}, e => ys => {==}, ih)
    case Bk.Term.Mat{+a0, +a1, +a2}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.Mat{a0, a1, a2}, {==}, e => ys => {==}, ih)
    case Bk.Term.Efq{}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.Efq{}, {==}, e => ys => {==}, ih)
    case Bk.Term.Eql{+a0, +a1, +a2}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.Eql{a0, a1, a2}, {==}, e => ys => {==}, ih)
    case Bk.Term.Rfl{}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.Rfl{}, {==}, e => ys => {==}, ih)
    case Bk.Term.Rwt{+a0, +a1, +a2}:
      WA.wa.walk_app_leaf(extra, x, cregs, rs, fs, chs, st0, N, q, f, Bk.Term.Rwt{a0, a1, a2}, {==}, e => ys => {==}, ih)
