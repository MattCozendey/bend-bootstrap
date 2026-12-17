# compiler: M.redex's call path (Mv.mv.ret.app.call, Mv.mv.ret.fun.call)
# ======================================================================
# The redex of a call: prim fast paths (M.prim1/M.prim2), the codegen dispatch
# (FN.cg_dispatch) and the generic M.call path.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_memory_bytes.bend as SB
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ../routines/spec.bend as R
import ../memory/spec.bend as Me
import ../prims/spec.bend as Pr
import ./spec.bend as Mv
import ./ev.bend as MvE
import ../header/impl.bend as HsP
import ../logic/impl.bend as LgP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC
import ../image/impl.bend as IP
import ../routines/prims.bend as RP
import ../routines/dec.bend as RD
import ../memory/impl.bend as MeP
import ../routines/copy.bend as RC
import ../routines/copy_slow.bend as RCS
import ../routines/walk_go.bend as RW
import ./ret.bend as Ret
import ./call.bend as MvC
import ./prim_paths.bend as PP
import ./cr_dpre.bend as CD
import ./cr_loop.bend as LP
import ./prim2.bend as P2
import ./call_bail.bend as CB
import ../memory/bail_live.bend as BL

# (a local def, so that chkdefs finds this file's law fills)
def cr.file() -> Unit:
  Unit{}

def cr.ret_app_to_redex(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +f: Bk.Term, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, A.AS{True{}, f, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  +hk: {Mv.Kind.is_app(kind) == True{} : Bool},
  +hs: {El.Quan.live(q) && Bool.not(k) == False{} : Bool},
  cont: @+sr: Cr.Cir.State -> @+Lr: List<&2, U32> -> @+cx: U32 -> @+cy: U32 ->
    @+hH: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} ->
    @+hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>} ->
    @+hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>} ->
    @+hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>} ->
    @+hrm: {Lg.Reg(sr, Mc.R.mode()) == Some{1} : Maybe<&2, U32>} ->
    @+hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool} ->
    @+enx: {Lg.St.next(sr) == Lg.St.next(st) : U32} ->
    @+efi: {Lg.St.first(sr) == Lg.St.first(st) : U32} ->
    @+hstat: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool} ->
    Lg.Tot.with(funcs, Mc.M.redex(), sr, bud, Q, H)) ->
  Lg.Tot.with(funcs, Mc.M.ret(), st, bud, Q, H):
  +L = Hp.V.Live(st)
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +s0 = {A.AS{True{}, f, Con{fr, fs}} : A.AS}
  +tg = A.FK.tag(kind)
  +qv = Mc.Img.quan(q)
  +cx = Lg.St.reg(st, Mc.R.focus())
  +sp = Lg.St.reg(st, Mc.R.sp())
  +m = Lg.St.cells(st)
  +cy = Hp.Fd(2n, m, sp)
  +hmod0 = MvC.cl.reg_of_mb(st, Mc.R.mode(), 1, K.bool.and_l(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, []), iv))
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, []), iv)
  +hfix = MvC.cl.h_fix(x, st, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, [], hh)
  +hn = MvC.cl.fix_nregs(x, st, hfix)
  +s4 = MvC.cl.ret_st4(st, tg, qv)
  +hH4 = MvC.cl.ret_st4_h(x, st, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, [], tg, qv, hh)
  +hn4 = MvC.cl.ret_st4_nregs(st, tg, qv, hn)
  +em4 = MvC.cl.ret_st4_cells(st, tg, qv)
  MvC.cl.top_frame_elim(x, st, L, [Hp.Rt{cx, 0n, f}], kind, q, k, a, b, fs, hh, Lg.Tot.with(funcs, Mc.M.ret(), st, bud, Q, H),
    +_ => +hcell => +_ => +_ => +ekn =>
      MvC.cl.ret_st4_regs(st, tg, qv, hn, Lg.Tot.with(funcs, Mc.M.ret(), st, bud, Q, H), +hrh4 => +hrt4 => +hrq4 =>
        +hcell4 = {(%Equal.sym(Bool, Lg.St.is_cell(s4, sp), Lg.St.is_cell(st, sp), MvC.cl.ret_st4_is_cell(st, tg, qv, sp)) : {_ == True{} : Bool}; hcell) : {Lg.St.is_cell(s4, sp) == True{} : Bool}}
        +he_sub = MvC.cl.eval_op(Cr.Cir.Op.sub{}, Mc.M.g(Mc.R.tag()), Mc.M.c(32), s4, tg, 32, hrt4, {==})
        +he_fl = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()), s4),
          Some{Bool.to_u32(Hp.Fl(Lg.St.cells(s4), sp, Mc.F.known()))}, Some{Bool.to_u32(k)},
          MvC.cl.eval_flag(Mc.M.g(Mc.R.h()), Mc.F.known(), s4, sp, hrh4, hcell4),
          Equal.trans(Maybe<&2, U32>, Some{Bool.to_u32(Hp.Fl(Lg.St.cells(s4), sp, Mc.F.known()))},
            Some{Bool.to_u32(Hp.Fl(m, sp, Mc.F.known()))}, Some{Bool.to_u32(k)},
            Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Bool.to_u32(Hp.Fl(z, sp, Mc.F.known()))}, Lg.St.cells(s4), m, em4),
            Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, Hp.Fl(m, sp, Mc.F.known()), k, ekn)))
        +he_sw = MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known())), s4,
          Bool.to_u32(U32.is_ne(qv, 0)), Bool.to_u32(U32.is_zero(Bool.to_u32(k))),
          MvC.cl.eval_op(Cr.Cir.Op.ne{}, Mc.M.g(Mc.R.q()), Mc.M.c(0), s4, qv, 0, hrq4, {==}),
          MvC.cl.eval_eqz(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()), s4, Bool.to_u32(k), he_fl))
        +hrfoc4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()), Some{cx},
          MvC.cl.ret_st4_reg_other(st, tg, qv, Mc.R.focus(), hn, {==}, {==}, {==}, {==}), Lg.reg.some(st, Mc.R.focus(), MvC.cl.reg_lt(x, st, Mc.R.focus(), hfix, {==})))
        +lt_x4 = {(%Equal.sym(Nat, Lg.St.nregs(s4), Mc.Mach.regs(), hn4) : {Nat.is_lt(Mc.R.x(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.x(), Lg.St.nregs(s4)) == True{} : Bool}}
        +s5 = Lg.St.set(s4, Mc.R.x(), cx)
        +hn5 = Equal.trans(Nat, Lg.St.nregs(s5), Lg.St.nregs(s4), Mc.Mach.regs(), Lg.nregs.set(s4, Mc.R.x(), cx), hn4)
        +lt_y5 = {(%Equal.sym(Nat, Lg.St.nregs(s5), Mc.Mach.regs(), hn5) : {Nat.is_lt(Mc.R.y(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.y(), Lg.St.nregs(s5)) == True{} : Bool}}
        +hrh5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.h()), Lg.Reg(s4, Mc.R.h()), Some{sp}, MvC.cl.reg_set_ne(s4, Mc.R.x(), cx, Mc.R.h(), lt_x4, {==}), hrh4)
        +hcell5 = {(%Equal.sym(Bool, Lg.St.is_cell(s5, sp), Lg.St.is_cell(s4, sp), MvC.cl.st_is_cell_set(s4, Mc.R.x(), cx, sp)) : {_ == True{} : Bool}; hcell4) : {Lg.St.is_cell(s5, sp) == True{} : Bool}}
        +em5 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s5), Lg.St.cells(s4), m, Lg.cells.set(s4, Mc.R.x(), cx), em4)
        +he_y5 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.h())), s5), Some{Hp.Fd(2n, Lg.St.cells(s5), sp)}, Some{cy},
          MvC.cl.eval_field(2n, Mc.M.g(Mc.R.h()), s5, sp, hrh5, hcell5),
          Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(2n, z, sp)}, Lg.St.cells(s5), m, em5))
        +s6 = Lg.St.set(s5, Mc.R.y(), cy)
        +hH6 = Hp.h.set(x, s5, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, [], Mc.R.y(), cy,
          Hp.h.set(x, s4, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, [], Mc.R.x(), cx, hH4, {==}), {==})
        +em6 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s6), Lg.St.cells(s5), m, Lg.cells.set(s5, Mc.R.y(), cy), em5)
        +esp6 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s6, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.sp()), Lg.Reg(s5, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
            MvC.cl.reg_set_ne(s5, Mc.R.y(), cy, Mc.R.sp(), lt_y5, {==}),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.sp()), Lg.Reg(s4, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
              MvC.cl.reg_set_ne(s4, Mc.R.x(), cx, Mc.R.sp(), lt_x4, {==}), MvC.cl.ret_st4_reg_other(st, tg, qv, Mc.R.sp(), hn, {==}, {==}, {==}, {==}))))
        +ecy6 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), Hp.Fd(2n, m, Lg.St.reg(s6, Mc.R.sp())), cy,
          Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, Lg.St.reg(s6, Mc.R.sp())), Lg.St.cells(s6), m, em6),
          Equal.cong(U32, U32, z => Hp.Fd(2n, m, z), Lg.St.reg(s6, Mc.R.sp()), sp, esp6))
        +hrx6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.x()), Lg.Reg(s5, Mc.R.x()), Some{cx}, MvC.cl.reg_set_ne(s5, Mc.R.y(), cy, Mc.R.x(), lt_y5, {==}), MvC.cl.reg_set_eq(s4, Mc.R.x(), cx, lt_x4))
        +hry6 = MvC.cl.reg_set_eq(s5, Mc.R.y(), cy, lt_y5)
        +hrq6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.q()), Lg.Reg(s5, Mc.R.q()), Some{qv}, MvC.cl.reg_set_ne(s5, Mc.R.y(), cy, Mc.R.q(), lt_y5, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.q()), Lg.Reg(s4, Mc.R.q()), Some{qv}, MvC.cl.reg_set_ne(s4, Mc.R.x(), cx, Mc.R.q(), lt_x4, {==}), hrq4))
        +hrm6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.mode()), Lg.Reg(s5, Mc.R.mode()), Some{1}, MvC.cl.reg_set_ne(s5, Mc.R.y(), cy, Mc.R.mode(), lt_y5, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.mode()), Lg.Reg(s4, Mc.R.mode()), Some{1}, MvC.cl.reg_set_ne(s4, Mc.R.x(), cx, Mc.R.mode(), lt_x4, {==}),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.mode()), Lg.Reg(st, Mc.R.mode()), Some{1}, MvC.cl.ret_st4_reg_other(st, tg, qv, Mc.R.mode(), hn, {==}, {==}, {==}, {==}), hmod0)))
        +enx6 = Equal.trans(U32, Lg.St.next(s6), Lg.St.next(s5), Lg.St.next(st), Lg.next.set(s5, Mc.R.y(), cy),
          Equal.trans(U32, Lg.St.next(s5), Lg.St.next(s4), Lg.St.next(st), Lg.next.set(s4, Mc.R.x(), cx), MvC.cl.ret_st4_next(st, tg, qv)))
        +efi6 = Equal.trans(U32, Lg.St.first(s6), Lg.St.first(s5), Lg.St.first(st), MvC.cl.st_first_set(s5, Mc.R.y(), cy),
          Equal.trans(U32, Lg.St.first(s5), Lg.St.first(s4), Lg.St.first(st), MvC.cl.st_first_set(s4, Mc.R.x(), cx), MvC.cl.ret_st4_first(st, tg, qv)))
        +estat6 = Equal.trans(Nat, Me.Stat(s6), Me.Stat(s5), Me.Stat(st), MvC.cl.st_stat_set(s5, Mc.R.y(), cy),
          Equal.trans(Nat, Me.Stat(s5), Me.Stat(s4), Me.Stat(st), MvC.cl.st_stat_set(s4, Mc.R.x(), cx), MvC.cl.ret_st4_stat(st, tg, qv)))
        -P_sw : Cr.Cir.State -> Type = sr => &Lr:List<&2, U32> -> {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
          I.Mb.is(Lg.Reg(sr, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(sr, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(sr, Mc.R.q()), qv) &&
          I.Mb.is(Lg.Reg(sr, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(sr, Mc.R.ij()), 1) &&
          Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, L)) &&
          U32.is_eq(Lg.St.next(sr), Lg.St.next(st)) && U32.is_eq(Lg.St.first(sr), Lg.St.first(st)) &&
          Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool}
        tarm = MvC.cl.tot_if_f(funcs, Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()))),
          Mc.M.swap(Mc.M.header(Mc.K.app_fun(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
          Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.g(Mc.R.focus())), Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))),
            Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]),
          s4, 0n, P_sw, Lg.No, U32.and(Bool.to_u32(U32.is_ne(qv, 0)), Bool.to_u32(U32.is_zero(Bool.to_u32(k)))),
          he_sw, MvC.cl.swap_cond_zero(q, k, hs),
          MvC.cl.tot_seq_set(funcs, Mc.R.x(), Mc.M.g(Mc.R.focus()),
            Mc.M.do([Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]),
            s4, 0n, P_sw, Lg.No, cx, hrfoc4, lt_x4,
            MvC.cl.tot_seq_set(funcs, Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h())),
              Mc.M.do([Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]),
              s5, 0n, P_sw, Lg.No, cy, he_y5, lt_y5,
              MvC.cl.tot_bind_dup(funcs, Mc.M.pop(), Mc.M.do([Mc.M.set(Mc.R.ij(), Mc.M.c(1))]), s6, 0n, 0n,
                s7 => &L7:List<&2, U32> -> {Hp.H(x, s7, L7, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), [Hp.Rt{cx, 0n, f}]), fs, []) &&
                  R.Kept(s6, s7, L7, R.Pop.scr()) && R.Shrunk(L7, L) && U32.is_eq(Lg.St.next(s7), Lg.St.next(s6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) == True{} : Bool},
                P_sw, Lg.No, {==}, R.pop.spec(funcs, x, s6, L, [Hp.Rt{cx, 0n, f}], fr, fs, [], hH6),
                +s7 => hp => MvC.cl.ex_elim(List<&2, U32>,
                  L7 => {Hp.H(x, s7, L7, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), [Hp.Rt{cx, 0n, f}]), fs, []) &&
                    R.Kept(s6, s7, L7, R.Pop.scr()) && R.Shrunk(L7, L) && U32.is_eq(Lg.St.next(s7), Lg.St.next(s6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) == True{} : Bool},
                  Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.ij(), Mc.M.c(1))]), s7, 0n, P_sw, Lg.No), hp,
                  +L7 => p =>
                    +r_raw = R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), [Hp.Rt{cx, 0n, f}])
                    +p1 = Hp.H(x, s7, L7, r_raw, fs, [])
                    +p2 = R.Kept(s6, s7, L7, R.Pop.scr())
                    +p3 = R.Shrunk(L7, L)
                    +p4 = U32.is_eq(Lg.St.next(s7), Lg.St.next(s6))
                    +p5 = Nat.is_le(R.Stat(s7), R.Stat(s6))
                    +pp = {p : {p1 && p2 && p3 && p4 && p5 == True{} : Bool}}
                    +h14 = K.bool.and_l(p1 && p2 && p3 && p4, p5, pp)
                    +h5 = K.bool.and_r(p1 && p2 && p3 && p4, p5, pp)
                    +h13 = K.bool.and_l(p1 && p2 && p3, p4, h14)
                    +h4 = K.bool.and_r(p1 && p2 && p3, p4, h14)
                    +h12 = K.bool.and_l(p1 && p2, p3, h13)
                    +h3 = K.bool.and_r(p1 && p2, p3, h13)
                    +h1 = K.bool.and_l(p1, p2, h12)
                    +h2 = K.bool.and_r(p1, p2, h12)
                    +er_raw = Equal.trans(List<&2, Hp.Rt>, r_raw,
                      [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), 0n, a}, Hp.Rt{cx, 0n, f}],
                      [Hp.Rt{cy, 0n, a}, Hp.Rt{cx, 0n, f}],
                      MvC.cl.kind_app_push_rts(kind, q, k, a, b, Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), [Hp.Rt{cx, 0n, f}], hk),
                      Equal.cong(U32, List<&2, Hp.Rt>, z => [Hp.Rt{z, 0n, a}, Hp.Rt{cx, 0n, f}], Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), cy, ecy6))
                    +hH7a = {(%er_raw : {Hp.H(x, s7, L7, _, fs, []) == True{} : Bool}; h1) : {Hp.H(x, s7, L7, [Hp.Rt{cy, 0n, a}, Hp.Rt{cx, 0n, f}], fs, []) == True{} : Bool}}
                    +hH7 = Hp.h.rts_swap(x, s7, L7, [], Hp.Rt{cy, 0n, a}, Hp.Rt{cx, 0n, f}, [], fs, [], hH7a)
                    +hsame = K.bool.and_r(Hp.Agree(L7, Lg.St.cells(s6), Lg.St.cells(s7)), R.Same(s6, s7, R.Pop.scr()), h2)
                    +hrx7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.x()), Lg.Reg(s6, Mc.R.x()), Some{cx}, MvC.cl.same_reg(s6, s7, R.Pop.scr(), Mc.R.x(), hsame, {==}), hrx6)
                    +hry7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.y()), Lg.Reg(s6, Mc.R.y()), Some{cy}, MvC.cl.same_reg(s6, s7, R.Pop.scr(), Mc.R.y(), hsame, {==}), hry6)
                    +hrq7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.q()), Lg.Reg(s6, Mc.R.q()), Some{qv}, MvC.cl.same_reg(s6, s7, R.Pop.scr(), Mc.R.q(), hsame, {==}), hrq6)
                    +hrm7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.mode()), Lg.Reg(s6, Mc.R.mode()), Some{1}, MvC.cl.same_reg(s6, s7, R.Pop.scr(), Mc.R.mode(), hsame, {==}), hrm6)
                    +hl7 = K.bool.and_r(R.Live.sub(L7, L), Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)), h3)
                    +enx7 = Equal.trans(U32, Lg.St.next(s7), Lg.St.next(s6), Lg.St.next(st), MvC.cl.u32_eq_ok(Lg.St.next(s7), Lg.St.next(s6), h4), enx6)
                    +efi7 = Equal.trans(U32, Lg.St.first(s7), Lg.St.first(s6), Lg.St.first(st), MvC.cl.same_first(s6, s7, R.Pop.scr(), hsame), efi6)
                    +hstat7 = {(%estat6 : {Nat.is_le(Me.Stat(s7), _) == True{} : Bool}; h5) : {Nat.is_le(Me.Stat(s7), Me.Stat(st)) == True{} : Bool}}
                    +hfix7 = MvC.cl.h_fix(x, s7, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, [], hH7)
                    +lt_i7 = MvC.cl.reg_lt(x, s7, Mc.R.ij(), hfix7, {==})
                    +s8 = Lg.St.set(s7, Mc.R.ij(), 1)
                    +hH8 = Hp.h.set(x, s7, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, [], Mc.R.ij(), 1, hH7, {==})
                    +hrx8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.x()), Lg.Reg(s7, Mc.R.x()), Some{cx}, MvC.cl.reg_set_ne(s7, Mc.R.ij(), 1, Mc.R.x(), lt_i7, {==}), hrx7)
                    +hry8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.y()), Lg.Reg(s7, Mc.R.y()), Some{cy}, MvC.cl.reg_set_ne(s7, Mc.R.ij(), 1, Mc.R.y(), lt_i7, {==}), hry7)
                    +hrq8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.q()), Lg.Reg(s7, Mc.R.q()), Some{qv}, MvC.cl.reg_set_ne(s7, Mc.R.ij(), 1, Mc.R.q(), lt_i7, {==}), hrq7)
                    +hrm8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.mode()), Lg.Reg(s7, Mc.R.mode()), Some{1}, MvC.cl.reg_set_ne(s7, Mc.R.ij(), 1, Mc.R.mode(), lt_i7, {==}), hrm7)
                    +hri8 = MvC.cl.reg_set_eq(s7, Mc.R.ij(), 1, lt_i7)
                    +enx8 = Equal.trans(U32, Lg.St.next(s8), Lg.St.next(s7), Lg.St.next(st), Lg.next.set(s7, Mc.R.ij(), 1), enx7)
                    +efi8 = Equal.trans(U32, Lg.St.first(s8), Lg.St.first(s7), Lg.St.first(st), MvC.cl.st_first_set(s7, Mc.R.ij(), 1), efi7)
                    +hstat8 = {(%Equal.sym(Nat, Me.Stat(s8), Me.Stat(s7), MvC.cl.st_stat_set(s7, Mc.R.ij(), 1)) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstat7) : {Nat.is_le(Me.Stat(s8), Me.Stat(st)) == True{} : Bool}}
                    +m1 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.x()), Some{cx}, hrx8) : {I.Mb.is(_, cx) == True{} : Bool}; MvC.cl.u32_eq_refl(cx)) : {I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) == True{} : Bool}}
                    +m2 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.y()), Some{cy}, hry8) : {I.Mb.is(_, cy) == True{} : Bool}; MvC.cl.u32_eq_refl(cy)) : {I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) == True{} : Bool}}
                    +m3 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.q()), Some{qv}, hrq8) : {I.Mb.is(_, qv) == True{} : Bool}; MvC.cl.u32_eq_refl(qv)) : {I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) == True{} : Bool}}
                    +m4 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.mode()), Some{1}, hrm8) : {I.Mb.is(_, 1) == True{} : Bool}; {==}) : {I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) == True{} : Bool}}
                    +m5 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.ij()), Some{1}, hri8) : {I.Mb.is(_, 1) == True{} : Bool}; {==}) : {I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1) == True{} : Bool}}
                    +m6 = {(%Equal.sym(U32, Lg.St.next(s8), Lg.St.next(st), enx8) : {U32.is_eq(_, Lg.St.next(st)) == True{} : Bool}; MvC.cl.u32_eq_refl(Lg.St.next(st))) : {U32.is_eq(Lg.St.next(s8), Lg.St.next(st)) == True{} : Bool}}
                    +m7 = {(%Equal.sym(U32, Lg.St.first(s8), Lg.St.first(st), efi8) : {U32.is_eq(_, Lg.St.first(st)) == True{} : Bool}; MvC.cl.u32_eq_refl(Lg.St.first(st))) : {U32.is_eq(Lg.St.first(s8), Lg.St.first(st)) == True{} : Bool}}
                    MvC.cl.tot_set1(funcs, Mc.R.ij(), Mc.M.c(1), s7, 0n, P_sw, Lg.No, 1, {==}, lt_i7,
                      (L7, K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                        I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                        I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1) &&
                        Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)) &&
                        U32.is_eq(Lg.St.next(s8), Lg.St.next(st)) && U32.is_eq(Lg.St.first(s8), Lg.St.first(st)),
                        Nat.is_le(Me.Stat(s8), Me.Stat(st)),
                        K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                          I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                          I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1) &&
                          Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)) &&
                          U32.is_eq(Lg.St.next(s8), Lg.St.next(st)),
                          U32.is_eq(Lg.St.first(s8), Lg.St.first(st)),
                          K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                            I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                            I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1) &&
                            Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)),
                            U32.is_eq(Lg.St.next(s8), Lg.St.next(st)),
                            K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                              I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                              I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1),
                              Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)),
                              K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                                I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                                I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1),
                                I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1),
                                K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                                  I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv),
                                  I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1),
                                  K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                                    I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy),
                                    I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv),
                                    K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) && I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx),
                                      I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy),
                                      K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []), I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx), hH8, m1),
                                      m2), m3), m4), m5), hl7), m6), m7), hstat8))))))))
        tsw = MvC.cl.tot_switch_arm(funcs, False{}, Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), MvC.cl.ret_arms(), Mc.M.halt(2),
          s4, 0n, P_sw, Lg.No, U32.sub(tg, 32), Cr.Cir.br_table.target(9n, U32.sub(tg, 32), 0n), Mc.M.ret.app_arg(),
          he_sub, {==}, MvC.cl.kind_app_arm(kind, hk), tarm)
        MvC.cl.ret_enter(funcs, x, st, f, kind, q, k, a, b, fs, bud, Q, H, iv,
          MvC.cl.tot_bind_dup(funcs, Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), MvC.cl.ret_arms(), Mc.M.halt(2)),
            Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), s4, 0n, bud, P_sw, Q, H, MvC.cl.le_zero(bud), tsw,
            +sr => ex => MvC.cl.ex_elim(List<&2, U32>,
              Lr => {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                I.Mb.is(Lg.Reg(sr, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(sr, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(sr, Mc.R.q()), qv) &&
                I.Mb.is(Lg.Reg(sr, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(sr, Mc.R.ij()), 1) &&
                Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, L)) &&
                U32.is_eq(Lg.St.next(sr), Lg.St.next(st)) && U32.is_eq(Lg.St.first(sr), Lg.St.first(st)) &&
                Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
              Lg.Tot.with(funcs, Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), sr, bud, Q, H), ex,
              +Lr => p0 =>
                +c1 = Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, [])
                +c2 = I.Mb.is(Lg.Reg(sr, Mc.R.x()), cx)
                +c3 = I.Mb.is(Lg.Reg(sr, Mc.R.y()), cy)
                +c4 = I.Mb.is(Lg.Reg(sr, Mc.R.q()), qv)
                +c5 = I.Mb.is(Lg.Reg(sr, Mc.R.mode()), 1)
                +c6 = I.Mb.is(Lg.Reg(sr, Mc.R.ij()), 1)
                +c7 = Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, L))
                +c8 = U32.is_eq(Lg.St.next(sr), Lg.St.next(st))
                +c9 = U32.is_eq(Lg.St.first(sr), Lg.St.first(st))
                +c10 = Nat.is_le(Me.Stat(sr), Me.Stat(st))
                MvC.cl.t_dup(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9 && c10, p0, Lg.Tot.with(funcs, Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), sr, bud, Q, H), +p =>
                +h19 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, p)
                +hc10 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, p)
                +h18 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9, h19)
                +hc9 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9, h19)
                +h17 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, h18)
                +hc8 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, h18)
                +h16 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, h17)
                +hc7 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, h17)
                +h15 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h16)
                +hc6 = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, h16)
                +h14 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h15)
                +hc5 = K.bool.and_r(c1 && c2 && c3 && c4, c5, h15)
                +h13 = K.bool.and_l(c1 && c2 && c3, c4, h14)
                +hc4 = K.bool.and_r(c1 && c2 && c3, c4, h14)
                +h12 = K.bool.and_l(c1 && c2, c3, h13)
                +hc3 = K.bool.and_r(c1 && c2, c3, h13)
                +hc1 = K.bool.and_l(c1, c2, h12)
                +hc2 = K.bool.and_r(c1, c2, h12)
                MvC.cl.tot_seq_nop(funcs, Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex()), sr, bud, Q, H,
                  MvC.cl.tot_if_t(funcs, Mc.M.g(Mc.R.ij()), Mc.M.redex(), Cr.Cir.Stmt.nop{}, sr, bud, Q, H, 1,
                    MvC.cl.reg_of_mb(sr, Mc.R.ij(), 1, hc6), {==},
                    cont(sr, Lr, cx, cy, hc1, MvC.cl.reg_of_mb(sr, Mc.R.x(), cx, hc2), MvC.cl.reg_of_mb(sr, Mc.R.y(), cy, hc3),
                      MvC.cl.reg_of_mb(sr, Mc.R.q(), qv, hc4), MvC.cl.reg_of_mb(sr, Mc.R.mode(), 1, hc5), hc7,
                      MvC.cl.u32_eq_ok(Lg.St.next(sr), Lg.St.next(st), hc8), MvC.cl.u32_eq_ok(Lg.St.first(sr), Lg.St.first(st), hc9), hc10)))))))))

def cr.ret_fun_to_redex(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +a: Bk.Term, +q: Bk.Quan, +k: Bool, +f: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, A.AS{True{}, a, Con{A.AF{A.FK.fun{}, q, k, f, b}, fs}}) == True{} : Bool},
  cont: @+sr: Cr.Cir.State -> @+Lr: List<&2, U32> -> @+cx: U32 -> @+cy: U32 ->
    @+hH: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} ->
    @+hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>} ->
    @+hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>} ->
    @+hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>} ->
    @+hrm: {Lg.Reg(sr, Mc.R.mode()) == Some{1} : Maybe<&2, U32>} ->
    @+hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool} ->
    @+enx: {Lg.St.next(sr) == Lg.St.next(st) : U32} ->
    @+efi: {Lg.St.first(sr) == Lg.St.first(st) : U32} ->
    @+hstat: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool} ->
    Lg.Tot.with(funcs, Mc.M.redex(), sr, bud, Q, H)) ->
  Lg.Tot.with(funcs, Mc.M.ret(), st, bud, Q, H):
  +L = Hp.V.Live(st)
  +fr = {A.AF{A.FK.fun{}, q, k, f, b} : A.AF}
  +s0 = {A.AS{True{}, a, Con{fr, fs}} : A.AS}
  +qv = Mc.Img.quan(q)
  +cy = Lg.St.reg(st, Mc.R.focus())
  +sp = Lg.St.reg(st, Mc.R.sp())
  +m = Lg.St.cells(st)
  +cx = Hp.Fd(2n, m, sp)
  +hmod0 = MvC.cl.reg_of_mb(st, Mc.R.mode(), 1, K.bool.and_l(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, []), iv))
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, []), iv)
  +hfix = MvC.cl.h_fix(x, st, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, [], hh)
  +hn = MvC.cl.fix_nregs(x, st, hfix)
  +s4 = MvC.cl.ret_st4(st, 34, qv)
  +hH4 = MvC.cl.ret_st4_h(x, st, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, [], 34, qv, hh)
  +hn4 = MvC.cl.ret_st4_nregs(st, 34, qv, hn)
  +em4 = MvC.cl.ret_st4_cells(st, 34, qv)
  MvC.cl.top_frame_elim(x, st, L, [Hp.Rt{cy, 0n, a}], A.FK.fun{}, q, k, f, b, fs, hh, Lg.Tot.with(funcs, Mc.M.ret(), st, bud, Q, H),
    +_ => +hcell => +_ => +_ => +_ =>
      MvC.cl.ret_st4_regs(st, 34, qv, hn, Lg.Tot.with(funcs, Mc.M.ret(), st, bud, Q, H), +hrh4 => +hrt4 => +hrq4 =>
        +hcell4 = {(%Equal.sym(Bool, Lg.St.is_cell(s4, sp), Lg.St.is_cell(st, sp), MvC.cl.ret_st4_is_cell(st, 34, qv, sp)) : {_ == True{} : Bool}; hcell) : {Lg.St.is_cell(s4, sp) == True{} : Bool}}
        +he_sub = MvC.cl.eval_op(Cr.Cir.Op.sub{}, Mc.M.g(Mc.R.tag()), Mc.M.c(32), s4, 34, 32, hrt4, {==})
        +he_x4 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.h())), s4), Some{Hp.Fd(2n, Lg.St.cells(s4), sp)}, Some{cx},
          MvC.cl.eval_field(2n, Mc.M.g(Mc.R.h()), s4, sp, hrh4, hcell4),
          Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(2n, z, sp)}, Lg.St.cells(s4), m, em4))
        +lt_x4 = {(%Equal.sym(Nat, Lg.St.nregs(s4), Mc.Mach.regs(), hn4) : {Nat.is_lt(Mc.R.x(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.x(), Lg.St.nregs(s4)) == True{} : Bool}}
        +s5 = Lg.St.set(s4, Mc.R.x(), cx)
        +hn5 = Equal.trans(Nat, Lg.St.nregs(s5), Lg.St.nregs(s4), Mc.Mach.regs(), Lg.nregs.set(s4, Mc.R.x(), cx), hn4)
        +lt_y5 = {(%Equal.sym(Nat, Lg.St.nregs(s5), Mc.Mach.regs(), hn5) : {Nat.is_lt(Mc.R.y(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.y(), Lg.St.nregs(s5)) == True{} : Bool}}
        +hrfoc5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.focus()), Lg.Reg(s4, Mc.R.focus()), Some{cy},
          MvC.cl.reg_set_ne(s4, Mc.R.x(), cx, Mc.R.focus(), lt_x4, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()), Some{cy},
            MvC.cl.ret_st4_reg_other(st, 34, qv, Mc.R.focus(), hn, {==}, {==}, {==}, {==}), Lg.reg.some(st, Mc.R.focus(), MvC.cl.reg_lt(x, st, Mc.R.focus(), hfix, {==}))))
        +s6 = Lg.St.set(s5, Mc.R.y(), cy)
        +hH6 = Hp.h.set(x, s5, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, [], Mc.R.y(), cy,
          Hp.h.set(x, s4, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, [], Mc.R.x(), cx, hH4, {==}), {==})
        +em6 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s6), Lg.St.cells(s5), m, Lg.cells.set(s5, Mc.R.y(), cy),
          Equal.trans(Cr.Cir.Cells, Lg.St.cells(s5), Lg.St.cells(s4), m, Lg.cells.set(s4, Mc.R.x(), cx), em4))
        +esp6 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s6, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.sp()), Lg.Reg(s5, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
            MvC.cl.reg_set_ne(s5, Mc.R.y(), cy, Mc.R.sp(), lt_y5, {==}),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.sp()), Lg.Reg(s4, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
              MvC.cl.reg_set_ne(s4, Mc.R.x(), cx, Mc.R.sp(), lt_x4, {==}), MvC.cl.ret_st4_reg_other(st, 34, qv, Mc.R.sp(), hn, {==}, {==}, {==}, {==}))))
        +ecx6 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), Hp.Fd(2n, m, Lg.St.reg(s6, Mc.R.sp())), cx,
          Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, Lg.St.reg(s6, Mc.R.sp())), Lg.St.cells(s6), m, em6),
          Equal.cong(U32, U32, z => Hp.Fd(2n, m, z), Lg.St.reg(s6, Mc.R.sp()), sp, esp6))
        +hrx6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.x()), Lg.Reg(s5, Mc.R.x()), Some{cx}, MvC.cl.reg_set_ne(s5, Mc.R.y(), cy, Mc.R.x(), lt_y5, {==}), MvC.cl.reg_set_eq(s4, Mc.R.x(), cx, lt_x4))
        +hry6 = MvC.cl.reg_set_eq(s5, Mc.R.y(), cy, lt_y5)
        +hrq6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.q()), Lg.Reg(s5, Mc.R.q()), Some{qv}, MvC.cl.reg_set_ne(s5, Mc.R.y(), cy, Mc.R.q(), lt_y5, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.q()), Lg.Reg(s4, Mc.R.q()), Some{qv}, MvC.cl.reg_set_ne(s4, Mc.R.x(), cx, Mc.R.q(), lt_x4, {==}), hrq4))
        +hrm6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.mode()), Lg.Reg(s5, Mc.R.mode()), Some{1}, MvC.cl.reg_set_ne(s5, Mc.R.y(), cy, Mc.R.mode(), lt_y5, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.mode()), Lg.Reg(s4, Mc.R.mode()), Some{1}, MvC.cl.reg_set_ne(s4, Mc.R.x(), cx, Mc.R.mode(), lt_x4, {==}),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.mode()), Lg.Reg(st, Mc.R.mode()), Some{1}, MvC.cl.ret_st4_reg_other(st, 34, qv, Mc.R.mode(), hn, {==}, {==}, {==}, {==}), hmod0)))
        +enx6 = Equal.trans(U32, Lg.St.next(s6), Lg.St.next(s5), Lg.St.next(st), Lg.next.set(s5, Mc.R.y(), cy),
          Equal.trans(U32, Lg.St.next(s5), Lg.St.next(s4), Lg.St.next(st), Lg.next.set(s4, Mc.R.x(), cx), MvC.cl.ret_st4_next(st, 34, qv)))
        +efi6 = Equal.trans(U32, Lg.St.first(s6), Lg.St.first(s5), Lg.St.first(st), MvC.cl.st_first_set(s5, Mc.R.y(), cy),
          Equal.trans(U32, Lg.St.first(s5), Lg.St.first(s4), Lg.St.first(st), MvC.cl.st_first_set(s4, Mc.R.x(), cx), MvC.cl.ret_st4_first(st, 34, qv)))
        +estat6 = Equal.trans(Nat, Me.Stat(s6), Me.Stat(s5), Me.Stat(st), MvC.cl.st_stat_set(s5, Mc.R.y(), cy),
          Equal.trans(Nat, Me.Stat(s5), Me.Stat(s4), Me.Stat(st), MvC.cl.st_stat_set(s4, Mc.R.x(), cx), MvC.cl.ret_st4_stat(st, 34, qv)))
        -P_sw : Cr.Cir.State -> Type = sr => &Lr:List<&2, U32> -> {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
          I.Mb.is(Lg.Reg(sr, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(sr, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(sr, Mc.R.q()), qv) &&
          I.Mb.is(Lg.Reg(sr, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(sr, Mc.R.ij()), 1) &&
          Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, L)) &&
          U32.is_eq(Lg.St.next(sr), Lg.St.next(st)) && U32.is_eq(Lg.St.first(sr), Lg.St.first(st)) &&
          Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool}
        tarm = MvC.cl.tot_seq_set(funcs, Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h())),
          Mc.M.do([Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]),
          s4, 0n, P_sw, Lg.No, cx, he_x4, lt_x4,
          MvC.cl.tot_seq_set(funcs, Mc.R.y(), Mc.M.g(Mc.R.focus()),
            Mc.M.do([Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]),
            s5, 0n, P_sw, Lg.No, cy, hrfoc5, lt_y5,
            MvC.cl.tot_bind_dup(funcs, Mc.M.pop(), Mc.M.do([Mc.M.set(Mc.R.ij(), Mc.M.c(1))]), s6, 0n, 0n,
              s7 => &L7:List<&2, U32> -> {Hp.H(x, s7, L7, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                R.Kept(s6, s7, L7, R.Pop.scr()) && R.Shrunk(L7, L) && U32.is_eq(Lg.St.next(s7), Lg.St.next(s6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) == True{} : Bool},
              P_sw, Lg.No, {==}, R.pop.spec(funcs, x, s6, L, [Hp.Rt{cy, 0n, a}], fr, fs, [], hH6),
              +s7 => hp => MvC.cl.ex_elim(List<&2, U32>,
                L7 => {Hp.H(x, s7, L7, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                  R.Kept(s6, s7, L7, R.Pop.scr()) && R.Shrunk(L7, L) && U32.is_eq(Lg.St.next(s7), Lg.St.next(s6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) == True{} : Bool},
                Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.ij(), Mc.M.c(1))]), s7, 0n, P_sw, Lg.No), hp,
                +L7 => p =>
                  +p1 = Hp.H(x, s7, L7, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s6), Lg.St.reg(s6, Mc.R.sp())), 0n, f}, Hp.Rt{cy, 0n, a}], fs, [])
                  +p2 = R.Kept(s6, s7, L7, R.Pop.scr())
                  +p3 = R.Shrunk(L7, L)
                  +p4 = U32.is_eq(Lg.St.next(s7), Lg.St.next(s6))
                  +p5 = Nat.is_le(R.Stat(s7), R.Stat(s6))
                  +pp = {p : {p1 && p2 && p3 && p4 && p5 == True{} : Bool}}
                  +h14 = K.bool.and_l(p1 && p2 && p3 && p4, p5, pp)
                  +h5 = K.bool.and_r(p1 && p2 && p3 && p4, p5, pp)
                  +h13 = K.bool.and_l(p1 && p2 && p3, p4, h14)
                  +h4 = K.bool.and_r(p1 && p2 && p3, p4, h14)
                  +h12 = K.bool.and_l(p1 && p2, p3, h13)
                  +h3 = K.bool.and_r(p1 && p2, p3, h13)
                  +h1 = K.bool.and_l(p1, p2, h12)
                  +h2 = K.bool.and_r(p1, p2, h12)
                  +hH7 = {(%ecx6 : {Hp.H(x, s7, L7, [Hp.Rt{_, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}; h1) :
                    {Hp.H(x, s7, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}}
                  +hsame = K.bool.and_r(Hp.Agree(L7, Lg.St.cells(s6), Lg.St.cells(s7)), R.Same(s6, s7, R.Pop.scr()), h2)
                  +hrx7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.x()), Lg.Reg(s6, Mc.R.x()), Some{cx}, MvC.cl.same_reg(s6, s7, R.Pop.scr(), Mc.R.x(), hsame, {==}), hrx6)
                  +hry7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.y()), Lg.Reg(s6, Mc.R.y()), Some{cy}, MvC.cl.same_reg(s6, s7, R.Pop.scr(), Mc.R.y(), hsame, {==}), hry6)
                  +hrq7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.q()), Lg.Reg(s6, Mc.R.q()), Some{qv}, MvC.cl.same_reg(s6, s7, R.Pop.scr(), Mc.R.q(), hsame, {==}), hrq6)
                  +hrm7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.mode()), Lg.Reg(s6, Mc.R.mode()), Some{1}, MvC.cl.same_reg(s6, s7, R.Pop.scr(), Mc.R.mode(), hsame, {==}), hrm6)
                  +hl7 = K.bool.and_r(R.Live.sub(L7, L), Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)), h3)
                  +enx7 = Equal.trans(U32, Lg.St.next(s7), Lg.St.next(s6), Lg.St.next(st), MvC.cl.u32_eq_ok(Lg.St.next(s7), Lg.St.next(s6), h4), enx6)
                  +efi7 = Equal.trans(U32, Lg.St.first(s7), Lg.St.first(s6), Lg.St.first(st), MvC.cl.same_first(s6, s7, R.Pop.scr(), hsame), efi6)
                  +hstat7 = {(%estat6 : {Nat.is_le(Me.Stat(s7), _) == True{} : Bool}; h5) : {Nat.is_le(Me.Stat(s7), Me.Stat(st)) == True{} : Bool}}
                  +hfix7 = MvC.cl.h_fix(x, s7, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, [], hH7)
                  +lt_i7 = MvC.cl.reg_lt(x, s7, Mc.R.ij(), hfix7, {==})
                  +s8 = Lg.St.set(s7, Mc.R.ij(), 1)
                  +hH8 = Hp.h.set(x, s7, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, [], Mc.R.ij(), 1, hH7, {==})
                  +hrx8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.x()), Lg.Reg(s7, Mc.R.x()), Some{cx}, MvC.cl.reg_set_ne(s7, Mc.R.ij(), 1, Mc.R.x(), lt_i7, {==}), hrx7)
                  +hry8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.y()), Lg.Reg(s7, Mc.R.y()), Some{cy}, MvC.cl.reg_set_ne(s7, Mc.R.ij(), 1, Mc.R.y(), lt_i7, {==}), hry7)
                  +hrq8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.q()), Lg.Reg(s7, Mc.R.q()), Some{qv}, MvC.cl.reg_set_ne(s7, Mc.R.ij(), 1, Mc.R.q(), lt_i7, {==}), hrq7)
                  +hrm8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.mode()), Lg.Reg(s7, Mc.R.mode()), Some{1}, MvC.cl.reg_set_ne(s7, Mc.R.ij(), 1, Mc.R.mode(), lt_i7, {==}), hrm7)
                  +hri8 = MvC.cl.reg_set_eq(s7, Mc.R.ij(), 1, lt_i7)
                  +enx8 = Equal.trans(U32, Lg.St.next(s8), Lg.St.next(s7), Lg.St.next(st), Lg.next.set(s7, Mc.R.ij(), 1), enx7)
                  +efi8 = Equal.trans(U32, Lg.St.first(s8), Lg.St.first(s7), Lg.St.first(st), MvC.cl.st_first_set(s7, Mc.R.ij(), 1), efi7)
                  +hstat8 = {(%Equal.sym(Nat, Me.Stat(s8), Me.Stat(s7), MvC.cl.st_stat_set(s7, Mc.R.ij(), 1)) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstat7) : {Nat.is_le(Me.Stat(s8), Me.Stat(st)) == True{} : Bool}}
                  +m1 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.x()), Some{cx}, hrx8) : {I.Mb.is(_, cx) == True{} : Bool}; MvC.cl.u32_eq_refl(cx)) : {I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) == True{} : Bool}}
                  +m2 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.y()), Some{cy}, hry8) : {I.Mb.is(_, cy) == True{} : Bool}; MvC.cl.u32_eq_refl(cy)) : {I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) == True{} : Bool}}
                  +m3 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.q()), Some{qv}, hrq8) : {I.Mb.is(_, qv) == True{} : Bool}; MvC.cl.u32_eq_refl(qv)) : {I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) == True{} : Bool}}
                  +m4 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.mode()), Some{1}, hrm8) : {I.Mb.is(_, 1) == True{} : Bool}; {==}) : {I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) == True{} : Bool}}
                  +m5 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.ij()), Some{1}, hri8) : {I.Mb.is(_, 1) == True{} : Bool}; {==}) : {I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1) == True{} : Bool}}
                  +m6 = {(%Equal.sym(U32, Lg.St.next(s8), Lg.St.next(st), enx8) : {U32.is_eq(_, Lg.St.next(st)) == True{} : Bool}; MvC.cl.u32_eq_refl(Lg.St.next(st))) : {U32.is_eq(Lg.St.next(s8), Lg.St.next(st)) == True{} : Bool}}
                  +m7 = {(%Equal.sym(U32, Lg.St.first(s8), Lg.St.first(st), efi8) : {U32.is_eq(_, Lg.St.first(st)) == True{} : Bool}; MvC.cl.u32_eq_refl(Lg.St.first(st))) : {U32.is_eq(Lg.St.first(s8), Lg.St.first(st)) == True{} : Bool}}
                  MvC.cl.tot_set1(funcs, Mc.R.ij(), Mc.M.c(1), s7, 0n, P_sw, Lg.No, 1, {==}, lt_i7,
                    (L7, K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                      I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                      I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1) &&
                      Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)) &&
                      U32.is_eq(Lg.St.next(s8), Lg.St.next(st)) && U32.is_eq(Lg.St.first(s8), Lg.St.first(st)),
                      Nat.is_le(Me.Stat(s8), Me.Stat(st)),
                      K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                        I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                        I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1) &&
                        Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)) &&
                        U32.is_eq(Lg.St.next(s8), Lg.St.next(st)),
                        U32.is_eq(Lg.St.first(s8), Lg.St.first(st)),
                        K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                          I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                          I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1) &&
                          Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)),
                          U32.is_eq(Lg.St.next(s8), Lg.St.next(st)),
                          K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                            I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                            I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1),
                            Nat.is_le(List.length(&2, U32, L7), List.length(&2, U32, L)),
                            K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                              I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv) &&
                              I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1),
                              I.Mb.is(Lg.Reg(s8, Mc.R.ij()), 1),
                              K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                                I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv),
                                I.Mb.is(Lg.Reg(s8, Mc.R.mode()), 1),
                                K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                                  I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy),
                                  I.Mb.is(Lg.Reg(s8, Mc.R.q()), qv),
                                  K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) && I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx),
                                    I.Mb.is(Lg.Reg(s8, Mc.R.y()), cy),
                                    K.bool.and_i(Hp.H(x, s8, L7, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []), I.Mb.is(Lg.Reg(s8, Mc.R.x()), cx), hH8, m1),
                                    m2), m3), m4), m5), hl7), m6), m7), hstat8)))))))
        tsw = MvC.cl.tot_switch_arm(funcs, False{}, Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), MvC.cl.ret_arms(), Mc.M.halt(2),
          s4, 0n, P_sw, Lg.No, 2, 2n,
          Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())),
            Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]),
          he_sub, {==}, {==}, tarm)
        MvC.cl.ret_enter(funcs, x, st, a, A.FK.fun{}, q, k, f, b, fs, bud, Q, H, iv,
          MvC.cl.tot_bind_dup(funcs, Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), MvC.cl.ret_arms(), Mc.M.halt(2)),
            Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), s4, 0n, bud, P_sw, Q, H, MvC.cl.le_zero(bud), tsw,
            +sr => ex => MvC.cl.ex_elim(List<&2, U32>,
              Lr => {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
                I.Mb.is(Lg.Reg(sr, Mc.R.x()), cx) && I.Mb.is(Lg.Reg(sr, Mc.R.y()), cy) && I.Mb.is(Lg.Reg(sr, Mc.R.q()), qv) &&
                I.Mb.is(Lg.Reg(sr, Mc.R.mode()), 1) && I.Mb.is(Lg.Reg(sr, Mc.R.ij()), 1) &&
                Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, L)) &&
                U32.is_eq(Lg.St.next(sr), Lg.St.next(st)) && U32.is_eq(Lg.St.first(sr), Lg.St.first(st)) &&
                Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
              Lg.Tot.with(funcs, Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), sr, bud, Q, H), ex,
              +Lr => p0 =>
                +c1 = Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, [])
                +c2 = I.Mb.is(Lg.Reg(sr, Mc.R.x()), cx)
                +c3 = I.Mb.is(Lg.Reg(sr, Mc.R.y()), cy)
                +c4 = I.Mb.is(Lg.Reg(sr, Mc.R.q()), qv)
                +c5 = I.Mb.is(Lg.Reg(sr, Mc.R.mode()), 1)
                +c6 = I.Mb.is(Lg.Reg(sr, Mc.R.ij()), 1)
                +c7 = Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, L))
                +c8 = U32.is_eq(Lg.St.next(sr), Lg.St.next(st))
                +c9 = U32.is_eq(Lg.St.first(sr), Lg.St.first(st))
                +c10 = Nat.is_le(Me.Stat(sr), Me.Stat(st))
                MvC.cl.t_dup(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9 && c10, p0, Lg.Tot.with(funcs, Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]), sr, bud, Q, H), +p =>
                +h19 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, p)
                +hc10 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, p)
                +h18 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9, h19)
                +hc9 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9, h19)
                +h17 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, h18)
                +hc8 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, h18)
                +h16 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, h17)
                +hc7 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, h17)
                +h15 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, h16)
                +hc6 = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, h16)
                +h14 = K.bool.and_l(c1 && c2 && c3 && c4, c5, h15)
                +hc5 = K.bool.and_r(c1 && c2 && c3 && c4, c5, h15)
                +h13 = K.bool.and_l(c1 && c2 && c3, c4, h14)
                +hc4 = K.bool.and_r(c1 && c2 && c3, c4, h14)
                +h12 = K.bool.and_l(c1 && c2, c3, h13)
                +hc3 = K.bool.and_r(c1 && c2, c3, h13)
                +hc1 = K.bool.and_l(c1, c2, h12)
                +hc2 = K.bool.and_r(c1, c2, h12)
                MvC.cl.tot_seq_nop(funcs, Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex()), sr, bud, Q, H,
                  MvC.cl.tot_if_t(funcs, Mc.M.g(Mc.R.ij()), Mc.M.redex(), Cr.Cir.Stmt.nop{}, sr, bud, Q, H, 1,
                    MvC.cl.reg_of_mb(sr, Mc.R.ij(), 1, hc6), {==},
                    cont(sr, Lr, cx, cy, hc1, MvC.cl.reg_of_mb(sr, Mc.R.x(), cx, hc2), MvC.cl.reg_of_mb(sr, Mc.R.y(), cy, hc3),
                      MvC.cl.reg_of_mb(sr, Mc.R.q(), qv, hc4), MvC.cl.reg_of_mb(sr, Mc.R.mode(), 1, hc5), hc7,
                      MvC.cl.u32_eq_ok(Lg.St.next(sr), Lg.St.next(st), hc8), MvC.cl.u32_eq_ok(Lg.St.first(sr), Lg.St.first(st), hc9), hc10)))))))))

# =============================================================================
# Section 6: M.redex — Lam, Prj, Mat (6 open laws)
# =============================================================================


def cr.spine() -> Cr.Cir.Stmt:
    Mc.M.while(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.app())), Mc.M.do([
      Mc.M.set(Mc.R.cd(), Mc.M.add(Mc.M.g(Mc.R.cd()), Mc.M.c(1))),
      Mc.M.when(Mc.M.le(Mc.M.g(Mc.R.cd()), Mc.M.c(4)), Mc.M.do([
        Mc.M.set(Mc.R.cj(), Mc.M.g(Mc.R.cnew())),
        Mc.M.set(Mc.R.cnew(), Mc.M.g(Mc.R.csrc())),
        Mc.M.set(Mc.R.csrc(), Mc.M.g(Mc.R.cs())),
        Mc.M.set(Mc.R.cs(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))),
        Mc.M.set(Mc.R.ck(), Mc.M.or(Mc.M.shl(Mc.M.g(Mc.R.ck()), Mc.M.c(1)), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))])),
      Mc.M.set(Mc.R.wh(), Mc.M.f(2n, Mc.M.g(Mc.R.wh())))]))

def cr.ref_blk() -> Cr.Cir.Stmt:
    Mc.M.when(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref())), Mc.M.do([
      Mc.M.set(Mc.R.cm(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))),
      Mc.M.set(Mc.R.t1(), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(8)), Mc.M.c(8191))),
      Mc.M.when(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.t1()), Mc.M.c(0)),
        Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.cd()), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(21)), Mc.M.c(7))),
          Mc.M.eq(Mc.M.g(Mc.R.ck()), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(24)), Mc.M.c(63))))), Mc.M.do([
        Mc.M.inc(Mc.R.cs()),
        Mc.M.inc(Mc.R.csrc()),
        Mc.M.inc(Mc.R.cnew()),
        Mc.M.inc(Mc.R.cj()),
        Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wh()))),
        Mc.M.dec(Mc.R.y()),
        Mc.M.dec(Mc.R.x()),
        Mc.M.fn_call(Mc.FN.cg_dispatch(), [Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.cs()), Mc.M.g(Mc.R.csrc()), Mc.M.g(Mc.R.cnew()), Mc.M.g(Mc.R.cj())],
          [Mc.R.wok(), Mc.R.n()], True{}),
        Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.wok()), Mc.M.c(1)), [
          Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
          Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
          Mc.M.halt(2),
          Mc.M.do([
            Mc.M.set(Mc.R.wargs(), Mc.M.c(0)),
            Mc.M.when(Mc.M.ge(Mc.M.g(Mc.R.cd()), Mc.M.c(4)), Mc.M.do([
              Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.ck()), Mc.M.c(3)), Mc.M.c(1))),
              Cr.Cir.Stmt.make{Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.t2()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.g(Mc.R.t2())))),
                Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.cj()), Mc.M.c(0)},
              Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))])),
            Mc.M.when(Mc.M.ge(Mc.M.g(Mc.R.cd()), Mc.M.c(3)), Mc.M.do([
              Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.ck()), Mc.M.c(2)), Mc.M.c(1))),
              Cr.Cir.Stmt.make{Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.t2()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.g(Mc.R.t2())))),
                Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.cnew()), Mc.M.c(0)},
              Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))])),
            Mc.M.when(Mc.M.ge(Mc.M.g(Mc.R.cd()), Mc.M.c(2)), Mc.M.do([
              Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.ck()), Mc.M.c(1)), Mc.M.c(1))),
              Cr.Cir.Stmt.make{Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.t2()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.g(Mc.R.t2())))),
                Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.csrc()), Mc.M.c(0)},
              Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))])),
            Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.g(Mc.R.ck()), Mc.M.c(1))),
            Cr.Cir.Stmt.make{Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.t2()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.g(Mc.R.t2())))),
              Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.cs()), Mc.M.c(0)},
            Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())),
            Mc.M.need(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)), Mc.M.call(Mc.M.halt(2), Mc.M.nop()))])],
          Mc.M.halt(2))]))]))

# the switch on the call's status
# the BAILOUT arm of the switch: the arguments rebuilt, then M.call
def cr.sw_bail() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.wargs(), Mc.M.c(0)),
    Mc.M.when(Mc.M.ge(Mc.M.g(Mc.R.cd()), Mc.M.c(4)), Mc.M.do([
      Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.ck()), Mc.M.c(3)), Mc.M.c(1))),
      Cr.Cir.Stmt.make{Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.t2()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.g(Mc.R.t2())))),
        Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.cj()), Mc.M.c(0)},
      Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))])),
    Mc.M.when(Mc.M.ge(Mc.M.g(Mc.R.cd()), Mc.M.c(3)), Mc.M.do([
      Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.ck()), Mc.M.c(2)), Mc.M.c(1))),
      Cr.Cir.Stmt.make{Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.t2()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.g(Mc.R.t2())))),
        Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.cnew()), Mc.M.c(0)},
      Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))])),
    Mc.M.when(Mc.M.ge(Mc.M.g(Mc.R.cd()), Mc.M.c(2)), Mc.M.do([
      Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.ck()), Mc.M.c(1)), Mc.M.c(1))),
      Cr.Cir.Stmt.make{Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.t2()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.g(Mc.R.t2())))),
        Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.csrc()), Mc.M.c(0)},
      Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))])),
    Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.g(Mc.R.ck()), Mc.M.c(1))),
    Cr.Cir.Stmt.make{Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.t2()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.g(Mc.R.t2())))),
      Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.cs()), Mc.M.c(0)},
    Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())),
    Mc.M.need(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)), Mc.M.call(Mc.M.halt(2), Mc.M.nop()))])

def cr.sw_cases() -> List<&2, Cr.Cir.Stmt>:
  [Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
    Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    Mc.M.halt(2),
    cr.sw_bail()]

def cr.switch() -> Cr.Cir.Stmt:
  Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.wok()), Mc.M.c(1)), cr.sw_cases(), Mc.M.halt(2))

# the prefix of the guarded block before the call, then c
def cr.dpre_stmt(+c: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cs()), Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.csrc()), Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cnew()),
    Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cj()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wh()))),
      Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.y()), Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.x()), c}}}}}}}

def cr.gen_do() -> Cr.Cir.Stmt:
  Mc.M.do([
      Mc.M.inc(Mc.R.y()),
      Cr.Cir.Stmt.make{Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.q()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))))),
        Mc.M.c(0), Mc.M.g(Mc.R.y()), Mc.M.c(0)},
      Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())),
      Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())),
      Mc.M.while(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.app())), Mc.M.do([
        Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))),
        Mc.M.inc(Mc.R.t1()),
        Cr.Cir.Stmt.make{Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(Mc.R.wh())),
          Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))), Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.t1()), Mc.M.c(0)},
        Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())),
        Mc.M.set(Mc.R.wh(), Mc.M.f(2n, Mc.M.g(Mc.R.wh())))])),
      Mc.M.need(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref())), Mc.M.do([
        Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wh()))),
        Mc.M.need(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)),
          Mc.M.call(
            Mc.M.do([
              Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.header(Mc.T.app(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())),
                Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y())),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())),
              Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
            Mc.M.do([Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x())])))]))])

# Section: helpers (weakening to Budget.c / NextMC)
# -------------------------------------------------

def cr.and2(a: Bool, -b: Bool, +h: {Bool.and(a, b) == True{} : Bool}, -G: Type,
  f: @+ha: {a == True{} : Bool} -> @+hb: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      f({==}, h)
    case False{}:
      K.bool.ff(G, h)

def cr.wk_next(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +cap: Nat, +u: Cr.Cir.State, h: Mv.NextM(x, st, s, u)) ->
  Mv.NextMC(x, st, s, cap, u):
  (+s2, p) = h
  (okm, +hb) = p
  +ds = Hp.Cx.ds(x)
  +mx = Nat.max(Me.Mem.cells(st), Me.Need(ds, st, s))
  cr.and2(R.MInv(x, u, s2), Mv.Next.mem(x, st, s, u), hb, Mv.NextMC(x, st, s, cap, u), +hi => +hm =>
    cr.and2(Nat.is_le(Me.Stat(u), Me.Stat(st)), Nat.is_le(Me.Mem.cells(u), mx), hm, Mv.NextMC(x, st, s, cap, u), +hs => +hc =>
      Inl{(s2, (okm, K.bool.and_i(R.MInv(x, u, s2), Mv.Next.memc(x, st, s, cap, u), hi,
        K.bool.and_i(Nat.is_le(Me.Stat(u), Me.Stat(st)), Nat.is_le(Me.Mem.cells(u), Nat.max(mx, cap)), hs,
          MvC.cl.le_trans(Me.Mem.cells(u), mx, Nat.max(mx, cap), hc, MvC.cl.le_max_l(mx, cap))))))}))

# a Tot with Me.Budget and Next o / Halt o, from a state s of the round of s0
# at st, as a Tot with Budget.c and NextMC / HaltM
def cr.lift(+extra: List<&2, Cr.Cir.Func>, +stmt: Cr.Cir.Stmt, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +s: Cr.Cir.State, +cap: Nat, +o: A.AO,
  +hok: {A.AO.ok(Hp.Cx.ds(x), s0, o) == True{} : Bool},
  t: Lg.Tot.with(R.Funcs(extra), stmt, s, Me.Budget(x, st, s0), Mv.Next(x, st, s0, o), Mv.Halt(o))) ->
  Lg.Tot.with(R.Funcs(extra), stmt, s, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)):
  Lg.tot.wk.go(R.Funcs(extra), False{}, stmt, s, Me.Budget(x, st, s0), Mv.Budget.c(x, st, s0, cap),
    Mv.Next(x, st, s0, o), Mv.NextMC(x, st, s0, cap), Mv.Halt(o), Mv.HaltM(x, s0),
    MvC.cl.le_max_r(I.Cells.bytes(Hp.Cx.fi(x), cap), Me.Budget(x, st, s0)),
    u => h => cr.wk_next(x, st, s0, cap, u, MvC.rd.lift_next(x, st, s0, o, hok, u, h)),
    k => u => h => MvC.rd.u32.bang(k1 => Mv.Halt(o, k1, u) -> Mv.HaltM(x, s0, k1, u), k,
      k1 => h1 => MvC.rd.lift_halt(x, s0, o, hok, k1, u, h1))(h), t)

# a Tot with Me.Budget and NextM, as one with Budget.c and NextMC
def cr.wkm(+extra: List<&2, Cr.Cir.Func>, +stmt: Cr.Cir.Stmt, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +s: Cr.Cir.State, +cap: Nat,
  t: Lg.Tot.with(R.Funcs(extra), stmt, s, Me.Budget(x, st, s0), Mv.NextM(x, st, s0), Mv.HaltM(x, s0))) ->
  Lg.Tot.with(R.Funcs(extra), stmt, s, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)):
  Lg.tot.wk.go(R.Funcs(extra), False{}, stmt, s, Me.Budget(x, st, s0), Mv.Budget.c(x, st, s0, cap),
    Mv.NextM(x, st, s0), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0), Mv.HaltM(x, s0),
    MvC.cl.le_max_r(I.Cells.bytes(Hp.Cx.fi(x), cap), Me.Budget(x, st, s0)),
    u => h => cr.wk_next(x, st, s0, cap, u, h), k => u => h => h, t)

# a Tot of a then c, through the post P of a
def cr.bind(+funcs: List<&2, Cr.Cir.Func>, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -P: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ta: Lg.Tot.with(funcs, a, st, b, P, H),
  tc: @+u: Cr.Cir.State -> P(u) -> Lg.Tot.with(funcs, c, u, b, Q, H)) -> Lg.Tot.with(funcs, Cr.Cir.Stmt.seq{a, c}, st, b, Q, H):
  MvC.cl.tot_bind(funcs, a, c, st, b, b, P, Q, H, H, MvC.cl.le_refl(b), ta, k => u => h => h,
    u => pu => MvC.cl.dup_st(u, w => P(w) -> Lg.Tot.with(funcs, c, w, b, Q, H), +w => pw => tc(w, pw), pu))

def cr.gen(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), cr.gen_do(), sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)),
    Mv.Halt(A.AM.redex(Hp.Cx.ds(x), q, g, a, fs))):
  +bud = Me.Budget(x, st, s0)
  +o = A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)
  +sz_app = Pg.Term.size(Bk.Term.App{q, g, a})
  +Ksp = Nat.add(List.length(&2, U32, Hp.V.Live(st)), sz_app)
  +hsz_1 = N.le_rw_r(sz_app, Pg.Term.size(A.AF.plugs(fs, Bk.Term.App{q, g, a})), Pg.Term.size(A.AS.term(s0)),
    Equal.cong(Bk.Term, Nat, z => Pg.Term.size(z), A.AF.plugs(fs, Bk.Term.App{q, g, a}), A.AS.term(s0), Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, Bk.Term.App{q, g, a}), eterm)),
    MvC.cl.plugs_size_ge(fs, Bk.Term.App{q, g, a}))
  +hsz_le = N.le_trans(sz_app, Pg.Term.size(A.AS.term(s0)), Nat.mul(2n, Pg.Term.size(A.AS.term(s0))), hsz_1,
    N.le_add_r(Pg.Term.size(A.AS.term(s0)), Nat.add(Pg.Term.size(A.AS.term(s0)), 0n)))
  +hcell_x = MvC.cl.rt_head_elim(x, sr, Lr, cx, 0n, g, [Hp.Rt{cy, 0n, a}], fs, [], hHr, {Lg.St.is_cell(sr, cx) == True{} : Bool}, +hc0 => +_ => +_ => +_ => hc0)
  +eat_x = MvC.cl.rt_head_elim(x, sr, Lr, cx, 0n, g, [Hp.Rt{cy, 0n, a}], fs, [], hHr, {Hp.V.at(x, sr, cx, 0n) == Some{g} : Maybe<&2, Bk.Term>}, +_ => +e => +_ => +_ => e)
  +etg_x = Hp.view.tag(U32.to_nat(Lg.St.next(sr)), x, Lg.St.cells(sr), cx, 0n, g, eat_x)
  +hcx_held = MvC.cl.rt_head_elim(x, sr, Lr, cx, 0n, g, [Hp.Rt{cy, 0n, a}], fs, [], hHr,
    {Hp.V.Held(x, sr, Lr, cx, 0n, g) && Hp.V.rc(U32.to_nat(Lg.St.next(sr)), Lg.St.cells(sr), cx, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sr)), Lg.St.cells(sr), cx), x, sr, Lr) == True{} : Bool},
    +_ => +eat => +hrc => +hall =>
      K.bool.and_i(Hp.V.Held(x, sr, Lr, cx, 0n, g) && Hp.V.rc(U32.to_nat(Lg.St.next(sr)), Lg.St.cells(sr), cx, 0n),
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sr)), Lg.St.cells(sr), cx), x, sr, Lr),
        K.bool.and_i(Hp.V.Held(x, sr, Lr, cx, 0n, g), Hp.V.rc(U32.to_nat(Lg.St.next(sr)), Lg.St.cells(sr), cx, 0n),
          K.bool.and_i(Hp.V.in(x, sr, Lr, cx), Hp.V.is(Hp.V.at(x, sr, cx, 0n), g),
            MvC.cl.v_all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(sr)), Lg.St.cells(sr), cx), x, sr, Lr, cx, hall, MvC.cl.v_cells_head_mem(U32.to_nat(Lg.St.next(sr)), x, Lg.St.cells(sr), cx, 0n, g, eat)),
            MvC.cl.v_is_of_some(Hp.V.at(x, sr, cx, 0n), g, eat)), hrc), hall))
  +hHr_sw = Hp.h.rts_swap(x, sr, Lr, [], Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}, [], fs, [], hHr)
  +hcy_held = MvC.cl.rt_head_elim(x, sr, Lr, cy, 0n, a, [Hp.Rt{cx, 0n, g}], fs, [], hHr_sw,
    {Hp.V.Held(x, sr, Lr, cy, 0n, a) && Hp.V.rc(U32.to_nat(Lg.St.next(sr)), Lg.St.cells(sr), cy, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sr)), Lg.St.cells(sr), cy), x, sr, Lr) == True{} : Bool},
    +_ => +eat => +hrc => +hall =>
      K.bool.and_i(Hp.V.Held(x, sr, Lr, cy, 0n, a) && Hp.V.rc(U32.to_nat(Lg.St.next(sr)), Lg.St.cells(sr), cy, 0n),
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sr)), Lg.St.cells(sr), cy), x, sr, Lr),
        K.bool.and_i(Hp.V.Held(x, sr, Lr, cy, 0n, a), Hp.V.rc(U32.to_nat(Lg.St.next(sr)), Lg.St.cells(sr), cy, 0n),
          K.bool.and_i(Hp.V.in(x, sr, Lr, cy), Hp.V.is(Hp.V.at(x, sr, cy, 0n), a),
            MvC.cl.v_all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(sr)), Lg.St.cells(sr), cy), x, sr, Lr, cy, hall, MvC.cl.v_cells_head_mem(U32.to_nat(Lg.St.next(sr)), x, Lg.St.cells(sr), cy, 0n, a, eat)),
            MvC.cl.v_is_of_some(Hp.V.at(x, sr, cy, 0n), a, eat)), hrc), hall))
  +hfixr = MvC.cl.h_fix(x, sr, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hHr)
  +cwh0 = Lg.St.reg(sr, Mc.R.wh())
  +hrwh0 = MvC.cl.reg_get_some(sr, Mc.R.wh(), MvC.cl.reg_lt(x, sr, Mc.R.wh(), hfixr, {==}))
  +cwa0 = Lg.St.reg(sr, Mc.R.wargs())
  +hrwa0 = MvC.cl.reg_get_some(sr, Mc.R.wargs(), MvC.cl.reg_lt(x, sr, Mc.R.wargs(), hfixr, {==}))
  +hL1_Ksp = N.le_trans(1n+List.length(&2, U32, Lr), 1n+List.length(&2, U32, Hp.V.Live(st)), Ksp,
    N.toLe(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st)), hlr),
    N.le_rw_l(Nat.add(List.length(&2, U32, Hp.V.Live(st)), 1n), 1n+List.length(&2, U32, Hp.V.Live(st)), Ksp,
      Equal.trans(Nat, Nat.add(List.length(&2, U32, Hp.V.Live(st)), 1n), 1n+Nat.add(List.length(&2, U32, Hp.V.Live(st)), 0n), 1n+List.length(&2, U32, Hp.V.Live(st)),
        MvC.cl.add_succ_r(List.length(&2, U32, Hp.V.Live(st)), 0n), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(List.length(&2, U32, Hp.V.Live(st)), 0n), List.length(&2, U32, Hp.V.Live(st)), MvC.cl.add_comm(List.length(&2, U32, Hp.V.Live(st)), 0n))),
      MvC.cl.le_add_r(List.length(&2, U32, Hp.V.Live(st)), 1n, sz_app, N.le_zero(Nat.add(Pg.Term.size(g), Pg.Term.size(a))))))
  +hKsp_need = MvC.cl.live_plus_need(x, st, s0, 0n, sz_app, 0n, iv, N.le_zero(16n), hsz_le, N.le_zero(Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x)))))
  +hKsp_nd = N.le_rw_l(Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(0n, Nat.add(sz_app, 0n))), Ksp, Me.Need(Hp.Cx.ds(x), st, s0),
    Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, U32, Hp.V.Live(st)), z), Nat.add(sz_app, 0n), sz_app, MvC.cl.add_comm(sz_app, 0n)), hKsp_need)
  +hbud_mk0 = MvC.cl.bytes_le_budget(x, st, s0, 1n+List.length(&2, U32, Lr), N.le_trans(1n+List.length(&2, U32, Lr), Ksp, Me.Need(Hp.Cx.ds(x), st, s0), hL1_Ksp, hKsp_nd))
  +hdr0_e = {Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.q()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))))) : Cr.Cir.Expr}
  +st_after_sp = {Cr.Cir.Stmt.seq{Mc.M.need(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref())), Mc.M.do([
      Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wh()))),
      Mc.M.need(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)),
        Mc.M.call(
          Mc.M.do([
            Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.header(Mc.T.app(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())),
              Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y())),
            Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
          Mc.M.do([Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x())])))])), Cr.Cir.Stmt.nop{}} : Cr.Cir.Stmt}
  MvC.cl.head_calls_elim(g, Hp.Cx.ds(x), q, a, fs, hc, Lg.Tot.with(R.Funcs(extra), cr.gen_do(), sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
    +hne1 => +hne2 => +hne3 => +er =>
      +o_hd = A.AM.head(Hp.Cx.ds(x), El.Term.head(g), A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs)
      +emove_hd = Equal.trans(A.AO, A.AM.move(Hp.Cx.ds(x), False{}, s0), o, o_hd, emove0, er)
      %Equal.sym(A.AO, o, o_hd, er) : Lg.Tot.with(R.Funcs(extra), cr.gen_do(), sr, bud, Mv.Next(x, st, s0, _), Mv.Halt(_))
      +tg0 = Hp.Tg(Lg.St.cells(sr), cx)
      +hne1r = Equal.trans(Bool, U32.is_eq(tg0, Mc.T.lam()), U32.is_eq(Hp.V.tag(g), Mc.T.lam()), False{},
        MvC.cl.vtag_eq(Mc.T.lam(), {==}, {==}, tg0, g, etg_x), hne1)
      +hne2r = Equal.trans(Bool, U32.is_eq(tg0, Mc.T.prj()), U32.is_eq(Hp.V.tag(g), Mc.T.prj()), False{},
        MvC.cl.vtag_eq(Mc.T.prj(), {==}, {==}, tg0, g, etg_x), hne2)
      +hne3r = Equal.trans(Bool, U32.is_eq(tg0, Mc.T.mat()), U32.is_eq(Hp.V.tag(g), Mc.T.mat()), False{},
        MvC.cl.vtag_eq(Mc.T.mat(), {==}, {==}, tg0, g, etg_x), hne3)
        MvC.cl.arg_push_step(extra, x, st, s0, sr, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, 0, [], Mc.R.y(), cy, q, a, hdr0_e, Mc.M.c(0),
          cx, g, cx, cy, Mc.Img.quan(q), cwh0, cwa0,
          Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{MvC.cl.spine_stmt(), st_after_sp}},
          Mv.Next(x, st, s0, o_hd), Mv.Halt(o_hd), {==}, {==}, hbud_mk0, hHr, hry, hrx, hry, hrq, hrwh0, hrwa0, hcy_held, hcx_held,
          +s1 => +_ => +hsame1 => +_ =>
            +hrq1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.q()), Lg.Reg(sr, Mc.R.q()), Some{Mc.Img.quan(q)}, MvC.cl.same_reg(sr, s1, [], Mc.R.q(), hsame1, {==}), hrq)
            MvC.cl.ev_arg_hdr(Mc.M.g(Mc.R.q()), q, a, x, s1, Lr, [], hrq1),
          +_ => +_ => {==},
          +s4 => +wa => +hH4 => +hrx4 => +hry4 => +hrq4 => +_ => +hrwa4 => +hcx4 => +_ => +hhw4_r => +ef4_r => +hstat4_r =>
            +L4 = {Con{wa, Lr} : List<&2, U32>}
            +ys4 = {[A.Ag{q, El.Quan.live(q), a}] : List<&2, A.Ag>}
            +hfix4 = MvC.cl.h_fix(x, s4, L4, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [Hp.Ch{wa, ys4}], hH4)
            +lt_wh4 = MvC.cl.reg_lt(x, s4, Mc.R.wh(), hfix4, {==})
            +s5 = Lg.St.set(s4, Mc.R.wh(), cx)
            +hH5 = Hp.h.set(x, s4, L4, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [Hp.Ch{wa, ys4}], Mc.R.wh(), cx, hH4, {==})
            +hrx5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.x()), Lg.Reg(s4, Mc.R.x()), Some{cx}, MvC.cl.reg_set_ne(s4, Mc.R.wh(), cx, Mc.R.x(), lt_wh4, {==}), hrx4)
            +hry5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.y()), Lg.Reg(s4, Mc.R.y()), Some{cy}, MvC.cl.reg_set_ne(s4, Mc.R.wh(), cx, Mc.R.y(), lt_wh4, {==}), hry4)
            +hrq5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.q()), Lg.Reg(s4, Mc.R.q()), Some{Mc.Img.quan(q)}, MvC.cl.reg_set_ne(s4, Mc.R.wh(), cx, Mc.R.q(), lt_wh4, {==}), hrq4)
            +hrwh5 = MvC.cl.reg_set_eq(s4, Mc.R.wh(), cx, lt_wh4)
            +hrwa5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.wargs()), Lg.Reg(s4, Mc.R.wargs()), Some{wa}, MvC.cl.reg_set_ne(s4, Mc.R.wh(), cx, Mc.R.wargs(), lt_wh4, {==}), hrwa4)
            +hcx5 = MvC.cl.v_held_rc_pres(x, s4, s5, L4, L4, cx, g, hcx4,
              (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(s5), Lg.St.cells(s4), Lg.cells.set(s4, Mc.R.wh(), cx)) : {Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(s4)), Lg.St.cells(s4), cx), Lg.St.cells(s4), _) == True{} : Bool};
                Hp.agree.refl(Hp.V.cells(U32.to_nat(Lg.St.next(s4)), Lg.St.cells(s4), cx), Lg.St.cells(s4))),
              (%Equal.sym(U32, Lg.St.next(s5), Lg.St.next(s4), Lg.next.set(s4, Mc.R.wh(), cx)) : {Nat.is_le(U32.to_nat(Lg.St.next(s4)), U32.to_nat(_)) == True{} : Bool}; MvC.cl.le_refl(U32.to_nat(Lg.St.next(s4)))),
              MvC.cl.live_sub_refl(L4))
            +hl5 = N.le_rw_r(Nat.add(1n+List.length(&2, U32, Lr), Pg.Term.size(g)),
              1n+Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(Pg.Term.size(g), Pg.Term.size(a))), Ksp,
              Equal.sym(Nat, Ksp, 1n+Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(Pg.Term.size(g), Pg.Term.size(a))),
                MvC.cl.add_succ_r(List.length(&2, U32, Hp.V.Live(st)), Nat.add(Pg.Term.size(g), Pg.Term.size(a)))),
              MvC.cl.le_add_both(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st)), Pg.Term.size(g), Nat.add(Pg.Term.size(g), Pg.Term.size(a)),
                N.toLe(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st)), hlr), N.le_add_r(Pg.Term.size(g), Pg.Term.size(a))))
            +hhw5 = MvC.cl.hw_trans(st, sr, s5, Hp.Cx.fi(x), Ksp, 1n+List.length(&2, U32, Lr), Ksp,
              MvC.cl.hw_of_eq_next(st, sr, Hp.Cx.fi(x), Ksp, enxr),
              MvC.cl.hw_trans(sr, s4, s5, Hp.Cx.fi(x), 1n+List.length(&2, U32, Lr), 1n+List.length(&2, U32, Lr), 1n+List.length(&2, U32, Lr),
                hhw4_r, MvC.cl.hw_of_eq_next(s4, s5, Hp.Cx.fi(x), 1n+List.length(&2, U32, Lr), Lg.next.set(s4, Mc.R.wh(), cx)),
                MvC.cl.le_refl(1n+List.length(&2, U32, Lr)), MvC.cl.le_refl(1n+List.length(&2, U32, Lr))),
              MvC.cl.le_refl(Ksp), MvC.cl.fromT(Nat.is_le(1n+List.length(&2, U32, Lr), Ksp), hL1_Ksp))
            +ef5 = Equal.trans(U32, Lg.St.first(s5), Lg.St.first(s4), Lg.St.first(st), MvC.cl.st_first_set(s4, Mc.R.wh(), cx),
              Equal.trans(U32, Lg.St.first(s4), Lg.St.first(sr), Lg.St.first(st), ef4_r, efr))
            +hstat5 = MvC.cl.le_trans(Me.Stat(s5), Me.Stat(sr), Me.Stat(st),
              (%Equal.sym(Nat, Me.Stat(s5), Me.Stat(s4), MvC.cl.st_stat_set(s4, Mc.R.wh(), cx)) : {Nat.is_le(_, Me.Stat(sr)) == True{} : Bool}; hstat4_r), hstatr)
            MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.wh(), Mc.M.g(Mc.R.x()), Cr.Cir.Stmt.seq{MvC.cl.spine_stmt(), st_after_sp},
              s4, bud, Mv.Next(x, st, s0, o_hd), Mv.Halt(o_hd), cx, hrx4, lt_wh4,
              MvC.cl.tot_bind_dup(R.Funcs(extra), MvC.cl.spine_stmt(), st_after_sp, s5, bud, bud,
                u2 => Lg.Tot.with(R.Funcs(extra), st_after_sp, u2, bud, Mv.Next(x, st, s0, o_hd), Mv.Halt(o_hd)),
                Mv.Next(x, st, s0, o_hd), Mv.Halt(o_hd), MvC.cl.le_refl(bud),
                MvC.cl.redex_spine_go(extra, g, x, st, s0, s5, L4, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, ys4,
                  cx, cy, Mc.Img.quan(q), cx, wa, sz_app, u2 => Lg.Tot.with(R.Funcs(extra), st_after_sp, u2, bud, Mv.Next(x, st, s0, o_hd), Mv.Halt(o_hd)),
                  iv, hsz_le, {==}, hH5, hrx5, hry5, hrq5, hrwh5, hrwa5, hcx5, hl5, hhw5, ef5, hstat5,
                  +se => +Le => +cwhe => +cwae => +hHe => +hrxe => +hrye => +hrqe => +hrwhe => +hrwae => +hwhe => +hle => +hhwe => +efe => +hstate =>
                    MvC.cl.tot_seq_nop(R.Funcs(extra), Mc.M.need(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref())), Mc.M.do([
                        Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wh()))),
                        Mc.M.need(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)),
                          Mc.M.call(
                            Mc.M.do([
                              Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.header(Mc.T.app(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())),
                                Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y())),
                              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
                            Mc.M.do([Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x())])))])),
                      se, bud, Mv.Next(x, st, s0, o_hd), Mv.Halt(o_hd),
                      MvC.cl.redex_head_ref(extra, x, st, s0, se, Le, q, g, a, fs, cx, cy, cwhe, cwae, emove_hd, iv, ok, hsz_le, ef1, efe, hle, hhwe, hstate, hrxe, hrye, hrqe, hrwhe, hrwae, hwhe, hHe))),
                +_ => t => t))))

def cr.gen_when(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hwok: {Lg.Reg(sr, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  +cap: Nat,
  +hok: {A.AO.ok(Hp.Cx.ds(x), s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), cr.gen_do()), Cr.Cir.Stmt.nop{}}, sr,
    Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)):
  MvC.cl.tot_seq_nop(R.Funcs(extra), Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), cr.gen_do()), sr, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0),
    MvC.cl.tot_if_t(R.Funcs(extra), Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), cr.gen_do(), Cr.Cir.Stmt.nop{}, sr, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0), 1,
      MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.wok()), Mc.M.c(0), sr, 0, 0, hwok, {==}), {==},
      cr.lift(extra, cr.gen_do(), x, st, s0, sr, cap, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs), hok,
        cr.gen(extra, x, st, s0, q, g, a, fs, sr, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr))))

# Section: the prim fast paths' selection
# ---------------------------------------

def cr.psel() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.ref())), Mc.M.ne(Mc.M.and(Mc.M.f(3n, Mc.M.g(Mc.R.x())), Mc.M.c(255)), Mc.M.c(0))),
    Mc.M.prim1(),
    Mc.M.when(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.app())), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0))), Mc.M.when(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.c(Mc.T.ref())), Mc.M.ge(Mc.M.and(Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.c(255)), Mc.M.c(12))), Mc.M.prim2())))

def cr.ev_and(+a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, b1: Bool, b2: Bool,
  +ha: {Cr.Cir.eval(a, st) == Some{Bool.to_u32(b1)} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval(b, st) == Some{Bool.to_u32(b2)} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.and(a, b), st) == Some{Bool.to_u32(Bool.and(b1, b2))} : Maybe<&2, U32>}:
  match b1:
    case True{}:
      match b2:
        case True{}:
          MvC.cl.eval_op(Cr.Cir.Op.and{}, a, b, st, 1, 1, ha, hb)
        case False{}:
          MvC.cl.eval_op(Cr.Cir.Op.and{}, a, b, st, 1, 0, ha, hb)
    case False{}:
      match b2:
        case True{}:
          MvC.cl.eval_op(Cr.Cir.Op.and{}, a, b, st, 0, 1, ha, hb)
        case False{}:
          MvC.cl.eval_op(Cr.Cir.Op.and{}, a, b, st, 0, 0, ha, hb)

def cr.when_b(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +st: Cr.Cir.State, +bud: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, b: Bool,
  +he: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(b)} : Maybe<&2, U32>},
  ty: @+h: {b == True{} : Bool} -> Lg.Tot.with(funcs, y, st, bud, Q, H),
  tn: @+h: {b == False{} : Bool} -> Q(st)) -> Lg.Tot.with(funcs, Mc.M.when(c, y), st, bud, Q, H):
  match b:
    case True{}:
      MvC.cl.tot_if_t(funcs, c, y, Cr.Cir.Stmt.nop{}, st, bud, Q, H, 1, he, {==}, ty({==}))
    case False{}:
      MvC.cl.tot_if_f(funcs, c, y, Cr.Cir.Stmt.nop{}, st, bud, Q, H, 0, he, {==}, MvC.cl.tot_nop(funcs, st, bud, Q, H, tn({==})))

def cr.if_b(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt, +st: Cr.Cir.State, +bud: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, b: Bool,
  +he: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(b)} : Maybe<&2, U32>},
  ty: @+h: {b == True{} : Bool} -> Lg.Tot.with(funcs, y, st, bud, Q, H),
  tn: @+h: {b == False{} : Bool} -> Lg.Tot.with(funcs, n, st, bud, Q, H)) -> Lg.Tot.with(funcs, Mc.M.if(c, y, n), st, bud, Q, H):
  match b:
    case True{}:
      MvC.cl.tot_if_t(funcs, c, y, n, st, bud, Q, H, 1, he, {==}, ty({==}))
    case False{}:
      MvC.cl.tot_if_f(funcs, c, y, n, st, bud, Q, H, 0, he, {==}, tn({==}))

# a Tot with Me.Budget, with Budget.c
def cr.wkb(+funcs: List<&2, Cr.Cir.Func>, +stmt: Cr.Cir.Stmt, +s: Cr.Cir.State, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +cap: Nat,
  -P: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  t: Lg.Tot.with(funcs, stmt, s, Me.Budget(x, st, s0), P, H)) -> Lg.Tot.with(funcs, stmt, s, Mv.Budget.c(x, st, s0, cap), P, H):
  Lg.tot.wk.go(funcs, False{}, stmt, s, Me.Budget(x, st, s0), Mv.Budget.c(x, st, s0, cap), P, P, H, H,
    MvC.cl.le_max_r(I.Cells.bytes(Hp.Cx.fi(x), cap), Me.Budget(x, st, s0)), u => h => h, k => u => h => h, t)

# the field 2 of a cell that reads as an App is a cell
def cr.f2_cell(+x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +c: U32, +p: Bk.Quan, +f: Bk.Term, +b: Bk.Term,
  +hH: {Hp.H(x, s, L, rs, fs, []) == True{} : Bool},
  +eat: {Hp.V.at(x, s, c, 0n) == Some{Bk.Term.App{p, f, b}} : Maybe<&2, Bk.Term>},
  +hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c, 0n) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x, s, L) == True{} : Bool}) ->
  {Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}:
  +u = {Bk.Term.App{p, f, b} : Bk.Term}
  +m = Lg.St.cells(s)
  +c2 = Hp.Fd(2n, m, c)
  +etg = Hp.view.tag(U32.to_nat(Lg.St.next(s)), x, m, c, 0n, u, eat)
  +hk = MvC.cl.kid_held_rc.aux(U32.to_nat(Lg.St.next(s)), x, s, L, c, u, 2n, f, 0n, {==}, eat, hrc, hall,
    MvC.cl.vtag_of_ne10(Hp.Tg(m, c), Mc.T.app(), etg, {==}), {==}, {==}, {==}, {==}, {==})
  +hhr = K.bool.and_l(Hp.V.Held(x, s, L, c2, 0n, f) && Hp.V.rc(U32.to_nat(Lg.St.next(s)), m, c2, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m, c2), x, s, L), hk)
  +hhe = K.bool.and_l(Hp.V.Held(x, s, L, c2, 0n, f), Hp.V.rc(U32.to_nat(Lg.St.next(s)), m, c2, 0n), hhr)
  +hin = K.bool.and_l(Hp.V.in(x, s, L, c2), Hp.V.is(Hp.V.at(x, s, c2, 0n), f), hhe)
  MvC.cl.v_in_is_cell(x, s, L, rs, fs, [], c2, hH, hin)

def cr.app_f2_cell(g: Bk.Term, +x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +c: U32,
  +ht: {U32.is_eq(Hp.V.tag(g), Mc.T.app()) == True{} : Bool},
  +hH: {Hp.H(x, s, L, rs, fs, []) == True{} : Bool},
  +eat: {Hp.V.at(x, s, c, 0n) == Some{g} : Maybe<&2, Bk.Term>},
  +hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c, 0n) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x, s, L) == True{} : Bool}) ->
  {Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}:
  match g:
    case Bk.Term.App{+p, +f, +b}:
      cr.f2_cell(x, s, L, rs, fs, c, p, f, b, hH, eat, hrc, hall)
    case Bk.Term.Var{+n0}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)
    case Bk.Term.Ref{+n0}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)
    case Bk.Term.Ann{+n0, +n1}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)
    case Bk.Term.Let{+n0, +n1, +n2}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)
    case Bk.Term.Typ{+n0}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)
    case Bk.Term.Min{+n0, +n1}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)
    case Bk.Term.All{+n0, +n1, +n2}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)
    case Bk.Term.Lam{+n0, +n1}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)
    case Bk.Term.Sig{+n0, +n1, +n2}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)
    case Bk.Term.Tup{+n0, +n1, +n2}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)
    case Bk.Term.Prj{+n0}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)
    case Bk.Term.Enu{+n0}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)
    case Bk.Term.Lab{+n0}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)
    case Bk.Term.Mat{+n0, +n1, +n2}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)
    case Bk.Term.Efq{}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)
    case Bk.Term.Eql{+n0, +n1, +n2}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)
    case Bk.Term.Rfl{}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)
    case Bk.Term.Rwt{+n0, +n1, +n2}:
      K.bool.ff({Lg.St.is_cell(s, Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}, ht)

def cr.fail0(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +sr: Cr.Cir.State,
  +hwok: {Lg.Reg(sr, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}) ->
  PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy)(sr):
  Inl{(hwok, (efr, (enxr, (hstatr, (hrx, (hry, (hrq, hHr)))))))}

def cr.prims(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hwok: {Lg.Reg(sr, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  +cap: Nat,
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), cr.psel()), sr, Mv.Budget.c(x, st, s0, cap), PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)):
  +funcs = R.Funcs(extra)
  +bc = Mv.Budget.c(x, st, s0, cap)
  +m = Lg.St.cells(sr)
  +rs = {[Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}] : List<&2, Hp.Rt>}
  +hcell_x = MvC.cl.rt_head_elim(x, sr, Lr, cx, 0n, g, [Hp.Rt{cy, 0n, a}], fs, [], hHr, {Lg.St.is_cell(sr, cx) == True{} : Bool}, +hc0 => +_ => +_ => +_ => hc0)
  +eat_x = MvC.cl.rt_head_elim(x, sr, Lr, cx, 0n, g, [Hp.Rt{cy, 0n, a}], fs, [], hHr, {Hp.V.at(x, sr, cx, 0n) == Some{g} : Maybe<&2, Bk.Term>}, +_ => +e => +_ => +_ => e)
  +hrc_x = MvC.cl.rt_head_elim(x, sr, Lr, cx, 0n, g, [Hp.Rt{cy, 0n, a}], fs, [], hHr, {Hp.V.rc(U32.to_nat(Lg.St.next(sr)), m, cx, 0n) == True{} : Bool}, +_ => +_ => +r => +_ => r)
  +hall_x = MvC.cl.rt_head_elim(x, sr, Lr, cx, 0n, g, [Hp.Rt{cy, 0n, a}], fs, [], hHr, {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sr)), m, cx), x, sr, Lr) == True{} : Bool}, +_ => +_ => +_ => +l => l)
  +etg_x = Hp.view.tag(U32.to_nat(Lg.St.next(sr)), x, m, cx, 0n, g, eat_x)
  +he_q = MvC.cl.eval_op(Cr.Cir.Op.ne{}, Mc.M.g(Mc.R.q()), Mc.M.c(0), sr, Mc.Img.quan(q), 0, hrq, {==})
  +he_tag = MvC.cl.eval_tag(Mc.M.g(Mc.R.x()), sr, cx, hrx, hcell_x)
  +he_e1 = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.ref()), sr, Hp.Tg(m, cx), Mc.T.ref(), he_tag, {==})
  +he_f3 = MvC.cl.eval_field(3n, Mc.M.g(Mc.R.x()), sr, cx, hrx, hcell_x)
  +he_a = MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.f(3n, Mc.M.g(Mc.R.x())), Mc.M.c(255), sr, Hp.Fd(3n, m, cx), 255, he_f3, {==})
  +he_e2 = MvC.cl.eval_op(Cr.Cir.Op.ne{}, Mc.M.and(Mc.M.f(3n, Mc.M.g(Mc.R.x())), Mc.M.c(255)), Mc.M.c(0), sr, U32.and(Hp.Fd(3n, m, cx), 255), 0, he_a, {==})
  +b1 = U32.is_eq(Hp.Tg(m, cx), Mc.T.ref())
  +b2 = U32.is_ne(U32.and(Hp.Fd(3n, m, cx), 255), 0)
  +he_c1 = cr.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.ref())), Mc.M.ne(Mc.M.and(Mc.M.f(3n, Mc.M.g(Mc.R.x())), Mc.M.c(255)), Mc.M.c(0)), sr, b1, b2, he_e1, he_e2)
  +he_q2 = MvC.cl.eval_q(Mc.M.g(Mc.R.x()), sr, cx, hrx, hcell_x)
  +he_t2 = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.app()), sr, Hp.Tg(m, cx), Mc.T.app(), he_tag, {==})
  +he_n2 = MvC.cl.eval_op(Cr.Cir.Op.ne{}, Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0), sr, Hp.Qn(m, cx), 0, he_q2, {==})
  +b3 = U32.is_eq(Hp.Tg(m, cx), Mc.T.app())
  +b4 = U32.is_ne(Hp.Qn(m, cx), 0)
  +he_c2 = cr.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.app())), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), sr, b3, b4, he_t2, he_n2)
  cr.when_b(funcs, Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), cr.psel(), sr, bc, PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0), U32.is_ne(Mc.Img.quan(q), 0), he_q,
    +hq => cr.if_b(funcs, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.ref())), Mc.M.ne(Mc.M.and(Mc.M.f(3n, Mc.M.g(Mc.R.x())), Mc.M.c(255)), Mc.M.c(0))), Mc.M.prim1(), Mc.M.when(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.app())), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0))), Mc.M.when(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.c(Mc.T.ref())), Mc.M.ge(Mc.M.and(Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.c(255)), Mc.M.c(12))), Mc.M.prim2())), sr, bc, PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0), Bool.and(b1, b2), he_c1,
      +h12 => cr.and2(b1, b2, h12, Lg.Tot.with(funcs, Mc.M.prim1(), sr, bc, PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), +ht => +hp =>
        cr.wkb(funcs, Mc.M.prim1(), sr, x, st, s0, cap, PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0),
          PP.pp.prim1(extra, x, st, s0, q, g, a, fs, sr, Lr, cx, cy, Mv.HaltM(x, s0), iv, ok, hc, eterm, emove0, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr,
            hwok, K.bool.not_t(U32.is_eq(Mc.Img.quan(q), 0), hq), ht, K.bool.not_t(U32.is_eq(U32.and(Hp.Fd(3n, m, cx), 255), 0), hp), hfs))),
      +_ => cr.when_b(funcs, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.app())), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0))), Mc.M.when(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.c(Mc.T.ref())), Mc.M.ge(Mc.M.and(Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.c(255)), Mc.M.c(12))), Mc.M.prim2()), sr, bc, PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0), Bool.and(b3, b4), he_c2,
        +h34 => cr.and2(b3, b4, h34, Lg.Tot.with(funcs, Mc.M.when(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.c(Mc.T.ref())), Mc.M.ge(Mc.M.and(Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.c(255)), Mc.M.c(12))), Mc.M.prim2()), sr, bc, PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), +ht3 => +hq4 =>
          +hvt = Equal.trans(Bool, U32.is_eq(Hp.V.tag(g), Mc.T.app()), U32.is_eq(Hp.Tg(m, cx), Mc.T.app()), True{},
            Equal.sym(Bool, U32.is_eq(Hp.Tg(m, cx), Mc.T.app()), U32.is_eq(Hp.V.tag(g), Mc.T.app()),
              MvC.cl.vtag_eq(Mc.T.app(), {==}, {==}, Hp.Tg(m, cx), g, etg_x)), ht3)
          +c2v = Hp.Fd(2n, m, cx)
          +hcell2 = cr.app_f2_cell(g, x, sr, Lr, rs, fs, cx, hvt, hHr, eat_x, hrc_x, hall_x)
          +he_f2 = MvC.cl.eval_field(2n, Mc.M.g(Mc.R.x()), sr, cx, hrx, hcell_x)
          +he_tag2 = MvC.cl.eval_tag(Mc.M.f(2n, Mc.M.g(Mc.R.x())), sr, c2v, he_f2, hcell2)
          +he_t3 = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.c(Mc.T.ref()), sr, Hp.Tg(m, c2v), Mc.T.ref(), he_tag2, {==})
          +he_f32 = MvC.cl.eval_field(3n, Mc.M.f(2n, Mc.M.g(Mc.R.x())), sr, c2v, he_f2, hcell2)
          +he_a3 = MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.c(255), sr, Hp.Fd(3n, m, c2v), 255, he_f32, {==})
          +he_g3 = MvC.cl.eval_op(Cr.Cir.Op.ge_u{}, Mc.M.and(Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.c(255)), Mc.M.c(12), sr, U32.and(Hp.Fd(3n, m, c2v), 255), 12, he_a3, {==})
          +b5 = U32.is_eq(Hp.Tg(m, c2v), Mc.T.ref())
          +b6 = U32.is_ge(U32.and(Hp.Fd(3n, m, c2v), 255), 12)
          +he_c3 = cr.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.c(Mc.T.ref())), Mc.M.ge(Mc.M.and(Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.c(255)), Mc.M.c(12)), sr, b5, b6, he_t3, he_g3)
          cr.when_b(funcs, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.c(Mc.T.ref())), Mc.M.ge(Mc.M.and(Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.c(255)), Mc.M.c(12))), Mc.M.prim2(), sr, bc, PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0), Bool.and(b5, b6), he_c3,
            +h56 => cr.and2(b5, b6, h56, Lg.Tot.with(funcs, Mc.M.prim2(), sr, bc, PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), +h5 => +h6 =>
              cr.wkb(funcs, Mc.M.prim2(), sr, x, st, s0, cap, PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0),
                P2.pp2.prim2_impl(extra, x, st, s0, q, g, a, fs, sr, Lr, cx, cy, Mv.HaltM(x, s0), iv, ok, hc, eterm, emove0, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr,
                  hwok, K.bool.not_t(U32.is_eq(Mc.Img.quan(q), 0), hq), ht3, K.bool.not_t(U32.is_eq(Hp.Qn(m, cx), 0), hq4), h5,
                  RC.cp.u32_le_of_ge(U32.and(Hp.Fd(3n, m, c2v), 255), 12, h6), hfs))),
            +_ => cr.fail0(x, st, s0, q, g, a, fs, Lr, cx, cy, sr, hwok, efr, enxr, hstatr, hrx, hry, hrq, hHr))),
        +_ => cr.fail0(x, st, s0, q, g, a, fs, Lr, cx, cy, sr, hwok, efr, enxr, hstatr, hrx, hry, hrq, hHr))),
    +_ => cr.fail0(x, st, s0, q, g, a, fs, Lr, cx, cy, sr, hwok, efr, enxr, hstatr, hrx, hry, hrq, hHr))

# Section: the call path after the fast paths
# -------------------------------------------

# Section: the dispatch block (cl.redex_cg_block)
# -----------------------------------------------

def cr.ys0(+q: Bk.Quan, +a: Bk.Term) -> List<&2, A.Ag>:
  [A.Ag{q, El.Quan.live(q), a}]

def cr.ck0(+q: Bk.Quan) -> U32:
  Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))

# c is held in L at s as t, at depth 0, with its counts and cells
def cr.Held(+x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term) -> Bool:
  Hp.V.Held(x, s, L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x, s, L)

# the dispatch registers from the i-th on are 0
def cr.Zeros(+s: Cr.Cir.State, i: Nat) -> Bool:
  match i:
    case 0n:
      U32.is_zero(Lg.St.reg(s, Mc.R.cs())) && U32.is_zero(Lg.St.reg(s, Mc.R.csrc())) &&
        U32.is_zero(Lg.St.reg(s, Mc.R.cnew())) && U32.is_zero(Lg.St.reg(s, Mc.R.cj()))
    case 1n:
      U32.is_zero(Lg.St.reg(s, Mc.R.csrc())) && U32.is_zero(Lg.St.reg(s, Mc.R.cnew())) && U32.is_zero(Lg.St.reg(s, Mc.R.cj()))
    case 2n:
      U32.is_zero(Lg.St.reg(s, Mc.R.cnew())) && U32.is_zero(Lg.St.reg(s, Mc.R.cj()))
    case 3n:
      U32.is_zero(Lg.St.reg(s, Mc.R.cj()))
    case _:
      True{}

# the dispatch registers from the i-th on hold the arguments ys (held), then 0
def cr.Args(+x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, ys: List<&2, A.Ag>, +i: Nat) -> Bool:
  match ys:
    case Nil{}:
      cr.Zeros(s, i)
    case Con{A.Ag{_, _, +t}, rest}:
      cr.Held(x, s, L, Lg.St.reg(s, Mv.Disp.reg(i)), t) && cr.Args(x, s, L, rest, 1n+i)

# after the spine loop: wh is the head's cell, cd the count, and for at most 4
# arguments, ck the mask and cs..cj the arguments
def cr.LoopI(+x: Hp.Cx, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +Lr: List<&2, U32>, +s: Cr.Cir.State, +cw: U32) -> Bool:
  +ys = A.AM.args(g, cr.ys0(q, a))
  +n = List.length(&2, A.Ag, ys)
  cr.Held(x, s, Lr, cw, El.Term.head(g)) && U32.is_eq(Lg.St.reg(s, Mc.R.cd()), Mv.Disp.cd(g, 1)) &&
    Nat.is_eq(U32.to_nat(Mv.Disp.cd(g, 1)), n) &&
    (Bool.not(Nat.is_le(n, 4n)) || (U32.is_eq(Lg.St.reg(s, Mc.R.ck()), Mv.Disp.ck(g, cr.ck0(q))) && cr.Args(x, s, Lr, ys, 0n)))

def cr.LoopOut(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32) -> Cr.Cir.State -> Type:
  s => PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(s) &
    (&cw:U32 -> {Lg.Reg(s, Mc.R.wh()) == Some{cw} : Maybe<&2, U32>} & {cr.LoopI(x, q, g, a, Lr, s, cw) == True{} : Bool})

# the dispatch ran: wok != 0 and the round's outcome
def cr.DoneC(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +cap: Nat) -> Cr.Cir.State -> Type:
  s => &w:U32 -> {Lg.Reg(s, Mc.R.wok()) == Some{w} : Maybe<&2, U32>} & {U32.is_zero(w) == False{} : Bool} &
    Mv.NextMC(x, st, s0, cap)(s)

def cr.P2(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +cap: Nat) -> Cr.Cir.State -> Type:
  s => Or(PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(s), cr.DoneC(x, st, s0, cap)(s))

def cr.gen_rest() -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), cr.gen_do()), Cr.Cir.Stmt.nop{}}

# Fail's facts, kept by a set of a scratch register (CPS)
def cr.fset(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +r: Nat, +v: U32,
  +hrr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.sp())) == True{} : Bool},
  +hrl: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool},
  +hn1: {Nat.is_eq(r, Mc.R.wok()) == False{} : Bool},
  +hn2: {Nat.is_eq(r, Mc.R.x()) == False{} : Bool},
  +hn3: {Nat.is_eq(r, Mc.R.y()) == False{} : Bool},
  +hn4: {Nat.is_eq(r, Mc.R.q()) == False{} : Bool},
  +hwok: {Lg.Reg(u, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  +ef: {Lg.St.first(u) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(u) == Lg.St.next(st) : U32},
  +hstat: {Nat.is_le(Me.Stat(u), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(u, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(u, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(u, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hH: {Hp.H(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  -G: Type,
  k: @+hwok: {Lg.Reg(Lg.St.set(u, r, v), Mc.R.wok()) == Some{0} : Maybe<&2, U32>} -> @+ef: {Lg.St.first(Lg.St.set(u, r, v)) == Lg.St.first(st) : U32} -> @+enx: {Lg.St.next(Lg.St.set(u, r, v)) == Lg.St.next(st) : U32} -> @+hstat: {Nat.is_le(Me.Stat(Lg.St.set(u, r, v)), Me.Stat(st)) == True{} : Bool} -> @+hrx: {Lg.Reg(Lg.St.set(u, r, v), Mc.R.x()) == Some{cx} : Maybe<&2, U32>} -> @+hry: {Lg.Reg(Lg.St.set(u, r, v), Mc.R.y()) == Some{cy} : Maybe<&2, U32>} -> @+hrq: {Lg.Reg(Lg.St.set(u, r, v), Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>} -> @+hH: {Hp.H(x, Lg.St.set(u, r, v), Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} -> G) -> G:
  +lt = MvC.cl.reg_lt(x, u, r, MvC.cl.h_fix(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH), hrl)
  k(PP.pp.reg_keep(u, r, v, Mc.R.wok(), 0, lt, hn1, hwok),
    PP.pp.first_set(st, u, r, v, ef),
    PP.pp.next_set(st, u, r, v, enx),
    PP.pp.stat_set(st, u, r, v, hstat),
    PP.pp.reg_keep(u, r, v, Mc.R.x(), cx, lt, hn2, hrx),
    PP.pp.reg_keep(u, r, v, Mc.R.y(), cy, lt, hn3, hry),
    PP.pp.reg_keep(u, r, v, Mc.R.q(), Mc.Img.quan(q), lt, hn4, hrq),
    Hp.h.set(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], r, v, hH, hrr))

def crl.sreg(+s: Cr.Cir.State, +r: Nat, +v: U32, +q: Nat,
  +lt: {Nat.is_lt(r, Lg.St.nregs(s)) == True{} : Bool}, +hne: {Nat.is_eq(r, q) == False{} : Bool}) ->
  {Lg.St.reg(Lg.St.set(s, r, v), q) == Lg.St.reg(s, q) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Lg.Reg(Lg.St.set(s, r, v), q), Lg.Reg(s, q),
    MvC.cl.reg_set_ne(s, r, v, q, lt, hne))

def crl.dreg_ne(i: Nat, +r: Nat,
  +h0: {Nat.is_eq(r, Mc.R.cs()) == False{} : Bool}, +h1: {Nat.is_eq(r, Mc.R.csrc()) == False{} : Bool},
  +h2: {Nat.is_eq(r, Mc.R.cnew()) == False{} : Bool}, +h3: {Nat.is_eq(r, Mc.R.cj()) == False{} : Bool}) ->
  {Nat.is_eq(r, Mv.Disp.reg(i)) == False{} : Bool}:
  match i:
    case 0n:
      h0
    case 1n:
      h1
    case 2n:
      h2
    case 3n+_:
      h3

def crl.zeros_set.go(i: Nat, +s: Cr.Cir.State, +r: Nat, +v: U32,
  +e0: {Lg.St.reg(s, Mc.R.cs()) == Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cs()) : U32},
  +e1: {Lg.St.reg(s, Mc.R.csrc()) == Lg.St.reg(Lg.St.set(s, r, v), Mc.R.csrc()) : U32},
  +e2: {Lg.St.reg(s, Mc.R.cnew()) == Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cnew()) : U32},
  +e3: {Lg.St.reg(s, Mc.R.cj()) == Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cj()) : U32},
  +h: {cr.Zeros(s, i) == True{} : Bool}) -> {cr.Zeros(Lg.St.set(s, r, v), i) == True{} : Bool}:
  match i:
    case 0n:
      %e0 : {U32.is_zero(_) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.csrc())) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cnew())) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cj())) == True{} : Bool}
      %e1 : {U32.is_zero(Lg.St.reg(s, Mc.R.cs())) && U32.is_zero(_) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cnew())) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cj())) == True{} : Bool}
      %e2 : {U32.is_zero(Lg.St.reg(s, Mc.R.cs())) && U32.is_zero(Lg.St.reg(s, Mc.R.csrc())) && U32.is_zero(_) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cj())) == True{} : Bool}
      %e3 : {U32.is_zero(Lg.St.reg(s, Mc.R.cs())) && U32.is_zero(Lg.St.reg(s, Mc.R.csrc())) && U32.is_zero(Lg.St.reg(s, Mc.R.cnew())) && U32.is_zero(_) == True{} : Bool}
      h
    case 1n:
      %e1 : {U32.is_zero(_) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cnew())) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cj())) == True{} : Bool}
      %e2 : {U32.is_zero(Lg.St.reg(s, Mc.R.csrc())) && U32.is_zero(_) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cj())) == True{} : Bool}
      %e3 : {U32.is_zero(Lg.St.reg(s, Mc.R.csrc())) && U32.is_zero(Lg.St.reg(s, Mc.R.cnew())) && U32.is_zero(_) == True{} : Bool}
      h
    case 2n:
      %e2 : {U32.is_zero(_) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cj())) == True{} : Bool}
      %e3 : {U32.is_zero(Lg.St.reg(s, Mc.R.cnew())) && U32.is_zero(_) == True{} : Bool}
      h
    case 3n:
      %e3 : {U32.is_zero(_) == True{} : Bool}
      h
    case 4n+_:
      {==}


def crl.zeros_set(+s: Cr.Cir.State, +r: Nat, +v: U32, +i: Nat,
  +lt: {Nat.is_lt(r, Lg.St.nregs(s)) == True{} : Bool},
  +h0: {Nat.is_eq(r, Mc.R.cs()) == False{} : Bool}, +h1: {Nat.is_eq(r, Mc.R.csrc()) == False{} : Bool},
  +h2: {Nat.is_eq(r, Mc.R.cnew()) == False{} : Bool}, +h3: {Nat.is_eq(r, Mc.R.cj()) == False{} : Bool},
  +h: {cr.Zeros(s, i) == True{} : Bool}) -> {cr.Zeros(Lg.St.set(s, r, v), i) == True{} : Bool}:
  +s2 = Lg.St.set(s, r, v)
  crl.zeros_set.go(i, s, r, v,
    Equal.sym(U32, Lg.St.reg(s2, Mc.R.cs()), Lg.St.reg(s, Mc.R.cs()), crl.sreg(s, r, v, Mc.R.cs(), lt, h0)),
    Equal.sym(U32, Lg.St.reg(s2, Mc.R.csrc()), Lg.St.reg(s, Mc.R.csrc()), crl.sreg(s, r, v, Mc.R.csrc(), lt, h1)),
    Equal.sym(U32, Lg.St.reg(s2, Mc.R.cnew()), Lg.St.reg(s, Mc.R.cnew()), crl.sreg(s, r, v, Mc.R.cnew(), lt, h2)),
    Equal.sym(U32, Lg.St.reg(s2, Mc.R.cj()), Lg.St.reg(s, Mc.R.cj()), crl.sreg(s, r, v, Mc.R.cj(), lt, h3)), h)

def crl.args_set(ys: List<&2, A.Ag>, +x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +i: Nat, +r: Nat, +v: U32,
  +lt: {Nat.is_lt(r, Lg.St.nregs(s)) == True{} : Bool},
  +h0: {Nat.is_eq(r, Mc.R.cs()) == False{} : Bool}, +h1: {Nat.is_eq(r, Mc.R.csrc()) == False{} : Bool},
  +h2: {Nat.is_eq(r, Mc.R.cnew()) == False{} : Bool}, +h3: {Nat.is_eq(r, Mc.R.cj()) == False{} : Bool},
  +h: {cr.Args(x, s, L, ys, i) == True{} : Bool}) -> {cr.Args(x, Lg.St.set(s, r, v), L, ys, i) == True{} : Bool}:
  match ys:
    case Nil{}:
      crl.zeros_set(s, r, v, i, lt, h0, h1, h2, h3, h)
    case Con{A.Ag{_, _, +t}, rest}:
      +s2 = Lg.St.set(s, r, v)
      +c = Lg.St.reg(s, Mv.Disp.reg(i))
      +e = Equal.sym(U32, Lg.St.reg(s2, Mv.Disp.reg(i)), c, crl.sreg(s, r, v, Mv.Disp.reg(i), lt, crl.dreg_ne(i, r, h0, h1, h2, h3)))
      +hl = K.bool.and_l(cr.Held(x, s, L, c, t), cr.Args(x, s, L, rest, 1n+i), h)
      +hr = K.bool.and_r(cr.Held(x, s, L, c, t), cr.Args(x, s, L, rest, 1n+i), h)
      %e : {cr.Held(x, s2, L, _, t) && cr.Args(x, s2, L, rest, 1n+i) == True{} : Bool}
      K.bool.and_i(cr.Held(x, s2, L, c, t), cr.Args(x, s2, L, rest, 1n+i),
        MvC.cl.hkid_set(s, x, L, r, v, c, t, hl),
        crl.args_set(rest, x, s, L, 1n+i, r, v, lt, h0, h1, h2, h3, hr))

def crl.or_not_l(a: Bool, -b: Bool, +h: {Bool.not(a) || b == True{} : Bool}, +ha: {a == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.bool.ff({b == True{} : Bool}, ha)


# The spine loop (cr.loop)
# ------------------------

def crl.cond() -> Cr.Cir.Expr:
  Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.app()))

def crl.do5() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.cj(), Mc.M.g(Mc.R.cnew())),
    Mc.M.set(Mc.R.cnew(), Mc.M.g(Mc.R.csrc())),
    Mc.M.set(Mc.R.csrc(), Mc.M.g(Mc.R.cs())),
    Mc.M.set(Mc.R.cs(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))),
    Mc.M.set(Mc.R.ck(), Mc.M.or(Mc.M.shl(Mc.M.g(Mc.R.ck()), Mc.M.c(1)), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))])

def crl.whn() -> Cr.Cir.Stmt:
  Mc.M.when(Mc.M.le(Mc.M.g(Mc.R.cd()), Mc.M.c(4)), crl.do5())

def crl.wht() -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.f(2n, Mc.M.g(Mc.R.wh()))), Cr.Cir.Stmt.nop{}}

def crl.body() -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cd(), Mc.M.add(Mc.M.g(Mc.R.cd()), Mc.M.c(1))), Cr.Cir.Stmt.seq{crl.whn(), crl.wht()}}

def crl.S(+ra: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32, +first: U32, +image: U32, +pages: U32, +limit: U32,
  +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32) -> Cr.Cir.State:
  Cr.Cir.State{ra, cells, free, next, first, image, pages, limit, input, out, outn}

def crl.sreg_eq(+s: Cr.Cir.State, +r: Nat, +v: U32, +lt: {Nat.is_lt(r, Lg.St.nregs(s)) == True{} : Bool}) ->
  {Lg.St.reg(Lg.St.set(s, r, v), r) == v : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Lg.Reg(Lg.St.set(s, r, v), r), Some{v}, MvC.cl.reg_set_eq(s, r, v, lt))

def crl.reg_of(+s: Cr.Cir.State, +r: Nat, +v: U32, +h: {Lg.Reg(s, r) == Some{v} : Maybe<&2, U32>}) -> {Lg.St.reg(s, r) == v : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Lg.Reg(s, r), Some{v}, h)

def crl.ofT(b: Bool, h: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, h)

def crl.h_in(+x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term, +hw: {cr.Held(x, s, L, c, t) == True{} : Bool}) ->
  {Hp.V.in(x, s, L, c) == True{} : Bool}:
  +hr = K.bool.and_l(Hp.V.Held(x, s, L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x, s, L), hw)
  +hh = K.bool.and_l(Hp.V.Held(x, s, L, c, 0n, t), Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c, 0n), hr)
  K.bool.and_l(Hp.V.in(x, s, L, c), Hp.V.is(Hp.V.at(x, s, c, 0n), t), hh)

def crl.h_at(+x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term, +hw: {cr.Held(x, s, L, c, t) == True{} : Bool}) ->
  {Hp.V.at(x, s, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}:
  +hr = K.bool.and_l(Hp.V.Held(x, s, L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x, s, L), hw)
  +hh = K.bool.and_l(Hp.V.Held(x, s, L, c, 0n, t), Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c, 0n), hr)
  MvC.cl.v_is_eq(Hp.V.at(x, s, c, 0n), t, K.bool.and_r(Hp.V.in(x, s, L, c), Hp.V.is(Hp.V.at(x, s, c, 0n), t), hh))

def crl.h_rc(+x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term, +hw: {cr.Held(x, s, L, c, t) == True{} : Bool}) ->
  {Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c, 0n) == True{} : Bool}:
  +hr = K.bool.and_l(Hp.V.Held(x, s, L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x, s, L), hw)
  K.bool.and_r(Hp.V.Held(x, s, L, c, 0n, t), Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c, 0n), hr)

def crl.h_all(+x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term, +hw: {cr.Held(x, s, L, c, t) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x, s, L) == True{} : Bool}:
  K.bool.and_r(Hp.V.Held(x, s, L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x, s, L), hw)


# two states that differ only in their registers hold the same cells
def crl.all_in(ps: List<&2, U32>, +x: Hp.Cx, +L: List<&2, U32>, +ra: List<&2, U32>, +rb: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32, +first: U32, +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32) ->
  {Hp.V.all.in(ps, x, crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), L) == Hp.V.all.in(ps, x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, rest}:
      Equal.cong(Bool, Bool, z => Hp.V.in(x, crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), L, p) && z, Hp.V.all.in(rest, x, crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), L), Hp.V.all.in(rest, x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L),
        crl.all_in(rest, x, L, ra, rb, cells, free, next, first, image, pages, limit, input, out, outn))

def crl.held(+x: Hp.Cx, +L: List<&2, U32>, +c: U32, +t: Bk.Term, +ra: List<&2, U32>, +rb: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32, +first: U32, +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +h: {cr.Held(x, crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), L, c, t) == True{} : Bool}) -> {cr.Held(x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L, c, t) == True{} : Bool}:
  %crl.all_in(Hp.V.cells(U32.to_nat(next), cells, c), x, L, ra, rb, cells, free, next, first, image, pages, limit, input, out, outn) :
    {Hp.V.Held(x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L, c, 0n, t) && Hp.V.rc(U32.to_nat(next), cells, c, 0n) && _ == True{} : Bool}
  h

# the dispatch registers shifted by one (cj := cnew, cnew := csrc, csrc := cs)
def crl.shift(ys: List<&2, A.Ag>, i: Nat, +x: Hp.Cx, +L: List<&2, U32>, +ra: List<&2, U32>, +rb: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32, +first: U32, +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +e1: {Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cs()) == Lg.St.reg(crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.csrc()) : U32},
  +e2: {Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.csrc()) == Lg.St.reg(crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cnew()) : U32},
  +e3: {Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cnew()) == Lg.St.reg(crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cj()) : U32},
  hb: N.Le(List.length(&2, A.Ag, ys), LP.lp.room(i)),
  +h: {cr.Args(x, crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), L, ys, i) == True{} : Bool}) -> {cr.Args(x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L, ys, 1n+i) == True{} : Bool}:
  match ys:
    case Nil{}:
      match i:
        case 0n:
          %e1 : {U32.is_zero(_) && U32.is_zero(Lg.St.reg(crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cnew())) && U32.is_zero(Lg.St.reg(crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cj())) == True{} : Bool}
          %e2 : {U32.is_zero(Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cs())) && U32.is_zero(_) && U32.is_zero(Lg.St.reg(crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cj())) == True{} : Bool}
          %e3 : {U32.is_zero(Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cs())) && U32.is_zero(Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.csrc())) && U32.is_zero(_) == True{} : Bool}
          K.bool.and_l(U32.is_zero(Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cs())) && U32.is_zero(Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.csrc())) && U32.is_zero(Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cnew())),
            U32.is_zero(Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cj())), h)
        case 1n:
          %e2 : {U32.is_zero(_) && U32.is_zero(Lg.St.reg(crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cj())) == True{} : Bool}
          %e3 : {U32.is_zero(Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.csrc())) && U32.is_zero(_) == True{} : Bool}
          K.bool.and_l(U32.is_zero(Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.csrc())) && U32.is_zero(Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cnew())),
            U32.is_zero(Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cj())), h)
        case 2n:
          %e3 : {U32.is_zero(_) == True{} : Bool}
          K.bool.and_l(U32.is_zero(Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cnew())), U32.is_zero(Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cj())), h)
        case 3n+_:
          {==}
    case Con{A.Ag{+aq, +ak, +t}, rest}:
      match i:
        case 0n:
          %e1 : {cr.Held(x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L, _, t) && cr.Args(x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L, rest, 2n) == True{} : Bool}
          K.bool.and_i(cr.Held(x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L, Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cs()), t), cr.Args(x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L, rest, 2n),
            crl.held(x, L, Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cs()), t, ra, rb, cells, free, next, first, image, pages, limit, input, out, outn,
              K.bool.and_l(cr.Held(x, crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), L, Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cs()), t), cr.Args(x, crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), L, rest, 1n), h)),
            crl.shift(rest, 1n, x, L, ra, rb, cells, free, next, first, image, pages, limit, input, out, outn, e1, e2, e3, hb,
              K.bool.and_r(cr.Held(x, crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), L, Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cs()), t), cr.Args(x, crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), L, rest, 1n), h)))
        case 1n:
          %e2 : {cr.Held(x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L, _, t) && cr.Args(x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L, rest, 3n) == True{} : Bool}
          K.bool.and_i(cr.Held(x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L, Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.csrc()), t), cr.Args(x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L, rest, 3n),
            crl.held(x, L, Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.csrc()), t, ra, rb, cells, free, next, first, image, pages, limit, input, out, outn,
              K.bool.and_l(cr.Held(x, crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), L, Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.csrc()), t), cr.Args(x, crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), L, rest, 2n), h)),
            crl.shift(rest, 2n, x, L, ra, rb, cells, free, next, first, image, pages, limit, input, out, outn, e1, e2, e3, hb,
              K.bool.and_r(cr.Held(x, crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), L, Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.csrc()), t), cr.Args(x, crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), L, rest, 2n), h)))
        case 2n:
          %e3 : {cr.Held(x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L, _, t) && cr.Args(x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L, rest, 4n) == True{} : Bool}
          K.bool.and_i(cr.Held(x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L, Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cnew()), t), cr.Args(x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L, rest, 4n),
            crl.held(x, L, Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cnew()), t, ra, rb, cells, free, next, first, image, pages, limit, input, out, outn,
              K.bool.and_l(cr.Held(x, crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), L, Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cnew()), t), cr.Args(x, crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), L, rest, 3n), h)),
            crl.shift(rest, 3n, x, L, ra, rb, cells, free, next, first, image, pages, limit, input, out, outn, e1, e2, e3, hb,
              K.bool.and_r(cr.Held(x, crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), L, Lg.St.reg(crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), Mc.R.cnew()), t), cr.Args(x, crl.S(ra, cells, free, next, first, image, pages, limit, input, out, outn), L, rest, 3n), h)))
        case 3n+r:
          Empty.absurd({cr.Args(x, crl.S(rb, cells, free, next, first, image, pages, limit, input, out, outn), L, Con{A.Ag{aq, ak, t}, rest}, 4n+r) == True{} : Bool}, hb)

# the invariant's last part, kept by a set of a register that is not a dispatch one
def crl.hk_set(b: Bool, +c: Bool, ys: List<&2, A.Ag>, +x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: U32,
  +lt: {Nat.is_lt(r, Lg.St.nregs(s)) == True{} : Bool},
  +h0: {Nat.is_eq(r, Mc.R.cs()) == False{} : Bool}, +h1: {Nat.is_eq(r, Mc.R.csrc()) == False{} : Bool},
  +h2: {Nat.is_eq(r, Mc.R.cnew()) == False{} : Bool}, +h3: {Nat.is_eq(r, Mc.R.cj()) == False{} : Bool},
  +h: {Bool.not(b) || (c && cr.Args(x, s, L, ys, 0n)) == True{} : Bool}) ->
  {Bool.not(b) || (c && cr.Args(x, Lg.St.set(s, r, v), L, ys, 0n)) == True{} : Bool}:
  match b:
    case True{}:
      K.bool.and_i(c, cr.Args(x, Lg.St.set(s, r, v), L, ys, 0n), K.bool.and_l(c, cr.Args(x, s, L, ys, 0n), h),
        crl.args_set(ys, x, s, L, 0n, r, v, lt, h0, h1, h2, h3, K.bool.and_r(c, cr.Args(x, s, L, ys, 0n), h)))
    case False{}:
      {==}


# the rest of the loop, after one App: the next round
def crl.Rec(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +s0: A.AS, +cap: Nat, +p: Bk.Quan, +f: Bk.Term, +arg: Bk.Term, +ys: List<&2, A.Ag>, +cdn: U32) -> Type:
  @+s7: Cr.Cir.State -> @+cf: U32 -> @+ckn: U32 ->
  @+hwok: {Lg.Reg(s7, Mc.R.wok()) == Some{0} : Maybe<&2, U32>} -> @+ef: {Lg.St.first(s7) == Lg.St.first(st) : U32} ->
  @+enx: {Lg.St.next(s7) == Lg.St.next(st) : U32} -> @+hstat: {Nat.is_le(Me.Stat(s7), Me.Stat(st)) == True{} : Bool} ->
  @+hrx: {Lg.Reg(s7, Mc.R.x()) == Some{cx} : Maybe<&2, U32>} -> @+hry: {Lg.Reg(s7, Mc.R.y()) == Some{cy} : Maybe<&2, U32>} ->
  @+hrq: {Lg.Reg(s7, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>} ->
  @+hH: {Hp.H(x, s7, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} ->
  @+hrwh: {Lg.Reg(s7, Mc.R.wh()) == Some{cf} : Maybe<&2, U32>} -> @+hrcd: {Lg.Reg(s7, Mc.R.cd()) == Some{cdn} : Maybe<&2, U32>} ->
  @+hrck: {Lg.Reg(s7, Mc.R.ck()) == Some{ckn} : Maybe<&2, U32>} ->
  @+hw: {cr.Held(x, s7, Lr, cf, f) == True{} : Bool} ->
  @+hk: {Bool.not(Nat.is_le(1n+List.length(&2, A.Ag, ys), 4n)) || (U32.is_eq(Mv.Disp.ck(f, ckn), Mv.Disp.ck(g, cr.ck0(q))) && cr.Args(x, s7, Lr, Con{A.Ag{p, El.Quan.live(p), arg}, ys}, 0n)) == True{} : Bool} ->
  Lg.Tot.with(R.Funcs(extra), cr.spine(), s7, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0))


# wh := f2(wh), then the next round
def crl.tail(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +s0: A.AS, +cap: Nat, +p: Bk.Quan, +f: Bk.Term, +arg: Bk.Term, +ys: List<&2, A.Ag>, +z: Cr.Cir.State, +cw: U32, +cdn: U32, +ckn: U32,
  +hwok: {Lg.Reg(z, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  +ef: {Lg.St.first(z) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(z) == Lg.St.next(st) : U32},
  +hstat: {Nat.is_le(Me.Stat(z), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(z, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(z, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(z, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hH: {Hp.H(x, z, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hrwh: {Lg.Reg(z, Mc.R.wh()) == Some{cw} : Maybe<&2, U32>},
  +hrcd: {Lg.Reg(z, Mc.R.cd()) == Some{cdn} : Maybe<&2, U32>},
  +hrck: {Lg.Reg(z, Mc.R.ck()) == Some{ckn} : Maybe<&2, U32>},
  +hw: {cr.Held(x, z, Lr, cw, Bk.Term.App{p, f, arg}) == True{} : Bool},
  +hk: {Bool.not(Nat.is_le(1n+List.length(&2, A.Ag, ys), 4n)) || (U32.is_eq(Mv.Disp.ck(f, ckn), Mv.Disp.ck(g, cr.ck0(q))) && cr.Args(x, z, Lr, Con{A.Ag{p, El.Quan.live(p), arg}, ys}, 0n)) == True{} : Bool},
  rec: crl.Rec(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, p, f, arg, ys, cdn)) ->
  Lg.Tot.with(R.Funcs(extra), crl.wht(), z, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)):
  +u = {Bk.Term.App{p, f, arg} : Bk.Term}
  +eat = crl.h_at(x, z, Lr, cw, u, hw)
  +hcell = MvC.cl.v_in_is_cell(x, z, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], cw, hH, crl.h_in(x, z, Lr, cw, u, hw))
  +etg = Hp.view.tag(U32.to_nat(Lg.St.next(z)), x, Lg.St.cells(z), cw, 0n, u, eat)
  +hf = MvC.cl.kid_held_rc.aux(U32.to_nat(Lg.St.next(z)), x, z, Lr, cw, u, 2n, f, 0n, {==}, eat, crl.h_rc(x, z, Lr, cw, u, hw), crl.h_all(x, z, Lr, cw, u, hw),
    MvC.cl.vtag_of_ne10(Hp.Tg(Lg.St.cells(z), cw), Mc.T.app(), etg, {==}), {==}, {==}, {==}, {==}, {==})
  +cf = Hp.Fd(2n, Lg.St.cells(z), cw)
  +he = MvC.cl.eval_field(2n, Mc.M.g(Mc.R.wh()), z, cw, hrwh, hcell)
  +lt = MvC.cl.reg_lt(x, z, Mc.R.wh(), MvC.cl.h_fix(x, z, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH), {==})
  +s7 = Lg.St.set(z, Mc.R.wh(), cf)
  MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.wh(), Mc.M.f(2n, Mc.M.g(Mc.R.wh())), Cr.Cir.Stmt.nop{}, z, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0), cf, he, lt,
    cr.fset(x, st, q, g, a, fs, Lr, cx, cy, z, Mc.R.wh(), cf, {==}, {==}, {==}, {==}, {==}, {==}, hwok, ef, enx, hstat, hrx, hry, hrq, hH,
      Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.nop{}, s7, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)),
      +hwok_7 => +ef_7 => +enx_7 => +hstat_7 => +hrx_7 => +hry_7 => +hrq_7 => +hH_7 =>
      MvC.cl.tot_nop(R.Funcs(extra), s7, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0),
        rec(s7, cf, ckn, hwok_7, ef_7, enx_7, hstat_7, hrx_7, hry_7, hrq_7, hH_7,
          MvC.cl.reg_set_eq(z, Mc.R.wh(), cf, lt),
          PP.pp.reg_keep(z, Mc.R.wh(), cf, Mc.R.cd(), cdn, lt, {==}, hrcd),
          PP.pp.reg_keep(z, Mc.R.wh(), cf, Mc.R.ck(), ckn, lt, {==}, hrck),
          MvC.cl.hkid_set(z, x, Lr, Mc.R.wh(), cf, cf, f, hf),
          crl.hk_set(Nat.is_le(1n+List.length(&2, A.Ag, ys), 4n), U32.is_eq(Mv.Disp.ck(f, ckn), Mv.Disp.ck(g, cr.ck0(q))), Con{A.Ag{p, El.Quan.live(p), arg}, ys}, x, z, Lr, Mc.R.wh(), cf, lt,
            {==}, {==}, {==}, {==}, hk)))))


# the when's body (cd <= 4): shift the dispatch registers, cs := the argument, ck := its bit
def crl.tb(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +s0: A.AS, +cap: Nat, +p: Bk.Quan, +f: Bk.Term, +arg: Bk.Term, +ys: List<&2, A.Ag>, s1: Cr.Cir.State, +cw: U32, +cdn: U32, +ckv: U32,
  +hwok: {Lg.Reg(s1, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  +ef: {Lg.St.first(s1) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(s1) == Lg.St.next(st) : U32},
  +hstat: {Nat.is_le(Me.Stat(s1), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(s1, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(s1, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(s1, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hH: {Hp.H(x, s1, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hrwh: {Lg.Reg(s1, Mc.R.wh()) == Some{cw} : Maybe<&2, U32>},
  +hrcd: {Lg.Reg(s1, Mc.R.cd()) == Some{cdn} : Maybe<&2, U32>},
  +hrck: {Lg.Reg(s1, Mc.R.ck()) == Some{ckv} : Maybe<&2, U32>},
  +hw: {cr.Held(x, s1, Lr, cw, Bk.Term.App{p, f, arg}) == True{} : Bool},
  +hk1: {U32.is_eq(Mv.Disp.ck(Bk.Term.App{p, f, arg}, ckv), Mv.Disp.ck(g, cr.ck0(q))) && cr.Args(x, s1, Lr, ys, 0n) == True{} : Bool},
  hb3: N.Le(List.length(&2, A.Ag, ys), 3n),
  rec: crl.Rec(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, p, f, arg, ys, cdn)) ->
  Lg.Tot.with(R.Funcs(extra), crl.do5(), s1, Mv.Budget.c(x, st, s0, cap), z2 => Lg.Tot.with(R.Funcs(extra), crl.wht(), z2, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)):
  match s1:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +sa = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +u = {Bk.Term.App{p, f, arg} : Bk.Term}
      +eat = crl.h_at(x, sa, Lr, cw, u, hw)
      +hcell = MvC.cl.v_in_is_cell(x, sa, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], cw, hH, crl.h_in(x, sa, Lr, cw, u, hw))
      +etg = Hp.view.tag(U32.to_nat(next), x, cells, cw, 0n, u, eat)
      +harg = MvC.cl.kid_held_rc.aux(U32.to_nat(next), x, sa, Lr, cw, u, 3n, arg, 0n, {==}, eat, crl.h_rc(x, sa, Lr, cw, u, hw), crl.h_all(x, sa, Lr, cw, u, hw),
        MvC.cl.vtag_of_ne10(Hp.Tg(cells, cw), Mc.T.app(), etg, {==}), {==}, {==}, {==}, {==}, {==})
      +v2 = Lg.St.reg(sa, Mc.R.cnew())
      +lt2 = MvC.cl.reg_lt(x, sa, Mc.R.cj(), MvC.cl.h_fix(x, sa, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH), {==})
      +s2 = Lg.St.set(sa, Mc.R.cj(), v2)
      MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.cj(), Mc.M.g(Mc.R.cnew()), Mc.M.do([Mc.M.set(Mc.R.cnew(), Mc.M.g(Mc.R.csrc())), Mc.M.set(Mc.R.csrc(), Mc.M.g(Mc.R.cs())), Mc.M.set(Mc.R.cs(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))), Mc.M.set(Mc.R.ck(), Mc.M.or(Mc.M.shl(Mc.M.g(Mc.R.ck()), Mc.M.c(1)), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))]), sa, Mv.Budget.c(x, st, s0, cap), z2 => Lg.Tot.with(R.Funcs(extra), crl.wht(), z2, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)), Mv.HaltM(x, s0), v2, Lg.reg.some(sa, Mc.R.cnew(), MvC.cl.reg_lt(x, sa, Mc.R.cnew(), MvC.cl.h_fix(x, sa, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH), {==})), lt2,
        cr.fset(x, st, q, g, a, fs, Lr, cx, cy, sa, Mc.R.cj(), v2, {==}, {==}, {==}, {==}, {==}, {==}, hwok, ef, enx, hstat, hrx, hry, hrq, hH,
          Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.set(Mc.R.cnew(), Mc.M.g(Mc.R.csrc())), Mc.M.set(Mc.R.csrc(), Mc.M.g(Mc.R.cs())), Mc.M.set(Mc.R.cs(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))), Mc.M.set(Mc.R.ck(), Mc.M.or(Mc.M.shl(Mc.M.g(Mc.R.ck()), Mc.M.c(1)), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))]), s2, Mv.Budget.c(x, st, s0, cap), z2 => Lg.Tot.with(R.Funcs(extra), crl.wht(), z2, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)),
          +hwok_2 => +ef_2 => +enx_2 => +hstat_2 => +hrx_2 => +hry_2 => +hrq_2 => +hH_2 =>
          +v3 = Lg.St.reg(s2, Mc.R.csrc())
          +lt3 = MvC.cl.reg_lt(x, s2, Mc.R.cnew(), MvC.cl.h_fix(x, s2, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_2), {==})
          +s3 = Lg.St.set(s2, Mc.R.cnew(), v3)
          MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.cnew(), Mc.M.g(Mc.R.csrc()), Mc.M.do([Mc.M.set(Mc.R.csrc(), Mc.M.g(Mc.R.cs())), Mc.M.set(Mc.R.cs(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))), Mc.M.set(Mc.R.ck(), Mc.M.or(Mc.M.shl(Mc.M.g(Mc.R.ck()), Mc.M.c(1)), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))]), s2, Mv.Budget.c(x, st, s0, cap), z2 => Lg.Tot.with(R.Funcs(extra), crl.wht(), z2, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)), Mv.HaltM(x, s0), v3, Lg.reg.some(s2, Mc.R.csrc(), MvC.cl.reg_lt(x, s2, Mc.R.csrc(), MvC.cl.h_fix(x, s2, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_2), {==})), lt3,
            cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s2, Mc.R.cnew(), v3, {==}, {==}, {==}, {==}, {==}, {==}, hwok_2, ef_2, enx_2, hstat_2, hrx_2, hry_2, hrq_2, hH_2,
              Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.set(Mc.R.csrc(), Mc.M.g(Mc.R.cs())), Mc.M.set(Mc.R.cs(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))), Mc.M.set(Mc.R.ck(), Mc.M.or(Mc.M.shl(Mc.M.g(Mc.R.ck()), Mc.M.c(1)), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))]), s3, Mv.Budget.c(x, st, s0, cap), z2 => Lg.Tot.with(R.Funcs(extra), crl.wht(), z2, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)),
              +hwok_3 => +ef_3 => +enx_3 => +hstat_3 => +hrx_3 => +hry_3 => +hrq_3 => +hH_3 =>
              +v4 = Lg.St.reg(s3, Mc.R.cs())
              +lt4 = MvC.cl.reg_lt(x, s3, Mc.R.csrc(), MvC.cl.h_fix(x, s3, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_3), {==})
              +s4 = Lg.St.set(s3, Mc.R.csrc(), v4)
              MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.csrc(), Mc.M.g(Mc.R.cs()), Mc.M.do([Mc.M.set(Mc.R.cs(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))), Mc.M.set(Mc.R.ck(), Mc.M.or(Mc.M.shl(Mc.M.g(Mc.R.ck()), Mc.M.c(1)), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))]), s3, Mv.Budget.c(x, st, s0, cap), z2 => Lg.Tot.with(R.Funcs(extra), crl.wht(), z2, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)), Mv.HaltM(x, s0), v4, Lg.reg.some(s3, Mc.R.cs(), MvC.cl.reg_lt(x, s3, Mc.R.cs(), MvC.cl.h_fix(x, s3, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_3), {==})), lt4,
                cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s3, Mc.R.csrc(), v4, {==}, {==}, {==}, {==}, {==}, {==}, hwok_3, ef_3, enx_3, hstat_3, hrx_3, hry_3, hrq_3, hH_3,
                  Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.set(Mc.R.cs(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))), Mc.M.set(Mc.R.ck(), Mc.M.or(Mc.M.shl(Mc.M.g(Mc.R.ck()), Mc.M.c(1)), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))]), s4, Mv.Budget.c(x, st, s0, cap), z2 => Lg.Tot.with(R.Funcs(extra), crl.wht(), z2, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)),
                  +hwok_4 => +ef_4 => +enx_4 => +hstat_4 => +hrx_4 => +hry_4 => +hrq_4 => +hH_4 =>
                  +hrwh4 = PP.pp.reg_keep(s3, Mc.R.csrc(), v4, Mc.R.wh(), cw, lt4, {==}, PP.pp.reg_keep(s2, Mc.R.cnew(), v3, Mc.R.wh(), cw, lt3, {==}, PP.pp.reg_keep(sa, Mc.R.cj(), v2, Mc.R.wh(), cw, lt2, {==}, hrwh)))
                  +lt5 = MvC.cl.reg_lt(x, s4, Mc.R.cs(), MvC.cl.h_fix(x, s4, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_4), {==})
                  +s5 = Lg.St.set(s4, Mc.R.cs(), Hp.Fd(3n, cells, cw))
                  MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.cs(), Mc.M.f(3n, Mc.M.g(Mc.R.wh())), Mc.M.do([Mc.M.set(Mc.R.ck(), Mc.M.or(Mc.M.shl(Mc.M.g(Mc.R.ck()), Mc.M.c(1)), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))]), s4, Mv.Budget.c(x, st, s0, cap), z2 => Lg.Tot.with(R.Funcs(extra), crl.wht(), z2, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)), Mv.HaltM(x, s0), Hp.Fd(3n, cells, cw), MvC.cl.eval_field(3n, Mc.M.g(Mc.R.wh()), s4, cw, hrwh4, hcell), lt5,
                    cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s4, Mc.R.cs(), Hp.Fd(3n, cells, cw), {==}, {==}, {==}, {==}, {==}, {==}, hwok_4, ef_4, enx_4, hstat_4, hrx_4, hry_4, hrq_4, hH_4,
                      Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.set(Mc.R.ck(), Mc.M.or(Mc.M.shl(Mc.M.g(Mc.R.ck()), Mc.M.c(1)), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))]), s5, Mv.Budget.c(x, st, s0, cap), z2 => Lg.Tot.with(R.Funcs(extra), crl.wht(), z2, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)),
                      +hwok_5 => +ef_5 => +enx_5 => +hstat_5 => +hrx_5 => +hry_5 => +hrq_5 => +hH_5 =>
                      +hrwh5 = PP.pp.reg_keep(s4, Mc.R.cs(), Hp.Fd(3n, cells, cw), Mc.R.wh(), cw, lt5, {==}, PP.pp.reg_keep(s3, Mc.R.csrc(), v4, Mc.R.wh(), cw, lt4, {==}, PP.pp.reg_keep(s2, Mc.R.cnew(), v3, Mc.R.wh(), cw, lt3, {==}, PP.pp.reg_keep(sa, Mc.R.cj(), v2, Mc.R.wh(), cw, lt2, {==}, hrwh))))
                      +hrck5 = PP.pp.reg_keep(s4, Mc.R.cs(), Hp.Fd(3n, cells, cw), Mc.R.ck(), ckv, lt5, {==}, PP.pp.reg_keep(s3, Mc.R.csrc(), v4, Mc.R.ck(), ckv, lt4, {==}, PP.pp.reg_keep(s2, Mc.R.cnew(), v3, Mc.R.ck(), ckv, lt3, {==}, PP.pp.reg_keep(sa, Mc.R.cj(), v2, Mc.R.ck(), ckv, lt2, {==}, hrck))))
                      +e_shl = MvC.cl.eval_op(Cr.Cir.Op.shl{}, Mc.M.g(Mc.R.ck()), Mc.M.c(1), s5, ckv, 1, hrck5, {==})
                      +e_q = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.q(Mc.M.g(Mc.R.wh())), s5), Some{Hp.Qn(cells, cw)}, Some{Mc.Img.quan(p)},
                        MvC.cl.eval_q(Mc.M.g(Mc.R.wh()), s5, cw, hrwh5, hcell),
                        Equal.cong(U32, Maybe<&2, U32>, w => Some{w}, Hp.Qn(cells, cw), Mc.Img.quan(p), MvC.cl.tm_app_q(U32.to_nat(next), x, cells, cw, p, f, arg, eat)))
                      +e_ne = MvC.cl.eval_op(Cr.Cir.Op.ne{}, Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0), s5, Mc.Img.quan(p), 0, e_q, {==})
                      +ckn = Cr.Cir.op.eval(Cr.Cir.Op.or{}, Cr.Cir.op.eval(Cr.Cir.Op.shl{}, ckv, 1), Cr.Cir.op.eval(Cr.Cir.Op.ne{}, Mc.Img.quan(p), 0))
                      +e_ck = MvC.cl.eval_op(Cr.Cir.Op.or{}, Mc.M.shl(Mc.M.g(Mc.R.ck()), Mc.M.c(1)), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0)), s5,
                        Cr.Cir.op.eval(Cr.Cir.Op.shl{}, ckv, 1), Cr.Cir.op.eval(Cr.Cir.Op.ne{}, Mc.Img.quan(p), 0), e_shl, e_ne)
                      +lt6 = MvC.cl.reg_lt(x, s5, Mc.R.ck(), MvC.cl.h_fix(x, s5, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_5), {==})
                      +s6 = Lg.St.set(s5, Mc.R.ck(), ckn)
                      MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.ck(), Mc.M.or(Mc.M.shl(Mc.M.g(Mc.R.ck()), Mc.M.c(1)), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))), Cr.Cir.Stmt.nop{}, s5, Mv.Budget.c(x, st, s0, cap), z2 => Lg.Tot.with(R.Funcs(extra), crl.wht(), z2, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)), Mv.HaltM(x, s0), ckn, e_ck, lt6,
                        cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s5, Mc.R.ck(), ckn, {==}, {==}, {==}, {==}, {==}, {==}, hwok_5, ef_5, enx_5, hstat_5, hrx_5, hry_5, hrq_5, hH_5,
                          Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.nop{}, s6, Mv.Budget.c(x, st, s0, cap), z2 => Lg.Tot.with(R.Funcs(extra), crl.wht(), z2, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)),
                          +hwok_6 => +ef_6 => +enx_6 => +hstat_6 => +hrx_6 => +hry_6 => +hrq_6 => +hH_6 =>
                          +hrwh6 = PP.pp.reg_keep(s5, Mc.R.ck(), ckn, Mc.R.wh(), cw, lt6, {==}, PP.pp.reg_keep(s4, Mc.R.cs(), Hp.Fd(3n, cells, cw), Mc.R.wh(), cw, lt5, {==}, PP.pp.reg_keep(s3, Mc.R.csrc(), v4, Mc.R.wh(), cw, lt4, {==}, PP.pp.reg_keep(s2, Mc.R.cnew(), v3, Mc.R.wh(), cw, lt3, {==}, PP.pp.reg_keep(sa, Mc.R.cj(), v2, Mc.R.wh(), cw, lt2, {==}, hrwh)))))
                          +hrcd6 = PP.pp.reg_keep(s5, Mc.R.ck(), ckn, Mc.R.cd(), cdn, lt6, {==}, PP.pp.reg_keep(s4, Mc.R.cs(), Hp.Fd(3n, cells, cw), Mc.R.cd(), cdn, lt5, {==}, PP.pp.reg_keep(s3, Mc.R.csrc(), v4, Mc.R.cd(), cdn, lt4, {==}, PP.pp.reg_keep(s2, Mc.R.cnew(), v3, Mc.R.cd(), cdn, lt3, {==}, PP.pp.reg_keep(sa, Mc.R.cj(), v2, Mc.R.cd(), cdn, lt2, {==}, hrcd)))))
                          +hrck6 = MvC.cl.reg_set_eq(s5, Mc.R.ck(), ckn, lt6)
                          +hw6 = crl.held(x, Lr, cw, u, regs, Lg.St.regs(s6), cells, free, next, first, image, pages, limit, input, out, outn, hw)
                          +harg6 = crl.held(x, Lr, Hp.Fd(3n, cells, cw), arg, regs, Lg.St.regs(s6), cells, free, next, first, image, pages, limit, input, out, outn, harg)
                          +e1 = Equal.sym(U32, Lg.St.reg(s6, Mc.R.csrc()), Lg.St.reg(sa, Mc.R.cs()), Equal.trans(U32, Lg.St.reg(s6, Mc.R.csrc()), Lg.St.reg(s2, Mc.R.cs()), Lg.St.reg(sa, Mc.R.cs()), Equal.trans(U32, Lg.St.reg(s6, Mc.R.csrc()), v4, Lg.St.reg(s2, Mc.R.cs()), Equal.trans(U32, Lg.St.reg(s6, Mc.R.csrc()), Lg.St.reg(s4, Mc.R.csrc()), v4, Equal.trans(U32, Lg.St.reg(s6, Mc.R.csrc()), Lg.St.reg(s5, Mc.R.csrc()), Lg.St.reg(s4, Mc.R.csrc()), crl.sreg(s5, Mc.R.ck(), ckn, Mc.R.csrc(), lt6, {==}), crl.sreg(s4, Mc.R.cs(), Hp.Fd(3n, cells, cw), Mc.R.csrc(), lt5, {==})), crl.sreg_eq(s3, Mc.R.csrc(), v4, lt4)), crl.sreg(s2, Mc.R.cnew(), v3, Mc.R.cs(), lt3, {==})), crl.sreg(sa, Mc.R.cj(), v2, Mc.R.cs(), lt2, {==})))
                          +e2 = Equal.sym(U32, Lg.St.reg(s6, Mc.R.cnew()), Lg.St.reg(sa, Mc.R.csrc()), Equal.trans(U32, Lg.St.reg(s6, Mc.R.cnew()), v3, Lg.St.reg(sa, Mc.R.csrc()), Equal.trans(U32, Lg.St.reg(s6, Mc.R.cnew()), Lg.St.reg(s3, Mc.R.cnew()), v3, Equal.trans(U32, Lg.St.reg(s6, Mc.R.cnew()), Lg.St.reg(s4, Mc.R.cnew()), Lg.St.reg(s3, Mc.R.cnew()), Equal.trans(U32, Lg.St.reg(s6, Mc.R.cnew()), Lg.St.reg(s5, Mc.R.cnew()), Lg.St.reg(s4, Mc.R.cnew()), crl.sreg(s5, Mc.R.ck(), ckn, Mc.R.cnew(), lt6, {==}), crl.sreg(s4, Mc.R.cs(), Hp.Fd(3n, cells, cw), Mc.R.cnew(), lt5, {==})), crl.sreg(s3, Mc.R.csrc(), v4, Mc.R.cnew(), lt4, {==})), crl.sreg_eq(s2, Mc.R.cnew(), v3, lt3)), crl.sreg(sa, Mc.R.cj(), v2, Mc.R.csrc(), lt2, {==})))
                          +e3 = Equal.sym(U32, Lg.St.reg(s6, Mc.R.cj()), Lg.St.reg(sa, Mc.R.cnew()), Equal.trans(U32, Lg.St.reg(s6, Mc.R.cj()), Lg.St.reg(s2, Mc.R.cj()), v2, Equal.trans(U32, Lg.St.reg(s6, Mc.R.cj()), Lg.St.reg(s3, Mc.R.cj()), Lg.St.reg(s2, Mc.R.cj()), Equal.trans(U32, Lg.St.reg(s6, Mc.R.cj()), Lg.St.reg(s4, Mc.R.cj()), Lg.St.reg(s3, Mc.R.cj()), Equal.trans(U32, Lg.St.reg(s6, Mc.R.cj()), Lg.St.reg(s5, Mc.R.cj()), Lg.St.reg(s4, Mc.R.cj()), crl.sreg(s5, Mc.R.ck(), ckn, Mc.R.cj(), lt6, {==}), crl.sreg(s4, Mc.R.cs(), Hp.Fd(3n, cells, cw), Mc.R.cj(), lt5, {==})), crl.sreg(s3, Mc.R.csrc(), v4, Mc.R.cj(), lt4, {==})), crl.sreg(s2, Mc.R.cnew(), v3, Mc.R.cj(), lt3, {==})), crl.sreg_eq(sa, Mc.R.cj(), v2, lt2)))
                          +ecs = Equal.sym(U32, Lg.St.reg(s6, Mc.R.cs()), Hp.Fd(3n, cells, cw), Equal.trans(U32, Lg.St.reg(s6, Mc.R.cs()), Lg.St.reg(s5, Mc.R.cs()), Hp.Fd(3n, cells, cw), crl.sreg(s5, Mc.R.ck(), ckn, Mc.R.cs(), lt6, {==}), crl.sreg_eq(s4, Mc.R.cs(), Hp.Fd(3n, cells, cw), lt5)))
                          +hck = K.bool.and_l(U32.is_eq(Mv.Disp.ck(Bk.Term.App{p, f, arg}, ckv), Mv.Disp.ck(g, cr.ck0(q))), cr.Args(x, sa, Lr, ys, 0n), hk1)
                          +hsh = crl.shift(ys, 0n, x, Lr, regs, Lg.St.regs(s6), cells, free, next, first, image, pages, limit, input, out, outn, e1, e2, e3, hb3, K.bool.and_r(U32.is_eq(Mv.Disp.ck(Bk.Term.App{p, f, arg}, ckv), Mv.Disp.ck(g, cr.ck0(q))), cr.Args(x, sa, Lr, ys, 0n), hk1))
                          +hargs = {(%ecs : {cr.Held(x, s6, Lr, _, arg) && cr.Args(x, s6, Lr, ys, 1n) == True{} : Bool};
                            K.bool.and_i(cr.Held(x, s6, Lr, Hp.Fd(3n, cells, cw), arg), cr.Args(x, s6, Lr, ys, 1n), harg6, hsh)) : {cr.Args(x, s6, Lr, Con{A.Ag{p, El.Quan.live(p), arg}, ys}, 0n) == True{} : Bool}}
                          +hk6 = K.bool.or_r(Bool.not(Nat.is_le(1n+List.length(&2, A.Ag, ys), 4n)), U32.is_eq(Mv.Disp.ck(f, ckn), Mv.Disp.ck(g, cr.ck0(q))) && cr.Args(x, s6, Lr, Con{A.Ag{p, El.Quan.live(p), arg}, ys}, 0n),
                            K.bool.and_i(U32.is_eq(Mv.Disp.ck(f, ckn), Mv.Disp.ck(g, cr.ck0(q))), cr.Args(x, s6, Lr, Con{A.Ag{p, El.Quan.live(p), arg}, ys}, 0n), hck, hargs))
                          MvC.cl.tot_nop(R.Funcs(extra), s6, Mv.Budget.c(x, st, s0, cap), z2 => Lg.Tot.with(R.Funcs(extra), crl.wht(), z2, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)), Mv.HaltM(x, s0),
                            crl.tail(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, p, f, arg, ys, s6, cw, cdn, ckn, hwok_6, ef_6, enx_6, hstat_6, hrx_6, hry_6, hrq_6, hH_6, hrwh6, hrcd6, hrck6, hw6, hk6, rec))))))))))))


# the when: by cd <= 4
def crl.br(b: Bool, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +s0: A.AS, +cap: Nat, +p: Bk.Quan, +f: Bk.Term, +arg: Bk.Term, +ys: List<&2, A.Ag>, +s1: Cr.Cir.State, +cw: U32, +cdn: U32, +ckv: U32,
  +hwok: {Lg.Reg(s1, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  +ef: {Lg.St.first(s1) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(s1) == Lg.St.next(st) : U32},
  +hstat: {Nat.is_le(Me.Stat(s1), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(s1, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(s1, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(s1, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hH: {Hp.H(x, s1, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hrwh: {Lg.Reg(s1, Mc.R.wh()) == Some{cw} : Maybe<&2, U32>},
  +hrcd: {Lg.Reg(s1, Mc.R.cd()) == Some{cdn} : Maybe<&2, U32>},
  +hrck: {Lg.Reg(s1, Mc.R.ck()) == Some{ckv} : Maybe<&2, U32>},
  +hw: {cr.Held(x, s1, Lr, cw, Bk.Term.App{p, f, arg}) == True{} : Bool},
  +hk: {Bool.not(Nat.is_le(List.length(&2, A.Ag, ys), 4n)) || (U32.is_eq(Mv.Disp.ck(Bk.Term.App{p, f, arg}, ckv), Mv.Disp.ck(g, cr.ck0(q))) && cr.Args(x, s1, Lr, ys, 0n)) == True{} : Bool},
  +ncd1: {U32.to_nat(cdn) == 1n+List.length(&2, A.Ag, ys) : Nat},
  +he: {Cr.Cir.eval(Mc.M.le(Mc.M.g(Mc.R.cd()), Mc.M.c(4)), s1) == Some{Bool.to_u32(b)} : Maybe<&2, U32>},
  +hb: {U32.is_le(cdn, 4) == b : Bool},
  rec: crl.Rec(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, p, f, arg, ys, cdn)) ->
  Lg.Tot.with(R.Funcs(extra), crl.whn(), s1, Mv.Budget.c(x, st, s0, cap), z2 => Lg.Tot.with(R.Funcs(extra), crl.wht(), z2, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)):
  match b:
    case True{}:
      +L = List.length(&2, A.Ag, ys)
      +enat = Equal.trans(Bool, Nat.is_le(U32.to_nat(cdn), U32.to_nat(4)), U32.is_le(cdn, 4), True{},
        Equal.sym(Bool, U32.is_le(cdn, 4), Nat.is_le(U32.to_nat(cdn), U32.to_nat(4)), MvC.cl.u32_is_le_nat(cdn, 4)), hb)
      +en = {(%ncd1 : {Nat.is_le(_, 4n) == True{} : Bool}; enat) : {Nat.is_le(1n+L, 4n) == True{} : Bool}}
      +hb3 = N.toLe(1n+L, 4n, en)
      +hle4 = crl.ofT(Nat.is_le(L, 4n), N.le_succ(L, 3n, hb3))
      +hk1 = crl.or_not_l(Nat.is_le(L, 4n), U32.is_eq(Mv.Disp.ck(Bk.Term.App{p, f, arg}, ckv), Mv.Disp.ck(g, cr.ck0(q))) && cr.Args(x, s1, Lr, ys, 0n), hk, hle4)
      MvC.cl.tot_if_t(R.Funcs(extra), Mc.M.le(Mc.M.g(Mc.R.cd()), Mc.M.c(4)), crl.do5(), Cr.Cir.Stmt.nop{}, s1, Mv.Budget.c(x, st, s0, cap), z2 => Lg.Tot.with(R.Funcs(extra), crl.wht(), z2, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)), Mv.HaltM(x, s0), 1, he, {==},
        crl.tb(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, p, f, arg, ys, s1, cw, cdn, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, hk1, hb3, rec))
    case False{}:
      +L = List.length(&2, A.Ag, ys)
      +enat = Equal.trans(Bool, Nat.is_le(U32.to_nat(cdn), U32.to_nat(4)), U32.is_le(cdn, 4), False{},
        Equal.sym(Bool, U32.is_le(cdn, 4), Nat.is_le(U32.to_nat(cdn), U32.to_nat(4)), MvC.cl.u32_is_le_nat(cdn, 4)), hb)
      +en = {(%ncd1 : {Nat.is_le(_, 4n) == False{} : Bool}; enat) : {Nat.is_le(1n+L, 4n) == False{} : Bool}}
      +hkz = {(%Equal.sym(Bool, Nat.is_le(1n+L, 4n), False{}, en) :
        {Bool.not(_) || (U32.is_eq(Mv.Disp.ck(f, ckv), Mv.Disp.ck(g, cr.ck0(q))) && cr.Args(x, s1, Lr, Con{A.Ag{p, El.Quan.live(p), arg}, ys}, 0n)) == True{} : Bool}; {==}) :
        {Bool.not(Nat.is_le(1n+L, 4n)) || (U32.is_eq(Mv.Disp.ck(f, ckv), Mv.Disp.ck(g, cr.ck0(q))) && cr.Args(x, s1, Lr, Con{A.Ag{p, El.Quan.live(p), arg}, ys}, 0n)) == True{} : Bool}}
      MvC.cl.tot_if_f(R.Funcs(extra), Mc.M.le(Mc.M.g(Mc.R.cd()), Mc.M.c(4)), crl.do5(), Cr.Cir.Stmt.nop{}, s1, Mv.Budget.c(x, st, s0, cap), z2 => Lg.Tot.with(R.Funcs(extra), crl.wht(), z2, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)), Mv.HaltM(x, s0), 0, he, {==},
        MvC.cl.tot_nop(R.Funcs(extra), s1, Mv.Budget.c(x, st, s0, cap), z2 => Lg.Tot.with(R.Funcs(extra), crl.wht(), z2, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)), Mv.HaltM(x, s0),
          crl.tail(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, p, f, arg, ys, s1, cw, cdn, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, hkz, rec)))


# one round of the loop, at an App
def crl.app(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +s0: A.AS, +cap: Nat, +p: Bk.Quan, +f: Bk.Term, +arg: Bk.Term, +ys: List<&2, A.Ag>, +s: Cr.Cir.State, +cw: U32, +cdv: U32, +ckv: U32,
  +hwok: {Lg.Reg(s, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  +ef: {Lg.St.first(s) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(s) == Lg.St.next(st) : U32},
  +hstat: {Nat.is_le(Me.Stat(s), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(s, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(s, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(s, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hH: {Hp.H(x, s, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hrwh: {Lg.Reg(s, Mc.R.wh()) == Some{cw} : Maybe<&2, U32>},
  +hrcd: {Lg.Reg(s, Mc.R.cd()) == Some{cdv} : Maybe<&2, U32>},
  +hrck: {Lg.Reg(s, Mc.R.ck()) == Some{ckv} : Maybe<&2, U32>},
  +hw: {cr.Held(x, s, Lr, cw, Bk.Term.App{p, f, arg}) == True{} : Bool},
  +hk: {Bool.not(Nat.is_le(List.length(&2, A.Ag, ys), 4n)) || (U32.is_eq(Mv.Disp.ck(Bk.Term.App{p, f, arg}, ckv), Mv.Disp.ck(g, cr.ck0(q))) && cr.Args(x, s, Lr, ys, 0n)) == True{} : Bool},
  +ncd1: {U32.to_nat(U32.add(cdv, 1)) == 1n+List.length(&2, A.Ag, ys) : Nat},
  rec: crl.Rec(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, p, f, arg, ys, U32.add(cdv, 1))) ->
  Lg.Tot.with(R.Funcs(extra), cr.spine(), s, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)):
  +u = {Bk.Term.App{p, f, arg} : Bk.Term}
  +cdn = U32.add(cdv, 1)
  +eat = crl.h_at(x, s, Lr, cw, u, hw)
  +hcell = MvC.cl.v_in_is_cell(x, s, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], cw, hH, crl.h_in(x, s, Lr, cw, u, hw))
  +etg = Hp.view.tag(U32.to_nat(Lg.St.next(s)), x, Lg.St.cells(s), cw, 0n, u, eat)
  +he_tg = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.wh())), s), Some{Hp.Tg(Lg.St.cells(s), cw)}, Some{Mc.T.app()},
    MvC.cl.eval_tag(Mc.M.g(Mc.R.wh()), s, cw, hrwh, hcell),
    Equal.cong(U32, Maybe<&2, U32>, w => Some{w}, Hp.Tg(Lg.St.cells(s), cw), Mc.T.app(), MvC.cl.vtag_of_ne10(Hp.Tg(Lg.St.cells(s), cw), Mc.T.app(), etg, {==})))
  +he_c1 = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.app()), s, Mc.T.app(), Mc.T.app(), he_tg, {==})
  +he_cd = MvC.cl.eval_op(Cr.Cir.Op.add{}, Mc.M.g(Mc.R.cd()), Mc.M.c(1), s, cdv, 1, hrcd, {==})
  +lt1 = MvC.cl.reg_lt(x, s, Mc.R.cd(), MvC.cl.h_fix(x, s, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH), {==})
  +s1 = Lg.St.set(s, Mc.R.cd(), cdn)
  Lg.tot.while.step.go(R.Funcs(extra), False{}, crl.cond(), crl.body(), s, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0), 1, he_c1, {==},
    MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.cd(), Mc.M.add(Mc.M.g(Mc.R.cd()), Mc.M.c(1)), Cr.Cir.Stmt.seq{crl.whn(), crl.wht()}, s, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0), cdn, he_cd, lt1,
      cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s, Mc.R.cd(), cdn, {==}, {==}, {==}, {==}, {==}, {==}, hwok, ef, enx, hstat, hrx, hry, hrq, hH,
        Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{crl.whn(), crl.wht()}, s1, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)),
        +hwok_1 => +ef_1 => +enx_1 => +hstat_1 => +hrx_1 => +hry_1 => +hrq_1 => +hH_1 =>
        +hrcd1 = MvC.cl.reg_set_eq(s, Mc.R.cd(), cdn, lt1)
        +he_le = MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.cd()), Mc.M.c(4), s1, cdn, 4, hrcd1, {==})
        +hrwh1 = PP.pp.reg_keep(s, Mc.R.cd(), cdn, Mc.R.wh(), cw, lt1, {==}, hrwh)
        +hrck1 = PP.pp.reg_keep(s, Mc.R.cd(), cdn, Mc.R.ck(), ckv, lt1, {==}, hrck)
        +hw1 = MvC.cl.hkid_set(s, x, Lr, Mc.R.cd(), cdn, cw, u, hw)
        +hk1 = crl.hk_set(Nat.is_le(List.length(&2, A.Ag, ys), 4n), U32.is_eq(Mv.Disp.ck(Bk.Term.App{p, f, arg}, ckv), Mv.Disp.ck(g, cr.ck0(q))), ys, x, s, Lr, Mc.R.cd(), cdn, lt1,
          {==}, {==}, {==}, {==}, hk)
        cr.bind(R.Funcs(extra), crl.whn(), crl.wht(), s1, Mv.Budget.c(x, st, s0, cap), z2 => Lg.Tot.with(R.Funcs(extra), crl.wht(), z2, Mv.Budget.c(x, st, s0, cap), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0)), z => Lg.Tot.with(R.Funcs(extra), cr.spine(), z, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)), Mv.HaltM(x, s0),
          crl.br(U32.is_le(cdn, 4), extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, p, f, arg, ys, s1, cw, cdn, ckv, hwok_1, ef_1, enx_1, hstat_1, hrx_1, hry_1, hrq_1, hH_1, hrwh1, hrcd1, hrck1, hw1, hk1, ncd1, he_le, {==}, rec),
          +z3 => pz => pz))))


# the loop ends at a head that is no App
def crl.fin(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +s0: A.AS, +cap: Nat, +u: Bk.Term, +ys: List<&2, A.Ag>, +s: Cr.Cir.State, +cw: U32, +cdv: U32, +ckv: U32,
  +hwok: {Lg.Reg(s, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  +ef: {Lg.St.first(s) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(s) == Lg.St.next(st) : U32},
  +hstat: {Nat.is_le(Me.Stat(s), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(s, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(s, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(s, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hH: {Hp.H(x, s, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hrwh: {Lg.Reg(s, Mc.R.wh()) == Some{cw} : Maybe<&2, U32>},
  +hrcd: {Lg.Reg(s, Mc.R.cd()) == Some{cdv} : Maybe<&2, U32>},
  +hrck: {Lg.Reg(s, Mc.R.ck()) == Some{ckv} : Maybe<&2, U32>},
  +hw: {cr.Held(x, s, Lr, cw, u) == True{} : Bool},
  +eh: {El.Term.head(g) == El.Term.head(u) : Bk.Term},
  +ea: {A.AM.args(g, cr.ys0(q, a)) == A.AM.args(u, ys) : List<&2, A.Ag>},
  +ecd: {Mv.Disp.cd(g, 1) == Mv.Disp.cd(u, cdv) : U32},
  +ncd: {U32.to_nat(cdv) == List.length(&2, A.Ag, ys) : Nat},
  +hk: {Bool.not(Nat.is_le(List.length(&2, A.Ag, ys), 4n)) || (U32.is_eq(Mv.Disp.ck(u, ckv), Mv.Disp.ck(g, cr.ck0(q))) && cr.Args(x, s, Lr, ys, 0n)) == True{} : Bool},
  +hne: {U32.is_eq(Hp.V.tag(u), Mc.T.app()) == False{} : Bool},
  +eh2: {El.Term.head(u) == u : Bk.Term},
  +ea2: {A.AM.args(u, ys) == ys : List<&2, A.Ag>},
  +ecd2: {Mv.Disp.cd(u, cdv) == cdv : U32},
  +eck2: {Mv.Disp.ck(u, ckv) == ckv : U32}) ->
  Lg.Tot.with(R.Funcs(extra), cr.spine(), s, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)):
  +eat = crl.h_at(x, s, Lr, cw, u, hw)
  +hcell = MvC.cl.v_in_is_cell(x, s, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], cw, hH, crl.h_in(x, s, Lr, cw, u, hw))
  +etg = Hp.view.tag(U32.to_nat(Lg.St.next(s)), x, Lg.St.cells(s), cw, 0n, u, eat)
  +tg = Hp.Tg(Lg.St.cells(s), cw)
  +he_cond = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(crl.cond(), s),
    Some{Bool.to_u32(U32.is_eq(tg, Mc.T.app()))}, Some{Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.app()))},
    MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.app()), s, tg, Mc.T.app(),
      MvC.cl.eval_tag(Mc.M.g(Mc.R.wh()), s, cw, hrwh, hcell), {==}),
    Equal.cong(Bool, Maybe<&2, U32>, w => Some{Bool.to_u32(w)}, U32.is_eq(tg, Mc.T.app()), U32.is_eq(Hp.V.tag(u), Mc.T.app()),
      MvC.cl.vtag_eq(Mc.T.app(), {==}, {==}, tg, u, etg)))
  +he_c0 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(crl.cond(), s),
    Some{Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.app()))}, Some{0}, he_cond,
    Equal.cong(Bool, Maybe<&2, U32>, w => Some{Bool.to_u32(w)}, U32.is_eq(Hp.V.tag(u), Mc.T.app()), False{}, hne))
  +e_h = Equal.sym(Bk.Term, El.Term.head(g), u, Equal.trans(Bk.Term, El.Term.head(g), El.Term.head(u), u, eh, eh2))
  +e_cdr = Equal.sym(U32, Lg.St.reg(s, Mc.R.cd()), cdv, crl.reg_of(s, Mc.R.cd(), cdv, hrcd))
  +e_cd = Equal.sym(U32, Mv.Disp.cd(g, 1), cdv, Equal.trans(U32, Mv.Disp.cd(g, 1), Mv.Disp.cd(u, cdv), cdv, ecd, ecd2))
  +e_a = Equal.sym(List<&2, A.Ag>, A.AM.args(g, cr.ys0(q, a)), ys, Equal.trans(List<&2, A.Ag>, A.AM.args(g, cr.ys0(q, a)), A.AM.args(u, ys), ys, ea, ea2))
  +e_ckr = Equal.sym(U32, Lg.St.reg(s, Mc.R.ck()), ckv, crl.reg_of(s, Mc.R.ck(), ckv, hrck))
  +B1 = cr.Held(x, s, Lr, cw, El.Term.head(g))
  +B2 = U32.is_eq(Lg.St.reg(s, Mc.R.cd()), Mv.Disp.cd(g, 1))
  +B3 = Nat.is_eq(U32.to_nat(Mv.Disp.cd(g, 1)), List.length(&2, A.Ag, A.AM.args(g, cr.ys0(q, a))))
  +B4 = Bool.not(Nat.is_le(List.length(&2, A.Ag, A.AM.args(g, cr.ys0(q, a))), 4n)) || (U32.is_eq(Lg.St.reg(s, Mc.R.ck()), Mv.Disp.ck(g, cr.ck0(q))) && cr.Args(x, s, Lr, A.AM.args(g, cr.ys0(q, a)), 0n))
  +a1 = {(%e_h : {cr.Held(x, s, Lr, cw, _) == True{} : Bool}; hw) : {B1 == True{} : Bool}}
  +a2 = {(%e_cdr : {U32.is_eq(_, Mv.Disp.cd(g, 1)) == True{} : Bool}; (%e_cd : {U32.is_eq(cdv, _) == True{} : Bool}; MvC.cl.u32_eq_refl(cdv))) : {B2 == True{} : Bool}}
  +a3 = {(%e_cd : {Nat.is_eq(U32.to_nat(_), List.length(&2, A.Ag, A.AM.args(g, cr.ys0(q, a)))) == True{} : Bool};
    (%Equal.sym(Nat, U32.to_nat(cdv), List.length(&2, A.Ag, ys), ncd) : {Nat.is_eq(_, List.length(&2, A.Ag, A.AM.args(g, cr.ys0(q, a)))) == True{} : Bool};
      (%e_a : {Nat.is_eq(List.length(&2, A.Ag, ys), List.length(&2, A.Ag, _)) == True{} : Bool}; K.nat.is_eq_refl(List.length(&2, A.Ag, ys))))) : {B3 == True{} : Bool}}
  +a4 = {(%e_a : {Bool.not(Nat.is_le(List.length(&2, A.Ag, _), 4n)) || (U32.is_eq(Lg.St.reg(s, Mc.R.ck()), Mv.Disp.ck(g, cr.ck0(q))) && cr.Args(x, s, Lr, _, 0n)) == True{} : Bool};
    (%e_ckr : {Bool.not(Nat.is_le(List.length(&2, A.Ag, ys), 4n)) || (U32.is_eq(_, Mv.Disp.ck(g, cr.ck0(q))) && cr.Args(x, s, Lr, ys, 0n)) == True{} : Bool};
      (%eck2 : {Bool.not(Nat.is_le(List.length(&2, A.Ag, ys), 4n)) || (U32.is_eq(_, Mv.Disp.ck(g, cr.ck0(q))) && cr.Args(x, s, Lr, ys, 0n)) == True{} : Bool}; hk))) : {B4 == True{} : Bool}}
  +hI = {K.bool.and_i(B1 && B2 && B3, B4, K.bool.and_i(B1 && B2, B3, K.bool.and_i(B1, B2, a1, a2), a3), a4) : {cr.LoopI(x, q, g, a, Lr, s, cw) == True{} : Bool}}
  Lg.tot.while.done.go(R.Funcs(extra), False{}, crl.cond(), crl.body(), s, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0), 0, he_c0, {==},
    ((hwok, (ef, (enx, (hstat, (hrx, (hry, (hrq, hH))))))), (cw, (hrwh, hI))))


# the loop, from a state whose wh holds u, a part of g's spine, with the
# arguments ys taken
def crl.go(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +s0: A.AS, +cap: Nat, u: Bk.Term, +ys: List<&2, A.Ag>, +s: Cr.Cir.State, +cw: U32, +cdv: U32, +ckv: U32,
  +hwok: {Lg.Reg(s, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  +ef: {Lg.St.first(s) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(s) == Lg.St.next(st) : U32},
  +hstat: {Nat.is_le(Me.Stat(s), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(s, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(s, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(s, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hH: {Hp.H(x, s, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hrwh: {Lg.Reg(s, Mc.R.wh()) == Some{cw} : Maybe<&2, U32>},
  +hrcd: {Lg.Reg(s, Mc.R.cd()) == Some{cdv} : Maybe<&2, U32>},
  +hrck: {Lg.Reg(s, Mc.R.ck()) == Some{ckv} : Maybe<&2, U32>},
  +hw: {cr.Held(x, s, Lr, cw, u) == True{} : Bool},
  +eh: {El.Term.head(g) == El.Term.head(u) : Bk.Term},
  +ea: {A.AM.args(g, cr.ys0(q, a)) == A.AM.args(u, ys) : List<&2, A.Ag>},
  +ecd: {Mv.Disp.cd(g, 1) == Mv.Disp.cd(u, cdv) : U32},
  +ncd: {U32.to_nat(cdv) == List.length(&2, A.Ag, ys) : Nat},
  +hmax: N.Le(List.length(&2, A.Ag, A.AM.args(u, ys)), U32.to_nat(Lg.St.next(st))),
  +hk: {Bool.not(Nat.is_le(List.length(&2, A.Ag, ys), 4n)) || (U32.is_eq(Mv.Disp.ck(u, ckv), Mv.Disp.ck(g, cr.ck0(q))) && cr.Args(x, s, Lr, ys, 0n)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), cr.spine(), s, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)):
  match u:
    case Bk.Term.App{+p, +f, +arg}:
      +L = List.length(&2, A.Ag, ys)
      +ys1 = {Con{A.Ag{p, El.Quan.live(p), arg}, ys} : List<&2, A.Ag>}
      +G = U32.to_nat(Lg.St.next(st))
      +h1 = N.le_trans(1n+L, List.length(&2, A.Ag, A.AM.args(f, ys1)), G, LP.lp.args_len(f, ys1), hmax)
      +hG = N.toLe(G, U32.to_nat(4294967295), MvC.cl.u32_le_nat(Lg.St.next(st), 4294967295, MvC.cl.u32_le_max(Lg.St.next(st))))
      +h2 = N.le_trans(1n+L, G, U32.to_nat(4294967295), h1, hG)
      +h3 = N.le_rw_l(1n+L, 1n+U32.to_nat(cdv), U32.to_nat(4294967295),
        Equal.cong(Nat, Nat, w => 1n+w, L, U32.to_nat(cdv), Equal.sym(Nat, U32.to_nat(cdv), L, ncd)), h2)
      +hlt = RD.dec.u32_lt_of_nat(cdv, 4294967295, h3)
      +ncd1 = Equal.trans(Nat, U32.to_nat(U32.add(cdv, 1)), 1n+U32.to_nat(cdv), 1n+L, Ret.rt.tp.u32_add1_nat(cdv, hlt),
        Equal.cong(Nat, Nat, w => 1n+w, U32.to_nat(cdv), L, ncd))
      crl.app(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, p, f, arg, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, hk, ncd1,
        +s7 => +cf => +ckn => +hwok7 => +ef7 => +enx7 => +hstat7 => +hrx7 => +hry7 => +hrq7 => +hH7 => +hrwh7 => +hrcd7 => +hrck7 => +hw7 => +hk7 =>
          crl.go(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, f, ys1, s7, cf, U32.add(cdv, 1), ckn, hwok7, ef7, enx7, hstat7, hrx7, hry7, hrq7, hH7, hrwh7, hrcd7, hrck7, hw7, eh, ea, ecd, ncd1, hmax, hk7))
    case Bk.Term.Var{+n0}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.Var{n0}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.Ref{+n0}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.Ref{n0}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.Ann{+n0, +n1}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.Ann{n0, n1}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.Let{+n0, +n1, +n2}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.Let{n0, n1, n2}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.Typ{+n0}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.Typ{n0}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.Min{+n0, +n1}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.Min{n0, n1}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.All{+n0, +n1, +n2}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.All{n0, n1, n2}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.Lam{+n0, +n1}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.Lam{n0, n1}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.Sig{+n0, +n1, +n2}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.Sig{n0, n1, n2}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.Tup{+n0, +n1, +n2}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.Tup{n0, n1, n2}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.Prj{+n0}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.Prj{n0}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.Enu{+n0}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.Enu{n0}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.Lab{+n0}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.Lab{n0}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.Mat{+n0, +n1, +n2}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.Mat{n0, n1, n2}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.Efq{}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.Efq{}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.Eql{+n0, +n1, +n2}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.Eql{n0, n1, n2}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.Rfl{}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.Rfl{}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})
    case Bk.Term.Rwt{+n0, +n1, +n2}:
      crl.fin(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, Bk.Term.Rwt{n0, n1, n2}, ys, s, cw, cdv, ckv, hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hw, eh, ea, ecd, ncd, hk, {==}, {==}, {==}, {==}, {==})

# the spine loop of the dispatch block, from its 7 sets
def cr.loop(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +s0: A.AS, +cap: Nat, +s: Cr.Cir.State,
  +hwok: {Lg.Reg(s, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  +ef: {Lg.St.first(s) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(s) == Lg.St.next(st) : U32},
  +hstat: {Nat.is_le(Me.Stat(s), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(s, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(s, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(s, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hH: {Hp.H(x, s, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hrwh: {Lg.Reg(s, Mc.R.wh()) == Some{cx} : Maybe<&2, U32>},
  +hrcd: {Lg.Reg(s, Mc.R.cd()) == Some{1} : Maybe<&2, U32>},
  +hrck: {Lg.Reg(s, Mc.R.ck()) == Some{cr.ck0(q)} : Maybe<&2, U32>},
  +hrcs: {Lg.Reg(s, Mc.R.cs()) == Some{cy} : Maybe<&2, U32>},
  +hrc1: {Lg.Reg(s, Mc.R.csrc()) == Some{0} : Maybe<&2, U32>},
  +hrc2: {Lg.Reg(s, Mc.R.cnew()) == Some{0} : Maybe<&2, U32>},
  +hrc3: {Lg.Reg(s, Mc.R.cj()) == Some{0} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), cr.spine(), s, Mv.Budget.c(x, st, s0, cap), cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)):
  +hcx = MvC.cl.rt_head_elim(x, s, Lr, cx, 0n, g, [Hp.Rt{cy, 0n, a}], fs, [], hH,
    {Hp.V.Held(x, s, Lr, cx, 0n, g) && Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), cx, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), cx), x, s, Lr) == True{} : Bool},
    +_ => +eat => +hrc => +hall =>
      K.bool.and_i(Hp.V.Held(x, s, Lr, cx, 0n, g) && Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), cx, 0n),
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), cx), x, s, Lr),
        K.bool.and_i(Hp.V.Held(x, s, Lr, cx, 0n, g), Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), cx, 0n),
          K.bool.and_i(Hp.V.in(x, s, Lr, cx), Hp.V.is(Hp.V.at(x, s, cx, 0n), g),
            MvC.cl.v_all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), cx), x, s, Lr, cx, hall, MvC.cl.v_cells_head_mem(U32.to_nat(Lg.St.next(s)), x, Lg.St.cells(s), cx, 0n, g, eat)),
            MvC.cl.v_is_of_some(Hp.V.at(x, s, cx, 0n), g, eat)), hrc), hall))
  +eat_x = MvC.cl.rt_head_elim(x, s, Lr, cx, 0n, g, [Hp.Rt{cy, 0n, a}], fs, [], hH, {Hp.V.at(x, s, cx, 0n) == Some{g} : Maybe<&2, Bk.Term>}, +_ => +e => +_ => +_ => e)
  +hH_sw = Hp.h.rts_swap(x, s, Lr, [], Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}, [], fs, [], hH)
  +hcy = MvC.cl.rt_head_elim(x, s, Lr, cy, 0n, a, [Hp.Rt{cx, 0n, g}], fs, [], hH_sw,
    {Hp.V.Held(x, s, Lr, cy, 0n, a) && Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), cy, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), cy), x, s, Lr) == True{} : Bool},
    +_ => +eat => +hrc => +hall =>
      K.bool.and_i(Hp.V.Held(x, s, Lr, cy, 0n, a) && Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), cy, 0n),
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), cy), x, s, Lr),
        K.bool.and_i(Hp.V.Held(x, s, Lr, cy, 0n, a), Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), cy, 0n),
          K.bool.and_i(Hp.V.in(x, s, Lr, cy), Hp.V.is(Hp.V.at(x, s, cy, 0n), a),
            MvC.cl.v_all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), cy), x, s, Lr, cy, hall, MvC.cl.v_cells_head_mem(U32.to_nat(Lg.St.next(s)), x, Lg.St.cells(s), cy, 0n, a, eat)),
            MvC.cl.v_is_of_some(Hp.V.at(x, s, cy, 0n), a, eat)), hrc), hall))
  +n = List.length(&2, A.Ag, A.AM.args(g, cr.ys0(q, a)))
  +hmax = N.le_rw_r(n, U32.to_nat(Lg.St.next(s)), U32.to_nat(Lg.St.next(st)),
    Equal.cong(U32, Nat, w => U32.to_nat(w), Lg.St.next(s), Lg.St.next(st), enx),
    LP.lp.dep1(U32.to_nat(Lg.St.next(s)), x, Lg.St.cells(s), cx, g, A.Ag{q, El.Quan.live(q), a}, eat_x))
  +e_cs = Equal.sym(U32, Lg.St.reg(s, Mc.R.cs()), cy, crl.reg_of(s, Mc.R.cs(), cy, hrcs))
  +e_1 = Equal.sym(U32, Lg.St.reg(s, Mc.R.csrc()), 0, crl.reg_of(s, Mc.R.csrc(), 0, hrc1))
  +e_2 = Equal.sym(U32, Lg.St.reg(s, Mc.R.cnew()), 0, crl.reg_of(s, Mc.R.cnew(), 0, hrc2))
  +e_3 = Equal.sym(U32, Lg.St.reg(s, Mc.R.cj()), 0, crl.reg_of(s, Mc.R.cj(), 0, hrc3))
  +hz = {(%e_1 : {U32.is_zero(_) && U32.is_zero(Lg.St.reg(s, Mc.R.cnew())) && U32.is_zero(Lg.St.reg(s, Mc.R.cj())) == True{} : Bool};
    (%e_2 : {U32.is_zero(0) && U32.is_zero(_) && U32.is_zero(Lg.St.reg(s, Mc.R.cj())) == True{} : Bool};
      (%e_3 : {U32.is_zero(0) && U32.is_zero(0) && U32.is_zero(_) == True{} : Bool}; {==}))) : {cr.Zeros(s, 1n) == True{} : Bool}}
  +hargs = {(%e_cs : {cr.Held(x, s, Lr, _, a) && cr.Zeros(s, 1n) == True{} : Bool};
    K.bool.and_i(cr.Held(x, s, Lr, cy, a), cr.Zeros(s, 1n), hcy, hz)) : {cr.Args(x, s, Lr, cr.ys0(q, a), 0n) == True{} : Bool}}
  +hk = {K.bool.and_i(U32.is_eq(Mv.Disp.ck(g, cr.ck0(q)), Mv.Disp.ck(g, cr.ck0(q))), cr.Args(x, s, Lr, cr.ys0(q, a), 0n), MvC.cl.u32_eq_refl(Mv.Disp.ck(g, cr.ck0(q))), hargs) :
    {Bool.not(Nat.is_le(List.length(&2, A.Ag, cr.ys0(q, a)), 4n)) || (U32.is_eq(Mv.Disp.ck(g, cr.ck0(q)), Mv.Disp.ck(g, cr.ck0(q))) && cr.Args(x, s, Lr, cr.ys0(q, a), 0n)) == True{} : Bool}}
  crl.go(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, g, cr.ys0(q, a), s, cx, 1, cr.ck0(q), hwok, ef, enx, hstat, hrx, hry, hrq, hH, hrwh, hrcd, hrck, hcx, {==}, {==}, {==}, {==}, hmax, hk)

# after the dispatch block's ref block: the generic path when wok = 0
def cr.fin(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +cap: Nat,
  +u: Cr.Cir.State, p: cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap)(u),
  +hok: {A.AO.ok(Hp.Cx.ds(x), s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), cr.gen_rest(), u, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)):
  match p:
    case Inl{f}:
      (+hwok, f1) = f
      (+efu, f2) = f1
      (+enxu, f3) = f2
      (+hstatu, f4) = f3
      (+hrxu, f5) = f4
      (+hryu, f6) = f5
      (+hrqu, hHu0) = f6
      +hHu : {Hp.H(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} = hHu0
      cr.gen_when(extra, x, st, s0, q, g, a, fs, u, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1, efu, enxu, hlr, hstatu, hrxu, hryu, hrqu, hHu,
        hwok, cap, hok)
    case Inr{d}:
      (+w, d1) = d
      (+hrw, d2) = d1
      (+hz, hn) = d2
      MvC.cl.tot_seq_nop(R.Funcs(extra), Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), cr.gen_do()), u, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0),
        cr.when_b(R.Funcs(extra), Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), cr.gen_do(), u, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0), U32.is_eq(w, 0),
          MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.wok()), Mc.M.c(0), u, w, 0, hrw, {==}),
          +h => K.bool.tf(Lg.Tot.with(R.Funcs(extra), cr.gen_do(), u, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)),
            Equal.trans(Bool, True{}, U32.is_eq(w, 0), False{}, Equal.sym(Bool, U32.is_eq(w, 0), True{}, h), hz)),
          +_ => hn))

# the spine's arguments, the redex's own last
def cr.ys(+q: Bk.Quan, +g: Bk.Term, +a: Bk.Term) -> List<&2, A.Ag>:
  A.AM.args(g, cr.ys0(q, a))

# a set of a register r keeps the value of another register q
def cr.sreg(+s: Cr.Cir.State, +r: Nat, +v: U32, +q: Nat,
  +lt: {Nat.is_lt(r, Lg.St.nregs(s)) == True{} : Bool}, +hne: {Nat.is_eq(r, q) == False{} : Bool}) ->
  {Lg.St.reg(Lg.St.set(s, r, v), q) == Lg.St.reg(s, q) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Lg.Reg(Lg.St.set(s, r, v), q), Lg.Reg(s, q),
    MvC.cl.reg_set_ne(s, r, v, q, lt, hne))

def cr.dreg_ne(i: Nat, +r: Nat,
  +h0: {Nat.is_eq(r, Mc.R.cs()) == False{} : Bool}, +h1: {Nat.is_eq(r, Mc.R.csrc()) == False{} : Bool},
  +h2: {Nat.is_eq(r, Mc.R.cnew()) == False{} : Bool}, +h3: {Nat.is_eq(r, Mc.R.cj()) == False{} : Bool}) ->
  {Nat.is_eq(r, Mv.Disp.reg(i)) == False{} : Bool}:
  match i:
    case 0n:
      h0
    case 1n:
      h1
    case 2n:
      h2
    case 3n+_:
      h3

def cr.zeros_set.go(i: Nat, +s: Cr.Cir.State, +r: Nat, +v: U32,
  +e0: {Lg.St.reg(s, Mc.R.cs()) == Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cs()) : U32},
  +e1: {Lg.St.reg(s, Mc.R.csrc()) == Lg.St.reg(Lg.St.set(s, r, v), Mc.R.csrc()) : U32},
  +e2: {Lg.St.reg(s, Mc.R.cnew()) == Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cnew()) : U32},
  +e3: {Lg.St.reg(s, Mc.R.cj()) == Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cj()) : U32},
  +h: {cr.Zeros(s, i) == True{} : Bool}) -> {cr.Zeros(Lg.St.set(s, r, v), i) == True{} : Bool}:
  match i:
    case 0n:
      %e0 : {U32.is_zero(_) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.csrc())) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cnew())) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cj())) == True{} : Bool}
      %e1 : {U32.is_zero(Lg.St.reg(s, Mc.R.cs())) && U32.is_zero(_) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cnew())) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cj())) == True{} : Bool}
      %e2 : {U32.is_zero(Lg.St.reg(s, Mc.R.cs())) && U32.is_zero(Lg.St.reg(s, Mc.R.csrc())) && U32.is_zero(_) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cj())) == True{} : Bool}
      %e3 : {U32.is_zero(Lg.St.reg(s, Mc.R.cs())) && U32.is_zero(Lg.St.reg(s, Mc.R.csrc())) && U32.is_zero(Lg.St.reg(s, Mc.R.cnew())) && U32.is_zero(_) == True{} : Bool}
      h
    case 1n:
      %e1 : {U32.is_zero(_) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cnew())) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cj())) == True{} : Bool}
      %e2 : {U32.is_zero(Lg.St.reg(s, Mc.R.csrc())) && U32.is_zero(_) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cj())) == True{} : Bool}
      %e3 : {U32.is_zero(Lg.St.reg(s, Mc.R.csrc())) && U32.is_zero(Lg.St.reg(s, Mc.R.cnew())) && U32.is_zero(_) == True{} : Bool}
      h
    case 2n:
      %e2 : {U32.is_zero(_) && U32.is_zero(Lg.St.reg(Lg.St.set(s, r, v), Mc.R.cj())) == True{} : Bool}
      %e3 : {U32.is_zero(Lg.St.reg(s, Mc.R.cnew())) && U32.is_zero(_) == True{} : Bool}
      h
    case 3n:
      %e3 : {U32.is_zero(_) == True{} : Bool}
      h
    case 4n+_:
      {==}


def cr.zeros_set(+s: Cr.Cir.State, +r: Nat, +v: U32, +i: Nat,
  +lt: {Nat.is_lt(r, Lg.St.nregs(s)) == True{} : Bool},
  +h0: {Nat.is_eq(r, Mc.R.cs()) == False{} : Bool}, +h1: {Nat.is_eq(r, Mc.R.csrc()) == False{} : Bool},
  +h2: {Nat.is_eq(r, Mc.R.cnew()) == False{} : Bool}, +h3: {Nat.is_eq(r, Mc.R.cj()) == False{} : Bool},
  +h: {cr.Zeros(s, i) == True{} : Bool}) -> {cr.Zeros(Lg.St.set(s, r, v), i) == True{} : Bool}:
  +s2 = Lg.St.set(s, r, v)
  cr.zeros_set.go(i, s, r, v,
    Equal.sym(U32, Lg.St.reg(s2, Mc.R.cs()), Lg.St.reg(s, Mc.R.cs()), cr.sreg(s, r, v, Mc.R.cs(), lt, h0)),
    Equal.sym(U32, Lg.St.reg(s2, Mc.R.csrc()), Lg.St.reg(s, Mc.R.csrc()), cr.sreg(s, r, v, Mc.R.csrc(), lt, h1)),
    Equal.sym(U32, Lg.St.reg(s2, Mc.R.cnew()), Lg.St.reg(s, Mc.R.cnew()), cr.sreg(s, r, v, Mc.R.cnew(), lt, h2)),
    Equal.sym(U32, Lg.St.reg(s2, Mc.R.cj()), Lg.St.reg(s, Mc.R.cj()), cr.sreg(s, r, v, Mc.R.cj(), lt, h3)), h)

def cr.args_set(ys: List<&2, A.Ag>, +x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +i: Nat, +r: Nat, +v: U32,
  +lt: {Nat.is_lt(r, Lg.St.nregs(s)) == True{} : Bool},
  +h0: {Nat.is_eq(r, Mc.R.cs()) == False{} : Bool}, +h1: {Nat.is_eq(r, Mc.R.csrc()) == False{} : Bool},
  +h2: {Nat.is_eq(r, Mc.R.cnew()) == False{} : Bool}, +h3: {Nat.is_eq(r, Mc.R.cj()) == False{} : Bool},
  +h: {cr.Args(x, s, L, ys, i) == True{} : Bool}) -> {cr.Args(x, Lg.St.set(s, r, v), L, ys, i) == True{} : Bool}:
  match ys:
    case Nil{}:
      cr.zeros_set(s, r, v, i, lt, h0, h1, h2, h3, h)
    case Con{A.Ag{_, _, +t}, rest}:
      +s2 = Lg.St.set(s, r, v)
      +c = Lg.St.reg(s, Mv.Disp.reg(i))
      +e = Equal.sym(U32, Lg.St.reg(s2, Mv.Disp.reg(i)), c, cr.sreg(s, r, v, Mv.Disp.reg(i), lt, cr.dreg_ne(i, r, h0, h1, h2, h3)))
      +hl = K.bool.and_l(cr.Held(x, s, L, c, t), cr.Args(x, s, L, rest, 1n+i), h)
      +hr = K.bool.and_r(cr.Held(x, s, L, c, t), cr.Args(x, s, L, rest, 1n+i), h)
      %e : {cr.Held(x, s2, L, _, t) && cr.Args(x, s2, L, rest, 1n+i) == True{} : Bool}
      K.bool.and_i(cr.Held(x, s2, L, c, t), cr.Args(x, s2, L, rest, 1n+i),
        MvC.cl.hkid_set(s, x, L, r, v, c, t, hl),
        cr.args_set(rest, x, s, L, 1n+i, r, v, lt, h0, h1, h2, h3, hr))

# the guard of the ref block
def cr.guard() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.t1()), Mc.M.c(0)),
    Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.cd()), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(21)), Mc.M.c(7))),
      Mc.M.eq(Mc.M.g(Mc.R.ck()), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(24)), Mc.M.c(63)))))

# the term t reads as a Ref: it is one
def cr.ref_of_tag(+t: Bk.Term, +h: {U32.is_eq(Hp.V.tag(t), Mc.T.ref()) == True{} : Bool}, -G: Type,
  f: @+k: List<&2, Word(8n)> -> @+eh: {t == Bk.Term.Ref{k} : Bk.Term} -> G) -> G:
  MvC.cl.head_not_ref_elim(t, [], [], A.AS{True{}, t, []}, [], G, f,
    +hne => +_ => K.bool.tf2(G, U32.is_eq(Hp.V.tag(t), Mc.T.ref()), h, hne))

def cr.or_not_l(a: Bool, -b: Bool, +h: {Bool.not(a) || b == True{} : Bool}, +ha: {a == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.bool.ff({b == True{} : Bool}, ha)

# the facts before the dispatch's incs, at s (the head cw, Ref k)
def cr.PreB(+x: Hp.Cx, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +Lr: List<&2, U32>, +s: Cr.Cir.State, +cw: U32) -> Bool:
  +f3 = Hp.Fd(3n, Lg.St.cells(s), cw)
  cr.Held(x, s, Lr, cw, El.Term.head(g)) && cr.Args(x, s, Lr, cr.ys(q, g, a), 0n) &&
    Nat.is_le(List.length(&2, A.Ag, cr.ys(q, g, a)), 4n) && U32.is_ne(Mv.Disp.id(f3), 0) &&
    U32.is_eq(Mv.Disp.cd(g, 1), Mv.Disp.ar(f3)) && U32.is_eq(Mv.Disp.ck(g, cr.ck0(q)), Mv.Disp.qm(f3))

def cr.Pre(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +cw: U32, +k: List<&2, Word(8n)>) -> Cr.Cir.State -> Type:
  s => PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(s) & {Lg.Reg(s, Mc.R.wh()) == Some{cw} : Maybe<&2, U32>} &
    {El.Term.head(g) == Bk.Term.Ref{k} : Bk.Term} &
    {Lg.Reg(s, Mc.R.cd()) == Some{Mv.Disp.cd(g, 1)} : Maybe<&2, U32>} &
    {Lg.Reg(s, Mc.R.ck()) == Some{Mv.Disp.ck(g, cr.ck0(q))} : Maybe<&2, U32>} &
    {Lg.Reg(s, Mc.R.t1()) == Some{Mv.Disp.id(Hp.Fd(3n, Lg.St.cells(s), cw))} : Maybe<&2, U32>} &
    {cr.PreB(x, q, g, a, Lr, s, cw) == True{} : Bool}

# the ref block reaches its guarded body: tag Ref, cm := v1, t1 := v2, the
# guard holds, then Pre
def cr.RefGo(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32) -> Cr.Cir.State -> Type:
  u => &cw:U32 -> &k:List<&2, Word(8n)> -> &v1:U32 -> &v2:U32 ->
    {Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref())), u) == Some{1} : Maybe<&2, U32>} &
    {Cr.Cir.eval(Mc.M.f(3n, Mc.M.g(Mc.R.wh())), u) == Some{v1} : Maybe<&2, U32>} &
    {Nat.is_lt(Mc.R.cm(), Lg.St.nregs(u)) == True{} : Bool} &
    {Cr.Cir.eval(Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(8)), Mc.M.c(8191)), Lg.St.set(u, Mc.R.cm(), v1)) == Some{v2} : Maybe<&2, U32>} &
    {Nat.is_lt(Mc.R.t1(), Lg.St.nregs(Lg.St.set(u, Mc.R.cm(), v1))) == True{} : Bool} &
    {Cr.Cir.eval(cr.guard(), Lg.St.set(Lg.St.set(u, Mc.R.cm(), v1), Mc.R.t1(), v2)) == Some{1} : Maybe<&2, U32>} &
    cr.Pre(x, st, q, g, a, fs, Lr, cx, cy, cw, k)(Lg.St.set(Lg.St.set(u, Mc.R.cm(), v1), Mc.R.t1(), v2))

# the ref block, its guard analysed (no dispatch): either it ends in Fail (no
# Ref head, or the guard fails), or it reaches its guarded body (RefGo)
def cr.ref_go(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, sm: Mv.Disp.Small(x),
  +u: Cr.Cir.State, p: cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy)(u), +b: Nat, -H: U32 -> Cr.Cir.State -> Type) ->
  Or(Lg.Tot.with(R.Funcs(extra), cr.ref_blk(), u, b, PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), H), cr.RefGo(x, st, q, g, a, fs, Lr, cx, cy)(u)):
  match u:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      (fl, ex) = p
      (+hwok, f1) = fl
      (+ef, f2) = f1
      (+enx, f3) = f2
      (+hstat, f4) = f3
      (+hrx, f5) = f4
      (+hry, f6) = f5
      (+hrq, hH0) = f6
      (+cw, ex1) = ex
      (+hrwh, +hli) = ex1
      +u1 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +rs = {[Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}] : List<&2, Hp.Rt>}
      +ys = cr.ys(q, g, a)
      +n = List.length(&2, A.Ag, ys)
      +D = Mv.Disp.cd(g, 1)
      +KK = Mv.Disp.ck(g, cr.ck0(q))
      +hH : {Hp.H(x, u1, Lr, rs, fs, []) == True{} : Bool} = hH0
      +A1 = cr.Held(x, u1, Lr, cw, El.Term.head(g))
      +E1 = U32.is_eq(Lg.St.reg(u1, Mc.R.cd()), D)
      +E2 = Nat.is_eq(U32.to_nat(D), n)
      +OR = Bool.not(Nat.is_le(n, 4n)) || (U32.is_eq(Lg.St.reg(u1, Mc.R.ck()), KK) && cr.Args(x, u1, Lr, ys, 0n))
      +h123 = K.bool.and_l(A1 && E1 && E2, OR, hli)
      +hOR = K.bool.and_r(A1 && E1 && E2, OR, hli)
      +h12 = K.bool.and_l(A1 && E1, E2, h123)
      +hE2 = K.bool.and_r(A1 && E1, E2, h123)
      +hA1 = K.bool.and_l(A1, E1, h12)
      +hE1 = K.bool.and_r(A1, E1, h12)
      +hm = Lg.St.cells(u1)
      +hVH = K.bool.and_l(Hp.V.Held(x, u1, Lr, cw, 0n, El.Term.head(g)) && Hp.V.rc(U32.to_nat(Lg.St.next(u1)), hm, cw, 0n),
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(u1)), hm, cw), x, u1, Lr), hA1)
      +hVH0 = K.bool.and_l(Hp.V.Held(x, u1, Lr, cw, 0n, El.Term.head(g)), Hp.V.rc(U32.to_nat(Lg.St.next(u1)), hm, cw, 0n), hVH)
      +hin = K.bool.and_l(Hp.V.in(x, u1, Lr, cw), Hp.V.is(Hp.V.at(x, u1, cw, 0n), El.Term.head(g)), hVH0)
      +his = K.bool.and_r(Hp.V.in(x, u1, Lr, cw), Hp.V.is(Hp.V.at(x, u1, cw, 0n), El.Term.head(g)), hVH0)
      +eat = MvC.cl.v_is_eq(Hp.V.at(x, u1, cw, 0n), El.Term.head(g), his)
      +hcell = MvC.cl.v_in_is_cell(x, u1, Lr, rs, fs, [], cw, hH, hin)
      +etg = Hp.view.tag(U32.to_nat(Lg.St.next(u1)), x, hm, cw, 0n, El.Term.head(g), eat)
      +tg = Hp.Tg(hm, cw)
      +ctag = Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref()))
      +he_tag = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref()), u1, tg, Mc.T.ref(),
        MvC.cl.eval_tag(Mc.M.g(Mc.R.wh()), u1, cw, hrwh, hcell), {==})
      +body0 = Mc.M.do([
        Mc.M.set(Mc.R.cm(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))),
        Mc.M.set(Mc.R.t1(), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(8)), Mc.M.c(8191))),
        Mc.M.when(cr.guard(), cr.dpre_stmt(Cr.Cir.Stmt.seq{Mv.Disp.call(), Cr.Cir.Stmt.seq{cr.switch(), Cr.Cir.Stmt.nop{}}}))])
      K.bool.case(U32.is_eq(tg, Mc.T.ref()), Or(Lg.Tot.with(funcs, cr.ref_blk(), u1, b, PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), H), cr.RefGo(x, st, q, g, a, fs, Lr, cx, cy)(u1)),
        +ht0 =>
          +hvt = Equal.trans(Bool, U32.is_eq(Hp.V.tag(El.Term.head(g)), Mc.T.ref()), U32.is_eq(tg, Mc.T.ref()), True{},
            Equal.sym(Bool, U32.is_eq(tg, Mc.T.ref()), U32.is_eq(Hp.V.tag(El.Term.head(g)), Mc.T.ref()),
              MvC.cl.vtag_eq(Mc.T.ref(), {==}, {==}, tg, El.Term.head(g), etg)), ht0)
          cr.ref_of_tag(El.Term.head(g), hvt, Or(Lg.Tot.with(funcs, cr.ref_blk(), u1, b, PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), H), cr.RefGo(x, st, q, g, a, fs, Lr, cx, cy)(u1)), +k => +eh =>
            +v1 = Hp.Fd(3n, hm, cw)
            +he_f3 = MvC.cl.eval_field(3n, Mc.M.g(Mc.R.wh()), u1, cw, hrwh, hcell)
            +hfix = MvC.cl.h_fix(x, u1, Lr, rs, fs, [], hH)
            +lt_cm = MvC.cl.reg_lt(x, u1, Mc.R.cm(), hfix, {==})
            +s1 = Lg.St.set(u1, Mc.R.cm(), v1)
            cr.fset(x, st, q, g, a, fs, Lr, cx, cy, u1, Mc.R.cm(), v1, {==}, {==}, {==}, {==}, {==}, {==},
              hwok, ef, enx, hstat, hrx, hry, hrq, hH, Or(Lg.Tot.with(funcs, cr.ref_blk(), u1, b, PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), H), cr.RefGo(x, st, q, g, a, fs, Lr, cx, cy)(u1)),
              +hwok1 => +ef1 => +enx1 => +hstat1 => +hrx1 => +hry1 => +hrq1 => +hH1 =>
                +hrcm1 = MvC.cl.reg_set_eq(u1, Mc.R.cm(), v1, lt_cm)
                +v2 = Mv.Disp.id(v1)
                +he_t1 : {Cr.Cir.eval(Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(8)), Mc.M.c(8191)), s1) == Some{v2} : Maybe<&2, U32>} =
                  MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(8)), Mc.M.c(8191), s1, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, v1, 8), 8191,
                    MvC.cl.eval_op(Cr.Cir.Op.shr_u{}, Mc.M.g(Mc.R.cm()), Mc.M.c(8), s1, v1, 8, hrcm1, {==}), {==})
                +lt_t1 = MvC.cl.reg_lt(x, s1, Mc.R.t1(), MvC.cl.h_fix(x, s1, Lr, rs, fs, [], hH1), {==})
                +s2 = Lg.St.set(s1, Mc.R.t1(), v2)
                cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s1, Mc.R.t1(), v2, {==}, {==}, {==}, {==}, {==}, {==},
                  hwok1, ef1, enx1, hstat1, hrx1, hry1, hrq1, hH1, Or(Lg.Tot.with(funcs, cr.ref_blk(), u1, b, PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), H), cr.RefGo(x, st, q, g, a, fs, Lr, cx, cy)(u1)),
                  +hwok2 => +ef2 => +enx2 => +hstat2 => +hrx2 => +hry2 => +hrq2 => +hH2 =>
                    +hrt1_2 = MvC.cl.reg_set_eq(s1, Mc.R.t1(), v2, lt_t1)
                    +hrcm2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.cm()), Lg.Reg(s1, Mc.R.cm()), Some{v1},
                      MvC.cl.reg_set_ne(s1, Mc.R.t1(), v2, Mc.R.cm(), lt_t1, {==}), hrcm1)
                    +hrwh2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.wh()), Lg.Reg(s1, Mc.R.wh()), Some{cw},
                      MvC.cl.reg_set_ne(s1, Mc.R.t1(), v2, Mc.R.wh(), lt_t1, {==}),
                      Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.wh()), Lg.Reg(u1, Mc.R.wh()), Some{cw},
                        MvC.cl.reg_set_ne(u1, Mc.R.cm(), v1, Mc.R.wh(), lt_cm, {==}), hrwh))
                    +vcd = Lg.St.reg(u1, Mc.R.cd())
                    +ecd = MvC.cl.u32_eq_ok(vcd, D, hE1)
                    +hrcdD = Equal.trans(Maybe<&2, U32>, Lg.Reg(u1, Mc.R.cd()), Some{vcd}, Some{D},
                      MvC.cl.reg_get_some(u1, Mc.R.cd(), MvC.cl.reg_lt(x, u1, Mc.R.cd(), hfix, {==})),
                      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, vcd, D, ecd))
                    +hrcd2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.cd()), Lg.Reg(s1, Mc.R.cd()), Some{D},
                      MvC.cl.reg_set_ne(s1, Mc.R.t1(), v2, Mc.R.cd(), lt_t1, {==}),
                      Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.cd()), Lg.Reg(u1, Mc.R.cd()), Some{D},
                        MvC.cl.reg_set_ne(u1, Mc.R.cm(), v1, Mc.R.cd(), lt_cm, {==}), hrcdD))
                    +vck = Lg.St.reg(u1, Mc.R.ck())
                    +hrck2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ck()), Lg.Reg(s1, Mc.R.ck()), Some{vck},
                      MvC.cl.reg_set_ne(s1, Mc.R.t1(), v2, Mc.R.ck(), lt_t1, {==}),
                      Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.ck()), Lg.Reg(u1, Mc.R.ck()), Some{vck},
                        MvC.cl.reg_set_ne(u1, Mc.R.cm(), v1, Mc.R.ck(), lt_cm, {==}),
                        MvC.cl.reg_get_some(u1, Mc.R.ck(), MvC.cl.reg_lt(x, u1, Mc.R.ck(), hfix, {==}))))
                    +eA = Mc.M.ne(Mc.M.g(Mc.R.t1()), Mc.M.c(0))
                    +eB = Mc.M.eq(Mc.M.g(Mc.R.cd()), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(21)), Mc.M.c(7)))
                    +eC = Mc.M.eq(Mc.M.g(Mc.R.ck()), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(24)), Mc.M.c(63)))
                    +he_a = MvC.cl.eval_op(Cr.Cir.Op.ne{}, Mc.M.g(Mc.R.t1()), Mc.M.c(0), s2, v2, 0, hrt1_2, {==})
                    +he_ar : {Cr.Cir.eval(Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(21)), Mc.M.c(7)), s2) == Some{Mv.Disp.ar(v1)} : Maybe<&2, U32>} =
                      MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(21)), Mc.M.c(7), s2, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, v1, 21), 7,
                        MvC.cl.eval_op(Cr.Cir.Op.shr_u{}, Mc.M.g(Mc.R.cm()), Mc.M.c(21), s2, v1, 21, hrcm2, {==}), {==})
                    +he_qm : {Cr.Cir.eval(Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(24)), Mc.M.c(63)), s2) == Some{Mv.Disp.qm(v1)} : Maybe<&2, U32>} =
                      MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(24)), Mc.M.c(63), s2, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, v1, 24), 63,
                        MvC.cl.eval_op(Cr.Cir.Op.shr_u{}, Mc.M.g(Mc.R.cm()), Mc.M.c(24), s2, v1, 24, hrcm2, {==}), {==})
                    +he_b = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.cd()), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(21)), Mc.M.c(7)), s2, D, Mv.Disp.ar(v1), hrcd2, he_ar)
                    +he_c = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.ck()), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(24)), Mc.M.c(63)), s2, vck, Mv.Disp.qm(v1), hrck2, he_qm)
                    +bA = U32.is_ne(v2, 0)
                    +bB = U32.is_eq(D, Mv.Disp.ar(v1))
                    +bC = U32.is_eq(vck, Mv.Disp.qm(v1))
                    +he_bc = cr.ev_and(eB, eC, s2, bB, bC, he_b, he_c)
                    +he_g = cr.ev_and(eA, Mc.M.and(eB, eC), s2, bA, Bool.and(bB, bC), he_a, he_bc)
                    K.bool.case(Bool.and(bA, Bool.and(bB, bC)), Or(Lg.Tot.with(funcs, cr.ref_blk(), u1, b, PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), H), cr.RefGo(x, st, q, g, a, fs, Lr, cx, cy)(u1)),
                      +hg =>
                        +hA = K.bool.and_l(bA, Bool.and(bB, bC), hg)
                        +hBC = K.bool.and_r(bA, Bool.and(bB, bC), hg)
                        +hB = K.bool.and_l(bB, bC, hBC)
                        +hC = K.bool.and_r(bB, bC, hBC)
                        +eat_k = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.at(x, u1, cw, 0n), Some{El.Term.head(g)}, Some{Bk.Term.Ref{k}}, eat,
                          Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, El.Term.head(g), Bk.Term.Ref{k}, eh))
                        +hsm = sm(s2, Lr, rs, fs, [], cw, k, hH2, eat_k, hA)
                        +eD = MvC.cl.u32_eq_ok(D, Mv.Disp.ar(v1), hB)
                        +e1 = K.nat.is_eq_ok(U32.to_nat(D), n, hE2)
                        +e2 = Equal.cong(U32, Nat, z => U32.to_nat(z), Mv.Disp.ar(v1), D, Equal.sym(U32, D, Mv.Disp.ar(v1), eD))
                        +hn4 = {(%e1 : {Nat.is_le(_, 4n) == True{} : Bool}; (%e2 : {Nat.is_le(_, 4n) == True{} : Bool}; MvC.cl.u32_le_nat(Mv.Disp.ar(v1), 4, hsm))) :
                          {Nat.is_le(n, 4n) == True{} : Bool}}
                        +hX = cr.or_not_l(Nat.is_le(n, 4n), U32.is_eq(vck, KK) && cr.Args(x, u1, Lr, ys, 0n), hOR, hn4)
                        +hE3 = K.bool.and_l(U32.is_eq(vck, KK), cr.Args(x, u1, Lr, ys, 0n), hX)
                        +hAr = K.bool.and_r(U32.is_eq(vck, KK), cr.Args(x, u1, Lr, ys, 0n), hX)
                        +eck = MvC.cl.u32_eq_ok(vck, KK, hE3)
                        +hrckK = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ck()), Some{vck}, Some{KK}, hrck2,
                          Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, vck, KK, eck))
                        +hC2 = {(%eck : {U32.is_eq(_, Mv.Disp.qm(v1)) == True{} : Bool}; hC) : {U32.is_eq(KK, Mv.Disp.qm(v1)) == True{} : Bool}}
                        +hArgs2 = cr.args_set(ys, x, s1, Lr, 0n, Mc.R.t1(), v2, lt_t1, {==}, {==}, {==}, {==},
                          cr.args_set(ys, x, u1, Lr, 0n, Mc.R.cm(), v1, lt_cm, {==}, {==}, {==}, {==}, hAr))
                        +hHeld2 = MvC.cl.hkid_set(s1, x, Lr, Mc.R.t1(), v2, cw, El.Term.head(g), MvC.cl.hkid_set(u1, x, Lr, Mc.R.cm(), v1, cw, El.Term.head(g), hA1))
                        +P1 = cr.Held(x, s2, Lr, cw, El.Term.head(g))
                        +P2 = cr.Args(x, s2, Lr, ys, 0n)
                        +P3 = Nat.is_le(n, 4n)
                        +hpb = K.bool.and_i(P1 && P2 && P3 && bA && bB, U32.is_eq(KK, Mv.Disp.qm(v1)),
                          K.bool.and_i(P1 && P2 && P3 && bA, bB,
                            K.bool.and_i(P1 && P2 && P3, bA,
                              K.bool.and_i(P1 && P2, P3, K.bool.and_i(P1, P2, hHeld2, hArgs2), hn4), hA), hB), hC2)
                        pre = {({(hwok2, (ef2, (enx2, (hstat2, (hrx2, (hry2, (hrq2, hH2))))))) : PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(s2)}, (hrwh2, (eh, (hrcd2, (hrckK, (hrt1_2, hpb)))))) : cr.Pre(x, st, q, g, a, fs, Lr, cx, cy, cw, k)(s2)}
                        +he_tag1 = {(%ht0 : {Cr.Cir.eval(ctag, u1) == Some{Bool.to_u32(_)} : Maybe<&2, U32>}; he_tag) : {Cr.Cir.eval(ctag, u1) == Some{1} : Maybe<&2, U32>}}
                        +he_g1 = {(%hg : {Cr.Cir.eval(cr.guard(), s2) == Some{Bool.to_u32(_)} : Maybe<&2, U32>}; he_g) : {Cr.Cir.eval(cr.guard(), s2) == Some{1} : Maybe<&2, U32>}}
                        Inr{(cw, (k, (v1, (v2, (he_tag1, (he_f3, (lt_cm, (he_t1, (lt_t1, (he_g1, pre))))))))))},
                      +hng =>
                        Inl{cr.when_b(funcs, ctag, body0, u1, b, PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), H, U32.is_eq(tg, Mc.T.ref()), he_tag,
                          +_ => MvC.cl.tot_seq_set(funcs, Mc.R.cm(), Mc.M.f(3n, Mc.M.g(Mc.R.wh())),
                            Mc.M.do([Mc.M.set(Mc.R.t1(), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(8)), Mc.M.c(8191))),
                              Mc.M.when(cr.guard(), cr.dpre_stmt(Cr.Cir.Stmt.seq{Mv.Disp.call(), Cr.Cir.Stmt.seq{cr.switch(), Cr.Cir.Stmt.nop{}}}))]),
                            u1, b, PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), H, v1, he_f3, lt_cm,
                            MvC.cl.tot_seq_set(funcs, Mc.R.t1(), Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(8)), Mc.M.c(8191)),
                              Mc.M.do([Mc.M.when(cr.guard(), cr.dpre_stmt(Cr.Cir.Stmt.seq{Mv.Disp.call(), Cr.Cir.Stmt.seq{cr.switch(), Cr.Cir.Stmt.nop{}}}))]),
                              s1, b, PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), H, v2, he_t1, lt_t1,
                              MvC.cl.tot_seq_nop(funcs, Mc.M.when(cr.guard(), cr.dpre_stmt(Cr.Cir.Stmt.seq{Mv.Disp.call(), Cr.Cir.Stmt.seq{cr.switch(), Cr.Cir.Stmt.nop{}}})),
                                s2, b, PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), H,
                                cr.when_b(funcs, cr.guard(), cr.dpre_stmt(Cr.Cir.Stmt.seq{Mv.Disp.call(), Cr.Cir.Stmt.seq{cr.switch(), Cr.Cir.Stmt.nop{}}}),
                                  s2, b, PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), H, Bool.and(bA, Bool.and(bB, bC)), he_g,
                                  +hy => K.bool.tf2(Lg.Tot.with(funcs, cr.dpre_stmt(Cr.Cir.Stmt.seq{Mv.Disp.call(), Cr.Cir.Stmt.seq{cr.switch(), Cr.Cir.Stmt.nop{}}}), s2, b, PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), H),
                                    Bool.and(bA, Bool.and(bB, bC)), hy, hng),
                                  +_ => {(hwok2, (ef2, (enx2, (hstat2, (hrx2, (hry2, (hrq2, hH2))))))) : PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(s2)})))),
                          +hn => K.bool.tf2(PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u1), U32.is_eq(tg, Mc.T.ref()), ht0, hn))})))),
        +hf0 =>
          Inl{cr.when_b(funcs, ctag, body0, u1, b, PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), H, U32.is_eq(tg, Mc.T.ref()), he_tag,
            +hy => K.bool.tf2(Lg.Tot.with(funcs, body0, u1, b, PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), H), U32.is_eq(tg, Mc.T.ref()), hy, hf0),
            +_ => {(hwok, (ef, (enx, (hstat, (hrx, (hry, (hrq, hH))))))) : PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u1)})})

# the state sd right before FN.cg_dispatch's call, with the live cells L, the
# head Ref k in the cell crc: the arguments owned (Disp.at), wt the head's
# field 2, cd and ck the spine's count and mask, first/next/Stat against st,
# L no longer than Lr
def cr.AtF(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +L: List<&2, U32>, +k: List<&2, Word(8n)>, +crc: U32) -> Cr.Cir.State -> Type:
  sd => {El.Term.head(g) == Bk.Term.Ref{k} : Bk.Term} &
    {Hp.V.at(x, sd, crc, 0n) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>} &
    {Lg.Reg(sd, Mc.R.wt()) == Some{Hp.Fd(2n, Lg.St.cells(sd), crc)} : Maybe<&2, U32>} &
    {Lg.Reg(sd, Mc.R.cd()) == Some{Mv.Disp.cd(g, 1)} : Maybe<&2, U32>} &
    {Lg.Reg(sd, Mc.R.ck()) == Some{Mv.Disp.ck(g, cr.ck0(q))} : Maybe<&2, U32>} &
    {Mv.Disp.at(x, sd, L, fs, q, g, a, Hp.Fd(3n, Lg.St.cells(sd), crc)) &&
      U32.is_eq(Lg.St.first(sd), Lg.St.first(st)) && U32.is_eq(Lg.St.next(sd), Lg.St.next(st)) &&
      Nat.is_le(Me.Stat(sd), Me.Stat(st)) && Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, Lr)) == True{} : Bool}

def cr.AtCall(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>) -> Cr.Cir.State -> Type:
  sd => &L:List<&2, U32> -> &k:List<&2, Word(8n)> -> &crc:U32 -> cr.AtF(x, st, q, g, a, fs, Lr, L, k, crc)(sd)

# cr.dpre's 4 incs: each argument of ys becomes the last root (CPS)
def cr.dpre.incs(ys: List<&2, A.Ag>, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>,
  +rx: Hp.Rt, +ry: Hp.Rt, +fs: List<&2, A.AF>, +rest: Cr.Cir.Stmt, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hs: {Hp.H(x, s, L, [rx, ry], fs, []) == True{} : Bool},
  +ha: {cr.Args(x, s, L, ys, 0n) == True{} : Bool},
  +hn: {Nat.is_le(List.length(&2, A.Ag, ys), 4n) == True{} : Bool},
  k: @+hH: {Hp.H(x, CD.cd.st(s, 4n), L, Con{rx, Con{ry, Mv.Disp.rts(s, ys, 0n)}}, fs, []) &&
    Nat.is_le(R.Stat(CD.cd.st(s, 4n)), R.Stat(s)) == True{} : Bool} -> Lg.Tot.with(R.Funcs(extra), rest, CD.cd.st(s, 4n), b, Q, H)) ->
  Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cs()), Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.csrc()),
    Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cnew()), Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cj()), rest}}}}, s, b, Q, H):
  match ys:
    case Nil{}:
      +funcs = R.Funcs(extra)
      +hfix = MvC.cl.h_fix(x, s, L, [rx, ry], fs, [], hs)
      +c0 = Lg.St.reg(s, Mc.R.cs())
      +c1 = Lg.St.reg(s, Mc.R.csrc())
      +c2 = Lg.St.reg(s, Mc.R.cnew())
      +c3 = Lg.St.reg(s, Mc.R.cj())
      +u1 = CD.cd.st(s, 1n)
      +u2 = CD.cd.st(s, 2n)
      +u3 = CD.cd.st(s, 3n)
      +r3 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cj()), rest} : Cr.Cir.Stmt}
      +r2 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cnew()), r3} : Cr.Cir.Stmt}
      +r1 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.csrc()), r2} : Cr.Cir.Stmt}
      +hr0 = MvC.cl.reg_get_some(s, Mc.R.cs(), MvC.cl.reg_lt(x, s, Mc.R.cs(), hfix, {==}))
      +hr1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u1, Mc.R.csrc()), Lg.Reg(s, Mc.R.csrc()), Some{c1},
        CD.cd.st_reg(s, 1n, Mc.R.csrc()), MvC.cl.reg_get_some(s, Mc.R.csrc(), MvC.cl.reg_lt(x, s, Mc.R.csrc(), hfix, {==})))
      +hr2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u2, Mc.R.cnew()), Lg.Reg(s, Mc.R.cnew()), Some{c2},
        CD.cd.st_reg(s, 2n, Mc.R.cnew()), MvC.cl.reg_get_some(s, Mc.R.cnew(), MvC.cl.reg_lt(x, s, Mc.R.cnew(), hfix, {==})))
      +hr3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u3, Mc.R.cj()), Lg.Reg(s, Mc.R.cj()), Some{c3},
        CD.cd.st_reg(s, 3n, Mc.R.cj()), MvC.cl.reg_get_some(s, Mc.R.cj(), MvC.cl.reg_lt(x, s, Mc.R.cj(), hfix, {==})))
      +S = R.Stat(s)
      +hs0 = K.bool.and_i(Hp.H(x, s, L, [rx, ry], fs, []), Nat.is_le(S, S), hs, MvC.cl.le_refl(S))
      +z0 = U32.is_zero(c0)
      +z1 = U32.is_zero(c1)
      +z2 = U32.is_zero(c2)
      +z3 = U32.is_zero(c3)
      +ez0 = K.bool.and_l(z0, z1, K.bool.and_l(z0 && z1, z2, K.bool.and_l(z0 && z1 && z2, z3, ha)))
      +ez1 = K.bool.and_r(z0, z1, K.bool.and_l(z0 && z1, z2, K.bool.and_l(z0 && z1 && z2, z3, ha)))
      +ez2 = K.bool.and_r(z0 && z1, z2, K.bool.and_l(z0 && z1 && z2, z3, ha))
      +ez3 = K.bool.and_r(z0 && z1 && z2, z3, ha)
      CD.cd.inc_zero(funcs, Mc.R.cs(), r1, s, b, Q, H, x, L, [rx, ry], fs, c0, S, hr0, ez0, hs0, +h1 =>
        CD.cd.inc_zero(funcs, Mc.R.csrc(), r2, u1, b, Q, H, x, L, [rx, ry], fs, c1, S, hr1, ez1, h1, +h2 =>
          CD.cd.inc_zero(funcs, Mc.R.cnew(), r3, u2, b, Q, H, x, L, [rx, ry], fs, c2, S, hr2, ez2, h2, +h3 =>
            CD.cd.inc_zero(funcs, Mc.R.cj(), rest, u3, b, Q, H, x, L, [rx, ry], fs, c3, S, hr3, ez3, h3, +h4 => k(h4)))))
    case Con{A.Ag{_, _, +t0}, Nil{}}:
      +funcs = R.Funcs(extra)
      +hfix = MvC.cl.h_fix(x, s, L, [rx, ry], fs, [], hs)
      +c0 = Lg.St.reg(s, Mc.R.cs())
      +c1 = Lg.St.reg(s, Mc.R.csrc())
      +c2 = Lg.St.reg(s, Mc.R.cnew())
      +c3 = Lg.St.reg(s, Mc.R.cj())
      +u1 = CD.cd.st(s, 1n)
      +u2 = CD.cd.st(s, 2n)
      +u3 = CD.cd.st(s, 3n)
      +r3 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cj()), rest} : Cr.Cir.Stmt}
      +r2 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cnew()), r3} : Cr.Cir.Stmt}
      +r1 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.csrc()), r2} : Cr.Cir.Stmt}
      +hr0 = MvC.cl.reg_get_some(s, Mc.R.cs(), MvC.cl.reg_lt(x, s, Mc.R.cs(), hfix, {==}))
      +hr1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u1, Mc.R.csrc()), Lg.Reg(s, Mc.R.csrc()), Some{c1},
        CD.cd.st_reg(s, 1n, Mc.R.csrc()), MvC.cl.reg_get_some(s, Mc.R.csrc(), MvC.cl.reg_lt(x, s, Mc.R.csrc(), hfix, {==})))
      +hr2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u2, Mc.R.cnew()), Lg.Reg(s, Mc.R.cnew()), Some{c2},
        CD.cd.st_reg(s, 2n, Mc.R.cnew()), MvC.cl.reg_get_some(s, Mc.R.cnew(), MvC.cl.reg_lt(x, s, Mc.R.cnew(), hfix, {==})))
      +hr3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u3, Mc.R.cj()), Lg.Reg(s, Mc.R.cj()), Some{c3},
        CD.cd.st_reg(s, 3n, Mc.R.cj()), MvC.cl.reg_get_some(s, Mc.R.cj(), MvC.cl.reg_lt(x, s, Mc.R.cj(), hfix, {==})))
      +S = R.Stat(s)
      +hs0 = K.bool.and_i(Hp.H(x, s, L, [rx, ry], fs, []), Nat.is_le(S, S), hs, MvC.cl.le_refl(S))
      +z1 = U32.is_zero(c1)
      +z2 = U32.is_zero(c2)
      +z3 = U32.is_zero(c3)
      +A0 = cr.Held(x, s, L, c0, t0)
      +hn0 = K.bool.and_l(A0, z1 && z2 && z3, ha)
      +hz = K.bool.and_r(A0, z1 && z2 && z3, ha)
      +ez1 = K.bool.and_l(z1, z2, K.bool.and_l(z1 && z2, z3, hz))
      +ez2 = K.bool.and_r(z1, z2, K.bool.and_l(z1 && z2, z3, hz))
      +ez3 = K.bool.and_r(z1 && z2, z3, hz)
      +R1 = {[rx, ry, Hp.Rt{c0, 0n, t0}] : List<&2, Hp.Rt>}
      CD.cd.inc_held(funcs, Mc.R.cs(), r1, s, b, Q, H, x, L, [], rx, ry, fs, c0, t0, S, hr0, hs0, hn0, {==}, +h1 =>
        CD.cd.inc_zero(funcs, Mc.R.csrc(), r2, u1, b, Q, H, x, L, R1, fs, c1, S, hr1, ez1, h1, +h2 =>
          CD.cd.inc_zero(funcs, Mc.R.cnew(), r3, u2, b, Q, H, x, L, R1, fs, c2, S, hr2, ez2, h2, +h3 =>
            CD.cd.inc_zero(funcs, Mc.R.cj(), rest, u3, b, Q, H, x, L, R1, fs, c3, S, hr3, ez3, h3, +h4 => k(h4)))))
    case Con{A.Ag{_, _, +t0}, Con{A.Ag{_, _, +t1}, Nil{}}}:
      +funcs = R.Funcs(extra)
      +hfix = MvC.cl.h_fix(x, s, L, [rx, ry], fs, [], hs)
      +c0 = Lg.St.reg(s, Mc.R.cs())
      +c1 = Lg.St.reg(s, Mc.R.csrc())
      +c2 = Lg.St.reg(s, Mc.R.cnew())
      +c3 = Lg.St.reg(s, Mc.R.cj())
      +u1 = CD.cd.st(s, 1n)
      +u2 = CD.cd.st(s, 2n)
      +u3 = CD.cd.st(s, 3n)
      +r3 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cj()), rest} : Cr.Cir.Stmt}
      +r2 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cnew()), r3} : Cr.Cir.Stmt}
      +r1 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.csrc()), r2} : Cr.Cir.Stmt}
      +hr0 = MvC.cl.reg_get_some(s, Mc.R.cs(), MvC.cl.reg_lt(x, s, Mc.R.cs(), hfix, {==}))
      +hr1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u1, Mc.R.csrc()), Lg.Reg(s, Mc.R.csrc()), Some{c1},
        CD.cd.st_reg(s, 1n, Mc.R.csrc()), MvC.cl.reg_get_some(s, Mc.R.csrc(), MvC.cl.reg_lt(x, s, Mc.R.csrc(), hfix, {==})))
      +hr2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u2, Mc.R.cnew()), Lg.Reg(s, Mc.R.cnew()), Some{c2},
        CD.cd.st_reg(s, 2n, Mc.R.cnew()), MvC.cl.reg_get_some(s, Mc.R.cnew(), MvC.cl.reg_lt(x, s, Mc.R.cnew(), hfix, {==})))
      +hr3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u3, Mc.R.cj()), Lg.Reg(s, Mc.R.cj()), Some{c3},
        CD.cd.st_reg(s, 3n, Mc.R.cj()), MvC.cl.reg_get_some(s, Mc.R.cj(), MvC.cl.reg_lt(x, s, Mc.R.cj(), hfix, {==})))
      +S = R.Stat(s)
      +hs0 = K.bool.and_i(Hp.H(x, s, L, [rx, ry], fs, []), Nat.is_le(S, S), hs, MvC.cl.le_refl(S))
      +z2 = U32.is_zero(c2)
      +z3 = U32.is_zero(c3)
      +A0 = cr.Held(x, s, L, c0, t0)
      +A1 = cr.Held(x, s, L, c1, t1)
      +hn0 = K.bool.and_l(A0, A1 && (z2 && z3), ha)
      +ha1 = K.bool.and_r(A0, A1 && (z2 && z3), ha)
      +hn1 = K.bool.and_l(A1, z2 && z3, ha1)
      +hz = K.bool.and_r(A1, z2 && z3, ha1)
      +ez2 = K.bool.and_l(z2, z3, hz)
      +ez3 = K.bool.and_r(z2, z3, hz)
      +R2 = {[rx, ry, Hp.Rt{c0, 0n, t0}, Hp.Rt{c1, 0n, t1}] : List<&2, Hp.Rt>}
      CD.cd.inc_held(funcs, Mc.R.cs(), r1, s, b, Q, H, x, L, [], rx, ry, fs, c0, t0, S, hr0, hs0, hn0, {==}, +h1 =>
        CD.cd.inc_held(funcs, Mc.R.csrc(), r2, u1, b, Q, H, x, L, [Hp.Rt{c0, 0n, t0}], rx, ry, fs, c1, t1, S, hr1, h1,
          CD.cd.st_keep(x, s, 1n, L, c1, t1, hn1), {==}, +h2 =>
          CD.cd.inc_zero(funcs, Mc.R.cnew(), r3, u2, b, Q, H, x, L, R2, fs, c2, S, hr2, ez2, h2, +h3 =>
            CD.cd.inc_zero(funcs, Mc.R.cj(), rest, u3, b, Q, H, x, L, R2, fs, c3, S, hr3, ez3, h3, +h4 => k(h4)))))
    case Con{A.Ag{_, _, +t0}, Con{A.Ag{_, _, +t1}, Con{A.Ag{_, _, +t2}, Nil{}}}}:
      +funcs = R.Funcs(extra)
      +hfix = MvC.cl.h_fix(x, s, L, [rx, ry], fs, [], hs)
      +c0 = Lg.St.reg(s, Mc.R.cs())
      +c1 = Lg.St.reg(s, Mc.R.csrc())
      +c2 = Lg.St.reg(s, Mc.R.cnew())
      +c3 = Lg.St.reg(s, Mc.R.cj())
      +u1 = CD.cd.st(s, 1n)
      +u2 = CD.cd.st(s, 2n)
      +u3 = CD.cd.st(s, 3n)
      +r3 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cj()), rest} : Cr.Cir.Stmt}
      +r2 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cnew()), r3} : Cr.Cir.Stmt}
      +r1 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.csrc()), r2} : Cr.Cir.Stmt}
      +hr0 = MvC.cl.reg_get_some(s, Mc.R.cs(), MvC.cl.reg_lt(x, s, Mc.R.cs(), hfix, {==}))
      +hr1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u1, Mc.R.csrc()), Lg.Reg(s, Mc.R.csrc()), Some{c1},
        CD.cd.st_reg(s, 1n, Mc.R.csrc()), MvC.cl.reg_get_some(s, Mc.R.csrc(), MvC.cl.reg_lt(x, s, Mc.R.csrc(), hfix, {==})))
      +hr2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u2, Mc.R.cnew()), Lg.Reg(s, Mc.R.cnew()), Some{c2},
        CD.cd.st_reg(s, 2n, Mc.R.cnew()), MvC.cl.reg_get_some(s, Mc.R.cnew(), MvC.cl.reg_lt(x, s, Mc.R.cnew(), hfix, {==})))
      +hr3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u3, Mc.R.cj()), Lg.Reg(s, Mc.R.cj()), Some{c3},
        CD.cd.st_reg(s, 3n, Mc.R.cj()), MvC.cl.reg_get_some(s, Mc.R.cj(), MvC.cl.reg_lt(x, s, Mc.R.cj(), hfix, {==})))
      +S = R.Stat(s)
      +hs0 = K.bool.and_i(Hp.H(x, s, L, [rx, ry], fs, []), Nat.is_le(S, S), hs, MvC.cl.le_refl(S))
      +z3 = U32.is_zero(c3)
      +A0 = cr.Held(x, s, L, c0, t0)
      +A1 = cr.Held(x, s, L, c1, t1)
      +A2 = cr.Held(x, s, L, c2, t2)
      +hn0 = K.bool.and_l(A0, A1 && (A2 && z3), ha)
      +ha1 = K.bool.and_r(A0, A1 && (A2 && z3), ha)
      +hn1 = K.bool.and_l(A1, A2 && z3, ha1)
      +ha2 = K.bool.and_r(A1, A2 && z3, ha1)
      +hn2 = K.bool.and_l(A2, z3, ha2)
      +ez3 = K.bool.and_r(A2, z3, ha2)
      +R3 = {[rx, ry, Hp.Rt{c0, 0n, t0}, Hp.Rt{c1, 0n, t1}, Hp.Rt{c2, 0n, t2}] : List<&2, Hp.Rt>}
      CD.cd.inc_held(funcs, Mc.R.cs(), r1, s, b, Q, H, x, L, [], rx, ry, fs, c0, t0, S, hr0, hs0, hn0, {==}, +h1 =>
        CD.cd.inc_held(funcs, Mc.R.csrc(), r2, u1, b, Q, H, x, L, [Hp.Rt{c0, 0n, t0}], rx, ry, fs, c1, t1, S, hr1, h1,
          CD.cd.st_keep(x, s, 1n, L, c1, t1, hn1), {==}, +h2 =>
          CD.cd.inc_held(funcs, Mc.R.cnew(), r3, u2, b, Q, H, x, L, [Hp.Rt{c0, 0n, t0}, Hp.Rt{c1, 0n, t1}], rx, ry, fs, c2, t2, S, hr2, h2,
            CD.cd.st_keep(x, s, 2n, L, c2, t2, hn2), {==}, +h3 =>
            CD.cd.inc_zero(funcs, Mc.R.cj(), rest, u3, b, Q, H, x, L, R3, fs, c3, S, hr3, ez3, h3, +h4 => k(h4)))))
    case Con{A.Ag{_, _, +t0}, Con{A.Ag{_, _, +t1}, Con{A.Ag{_, _, +t2}, Con{A.Ag{_, _, +t3}, Nil{}}}}}:
      +funcs = R.Funcs(extra)
      +hfix = MvC.cl.h_fix(x, s, L, [rx, ry], fs, [], hs)
      +c0 = Lg.St.reg(s, Mc.R.cs())
      +c1 = Lg.St.reg(s, Mc.R.csrc())
      +c2 = Lg.St.reg(s, Mc.R.cnew())
      +c3 = Lg.St.reg(s, Mc.R.cj())
      +u1 = CD.cd.st(s, 1n)
      +u2 = CD.cd.st(s, 2n)
      +u3 = CD.cd.st(s, 3n)
      +r3 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cj()), rest} : Cr.Cir.Stmt}
      +r2 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cnew()), r3} : Cr.Cir.Stmt}
      +r1 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.csrc()), r2} : Cr.Cir.Stmt}
      +hr0 = MvC.cl.reg_get_some(s, Mc.R.cs(), MvC.cl.reg_lt(x, s, Mc.R.cs(), hfix, {==}))
      +hr1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u1, Mc.R.csrc()), Lg.Reg(s, Mc.R.csrc()), Some{c1},
        CD.cd.st_reg(s, 1n, Mc.R.csrc()), MvC.cl.reg_get_some(s, Mc.R.csrc(), MvC.cl.reg_lt(x, s, Mc.R.csrc(), hfix, {==})))
      +hr2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u2, Mc.R.cnew()), Lg.Reg(s, Mc.R.cnew()), Some{c2},
        CD.cd.st_reg(s, 2n, Mc.R.cnew()), MvC.cl.reg_get_some(s, Mc.R.cnew(), MvC.cl.reg_lt(x, s, Mc.R.cnew(), hfix, {==})))
      +hr3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u3, Mc.R.cj()), Lg.Reg(s, Mc.R.cj()), Some{c3},
        CD.cd.st_reg(s, 3n, Mc.R.cj()), MvC.cl.reg_get_some(s, Mc.R.cj(), MvC.cl.reg_lt(x, s, Mc.R.cj(), hfix, {==})))
      +S = R.Stat(s)
      +hs0 = K.bool.and_i(Hp.H(x, s, L, [rx, ry], fs, []), Nat.is_le(S, S), hs, MvC.cl.le_refl(S))
      +A0 = cr.Held(x, s, L, c0, t0)
      +A1 = cr.Held(x, s, L, c1, t1)
      +A2 = cr.Held(x, s, L, c2, t2)
      +A3 = cr.Held(x, s, L, c3, t3)
      +hn0 = K.bool.and_l(A0, A1 && (A2 && (A3 && True{})), ha)
      +ha1 = K.bool.and_r(A0, A1 && (A2 && (A3 && True{})), ha)
      +hn1 = K.bool.and_l(A1, A2 && (A3 && True{}), ha1)
      +ha2 = K.bool.and_r(A1, A2 && (A3 && True{}), ha1)
      +hn2 = K.bool.and_l(A2, A3 && True{}, ha2)
      +ha3 = K.bool.and_r(A2, A3 && True{}, ha2)
      +hn3 = K.bool.and_l(A3, True{}, ha3)
      CD.cd.inc_held(funcs, Mc.R.cs(), r1, s, b, Q, H, x, L, [], rx, ry, fs, c0, t0, S, hr0, hs0, hn0, {==}, +h1 =>
        CD.cd.inc_held(funcs, Mc.R.csrc(), r2, u1, b, Q, H, x, L, [Hp.Rt{c0, 0n, t0}], rx, ry, fs, c1, t1, S, hr1, h1,
          CD.cd.st_keep(x, s, 1n, L, c1, t1, hn1), {==}, +h2 =>
          CD.cd.inc_held(funcs, Mc.R.cnew(), r3, u2, b, Q, H, x, L, [Hp.Rt{c0, 0n, t0}, Hp.Rt{c1, 0n, t1}], rx, ry, fs, c2, t2, S, hr2, h2,
            CD.cd.st_keep(x, s, 2n, L, c2, t2, hn2), {==}, +h3 =>
            CD.cd.inc_held(funcs, Mc.R.cj(), rest, u3, b, Q, H, x, L, [Hp.Rt{c0, 0n, t0}, Hp.Rt{c1, 0n, t1}, Hp.Rt{c2, 0n, t2}],
              rx, ry, fs, c3, t3, S, hr3, h3, CD.cd.st_keep(x, s, 3n, L, c3, t3, hn3), {==}, +h4 => k(h4)))))
    case Con{_, Con{_, Con{_, Con{_, Con{_, _}}}}}:
      +funcs = R.Funcs(extra)
      +hfix = MvC.cl.h_fix(x, s, L, [rx, ry], fs, [], hs)
      +c0 = Lg.St.reg(s, Mc.R.cs())
      +c1 = Lg.St.reg(s, Mc.R.csrc())
      +c2 = Lg.St.reg(s, Mc.R.cnew())
      +c3 = Lg.St.reg(s, Mc.R.cj())
      +u1 = CD.cd.st(s, 1n)
      +u2 = CD.cd.st(s, 2n)
      +u3 = CD.cd.st(s, 3n)
      +r3 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cj()), rest} : Cr.Cir.Stmt}
      +r2 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cnew()), r3} : Cr.Cir.Stmt}
      +r1 = {Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.csrc()), r2} : Cr.Cir.Stmt}
      +hr0 = MvC.cl.reg_get_some(s, Mc.R.cs(), MvC.cl.reg_lt(x, s, Mc.R.cs(), hfix, {==}))
      +hr1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u1, Mc.R.csrc()), Lg.Reg(s, Mc.R.csrc()), Some{c1},
        CD.cd.st_reg(s, 1n, Mc.R.csrc()), MvC.cl.reg_get_some(s, Mc.R.csrc(), MvC.cl.reg_lt(x, s, Mc.R.csrc(), hfix, {==})))
      +hr2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u2, Mc.R.cnew()), Lg.Reg(s, Mc.R.cnew()), Some{c2},
        CD.cd.st_reg(s, 2n, Mc.R.cnew()), MvC.cl.reg_get_some(s, Mc.R.cnew(), MvC.cl.reg_lt(x, s, Mc.R.cnew(), hfix, {==})))
      +hr3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u3, Mc.R.cj()), Lg.Reg(s, Mc.R.cj()), Some{c3},
        CD.cd.st_reg(s, 3n, Mc.R.cj()), MvC.cl.reg_get_some(s, Mc.R.cj(), MvC.cl.reg_lt(x, s, Mc.R.cj(), hfix, {==})))
      +S = R.Stat(s)
      +hs0 = K.bool.and_i(Hp.H(x, s, L, [rx, ry], fs, []), Nat.is_le(S, S), hs, MvC.cl.le_refl(S))
      K.bool.ff(Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cs()), Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.csrc()),
        Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cnew()), Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.cj()), rest}}}}, s, b, Q, H), hn)

# the ref block's guarded body, from Pre: the 4 incs, set wt, dec y, dec x
# reach AtCall (CPS: then c)
def cr.dpre(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +s: Cr.Cir.State, +cw: U32, +k: List<&2, Word(8n)>,
  pre: cr.Pre(x, st, q, g, a, fs, Lr, cx, cy, cw, k)(s),
  +c: Cr.Cir.Stmt, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  kc: @+sd: Cr.Cir.State -> cr.AtCall(x, st, q, g, a, fs, Lr)(sd) -> Lg.Tot.with(R.Funcs(extra), c, sd, b, Q, H)) ->
  Lg.Tot.with(R.Funcs(extra), cr.dpre_stmt(c), s, b, Q, H):
  (fail, p1) = pre
  (+hrwh, p2) = p1
  (+eh, p3) = p2
  (+hrcd, p4) = p3
  (+hrck, p5) = p4
  (+hrt1, hpb0) = p5
  +hpb : {cr.PreB(x, q, g, a, Lr, s, cw) == True{} : Bool} = hpb0
  PP.pp.fail_elim(x, st, q, g, a, fs, Lr, cx, cy, s, fail, Lg.Tot.with(R.Funcs(extra), cr.dpre_stmt(c), s, b, Q, H),
    +hwok => +ef => +enx => +hstat => +hrx => +hry => +hrq => +hH =>
    +funcs = R.Funcs(extra)
    +ys = cr.ys(q, g, a)
    +R0 = Mv.Disp.rts(s, ys, 0n)
    +rx = {Hp.Rt{cx, 0n, g} : Hp.Rt}
    +ry = {Hp.Rt{cy, 0n, a} : Hp.Rt}
    +rw = {Hp.Rt{cw, 0n, Bk.Term.Ref{k}} : Hp.Rt}
    +f3 = Hp.Fd(3n, Lg.St.cells(s), cw)
    +Pheld = cr.Held(x, s, Lr, cw, El.Term.head(g))
    +Pargs = cr.Args(x, s, Lr, ys, 0n)
    +Plen = Nat.is_le(List.length(&2, A.Ag, ys), 4n)
    +Pne = U32.is_ne(Mv.Disp.id(f3), 0)
    +Par = U32.is_eq(Mv.Disp.cd(g, 1), Mv.Disp.ar(f3))
    +Pqm = U32.is_eq(Mv.Disp.ck(g, cr.ck0(q)), Mv.Disp.qm(f3))
    +hb5 = K.bool.and_l(Pheld && Pargs && Plen && Pne && Par, Pqm, hpb)
    +hqm = K.bool.and_r(Pheld && Pargs && Plen && Pne && Par, Pqm, hpb)
    +hb4 = K.bool.and_l(Pheld && Pargs && Plen && Pne, Par, hb5)
    +har = K.bool.and_r(Pheld && Pargs && Plen && Pne, Par, hb5)
    +hb3 = K.bool.and_l(Pheld && Pargs && Plen, Pne, hb4)
    +hne = K.bool.and_r(Pheld && Pargs && Plen, Pne, hb4)
    +hb2 = K.bool.and_l(Pheld && Pargs, Plen, hb3)
    +hlen = K.bool.and_r(Pheld && Pargs, Plen, hb3)
    +hheld = K.bool.and_l(Pheld, Pargs, hb2)
    +hargs = K.bool.and_r(Pheld, Pargs, hb2)
    +h307 = MvC.cl.imgok_im_le(x, Lg.St.cells(s), MvC.cl.fix_img(x, s, MvC.cl.h_fix(x, s, Lr, [rx, ry], fs, [], hH)))
    +u4 = CD.cd.st(s, 4n)
    +rest4 = {Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wh()))),
      Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.y()), Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.x()), c}}} : Cr.Cir.Stmt}
    +rest5 = {Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.y()), Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.x()), c}} : Cr.Cir.Stmt}
    +rest6 = {Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.x()), c} : Cr.Cir.Stmt}
    cr.dpre.incs(ys, extra, x, s, Lr, rx, ry, fs, rest4, b, Q, H, hH, hargs, hlen, +h4 =>
      +rs4 = {Con{rx, Con{ry, R0}} : List<&2, Hp.Rt>}
      +hH4 = K.bool.and_l(Hp.H(x, u4, Lr, rs4, fs, []), Nat.is_le(R.Stat(u4), R.Stat(s)), h4)
      +hst4 = K.bool.and_r(Hp.H(x, u4, Lr, rs4, fs, []), Nat.is_le(R.Stat(u4), R.Stat(s)), h4)
      +hfix4 = MvC.cl.h_fix(x, u4, Lr, rs4, fs, [], hH4)
      +ltwt = MvC.cl.reg_lt(x, u4, Mc.R.wt(), hfix4, {==})
      +hhd4 = CD.cd.st_keep(x, s, 4n, Lr, cw, El.Term.head(g), hheld)
      +HV4 = Hp.V.Held(x, u4, Lr, cw, 0n, El.Term.head(g))
      +RC4 = Hp.V.rc(U32.to_nat(Lg.St.next(u4)), Lg.St.cells(u4), cw, 0n)
      +AI4 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(u4)), Lg.St.cells(u4), cw), x, u4, Lr)
      +hin4 = K.bool.and_l(Hp.V.in(x, u4, Lr, cw), Hp.V.is(Hp.V.at(x, u4, cw, 0n), El.Term.head(g)),
        K.bool.and_l(HV4, RC4, K.bool.and_l(HV4 && RC4, AI4, hhd4)))
      +hcell4 = MvE.ev.in_is_cell(x, u4, Lr, rs4, fs, [], cw, hH4, hin4)
      +hrwh4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u4, Mc.R.wh()), Lg.Reg(s, Mc.R.wh()), Some{cw}, CD.cd.st_reg(s, 4n, Mc.R.wh()), hrwh)
      +v = Hp.Fd(2n, Lg.St.cells(u4), cw)
      +he = MvC.cl.eval_field(2n, Mc.M.g(Mc.R.wh()), u4, cw, hrwh4, hcell4)
      +u5 = Lg.St.set(u4, Mc.R.wt(), v)
      +hH5 = Hp.h.set(x, u4, Lr, rs4, fs, [], Mc.R.wt(), v, hH4, {==})
      +hhd5 = MvE.ev.set_keep_held_rc(x, u4, Mc.R.wt(), v, Lr, cw, 0n, El.Term.head(g), hhd4)
      +HV5 = Hp.V.Held(x, u5, Lr, cw, 0n, Bk.Term.Ref{k})
      +RC5 = Hp.V.rc(U32.to_nat(Lg.St.next(u5)), Lg.St.cells(u5), cw, 0n)
      +AI5 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(u5)), Lg.St.cells(u5), cw), x, u5, Lr)
      +hhk5 = {(%eh : {Hp.V.Held(x, u5, Lr, cw, 0n, _) && RC5 && AI5 == True{} : Bool}; hhd5) : {HV5 && RC5 && AI5 == True{} : Bool}}
      +hv5 = K.bool.and_l(HV5, RC5, K.bool.and_l(HV5 && RC5, AI5, hhk5))
      +hrc5 = K.bool.and_r(HV5, RC5, K.bool.and_l(HV5 && RC5, AI5, hhk5))
      +hai5 = K.bool.and_r(HV5 && RC5, AI5, hhk5)
      +IS5 = Hp.V.is(Hp.V.at(x, u5, cw, 0n), Bk.Term.Ref{k})
      +hin5 = K.bool.and_l(Hp.V.in(x, u5, Lr, cw), IS5, hv5)
      +his5 = K.bool.and_r(Hp.V.in(x, u5, Lr, cw), IS5, hv5)
      +hat5 = MvC.cl.v_is_eq(Hp.V.at(x, u5, cw, 0n), Bk.Term.Ref{k}, his5)
      +IMG5 = Hp.V.img(x, Lg.St.cells(u5), cw)
      +himg5 = CD.cd.img_of_ref(x, u5, Lr, rs4, fs, [], cw, k, hH5, hin5, hat5)
      +hnz = K.bool.not_t(U32.is_zero(cw), K.bool.and_l(Bool.not(U32.is_zero(cw)), U32.is_le(cw, Hp.Cx.im(x)),
        K.bool.and_l(Bool.not(U32.is_zero(cw)) && U32.is_le(cw, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(u5), cw, Mc.F.static()), himg5)))
      +hle = K.bool.and_r(Bool.not(U32.is_zero(cw)), U32.is_le(cw, Hp.Cx.im(x)),
        K.bool.and_l(Bool.not(U32.is_zero(cw)) && U32.is_le(cw, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(u5), cw, Mc.F.static()), himg5))
      +hc5 = K.bool.and_i(IMG5 && (IS5 && RC5), AI5, K.bool.and_i(IMG5, IS5 && RC5, himg5, K.bool.and_i(IS5, RC5, his5, hrc5)), hai5)
      +hB5 = Hp.h.static_root(x, u5, Lr, rs4, fs, [], cw, 0n, Bk.Term.Ref{k}, hH5, hc5)
      +hB5a = Hp.h.rts_swap(x, u5, Lr, [rw], rx, ry, R0, fs, [], hB5)
      +hB5b = Hp.h.rts_swap(x, u5, Lr, [], rw, ry, Con{rx, R0}, fs, [], hB5a)
      +hA5 = Hp.h.rts_swap(x, u5, Lr, [], rx, ry, R0, fs, [], hH5)
      +hry5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u5, Mc.R.y()), Lg.Reg(s, Mc.R.y()), Some{cy},
        Equal.trans(Maybe<&2, U32>, Lg.Reg(u5, Mc.R.y()), Lg.Reg(u4, Mc.R.y()), Lg.Reg(s, Mc.R.y()),
          MvC.cl.reg_set_ne(u4, Mc.R.wt(), v, Mc.R.y(), ltwt, {==}), CD.cd.st_reg(s, 4n, Mc.R.y())), hry)
      dA = R.dec.spec(extra, x, u5, Lr, Con{rx, R0}, fs, [], Mc.R.y(), cy, 0n, a, hA5, hry5)
      dB = R.dec.spec(extra, x, u5, Lr, Con{rw, Con{rx, R0}}, fs, [], Mc.R.y(), cy, 0n, a, hB5b, hry5)
      MvC.cl.tot_seq_set(funcs, Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wh())), rest5, u4, b, Q, H, v, he, ltwt,
        MvC.cl.tot_bind_pr(funcs, Mc.M.dec(Mc.R.y()), rest6, u5, 0n, b,
          CD.cd.dp(x, u5, Lr, Con{rx, R0}, fs), CD.cd.dp(x, u5, Lr, Con{rw, Con{rx, R0}}, fs), Q, H, MvC.cl.le_zero(b),
          MvC.cl.tot_both(funcs, Mc.M.dec(Mc.R.y()), u5, CD.cd.dp(x, u5, Lr, Con{rx, R0}, fs), CD.cd.dp(x, u5, Lr, Con{rw, Con{rx, R0}}, fs), dA, dB),
          +u6 => pa => pb =>
            MvC.cl.ex_l(L => {CD.cd.DP(x, u5, u6, Lr, L, Con{rx, R0}, fs) == True{} : Bool}, Lg.Tot.with(funcs, rest6, u6, b, Q, H), pa, +L6a => +qa =>
            MvC.cl.ex_l(L => {CD.cd.DP(x, u5, u6, Lr, L, Con{rw, Con{rx, R0}}, fs) == True{} : Bool}, Lg.Tot.with(funcs, rest6, u6, b, Q, H), pb, +L6b => +qb =>
            +hA6 = CD.cd.dp_H(x, u5, u6, Lr, L6a, Con{rx, R0}, fs, qa)
            +hs6 = CD.cd.dp_same(x, u5, u6, Lr, L6a, Con{rx, R0}, fs, qa)
            +hB6 = CD.cd.dp_H(x, u5, u6, Lr, L6b, Con{rw, Con{rx, R0}}, fs, qb)
            +hB6s = Hp.h.rts_swap(x, u6, L6b, [], rw, rx, R0, fs, [], hB6)
            +hrx6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u6, Mc.R.x()), Lg.Reg(s, Mc.R.x()), Some{cx},
              CD.cd.rg6(s, u6, v, Mc.R.x(), ltwt, hs6, {==}), hrx)
            eA = R.dec.spec(extra, x, u6, L6a, R0, fs, [], Mc.R.x(), cx, 0n, g, hA6, hrx6)
            eB = R.dec.spec(extra, x, u6, L6b, Con{rw, R0}, fs, [], Mc.R.x(), cx, 0n, g, hB6s, hrx6)
            MvC.cl.tot_bind_pr(funcs, Mc.M.dec(Mc.R.x()), c, u6, 0n, b,
              CD.cd.dp(x, u6, L6a, R0, fs), CD.cd.dp(x, u6, L6b, Con{rw, R0}, fs), Q, H, MvC.cl.le_zero(b),
              MvC.cl.tot_both(funcs, Mc.M.dec(Mc.R.x()), u6, CD.cd.dp(x, u6, L6a, R0, fs), CD.cd.dp(x, u6, L6b, Con{rw, R0}, fs), eA, eB),
              +u7 => pa2 => pb2 =>
                MvC.cl.ex_l(L => {CD.cd.DP(x, u6, u7, L6a, L, R0, fs) == True{} : Bool}, Lg.Tot.with(funcs, c, u7, b, Q, H), pa2, +L7a => +qa7 =>
                MvC.cl.ex_l(L => {CD.cd.DP(x, u6, u7, L6b, L, Con{rw, R0}, fs) == True{} : Bool}, Lg.Tot.with(funcs, c, u7, b, Q, H), pb2, +L7b => +qb7 =>
                +hA7 = CD.cd.dp_H(x, u6, u7, L6a, L7a, R0, fs, qa7)
                +hs7 = CD.cd.dp_same(x, u6, u7, L6a, L7a, R0, fs, qa7)
                +hB7 = CD.cd.dp_H(x, u6, u7, L6b, L7b, Con{rw, R0}, fs, qb7)
                +hat7 = MvE.ev.rts_at(x, u7, cw, 0n, Bk.Term.Ref{k}, R0, MvE.ev.h_rts(x, u7, L7b, Con{rw, R0}, fs, [], hB7))
                +IR = Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), k)
                +F7 = Hp.Fd(2n, Lg.St.cells(u7), cw)
                +e7 = MvC.cl.tm_ref_f2(U32.to_nat(Lg.St.next(u7)), x, Lg.St.cells(u7), cw, k, hat7)
                +e5 = MvC.cl.tm_ref_f2(U32.to_nat(Lg.St.next(u5)), x, Lg.St.cells(u5), cw, k, hat5)
                +ev4 = Equal.cong(Cr.Cir.Cells, U32, m => Hp.Fd(2n, m, cw), Lg.St.cells(u4), Lg.St.cells(u5),
                  Equal.sym(Cr.Cir.Cells, Lg.St.cells(u5), Lg.St.cells(u4), Lg.cells.set(u4, Mc.R.wt(), v)))
                +evF = Equal.trans(U32, v, IR, F7, Equal.trans(U32, v, Hp.Fd(2n, Lg.St.cells(u5), cw), IR, ev4, e5),
                  Equal.sym(U32, F7, IR, e7))
                +hrwt7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u7, Mc.R.wt()), Lg.Reg(u5, Mc.R.wt()), Some{F7},
                  Equal.trans(Maybe<&2, U32>, Lg.Reg(u7, Mc.R.wt()), Lg.Reg(u6, Mc.R.wt()), Lg.Reg(u5, Mc.R.wt()),
                    MvC.cl.same_reg(u6, u7, [], Mc.R.wt(), hs7, {==}), MvC.cl.same_reg(u5, u6, [], Mc.R.wt(), hs6, {==})),
                  Equal.trans(Maybe<&2, U32>, Lg.Reg(u5, Mc.R.wt()), Some{v}, Some{F7}, MvC.cl.reg_set_eq(u4, Mc.R.wt(), v, ltwt),
                    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, v, F7, evF)))
                +hrcd7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u7, Mc.R.cd()), Lg.Reg(s, Mc.R.cd()), Some{Mv.Disp.cd(g, 1)},
                  CD.cd.rg(s, u6, u7, v, Mc.R.cd(), ltwt, hs6, hs7, {==}), hrcd)
                +hrck7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(u7, Mc.R.ck()), Lg.Reg(s, Mc.R.ck()), Some{Mv.Disp.ck(g, cr.ck0(q))},
                  CD.cd.rg(s, u6, u7, v, Mc.R.ck(), ltwt, hs6, hs7, {==}), hrck)
                +ert = CD.cd.rts_eq(ys, 0n, s, u7,
                  CD.cd.srg(s, u6, u7, v, Mc.R.cs(), ltwt, hs6, hs7, {==}),
                  CD.cd.srg(s, u6, u7, v, Mc.R.csrc(), ltwt, hs6, hs7, {==}),
                  CD.cd.srg(s, u6, u7, v, Mc.R.cnew(), ltwt, hs6, hs7, {==}),
                  CD.cd.srg(s, u6, u7, v, Mc.R.cj(), ltwt, hs6, hs7, {==}))
                +hHd = {(%Equal.sym(List<&2, Hp.Rt>, Mv.Disp.rts(u7, ys, 0n), R0, ert) : {Hp.H(x, u7, L7a, _, fs, []) == True{} : Bool}; hA7) :
                  {Hp.H(x, u7, L7a, Mv.Disp.rts(u7, ys, 0n), fs, []) == True{} : Bool}}
                +ht1 = Equal.trans(U32, Lg.St.reg(u7, Mc.R.t1()), Lg.St.reg(s, Mc.R.t1()), Mv.Disp.id(f3),
                  CD.cd.srg(s, u6, u7, v, Mc.R.t1(), ltwt, hs6, hs7, {==}),
                  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Lg.Reg(s, Mc.R.t1()), Some{Mv.Disp.id(f3)}, hrt1))
                +F37 = Hp.Fd(3n, Lg.St.cells(u7), cw)
                +ecm = Equal.sym(U32, F37, f3, CD.cd.fd3_end(x, s, u6, u7, v, cw,
                  CD.cd.dp_img(x, u5, u6, Lr, L6a, Con{rx, R0}, fs, qa), CD.cd.dp_img(x, u6, u7, L6a, L7a, R0, fs, qa7), h307, hnz, hle))
                +hat = CD.cd.at_build(x, u7, L7a, fs, q, g, a, F37, f3, ecm, hHd, ht1, hne, har, hqm, hlen)
                +ef7 = Equal.trans(U32, Lg.St.first(u7), Lg.St.first(s), Lg.St.first(st), CD.cd.first_end(s, u6, u7, v, hs6, hs7), ef)
                +en7 = Equal.trans(U32, Lg.St.next(u7), Lg.St.next(s), Lg.St.next(st),
                  CD.cd.next_end(s, u6, u7, v, CD.cd.dp_next(x, u5, u6, Lr, L6a, Con{rx, R0}, fs, qa), CD.cd.dp_next(x, u6, u7, L6a, L7a, R0, fs, qa7)), enx)
                +hst7 = CD.cd.stat_end(s, u6, u7, v, Me.Stat(st), MvC.cl.le_trans(R.Stat(u4), R.Stat(s), Me.Stat(st), hst4, hstat),
                  CD.cd.dp_stat(x, u5, u6, Lr, L6a, Con{rx, R0}, fs, qa), CD.cd.dp_stat(x, u6, u7, L6a, L7a, R0, fs, qa7))
                +hl7 = MvC.cl.le_trans(List.length(&2, U32, L7a), List.length(&2, U32, L6a), List.length(&2, U32, Lr),
                  CD.cd.dp_len(x, u6, u7, L6a, L7a, R0, fs, qa7), CD.cd.dp_len(x, u5, u6, Lr, L6a, Con{rx, R0}, fs, qa))
                +B1 = Mv.Disp.at(x, u7, L7a, fs, q, g, a, F37)
                +B2 = U32.is_eq(Lg.St.first(u7), Lg.St.first(st))
                +B3 = U32.is_eq(Lg.St.next(u7), Lg.St.next(st))
                +B4 = Nat.is_le(Me.Stat(u7), Me.Stat(st))
                +B5 = Nat.is_le(List.length(&2, U32, L7a), List.length(&2, U32, Lr))
                +hall = K.bool.and_i(B1 && B2 && B3 && B4, B5,
                  K.bool.and_i(B1 && B2 && B3, B4,
                    K.bool.and_i(B1 && B2, B3,
                      K.bool.and_i(B1, B2, hat, CD.cd.u32_eq_of(Lg.St.first(u7), Lg.St.first(st), ef7)),
                      CD.cd.u32_eq_of(Lg.St.next(u7), Lg.St.next(st), en7)), hst7), hl7)
                kc(u7, (L7a, (k, (cw, (eh, (hat7, (hrwt7, (hrcd7, (hrck7, hall))))))))))))))))))

# Section: the switch after FN.cg_dispatch
# ----------------------------------------

# the first of Same's facts: first is kept
def cr.same_first(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +h: {R.Same(st, st2, ws) == True{} : Bool}) -> {U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) == True{} : Bool}:
  +A = Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n)
  +B = U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st))
  +C = Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st))
  +D = U32.is_eq(Lg.St.first(st2), Lg.St.first(st))
  +E = U32.is_eq(Lg.St.image(st2), Lg.St.image(st))
  +F = U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st))
  +G = Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st))
  +h6 = K.bool.and_l(A && B && C && D && E && F, G, h)
  +h5 = K.bool.and_l(A && B && C && D && E, F, h6)
  +h4 = K.bool.and_l(A && B && C && D, E, h5)
  K.bool.and_r(A && B && C, D, h4)

# R.Hw moved to states with the same next
def cr.hw_move(+sd: Cr.Cir.State, +sd2: Cr.Cir.State, +st: Cr.Cir.State, +st2: Cr.Cir.State, +fi: U32, +cap: Nat,
  +en: {Lg.St.next(sd) == Lg.St.next(st) : U32},
  +en2: {Lg.St.next(st2) == Lg.St.next(sd2) : U32},
  +h: {R.Hw(sd, sd2, fi, cap) == True{} : Bool}) -> {R.Hw(st, st2, fi, cap) == True{} : Bool}:
  %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(sd2), en2) : {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), cap))) == True{} : Bool}
  %en : {Nat.is_le(U32.to_nat(Lg.St.next(sd2)), Nat.max(U32.to_nat(_), Nat.add(U32.to_nat(fi), cap))) == True{} : Bool}
  h

# Next.memc from a high water of cap own cells past fi
def cr.memc(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +cap: Nat, +st2: Cr.Cir.State,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef2: {Lg.St.first(st2) == Lg.St.first(st) : U32},
  +hhw: {R.Hw(st, st2, Hp.Cx.fi(x), cap) == True{} : Bool},
  +hstat: {Nat.is_le(Me.Stat(st2), Me.Stat(st)) == True{} : Bool}) ->
  {Mv.Next.memc(x, st, s, cap, st2) == True{} : Bool}:
  +fi = U32.to_nat(Hp.Cx.fi(x))
  +n0 = U32.to_nat(Lg.St.next(st))
  +n2 = U32.to_nat(Lg.St.next(st2))
  +nd = Me.Need(Hp.Cx.ds(x), st, s)
  +h1 = MvC.cl.le_sub_mono(fi, n2, Nat.max(n0, Nat.add(fi, cap)), hhw)
  +e1 = Equal.trans(Nat, Nat.sub(Nat.max(n0, Nat.add(fi, cap)), fi),
    Nat.max(Nat.sub(n0, fi), Nat.sub(Nat.add(fi, cap), fi)), Nat.max(Nat.sub(n0, fi), cap),
    MvC.cl.sub_max(fi, n0, Nat.add(fi, cap)),
    Equal.cong(Nat, Nat, z => Nat.max(Nat.sub(n0, fi), z), Nat.sub(Nat.add(fi, cap), fi), cap, MvC.cl.sub_add_cancel(fi, cap)))
  +h2 = MvC.cl.le_trans(Nat.sub(n2, fi), Nat.max(Nat.sub(n0, fi), cap), Nat.max(Nat.max(Nat.sub(n0, fi), nd), cap),
    (%e1 : {Nat.is_le(Nat.sub(n2, fi), _) == True{} : Bool}; h1),
    MvC.cl.max_mono(Nat.sub(n0, fi), cap, Nat.max(Nat.sub(n0, fi), nd), cap, MvC.cl.le_max_l(Nat.sub(n0, fi), nd), MvC.cl.le_refl(cap)))
  +h3 = {(%ef1 : {Nat.is_le(Nat.sub(n2, U32.to_nat(_)), Nat.max(Nat.max(Nat.sub(n0, U32.to_nat(_)), nd), cap)) == True{} : Bool}; h2) :
    {Nat.is_le(Nat.sub(n2, U32.to_nat(Lg.St.first(st))), Nat.max(Nat.max(Me.Mem.cells(st), nd), cap)) == True{} : Bool}}
  +h4 = {(%Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), ef2) :
    {Nat.is_le(Nat.sub(n2, U32.to_nat(_)), Nat.max(Nat.max(Me.Mem.cells(st), nd), cap)) == True{} : Bool}; h3) :
    {Nat.is_le(Me.Mem.cells(st2), Nat.max(Nat.max(Me.Mem.cells(st), nd), cap)) == True{} : Bool}}
  K.bool.and_i(Nat.is_le(Me.Stat(st2), Me.Stat(st)), Nat.is_le(Me.Mem.cells(st2), Nat.max(Nat.max(Me.Mem.cells(st), nd), cap)), hstat, h4)

# MInv from the mode, the focus and H (as cl.finish_next)
def cr.minv(+x: Hp.Cx, +st2: Cr.Cir.State, +ret: Bool, +ft: Bk.Term, +fs: List<&2, A.AF>, +L2: List<&2, U32>, +cf: U32,
  +hmod: {Lg.Reg(st2, Mc.R.mode()) == Some{Bool.pick(U32, ret, 1, 0)} : Maybe<&2, U32>},
  +hfoc: {Lg.Reg(st2, Mc.R.focus()) == Some{cf} : Maybe<&2, U32>},
  +hH: {Hp.H(x, st2, L2, [Hp.Rt{cf, 0n, ft}], fs, []) == True{} : Bool}) ->
  {R.MInv(x, st2, A.AS{ret, ft, fs}) == True{} : Bool}:
  +hmod_ok = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.mode()), Some{Bool.pick(U32, ret, 1, 0)}, hmod) :
    {I.Mb.is(_, Bool.pick(U32, ret, 1, 0)) == True{} : Bool};
    MvC.cl.u32_eq_refl(Bool.pick(U32, ret, 1, 0))) : {R.MInv.mode(st2, ret) == True{} : Bool}}
  +efoc = MvC.cl.reg_val(st2, Mc.R.focus(), cf, hfoc)
  +hH_live = {(%Equal.sym(U32, Lg.St.reg(st2, Mc.R.focus()), cf, efoc) :
    {Hp.H(x, st2, Hp.V.Live(st2), [Hp.Rt{_, 0n, ft}], fs, []) == True{} : Bool};
    Hp.h.live(x, st2, L2, [Hp.Rt{cf, 0n, ft}], fs, [], hH)) :
    {Hp.H(x, st2, Hp.V.Live(st2), [Hp.Rt{Lg.St.reg(st2, Mc.R.focus()), 0n, ft}], fs, []) == True{} : Bool}}
  K.bool.and_i(R.MInv.mode(st2, ret), Hp.H(x, st2, Hp.V.Live(st2), [Hp.Rt{Lg.St.reg(st2, Mc.R.focus()), 0n, ft}], fs, []), hmod_ok, hH_live)

# the roots of H hold (as rdp.h_rts)
def cr.h_rts(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Rts(rs, x, st) == True{} : Bool}:
  +p6 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h)
  +p5 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), p6)
  +p4 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), p5)
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), p4)

# the term of a root of H is canonical (as rdp.canon_root)
def cr.canon_root(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +v: Bk.Term, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, [Hp.Rt{c, 0n, v}], fs, chs) == True{} : Bool}) -> {C.Canon.term(v, 0n) == v : Bk.Term}:
  +hr = cr.h_rts(x, st, L, [Hp.Rt{c, 0n, v}], fs, chs, h)
  +a = (Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +h3 = K.bool.and_l(a && Hp.V.held.at(x, st, c, 0n, v), True{}, hr)
  +hh = K.bool.and_r(a, Hp.V.held.at(x, st, c, 0n, v), h3)
  RCS.s.canon_term_id(v, 0n, RCS.s.canon_of_held_at(x, st, c, 0n, v, hh))

# the state AS{False, u, fs} is ok0, from s0's (as rdp.multi_f)
def cr.ok0_f(+x: Hp.Cx, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +u: Bk.Term,
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hcu: {C.Canon.term(u, 0n) == u : Bk.Term}) ->
  {A.AS.ok0(Hp.Cx.ds(x), A.AS{False{}, u, fs}) == True{} : Bool}:
  +ds = Hp.Cx.ds(x)
  +hcan0 = K.bool.and_r(A.AFs.ok(ds, A.AS.fs(s0)) && (Bool.not(A.AS.ret(s0)) || El.Eval.vals(ds, A.AS.focus(s0), False{})),
    C.Canon.is(A.AS.term(s0)), ok)
  +hcf = C.term.is_eq_ok(C.Canon.term(A.AF.plugs(fs, Bk.Term.App{q, g, a}), 0n), A.AF.plugs(fs, Bk.Term.App{q, g, a}),
    Equal.trans(Bool, C.Canon.is(A.AF.plugs(fs, Bk.Term.App{q, g, a})), C.Canon.is(A.AS.term(s0)), True{},
      AP.am.cong.canon_is(A.AF.plugs(fs, Bk.Term.App{q, g, a}), A.AS.term(s0), Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, Bk.Term.App{q, g, a}), eterm)),
      hcan0))
  +he = AP.am.p2.snd({C.Canon.term(Bk.Term.App{q, g, a}, 0n) == Bk.Term.App{q, g, a} : Bk.Term},
    {C.Canon.term(A.AF.plugs(fs, u), 0n) == A.AF.plugs(fs, C.Canon.term(u, 0n)) : Bk.Term},
    AP.am.plugs.canon(fs, Bk.Term.App{q, g, a}, u, hcf))
  +hcr2 : {C.Canon.term(A.AF.plugs(fs, u), 0n) == A.AF.plugs(fs, u) : Bk.Term} =
    Equal.trans(Bk.Term, C.Canon.term(A.AF.plugs(fs, u), 0n), A.AF.plugs(fs, C.Canon.term(u, 0n)), A.AF.plugs(fs, u),
      he, Equal.cong(Bk.Term, Bk.Term, z => A.AF.plugs(fs, z), C.Canon.term(u, 0n), u, hcu))
  +hcan2 : {C.Canon.is(A.AF.plugs(fs, u)) == True{} : Bool} =
    (%Equal.sym(Bk.Term, C.Canon.term(A.AF.plugs(fs, u), 0n), A.AF.plugs(fs, u), hcr2) :
      {C.Term.is_eq(_, A.AF.plugs(fs, u)) == True{} : Bool}; C.term.is_eq_refl(A.AF.plugs(fs, u)))
  AP.am.and.i(A.AFs.ok(ds, fs) && True{}, C.Canon.is(A.AF.plugs(fs, u)),
    AP.am.and.i(A.AFs.ok(ds, fs), True{}, hfs, {==}), hcan2)

# the state after the set of focus and mode
def cr.fm_st(+sd2: Cr.Cir.State, +ret: Bool) -> Cr.Cir.State:
  Lg.St.set(Lg.St.set(sd2, Mc.R.focus(), Lg.St.reg(sd2, Mc.R.n())), Mc.R.mode(), Bool.pick(U32, ret, 1, 0))

def cr.fm_stmt(+ret: Bool) -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(Bool.pick(U32, ret, 1, 0)))])

# the arms 1 and 2 of the switch: focus := n, mode := ret; MInv, Next.memc
# at cap and wok kept (CPS: then NextMC)
def cr.fm(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +fs: List<&2, A.AF>, +cap: Nat, +b: Nat,
  +ret: Bool, +t: Bk.Term,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +sd: Cr.Cir.State, +sd2: Cr.Cir.State,
  +efd: {Lg.St.first(sd) == Lg.St.first(st) : U32},
  +end: {Lg.St.next(sd) == Lg.St.next(st) : U32},
  +hsd: {Nat.is_le(Me.Stat(sd), Me.Stat(st)) == True{} : Bool},
  +w: U32,
  +hw: {Lg.Reg(sd2, Mc.R.wok()) == Some{w} : Maybe<&2, U32>},
  +hwz: {U32.is_zero(w) == False{} : Bool},
  +L2: List<&2, U32>,
  +hH: {Hp.H(x, sd2, L2, [Hp.Rt{Lg.St.reg(sd2, Mc.R.n()), 0n, t}], fs, []) == True{} : Bool},
  +hkp: {R.Same(sd, sd2, [Mc.R.wok(), Mc.R.n()]) && I.ImgOK.agree(x, Lg.St.cells(sd), Lg.St.cells(sd2)) && Nat.is_le(R.Stat(sd2), R.Stat(sd)) == True{} : Bool},
  +hhw: {R.Hw(sd, sd2, Hp.Cx.fi(x), cap) == True{} : Bool},
  kk: @+hm: {R.MInv(x, cr.fm_st(sd2, ret), A.AS{ret, t, fs}) == True{} : Bool} ->
    @+hc: {Mv.Next.memc(x, st, s0, cap, cr.fm_st(sd2, ret)) == True{} : Bool} -> Mv.NextMC(x, st, s0, cap)(cr.fm_st(sd2, ret))) ->
  Lg.Tot.with(R.Funcs(extra), cr.fm_stmt(ret), sd2, b, cr.DoneC(x, st, s0, cap), Mv.HaltM(x, s0)):
  +funcs = R.Funcs(extra)
  +vn = Lg.St.reg(sd2, Mc.R.n())
  +m = Bool.pick(U32, ret, 1, 0)
  +s1 = Lg.St.set(sd2, Mc.R.focus(), vn)
  +s2 = Lg.St.set(s1, Mc.R.mode(), m)
  +hfx0 = MvC.cl.h_fix(x, sd2, L2, [Hp.Rt{vn, 0n, t}], fs, [], hH)
  +lt_n = MvC.cl.reg_lt(x, sd2, Mc.R.n(), hfx0, {==})
  +lt_f = MvC.cl.reg_lt(x, sd2, Mc.R.focus(), hfx0, {==})
  +hH1 = Hp.h.set(x, sd2, L2, [Hp.Rt{vn, 0n, t}], fs, [], Mc.R.focus(), vn, hH, {==})
  +hfx1 = MvC.cl.h_fix(x, s1, L2, [Hp.Rt{vn, 0n, t}], fs, [], hH1)
  +lt_m = MvC.cl.reg_lt(x, s1, Mc.R.mode(), hfx1, {==})
  +hH2 = Hp.h.set(x, s1, L2, [Hp.Rt{vn, 0n, t}], fs, [], Mc.R.mode(), m, hH1, {==})
  +hw1 = PP.pp.reg_keep(sd2, Mc.R.focus(), vn, Mc.R.wok(), w, lt_f, {==}, hw)
  +hw2 = PP.pp.reg_keep(s1, Mc.R.mode(), m, Mc.R.wok(), w, lt_m, {==}, hw1)
  +hfoc1 = MvC.cl.reg_set_eq(sd2, Mc.R.focus(), vn, lt_f)
  +hfoc2 = PP.pp.reg_keep(s1, Mc.R.mode(), m, Mc.R.focus(), vn, lt_m, {==}, hfoc1)
  +hmod2 = MvC.cl.reg_set_eq(s1, Mc.R.mode(), m, lt_m)
  +hmi = cr.minv(x, s2, ret, t, fs, L2, vn, hmod2, hfoc2, hH2)
  +B1 = R.Same(sd, sd2, [Mc.R.wok(), Mc.R.n()])
  +B2 = I.ImgOK.agree(x, Lg.St.cells(sd), Lg.St.cells(sd2))
  +B3 = Nat.is_le(R.Stat(sd2), R.Stat(sd))
  +hsame = K.bool.and_l(B1, B2, K.bool.and_l(B1 && B2, B3, hkp))
  +hst3 = K.bool.and_r(B1 && B2, B3, hkp)
  +hfirst = cr.same_first(sd, sd2, [Mc.R.wok(), Mc.R.n()], hsame)
  +efd2 = Equal.trans(U32, Lg.St.first(sd2), Lg.St.first(sd), Lg.St.first(st), MvC.cl.u32_eq_ok(Lg.St.first(sd2), Lg.St.first(sd), hfirst), efd)
  +ef2 = PP.pp.first_set(st, s1, Mc.R.mode(), m, PP.pp.first_set(st, sd2, Mc.R.focus(), vn, efd2))
  +en2 = PP.pp.next_set(sd2, s1, Mc.R.mode(), m, PP.pp.next_set(sd2, sd2, Mc.R.focus(), vn, {==}))
  +hstat = PP.pp.stat_set(st, s1, Mc.R.mode(), m, PP.pp.stat_set(st, sd2, Mc.R.focus(), vn,
    MvC.cl.le_trans(Me.Stat(sd2), Me.Stat(sd), Me.Stat(st), hst3, hsd)))
  +hhw2 = cr.hw_move(sd, sd2, st, s2, Hp.Cx.fi(x), cap, end, en2, hhw)
  +hmc = cr.memc(x, st, s0, cap, s2, ef1, ef2, hhw2, hstat)
  MvC.cl.tot_seq_set(funcs, Mc.R.focus(), Mc.M.g(Mc.R.n()), Mc.M.do([Mc.M.set(Mc.R.mode(), Mc.M.c(m))]), sd2, b,
    cr.DoneC(x, st, s0, cap), Mv.HaltM(x, s0), vn, MvC.cl.reg_get_some(sd2, Mc.R.n(), lt_n), lt_f,
    MvC.cl.tot_seq_set(funcs, Mc.R.mode(), Mc.M.c(m), Cr.Cir.Stmt.nop{}, s1, b,
      cr.DoneC(x, st, s0, cap), Mv.HaltM(x, s0), m, {==}, lt_m,
      MvC.cl.tot_nop(funcs, s2, b, cr.DoneC(x, st, s0, cap), Mv.HaltM(x, s0), (w, (hw2, (hwz, kk(hmi, hmc)))))))

# the arm 2's NextMC: a step, or both stuck
def cr.e_next(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +cap: Nat, +fs: List<&2, A.AF>, +u: Bk.Term, +s2: Cr.Cir.State,
  +hm: {R.MInv(x, s2, A.AS{False{}, u, fs}) == True{} : Bool},
  +hc: {Mv.Next.memc(x, st, s0, cap, s2) == True{} : Bool},
  +hok0: {A.AS.ok0(Hp.Cx.ds(x), A.AS{False{}, u, fs}) == True{} : Bool},
  por: Or(A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{False{}, u, fs}}),
    Mv.Stuck(Hp.Cx.ds(x), A.AS.term(s0)) & Mv.Stuck(Hp.Cx.ds(x), A.AS.term(A.AS{False{}, u, fs})))) ->
  Mv.NextMC(x, st, s0, cap)(s2):
  match por:
    case Inl{om}:
      Inl{(A.AS{False{}, u, fs}, (om, K.bool.and_i(R.MInv(x, s2, A.AS{False{}, u, fs}), Mv.Next.memc(x, st, s0, cap, s2), hm, hc)))}
    case Inr{pr}:
      (sa, sb) = pr
      Inr{(A.AS{False{}, u, fs}, (K.bool.and_i(R.MInv(x, s2, A.AS{False{}, u, fs}) && A.AS.ok0(Hp.Cx.ds(x), A.AS{False{}, u, fs}), Mv.Next.memc(x, st, s0, cap, s2),
        K.bool.and_i(R.MInv(x, s2, A.AS{False{}, u, fs}), A.AS.ok0(Hp.Cx.ds(x), A.AS{False{}, u, fs}), hm, hok0), hc), (sb, sa)))}

# arm 1 (a value v): DoneC
def cr.sw_v(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +fs: List<&2, A.AF>, +cap: Nat, +b: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +sd: Cr.Cir.State, +sd2: Cr.Cir.State,
  +efd: {Lg.St.first(sd) == Lg.St.first(st) : U32},
  +end: {Lg.St.next(sd) == Lg.St.next(st) : U32},
  +hsd: {Nat.is_le(Me.Stat(sd), Me.Stat(st)) == True{} : Bool},
  +w: U32,
  +hw: {Lg.Reg(sd2, Mc.R.wok()) == Some{w} : Maybe<&2, U32>},
  +hwz: {U32.is_zero(w) == False{} : Bool},
  +L2: List<&2, U32>, +v: Bk.Term,
  +hH: {Hp.H(x, sd2, L2, [Hp.Rt{Lg.St.reg(sd2, Mc.R.n()), 0n, v}], fs, []) == True{} : Bool},
  +hkp: {R.Same(sd, sd2, [Mc.R.wok(), Mc.R.n()]) && I.ImgOK.agree(x, Lg.St.cells(sd), Lg.St.cells(sd2)) && Nat.is_le(R.Stat(sd2), R.Stat(sd)) == True{} : Bool},
  +hhw: {R.Hw(sd, sd2, Hp.Cx.fi(x), cap) == True{} : Bool},
  om: A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, v, fs}})) ->
  Lg.Tot.with(R.Funcs(extra), cr.fm_stmt(True{}), sd2, b, cr.DoneC(x, st, s0, cap), Mv.HaltM(x, s0)):
  cr.fm(extra, x, st, s0, fs, cap, b, True{}, v, ef1, sd, sd2, efd, end, hsd, w, hw, hwz, L2, hH, hkp, hhw,
    +hm => +hc => Inl{(A.AS{True{}, v, fs}, (om, K.bool.and_i(R.MInv(x, cr.fm_st(sd2, True{}), A.AS{True{}, v, fs}), Mv.Next.memc(x, st, s0, cap, cr.fm_st(sd2, True{})), hm, hc)))})

# arm 2 (a term u to evaluate, or both stuck): DoneC
def cr.sw_e(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +cap: Nat, +b: Nat,
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +sd: Cr.Cir.State, +sd2: Cr.Cir.State,
  +efd: {Lg.St.first(sd) == Lg.St.first(st) : U32},
  +end: {Lg.St.next(sd) == Lg.St.next(st) : U32},
  +hsd: {Nat.is_le(Me.Stat(sd), Me.Stat(st)) == True{} : Bool},
  +w: U32,
  +hw: {Lg.Reg(sd2, Mc.R.wok()) == Some{w} : Maybe<&2, U32>},
  +hwz: {U32.is_zero(w) == False{} : Bool},
  +L2: List<&2, U32>, +u: Bk.Term,
  +hH: {Hp.H(x, sd2, L2, [Hp.Rt{Lg.St.reg(sd2, Mc.R.n()), 0n, u}], fs, []) == True{} : Bool},
  +hkp: {R.Same(sd, sd2, [Mc.R.wok(), Mc.R.n()]) && I.ImgOK.agree(x, Lg.St.cells(sd), Lg.St.cells(sd2)) && Nat.is_le(R.Stat(sd2), R.Stat(sd)) == True{} : Bool},
  +hhw: {R.Hw(sd, sd2, Hp.Cx.fi(x), cap) == True{} : Bool},
  por: Or(A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{False{}, u, fs}}),
    Mv.Stuck(Hp.Cx.ds(x), A.AS.term(s0)) & Mv.Stuck(Hp.Cx.ds(x), A.AS.term(A.AS{False{}, u, fs})))) ->
  Lg.Tot.with(R.Funcs(extra), cr.fm_stmt(False{}), sd2, b, cr.DoneC(x, st, s0, cap), Mv.HaltM(x, s0)):
  +hcu = cr.canon_root(x, sd2, L2, Lg.St.reg(sd2, Mc.R.n()), u, fs, [], hH)
  +hok0 = cr.ok0_f(x, s0, q, g, a, fs, u, ok, eterm, hfs, hcu)
  cr.fm(extra, x, st, s0, fs, cap, b, False{}, u, ef1, sd, sd2, efd, end, hsd, w, hw, hwz, L2, hH, hkp, hhw,
    +hm => +hc => cr.e_next(x, st, s0, cap, fs, u, cr.fm_st(sd2, False{}), hm, hc, hok0, por))

# arm 3 (stuck): halt 2
def cr.sw_h(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s0: A.AS, +sd2: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  om: A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.halt{2, []})) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.halt(2), sd2, b, Q, Mv.HaltM(x, s0)):
  MvC.cl.tot_halt(R.Funcs(extra), 2, sd2, b, Q, Mv.HaltM(x, s0), ([], (om, {==})))

# a register whose value is the nonzero c holds c
def cr.reg_code.go(+m: Maybe<&2, U32>, +c: U32,
  +e: {U32.to_nat(Maybe.default(&2, U32, m, 0)) == U32.to_nat(c) : Nat},
  +hc: {U32.is_zero(c) == False{} : Bool}) -> {m == Some{c} : Maybe<&2, U32>}:
  match m:
    case Some{+w}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, w, c, MvC.cl.u32_of_to_nat_eq(w, c, e))
    case None{}:
      +e0 = MvC.cl.u32_of_to_nat_eq(0, c, e)
      +hz = {(%Equal.sym(U32, 0, c, e0) : {U32.is_zero(_) == False{} : Bool}; hc) : {U32.is_zero(0) == False{} : Bool}}
      K.bool.tf2({None{} == Some{c} : Maybe<&2, U32>}, U32.is_zero(0), {==}, hz)

def cr.reg_code(+s: Cr.Cir.State, +r: Nat, +c: U32,
  +e: {U32.to_nat(Lg.St.reg(s, r)) == U32.to_nat(c) : Nat},
  +hc: {U32.is_zero(c) == False{} : Bool}) -> {Lg.Reg(s, r) == Some{c} : Maybe<&2, U32>}:
  cr.reg_code.go(Lg.Reg(s, r), c, e, hc)

# Disp.keep split: Same/ImgOK/Stat, |L2| <= cap, Hw (CPS)
def cr.keep_split(+x: Hp.Cx, +sd: Cr.Cir.State, +sd2: Cr.Cir.State, +L2: List<&2, U32>, +cap: Nat,
  +h: {Mv.Disp.keep(x, sd, sd2, L2, cap) == True{} : Bool}, -G: Type,
  kk: @+hkp: {R.Same(sd, sd2, [Mc.R.wok(), Mc.R.n()]) && I.ImgOK.agree(x, Lg.St.cells(sd), Lg.St.cells(sd2)) && Nat.is_le(R.Stat(sd2), R.Stat(sd)) == True{} : Bool} ->
    @+hl2: {Nat.is_le(List.length(&2, U32, L2), cap) == True{} : Bool} ->
    @+hhw: {R.Hw(sd, sd2, Hp.Cx.fi(x), cap) == True{} : Bool} -> G) -> G:
  +K1 = R.Same(sd, sd2, [Mc.R.wok(), Mc.R.n()])
  +K2 = I.ImgOK.agree(x, Lg.St.cells(sd), Lg.St.cells(sd2))
  +K3 = Nat.is_le(List.length(&2, U32, L2), cap)
  +K4 = R.Hw(sd, sd2, Hp.Cx.fi(x), cap)
  +K5 = Nat.is_le(R.Stat(sd2), R.Stat(sd))
  +hk4 = K.bool.and_l(K1 && K2 && K3 && K4, K5, h)
  +hst = K.bool.and_r(K1 && K2 && K3 && K4, K5, h)
  +hhw = K.bool.and_r(K1 && K2 && K3, K4, hk4)
  +hk3 = K.bool.and_l(K1 && K2 && K3, K4, hk4)
  +hl2 = K.bool.and_r(K1 && K2, K3, hk3)
  +hk2 = K.bool.and_l(K1 && K2, K3, hk3)
  kk(K.bool.and_i(K1 && K2, K5, hk2, hst), hl2, hhw)

# the live cells of the BAILOUT's call, with at most N live cells at its
# start (as cl.call_spec's high water)
def cr.BailK(+x: Hp.Cx, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +N: Nat) -> Nat:
  Nat.add(N, Nat.add(1n, Nat.add(Pg.Term.size(Bk.Term.App{q, g, a}), Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x))))))

# the bound on the own cells after the BAILOUT arm: the dispatch's cap or BailK
def cr.BailCap(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +cap: Nat, +N: Nat) -> Nat:
  Nat.max(cap, cr.BailK(x, q, g, a, N))

# the budget that the BAILOUT arm asks for, with at most N live cells
def cr.BailX(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +cap: Nat, +N: Nat) -> Nat:
  Nat.max(I.Cells.bytes(Hp.Cx.fi(x), cap), Nat.max(I.Cells.bytes(Hp.Cx.fi(x), cr.BailK(x, q, g, a, N)), Mv.Budget.c(x, st, s0, cap)))

# the live cells' bound of a round from st of s0 (memory's live.le): the
# BAILOUT's live cells are within it (BL.bl.live)
def cr.NB(+st: Cr.Cir.State, +s0: A.AS) -> Nat:
  Nat.add(Me.Stat(st), Me.Half(Nat.mul(3n, Pg.Term.size(A.AS.term(s0)))))

# cl.live_plus_need for any N0 within live.le's bound
def cr.n_plus_need(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +N0: Nat, +c: Nat, +extra_sz: Nat, +extra_bg: Nat,
  hN: N.Le(N0, Nat.add(Me.Stat(st), Me.Half(Nat.mul(3n, Pg.Term.size(A.AS.term(s)))))),
  hc: N.Le(c, 16n),
  hsz: N.Le(extra_sz, Nat.mul(2n, Pg.Term.size(A.AS.term(s)))),
  hbg: N.Le(extra_bg, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x))))) ->
  N.Le(Nat.add(N0, Nat.add(c, Nat.add(extra_sz, extra_bg))), Me.Need(Hp.Cx.ds(x), st, s)):
  +sz = Pg.Term.size(A.AS.term(s))
  +hsz_half = Me.Half(sz)
  +bg = Me.Defs.big(Hp.Cx.ds(x))
  +S = Me.Stat(st)
  +hlive = N.le_rw_r(N0, Nat.add(S, Me.Half(Nat.mul(3n, sz))), Nat.add(S, Nat.add(sz, hsz_half)),
    Equal.cong(Nat, Nat, z => Nat.add(S, z), Me.Half(Nat.mul(3n, sz)), Nat.add(sz, hsz_half), MvC.cl.half_3n(sz)),
    hN)
  +h1 = N.add_mono(N0, Nat.add(S, Nat.add(sz, hsz_half)),
    Nat.add(c, Nat.add(extra_sz, extra_bg)), Nat.add(c, Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg))),
    hlive, N.add_mono(c, c, Nat.add(extra_sz, extra_bg), Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg)),
      N.le_refl(c), N.add_mono(extra_sz, Nat.mul(2n, sz), extra_bg, Nat.mul(4n, bg), hsz, hbg)))
  # (S + (sz + H)) + (c + (2*sz + 4*bg)) == S + (c + ((3*sz + H) + 4*bg))
  +e_mid = Equal.trans(Nat,
    Nat.add(Nat.add(sz, hsz_half), Nat.add(c, Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg)))),
    Nat.add(Nat.add(Nat.add(sz, hsz_half), c), Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg))),
    Nat.add(c, Nat.add(Nat.add(Nat.mul(3n, sz), hsz_half), Nat.mul(4n, bg))),
    Equal.sym(Nat, Nat.add(Nat.add(Nat.add(sz, hsz_half), c), Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg))),
      Nat.add(Nat.add(sz, hsz_half), Nat.add(c, Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg)))),
      MvC.cl.add_assoc(Nat.add(sz, hsz_half), c, Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg)))),
    Equal.trans(Nat,
      Nat.add(Nat.add(Nat.add(sz, hsz_half), c), Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg))),
      Nat.add(Nat.add(c, Nat.add(sz, hsz_half)), Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg))),
      Nat.add(c, Nat.add(Nat.add(Nat.mul(3n, sz), hsz_half), Nat.mul(4n, bg))),
      Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg))),
        Nat.add(Nat.add(sz, hsz_half), c), Nat.add(c, Nat.add(sz, hsz_half)), MvC.cl.add_comm(Nat.add(sz, hsz_half), c)),
      Equal.trans(Nat,
        Nat.add(Nat.add(c, Nat.add(sz, hsz_half)), Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg))),
        Nat.add(c, Nat.add(Nat.add(sz, hsz_half), Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg)))),
        Nat.add(c, Nat.add(Nat.add(Nat.mul(3n, sz), hsz_half), Nat.mul(4n, bg))),
        MvC.cl.add_assoc(c, Nat.add(sz, hsz_half), Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg))),
        Equal.cong(Nat, Nat, z => Nat.add(c, z),
          Nat.add(Nat.add(sz, hsz_half), Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg))),
          Nat.add(Nat.add(Nat.mul(3n, sz), hsz_half), Nat.mul(4n, bg)),
          Equal.trans(Nat,
            Nat.add(Nat.add(sz, hsz_half), Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg))),
            Nat.add(Nat.add(Nat.add(sz, hsz_half), Nat.mul(2n, sz)), Nat.mul(4n, bg)),
            Nat.add(Nat.add(Nat.mul(3n, sz), hsz_half), Nat.mul(4n, bg)),
            Equal.sym(Nat, Nat.add(Nat.add(Nat.add(sz, hsz_half), Nat.mul(2n, sz)), Nat.mul(4n, bg)),
              Nat.add(Nat.add(sz, hsz_half), Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg))),
              MvC.cl.add_assoc(Nat.add(sz, hsz_half), Nat.mul(2n, sz), Nat.mul(4n, bg))),
            Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(4n, bg)),
              Nat.add(Nat.add(sz, hsz_half), Nat.mul(2n, sz)),
              Nat.add(Nat.mul(3n, sz), hsz_half),
              Equal.trans(Nat, Nat.add(Nat.add(sz, hsz_half), Nat.mul(2n, sz)),
                Nat.add(sz, Nat.add(hsz_half, Nat.mul(2n, sz))),
                Nat.add(Nat.mul(3n, sz), hsz_half),
                MvC.cl.add_assoc(sz, hsz_half, Nat.mul(2n, sz)),
                Equal.trans(Nat, Nat.add(sz, Nat.add(hsz_half, Nat.mul(2n, sz))),
                  Nat.add(sz, Nat.add(Nat.mul(2n, sz), hsz_half)),
                  Nat.add(Nat.mul(3n, sz), hsz_half),
                  Equal.cong(Nat, Nat, z => Nat.add(sz, z),
                    Nat.add(hsz_half, Nat.mul(2n, sz)), Nat.add(Nat.mul(2n, sz), hsz_half), MvC.cl.add_comm(hsz_half, Nat.mul(2n, sz))),
                  Equal.sym(Nat, Nat.add(Nat.add(sz, Nat.mul(2n, sz)), hsz_half),
                    Nat.add(sz, Nat.add(Nat.mul(2n, sz), hsz_half)),
                    MvC.cl.add_assoc(sz, Nat.mul(2n, sz), hsz_half))))))))))
  +e1 = Equal.trans(Nat,
    Nat.add(Nat.add(S, Nat.add(sz, hsz_half)), Nat.add(c, Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg)))),
    Nat.add(S, Nat.add(Nat.add(sz, hsz_half), Nat.add(c, Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg))))),
    Nat.add(S, Nat.add(c, Nat.add(Nat.add(Nat.mul(3n, sz), hsz_half), Nat.mul(4n, bg)))),
    MvC.cl.add_assoc(S, Nat.add(sz, hsz_half), Nat.add(c, Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg)))),
    Equal.cong(Nat, Nat, z => Nat.add(S, z),
      Nat.add(Nat.add(sz, hsz_half), Nat.add(c, Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg)))),
      Nat.add(c, Nat.add(Nat.add(Nat.mul(3n, sz), hsz_half), Nat.mul(4n, bg))), e_mid))
  N.le_trans(Nat.add(N0, Nat.add(c, Nat.add(extra_sz, extra_bg))),
    Nat.add(S, Nat.add(c, Nat.add(Nat.add(Nat.mul(3n, sz), hsz_half), Nat.mul(4n, bg)))), Me.Need(Hp.Cx.ds(x), st, s),
    N.le_rw_r(Nat.add(N0, Nat.add(c, Nat.add(extra_sz, extra_bg))),
      Nat.add(Nat.add(S, Nat.add(sz, hsz_half)), Nat.add(c, Nat.add(Nat.mul(2n, sz), Nat.mul(4n, bg)))),
      Nat.add(S, Nat.add(c, Nat.add(Nat.add(Nat.mul(3n, sz), hsz_half), Nat.mul(4n, bg)))), e1, h1),
    MvC.cl.need_ge_formula(x, st, s, c, 3n, 4n, hc, Unit{}, Unit{}))

# BailK with NB is within Need
def cr.bailk_need(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}) ->
  N.Le(cr.BailK(x, q, g, a, cr.NB(st, s0)), Me.Need(Hp.Cx.ds(x), st, s0)):
  +sz_app = Pg.Term.size(Bk.Term.App{q, g, a})
  +hsz_1 = N.le_rw_r(sz_app, Pg.Term.size(A.AF.plugs(fs, Bk.Term.App{q, g, a})), Pg.Term.size(A.AS.term(s0)),
    Equal.cong(Bk.Term, Nat, z => Pg.Term.size(z), A.AF.plugs(fs, Bk.Term.App{q, g, a}), A.AS.term(s0), Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, Bk.Term.App{q, g, a}), eterm)),
    MvC.cl.plugs_size_ge(fs, Bk.Term.App{q, g, a}))
  +hsz_le = N.le_trans(sz_app, Pg.Term.size(A.AS.term(s0)), Nat.mul(2n, Pg.Term.size(A.AS.term(s0))), hsz_1,
    N.le_add_r(Pg.Term.size(A.AS.term(s0)), Nat.add(Pg.Term.size(A.AS.term(s0)), 0n)))
  cr.n_plus_need(x, st, s0, cr.NB(st, s0), 1n, sz_app, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x))), N.le_refl(cr.NB(st, s0)), N.toLe(1n, 16n, {==}), hsz_le,
    N.le_refl(Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x)))))

# BAILOUT rebuild: the header of an argument cell from its quantity bit in t2
def cr.bhdr_eq(p: Bk.Quan, +t: Bk.Term) ->
  {U32.or(U32.or(Mc.K.arg(), U32.shln(Mc.Img.quan(Mv.Disp.q(p)), 6n)), U32.and(Mc.F.known(), U32.sub(0, Mc.Img.quan(Mv.Disp.q(p))))) ==
    R.Arg.header(A.Ag{Mv.Disp.q(p), El.Quan.live(p), t}) : U32}:
  match p:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

def cr.bhdr_ns(p: Bk.Quan, +t: Bk.Term) ->
  {U32.is_ne(U32.and(R.Arg.header(A.Ag{Mv.Disp.q(p), El.Quan.live(p), t}), Mc.F.static()), 0) == False{} : Bool}:
  match p:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

def cr.qbit(p: Bk.Quan) -> {Bool.to_u32(U32.is_ne(Mc.Img.quan(p), 0)) == Mc.Img.quan(Mv.Disp.q(p)) : U32}:
  match p:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

def cr.bhdr_e() -> Cr.Cir.Expr:
  Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.t2()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.g(Mc.R.t2()))))

def cr.bhdr(+p: Bk.Quan, +t: Bk.Term, +x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>,
  +hr: {Lg.Reg(s, Mc.R.t2()) == Some{Mc.Img.quan(Mv.Disp.q(p))} : Maybe<&2, U32>}) ->
  {R.Ev(cr.bhdr_e(), x, s, L, []) == Some{R.Arg.header(A.Ag{Mv.Disp.q(p), El.Quan.live(p), t})} : Maybe<&2, U32>}:
  +qv = Mc.Img.quan(Mv.Disp.q(p))
  +qe = Mc.M.g(Mc.R.t2())
  +hq = MvC.cl.ev_get(Mc.R.t2(), x, s, L, [], qv, {==}, hr)
  +hsh = MvC.cl.ev_op(Cr.Cir.Op.shl{}, qe, Mc.M.c(6), x, s, L, [], qv, 6, hq, {==})
  +hor1 = MvC.cl.ev_op(Cr.Cir.Op.or{}, Mc.M.c(Mc.K.arg()), Mc.M.shl(qe, Mc.M.c(6)), x, s, L, [], Mc.K.arg(), U32.shln(qv, 6n), {==}, hsh)
  +hsub = MvC.cl.ev_op(Cr.Cir.Op.sub{}, Mc.M.c(0), qe, x, s, L, [], 0, qv, {==}, hq)
  +hand = MvC.cl.ev_op(Cr.Cir.Op.and{}, Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), qe), x, s, L, [], Mc.F.known(), U32.sub(0, qv), {==}, hsub)
  +hfull = MvC.cl.ev_op(Cr.Cir.Op.or{}, Mc.M.or(Mc.M.c(Mc.K.arg()), Mc.M.shl(qe, Mc.M.c(6))),
    Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), qe)), x, s, L, [],
    U32.or(Mc.K.arg(), U32.shln(qv, 6n)), U32.and(Mc.F.known(), U32.sub(0, qv)), hor1, hand)
  Equal.trans(Maybe<&2, U32>, R.Ev(cr.bhdr_e(), x, s, L, []),
    Some{U32.or(U32.or(Mc.K.arg(), U32.shln(qv, 6n)), U32.and(Mc.F.known(), U32.sub(0, qv)))},
    Some{R.Arg.header(A.Ag{Mv.Disp.q(p), El.Quan.live(p), t})}, hfull,
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
      U32.or(U32.or(Mc.K.arg(), U32.shln(qv, 6n)), U32.and(Mc.F.known(), U32.sub(0, qv))),
      R.Arg.header(A.Ag{Mv.Disp.q(p), El.Quan.live(p), t}), cr.bhdr_eq(p, t)))

def cr.bW() -> List<&2, Nat>:
  [Mc.R.t2(), Mc.R.wa(), Mc.R.wargs()]

# one push of the BAILOUT's rebuild: t2 gets the bit e_bit, a new argument
# cell of the root c_arg (the head root) goes in front of the chain of wargs
def cr.bpush(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +ln: U32, +ys: List<&2, A.Ag>,
  +r_arg: Nat, +c_arg: U32, +p: Bk.Quan, +t: Bk.Term, +e_bit: Cr.Cir.Expr, +b: Nat,
  +rest: Cr.Cir.Stmt, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hne_t2: {Nat.is_eq(Mc.R.t2(), r_arg) == False{} : Bool},
  +hbud: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), b) == True{} : Bool},
  +hH: {Hp.H(x, s, L, Con{Hp.Rt{c_arg, 0n, t}, rs}, fs, [Hp.Ch{ln, ys}]) == True{} : Bool},
  +hr_arg: {Lg.Reg(s, r_arg) == Some{c_arg} : Maybe<&2, U32>},
  +hrwa: {Lg.Reg(s, Mc.R.wargs()) == Some{ln} : Maybe<&2, U32>},
  +hbit: {Cr.Cir.eval(e_bit, s) == Some{Mc.Img.quan(Mv.Disp.q(p))} : Maybe<&2, U32>},
  cont: @+s4: Cr.Cir.State -> @+wa: U32 ->
    @+hH4: {Hp.H(x, s4, Con{wa, L}, rs, fs, [Hp.Ch{wa, Con{A.Ag{Mv.Disp.q(p), El.Quan.live(p), t}, ys}}]) == True{} : Bool} ->
    @+hsame4: {R.Same(s, s4, cr.bW()) == True{} : Bool} ->
    @+hrwa4: {Lg.Reg(s4, Mc.R.wargs()) == Some{wa} : Maybe<&2, U32>} ->
    @+hhw4: {R.Hw(s, s4, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    @+hstat4: {Nat.is_le(Me.Stat(s4), Me.Stat(s)) == True{} : Bool} ->
    Lg.Tot.with(R.Funcs(extra), rest, s4, b, Q, H)) ->
  Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.t2(), e_bit),
      Cr.Cir.Stmt.seq{Cr.Cir.Stmt.make{Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(r_arg), Mc.M.c(0)},
        Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), rest}}},
    s, b, Q, H):
  +funcs = R.Funcs(extra)
  +ag = {A.Ag{Mv.Disp.q(p), El.Quan.live(p), t} : A.Ag}
  +hdr = R.Arg.header(ag)
  +bv = Mc.Img.quan(Mv.Disp.q(p))
  +rs1 = {Con{Hp.Rt{c_arg, 0n, t}, rs} : List<&2, Hp.Rt>}
  +K1 = {1n+List.length(&2, U32, L) : Nat}
  +hfix0 = MvC.cl.h_fix(x, s, L, rs1, fs, [Hp.Ch{ln, ys}], hH)
  +lt_t2 = MvC.cl.reg_lt(x, s, Mc.R.t2(), hfix0, {==})
  +s1 = Lg.St.set(s, Mc.R.t2(), bv)
  +hH1 = Hp.h.set(x, s, L, rs1, fs, [Hp.Ch{ln, ys}], Mc.R.t2(), bv, hH, {==})
  +hr_arg1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, r_arg), Lg.Reg(s, r_arg), Some{c_arg}, MvC.cl.reg_set_ne(s, Mc.R.t2(), bv, r_arg, lt_t2, hne_t2), hr_arg)
  +hrwa1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.wargs()), Lg.Reg(s, Mc.R.wargs()), Some{ln}, MvC.cl.reg_set_ne(s, Mc.R.t2(), bv, Mc.R.wargs(), lt_t2, {==}), hrwa)
  +hrt2 = MvC.cl.reg_set_eq(s, Mc.R.t2(), bv, lt_t2)
  +hroom1 = MvC.cl.h_room(x, s1, L, rs1, fs, [Hp.Ch{ln, ys}], hH1)
  +hfix1 = K.bool.and_r(Hp.Part(x, s1, L), Hp.Fix(x, s1), hroom1)
  +hev_h = cr.bhdr(p, t, x, s1, L, hrt2)
  +hevs : {R.Evs([cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(r_arg), Mc.M.c(0)], x, s1, L, []) == Some{[hdr, ln, c_arg, 0]} : Maybe<&2, List<&2, U32>>} =
    %Equal.sym(Maybe<&2, U32>, R.Ev(cr.bhdr_e(), x, s1, L, []), Some{hdr}, hev_h) :
      {R.Evs.con(_, R.Evs.con(Lg.Reg(s1, Mc.R.wargs()), R.Evs.con(Lg.Reg(s1, r_arg), Some{[0]}))) == Some{[hdr, ln, c_arg, 0]} : Maybe<&2, List<&2, U32>>}
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.wargs()), Some{ln}, hrwa1) :
      {R.Evs.con(Some{hdr}, R.Evs.con(_, R.Evs.con(Lg.Reg(s1, r_arg), Some{[0]}))) == Some{[hdr, ln, c_arg, 0]} : Maybe<&2, List<&2, U32>>}
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(s1, r_arg), Some{c_arg}, hr_arg1) :
      {R.Evs.con(Some{hdr}, R.Evs.con(Some{ln}, R.Evs.con(_, Some{[0]}))) == Some{[hdr, ln, c_arg, 0]} : Maybe<&2, List<&2, U32>>}
    {==}
  +vcell = {Cr.Cir.Cell{hdr, ln, c_arg, 0} : Cr.Cir.Cell}
  +hs1 = MvC.cl.same_set(s, Mc.R.t2(), bv, cr.bW(), {==})
  +hhw1 = MvC.cl.hw_of_eq_next(s, s1, Hp.Cx.fi(x), K1, Lg.next.set(s, Mc.R.t2(), bv))
  +estat1 = MvC.cl.st_stat_set(s, Mc.R.t2(), bv)
  tmake = R.make4.spec(funcs, x, s1, L, Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(r_arg), Mc.M.c(0), hdr, ln, c_arg, 0, hroom1, {==}, hevs)
  MvC.cl.tot_seq_set(funcs, Mc.R.t2(), e_bit,
    Cr.Cir.Stmt.seq{Cr.Cir.Stmt.make{Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(r_arg), Mc.M.c(0)},
      Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), rest}},
    s, b, Q, H, bv, hbit, lt_t2,
    MvC.cl.tot_bind_pr(funcs, Cr.Cir.Stmt.make{Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(r_arg), Mc.M.c(0)},
      Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), rest},
      s1, I.Cells.bytes(Hp.Cx.fi(x), K1), b,
      s2 => {s2 == R.Make.st(s1, Mc.R.wa(), vcell) : Cr.Cir.State},
      s2 => {U32.is_le(Lg.St.next(s2), 268435456) == True{} : Bool},
      Q, H, hbud, tmake,
      +s2 => +es2 => +hnx_le2 =>
        +wa = R.Alloc.cell(s1)
        +s2m = R.Make.st(s1, Mc.R.wa(), vcell)
        +hnx_m = {(%es2 : {U32.is_le(Lg.St.next(_), 268435456) == True{} : Bool}; hnx_le2) : {U32.is_le(Lg.St.next(s2m), 268435456) == True{} : Bool}}
        +hr_mk = MvC.cl.reg_lt(x, s1, Mc.R.wa(), hfix1, {==})
        +hrwa_m = R.make.regs(s1, Mc.R.wa(), vcell, Mc.R.wa(), hr_mk)
        +hH3 = R.h.arg(x, s1, L, rs, fs, [], Mc.R.wa(), ag, c_arg, ln, ys, hH1, {==}, hnx_m)
        +hfix3 = MvC.cl.h_fix(x, s2m, Con{wa, L}, rs, fs, [Hp.Ch{wa, Con{ag, ys}}], hH3)
        +lt_wargs3 = MvC.cl.reg_lt(x, s2m, Mc.R.wargs(), hfix3, {==})
        +s4 = Lg.St.set(s2m, Mc.R.wargs(), wa)
        +hH4 = Hp.h.set(x, s2m, Con{wa, L}, rs, fs, [Hp.Ch{wa, Con{ag, ys}}], Mc.R.wargs(), wa, hH3, {==})
        +hrwa4 = MvC.cl.reg_set_eq(s2m, Mc.R.wargs(), wa, lt_wargs3)
        +hs2 = MvC.cl.same_make(s1, Mc.R.wa(), vcell, cr.bW(), {==})
        +hs3 = MvC.cl.same_set(s2m, Mc.R.wargs(), wa, cr.bW(), {==})
        +hsame4 = MvC.cl.same_trans(s, s1, s4, cr.bW(), hs1, MvC.cl.same_trans(s1, s2m, s4, cr.bW(), hs2, hs3))
        +hhw2m = MvC.cl.make_st_hw(x, s1, L, Mc.R.wa(), vcell, hroom1)
        +hhw4 = MvC.cl.hw_trans(s, s1, s4, Hp.Cx.fi(x), K1, K1, K1, hhw1,
          MvC.cl.hw_trans(s1, s2m, s4, Hp.Cx.fi(x), K1, K1, K1,
            hhw2m, MvC.cl.hw_of_eq_next(s2m, s4, Hp.Cx.fi(x), K1, Lg.next.set(s2m, Mc.R.wargs(), wa)), MvC.cl.le_refl(K1), MvC.cl.le_refl(K1)),
          MvC.cl.le_refl(K1), MvC.cl.le_refl(K1))
        +hstat2 = MvC.cl.make_st_stat_le(x, s1, Mc.R.wa(), vcell, hfix1, cr.bhdr_ns(p, t))
        +hstat4 = {(%Equal.sym(Nat, Me.Stat(s4), Me.Stat(s2m), MvC.cl.st_stat_set(s2m, Mc.R.wargs(), wa)) : {Nat.is_le(_, Me.Stat(s)) == True{} : Bool};
          (%estat1 : {Nat.is_le(Me.Stat(s2m), _) == True{} : Bool}; hstat2)) :
          {Nat.is_le(Me.Stat(s4), Me.Stat(s)) == True{} : Bool}}
        %Equal.sym(Cr.Cir.State, s2, s2m, es2) :
          Lg.Tot.with(funcs, Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), rest}, _, b, Q, H)
        MvC.cl.tot_seq_set(funcs, Mc.R.wargs(), Mc.M.g(Mc.R.wa()), rest, s2m, b, Q, H, wa, hrwa_m, lt_wargs3,
          cont(s4, wa, hH4, hsame4, hrwa4, hhw4, hstat4))))

# the bit i (i > 0) of ck, and bit 0
def cr.bbit(+i: U32) -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.ck()), Mc.M.c(i)), Mc.M.c(1))

def cr.bbit0() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.g(Mc.R.ck()), Mc.M.c(1))

def cr.ebit(+s: Cr.Cir.State, +i: U32, +ckv: U32, +v: U32,
  +hrck: {Lg.Reg(s, Mc.R.ck()) == Some{ckv} : Maybe<&2, U32>},
  +e: {Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, ckv, i), 1) == v : U32}) ->
  {Cr.Cir.eval(cr.bbit(i), s) == Some{v} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(cr.bbit(i), s), Some{Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, ckv, i), 1)}, Some{v},
    MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.shr(Mc.M.g(Mc.R.ck()), Mc.M.c(i)), Mc.M.c(1), s, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, ckv, i), 1,
      MvC.cl.eval_op(Cr.Cir.Op.shr_u{}, Mc.M.g(Mc.R.ck()), Mc.M.c(i), s, ckv, i, hrck, {==}), {==}),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, ckv, i), 1), v, e))

def cr.ebit0(+s: Cr.Cir.State, +ckv: U32, +v: U32,
  +hrck: {Lg.Reg(s, Mc.R.ck()) == Some{ckv} : Maybe<&2, U32>},
  +e: {Cr.Cir.op.eval(Cr.Cir.Op.and{}, ckv, 1) == v : U32}) ->
  {Cr.Cir.eval(cr.bbit0(), s) == Some{v} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(cr.bbit0(), s), Some{Cr.Cir.op.eval(Cr.Cir.Op.and{}, ckv, 1)}, Some{v},
    MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.g(Mc.R.ck()), Mc.M.c(1), s, ckv, 1, hrck, {==}),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Cr.Cir.op.eval(Cr.Cir.Op.and{}, ckv, 1), v, e))

def cr.bguard(+j: U32) -> Cr.Cir.Expr:
  Mc.M.ge(Mc.M.g(Mc.R.cd()), Mc.M.c(j))

def cr.eguard(+s: Cr.Cir.State, +j: U32, +cdv: U32,
  +hrcd: {Lg.Reg(s, Mc.R.cd()) == Some{cdv} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(cr.bguard(j), s) == Some{Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, j)} : Maybe<&2, U32>}:
  MvC.cl.eval_op(Cr.Cir.Op.ge_u{}, Mc.M.g(Mc.R.cd()), Mc.M.c(j), s, cdv, j, hrcd, {==})

def cr.when_t(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +blk: Cr.Cir.Stmt, +rest: Cr.Cir.Stmt, +s: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, s) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == False{} : Bool},
  tb: Lg.Tot.with(funcs, blk, s, b, u => Lg.Tot.with(funcs, rest, u, b, Q, H), H)) ->
  Lg.Tot.with(funcs, Cr.Cir.Stmt.seq{Mc.M.when(c, blk), rest}, s, b, Q, H):
  Lg.tot.seq.go(funcs, False{}, Mc.M.when(c, blk), rest, s, b, Q, H,
    MvC.cl.tot_if_t(funcs, c, blk, Cr.Cir.Stmt.nop{}, s, b, u => Lg.Tot.with(funcs, rest, u, b, Q, H), H, v, he, hz, tb))

def cr.when_f(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +blk: Cr.Cir.Stmt, +rest: Cr.Cir.Stmt, +s: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, s) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == True{} : Bool},
  tr: Lg.Tot.with(funcs, rest, s, b, Q, H)) ->
  Lg.Tot.with(funcs, Cr.Cir.Stmt.seq{Mc.M.when(c, blk), rest}, s, b, Q, H):
  Lg.tot.seq.go(funcs, False{}, Mc.M.when(c, blk), rest, s, b, Q, H,
    MvC.cl.tot_if_f(funcs, c, blk, Cr.Cir.Stmt.nop{}, s, b, u => Lg.Tot.with(funcs, rest, u, b, Q, H), H, v, he, hz,
      MvC.cl.tot_nop(funcs, s, b, u => Lg.Tot.with(funcs, rest, u, b, Q, H), H, tr)))

def cr.bytes_le(+x: Hp.Cx, +k: Nat, +K: Nat, +b: Nat, hk: N.Le(k, K),
  +hb: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), K), b) == True{} : Bool}) ->
  {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), k), b) == True{} : Bool}:
  +fi = U32.to_nat(Hp.Cx.fi(x))
  MvC.cl.le_trans(I.Cells.bytes(Hp.Cx.fi(x), k), I.Cells.bytes(Hp.Cx.fi(x), K), b,
    MvC.cl.fromT(Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), k), I.Cells.bytes(Hp.Cx.fi(x), K)),
      N.mul_mono_r(16n, Nat.add(fi, k), Nat.add(fi, K), N.add_mono(fi, fi, k, K, N.le_refl(fi), hk))), hb)

# the guarded pushes of the rebuild, and its last push, then rest
def cr.bwhen(+j: U32, +i: U32, +r: Nat) -> Cr.Cir.Stmt:
  Mc.M.when(cr.bguard(j), Mc.M.do([
    Mc.M.set(Mc.R.t2(), cr.bbit(i)),
    Cr.Cir.Stmt.make{Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(r), Mc.M.c(0)},
    Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))]))

def cr.rbs1(+rest: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.t2(), cr.bbit0()),
    Cr.Cir.Stmt.seq{Cr.Cir.Stmt.make{Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.cs()), Mc.M.c(0)},
      Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), rest}}}

def cr.rbs2(+rest: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.seq{cr.bwhen(2, 1, Mc.R.csrc()), cr.rbs1(rest)}

def cr.rbs3(+rest: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.seq{cr.bwhen(3, 2, Mc.R.cnew()), cr.rbs2(rest)}

def cr.rbs4(+rest: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.seq{cr.bwhen(4, 3, Mc.R.cj()), cr.rbs3(rest)}

def cr.bneed() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.need(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)), Mc.M.call(Mc.M.halt(2), Mc.M.nop()))])

# sw_bail is the set of wargs, then the rebuild
def cr.sw_bail_eq() -> {cr.sw_bail() == Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wargs(), Mc.M.c(0)), cr.rbs4(cr.bneed())} : Cr.Cir.Stmt}:
  {==}

# what the rebuild leaves for the rest: the arguments xs in a chain from wa
def cr.FinK(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +fs: List<&2, A.AF>, +xs: List<&2, A.Ag>, +L: List<&2, U32>, +n: Nat,
  +s: Cr.Cir.State, +b: Nat, +rest: Cr.Cir.Stmt, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type) -> Type:
  @+sc: Cr.Cir.State -> @+Lc: List<&2, U32> -> @+wa: U32 ->
    @+hHc: {Hp.H(x, sc, Lc, [], fs, [Hp.Ch{wa, xs}]) == True{} : Bool} ->
    @+hlc: {Nat.is_le(List.length(&2, U32, Lc), Nat.add(n, List.length(&2, U32, L))) == True{} : Bool} ->
    @+hrwa: {Lg.Reg(sc, Mc.R.wargs()) == Some{wa} : Maybe<&2, U32>} ->
    @+hsame: {R.Same(s, sc, cr.bW()) == True{} : Bool} ->
    @+hhw: {R.Hw(s, sc, Hp.Cx.fi(x), Nat.add(n, List.length(&2, U32, L))) == True{} : Bool} ->
    @+hstat: {Nat.is_le(Me.Stat(sc), Me.Stat(s)) == True{} : Bool} ->
    Lg.Tot.with(R.Funcs(extra), rest, sc, b, Q, H)

# the rebuild's bits, by brute force on the quantity bits

def cr.bit1_0(c0: Bool) -> {Cr.Cir.op.eval(Cr.Cir.Op.and{}, Bool.to_u32(c0), 1) == Bool.to_u32(c0) : U32}:
  match c0:
    case True{}:
      {==}
    case False{}:
      {==}

def cr.bit2_0(c0: Bool, c1: Bool) -> {Cr.Cir.op.eval(Cr.Cir.Op.and{}, U32.or(U32.shln(Bool.to_u32(c1), 1n), Bool.to_u32(c0)), 1) == Bool.to_u32(c0) : U32}:
  match c0:
    case True{}:
      match c1:
        case True{}:
          {==}
        case False{}:
          {==}
    case False{}:
      match c1:
        case True{}:
          {==}
        case False{}:
          {==}

def cr.bit2_1(c0: Bool, c1: Bool) -> {Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, U32.or(U32.shln(Bool.to_u32(c1), 1n), Bool.to_u32(c0)), 1), 1) == Bool.to_u32(c1) : U32}:
  match c0:
    case True{}:
      match c1:
        case True{}:
          {==}
        case False{}:
          {==}
    case False{}:
      match c1:
        case True{}:
          {==}
        case False{}:
          {==}

def cr.bit3_0(c0: Bool, c1: Bool, c2: Bool) -> {Cr.Cir.op.eval(Cr.Cir.Op.and{}, U32.or(U32.shln(U32.or(U32.shln(Bool.to_u32(c2), 1n), Bool.to_u32(c1)), 1n), Bool.to_u32(c0)), 1) == Bool.to_u32(c0) : U32}:
  match c0:
    case True{}:
      match c1:
        case True{}:
          match c2:
            case True{}:
              {==}
            case False{}:
              {==}
        case False{}:
          match c2:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}:
      match c1:
        case True{}:
          match c2:
            case True{}:
              {==}
            case False{}:
              {==}
        case False{}:
          match c2:
            case True{}:
              {==}
            case False{}:
              {==}

def cr.bit3_1(c0: Bool, c1: Bool, c2: Bool) -> {Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, U32.or(U32.shln(U32.or(U32.shln(Bool.to_u32(c2), 1n), Bool.to_u32(c1)), 1n), Bool.to_u32(c0)), 1), 1) == Bool.to_u32(c1) : U32}:
  match c0:
    case True{}:
      match c1:
        case True{}:
          match c2:
            case True{}:
              {==}
            case False{}:
              {==}
        case False{}:
          match c2:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}:
      match c1:
        case True{}:
          match c2:
            case True{}:
              {==}
            case False{}:
              {==}
        case False{}:
          match c2:
            case True{}:
              {==}
            case False{}:
              {==}

def cr.bit3_2(c0: Bool, c1: Bool, c2: Bool) -> {Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, U32.or(U32.shln(U32.or(U32.shln(Bool.to_u32(c2), 1n), Bool.to_u32(c1)), 1n), Bool.to_u32(c0)), 2), 1) == Bool.to_u32(c2) : U32}:
  match c0:
    case True{}:
      match c1:
        case True{}:
          match c2:
            case True{}:
              {==}
            case False{}:
              {==}
        case False{}:
          match c2:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}:
      match c1:
        case True{}:
          match c2:
            case True{}:
              {==}
            case False{}:
              {==}
        case False{}:
          match c2:
            case True{}:
              {==}
            case False{}:
              {==}

def cr.bit4_0(c0: Bool, c1: Bool, c2: Bool, c3: Bool) -> {Cr.Cir.op.eval(Cr.Cir.Op.and{}, U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(Bool.to_u32(c3), 1n), Bool.to_u32(c2)), 1n), Bool.to_u32(c1)), 1n), Bool.to_u32(c0)), 1) == Bool.to_u32(c0) : U32}:
  match c0:
    case True{}:
      match c1:
        case True{}:
          match c2:
            case True{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case False{}:
          match c2:
            case True{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
    case False{}:
      match c1:
        case True{}:
          match c2:
            case True{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case False{}:
          match c2:
            case True{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}

def cr.bit4_1(c0: Bool, c1: Bool, c2: Bool, c3: Bool) -> {Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(Bool.to_u32(c3), 1n), Bool.to_u32(c2)), 1n), Bool.to_u32(c1)), 1n), Bool.to_u32(c0)), 1), 1) == Bool.to_u32(c1) : U32}:
  match c0:
    case True{}:
      match c1:
        case True{}:
          match c2:
            case True{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case False{}:
          match c2:
            case True{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
    case False{}:
      match c1:
        case True{}:
          match c2:
            case True{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case False{}:
          match c2:
            case True{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}

def cr.bit4_2(c0: Bool, c1: Bool, c2: Bool, c3: Bool) -> {Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(Bool.to_u32(c3), 1n), Bool.to_u32(c2)), 1n), Bool.to_u32(c1)), 1n), Bool.to_u32(c0)), 2), 1) == Bool.to_u32(c2) : U32}:
  match c0:
    case True{}:
      match c1:
        case True{}:
          match c2:
            case True{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case False{}:
          match c2:
            case True{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
    case False{}:
      match c1:
        case True{}:
          match c2:
            case True{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case False{}:
          match c2:
            case True{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}

def cr.bit4_3(c0: Bool, c1: Bool, c2: Bool, c3: Bool) -> {Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(Bool.to_u32(c3), 1n), Bool.to_u32(c2)), 1n), Bool.to_u32(c1)), 1n), Bool.to_u32(c0)), 3), 1) == Bool.to_u32(c3) : U32}:
  match c0:
    case True{}:
      match c1:
        case True{}:
          match c2:
            case True{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case False{}:
          match c2:
            case True{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
    case False{}:
      match c1:
        case True{}:
          match c2:
            case True{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case False{}:
          match c2:
            case True{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match c3:
                case True{}:
                  {==}
                case False{}:
                  {==}


# a register outside cr.bW is kept
def cr.bsreg(+s: Cr.Cir.State, +u: Cr.Cir.State, +r: Nat, +v: U32,
  +hs: {R.Same(s, u, cr.bW()) == True{} : Bool}, +hn: {K.Has(cr.bW(), r) == False{} : Bool},
  +hr: {Lg.Reg(s, r) == Some{v} : Maybe<&2, U32>}) -> {Lg.Reg(u, r) == Some{v} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(u, r), Lg.Reg(s, r), Some{v}, MvC.cl.same_reg(s, u, cr.bW(), r, hs, hn), hr)

# the rebuild of 1 arguments
def cr.rb1(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +fs: List<&2, A.AF>,
  +p0: Bk.Quan, +t0: Bk.Term, +c0: U32,
  +ckv: U32, +cdv: U32, +b: Nat, +rest: Cr.Cir.Stmt, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hH: {Hp.H(x, s, L, [Hp.Rt{c0, 0n, t0}], fs, [Hp.Ch{0, []}]) == True{} : Bool},
  +hr0: {Lg.Reg(s, Mc.R.cs()) == Some{c0} : Maybe<&2, U32>},
  +hrck: {Lg.Reg(s, Mc.R.ck()) == Some{ckv} : Maybe<&2, U32>},
  +hrcd: {Lg.Reg(s, Mc.R.cd()) == Some{cdv} : Maybe<&2, U32>},
  +hrwa: {Lg.Reg(s, Mc.R.wargs()) == Some{0} : Maybe<&2, U32>},
  +hb0: {Cr.Cir.op.eval(Cr.Cir.Op.and{}, ckv, 1) == Mc.Img.quan(Mv.Disp.q(p0)) : U32},
  +hg4: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 4)) == True{} : Bool},
  +hg3: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 3)) == True{} : Bool},
  +hg2: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 2)) == True{} : Bool},
  +hbud: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), Nat.add(1n, List.length(&2, U32, L))), b) == True{} : Bool},
  k: cr.FinK(extra, x, fs, [A.Ag{Mv.Disp.q(p0), El.Quan.live(p0), t0}], L, 1n, s, b, rest, Q, H)) ->
  Lg.Tot.with(R.Funcs(extra), cr.rbs4(rest), s, b, Q, H):
  +funcs = R.Funcs(extra)
  cr.when_f(funcs, cr.bguard(4), Mc.M.do([Mc.M.set(Mc.R.t2(), cr.bbit(3)), Cr.Cir.Stmt.make{Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.cj()), Mc.M.c(0)}, Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))]), cr.rbs3(rest), s, b, Q, H, Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 4), cr.eguard(s, 4, cdv, hrcd), hg4,
    cr.when_f(funcs, cr.bguard(3), Mc.M.do([Mc.M.set(Mc.R.t2(), cr.bbit(2)), Cr.Cir.Stmt.make{Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.cnew()), Mc.M.c(0)}, Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))]), cr.rbs2(rest), s, b, Q, H, Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 3), cr.eguard(s, 3, cdv, hrcd), hg3,
      cr.when_f(funcs, cr.bguard(2), Mc.M.do([Mc.M.set(Mc.R.t2(), cr.bbit(1)), Cr.Cir.Stmt.make{Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.csrc()), Mc.M.c(0)}, Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))]), cr.rbs1(rest), s, b, Q, H, Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 2), cr.eguard(s, 2, cdv, hrcd), hg2,
        cr.bpush(extra, x, s, L, [], fs, 0, [], Mc.R.cs(), c0, p0, t0, cr.bbit0(), b, rest, Q, H, {==},
          cr.bytes_le(x, 1n+List.length(&2, U32, L), Nat.add(1n, List.length(&2, U32, L)), b, {N.le_add_l(0n, List.length(&2, U32, L)) : N.Le(1n+List.length(&2, U32, L), Nat.add(1n, List.length(&2, U32, L)))}, hbud),
          hH, hr0, hrwa, cr.ebit0(s, ckv, Mc.Img.quan(Mv.Disp.q(p0)), hrck, hb0),
          +z0 => +w0 => +hH0 => +hs0 => +hrwa0 => +hhw0 => +hst0 =>
            +HS0 = MvC.cl.same_trans(s, s, z0, cr.bW(), MvC.cl.same_refl(s, cr.bW()), hs0)
            +HW0 = MvC.cl.hw_trans(s, s, z0, Hp.Cx.fi(x), Nat.add(1n, List.length(&2, U32, L)), 1n+List.length(&2, U32, L), Nat.add(1n, List.length(&2, U32, L)), MvC.cl.hw_refl(s, Hp.Cx.fi(x), Nat.add(1n, List.length(&2, U32, L))), hhw0, MvC.cl.le_refl(Nat.add(1n, List.length(&2, U32, L))),
              MvC.cl.fromT(Nat.is_le(1n+List.length(&2, U32, L), Nat.add(1n, List.length(&2, U32, L))), N.le_add_l(0n, List.length(&2, U32, L))))
            +ST0 = MvC.cl.le_trans(Me.Stat(z0), Me.Stat(s), Me.Stat(s), hst0, MvC.cl.le_refl(Me.Stat(s)))
            k(z0, Con{w0, L}, w0, hH0, {MvC.cl.le_refl(List.length(&2, U32, Con{w0, L})) : {Nat.is_le(List.length(&2, U32, Con{w0, L}), Nat.add(1n, List.length(&2, U32, L))) == True{} : Bool}}, hrwa0, HS0, HW0, ST0)))))

# the rebuild of 2 arguments
def cr.rb2(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +fs: List<&2, A.AF>,
  +p0: Bk.Quan, +p1: Bk.Quan, +t0: Bk.Term, +t1: Bk.Term, +c0: U32, +c1: U32,
  +ckv: U32, +cdv: U32, +b: Nat, +rest: Cr.Cir.Stmt, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hH: {Hp.H(x, s, L, [Hp.Rt{c0, 0n, t0}, Hp.Rt{c1, 0n, t1}], fs, [Hp.Ch{0, []}]) == True{} : Bool},
  +hr0: {Lg.Reg(s, Mc.R.cs()) == Some{c0} : Maybe<&2, U32>},
  +hr1: {Lg.Reg(s, Mc.R.csrc()) == Some{c1} : Maybe<&2, U32>},
  +hrck: {Lg.Reg(s, Mc.R.ck()) == Some{ckv} : Maybe<&2, U32>},
  +hrcd: {Lg.Reg(s, Mc.R.cd()) == Some{cdv} : Maybe<&2, U32>},
  +hrwa: {Lg.Reg(s, Mc.R.wargs()) == Some{0} : Maybe<&2, U32>},
  +hb0: {Cr.Cir.op.eval(Cr.Cir.Op.and{}, ckv, 1) == Mc.Img.quan(Mv.Disp.q(p0)) : U32},
  +hb1: {Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, ckv, 1), 1) == Mc.Img.quan(Mv.Disp.q(p1)) : U32},
  +hg4: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 4)) == True{} : Bool},
  +hg3: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 3)) == True{} : Bool},
  +hg2: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 2)) == False{} : Bool},
  +hbud: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), Nat.add(2n, List.length(&2, U32, L))), b) == True{} : Bool},
  k: cr.FinK(extra, x, fs, [A.Ag{Mv.Disp.q(p0), El.Quan.live(p0), t0}, A.Ag{Mv.Disp.q(p1), El.Quan.live(p1), t1}], L, 2n, s, b, rest, Q, H)) ->
  Lg.Tot.with(R.Funcs(extra), cr.rbs4(rest), s, b, Q, H):
  +funcs = R.Funcs(extra)
  cr.when_f(funcs, cr.bguard(4), Mc.M.do([Mc.M.set(Mc.R.t2(), cr.bbit(3)), Cr.Cir.Stmt.make{Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.cj()), Mc.M.c(0)}, Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))]), cr.rbs3(rest), s, b, Q, H, Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 4), cr.eguard(s, 4, cdv, hrcd), hg4,
    cr.when_f(funcs, cr.bguard(3), Mc.M.do([Mc.M.set(Mc.R.t2(), cr.bbit(2)), Cr.Cir.Stmt.make{Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.cnew()), Mc.M.c(0)}, Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))]), cr.rbs2(rest), s, b, Q, H, Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 3), cr.eguard(s, 3, cdv, hrcd), hg3,
      cr.when_t(funcs, cr.bguard(2), Mc.M.do([Mc.M.set(Mc.R.t2(), cr.bbit(1)), Cr.Cir.Stmt.make{Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.csrc()), Mc.M.c(0)}, Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))]), cr.rbs1(rest), s, b, Q, H, Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 2), cr.eguard(s, 2, cdv, hrcd), hg2,
        cr.bpush(extra, x, s, L, [Hp.Rt{c0, 0n, t0}], fs, 0, [], Mc.R.csrc(), c1, p1, t1, cr.bbit(1), b, Cr.Cir.Stmt.nop{}, (uu => Lg.Tot.with(funcs, cr.rbs1(rest), uu, b, Q, H)), H, {==},
          cr.bytes_le(x, 1n+List.length(&2, U32, L), Nat.add(2n, List.length(&2, U32, L)), b, {N.le_add_l(1n, List.length(&2, U32, L)) : N.Le(1n+List.length(&2, U32, L), Nat.add(2n, List.length(&2, U32, L)))}, hbud),
          {CD.cd.rot([Hp.Rt{c1, 0n, t1}], x, s, L, [], Hp.Rt{c0, 0n, t0}, fs, [Hp.Ch{0, []}], hH) : {Hp.H(x, s, L, [Hp.Rt{c1, 0n, t1}, Hp.Rt{c0, 0n, t0}], fs, [Hp.Ch{0, []}]) == True{} : Bool}}, hr1, hrwa, cr.ebit(s, 1, ckv, Mc.Img.quan(Mv.Disp.q(p1)), hrck, hb1),
          +z1 => +w1 => +hH1 => +hs1 => +hrwa1 => +hhw1 => +hst1 =>
            +HS1 = MvC.cl.same_trans(s, s, z1, cr.bW(), MvC.cl.same_refl(s, cr.bW()), hs1)
            +HW1 = MvC.cl.hw_trans(s, s, z1, Hp.Cx.fi(x), Nat.add(2n, List.length(&2, U32, L)), 1n+List.length(&2, U32, L), Nat.add(2n, List.length(&2, U32, L)), MvC.cl.hw_refl(s, Hp.Cx.fi(x), Nat.add(2n, List.length(&2, U32, L))), hhw1, MvC.cl.le_refl(Nat.add(2n, List.length(&2, U32, L))),
              MvC.cl.fromT(Nat.is_le(1n+List.length(&2, U32, L), Nat.add(2n, List.length(&2, U32, L))), N.le_add_l(1n, List.length(&2, U32, L))))
            +ST1 = MvC.cl.le_trans(Me.Stat(z1), Me.Stat(s), Me.Stat(s), hst1, MvC.cl.le_refl(Me.Stat(s)))
            MvC.cl.tot_nop(funcs, z1, b, (uu => Lg.Tot.with(funcs, cr.rbs1(rest), uu, b, Q, H)), H,
              cr.bpush(extra, x, z1, Con{w1, L}, [], fs, w1, [A.Ag{Mv.Disp.q(p1), El.Quan.live(p1), t1}], Mc.R.cs(), c0, p0, t0, cr.bbit0(), b, rest, Q, H, {==},
                cr.bytes_le(x, 1n+List.length(&2, U32, Con{w1, L}), Nat.add(2n, List.length(&2, U32, L)), b, {N.le_add_l(0n, List.length(&2, U32, L)) : N.Le(1n+List.length(&2, U32, Con{w1, L}), Nat.add(2n, List.length(&2, U32, L)))}, hbud),
                hH1, cr.bsreg(s, z1, Mc.R.cs(), c0, HS1, {==}, hr0), hrwa1, cr.ebit0(z1, ckv, Mc.Img.quan(Mv.Disp.q(p0)), cr.bsreg(s, z1, Mc.R.ck(), ckv, HS1, {==}, hrck), hb0),
                +z0 => +w0 => +hH0 => +hs0 => +hrwa0 => +hhw0 => +hst0 =>
                  +HS0 = MvC.cl.same_trans(s, z1, z0, cr.bW(), HS1, hs0)
                  +HW0 = MvC.cl.hw_trans(s, z1, z0, Hp.Cx.fi(x), Nat.add(2n, List.length(&2, U32, L)), 1n+List.length(&2, U32, Con{w1, L}), Nat.add(2n, List.length(&2, U32, L)), HW1, hhw0, MvC.cl.le_refl(Nat.add(2n, List.length(&2, U32, L))),
                    MvC.cl.fromT(Nat.is_le(1n+List.length(&2, U32, Con{w1, L}), Nat.add(2n, List.length(&2, U32, L))), N.le_add_l(0n, List.length(&2, U32, L))))
                  +ST0 = MvC.cl.le_trans(Me.Stat(z0), Me.Stat(z1), Me.Stat(s), hst0, ST1)
                  k(z0, Con{w0, Con{w1, L}}, w0, hH0, {MvC.cl.le_refl(List.length(&2, U32, Con{w0, Con{w1, L}})) : {Nat.is_le(List.length(&2, U32, Con{w0, Con{w1, L}}), Nat.add(2n, List.length(&2, U32, L))) == True{} : Bool}}, hrwa0, HS0, HW0, ST0)))))))

# the rebuild of 3 arguments
def cr.rb3(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +fs: List<&2, A.AF>,
  +p0: Bk.Quan, +p1: Bk.Quan, +p2: Bk.Quan, +t0: Bk.Term, +t1: Bk.Term, +t2: Bk.Term, +c0: U32, +c1: U32, +c2: U32,
  +ckv: U32, +cdv: U32, +b: Nat, +rest: Cr.Cir.Stmt, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hH: {Hp.H(x, s, L, [Hp.Rt{c0, 0n, t0}, Hp.Rt{c1, 0n, t1}, Hp.Rt{c2, 0n, t2}], fs, [Hp.Ch{0, []}]) == True{} : Bool},
  +hr0: {Lg.Reg(s, Mc.R.cs()) == Some{c0} : Maybe<&2, U32>},
  +hr1: {Lg.Reg(s, Mc.R.csrc()) == Some{c1} : Maybe<&2, U32>},
  +hr2: {Lg.Reg(s, Mc.R.cnew()) == Some{c2} : Maybe<&2, U32>},
  +hrck: {Lg.Reg(s, Mc.R.ck()) == Some{ckv} : Maybe<&2, U32>},
  +hrcd: {Lg.Reg(s, Mc.R.cd()) == Some{cdv} : Maybe<&2, U32>},
  +hrwa: {Lg.Reg(s, Mc.R.wargs()) == Some{0} : Maybe<&2, U32>},
  +hb0: {Cr.Cir.op.eval(Cr.Cir.Op.and{}, ckv, 1) == Mc.Img.quan(Mv.Disp.q(p0)) : U32},
  +hb1: {Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, ckv, 1), 1) == Mc.Img.quan(Mv.Disp.q(p1)) : U32},
  +hb2: {Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, ckv, 2), 1) == Mc.Img.quan(Mv.Disp.q(p2)) : U32},
  +hg4: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 4)) == True{} : Bool},
  +hg3: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 3)) == False{} : Bool},
  +hg2: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 2)) == False{} : Bool},
  +hbud: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L))), b) == True{} : Bool},
  k: cr.FinK(extra, x, fs, [A.Ag{Mv.Disp.q(p0), El.Quan.live(p0), t0}, A.Ag{Mv.Disp.q(p1), El.Quan.live(p1), t1}, A.Ag{Mv.Disp.q(p2), El.Quan.live(p2), t2}], L, 3n, s, b, rest, Q, H)) ->
  Lg.Tot.with(R.Funcs(extra), cr.rbs4(rest), s, b, Q, H):
  +funcs = R.Funcs(extra)
  cr.when_f(funcs, cr.bguard(4), Mc.M.do([Mc.M.set(Mc.R.t2(), cr.bbit(3)), Cr.Cir.Stmt.make{Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.cj()), Mc.M.c(0)}, Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))]), cr.rbs3(rest), s, b, Q, H, Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 4), cr.eguard(s, 4, cdv, hrcd), hg4,
    cr.when_t(funcs, cr.bguard(3), Mc.M.do([Mc.M.set(Mc.R.t2(), cr.bbit(2)), Cr.Cir.Stmt.make{Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.cnew()), Mc.M.c(0)}, Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))]), cr.rbs2(rest), s, b, Q, H, Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 3), cr.eguard(s, 3, cdv, hrcd), hg3,
      cr.bpush(extra, x, s, L, [Hp.Rt{c0, 0n, t0}, Hp.Rt{c1, 0n, t1}], fs, 0, [], Mc.R.cnew(), c2, p2, t2, cr.bbit(2), b, Cr.Cir.Stmt.nop{}, (uu => Lg.Tot.with(funcs, cr.rbs2(rest), uu, b, Q, H)), H, {==},
        cr.bytes_le(x, 1n+List.length(&2, U32, L), Nat.add(3n, List.length(&2, U32, L)), b, {N.le_add_l(2n, List.length(&2, U32, L)) : N.Le(1n+List.length(&2, U32, L), Nat.add(3n, List.length(&2, U32, L)))}, hbud),
        {CD.cd.rot([Hp.Rt{c2, 0n, t2}, Hp.Rt{c0, 0n, t0}], x, s, L, [], Hp.Rt{c1, 0n, t1}, fs, [Hp.Ch{0, []}], {CD.cd.rot([Hp.Rt{c1, 0n, t1}, Hp.Rt{c2, 0n, t2}], x, s, L, [], Hp.Rt{c0, 0n, t0}, fs, [Hp.Ch{0, []}], hH) : {Hp.H(x, s, L, [Hp.Rt{c1, 0n, t1}, Hp.Rt{c2, 0n, t2}, Hp.Rt{c0, 0n, t0}], fs, [Hp.Ch{0, []}]) == True{} : Bool}}) : {Hp.H(x, s, L, [Hp.Rt{c2, 0n, t2}, Hp.Rt{c0, 0n, t0}, Hp.Rt{c1, 0n, t1}], fs, [Hp.Ch{0, []}]) == True{} : Bool}}, hr2, hrwa, cr.ebit(s, 2, ckv, Mc.Img.quan(Mv.Disp.q(p2)), hrck, hb2),
        +z2 => +w2 => +hH2 => +hs2 => +hrwa2 => +hhw2 => +hst2 =>
          +HS2 = MvC.cl.same_trans(s, s, z2, cr.bW(), MvC.cl.same_refl(s, cr.bW()), hs2)
          +HW2 = MvC.cl.hw_trans(s, s, z2, Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L)), 1n+List.length(&2, U32, L), Nat.add(3n, List.length(&2, U32, L)), MvC.cl.hw_refl(s, Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L))), hhw2, MvC.cl.le_refl(Nat.add(3n, List.length(&2, U32, L))),
            MvC.cl.fromT(Nat.is_le(1n+List.length(&2, U32, L), Nat.add(3n, List.length(&2, U32, L))), N.le_add_l(2n, List.length(&2, U32, L))))
          +ST2 = MvC.cl.le_trans(Me.Stat(z2), Me.Stat(s), Me.Stat(s), hst2, MvC.cl.le_refl(Me.Stat(s)))
          MvC.cl.tot_nop(funcs, z2, b, (uu => Lg.Tot.with(funcs, cr.rbs2(rest), uu, b, Q, H)), H,
            cr.when_t(funcs, cr.bguard(2), Mc.M.do([Mc.M.set(Mc.R.t2(), cr.bbit(1)), Cr.Cir.Stmt.make{Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.csrc()), Mc.M.c(0)}, Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))]), cr.rbs1(rest), z2, b, Q, H, Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 2), cr.eguard(z2, 2, cdv, cr.bsreg(s, z2, Mc.R.cd(), cdv, HS2, {==}, hrcd)), hg2,
              cr.bpush(extra, x, z2, Con{w2, L}, [Hp.Rt{c0, 0n, t0}], fs, w2, [A.Ag{Mv.Disp.q(p2), El.Quan.live(p2), t2}], Mc.R.csrc(), c1, p1, t1, cr.bbit(1), b, Cr.Cir.Stmt.nop{}, (uu => Lg.Tot.with(funcs, cr.rbs1(rest), uu, b, Q, H)), H, {==},
                cr.bytes_le(x, 1n+List.length(&2, U32, Con{w2, L}), Nat.add(3n, List.length(&2, U32, L)), b, {N.le_add_l(1n, List.length(&2, U32, L)) : N.Le(1n+List.length(&2, U32, Con{w2, L}), Nat.add(3n, List.length(&2, U32, L)))}, hbud),
                {CD.cd.rot([Hp.Rt{c1, 0n, t1}], x, z2, Con{w2, L}, [], Hp.Rt{c0, 0n, t0}, fs, [Hp.Ch{w2, [A.Ag{Mv.Disp.q(p2), El.Quan.live(p2), t2}]}], hH2) : {Hp.H(x, z2, Con{w2, L}, [Hp.Rt{c1, 0n, t1}, Hp.Rt{c0, 0n, t0}], fs, [Hp.Ch{w2, [A.Ag{Mv.Disp.q(p2), El.Quan.live(p2), t2}]}]) == True{} : Bool}}, cr.bsreg(s, z2, Mc.R.csrc(), c1, HS2, {==}, hr1), hrwa2, cr.ebit(z2, 1, ckv, Mc.Img.quan(Mv.Disp.q(p1)), cr.bsreg(s, z2, Mc.R.ck(), ckv, HS2, {==}, hrck), hb1),
                +z1 => +w1 => +hH1 => +hs1 => +hrwa1 => +hhw1 => +hst1 =>
                  +HS1 = MvC.cl.same_trans(s, z2, z1, cr.bW(), HS2, hs1)
                  +HW1 = MvC.cl.hw_trans(s, z2, z1, Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L)), 1n+List.length(&2, U32, Con{w2, L}), Nat.add(3n, List.length(&2, U32, L)), HW2, hhw1, MvC.cl.le_refl(Nat.add(3n, List.length(&2, U32, L))),
                    MvC.cl.fromT(Nat.is_le(1n+List.length(&2, U32, Con{w2, L}), Nat.add(3n, List.length(&2, U32, L))), N.le_add_l(1n, List.length(&2, U32, L))))
                  +ST1 = MvC.cl.le_trans(Me.Stat(z1), Me.Stat(z2), Me.Stat(s), hst1, ST2)
                  MvC.cl.tot_nop(funcs, z1, b, (uu => Lg.Tot.with(funcs, cr.rbs1(rest), uu, b, Q, H)), H,
                    cr.bpush(extra, x, z1, Con{w1, Con{w2, L}}, [], fs, w1, [A.Ag{Mv.Disp.q(p1), El.Quan.live(p1), t1}, A.Ag{Mv.Disp.q(p2), El.Quan.live(p2), t2}], Mc.R.cs(), c0, p0, t0, cr.bbit0(), b, rest, Q, H, {==},
                      cr.bytes_le(x, 1n+List.length(&2, U32, Con{w1, Con{w2, L}}), Nat.add(3n, List.length(&2, U32, L)), b, {N.le_add_l(0n, List.length(&2, U32, L)) : N.Le(1n+List.length(&2, U32, Con{w1, Con{w2, L}}), Nat.add(3n, List.length(&2, U32, L)))}, hbud),
                      hH1, cr.bsreg(s, z1, Mc.R.cs(), c0, HS1, {==}, hr0), hrwa1, cr.ebit0(z1, ckv, Mc.Img.quan(Mv.Disp.q(p0)), cr.bsreg(s, z1, Mc.R.ck(), ckv, HS1, {==}, hrck), hb0),
                      +z0 => +w0 => +hH0 => +hs0 => +hrwa0 => +hhw0 => +hst0 =>
                        +HS0 = MvC.cl.same_trans(s, z1, z0, cr.bW(), HS1, hs0)
                        +HW0 = MvC.cl.hw_trans(s, z1, z0, Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L)), 1n+List.length(&2, U32, Con{w1, Con{w2, L}}), Nat.add(3n, List.length(&2, U32, L)), HW1, hhw0, MvC.cl.le_refl(Nat.add(3n, List.length(&2, U32, L))),
                          MvC.cl.fromT(Nat.is_le(1n+List.length(&2, U32, Con{w1, Con{w2, L}}), Nat.add(3n, List.length(&2, U32, L))), N.le_add_l(0n, List.length(&2, U32, L))))
                        +ST0 = MvC.cl.le_trans(Me.Stat(z0), Me.Stat(z1), Me.Stat(s), hst0, ST1)
                        k(z0, Con{w0, Con{w1, Con{w2, L}}}, w0, hH0, {MvC.cl.le_refl(List.length(&2, U32, Con{w0, Con{w1, Con{w2, L}}})) : {Nat.is_le(List.length(&2, U32, Con{w0, Con{w1, Con{w2, L}}}), Nat.add(3n, List.length(&2, U32, L))) == True{} : Bool}}, hrwa0, HS0, HW0, ST0)))))))))

# the rebuild of 4 arguments
def cr.rb4(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +fs: List<&2, A.AF>,
  +p0: Bk.Quan, +p1: Bk.Quan, +p2: Bk.Quan, +p3: Bk.Quan, +t0: Bk.Term, +t1: Bk.Term, +t2: Bk.Term, +t3: Bk.Term, +c0: U32, +c1: U32, +c2: U32, +c3: U32,
  +ckv: U32, +cdv: U32, +b: Nat, +rest: Cr.Cir.Stmt, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hH: {Hp.H(x, s, L, [Hp.Rt{c0, 0n, t0}, Hp.Rt{c1, 0n, t1}, Hp.Rt{c2, 0n, t2}, Hp.Rt{c3, 0n, t3}], fs, [Hp.Ch{0, []}]) == True{} : Bool},
  +hr0: {Lg.Reg(s, Mc.R.cs()) == Some{c0} : Maybe<&2, U32>},
  +hr1: {Lg.Reg(s, Mc.R.csrc()) == Some{c1} : Maybe<&2, U32>},
  +hr2: {Lg.Reg(s, Mc.R.cnew()) == Some{c2} : Maybe<&2, U32>},
  +hr3: {Lg.Reg(s, Mc.R.cj()) == Some{c3} : Maybe<&2, U32>},
  +hrck: {Lg.Reg(s, Mc.R.ck()) == Some{ckv} : Maybe<&2, U32>},
  +hrcd: {Lg.Reg(s, Mc.R.cd()) == Some{cdv} : Maybe<&2, U32>},
  +hrwa: {Lg.Reg(s, Mc.R.wargs()) == Some{0} : Maybe<&2, U32>},
  +hb0: {Cr.Cir.op.eval(Cr.Cir.Op.and{}, ckv, 1) == Mc.Img.quan(Mv.Disp.q(p0)) : U32},
  +hb1: {Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, ckv, 1), 1) == Mc.Img.quan(Mv.Disp.q(p1)) : U32},
  +hb2: {Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, ckv, 2), 1) == Mc.Img.quan(Mv.Disp.q(p2)) : U32},
  +hb3: {Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, ckv, 3), 1) == Mc.Img.quan(Mv.Disp.q(p3)) : U32},
  +hg4: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 4)) == False{} : Bool},
  +hg3: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 3)) == False{} : Bool},
  +hg2: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 2)) == False{} : Bool},
  +hbud: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), Nat.add(4n, List.length(&2, U32, L))), b) == True{} : Bool},
  k: cr.FinK(extra, x, fs, [A.Ag{Mv.Disp.q(p0), El.Quan.live(p0), t0}, A.Ag{Mv.Disp.q(p1), El.Quan.live(p1), t1}, A.Ag{Mv.Disp.q(p2), El.Quan.live(p2), t2}, A.Ag{Mv.Disp.q(p3), El.Quan.live(p3), t3}], L, 4n, s, b, rest, Q, H)) ->
  Lg.Tot.with(R.Funcs(extra), cr.rbs4(rest), s, b, Q, H):
  +funcs = R.Funcs(extra)
  cr.when_t(funcs, cr.bguard(4), Mc.M.do([Mc.M.set(Mc.R.t2(), cr.bbit(3)), Cr.Cir.Stmt.make{Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.cj()), Mc.M.c(0)}, Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))]), cr.rbs3(rest), s, b, Q, H, Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 4), cr.eguard(s, 4, cdv, hrcd), hg4,
    cr.bpush(extra, x, s, L, [Hp.Rt{c0, 0n, t0}, Hp.Rt{c1, 0n, t1}, Hp.Rt{c2, 0n, t2}], fs, 0, [], Mc.R.cj(), c3, p3, t3, cr.bbit(3), b, Cr.Cir.Stmt.nop{}, (uu => Lg.Tot.with(funcs, cr.rbs3(rest), uu, b, Q, H)), H, {==},
      cr.bytes_le(x, 1n+List.length(&2, U32, L), Nat.add(4n, List.length(&2, U32, L)), b, {N.le_add_l(3n, List.length(&2, U32, L)) : N.Le(1n+List.length(&2, U32, L), Nat.add(4n, List.length(&2, U32, L)))}, hbud),
      {CD.cd.rot([Hp.Rt{c3, 0n, t3}, Hp.Rt{c0, 0n, t0}, Hp.Rt{c1, 0n, t1}], x, s, L, [], Hp.Rt{c2, 0n, t2}, fs, [Hp.Ch{0, []}], {CD.cd.rot([Hp.Rt{c2, 0n, t2}, Hp.Rt{c3, 0n, t3}, Hp.Rt{c0, 0n, t0}], x, s, L, [], Hp.Rt{c1, 0n, t1}, fs, [Hp.Ch{0, []}], {CD.cd.rot([Hp.Rt{c1, 0n, t1}, Hp.Rt{c2, 0n, t2}, Hp.Rt{c3, 0n, t3}], x, s, L, [], Hp.Rt{c0, 0n, t0}, fs, [Hp.Ch{0, []}], hH) : {Hp.H(x, s, L, [Hp.Rt{c1, 0n, t1}, Hp.Rt{c2, 0n, t2}, Hp.Rt{c3, 0n, t3}, Hp.Rt{c0, 0n, t0}], fs, [Hp.Ch{0, []}]) == True{} : Bool}}) : {Hp.H(x, s, L, [Hp.Rt{c2, 0n, t2}, Hp.Rt{c3, 0n, t3}, Hp.Rt{c0, 0n, t0}, Hp.Rt{c1, 0n, t1}], fs, [Hp.Ch{0, []}]) == True{} : Bool}}) : {Hp.H(x, s, L, [Hp.Rt{c3, 0n, t3}, Hp.Rt{c0, 0n, t0}, Hp.Rt{c1, 0n, t1}, Hp.Rt{c2, 0n, t2}], fs, [Hp.Ch{0, []}]) == True{} : Bool}}, hr3, hrwa, cr.ebit(s, 3, ckv, Mc.Img.quan(Mv.Disp.q(p3)), hrck, hb3),
      +z3 => +w3 => +hH3 => +hs3 => +hrwa3 => +hhw3 => +hst3 =>
        +HS3 = MvC.cl.same_trans(s, s, z3, cr.bW(), MvC.cl.same_refl(s, cr.bW()), hs3)
        +HW3 = MvC.cl.hw_trans(s, s, z3, Hp.Cx.fi(x), Nat.add(4n, List.length(&2, U32, L)), 1n+List.length(&2, U32, L), Nat.add(4n, List.length(&2, U32, L)), MvC.cl.hw_refl(s, Hp.Cx.fi(x), Nat.add(4n, List.length(&2, U32, L))), hhw3, MvC.cl.le_refl(Nat.add(4n, List.length(&2, U32, L))),
          MvC.cl.fromT(Nat.is_le(1n+List.length(&2, U32, L), Nat.add(4n, List.length(&2, U32, L))), N.le_add_l(3n, List.length(&2, U32, L))))
        +ST3 = MvC.cl.le_trans(Me.Stat(z3), Me.Stat(s), Me.Stat(s), hst3, MvC.cl.le_refl(Me.Stat(s)))
        MvC.cl.tot_nop(funcs, z3, b, (uu => Lg.Tot.with(funcs, cr.rbs3(rest), uu, b, Q, H)), H,
          cr.when_t(funcs, cr.bguard(3), Mc.M.do([Mc.M.set(Mc.R.t2(), cr.bbit(2)), Cr.Cir.Stmt.make{Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.cnew()), Mc.M.c(0)}, Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))]), cr.rbs2(rest), z3, b, Q, H, Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 3), cr.eguard(z3, 3, cdv, cr.bsreg(s, z3, Mc.R.cd(), cdv, HS3, {==}, hrcd)), hg3,
            cr.bpush(extra, x, z3, Con{w3, L}, [Hp.Rt{c0, 0n, t0}, Hp.Rt{c1, 0n, t1}], fs, w3, [A.Ag{Mv.Disp.q(p3), El.Quan.live(p3), t3}], Mc.R.cnew(), c2, p2, t2, cr.bbit(2), b, Cr.Cir.Stmt.nop{}, (uu => Lg.Tot.with(funcs, cr.rbs2(rest), uu, b, Q, H)), H, {==},
              cr.bytes_le(x, 1n+List.length(&2, U32, Con{w3, L}), Nat.add(4n, List.length(&2, U32, L)), b, {N.le_add_l(2n, List.length(&2, U32, L)) : N.Le(1n+List.length(&2, U32, Con{w3, L}), Nat.add(4n, List.length(&2, U32, L)))}, hbud),
              {CD.cd.rot([Hp.Rt{c2, 0n, t2}, Hp.Rt{c0, 0n, t0}], x, z3, Con{w3, L}, [], Hp.Rt{c1, 0n, t1}, fs, [Hp.Ch{w3, [A.Ag{Mv.Disp.q(p3), El.Quan.live(p3), t3}]}], {CD.cd.rot([Hp.Rt{c1, 0n, t1}, Hp.Rt{c2, 0n, t2}], x, z3, Con{w3, L}, [], Hp.Rt{c0, 0n, t0}, fs, [Hp.Ch{w3, [A.Ag{Mv.Disp.q(p3), El.Quan.live(p3), t3}]}], hH3) : {Hp.H(x, z3, Con{w3, L}, [Hp.Rt{c1, 0n, t1}, Hp.Rt{c2, 0n, t2}, Hp.Rt{c0, 0n, t0}], fs, [Hp.Ch{w3, [A.Ag{Mv.Disp.q(p3), El.Quan.live(p3), t3}]}]) == True{} : Bool}}) : {Hp.H(x, z3, Con{w3, L}, [Hp.Rt{c2, 0n, t2}, Hp.Rt{c0, 0n, t0}, Hp.Rt{c1, 0n, t1}], fs, [Hp.Ch{w3, [A.Ag{Mv.Disp.q(p3), El.Quan.live(p3), t3}]}]) == True{} : Bool}}, cr.bsreg(s, z3, Mc.R.cnew(), c2, HS3, {==}, hr2), hrwa3, cr.ebit(z3, 2, ckv, Mc.Img.quan(Mv.Disp.q(p2)), cr.bsreg(s, z3, Mc.R.ck(), ckv, HS3, {==}, hrck), hb2),
              +z2 => +w2 => +hH2 => +hs2 => +hrwa2 => +hhw2 => +hst2 =>
                +HS2 = MvC.cl.same_trans(s, z3, z2, cr.bW(), HS3, hs2)
                +HW2 = MvC.cl.hw_trans(s, z3, z2, Hp.Cx.fi(x), Nat.add(4n, List.length(&2, U32, L)), 1n+List.length(&2, U32, Con{w3, L}), Nat.add(4n, List.length(&2, U32, L)), HW3, hhw2, MvC.cl.le_refl(Nat.add(4n, List.length(&2, U32, L))),
                  MvC.cl.fromT(Nat.is_le(1n+List.length(&2, U32, Con{w3, L}), Nat.add(4n, List.length(&2, U32, L))), N.le_add_l(2n, List.length(&2, U32, L))))
                +ST2 = MvC.cl.le_trans(Me.Stat(z2), Me.Stat(z3), Me.Stat(s), hst2, ST3)
                MvC.cl.tot_nop(funcs, z2, b, (uu => Lg.Tot.with(funcs, cr.rbs2(rest), uu, b, Q, H)), H,
                  cr.when_t(funcs, cr.bguard(2), Mc.M.do([Mc.M.set(Mc.R.t2(), cr.bbit(1)), Cr.Cir.Stmt.make{Mc.R.wa(), cr.bhdr_e(), Mc.M.g(Mc.R.wargs()), Mc.M.g(Mc.R.csrc()), Mc.M.c(0)}, Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa()))]), cr.rbs1(rest), z2, b, Q, H, Cr.Cir.op.eval(Cr.Cir.Op.ge_u{}, cdv, 2), cr.eguard(z2, 2, cdv, cr.bsreg(s, z2, Mc.R.cd(), cdv, HS2, {==}, hrcd)), hg2,
                    cr.bpush(extra, x, z2, Con{w2, Con{w3, L}}, [Hp.Rt{c0, 0n, t0}], fs, w2, [A.Ag{Mv.Disp.q(p2), El.Quan.live(p2), t2}, A.Ag{Mv.Disp.q(p3), El.Quan.live(p3), t3}], Mc.R.csrc(), c1, p1, t1, cr.bbit(1), b, Cr.Cir.Stmt.nop{}, (uu => Lg.Tot.with(funcs, cr.rbs1(rest), uu, b, Q, H)), H, {==},
                      cr.bytes_le(x, 1n+List.length(&2, U32, Con{w2, Con{w3, L}}), Nat.add(4n, List.length(&2, U32, L)), b, {N.le_add_l(1n, List.length(&2, U32, L)) : N.Le(1n+List.length(&2, U32, Con{w2, Con{w3, L}}), Nat.add(4n, List.length(&2, U32, L)))}, hbud),
                      {CD.cd.rot([Hp.Rt{c1, 0n, t1}], x, z2, Con{w2, Con{w3, L}}, [], Hp.Rt{c0, 0n, t0}, fs, [Hp.Ch{w2, [A.Ag{Mv.Disp.q(p2), El.Quan.live(p2), t2}, A.Ag{Mv.Disp.q(p3), El.Quan.live(p3), t3}]}], hH2) : {Hp.H(x, z2, Con{w2, Con{w3, L}}, [Hp.Rt{c1, 0n, t1}, Hp.Rt{c0, 0n, t0}], fs, [Hp.Ch{w2, [A.Ag{Mv.Disp.q(p2), El.Quan.live(p2), t2}, A.Ag{Mv.Disp.q(p3), El.Quan.live(p3), t3}]}]) == True{} : Bool}}, cr.bsreg(s, z2, Mc.R.csrc(), c1, HS2, {==}, hr1), hrwa2, cr.ebit(z2, 1, ckv, Mc.Img.quan(Mv.Disp.q(p1)), cr.bsreg(s, z2, Mc.R.ck(), ckv, HS2, {==}, hrck), hb1),
                      +z1 => +w1 => +hH1 => +hs1 => +hrwa1 => +hhw1 => +hst1 =>
                        +HS1 = MvC.cl.same_trans(s, z2, z1, cr.bW(), HS2, hs1)
                        +HW1 = MvC.cl.hw_trans(s, z2, z1, Hp.Cx.fi(x), Nat.add(4n, List.length(&2, U32, L)), 1n+List.length(&2, U32, Con{w2, Con{w3, L}}), Nat.add(4n, List.length(&2, U32, L)), HW2, hhw1, MvC.cl.le_refl(Nat.add(4n, List.length(&2, U32, L))),
                          MvC.cl.fromT(Nat.is_le(1n+List.length(&2, U32, Con{w2, Con{w3, L}}), Nat.add(4n, List.length(&2, U32, L))), N.le_add_l(1n, List.length(&2, U32, L))))
                        +ST1 = MvC.cl.le_trans(Me.Stat(z1), Me.Stat(z2), Me.Stat(s), hst1, ST2)
                        MvC.cl.tot_nop(funcs, z1, b, (uu => Lg.Tot.with(funcs, cr.rbs1(rest), uu, b, Q, H)), H,
                          cr.bpush(extra, x, z1, Con{w1, Con{w2, Con{w3, L}}}, [], fs, w1, [A.Ag{Mv.Disp.q(p1), El.Quan.live(p1), t1}, A.Ag{Mv.Disp.q(p2), El.Quan.live(p2), t2}, A.Ag{Mv.Disp.q(p3), El.Quan.live(p3), t3}], Mc.R.cs(), c0, p0, t0, cr.bbit0(), b, rest, Q, H, {==},
                            cr.bytes_le(x, 1n+List.length(&2, U32, Con{w1, Con{w2, Con{w3, L}}}), Nat.add(4n, List.length(&2, U32, L)), b, {N.le_add_l(0n, List.length(&2, U32, L)) : N.Le(1n+List.length(&2, U32, Con{w1, Con{w2, Con{w3, L}}}), Nat.add(4n, List.length(&2, U32, L)))}, hbud),
                            hH1, cr.bsreg(s, z1, Mc.R.cs(), c0, HS1, {==}, hr0), hrwa1, cr.ebit0(z1, ckv, Mc.Img.quan(Mv.Disp.q(p0)), cr.bsreg(s, z1, Mc.R.ck(), ckv, HS1, {==}, hrck), hb0),
                            +z0 => +w0 => +hH0 => +hs0 => +hrwa0 => +hhw0 => +hst0 =>
                              +HS0 = MvC.cl.same_trans(s, z1, z0, cr.bW(), HS1, hs0)
                              +HW0 = MvC.cl.hw_trans(s, z1, z0, Hp.Cx.fi(x), Nat.add(4n, List.length(&2, U32, L)), 1n+List.length(&2, U32, Con{w1, Con{w2, Con{w3, L}}}), Nat.add(4n, List.length(&2, U32, L)), HW1, hhw0, MvC.cl.le_refl(Nat.add(4n, List.length(&2, U32, L))),
                                MvC.cl.fromT(Nat.is_le(1n+List.length(&2, U32, Con{w1, Con{w2, Con{w3, L}}}), Nat.add(4n, List.length(&2, U32, L))), N.le_add_l(0n, List.length(&2, U32, L))))
                              +ST0 = MvC.cl.le_trans(Me.Stat(z0), Me.Stat(z1), Me.Stat(s), hst0, ST1)
                              k(z0, Con{w0, Con{w1, Con{w2, Con{w3, L}}}}, w0, hH0, {MvC.cl.le_refl(List.length(&2, U32, Con{w0, Con{w1, Con{w2, Con{w3, L}}}})) : {Nat.is_le(List.length(&2, U32, Con{w0, Con{w1, Con{w2, Con{w3, L}}}}), Nat.add(4n, List.length(&2, U32, L))) == True{} : Bool}}, hrwa0, HS0, HW0, ST0)))))))))))

# a Maybe that I.Mb.is finds v holds v
def cr.mb_some(m: Maybe<&2, U32>, +v: U32, +h: {I.Mb.is(m, v) == True{} : Bool}) -> {m == Some{v} : Maybe<&2, U32>}:
  match m:
    case Some{+u}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, u, v, MvC.cl.u32_eq_ok(u, v, h))
    case None{}:
      K.bool.ff({None{} == Some{v} : Maybe<&2, U32>}, h)

# CallBail's post, for a right move o of s0, is DoneC
def cr.bq_done(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +cap2: Nat, o: A.AO,
  +hok: {A.AO.ok(Hp.Cx.ds(x), s0, o) == True{} : Bool}, +y: Cr.Cir.State,
  +hq: {Mv.Next.is(x, o, y) && Mv.Next.memc(x, st, s0, cap2, y) && I.Mb.is(Lg.Reg(y, Mc.R.wok()), 4) == True{} : Bool}) ->
  cr.DoneC(x, st, s0, cap2)(y):
  match o:
    case A.AO.next{+s2}:
      +h12 = K.bool.and_l(R.MInv(x, y, s2) && Mv.Next.memc(x, st, s0, cap2, y), I.Mb.is(Lg.Reg(y, Mc.R.wok()), 4), hq)
      +hmb = K.bool.and_r(R.MInv(x, y, s2) && Mv.Next.memc(x, st, s0, cap2, y), I.Mb.is(Lg.Reg(y, Mc.R.wok()), 4), hq)
      +ew = cr.mb_some(Lg.Reg(y, Mc.R.wok()), 4, hmb)
      (4, (ew, ({==}, Inl{(s2, (A.am.ok_to_multi(Hp.Cx.ds(x), s0, A.AO.next{s2}, hok), h12))})))
    case A.AO.halt{_, _}:
      K.bool.ff(cr.DoneC(x, st, s0, cap2)(y), hq)

def cr.bneed_if() -> Cr.Cir.Stmt:
  Mc.M.need(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)), Mc.M.call(Mc.M.halt(2), Mc.M.nop()))

# the def's body exists: M.call by CallBail's lemma
def cr.bfin.some(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +k: List<&2, Word(8n)>, +cap: Nat, +N: Nat, +b: Nat, +sc: Cr.Cir.State, +Lc: List<&2, U32>, +wa: U32,
  +nm: List<&2, Word(8n)>, +ty: Bk.Term, +v: Bk.Term, +ax: Bool,
  +er: {El.Book.get(Hp.Cx.ds(x), k) == Some{Bk.Def{nm, ty, v, ax}} : Maybe<Bk.Def>},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  hbl: Mv.Disp.bail(Hp.Cx.ds(x), Some{Bk.Def{nm, ty, v, ax}}, Mv.Disp.ags(A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}])),
    A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)),
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hHc: {Hp.H(x, sc, Lc, [], fs, [Hp.Ch{wa, Mv.Disp.ags(A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]))}]) == True{} : Bool},
  +hlc: N.Le(List.length(&2, U32, Lc), Nat.add(N, Pg.Term.size(Bk.Term.App{q, g, a}))),
  +hwok: {Lg.Reg(sc, Mc.R.wok()) == Some{4} : Maybe<&2, U32>},
  +hrwt: {Lg.Reg(sc, Mc.R.wt()) == Some{Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), k)} : Maybe<&2, U32>},
  +hrwa: {Lg.Reg(sc, Mc.R.wargs()) == Some{wa} : Maybe<&2, U32>},
  +efc: {Lg.St.first(sc) == Lg.St.first(st) : U32},
  +hhw: {R.Hw(st, sc, Hp.Cx.fi(x), cr.BailCap(x, st, s0, q, g, a, cap, N)) == True{} : Bool},
  +hstat: {Nat.is_le(Me.Stat(sc), Me.Stat(st)) == True{} : Bool},
  +hbud: {Nat.is_le(cr.BailX(x, st, s0, q, g, a, cap, N), b) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), cr.bneed_if(), sc, b, cr.DoneC(x, st, s0, cr.BailCap(x, st, s0, q, g, a, cap, N)), Mv.HaltM(x, s0)):
  (hnw, ecall) = hbl
  +funcs = R.Funcs(extra)
  +ds = Hp.Cx.ds(x)
  +xs = Mv.Disp.ags(A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]))
  +p_as = {A.AS{True{}, Bk.Term.App{q, g, a}, fs} : A.AS}
  +o = A.AM.call(A.AM.walk(ds, v, [], xs), p_as, fs)
  +cwt = Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), k)
  +bg = Me.Defs.big(ds)
  +sz = Pg.Term.size(Bk.Term.App{q, g, a})
  +KK = cr.BailK(x, q, g, a, N)
  +cap2 = cr.BailCap(x, st, s0, q, g, a, cap, N)
  +mc = Lg.St.cells(sc)
  +hfixc = MvC.cl.h_fix(x, sc, Lc, [], fs, [Hp.Ch{wa, xs}], hHc)
  +href0 = I.img.ref(x, mc, k, MvC.cl.fix_img(x, sc, hfixc))
  +href = {(%er : {I.ImgOK.ref.of(_, x, mc, cwt) == True{} : Bool}; href0) : {I.ImgOK.ref.of(Some{Bk.Def{nm, ty, v, ax}}, x, mc, cwt) == True{} : Bool}}
  +himg_wt = K.bool.and_l(Hp.V.img(x, mc, cwt), Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, mc, cwt, 0n), v),
    K.bool.and_l(Hp.V.img(x, mc, cwt) && Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, mc, cwt, 0n), v),
      Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), mc, cwt), x), href))
  +hat_im = K.bool.and_r(Hp.V.img(x, mc, cwt), Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, mc, cwt, 0n), v),
    K.bool.and_l(Hp.V.img(x, mc, cwt) && Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, mc, cwt, 0n), v),
      Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), mc, cwt), x), href))
  +hwin_im = K.bool.and_r(Hp.V.img(x, mc, cwt) && Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, mc, cwt, 0n), v),
    Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), mc, cwt), x), href)
  +hnz_wt = K.bool.and_l(Bool.not(U32.is_zero(cwt)), U32.is_le(cwt, Hp.Cx.im(x)),
    K.bool.and_l(Bool.not(U32.is_zero(cwt)) && U32.is_le(cwt, Hp.Cx.im(x)), Hp.Fl(mc, cwt, Mc.F.static()), himg_wt))
  +he_ne = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)), sc), Some{Bool.to_u32(U32.is_ne(cwt, 0))}, Some{1},
    MvC.cl.eval_op(Cr.Cir.Op.ne{}, Mc.M.g(Mc.R.wt()), Mc.M.c(0), sc, cwt, 0, hrwt, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, bb => Some{Bool.to_u32(bb)}, Bool.not(U32.is_zero(cwt)), True{}, hnz_wt))
  +him_le_nx = MvC.cl.fix_elim(x, sc, hfixc, {Nat.is_le(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(sc))) == True{} : Bool},
    +_ => +_ => +_ => +himfi => +hfinx => +_ => +_ => +_ => +_ => +_ =>
      MvC.cl.u32_le_nat(Hp.Cx.im(x), Lg.St.next(sc), MvC.cl.u32_le_trans(Hp.Cx.im(x), Hp.Cx.fi(x), Lg.St.next(sc), MvC.cl.u32_le_of_lt(Hp.Cx.im(x), Hp.Cx.fi(x), himfi), hfinx)))
  +esub = MvC.cl.sub_add(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(sc)), him_le_nx)
  +eat_im_s = MvC.cl.v_is_eq(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, mc, cwt, 0n), v, hat_im)
  +eat_nx = {(%esub : {Hp.V.tm(_, x, mc, cwt, 0n) == Some{v} : Maybe<&2, Bk.Term>};
    Hp.view.more(U32.to_nat(Hp.Cx.im(x)), Nat.sub(U32.to_nat(Lg.St.next(sc)), U32.to_nat(Hp.Cx.im(x))), x, mc, cwt, 0n, v, eat_im_s)) :
    {Hp.V.tm(U32.to_nat(Lg.St.next(sc)), x, mc, cwt, 0n) == Some{v} : Maybe<&2, Bk.Term>}}
  +ecells_nx = {(%esub : {Hp.V.cells(_, mc, cwt) == Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), mc, cwt) : List<&2, U32>};
    MvC.cl.vcells_more(U32.to_nat(Hp.Cx.im(x)), Nat.sub(U32.to_nat(Lg.St.next(sc)), U32.to_nat(Hp.Cx.im(x))), x, mc, cwt, 0n, v, eat_im_s)) :
    {Hp.V.cells(U32.to_nat(Lg.St.next(sc)), mc, cwt) == Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), mc, cwt) : List<&2, U32>}}
  +hwin_nx = {(%Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(sc)), mc, cwt), Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), mc, cwt), ecells_nx) :
    {Hp.ImgOK.within(_, x) == True{} : Bool}; hwin_im) : {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(sc)), mc, cwt), x) == True{} : Bool}}
  +hwk = K.bool.and_i(I.Mb.is(Lg.Reg(sc, Mc.R.wt()), cwt) && I.Mb.is(Lg.Reg(sc, Mc.R.wargs()), wa) && Hp.V.img(x, mc, cwt) && Hp.V.is(Hp.V.at(x, sc, cwt, 0n), v),
    Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(sc)), mc, cwt), x),
    K.bool.and_i(I.Mb.is(Lg.Reg(sc, Mc.R.wt()), cwt) && I.Mb.is(Lg.Reg(sc, Mc.R.wargs()), wa) && Hp.V.img(x, mc, cwt),
      Hp.V.is(Hp.V.at(x, sc, cwt, 0n), v),
      K.bool.and_i(I.Mb.is(Lg.Reg(sc, Mc.R.wt()), cwt) && I.Mb.is(Lg.Reg(sc, Mc.R.wargs()), wa), Hp.V.img(x, mc, cwt),
        K.bool.and_i(I.Mb.is(Lg.Reg(sc, Mc.R.wt()), cwt), I.Mb.is(Lg.Reg(sc, Mc.R.wargs()), wa),
          (%Equal.sym(Maybe<&2, U32>, Lg.Reg(sc, Mc.R.wt()), Some{cwt}, hrwt) : {I.Mb.is(_, cwt) == True{} : Bool}; MvC.cl.u32_eq_refl(cwt)),
          (%Equal.sym(Maybe<&2, U32>, Lg.Reg(sc, Mc.R.wargs()), Some{wa}, hrwa) : {I.Mb.is(_, wa) == True{} : Bool}; MvC.cl.u32_eq_refl(wa))), himg_wt),
      MvC.cl.v_is_of_some(Hp.V.tm(U32.to_nat(Lg.St.next(sc)), x, mc, cwt, 0n), v, eat_nx)), hwin_nx)
  +hv_bg = MvC.cl.book_get_size_le(ds, k, nm, ty, v, ax, er)
  +hK = MvC.cl.le_max_r(cap, KK)
  +bX = I.Cells.bytes(Hp.Cx.fi(x), KK)
  +bC = Mv.Budget.c(x, st, s0, cap)
  +hbudK = MvC.cl.le_trans(bX, Nat.max(bX, bC), b, MvC.cl.le_max_l(bX, bC),
    MvC.cl.le_trans(Nat.max(bX, bC), cr.BailX(x, st, s0, q, g, a, cap, N), b, MvC.cl.le_max_r(I.Cells.bytes(Hp.Cx.fi(x), cap), Nat.max(bX, bC)), hbud))
  +hhwc = MvC.cl.hw_refl(sc, Hp.Cx.fi(x), Nat.add(N, Nat.add(1n, Nat.add(sz, Nat.mul(3n, bg)))))
  +hok_m = {(A.am.ok(ds, False{}, s0, K.bool.and_i(A.AS.ok0(ds, s0), True{}, ok, {==}))) : {A.AO.ok(ds, s0, A.AM.move(ds, False{}, s0)) == True{} : Bool}}
  +hok_o = {(%Equal.sym(A.AO, o, A.AM.redex(ds, q, g, a, fs), ecall) : {A.AO.ok(ds, s0, _) == True{} : Bool};
    (%emove0 : {A.AO.ok(ds, s0, _) == True{} : Bool}; hok_m)) : {A.AO.ok(ds, s0, o) == True{} : Bool}}
  tcall = CB.cb.call_spec(extra, x, st, s0, sc, N, b, cap2, 4, sc, Lc, fs, cwt, v, wa, xs, p_as, sz, Mc.M.halt(2),
    hv_bg, ef1, hhw, hK, hbudK, hwok, efc, hlc, hhwc, hstat, hHc, hwk, hnw)
  MvC.cl.tot_if_t(funcs, Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)), Mc.M.call(Mc.M.halt(2), Mc.M.nop()), Mc.M.halt(2), sc, b,
    cr.DoneC(x, st, s0, cap2), Mv.HaltM(x, s0), 1, he_ne, {==},
    Lg.tot.wk.go(funcs, False{}, Mc.M.call(Mc.M.halt(2), Mc.M.nop()), sc, b, b,
      CB.cb.Q(x, st, s0, cap2, 4, o), cr.DoneC(x, st, s0, cap2), Mv.Halt(o), Mv.HaltM(x, s0), MvC.cl.le_refl(b),
      y => qy => MvC.cl.dup_st(y, z => CB.cb.Q(x, st, s0, cap2, 4, o)(z) -> cr.DoneC(x, st, s0, cap2)(z),
        +z => qz => cr.bq_done(x, st, s0, cap2, o, hok_o, z, qz), qy),
      kk => y => h => MvC.rd.u32.bang(k1 => Mv.Halt(o, k1, y) -> Mv.HaltM(x, s0, k1, y), kk,
        k1 => h1 => MvC.rd.lift_halt(x, s0, o, hok_o, k1, y, h1))(h), tcall))

# the need and M.call of the BAILOUT, by the def of the head's name
def cr.bfin.go(r: Maybe<Bk.Def>, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +k: List<&2, Word(8n)>, +cap: Nat, +N: Nat, +b: Nat, +sc: Cr.Cir.State, +Lc: List<&2, U32>, +wa: U32,
  +er: {El.Book.get(Hp.Cx.ds(x), k) == r : Maybe<Bk.Def>},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +emr: {A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) == A.AM.body(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), k), A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]),
    A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO},
  hbl: Mv.Disp.bail(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), k), Mv.Disp.ags(A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}])),
    A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)),
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hHc: {Hp.H(x, sc, Lc, [], fs, [Hp.Ch{wa, Mv.Disp.ags(A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]))}]) == True{} : Bool},
  +hlc: N.Le(List.length(&2, U32, Lc), Nat.add(N, Pg.Term.size(Bk.Term.App{q, g, a}))),
  +hwok: {Lg.Reg(sc, Mc.R.wok()) == Some{4} : Maybe<&2, U32>},
  +hrwt: {Lg.Reg(sc, Mc.R.wt()) == Some{Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), k)} : Maybe<&2, U32>},
  +hrwa: {Lg.Reg(sc, Mc.R.wargs()) == Some{wa} : Maybe<&2, U32>},
  +efc: {Lg.St.first(sc) == Lg.St.first(st) : U32},
  +hhw: {R.Hw(st, sc, Hp.Cx.fi(x), cr.BailCap(x, st, s0, q, g, a, cap, N)) == True{} : Bool},
  +hstat: {Nat.is_le(Me.Stat(sc), Me.Stat(st)) == True{} : Bool},
  +hbud: {Nat.is_le(cr.BailX(x, st, s0, q, g, a, cap, N), b) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), cr.bneed_if(), sc, b, cr.DoneC(x, st, s0, cr.BailCap(x, st, s0, q, g, a, cap, N)), Mv.HaltM(x, s0)):
  match r:
    case None{}:
      +funcs = R.Funcs(extra)
      +ds = Hp.Cx.ds(x)
      +cwt = Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), k)
      +cap2 = cr.BailCap(x, st, s0, q, g, a, cap, N)
      +xs = Mv.Disp.ags(A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]))
      +hfixc = MvC.cl.h_fix(x, sc, Lc, [], fs, [Hp.Ch{wa, xs}], hHc)
      +href0 = I.img.ref(x, Lg.St.cells(sc), k, MvC.cl.fix_img(x, sc, hfixc))
      +href = {(%er : {I.ImgOK.ref.of(_, x, Lg.St.cells(sc), cwt) == True{} : Bool}; href0) : {I.ImgOK.ref.of(None{}, x, Lg.St.cells(sc), cwt) == True{} : Bool}}
      +ez = MvC.cl.u32_eq_ok(cwt, 0, href)
      +he_ne = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)), sc), Some{Bool.to_u32(U32.is_ne(cwt, 0))}, Some{0},
        MvC.cl.eval_op(Cr.Cir.Op.ne{}, Mc.M.g(Mc.R.wt()), Mc.M.c(0), sc, cwt, 0, hrwt, {==}),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{Bool.to_u32(U32.is_ne(z, 0))}, cwt, 0, ez))
      +hok_m = {(A.am.ok(ds, False{}, s0, K.bool.and_i(A.AS.ok0(ds, s0), True{}, ok, {==}))) : {A.AO.ok(ds, s0, A.AM.move(ds, False{}, s0)) == True{} : Bool}}
      +hok2 = {(%er : {A.AO.ok(ds, s0, A.AM.body(ds, _, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]), A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs)) == True{} : Bool};
        (%emr : {A.AO.ok(ds, s0, _) == True{} : Bool}; (%emove0 : {A.AO.ok(ds, s0, _) == True{} : Bool}; hok_m))) :
        {A.AO.ok(ds, s0, A.AO.halt{2, []}) == True{} : Bool}}
      MvC.cl.tot_if_f(funcs, Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)), Mc.M.call(Mc.M.halt(2), Mc.M.nop()), Mc.M.halt(2), sc, b,
        cr.DoneC(x, st, s0, cap2), Mv.HaltM(x, s0), 0, he_ne, {==},
        MvC.cl.tot_halt(funcs, 2, sc, b, cr.DoneC(x, st, s0, cap2), Mv.HaltM(x, s0), ([], (A.am.ok_to_multi(ds, s0, A.AO.halt{2, []}, hok2), {==}))))
    case Some{Bk.Def{+nm, +ty, +v, +ax}}:
      cr.bfin.some(extra, x, st, s0, q, g, a, fs, k, cap, N, b, sc, Lc, wa, nm, ty, v, ax, er, ok, emove0,
        (%er : Mv.Disp.bail(Hp.Cx.ds(x), _, Mv.Disp.ags(A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}])),
          A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)); hbl),
        ef1, hHc, hlc, hwok, hrwt, hrwa, efc, hhw, hstat, hbud)

def cr.add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b))
    case 1n+p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, b), Nat.add(b, p), cr.add_comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), N.add_succ_r(b, p)))

# n arguments and l live cells fit in N cells and the size sz
def cr.nl_le(+n: Nat, +l: Nat, +Nn: Nat, +sz: Nat, hl: N.Le(l, Nn), hn: N.Le(n, sz)) -> N.Le(Nat.add(n, l), Nat.add(Nn, sz)):
  N.le_rw_r(Nat.add(n, l), Nat.add(sz, Nn), Nat.add(Nn, sz), cr.add_comm(sz, Nn), N.add_mono(n, sz, l, Nn, hn, hl))

def cr.b_le(+x: Hp.Cx, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +Nn: Nat, +n: Nat, +l: Nat,
  hl: N.Le(l, Nn), hn: N.Le(n, Pg.Term.size(Bk.Term.App{q, g, a}))) -> N.Le(Nat.add(n, l), cr.BailK(x, q, g, a, Nn)):
  +sz = Pg.Term.size(Bk.Term.App{q, g, a})
  +m = Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x)))
  N.le_trans(Nat.add(n, l), Nat.add(Nn, sz), cr.BailK(x, q, g, a, Nn), cr.nl_le(n, l, Nn, sz, hl, hn),
    N.add_mono(Nn, Nn, sz, Nat.add(1n, Nat.add(sz, m)), N.le_refl(Nn), N.le_succ(sz, Nat.add(sz, m), N.le_add_r(sz, m))))

# Disp.at's bound on the arguments
def cr.dat_len(+x: Hp.Cx, +sd: Cr.Cir.State, +L: List<&2, U32>, +fs: List<&2, A.AF>,
  +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +cm: U32,
  +h: {Mv.Disp.at(x, sd, L, fs, q, g, a, cm) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, A.Ag, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}])), 4n) == True{} : Bool}:
  K.bool.and_r(Hp.H(x, sd, L, Mv.Disp.rts(sd, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]), 0n), fs, []) &&
    U32.is_eq(Lg.St.reg(sd, Mc.R.t1()), Mv.Disp.id(cm)) && U32.is_ne(Mv.Disp.id(cm), 0) &&
    U32.is_eq(Mv.Disp.cd(g, 1), Mv.Disp.ar(cm)) &&
    U32.is_eq(Mv.Disp.ck(g, Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))), Mv.Disp.qm(cm)),
    Nat.is_le(List.length(&2, A.Ag, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}])), 4n), h)

def cr.args_ge(+t: Bk.Term, +xs: List<&2, A.Ag>) -> N.Le(List.length(&2, A.Ag, xs), List.length(&2, A.Ag, A.AM.args(t, xs))):
  match t:
    case Bk.Term.App{+p, +f, +y}:
      N.le_trans(List.length(&2, A.Ag, xs), 1n+List.length(&2, A.Ag, xs), List.length(&2, A.Ag, A.AM.args(f, Con{A.Ag{p, El.Quan.live(p), y}, xs})),
        N.le_succ(List.length(&2, A.Ag, xs), List.length(&2, A.Ag, xs), N.le_refl(List.length(&2, A.Ag, xs))),
        cr.args_ge(f, Con{A.Ag{p, El.Quan.live(p), y}, xs}))
    case Bk.Term.Var{_}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Ref{_}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Ann{_, _}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Let{_, _, _}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Typ{_}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Min{_, _}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.All{_, _, _}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Lam{_, _}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Sig{_, _, _}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Tup{_, _, _}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Prj{_}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Enu{_}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Lab{_}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Mat{_, _, _}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Efq{}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Eql{_, _, _}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Rfl{}: N.le_refl(List.length(&2, A.Ag, xs))
    case Bk.Term.Rwt{_, _, _}: N.le_refl(List.length(&2, A.Ag, xs))

def cr.isr(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Ref{_}:
      True{}
    case _:
      False{}

def cr.refk(t: Bk.Term) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Ref{kk}:
      kk
    case _:
      []

def cr.nref(t: Bk.Term, +k: List<&2, Word(8n)>, +e: {t == Bk.Term.Ref{k} : Bk.Term}, +hn: {cr.isr(t) == False{} : Bool}) -> Empty:
  N.true_ne_false(%e : {cr.isr(_) == False{} : Bool}; hn)

def cr.BGoal(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +cap: Nat, +N: Nat, +b: Nat, +sd2: Cr.Cir.State) -> Type:
  Lg.Tot.with(R.Funcs(extra), cr.sw_bail(), sd2, b, cr.DoneC(x, st, s0, cr.BailCap(x, st, s0, q, g, a, cap, N)), Mv.HaltM(x, s0))

# after the rebuild: the facts that bfin.go needs, from the dispatch's
def cr.bpost(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +k: List<&2, Word(8n)>, +cap: Nat, +N: Nat, +b: Nat, +n: Nat,
  +hn: N.Le(n, Pg.Term.size(Bk.Term.App{q, g, a})),
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +emr: {A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) == A.AM.body(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), k), A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]),
    A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO},
  hbl: Mv.Disp.bail(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), k), Mv.Disp.ags(A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}])),
    A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)),
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +sd: Cr.Cir.State, +crc: U32,
  +hr: {Hp.V.at(x, sd, crc, 0n) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>},
  +hrwt: {Lg.Reg(sd, Mc.R.wt()) == Some{Hp.Fd(2n, Lg.St.cells(sd), crc)} : Maybe<&2, U32>},
  +efd: {Lg.St.first(sd) == Lg.St.first(st) : U32},
  +end: {Lg.St.next(sd) == Lg.St.next(st) : U32},
  +hsd: {Nat.is_le(Me.Stat(sd), Me.Stat(st)) == True{} : Bool},
  +sd2: Cr.Cir.State,
  +hw: {Lg.Reg(sd2, Mc.R.wok()) == Some{4} : Maybe<&2, U32>},
  +L2: List<&2, U32>,
  +hkp: {R.Same(sd, sd2, [Mc.R.wok(), Mc.R.n()]) && I.ImgOK.agree(x, Lg.St.cells(sd), Lg.St.cells(sd2)) && Nat.is_le(R.Stat(sd2), R.Stat(sd)) == True{} : Bool},
  +hhw: {R.Hw(sd, sd2, Hp.Cx.fi(x), cap) == True{} : Bool},
  +hlN: {Nat.is_le(List.length(&2, U32, L2), N) == True{} : Bool},
  +hbud: {Nat.is_le(cr.BailX(x, st, s0, q, g, a, cap, N), b) == True{} : Bool},
  +lt_w: {Nat.is_lt(Mc.R.wargs(), Lg.St.nregs(sd2)) == True{} : Bool},
  +sc: Cr.Cir.State, +Lc: List<&2, U32>, +wa: U32,
  +hHc: {Hp.H(x, sc, Lc, [], fs, [Hp.Ch{wa, Mv.Disp.ags(A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]))}]) == True{} : Bool},
  +hlc: {Nat.is_le(List.length(&2, U32, Lc), Nat.add(n, List.length(&2, U32, L2))) == True{} : Bool},
  +hrwa: {Lg.Reg(sc, Mc.R.wargs()) == Some{wa} : Maybe<&2, U32>},
  +hsame: {R.Same(Lg.St.set(sd2, Mc.R.wargs(), 0), sc, cr.bW()) == True{} : Bool},
  +hhwc: {R.Hw(Lg.St.set(sd2, Mc.R.wargs(), 0), sc, Hp.Cx.fi(x), Nat.add(n, List.length(&2, U32, L2))) == True{} : Bool},
  +hstatc: {Nat.is_le(Me.Stat(sc), Me.Stat(Lg.St.set(sd2, Mc.R.wargs(), 0))) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), cr.bneed(), sc, b, cr.DoneC(x, st, s0, cr.BailCap(x, st, s0, q, g, a, cap, N)), Mv.HaltM(x, s0)):
  +funcs = R.Funcs(extra)
  +ds = Hp.Cx.ds(x)
  +sa = Lg.St.set(sd2, Mc.R.wargs(), 0)
  +sz = Pg.Term.size(Bk.Term.App{q, g, a})
  +KK = cr.BailK(x, q, g, a, N)
  +cap2 = cr.BailCap(x, st, s0, q, g, a, cap, N)
  +nl = Nat.add(n, List.length(&2, U32, L2))
  +fi = Hp.Cx.fi(x)
  +SA = R.Same(sd, sd2, [Mc.R.wok(), Mc.R.n()])
  +AG = I.ImgOK.agree(x, Lg.St.cells(sd), Lg.St.cells(sd2))
  +hsame12 = K.bool.and_l(SA, AG, K.bool.and_l(SA && AG, Nat.is_le(R.Stat(sd2), R.Stat(sd)), hkp))
  +hst2 = K.bool.and_r(SA && AG, Nat.is_le(R.Stat(sd2), R.Stat(sd)), hkp)
  +hwok_a = Equal.trans(Maybe<&2, U32>, Lg.Reg(sa, Mc.R.wok()), Lg.Reg(sd2, Mc.R.wok()), Some{4}, MvC.cl.reg_set_ne(sd2, Mc.R.wargs(), 0, Mc.R.wok(), lt_w, {==}), hw)
  +hwok_c = cr.bsreg(sa, sc, Mc.R.wok(), 4, hsame, {==}, hwok_a)
  +ecwt = MvC.cl.tm_ref_f2(U32.to_nat(Lg.St.next(sd)), x, Lg.St.cells(sd), crc, k, hr)
  +fd = Hp.Fd(2n, Lg.St.cells(sd), crc)
  +hwt_sd2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(sd2, Mc.R.wt()), Lg.Reg(sd, Mc.R.wt()), Some{fd}, MvC.cl.same_reg(sd, sd2, [Mc.R.wok(), Mc.R.n()], Mc.R.wt(), hsame12, {==}), hrwt)
  +hwt_sa = Equal.trans(Maybe<&2, U32>, Lg.Reg(sa, Mc.R.wt()), Lg.Reg(sd2, Mc.R.wt()), Some{fd}, MvC.cl.reg_set_ne(sd2, Mc.R.wargs(), 0, Mc.R.wt(), lt_w, {==}), hwt_sd2)
  +hwt_sc = cr.bsreg(sa, sc, Mc.R.wt(), fd, hsame, {==}, hwt_sa)
  +hrwt_c = Equal.trans(Maybe<&2, U32>, Lg.Reg(sc, Mc.R.wt()), Some{fd}, Some{Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), k)}, hwt_sc,
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, fd, Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), k), ecwt))
  +efc = Equal.trans(U32, Lg.St.first(sc), Lg.St.first(sa), Lg.St.first(st), MvC.cl.same_first(sa, sc, cr.bW(), hsame),
    Equal.trans(U32, Lg.St.first(sa), Lg.St.first(sd2), Lg.St.first(st), MvC.cl.st_first_set(sd2, Mc.R.wargs(), 0),
      Equal.trans(U32, Lg.St.first(sd2), Lg.St.first(sd), Lg.St.first(st), MvC.cl.same_first(sd, sd2, [Mc.R.wok(), Mc.R.n()], hsame12), efd)))
  +hsa_st = {(%Equal.sym(Nat, Me.Stat(sa), Me.Stat(sd2), MvC.cl.st_stat_set(sd2, Mc.R.wargs(), 0)) : {Nat.is_le(_, Me.Stat(sd2)) == True{} : Bool};
    MvC.cl.le_refl(Me.Stat(sd2))) : {Nat.is_le(Me.Stat(sa), Me.Stat(sd2)) == True{} : Bool}}
  +hstat = MvC.cl.le_trans(Me.Stat(sc), Me.Stat(sa), Me.Stat(st), hstatc,
    MvC.cl.le_trans(Me.Stat(sa), Me.Stat(sd2), Me.Stat(st), hsa_st, MvC.cl.le_trans(Me.Stat(sd2), Me.Stat(sd), Me.Stat(st), hst2, hsd)))
  +hnl = cr.nl_le(n, List.length(&2, U32, L2), N, sz, N.toLe(List.length(&2, U32, L2), N, hlN), hn)
  +hlc_N = N.le_trans(List.length(&2, U32, Lc), nl, Nat.add(N, sz), N.toLe(List.length(&2, U32, Lc), nl, hlc), hnl)
  +hBC = MvC.cl.le_trans(nl, KK, cap2,
    MvC.cl.fromT(Nat.is_le(nl, KK), cr.b_le(x, q, g, a, N, n, List.length(&2, U32, L2), N.toLe(List.length(&2, U32, L2), N, hlN), hn)),
    MvC.cl.le_max_r(cap, KK))
  +h1 = MvC.cl.hw_of_eq_next(st, sd, fi, cap, end)
  +h12 = MvC.cl.hw_trans(st, sd, sd2, fi, cap, cap, cap, h1, hhw, MvC.cl.le_refl(cap), MvC.cl.le_refl(cap))
  +h13 = MvC.cl.hw_trans(st, sd2, sa, fi, cap, cap, cap, h12, MvC.cl.hw_of_eq_next(sd2, sa, fi, cap, Lg.next.set(sd2, Mc.R.wargs(), 0)), MvC.cl.le_refl(cap), MvC.cl.le_refl(cap))
  +hhwf = MvC.cl.hw_trans(st, sa, sc, fi, cap, nl, cap2, h13, hhwc, MvC.cl.le_max_l(cap, KK), hBC)
  MvC.cl.tot_seq_nop(funcs, cr.bneed_if(), sc, b, cr.DoneC(x, st, s0, cap2), Mv.HaltM(x, s0),
    cr.bfin.go(El.Book.get(ds, k), extra, x, st, s0, q, g, a, fs, k, cap, N, b, sc, Lc, wa, {==}, ok, emove0, emr, hbl, ef1,
      hHc, hlc_N, hwok_c, hrwt_c, hrwa, efc, hhwf, hstat, hbud))

# a register other than wargs, wok and n, after wargs := 0, as at sd
def cr.bmreg(+x: Hp.Cx, +sd: Cr.Cir.State, +sd2: Cr.Cir.State, +L2: List<&2, U32>, +rts: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +hH: {Hp.H(x, sd2, L2, rts, fs, []) == True{} : Bool},
  +hsame12: {R.Same(sd, sd2, [Mc.R.wok(), Mc.R.n()]) == True{} : Bool},
  +r: Nat, +hn1: {Nat.is_eq(Mc.R.wargs(), r) == False{} : Bool}, +hn2: {K.Has([Mc.R.wok(), Mc.R.n()], r) == False{} : Bool},
  +hlr: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool}) ->
  {Lg.Reg(Lg.St.set(sd2, Mc.R.wargs(), 0), r) == Some{Lg.St.reg(sd, r)} : Maybe<&2, U32>}:
  +hfix2 = MvC.cl.h_fix(x, sd2, L2, rts, fs, [], hH)
  +lt_w = MvC.cl.reg_lt(x, sd2, Mc.R.wargs(), hfix2, {==})
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(sd2, Mc.R.wargs(), 0), r), Lg.Reg(sd2, r), Some{Lg.St.reg(sd, r)}, MvC.cl.reg_set_ne(sd2, Mc.R.wargs(), 0, r, lt_w, hn1),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(sd2, r), Some{Lg.St.reg(sd2, r)}, Some{Lg.St.reg(sd, r)},
      MvC.cl.reg_get_some(sd2, r, MvC.cl.reg_lt(x, sd2, r, hfix2, hlr)),
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Some{Maybe.default(&2, U32, z, 0)}, Lg.Reg(sd2, r), Lg.Reg(sd, r),
        MvC.cl.same_reg(sd, sd2, [Mc.R.wok(), Mc.R.n()], r, hsame12, hn2))))

# the BAILOUT arm, given the rebuild rbk of the arguments of g
def cr.bmid(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +k: List<&2, Word(8n)>, +cap: Nat, +N: Nat, +b: Nat, +n: Nat,
  +hn: N.Le(n, Pg.Term.size(Bk.Term.App{q, g, a})),
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +emr: {A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) == A.AM.body(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), k), A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]),
    A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs) : A.AO},
  hbl: Mv.Disp.bail(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), k), Mv.Disp.ags(A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}])),
    A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)),
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +sd: Cr.Cir.State, +crc: U32,
  +hr: {Hp.V.at(x, sd, crc, 0n) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>},
  +hrwt: {Lg.Reg(sd, Mc.R.wt()) == Some{Hp.Fd(2n, Lg.St.cells(sd), crc)} : Maybe<&2, U32>},
  +hrcd: {Lg.Reg(sd, Mc.R.cd()) == Some{Mv.Disp.cd(g, 1)} : Maybe<&2, U32>},
  +hrck: {Lg.Reg(sd, Mc.R.ck()) == Some{Mv.Disp.ck(g, cr.ck0(q))} : Maybe<&2, U32>},
  +efd: {Lg.St.first(sd) == Lg.St.first(st) : U32},
  +end: {Lg.St.next(sd) == Lg.St.next(st) : U32},
  +hsd: {Nat.is_le(Me.Stat(sd), Me.Stat(st)) == True{} : Bool},
  +sd2: Cr.Cir.State,
  +hw: {Lg.Reg(sd2, Mc.R.wok()) == Some{4} : Maybe<&2, U32>},
  +L2: List<&2, U32>,
  +hH: {Hp.H(x, sd2, L2, Mv.Disp.rts(sd, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]), 0n), fs, []) == True{} : Bool},
  +hkp: {R.Same(sd, sd2, [Mc.R.wok(), Mc.R.n()]) && I.ImgOK.agree(x, Lg.St.cells(sd), Lg.St.cells(sd2)) && Nat.is_le(R.Stat(sd2), R.Stat(sd)) == True{} : Bool},
  +hhw: {R.Hw(sd, sd2, Hp.Cx.fi(x), cap) == True{} : Bool},
  +hlN: {Nat.is_le(List.length(&2, U32, L2), N) == True{} : Bool},
  +hbud: {Nat.is_le(cr.BailX(x, st, s0, q, g, a, cap, N), b) == True{} : Bool},
  rbk: @+sa: Cr.Cir.State ->
    @+hHa: {Hp.H(x, sa, L2, Mv.Disp.rts(sd, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]), 0n), fs, [Hp.Ch{0, []}]) == True{} : Bool} ->
    @+hr_cs: {Lg.Reg(sa, Mc.R.cs()) == Some{Lg.St.reg(sd, Mc.R.cs())} : Maybe<&2, U32>} ->
    @+hr_csrc: {Lg.Reg(sa, Mc.R.csrc()) == Some{Lg.St.reg(sd, Mc.R.csrc())} : Maybe<&2, U32>} ->
    @+hr_cnew: {Lg.Reg(sa, Mc.R.cnew()) == Some{Lg.St.reg(sd, Mc.R.cnew())} : Maybe<&2, U32>} ->
    @+hr_cj: {Lg.Reg(sa, Mc.R.cj()) == Some{Lg.St.reg(sd, Mc.R.cj())} : Maybe<&2, U32>} ->
    @+hrck_a: {Lg.Reg(sa, Mc.R.ck()) == Some{Mv.Disp.ck(g, cr.ck0(q))} : Maybe<&2, U32>} ->
    @+hrcd_a: {Lg.Reg(sa, Mc.R.cd()) == Some{Mv.Disp.cd(g, 1)} : Maybe<&2, U32>} ->
    @+hrwa_a: {Lg.Reg(sa, Mc.R.wargs()) == Some{0} : Maybe<&2, U32>} ->
    @+hbud_a: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), Nat.add(n, List.length(&2, U32, L2))), b) == True{} : Bool} ->
    @fin: cr.FinK(extra, x, fs, Mv.Disp.ags(A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}])), L2, n, sa, b, cr.bneed(),
      cr.DoneC(x, st, s0, cr.BailCap(x, st, s0, q, g, a, cap, N)), Mv.HaltM(x, s0)) ->
    Lg.Tot.with(R.Funcs(extra), cr.rbs4(cr.bneed()), sa, b, cr.DoneC(x, st, s0, cr.BailCap(x, st, s0, q, g, a, cap, N)), Mv.HaltM(x, s0))) ->
  cr.BGoal(extra, x, st, s0, q, g, a, cap, N, b, sd2):
  +funcs = R.Funcs(extra)
  +rts = Mv.Disp.rts(sd, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]), 0n)
  +KK = cr.BailK(x, q, g, a, N)
  +hfix2 = MvC.cl.h_fix(x, sd2, L2, rts, fs, [], hH)
  +lt_w = MvC.cl.reg_lt(x, sd2, Mc.R.wargs(), hfix2, {==})
  +sa = Lg.St.set(sd2, Mc.R.wargs(), 0)
  +hHa0 = Hp.h.set(x, sd2, L2, rts, fs, [], Mc.R.wargs(), 0, hH, {==})
  +hHa = MvC.cl.h_add_empty_ch(x, sa, L2, rts, fs, [], hHa0)
  +SA = R.Same(sd, sd2, [Mc.R.wok(), Mc.R.n()])
  +AG = I.ImgOK.agree(x, Lg.St.cells(sd), Lg.St.cells(sd2))
  +hsame12 = K.bool.and_l(SA, AG, K.bool.and_l(SA && AG, Nat.is_le(R.Stat(sd2), R.Stat(sd)), hkp))
  +hrck_a = Equal.trans(Maybe<&2, U32>, Lg.Reg(sa, Mc.R.ck()), Lg.Reg(sd2, Mc.R.ck()), Some{Mv.Disp.ck(g, cr.ck0(q))},
    MvC.cl.reg_set_ne(sd2, Mc.R.wargs(), 0, Mc.R.ck(), lt_w, {==}),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(sd2, Mc.R.ck()), Lg.Reg(sd, Mc.R.ck()), Some{Mv.Disp.ck(g, cr.ck0(q))},
      MvC.cl.same_reg(sd, sd2, [Mc.R.wok(), Mc.R.n()], Mc.R.ck(), hsame12, {==}), hrck))
  +hrcd_a = Equal.trans(Maybe<&2, U32>, Lg.Reg(sa, Mc.R.cd()), Lg.Reg(sd2, Mc.R.cd()), Some{Mv.Disp.cd(g, 1)},
    MvC.cl.reg_set_ne(sd2, Mc.R.wargs(), 0, Mc.R.cd(), lt_w, {==}),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(sd2, Mc.R.cd()), Lg.Reg(sd, Mc.R.cd()), Some{Mv.Disp.cd(g, 1)},
      MvC.cl.same_reg(sd, sd2, [Mc.R.wok(), Mc.R.n()], Mc.R.cd(), hsame12, {==}), hrcd))
  +hrwa_a = MvC.cl.reg_set_eq(sd2, Mc.R.wargs(), 0, lt_w)
  +bX = I.Cells.bytes(Hp.Cx.fi(x), KK)
  +bC = Mv.Budget.c(x, st, s0, cap)
  +hbudK = MvC.cl.le_trans(bX, Nat.max(bX, bC), b, MvC.cl.le_max_l(bX, bC),
    MvC.cl.le_trans(Nat.max(bX, bC), cr.BailX(x, st, s0, q, g, a, cap, N), b, MvC.cl.le_max_r(I.Cells.bytes(Hp.Cx.fi(x), cap), Nat.max(bX, bC)), hbud))
  +hbud_a = cr.bytes_le(x, Nat.add(n, List.length(&2, U32, L2)), KK, b,
    cr.b_le(x, q, g, a, N, n, List.length(&2, U32, L2), N.toLe(List.length(&2, U32, L2), N, hlN), hn), hbudK)
  tr = rbk(sa, hHa,
    cr.bmreg(x, sd, sd2, L2, rts, fs, hH, hsame12, Mc.R.cs(), {==}, {==}, {==}), cr.bmreg(x, sd, sd2, L2, rts, fs, hH, hsame12, Mc.R.csrc(), {==}, {==}, {==}), cr.bmreg(x, sd, sd2, L2, rts, fs, hH, hsame12, Mc.R.cnew(), {==}, {==}, {==}), cr.bmreg(x, sd, sd2, L2, rts, fs, hH, hsame12, Mc.R.cj(), {==}, {==}, {==}),
    hrck_a, hrcd_a, hrwa_a, hbud_a,
    +sc => +Lc => +wa => +hHc => +hlc => +hrwa => +hsame => +hhwc => +hstatc =>
      cr.bpost(extra, x, st, s0, q, g, a, fs, k, cap, N, b, n, hn, ok, emove0, emr, hbl, ef1, sd, crc, hr, hrwt, efd, end, hsd,
        sd2, hw, L2, hkp, hhw, hlN, hbud, lt_w, sc, Lc, wa, hHc, hlc, hrwa, hsame, hhwc, hstatc))
  %Equal.sym(Cr.Cir.Stmt, cr.sw_bail(), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wargs(), Mc.M.c(0)), cr.rbs4(cr.bneed())}, cr.sw_bail_eq()) :
    Lg.Tot.with(funcs, _, sd2, b, cr.DoneC(x, st, s0, cr.BailCap(x, st, s0, q, g, a, cap, N)), Mv.HaltM(x, s0))
  MvC.cl.tot_seq_set(funcs, Mc.R.wargs(), Mc.M.c(0), cr.rbs4(cr.bneed()), sd2, b, cr.DoneC(x, st, s0, cr.BailCap(x, st, s0, q, g, a, cap, N)), Mv.HaltM(x, s0), 0, {==}, lt_w, tr)

# arm 4 (BAILOUT): the arguments rebuilt, then M.call
def cr.sw_b(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cap: Nat, +b: Nat,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +sd: Cr.Cir.State, +L: List<&2, U32>, +k: List<&2, Word(8n)>, +crc: U32,
  +eh: {El.Term.head(g) == Bk.Term.Ref{k} : Bk.Term},
  +hr: {Hp.V.at(x, sd, crc, 0n) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>},
  +hrwt: {Lg.Reg(sd, Mc.R.wt()) == Some{Hp.Fd(2n, Lg.St.cells(sd), crc)} : Maybe<&2, U32>},
  +hrcd: {Lg.Reg(sd, Mc.R.cd()) == Some{Mv.Disp.cd(g, 1)} : Maybe<&2, U32>},
  +hrck: {Lg.Reg(sd, Mc.R.ck()) == Some{Mv.Disp.ck(g, cr.ck0(q))} : Maybe<&2, U32>},
  +hdat: {Mv.Disp.at(x, sd, L, fs, q, g, a, Hp.Fd(3n, Lg.St.cells(sd), crc)) == True{} : Bool},
  +efd: {Lg.St.first(sd) == Lg.St.first(st) : U32},
  +end: {Lg.St.next(sd) == Lg.St.next(st) : U32},
  +hsd: {Nat.is_le(Me.Stat(sd), Me.Stat(st)) == True{} : Bool},
  +sd2: Cr.Cir.State,
  +hw: {Lg.Reg(sd2, Mc.R.wok()) == Some{4} : Maybe<&2, U32>},
  +L2: List<&2, U32>,
  +hH: {Hp.H(x, sd2, L2, Mv.Disp.rts(sd, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]), 0n), fs, []) == True{} : Bool},
  +hkp: {R.Same(sd, sd2, [Mc.R.wok(), Mc.R.n()]) && I.ImgOK.agree(x, Lg.St.cells(sd), Lg.St.cells(sd2)) && Nat.is_le(R.Stat(sd2), R.Stat(sd)) == True{} : Bool},
  +hl2: {Nat.is_le(List.length(&2, U32, L2), cap) == True{} : Bool},
  +hhw: {R.Hw(sd, sd2, Hp.Cx.fi(x), cap) == True{} : Bool},
  hbl: Mv.Disp.bail(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), k), Mv.Disp.ags(A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}])),
    A.AS{True{}, Bk.Term.App{q, g, a}, fs}, fs, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)),
  +N: Nat,
  +hlN: {Nat.is_le(List.length(&2, U32, L2), N) == True{} : Bool},
  +hbud: {Nat.is_le(cr.BailX(x, st, s0, q, g, a, cap, N), b) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), cr.sw_bail(), sd2, b, cr.DoneC(x, st, s0, cr.BailCap(x, st, s0, q, g, a, cap, N)), Mv.HaltM(x, s0)):
  match g:
    case Bk.Term.Ref{+kk}:
      +ekk = {Equal.cong(Bk.Term, List<&2, Word(8n)>, z => cr.refk(z), Bk.Term.Ref{kk}, Bk.Term.Ref{k}, eh) : {kk == k : List<&2, Word(8n)>}}
      +emr = {(%ekk : {A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{kk}, a, fs) == A.AM.body(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), _), A.AM.args(Bk.Term.Ref{kk}, [A.Ag{q, El.Quan.live(q), a}]), A.AS{True{}, Bk.Term.App{q, Bk.Term.Ref{kk}, a}, fs}, fs) : A.AO}; {==}) :
        {A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{kk}, a, fs) == A.AM.body(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), k), A.AM.args(Bk.Term.Ref{kk}, [A.Ag{q, El.Quan.live(q), a}]), A.AS{True{}, Bk.Term.App{q, Bk.Term.Ref{kk}, a}, fs}, fs) : A.AO}}
      cr.bmid(extra, x, st, s0, q, Bk.Term.Ref{kk}, a, fs, k, cap, N, b, 1n, N.toLe(1n, Pg.Term.size(Bk.Term.App{q, Bk.Term.Ref{kk}, a}), {==}), ok, emove0, emr, hbl, ef1,
        sd, crc, hr, hrwt, hrcd, hrck, efd, end, hsd, sd2, hw, L2, hH, hkp, hhw, hlN, hbud,
        +sa => +hHa => +hr_cs => +hr_csrc => +hr_cnew => +hr_cj => +hrck_a => +hrcd_a => +hrwa_a => +hbud_a => fin =>
          cr.rb1(extra, x, sa, L2, fs, q, a, Lg.St.reg(sd, Mc.R.cs()), Mv.Disp.ck(Bk.Term.Ref{kk}, cr.ck0(q)), Mv.Disp.cd(Bk.Term.Ref{kk}, 1), b, cr.bneed(),
            cr.DoneC(x, st, s0, cr.BailCap(x, st, s0, q, Bk.Term.Ref{kk}, a, cap, N)), Mv.HaltM(x, s0), hHa,
            hr_cs, hrck_a, hrcd_a, hrwa_a,
            Equal.trans(U32, Cr.Cir.op.eval(Cr.Cir.Op.and{}, Mv.Disp.ck(Bk.Term.Ref{kk}, cr.ck0(q)), 1), Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), Mc.Img.quan(Mv.Disp.q(q)), cr.bit1_0(U32.is_ne(Mc.Img.quan(q), 0)), cr.qbit(q)),
            {==}, {==}, {==}, hbud_a, fin))
    case Bk.Term.App{+r1, +g1, +y1}:
      match g1:
        case Bk.Term.Ref{+kk}:
          +ekk = {Equal.cong(Bk.Term, List<&2, Word(8n)>, z => cr.refk(z), Bk.Term.Ref{kk}, Bk.Term.Ref{k}, eh) : {kk == k : List<&2, Word(8n)>}}
          +emr = {(%ekk : {A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.App{r1, Bk.Term.Ref{kk}, y1}, a, fs) == A.AM.body(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), _), A.AM.args(Bk.Term.App{r1, Bk.Term.Ref{kk}, y1}, [A.Ag{q, El.Quan.live(q), a}]), A.AS{True{}, Bk.Term.App{q, Bk.Term.App{r1, Bk.Term.Ref{kk}, y1}, a}, fs}, fs) : A.AO}; {==}) :
            {A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.App{r1, Bk.Term.Ref{kk}, y1}, a, fs) == A.AM.body(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), k), A.AM.args(Bk.Term.App{r1, Bk.Term.Ref{kk}, y1}, [A.Ag{q, El.Quan.live(q), a}]), A.AS{True{}, Bk.Term.App{q, Bk.Term.App{r1, Bk.Term.Ref{kk}, y1}, a}, fs}, fs) : A.AO}}
          cr.bmid(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.Ref{kk}, y1}, a, fs, k, cap, N, b, 2n, N.toLe(2n, Pg.Term.size(Bk.Term.App{q, Bk.Term.App{r1, Bk.Term.Ref{kk}, y1}, a}), {==}), ok, emove0, emr, hbl, ef1,
            sd, crc, hr, hrwt, hrcd, hrck, efd, end, hsd, sd2, hw, L2, hH, hkp, hhw, hlN, hbud,
            +sa => +hHa => +hr_cs => +hr_csrc => +hr_cnew => +hr_cj => +hrck_a => +hrcd_a => +hrwa_a => +hbud_a => fin =>
              cr.rb2(extra, x, sa, L2, fs, r1, q, y1, a, Lg.St.reg(sd, Mc.R.cs()), Lg.St.reg(sd, Mc.R.csrc()), Mv.Disp.ck(Bk.Term.App{r1, Bk.Term.Ref{kk}, y1}, cr.ck0(q)), Mv.Disp.cd(Bk.Term.App{r1, Bk.Term.Ref{kk}, y1}, 1), b, cr.bneed(),
                cr.DoneC(x, st, s0, cr.BailCap(x, st, s0, q, Bk.Term.App{r1, Bk.Term.Ref{kk}, y1}, a, cap, N)), Mv.HaltM(x, s0), hHa,
                hr_cs, hr_csrc, hrck_a, hrcd_a, hrwa_a,
                Equal.trans(U32, Cr.Cir.op.eval(Cr.Cir.Op.and{}, Mv.Disp.ck(Bk.Term.App{r1, Bk.Term.Ref{kk}, y1}, cr.ck0(q)), 1), Bool.to_u32(U32.is_ne(Mc.Img.quan(r1), 0)), Mc.Img.quan(Mv.Disp.q(r1)), cr.bit2_0(U32.is_ne(Mc.Img.quan(r1), 0), U32.is_ne(Mc.Img.quan(q), 0)), cr.qbit(r1)), Equal.trans(U32, Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, Mv.Disp.ck(Bk.Term.App{r1, Bk.Term.Ref{kk}, y1}, cr.ck0(q)), 1), 1), Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), Mc.Img.quan(Mv.Disp.q(q)), cr.bit2_1(U32.is_ne(Mc.Img.quan(r1), 0), U32.is_ne(Mc.Img.quan(q), 0)), cr.qbit(q)),
                {==}, {==}, {==}, hbud_a, fin))
        case Bk.Term.App{+r2, +g2, +y2}:
          match g2:
            case Bk.Term.Ref{+kk}:
              +ekk = {Equal.cong(Bk.Term, List<&2, Word(8n)>, z => cr.refk(z), Bk.Term.Ref{kk}, Bk.Term.Ref{k}, eh) : {kk == k : List<&2, Word(8n)>}}
              +emr = {(%ekk : {A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Ref{kk}, y2}, y1}, a, fs) == A.AM.body(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), _), A.AM.args(Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Ref{kk}, y2}, y1}, [A.Ag{q, El.Quan.live(q), a}]), A.AS{True{}, Bk.Term.App{q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Ref{kk}, y2}, y1}, a}, fs}, fs) : A.AO}; {==}) :
                {A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Ref{kk}, y2}, y1}, a, fs) == A.AM.body(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), k), A.AM.args(Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Ref{kk}, y2}, y1}, [A.Ag{q, El.Quan.live(q), a}]), A.AS{True{}, Bk.Term.App{q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Ref{kk}, y2}, y1}, a}, fs}, fs) : A.AO}}
              cr.bmid(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Ref{kk}, y2}, y1}, a, fs, k, cap, N, b, 3n, N.toLe(3n, Pg.Term.size(Bk.Term.App{q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Ref{kk}, y2}, y1}, a}), {==}), ok, emove0, emr, hbl, ef1,
                sd, crc, hr, hrwt, hrcd, hrck, efd, end, hsd, sd2, hw, L2, hH, hkp, hhw, hlN, hbud,
                +sa => +hHa => +hr_cs => +hr_csrc => +hr_cnew => +hr_cj => +hrck_a => +hrcd_a => +hrwa_a => +hbud_a => fin =>
                  cr.rb3(extra, x, sa, L2, fs, r2, r1, q, y2, y1, a, Lg.St.reg(sd, Mc.R.cs()), Lg.St.reg(sd, Mc.R.csrc()), Lg.St.reg(sd, Mc.R.cnew()), Mv.Disp.ck(Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Ref{kk}, y2}, y1}, cr.ck0(q)), Mv.Disp.cd(Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Ref{kk}, y2}, y1}, 1), b, cr.bneed(),
                    cr.DoneC(x, st, s0, cr.BailCap(x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Ref{kk}, y2}, y1}, a, cap, N)), Mv.HaltM(x, s0), hHa,
                    hr_cs, hr_csrc, hr_cnew, hrck_a, hrcd_a, hrwa_a,
                    Equal.trans(U32, Cr.Cir.op.eval(Cr.Cir.Op.and{}, Mv.Disp.ck(Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Ref{kk}, y2}, y1}, cr.ck0(q)), 1), Bool.to_u32(U32.is_ne(Mc.Img.quan(r2), 0)), Mc.Img.quan(Mv.Disp.q(r2)), cr.bit3_0(U32.is_ne(Mc.Img.quan(r2), 0), U32.is_ne(Mc.Img.quan(r1), 0), U32.is_ne(Mc.Img.quan(q), 0)), cr.qbit(r2)), Equal.trans(U32, Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, Mv.Disp.ck(Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Ref{kk}, y2}, y1}, cr.ck0(q)), 1), 1), Bool.to_u32(U32.is_ne(Mc.Img.quan(r1), 0)), Mc.Img.quan(Mv.Disp.q(r1)), cr.bit3_1(U32.is_ne(Mc.Img.quan(r2), 0), U32.is_ne(Mc.Img.quan(r1), 0), U32.is_ne(Mc.Img.quan(q), 0)), cr.qbit(r1)), Equal.trans(U32, Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, Mv.Disp.ck(Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Ref{kk}, y2}, y1}, cr.ck0(q)), 2), 1), Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), Mc.Img.quan(Mv.Disp.q(q)), cr.bit3_2(U32.is_ne(Mc.Img.quan(r2), 0), U32.is_ne(Mc.Img.quan(r1), 0), U32.is_ne(Mc.Img.quan(q), 0)), cr.qbit(q)),
                    {==}, {==}, {==}, hbud_a, fin))
            case Bk.Term.App{+r3, +g3, +y3}:
              match g3:
                case Bk.Term.Ref{+kk}:
                  +ekk = {Equal.cong(Bk.Term, List<&2, Word(8n)>, z => cr.refk(z), Bk.Term.Ref{kk}, Bk.Term.Ref{k}, eh) : {kk == k : List<&2, Word(8n)>}}
                  +emr = {(%ekk : {A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Ref{kk}, y3}, y2}, y1}, a, fs) == A.AM.body(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), _), A.AM.args(Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Ref{kk}, y3}, y2}, y1}, [A.Ag{q, El.Quan.live(q), a}]), A.AS{True{}, Bk.Term.App{q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Ref{kk}, y3}, y2}, y1}, a}, fs}, fs) : A.AO}; {==}) :
                    {A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Ref{kk}, y3}, y2}, y1}, a, fs) == A.AM.body(Hp.Cx.ds(x), El.Book.get(Hp.Cx.ds(x), k), A.AM.args(Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Ref{kk}, y3}, y2}, y1}, [A.Ag{q, El.Quan.live(q), a}]), A.AS{True{}, Bk.Term.App{q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Ref{kk}, y3}, y2}, y1}, a}, fs}, fs) : A.AO}}
                  cr.bmid(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Ref{kk}, y3}, y2}, y1}, a, fs, k, cap, N, b, 4n, N.toLe(4n, Pg.Term.size(Bk.Term.App{q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Ref{kk}, y3}, y2}, y1}, a}), {==}), ok, emove0, emr, hbl, ef1,
                    sd, crc, hr, hrwt, hrcd, hrck, efd, end, hsd, sd2, hw, L2, hH, hkp, hhw, hlN, hbud,
                    +sa => +hHa => +hr_cs => +hr_csrc => +hr_cnew => +hr_cj => +hrck_a => +hrcd_a => +hrwa_a => +hbud_a => fin =>
                      cr.rb4(extra, x, sa, L2, fs, r3, r2, r1, q, y3, y2, y1, a, Lg.St.reg(sd, Mc.R.cs()), Lg.St.reg(sd, Mc.R.csrc()), Lg.St.reg(sd, Mc.R.cnew()), Lg.St.reg(sd, Mc.R.cj()), Mv.Disp.ck(Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Ref{kk}, y3}, y2}, y1}, cr.ck0(q)), Mv.Disp.cd(Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Ref{kk}, y3}, y2}, y1}, 1), b, cr.bneed(),
                        cr.DoneC(x, st, s0, cr.BailCap(x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Ref{kk}, y3}, y2}, y1}, a, cap, N)), Mv.HaltM(x, s0), hHa,
                        hr_cs, hr_csrc, hr_cnew, hr_cj, hrck_a, hrcd_a, hrwa_a,
                        Equal.trans(U32, Cr.Cir.op.eval(Cr.Cir.Op.and{}, Mv.Disp.ck(Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Ref{kk}, y3}, y2}, y1}, cr.ck0(q)), 1), Bool.to_u32(U32.is_ne(Mc.Img.quan(r3), 0)), Mc.Img.quan(Mv.Disp.q(r3)), cr.bit4_0(U32.is_ne(Mc.Img.quan(r3), 0), U32.is_ne(Mc.Img.quan(r2), 0), U32.is_ne(Mc.Img.quan(r1), 0), U32.is_ne(Mc.Img.quan(q), 0)), cr.qbit(r3)), Equal.trans(U32, Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, Mv.Disp.ck(Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Ref{kk}, y3}, y2}, y1}, cr.ck0(q)), 1), 1), Bool.to_u32(U32.is_ne(Mc.Img.quan(r2), 0)), Mc.Img.quan(Mv.Disp.q(r2)), cr.bit4_1(U32.is_ne(Mc.Img.quan(r3), 0), U32.is_ne(Mc.Img.quan(r2), 0), U32.is_ne(Mc.Img.quan(r1), 0), U32.is_ne(Mc.Img.quan(q), 0)), cr.qbit(r2)), Equal.trans(U32, Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, Mv.Disp.ck(Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Ref{kk}, y3}, y2}, y1}, cr.ck0(q)), 2), 1), Bool.to_u32(U32.is_ne(Mc.Img.quan(r1), 0)), Mc.Img.quan(Mv.Disp.q(r1)), cr.bit4_2(U32.is_ne(Mc.Img.quan(r3), 0), U32.is_ne(Mc.Img.quan(r2), 0), U32.is_ne(Mc.Img.quan(r1), 0), U32.is_ne(Mc.Img.quan(q), 0)), cr.qbit(r1)), Equal.trans(U32, Cr.Cir.op.eval(Cr.Cir.Op.and{}, Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, Mv.Disp.ck(Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Ref{kk}, y3}, y2}, y1}, cr.ck0(q)), 3), 1), Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), Mc.Img.quan(Mv.Disp.q(q)), cr.bit4_3(U32.is_ne(Mc.Img.quan(r3), 0), U32.is_ne(Mc.Img.quan(r2), 0), U32.is_ne(Mc.Img.quan(r1), 0), U32.is_ne(Mc.Img.quan(q), 0)), cr.qbit(q)),
                        {==}, {==}, {==}, hbud_a, fin))
                case Bk.Term.App{+r4, +g4, +y4}:
                  +dl = cr.dat_len(x, sd, L, fs, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.App{r4, g4, y4}, y3}, y2}, y1}, a, Hp.Fd(3n, Lg.St.cells(sd), crc), hdat)
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.App{r4, g4, y4}, y3}, y2}, y1}, a, cap, N, b, sd2), N.not_succ_le(4n, N.le_trans(5n, List.length(&2, A.Ag, A.AM.args(g4, [A.Ag{r4, El.Quan.live(r4), y4}, A.Ag{r3, El.Quan.live(r3), y3}, A.Ag{r2, El.Quan.live(r2), y2}, A.Ag{r1, El.Quan.live(r1), y1}, A.Ag{q, El.Quan.live(q), a}])), 4n,
                    cr.args_ge(g4, [A.Ag{r4, El.Quan.live(r4), y4}, A.Ag{r3, El.Quan.live(r3), y3}, A.Ag{r2, El.Quan.live(r2), y2}, A.Ag{r1, El.Quan.live(r1), y1}, A.Ag{q, El.Quan.live(q), a}]), N.toLe(List.length(&2, A.Ag, A.AM.args(g4, [A.Ag{r4, El.Quan.live(r4), y4}, A.Ag{r3, El.Quan.live(r3), y3}, A.Ag{r2, El.Quan.live(r2), y2}, A.Ag{r1, El.Quan.live(r1), y1}, A.Ag{q, El.Quan.live(q), a}])), 4n, dl))))
                case Bk.Term.Var{+z0}:
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Var{z0}, y3}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Var{z0}, k, eh, {==}))
                case Bk.Term.Ann{+z0, +z1}:
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Ann{z0, z1}, y3}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Ann{z0, z1}, k, eh, {==}))
                case Bk.Term.Let{+z0, +z1, +z2}:
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Let{z0, z1, z2}, y3}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Let{z0, z1, z2}, k, eh, {==}))
                case Bk.Term.Typ{+z0}:
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Typ{z0}, y3}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Typ{z0}, k, eh, {==}))
                case Bk.Term.Min{+z0, +z1}:
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Min{z0, z1}, y3}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Min{z0, z1}, k, eh, {==}))
                case Bk.Term.All{+z0, +z1, +z2}:
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.All{z0, z1, z2}, y3}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.All{z0, z1, z2}, k, eh, {==}))
                case Bk.Term.Lam{+z0, +z1}:
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Lam{z0, z1}, y3}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Lam{z0, z1}, k, eh, {==}))
                case Bk.Term.Sig{+z0, +z1, +z2}:
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Sig{z0, z1, z2}, y3}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Sig{z0, z1, z2}, k, eh, {==}))
                case Bk.Term.Tup{+z0, +z1, +z2}:
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Tup{z0, z1, z2}, y3}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Tup{z0, z1, z2}, k, eh, {==}))
                case Bk.Term.Prj{+z0}:
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Prj{z0}, y3}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Prj{z0}, k, eh, {==}))
                case Bk.Term.Enu{+z0}:
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Enu{z0}, y3}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Enu{z0}, k, eh, {==}))
                case Bk.Term.Lab{+z0}:
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Lab{z0}, y3}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Lab{z0}, k, eh, {==}))
                case Bk.Term.Mat{+z0, +z1, +z2}:
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Mat{z0, z1, z2}, y3}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Mat{z0, z1, z2}, k, eh, {==}))
                case Bk.Term.Efq{}:
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Efq{}, y3}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Efq{}, k, eh, {==}))
                case Bk.Term.Eql{+z0, +z1, +z2}:
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Eql{z0, z1, z2}, y3}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Eql{z0, z1, z2}, k, eh, {==}))
                case Bk.Term.Rfl{}:
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Rfl{}, y3}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Rfl{}, k, eh, {==}))
                case Bk.Term.Rwt{+z0, +z1, +z2}:
                  Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.App{r3, Bk.Term.Rwt{z0, z1, z2}, y3}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Rwt{z0, z1, z2}, k, eh, {==}))
            case Bk.Term.Var{+z0}:
              Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Var{z0}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Var{z0}, k, eh, {==}))
            case Bk.Term.Ann{+z0, +z1}:
              Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Ann{z0, z1}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Ann{z0, z1}, k, eh, {==}))
            case Bk.Term.Let{+z0, +z1, +z2}:
              Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Let{z0, z1, z2}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Let{z0, z1, z2}, k, eh, {==}))
            case Bk.Term.Typ{+z0}:
              Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Typ{z0}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Typ{z0}, k, eh, {==}))
            case Bk.Term.Min{+z0, +z1}:
              Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Min{z0, z1}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Min{z0, z1}, k, eh, {==}))
            case Bk.Term.All{+z0, +z1, +z2}:
              Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.All{z0, z1, z2}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.All{z0, z1, z2}, k, eh, {==}))
            case Bk.Term.Lam{+z0, +z1}:
              Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Lam{z0, z1}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Lam{z0, z1}, k, eh, {==}))
            case Bk.Term.Sig{+z0, +z1, +z2}:
              Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Sig{z0, z1, z2}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Sig{z0, z1, z2}, k, eh, {==}))
            case Bk.Term.Tup{+z0, +z1, +z2}:
              Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Tup{z0, z1, z2}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Tup{z0, z1, z2}, k, eh, {==}))
            case Bk.Term.Prj{+z0}:
              Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Prj{z0}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Prj{z0}, k, eh, {==}))
            case Bk.Term.Enu{+z0}:
              Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Enu{z0}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Enu{z0}, k, eh, {==}))
            case Bk.Term.Lab{+z0}:
              Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Lab{z0}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Lab{z0}, k, eh, {==}))
            case Bk.Term.Mat{+z0, +z1, +z2}:
              Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Mat{z0, z1, z2}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Mat{z0, z1, z2}, k, eh, {==}))
            case Bk.Term.Efq{}:
              Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Efq{}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Efq{}, k, eh, {==}))
            case Bk.Term.Eql{+z0, +z1, +z2}:
              Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Eql{z0, z1, z2}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Eql{z0, z1, z2}, k, eh, {==}))
            case Bk.Term.Rfl{}:
              Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Rfl{}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Rfl{}, k, eh, {==}))
            case Bk.Term.Rwt{+z0, +z1, +z2}:
              Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.App{r2, Bk.Term.Rwt{z0, z1, z2}, y2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Rwt{z0, z1, z2}, k, eh, {==}))
        case Bk.Term.Var{+z0}:
          Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.Var{z0}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Var{z0}, k, eh, {==}))
        case Bk.Term.Ann{+z0, +z1}:
          Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.Ann{z0, z1}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Ann{z0, z1}, k, eh, {==}))
        case Bk.Term.Let{+z0, +z1, +z2}:
          Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.Let{z0, z1, z2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Let{z0, z1, z2}, k, eh, {==}))
        case Bk.Term.Typ{+z0}:
          Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.Typ{z0}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Typ{z0}, k, eh, {==}))
        case Bk.Term.Min{+z0, +z1}:
          Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.Min{z0, z1}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Min{z0, z1}, k, eh, {==}))
        case Bk.Term.All{+z0, +z1, +z2}:
          Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.All{z0, z1, z2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.All{z0, z1, z2}, k, eh, {==}))
        case Bk.Term.Lam{+z0, +z1}:
          Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.Lam{z0, z1}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Lam{z0, z1}, k, eh, {==}))
        case Bk.Term.Sig{+z0, +z1, +z2}:
          Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.Sig{z0, z1, z2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Sig{z0, z1, z2}, k, eh, {==}))
        case Bk.Term.Tup{+z0, +z1, +z2}:
          Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.Tup{z0, z1, z2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Tup{z0, z1, z2}, k, eh, {==}))
        case Bk.Term.Prj{+z0}:
          Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.Prj{z0}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Prj{z0}, k, eh, {==}))
        case Bk.Term.Enu{+z0}:
          Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.Enu{z0}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Enu{z0}, k, eh, {==}))
        case Bk.Term.Lab{+z0}:
          Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.Lab{z0}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Lab{z0}, k, eh, {==}))
        case Bk.Term.Mat{+z0, +z1, +z2}:
          Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.Mat{z0, z1, z2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Mat{z0, z1, z2}, k, eh, {==}))
        case Bk.Term.Efq{}:
          Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.Efq{}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Efq{}, k, eh, {==}))
        case Bk.Term.Eql{+z0, +z1, +z2}:
          Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.Eql{z0, z1, z2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Eql{z0, z1, z2}, k, eh, {==}))
        case Bk.Term.Rfl{}:
          Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.Rfl{}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Rfl{}, k, eh, {==}))
        case Bk.Term.Rwt{+z0, +z1, +z2}:
          Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.App{r1, Bk.Term.Rwt{z0, z1, z2}, y1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Rwt{z0, z1, z2}, k, eh, {==}))
    case Bk.Term.Var{+z0}:
      Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.Var{z0}, a, cap, N, b, sd2), cr.nref(Bk.Term.Var{z0}, k, eh, {==}))
    case Bk.Term.Ann{+z0, +z1}:
      Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.Ann{z0, z1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Ann{z0, z1}, k, eh, {==}))
    case Bk.Term.Let{+z0, +z1, +z2}:
      Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.Let{z0, z1, z2}, a, cap, N, b, sd2), cr.nref(Bk.Term.Let{z0, z1, z2}, k, eh, {==}))
    case Bk.Term.Typ{+z0}:
      Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.Typ{z0}, a, cap, N, b, sd2), cr.nref(Bk.Term.Typ{z0}, k, eh, {==}))
    case Bk.Term.Min{+z0, +z1}:
      Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.Min{z0, z1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Min{z0, z1}, k, eh, {==}))
    case Bk.Term.All{+z0, +z1, +z2}:
      Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.All{z0, z1, z2}, a, cap, N, b, sd2), cr.nref(Bk.Term.All{z0, z1, z2}, k, eh, {==}))
    case Bk.Term.Lam{+z0, +z1}:
      Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.Lam{z0, z1}, a, cap, N, b, sd2), cr.nref(Bk.Term.Lam{z0, z1}, k, eh, {==}))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.Sig{z0, z1, z2}, a, cap, N, b, sd2), cr.nref(Bk.Term.Sig{z0, z1, z2}, k, eh, {==}))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.Tup{z0, z1, z2}, a, cap, N, b, sd2), cr.nref(Bk.Term.Tup{z0, z1, z2}, k, eh, {==}))
    case Bk.Term.Prj{+z0}:
      Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.Prj{z0}, a, cap, N, b, sd2), cr.nref(Bk.Term.Prj{z0}, k, eh, {==}))
    case Bk.Term.Enu{+z0}:
      Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.Enu{z0}, a, cap, N, b, sd2), cr.nref(Bk.Term.Enu{z0}, k, eh, {==}))
    case Bk.Term.Lab{+z0}:
      Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.Lab{z0}, a, cap, N, b, sd2), cr.nref(Bk.Term.Lab{z0}, k, eh, {==}))
    case Bk.Term.Mat{+z0, +z1, +z2}:
      Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.Mat{z0, z1, z2}, a, cap, N, b, sd2), cr.nref(Bk.Term.Mat{z0, z1, z2}, k, eh, {==}))
    case Bk.Term.Efq{}:
      Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.Efq{}, a, cap, N, b, sd2), cr.nref(Bk.Term.Efq{}, k, eh, {==}))
    case Bk.Term.Eql{+z0, +z1, +z2}:
      Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.Eql{z0, z1, z2}, a, cap, N, b, sd2), cr.nref(Bk.Term.Eql{z0, z1, z2}, k, eh, {==}))
    case Bk.Term.Rfl{}:
      Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.Rfl{}, a, cap, N, b, sd2), cr.nref(Bk.Term.Rfl{}, k, eh, {==}))
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      Empty.absurd(cr.BGoal(extra, x, st, s0, q, Bk.Term.Rwt{z0, z1, z2}, a, cap, N, b, sd2), cr.nref(Bk.Term.Rwt{z0, z1, z2}, k, eh, {==}))

# NextMC at a cap c1 within c2's bound, at c2
def cr.nextmc_wk(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +c1: Nat, +c2: Nat, +y: Cr.Cir.State,
  +hle: {Nat.is_le(Nat.max(Nat.max(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s0)), c1),
    Nat.max(Nat.max(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s0)), c2)) == True{} : Bool},
  nx: Mv.NextMC(x, st, s0, c1)(y)) -> Mv.NextMC(x, st, s0, c2)(y):
  match nx:
    case Inl{p}:
      (+s2, p1) = p
      (om, hb0) = p1
      +hb : {R.MInv(x, y, s2) && Mv.Next.memc(x, st, s0, c1, y) == True{} : Bool} = hb0
      +C0 = Nat.max(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s0))
      +hm = K.bool.and_r(R.MInv(x, y, s2), Mv.Next.memc(x, st, s0, c1, y), hb)
      +hs = K.bool.and_l(Nat.is_le(Me.Stat(y), Me.Stat(st)), Nat.is_le(Me.Mem.cells(y), Nat.max(C0, c1)), hm)
      +hc = K.bool.and_r(Nat.is_le(Me.Stat(y), Me.Stat(st)), Nat.is_le(Me.Mem.cells(y), Nat.max(C0, c1)), hm)
      Inl{(s2, (om, K.bool.and_i(R.MInv(x, y, s2), Mv.Next.memc(x, st, s0, c2, y),
        K.bool.and_l(R.MInv(x, y, s2), Mv.Next.memc(x, st, s0, c1, y), hb),
        K.bool.and_i(Nat.is_le(Me.Stat(y), Me.Stat(st)), Nat.is_le(Me.Mem.cells(y), Nat.max(C0, c2)), hs,
          MvC.cl.le_trans(Me.Mem.cells(y), Nat.max(C0, c1), Nat.max(C0, c2), hc, hle)))))}
    case Inr{p}:
      (+s2, p1) = p
      (+hb, p2) = p1
      +C0 = Nat.max(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s0))
      +A1 = R.MInv(x, y, s2) && A.AS.ok0(Hp.Cx.ds(x), s2)
      +hm = K.bool.and_r(A1, Mv.Next.memc(x, st, s0, c1, y), hb)
      +hs = K.bool.and_l(Nat.is_le(Me.Stat(y), Me.Stat(st)), Nat.is_le(Me.Mem.cells(y), Nat.max(C0, c1)), hm)
      +hc = K.bool.and_r(Nat.is_le(Me.Stat(y), Me.Stat(st)), Nat.is_le(Me.Mem.cells(y), Nat.max(C0, c1)), hm)
      Inr{(s2, (K.bool.and_i(A1, Mv.Next.memc(x, st, s0, c2, y), K.bool.and_l(A1, Mv.Next.memc(x, st, s0, c1, y), hb),
        K.bool.and_i(Nat.is_le(Me.Stat(y), Me.Stat(st)), Nat.is_le(Me.Mem.cells(y), Nat.max(C0, c2)), hs,
          MvC.cl.le_trans(Me.Mem.cells(y), Nat.max(C0, c1), Nat.max(C0, c2), hc, hle))), p2))}

# the BAILOUT's live cells are within NB: H with the arguments as roots (BL.bl.live),
# Stat not up from st
def cr.bail_nl(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +cap: Nat,
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +sd: Cr.Cir.State, +sd2: Cr.Cir.State, +L2: List<&2, U32>,
  +hsd: {Nat.is_le(Me.Stat(sd), Me.Stat(st)) == True{} : Bool},
  +hH: {Hp.H(x, sd2, L2, Mv.Disp.rts(sd, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]), 0n), fs, []) == True{} : Bool},
  +hkp: {Mv.Disp.keep(x, sd, sd2, L2, cap) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, U32, L2), cr.NB(st, s0)) == True{} : Bool}:
  +P1 = R.Same(sd, sd2, [Mc.R.wok(), Mc.R.n()])
  +P2 = I.ImgOK.agree(x, Lg.St.cells(sd), Lg.St.cells(sd2))
  +P3 = Nat.is_le(List.length(&2, U32, L2), cap)
  +P4 = R.Hw(sd, sd2, Hp.Cx.fi(x), cap)
  +P5 = Nat.is_le(R.Stat(sd2), R.Stat(sd))
  +hst2 = N.toLe(R.Stat(sd2), R.Stat(sd), K.bool.and_r(P1 && P2 && P3 && P4, P5, hkp))
  +hst = N.le_trans(R.Stat(sd2), R.Stat(sd), Me.Stat(st), hst2, N.toLe(Me.Stat(sd), Me.Stat(st), hsd))
  +H1 = Me.Half(Nat.mul(3n, Pg.Term.size(A.AF.plugs(fs, Bk.Term.App{q, g, a}))))
  +H0 = Me.Half(Nat.mul(3n, Pg.Term.size(A.AS.term(s0))))
  +eH = Equal.cong(Bk.Term, Nat, z => Me.Half(Nat.mul(3n, Pg.Term.size(z))), A.AF.plugs(fs, Bk.Term.App{q, g, a}), A.AS.term(s0),
    Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, Bk.Term.App{q, g, a}), eterm))
  +hl = BL.bl.live(x, sd, sd2, L2, q, g, a, fs, hH)
  MvC.cl.fromT(Nat.is_le(List.length(&2, U32, L2), cr.NB(st, s0)),
    N.le_trans(List.length(&2, U32, L2), Nat.add(R.Stat(sd2), H1), Nat.add(Me.Stat(st), H0), hl,
      N.le_rw_r(Nat.add(R.Stat(sd2), H1), Nat.add(Me.Stat(st), H1), Nat.add(Me.Stat(st), H0),
        Equal.cong(Nat, Nat, z => Nat.add(Me.Stat(st), z), H1, H0, eH),
        N.add_mono(R.Stat(sd2), Me.Stat(st), H1, H1, hst, N.le_refl(H1)))))

# with at most the live cells of st, the BAILOUT's budget is within Budget.c,
# and its cap's memory within cap's
def cr.bail_bud(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +cap: Nat,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term}) ->
  {Nat.is_le(cr.BailX(x, st, s0, q, g, a, cap, cr.NB(st, s0)), Mv.Budget.c(x, st, s0, cap)) == True{} : Bool}:
  +bc = Mv.Budget.c(x, st, s0, cap)
  +K = cr.BailK(x, q, g, a, cr.NB(st, s0))
  +fi = Hp.Cx.fi(x)
  MvC.cl.max_le(I.Cells.bytes(fi, cap), Nat.max(I.Cells.bytes(fi, K), bc), bc,
    MvC.cl.le_max_l(I.Cells.bytes(fi, cap), Me.Budget(x, st, s0)),
    MvC.cl.max_le(I.Cells.bytes(fi, K), bc, bc,
      MvC.cl.le_trans(I.Cells.bytes(fi, K), Me.Budget(x, st, s0), bc,
        MvC.cl.bytes_le_budget(x, st, s0, K, cr.bailk_need(x, st, s0, q, g, a, fs, iv, eterm)),
        MvC.cl.le_max_r(I.Cells.bytes(fi, cap), Me.Budget(x, st, s0))),
      MvC.cl.le_refl(bc)))

def cr.bail_done(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +cap: Nat,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +y: Cr.Cir.State, d: cr.DoneC(x, st, s0, cr.BailCap(x, st, s0, q, g, a, cap, cr.NB(st, s0)))(y)) ->
  cr.DoneC(x, st, s0, cap)(y):
  (+w, d1) = d
  (+hw, d2) = d1
  (+hz, nx) = d2
  +Nd = Me.Need(Hp.Cx.ds(x), st, s0)
  +C0 = Nat.max(Me.Mem.cells(st), Nd)
  +K = cr.BailK(x, q, g, a, cr.NB(st, s0))
  +M = Nat.max(C0, cap)
  +hK = MvC.cl.le_trans(K, Nd, M, MvC.cl.fromT(Nat.is_le(K, Nd), cr.bailk_need(x, st, s0, q, g, a, fs, iv, eterm)),
    MvC.cl.le_trans(Nd, C0, M, MvC.cl.le_max_r(Me.Mem.cells(st), Nd), MvC.cl.le_max_l(C0, cap)))
  +hle = MvC.cl.max_le(C0, Nat.max(cap, K), M, MvC.cl.le_max_l(C0, cap),
    MvC.cl.max_le(cap, K, M, MvC.cl.le_max_r(C0, cap), hK))
  (w, (hw, (hz, cr.nextmc_wk(x, st, s0, Nat.max(cap, K), cap, y, hle, nx))))

# the switch, at the value v of wok - 1, from its arm's run (DoneC, then Q)
def cr.sw.fin(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +cap: Nat, +sd2: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, hq: @y: Cr.Cir.State -> cr.DoneC(x, st, s0, cap)(y) -> Q(y),
  +v: U32, +he: {Cr.Cir.eval(Mc.M.sub(Mc.M.g(Mc.R.wok()), Mc.M.c(1)), sd2) == Some{v} : Maybe<&2, U32>},
  t: Lg.Tot.with(R.Funcs(extra), MvE.ev.switch_arm(Cr.Cir.br_table.target(List.length(&2, Cr.Cir.Stmt, cr.sw_cases()), v, 0n), cr.sw_cases(), Mc.M.halt(2)),
    sd2, b, cr.DoneC(x, st, s0, cap), Mv.HaltM(x, s0))) ->
  Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{cr.switch(), Cr.Cir.Stmt.nop{}}, sd2, b, Q, Mv.HaltM(x, s0)):
  +funcs = R.Funcs(extra)
  MvC.cl.tot_seq_nop(funcs, cr.switch(), sd2, b, Q, Mv.HaltM(x, s0),
    MvE.ev.tot_switch(funcs, Mc.M.sub(Mc.M.g(Mc.R.wok()), Mc.M.c(1)), cr.sw_cases(), Mc.M.halt(2), sd2, b, Q, Mv.HaltM(x, s0), v, he,
      Lg.tot.wk.go(funcs, False{}, MvE.ev.switch_arm(Cr.Cir.br_table.target(List.length(&2, Cr.Cir.Stmt, cr.sw_cases()), v, 0n), cr.sw_cases(), Mc.M.halt(2)),
        sd2, b, b, cr.DoneC(x, st, s0, cap), Q, Mv.HaltM(x, s0), Mv.HaltM(x, s0), MvC.cl.le_refl(b), hq, k => y => h => h, t)))

def cr.sw.he(+sd2: Cr.Cir.State, +w: U32, +hw: {Lg.Reg(sd2, Mc.R.wok()) == Some{w} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.sub(Mc.M.g(Mc.R.wok()), Mc.M.c(1)), sd2) == Some{Cr.Cir.op.eval(Cr.Cir.Op.sub{}, w, 1)} : Maybe<&2, U32>}:
  MvC.cl.eval_op(Cr.Cir.Op.sub{}, Mc.M.g(Mc.R.wok()), Mc.M.c(1), sd2, w, 1, hw, {==})

# the switch, by the call's code
def cr.sw.go(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +cap: Nat,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +sd: Cr.Cir.State, +L: List<&2, U32>, +k: List<&2, Word(8n)>, +crc: U32,
  +eh: {El.Term.head(g) == Bk.Term.Ref{k} : Bk.Term},
  +hr: {Hp.V.at(x, sd, crc, 0n) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>},
  +hrwt: {Lg.Reg(sd, Mc.R.wt()) == Some{Hp.Fd(2n, Lg.St.cells(sd), crc)} : Maybe<&2, U32>},
  +hrcd: {Lg.Reg(sd, Mc.R.cd()) == Some{Mv.Disp.cd(g, 1)} : Maybe<&2, U32>},
  +hrck: {Lg.Reg(sd, Mc.R.ck()) == Some{Mv.Disp.ck(g, cr.ck0(q))} : Maybe<&2, U32>},
  +hdat: {Mv.Disp.at(x, sd, L, fs, q, g, a, Hp.Fd(3n, Lg.St.cells(sd), crc)) == True{} : Bool},
  +efd: {Lg.St.first(sd) == Lg.St.first(st) : U32},
  +end: {Lg.St.next(sd) == Lg.St.next(st) : U32},
  +hsd: {Nat.is_le(Me.Stat(sd), Me.Stat(st)) == True{} : Bool},
  +hLL: {Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, Lr)) == True{} : Bool},
  +sd2: Cr.Cir.State,
  +code: Nat, +ew: {U32.to_nat(Lg.St.reg(sd2, Mc.R.wok())) == code : Nat},
  hpost: Mv.Disp.post.of(code, x, s0, cap, sd, L, fs, q, g, a, k, sd2)) ->
  Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{cr.switch(), Cr.Cir.Stmt.nop{}}, sd2, Mv.Budget.c(x, st, s0, cap),
    cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0)):
  match code:
    case 0n:
      Empty.absurd(Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{cr.switch(), Cr.Cir.Stmt.nop{}}, sd2, Mv.Budget.c(x, st, s0, cap),
        cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0)), hpost)
    case 1n:
      (+L2, h1) = hpost
      (+v, h2) = h1
      (+hHk, om) = h2
      +bc = Mv.Budget.c(x, st, s0, cap)
      +HB = Hp.H(x, sd2, L2, [Hp.Rt{Lg.St.reg(sd2, Mc.R.n()), 0n, v}], fs, [])
      +hH = K.bool.and_l(HB, Mv.Disp.keep(x, sd, sd2, L2, cap), hHk)
      +hw = cr.reg_code(sd2, Mc.R.wok(), 1, ew, {==})
      cr.keep_split(x, sd, sd2, L2, cap, K.bool.and_r(HB, Mv.Disp.keep(x, sd, sd2, L2, cap), hHk),
        Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{cr.switch(), Cr.Cir.Stmt.nop{}}, sd2, bc, cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0)),
        +hkp => +hl2 => +hhw =>
          cr.sw.fin(extra, x, st, s0, cap, sd2, bc, cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), y => f => Inr{f},
            Cr.Cir.op.eval(Cr.Cir.Op.sub{}, 1, 1), cr.sw.he(sd2, 1, hw),
            cr.sw_v(extra, x, st, s0, fs, cap, bc, ef1, sd, sd2, efd, end, hsd, 1, hw, {==}, L2, v, hH, hkp, hhw, om)))
    case 2n:
      (+L2, h1) = hpost
      (+u, h2) = h1
      (+hHk, por) = h2
      +bc = Mv.Budget.c(x, st, s0, cap)
      +HB = Hp.H(x, sd2, L2, [Hp.Rt{Lg.St.reg(sd2, Mc.R.n()), 0n, u}], fs, [])
      +hH = K.bool.and_l(HB, Mv.Disp.keep(x, sd, sd2, L2, cap), hHk)
      +hw = cr.reg_code(sd2, Mc.R.wok(), 2, ew, {==})
      cr.keep_split(x, sd, sd2, L2, cap, K.bool.and_r(HB, Mv.Disp.keep(x, sd, sd2, L2, cap), hHk),
        Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{cr.switch(), Cr.Cir.Stmt.nop{}}, sd2, bc, cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0)),
        +hkp => +hl2 => +hhw =>
          cr.sw.fin(extra, x, st, s0, cap, sd2, bc, cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), y => f => Inr{f},
            Cr.Cir.op.eval(Cr.Cir.Op.sub{}, 2, 1), cr.sw.he(sd2, 2, hw),
            cr.sw_e(extra, x, st, s0, q, g, a, fs, cap, bc, ok, eterm, hfs, ef1, sd, sd2, efd, end, hsd, 2, hw, {==}, L2, u, hH, hkp, hhw, por)))
    case 3n:
      +bc = Mv.Budget.c(x, st, s0, cap)
      +hw = cr.reg_code(sd2, Mc.R.wok(), 3, ew, {==})
      cr.sw.fin(extra, x, st, s0, cap, sd2, bc, cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), y => f => Inr{f},
        Cr.Cir.op.eval(Cr.Cir.Op.sub{}, 3, 1), cr.sw.he(sd2, 3, hw),
        cr.sw_h(extra, x, s0, sd2, bc, cr.DoneC(x, st, s0, cap), hpost))
    case 4n:
      (+L2, h1) = hpost
      (+hHk, hbl) = h1
      +bc = Mv.Budget.c(x, st, s0, cap)
      +HB = Hp.H(x, sd2, L2, Mv.Disp.rts(sd, A.AM.args(g, [A.Ag{q, El.Quan.live(q), a}]), 0n), fs, [])
      +KP = Mv.Disp.keep(x, sd, sd2, L2, cap)
      +h12 = hHk
      +hH = K.bool.and_l(HB, KP, h12)
      +NL = cr.NB(st, s0)
      +hlN = cr.bail_nl(x, st, s0, q, g, a, fs, cap, eterm, sd, sd2, L2, hsd, K.bool.and_l(HB, KP, h12), K.bool.and_r(HB, KP, h12))
      +hw = cr.reg_code(sd2, Mc.R.wok(), 4, ew, {==})
      cr.keep_split(x, sd, sd2, L2, cap, K.bool.and_r(HB, KP, h12),
        Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{cr.switch(), Cr.Cir.Stmt.nop{}}, sd2, bc, cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0)),
        +hkp => +hl2 => +hhw =>
          cr.sw.fin(extra, x, st, s0, cr.BailCap(x, st, s0, q, g, a, cap, NL), sd2, bc, cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap),
            y => f => MvC.cl.dup_st(y, z => cr.DoneC(x, st, s0, cr.BailCap(x, st, s0, q, g, a, cap, NL))(z) -> cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap)(z),
              +z => hz => Inr{cr.bail_done(x, st, s0, q, g, a, fs, cap, iv, eterm, z, hz)}, f),
            Cr.Cir.op.eval(Cr.Cir.Op.sub{}, 4, 1), cr.sw.he(sd2, 4, hw),
            cr.sw_b(extra, x, st, s0, q, g, a, fs, Lr, cap, bc, iv, ok, eterm, emove0, ef1, hfs, sd, L, k, crc, eh, hr, hrwt, hrcd, hrck, hdat,
              efd, end, hsd, sd2, hw, L2, hH, hkp, hl2, hhw, hbl, NL, hlN, cr.bail_bud(x, st, s0, q, g, a, fs, cap, iv, eterm))))
    case 5n+_:
      Empty.absurd(Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{cr.switch(), Cr.Cir.Stmt.nop{}}, sd2, Mv.Budget.c(x, st, s0, cap),
        cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0)), hpost)

# the switch after the call, at sd2, from the call's outcome
def cr.sw(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +cap: Nat,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +sd: Cr.Cir.State, +L: List<&2, U32>, +k: List<&2, Word(8n)>, +crc: U32,
  +eh: {El.Term.head(g) == Bk.Term.Ref{k} : Bk.Term},
  +hr: {Hp.V.at(x, sd, crc, 0n) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>},
  +hrwt: {Lg.Reg(sd, Mc.R.wt()) == Some{Hp.Fd(2n, Lg.St.cells(sd), crc)} : Maybe<&2, U32>},
  +hrcd: {Lg.Reg(sd, Mc.R.cd()) == Some{Mv.Disp.cd(g, 1)} : Maybe<&2, U32>},
  +hrck: {Lg.Reg(sd, Mc.R.ck()) == Some{Mv.Disp.ck(g, cr.ck0(q))} : Maybe<&2, U32>},
  +hb: {Mv.Disp.at(x, sd, L, fs, q, g, a, Hp.Fd(3n, Lg.St.cells(sd), crc)) &&
    U32.is_eq(Lg.St.first(sd), Lg.St.first(st)) && U32.is_eq(Lg.St.next(sd), Lg.St.next(st)) &&
    Nat.is_le(Me.Stat(sd), Me.Stat(st)) && Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, Lr)) == True{} : Bool},
  +sd2: Cr.Cir.State,
  hpost: Mv.Disp.post.of(U32.to_nat(Lg.St.reg(sd2, Mc.R.wok())), x, s0, cap, sd, L, fs, q, g, a, k, sd2)) ->
  Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{cr.switch(), Cr.Cir.Stmt.nop{}}, sd2, Mv.Budget.c(x, st, s0, cap),
    cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0)):
  +B1 = Mv.Disp.at(x, sd, L, fs, q, g, a, Hp.Fd(3n, Lg.St.cells(sd), crc))
  +B2 = U32.is_eq(Lg.St.first(sd), Lg.St.first(st))
  +B3 = U32.is_eq(Lg.St.next(sd), Lg.St.next(st))
  +B4 = Nat.is_le(Me.Stat(sd), Me.Stat(st))
  +B5 = Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, Lr))
  +h4 = K.bool.and_l(B1 && B2 && B3 && B4, B5, hb)
  +hLL = K.bool.and_r(B1 && B2 && B3 && B4, B5, hb)
  +h3 = K.bool.and_l(B1 && B2 && B3, B4, h4)
  +hsd = K.bool.and_r(B1 && B2 && B3, B4, h4)
  +h2 = K.bool.and_l(B1 && B2, B3, h3)
  +hen = K.bool.and_r(B1 && B2, B3, h3)
  +hdat = K.bool.and_l(B1, B2, h2)
  +hef = K.bool.and_r(B1, B2, h2)
  +efd = MvC.cl.u32_eq_ok(Lg.St.first(sd), Lg.St.first(st), hef)
  +end = MvC.cl.u32_eq_ok(Lg.St.next(sd), Lg.St.next(st), hen)
  cr.sw.go(extra, x, st, s0, q, g, a, fs, Lr, cx, cy, cap, iv, ok, eterm, emove0, ef1, hlr, hfs,
    sd, L, k, crc, eh, hr, hrwt, hrcd, hrck, hdat, efd, end, hsd, hLL, sd2,
    U32.to_nat(Lg.St.reg(sd2, Mc.R.wok())), {==}, hpost)

# from AtCall: FN.cg_dispatch's call (Disp.Run), then the switch
def cr.callsw(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +cap: Nat,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool},
  run: Mv.Disp.Run(extra, x, s0, cap),
  +sd: Cr.Cir.State, at: cr.AtCall(x, st, q, g, a, fs, Lr)(sd)) ->
  Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{Mv.Disp.call(), Cr.Cir.Stmt.seq{cr.switch(), Cr.Cir.Stmt.nop{}}}, sd,
    Mv.Budget.c(x, st, s0, cap), cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0)):
  (+L, a1) = at
  (+k, a2) = a1
  (+crc, af) = a2
  (+eh, a3) = af
  (+hr, a4) = a3
  (+hrwt, a5) = a4
  (+hrcd, a6) = a5
  (+hrck, hb0) = a6
  +hb : {Mv.Disp.at(x, sd, L, fs, q, g, a, Hp.Fd(3n, Lg.St.cells(sd), crc)) &&
    U32.is_eq(Lg.St.first(sd), Lg.St.first(st)) && U32.is_eq(Lg.St.next(sd), Lg.St.next(st)) &&
    Nat.is_le(Me.Stat(sd), Me.Stat(st)) && Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, Lr)) == True{} : Bool} = hb0
  +f3 = Hp.Fd(3n, Lg.St.cells(sd), crc)
  +B1 = Mv.Disp.at(x, sd, L, fs, q, g, a, f3)
  +B2 = U32.is_eq(Lg.St.first(sd), Lg.St.first(st))
  +B3 = U32.is_eq(Lg.St.next(sd), Lg.St.next(st))
  +B4 = Nat.is_le(Me.Stat(sd), Me.Stat(st))
  +B5 = Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, Lr))
  +hdat = K.bool.and_l(B1, B2, K.bool.and_l(B1 && B2, B3, K.bool.and_l(B1 && B2 && B3, B4, K.bool.and_l(B1 && B2 && B3 && B4, B5, hb))))
  +bc = Mv.Budget.c(x, st, s0, cap)
  MvC.cl.tot_bind_dup(R.Funcs(extra), Mv.Disp.call(), Cr.Cir.Stmt.seq{cr.switch(), Cr.Cir.Stmt.nop{}}, sd,
    I.Cells.bytes(Hp.Cx.fi(x), cap), bc,
    sd2 => Mv.Disp.post.of(U32.to_nat(Lg.St.reg(sd2, Mc.R.wok())), x, s0, cap, sd, L, fs, q, g, a, k, sd2),
    cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0),
    MvC.cl.le_max_l(I.Cells.bytes(Hp.Cx.fi(x), cap), Me.Budget(x, st, s0)),
    run(sd, L, fs, q, g, a, k, crc, eterm, emove0, eh, hfs, hv, ha, hr, hdat),
    +sd2 => hp => cr.sw(extra, x, st, s0, q, g, a, fs, Lr, cx, cy, cap, iv, ok, eterm, emove0, ef1, hlr, hfs,
      sd, L, k, crc, eh, hr, hrwt, hrcd, hrck, hb, sd2, hp))

# refb, from ref_go's answer
def cr.refb.go(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +cap: Nat, +u: Cr.Cir.State,
  r: Or(Lg.Tot.with(R.Funcs(extra), cr.ref_blk(), u, Mv.Budget.c(x, st, s0, cap), PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), Mv.HaltM(x, s0)),
    cr.RefGo(x, st, q, g, a, fs, Lr, cx, cy)(u)),
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool},
  run: Mv.Disp.Run(extra, x, s0, cap)) ->
  Lg.Tot.with(R.Funcs(extra), cr.ref_blk(), u, Mv.Budget.c(x, st, s0, cap), cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0)):
  match r:
    case Inl{t}:
      Lg.tot.wk.go(R.Funcs(extra), False{}, cr.ref_blk(), u, Mv.Budget.c(x, st, s0, cap), Mv.Budget.c(x, st, s0, cap),
        PP.pp.Fail(x, st, q, g, a, fs, Lr, cx, cy), cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0), Mv.HaltM(x, s0),
        MvC.cl.le_refl(Mv.Budget.c(x, st, s0, cap)), v => f => Inl{f}, k => v => h => h, t)
    case Inr{go}:
      (+cw, g1) = go
      (+k, g2) = g1
      (+v1, g3) = g2
      (+v2, g4) = g3
      (+he_tag1, g5) = g4
      (+he_f3, g6) = g5
      (+lt_cm, g7) = g6
      (+he_t1, g8) = g7
      (+lt_t1, g9) = g8
      (+he_g1, pre) = g9
      +funcs = R.Funcs(extra)
      +bc = Mv.Budget.c(x, st, s0, cap)
      +s1 = Lg.St.set(u, Mc.R.cm(), v1)
      +s2 = Lg.St.set(s1, Mc.R.t1(), v2)
      +cc = {Cr.Cir.Stmt.seq{Mv.Disp.call(), Cr.Cir.Stmt.seq{cr.switch(), Cr.Cir.Stmt.nop{}}} : Cr.Cir.Stmt}
      +wg = Mc.M.when(cr.guard(), cr.dpre_stmt(cc))
      +et1 = Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.cm()), Mc.M.c(8)), Mc.M.c(8191))
      MvC.cl.tot_if_t(funcs, Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref())),
        Mc.M.do([Mc.M.set(Mc.R.cm(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))), Mc.M.set(Mc.R.t1(), et1), wg]), Cr.Cir.Stmt.nop{},
        u, bc, cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0), 1, he_tag1, {==},
        MvC.cl.tot_seq_set(funcs, Mc.R.cm(), Mc.M.f(3n, Mc.M.g(Mc.R.wh())), Mc.M.do([Mc.M.set(Mc.R.t1(), et1), wg]),
          u, bc, cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0), v1, he_f3, lt_cm,
          MvC.cl.tot_seq_set(funcs, Mc.R.t1(), et1, Mc.M.do([wg]),
            s1, bc, cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0), v2, he_t1, lt_t1,
            MvC.cl.tot_seq_nop(funcs, wg, s2, bc, cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0),
              MvC.cl.tot_if_t(funcs, cr.guard(), cr.dpre_stmt(cc), Cr.Cir.Stmt.nop{}, s2, bc,
                cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0), 1, he_g1, {==},
                cr.dpre(extra, x, st, q, g, a, fs, Lr, cx, cy, s2, cw, k, pre, cc, bc,
                  cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0),
                  +sd => at => cr.callsw(extra, x, st, s0, q, g, a, fs, Lr, cx, cy, cap, iv, ok, eterm, emove0, ef1, hlr, hfs, hv, ha,
                    run, sd, at)))))))

# the ref block of the dispatch block, after the spine loop
def cr.refb(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +u: Cr.Cir.State, p: cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +cap: Nat,
  hd: Mv.Dispatch(extra, x, s0, cap),
  +hok: {A.AO.ok(Hp.Cx.ds(x), s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), cr.ref_blk(), u, Mv.Budget.c(x, st, s0, cap), cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap), Mv.HaltM(x, s0)):
  (sm, run) = hd
  cr.refb.go(extra, x, st, s0, q, g, a, fs, Lr, cx, cy, cap, u,
    cr.ref_go(extra, x, st, q, g, a, fs, Lr, cx, cy, sm, u, p, Mv.Budget.c(x, st, s0, cap), Mv.HaltM(x, s0)),
    iv, ok, eterm, emove0, ef1, hlr, hfs, hv, ha, run)

def cr.rest(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +u: Cr.Cir.State, p: cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +cap: Nat,
  hd: Mv.Dispatch(extra, x, s0, cap),
  +hok: {A.AO.ok(Hp.Cx.ds(x), s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{cr.ref_blk(), cr.gen_rest()}, u, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)):
  cr.bind(R.Funcs(extra), cr.ref_blk(), cr.gen_rest(), u, Mv.Budget.c(x, st, s0, cap), cr.P2(x, st, s0, q, g, a, fs, Lr, cx, cy, cap),
    Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0),
    cr.refb(extra, x, st, s0, q, g, a, fs, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1, hlr, u, p, cap, hd, hok, hfs, hv, ha),
    +u2 => p2 => cr.fin(extra, x, st, s0, q, g, a, fs, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1, hlr, cap, u2, p2, hok))

def cr.cgb(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hwok: {Lg.Reg(sr, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  +cap: Nat,
  hd: Mv.Dispatch(extra, x, s0, cap),
  +hok: {A.AO.ok(Hp.Cx.ds(x), s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), MvC.cl.redex_cg_block(), sr, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)):
  +s1 = Lg.St.set(sr, Mc.R.cs(), cy)
  +lt1 = MvC.cl.reg_lt(x, sr, Mc.R.cs(), MvC.cl.h_fix(x, sr, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hHr), {==})
  MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.cs(), Mc.M.g(Mc.R.y()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.csrc(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cnew(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cj(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cd(), Mc.M.c(1)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{cr.spine(), Cr.Cir.Stmt.seq{cr.ref_blk(), cr.gen_rest()}}}}}}}}, sr, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0), cy, hry, lt1,
  cr.fset(x, st, q, g, a, fs, Lr, cx, cy, sr, Mc.R.cs(), cy, {==}, {==}, {==}, {==}, {==}, {==}, hwok, efr, enxr, hstatr, hrx, hry, hrq, hHr,
    Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.csrc(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cnew(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cj(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cd(), Mc.M.c(1)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{cr.spine(), Cr.Cir.Stmt.seq{cr.ref_blk(), cr.gen_rest()}}}}}}}}, s1, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)),
    +hwok_1 => +ef_1 => +enx_1 => +hstat_1 => +hrx_1 => +hry_1 => +hrq_1 => +hH_1 =>
      +s2 = Lg.St.set(s1, Mc.R.csrc(), 0)
      +lt2 = MvC.cl.reg_lt(x, s1, Mc.R.csrc(), MvC.cl.h_fix(x, s1, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_1), {==})
      MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.csrc(), Mc.M.c(0), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cnew(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cj(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cd(), Mc.M.c(1)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{cr.spine(), Cr.Cir.Stmt.seq{cr.ref_blk(), cr.gen_rest()}}}}}}}, s1, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0), 0, {==}, lt2,
      cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s1, Mc.R.csrc(), 0, {==}, {==}, {==}, {==}, {==}, {==}, hwok_1, ef_1, enx_1, hstat_1, hrx_1, hry_1, hrq_1, hH_1,
        Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cnew(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cj(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cd(), Mc.M.c(1)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{cr.spine(), Cr.Cir.Stmt.seq{cr.ref_blk(), cr.gen_rest()}}}}}}}, s2, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)),
        +hwok_2 => +ef_2 => +enx_2 => +hstat_2 => +hrx_2 => +hry_2 => +hrq_2 => +hH_2 =>
          +s3 = Lg.St.set(s2, Mc.R.cnew(), 0)
          +lt3 = MvC.cl.reg_lt(x, s2, Mc.R.cnew(), MvC.cl.h_fix(x, s2, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_2), {==})
          MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.cnew(), Mc.M.c(0), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cj(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cd(), Mc.M.c(1)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{cr.spine(), Cr.Cir.Stmt.seq{cr.ref_blk(), cr.gen_rest()}}}}}}, s2, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0), 0, {==}, lt3,
          cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s2, Mc.R.cnew(), 0, {==}, {==}, {==}, {==}, {==}, {==}, hwok_2, ef_2, enx_2, hstat_2, hrx_2, hry_2, hrq_2, hH_2,
            Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cj(), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cd(), Mc.M.c(1)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{cr.spine(), Cr.Cir.Stmt.seq{cr.ref_blk(), cr.gen_rest()}}}}}}, s3, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)),
            +hwok_3 => +ef_3 => +enx_3 => +hstat_3 => +hrx_3 => +hry_3 => +hrq_3 => +hH_3 =>
              +s4 = Lg.St.set(s3, Mc.R.cj(), 0)
              +lt4 = MvC.cl.reg_lt(x, s3, Mc.R.cj(), MvC.cl.h_fix(x, s3, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_3), {==})
              MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.cj(), Mc.M.c(0), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cd(), Mc.M.c(1)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{cr.spine(), Cr.Cir.Stmt.seq{cr.ref_blk(), cr.gen_rest()}}}}}, s3, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0), 0, {==}, lt4,
              cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s3, Mc.R.cj(), 0, {==}, {==}, {==}, {==}, {==}, {==}, hwok_3, ef_3, enx_3, hstat_3, hrx_3, hry_3, hrq_3, hH_3,
                Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.cd(), Mc.M.c(1)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{cr.spine(), Cr.Cir.Stmt.seq{cr.ref_blk(), cr.gen_rest()}}}}}, s4, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)),
                +hwok_4 => +ef_4 => +enx_4 => +hstat_4 => +hrx_4 => +hry_4 => +hrq_4 => +hH_4 =>
                  +s5 = Lg.St.set(s4, Mc.R.cd(), 1)
                  +lt5 = MvC.cl.reg_lt(x, s4, Mc.R.cd(), MvC.cl.h_fix(x, s4, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_4), {==})
                  MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.cd(), Mc.M.c(1), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{cr.spine(), Cr.Cir.Stmt.seq{cr.ref_blk(), cr.gen_rest()}}}}, s4, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0), 1, {==}, lt5,
                  cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s4, Mc.R.cd(), 1, {==}, {==}, {==}, {==}, {==}, {==}, hwok_4, ef_4, enx_4, hstat_4, hrx_4, hry_4, hrq_4, hH_4,
                    Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{cr.spine(), Cr.Cir.Stmt.seq{cr.ref_blk(), cr.gen_rest()}}}}, s5, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)),
                    +hwok_5 => +ef_5 => +enx_5 => +hstat_5 => +hrx_5 => +hry_5 => +hrq_5 => +hH_5 =>
                      +s6 = Lg.St.set(s5, Mc.R.ck(), cr.ck0(q))
                      +lt6 = MvC.cl.reg_lt(x, s5, Mc.R.ck(), MvC.cl.h_fix(x, s5, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_5), {==})
                      MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.ck(), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{cr.spine(), Cr.Cir.Stmt.seq{cr.ref_blk(), cr.gen_rest()}}}, s5, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0), cr.ck0(q), MvC.cl.eval_op(Cr.Cir.Op.ne{}, Mc.M.g(Mc.R.q()), Mc.M.c(0), s5, Mc.Img.quan(q), 0, hrq_5, {==}), lt6,
                      cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s5, Mc.R.ck(), cr.ck0(q), {==}, {==}, {==}, {==}, {==}, {==}, hwok_5, ef_5, enx_5, hstat_5, hrx_5, hry_5, hrq_5, hH_5,
                        Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.seq{cr.spine(), Cr.Cir.Stmt.seq{cr.ref_blk(), cr.gen_rest()}}}, s6, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)),
                        +hwok_6 => +ef_6 => +enx_6 => +hstat_6 => +hrx_6 => +hry_6 => +hrq_6 => +hH_6 =>
                          +s7 = Lg.St.set(s6, Mc.R.wh(), cx)
                          +lt7 = MvC.cl.reg_lt(x, s6, Mc.R.wh(), MvC.cl.h_fix(x, s6, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH_6), {==})
                          MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.wh(), Mc.M.g(Mc.R.x()), Cr.Cir.Stmt.seq{cr.spine(), Cr.Cir.Stmt.seq{cr.ref_blk(), cr.gen_rest()}}, s6, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0), cx, hrx_6, lt7,
                          cr.fset(x, st, q, g, a, fs, Lr, cx, cy, s6, Mc.R.wh(), cx, {==}, {==}, {==}, {==}, {==}, {==}, hwok_6, ef_6, enx_6, hstat_6, hrx_6, hry_6, hrq_6, hH_6,
                            Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{cr.spine(), Cr.Cir.Stmt.seq{cr.ref_blk(), cr.gen_rest()}}, s7, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)),
                            +hwok_7 => +ef_7 => +enx_7 => +hstat_7 => +hrx_7 => +hry_7 => +hrq_7 => +hH_7 =>
                              +hr_cs = PP.pp.reg_keep(s6, Mc.R.wh(), cx, Mc.R.cs(), cy, lt7, {==}, PP.pp.reg_keep(s5, Mc.R.ck(), cr.ck0(q), Mc.R.cs(), cy, lt6, {==}, PP.pp.reg_keep(s4, Mc.R.cd(), 1, Mc.R.cs(), cy, lt5, {==}, PP.pp.reg_keep(s3, Mc.R.cj(), 0, Mc.R.cs(), cy, lt4, {==}, PP.pp.reg_keep(s2, Mc.R.cnew(), 0, Mc.R.cs(), cy, lt3, {==}, PP.pp.reg_keep(s1, Mc.R.csrc(), 0, Mc.R.cs(), cy, lt2, {==}, MvC.cl.reg_set_eq(sr, Mc.R.cs(), cy, lt1)))))))
                              +hr_csrc = PP.pp.reg_keep(s6, Mc.R.wh(), cx, Mc.R.csrc(), 0, lt7, {==}, PP.pp.reg_keep(s5, Mc.R.ck(), cr.ck0(q), Mc.R.csrc(), 0, lt6, {==}, PP.pp.reg_keep(s4, Mc.R.cd(), 1, Mc.R.csrc(), 0, lt5, {==}, PP.pp.reg_keep(s3, Mc.R.cj(), 0, Mc.R.csrc(), 0, lt4, {==}, PP.pp.reg_keep(s2, Mc.R.cnew(), 0, Mc.R.csrc(), 0, lt3, {==}, MvC.cl.reg_set_eq(s1, Mc.R.csrc(), 0, lt2))))))
                              +hr_cnew = PP.pp.reg_keep(s6, Mc.R.wh(), cx, Mc.R.cnew(), 0, lt7, {==}, PP.pp.reg_keep(s5, Mc.R.ck(), cr.ck0(q), Mc.R.cnew(), 0, lt6, {==}, PP.pp.reg_keep(s4, Mc.R.cd(), 1, Mc.R.cnew(), 0, lt5, {==}, PP.pp.reg_keep(s3, Mc.R.cj(), 0, Mc.R.cnew(), 0, lt4, {==}, MvC.cl.reg_set_eq(s2, Mc.R.cnew(), 0, lt3)))))
                              +hr_cj = PP.pp.reg_keep(s6, Mc.R.wh(), cx, Mc.R.cj(), 0, lt7, {==}, PP.pp.reg_keep(s5, Mc.R.ck(), cr.ck0(q), Mc.R.cj(), 0, lt6, {==}, PP.pp.reg_keep(s4, Mc.R.cd(), 1, Mc.R.cj(), 0, lt5, {==}, MvC.cl.reg_set_eq(s3, Mc.R.cj(), 0, lt4))))
                              +hr_cd = PP.pp.reg_keep(s6, Mc.R.wh(), cx, Mc.R.cd(), 1, lt7, {==}, PP.pp.reg_keep(s5, Mc.R.ck(), cr.ck0(q), Mc.R.cd(), 1, lt6, {==}, MvC.cl.reg_set_eq(s4, Mc.R.cd(), 1, lt5)))
                              +hr_ck = PP.pp.reg_keep(s6, Mc.R.wh(), cx, Mc.R.ck(), cr.ck0(q), lt7, {==}, MvC.cl.reg_set_eq(s5, Mc.R.ck(), cr.ck0(q), lt6))
                              +hr_wh = MvC.cl.reg_set_eq(s6, Mc.R.wh(), cx, lt7)
                              cr.bind(R.Funcs(extra), cr.spine(), Cr.Cir.Stmt.seq{cr.ref_blk(), cr.gen_rest()}, s7, Mv.Budget.c(x, st, s0, cap),
                                cr.LoopOut(x, st, q, g, a, fs, Lr, cx, cy), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0),
                                cr.loop(extra, x, st, q, g, a, fs, Lr, cx, cy, s0, cap, s7, hwok_7, ef_7, enx_7, hstat_7, hrx_7, hry_7, hrq_7, hH_7, hr_wh, hr_cd, hr_ck, hr_cs, hr_csrc, hr_cnew, hr_cj),
                                +u => p => cr.rest(extra, x, st, s0, q, g, a, fs, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1, hlr, u, p, cap, hd, hok, hfs, hv, ha))))))))))))))))

def cr.cg(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hwok: {Lg.Reg(sr, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  +cap: Nat,
  hd: Mv.Dispatch(extra, x, s0, cap),
  +hok: {A.AO.ok(Hp.Cx.ds(x), s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), MvC.cl.redex_cg_block()), Cr.Cir.Stmt.nop{}}, sr, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)):
  MvC.cl.tot_seq_nop(R.Funcs(extra), Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), MvC.cl.redex_cg_block()), sr, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0),
    MvC.cl.tot_if_t(R.Funcs(extra), Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), MvC.cl.redex_cg_block(), Cr.Cir.Stmt.nop{}, sr, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0), 1,
      MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.wok()), Mc.M.c(0), sr, 0, 0, hwok, {==}), {==},
      cr.cgb(extra, x, st, s0, q, g, a, fs, sr, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr, hwok, cap, hd, hok, hfs, hv, ha)))

def cr.after(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +u: Cr.Cir.State, pu: PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy)(u),
  +cap: Nat,
  hd: Mv.Dispatch(extra, x, s0, cap),
  +hok: {A.AO.ok(Hp.Cx.ds(x), s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), MvC.cl.redex_cg_block()), Cr.Cir.Stmt.nop{}}, u, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)):
  match pu:
    case Inl{f}:
      (+hwok, f1) = f
      (+efu, f2) = f1
      (+enxu, f3) = f2
      (+hstatu, f4) = f3
      (+hrxu, f5) = f4
      (+hryu, f6) = f5
      (+hrqu, hHu0) = f6
      +hHu : {Hp.H(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} = hHu0
      cr.cg(extra, x, st, s0, q, g, a, fs, u, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1, efu, enxu, hlr, hstatu, hrxu, hryu, hrqu, hHu,
        hwok, cap, hd, hok, hfs, hv, ha)
    case Inr{d}:
      (+w, d1) = d
      (+hrw, d2) = d1
      (+hz, hn) = d2
      MvC.cl.tot_seq_nop(R.Funcs(extra), Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), MvC.cl.redex_cg_block()), u, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0),
        cr.when_b(R.Funcs(extra), Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), MvC.cl.redex_cg_block(), u, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0), U32.is_eq(w, 0),
          MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.wok()), Mc.M.c(0), u, w, 0, hrw, {==}),
          +h => K.bool.tf(Lg.Tot.with(R.Funcs(extra), MvC.cl.redex_cg_block(), u, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)),
            Equal.trans(Bool, True{}, U32.is_eq(w, 0), False{}, Equal.sym(Bool, U32.is_eq(w, 0), True{}, h), hz)),
          +_ => cr.wk_next(x, st, s0, cap, u, hn)))

def cr.tail(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +cap: Nat,
  hd: Mv.Dispatch(extra, x, s0, cap),
  +hok: {A.AO.ok(Hp.Cx.ds(x), s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), MvC.cl.redex_call_stmt(), sr, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)):
  +funcs = R.Funcs(extra)
  +rs = {[Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}] : List<&2, Hp.Rt>}
  +hfixr = MvC.cl.h_fix(x, sr, Lr, rs, fs, [], hHr)
  +ltw = MvC.cl.reg_lt(x, sr, Mc.R.wok(), hfixr, {==})
  +s1 = Lg.St.set(sr, Mc.R.wok(), 0)
  MvC.cl.tot_seq_set(funcs, Mc.R.wok(), Mc.M.c(0), Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), cr.psel()), Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), MvC.cl.redex_cg_block()), Cr.Cir.Stmt.nop{}}},
    sr, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0), 0, {==}, ltw,
    cr.bind(funcs, Mc.M.when(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), cr.psel()), Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.wok()), Mc.M.c(0)), MvC.cl.redex_cg_block()), Cr.Cir.Stmt.nop{}}, s1, Mv.Budget.c(x, st, s0, cap), PP.pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0),
      cr.prims(extra, x, st, s0, q, g, a, fs, s1, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1,
        PP.pp.first_set(st, sr, Mc.R.wok(), 0, efr), PP.pp.next_set(st, sr, Mc.R.wok(), 0, enxr), hlr, PP.pp.stat_set(st, sr, Mc.R.wok(), 0, hstatr),
        PP.pp.reg_keep(sr, Mc.R.wok(), 0, Mc.R.x(), cx, ltw, {==}, hrx),
        PP.pp.reg_keep(sr, Mc.R.wok(), 0, Mc.R.y(), cy, ltw, {==}, hry),
        PP.pp.reg_keep(sr, Mc.R.wok(), 0, Mc.R.q(), Mc.Img.quan(q), ltw, {==}, hrq),
        Hp.h.set(x, sr, Lr, rs, fs, [], Mc.R.wok(), 0, hHr, {==}),
        MvC.cl.reg_set_eq(sr, Mc.R.wok(), 0, ltw), cap, hfs),
      +u => pu => cr.after(extra, x, st, s0, q, g, a, fs, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1, hlr, u, pu, cap, hd, hok, hfs, hv, ha)))

def cr.call(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hc: {Mv.Head.calls(g) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +emove0: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, g, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +cap: Nat,
  hd: Mv.Dispatch(extra, x, s0, cap),
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), g, False{}) == True{} : Bool},
  +ha: {Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), a, False{}) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.redex(), sr, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)):
  +hcell_x = MvC.cl.rt_head_elim(x, sr, Lr, cx, 0n, g, [Hp.Rt{cy, 0n, a}], fs, [], hHr, {Lg.St.is_cell(sr, cx) == True{} : Bool}, +hc0 => +_ => +_ => +_ => hc0)
  +eat_x = MvC.cl.rt_head_elim(x, sr, Lr, cx, 0n, g, [Hp.Rt{cy, 0n, a}], fs, [], hHr, {Hp.V.at(x, sr, cx, 0n) == Some{g} : Maybe<&2, Bk.Term>}, +_ => +e => +_ => +_ => e)
  +etg_x = Hp.view.tag(U32.to_nat(Lg.St.next(sr)), x, Lg.St.cells(sr), cx, 0n, g, eat_x)
  +hok0 = A.am.ok(Hp.Cx.ds(x), False{}, s0, K.bool.and_i(A.AS.ok0(Hp.Cx.ds(x), s0), True{}, ok, {==}))
  +hok = {(%emove0 : {A.AO.ok(Hp.Cx.ds(x), s0, _) == True{} : Bool}; hok0) : {A.AO.ok(Hp.Cx.ds(x), s0, A.AM.redex(Hp.Cx.ds(x), q, g, a, fs)) == True{} : Bool}}
  MvC.cl.head_calls_elim(g, Hp.Cx.ds(x), q, a, fs, hc, Lg.Tot.with(R.Funcs(extra), Mc.M.redex(), sr, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0)),
    +hne1 => +hne2 => +hne3 => +_ =>
      +tg0 = Hp.Tg(Lg.St.cells(sr), cx)
      +hne1r = Equal.trans(Bool, U32.is_eq(tg0, Mc.T.lam()), U32.is_eq(Hp.V.tag(g), Mc.T.lam()), False{},
        MvC.cl.vtag_eq(Mc.T.lam(), {==}, {==}, tg0, g, etg_x), hne1)
      +hne2r = Equal.trans(Bool, U32.is_eq(tg0, Mc.T.prj()), U32.is_eq(Hp.V.tag(g), Mc.T.prj()), False{},
        MvC.cl.vtag_eq(Mc.T.prj(), {==}, {==}, tg0, g, etg_x), hne2)
      +hne3r = Equal.trans(Bool, U32.is_eq(tg0, Mc.T.mat()), U32.is_eq(Hp.V.tag(g), Mc.T.mat()), False{},
        MvC.cl.vtag_eq(Mc.T.mat(), {==}, {==}, tg0, g, etg_x), hne3)
      MvC.cl.redex_skip_mat(R.Funcs(extra), sr, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0), cx, tg0, hrx, hcell_x, {==}, hne1r, hne2r, hne3r,
        cr.tail(extra, x, st, s0, q, g, a, fs, sr, Lr, cx, cy, iv, ok, hc, eterm, emove0, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr, cap, hd, hok, hfs, hv, ha)))

def cr.app_ha.kt(kind: A.FK, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +hk: {Mv.Kind.is_app(kind) == True{} : Bool},
  +hf: {A.AF.ok(ds, A.AF{kind, q, True{}, a, b}) == True{} : Bool}) ->
  {El.Eval.vals(ds, a, False{}) == True{} : Bool}:
  match kind:
    case A.FK.arg{}: hf
    case A.FK.val{}: hf
    case A.FK.fun{}: K.bool.ff({El.Eval.vals(ds, a, False{}) == True{} : Bool}, hk)
    case A.FK.let{}: K.bool.ff({El.Eval.vals(ds, a, False{}) == True{} : Bool}, hk)
    case A.FK.tupb{}: K.bool.ff({El.Eval.vals(ds, a, False{}) == True{} : Bool}, hk)
    case A.FK.tupa{}: K.bool.ff({El.Eval.vals(ds, a, False{}) == True{} : Bool}, hk)
    case A.FK.rwt{}: K.bool.ff({El.Eval.vals(ds, a, False{}) == True{} : Bool}, hk)
    case A.FK.minb{}: K.bool.ff({El.Eval.vals(ds, a, False{}) == True{} : Bool}, hk)
    case A.FK.mina{}: K.bool.ff({El.Eval.vals(ds, a, False{}) == True{} : Bool}, hk)

# the redex's own argument is a value when live (an arg/val frame, k when live)
def cr.app_ha(kind: A.FK, +ds: List<&2, Bk.Def>, q: Bk.Quan, k: Bool, +a: Bk.Term, +b: Bk.Term,
  +hk: {Mv.Kind.is_app(kind) == True{} : Bool}, +hs: {El.Quan.live(q) && Bool.not(k) == False{} : Bool},
  +hf: {A.AF.ok(ds, A.AF{kind, q, k, a, b}) == True{} : Bool}) ->
  {Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      match k:
        case True{}:
          cr.app_ha.kt(kind, ds, Bk.Quan.Q1{}, a, b, hk, hf)
        case False{}:
          K.bool.tf({Bool.not(El.Quan.live(Bk.Quan.Q1{})) || El.Eval.vals(ds, a, False{}) == True{} : Bool}, hs)
    case Bk.Quan.Q2{}:
      match k:
        case True{}:
          cr.app_ha.kt(kind, ds, Bk.Quan.Q2{}, a, b, hk, hf)
        case False{}:
          K.bool.tf({Bool.not(El.Quan.live(Bk.Quan.Q2{})) || El.Eval.vals(ds, a, False{}) == True{} : Bool}, hs)

def Mv.mv.ret.app.call(extra, x, st, v, kind, q, k, a, b, fs, iv, ok, hk, hs, hc, cap, hd):
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +ef1 = MvC.cl.fix_fi(x, st, MvC.cl.h_fix(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh))
  +eterm = Equal.cong(Bk.Term, Bk.Term, z => A.AF.plugs(fs, z), A.AF.plug(fr, v), Bk.Term.App{q, v, a}, MvC.cl.kind_app_plug(kind, q, k, v, a, b, hk))
  +emove = MvC.cl.kind_app_move(kind, Hp.Cx.ds(x), q, k, v, a, b, fs, hk, hs)
  +ds = Hp.Cx.ds(x)
  +h12 = K.bool.and_l(A.AFs.ok(ds, Con{fr, fs}) && (Bool.not(True{}) || El.Eval.vals(ds, v, False{})), C.Canon.is(A.AS.term(s0)), ok)
  +hafs = K.bool.and_l(A.AFs.ok(ds, Con{fr, fs}), Bool.not(True{}) || El.Eval.vals(ds, v, False{}), h12)
  +hvv = {K.bool.and_r(A.AFs.ok(ds, Con{fr, fs}), Bool.not(True{}) || El.Eval.vals(ds, v, False{}), h12) : {El.Eval.vals(ds, v, False{}) == True{} : Bool}}
  +hfr = K.bool.and_l(A.AF.ok(ds, fr), A.AFs.ok(ds, fs), hafs)
  +hfs = K.bool.and_r(A.AF.ok(ds, fr), A.AFs.ok(ds, fs), hafs)
  +ha = cr.app_ha(kind, ds, q, k, a, b, hk, hs, hfr)
  cr.ret_app_to_redex(R.Funcs(extra), x, st, v, kind, q, k, a, b, fs, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0), iv, hk, hs,
    +sr => +Lr => +cx => +cy => +hHr => +hrx => +hry => +hrq => +_ => +hlr => +enxr => +efr => +hstatr =>
      cr.call(extra, x, st, s0, q, v, a, fs, sr, Lr, cx, cy, iv, ok, hc, eterm, emove, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr, cap, hd, hfs, hvv, ha))

def Mv.mv.ret.fun.call(extra, x, st, v, q, k, g, b, fs, iv, ok, hc, cap, hd):
  +fr = {A.AF{A.FK.fun{}, q, k, g, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +ef1 = MvC.cl.fix_fi(x, st, MvC.cl.h_fix(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh))
  +ds = Hp.Cx.ds(x)
  +h12 = K.bool.and_l(A.AFs.ok(ds, Con{fr, fs}) && (Bool.not(True{}) || El.Eval.vals(ds, v, False{})), C.Canon.is(A.AS.term(s0)), ok)
  +hafs = K.bool.and_l(A.AFs.ok(ds, Con{fr, fs}), Bool.not(True{}) || El.Eval.vals(ds, v, False{}), h12)
  +hvv = {K.bool.and_r(A.AFs.ok(ds, Con{fr, fs}), Bool.not(True{}) || El.Eval.vals(ds, v, False{}), h12) : {El.Eval.vals(ds, v, False{}) == True{} : Bool}}
  +hfr = K.bool.and_l(A.AF.ok(ds, fr), A.AFs.ok(ds, fs), hafs)
  +hfs = K.bool.and_r(A.AF.ok(ds, fr), A.AFs.ok(ds, fs), hafs)
  +hvg = K.bool.and_r(El.Quan.live(q), El.Eval.vals(ds, g, False{}), hfr)
  +ha = K.bool.or_r(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, v, False{}), hvv)
  cr.ret_fun_to_redex(R.Funcs(extra), x, st, v, q, k, g, b, fs, Mv.Budget.c(x, st, s0, cap), Mv.NextMC(x, st, s0, cap), Mv.HaltM(x, s0), iv,
    +sr => +Lr => +cx => +cy => +hHr => +hrx => +hry => +hrq => +_ => +hlr => +enxr => +efr => +hstatr =>
      cr.call(extra, x, st, s0, q, g, v, fs, sr, Lr, cx, cy, iv, ok, hc, {==}, {==}, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr, cap, hd, hfs, hvg, ha))
