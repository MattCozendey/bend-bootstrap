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

# (a local def, so that chkdefs finds this file's law fills)
def cr.file() -> Unit:
  Unit{}

def Mv.mv.ret.app.call(extra, x, st, v, kind, q, k, a, b, fs, iv, ok, hk, hs, hc):
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +o = A.AM.redex(Hp.Cx.ds(x), q, v, a, fs)
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +ef1 = MvC.cl.fix_fi(x, st, MvC.cl.h_fix(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh))
  +eterm = Equal.cong(Bk.Term, Bk.Term, z => A.AF.plugs(fs, z), A.AF.plug(fr, v), Bk.Term.App{q, v, a}, MvC.cl.kind_app_plug(kind, q, k, v, a, b, hk))
  +emove = MvC.cl.kind_app_move(kind, Hp.Cx.ds(x), q, k, v, a, b, fs, hk, hs)
  +hok = A.am.ok(Hp.Cx.ds(x), False{}, s0, K.bool.and_i(A.AS.ok0(Hp.Cx.ds(x), s0), True{}, ok, {==}))
  MvC.rd.lift(extra, Mc.M.ret(), x, st, s0, o, (%emove : {A.AO.ok(Hp.Cx.ds(x), s0, _) == True{} : Bool}; hok),
    MvC.cl.ret_app_to_redex(R.Funcs(extra), x, st, v, kind, q, k, a, b, fs, Mv.Next(x, st, s0, o), Mv.Halt(o), iv, hk, hs,
      +sr => +Lr => +cx => +cy => +hHr => +hrx => +hry => +hrq => +_ => +hlr => +enxr => +efr => +hstatr =>
        MvC.cl.redex_call(extra, x, st, s0, q, v, a, fs, sr, Lr, cx, cy, iv, ok, hc, eterm, emove, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr)))

def Mv.mv.ret.fun.call(extra, x, st, v, q, k, g, b, fs, iv, ok, hc):
  +fr = {A.AF{A.FK.fun{}, q, k, g, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +o = A.AM.redex(Hp.Cx.ds(x), q, g, v, fs)
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +ef1 = MvC.cl.fix_fi(x, st, MvC.cl.h_fix(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh))
  +hok = A.am.ok(Hp.Cx.ds(x), False{}, s0, K.bool.and_i(A.AS.ok0(Hp.Cx.ds(x), s0), True{}, ok, {==}))
  MvC.rd.lift(extra, Mc.M.ret(), x, st, s0, o, hok,
    MvC.cl.ret_fun_to_redex(R.Funcs(extra), x, st, v, q, k, g, b, fs, Mv.Next(x, st, s0, o), Mv.Halt(o), iv,
      +sr => +Lr => +cx => +cy => +hHr => +hrx => +hry => +hrq => +_ => +hlr => +enxr => +efr => +hstatr =>
        MvC.cl.redex_call(extra, x, st, s0, q, g, v, fs, sr, Lr, cx, cy, iv, ok, hc, {==}, {==}, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr)))
