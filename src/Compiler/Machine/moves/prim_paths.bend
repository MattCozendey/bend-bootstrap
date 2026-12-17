# compiler: the prim fast paths of M.redex (M.prim1, M.prim2)
# ===========================================================
# Each fast path either leaves wok = 0 and the state fit for the generic call
# path (pp.Fail), or sets wok != 0 after a valid multi-step AM move (pp.Done).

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
import ../prims/impl.bend as PrP

def pp.file() -> Unit:
  Unit{}

# the fast path did nothing that the generic call path sees: wok = 0, and the
# premises of the call path (cl.redex_call) hold of the new state
def pp.Fail(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32) -> Cr.Cir.State -> Type:
  s2 => {Lg.Reg(s2, Mc.R.wok()) == Some{0} : Maybe<&2, U32>} &
    {Lg.St.first(s2) == Lg.St.first(st) : U32} &
    {Lg.St.next(s2) == Lg.St.next(st) : U32} &
    {Nat.is_le(Me.Stat(s2), Me.Stat(st)) == True{} : Bool} &
    {Lg.Reg(s2, Mc.R.x()) == Some{cx} : Maybe<&2, U32>} &
    {Lg.Reg(s2, Mc.R.y()) == Some{cy} : Maybe<&2, U32>} &
    {Lg.Reg(s2, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>} &
    {Hp.H(x, s2, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}

# the fast path ran the redex: wok != 0, after a valid multi-step move from s0
def pp.Done(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS) -> Cr.Cir.State -> Type:
  s2 => &w:U32 -> {Lg.Reg(s2, Mc.R.wok()) == Some{w} : Maybe<&2, U32>} &
    {U32.is_zero(w) == False{} : Bool} &
    Mv.NextM(x, st, s0)(s2)

def pp.Post(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32) -> Cr.Cir.State -> Type:
  s2 => Or(pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(s2), pp.Done(x, st, s0)(s2))

# M.prim1: x holds a Ref whose prim id (field 3, low 8 bits) is not 0, and q != 0
def pp.prim1(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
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
  +hq: {U32.is_eq(Mc.Img.quan(q), 0) == False{} : Bool},
  +htag: {U32.is_eq(Hp.Tg(Lg.St.cells(sr), cx), Mc.T.ref()) == True{} : Bool},
  +hp0: {U32.is_eq(U32.and(Hp.Fd(3n, Lg.St.cells(sr), cx), 255), 0) == False{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.prim1(), sr, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H):
  ?TODO

# M.prim2: x holds App q1 (Ref k) z with q1 != 0 and prim id of Ref k >= 12, and q != 0
def pp.prim2(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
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
  +hq: {U32.is_eq(Mc.Img.quan(q), 0) == False{} : Bool},
  +htag: {U32.is_eq(Hp.Tg(Lg.St.cells(sr), cx), Mc.T.app()) == True{} : Bool},
  +hqx: {U32.is_eq(Hp.Qn(Lg.St.cells(sr), cx), 0) == False{} : Bool},
  +htag2: {U32.is_eq(Hp.Tg(Lg.St.cells(sr), Hp.Fd(2n, Lg.St.cells(sr), cx)), Mc.T.ref()) == True{} : Bool},
  +hp12: {U32.is_le(12, U32.and(Hp.Fd(3n, Lg.St.cells(sr), Hp.Fd(2n, Lg.St.cells(sr), cx)), 255)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.prim2(), sr, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H):
  ?TODO

# Semantics: Steps of the redex lift to a valid multi-step move
# -------------------------------------------------------------

def pp.mplug(fs: List<&2, A.AF>, r: Maybe<Bk.Term>) -> Maybe<Bk.Term>:
  match r:
    case None{}:
      None{}
    case Some{t}:
      Some{A.AF.plugs(fs, t)}

def pp.is_some(r: Maybe<Bk.Term>) -> Bool:
  match r:
    case None{}:
      False{}
    case Some{_}:
      True{}

def pp.none_some(+v: Bk.Term, +e: {None{} == Some{v} : Maybe<Bk.Term>}) -> Empty:
  K.bool.ff(Empty, Equal.cong(Maybe<Bk.Term>, Bool, z => pp.is_some(z), None{}, Some{v}, e))

def pp.run_none(n: Nat, +ds: List<&2, Bk.Def>, +v: Bk.Term,
  +e: {El.Eval.run(n, ds, None{}) == Some{v} : Maybe<Bk.Term>}) -> Empty:
  match n:
    case 0n:
      pp.none_some(v, e)
    case 1n+m:
      pp.none_some(v, e)

def pp.fix_step(+m: Nat, +ds: List<&2, Bk.Def>, +fs: List<&2, A.AF>, +t: Bk.Term, r: Maybe<Bk.Term>, +v: Bk.Term,
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  +er: {El.Eval.step(ds, t) == r : Maybe<Bk.Term>},
  +e: {El.Eval.run(m, ds, r) == Some{v} : Maybe<Bk.Term>},
  +ih: {El.Eval.run(m, ds, pp.mplug(fs, r)) == Some{A.AF.plugs(fs, v)} : Maybe<Bk.Term>}) ->
  {El.Eval.run(m, ds, El.Eval.step(ds, A.AF.plugs(fs, t))) == Some{A.AF.plugs(fs, v)} : Maybe<Bk.Term>}:
  match r:
    case None{}:
      Empty.absurd({El.Eval.run(m, ds, El.Eval.step(ds, A.AF.plugs(fs, t))) == Some{A.AF.plugs(fs, v)} : Maybe<Bk.Term>}, pp.run_none(m, ds, v, e))
    case Some{+t2}:
      +hst = AP.am.plugs.step(ds, fs, t, t2, hfs, er)
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, A.AF.plugs(fs, t)), Some{A.AF.plugs(fs, t2)}, hst) :
        {El.Eval.run(m, ds, _) == Some{A.AF.plugs(fs, v)} : Maybe<Bk.Term>}
      ih

def pp.run_plugs(n: Nat, +ds: List<&2, Bk.Def>, +fs: List<&2, A.AF>, r: Maybe<Bk.Term>, +v: Bk.Term,
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  +e: {El.Eval.run(n, ds, r) == Some{v} : Maybe<Bk.Term>}) ->
  {El.Eval.run(n, ds, pp.mplug(fs, r)) == Some{A.AF.plugs(fs, v)} : Maybe<Bk.Term>}:
  match n:
    case 0n:
      Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => pp.mplug(fs, z), r, Some{v}, e)
    case 1n++m:
      match r:
        case None{}:
          Empty.absurd({None{} == Some{A.AF.plugs(fs, v)} : Maybe<Bk.Term>}, pp.run_none(1n+m, ds, v, e))
        case Some{+t}:
          pp.fix_step(m, ds, fs, t, El.Eval.step(ds, t), v, hfs, {==}, e,
            pp.run_plugs(m, ds, fs, El.Eval.step(ds, t), v, hfs, e))

# a valid multi-step move to AS{True, r, fs} from Steps of the focus u
def pp.multi(+ds: List<&2, Bk.Def>, +s0: A.AS, +fs: List<&2, A.AF>, +u: Bk.Term, +r: Bk.Term,
  +et: {A.AS.term(s0) == A.AF.plugs(fs, u) : Bk.Term},
  +ok: {A.AS.ok0(ds, s0) == True{} : Bool},
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  hst: Pr.Steps(ds, u, r),
  +hv: {El.Eval.vals(ds, r, False{}) == True{} : Bool},
  +hcr: {C.Canon.term(r, 0n) == r : Bk.Term}) ->
  A.AO.ok_multi(ds, s0, A.AO.next{A.AS{True{}, r, fs}}):
  PrP.e.steps_elim(ds, u, r, A.AO.ok_multi(ds, s0, A.AO.next{A.AS{True{}, r, fs}}), hst, +k => +ek =>
      +hcan0 = K.bool.and_r(A.AFs.ok(ds, A.AS.fs(s0)) && (Bool.not(A.AS.ret(s0)) || El.Eval.vals(ds, A.AS.focus(s0), False{})),
        C.Canon.is(A.AS.term(s0)), ok)
      +hcf = C.term.is_eq_ok(C.Canon.term(A.AF.plugs(fs, u), 0n), A.AF.plugs(fs, u),
        Equal.trans(Bool, C.Canon.is(A.AF.plugs(fs, u)), C.Canon.is(A.AS.term(s0)), True{},
          AP.am.cong.canon_is(A.AF.plugs(fs, u), A.AS.term(s0), Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, u), et)),
          hcan0))
      +he = AP.am.p2.snd({C.Canon.term(u, 0n) == u : Bk.Term},
        {C.Canon.term(A.AF.plugs(fs, r), 0n) == A.AF.plugs(fs, C.Canon.term(r, 0n)) : Bk.Term},
        AP.am.plugs.canon(fs, u, r, hcf))
      +hcr2 : {C.Canon.term(A.AF.plugs(fs, r), 0n) == A.AF.plugs(fs, r) : Bk.Term} =
        Equal.trans(Bk.Term, C.Canon.term(A.AF.plugs(fs, r), 0n), A.AF.plugs(fs, C.Canon.term(r, 0n)), A.AF.plugs(fs, r),
          he, Equal.cong(Bk.Term, Bk.Term, z => A.AF.plugs(fs, z), C.Canon.term(r, 0n), r, hcr))
      +hcan2 : {C.Canon.is(A.AF.plugs(fs, r)) == True{} : Bool} =
        (%Equal.sym(Bk.Term, C.Canon.term(A.AF.plugs(fs, r), 0n), A.AF.plugs(fs, r), hcr2) :
          {C.Term.is_eq(_, A.AF.plugs(fs, r)) == True{} : Bool}; C.term.is_eq_refl(A.AF.plugs(fs, r)))
      +hrun = pp.run_plugs(1n+k, ds, fs, Some{u}, r, hfs, ek)
      +hcs : {C.CSteps(1n+k, ds, Some{A.AS.term(s0)}) == Some{A.AF.plugs(fs, r)} : Maybe<Bk.Term>} =
        (%Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, u), et) : {C.CSteps(1n+k, ds, Some{_}) == Some{A.AF.plugs(fs, r)} : Maybe<Bk.Term>};
          (%hcf : {C.CSteps(1n+k, ds, Some{_}) == Some{A.AF.plugs(fs, r)} : Maybe<Bk.Term>};
            (%Equal.sym(Maybe<Bk.Term>, C.CSteps(1n+k, ds, Some{C.Canon.term(A.AF.plugs(fs, u), 0n)}), C.Canon.opt(El.Eval.steps(1n+k, ds, A.AF.plugs(fs, u))),
                C.canon.steps(1n+k, ds, A.AF.plugs(fs, u))) : {_ == Some{A.AF.plugs(fs, r)} : Maybe<Bk.Term>};
              (%Equal.sym(Maybe<Bk.Term>, El.Eval.run(1n+k, ds, Some{A.AF.plugs(fs, u)}), Some{A.AF.plugs(fs, r)}, hrun) :
                {C.Canon.opt(_) == Some{A.AF.plugs(fs, r)} : Maybe<Bk.Term>};
                Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z}, C.Canon.term(A.AF.plugs(fs, r), 0n), A.AF.plugs(fs, r), hcr2)))))
      +htm : {C.Tm.is(C.CSteps(1n+k, ds, Some{A.AS.term(s0)}), A.AF.plugs(fs, r)) == True{} : Bool} =
        (%Equal.sym(Maybe<Bk.Term>, C.CSteps(1n+k, ds, Some{A.AS.term(s0)}), Some{A.AF.plugs(fs, r)}, hcs) :
          {C.Tm.is(_, A.AF.plugs(fs, r)) == True{} : Bool}; C.term.is_eq_refl(A.AF.plugs(fs, r)))
      +hok2 = AP.am.and.i(A.AFs.ok(ds, fs) && El.Eval.vals(ds, r, False{}), C.Canon.is(A.AF.plugs(fs, r)),
        AP.am.and.i(A.AFs.ok(ds, fs), El.Eval.vals(ds, r, False{}), hfs, hv), hcan2)
      (k, AP.am.and.i(A.AS.ok0(ds, A.AS{True{}, r, fs}),
        Bool.or(A.AO.adm(s0, A.AS{True{}, r, fs}), C.Tm.is(C.CSteps(1n+k, ds, Some{A.AS.term(s0)}), A.AF.plugs(fs, r))),
        hok2, AP.am.or.r(A.AO.adm(s0, A.AS{True{}, r, fs}), C.Tm.is(C.CSteps(1n+k, ds, Some{A.AS.term(s0)}), A.AF.plugs(fs, r)), htm))))

# The success tail: when wok: dec y; dec x; focus = n; mode = 1
# --------------------------------------------------------------

# after the compute part: wok != 0, n holds the result r (an owned root), x and
# y still hold g and a; r is reached by a valid multi-step move from s0
def pp.Mid(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +cx: U32, +cy: U32) -> Cr.Cir.State -> Type:
  sc => &cn:U32 -> &r:Bk.Term -> &Lc:List<&2, U32> -> &w:U32 -> &kk:Nat ->
    {Lg.Reg(sc, Mc.R.wok()) == Some{w} : Maybe<&2, U32>} &
    {U32.is_zero(w) == False{} : Bool} &
    {Lg.Reg(sc, Mc.R.n()) == Some{cn} : Maybe<&2, U32>} &
    {Lg.Reg(sc, Mc.R.x()) == Some{cx} : Maybe<&2, U32>} &
    {Lg.Reg(sc, Mc.R.y()) == Some{cy} : Maybe<&2, U32>} &
    {Lg.St.first(sc) == Lg.St.first(st) : U32} &
    {R.Hw(st, sc, Hp.Cx.fi(x), kk) == True{} : Bool} &
    N.Le(kk, Me.Need(Hp.Cx.ds(x), st, s0)) &
    {Nat.is_le(Me.Stat(sc), Me.Stat(st)) == True{} : Bool} &
    {Hp.H(x, sc, Lc, [Hp.Rt{cn, 0n, r}, Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} &
    A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, r, fs}})

def pp.tail_stmt() -> Cr.Cir.Stmt:
  Mc.M.when(Mc.M.g(Mc.R.wok()), Mc.M.do([
    Mc.M.dec(Mc.R.y()),
    Mc.M.dec(Mc.R.x()),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())),
    Mc.M.set(Mc.R.mode(), Mc.M.c(1))]))

# focus = n; mode = 1, with wok kept: the Done side of pp.Post
def pp.finish1(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
  +sc: Cr.Cir.State, +Lc: List<&2, U32>, +cn: U32, +r: Bk.Term, +w: U32, +k: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efc: {Lg.St.first(sc) == Lg.St.first(st) : U32},
  +hhw: {R.Hw(st, sc, Hp.Cx.fi(x), k) == True{} : Bool},
  hk: N.Le(k, Me.Need(Hp.Cx.ds(x), st, s0)),
  +hstat: {Nat.is_le(Me.Stat(sc), Me.Stat(st)) == True{} : Bool},
  +hrn: {Lg.Reg(sc, Mc.R.n()) == Some{cn} : Maybe<&2, U32>},
  +hrw: {Lg.Reg(sc, Mc.R.wok()) == Some{w} : Maybe<&2, U32>},
  +hw: {U32.is_zero(w) == False{} : Bool},
  +hH: {Hp.H(x, sc, Lc, [Hp.Rt{cn, 0n, r}], fs, []) == True{} : Bool},
  hm: A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, r, fs}})) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
    sc, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H):
  +bud = Me.Budget(x, st, s0)
  -Q = pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy)
  +hfix = MvC.cl.h_fix(x, sc, Lc, [Hp.Rt{cn, 0n, r}], fs, [], hH)
  +hn = MvC.cl.fix_nregs(x, sc, hfix)
  +lt_f = MvC.cl.reg_lt(x, sc, Mc.R.focus(), hfix, {==})
  +s1 = Lg.St.set(sc, Mc.R.focus(), cn)
  +hn1 = Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(sc), Mc.Mach.regs(), Lg.nregs.set(sc, Mc.R.focus(), cn), hn)
  +lt_m1 = {(%Equal.sym(Nat, Lg.St.nregs(s1), Mc.Mach.regs(), hn1) : {Nat.is_lt(Mc.R.mode(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.mode(), Lg.St.nregs(s1)) == True{} : Bool}}
  +s2 = Lg.St.set(s1, Mc.R.mode(), 1)
  +hH2 = Hp.h.set(x, s1, Lc, [Hp.Rt{cn, 0n, r}], fs, [], Mc.R.mode(), 1,
    Hp.h.set(x, sc, Lc, [Hp.Rt{cn, 0n, r}], fs, [], Mc.R.focus(), cn, hH, {==}), {==})
  +hfoc2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.focus()), Lg.Reg(s1, Mc.R.focus()), Some{cn},
    MvC.cl.reg_set_ne(s1, Mc.R.mode(), 1, Mc.R.focus(), lt_m1, {==}), MvC.cl.reg_set_eq(sc, Mc.R.focus(), cn, lt_f))
  +hmod2 = MvC.cl.reg_set_eq(s1, Mc.R.mode(), 1, lt_m1)
  +hrw2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.wok()), Lg.Reg(s1, Mc.R.wok()), Some{w},
    MvC.cl.reg_set_ne(s1, Mc.R.mode(), 1, Mc.R.wok(), lt_m1, {==}),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.wok()), Lg.Reg(sc, Mc.R.wok()), Some{w},
      MvC.cl.reg_set_ne(sc, Mc.R.focus(), cn, Mc.R.wok(), lt_f, {==}), hrw))
  +ef2 = Equal.trans(U32, Lg.St.first(s2), Lg.St.first(s1), Lg.St.first(st),
    MvC.cl.st_first_set(s1, Mc.R.mode(), 1), Equal.trans(U32, Lg.St.first(s1), Lg.St.first(sc), Lg.St.first(st), MvC.cl.st_first_set(sc, Mc.R.focus(), cn), efc))
  +enx2 = Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(sc),
    Lg.next.set(s1, Mc.R.mode(), 1), Lg.next.set(sc, Mc.R.focus(), cn))
  +hhw2 = {(%Equal.sym(U32, Lg.St.next(s2), Lg.St.next(sc), enx2) :
    {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), k))) == True{} : Bool}; hhw) :
    {R.Hw(st, s2, Hp.Cx.fi(x), k) == True{} : Bool}}
  +estat2 = Equal.trans(Nat, Me.Stat(s2), Me.Stat(s1), Me.Stat(sc),
    MvC.cl.st_stat_set(s1, Mc.R.mode(), 1), MvC.cl.st_stat_set(sc, Mc.R.focus(), cn))
  +hstat2 = {(%Equal.sym(Nat, Me.Stat(s2), Me.Stat(sc), estat2) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstat) :
    {Nat.is_le(Me.Stat(s2), Me.Stat(st)) == True{} : Bool}}
  hnext = MvC.cl.finish_next(x, st, s0, s2, Lc, True{}, r, fs, cn, k, ef1, ef2, hhw2, hk, hstat2, hmod2, hfoc2, hH2)
  MvC.cl.tot_seq_set(funcs, Mc.R.focus(), Mc.M.g(Mc.R.n()), Mc.M.do([Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
    sc, bud, Q, H, cn, hrn, lt_f,
    MvC.cl.tot_set1(funcs, Mc.R.mode(), Mc.M.c(1), s1, bud, Q, H, 1, {==}, lt_m1,
      Inr{(w, (hrw2, (hw, (A.AS{True{}, r, fs}, (hm, hnext)))))}))

def pp.tail_mid(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
  +sc: Cr.Cir.State, +cn: U32, +r: Bk.Term, +Lc: List<&2, U32>, +w: U32, +kk: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hrw: {Lg.Reg(sc, Mc.R.wok()) == Some{w} : Maybe<&2, U32>},
  +hw: {U32.is_zero(w) == False{} : Bool},
  +hrn: {Lg.Reg(sc, Mc.R.n()) == Some{cn} : Maybe<&2, U32>},
  +hrx: {Lg.Reg(sc, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sc, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +efc: {Lg.St.first(sc) == Lg.St.first(st) : U32},
  +hhw: {R.Hw(st, sc, Hp.Cx.fi(x), kk) == True{} : Bool},
  hk: N.Le(kk, Me.Need(Hp.Cx.ds(x), st, s0)),
  +hstat: {Nat.is_le(Me.Stat(sc), Me.Stat(st)) == True{} : Bool},
  +hH: {Hp.H(x, sc, Lc, [Hp.Rt{cn, 0n, r}, Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  hm: A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, r, fs}})) ->
  Lg.Tot.with(R.Funcs(extra), pp.tail_stmt(), sc, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H):
  +bud = Me.Budget(x, st, s0)
  -Q = pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy)
  +hH2a = Hp.h.rts_swap(x, sc, Lc, [Hp.Rt{cn, 0n, r}], Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}, [], fs, [], hH)
  +hH2b = Hp.h.rts_swap(x, sc, Lc, [], Hp.Rt{cn, 0n, r}, Hp.Rt{cy, 0n, a}, [Hp.Rt{cx, 0n, g}], fs, [], hH2a)
  tdec1 = R.dec.spec(extra, x, sc, Lc, [Hp.Rt{cn, 0n, r}, Hp.Rt{cx, 0n, g}], fs, [], Mc.R.y(), cy, 0n, a, hH2b, hry)
  MvC.cl.tot_if_t(R.Funcs(extra), Mc.M.g(Mc.R.wok()), Mc.M.do([
      Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
    Cr.Cir.Stmt.nop{}, sc, bud, Q, H, w, hrw, hw,
    MvC.cl.tot_bind_ex(R.Funcs(extra), Mc.M.dec(Mc.R.y()),
      Mc.M.do([Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
      sc, 0n, bud,
      s3 => L3 => {Hp.H(x, s3, L3, [Hp.Rt{cn, 0n, r}, Hp.Rt{cx, 0n, g}], fs, []) &&
        R.Kept(sc, s3, L3, []) && R.Shrunk(L3, Lc) && U32.is_eq(Lg.St.next(s3), Lg.St.next(sc)) &&
        Nat.is_le(Me.Stat(s3), Me.Stat(sc)) && I.ImgOK.agree(x, Lg.St.cells(sc), Lg.St.cells(s3)) == True{} : Bool},
      Q, H, MvC.cl.le_zero(bud), tdec1,
      +s3 => +L3 => +hq3 =>
        +p1 = Hp.H(x, s3, L3, [Hp.Rt{cn, 0n, r}, Hp.Rt{cx, 0n, g}], fs, [])
        +p2 = R.Kept(sc, s3, L3, [])
        +p3 = R.Shrunk(L3, Lc)
        +p4 = U32.is_eq(Lg.St.next(s3), Lg.St.next(sc))
        +p5 = Nat.is_le(Me.Stat(s3), Me.Stat(sc))
        +hp15 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, I.ImgOK.agree(x, Lg.St.cells(sc), Lg.St.cells(s3)), hq3)
        +hp14 = K.bool.and_l(p1 && p2 && p3 && p4, p5, hp15)
        +hp13 = K.bool.and_l(p1 && p2 && p3, p4, hp14)
        +hp12 = K.bool.and_l(p1 && p2, p3, hp13)
        +hH3 = K.bool.and_l(p1, p2, hp12)
        +hsame3 = K.bool.and_r(Hp.Agree(L3, Lg.St.cells(sc), Lg.St.cells(s3)), R.Same(sc, s3, []), K.bool.and_r(p1, p2, hp12))
        +enx3 = MvC.cl.u32_eq_ok(Lg.St.next(s3), Lg.St.next(sc), K.bool.and_r(p1 && p2 && p3, p4, hp14))
        +ef3 = Equal.trans(U32, Lg.St.first(s3), Lg.St.first(sc), Lg.St.first(st), MvC.cl.same_first(sc, s3, [], hsame3), efc)
        +hstat3 = MvC.cl.le_trans(Me.Stat(s3), Me.Stat(sc), Me.Stat(st), K.bool.and_r(p1 && p2 && p3 && p4, p5, hp15), hstat)
        +hrn3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.n()), Lg.Reg(sc, Mc.R.n()), Some{cn}, MvC.cl.same_reg(sc, s3, [], Mc.R.n(), hsame3, {==}), hrn)
        +hrx3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.x()), Lg.Reg(sc, Mc.R.x()), Some{cx}, MvC.cl.same_reg(sc, s3, [], Mc.R.x(), hsame3, {==}), hrx)
        +hrw3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.wok()), Lg.Reg(sc, Mc.R.wok()), Some{w}, MvC.cl.same_reg(sc, s3, [], Mc.R.wok(), hsame3, {==}), hrw)
        +hH3s = Hp.h.rts_swap(x, s3, L3, [], Hp.Rt{cn, 0n, r}, Hp.Rt{cx, 0n, g}, [], fs, [], hH3)
        tdec2 = R.dec.spec(extra, x, s3, L3, [Hp.Rt{cn, 0n, r}], fs, [], Mc.R.x(), cx, 0n, g, hH3s, hrx3)
        MvC.cl.tot_bind_ex(R.Funcs(extra), Mc.M.dec(Mc.R.x()),
          Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
          s3, 0n, bud,
          s4 => L4 => {Hp.H(x, s4, L4, [Hp.Rt{cn, 0n, r}], fs, []) &&
            R.Kept(s3, s4, L4, []) && R.Shrunk(L4, L3) && U32.is_eq(Lg.St.next(s4), Lg.St.next(s3)) &&
            Nat.is_le(Me.Stat(s4), Me.Stat(s3)) && I.ImgOK.agree(x, Lg.St.cells(s3), Lg.St.cells(s4)) == True{} : Bool},
          Q, H, MvC.cl.le_zero(bud), tdec2,
          +s4 => +L4 => +hq4 =>
            +r1 = Hp.H(x, s4, L4, [Hp.Rt{cn, 0n, r}], fs, [])
            +r2 = R.Kept(s3, s4, L4, [])
            +r3 = R.Shrunk(L4, L3)
            +r4 = U32.is_eq(Lg.St.next(s4), Lg.St.next(s3))
            +r5 = Nat.is_le(Me.Stat(s4), Me.Stat(s3))
            +hr15 = K.bool.and_l(r1 && r2 && r3 && r4 && r5, I.ImgOK.agree(x, Lg.St.cells(s3), Lg.St.cells(s4)), hq4)
            +hr14 = K.bool.and_l(r1 && r2 && r3 && r4, r5, hr15)
            +hr13 = K.bool.and_l(r1 && r2 && r3, r4, hr14)
            +hr12 = K.bool.and_l(r1 && r2, r3, hr13)
            +hH4 = K.bool.and_l(r1, r2, hr12)
            +hsame4 = K.bool.and_r(Hp.Agree(L4, Lg.St.cells(s3), Lg.St.cells(s4)), R.Same(s3, s4, []), K.bool.and_r(r1, r2, hr12))
            +enx4 = Equal.trans(U32, Lg.St.next(s4), Lg.St.next(s3), Lg.St.next(sc), MvC.cl.u32_eq_ok(Lg.St.next(s4), Lg.St.next(s3), K.bool.and_r(r1 && r2 && r3, r4, hr14)), enx3)
            +ef4 = Equal.trans(U32, Lg.St.first(s4), Lg.St.first(s3), Lg.St.first(st), MvC.cl.same_first(s3, s4, [], hsame4), ef3)
            +hstat4 = MvC.cl.le_trans(Me.Stat(s4), Me.Stat(s3), Me.Stat(st), K.bool.and_r(r1 && r2 && r3 && r4, r5, hr15), hstat3)
            +hrn4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.n()), Lg.Reg(s3, Mc.R.n()), Some{cn}, MvC.cl.same_reg(s3, s4, [], Mc.R.n(), hsame4, {==}), hrn3)
            +hrw4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wok()), Lg.Reg(s3, Mc.R.wok()), Some{w}, MvC.cl.same_reg(s3, s4, [], Mc.R.wok(), hsame4, {==}), hrw3)
            +hhw4 = MvC.cl.hw_trans(st, sc, s4, Hp.Cx.fi(x), kk, kk, kk, hhw,
              MvC.cl.hw_of_eq_next(sc, s4, Hp.Cx.fi(x), kk, enx4), MvC.cl.le_refl(kk), MvC.cl.le_refl(kk))
            pp.finish1(R.Funcs(extra), x, st, s0, q, g, a, fs, Lr, cx, cy, H, s4, L4, cn, r, w, kk,
              ef1, ef4, hhw4, hk, hstat4, hrn4, hrw4, hw, hH4, hm))))

# the Fail side: wok = 0 skips the tail
def pp.tail_fail(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
  +sc: Cr.Cir.State, f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(sc)) ->
  Lg.Tot.with(funcs, pp.tail_stmt(), sc, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H):
  (+hrw, rest) = f
  MvC.cl.tot_if_f(funcs, Mc.M.g(Mc.R.wok()), Mc.M.do([
      Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
    Cr.Cir.Stmt.nop{}, sc, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H, 0, hrw, {==},
    MvC.cl.tot_nop(funcs, sc, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H, Inl{(hrw, rest)}))

def pp.tail(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +sc: Cr.Cir.State, o: Or(pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(sc), pp.Mid(x, st, s0, g, a, fs, cx, cy)(sc))) ->
  Lg.Tot.with(R.Funcs(extra), pp.tail_stmt(), sc, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H):
  match o:
    case Inl{f}:
      pp.tail_fail(R.Funcs(extra), x, st, s0, q, g, a, fs, Lr, cx, cy, H, sc, f)
    case Inr{m}:
      (cn, r, Lc, w, kk, hrw, hw, hrn, hrx, hry, efc, hhw, hk, hstat, hH, hm) = m
      pp.tail_mid(extra, x, st, s0, q, g, a, fs, Lr, cx, cy, H, sc, cn, r, Lc, w, kk, ef1,
        hrw, hw, hrn, hrx, hry, efc, hhw, hk, hstat, hH, hm)

# Compute steps: Fail kept by scratch sets; Res: the result in n
# ---------------------------------------------------------------

def pp.hw_set(+st: Cr.Cir.State, +u: Cr.Cir.State, +r: Nat, +v: U32, +fi: U32, +k: Nat,
  +h: {R.Hw(st, u, fi, k) == True{} : Bool}) -> {R.Hw(st, Lg.St.set(u, r, v), fi, k) == True{} : Bool}:
  %Equal.sym(U32, Lg.St.next(Lg.St.set(u, r, v)), Lg.St.next(u), Lg.next.set(u, r, v)) :
    {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), k))) == True{} : Bool}
  h

def pp.stat_set(+st: Cr.Cir.State, +u: Cr.Cir.State, +r: Nat, +v: U32,
  +h: {Nat.is_le(Me.Stat(u), Me.Stat(st)) == True{} : Bool}) -> {Nat.is_le(Me.Stat(Lg.St.set(u, r, v)), Me.Stat(st)) == True{} : Bool}:
  %Equal.sym(Nat, Me.Stat(Lg.St.set(u, r, v)), Me.Stat(u), MvC.cl.st_stat_set(u, r, v)) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}
  h

def pp.first_set(+st: Cr.Cir.State, +u: Cr.Cir.State, +r: Nat, +v: U32,
  +h: {Lg.St.first(u) == Lg.St.first(st) : U32}) -> {Lg.St.first(Lg.St.set(u, r, v)) == Lg.St.first(st) : U32}:
  Equal.trans(U32, Lg.St.first(Lg.St.set(u, r, v)), Lg.St.first(u), Lg.St.first(st), MvC.cl.st_first_set(u, r, v), h)

def pp.next_set(+st: Cr.Cir.State, +u: Cr.Cir.State, +r: Nat, +v: U32,
  +h: {Lg.St.next(u) == Lg.St.next(st) : U32}) -> {Lg.St.next(Lg.St.set(u, r, v)) == Lg.St.next(st) : U32}:
  Equal.trans(U32, Lg.St.next(Lg.St.set(u, r, v)), Lg.St.next(u), Lg.St.next(st), Lg.next.set(u, r, v), h)

def pp.reg_keep(+u: Cr.Cir.State, +r: Nat, +v: U32, +q: Nat, +w: U32,
  +hr: {Nat.is_lt(r, Lg.St.nregs(u)) == True{} : Bool}, +hne: {Nat.is_eq(r, q) == False{} : Bool},
  +h: {Lg.Reg(u, q) == Some{w} : Maybe<&2, U32>}) -> {Lg.Reg(Lg.St.set(u, r, v), q) == Some{w} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(u, r, v), q), Lg.Reg(u, q), Some{w}, MvC.cl.reg_set_ne(u, r, v, q, hr, hne), h)

# Fail is kept by a set of a scratch register (not wok, x, y, q, sp)
def pp.fail_set(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +r: Nat, +v: U32,
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.sp())) == True{} : Bool},
  +hrl: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool},
  +hn1: {Nat.is_eq(r, Mc.R.wok()) == False{} : Bool},
  +hn2: {Nat.is_eq(r, Mc.R.x()) == False{} : Bool},
  +hn3: {Nat.is_eq(r, Mc.R.y()) == False{} : Bool},
  +hn4: {Nat.is_eq(r, Mc.R.q()) == False{} : Bool},
  f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u)) -> pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(Lg.St.set(u, r, v)):
  (+hrw, f1) = f
  (+ef, f2) = f1
  (+enx, f3) = f2
  (+hstat, f4) = f3
  (+hrx, f5) = f4
  (+hry, f6) = f5
  (+hrq, +hH) = f6
  +hfix = MvC.cl.h_fix(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH)
  +lt = MvC.cl.reg_lt(x, u, r, hfix, hrl)
  (pp.reg_keep(u, r, v, Mc.R.wok(), 0, lt, hn1, hrw),
    (pp.first_set(st, u, r, v, ef),
    (pp.next_set(st, u, r, v, enx),
    (pp.stat_set(st, u, r, v, hstat),
    (pp.reg_keep(u, r, v, Mc.R.x(), cx, lt, hn2, hrx),
    (pp.reg_keep(u, r, v, Mc.R.y(), cy, lt, hn3, hry),
    (pp.reg_keep(u, r, v, Mc.R.q(), Mc.Img.quan(q), lt, hn4, hrq),
     Hp.h.set(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], r, v, hH, hr))))))))

# the result r is the owned root in n, from a valid multi-step move
def pp.Res(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +cx: U32, +cy: U32, +r: Bk.Term) -> Cr.Cir.State -> Type:
  u => &cn:U32 -> &Lc:List<&2, U32> -> &kk:Nat ->
    {Lg.Reg(u, Mc.R.n()) == Some{cn} : Maybe<&2, U32>} &
    {Lg.Reg(u, Mc.R.x()) == Some{cx} : Maybe<&2, U32>} &
    {Lg.Reg(u, Mc.R.y()) == Some{cy} : Maybe<&2, U32>} &
    {Lg.St.first(u) == Lg.St.first(st) : U32} &
    {R.Hw(st, u, Hp.Cx.fi(x), kk) == True{} : Bool} &
    N.Le(kk, Me.Need(Hp.Cx.ds(x), st, s0)) &
    {Nat.is_le(Me.Stat(u), Me.Stat(st)) == True{} : Bool} &
    {Hp.H(x, u, Lc, [Hp.Rt{cn, 0n, r}, Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} &
    A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, r, fs}})

def pp.FM(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32) -> Cr.Cir.State -> Type:
  u => Or(pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u), pp.Mid(x, st, s0, g, a, fs, cx, cy)(u))

# set wok 1 after a Res
def pp.res_wok(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +r: Bk.Term, +u: Cr.Cir.State,
  res: pp.Res(x, st, s0, g, a, fs, cx, cy, r)(u)) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  (+cn, +Lc, +kk, +hrn, +hrx, +hry, +efc, +hhw, hk, +hstat, +hH, hm) = res
  +hfix = MvC.cl.h_fix(x, u, Lc, [Hp.Rt{cn, 0n, r}, Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH)
  +lt = MvC.cl.reg_lt(x, u, Mc.R.wok(), hfix, {==})
  MvC.cl.tot_set1(funcs, Mc.R.wok(), Mc.M.c(1), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, 1, {==}, lt,
    Inr{(cn, (r, (Lc, (1, (kk,
      (MvC.cl.reg_set_eq(u, Mc.R.wok(), 1, lt),
      ({==},
      (pp.reg_keep(u, Mc.R.wok(), 1, Mc.R.n(), cn, lt, {==}, hrn),
      (pp.reg_keep(u, Mc.R.wok(), 1, Mc.R.x(), cx, lt, {==}, hrx),
      (pp.reg_keep(u, Mc.R.wok(), 1, Mc.R.y(), cy, lt, {==}, hry),
      (pp.first_set(st, u, Mc.R.wok(), 1, efc),
      (pp.hw_set(st, u, Mc.R.wok(), 1, Hp.Cx.fi(x), kk, hhw),
      (hk,
      (pp.stat_set(st, u, Mc.R.wok(), 1, hstat),
      (Hp.h.set(x, u, Lc, [Hp.Rt{cn, 0n, r}, Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], Mc.R.wok(), 1, hH, {==}),
       hm)))))))))))))))})
