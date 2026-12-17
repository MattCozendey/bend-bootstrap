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
import ../routines/input.bend as RIn
import ./ret.bend as Ret
import ./call.bend as MvC
import ../routines/out.bend as RO
import ../prims/impl.bend as PrP
import ../../Codegen/sem_inline_prims.bend as IPr

def pp.file() -> Unit:
  Unit{}

# the fast path did nothing that the generic call path sees: wok = 0, and the
# premises of the call path (cl.redex_call) hold of the new state
def pp.Fail(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32) -> Cr.Cir.State -> Type:
  s2 => &h1:{Lg.Reg(s2, Mc.R.wok()) == Some{0} : Maybe<&2, U32>} ->
    &h2:{Lg.St.first(s2) == Lg.St.first(st) : U32} ->
    &h3:{Lg.St.next(s2) == Lg.St.next(st) : U32} ->
    &h4:{Nat.is_le(Me.Stat(s2), Me.Stat(st)) == True{} : Bool} ->
    &h5:{Lg.Reg(s2, Mc.R.x()) == Some{cx} : Maybe<&2, U32>} ->
    &h6:{Lg.Reg(s2, Mc.R.y()) == Some{cy} : Maybe<&2, U32>} ->
    &h7:{Lg.Reg(s2, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>} ->
    {Hp.H(x, s2, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}

# the fast path ran the redex: wok != 0, after a valid multi-step move from s0
def pp.Done(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS) -> Cr.Cir.State -> Type:
  s2 => &w:U32 -> {Lg.Reg(s2, Mc.R.wok()) == Some{w} : Maybe<&2, U32>} &
    {U32.is_zero(w) == False{} : Bool} &
    Mv.NextM(x, st, s0)(s2)

def pp.Post(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32) -> Cr.Cir.State -> Type:
  s2 => Or(pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(s2), pp.Done(x, st, s0)(s2))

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
  (+hrq, hH0) = f6
  +hH : {Hp.H(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} = hH0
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

def pp.mk_node_u32(+x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +k: U32,
  +hroom: {Hp.Room(x, s, L) == True{} : Bool}) ->
  {U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{Mc.M.h.u32(), 1, k, 0}), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s), R.Alloc.cell(s), Cr.Cir.Cell{Mc.M.h.u32(), 1, k, 0}), R.Alloc.cell(s)) &&
    R.Node.ok(x, R.Make.st(s, Mc.R.n(), Cr.Cir.Cell{Mc.M.h.u32(), 1, k, 0}), R.Alloc.cell(s), [], Hp.V.u32(k)) == True{} : Bool}:
  +hfix = K.bool.and_r(Hp.Part(x, s, L), Hp.Fix(x, s), hroom)
  +m = Lg.St.cells(s)
  +n = R.Alloc.cell(s)
  +cell = {Cr.Cir.Cell{Mc.M.h.u32(), 1, k, 0} : Cr.Cir.Cell}
  +s6 = R.Make.st(s, Mc.R.n(), cell)
  +ecell = Ret.rt.tp.mk_get(s, Mc.R.n(), cell)
  +ecell_set : {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, cell), n) == cell : Cr.Cir.Cell} = Ret.rt.sp.u32_get_set_eq(m, n, cell)
  +h0m = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, cell), n), cell, ecell_set)
  +hcounted = Ret.rt.tp.counted_new(Cr.Cir.Cells.set(m, n, cell), n, Mc.M.h.u32(), 20, h0m, {==}, {==}, {==}, {==})
  +hnx6 = RP.pr.u32_le_nat(Lg.St.next(s), Lg.St.next(s6), RP.pr.fresh_next_le(x, s, L, Mc.R.n(), cell, hroom))
  +hnpos6 = N.le_trans(1n, U32.to_nat(Lg.St.next(s)), U32.to_nat(Lg.St.next(s6)), RP.pr.next_pos(x, s, hfix), hnx6)
  +hno = Ret.rt.tp.node_u32(x, s6, n, k, Ret.rt.sp.fresh_nz(x, s, L, hroom), hnpos6, ecell)
  K.bool.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, cell), 1) && Hp.V.counted(Cr.Cir.Cells.set(m, n, cell), n),
    R.Node.ok(x, s6, n, [], Hp.V.u32(k)),
    K.bool.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, cell), 1), Hp.V.counted(Cr.Cir.Cells.set(m, n, cell), n), {==}, hcounted), hno)

def pp.mk_node_nat(+x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +k: U32,
  +hroom: {Hp.Room(x, s, L) == True{} : Bool}) ->
  {U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0}), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s), R.Alloc.cell(s), Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0}), R.Alloc.cell(s)) &&
    R.Node.ok(x, R.Make.st(s, Mc.R.n(), Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0}), R.Alloc.cell(s), [], Hp.V.nat(U32.to_nat(k))) == True{} : Bool}:
  +hfix = K.bool.and_r(Hp.Part(x, s, L), Hp.Fix(x, s), hroom)
  +m = Lg.St.cells(s)
  +n = R.Alloc.cell(s)
  +cell = {Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0} : Cr.Cir.Cell}
  +s6 = R.Make.st(s, Mc.R.n(), cell)
  +ecell = Ret.rt.tp.mk_get(s, Mc.R.n(), cell)
  +ecell_set : {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, cell), n) == cell : Cr.Cir.Cell} = Ret.rt.sp.u32_get_set_eq(m, n, cell)
  +h0m = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, cell), n), cell, ecell_set)
  +hcounted = Ret.rt.tp.counted_new(Cr.Cir.Cells.set(m, n, cell), n, Mc.M.h.nat(), 21, h0m, {==}, {==}, {==}, {==})
  +hnx6 = RP.pr.u32_le_nat(Lg.St.next(s), Lg.St.next(s6), RP.pr.fresh_next_le(x, s, L, Mc.R.n(), cell, hroom))
  +hnpos6 = N.le_trans(1n, U32.to_nat(Lg.St.next(s)), U32.to_nat(Lg.St.next(s6)), RP.pr.next_pos(x, s, hfix), hnx6)
  +hno = Ret.rt.u.node_nat(x, s6, n, k, Ret.rt.sp.fresh_nz(x, s, L, hroom), hnpos6, ecell)
  K.bool.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, cell), 1) && Hp.V.counted(Cr.Cir.Cells.set(m, n, cell), n),
    R.Node.ok(x, s6, n, [], Hp.V.nat(U32.to_nat(k))),
    K.bool.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, cell), 1), Hp.V.counted(Cr.Cir.Cells.set(m, n, cell), n), {==}, hcounted), hno)

def pp.mk_res_after(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +r: Bk.Term, +u: Cr.Cir.State,
  +cell: Cr.Cir.Cell, +hv: U32, +s6: Cr.Cir.State, +kk: Nat,
  +hns: {U32.is_ne(U32.and(hv, Mc.F.static()), 0) == False{} : Bool},
  +ehv: {Cr.Cir.Cell.get(0n, cell) == hv : U32},
  +ef: {Lg.St.first(u) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(u) == Lg.St.next(st) : U32},
  +hstat: {Nat.is_le(Me.Stat(u), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(u, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(u, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hH: {Hp.H(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hnode: {U32.is_eq(Cr.Cir.Cell.get(1n, cell), 1) && Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(u), R.Alloc.cell(u), cell), R.Alloc.cell(u)) &&
    R.Node.ok(x, R.Make.st(u, Mc.R.n(), cell), R.Alloc.cell(u), [], r) == True{} : Bool},
  hk: N.Le(kk, Me.Need(Hp.Cx.ds(x), st, s0)),
  +hl: {Nat.is_le(1n+List.length(&2, U32, Lr), kk) == True{} : Bool},
  pm: {s6 == R.Make.st(u, Mc.R.n(), cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(s6), 268435456) == True{} : Bool},
  hm: A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, r, fs}})) ->
  pp.Res(x, st, s0, g, a, fs, cx, cy, r)(s6):
  (+es6, +hnx6) = pm
  +s6m = R.Make.st(u, Mc.R.n(), cell)
  +n = R.Alloc.cell(u)
  +hnx_m : {U32.is_le(Lg.St.next(s6m), 268435456) == True{} : Bool} = (%es6 : {U32.is_le(Lg.St.next(_), 268435456) == True{} : Bool}; hnx6)
  +hroom = Ret.rt.h.room(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH)
  +hfix = Ret.rt.h.fix(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH)
  +lt_n = MvC.cl.reg_lt(x, u, Mc.R.n(), hfix, {==})
  +hH6 = R.h.node(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], Mc.R.n(), cell, [], r, hH, {==}, hnx_m, hnode)
  +hrn6 = R.make.regs(u, Mc.R.n(), cell, Mc.R.n(), lt_n)
  +hrx6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6m, Mc.R.x()), Lg.Reg(u, Mc.R.x()), Some{cx}, R.make.regs(u, Mc.R.n(), cell, Mc.R.x(), lt_n), hrx)
  +hry6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6m, Mc.R.y()), Lg.Reg(u, Mc.R.y()), Some{cy}, R.make.regs(u, Mc.R.n(), cell, Mc.R.y(), lt_n), hry)
  +ef6 = Equal.trans(U32, Lg.St.first(s6m), Lg.St.first(u), Lg.St.first(st), RP.pr.make_first(u, Mc.R.n(), cell), ef)
  +hns_cell : {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cell), Mc.F.static()), 0) == False{} : Bool} =
    (%Equal.sym(U32, Cr.Cir.Cell.get(0n, cell), hv, ehv) : {U32.is_ne(U32.and(_, Mc.F.static()), 0) == False{} : Bool}; hns)
  +hstat6 = MvC.cl.le_trans(Me.Stat(s6m), Me.Stat(u), Me.Stat(st), RP.pr.stat_make_le(x, u, Lr, Mc.R.n(), cell, hroom, hns_cell), hstat)
  +hhw_make = RP.pr.hw_make(x, u, Lr, Mc.R.n(), cell, hroom)
  +hhw6 = MvC.cl.hw_trans(st, u, s6m, Hp.Cx.fi(x), kk, 1n+List.length(&2, U32, Lr), kk,
    MvC.cl.hw_of_eq_next(st, u, Hp.Cx.fi(x), kk, enx), hhw_make, MvC.cl.le_refl(kk), hl)
  %Equal.sym(Cr.Cir.State, s6, s6m, es6) : pp.Res(x, st, s0, g, a, fs, cx, cy, r)(_)
  (n, (Con{n, Lr}, (kk, (hrn6, (hrx6, (hry6, (ef6, (hhw6, (hk, (hstat6, (hH6, hm)))))))))))

# M.make(n, ...) of a new cell that reads as r: a Res
def pp.mk_res(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +r: Bk.Term, +u: Cr.Cir.State,
  +h: Cr.Cir.Expr, +ea: Cr.Cir.Expr, +eb: Cr.Cir.Expr, +hv: U32, +av: U32, +bv: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +he: {R.Evs([h, ea, eb], x, u, Lr, []) == Some{[hv, av, bv]} : Maybe<&2, List<&2, U32>>},
  +hns: {U32.is_ne(U32.and(hv, Mc.F.static()), 0) == False{} : Bool},
  hnode: @+hroom: {Hp.Room(x, u, Lr) == True{} : Bool} ->
    {U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{hv, 1, av, bv}), 1) &&
      Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(u), R.Alloc.cell(u), Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(u)) &&
      R.Node.ok(x, R.Make.st(u, Mc.R.n(), Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(u), [], r) == True{} : Bool},
  hm: A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, r, fs}})) ->
  Lg.Tot.with(funcs, Mc.M.make(Mc.R.n(), h, ea, eb), u, Me.Budget(x, st, s0), pp.Res(x, st, s0, g, a, fs, cx, cy, r), Lg.No):
  (+hrw, f1) = f
  (+ef, f2) = f1
  (+enx, f3) = f2
  (+hstat, f4) = f3
  (+hrx, f5) = f4
  (+hry, f6) = f5
  (+hrq, hH0) = f6
  +hH : {Hp.H(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} = hH0
  +bud = Me.Budget(x, st, s0)
  +cell = {Cr.Cir.Cell{hv, 1, av, bv} : Cr.Cir.Cell}
  +kk : Nat = 1n+List.length(&2, U32, Hp.V.Live(st))
  +hroom = Ret.rt.h.room(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH)
  +hfix = Ret.rt.h.fix(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH)
  +lt_n = MvC.cl.reg_lt(x, u, Mc.R.n(), hfix, {==})
  +hk_le = N.add_mono(1n, 1n, List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st)), N.le_refl(1n), N.toLe(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st)), hlr))
  +hk_need = Ret.rt.need_ge_1(x, st, s0, iv)
  +hbud_mk = MvC.cl.bytes_le_budget(x, st, s0, 1n+List.length(&2, U32, Lr),
    N.le_trans(1n+List.length(&2, U32, Lr), kk, Me.Need(Hp.Cx.ds(x), st, s0), hk_le, hk_need))
  tmk = R.make.spec(funcs, x, u, Lr, Mc.R.n(), h, ea, eb, hv, av, bv, hroom, {==}, he)
  Lg.tot.wk.go(funcs, False{}, Mc.M.make(Mc.R.n(), h, ea, eb), u, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, Lr)), bud,
    s6 => {s6 == R.Make.st(u, Mc.R.n(), cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(s6), 268435456) == True{} : Bool},
    pp.Res(x, st, s0, g, a, fs, cx, cy, r), Lg.No, Lg.No, hbud_mk,
    s6 => pm => pp.mk_res_after(x, st, s0, g, a, fs, Lr, cx, cy, r, u, cell, hv, s6, kk, hns, {==}, ef, enx, hstat, hrx, hry, hH,
      hnode(hroom), hk_need, MvC.cl.fromT(Nat.is_le(1n+List.length(&2, U32, Lr), kk), hk_le), pm, hm),
    k => s6 => e => e, tmk)

# Static image roots: Nil, True, False, LT, EQ, GT
# ------------------------------------------------

def pp.img_ats(+x: Hp.Cx, +m: Cr.Cir.Cells, +hi: {Hp.ImgOK(x, m) == True{} : Bool}, -G: Type,
  cont: @+h_nil: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.nil(), Pg.Program.bytes([])) == True{} : Bool} ->
    @+h_true: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.true(), Pg.Program.bit(True{})) == True{} : Bool} ->
    @+h_false: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.false(), Pg.Program.bit(False{})) == True{} : Bool} ->
    @+h_lt: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])) == True{} : Bool} ->
    @+h_eq: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])) == True{} : Bool} ->
    @+h_gt: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])) == True{} : Bool} ->
    @+h_zero: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.zero(), Hp.V.nat(0n)) == True{} : Bool} -> G) -> G:
  +g = U32.to_nat(Hp.Cx.im(x))
  +h1 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(g, x, m) && Hp.ImgOK.bytes(256n, 0, m) && Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m, Mc.I.book()), hi)
  +h2 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(g, x, m) && Hp.ImgOK.bytes(256n, 0, m), Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), h1)
  +h3 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(g, x, m), Hp.ImgOK.bytes(256n, 0, m), h2)
  +hf = K.bool.and_r(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(g, x, m), h3)
  +lu = Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit())
  +ln = Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil())
  +lc = Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con())
  +lwn = Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil())
  +lwc = Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon())
  +ltr = Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true())
  +lfa = Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false())
  +p7 = lu && ln && lc && lwn && lwc && ltr && lfa
  +p8 = p7 && Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))
  +p9 = p8 && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))
  +p10 = p9 && Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))
  +p11 = p10 && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main())
  +p12 = p11 && Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32())
  +p13 = p12 && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero())
  +p14 = p13 && Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ())
  +p15 = p14 && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt())
  +p16 = p15 && Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq())
  +p17 = p16 && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt())
  +p18 = p17 && Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([]))
  +p19 = p18 && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{}))
  +p20 = p19 && Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{}))
  +p21 = p20 && Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +p22 = p21 && Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n))
  +p23 = p22 && Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +p24 = p23 && Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +p25 = p24 && Hp.ImgOK.at(g, x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +f25 = K.bool.and_l(p25, Hp.ImgOK.at(g, x, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h_gt = K.bool.and_r(p24, Hp.ImgOK.at(g, x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), f25)
  +f24 = K.bool.and_l(p24, Hp.ImgOK.at(g, x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), f25)
  +h_eq = K.bool.and_r(p23, Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), f24)
  +f23 = K.bool.and_l(p23, Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), f24)
  +h_lt = K.bool.and_r(p22, Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), f23)
  +f22 = K.bool.and_l(p22, Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), f23)
  +f21 = K.bool.and_l(p21, Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n)), f22)
  +h_zero = K.bool.and_r(p21, Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n)), f22)
  +f20 = K.bool.and_l(p20, Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), f21)
  +h_false = K.bool.and_r(p19, Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})), f20)
  +f19 = K.bool.and_l(p19, Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})), f20)
  +h_true = K.bool.and_r(p18, Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})), f19)
  +f18 = K.bool.and_l(p18, Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})), f19)
  +h_nil = K.bool.and_r(p17, Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])), f18)
  cont(h_nil, h_true, h_false, h_lt, h_eq, h_gt, h_zero)

# a static constructor cell c0(k1) of the image is one more root
def pp.ctor_root(+x: Hp.Cx, +u: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +k1: List<&2, Word(8n)>,
  +hs: {Hp.H(x, u, L, rs, fs, chs) == True{} : Bool},
  +h_at: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(u), c, Pg.Program.ctor(k1, [])) == True{} : Bool},
  +hneq: {Sd.Name.is_eq(k1, Pg.Program.name.con()) == False{} : Bool}) ->
  {Hp.H(x, u, L, Con{Hp.Rt{c, 0n, Pg.Program.ctor(k1, [])}, rs}, fs, chs) == True{} : Bool}:
  +m = Lg.St.cells(u)
  +nim = U32.to_nat(Hp.Cx.im(x))
  +t = {Pg.Program.ctor(k1, []) : Bk.Term}
  +h1 = K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), h_at)
  +hvis = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t), h1)
  +etm : {Hp.V.tm(nim, x, m, c, 0n) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k1}, Bk.Term.Lab{Pg.Program.name.unit()}}} : Maybe<&2, Bk.Term>} =
    Ret.rt.v_is_some(Hp.V.tm(nim, x, m, c, 0n), t, hvis)
  +hfv = Ret.rt.tp.fv0_const(nim, x, m, c, k1, Pg.Program.name.unit(), etm, hneq)
  Ret.rt.u.img_at_root(x, u, L, rs, fs, chs, c, t, hs, h_at, hfv)

# n = e, a static image cell c that reads as r: a Res
def pp.const_res(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +r: Bk.Term, +u: Cr.Cir.State, +e: Cr.Cir.Expr, +c: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +he: {Cr.Cir.eval(e, u) == Some{c} : Maybe<&2, U32>},
  hroot: @+hH: {Hp.H(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} ->
    {Hp.H(x, u, Lr, [Hp.Rt{c, 0n, r}, Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  hm: A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, r, fs}})) ->
  Lg.Tot.with(funcs, Mc.M.set(Mc.R.n(), e), u, Me.Budget(x, st, s0), pp.Res(x, st, s0, g, a, fs, cx, cy, r), Lg.No):
  (+hrw, f1) = f
  (+ef, f2) = f1
  (+enx, f3) = f2
  (+hstat, f4) = f3
  (+hrx, f5) = f4
  (+hry, f6) = f5
  (+hrq, hH0) = f6
  +hH : {Hp.H(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} = hH0
  +hH1 = hroot(hH)
  +kk : Nat = 1n+List.length(&2, U32, Hp.V.Live(st))
  +hfix = Ret.rt.h.fix(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH)
  +lt = MvC.cl.reg_lt(x, u, Mc.R.n(), hfix, {==})
  MvC.cl.tot_set(funcs, Mc.R.n(), e, u, Me.Budget(x, st, s0), pp.Res(x, st, s0, g, a, fs, cx, cy, r), Lg.No, c, he, lt,
    (c, (Lr, (kk,
      (MvC.cl.reg_set_eq(u, Mc.R.n(), c, lt),
      (pp.reg_keep(u, Mc.R.n(), c, Mc.R.x(), cx, lt, {==}, hrx),
      (pp.reg_keep(u, Mc.R.n(), c, Mc.R.y(), cy, lt, {==}, hry),
      (pp.first_set(st, u, Mc.R.n(), c, ef),
      (pp.hw_set(st, u, Mc.R.n(), c, Hp.Cx.fi(x), kk, MvC.cl.hw_of_eq_next(st, u, Hp.Cx.fi(x), kk, enx)),
      (Ret.rt.need_ge_1(x, st, s0, iv),
      (pp.stat_set(st, u, Mc.R.n(), c, hstat),
      (Hp.h.set(x, u, Lr, [Hp.Rt{c, 0n, r}, Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], Mc.R.n(), c, hH1, {==}),
       hm))))))))))))

# Eval and control helpers (the VM's registers: in_func = False)
# ---------------------------------------------------------------

def pp.ev_tag(+c: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.tag(c), st) == Some{Hp.Tg(Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.f(0n, c), Mc.M.c(63), st, Hp.Fd(0n, Lg.St.cells(st), i), 63,
    MvC.cl.eval_field(0n, c, st, i, hc, hi), {==})

def pp.b2u_and(a: Bool, b: Bool) -> {U32.and(Bool.to_u32(a), Bool.to_u32(b)) == Bool.to_u32(Bool.and(a, b)) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def pp.b2u_or(a: Bool, b: Bool) -> {U32.or(Bool.to_u32(a), Bool.to_u32(b)) == Bool.to_u32(Bool.or(a, b)) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def pp.ev_and(+a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +ba: Bool, +bb: Bool,
  +ha: {Cr.Cir.eval(a, st) == Some{Bool.to_u32(ba)} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval(b, st) == Some{Bool.to_u32(bb)} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.and(a, b), st) == Some{Bool.to_u32(Bool.and(ba, bb))} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.and(a, b), st), Some{U32.and(Bool.to_u32(ba), Bool.to_u32(bb))}, Some{Bool.to_u32(Bool.and(ba, bb))},
    MvC.cl.eval_op(Cr.Cir.Op.and{}, a, b, st, Bool.to_u32(ba), Bool.to_u32(bb), ha, hb),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Bool.to_u32(ba), Bool.to_u32(bb)), Bool.to_u32(Bool.and(ba, bb)), pp.b2u_and(ba, bb)))

def pp.ev_or(+a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +ba: Bool, +bb: Bool,
  +ha: {Cr.Cir.eval(a, st) == Some{Bool.to_u32(ba)} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval(b, st) == Some{Bool.to_u32(bb)} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.or(a, b), st) == Some{Bool.to_u32(Bool.or(ba, bb))} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.or(a, b), st), Some{U32.or(Bool.to_u32(ba), Bool.to_u32(bb))}, Some{Bool.to_u32(Bool.or(ba, bb))},
    MvC.cl.eval_op(Cr.Cir.Op.or{}, a, b, st, Bool.to_u32(ba), Bool.to_u32(bb), ha, hb),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.or(Bool.to_u32(ba), Bool.to_u32(bb)), Bool.to_u32(Bool.or(ba, bb)), pp.b2u_or(ba, bb)))

def pp.ev_pick(+c: Cr.Cir.Expr, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +cb: Bool, +va: U32, +vb: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(cb)} : Maybe<&2, U32>},
  +ha: {Cr.Cir.eval(a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval(b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.pick(c, a, b), st) == Some{Bool.pick(U32, cb, va, vb)} : Maybe<&2, U32>}:
  +e1 = MvC.cl.eval_op(Cr.Cir.Op.or{}, Mc.M.and(a, Mc.M.sub(Mc.M.c(0), c)), Mc.M.and(b, Mc.M.sub(c, Mc.M.c(1))), st,
    U32.and(va, U32.sub(0, Bool.to_u32(cb))), U32.and(vb, U32.sub(Bool.to_u32(cb), 1)),
    MvC.cl.eval_op(Cr.Cir.Op.and{}, a, Mc.M.sub(Mc.M.c(0), c), st, va, U32.sub(0, Bool.to_u32(cb)), ha,
      MvC.cl.eval_op(Cr.Cir.Op.sub{}, Mc.M.c(0), c, st, 0, Bool.to_u32(cb), {==}, hc)),
    MvC.cl.eval_op(Cr.Cir.Op.and{}, b, Mc.M.sub(c, Mc.M.c(1)), st, vb, U32.sub(Bool.to_u32(cb), 1), hb,
      MvC.cl.eval_op(Cr.Cir.Op.sub{}, c, Mc.M.c(1), st, Bool.to_u32(cb), 1, hc, {==})))
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.pick(c, a, b), st),
    Some{U32.or(U32.and(va, U32.sub(0, Bool.to_u32(cb))), U32.and(vb, U32.sub(Bool.to_u32(cb), 1)))},
    Some{Bool.pick(U32, cb, va, vb)},
    e1, Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
      U32.or(U32.and(va, U32.sub(0, Bool.to_u32(cb))), U32.and(vb, U32.sub(Bool.to_u32(cb), 1))),
      Bool.pick(U32, cb, va, vb), IPr.ip.pick_eval(cb, va, vb)))

def pp.ev_max(+a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32, +vb: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval(b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.max(a, b), st) == Some{U32.max(va, vb)} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.max(a, b), st),
    Some{Bool.pick(U32, U32.is_gt(va, vb), va, vb)}, Some{U32.max(va, vb)},
    pp.ev_pick(Mc.M.gt(a, b), a, b, st, U32.is_gt(va, vb), va, vb,
      MvC.cl.eval_op(Cr.Cir.Op.gt_u{}, a, b, st, va, vb, ha, hb), ha, hb),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Bool.pick(U32, U32.is_gt(va, vb), va, vb), U32.max(va, vb), IPr.ip.u32_max_pick(va, vb)))

def pp.if_b(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +cb: Bool,
  +he: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(cb)} : Maybe<&2, U32>},
  ht: @+h: {cb == True{} : Bool} -> Lg.Tot.with(funcs, y, st, b, Q, H),
  hf: @+h: {cb == False{} : Bool} -> Lg.Tot.with(funcs, n, st, b, Q, H)) ->
  Lg.Tot.with(funcs, Mc.M.if(c, y, n), st, b, Q, H):
  Lg.tot.if.go(funcs, False{}, c, y, n, st, b, Q, H, Bool.to_u32(cb), he,
    K.bool.case(cb, Lg.Tot.with(funcs, Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(cb)), n, y), st, b, Q, H),
      +h1 => (%Equal.sym(Bool, cb, True{}, h1) : Lg.Tot.with(funcs, Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(_)), n, y), st, b, Q, H); ht(h1)),
      +h0 => (%Equal.sym(Bool, cb, False{}, h0) : Lg.Tot.with(funcs, Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(_)), n, y), st, b, Q, H); hf(h0))))

def pp.seq(+funcs: List<&2, Cr.Cir.Func>, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  t: Lg.Tot.with(funcs, a, st, b, s => Lg.Tot.with(funcs, c, s, b, Q, H), H)) -> Lg.Tot.with(funcs, Cr.Cir.Stmt.seq{a, c}, st, b, Q, H):
  Lg.tot.seq.go(funcs, False{}, a, c, st, b, Q, H, t)

def pp.wkq(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -Q2: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, -H2: U32 -> Cr.Cir.State -> Type,
  hq: @s2: Cr.Cir.State -> Q(s2) -> Q2(s2), hh: @k: U32 -> @s2: Cr.Cir.State -> H(k, s2) -> H2(k, s2),
  t: Lg.Tot.with(funcs, s, st, b, Q, H)) -> Lg.Tot.with(funcs, s, st, b, Q2, H2):
  Lg.tot.wk.go(funcs, False{}, s, st, b, b, Q, Q2, H, H2, MvC.cl.le_refl(b), hq, hh, t)

def pp.seq_nop(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  t: Lg.Tot.with(funcs, s, st, b, Q, H)) -> Lg.Tot.with(funcs, Mc.M.do([s]), st, b, Q, H):
  pp.seq(funcs, s, Cr.Cir.Stmt.nop{}, st, b, Q, H,
    pp.wkq(funcs, s, st, b, Q, s2 => Lg.Tot.with(funcs, Cr.Cir.Stmt.nop{}, s2, b, Q, H), H, H,
      s2 => q2 => MvC.cl.tot_nop(funcs, s2, b, Q, H, q2), k => s2 => e => e, t))

# Fail: take apart and put together
# ---------------------------------

def pp.fail_elim(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u), -G: Type,
  cont: @+hrw: {Lg.Reg(u, Mc.R.wok()) == Some{0} : Maybe<&2, U32>} ->
    @+ef: {Lg.St.first(u) == Lg.St.first(st) : U32} ->
    @+enx: {Lg.St.next(u) == Lg.St.next(st) : U32} ->
    @+hstat: {Nat.is_le(Me.Stat(u), Me.Stat(st)) == True{} : Bool} ->
    @+hrx: {Lg.Reg(u, Mc.R.x()) == Some{cx} : Maybe<&2, U32>} ->
    @+hry: {Lg.Reg(u, Mc.R.y()) == Some{cy} : Maybe<&2, U32>} ->
    @+hrq: {Lg.Reg(u, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>} ->
    @+hH: {Hp.H(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} -> G) -> G:
  (+hrw, f1) = f
  (+ef, f2) = f1
  (+enx, f3) = f2
  (+hstat, f4) = f3
  (+hrx, f5) = f4
  (+hry, f6) = f5
  (+hrq, hH0) = f6
  +hH : {Hp.H(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} = hH0
  cont(hrw, ef, enx, hstat, hrx, hry, hrq, hH)

def pp.fail_mk(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State,
  +hrw: {Lg.Reg(u, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  +ef: {Lg.St.first(u) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(u) == Lg.St.next(st) : U32},
  +hstat: {Nat.is_le(Me.Stat(u), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(u, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(u, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(u, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hH: {Hp.H(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}) ->
  pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u):
  (hrw, (ef, (enx, (hstat, (hrx, (hry, (hrq, hH)))))))

# set r = e, a scratch register, then c: Fail goes on
def pp.set_fail(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +r: Nat, +e: Cr.Cir.Expr, +c: Cr.Cir.Stmt,
  +u: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(e, u) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.sp())) == True{} : Bool},
  +hrl: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool},
  +hn1: {Nat.is_eq(r, Mc.R.wok()) == False{} : Bool},
  +hn2: {Nat.is_eq(r, Mc.R.x()) == False{} : Bool},
  +hn3: {Nat.is_eq(r, Mc.R.y()) == False{} : Bool},
  +hn4: {Nat.is_eq(r, Mc.R.q()) == False{} : Bool},
  f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  tc: @+lt: {Nat.is_lt(r, Lg.St.nregs(u)) == True{} : Bool} -> pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(Lg.St.set(u, r, v)) ->
    Lg.Tot.with(funcs, c, Lg.St.set(u, r, v), b, Q, H)) ->
  Lg.Tot.with(funcs, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{r, e}, c}, u, b, Q, H):
  pp.fail_elim(x, st, q, g, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{r, e}, c}, u, b, Q, H),
    +hrw => +ef => +enx => +hstat => +hrx => +hry => +hrq => +hH =>
      +lt = MvC.cl.reg_lt(x, u, r, MvC.cl.h_fix(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH), hrl)
      MvC.cl.tot_seq_set(funcs, r, e, c, u, b, Q, H, v, he, lt,
        tc(lt, pp.fail_set(x, st, q, g, a, fs, Lr, cx, cy, u, r, v, hr, hrl, hn1, hn2, hn3, hn4,
          pp.fail_mk(x, st, q, g, a, fs, Lr, cx, cy, u, hrw, ef, enx, hstat, hrx, hry, hrq, hH)))))

# the reads of x and y in H
def pp.h_y(+x: Hp.Cx, +u: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +hH: {Hp.H(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}, -G: Type,
  cont: @+hcell: {Lg.St.is_cell(u, cy) == True{} : Bool} -> @+eat: {Hp.V.at(x, u, cy, 0n) == Some{a} : Maybe<&2, Bk.Term>} ->
    @+hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(u)), Lg.St.cells(u), cy), x, u, Lr) == True{} : Bool} -> G) -> G:
  MvC.cl.rt_head_elim(x, u, Lr, cy, 0n, a, [Hp.Rt{cx, 0n, g}], fs, [],
    Hp.h.rts_swap(x, u, Lr, [], Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}, [], fs, [], hH), G,
    +hcell => +eat => +_ => +hall => cont(hcell, eat, hall))

def pp.h_x(+x: Hp.Cx, +u: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +hH: {Hp.H(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}, -G: Type,
  cont: @+hcell: {Lg.St.is_cell(u, cx) == True{} : Bool} -> @+eat: {Hp.V.at(x, u, cx, 0n) == Some{g} : Maybe<&2, Bk.Term>} ->
    @+hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(u)), Lg.St.cells(u), cx), x, u, Lr) == True{} : Bool} -> G) -> G:
  MvC.cl.rt_head_elim(x, u, Lr, cx, 0n, g, [Hp.Rt{cy, 0n, a}], fs, [], hH, G,
    +hcell => +eat => +_ => +hall => cont(hcell, eat, hall))

# Semantic helpers
# ----------------

def pp.live_q(q: Bk.Quan, +hq: {U32.is_eq(Mc.Img.quan(q), 0) == False{} : Bool}) -> {El.Quan.live(q) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.tf({El.Quan.live(Bk.Quan.Q0{}) == True{} : Bool}, hq)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def pp.cn_tup(+a: Bk.Term, +b: Bk.Term, +ea: {C.Canon.term(a, 0n) == a : Bk.Term}, +eb: {C.Canon.term(b, 0n) == b : Bk.Term}) ->
  {C.Canon.term(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, 0n) == Bk.Term.Tup{Bk.Quan.Q1{}, a, b} : Bk.Term}:
  %Equal.sym(Bk.Term, C.Canon.term(a, 0n), a, ea) : {Bk.Term.Tup{Bk.Quan.Q1{}, _, C.Canon.term(b, 0n)} == Bk.Term.Tup{Bk.Quan.Q1{}, a, b} : Bk.Term}
  %Equal.sym(Bk.Term, C.Canon.term(b, 0n), b, eb) : {Bk.Term.Tup{Bk.Quan.Q1{}, a, _} == Bk.Term.Tup{Bk.Quan.Q1{}, a, b} : Bk.Term}
  {==}

def pp.cn_bool(b: Bool) -> {C.Canon.term(Pr.T.bool(b), 0n) == Pr.T.bool(b) : Bk.Term}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def pp.cn_cmp(c: Cmp) -> {C.Canon.term(Pr.T.cmp(c), 0n) == Pr.T.cmp(c) : Bk.Term}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def pp.cn_word(n: Nat, w: Word(n)) -> {C.Canon.term(Pr.T.word(n, w), 0n) == Pr.T.word(n, w) : Bk.Term}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++p:
      match w:
        case WCon{+b, +t}:
          pp.cn_tup(Bk.Term.Lab{Pg.Program.name.wcon()}, Pg.Program.fields([Pg.Program.bit(b), Pg.Program.word(p, t)]), {==},
            pp.cn_tup(Pg.Program.bit(b), Pg.Program.fields([Pg.Program.word(p, t)]), pp.cn_bool(b),
              pp.cn_tup(Pg.Program.word(p, t), Pg.Program.fields([]), pp.cn_word(p, t), {==})))

def pp.cn_u32(u: U32) -> {C.Canon.term(Pr.T.u32(u), 0n) == Pr.T.u32(u) : Bk.Term}:
  match u:
    case U32{+w}:
      pp.cn_tup(Mc.Pt.l(Mc.Img.name.u32()), Mc.Pt.tup(Pg.Program.word(32n, w), Mc.Pt.u()), {==},
        pp.cn_tup(Pg.Program.word(32n, w), Mc.Pt.u(), pp.cn_word(32n, w), {==}))

def pp.cn_nat(n: Nat) -> {C.Canon.term(Pr.T.nat(n), 0n) == Pr.T.nat(n) : Bk.Term}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      pp.cn_tup(Mc.Pt.l(Mc.Img.name.succ()), Mc.Pt.tup(Pr.T.nat(p), Mc.Pt.u()), {==},
        pp.cn_tup(Pr.T.nat(p), Mc.Pt.u(), pp.cn_nat(p), {==}))

# Steps of the redex, a value, canonical: the multi-step move
def pp.sem(+ds: List<&2, Bk.Def>, +s0: A.AS, +fs: List<&2, A.AF>, +u: Bk.Term, +r: Bk.Term,
  +et: {A.AS.term(s0) == A.AF.plugs(fs, u) : Bk.Term},
  +ok: {A.AS.ok0(ds, s0) == True{} : Bool},
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  hst: Pr.Steps(ds, u, r), hiv: Pr.IsVal(ds, r),
  +hcr: {C.Canon.term(r, 0n) == r : Bk.Term}) ->
  A.AO.ok_multi(ds, s0, A.AO.next{A.AS{True{}, r, fs}}):
  PrP.e.val_elim(ds, r, A.AO.ok_multi(ds, s0, A.AO.next{A.AS{True{}, r, fs}}), hiv,
    +_ => +hv => pp.multi(ds, s0, fs, u, r, et, ok, hfs, hst, hv, hcr))

# Cases: a result in n, then wok = 1
# ----------------------------------

def pp.nop_fm(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State,
  f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u)) ->
  Lg.Tot.with(funcs, Cr.Cir.Stmt.nop{}, u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  MvC.cl.tot_nop(funcs, u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, Inl{f})

def pp.case_mk(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +r: Bk.Term, +u: Cr.Cir.State,
  +h: Cr.Cir.Expr, +ea: Cr.Cir.Expr, +eb: Cr.Cir.Expr, +hv: U32, +av: U32, +bv: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +he: {R.Evs([h, ea, eb], x, u, Lr, []) == Some{[hv, av, bv]} : Maybe<&2, List<&2, U32>>},
  +hns: {U32.is_ne(U32.and(hv, Mc.F.static()), 0) == False{} : Bool},
  hnode: @+hroom: {Hp.Room(x, u, Lr) == True{} : Bool} ->
    {U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{hv, 1, av, bv}), 1) &&
      Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(u), R.Alloc.cell(u), Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(u)) &&
      R.Node.ok(x, R.Make.st(u, Mc.R.n(), Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(u), [], r) == True{} : Bool},
  hm: A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, r, fs}})) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.make(Mc.R.n(), h, ea, eb), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), u, Me.Budget(x, st, s0),
    pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +bud = Me.Budget(x, st, s0)
  pp.seq(funcs, Mc.M.make(Mc.R.n(), h, ea, eb), Mc.M.do([Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), u, bud, pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
    pp.wkq(funcs, Mc.M.make(Mc.R.n(), h, ea, eb), u, bud, pp.Res(x, st, s0, g, a, fs, cx, cy, r),
      s6 => Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), s6, bud, pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
      Lg.No, Lg.No,
      s6 => res => pp.res_wok(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, r, s6, res), k => s6 => e => e,
      pp.mk_res(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, r, u, h, ea, eb, hv, av, bv, iv, hlr, f, he, hns, hnode, hm)))

def pp.case_u32(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +ea: Cr.Cir.Expr, +w: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hea: {R.Ev(ea, x, u, Lr, []) == Some{w} : Maybe<&2, U32>},
  hst: Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{q, g, a}, Pr.T.u32(w))) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.u32()), ea, Mc.M.c(0)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), u, Me.Budget(x, st, s0),
    pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +ds = Hp.Cx.ds(x)
  hm0 = pp.sem(ds, s0, fs, Bk.Term.App{q, g, a}, Pr.T.u32(w), et, ok, hfs, hst, PrP.e.val.u32(ds, w), pp.cn_u32(w))
  hm = {(%Equal.sym(Bk.Term, Hp.V.u32(w), Pr.T.u32(w), IPr.ip.v_u32_eq(w)) : A.AO.ok_multi(ds, s0, A.AO.next{A.AS{True{}, _, fs}}); hm0) :
    A.AO.ok_multi(ds, s0, A.AO.next{A.AS{True{}, Hp.V.u32(w), fs}})}
  +he : {R.Evs([Mc.M.c(Mc.M.h.u32()), ea, Mc.M.c(0)], x, u, Lr, []) == Some{[Mc.M.h.u32(), w, 0]} : Maybe<&2, List<&2, U32>>} =
    (%Equal.sym(Maybe<&2, U32>, R.Ev(ea, x, u, Lr, []), Some{w}, hea) :
      {R.Evs.con(Some{Mc.M.h.u32()}, R.Evs.con(_, R.Evs.con(Some{0}, Some{[]}))) == Some{[Mc.M.h.u32(), w, 0]} : Maybe<&2, List<&2, U32>>}; {==})
  pp.case_mk(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, Hp.V.u32(w), u, Mc.M.c(Mc.M.h.u32()), ea, Mc.M.c(0), Mc.M.h.u32(), w, 0,
    iv, hlr, f, he, {==}, +hroom => pp.mk_node_u32(x, u, Lr, w, hroom), hm)

def pp.case_nat(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +ea: Cr.Cir.Expr, +w: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hea: {R.Ev(ea, x, u, Lr, []) == Some{w} : Maybe<&2, U32>},
  hst: Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{q, g, a}, Pr.T.nat(U32.to_nat(w)))) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.nat()), ea, Mc.M.c(0)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), u, Me.Budget(x, st, s0),
    pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +ds = Hp.Cx.ds(x)
  hm0 = pp.sem(ds, s0, fs, Bk.Term.App{q, g, a}, Pr.T.nat(U32.to_nat(w)), et, ok, hfs, hst, PrP.e.val.nat(ds, U32.to_nat(w)), pp.cn_nat(U32.to_nat(w)))
  hm = {(%Equal.sym(Bk.Term, Hp.V.nat(U32.to_nat(w)), Pr.T.nat(U32.to_nat(w)), IPr.ip.v_nat_eq(U32.to_nat(w))) : A.AO.ok_multi(ds, s0, A.AO.next{A.AS{True{}, _, fs}}); hm0) :
    A.AO.ok_multi(ds, s0, A.AO.next{A.AS{True{}, Hp.V.nat(U32.to_nat(w)), fs}})}
  +he : {R.Evs([Mc.M.c(Mc.M.h.nat()), ea, Mc.M.c(0)], x, u, Lr, []) == Some{[Mc.M.h.nat(), w, 0]} : Maybe<&2, List<&2, U32>>} =
    (%Equal.sym(Maybe<&2, U32>, R.Ev(ea, x, u, Lr, []), Some{w}, hea) :
      {R.Evs.con(Some{Mc.M.h.nat()}, R.Evs.con(_, R.Evs.con(Some{0}, Some{[]}))) == Some{[Mc.M.h.nat(), w, 0]} : Maybe<&2, List<&2, U32>>}; {==})
  pp.case_mk(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, Hp.V.nat(U32.to_nat(w)), u, Mc.M.c(Mc.M.h.nat()), ea, Mc.M.c(0), Mc.M.h.nat(), w, 0,
    iv, hlr, f, he, {==}, +hroom => pp.mk_node_nat(x, u, Lr, w, hroom), hm)

def pp.case_set(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +e: Cr.Cir.Expr, +c: U32, +r: Bk.Term,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +he: {Cr.Cir.eval(e, u) == Some{c} : Maybe<&2, U32>},
  hroot: @+hH: {Hp.H(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} ->
    {Hp.H(x, u, Lr, [Hp.Rt{c, 0n, r}, Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  hm: A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, r, fs}})) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.n(), e), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), u, Me.Budget(x, st, s0),
    pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +bud = Me.Budget(x, st, s0)
  pp.seq(funcs, Mc.M.set(Mc.R.n(), e), Mc.M.do([Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), u, bud, pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
    pp.wkq(funcs, Mc.M.set(Mc.R.n(), e), u, bud, pp.Res(x, st, s0, g, a, fs, cx, cy, r),
      s6 => Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), s6, bud, pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
      Lg.No, Lg.No,
      s6 => res => pp.res_wok(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, r, s6, res), k => s6 => e2 => e2,
      pp.const_res(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, r, u, e, c, iv, f, he, hroot, hm)))

# n = a static constructor cell of the image (no fields)
def pp.case_ctor(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +e: Cr.Cir.Expr, +c: U32, +k1: List<&2, Word(8n)>,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +he: {Cr.Cir.eval(e, u) == Some{c} : Maybe<&2, U32>},
  hsel: @+hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool} ->
    {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(u), c, Pg.Program.ctor(k1, [])) == True{} : Bool},
  +hneq: {Sd.Name.is_eq(k1, Pg.Program.name.con()) == False{} : Bool},
  hst: Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{q, g, a}, Pg.Program.ctor(k1, []))) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.n(), e), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), u, Me.Budget(x, st, s0),
    pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  +ds = Hp.Cx.ds(x)
  hm = pp.sem(ds, s0, fs, Bk.Term.App{q, g, a}, Pg.Program.ctor(k1, []), et, ok, hfs, hst, PrP.e.val.c0(ds, k1), {==})
  pp.case_set(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u, e, c, Pg.Program.ctor(k1, []), iv, f, he,
    +hH => pp.ctor_root(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], c, k1, hH,
      hsel(MvC.cl.fix_img(x, u, MvC.cl.h_fix(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH))), hneq),
    hm)

# n = True or False by b
def pp.case_bool(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +e: Cr.Cir.Expr, b: Bool,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +he: {Cr.Cir.eval(e, u) == Some{Bool.pick(U32, b, Mc.I.true(), Mc.I.false())} : Maybe<&2, U32>},
  hst: Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{q, g, a}, Pr.T.bool(b))) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.n(), e), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), u, Me.Budget(x, st, s0),
    pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  match b:
    case True{}:
      pp.case_ctor(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u, e, Mc.I.true(), Pg.Program.name.true(), iv, et, ok, hfs, f, he,
        +hi => pp.img_ats(x, Lg.St.cells(u), hi, {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(u), Mc.I.true(), Pg.Program.ctor(Pg.Program.name.true(), [])) == True{} : Bool},
          +_ => +h1 => +_ => +_ => +_ => +_ => +_ => h1),
        {==}, hst)
    case False{}:
      pp.case_ctor(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u, e, Mc.I.false(), Pg.Program.name.false(), iv, et, ok, hfs, f, he,
        +hi => pp.img_ats(x, Lg.St.cells(u), hi, {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(u), Mc.I.false(), Pg.Program.ctor(Pg.Program.name.false(), [])) == True{} : Bool},
          +_ => +_ => +h1 => +_ => +_ => +_ => +_ => h1),
        {==}, hst)

# a when whose condition is 0: q of the state as it is
def pp.when_no(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +body: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +cb: Bool,
  +he: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(cb)} : Maybe<&2, U32>}, +hf: {cb == False{} : Bool}, q: Q(st)) ->
  Lg.Tot.with(funcs, Mc.M.when(c, body), st, b, Q, H):
  pp.if_b(funcs, c, body, Cr.Cir.Stmt.nop{}, st, b, Q, H, cb, he,
    +h => K.bool.tf2(Lg.Tot.with(funcs, body, st, b, Q, H), cb, h, hf),
    +_ => MvC.cl.tot_nop(funcs, st, b, Q, H, q))

# M.prim1's parts (as impl.bend writes them)
# -----------------------------------------

def pp.p1.cases() -> List<&2, Cr.Cir.Stmt>:
  [
    Mc.M.do([Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.u32()), Mc.M.add(Mc.M.g(Mc.R.t1()), Mc.M.c(1)), Mc.M.c(0)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]),
    Mc.M.do([Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.u32()), Mc.M.shl(Mc.M.g(Mc.R.t1()), Mc.M.c(1)), Mc.M.c(0)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]),
    Mc.M.do([Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.u32()), Mc.M.shr(Mc.M.g(Mc.R.t1()), Mc.M.c(1)), Mc.M.c(0)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]),
    Mc.M.do([Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.u32()), Mc.M.sub(Mc.M.c(4294967295), Mc.M.g(Mc.R.t1())), Mc.M.c(0)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]),
    Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]),
    Mc.M.nop(),
    Mc.M.do([
      Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(0)),
        Mc.M.set(Mc.R.n(), Mc.M.c(Mc.I.zero())),
        Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.nat()), Mc.M.g(Mc.R.t1()), Mc.M.c(0))),
      Mc.M.set(Mc.R.wok(), Mc.M.c(1))]),
    Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.and(Mc.M.g(Mc.R.t1()), Mc.M.c(255)))), Mc.M.set(Mc.R.wok(), Mc.M.c(1))])]

def pp.p1.sw() -> Cr.Cir.Stmt:
  Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.p()), Mc.M.c(1)), pp.p1.cases(), Mc.M.nop())

def pp.p1.u() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.t1(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))),
    pp.p1.sw()])

def pp.p1.mk6() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.u32()), Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(0)),
    Mc.M.set(Mc.R.wok(), Mc.M.c(1))])

def pp.natz(+r: Nat) -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.g(r), Mc.M.c(0)), Mc.M.set(Mc.R.n(), Mc.M.c(Mc.I.zero())),
    Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.nat()), Mc.M.g(r), Mc.M.c(0)))

def pp.p1.ndb() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.t1(), Mc.M.shl(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(1))),
    pp.natz(Mc.R.t1()),
    Mc.M.set(Mc.R.wok(), Mc.M.c(1))])

def pp.p1.nd() -> Cr.Cir.Stmt:
  Mc.M.when(Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.nat_double())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(2147483648))), pp.p1.ndb())

def pp.p1.n() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_from_nat())), pp.p1.mk6(), pp.p1.nd())])

def pp.p1.b() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.u32()), Mc.M.f(3n, Mc.M.g(Mc.R.y())), Mc.M.c(0)),
    Mc.M.set(Mc.R.wok(), Mc.M.c(1))])

def pp.p1.bn2() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.n(), Mc.M.pick(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))),
    Mc.M.set(Mc.R.wok(), Mc.M.c(1))])

def pp.p1.bn() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.read_bool(Mc.R.y(), Mc.R.t1()),
    Mc.M.when(Mc.M.lt(Mc.M.g(Mc.R.t1()), Mc.M.c(2)), pp.p1.bn2())])

def pp.p1.r3() -> Cr.Cir.Stmt:
  Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.bool_not())), pp.p1.bn())

def pp.p1.r2() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_to_u32())), Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8)))),
    pp.p1.b(), pp.p1.r3())

def pp.p1.r1() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.nat())), pp.p1.n(), pp.p1.r2())

def pp.p1.big() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.u32())), pp.p1.u(), pp.p1.r1())

def pp.p1.mkapp() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.header(Mc.T.app(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())),
      Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y())),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())),
    Mc.M.set(Mc.R.mode(), Mc.M.c(1)),
    Mc.M.set(Mc.R.wok(), Mc.M.c(1))])

def pp.p1.pc4() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.name_is_eq())),
    Mc.M.set(Mc.R.t2(), Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(Mc.R.y()), Mc.M.c(Mc.I.nil())))),
    Mc.M.do([
      Mc.M.read_bool(Mc.R.y(), Mc.R.t3()),
      Mc.M.set(Mc.R.t2(), Mc.M.lt(Mc.M.g(Mc.R.t3()), Mc.M.c(2)))]))

def pp.p1.pc3() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.le(Mc.M.g(Mc.R.p()), Mc.M.c(33)),
    Mc.M.set(Mc.R.t2(), Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.nat()))), pp.p1.pc4())

def pp.p1.pc2() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_is_eq())),
    Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8)))), pp.p1.pc3())

def pp.p1.pc1() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.le(Mc.M.g(Mc.R.p()), Mc.M.c(25)),
    Mc.M.set(Mc.R.t2(), Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.u32()))), pp.p1.pc2())

def pp.p1.partial() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.t1(), Mc.M.tag(Mc.M.g(Mc.R.y()))),
    Mc.M.set(Mc.R.t2(), Mc.M.c(0)),
    pp.p1.pc1(),
    Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())])

def pp.p1.top() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.le(Mc.M.g(Mc.R.p()), Mc.M.c(11)), Mc.M.do([pp.p1.big(), pp.tail_stmt()]), pp.p1.partial())

def pp.p1.eq() -> {Mc.M.prim1() == Mc.M.do([Mc.M.set(Mc.R.p(), Mc.M.and(Mc.M.f(3n, Mc.M.g(Mc.R.x())), Mc.M.c(255))), pp.p1.top()]) : Cr.Cir.Stmt}:
  {==}

# M.prim1: generic parts
# ----------------------

def pp.and_fl(a: Bool, -b: Bool, +h: {a == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      K.bool.tf({Bool.and(True{}, b) == False{} : Bool}, h)

# if_b with a linear F given to the branch that runs
def pp.if_bf(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +cb: Bool,
  +he: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(cb)} : Maybe<&2, U32>}, -F: Type,
  ht: @+h: {cb == True{} : Bool} -> F -> Lg.Tot.with(funcs, y, st, b, Q, H),
  hf: @+h: {cb == False{} : Bool} -> F -> Lg.Tot.with(funcs, n, st, b, Q, H), f: F) ->
  Lg.Tot.with(funcs, Mc.M.if(c, y, n), st, b, Q, H):
  K.bool.case(cb, F -> Lg.Tot.with(funcs, Mc.M.if(c, y, n), st, b, Q, H),
    +h1 => ff => pp.if_b(funcs, c, y, n, st, b, Q, H, cb, he, +h => ht(h, ff), +h0 => K.bool.tf2(Lg.Tot.with(funcs, n, st, b, Q, H), cb, h1, h0)),
    +h0 => ff => pp.if_b(funcs, c, y, n, st, b, Q, H, cb, he, +h => K.bool.tf2(Lg.Tot.with(funcs, y, st, b, Q, H), cb, h, h0), +h => hf(h, ff)))(f)

# what Fail says of y: its register, its cell, its read, and that it is in V
def pp.yf(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u), -G: Type,
  cont: @+hry: {Lg.Reg(u, Mc.R.y()) == Some{cy} : Maybe<&2, U32>} ->
    @+hcell: {Lg.St.is_cell(u, cy) == True{} : Bool} ->
    @+eat: {Hp.V.at(x, u, cy, 0n) == Some{a} : Maybe<&2, Bk.Term>} ->
    @+hin: {Hp.V.in(x, u, Lr, cy) == True{} : Bool} -> pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u) -> G) -> G:
  pp.fail_elim(x, st, q, g, a, fs, Lr, cx, cy, u, f, G,
    +hrw => +ef => +enx => +hstat => +hrx => +hry => +hrq => +hH =>
      pp.h_y(x, u, Lr, cx, cy, g, a, fs, hH, G,
        +hcell => +eat => +hall =>
          cont(hry, hcell, eat,
            MvC.cl.v_all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(u)), Lg.St.cells(u), cy), x, u, Lr, cy, hall,
              MvC.cl.v_cells_head_mem(U32.to_nat(Lg.St.next(u)), x, Lg.St.cells(u), cy, 0n, a, eat)),
            pp.fail_mk(x, st, q, g, a, fs, Lr, cx, cy, u, hrw, ef, enx, hstat, hrx, hry, hrq, hH))))

def pp.p1_r3_fail(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +C: U32, f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +h11: {U32.is_eq(C, Mc.P.bool_not()) == False{} : Bool}) ->
  Lg.Tot.with(funcs, pp.p1.r3(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  pp.when_no(funcs, Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.bool_not())), pp.p1.bn(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
    U32.is_eq(C, Mc.P.bool_not()),
    MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.bool_not()), u, C, Mc.P.bool_not(), hrp, {==}),
    h11, Inl{f})

def pp.p1_r2_fail(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +C: U32, f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +h9: {U32.is_eq(C, Mc.P.byte_to_u32()) == False{} : Bool},
  +h11: {U32.is_eq(C, Mc.P.bool_not()) == False{} : Bool}) ->
  Lg.Tot.with(funcs, pp.p1.r2(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  pp.yf(x, st, q, g, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, pp.p1.r2(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
    +hry => +hcell => +eat => +hin => f =>
      +m = Lg.St.cells(u)
      +cw = Bool.and(U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), 8))
      +cb = Bool.and(U32.is_eq(C, Mc.P.byte_to_u32()), cw)
      +hew = pp.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8)), u,
        U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), 8),
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word()), u, Hp.Tg(m, cy), Mc.T.word(),
          pp.ev_tag(Mc.M.g(Mc.R.y()), u, cy, hry, hcell), {==}),
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8), u, Hp.Fd(2n, m, cy), 8,
          MvC.cl.eval_field(2n, Mc.M.g(Mc.R.y()), u, cy, hry, hcell), {==}))
      +he = pp.ev_and(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_to_u32())),
        Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8))), u,
        U32.is_eq(C, Mc.P.byte_to_u32()), cw,
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_to_u32()), u, C, Mc.P.byte_to_u32(), hrp, {==}), hew)
      pp.if_b(funcs, Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_to_u32())),
          Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8)))),
        pp.p1.b(), pp.p1.r3(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, cb, he,
        +h => K.bool.tf2(Lg.Tot.with(funcs, pp.p1.b(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No), cb, h, pp.and_fl(U32.is_eq(C, Mc.P.byte_to_u32()), cw, h9)),
        +_ => pp.p1_r3_fail(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u, C, f, hrp, h11)))

def pp.p1_nd_fail(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +C: U32, f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +h10: {U32.is_eq(C, Mc.P.nat_double()) == False{} : Bool}) ->
  Lg.Tot.with(funcs, pp.p1.nd(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  pp.yf(x, st, q, g, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, pp.p1.nd(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
    +hry => +hcell => +eat => +hin => f =>
      +m = Lg.St.cells(u)
      +cl2 = U32.is_lt(Hp.Fd(2n, m, cy), 2147483648)
      +he = pp.ev_and(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.nat_double())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(2147483648)), u,
        U32.is_eq(C, Mc.P.nat_double()), cl2,
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.nat_double()), u, C, Mc.P.nat_double(), hrp, {==}),
        MvC.cl.eval_op(Cr.Cir.Op.lt_u{}, Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(2147483648), u, Hp.Fd(2n, m, cy), 2147483648,
          MvC.cl.eval_field(2n, Mc.M.g(Mc.R.y()), u, cy, hry, hcell), {==}))
      pp.when_no(funcs, Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.nat_double())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(2147483648))),
        pp.p1.ndb(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, Bool.and(U32.is_eq(C, Mc.P.nat_double()), cl2), he,
        pp.and_fl(U32.is_eq(C, Mc.P.nat_double()), cl2, h10), Inl{f}))

def pp.p1_n_fail(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +C: U32, f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +h6: {U32.is_eq(C, Mc.P.u32_from_nat()) == False{} : Bool},
  +h10: {U32.is_eq(C, Mc.P.nat_double()) == False{} : Bool}) ->
  Lg.Tot.with(funcs, pp.p1.n(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  pp.seq_nop(funcs, Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_from_nat())), pp.p1.mk6(), pp.p1.nd()), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
    pp.if_b(funcs, Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_from_nat())), pp.p1.mk6(), pp.p1.nd(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
      U32.is_eq(C, Mc.P.u32_from_nat()),
      MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_from_nat()), u, C, Mc.P.u32_from_nat(), hrp, {==}),
      +h => K.bool.tf2(Lg.Tot.with(funcs, pp.p1.mk6(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No), U32.is_eq(C, Mc.P.u32_from_nat()), h, h6),
      +_ => pp.p1_nd_fail(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u, C, f, hrp, h10)))

# r1 (y not a U32): if C is none of 6, 9, 10, 11, nothing happens
def pp.p1_r1(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +C: U32, f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  tn: @+htg: {U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.nat()) == True{} : Bool} -> pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u) -> Lg.Tot.with(funcs, pp.p1.n(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
  tr2: @+htg: {U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.nat()) == False{} : Bool} -> pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u) -> Lg.Tot.with(funcs, pp.p1.r2(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No)) ->
  Lg.Tot.with(funcs, pp.p1.r1(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  pp.yf(x, st, q, g, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, pp.p1.r1(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
    +hry => +hcell => +eat => +hin => f =>
      pp.if_bf(funcs, Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.nat())), pp.p1.n(), pp.p1.r2(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
        U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.nat()),
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.nat()), u, Hp.Tg(Lg.St.cells(u), cy), Mc.T.nat(),
          pp.ev_tag(Mc.M.g(Mc.R.y()), u, cy, hry, hcell), {==}),
        pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u), tn, tr2, f))

def pp.p1_r1_fail(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +C: U32, f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +h6: {U32.is_eq(C, Mc.P.u32_from_nat()) == False{} : Bool},
  +h9: {U32.is_eq(C, Mc.P.byte_to_u32()) == False{} : Bool},
  +h10: {U32.is_eq(C, Mc.P.nat_double()) == False{} : Bool},
  +h11: {U32.is_eq(C, Mc.P.bool_not()) == False{} : Bool}) ->
  Lg.Tot.with(funcs, pp.p1.r1(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  pp.p1_r1(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u, C, f, hrp,
    +_ => f1 => pp.p1_n_fail(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u, C, f1, hrp, h6, h10),
    +_ => f1 => pp.p1_r2_fail(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u, C, f1, hrp, h9, h11))

# big: y a U32 (tu) or not (tr1)
def pp.p1_big(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  tu: @+htg: {U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.u32()) == True{} : Bool} -> pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u) -> Lg.Tot.with(funcs, pp.p1.u(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
  tr1: @+htg: {U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.u32()) == False{} : Bool} -> pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u) -> Lg.Tot.with(funcs, pp.p1.r1(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No)) ->
  Lg.Tot.with(funcs, pp.p1.big(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  pp.yf(x, st, q, g, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, pp.p1.big(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
    +hry => +hcell => +eat => +hin => f =>
      pp.if_bf(funcs, Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.u32())), pp.p1.u(), pp.p1.r1(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
        U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.u32()),
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.u32()), u, Hp.Tg(Lg.St.cells(u), cy), Mc.T.u32(),
          pp.ev_tag(Mc.M.g(Mc.R.y()), u, cy, hry, hcell), {==}),
        pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u), tu, tr1, f))

# the U32 path: t1 = field 2 of y; the arm sees y's term as T.u32(t1)
def pp.p1_u(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +C: U32, f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +htg: {U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.u32()) == True{} : Bool},
  arm: @+u2: Cr.Cir.State -> @+w: U32 -> @f2: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u2) ->
    @+hrp2: {Lg.Reg(u2, Mc.R.p()) == Some{C} : Maybe<&2, U32>} ->
    @+hrt: {Lg.Reg(u2, Mc.R.t1()) == Some{w} : Maybe<&2, U32>} ->
    @+ea: {a == Pr.T.u32(w) : Bk.Term} ->
    Lg.Tot.with(funcs, Mc.M.do([pp.p1.sw()]), u2, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No)) ->
  Lg.Tot.with(funcs, pp.p1.u(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  pp.yf(x, st, q, g, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, pp.p1.u(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
    +hry => +hcell => +eat => +hin => f =>
      +m = Lg.St.cells(u)
      +w = Hp.Fd(2n, m, cy)
      +ea0 = Hp.view.u32(U32.to_nat(Lg.St.next(u)), x, m, cy, 0n, a, eat, MvC.cl.u32_eq_ok(Hp.Tg(m, cy), Mc.T.u32(), htg))
      +ea = Equal.trans(Bk.Term, a, Hp.V.u32(w), Pr.T.u32(w), ea0, IPr.ip.v_u32_eq(w))
      pp.set_fail(funcs, x, st, q, g, a, fs, Lr, cx, cy, Mc.R.t1(), Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.do([pp.p1.sw()]), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No, w,
        MvC.cl.eval_field(2n, Mc.M.g(Mc.R.y()), u, cy, hry, hcell), {==}, {==}, {==}, {==}, {==}, {==}, f,
        +lt => f2 =>
          arm(Lg.St.set(u, Mc.R.t1(), w), w, f2,
            pp.reg_keep(u, Mc.R.t1(), w, Mc.R.p(), C, lt, {==}, hrp),
            MvC.cl.reg_set_eq(u, Mc.R.t1(), w, lt), ea)))

# the switch's default arm (C = 9, 10, 11): nothing happens
def pp.p1_sw_def(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +C: U32, f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +htgt: {Cr.Cir.br_table.target(List.length(&2, Cr.Cir.Stmt, pp.p1.cases()), U32.sub(C, 1), 0n) == List.length(&2, Cr.Cir.Stmt, pp.p1.cases()) : Nat}) ->
  Lg.Tot.with(funcs, Mc.M.do([pp.p1.sw()]), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  pp.seq_nop(funcs, pp.p1.sw(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
    MvC.cl.tot_switch_default(funcs, False{}, Mc.M.sub(Mc.M.g(Mc.R.p()), Mc.M.c(1)), pp.p1.cases(), Mc.M.nop(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
      U32.sub(C, 1), MvC.cl.eval_op(Cr.Cir.Op.sub{}, Mc.M.g(Mc.R.p()), Mc.M.c(1), u, C, 1, hrp, {==}), htgt,
      pp.nop_fm(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u, f)))

# the switch's arm d
def pp.p1_sw_arm(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +C: U32, +d: Nat, +body: Cr.Cir.Stmt,
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +htgt: {Cr.Cir.br_table.target(List.length(&2, Cr.Cir.Stmt, pp.p1.cases()), U32.sub(C, 1), 0n) == d : Nat},
  +hg: {List.get(&2, Cr.Cir.Stmt, pp.p1.cases(), d) == Some{body} : Maybe<&2, Cr.Cir.Stmt>},
  tb: Lg.Tot.with(funcs, body, u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No)) ->
  Lg.Tot.with(funcs, Mc.M.do([pp.p1.sw()]), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  pp.seq_nop(funcs, pp.p1.sw(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
    MvC.cl.tot_switch_arm(funcs, False{}, Mc.M.sub(Mc.M.g(Mc.R.p()), Mc.M.c(1)), pp.p1.cases(), Mc.M.nop(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
      U32.sub(C, 1), d, body, MvC.cl.eval_op(Cr.Cir.Op.sub{}, Mc.M.g(Mc.R.p()), Mc.M.c(1), u, C, 1, hrp, {==}), htgt, hg, tb))

def pp.lo_k(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, +s2: Cr.Cir.State, o: pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy)(s2)) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([pp.tail_stmt()]), s2, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H):
  pp.seq_nop(R.Funcs(extra), pp.tail_stmt(), s2, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H,
    pp.tail(extra, x, st, s0, q, g, a, fs, Lr, cx, cy, H, ef1, s2, o))

# the low half (C <= 11): big, then the tail
def pp.p1_lo(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, +u: Cr.Cir.State,
  +hle: {Cr.Cir.eval(Mc.M.le(Mc.M.g(Mc.R.p()), Mc.M.c(11)), u) == Some{1} : Maybe<&2, U32>},
  tb: Lg.Tot.with(R.Funcs(extra), pp.p1.big(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No)) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.top(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H):
  +funcs = R.Funcs(extra)
  MvC.cl.tot_if_t(funcs, Mc.M.le(Mc.M.g(Mc.R.p()), Mc.M.c(11)), Mc.M.do([pp.p1.big(), pp.tail_stmt()]), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H,
    1, hle, {==},
    pp.seq(funcs, pp.p1.big(), Mc.M.do([pp.tail_stmt()]), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H,
      pp.wkq(funcs, pp.p1.big(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), s2 => Lg.Tot.with(funcs, Mc.M.do([pp.tail_stmt()]), s2, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H), Lg.No, H,
        s2 => o => pp.lo_k(extra, x, st, s0, q, g, a, fs, Lr, cx, cy, H, ef1, s2, o),
        k2 => s2 => e => Empty.absurd(H(k2, s2), e), tb)))

# M.prim1: cases
# --------------

def pp.st_arg(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term, +r: Bk.Term,
  +ea: {a == b : Bk.Term}, h: Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, b}, r)) ->
  Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, a}, r):
  %Equal.sym(Bk.Term, a, b, ea) : Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, _}, r)
  h

def pp.st_res(+ds: List<&2, Bk.Def>, +t: Bk.Term, +r1: Bk.Term, +r2: Bk.Term,
  +er: {r1 == r2 : Bk.Term}, h: Pr.Steps(ds, t, r1)) -> Pr.Steps(ds, t, r2):
  %er : Pr.Steps(ds, t, _)
  h

def pp.hm_nat(+x: Hp.Cx, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +n: Nat,
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, g, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  hst: Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{q, g, a}, Pr.T.nat(n))) ->
  A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, Hp.V.nat(n), fs}}):
  +ds = Hp.Cx.ds(x)
  hm0 = pp.sem(ds, s0, fs, Bk.Term.App{q, g, a}, Pr.T.nat(n), et, ok, hfs, hst, PrP.e.val.nat(ds, n), pp.cn_nat(n))
  {(%Equal.sym(Bk.Term, Hp.V.nat(n), Pr.T.nat(n), IPr.ip.v_nat_eq(n)) : A.AO.ok_multi(ds, s0, A.AO.next{A.AS{True{}, _, fs}}); hm0) :
    A.AO.ok_multi(ds, s0, A.AO.next{A.AS{True{}, Hp.V.nat(n), fs}})}

# natz(r) with r = 0: n = the image's Zero
def pp.natz_z(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +w: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool}, f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +ew: {w == 0 : U32},
  hm: A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, Hp.V.nat(U32.to_nat(w)), fs}})) ->
  Lg.Tot.with(funcs, Mc.M.set(Mc.R.n(), Mc.M.c(Mc.I.zero())), u, Me.Budget(x, st, s0), pp.Res(x, st, s0, g, a, fs, cx, cy, Hp.V.nat(U32.to_nat(w))), Lg.No):
  hm0 = {(%ew : A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, Hp.V.nat(U32.to_nat(_)), fs}}); hm) :
    A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, Pg.Program.ctor(Mc.Img.name.zero(), []), fs}})}
  %Equal.sym(U32, w, 0, ew) : Lg.Tot.with(funcs, Mc.M.set(Mc.R.n(), Mc.M.c(Mc.I.zero())), u, Me.Budget(x, st, s0), pp.Res(x, st, s0, g, a, fs, cx, cy, Hp.V.nat(U32.to_nat(_))), Lg.No)
  pp.const_res(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, Pg.Program.ctor(Mc.Img.name.zero(), []), u, Mc.M.c(Mc.I.zero()), Mc.I.zero(), iv, f, {==},
    +hH => pp.ctor_root(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], Mc.I.zero(), Mc.Img.name.zero(), hH,
      pp.img_ats(x, Lg.St.cells(u), MvC.cl.fix_img(x, u, MvC.cl.h_fix(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH)),
        {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(u), Mc.I.zero(), Pg.Program.ctor(Mc.Img.name.zero(), [])) == True{} : Bool},
        +_ => +_ => +_ => +_ => +_ => +_ => +hz => hz), {==}),
    hm0)

# natz(r) with r != 0: a new Nat cell
def pp.natz_nz(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +r: Nat, +w: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrr: {Lg.Reg(u, r) == Some{w} : Maybe<&2, U32>},
  hm: A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, Hp.V.nat(U32.to_nat(w)), fs}})) ->
  Lg.Tot.with(funcs, Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.nat()), Mc.M.g(r), Mc.M.c(0)), u, Me.Budget(x, st, s0), pp.Res(x, st, s0, g, a, fs, cx, cy, Hp.V.nat(U32.to_nat(w))), Lg.No):
  +hev = MvC.cl.ev_get(r, x, u, Lr, [], w, {==}, hrr)
  +he : {R.Evs([Mc.M.c(Mc.M.h.nat()), Mc.M.g(r), Mc.M.c(0)], x, u, Lr, []) == Some{[Mc.M.h.nat(), w, 0]} : Maybe<&2, List<&2, U32>>} =
    (%Equal.sym(Maybe<&2, U32>, R.Ev(Mc.M.g(r), x, u, Lr, []), Some{w}, hev) :
      {R.Evs.con(Some{Mc.M.h.nat()}, R.Evs.con(_, R.Evs.con(Some{0}, Some{[]}))) == Some{[Mc.M.h.nat(), w, 0]} : Maybe<&2, List<&2, U32>>}; {==})
  pp.mk_res(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, Hp.V.nat(U32.to_nat(w)), u, Mc.M.c(Mc.M.h.nat()), Mc.M.g(r), Mc.M.c(0), Mc.M.h.nat(), w, 0,
    iv, hlr, f, he, {==}, +hroom => pp.mk_node_nat(x, u, Lr, w, hroom), hm)

def pp.natz_res(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +r: Nat, +w: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrr: {Lg.Reg(u, r) == Some{w} : Maybe<&2, U32>},
  hm: A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, Hp.V.nat(U32.to_nat(w)), fs}})) ->
  Lg.Tot.with(funcs, pp.natz(r), u, Me.Budget(x, st, s0), pp.Res(x, st, s0, g, a, fs, cx, cy, Hp.V.nat(U32.to_nat(w))), Lg.No):
  +R0 = Hp.V.nat(U32.to_nat(w))
  pp.if_bf(funcs, Mc.M.eq(Mc.M.g(r), Mc.M.c(0)), Mc.M.set(Mc.R.n(), Mc.M.c(Mc.I.zero())), Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.nat()), Mc.M.g(r), Mc.M.c(0)),
    u, Me.Budget(x, st, s0), pp.Res(x, st, s0, g, a, fs, cx, cy, R0), Lg.No, U32.is_eq(w, 0),
    MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(r), Mc.M.c(0), u, w, 0, hrr, {==}),
    pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u) & A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, R0, fs}}),
    +h => fh => IPr.ip.pair_elim(pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u), A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, R0, fs}}),
      Lg.Tot.with(funcs, Mc.M.set(Mc.R.n(), Mc.M.c(Mc.I.zero())), u, Me.Budget(x, st, s0), pp.Res(x, st, s0, g, a, fs, cx, cy, R0), Lg.No), fh,
      f1 => hm1 => pp.natz_z(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u, w, iv, f1, MvC.cl.u32_eq_ok(w, 0, h), hm1)),
    +_ => fh => IPr.ip.pair_elim(pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u), A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, R0, fs}}),
      Lg.Tot.with(funcs, Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.nat()), Mc.M.g(r), Mc.M.c(0)), u, Me.Budget(x, st, s0), pp.Res(x, st, s0, g, a, fs, cx, cy, R0), Lg.No), fh,
      f1 => hm1 => pp.natz_nz(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u, r, w, iv, hlr, f1, hrr, hm1)),
    (f, hm))

# do([natz(r), wok = 1])
def pp.case_natz(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +u: Cr.Cir.State, +r: Nat, +w: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  f: pp.Fail(x, st, q, g, a, fs, Lr, cx, cy)(u),
  +hrr: {Lg.Reg(u, r) == Some{w} : Maybe<&2, U32>},
  hm: A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, Hp.V.nat(U32.to_nat(w)), fs}})) ->
  Lg.Tot.with(funcs, Mc.M.do([pp.natz(r), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No):
  pp.seq(funcs, pp.natz(r), Mc.M.do([Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
    pp.wkq(funcs, pp.natz(r), u, Me.Budget(x, st, s0), pp.Res(x, st, s0, g, a, fs, cx, cy, Hp.V.nat(U32.to_nat(w))),
      s6 => Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), s6, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
      Lg.No, Lg.No,
      s6 => res => pp.res_wok(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, Hp.V.nat(U32.to_nat(w)), s6, res), k2 => s6 => e2 => e2,
      pp.natz_res(funcs, x, st, s0, q, g, a, fs, Lr, cx, cy, u, r, w, iv, hlr, f, hrr, hm)))
def pp.p1c6_n(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.u32_from_nat(Hp.Cx.ds(x), k), +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{6} : Maybe<&2, U32>},
  +htn: {U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.nat()) == True{} : Bool}) ->
  Lg.Tot.with(funcs, pp.p1.n(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  +ds = Hp.Cx.ds(x)
  +m = Lg.St.cells(u)
  +w = Hp.Fd(2n, m, cy)
  pp.yf(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, pp.p1.n(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No),
    +hry => +hcell => +eat => +hin => f1 =>
      +ea0 = Hp.view.nat(U32.to_nat(Lg.St.next(u)), x, m, cy, 0n, a, eat, MvC.cl.u32_eq_ok(Hp.Tg(m, cy), Mc.T.nat(), htn))
      +ea = Equal.trans(Bk.Term, a, Hp.V.nat(U32.to_nat(w)), Pr.T.nat(U32.to_nat(w)), ea0, IPr.ip.v_nat_eq(U32.to_nat(w)))
      hst0 = Pr.eval.u32_from_nat(ds, k, q, U32.to_nat(w), hlq, okp)
      hst = pp.st_arg(ds, q, k, a, Pr.T.nat(U32.to_nat(w)), Pr.T.u32(w), ea,
        pp.st_res(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.nat(U32.to_nat(w))}, Pr.T.u32(U32.from_nat(U32.to_nat(w))), Pr.T.u32(w),
          Equal.cong(U32, Bk.Term, z => Pr.T.u32(z), U32.from_nat(U32.to_nat(w)), w, IP.img.u32.from_to(w)), hst0))
      pp.seq_nop(funcs, Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_from_nat())), pp.p1.mk6(), pp.p1.nd()), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No,
        MvC.cl.tot_if_t(funcs, Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_from_nat())), pp.p1.mk6(), pp.p1.nd(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No,
          Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 6, Mc.P.u32_from_nat()),
          MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_from_nat()), u, 6, Mc.P.u32_from_nat(), hrp, {==}), {==},
          pp.case_u32(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, Mc.M.f(2n, Mc.M.g(Mc.R.y())), w, iv, hlr, et, ok, hfs, f1,
            MvC.cl.ev_field(2n, Mc.M.g(Mc.R.y()), x, u, Lr, [], cy, MvC.cl.ev_get(Mc.R.y(), x, u, Lr, [], cy, {==}, hry), hin), hst))))

def pp.p1c8_arm(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.byte_from_u32(Hp.Cx.ds(x), k), +u: Cr.Cir.State, +w: U32, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrt: {Lg.Reg(u, Mc.R.t1()) == Some{w} : Maybe<&2, U32>},
  +ea: {a == Pr.T.u32(w) : Bk.Term}) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.and(Mc.M.g(Mc.R.t1()), Mc.M.c(255)))), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  +ds = Hp.Cx.ds(x)
  +b = Sd.Byte.from_u32(w)
  +i = Sd.Byte.to_u32(b)
  +hz = RIn.in.byte_shrn8_zero(b)
  +hlt = Ret.rt.wc.word_ok_8_lt(i, K.bool.and_i(U32.is_le(8, 32), U32.is_zero(U32.shrn(i, 8n)), {==}, hz))
  +tk = IPr.ip.word_take(8n, i)
  +e1 = IPr.ip.byte_to_u32_take(i, hz)
  +e2 : {U32.is_eq(Sd.Byte.to_u32(tk), i) == True{} : Bool} =
    (%Equal.sym(U32, Sd.Byte.to_u32(tk), i, e1) : {U32.is_eq(_, i) == True{} : Bool}; MvC.cl.u32_eq_refl(i))
  +e3 = Equal.trans(Bool, Sd.Byte.is_eq(tk, b), U32.is_eq(Sd.Byte.to_u32(tk), i), True{}, Equal.sym(Bool, U32.is_eq(Sd.Byte.to_u32(tk), i), Sd.Byte.is_eq(tk, b), IPr.ip.byte_eq_u32(tk, b)), e2)
  +etk = IPr.ip.word_cmp_ok(8n, tk, b, e3)
  +er = Equal.trans(Bk.Term, Hp.V.word(8n, i), Pr.T.word(8n, tk), Pr.T.byte(b), IPr.ip.v_word_is_take(8n, i),
    Equal.cong(Word(8n), Bk.Term, z => Pr.T.word(8n, z), tk, b, etk))
  hst = pp.st_arg(ds, q, k, a, Pr.T.u32(w), Pr.T.byte(b), ea, Pr.eval.byte_from_u32(ds, k, q, w, hlq, okp))
  hm0 = pp.sem(ds, s0, fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}, Pr.T.byte(b), et, ok, hfs, hst, PrP.e.val.byte(ds, b), pp.cn_word(8n, b))
  hm = {(%Equal.sym(Bk.Term, Hp.V.word(8n, i), Pr.T.byte(b), er) : A.AO.ok_multi(ds, s0, A.AO.next{A.AS{True{}, _, fs}}); hm0) :
    A.AO.ok_multi(ds, s0, A.AO.next{A.AS{True{}, Hp.V.word(8n, i), fs}})}
  +he0 = MvC.cl.eval_op(Cr.Cir.Op.add{}, Mc.M.c(Mc.I.cache()), Mc.M.and(Mc.M.g(Mc.R.t1()), Mc.M.c(255)), u, Mc.I.cache(), U32.and(w, 255), {==},
    MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.g(Mc.R.t1()), Mc.M.c(255), u, w, 255, hrt, {==}))
  +he : {Cr.Cir.eval(Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.and(Mc.M.g(Mc.R.t1()), Mc.M.c(255))), u) == Some{U32.add(Mc.I.cache(), i)} : Maybe<&2, U32>} =
    (%IPr.ip.u32_and_255(w) : {Cr.Cir.eval(Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.and(Mc.M.g(Mc.R.t1()), Mc.M.c(255))), u) == Some{U32.add(Mc.I.cache(), _)} : Maybe<&2, U32>}; he0)
  pp.case_set(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.and(Mc.M.g(Mc.R.t1()), Mc.M.c(255))), U32.add(Mc.I.cache(), i), Hp.V.word(8n, i),
    iv, f, he, +hH => Ret.rt.u.img_cache_root(x, u, Lr, [Hp.Rt{cx, 0n, Bk.Term.Ref{k}}, Hp.Rt{cy, 0n, a}], fs, [], i, hH, hlt), hm)

def pp.p1c9_r2(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.byte_to_u32(Hp.Cx.ds(x), k), +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{9} : Maybe<&2, U32>}) ->
  Lg.Tot.with(funcs, pp.p1.r2(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  +ds = Hp.Cx.ds(x)
  pp.yf(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, pp.p1.r2(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No),
    +hry => +hcell => +eat => +hin => f =>
      +m = Lg.St.cells(u)
      +cw = Bool.and(U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), 8))
      +cb = Bool.and(U32.is_eq(9, Mc.P.byte_to_u32()), cw)
      +hew = pp.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8)), u,
        U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), 8),
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word()), u, Hp.Tg(m, cy), Mc.T.word(),
          pp.ev_tag(Mc.M.g(Mc.R.y()), u, cy, hry, hcell), {==}),
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8), u, Hp.Fd(2n, m, cy), 8,
          MvC.cl.eval_field(2n, Mc.M.g(Mc.R.y()), u, cy, hry, hcell), {==}))
      +he = pp.ev_and(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_to_u32())),
        Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8))), u,
        U32.is_eq(9, Mc.P.byte_to_u32()), cw,
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_to_u32()), u, 9, Mc.P.byte_to_u32(), hrp, {==}), hew)
      pp.if_bf(funcs, Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_to_u32())), Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8)))), pp.p1.b(), pp.p1.r3(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No, cb, he, pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
        +h => f1 =>
          +hc = K.bool.and_r(U32.is_eq(9, Mc.P.byte_to_u32()), cw, h)
          +h19 = K.bool.and_l(U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), 8), hc)
          +h8 = K.bool.and_r(U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), 8), hc)
          +e8 = MvC.cl.u32_eq_ok(Hp.Fd(2n, m, cy), 8, h8)
          +v3 = Hp.Fd(3n, m, cy)
          +hok0 = Pair.fst({Hp.V.word.ok(Hp.Fd(2n, m, cy), v3) == True{} : Bool}, {a == Hp.V.word(U32.to_nat(Hp.Fd(2n, m, cy)), v3) : Bk.Term}, Hp.view.word(U32.to_nat(Lg.St.next(u)), x, m, cy, 0n, a, eat, MvC.cl.u32_eq_ok(Hp.Tg(m, cy), Mc.T.word(), h19)))
          +ea0 = Pair.snd({Hp.V.word.ok(Hp.Fd(2n, m, cy), v3) == True{} : Bool}, {a == Hp.V.word(U32.to_nat(Hp.Fd(2n, m, cy)), v3) : Bk.Term}, Hp.view.word(U32.to_nat(Lg.St.next(u)), x, m, cy, 0n, a, eat, MvC.cl.u32_eq_ok(Hp.Tg(m, cy), Mc.T.word(), h19)))
          +hok : {Hp.V.word.ok(8, v3) == True{} : Bool} = (%e8 : {Hp.V.word.ok(_, v3) == True{} : Bool}; hok0)
          +hz = K.bool.and_r(U32.is_le(8, 32), U32.is_zero(U32.shrn(v3, 8n)), hok)
          +ea1 : {a == Hp.V.word(8n, v3) : Bk.Term} = (%e8 : {a == Hp.V.word(U32.to_nat(_), v3) : Bk.Term}; ea0)
          +bw = IPr.ip.word_take(8n, v3)
          +ea = Equal.trans(Bk.Term, a, Hp.V.word(8n, v3), Pr.T.byte(bw), ea1, IPr.ip.v_word_is_take(8n, v3))
          hst = pp.st_arg(ds, q, k, a, Pr.T.byte(bw), Pr.T.u32(v3), ea,
            pp.st_res(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.byte(bw)}, Pr.T.u32(Sd.Byte.to_u32(bw)), Pr.T.u32(v3),
              Equal.cong(U32, Bk.Term, z => Pr.T.u32(z), Sd.Byte.to_u32(bw), v3, IPr.ip.byte_to_u32_take(v3, hz)),
              Pr.eval.byte_to_u32(ds, k, q, bw, hlq, okp)))
          pp.case_u32(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, Mc.M.f(3n, Mc.M.g(Mc.R.y())), v3, iv, hlr, et, ok, hfs, f1,
            MvC.cl.ev_field(3n, Mc.M.g(Mc.R.y()), x, u, Lr, [], cy, MvC.cl.ev_get(Mc.R.y(), x, u, Lr, [], cy, {==}, hry), hin), hst),
        +_ => f1 => pp.p1_r3_fail(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 9, f1, hrp, {==}), f))

def pp.p1c10_b(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.nat_double(Hp.Cx.ds(x), k), +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +w: U32,
  +hry: {Lg.Reg(u, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hcell: {Lg.St.is_cell(u, cy) == True{} : Bool},
  +hw: {w == Hp.Fd(2n, Lg.St.cells(u), cy) : U32},
  +ea: {a == Pr.T.nat(U32.to_nat(w)) : Bk.Term},
  +h: {Bool.and(U32.is_eq(10, Mc.P.nat_double()), U32.is_lt(w, 2147483648)) == True{} : Bool}) ->
  Lg.Tot.with(funcs, pp.p1.ndb(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  +ds = Hp.Cx.ds(x)
  +hlt = K.bool.and_r(U32.is_eq(10, Mc.P.nat_double()), U32.is_lt(w, 2147483648), h)
  +w2 = U32.shl(w)
  +en = IPr.ip.u32_shl_double(w, hlt)
  hst0 = Pr.eval.nat_double(ds, k, q, U32.to_nat(w), hlq, okp)
  hst = pp.st_arg(ds, q, k, a, Pr.T.nat(U32.to_nat(w)), Pr.T.nat(U32.to_nat(w2)), ea,
    pp.st_res(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.nat(U32.to_nat(w))}, Pr.T.nat(Nat.double(U32.to_nat(w))), Pr.T.nat(U32.to_nat(w2)),
      Equal.cong(Nat, Bk.Term, z => Pr.T.nat(z), Nat.double(U32.to_nat(w)), U32.to_nat(w2), Equal.sym(Nat, U32.to_nat(w2), Nat.double(U32.to_nat(w)), en)), hst0))
  +hev : {Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.y())), u) == Some{w} : Maybe<&2, U32>} =
    (%Equal.sym(U32, w, Hp.Fd(2n, Lg.St.cells(u), cy), hw) : {Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.y())), u) == Some{_} : Maybe<&2, U32>};
     MvC.cl.eval_field(2n, Mc.M.g(Mc.R.y()), u, cy, hry, hcell))
  pp.set_fail(funcs, x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, Mc.R.t1(), Mc.M.shl(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(1)),
    Mc.M.do([pp.natz(Mc.R.t1()), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No, w2,
    MvC.cl.eval_op(Cr.Cir.Op.shl{}, Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(1), u, w, 1, hev, {==}),
    {==}, {==}, {==}, {==}, {==}, {==}, f,
    +lt => f2 =>
      pp.case_natz(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, Lg.St.set(u, Mc.R.t1(), w2), Mc.R.t1(), w2, iv, hlr, f2, MvC.cl.reg_set_eq(u, Mc.R.t1(), w2, lt),
        pp.hm_nat(x, s0, q, Bk.Term.Ref{k}, a, fs, U32.to_nat(w2), et, ok, hfs, hst)))

def pp.p1c10_n(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.nat_double(Hp.Cx.ds(x), k), +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{10} : Maybe<&2, U32>},
  +htn: {U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.nat()) == True{} : Bool}) ->
  Lg.Tot.with(funcs, pp.p1.n(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  +ds = Hp.Cx.ds(x)
  +m = Lg.St.cells(u)
  +w = Hp.Fd(2n, m, cy)
  +cl2 = U32.is_lt(w, 2147483648)
  pp.seq_nop(funcs, Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_from_nat())), pp.p1.mk6(), pp.p1.nd()), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No,
    MvC.cl.tot_if_f(funcs, Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_from_nat())), pp.p1.mk6(), pp.p1.nd(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No,
      Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 10, Mc.P.u32_from_nat()),
      MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.u32_from_nat()), u, 10, Mc.P.u32_from_nat(), hrp, {==}), {==},
      pp.yf(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, pp.p1.nd(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No),
        +hry => +hcell => +eat => +hin => f1 =>
          +ea0 = Hp.view.nat(U32.to_nat(Lg.St.next(u)), x, m, cy, 0n, a, eat, MvC.cl.u32_eq_ok(Hp.Tg(m, cy), Mc.T.nat(), htn))
          +ea = Equal.trans(Bk.Term, a, Hp.V.nat(U32.to_nat(w)), Pr.T.nat(U32.to_nat(w)), ea0, IPr.ip.v_nat_eq(U32.to_nat(w)))
          +he = pp.ev_and(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.nat_double())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(2147483648)), u,
            U32.is_eq(10, Mc.P.nat_double()), cl2,
            MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.nat_double()), u, 10, Mc.P.nat_double(), hrp, {==}),
            MvC.cl.eval_op(Cr.Cir.Op.lt_u{}, Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(2147483648), u, w, 2147483648,
              MvC.cl.eval_field(2n, Mc.M.g(Mc.R.y()), u, cy, hry, hcell), {==}))
          pp.if_bf(funcs, Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.nat_double())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(2147483648))), pp.p1.ndb(), Cr.Cir.Stmt.nop{}, u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No, Bool.and(U32.is_eq(10, Mc.P.nat_double()), cl2), he,
            pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
            +h => f2 => pp.p1c10_b(funcs, x, st, s0, q, k, a, fs, Lr, cx, cy, iv, hlr, et, ok, hfs, hlq, okp, u, f2, w, hry, hcell, {==}, ea, h),
            +_ => f2 => MvC.cl.tot_nop(funcs, u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No, Inl{f2}), f1))))

def pp.cells_set(u: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.cells(Lg.St.set(u, r, v)) == Lg.St.cells(u) : Cr.Cir.Cells}:
  match u:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

# the read of a Bool (M.read_bool), and its uses in bool_not, bool_and, bool_or
# ---------------------------------------------------------------------------

# what dst says of t
def ppb.B(+t: Bk.Term, +v: U32) -> Type:
  Or({U32.is_lt(v, 2) == False{} : Bool}, (&bb:Bool -> Pair({v == Bool.to_u32(bb) : U32}, {t == Pr.T.bool(bb) : Bk.Term})))

# M.read_bool's parts
def ppb.s_if2(+dst: Nat) -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.true())), Mc.M.set(dst, Mc.M.c(1)),
    Mc.M.if(Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.false())), Mc.M.set(dst, Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(2))))

def ppb.s_lab(+r: Nat, +dst: Nat) -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(dst, Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(r)))), ppb.s_if2(dst)])

def ppb.c_lab(+r: Nat) -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.last(r), Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(r))), Mc.M.c(Mc.T.lab())))

def ppb.s_pair(+r: Nat, +dst: Nat) -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.pair(r), Mc.M.if(ppb.c_lab(r), ppb.s_lab(r, dst), Mc.M.set(dst, Mc.M.c(2))), Mc.M.set(dst, Mc.M.c(2)))

# two reads of one cell give one term
def ppb.tm_uniq(+g1: Nat, +g2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t1: Bk.Term, +t2: Bk.Term,
  +e1: {Hp.V.tm(g1, x, m, c, d) == Some{t1} : Maybe<&2, Bk.Term>},
  +e2: {Hp.V.tm(g2, x, m, c, d) == Some{t2} : Maybe<&2, Bk.Term>}) -> {t1 == t2 : Bk.Term}:
  +f1 = Hp.view.more(g1, g2, x, m, c, d, t1, e1)
  +f2 = RO.out.tr(Nat, z => {Hp.V.tm(z, x, m, c, d) == Some{t2} : Maybe<&2, Bk.Term>}, Nat.add(g2, g1), Nat.add(g1, g2),
    MvC.cl.add_comm(g2, g1), Hp.view.more(g2, g1, x, m, c, d, t2, e2))
  HpV.view.maybe.inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1}, Hp.V.tm(Nat.add(g1, g2), x, m, c, d), Some{t2},
    Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(Nat.add(g1, g2), x, m, c, d), Some{t1}, f1), f2))

# the image cells True and False read as the Bools
def ppb.img_t(+x: Hp.Cx, +m: Cr.Cir.Cells, +gl: Nat, +c: U32, +t: Bk.Term, bb: Bool,
  +hi: {Hp.ImgOK(x, m) == True{} : Bool},
  +htm: {Hp.V.tm(gl, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +ec: {c == Bool.pick(U32, bb, Mc.I.true(), Mc.I.false()) : U32}) -> {t == Pr.T.bool(bb) : Bk.Term}:
  match bb:
    case True{}:
      +g = U32.to_nat(Hp.Cx.im(x))
      +htm2 = RO.out.tr(U32, z => {Hp.V.tm(gl, x, m, z, 0n) == Some{t} : Maybe<&2, Bk.Term>}, c, Mc.I.true(), ec, htm)
      pp.img_ats(x, m, hi, {t == Pr.T.bool(True{}) : Bk.Term},
        +_ => +ht => +_ => +_ => +_ => +_ => +_ =>
          +his = K.bool.and_r(Hp.Fl(m, Mc.I.true(), Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, Mc.I.true(), 0n), Pg.Program.bit(True{})),
            K.bool.and_l(Hp.Fl(m, Mc.I.true(), Mc.F.static()) && Hp.V.is(Hp.V.tm(g, x, m, Mc.I.true(), 0n), Pg.Program.bit(True{})),
              Hp.ImgOK.within(Hp.V.cells(g, m, Mc.I.true()), x), ht))
          ppb.tm_uniq(gl, g, x, m, Mc.I.true(), 0n, t, Pg.Program.bit(True{}), htm2,
            RO.out.v_is_ok(Hp.V.tm(g, x, m, Mc.I.true(), 0n), Pg.Program.bit(True{}), his)))
    case False{}:
      +g = U32.to_nat(Hp.Cx.im(x))
      +htm2 = RO.out.tr(U32, z => {Hp.V.tm(gl, x, m, z, 0n) == Some{t} : Maybe<&2, Bk.Term>}, c, Mc.I.false(), ec, htm)
      pp.img_ats(x, m, hi, {t == Pr.T.bool(False{}) : Bk.Term},
        +_ => +_ => +hf => +_ => +_ => +_ => +_ =>
          +his = K.bool.and_r(Hp.Fl(m, Mc.I.false(), Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, Mc.I.false(), 0n), Pg.Program.bit(False{})),
            K.bool.and_l(Hp.Fl(m, Mc.I.false(), Mc.F.static()) && Hp.V.is(Hp.V.tm(g, x, m, Mc.I.false(), 0n), Pg.Program.bit(False{})),
              Hp.ImgOK.within(Hp.V.cells(g, m, Mc.I.false()), x), hf))
          ppb.tm_uniq(gl, g, x, m, Mc.I.false(), 0n, t, Pg.Program.bit(False{}), htm2,
            RO.out.v_is_ok(Hp.V.tm(g, x, m, Mc.I.false(), 0n), Pg.Program.bit(False{}), his)))

def ppb.q1_of(q: Bk.Quan, +h: {RO.out.is_q1(q) == True{} : Bool}) -> {q == Bk.Quan.Q1{} : Bk.Quan}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({Bk.Quan.Q0{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      K.bool.ff({Bk.Quan.Q2{} == Bk.Quan.Q1{} : Bk.Quan}, h)

def ppb.tup_elim(t: Bk.Term, +h: {RO.out.is_q1_tup(t) == True{} : Bool}, -G: Type,
  cont: @+q: Bk.Quan -> @+a1: Bk.Term -> @+a2: Bk.Term -> @+et: {t == Bk.Term.Tup{q, a1, a2} : Bk.Term} ->
    @+hq: {RO.out.is_q1(q) == True{} : Bool} -> G) -> G:
  match t:
    case Bk.Term.Tup{+q, +a1, +a2}: cont(q, a1, a2, {==}, h)
    case Bk.Term.Var{_}: K.bool.ff(G, h)
    case Bk.Term.Ref{_}: K.bool.ff(G, h)
    case Bk.Term.Ann{_, _}: K.bool.ff(G, h)
    case Bk.Term.Let{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Typ{_}: K.bool.ff(G, h)
    case Bk.Term.Min{_, _}: K.bool.ff(G, h)
    case Bk.Term.All{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Lam{_, _}: K.bool.ff(G, h)
    case Bk.Term.App{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Sig{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Prj{_}: K.bool.ff(G, h)
    case Bk.Term.Enu{_}: K.bool.ff(G, h)
    case Bk.Term.Lab{_}: K.bool.ff(G, h)
    case Bk.Term.Mat{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Efq{}: K.bool.ff(G, h)
    case Bk.Term.Eql{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Rfl{}: K.bool.ff(G, h)
    case Bk.Term.Rwt{_, _, _}: K.bool.ff(G, h)

# Tup{q, a1, a2} with q = Q1, a1 = Lab{nm}, a2 = Lab{unit} is the Bool bb
def ppb.bit_eq(+t: Bk.Term, +q: Bk.Quan, +a1: Bk.Term, +a2: Bk.Term, +kk: List<&2, Word(8n)>, +nm: List<&2, Word(8n)>, +bb: Bool,
  +et: {t == Bk.Term.Tup{q, a1, a2} : Bk.Term},
  +hq: {RO.out.is_q1(q) == True{} : Bool},
  +ea1: {a1 == Bk.Term.Lab{kk} : Bk.Term},
  +ek: {kk == nm : List<&2, Word(8n)>},
  +ea2: {a2 == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
  +eb: {Pr.T.bool(bb) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{nm}, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term}) ->
  {t == Pr.T.bool(bb) : Bk.Term}:
  +T0 = {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{nm}, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term}
  +eq1 = ppb.q1_of(q, hq)
  +h0 : {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{nm}, Bk.Term.Lab{Pg.Program.name.unit()}} == T0 : Bk.Term} = {==}
  +h1 = RO.out.tr(Bk.Quan, z => {Bk.Term.Tup{z, Bk.Term.Lab{nm}, Bk.Term.Lab{Pg.Program.name.unit()}} == T0 : Bk.Term},
    Bk.Quan.Q1{}, q, Equal.sym(Bk.Quan, q, Bk.Quan.Q1{}, eq1), h0)
  +ea1n = Equal.trans(Bk.Term, a1, Bk.Term.Lab{kk}, Bk.Term.Lab{nm}, ea1,
    Equal.cong(List<&2, Word(8n)>, Bk.Term, z => Bk.Term.Lab{z}, kk, nm, ek))
  +h2 = RO.out.tr(Bk.Term, z => {Bk.Term.Tup{q, z, Bk.Term.Lab{Pg.Program.name.unit()}} == T0 : Bk.Term},
    Bk.Term.Lab{nm}, a1, Equal.sym(Bk.Term, a1, Bk.Term.Lab{nm}, ea1n), h1)
  +h3 = RO.out.tr(Bk.Term, z => {Bk.Term.Tup{q, a1, z} == T0 : Bk.Term},
    Bk.Term.Lab{Pg.Program.name.unit()}, a2, Equal.sym(Bk.Term, a2, Bk.Term.Lab{Pg.Program.name.unit()}, ea2), h2)
  Equal.trans(Bk.Term, t, Bk.Term.Tup{q, a1, a2}, Pr.T.bool(bb), et,
    Equal.trans(Bk.Term, Bk.Term.Tup{q, a1, a2}, T0, Pr.T.bool(bb), h3, Equal.sym(Bk.Term, Pr.T.bool(bb), T0, eb)))

# RO.out.eval_is_lab_expr without RO.Out.St
def ppb.eval_is_lab(+x: Hp.Cx, +st: Cr.Cir.State, +e: Cr.Cir.Expr, +g: Nat, +c: U32, +t: Bk.Term, +i: U32, +name: List<&2, Word(8n)>,
  +he: {Cr.Cir.eval(e, st) == Some{c} : Maybe<&2, U32>},
  +ho: RO.Out.OkCell(x, Lg.St.cells(st), Lg.St.next(st), Lg.St.first(st), Lg.St.image(st), g, c, t),
  +hk: RO.Out.KLab.ok(Hp.Cx.ks(x), i, name)) ->
  {Cr.Cir.eval(Mc.M.is_lab(e, i), st) == Some{Bool.to_u32(RO.out.is_lab_eq(t, name))} : Maybe<&2, U32>}:
  +m = Lg.St.cells(st)
  +htm = RO.out.ok_tm(x, m, Lg.St.next(st), Lg.St.first(st), Lg.St.image(st), g, c, t, ho)
  +hc : {Lg.St.is_cell(st, c) == True{} : Bool} = RO.out.ok_is_cell(x, m, Lg.St.next(st), Lg.St.first(st), Lg.St.image(st), g, c, t, ho)
  +ef0 = MvC.cl.eval_field(0n, e, st, c, he, hc)
  +ef2 = MvC.cl.eval_field(2n, e, st, c, he, hc)
  +etg = MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.f(0n, e), Mc.M.c(63), st, Hp.Fd(0n, m, c), 63, ef0, {==})
  +el1 = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(e), Mc.M.c(13), st, Hp.Tg(m, c), 13, etg, {==})
  +el2 = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.f(2n, e), Mc.M.c(i), st, Hp.Fd(2n, m, c), i, ef2, {==})
  +eand2 = pp.ev_and(Mc.M.eq(Mc.M.tag(e), Mc.M.c(13)), Mc.M.eq(Mc.M.f(2n, e), Mc.M.c(i)), st,
    U32.is_eq(Hp.Tg(m, c), 13), U32.is_eq(Hp.Fd(2n, m, c), i), el1, el2)
  +eand3 = RO.out.tr(Bool, bq => {Cr.Cir.eval(Mc.M.is_lab(e, i), st) == Some{Bool.to_u32(Bool.and(bq, U32.is_eq(Hp.Fd(2n, m, c), i)))} : Maybe<&2, U32>},
    U32.is_eq(Hp.Tg(m, c), 13), RO.out.is_lab(t), RO.out.lab_test(x, m, g, c, t, htm), eand2)
  RO.out.eval_is_lab_fin(t, x, m, st, e, g, c, i, name, htm, hk, eand3)

# the continuation of the read
def ppb.KT(+u: Cr.Cir.State, +r: Nat, +dst: Nat, +c: U32, +t: Bk.Term, -Q: Cr.Cir.State -> Type, -P: Cr.Cir.State -> Type) -> Type:
  @+v: U32 -> @+s2: Cr.Cir.State -> P(s2) -> @+hv: {Lg.Reg(s2, dst) == Some{v} : Maybe<&2, U32>} ->
     @+hc: {Lg.St.cells(s2) == Lg.St.cells(u) : Cr.Cir.Cells} ->
     @+hr2: {Lg.Reg(s2, r) == Some{c} : Maybe<&2, U32>} ->
     Or({U32.is_lt(v, 2) == False{} : Bool}, (&bb:Bool -> Pair({v == Bool.to_u32(bb) : U32}, {t == Pr.T.bool(bb) : Bk.Term}))) -> Q(s2)

def ppb.CL(+dst: Nat, -P: Cr.Cir.State -> Type) -> Type:
  @+s: Cr.Cir.State -> @+v: U32 -> P(s) -> P(Lg.St.set(s, dst, v))

def ppb.set_set(u: Cr.Cir.State, +d: Nat, +w: U32, +v: U32) ->
  {Lg.St.set(Lg.St.set(u, d, w), d, v) == Lg.St.set(u, d, v) : Cr.Cir.State}:
  match u:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      Equal.cong(List<&2, U32>, Cr.Cir.State, z => Cr.Cir.State{z, cells, free, next, first, image, pages, limit, input, out, outn},
        List.set(&2, U32, List.set(&2, U32, regs, d, w), d, v), List.set(&2, U32, regs, d, v), MvC.cl.list_set_set(U32, regs, d, w, v))

# dst = v (a constant) in the state u0, the read so far kept
def ppb.fin(+funcs: List<&2, Cr.Cir.Func>, +u: Cr.Cir.State, +u0: Cr.Cir.State, +r: Nat, +dst: Nat, +c: U32, +t: Bk.Term, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, -P: Cr.Cir.State -> Type, +v: U32,
  +hr0: {Lg.Reg(u0, r) == Some{c} : Maybe<&2, U32>},
  +hne: {Nat.is_eq(dst, r) == False{} : Bool},
  +hlt0: {Nat.is_lt(dst, Lg.St.nregs(u0)) == True{} : Bool},
  +hc0: {Lg.St.cells(u0) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ess: {Lg.St.set(u0, dst, v) == Lg.St.set(u, dst, v) : Cr.Cir.State},
  pk: Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P))),
  hb: ppb.B(t, v)) ->
  Lg.Tot.with(funcs, Mc.M.set(dst, Mc.M.c(v)), u0, b, Q, H):
  (p0, ck) = pk
  (cl, k) = ck
  MvC.cl.tot_set(funcs, dst, Mc.M.c(v), u0, b, Q, H, v, {==}, hlt0,
    k(v, Lg.St.set(u0, dst, v),
      RO.out.tr(Cr.Cir.State, P, Lg.St.set(u, dst, v), Lg.St.set(u0, dst, v),
        Equal.sym(Cr.Cir.State, Lg.St.set(u0, dst, v), Lg.St.set(u, dst, v), ess), cl(u, v, p0)), MvC.cl.reg_set_eq(u0, dst, v, hlt0),
      Equal.trans(Cr.Cir.Cells, Lg.St.cells(Lg.St.set(u0, dst, v)), Lg.St.cells(u0), Lg.St.cells(u), pp.cells_set(u0, dst, v), hc0),
      pp.reg_keep(u0, dst, v, r, c, hlt0, hne, hr0), hb))

# the Lab branch: dst = the name of the label in field 2, then 1, 0 or 2
def ppb.lab_case(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +r: Nat, +dst: Nat, +c: U32, +t: Bk.Term, +gl: Nat, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, -P: Cr.Cir.State -> Type,
  +hr: {Lg.Reg(u, r) == Some{c} : Maybe<&2, U32>},
  +hne: {Nat.is_eq(dst, r) == False{} : Bool},
  +hlt: {Nat.is_lt(dst, Lg.St.nregs(u)) == True{} : Bool},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +q: Bk.Quan, +a1: Bk.Term, +a2: Bk.Term, +f: Nat,
  +et: {t == Bk.Term.Tup{q, a1, a2} : Bk.Term},
  +hq: {RO.out.is_q1(q) == True{} : Bool},
  +hcell: {Lg.St.is_cell(u, c) == True{} : Bool},
  +hoa: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f, Hp.Fd(2n, Lg.St.cells(u), c), a1),
  +hl: {Bool.and(RO.out.is_lab_eq(a2, Pg.Program.name.unit()), RO.out.is_lab(a1)) == True{} : Bool},
  +kt: RO.Out.KLab.ok(Hp.Cx.ks(x), Mc.N.true(), Pg.Program.name.true()),
  +kf: RO.Out.KLab.ok(Hp.Cx.ks(x), Mc.N.false(), Pg.Program.name.false()),
  pk: Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P)))) ->
  Lg.Tot.with(funcs, ppb.s_lab(r, dst), u, b, Q, H):
  +m = Lg.St.cells(u)
  +c2 = Hp.Fd(2n, m, c)
  +hc2 : {Lg.St.is_cell(u, c2) == True{} : Bool} = RO.out.ok_is_cell(x, m, Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f, c2, a1, hoa)
  +htm1 = RO.out.ok_tm(x, m, Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f, c2, a1, hoa)
  +ef2 = MvC.cl.eval_field(2n, Mc.M.g(r), u, c, hr, hcell)
  +w = Hp.Fd(2n, m, c2)
  +ew = MvC.cl.eval_field(2n, Mc.M.f(2n, Mc.M.g(r)), u, c2, ef2, hc2)
  +hl2 = K.bool.and_l(RO.out.is_lab_eq(a2, Pg.Program.name.unit()), RO.out.is_lab(a1), hl)
  +hl1 = K.bool.and_r(RO.out.is_lab_eq(a2, Pg.Program.name.unit()), RO.out.is_lab(a1), hl)
  +ea2 = Ret.rt.tp.is_lab_eq_true(a2, Pg.Program.name.unit(), hl2)
  +hl1t = RO.out.tr(Bool, z => {z == True{} : Bool}, RO.out.is_lab(a1), U32.is_eq(Hp.V.tag(a1), 13),
    Equal.sym(Bool, U32.is_eq(Hp.V.tag(a1), 13), RO.out.is_lab(a1), RO.out.v_tag_is_lab(a1)), hl1)
  Ret.rt.tp.term_lab_elim(a1, hl1t, Lg.Tot.with(funcs, ppb.s_lab(r, dst), u, b, Q, H), +kk => +ea1 =>
    +htm1k = RO.out.tr(Bk.Term, z => {Hp.V.tm(f, x, m, c2, 0n) == Some{z} : Maybe<&2, Bk.Term>}, a1, Bk.Term.Lab{kk}, ea1, htm1)
    +lct = RO.out.lab_cmp(f, x, m, c2, kk, Mc.N.true(), Pg.Program.name.true(), htm1k, kt)
    +lcf = RO.out.lab_cmp(f, x, m, c2, kk, Mc.N.false(), Pg.Program.name.false(), htm1k, kf)
    +u1 = Lg.St.set(u, dst, w)
    +hlt1 = RO.out.tr(Nat, z => {Nat.is_lt(dst, z) == True{} : Bool}, Lg.St.nregs(u), Lg.St.nregs(u1),
      Equal.sym(Nat, Lg.St.nregs(u1), Lg.St.nregs(u), Lg.nregs.set(u, dst, w)), hlt)
    +hr1 = pp.reg_keep(u, dst, w, r, c, hlt, hne, hr)
    +hc1 = pp.cells_set(u, dst, w)
    +ew1 = MvC.cl.reg_set_eq(u, dst, w, hlt)
    -F1 = Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P)))
    MvC.cl.tot_seq_set(funcs, dst, Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(r))), Mc.M.do([ppb.s_if2(dst)]), u, b, Q, H, w, ew, hlt,
      pp.seq_nop(funcs, ppb.s_if2(dst), u1, b, Q, H,
        pp.if_bf(funcs, Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.true())), Mc.M.set(dst, Mc.M.c(1)),
          Mc.M.if(Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.false())), Mc.M.set(dst, Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(2))),
          u1, b, Q, H, U32.is_eq(w, Mc.N.true()),
          MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(dst), Mc.M.c(Mc.N.true()), u1, w, Mc.N.true(), ew1, {==}), F1,
          +hw => pk1 =>
            +hn = Equal.trans(Bool, Sd.Name.is_eq(kk, Pg.Program.name.true()), U32.is_eq(w, Mc.N.true()), True{},
              Equal.sym(Bool, U32.is_eq(w, Mc.N.true()), Sd.Name.is_eq(kk, Pg.Program.name.true()), lct), hw)
            +etb = ppb.bit_eq(t, q, a1, a2, kk, Pg.Program.name.true(), True{}, et, hq, ea1,
              RO.out.name_eq_ok(kk, Pg.Program.name.true(), hn), ea2, {==})
            ppb.fin(funcs, u, u1, r, dst, c, t, b, Q, H, P, 1, hr1, hne, hlt1, hc1, ppb.set_set(u, dst, w, 1), pk1,
              Inr{(True{}, ({==}, etb))}),
          +hw0 => pk1 =>
            pp.if_bf(funcs, Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.false())), Mc.M.set(dst, Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(2)),
              u1, b, Q, H, U32.is_eq(w, Mc.N.false()),
              MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(dst), Mc.M.c(Mc.N.false()), u1, w, Mc.N.false(), ew1, {==}), F1,
              +hw => pk2 =>
                +hn = Equal.trans(Bool, Sd.Name.is_eq(kk, Pg.Program.name.false()), U32.is_eq(w, Mc.N.false()), True{},
                  Equal.sym(Bool, U32.is_eq(w, Mc.N.false()), Sd.Name.is_eq(kk, Pg.Program.name.false()), lcf), hw)
                +etb = ppb.bit_eq(t, q, a1, a2, kk, Pg.Program.name.false(), False{}, et, hq, ea1,
                  RO.out.name_eq_ok(kk, Pg.Program.name.false(), hn), ea2, {==})
                ppb.fin(funcs, u, u1, r, dst, c, t, b, Q, H, P, 0, hr1, hne, hlt1, hc1, ppb.set_set(u, dst, w, 0), pk2,
                  Inr{(False{}, ({==}, etb))}),
              +_ => pk2 =>
                ppb.fin(funcs, u, u1, r, dst, c, t, b, Q, H, P, 2, hr1, hne, hlt1, hc1, ppb.set_set(u, dst, w, 2), pk2, Inl{{==}}), pk1),
          pk))))

# the pair branch, once t is a Q1 Tup
def ppb.pair_tup(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +r: Nat, +dst: Nat, +c: U32, +t: Bk.Term, +gl: Nat, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, -P: Cr.Cir.State -> Type,
  +hr: {Lg.Reg(u, r) == Some{c} : Maybe<&2, U32>},
  +hne: {Nat.is_eq(dst, r) == False{} : Bool},
  +hlt: {Nat.is_lt(dst, Lg.St.nregs(u)) == True{} : Bool},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +q: Bk.Quan, +a1: Bk.Term, +a2: Bk.Term,
  +et: {t == Bk.Term.Tup{q, a1, a2} : Bk.Term},
  +hq: {RO.out.is_q1(q) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(u), c) == 10 : U32},
  +hcell: {Lg.St.is_cell(u, c) == True{} : Bool},
  +hoT: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gl, c, Bk.Term.Tup{q, a1, a2}),
  pk: Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P)))) ->
  Lg.Tot.with(funcs, Mc.M.if(ppb.c_lab(r), ppb.s_lab(r, dst), Mc.M.set(dst, Mc.M.c(2))), u, b, Q, H):
  +m = Lg.St.cells(u)
  +nx = Lg.St.next(u)
  +fi = Lg.St.first(u)
  +im = Lg.St.image(u)
  -G = Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P))) -> Lg.Tot.with(funcs, Mc.M.if(ppb.c_lab(r), ppb.s_lab(r, dst), Mc.M.set(dst, Mc.M.c(2))), u, b, Q, H)
  RO.out.ok_tup_kids(x, m, nx, fi, im, gl, c, q, a1, a2, hoT, etg, G, +f => +eg => +hoa => +hob =>
    +c2 = Hp.Fd(2n, m, c)
    +c3 = Hp.Fd(3n, m, c)
    +hc2 : {Lg.St.is_cell(u, c2) == True{} : Bool} = RO.out.ok_is_cell(x, m, nx, fi, im, f, c2, a1, hoa)
    +htm1 = RO.out.ok_tm(x, m, nx, fi, im, f, c2, a1, hoa)
    +ef2 = MvC.cl.eval_field(2n, Mc.M.g(r), u, c, hr, hcell)
    +ef3 = MvC.cl.eval_field(3n, Mc.M.g(r), u, c, hr, hcell)
    Ret.rt.tp.img_fixed(x, m, hi, G, h307 => h_unit_l => h_con_l => h_wnil_l => h_wcon_l => h_true_l => h_false_l => h_u32_l => h_zero_l => h_succ_l => h_wnil_a => h_zero_a =>
      +gi = U32.to_nat(Hp.Cx.im(x))
      +ku = RO.out.klab_of(gi, x, m, Mc.N.unit(), Pg.Program.name.unit(), h_unit_l)
      +kt = RO.out.klab_of(gi, x, m, Mc.N.true(), Pg.Program.name.true(), h_true_l)
      +kf = RO.out.klab_of(gi, x, m, Mc.N.false(), Pg.Program.name.false(), h_false_l)
      +el = ppb.eval_is_lab(x, u, Mc.M.f(3n, Mc.M.g(r)), f, c3, a2, Mc.N.unit(), Pg.Program.name.unit(), ef3, hob, ku)
      +ef20 = MvC.cl.eval_field(0n, Mc.M.f(2n, Mc.M.g(r)), u, c2, ef2, hc2)
      +etg2 = MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.f(2n, Mc.M.g(r))), Mc.M.c(63), u, Hp.Fd(0n, m, c2), 63, ef20, {==})
      +eq2 = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.f(2n, Mc.M.g(r))), Mc.M.c(Mc.T.lab()), u, Hp.Tg(m, c2), 13, etg2, {==})
      +eq2b = RO.out.tr(Bool, bq => {Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(r))), Mc.M.c(Mc.T.lab())), u) == Some{Bool.to_u32(bq)} : Maybe<&2, U32>},
        U32.is_eq(Hp.Tg(m, c2), 13), RO.out.is_lab(a1), RO.out.lab_test(x, m, f, c2, a1, htm1), eq2)
      +ec = pp.ev_and(Mc.M.last(r), Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(r))), Mc.M.c(Mc.T.lab())), u,
        RO.out.is_lab_eq(a2, Pg.Program.name.unit()), RO.out.is_lab(a1), el, eq2b)
      pk0 =>
      pp.if_bf(funcs, ppb.c_lab(r), ppb.s_lab(r, dst), Mc.M.set(dst, Mc.M.c(2)), u, b, Q, H,
        Bool.and(RO.out.is_lab_eq(a2, Pg.Program.name.unit()), RO.out.is_lab(a1)), ec, Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P))),
        +hl => pk1 => ppb.lab_case(funcs, x, u, r, dst, c, t, gl, b, Q, H, P, hr, hne, hlt, hi, q, a1, a2, f, et, hq, hcell, hoa, hl, kt, kf, pk1),
        +_ => pk1 => ppb.fin(funcs, u, u, r, dst, c, t, b, Q, H, P, 2, hr, hne, hlt, {==}, {==}, pk1, Inl{{==}}), pk0)))(pk)

# the pair branch
def ppb.pair(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +r: Nat, +dst: Nat, +c: U32, +t: Bk.Term, +gl: Nat, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, -P: Cr.Cir.State -> Type,
  +hr: {Lg.Reg(u, r) == Some{c} : Maybe<&2, U32>},
  +hne: {Nat.is_eq(dst, r) == False{} : Bool},
  +hlt: {Nat.is_lt(dst, Lg.St.nregs(u)) == True{} : Bool},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +ho: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gl, c, t),
  pk: Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P)))) ->
  Lg.Tot.with(funcs, ppb.s_pair(r, dst), u, b, Q, H):
  +m = Lg.St.cells(u)
  +nx = Lg.St.next(u)
  +fi = Lg.St.first(u)
  +im = Lg.St.image(u)
  +htm = RO.out.ok_tm(x, m, nx, fi, im, gl, c, t, ho)
  +hcell : {Lg.St.is_cell(u, c) == True{} : Bool} = RO.out.ok_is_cell(x, m, nx, fi, im, gl, c, t, ho)
  +ef0 = MvC.cl.eval_field(0n, Mc.M.g(r), u, c, hr, hcell)
  +eand = MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(255), u, Hp.Fd(0n, m, c), 255, ef0, {==})
  +eeq = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.and(Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(255)), Mc.M.c(U32.or(Mc.T.tup(), 64)), u,
    U32.and(Hp.Fd(0n, m, c), 255), 74, eand, {==})
  +ep = RO.out.tr(Bool, bq => {Cr.Cir.eval(Mc.M.pair(r), u) == Some{Bool.to_u32(bq)} : Maybe<&2, U32>},
    U32.is_eq(U32.and(Hp.Fd(0n, m, c), 255), 74), RO.out.is_tup_cell(m, c), RO.out.pair_eq(Hp.Fd(0n, m, c)), eeq)
  -G = Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P))) -> Lg.Tot.with(funcs, Mc.M.if(ppb.c_lab(r), ppb.s_lab(r, dst), Mc.M.set(dst, Mc.M.c(2))), u, b, Q, H)
  pp.if_bf(funcs, Mc.M.pair(r), Mc.M.if(ppb.c_lab(r), ppb.s_lab(r, dst), Mc.M.set(dst, Mc.M.c(2))), Mc.M.set(dst, Mc.M.c(2)), u, b, Q, H,
    RO.out.is_tup_cell(m, c), ep, Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P))),
    +ht => pk1 => RO.out.pair_true(x, m, gl, c, t, htm, ht, G, +etg => +hq1 =>
      ppb.tup_elim(t, hq1, G, +q => +a1 => +a2 => +et => +hq => pk2 =>
        ppb.pair_tup(funcs, x, u, r, dst, c, t, gl, b, Q, H, P, hr, hne, hlt, hi, q, a1, a2, et, hq, etg, hcell,
          RO.out.tr(Bk.Term, z => RO.Out.OkCell(x, m, nx, fi, im, gl, c, z), t, Bk.Term.Tup{q, a1, a2}, et, ho), pk2)))(pk1),
    +_ => pk1 => ppb.fin(funcs, u, u, r, dst, c, t, b, Q, H, P, 2, hr, hne, hlt, {==}, {==}, pk1, Inl{{==}}), pk)

# LEMMA: M.read_bool(r, dst) on the cell c in r, that reads as t, sets dst to
# v; v < 2 means t is the Bool v. P (any fact kept by a set of dst) is kept.
def ppb.read_bool_tot(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +r: Nat, +dst: Nat, +c: U32, +t: Bk.Term, +gl: Nat, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, -P: Cr.Cir.State -> Type,
  +hr: {Lg.Reg(u, r) == Some{c} : Maybe<&2, U32>},
  +hne: {Nat.is_eq(dst, r) == False{} : Bool},
  +hlt: {Nat.is_lt(dst, Lg.St.nregs(u)) == True{} : Bool},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +ho: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gl, c, t),
  p: P(u),
  cl: @+s: Cr.Cir.State -> @+v: U32 -> P(s) -> P(Lg.St.set(s, dst, v)),
  k: @+v: U32 -> @+s2: Cr.Cir.State -> P(s2) -> @+hv: {Lg.Reg(s2, dst) == Some{v} : Maybe<&2, U32>} ->
     @+hc: {Lg.St.cells(s2) == Lg.St.cells(u) : Cr.Cir.Cells} ->
     @+hr2: {Lg.Reg(s2, r) == Some{c} : Maybe<&2, U32>} ->
     Or({U32.is_lt(v, 2) == False{} : Bool}, (&bb:Bool -> Pair({v == Bool.to_u32(bb) : U32}, {t == Pr.T.bool(bb) : Bk.Term}))) -> Q(s2)) ->
  Lg.Tot.with(funcs, Mc.M.read_bool(r, dst), u, b, Q, H):
  +m = Lg.St.cells(u)
  +htm = RO.out.ok_tm(x, m, Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gl, c, t, ho)
  pp.if_bf(funcs, Mc.M.eq(Mc.M.g(r), Mc.M.c(Mc.I.true())), Mc.M.set(dst, Mc.M.c(1)),
    Mc.M.if(Mc.M.eq(Mc.M.g(r), Mc.M.c(Mc.I.false())), Mc.M.set(dst, Mc.M.c(0)), ppb.s_pair(r, dst)),
    u, b, Q, H, U32.is_eq(c, Mc.I.true()),
    MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(r), Mc.M.c(Mc.I.true()), u, c, Mc.I.true(), hr, {==}), Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P))),
    +h1 => pk1 => ppb.fin(funcs, u, u, r, dst, c, t, b, Q, H, P, 1, hr, hne, hlt, {==}, {==}, pk1,
      Inr{(True{}, ({==}, ppb.img_t(x, m, gl, c, t, True{}, hi, htm, MvC.cl.u32_eq_ok(c, Mc.I.true(), h1))))}),
    +_ => pk1 => pp.if_bf(funcs, Mc.M.eq(Mc.M.g(r), Mc.M.c(Mc.I.false())), Mc.M.set(dst, Mc.M.c(0)), ppb.s_pair(r, dst),
      u, b, Q, H, U32.is_eq(c, Mc.I.false()),
      MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(r), Mc.M.c(Mc.I.false()), u, c, Mc.I.false(), hr, {==}), Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P))),
      +h0 => pk2 => ppb.fin(funcs, u, u, r, dst, c, t, b, Q, H, P, 0, hr, hne, hlt, {==}, {==}, pk2,
        Inr{(False{}, ({==}, ppb.img_t(x, m, gl, c, t, False{}, hi, htm, MvC.cl.u32_eq_ok(c, Mc.I.false(), h0))))}),
      +_ => pk2 => ppb.pair(funcs, x, u, r, dst, c, t, gl, b, Q, H, P, hr, hne, hlt, hi, ho, pk2), pk1),
    (p, (cl, k)))

# Uses of the read: bool_not (C = 11), bool_and and bool_or (C = 35, 36)
# ----------------------------------------------------------------------

def ppb.lt2(bb: Bool) -> {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.lt_u{}, Bool.to_u32(bb), 2)) == False{} : Bool}:
  match bb:
    case True{}:
      {==}
    case False{}:
      {==}

def ppb.pick_not(bb: Bool) -> {Bool.pick(U32, bb, Mc.I.false(), Mc.I.true()) == Bool.pick(U32, Bool.not(bb), Mc.I.true(), Mc.I.false()) : U32}:
  match bb:
    case True{}:
      {==}
    case False{}:
      {==}

# bool_not, after the read into t1: n = the not of y, if y read as a Bool
def ppb.c11_w(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.bool_not(Hp.Cx.ds(x), k),
  +v: U32, +s2: Cr.Cir.State, f2: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(s2),
  +hv: {Lg.Reg(s2, Mc.R.t1()) == Some{v} : Maybe<&2, U32>}, hb: ppb.B(a, v)) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.when(Mc.M.lt(Mc.M.g(Mc.R.t1()), Mc.M.c(2)), pp.p1.bn2())]), s2, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  match hb:
    case Inl{hl}:
      pp.seq_nop(funcs, Mc.M.when(Mc.M.lt(Mc.M.g(Mc.R.t1()), Mc.M.c(2)), pp.p1.bn2()), s2, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No,
        pp.when_no(funcs, Mc.M.lt(Mc.M.g(Mc.R.t1()), Mc.M.c(2)), pp.p1.bn2(), s2, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No, U32.is_lt(v, 2),
          MvC.cl.eval_op(Cr.Cir.Op.lt_u{}, Mc.M.g(Mc.R.t1()), Mc.M.c(2), s2, v, 2, hv, {==}), hl, Inl{f2}))
    case Inr{sb}:
      (+bb, +ev, +ea) = sb
      +hv2 = RO.out.tr(U32, z => {Lg.Reg(s2, Mc.R.t1()) == Some{z} : Maybe<&2, U32>}, v, Bool.to_u32(bb), ev, hv)
      +ep = Mc.M.pick(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))
      +he0 = pp.ev_pick(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()), s2, bb, Mc.I.false(), Mc.I.true(), hv2, {==}, {==})
      +he = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(ep, s2), Some{Bool.pick(U32, bb, Mc.I.false(), Mc.I.true())},
        Some{Bool.pick(U32, Bool.not(bb), Mc.I.true(), Mc.I.false())}, he0,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Bool.pick(U32, bb, Mc.I.false(), Mc.I.true()),
          Bool.pick(U32, Bool.not(bb), Mc.I.true(), Mc.I.false()), ppb.pick_not(bb)))
      pp.seq_nop(funcs, Mc.M.when(Mc.M.lt(Mc.M.g(Mc.R.t1()), Mc.M.c(2)), pp.p1.bn2()), s2, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No,
        MvC.cl.tot_if_t(funcs, Mc.M.lt(Mc.M.g(Mc.R.t1()), Mc.M.c(2)), pp.p1.bn2(), Cr.Cir.Stmt.nop{}, s2, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No,
          Cr.Cir.op.eval(Cr.Cir.Op.lt_u{}, Bool.to_u32(bb), 2),
          MvC.cl.eval_op(Cr.Cir.Op.lt_u{}, Mc.M.g(Mc.R.t1()), Mc.M.c(2), s2, Bool.to_u32(bb), 2, hv2, {==}), ppb.lt2(bb),
          pp.case_bool(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, s2, ep, Bool.not(bb), iv, et, ok, hfs, f2, he,
            pp.st_arg(Hp.Cx.ds(x), q, k, a, Pr.T.bool(bb), Pr.T.bool(Bool.not(bb)), ea, Pr.eval.bool_not(Hp.Cx.ds(x), k, q, bb, hlq, okp)))))

# bool_not: the read of y into t1, then the when
def ppb.c11_bn(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.bool_not(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u)) ->
  Lg.Tot.with(funcs, pp.p1.bn(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  +g : Bk.Term = Bk.Term.Ref{k}
  +bg = Me.Budget(x, st, s0)
  pp.fail_elim(x, st, q, g, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, pp.p1.bn(), u, bg, pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
    +hrw => +ef => +enx => +hstat => +hrx => +hry => +hrq => +hH =>
      +hfix = MvC.cl.h_fix(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH)
      +ho = Ret.rt.tp.out_ok(x, u, Lr, [Hp.Rt{cx, 0n, g}], fs, [], cy, a, Hp.h.rts_swap(x, u, Lr, [], Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}, [], fs, [], hH))
      pp.seq(funcs, Mc.M.read_bool(Mc.R.y(), Mc.R.t1()), Mc.M.do([Mc.M.when(Mc.M.lt(Mc.M.g(Mc.R.t1()), Mc.M.c(2)), pp.p1.bn2())]),
        u, bg, pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No,
        ppb.read_bool_tot(funcs, x, u, Mc.R.y(), Mc.R.t1(), cy, a, U32.to_nat(Lg.St.next(u)), bg,
          s => Lg.Tot.with(funcs, Mc.M.do([Mc.M.when(Mc.M.lt(Mc.M.g(Mc.R.t1()), Mc.M.c(2)), pp.p1.bn2())]), s, bg, pp.FM(x, st, s0, q, g, a, fs, Lr, cx, cy), Lg.No),
          Lg.No, pp.Fail(x, st, q, g, a, fs, Lr, cx, cy),
          hry, {==}, MvC.cl.reg_lt(x, u, Mc.R.t1(), hfix, {==}), MvC.cl.fix_img(x, u, hfix), ho,
          pp.fail_mk(x, st, q, g, a, fs, Lr, cx, cy, u, hrw, ef, enx, hstat, hrx, hry, hrq, hH),
          +s => +v => fs0 => pp.fail_set(x, st, q, g, a, fs, Lr, cx, cy, s, Mc.R.t1(), v, {==}, {==}, {==}, {==}, {==}, {==}, fs0),
          +v => +s2 => f2 => +hv => +_ => +_ => hb =>
            ppb.c11_w(funcs, x, st, s0, q, k, a, fs, Lr, cx, cy, iv, et, ok, hfs, hlq, okp, v, s2, f2, hv, hb))))

def pp.p1c11_r2(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.bool_not(Hp.Cx.ds(x), k), +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{11} : Maybe<&2, U32>}) ->
  Lg.Tot.with(funcs, pp.p1.r2(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  +bg = Me.Budget(x, st, s0)
  pp.yf(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(funcs, pp.p1.r2(), u, bg, pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No),
    +hry => +hcell => +eat => +hin => f1 =>
      +m = Lg.St.cells(u)
      +cw = Bool.and(U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), 8))
      +hew = pp.ev_and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8)), u,
        U32.is_eq(Hp.Tg(m, cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), 8),
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word()), u, Hp.Tg(m, cy), Mc.T.word(),
          pp.ev_tag(Mc.M.g(Mc.R.y()), u, cy, hry, hcell), {==}),
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8), u, Hp.Fd(2n, m, cy), 8,
          MvC.cl.eval_field(2n, Mc.M.g(Mc.R.y()), u, cy, hry, hcell), {==}))
      +he = pp.ev_and(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_to_u32())),
        Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8))), u,
        U32.is_eq(11, Mc.P.byte_to_u32()), cw,
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_to_u32()), u, 11, Mc.P.byte_to_u32(), hrp, {==}), hew)
      MvC.cl.tot_if_f(funcs, Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_to_u32())), Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8)))),
        pp.p1.b(), pp.p1.r3(), u, bg, pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No,
        Bool.to_u32(Bool.and(U32.is_eq(11, Mc.P.byte_to_u32()), cw)), he, {==},
        MvC.cl.tot_if_t(funcs, Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.bool_not())), pp.p1.bn(), Cr.Cir.Stmt.nop{}, u, bg, pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No,
          Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 11, Mc.P.bool_not()),
          MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.bool_not()), u, 11, Mc.P.bool_not(), hrp, {==}), {==},
          ppb.c11_bn(funcs, x, st, s0, q, k, a, fs, Lr, cx, cy, iv, et, ok, hfs, hlq, okp, u, f1))))

def pp.p1c1(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.u32_inc(Hp.Cx.ds(x), k), +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{1} : Maybe<&2, U32>}) ->
  Lg.Tot.with(funcs, pp.p1.big(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  pp.p1_big(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f,
    +htg => f1 => pp.p1_u(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 1, f1, hrp, htg,
      +u2 => +w => f2 => +hrp2 => +hrt => +ea =>
        pp.p1_sw_arm(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, 1, 0n, Mc.M.do([Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.u32()), Mc.M.add(Mc.M.g(Mc.R.t1()), Mc.M.c(1)), Mc.M.c(0)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), hrp2, {==}, {==},
          pp.case_u32(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, Mc.M.add(Mc.M.g(Mc.R.t1()), Mc.M.c(1)), U32.add(w, 1), iv, hlr, et, ok, hfs, f2,
            MvC.cl.ev_op(Cr.Cir.Op.add{}, Mc.M.g(Mc.R.t1()), Mc.M.c(1), x, u2, Lr, [], w, 1, MvC.cl.ev_get(Mc.R.t1(), x, u2, Lr, [], w, {==}, hrt), {==}),
            pp.st_arg(Hp.Cx.ds(x), q, k, a, Pr.T.u32(w), Pr.T.u32(U32.add(w, 1)), ea,
              pp.st_res(Hp.Cx.ds(x), Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(w)}, Pr.T.u32(U32.inc(w)), Pr.T.u32(U32.add(w, 1)),
                Equal.cong(U32, Bk.Term, z => Pr.T.u32(z), U32.inc(w), U32.add(w, 1), Equal.sym(U32, U32.add(w, 1), U32.inc(w), IPr.ip.u32_add1_inc(w))), Pr.eval.u32_inc(Hp.Cx.ds(x), k, q, w, hlq, okp)))))),
    +_ => f1 => pp.p1_r1_fail(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 1, f1, hrp, {==}, {==}, {==}, {==}))

def pp.p1c2(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.u32_shl(Hp.Cx.ds(x), k), +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{2} : Maybe<&2, U32>}) ->
  Lg.Tot.with(funcs, pp.p1.big(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  pp.p1_big(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f,
    +htg => f1 => pp.p1_u(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 2, f1, hrp, htg,
      +u2 => +w => f2 => +hrp2 => +hrt => +ea =>
        pp.p1_sw_arm(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, 2, 1n, Mc.M.do([Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.u32()), Mc.M.shl(Mc.M.g(Mc.R.t1()), Mc.M.c(1)), Mc.M.c(0)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), hrp2, {==}, {==},
          pp.case_u32(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, Mc.M.shl(Mc.M.g(Mc.R.t1()), Mc.M.c(1)), U32.shl(w), iv, hlr, et, ok, hfs, f2,
            MvC.cl.ev_op(Cr.Cir.Op.shl{}, Mc.M.g(Mc.R.t1()), Mc.M.c(1), x, u2, Lr, [], w, 1, MvC.cl.ev_get(Mc.R.t1(), x, u2, Lr, [], w, {==}, hrt), {==}),
            pp.st_arg(Hp.Cx.ds(x), q, k, a, Pr.T.u32(w), Pr.T.u32(U32.shl(w)), ea, Pr.eval.u32_shl(Hp.Cx.ds(x), k, q, w, hlq, okp))))),
    +_ => f1 => pp.p1_r1_fail(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 2, f1, hrp, {==}, {==}, {==}, {==}))

def pp.p1c3(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.u32_shr(Hp.Cx.ds(x), k), +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{3} : Maybe<&2, U32>}) ->
  Lg.Tot.with(funcs, pp.p1.big(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  pp.p1_big(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f,
    +htg => f1 => pp.p1_u(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 3, f1, hrp, htg,
      +u2 => +w => f2 => +hrp2 => +hrt => +ea =>
        pp.p1_sw_arm(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, 3, 2n, Mc.M.do([Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.u32()), Mc.M.shr(Mc.M.g(Mc.R.t1()), Mc.M.c(1)), Mc.M.c(0)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), hrp2, {==}, {==},
          pp.case_u32(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, Mc.M.shr(Mc.M.g(Mc.R.t1()), Mc.M.c(1)), U32.shr(w), iv, hlr, et, ok, hfs, f2,
            MvC.cl.ev_op(Cr.Cir.Op.shr_u{}, Mc.M.g(Mc.R.t1()), Mc.M.c(1), x, u2, Lr, [], w, 1, MvC.cl.ev_get(Mc.R.t1(), x, u2, Lr, [], w, {==}, hrt), {==}),
            pp.st_arg(Hp.Cx.ds(x), q, k, a, Pr.T.u32(w), Pr.T.u32(U32.shr(w)), ea, Pr.eval.u32_shr(Hp.Cx.ds(x), k, q, w, hlq, okp))))),
    +_ => f1 => pp.p1_r1_fail(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 3, f1, hrp, {==}, {==}, {==}, {==}))

def pp.p1c4(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.u32_not(Hp.Cx.ds(x), k), +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{4} : Maybe<&2, U32>}) ->
  Lg.Tot.with(funcs, pp.p1.big(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  pp.p1_big(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f,
    +htg => f1 => pp.p1_u(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 4, f1, hrp, htg,
      +u2 => +w => f2 => +hrp2 => +hrt => +ea =>
        pp.p1_sw_arm(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, 4, 3n, Mc.M.do([Mc.M.make(Mc.R.n(), Mc.M.c(Mc.M.h.u32()), Mc.M.sub(Mc.M.c(4294967295), Mc.M.g(Mc.R.t1())), Mc.M.c(0)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), hrp2, {==}, {==},
          pp.case_u32(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, Mc.M.sub(Mc.M.c(4294967295), Mc.M.g(Mc.R.t1())), U32.sub(4294967295, w), iv, hlr, et, ok, hfs, f2,
            MvC.cl.ev_op(Cr.Cir.Op.sub{}, Mc.M.c(4294967295), Mc.M.g(Mc.R.t1()), x, u2, Lr, [], 4294967295, w, {==}, MvC.cl.ev_get(Mc.R.t1(), x, u2, Lr, [], w, {==}, hrt)),
            pp.st_arg(Hp.Cx.ds(x), q, k, a, Pr.T.u32(w), Pr.T.u32(U32.sub(4294967295, w)), ea,
              pp.st_res(Hp.Cx.ds(x), Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(w)}, Pr.T.u32(U32.not(w)), Pr.T.u32(U32.sub(4294967295, w)),
                Equal.cong(U32, Bk.Term, z => Pr.T.u32(z), U32.not(w), U32.sub(4294967295, w), Equal.sym(U32, U32.sub(4294967295, w), U32.not(w), IPr.ip.u32_not_sub(w))), Pr.eval.u32_not(Hp.Cx.ds(x), k, q, w, hlq, okp)))))),
    +_ => f1 => pp.p1_r1_fail(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 4, f1, hrp, {==}, {==}, {==}, {==}))

def pp.p1c5(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.u32_is_zero(Hp.Cx.ds(x), k), +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{5} : Maybe<&2, U32>}) ->
  Lg.Tot.with(funcs, pp.p1.big(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  pp.p1_big(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f,
    +htg => f1 => pp.p1_u(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 5, f1, hrp, htg,
      +u2 => +w => f2 => +hrp2 => +hrt => +ea =>
        pp.p1_sw_arm(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, 5, 4n, Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), hrp2, {==}, {==},
          pp.case_bool(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), U32.is_zero(w),
            iv, et, ok, hfs, f2,
            pp.ev_pick(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), u2, U32.is_zero(w), Mc.I.true(), Mc.I.false(),
              MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t1()), Mc.M.c(0), u2, w, 0, hrt, {==}), {==}, {==}),
            pp.st_arg(Hp.Cx.ds(x), q, k, a, Pr.T.u32(w), Pr.T.bool(U32.is_zero(w)), ea, Pr.eval.u32_is_zero(Hp.Cx.ds(x), k, q, w, hlq, okp))))),
    +_ => f1 => pp.p1_r1_fail(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 5, f1, hrp, {==}, {==}, {==}, {==}))

def pp.p1c6(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.u32_from_nat(Hp.Cx.ds(x), k), +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{6} : Maybe<&2, U32>}) ->
  Lg.Tot.with(funcs, pp.p1.big(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  pp.p1_big(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f,
    +htg => f1 => pp.p1_u(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 6, f1, hrp, htg,
      +u2 => +w => f2 => +hrp2 => +hrt => +ea =>
        pp.p1_sw_arm(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, 6, 5n, Mc.M.nop(), hrp2, {==}, {==}, pp.nop_fm(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, f2))),
    +_ => f1 => pp.p1_r1(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 6, f1, hrp,
      +htn => f3 => pp.p1c6_n(funcs, x, st, s0, q, k, a, fs, Lr, cx, cy, iv, hlr, et, ok, hfs, hlq, okp, u, f3, hrp, htn),
      +_ => f3 => pp.p1_r2_fail(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 6, f3, hrp, {==}, {==})))

def pp.p1c7(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.u32_to_nat(Hp.Cx.ds(x), k), +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{7} : Maybe<&2, U32>}) ->
  Lg.Tot.with(funcs, pp.p1.big(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  pp.p1_big(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f,
    +htg => f1 => pp.p1_u(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 7, f1, hrp, htg,
      +u2 => +w => f2 => +hrp2 => +hrt => +ea =>
        pp.p1_sw_arm(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, 7, 6n, Mc.M.do([pp.natz(Mc.R.t1()), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), hrp2, {==}, {==},
          pp.case_natz(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, Mc.R.t1(), w, iv, hlr, f2, hrt,
            pp.hm_nat(x, s0, q, Bk.Term.Ref{k}, a, fs, U32.to_nat(w), et, ok, hfs,
              pp.st_arg(Hp.Cx.ds(x), q, k, a, Pr.T.u32(w), Pr.T.nat(U32.to_nat(w)), ea, Pr.eval.u32_to_nat(Hp.Cx.ds(x), k, q, w, hlq, okp)))))),
    +_ => f1 => pp.p1_r1_fail(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 7, f1, hrp, {==}, {==}, {==}, {==}))

def pp.p1c8(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.byte_from_u32(Hp.Cx.ds(x), k), +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{8} : Maybe<&2, U32>}) ->
  Lg.Tot.with(funcs, pp.p1.big(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  pp.p1_big(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f,
    +htg => f1 => pp.p1_u(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 8, f1, hrp, htg,
      +u2 => +w => f2 => +hrp2 => +hrt => +ea =>
        pp.p1_sw_arm(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, 8, 7n, Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.and(Mc.M.g(Mc.R.t1()), Mc.M.c(255)))), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), hrp2, {==}, {==}, pp.p1c8_arm(funcs, x, st, s0, q, k, a, fs, Lr, cx, cy, iv, hlr, et, ok, hfs, hlq, okp, u2, w, f2, hrt, ea))),
    +_ => f1 => pp.p1_r1_fail(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 8, f1, hrp, {==}, {==}, {==}, {==}))

def pp.p1c9(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.byte_to_u32(Hp.Cx.ds(x), k), +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{9} : Maybe<&2, U32>}) ->
  Lg.Tot.with(funcs, pp.p1.big(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  pp.p1_big(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f,
    +htg => f1 => pp.p1_u(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 9, f1, hrp, htg,
      +u2 => +w => f2 => +hrp2 => +hrt => +ea =>
        pp.p1_sw_def(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, 9, f2, hrp2, {==})),
    +_ => f1 => pp.p1_r1(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 9, f1, hrp,
      +_ => f3 => pp.p1_n_fail(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 9, f3, hrp, {==}, {==}),
      +htn => f3 => pp.p1c9_r2(funcs, x, st, s0, q, k, a, fs, Lr, cx, cy, iv, hlr, et, ok, hfs, hlq, okp, u, f3, hrp)))

def pp.p1c10(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.nat_double(Hp.Cx.ds(x), k), +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{10} : Maybe<&2, U32>}) ->
  Lg.Tot.with(funcs, pp.p1.big(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  pp.p1_big(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f,
    +htg => f1 => pp.p1_u(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 10, f1, hrp, htg,
      +u2 => +w => f2 => +hrp2 => +hrt => +ea =>
        pp.p1_sw_def(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, 10, f2, hrp2, {==})),
    +_ => f1 => pp.p1_r1(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 10, f1, hrp,
      +htn => f3 => pp.p1c10_n(funcs, x, st, s0, q, k, a, fs, Lr, cx, cy, iv, hlr, et, ok, hfs, hlq, okp, u, f3, hrp, htn),
      +_ => f3 => pp.p1_r2_fail(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 10, f3, hrp, {==}, {==})))

def pp.p1c11(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.bool_not(Hp.Cx.ds(x), k), +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{11} : Maybe<&2, U32>}) ->
  Lg.Tot.with(funcs, pp.p1.big(), u, Me.Budget(x, st, s0), pp.FM(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), Lg.No):
  pp.p1_big(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f,
    +htg => f1 => pp.p1_u(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 11, f1, hrp, htg,
      +u2 => +w => f2 => +hrp2 => +hrt => +ea =>
        pp.p1_sw_def(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u2, 11, f2, hrp2, {==})),
    +_ => f1 => pp.p1_r1(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 11, f1, hrp,
      +_ => f3 => pp.p1_n_fail(funcs, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, 11, f3, hrp, {==}, {==}),
      +_ => f3 => pp.p1c11_r2(funcs, x, st, s0, q, k, a, fs, Lr, cx, cy, iv, hlr, et, ok, hfs, hlq, okp, u, f3, hrp)))

def pp.app_after_k(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +s4: Cr.Cir.State, +s5: Cr.Cir.State, +L4: List<&2, U32>,
  +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +cx: U32, +cy: U32, +hdr: U32, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hsz_le: N.Le(Pg.Term.size(Bk.Term.App{q, g, a}), Nat.mul(2n, Pg.Term.size(A.AS.term(s0)))),
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef4: {Lg.St.first(s4) == Lg.St.first(st) : U32},
  +hL4_Kpk: N.Le(1n+List.length(&2, U32, L4), Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(1n, Nat.add(Pg.Term.size(Bk.Term.App{q, g, a}), Nat.mul(3n, Me.Defs.big(Hp.Cx.ds(x))))))),
  +hhw4: {R.Hw(st, s4, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(1n, Nat.add(Pg.Term.size(Bk.Term.App{q, g, a}), Nat.mul(3n, Me.Defs.big(Hp.Cx.ds(x))))))) == True{} : Bool},
  +hH4: {Hp.H(x, s4, L4, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hstat4: {Nat.is_le(Me.Stat(s4), Me.Stat(st)) == True{} : Bool},
  +es5: {s5 == R.Make.st(s4, Mc.R.n(), Cr.Cir.Cell{hdr, 1, cx, cy}) : Cr.Cir.State},
  +hnx_m: {U32.is_le(Lg.St.next(R.Make.st(s4, Mc.R.n(), Cr.Cir.Cell{hdr, 1, cx, cy})), 268435456) == True{} : Bool},
  +hroom4: {Hp.Room(x, s4, L4) == True{} : Bool},
  +hfix4: {Hp.Fix(x, s4) == True{} : Bool},
  +hrn5m: {Lg.Reg(R.Make.st(s4, Mc.R.n(), Cr.Cir.Cell{hdr, 1, cx, cy}), Mc.R.n()) == Some{R.Alloc.cell(s4)} : Maybe<&2, U32>},
  hm: A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, Bk.Term.App{q, g, a}, fs}}),
  pnode: {U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{hdr, 1, cx, cy}), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s4), R.Alloc.cell(s4), Cr.Cir.Cell{hdr, 1, cx, cy}), R.Alloc.cell(s4)) &&
    R.Node.ok(x, R.Make.st(s4, Mc.R.n(), Cr.Cir.Cell{hdr, 1, cx, cy}), R.Alloc.cell(s4), [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], Bk.Term.App{q, g, a}) == True{} : Bool} &
    {U32.is_ne(U32.and(hdr, Mc.F.static()), 0) == False{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), s5,
    Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, L4, cx, cy), H):
  match pnode:
    case Tuple{+hc_node, hns}:
      +bud = Me.Budget(x, st, s0)
      +vcell = {Cr.Cir.Cell{hdr, 1, cx, cy} : Cr.Cir.Cell}
      +s5m = R.Make.st(s4, Mc.R.n(), vcell)
      +n = R.Alloc.cell(s4)
      +sz_app = Pg.Term.size(Bk.Term.App{q, g, a})
      +bg = Me.Defs.big(Hp.Cx.ds(x))
      +Kpk = Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(1n, Nat.add(sz_app, Nat.mul(3n, bg))))
      +hH5m = R.h.node(x, s4, L4, [], fs, [], Mc.R.n(), vcell, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], Bk.Term.App{q, g, a}, hH4, {==}, hnx_m, hc_node)
      +hfix5m = MvC.cl.h_fix(x, s5m, Con{n, L4}, [Hp.Rt{n, 0n, Bk.Term.App{q, g, a}}], fs, [], hH5m)
      +lt_foc5m = MvC.cl.reg_lt(x, s5m, Mc.R.focus(), hfix5m, {==})
      +s6 = Lg.St.set(s5m, Mc.R.focus(), n)
      +hH6 = Hp.h.set(x, s5m, Con{n, L4}, [Hp.Rt{n, 0n, Bk.Term.App{q, g, a}}], fs, [], Mc.R.focus(), n, hH5m, {==})
      +hfix6 = MvC.cl.h_fix(x, s6, Con{n, L4}, [Hp.Rt{n, 0n, Bk.Term.App{q, g, a}}], fs, [], hH6)
      +lt_mod6 = MvC.cl.reg_lt(x, s6, Mc.R.mode(), hfix6, {==})
      +hrfoc6 = MvC.cl.reg_set_eq(s5m, Mc.R.focus(), n, lt_foc5m)
      +s7 = Lg.St.set(s6, Mc.R.mode(), 1)
      +hH7 = Hp.h.set(x, s6, Con{n, L4}, [Hp.Rt{n, 0n, Bk.Term.App{q, g, a}}], fs, [], Mc.R.mode(), 1, hH6, {==})
      +hrfoc7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.focus()), Lg.Reg(s6, Mc.R.focus()), Some{n},
        MvC.cl.reg_set_ne(s6, Mc.R.mode(), 1, Mc.R.focus(), lt_mod6, {==}), hrfoc6)
      +hrmod7 = MvC.cl.reg_set_eq(s6, Mc.R.mode(), 1, lt_mod6)
      +ef7 = Equal.trans(U32, Lg.St.first(s7), Lg.St.first(s6), Lg.St.first(st),
        MvC.cl.st_first_set(s6, Mc.R.mode(), 1),
        Equal.trans(U32, Lg.St.first(s6), Lg.St.first(s5m), Lg.St.first(st),
          MvC.cl.st_first_set(s5m, Mc.R.focus(), n),
          Equal.trans(U32, Lg.St.first(s5m), Lg.St.first(s4), Lg.St.first(st), MvC.cl.make_st_first(s4, Mc.R.n(), vcell), ef4)))
      +hstat7 = Equal.trans(Bool, Nat.is_le(Me.Stat(s7), Me.Stat(st)), Nat.is_le(Me.Stat(s5m), Me.Stat(st)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, Me.Stat(st)), Me.Stat(s7), Me.Stat(s5m),
          Equal.trans(Nat, Me.Stat(s7), Me.Stat(s6), Me.Stat(s5m), MvC.cl.st_stat_set(s6, Mc.R.mode(), 1), MvC.cl.st_stat_set(s5m, Mc.R.focus(), n))),
        MvC.cl.le_trans(Me.Stat(s5m), Me.Stat(s4), Me.Stat(st), MvC.cl.make_st_stat_le(x, s4, Mc.R.n(), vcell, hfix4, hns), hstat4))
      +hhw5m_4 = MvC.cl.make_st_hw(x, s4, L4, Mc.R.n(), vcell, hroom4)
      +hhw5m = MvC.cl.hw_trans(st, s4, s5m, Hp.Cx.fi(x), Kpk, 1n+List.length(&2, U32, L4), Kpk, hhw4, hhw5m_4,
        MvC.cl.le_refl(Kpk), MvC.cl.fromT(Nat.is_le(1n+List.length(&2, U32, L4), Kpk), hL4_Kpk))
      +enx7 = Equal.trans(U32, Lg.St.next(s7), Lg.St.next(s6), Lg.St.next(s5m), Lg.next.set(s6, Mc.R.mode(), 1), Lg.next.set(s5m, Mc.R.focus(), n))
      +hhw7 = {(%Equal.sym(U32, Lg.St.next(s7), Lg.St.next(s5m), enx7) :
        {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Kpk))) == True{} : Bool}; hhw5m) :
        {R.Hw(st, s7, Hp.Cx.fi(x), Kpk) == True{} : Bool}}
      +hfix7 = MvC.cl.h_fix(x, s7, Con{n, L4}, [Hp.Rt{n, 0n, Bk.Term.App{q, g, a}}], fs, [], hH7)
      +lt_wok7 = MvC.cl.reg_lt(x, s7, Mc.R.wok(), hfix7, {==})
      +s8 = Lg.St.set(s7, Mc.R.wok(), 1)
      +hH8 = Hp.h.set(x, s7, Con{n, L4}, [Hp.Rt{n, 0n, Bk.Term.App{q, g, a}}], fs, [], Mc.R.wok(), 1, hH7, {==})
      +hrfoc8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.focus()), Lg.Reg(s7, Mc.R.focus()), Some{n},
        MvC.cl.reg_set_ne(s7, Mc.R.wok(), 1, Mc.R.focus(), lt_wok7, {==}), hrfoc7)
      +hrmod8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.mode()), Lg.Reg(s7, Mc.R.mode()), Some{1},
        MvC.cl.reg_set_ne(s7, Mc.R.wok(), 1, Mc.R.mode(), lt_wok7, {==}), hrmod7)
      +hrw8 = MvC.cl.reg_set_eq(s7, Mc.R.wok(), 1, lt_wok7)
      +ef8 = Equal.trans(U32, Lg.St.first(s8), Lg.St.first(s7), Lg.St.first(st), MvC.cl.st_first_set(s7, Mc.R.wok(), 1), ef7)
      +hstat8 = pp.stat_set(st, s7, Mc.R.wok(), 1, hstat7)
      +hhw8 = pp.hw_set(st, s7, Mc.R.wok(), 1, Hp.Cx.fi(x), Kpk, hhw7)
      +hKpk_need = MvC.cl.live_plus_need(x, st, s0, 1n, sz_app, Nat.mul(3n, bg), iv, N.toLe(1n, 16n, {==}), hsz_le, N.le_add_l(bg, Nat.mul(3n, bg)))
      hnext = MvC.cl.finish_next(x, st, s0, s8, Con{n, L4}, True{}, Bk.Term.App{q, g, a}, fs, n, Kpk, ef1, ef8, hhw8, hKpk_need, hstat8, hrmod8, hrfoc8, hH8)
      %Equal.sym(Cr.Cir.State, s5, s5m, es5) :
        Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), _, bud, pp.Post(x, st, s0, q, g, a, fs, L4, cx, cy), H)
      MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.focus(), Mc.M.g(Mc.R.n()), Mc.M.do([Mc.M.set(Mc.R.mode(), Mc.M.c(1)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]),
        s5m, bud, pp.Post(x, st, s0, q, g, a, fs, L4, cx, cy), H, n, hrn5m, lt_foc5m,
        MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.mode(), Mc.M.c(1), Mc.M.do([Mc.M.set(Mc.R.wok(), Mc.M.c(1))]),
          s6, bud, pp.Post(x, st, s0, q, g, a, fs, L4, cx, cy), H, 1, {==}, lt_mod6,
          MvC.cl.tot_set1(R.Funcs(extra), Mc.R.wok(), Mc.M.c(1), s7, bud, pp.Post(x, st, s0, q, g, a, fs, L4, cx, cy), H, 1, {==}, lt_wok7,
            Inr{(1, (hrw8, ({==}, (A.AS{True{}, Bk.Term.App{q, g, a}, fs}, (hm, hnext)))))})))

def pp.app_after(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +s4: Cr.Cir.State, +s5: Cr.Cir.State, +L4: List<&2, U32>,
  +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +cx: U32, +cy: U32, +hdr: U32, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hvals: {El.Eval.vals(Hp.Cx.ds(x), Bk.Term.App{q, g, a}, False{}) == True{} : Bool},
  +hsz_le: N.Le(Pg.Term.size(Bk.Term.App{q, g, a}), Nat.mul(2n, Pg.Term.size(A.AS.term(s0)))),
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef4: {Lg.St.first(s4) == Lg.St.first(st) : U32},
  +hL4_Kpk: N.Le(1n+List.length(&2, U32, L4), Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(1n, Nat.add(Pg.Term.size(Bk.Term.App{q, g, a}), Nat.mul(3n, Me.Defs.big(Hp.Cx.ds(x))))))),
  +hhw4: {R.Hw(st, s4, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(1n, Nat.add(Pg.Term.size(Bk.Term.App{q, g, a}), Nat.mul(3n, Me.Defs.big(Hp.Cx.ds(x))))))) == True{} : Bool},
  +hH4: {Hp.H(x, s4, L4, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hstat4: {Nat.is_le(Me.Stat(s4), Me.Stat(st)) == True{} : Bool},
  +ehdr: {hdr == Mc.Img.header(8, Mc.Img.quan(q), 256, U32.max(Hp.Fv(Lg.St.cells(s4), cx), Hp.Fv(Lg.St.cells(s4), cy))) : U32},
  +es5: {s5 == R.Make.st(s4, Mc.R.n(), Cr.Cir.Cell{hdr, 1, cx, cy}) : Cr.Cir.State},
  +hnx5_max: {U32.is_le(Lg.St.next(s5), 268435456) == True{} : Bool},
  hm: A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, Bk.Term.App{q, g, a}, fs}})) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), s5,
    Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, L4, cx, cy), H):
  +vcell = {Cr.Cir.Cell{hdr, 1, cx, cy} : Cr.Cir.Cell}
  +s5m = R.Make.st(s4, Mc.R.n(), vcell)
  +hnx_m = {(%es5 : {U32.is_le(Lg.St.next(_), 268435456) == True{} : Bool}; hnx5_max) : {U32.is_le(Lg.St.next(s5m), 268435456) == True{} : Bool}}
  +hroom4 = MvC.cl.h_room(x, s4, L4, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH4)
  +hfix4 = K.bool.and_r(Hp.Part(x, s4, L4), Hp.Fix(x, s4), hroom4)
  +hr_mk = MvC.cl.reg_lt(x, s4, Mc.R.n(), hfix4, {==})
  +hrn5m = R.make.regs(s4, Mc.R.n(), vcell, Mc.R.n(), hr_mk)
  pp.app_after_k(extra, x, st, s0, s4, s5, L4, q, g, a, fs, cx, cy, hdr, H, iv, hsz_le, ef1, ef4, hL4_Kpk, hhw4, hH4, hstat4, es5, hnx_m, hroom4, hfix4, hrn5m, hm,
    MvC.cl.app_node_ok(x, s4, L4, q, g, a, fs, cx, cy, hdr, hH4, hvals, ehdr))

def pp.app_ok(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +s4: Cr.Cir.State, +L4: List<&2, U32>,
  +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hvals: {El.Eval.vals(Hp.Cx.ds(x), Bk.Term.App{q, g, a}, False{}) == True{} : Bool},
  +hsz_le: N.Le(Pg.Term.size(Bk.Term.App{q, g, a}), Nat.mul(2n, Pg.Term.size(A.AS.term(s0)))),
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef4: {Lg.St.first(s4) == Lg.St.first(st) : U32},
  +hl4: N.Le(List.length(&2, U32, L4), Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(Pg.Term.size(Bk.Term.App{q, g, a}), Nat.mul(2n, Me.Defs.big(Hp.Cx.ds(x)))))),
  +hhw4: {R.Hw(st, s4, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(1n, Nat.add(Pg.Term.size(Bk.Term.App{q, g, a}), Nat.mul(3n, Me.Defs.big(Hp.Cx.ds(x))))))) == True{} : Bool},
  +hstat4: {Nat.is_le(Me.Stat(s4), Me.Stat(st)) == True{} : Bool},
  +hrx4: {Lg.Reg(s4, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry4: {Lg.Reg(s4, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq4: {Lg.Reg(s4, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hH4: {Hp.H(x, s4, L4, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  hm: A.AO.ok_multi(Hp.Cx.ds(x), s0, A.AO.next{A.AS{True{}, Bk.Term.App{q, g, a}, fs}})) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([
      Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.header(Mc.T.app(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())),
        Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y())),
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())),
      Mc.M.set(Mc.R.mode(), Mc.M.c(1)),
      Mc.M.set(Mc.R.wok(), Mc.M.c(1))]),
    s4, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, L4, cx, cy), H):
  +bud = Me.Budget(x, st, s0)
  +out = {A.AO.next{A.AS{True{}, Bk.Term.App{q, g, a}, fs}} : A.AO}
  +qv = Mc.Img.quan(q)
  +m4 = Lg.St.cells(s4)
  +hx = Hp.Fd(0n, m4, cx)
  +hy = Hp.Fd(0n, m4, cy)
  +hroom4 = MvC.cl.h_room(x, s4, L4, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH4)
  +hH4s = Hp.h.rts_swap(x, s4, L4, [], Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}, [], fs, [], hH4)
  MvC.cl.rt_head_elim(x, s4, L4, cx, 0n, g, [Hp.Rt{cy, 0n, a}], fs, [], hH4,
    Lg.Tot.with(R.Funcs(extra), Mc.M.do([
      Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.header(Mc.T.app(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())),
        Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y())),
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())),
      Mc.M.set(Mc.R.mode(), Mc.M.c(1)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), s4, bud, pp.Post(x, st, s0, q, g, a, fs, L4, cx, cy), H),
    +_ => +etx => +_ => +hain_x =>
      MvC.cl.rt_head_elim(x, s4, L4, cy, 0n, a, [Hp.Rt{cx, 0n, g}], fs, [], hH4s,
        Lg.Tot.with(R.Funcs(extra), Mc.M.do([
          Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.header(Mc.T.app(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())),
            Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y())),
          Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())),
          Mc.M.set(Mc.R.mode(), Mc.M.c(1)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]), s4, bud, pp.Post(x, st, s0, q, g, a, fs, L4, cx, cy), H),
        +_ => +ety => +_ => +hain_y =>
          +hcx_in = MvC.cl.v_all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(s4)), m4, cx), x, s4, L4, cx, hain_x, MvC.cl.v_cells_head_mem(U32.to_nat(Lg.St.next(s4)), x, m4, cx, 0n, g, etx))
          +hcy_in = MvC.cl.v_all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(s4)), m4, cy), x, s4, L4, cy, hain_y, MvC.cl.v_cells_head_mem(U32.to_nat(Lg.St.next(s4)), x, m4, cy, 0n, a, ety))
          +ws = {[] : List<&2, Nat>}
          +ev_f0x = {(
            %Equal.sym(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.x()), Some{cx}, hrx4) : {R.Ev.field(0n, _, x, s4, L4) == Some{hx} : Maybe<&2, U32>}
            %Equal.sym(Bool, Hp.V.in(x, s4, L4, cx), True{}, hcx_in) : {Bool.pick(Maybe<&2, U32>, _, Some{hx}, None{}) == Some{hx} : Maybe<&2, U32>}
            {==}) : {R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.x())), x, s4, L4, ws) == Some{hx} : Maybe<&2, U32>}}
          +ev_f0y = {(
            %Equal.sym(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.y()), Some{cy}, hry4) : {R.Ev.field(0n, _, x, s4, L4) == Some{hy} : Maybe<&2, U32>}
            %Equal.sym(Bool, Hp.V.in(x, s4, L4, cy), True{}, hcy_in) : {Bool.pick(Maybe<&2, U32>, _, Some{hy}, None{}) == Some{hy} : Maybe<&2, U32>}
            {==}) : {R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.y())), x, s4, L4, ws) == Some{hy} : Maybe<&2, U32>}}
          +fvx = U32.shrn(hx, 13n)
          +fvy = U32.shrn(hy, 13n)
          +fvm_raw = U32.or(U32.and(fvx, U32.sub(0, Bool.to_u32(U32.is_gt(fvx, fvy)))), U32.and(fvy, U32.sub(Bool.to_u32(U32.is_gt(fvx, fvy)), 1)))
          +hdr = U32.or(U32.or(U32.or(8, U32.shln(qv, 6n)), 256), U32.shln(fvm_raw, 13n))
          +ehdr = Equal.cong(U32, U32, z => Mc.Img.header(8, qv, 256, z), fvm_raw, U32.max(fvx, fvy), MvC.cl.mk_pick_max(fvx, fvy))
          +h_expr = {Mc.M.or(Mc.M.header(Mc.T.app(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())),
            Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), Mc.M.c(13))) : Cr.Cir.Expr}
          +he_h = {(
            %Equal.sym(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.q()), Some{qv}, hrq4) :
              {Cr.Cir.eval.op(Cr.Cir.Op.or{},
                Cr.Cir.eval.op(Cr.Cir.Op.or{}, Cr.Cir.eval.op(Cr.Cir.Op.or{}, Some{8}, Cr.Cir.eval.op(Cr.Cir.Op.shl{}, _, Some{6})), Some{256}),
                Cr.Cir.eval.op(Cr.Cir.Op.shl{}, R.Ev(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), x, s4, L4, ws), Some{13})) == Some{hdr} : Maybe<&2, U32>}
            %Equal.sym(Maybe<&2, U32>, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.x())), x, s4, L4, ws), Some{hx}, ev_f0x) :
              {Cr.Cir.eval.op(Cr.Cir.Op.or{}, Some{U32.or(U32.or(8, U32.shln(qv, 6n)), 256)},
                Cr.Cir.eval.op(Cr.Cir.Op.shl{}, Cr.Cir.eval.op(Cr.Cir.Op.or{},
                  Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, _, Some{13}),
                    Cr.Cir.eval.op(Cr.Cir.Op.sub{}, Some{0}, Cr.Cir.eval.op(Cr.Cir.Op.gt_u{}, Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, _, Some{13}), Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.y())), x, s4, L4, ws), Some{13})))),
                  Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.y())), x, s4, L4, ws), Some{13}),
                    Cr.Cir.eval.op(Cr.Cir.Op.sub{}, Cr.Cir.eval.op(Cr.Cir.Op.gt_u{}, Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, _, Some{13}), Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.y())), x, s4, L4, ws), Some{13})), Some{1}))), Some{13})) == Some{hdr} : Maybe<&2, U32>}
            %Equal.sym(Maybe<&2, U32>, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.y())), x, s4, L4, ws), Some{hy}, ev_f0y) :
              {Cr.Cir.eval.op(Cr.Cir.Op.or{}, Some{U32.or(U32.or(8, U32.shln(qv, 6n)), 256)},
                Cr.Cir.eval.op(Cr.Cir.Op.shl{}, Cr.Cir.eval.op(Cr.Cir.Op.or{},
                  Cr.Cir.eval.op(Cr.Cir.Op.and{}, Some{fvx}, Cr.Cir.eval.op(Cr.Cir.Op.sub{}, Some{0}, Cr.Cir.eval.op(Cr.Cir.Op.gt_u{}, Some{fvx}, Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, _, Some{13})))),
                  Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, _, Some{13}), Cr.Cir.eval.op(Cr.Cir.Op.sub{}, Cr.Cir.eval.op(Cr.Cir.Op.gt_u{}, Some{fvx}, Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, _, Some{13})), Some{1}))), Some{13})) == Some{hdr} : Maybe<&2, U32>}
            {==}) : {R.Ev(h_expr, x, s4, L4, ws) == Some{hdr} : Maybe<&2, U32>}}
          +hevs = {(
            %Equal.sym(Maybe<&2, U32>, R.Ev(h_expr, x, s4, L4, ws), Some{hdr}, he_h) :
              {R.Evs.con(_, R.Evs.con(Lg.Reg(s4, Mc.R.x()), R.Evs.con(Lg.Reg(s4, Mc.R.y()), Some{[]}))) == Some{[hdr, cx, cy]} : Maybe<&2, List<&2, U32>>}
            %Equal.sym(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.x()), Some{cx}, hrx4) :
              {R.Evs.con(Some{hdr}, R.Evs.con(_, R.Evs.con(Lg.Reg(s4, Mc.R.y()), Some{[]}))) == Some{[hdr, cx, cy]} : Maybe<&2, List<&2, U32>>}
            %Equal.sym(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.y()), Some{cy}, hry4) :
              {R.Evs.con(Some{hdr}, R.Evs.con(Some{cx}, R.Evs.con(_, Some{[]}))) == Some{[hdr, cx, cy]} : Maybe<&2, List<&2, U32>>}
            {==}) : {R.Evs([h_expr, Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y())], x, s4, L4, ws) == Some{[hdr, cx, cy]} : Maybe<&2, List<&2, U32>>}}
          +sz_app = Pg.Term.size(Bk.Term.App{q, g, a})
          +bg = Me.Defs.big(Hp.Cx.ds(x))
          +lv = List.length(&2, U32, Hp.V.Live(st))
          +Kpk = Nat.add(lv, Nat.add(1n, Nat.add(sz_app, Nat.mul(3n, bg))))
          +h23bg = N.add_mono(bg, bg, Nat.add(bg, 0n), Nat.add(bg, Nat.add(bg, 0n)), N.le_refl(bg),
            N.add_mono(bg, bg, 0n, Nat.add(bg, 0n), N.le_refl(bg), N.le_zero(Nat.add(bg, 0n))))
          +hL4_Kpk = N.le_trans(1n+List.length(&2, U32, L4), Nat.add(lv, 1n+Nat.add(sz_app, Nat.mul(2n, bg))), Kpk,
            N.le_rw_r(1n+List.length(&2, U32, L4), 1n+Nat.add(lv, Nat.add(sz_app, Nat.mul(2n, bg))), Nat.add(lv, 1n+Nat.add(sz_app, Nat.mul(2n, bg))),
              Equal.sym(Nat, Nat.add(lv, 1n+Nat.add(sz_app, Nat.mul(2n, bg))), 1n+Nat.add(lv, Nat.add(sz_app, Nat.mul(2n, bg))), MvC.cl.add_succ_r(lv, Nat.add(sz_app, Nat.mul(2n, bg)))),
              hl4),
            MvC.cl.le_add_r(lv, 1n+Nat.add(sz_app, Nat.mul(2n, bg)), 1n+Nat.add(sz_app, Nat.mul(3n, bg)),
              MvC.cl.le_add_r(sz_app, Nat.mul(2n, bg), Nat.mul(3n, bg), h23bg)))
          +hKpk_need = MvC.cl.live_plus_need(x, st, s0, 1n, sz_app, Nat.mul(3n, bg), iv, N.toLe(1n, 16n, {==}), hsz_le, N.le_add_l(bg, Nat.mul(3n, bg)))
          +hbud_mk = MvC.cl.bytes_le_budget(x, st, s0, 1n+List.length(&2, U32, L4), N.le_trans(1n+List.length(&2, U32, L4), Kpk, Me.Need(Hp.Cx.ds(x), st, s0), hL4_Kpk, hKpk_need))
          tmk = R.make.spec(R.Funcs(extra), x, s4, L4, Mc.R.n(), h_expr, Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y()), hdr, cx, cy, hroom4, {==}, hevs)
          MvC.cl.tot_bind_pr(R.Funcs(extra), Mc.M.make(Mc.R.n(), h_expr, Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y())),
            Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1)), Mc.M.set(Mc.R.wok(), Mc.M.c(1))]),
            s4, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L4)), bud,
            s5 => {s5 == R.Make.st(s4, Mc.R.n(), Cr.Cir.Cell{hdr, 1, cx, cy}) : Cr.Cir.State},
            s5 => {U32.is_le(Lg.St.next(s5), 268435456) == True{} : Bool},
            pp.Post(x, st, s0, q, g, a, fs, L4, cx, cy), H, hbud_mk, tmk,
            +s5 => +es5 => +hnx5_max =>
              pp.app_after(extra, x, st, s0, s4, s5, L4, q, g, a, fs, cx, cy, hdr, H, iv, hvals, hsz_le, ef1, ef4, hL4_Kpk, hhw4, hH4, hstat4, ehdr, es5, hnx5_max, hm))))

# M.prim1: the partial path
# -------------------------

def pp.aw_waits(w: A.AW, +p: A.AS, +fs: List<&2, A.AF>,
  +h: {A.AW.eval(w) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) -> {A.AM.call(w, p, fs) == A.AO.next{p} : A.AO}:
  match w:
    case A.AW.leaf{+u, +e, +xs}:
      K.bool.ff({A.AM.call(A.AW.leaf{u, e, xs}, p, fs) == A.AO.next{p} : A.AO},
        Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => El.Eval.waits(z), A.AW.eval(A.AW.leaf{u, e, xs}), Some{None{}}, h))
    case A.AW.waits{}:
      {==}
    case A.AW.none{}:
      K.bool.ff({A.AM.call(A.AW.none{}, p, fs) == A.AO.next{p} : A.AO},
        Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => El.Eval.waits(z), None{}, Some{None{}}, h))

def pp.body_waits(+ds: List<&2, Bk.Def>, m: Maybe<Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +p: A.AS, +fs: List<&2, A.AF>,
  +hw: {El.Eval.callWalk.def(m, [El.Arg{q, a}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
  {A.AM.body(ds, m, [A.Ag{q, El.Quan.live(q), a}], p, fs) == A.AO.next{p} : A.AO}:
  match m:
    case None{}:
      K.bool.ff({A.AM.body(ds, None{}, [A.Ag{q, El.Quan.live(q), a}], p, fs) == A.AO.next{p} : A.AO},
        Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, z => El.Eval.waits(z), None{}, Some{None{}}, hw))
    case Some{Bk.Def{+nm, +ty, +v, +ax}}:
      +xs = {[A.Ag{q, El.Quan.live(q), a}] : List<&2, A.Ag>}
      +ew = Equal.trans(Maybe<Maybe<Bk.Term>>, A.AW.eval(A.AM.walk(ds, v, [], xs)),
        C.Canon.walk(El.Eval.walk(v, A.Ag.terms([]), A.Ag.args(xs))), Some{None{}},
        A.am.walk_eval(ds, v, [], xs),
        Equal.cong(Maybe<Maybe<Bk.Term>>, Maybe<Maybe<Bk.Term>>, z => C.Canon.walk(z), El.Eval.walk(v, [], [El.Arg{q, a}]), Some{None{}}, hw))
      pp.aw_waits(A.AM.walk(ds, v, [], xs), p, fs, ew)

def pp.redex_waits(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term, +fs: List<&2, A.AF>,
  +hw: {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, a}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
  {A.AM.redex(ds, q, Bk.Term.Ref{k}, a, fs) == A.AO.next{A.AS{True{}, Bk.Term.App{q, Bk.Term.Ref{k}, a}, fs}} : A.AO}:
  pp.body_waits(ds, El.Book.get(ds, k), q, a, A.AS{True{}, Bk.Term.App{q, Bk.Term.Ref{k}, a}, fs}, fs, hw)

# the partial application App q (Ref k) a waits: build it, focus on it (mode 1), wok = 1
def pp.mkapp_ok(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool},
  +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u), +hw: {El.Eval.callWalk(Hp.Cx.ds(x), Bk.Term.App{q, Bk.Term.Ref{k}, a}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.mkapp(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  +ds = Hp.Cx.ds(x)
  +g = {Bk.Term.Ref{k} : Bk.Term}
  +p_as = {A.AS{True{}, Bk.Term.App{q, Bk.Term.Ref{k}, a}, fs} : A.AS}
  +emv = Equal.trans(A.AO, A.AM.move(ds, False{}, s0), A.AM.redex(ds, q, Bk.Term.Ref{k}, a, fs), A.AO.next{p_as}, emk,
    pp.redex_waits(ds, q, k, a, fs, hw))
  +hok : {A.AO.ok(ds, s0, A.AO.next{p_as}) == True{} : Bool} =
    (%emv : {A.AO.ok(ds, s0, _) == True{} : Bool}; A.am.ok(ds, False{}, s0, K.bool.and_i(A.AS.ok0(ds, s0), True{}, ok, {==})))
  +hok_mv : {A.AS.ok0(ds, p_as) && (A.AO.adm(s0, p_as) || C.Tm.is(C.CStep(ds, A.AS.term(s0)), A.AS.term(p_as))) == True{} : Bool} = hok
  +hok_p = K.bool.and_l(A.AS.ok0(ds, p_as), A.AO.adm(s0, p_as) || C.Tm.is(C.CStep(ds, A.AS.term(s0)), A.AS.term(p_as)), hok_mv)
  +hvals = K.bool.and_r(A.AFs.ok(ds, fs), El.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Ref{k}, a}, False{}),
    K.bool.and_l(A.AFs.ok(ds, fs) && El.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Ref{k}, a}, False{}), C.Canon.is(A.AS.term(p_as)), hok_p))
  hm = A.am.ok_to_multi(ds, s0, A.AO.next{p_as}, hok)
  +sz_app = Pg.Term.size(Bk.Term.App{q, Bk.Term.Ref{k}, a})
  +hsz_1 = N.le_rw_r(sz_app, Pg.Term.size(A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a})), Pg.Term.size(A.AS.term(s0)),
    Equal.cong(Bk.Term, Nat, z => Pg.Term.size(z), A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}), A.AS.term(s0),
      Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}), et)),
    MvC.cl.plugs_size_ge(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}))
  +hsz_le = N.le_trans(sz_app, Pg.Term.size(A.AS.term(s0)), Nat.mul(2n, Pg.Term.size(A.AS.term(s0))), hsz_1,
    N.le_add_r(Pg.Term.size(A.AS.term(s0)), Nat.add(Pg.Term.size(A.AS.term(s0)), 0n)))
  +lv = List.length(&2, U32, Hp.V.Live(st))
  +bg = Me.Defs.big(ds)
  +X4 = Nat.add(sz_app, Nat.mul(2n, bg))
  +Kpk = Nat.add(lv, Nat.add(1n, Nat.add(sz_app, Nat.mul(3n, bg))))
  +hl4 = N.le_trans(List.length(&2, U32, Lr), lv, Nat.add(lv, X4), N.toLe(List.length(&2, U32, Lr), lv, hlr), N.le_add_r(lv, X4))
  pp.fail_elim(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(R.Funcs(extra), pp.p1.mkapp(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H),
    +hrw => +ef => +enx => +hstat => +hrx => +hry => +hrq => +hH =>
      +hhw4 : {R.Hw(st, u, Hp.Cx.fi(x), Kpk) == True{} : Bool} =
        (%Equal.sym(U32, Lg.St.next(u), Lg.St.next(st), enx) :
          {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Kpk))) == True{} : Bool};
         MvC.cl.le_max_l(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Kpk)))
      pp.app_ok(extra, x, st, s0, u, Lr, q, g, a, fs, cx, cy, H, iv, hvals, hsz_le, ef1, ef, hl4, hhw4, hstat, hrx, hry, hrq, hH, hm))

# when t2: the partial application
def pp.p1_when(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool},
  +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u), +cb: Bool,
  +hrt: {Lg.Reg(u, Mc.R.t2()) == Some{Bool.to_u32(cb)} : Maybe<&2, U32>},
  hw: @+h: {cb == True{} : Bool} -> {El.Eval.callWalk(Hp.Cx.ds(x), Bk.Term.App{q, Bk.Term.Ref{k}, a}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.seq_nop(R.Funcs(extra), Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp()), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H,
    pp.if_bf(R.Funcs(extra), Mc.M.g(Mc.R.t2()), pp.p1.mkapp(), Cr.Cir.Stmt.nop{}, u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H, cb, hrt,
      pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
      +h => f1 => pp.mkapp_ok(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f1, hw(h)),
      +_ => f1 => MvC.cl.tot_nop(R.Funcs(extra), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H, Inl{f1}), f))

# t2 = e (cb), then the when
def pp.p1_t2(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool},
  +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u), +e: Cr.Cir.Expr, +cb: Bool,
  +he: {Cr.Cir.eval(e, u) == Some{Bool.to_u32(cb)} : Maybe<&2, U32>},
  hw: @+h: {cb == True{} : Bool} -> {El.Eval.callWalk(Hp.Cx.ds(x), Bk.Term.App{q, Bk.Term.Ref{k}, a}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.set(Mc.R.t2(), e), u, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H):
  pp.fail_elim(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(R.Funcs(extra), Mc.M.set(Mc.R.t2(), e), u, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H),
    +hrw => +ef => +enx => +hstat => +hrx => +hry => +hrq => +hH =>
      +lt = MvC.cl.reg_lt(x, u, Mc.R.t2(), MvC.cl.h_fix(x, u, Lr, [Hp.Rt{cx, 0n, Bk.Term.Ref{k}}, Hp.Rt{cy, 0n, a}], fs, [], hH), {==})
      MvC.cl.tot_set(R.Funcs(extra), Mc.R.t2(), e, u, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H, Bool.to_u32(cb), he, lt,
        pp.p1_when(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, Lg.St.set(u, Mc.R.t2(), Bool.to_u32(cb)),
          pp.fail_set(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, Mc.R.t2(), Bool.to_u32(cb), {==}, {==}, {==}, {==}, {==}, {==},
            pp.fail_mk(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, hrw, ef, enx, hstat, hrx, hry, hrq, hH)),
          cb, MvC.cl.reg_set_eq(u, Mc.R.t2(), Bool.to_u32(cb), lt), hw)))

# set t1 = tag(y), t2 = 0; then the case chain
def pp.p1_part(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool},
  +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u), +C: U32,
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  pc: @+u2: Cr.Cir.State -> @f2: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u2) ->
    @+hrp2: {Lg.Reg(u2, Mc.R.p()) == Some{C} : Maybe<&2, U32>} ->
    @+hrt1: {Lg.Reg(u2, Mc.R.t1()) == Some{Hp.Tg(Lg.St.cells(u2), cy)} : Maybe<&2, U32>} ->
    Lg.Tot.with(R.Funcs(extra), pp.p1.pc1(), u2, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H)) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  +funcs = R.Funcs(extra)
  pp.yf(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H),
    +hry => +hcell => +eat => +hin => f =>
      +tg = Hp.Tg(Lg.St.cells(u), cy)
      pp.set_fail(funcs, x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, Mc.R.t1(), Mc.M.tag(Mc.M.g(Mc.R.y())),
        Mc.M.do([Mc.M.set(Mc.R.t2(), Mc.M.c(0)), pp.p1.pc1(), Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]),
        u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H, tg, pp.ev_tag(Mc.M.g(Mc.R.y()), u, cy, hry, hcell), {==}, {==}, {==}, {==}, {==}, {==}, f,
        +lt1 => f1 =>
          pp.set_fail(funcs, x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, Mc.R.t2(), Mc.M.c(0),
            Mc.M.do([pp.p1.pc1(), Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]),
            Lg.St.set(u, Mc.R.t1(), tg), Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H, 0, {==}, {==}, {==}, {==}, {==}, {==}, {==}, f1,
            +lt2 => f2 =>
              +u1 = Lg.St.set(u, Mc.R.t1(), tg)
              +u2 = Lg.St.set(u1, Mc.R.t2(), 0)
              +ec = Equal.trans(Cr.Cir.Cells, Lg.St.cells(u2), Lg.St.cells(u1), Lg.St.cells(u), pp.cells_set(u1, Mc.R.t2(), 0), pp.cells_set(u, Mc.R.t1(), tg))
              +hrt1a = pp.reg_keep(u1, Mc.R.t2(), 0, Mc.R.t1(), tg, lt2, {==}, MvC.cl.reg_set_eq(u, Mc.R.t1(), tg, lt1))
              +hrt1 : {Lg.Reg(u2, Mc.R.t1()) == Some{Hp.Tg(Lg.St.cells(u2), cy)} : Maybe<&2, U32>} =
                (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(u2), Lg.St.cells(u), ec) : {Lg.Reg(u2, Mc.R.t1()) == Some{Hp.Tg(_, cy)} : Maybe<&2, U32>}; hrt1a)
              pp.seq(funcs, pp.p1.pc1(), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), u2, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H,
                pc(u2, f2, pp.reg_keep(u1, Mc.R.t2(), 0, Mc.R.p(), C, lt2, {==}, pp.reg_keep(u, Mc.R.t1(), tg, Mc.R.p(), C, lt1, {==}, hrp)), hrt1)))))

# the callWalk of a partial application, from its arg's shape
def pp.pw(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +q: Bk.Quan, +a: Bk.Term, +C: U32,
  +hq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.PrimOk(ds, k, C), ax: Pr.PartialArg(ds, C, a)) ->
  {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, a}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  IPr.ip.pair_elim({El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, a}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
    Pr.IsVal(ds, Bk.Term.App{q, Bk.Term.Ref{k}, a}),
    {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, a}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
    Pr.eval_partial(ds, k, C, q, a, hq, okp, ax), e => _ => e)

def pp.pc_u_w(+x: Hp.Cx, +k: List<&2, Word(8n)>, +q: Bk.Quan, +a: Bk.Term, +C: U32, +u: Cr.Cir.State, +cy: U32,
  +hlq: {El.Quan.live(q) == True{} : Bool},
  +eat: {Hp.V.at(x, u, cy, 0n) == Some{a} : Maybe<&2, Bk.Term>},
  +h: {U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.u32()) == True{} : Bool},
  okp: Pr.PrimOk(Hp.Cx.ds(x), k, C),
  hpa: @+w: U32 -> @+ea: {a == Pr.T.u32(w) : Bk.Term} -> Pr.PartialArg(Hp.Cx.ds(x), C, a)) ->
  {El.Eval.callWalk(Hp.Cx.ds(x), Bk.Term.App{q, Bk.Term.Ref{k}, a}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  +m = Lg.St.cells(u)
  +w = Hp.Fd(2n, m, cy)
  +ea = Equal.trans(Bk.Term, a, Hp.V.u32(w), Pr.T.u32(w),
    Hp.view.u32(U32.to_nat(Lg.St.next(u)), x, m, cy, 0n, a, eat, MvC.cl.u32_eq_ok(Hp.Tg(m, cy), Mc.T.u32(), h)), IPr.ip.v_u32_eq(w))
  pp.pw(Hp.Cx.ds(x), k, q, a, C, hlq, okp, hpa(w, ea))

def pp.pc_n_w(+x: Hp.Cx, +k: List<&2, Word(8n)>, +q: Bk.Quan, +a: Bk.Term, +C: U32, +u: Cr.Cir.State, +cy: U32,
  +hlq: {El.Quan.live(q) == True{} : Bool},
  +eat: {Hp.V.at(x, u, cy, 0n) == Some{a} : Maybe<&2, Bk.Term>},
  +h: {U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.nat()) == True{} : Bool},
  okp: Pr.PrimOk(Hp.Cx.ds(x), k, C),
  hpa: @+n: Nat -> @+ea: {a == Pr.T.nat(n) : Bk.Term} -> Pr.PartialArg(Hp.Cx.ds(x), C, a)) ->
  {El.Eval.callWalk(Hp.Cx.ds(x), Bk.Term.App{q, Bk.Term.Ref{k}, a}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  +m = Lg.St.cells(u)
  +nn = U32.to_nat(Hp.Fd(2n, m, cy))
  +ea = Equal.trans(Bk.Term, a, Hp.V.nat(nn), Pr.T.nat(nn),
    Hp.view.nat(U32.to_nat(Lg.St.next(u)), x, m, cy, 0n, a, eat, MvC.cl.u32_eq_ok(Hp.Tg(m, cy), Mc.T.nat(), h)), IPr.ip.v_nat_eq(nn))
  pp.pw(Hp.Cx.ds(x), k, q, a, C, hlq, okp, hpa(nn, ea))

def pp.pc_b_w(+x: Hp.Cx, +k: List<&2, Word(8n)>, +q: Bk.Quan, +a: Bk.Term, +u: Cr.Cir.State, +cy: U32,
  +hlq: {El.Quan.live(q) == True{} : Bool},
  +eat: {Hp.V.at(x, u, cy, 0n) == Some{a} : Maybe<&2, Bk.Term>},
  +h: {Bool.and(U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.word()), U32.is_eq(Hp.Fd(2n, Lg.St.cells(u), cy), 8)) == True{} : Bool},
  okp: Pr.PrimOk(Hp.Cx.ds(x), k, 26)) ->
  {El.Eval.callWalk(Hp.Cx.ds(x), Bk.Term.App{q, Bk.Term.Ref{k}, a}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  +m = Lg.St.cells(u)
  +tg = Hp.Tg(m, cy)
  +h19 = K.bool.and_l(U32.is_eq(tg, Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), 8), h)
  +h8 = K.bool.and_r(U32.is_eq(tg, Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), 8), h)
  +ea0 = Pair.snd({Hp.V.word.ok(Hp.Fd(2n, m, cy), Hp.Fd(3n, m, cy)) == True{} : Bool},
    {a == Hp.V.word(U32.to_nat(Hp.Fd(2n, m, cy)), Hp.Fd(3n, m, cy)) : Bk.Term},
    Hp.view.word(U32.to_nat(Lg.St.next(u)), x, m, cy, 0n, a, eat, MvC.cl.u32_eq_ok(tg, Mc.T.word(), h19)))
  +ea1 : {a == Hp.V.word(8n, Hp.Fd(3n, m, cy)) : Bk.Term} =
    (%MvC.cl.u32_eq_ok(Hp.Fd(2n, m, cy), 8, h8) : {a == Hp.V.word(U32.to_nat(_), Hp.Fd(3n, m, cy)) : Bk.Term}; ea0)
  +bw = IPr.ip.word_take(8n, Hp.Fd(3n, m, cy))
  +ea = Equal.trans(Bk.Term, a, Hp.V.word(8n, Hp.Fd(3n, m, cy)), Pr.T.word(8n, bw), ea1, IPr.ip.v_word_is_take(8n, Hp.Fd(3n, m, cy)))
  pp.pw(Hp.Cx.ds(x), k, q, a, 26, hlq, okp, (bw, ea))

# the case chain: C <= 25, y a U32
def pp.pc_u(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool},
  +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u), +C: U32,
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +hrt1: {Lg.Reg(u, Mc.R.t1()) == Some{Hp.Tg(Lg.St.cells(u), cy)} : Maybe<&2, U32>},
  +hz1: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.le_u{}, C, 25)) == False{} : Bool},
  okp: Pr.PrimOk(Hp.Cx.ds(x), k, C),
  hpa: @+w: U32 -> @+ea: {a == Pr.T.u32(w) : Bk.Term} -> Pr.PartialArg(Hp.Cx.ds(x), C, a)) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.pc1(), u, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H):
  +m = Lg.St.cells(u)
  +tg = Hp.Tg(m, cy)
  pp.yf(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(R.Funcs(extra), pp.p1.pc1(), u, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H),
    +hry => +hcell => +eat => +hin => f1 =>
      MvC.cl.tot_if_t(R.Funcs(extra), Mc.M.le(Mc.M.g(Mc.R.p()), Mc.M.c(25)), Mc.M.set(Mc.R.t2(), Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.u32()))), pp.p1.pc2(),
        u, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H, Cr.Cir.op.eval(Cr.Cir.Op.le_u{}, C, 25),
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(25), u, C, 25, hrp, {==}), hz1,
        pp.p1_t2(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f1, Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.u32())), U32.is_eq(tg, Mc.T.u32()),
          MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.u32()), u, tg, Mc.T.u32(), hrt1, {==}),
          +h => pp.pc_u_w(x, k, q, a, C, u, cy, hlq, eat, h, okp, hpa))))

# the case chain: 27 <= C <= 33, y a Nat
def pp.pc_n(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool},
  +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u), +C: U32,
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +hrt1: {Lg.Reg(u, Mc.R.t1()) == Some{Hp.Tg(Lg.St.cells(u), cy)} : Maybe<&2, U32>},
  +hz1: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.le_u{}, C, 25)) == True{} : Bool},
  +hz2: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.eq{}, C, Mc.P.byte_is_eq())) == True{} : Bool},
  +hz3: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.le_u{}, C, 33)) == False{} : Bool},
  okp: Pr.PrimOk(Hp.Cx.ds(x), k, C),
  hpa: @+n: Nat -> @+ea: {a == Pr.T.nat(n) : Bk.Term} -> Pr.PartialArg(Hp.Cx.ds(x), C, a)) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.pc1(), u, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H):
  +m = Lg.St.cells(u)
  +tg = Hp.Tg(m, cy)
  pp.yf(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(R.Funcs(extra), pp.p1.pc1(), u, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H),
    +hry => +hcell => +eat => +hin => f1 =>
      MvC.cl.tot_if_f(R.Funcs(extra), Mc.M.le(Mc.M.g(Mc.R.p()), Mc.M.c(25)), Mc.M.set(Mc.R.t2(), Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.u32()))), pp.p1.pc2(),
        u, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H, Cr.Cir.op.eval(Cr.Cir.Op.le_u{}, C, 25),
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(25), u, C, 25, hrp, {==}), hz1,
        MvC.cl.tot_if_f(R.Funcs(extra), Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_is_eq())), Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8)))), pp.p1.pc3(),
          u, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, C, Mc.P.byte_is_eq()),
          MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_is_eq()), u, C, Mc.P.byte_is_eq(), hrp, {==}), hz2,
          MvC.cl.tot_if_t(R.Funcs(extra), Mc.M.le(Mc.M.g(Mc.R.p()), Mc.M.c(33)), Mc.M.set(Mc.R.t2(), Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.nat()))), pp.p1.pc4(),
            u, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H, Cr.Cir.op.eval(Cr.Cir.Op.le_u{}, C, 33),
            MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(33), u, C, 33, hrp, {==}), hz3,
            pp.p1_t2(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f1, Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.nat())), U32.is_eq(tg, Mc.T.nat()),
              MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.nat()), u, tg, Mc.T.nat(), hrt1, {==}),
              +h => pp.pc_n_w(x, k, q, a, C, u, cy, hlq, eat, h, okp, hpa))))))

# the case chain: C = 26, y a byte
def pp.pc_b(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool},
  +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{26} : Maybe<&2, U32>},
  +hrt1: {Lg.Reg(u, Mc.R.t1()) == Some{Hp.Tg(Lg.St.cells(u), cy)} : Maybe<&2, U32>},
  okp: Pr.PrimOk(Hp.Cx.ds(x), k, 26)) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.pc1(), u, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H):
  +m = Lg.St.cells(u)
  +tg = Hp.Tg(m, cy)
  pp.yf(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(R.Funcs(extra), pp.p1.pc1(), u, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H),
    +hry => +hcell => +eat => +hin => f1 =>
      MvC.cl.tot_if_f(R.Funcs(extra), Mc.M.le(Mc.M.g(Mc.R.p()), Mc.M.c(25)), Mc.M.set(Mc.R.t2(), Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.u32()))), pp.p1.pc2(),
        u, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H, Cr.Cir.op.eval(Cr.Cir.Op.le_u{}, 26, 25),
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(25), u, 26, 25, hrp, {==}), {==},
        MvC.cl.tot_if_t(R.Funcs(extra), Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_is_eq())), Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8)))), pp.p1.pc3(),
          u, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 26, Mc.P.byte_is_eq()),
          MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_is_eq()), u, 26, Mc.P.byte_is_eq(), hrp, {==}), {==},
          pp.p1_t2(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f1, Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8))),
            Bool.and(U32.is_eq(tg, Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), 8)),
            pp.ev_and(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8)), u,
              U32.is_eq(tg, Mc.T.word()), U32.is_eq(Hp.Fd(2n, m, cy), 8),
              MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.word()), u, tg, Mc.T.word(), hrt1, {==}),
              MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8), u, Hp.Fd(2n, m, cy), 8,
                MvC.cl.eval_field(2n, Mc.M.g(Mc.R.y()), u, cy, hry, hcell), {==})),
            +h => pp.pc_b_w(x, k, q, a, u, cy, hlq, eat, h, okp)))))

def ppn.get(m: Maybe<&2, Bk.Term>, +d: Bk.Term) -> Bk.Term:
  match m:
    case None{}:
      d
    case Some{v}:
      v

# two reads of one cell, at two levels, give one term
def ppn.tm_det(+g1: Nat, +g2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +a: Bk.Term, +b: Bk.Term,
  +e1: {Hp.V.tm(g1, x, m, c, d) == Some{a} : Maybe<&2, Bk.Term>},
  +e2: {Hp.V.tm(g2, x, m, c, d) == Some{b} : Maybe<&2, Bk.Term>}) -> {a == b : Bk.Term}:
  +e1m = Hp.view.more(g1, g2, x, m, c, d, a, e1)
  +e2m0 = Hp.view.more(g2, g1, x, m, c, d, b, e2)
  +e2m : {Hp.V.tm(Nat.add(g1, g2), x, m, c, d) == Some{b} : Maybe<&2, Bk.Term>} =
    (%Z.add.comm(g2, g1) : {Hp.V.tm(_, x, m, c, d) == Some{b} : Maybe<&2, Bk.Term>}; e2m0)
  +es = Equal.trans(Maybe<&2, Bk.Term>, Some{a}, Hp.V.tm(Nat.add(g1, g2), x, m, c, d), Some{b},
    Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(Nat.add(g1, g2), x, m, c, d), Some{a}, e1m), e2m)
  Equal.cong(Maybe<&2, Bk.Term>, Bk.Term, z => ppn.get(z, a), Some{a}, Some{b}, es)

# a T.con cell reads as a Con
def ppn.con_view(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +ht: {Hp.Tg(m, c) == Mc.T.con() : U32}) ->
  &h:Bk.Term -> &tl:Bk.Term -> {t == Pr.T.con(h, tl) : Bk.Term}:
  match g:
    case 0n:
      MvC.cl.none_ne_some(Bk.Term, &h:Bk.Term -> &tl:Bk.Term -> {t == Pr.T.con(h, tl) : Bk.Term}, t, e)
    case 1n+f:
      MvC.cl.view_con_elim(f, x, m, c, d, t, Hp.view.con(f, x, m, c, d, t, e, ht),
        &h:Bk.Term -> &tl:Bk.Term -> {t == Pr.T.con(h, tl) : Bk.Term},
        +h => +tl => +et => +_ => +_ => (h, (tl, et)))

# the image cell I.nil reads as Nil
def ppn.nil_view(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +t: Bk.Term,
  +hi: {Hp.ImgOK(x, m) == True{} : Bool},
  +e: {Hp.V.tm(g, x, m, Mc.I.nil(), 0n) == Some{t} : Maybe<&2, Bk.Term>}) -> {t == Pr.T.nil() : Bk.Term}:
  pp.img_ats(x, m, hi, {t == Pr.T.nil() : Bk.Term},
    +h_nil => +_ => +_ => +_ => +_ => +_ => +_ =>
      +gi = U32.to_nat(Hp.Cx.im(x))
      +h1 = K.bool.and_l(Hp.Fl(m, Mc.I.nil(), Mc.F.static()) && Hp.V.is(Hp.V.tm(gi, x, m, Mc.I.nil(), 0n), Pg.Program.bytes([])),
        Hp.ImgOK.within(Hp.V.cells(gi, m, Mc.I.nil()), x), h_nil)
      +hvis = K.bool.and_r(Hp.Fl(m, Mc.I.nil(), Mc.F.static()), Hp.V.is(Hp.V.tm(gi, x, m, Mc.I.nil(), 0n), Pg.Program.bytes([])), h1)
      +en = Ret.rt.v_is_some(Hp.V.tm(gi, x, m, Mc.I.nil(), 0n), Pg.Program.bytes([]), hvis)
      ppn.tm_det(g, gi, x, m, Mc.I.nil(), 0n, t, Pg.Program.bytes([]), e, en))

# Section 1: the partial application of name_is_eq (ppn.p1p34)
# ------------------------------------------------------------

def ppn.cw_b(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kbeq: List<&2, Word(8n)>, +q: Bk.Quan, +x: Bk.Term,
  +hb: PrP.e.DefBody(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k)),
  +hw: {El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{q, x}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x}),
    El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{q, x}]), Some{None{}},
    PrP.e.callWalk_head(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), [El.Arg{q, x}], hb), hw)

def ppn.cw_k(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kbeq: List<&2, Word(8n)>, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hb: PrP.e.DefBody(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k)),
  hx: Or({x == Pr.T.nil() : Bk.Term}, &h:Bk.Term -> &t:Bk.Term -> {x == Pr.T.con(h, t) : Bk.Term})) ->
  {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  match hx:
    case Inl{+ex}:
      %Equal.sym(Bk.Term, x, Pr.T.nil(), ex) : {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, _}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}
      ppn.cw_b(ds, k, kbeq, q, Pr.T.nil(), hb, PrP.e.walk.neq_nil_1(kbeq, k, q, hq))
    case Inr{ec}:
      PrP.p.sig_elim(Bk.Term, h => &t:Bk.Term -> {x == Pr.T.con(h, t) : Bk.Term},
        {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, ec, h => ec1 =>
        PrP.p.sig_elim(Bk.Term, t => {x == Pr.T.con(h, t) : Bk.Term},
          {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, ec1, t => ex =>
          PrP.p.eq_bang(Bk.Term, x, Pr.T.con(h, t), {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, ex)(ex2 => (
            %Equal.sym(Bk.Term, x, Pr.T.con(h, t), ex2) : {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, _}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}
            ppn.cw_b(ds, k, kbeq, q, Pr.T.con(h, t), hb, PrP.e.walk.neq_con_1(kbeq, k, q, h, t, hq))))))

def ppn.cw(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.Ok.name_is_eq(ds, k),
  hx: Or({x == Pr.T.nil() : Bk.Term}, &h:Bk.Term -> &t:Bk.Term -> {x == Pr.T.con(h, t) : Bk.Term})) ->
  {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  (kbeq0, r1) = okp
  PrP.e.list_byte_bang(kbeq => (Pr.HasDef(ds, Pr.K.band(), Pr.B.band()) & Pr.Ok.byte_is_eq(ds, kbeq) &
      Pr.HasDef(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k))) ->
      {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, kbeq0, kbeq => r2 =>
    PrP.e.has_def_elim(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k),
      {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
      PrP.e.drop1(Pr.Ok.byte_is_eq(ds, kbeq), Pr.HasDef(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k)),
        PrP.e.drop1(Pr.HasDef(ds, Pr.K.band(), Pr.B.band()), Pr.Ok.byte_is_eq(ds, kbeq) & Pr.HasDef(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k)), r2)),
      hb => ppn.cw_k(ds, k, kbeq, q, x, hq, hb, hx)))(r1)

# y's tag is T.con, or y is the image's Nil: the arg's shape
def ppn.pc_c_shape(+x: Hp.Cx, +a: Bk.Term, +u: Cr.Cir.State, +cy: U32,
  +eat: {Hp.V.at(x, u, cy, 0n) == Some{a} : Maybe<&2, Bk.Term>},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +h: {Bool.or(U32.is_eq(Hp.Tg(Lg.St.cells(u), cy), Mc.T.con()), U32.is_eq(cy, Mc.I.nil())) == True{} : Bool}) ->
  Or({a == Pr.T.nil() : Bk.Term}, &h:Bk.Term -> &t:Bk.Term -> {a == Pr.T.con(h, t) : Bk.Term}):
  +m = Lg.St.cells(u)
  +gn = U32.to_nat(Lg.St.next(u))
  +tg = Hp.Tg(m, cy)
  K.bool.case(U32.is_eq(tg, Mc.T.con()),
    Or({a == Pr.T.nil() : Bk.Term}, &h:Bk.Term -> &t:Bk.Term -> {a == Pr.T.con(h, t) : Bk.Term}),
    +hc => Inr{ppn.con_view(gn, x, m, cy, 0n, a, eat, MvC.cl.u32_eq_ok(tg, Mc.T.con(), hc))},
    +hnc =>
      +en = MvC.cl.u32_eq_ok(cy, Mc.I.nil(), MvC.cl.or_elim_f(U32.is_eq(tg, Mc.T.con()), U32.is_eq(cy, Mc.I.nil()), hnc, h))
      +eat2 : {Hp.V.tm(gn, x, m, Mc.I.nil(), 0n) == Some{a} : Maybe<&2, Bk.Term>} =
        (%en : {Hp.V.tm(gn, x, m, _, 0n) == Some{a} : Maybe<&2, Bk.Term>}; eat)
      Inl{ppn.nil_view(gn, x, m, a, hi, eat2)})

# the case chain: C = 34, y a Con or the image's Nil
def ppn.pc_c(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool},
  +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{34} : Maybe<&2, U32>},
  +hrt1: {Lg.Reg(u, Mc.R.t1()) == Some{Hp.Tg(Lg.St.cells(u), cy)} : Maybe<&2, U32>},
  okp: Pr.Ok.name_is_eq(Hp.Cx.ds(x), k)) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.pc1(), u, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H):
  +m = Lg.St.cells(u)
  +tg = Hp.Tg(m, cy)
  -K9 : Cr.Cir.State -> Type = s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H)
  pp.yf(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f, Lg.Tot.with(R.Funcs(extra), pp.p1.pc1(), u, Me.Budget(x, st, s0), K9, H),
    +hry => +hcell => +eat => +hin => f1 =>
      pp.fail_elim(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, f1, Lg.Tot.with(R.Funcs(extra), pp.p1.pc1(), u, Me.Budget(x, st, s0), K9, H),
        +hrw => +ef => +enx => +hstat => +hrx => +hry2 => +hrq => +hH =>
          +hi = MvC.cl.fix_img(x, u, MvC.cl.h_fix(x, u, Lr, [Hp.Rt{cx, 0n, Bk.Term.Ref{k}}, Hp.Rt{cy, 0n, a}], fs, [], hH))
          f2 = pp.fail_mk(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, u, hrw, ef, enx, hstat, hrx, hry2, hrq, hH)
          MvC.cl.tot_if_f(R.Funcs(extra), Mc.M.le(Mc.M.g(Mc.R.p()), Mc.M.c(25)), Mc.M.set(Mc.R.t2(), Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.u32()))), pp.p1.pc2(),
            u, Me.Budget(x, st, s0), K9, H, Cr.Cir.op.eval(Cr.Cir.Op.le_u{}, 34, 25),
            MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(25), u, 34, 25, hrp, {==}), {==},
            MvC.cl.tot_if_f(R.Funcs(extra), Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_is_eq())), Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8)))), pp.p1.pc3(),
              u, Me.Budget(x, st, s0), K9, H, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 34, Mc.P.byte_is_eq()),
              MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_is_eq()), u, 34, Mc.P.byte_is_eq(), hrp, {==}), {==},
              MvC.cl.tot_if_f(R.Funcs(extra), Mc.M.le(Mc.M.g(Mc.R.p()), Mc.M.c(33)), Mc.M.set(Mc.R.t2(), Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.nat()))), pp.p1.pc4(),
                u, Me.Budget(x, st, s0), K9, H, Cr.Cir.op.eval(Cr.Cir.Op.le_u{}, 34, 33),
                MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(33), u, 34, 33, hrp, {==}), {==},
                MvC.cl.tot_if_t(R.Funcs(extra), Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.name_is_eq())),
                  Mc.M.set(Mc.R.t2(), Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(Mc.R.y()), Mc.M.c(Mc.I.nil())))),
                  Mc.M.do([Mc.M.read_bool(Mc.R.y(), Mc.R.t3()), Mc.M.set(Mc.R.t2(), Mc.M.lt(Mc.M.g(Mc.R.t3()), Mc.M.c(2)))]),
                  u, Me.Budget(x, st, s0), K9, H, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 34, Mc.P.name_is_eq()),
                  MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.name_is_eq()), u, 34, Mc.P.name_is_eq(), hrp, {==}), {==},
                  pp.p1_t2(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f2,
                    Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(Mc.R.y()), Mc.M.c(Mc.I.nil()))),
                    Bool.or(U32.is_eq(tg, Mc.T.con()), U32.is_eq(cy, Mc.I.nil())),
                    pp.ev_or(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(Mc.R.y()), Mc.M.c(Mc.I.nil())), u,
                      U32.is_eq(tg, Mc.T.con()), U32.is_eq(cy, Mc.I.nil()),
                      MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.con()), u, tg, Mc.T.con(), hrt1, {==}),
                      MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.y()), Mc.M.c(Mc.I.nil()), u, cy, Mc.I.nil(), hry, {==})),
                    +h => ppn.cw(Hp.Cx.ds(x), k, q, a, hlq, okp, ppn.pc_c_shape(x, a, u, cy, eat, hi, h)))))))))

def pp.p1p12(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.u32_add(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{12} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 12, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_u(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 12, hrp2, hrt1, {==}, okp, +w => +ea => (w, ea)))

def pp.p1p13(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.u32_sub(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{13} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 13, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_u(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 13, hrp2, hrt1, {==}, okp, +w => +ea => (w, ea)))

def pp.p1p14(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.u32_and(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{14} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 14, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_u(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 14, hrp2, hrt1, {==}, okp, +w => +ea => (w, ea)))

def pp.p1p15(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.u32_or(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{15} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 15, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_u(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 15, hrp2, hrt1, {==}, okp, +w => +ea => (w, ea)))

def pp.p1p16(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.u32_max(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{16} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 16, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_u(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 16, hrp2, hrt1, {==}, okp, +w => +ea => (w, ea)))

def pp.p1p17(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.u32_shln(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{17} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 17, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_u(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 17, hrp2, hrt1, {==}, okp, +w => +ea => (w, ea)))

def pp.p1p18(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.u32_shrn(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{18} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 18, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_u(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 18, hrp2, hrt1, {==}, okp, +w => +ea => (w, ea)))

def pp.p1p19(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.u32_cmp(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{19} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 19, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_u(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 19, hrp2, hrt1, {==}, okp, +w => +ea => (w, ea)))

def pp.p1p20(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.u32_is_eq(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{20} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 20, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_u(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 20, hrp2, hrt1, {==}, okp, +w => +ea => (w, ea)))

def pp.p1p21(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.u32_is_ne(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{21} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 21, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_u(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 21, hrp2, hrt1, {==}, okp, +w => +ea => (w, ea)))

def pp.p1p22(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.u32_is_lt(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{22} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 22, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_u(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 22, hrp2, hrt1, {==}, okp, +w => +ea => (w, ea)))

def pp.p1p23(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.u32_is_le(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{23} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 23, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_u(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 23, hrp2, hrt1, {==}, okp, +w => +ea => (w, ea)))

def pp.p1p24(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.u32_is_gt(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{24} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 24, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_u(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 24, hrp2, hrt1, {==}, okp, +w => +ea => (w, ea)))

def pp.p1p25(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.u32_is_ge(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{25} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 25, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_u(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 25, hrp2, hrt1, {==}, okp, +w => +ea => (w, ea)))

def pp.p1p26(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.byte_is_eq(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{26} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 26, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_b(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, hrp2, hrt1, okp))

def pp.p1p27(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.nat_add(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{27} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 27, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_n(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 27, hrp2, hrt1, {==}, {==}, {==}, okp, +n => +ea => (n, ea)))

def pp.p1p28(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.nat_sub(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{28} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 28, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_n(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 28, hrp2, hrt1, {==}, {==}, {==}, okp, +n => +ea => (n, ea)))

def pp.p1p29(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.nat_is_eq(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{29} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 29, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_n(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 29, hrp2, hrt1, {==}, {==}, {==}, okp, +n => +ea => (n, ea)))

def pp.p1p30(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.nat_is_lt(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{30} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 30, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_n(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 30, hrp2, hrt1, {==}, {==}, {==}, okp, +n => +ea => (n, ea)))

def pp.p1p31(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.nat_is_ge(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{31} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 31, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_n(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 31, hrp2, hrt1, {==}, {==}, {==}, okp, +n => +ea => (n, ea)))

def pp.p1p32(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.nat_max(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{32} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 32, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_n(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 32, hrp2, hrt1, {==}, {==}, {==}, okp, +n => +ea => (n, ea)))

def pp.p1p33(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.word_to_nat(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{33} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 33, hrp,
    +u2 => f2 => +hrp2 => +hrt1 =>
      pp.pc_n(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 33, hrp2, hrt1, {==}, {==}, {==}, okp, +n => +ea => (n, ea)))

def pp.p1p34(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.name_is_eq(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{34} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 34, hrp,
    +u2 => f2 => +hrp2 => +hrt1 => ppn.pc_c(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, hrp2, hrt1, okp))

# the partial-arg test from the read: t3 < 2 means y is a Bool
def ppb.pw_b(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +q: Bk.Quan, +a: Bk.Term, +C: U32,
  +hq: {El.Quan.live(q) == True{} : Bool}, okp: Pr.PrimOk(ds, k, C),
  hpa: @+bb: Bool -> @+ea: {a == Pr.T.bool(bb) : Bk.Term} -> Pr.PartialArg(ds, C, a),
  +v: U32, hb: ppb.B(a, v), +h: {U32.is_lt(v, 2) == True{} : Bool}) ->
  {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, a}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  match hb:
    case Inl{hl}:
      K.bool.tf2({El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, a}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, U32.is_lt(v, 2), h, hl)
    case Inr{sb}:
      (+bb, +ev, +ea) = sb
      pp.pw(ds, k, q, a, C, hq, okp, hpa(bb, ea))

# the case chain: C > 34, y read as a Bool
def ppb.pc_bool(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool},
  +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u), +C: U32,
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{C} : Maybe<&2, U32>},
  +hz1: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.le_u{}, C, 25)) == True{} : Bool},
  +hz2: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.eq{}, C, Mc.P.byte_is_eq())) == True{} : Bool},
  +hz3: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.le_u{}, C, 33)) == True{} : Bool},
  +hz4: {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.eq{}, C, Mc.P.name_is_eq())) == True{} : Bool},
  okp: Pr.PrimOk(Hp.Cx.ds(x), k, C),
  hpa: @+bb: Bool -> @+ea: {a == Pr.T.bool(bb) : Bk.Term} -> Pr.PartialArg(Hp.Cx.ds(x), C, a)) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.pc1(), u, Me.Budget(x, st, s0), s9 => Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), H):
  +funcs = R.Funcs(extra)
  +g : Bk.Term = Bk.Term.Ref{k}
  +bg = Me.Budget(x, st, s0)
  pp.fail_elim(x, st, q, g, a, fs, Lr, cx, cy, u, f,
    Lg.Tot.with(funcs, pp.p1.pc1(), u, bg, s9 => Lg.Tot.with(funcs, Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, bg, pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H), H),
    +hrw => +ef => +enx => +hstat => +hrx => +hry => +hrq => +hH =>
      +hfix = MvC.cl.h_fix(x, u, Lr, [Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}], fs, [], hH)
      +ho = Ret.rt.tp.out_ok(x, u, Lr, [Hp.Rt{cx, 0n, g}], fs, [], cy, a, Hp.h.rts_swap(x, u, Lr, [], Hp.Rt{cx, 0n, g}, Hp.Rt{cy, 0n, a}, [], fs, [], hH))
      MvC.cl.tot_if_f(funcs, Mc.M.le(Mc.M.g(Mc.R.p()), Mc.M.c(25)), Mc.M.set(Mc.R.t2(), Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.u32()))), pp.p1.pc2(),
        u, bg, s9 => Lg.Tot.with(funcs, Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, bg, pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H), H, Cr.Cir.op.eval(Cr.Cir.Op.le_u{}, C, 25),
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(25), u, C, 25, hrp, {==}), hz1,
      MvC.cl.tot_if_f(funcs, Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_is_eq())), Mc.M.set(Mc.R.t2(), Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.c(8)))), pp.p1.pc3(),
        u, bg, s9 => Lg.Tot.with(funcs, Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, bg, pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H), H, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, C, Mc.P.byte_is_eq()),
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.byte_is_eq()), u, C, Mc.P.byte_is_eq(), hrp, {==}), hz2,
      MvC.cl.tot_if_f(funcs, Mc.M.le(Mc.M.g(Mc.R.p()), Mc.M.c(33)), Mc.M.set(Mc.R.t2(), Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.nat()))), pp.p1.pc4(),
        u, bg, s9 => Lg.Tot.with(funcs, Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, bg, pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H), H, Cr.Cir.op.eval(Cr.Cir.Op.le_u{}, C, 33),
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(33), u, C, 33, hrp, {==}), hz3,
      MvC.cl.tot_if_f(funcs, Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.name_is_eq())),
        Mc.M.set(Mc.R.t2(), Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.T.con())), Mc.M.eq(Mc.M.g(Mc.R.y()), Mc.M.c(Mc.I.nil())))),
        Mc.M.do([Mc.M.read_bool(Mc.R.y(), Mc.R.t3()), Mc.M.set(Mc.R.t2(), Mc.M.lt(Mc.M.g(Mc.R.t3()), Mc.M.c(2)))]),
        u, bg, s9 => Lg.Tot.with(funcs, Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, bg, pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H), H, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, C, Mc.P.name_is_eq()),
        MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.P.name_is_eq()), u, C, Mc.P.name_is_eq(), hrp, {==}), hz4,
      pp.seq(funcs, Mc.M.read_bool(Mc.R.y(), Mc.R.t3()), Mc.M.do([Mc.M.set(Mc.R.t2(), Mc.M.lt(Mc.M.g(Mc.R.t3()), Mc.M.c(2)))]),
        u, bg, s9 => Lg.Tot.with(funcs, Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, bg, pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H), H,
        ppb.read_bool_tot(funcs, x, u, Mc.R.y(), Mc.R.t3(), cy, a, U32.to_nat(Lg.St.next(u)), bg,
          s => Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.t2(), Mc.M.lt(Mc.M.g(Mc.R.t3()), Mc.M.c(2)))]), s, bg,
            s9 => Lg.Tot.with(funcs, Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, bg, pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H), H),
          H, pp.Fail(x, st, q, g, a, fs, Lr, cx, cy),
          hry, {==}, MvC.cl.reg_lt(x, u, Mc.R.t3(), hfix, {==}), MvC.cl.fix_img(x, u, hfix), ho,
          pp.fail_mk(x, st, q, g, a, fs, Lr, cx, cy, u, hrw, ef, enx, hstat, hrx, hry, hrq, hH),
          +s => +v => fs0 => pp.fail_set(x, st, q, g, a, fs, Lr, cx, cy, s, Mc.R.t3(), v, {==}, {==}, {==}, {==}, {==}, {==}, fs0),
          +v => +s2 => f2 => +hv => +_ => +_ => hb =>
            pp.seq_nop(funcs, Mc.M.set(Mc.R.t2(), Mc.M.lt(Mc.M.g(Mc.R.t3()), Mc.M.c(2))), s2, bg,
              s9 => Lg.Tot.with(funcs, Mc.M.do([Mc.M.when(Mc.M.g(Mc.R.t2()), pp.p1.mkapp())]), s9, bg, pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H), H,
              pp.p1_t2(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, s2, f2,
                Mc.M.lt(Mc.M.g(Mc.R.t3()), Mc.M.c(2)), U32.is_lt(v, 2),
                MvC.cl.eval_op(Cr.Cir.Op.lt_u{}, Mc.M.g(Mc.R.t3()), Mc.M.c(2), s2, v, 2, hv, {==}),
                +h => ppb.pw_b(Hp.Cx.ds(x), k, q, a, C, hlq, okp, hpa, v, hb, h))))))))))

def pp.p1p35(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.bool_and(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{35} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 35, hrp,
    +u2 => f2 => +hrp2 => +_ =>
      ppb.pc_bool(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 35, hrp2, {==}, {==}, {==}, {==}, okp, +bb => +ea => (bb, ea)))

def pp.p1p36(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, okp: Pr.Ok.bool_or(Hp.Cx.ds(x), k),
  +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u),
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{36} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  pp.p1_part(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, 36, hrp,
    +u2 => f2 => +hrp2 => +_ =>
      ppb.pc_bool(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u2, f2, 36, hrp2, {==}, {==}, {==}, {==}, okp, +bb => +ea => (bb, ea)))

# reg p = C, a literal
def pp.reg_lit(+u: Cr.Cir.State, +pv: U32, +c: U32,
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{pv} : Maybe<&2, U32>},
  +en: {U32.to_nat(pv) == U32.to_nat(c) : Nat}) -> {Lg.Reg(u, Mc.R.p()) == Some{c} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(u, Mc.R.p()), Some{pv}, Some{c}, hrp,
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, pv, c, IPr.ip.u32_to_nat_inj(pv, c, en)))

# the high half (C >= 12): the partial application
def pp.p1_hi(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +u: Cr.Cir.State,
  +hle: {Cr.Cir.eval(Mc.M.le(Mc.M.g(Mc.R.p()), Mc.M.c(11)), u) == Some{0} : Maybe<&2, U32>},
  tp: Lg.Tot.with(funcs, pp.p1.partial(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H)) ->
  Lg.Tot.with(funcs, pp.p1.top(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H):
  MvC.cl.tot_if_f(funcs, Mc.M.le(Mc.M.g(Mc.R.p()), Mc.M.c(11)), Mc.M.do([pp.p1.big(), pp.tail_stmt()]), pp.p1.partial(), u, Me.Budget(x, st, s0),
    pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H, 0, hle, {==}, tp)

def pp.p1_disp_hi(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u), +pv: U32,
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{pv} : Maybe<&2, U32>}, r: Nat,
  +en: {U32.to_nat(pv) == 20n+r : Nat}, okn: Pr.PrimOk.hi(Hp.Cx.ds(x), k, r)) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.top(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  match r:
    case 0n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 20, 11, pp.reg_lit(u, pv, 20, hrp, en), {==}),
        pp.p1p20(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 20, hrp, en)))
    case 1n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 21, 11, pp.reg_lit(u, pv, 21, hrp, en), {==}),
        pp.p1p21(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 21, hrp, en)))
    case 2n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 22, 11, pp.reg_lit(u, pv, 22, hrp, en), {==}),
        pp.p1p22(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 22, hrp, en)))
    case 3n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 23, 11, pp.reg_lit(u, pv, 23, hrp, en), {==}),
        pp.p1p23(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 23, hrp, en)))
    case 4n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 24, 11, pp.reg_lit(u, pv, 24, hrp, en), {==}),
        pp.p1p24(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 24, hrp, en)))
    case 5n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 25, 11, pp.reg_lit(u, pv, 25, hrp, en), {==}),
        pp.p1p25(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 25, hrp, en)))
    case 6n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 26, 11, pp.reg_lit(u, pv, 26, hrp, en), {==}),
        pp.p1p26(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 26, hrp, en)))
    case 7n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 27, 11, pp.reg_lit(u, pv, 27, hrp, en), {==}),
        pp.p1p27(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 27, hrp, en)))
    case 8n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 28, 11, pp.reg_lit(u, pv, 28, hrp, en), {==}),
        pp.p1p28(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 28, hrp, en)))
    case 9n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 29, 11, pp.reg_lit(u, pv, 29, hrp, en), {==}),
        pp.p1p29(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 29, hrp, en)))
    case 10n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 30, 11, pp.reg_lit(u, pv, 30, hrp, en), {==}),
        pp.p1p30(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 30, hrp, en)))
    case 11n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 31, 11, pp.reg_lit(u, pv, 31, hrp, en), {==}),
        pp.p1p31(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 31, hrp, en)))
    case 12n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 32, 11, pp.reg_lit(u, pv, 32, hrp, en), {==}),
        pp.p1p32(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 32, hrp, en)))
    case 13n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 33, 11, pp.reg_lit(u, pv, 33, hrp, en), {==}),
        pp.p1p33(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 33, hrp, en)))
    case 14n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 34, 11, pp.reg_lit(u, pv, 34, hrp, en), {==}),
        pp.p1p34(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 34, hrp, en)))
    case 15n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 35, 11, pp.reg_lit(u, pv, 35, hrp, en), {==}),
        pp.p1p35(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 35, hrp, en)))
    case 16n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 36, 11, pp.reg_lit(u, pv, 36, hrp, en), {==}),
        pp.p1p36(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 36, hrp, en)))
    case 17n+rr:
      Empty.absurd(Lg.Tot.with(R.Funcs(extra), pp.p1.top(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), okn)

def pp.p1_disp(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32}, +u: Cr.Cir.State, f: pp.Fail(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy)(u), +pv: U32,
  +hrp: {Lg.Reg(u, Mc.R.p()) == Some{pv} : Maybe<&2, U32>}, n: Nat,
  +en: {U32.to_nat(pv) == n : Nat}, okn: Pr.PrimOk.nat(Hp.Cx.ds(x), k, n)) ->
  Lg.Tot.with(R.Funcs(extra), pp.p1.top(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  match n:
    case 0n:
      Empty.absurd(Lg.Tot.with(R.Funcs(extra), pp.p1.top(), u, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H), okn)
    case 1n:
      pp.p1_lo(extra, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, ef1, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 1, 11, pp.reg_lit(u, pv, 1, hrp, en), {==}),
        pp.p1c1(R.Funcs(extra), x, st, s0, q, k, a, fs, Lr, cx, cy, iv, hlr, et, ok, hfs, hlq, okn, u, f, pp.reg_lit(u, pv, 1, hrp, en)))
    case 2n:
      pp.p1_lo(extra, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, ef1, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 2, 11, pp.reg_lit(u, pv, 2, hrp, en), {==}),
        pp.p1c2(R.Funcs(extra), x, st, s0, q, k, a, fs, Lr, cx, cy, iv, hlr, et, ok, hfs, hlq, okn, u, f, pp.reg_lit(u, pv, 2, hrp, en)))
    case 3n:
      pp.p1_lo(extra, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, ef1, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 3, 11, pp.reg_lit(u, pv, 3, hrp, en), {==}),
        pp.p1c3(R.Funcs(extra), x, st, s0, q, k, a, fs, Lr, cx, cy, iv, hlr, et, ok, hfs, hlq, okn, u, f, pp.reg_lit(u, pv, 3, hrp, en)))
    case 4n:
      pp.p1_lo(extra, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, ef1, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 4, 11, pp.reg_lit(u, pv, 4, hrp, en), {==}),
        pp.p1c4(R.Funcs(extra), x, st, s0, q, k, a, fs, Lr, cx, cy, iv, hlr, et, ok, hfs, hlq, okn, u, f, pp.reg_lit(u, pv, 4, hrp, en)))
    case 5n:
      pp.p1_lo(extra, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, ef1, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 5, 11, pp.reg_lit(u, pv, 5, hrp, en), {==}),
        pp.p1c5(R.Funcs(extra), x, st, s0, q, k, a, fs, Lr, cx, cy, iv, hlr, et, ok, hfs, hlq, okn, u, f, pp.reg_lit(u, pv, 5, hrp, en)))
    case 6n:
      pp.p1_lo(extra, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, ef1, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 6, 11, pp.reg_lit(u, pv, 6, hrp, en), {==}),
        pp.p1c6(R.Funcs(extra), x, st, s0, q, k, a, fs, Lr, cx, cy, iv, hlr, et, ok, hfs, hlq, okn, u, f, pp.reg_lit(u, pv, 6, hrp, en)))
    case 7n:
      pp.p1_lo(extra, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, ef1, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 7, 11, pp.reg_lit(u, pv, 7, hrp, en), {==}),
        pp.p1c7(R.Funcs(extra), x, st, s0, q, k, a, fs, Lr, cx, cy, iv, hlr, et, ok, hfs, hlq, okn, u, f, pp.reg_lit(u, pv, 7, hrp, en)))
    case 8n:
      pp.p1_lo(extra, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, ef1, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 8, 11, pp.reg_lit(u, pv, 8, hrp, en), {==}),
        pp.p1c8(R.Funcs(extra), x, st, s0, q, k, a, fs, Lr, cx, cy, iv, hlr, et, ok, hfs, hlq, okn, u, f, pp.reg_lit(u, pv, 8, hrp, en)))
    case 9n:
      pp.p1_lo(extra, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, ef1, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 9, 11, pp.reg_lit(u, pv, 9, hrp, en), {==}),
        pp.p1c9(R.Funcs(extra), x, st, s0, q, k, a, fs, Lr, cx, cy, iv, hlr, et, ok, hfs, hlq, okn, u, f, pp.reg_lit(u, pv, 9, hrp, en)))
    case 10n:
      pp.p1_lo(extra, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, ef1, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 10, 11, pp.reg_lit(u, pv, 10, hrp, en), {==}),
        pp.p1c10(R.Funcs(extra), x, st, s0, q, k, a, fs, Lr, cx, cy, iv, hlr, et, ok, hfs, hlq, okn, u, f, pp.reg_lit(u, pv, 10, hrp, en)))
    case 11n:
      pp.p1_lo(extra, x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, ef1, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 11, 11, pp.reg_lit(u, pv, 11, hrp, en), {==}),
        pp.p1c11(R.Funcs(extra), x, st, s0, q, k, a, fs, Lr, cx, cy, iv, hlr, et, ok, hfs, hlq, okn, u, f, pp.reg_lit(u, pv, 11, hrp, en)))
    case 12n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 12, 11, pp.reg_lit(u, pv, 12, hrp, en), {==}),
        pp.p1p12(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 12, hrp, en)))
    case 13n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 13, 11, pp.reg_lit(u, pv, 13, hrp, en), {==}),
        pp.p1p13(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 13, hrp, en)))
    case 14n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 14, 11, pp.reg_lit(u, pv, 14, hrp, en), {==}),
        pp.p1p14(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 14, hrp, en)))
    case 15n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 15, 11, pp.reg_lit(u, pv, 15, hrp, en), {==}),
        pp.p1p15(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 15, hrp, en)))
    case 16n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 16, 11, pp.reg_lit(u, pv, 16, hrp, en), {==}),
        pp.p1p16(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 16, hrp, en)))
    case 17n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 17, 11, pp.reg_lit(u, pv, 17, hrp, en), {==}),
        pp.p1p17(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 17, hrp, en)))
    case 18n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 18, 11, pp.reg_lit(u, pv, 18, hrp, en), {==}),
        pp.p1p18(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 18, hrp, en)))
    case 19n:
      pp.p1_hi(R.Funcs(extra), x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, H, u,
        MvC.cl.eval_op(Cr.Cir.Op.le_u{}, Mc.M.g(Mc.R.p()), Mc.M.c(11), u, 19, 11, pp.reg_lit(u, pv, 19, hrp, en), {==}),
        pp.p1p19(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, okn, u, f, pp.reg_lit(u, pv, 19, hrp, en)))
    case 20n+r:
      pp.p1_disp_hi(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, u, f, pv, hrp, r, en, okn)

def pp.ref_elim(t: Bk.Term, +h: {Hp.V.tag(t) == 1 : U32}, -G: Type,
  cont: @+k: List<&2, Word(8n)> -> @+e: {t == Bk.Term.Ref{k} : Bk.Term} -> G) -> G:
  match t:
    case Bk.Term.Var{_}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 0, 1, h))
    case Bk.Term.Ref{+k}: cont(k, {==})
    case Bk.Term.Ann{_, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 2, 1, h))
    case Bk.Term.Let{_, _, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 3, 1, h))
    case Bk.Term.Typ{_}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 4, 1, h))
    case Bk.Term.Min{_, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 5, 1, h))
    case Bk.Term.All{_, _, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 6, 1, h))
    case Bk.Term.Lam{_, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 7, 1, h))
    case Bk.Term.App{_, _, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 8, 1, h))
    case Bk.Term.Sig{_, _, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 9, 1, h))
    case Bk.Term.Tup{_, _, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 10, 1, h))
    case Bk.Term.Prj{_}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 11, 1, h))
    case Bk.Term.Enu{_}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 12, 1, h))
    case Bk.Term.Lab{_}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 13, 1, h))
    case Bk.Term.Mat{_, _, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 14, 1, h))
    case Bk.Term.Efq{}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 15, 1, h))
    case Bk.Term.Eql{_, _, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 16, 1, h))
    case Bk.Term.Rfl{}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 17, 1, h))
    case Bk.Term.Rwt{_, _, _}: K.bool.ff(G, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 18, 1, h))

# prim1 once x reads as Ref{k} with the prim id pv
def pp.prim1_k(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +k: List<&2, Word(8n)>, +a: Bk.Term,
  +fs: List<&2, A.AF>, +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32, -H: U32 -> Cr.Cir.State -> Type, +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +et: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s0) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool},
  +hlq: {El.Quan.live(q) == True{} : Bool}, +emk: {A.AM.move(Hp.Cx.ds(x), False{}, s0) == A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Ref{k}, a, fs) : A.AO},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Ref{k}}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +hwok: {Lg.Reg(sr, Mc.R.wok()) == Some{0} : Maybe<&2, U32>},
  +hcx: {Lg.St.is_cell(sr, cx) == True{} : Bool},
  okp: Pr.PrimOk(Hp.Cx.ds(x), k, U32.and(Hp.Fd(3n, Lg.St.cells(sr), cx), 255))) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.prim1(), sr, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H):
  +funcs = R.Funcs(extra)
  +pv = U32.and(Hp.Fd(3n, Lg.St.cells(sr), cx), 255)
  +P0 = Mc.M.and(Mc.M.f(3n, Mc.M.g(Mc.R.x())), Mc.M.c(255))
  %Equal.sym(Cr.Cir.Stmt, Mc.M.prim1(), Mc.M.do([Mc.M.set(Mc.R.p(), P0), pp.p1.top()]), pp.p1.eq()) :
    Lg.Tot.with(funcs, _, sr, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H)
  pp.set_fail(funcs, x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, Mc.R.p(), P0, Mc.M.do([pp.p1.top()]), sr, Me.Budget(x, st, s0),
    pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H, pv,
    MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.f(3n, Mc.M.g(Mc.R.x())), Mc.M.c(255), sr, Hp.Fd(3n, Lg.St.cells(sr), cx), 255,
      MvC.cl.eval_field(3n, Mc.M.g(Mc.R.x()), sr, cx, hrx, hcx), {==}),
    {==}, {==}, {==}, {==}, {==}, {==},
    pp.fail_mk(x, st, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy, sr, hwok, efr, enxr, hstatr, hrx, hry, hrq, hHr),
    +lt => f1 =>
      pp.seq_nop(funcs, pp.p1.top(), Lg.St.set(sr, Mc.R.p(), pv), Me.Budget(x, st, s0), pp.Post(x, st, s0, q, Bk.Term.Ref{k}, a, fs, Lr, cx, cy), H,
        pp.p1_disp(extra, x, st, s0, q, k, a, fs, Lr, cx, cy, H, iv, hlr, et, ok, hfs, hlq, emk, ef1, Lg.St.set(sr, Mc.R.p(), pv), f1, pv,
          MvC.cl.reg_set_eq(sr, Mc.R.p(), pv, lt), U32.to_nat(pv), {==}, okp)))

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
  +hp0: {U32.is_eq(U32.and(Hp.Fd(3n, Lg.St.cells(sr), cx), 255), 0) == False{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.prim1(), sr, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H):
  +ds = Hp.Cx.ds(x)
  +m = Lg.St.cells(sr)
  +hlq = pp.live_q(q, hq)
  pp.h_x(x, sr, Lr, cx, cy, g, a, fs, hHr,
    Lg.Tot.with(R.Funcs(extra), Mc.M.prim1(), sr, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H),
    +hcx => +eatx => +hall =>
      +etg = MvC.cl.u32_eq_ok(Hp.Tg(m, cx), Mc.T.ref(), htag)
      +etag : {Hp.V.tag(g) == 1 : U32} = Equal.trans(U32, Hp.V.tag(g), Hp.V.tag.of(Hp.Tg(m, cx)), 1,
          Equal.sym(U32, Hp.V.tag.of(Hp.Tg(m, cx)), Hp.V.tag(g), Hp.view.tag(U32.to_nat(Lg.St.next(sr)), x, m, cx, 0n, g, eatx)),
          Equal.cong(U32, U32, z => Hp.V.tag.of(z), Hp.Tg(m, cx), 1, etg))
      +hleaf = HpV.view.chk.leaf(x, m, cx, 0n, g, Hp.view.chk(U32.to_nat(Lg.St.next(sr)), x, m, cx, 0n, g, eatx))
      pp.ref_elim(g, etag,
        Lg.Tot.with(R.Funcs(extra), Mc.M.prim1(), sr, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H),
        +k => +e =>
          +hleafk : {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, cx)), Hp.Fd(2n, m, cx), Hp.Fd(3n, m, cx), 0n, Bk.Term.Ref{k}) == True{} : Bool} =
            (%e : {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, cx)), Hp.Fd(2n, m, cx), Hp.Fd(3n, m, cx), 0n, _) == True{} : Bool}; hleaf)
          +href = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, cx), Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), k)), Hp.V.ref.prim(x, Hp.Fd(3n, m, cx), k), hleafk)
          +pv = U32.and(Hp.Fd(3n, m, cx), 255)
          +refs = Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{})
          +fnd = Mc.Img.trie.find(Mc.Img.prims(ds, refs), k)
          +heq = MvC.cl.or_elim_f(U32.is_zero(pv), U32.is_eq(pv, fnd), hp0, href)
          okp = Pr.prims.body_ok(ds, refs, k, pv, Equal.sym(U32, pv, fnd, MvC.cl.u32_eq_ok(pv, fnd, heq)), hp0)
          +etk : {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Ref{k}, a}) : Bk.Term} =
            (%e : {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, _, a}) : Bk.Term}; eterm)
          +emk : {A.AM.move(ds, False{}, s0) == A.AM.redex(ds, q, Bk.Term.Ref{k}, a, fs) : A.AO} =
            (%e : {A.AM.move(ds, False{}, s0) == A.AM.redex(ds, q, _, a, fs) : A.AO}; emove0)
          +hHk : {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Ref{k}}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} =
            (%e : {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, _}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}; hHr)
          %Equal.sym(Bk.Term, g, Bk.Term.Ref{k}, e) :
            Lg.Tot.with(R.Funcs(extra), Mc.M.prim1(), sr, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, _, a, fs, Lr, cx, cy), H)
          pp.prim1_k(extra, x, st, s0, q, k, a, fs, sr, Lr, cx, cy, H, iv, hlr, etk, ok, hfs, hlq, emk,
            ef1, efr, enxr, hstatr, hrx, hry, hrq, hHk, hwok, hcx, okp)))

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
  +hp12: {U32.is_le(12, U32.and(Hp.Fd(3n, Lg.St.cells(sr), Hp.Fd(2n, Lg.St.cells(sr), cx)), 255)) == True{} : Bool},
  +hfs: {A.AFs.ok(Hp.Cx.ds(x), fs) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.prim2(), sr, Me.Budget(x, st, s0), pp.Post(x, st, s0, q, g, a, fs, Lr, cx, cy), H):
  ?TODO
