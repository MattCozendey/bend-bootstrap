# compiler: M.call for a BAILOUT (a copy of cl.call_spec's chain, generalized)
# ===========================================================================
#
# cl.call_spec's chain (moves/call.bend), with done = nop and no roots left,
# where the high water starts at a free state sh, the live cells are a free
# bound N, and the budget b is any bound of the bytes of its cells. Used by
# M.redex's BAILOUT arm (moves/call_redex.bend), after it rebuilds the
# arguments.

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

# the post: MInv at o, Next.memc at cap2, wok kept
def cb.Q(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +cap2: Nat, +wv: U32, o: A.AO) -> Cr.Cir.State -> Type:
  y => {Mv.Next.is(x, o, y) && Mv.Next.memc(x, st, s0, cap2, y) && I.Mb.is(Lg.Reg(y, Mc.R.wok()), wv) == True{} : Bool}

# cl.call_leaf_scr without wok
def cb.scr() -> List<&2, Nat>:
  [Mc.R.free(), Mc.R.dx(), Mc.R.dr(), Mc.R.aq(), Mc.R.am(), Mc.R.fl(), Mc.R.dk(), Mc.R.wt(), Mc.R.wenv(), Mc.R.wargs(),
   Mc.R.wa(), Mc.R.wx(), Mc.R.wq(), Mc.R.wn(), Mc.R.wres(), Mc.R.wb(), Mc.R.wh(), Mc.R.t1(), Mc.R.t2(),
   Mc.R.cenv(), Mc.R.clen(), Mc.R.n(), Mc.R.cs(), Mc.R.csrc(), Mc.R.cd(), Mc.R.ck(), Mc.R.cnew(), Mc.R.cj(), Mc.R.croot(),
   Mc.R.cm(), Mc.R.fr(), Mc.R.sp()]

def cb.bytes_le(+x: Hp.Cx, +k: Nat, +K: Nat, +b: Nat, hk: N.Le(k, K),
  +hb: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), K), b) == True{} : Bool}) ->
  {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), k), b) == True{} : Bool}:
  +fi = U32.to_nat(Hp.Cx.fi(x))
  MvC.cl.le_trans(I.Cells.bytes(Hp.Cx.fi(x), k), I.Cells.bytes(Hp.Cx.fi(x), K), b,
    MvC.cl.fromT(Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), k), I.Cells.bytes(Hp.Cx.fi(x), K)),
      N.mul_mono_r(16n, Nat.add(fi, k), Nat.add(fi, K), N.add_mono(fi, fi, k, K, N.le_refl(fi), hk))), hb)

def cb.tot_nop_seq(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  tc: Lg.Tot.with(funcs, c, st, b, Q, H)) -> Lg.Tot.with(funcs, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.nop{}, c}, st, b, Q, H):
  Lg.tot.seq.go(funcs, False{}, Cr.Cir.Stmt.nop{}, c, st, b, Q, H,
    MvC.cl.tot_nop(funcs, st, b, y => Lg.Tot.with(funcs, c, y, b, Q, H), H, tc))

def cb.hw_to_memc(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +s: A.AS, +k: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef2: {Lg.St.first(st2) == Lg.St.first(st) : U32},
  +hhw: {R.Hw(st, st2, Hp.Cx.fi(x), k) == True{} : Bool},
  +hstat: {Nat.is_le(Me.Stat(st2), Me.Stat(st)) == True{} : Bool}) ->
  {Mv.Next.memc(x, st, s, k, st2) == True{} : Bool}:
  +fi = U32.to_nat(Hp.Cx.fi(x))
  +n0 = U32.to_nat(Lg.St.next(st))
  +n2 = U32.to_nat(Lg.St.next(st2))
  +nd = Me.Need(Hp.Cx.ds(x), st, s)
  +h1 = MvC.cl.le_sub_mono(fi, n2, Nat.max(n0, Nat.add(fi, k)), hhw)
  +e1 = Equal.trans(Nat, Nat.sub(Nat.max(n0, Nat.add(fi, k)), fi),
    Nat.max(Nat.sub(n0, fi), Nat.sub(Nat.add(fi, k), fi)), Nat.max(Nat.sub(n0, fi), k),
    MvC.cl.sub_max(fi, n0, Nat.add(fi, k)),
    Equal.cong(Nat, Nat, z => Nat.max(Nat.sub(n0, fi), z), Nat.sub(Nat.add(fi, k), fi), k, MvC.cl.sub_add_cancel(fi, k)))
  +h2 = MvC.cl.le_trans(Nat.sub(n2, fi), Nat.max(Nat.sub(n0, fi), k), Nat.max(Nat.max(Nat.sub(n0, fi), nd), k),
    (%e1 : {Nat.is_le(Nat.sub(n2, fi), _) == True{} : Bool}; h1),
    MvC.cl.max_mono(Nat.sub(n0, fi), k, Nat.max(Nat.sub(n0, fi), nd), k, MvC.cl.le_max_l(Nat.sub(n0, fi), nd), MvC.cl.le_refl(k)))
  +h3 = {(%ef1 : {Nat.is_le(Nat.sub(n2, U32.to_nat(_)), Nat.max(Nat.max(Nat.sub(n0, U32.to_nat(_)), nd), k)) == True{} : Bool}; h2) :
    {Nat.is_le(Nat.sub(n2, U32.to_nat(Lg.St.first(st))), Nat.max(Nat.max(Me.Mem.cells(st), nd), k)) == True{} : Bool}}
  +h4 = {(%Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), ef2) :
    {Nat.is_le(Nat.sub(n2, U32.to_nat(_)), Nat.max(Nat.max(Me.Mem.cells(st), nd), k)) == True{} : Bool}; h3) :
    {Nat.is_le(Me.Mem.cells(st2), Nat.max(Nat.max(Me.Mem.cells(st), nd), k)) == True{} : Bool}}
  K.bool.and_i(Nat.is_le(Me.Stat(st2), Me.Stat(st)), Nat.is_le(Me.Mem.cells(st2), Nat.max(Nat.max(Me.Mem.cells(st), nd), k)), hstat, h4)

def cb.fin_next(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +st2: Cr.Cir.State, +L2: List<&2, U32>,
  +ft: Bk.Term, +fs: List<&2, A.AF>, +cf: U32, +cap2: Nat, +wv: U32,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef2: {Lg.St.first(st2) == Lg.St.first(st) : U32},
  +hhw: {R.Hw(st, st2, Hp.Cx.fi(x), cap2) == True{} : Bool},
  +hstat: {Nat.is_le(Me.Stat(st2), Me.Stat(st)) == True{} : Bool},
  +hmod: {Lg.Reg(st2, Mc.R.mode()) == Some{0} : Maybe<&2, U32>},
  +hfoc: {Lg.Reg(st2, Mc.R.focus()) == Some{cf} : Maybe<&2, U32>},
  +hwok: {Lg.Reg(st2, Mc.R.wok()) == Some{wv} : Maybe<&2, U32>},
  +hH: {Hp.H(x, st2, L2, [Hp.Rt{cf, 0n, ft}], fs, []) == True{} : Bool}) ->
  cb.Q(x, st, s0, cap2, wv, A.AO.next{A.AS{False{}, ft, fs}})(st2):
  +hmod_ok = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.mode()), Some{0}, hmod) :
    {I.Mb.is(_, 0) == True{} : Bool}; MvC.cl.u32_eq_refl(0)) : {R.MInv.mode(st2, False{}) == True{} : Bool}}
  +efoc = MvC.cl.reg_val(st2, Mc.R.focus(), cf, hfoc)
  +hH_live = {(%Equal.sym(U32, Lg.St.reg(st2, Mc.R.focus()), cf, efoc) :
    {Hp.H(x, st2, Hp.V.Live(st2), [Hp.Rt{_, 0n, ft}], fs, []) == True{} : Bool};
    Hp.h.live(x, st2, L2, [Hp.Rt{cf, 0n, ft}], fs, [], hH)) :
    {Hp.H(x, st2, Hp.V.Live(st2), [Hp.Rt{Lg.St.reg(st2, Mc.R.focus()), 0n, ft}], fs, []) == True{} : Bool}}
  +hminv = {K.bool.and_i(R.MInv.mode(st2, False{}), Hp.H(x, st2, Hp.V.Live(st2), [Hp.Rt{Lg.St.reg(st2, Mc.R.focus()), 0n, ft}], fs, []), hmod_ok, hH_live) :
    {R.MInv(x, st2, A.AS{False{}, ft, fs}) == True{} : Bool}}
  +hmem = cb.hw_to_memc(x, st, st2, s0, cap2, ef1, ef2, hhw, hstat)
  +hwk = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.wok()), Some{wv}, hwok) : {I.Mb.is(_, wv) == True{} : Bool}; MvC.cl.u32_eq_refl(wv)) :
    {I.Mb.is(Lg.Reg(st2, Mc.R.wok()), wv) == True{} : Bool}}
  K.bool.and_i(R.MInv(x, st2, A.AS{False{}, ft, fs}) && Mv.Next.memc(x, st, s0, cap2, st2), I.Mb.is(Lg.Reg(st2, Mc.R.wok()), wv),
    K.bool.and_i(R.MInv(x, st2, A.AS{False{}, ft, fs}), Mv.Next.memc(x, st, s0, cap2, st2), hminv, hmem), hwk)

# cl.finish_focus_mode0, to cb.Q
def cb.finish(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +sc: Cr.Cir.State, +Lc: List<&2, U32>,
  +cn: U32, +ft: Bk.Term, +fs: List<&2, A.AF>, +b: Nat, +cap2: Nat, +wv: U32,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efc: {Lg.St.first(sc) == Lg.St.first(st) : U32},
  +hhw: {R.Hw(st, sc, Hp.Cx.fi(x), cap2) == True{} : Bool},
  +hstat: {Nat.is_le(Me.Stat(sc), Me.Stat(st)) == True{} : Bool},
  +hrn: {Lg.Reg(sc, Mc.R.n()) == Some{cn} : Maybe<&2, U32>},
  +hwok: {Lg.Reg(sc, Mc.R.wok()) == Some{wv} : Maybe<&2, U32>},
  +hH: {Hp.H(x, sc, Lc, [Hp.Rt{cn, 0n, ft}], fs, []) == True{} : Bool}) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    sc, b, cb.Q(x, st, s0, cap2, wv, A.AO.next{A.AS{False{}, ft, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, ft, fs}})):
  +o = {A.AO.next{A.AS{False{}, ft, fs}} : A.AO}
  +hfix = MvC.cl.h_fix(x, sc, Lc, [Hp.Rt{cn, 0n, ft}], fs, [], hH)
  +hn = MvC.cl.fix_nregs(x, sc, hfix)
  +lt_f = MvC.cl.reg_lt(x, sc, Mc.R.focus(), hfix, {==})
  +s1 = Lg.St.set(sc, Mc.R.focus(), cn)
  +hn1 = Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(sc), Mc.Mach.regs(), Lg.nregs.set(sc, Mc.R.focus(), cn), hn)
  +lt_m1 = {(%Equal.sym(Nat, Lg.St.nregs(s1), Mc.Mach.regs(), hn1) : {Nat.is_lt(Mc.R.mode(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.mode(), Lg.St.nregs(s1)) == True{} : Bool}}
  +s2 = Lg.St.set(s1, Mc.R.mode(), 0)
  +hH2 = Hp.h.set(x, s1, Lc, [Hp.Rt{cn, 0n, ft}], fs, [], Mc.R.mode(), 0,
    Hp.h.set(x, sc, Lc, [Hp.Rt{cn, 0n, ft}], fs, [], Mc.R.focus(), cn, hH, {==}), {==})
  +hfoc2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.focus()), Lg.Reg(s1, Mc.R.focus()), Some{cn},
    MvC.cl.reg_set_ne(s1, Mc.R.mode(), 0, Mc.R.focus(), lt_m1, {==}), MvC.cl.reg_set_eq(sc, Mc.R.focus(), cn, lt_f))
  +hmod2 = MvC.cl.reg_set_eq(s1, Mc.R.mode(), 0, lt_m1)
  +hwok2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.wok()), Lg.Reg(s1, Mc.R.wok()), Some{wv},
    MvC.cl.reg_set_ne(s1, Mc.R.mode(), 0, Mc.R.wok(), lt_m1, {==}),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.wok()), Lg.Reg(sc, Mc.R.wok()), Some{wv},
      MvC.cl.reg_set_ne(sc, Mc.R.focus(), cn, Mc.R.wok(), lt_f, {==}), hwok))
  +ef2 = Equal.trans(U32, Lg.St.first(s2), Lg.St.first(s1), Lg.St.first(st),
    MvC.cl.st_first_set(s1, Mc.R.mode(), 0), Equal.trans(U32, Lg.St.first(s1), Lg.St.first(sc), Lg.St.first(st), MvC.cl.st_first_set(sc, Mc.R.focus(), cn), efc))
  +enx2 = Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(sc),
    Lg.next.set(s1, Mc.R.mode(), 0), Lg.next.set(sc, Mc.R.focus(), cn))
  +hhw2 = {(%Equal.sym(U32, Lg.St.next(s2), Lg.St.next(sc), enx2) :
    {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), cap2))) == True{} : Bool}; hhw) :
    {R.Hw(st, s2, Hp.Cx.fi(x), cap2) == True{} : Bool}}
  +estat2 = Equal.trans(Nat, Me.Stat(s2), Me.Stat(s1), Me.Stat(sc),
    MvC.cl.st_stat_set(s1, Mc.R.mode(), 0), MvC.cl.st_stat_set(sc, Mc.R.focus(), cn))
  +hstat2 = {(%Equal.sym(Nat, Me.Stat(s2), Me.Stat(sc), estat2) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstat) :
    {Nat.is_le(Me.Stat(s2), Me.Stat(st)) == True{} : Bool}}
  MvC.cl.tot_seq_set(funcs, Mc.R.focus(), Mc.M.g(Mc.R.n()), Mc.M.do([Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    sc, b, cb.Q(x, st, s0, cap2, wv, o), Mv.Halt(o), cn, hrn, lt_f,
    MvC.cl.tot_set1(funcs, Mc.R.mode(), Mc.M.c(0), s1, b, cb.Q(x, st, s0, cap2, wv, o), Mv.Halt(o), 0, {==}, lt_m1,
      cb.fin_next(x, st, s0, s2, Lc, ft, fs, cn, cap2, wv, ef1, ef2, hhw2, hstat2, hmod2, hfoc2, hwok2, hH2)))

def cb.leaf_after_frames(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +sh: Cr.Cir.State, +N: Nat, +b: Nat, +cap2: Nat, +wv: U32, +sc: Cr.Cir.State, +s5: Cr.Cir.State,
  +L5: List<&2, U32>, +fs: List<&2, A.AF>, +u: Bk.Term, +e: List<&2, A.Ag>, +ys: List<&2, A.Ag>,
  +cn: U32, +cwenv: U32, +extra_sz: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hhw0: {R.Hw(st, sh, Hp.Cx.fi(x), cap2) == True{} : Bool},
  +hK: {Nat.is_le(Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x)))))), cap2) == True{} : Bool},
  +hbud: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x))))))), b) == True{} : Bool},
  +hwok: {Lg.Reg(sc, Mc.R.wok()) == Some{wv} : Maybe<&2, U32>},
  +ef5: {Lg.St.first(s5) == Lg.St.first(st) : U32},
  +hhw5: {R.Hw(sh, s5, Hp.Cx.fi(x), Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x))))))) == True{} : Bool},
  +hstat5: {Nat.is_le(Me.Stat(s5), Me.Stat(st)) == True{} : Bool},
  +hsame5: {R.Same(sc, s5, cb.scr()) == True{} : Bool},
  +hrn5: {Lg.Reg(s5, Mc.R.n()) == Some{cn} : Maybe<&2, U32>},
  +hrwe5: {Lg.Reg(s5, Mc.R.wenv()) == Some{cwenv} : Maybe<&2, U32>},
  +hH5: {Hp.H(x, s5, L5, Con{Hp.Rt{cn, 0n, A.AM.copy(u, e)}, []}, A.AM.frames(ys, fs), [Hp.Ch{cwenv, e}]) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.release.all(Mc.R.wenv()), Cr.Cir.Stmt.seq{Cr.Cir.Stmt.nop{},
      Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.mode(), Mc.M.c(0)), Cr.Cir.Stmt.nop{}}}}},
    s5, b,
    cb.Q(x, st, s0, cap2, wv, A.AO.next{A.AS{False{}, A.AM.copy(u, e), A.AM.frames(ys, fs)}}),
    Mv.Halt(A.AO.next{A.AS{False{}, A.AM.copy(u, e), A.AM.frames(ys, fs)}})):
  +bud = b
  +fs_end = A.AM.frames(ys, fs)
  +t_end = A.AM.copy(u, e)
  +o = {A.AO.next{A.AS{False{}, t_end, fs_end}} : A.AO}
  +Kpk = Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x))))))
  trel = R.release_all.spec(extra, x, s5, L5, Con{Hp.Rt{cn, 0n, t_end}, []}, fs_end, [], Mc.R.wenv(), cwenv, e, hH5, hrwe5)
  MvC.cl.tot_bind_ex(R.Funcs(extra), Mc.M.release.all(Mc.R.wenv()),
    Cr.Cir.Stmt.seq{Cr.Cir.Stmt.nop{}, Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.mode(), Mc.M.c(0)), Cr.Cir.Stmt.nop{}}}},
    s5, 0n, bud,
    s6 => L6 => {Hp.H(x, s6, L6, Con{Hp.Rt{cn, 0n, t_end}, []}, fs_end, []) &&
      R.Kept(s5, s6, L6, []) && R.Shrunk(L6, L5) &&
      U32.is_eq(Lg.St.next(s6), Lg.St.next(s5)) && Nat.is_le(Me.Stat(s6), Me.Stat(s5)) == True{} : Bool},
    cb.Q(x, st, s0, cap2, wv, o), Mv.Halt(o), MvC.cl.le_zero(bud), trel,
    +s6 => +L6 => +hq6 =>
      +p1 = Hp.H(x, s6, L6, Con{Hp.Rt{cn, 0n, t_end}, []}, fs_end, [])
      +p3 = R.Kept(s5, s6, L6, [])
      +p4 = R.Shrunk(L6, L5)
      +p5 = U32.is_eq(Lg.St.next(s6), Lg.St.next(s5))
      +p6 = Nat.is_le(Me.Stat(s6), Me.Stat(s5))
      +h15 = K.bool.and_l(p1 && p3 && p4 && p5, p6, hq6)
      +h6 = K.bool.and_r(p1 && p3 && p4 && p5, p6, hq6)
      +h14 = K.bool.and_l(p1 && p3 && p4, p5, h15)
      +h5 = K.bool.and_r(p1 && p3 && p4, p5, h15)
      +h13 = K.bool.and_l(p1 && p3, p4, h14)
      +h12 = K.bool.and_l(p1, p3, h13)
      +h3 = K.bool.and_r(p1, p3, h13)
      +hH6 = h12
      +hsame6_5 = K.bool.and_r(Hp.Agree(L6, Lg.St.cells(s5), Lg.St.cells(s6)), R.Same(s5, s6, []), h3)
      +hsame6 = MvC.cl.same_trans(sc, s5, s6, cb.scr(), hsame5, MvC.cl.same_sub(s5, s6, [], cb.scr(), hsame6_5, {==}))
      +hrn6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.n()), Lg.Reg(s5, Mc.R.n()), Some{cn},
        MvC.cl.same_reg(s5, s6, [], Mc.R.n(), hsame6_5, {==}), hrn5)
      +ef6 = Equal.trans(U32, Lg.St.first(s6), Lg.St.first(s5), Lg.St.first(st), MvC.cl.same_first(s5, s6, [], hsame6_5), ef5)
      +hhw6 = MvC.cl.hw_trans(sh, s5, s6, Hp.Cx.fi(x), Kpk, Kpk, Kpk, hhw5,
        MvC.cl.hw_of_eq_next(s5, s6, Hp.Cx.fi(x), Kpk, MvC.cl.u32_eq_ok(Lg.St.next(s6), Lg.St.next(s5), h5)), MvC.cl.le_refl(Kpk), MvC.cl.le_refl(Kpk))
      +hstat6 = MvC.cl.le_trans(Me.Stat(s6), Me.Stat(s5), Me.Stat(st), h6, hstat5)
      +hwok6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.wok()), Lg.Reg(sc, Mc.R.wok()), Some{wv},
        MvC.cl.same_reg(sc, s6, cb.scr(), Mc.R.wok(), hsame6, {==}), hwok)
      +hhw6s = MvC.cl.hw_trans(st, sh, s6, Hp.Cx.fi(x), cap2, Kpk, cap2, hhw0, hhw6, MvC.cl.le_refl(cap2), hK)
      cb.tot_nop_seq(R.Funcs(extra),
        Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.mode(), Mc.M.c(0)), Cr.Cir.Stmt.nop{}}},
        s6, bud, cb.Q(x, st, s0, cap2, wv, o), Mv.Halt(o),
        cb.finish(R.Funcs(extra), x, st, s0, s6, L6, cn, t_end, fs_end, b, cap2, wv, ef1, ef6, hhw6s, hstat6, hrn6, hwok6, hH6)))

def cb.leaf_after_copy(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +sh: Cr.Cir.State, +N: Nat, +b: Nat, +cap2: Nat, +wv: U32, +sc: Cr.Cir.State, +s3: Cr.Cir.State,
  +L3: List<&2, U32>, +fs: List<&2, A.AF>, +u: Bk.Term, +e: List<&2, A.Ag>, +ys: List<&2, A.Ag>,
  +cn: U32, +cwenv: U32, +cwargs: U32, +extra_sz: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hhw0: {R.Hw(st, sh, Hp.Cx.fi(x), cap2) == True{} : Bool},
  +hK: {Nat.is_le(Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x)))))), cap2) == True{} : Bool},
  +hbud: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x))))))), b) == True{} : Bool},
  +hwok: {Lg.Reg(sc, Mc.R.wok()) == Some{wv} : Maybe<&2, U32>},
  +ef3: {Lg.St.first(s3) == Lg.St.first(st) : U32},
  +hl3: N.Le(List.length(&2, U32, L3), Nat.add(N, Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x)))))),
  +hhw3: {R.Hw(sh, s3, Hp.Cx.fi(x), Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x))))))) == True{} : Bool},
  +hstat3: {Nat.is_le(Me.Stat(s3), Me.Stat(st)) == True{} : Bool},
  +hsame3: {R.Same(sc, s3, cb.scr()) == True{} : Bool},
  +hrn3: {Lg.Reg(s3, Mc.R.n()) == Some{cn} : Maybe<&2, U32>},
  +hrwe3: {Lg.Reg(s3, Mc.R.wenv()) == Some{cwenv} : Maybe<&2, U32>},
  +hrwa3: {Lg.Reg(s3, Mc.R.wargs()) == Some{cwargs} : Maybe<&2, U32>},
  +hH3: {Hp.H(x, s3, L3, Con{Hp.Rt{cn, 0n, A.AM.copy(u, e)}, []}, fs, [Hp.Ch{cwenv, e}, Hp.Ch{cwargs, ys}]) == True{} : Bool},
  hdone: @+sd: Cr.Cir.State -> @+Ld: List<&2, U32> ->
    @+hHd: {Hp.H(x, sd, Ld, Con{Hp.Rt{cn, 0n, A.AM.copy(u, e)}, []}, A.AM.frames(ys, fs), []) == True{} : Bool} ->
    @+hrnd: {Lg.Reg(sd, Mc.R.n()) == Some{cn} : Maybe<&2, U32>} ->
    @+hsamed: {R.Same(sc, sd, cb.scr()) == True{} : Bool} ->
    Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.nop{}, sd, 0n,
      st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, [Hp.Rt{cn, 0n, A.AM.copy(u, e)}], A.AM.frames(ys, fs), []) &&
        I.Mb.is(Lg.Reg(st2, Mc.R.n()), cn) && U32.is_eq(Lg.St.first(st2), Lg.St.first(sd)) &&
        U32.is_eq(Lg.St.next(st2), Lg.St.next(sd)) && Nat.is_le(Me.Stat(st2), Me.Stat(sd)) == True{} : Bool}, Lg.No)) ->
  Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.c(0)),
      Cr.Cir.Stmt.seq{MvC.cl.call_rev_stmt(),
        Cr.Cir.Stmt.seq{Mv.Call.frames(),
          Cr.Cir.Stmt.seq{Mc.M.release.all(Mc.R.wenv()),
            Cr.Cir.Stmt.seq{Cr.Cir.Stmt.nop{}, Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.mode(), Mc.M.c(0)), Cr.Cir.Stmt.nop{}}}}}}}},
    s3, b,
    cb.Q(x, st, s0, cap2, wv, A.AO.next{A.AS{False{}, A.AM.copy(u, e), A.AM.frames(ys, fs)}}),
    Mv.Halt(A.AO.next{A.AS{False{}, A.AM.copy(u, e), A.AM.frames(ys, fs)}})):
  +bud = b
  +t_end = A.AM.copy(u, e)
  +fs_end = A.AM.frames(ys, fs)
  +o = {A.AO.next{A.AS{False{}, t_end, fs_end}} : A.AO}
  +Kpk = Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x))))))
  +hK_need = MvC.cl.live_plus_need(x, st, s0, 1n, extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x))), iv,
    N.toLe(1n, 16n, {==}), hsz, N.le_refl(Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x)))))
  +hfix3 = MvC.cl.h_fix(x, s3, L3, Con{Hp.Rt{cn, 0n, t_end}, []}, fs, [Hp.Ch{cwenv, e}, Hp.Ch{cwargs, ys}], hH3)
  +lt_wh = MvC.cl.reg_lt(x, s3, Mc.R.wh(), hfix3, {==})
  +s3b = Lg.St.set(s3, Mc.R.wh(), 0)
  +hH3b0 = Hp.h.set(x, s3, L3, Con{Hp.Rt{cn, 0n, t_end}, []}, fs, [Hp.Ch{cwenv, e}, Hp.Ch{cwargs, ys}], Mc.R.wh(), 0, hH3, {==})
  # Rearrange chains: [Ch{cwenv, e}, Ch{cwargs, ys}] -> [Ch{0, []}, Ch{cwenv, e}, Ch{cwargs, ys}] -> [Ch{cwargs, ys}, Ch{0, []}, Ch{cwenv, e}]
  +hH3b1 = Hp.h.chs_swap(x, s3b, L3, Con{Hp.Rt{cn, 0n, t_end}, []}, fs, [], Hp.Ch{0, []}, Hp.Ch{cwenv, e}, [Hp.Ch{cwargs, ys}], hH3b0)
  +hH3b2 = Hp.h.chs_swap(x, s3b, L3, Con{Hp.Rt{cn, 0n, t_end}, []}, fs, [Hp.Ch{cwenv, e}], Hp.Ch{0, []}, Hp.Ch{cwargs, ys}, [], hH3b1)
  +hH3b3 = Hp.h.chs_swap(x, s3b, L3, Con{Hp.Rt{cn, 0n, t_end}, []}, fs, [], Hp.Ch{cwenv, e}, Hp.Ch{cwargs, ys}, [Hp.Ch{0, []}], hH3b2)
  +hH3b = Hp.h.chs_swap(x, s3b, L3, Con{Hp.Rt{cn, 0n, t_end}, []}, fs, [Hp.Ch{cwargs, ys}], Hp.Ch{cwenv, e}, Hp.Ch{0, []}, [], hH3b3)
  +hrwh3b = MvC.cl.reg_set_eq(s3, Mc.R.wh(), 0, lt_wh)
  +hrwa3b = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3b, Mc.R.wargs()), Lg.Reg(s3, Mc.R.wargs()), Some{cwargs}, MvC.cl.reg_set_ne(s3, Mc.R.wh(), 0, Mc.R.wargs(), lt_wh, {==}), hrwa3)
  +hrwe3b = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3b, Mc.R.wenv()), Lg.Reg(s3, Mc.R.wenv()), Some{cwenv}, MvC.cl.reg_set_ne(s3, Mc.R.wh(), 0, Mc.R.wenv(), lt_wh, {==}), hrwe3)
  +hrn3b = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3b, Mc.R.n()), Lg.Reg(s3, Mc.R.n()), Some{cn}, MvC.cl.reg_set_ne(s3, Mc.R.wh(), 0, Mc.R.n(), lt_wh, {==}), hrn3)
  +ef3b = Equal.trans(U32, Lg.St.first(s3b), Lg.St.first(s3), Lg.St.first(st), MvC.cl.st_first_set(s3, Mc.R.wh(), 0), ef3)
  +hhw3b = MvC.cl.hw_trans(sh, s3, s3b, Hp.Cx.fi(x), Kpk, Kpk, Kpk, hhw3, MvC.cl.hw_of_eq_next(s3, s3b, Hp.Cx.fi(x), Kpk, Lg.next.set(s3, Mc.R.wh(), 0)), MvC.cl.le_refl(Kpk), MvC.cl.le_refl(Kpk))
  +hstat3b = {(%Equal.sym(Nat, Me.Stat(s3b), Me.Stat(s3), MvC.cl.st_stat_set(s3, Mc.R.wh(), 0)) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstat3) : {Nat.is_le(Me.Stat(s3b), Me.Stat(st)) == True{} : Bool}}
  +hsame3b = MvC.cl.same_trans(sc, s3, s3b, cb.scr(), hsame3, MvC.cl.same_set(s3, Mc.R.wh(), 0, cb.scr(), {==}))
  +ys_rev = List.reverse.go(&2, A.Ag, ys, [])
  trev = MvC.cl.call_rev_go(extra, ys, [], x, s3b, L3, Con{Hp.Rt{cn, 0n, t_end}, []}, fs, [Hp.Ch{cwenv, e}], cwargs, 0, hH3b, hrwa3b, hrwh3b)
  +hL3_1_le = {(%Equal.sym(Nat, Nat.add(N, 1n+Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x))))),
      1n+Nat.add(N, Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x))))),
      MvC.cl.add_succ_r(N, Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x)))))) : N.Le(1n+List.length(&2, U32, L3), _);
    hl3) :
    N.Le(1n+List.length(&2, U32, L3), Kpk)}
  +hbud_fr = MvC.cl.bytes_le_budget(x, st, s0, 1n+List.length(&2, U32, L3), N.le_trans(1n+List.length(&2, U32, L3), Kpk, Me.Need(Hp.Cx.ds(x), st, s0), hL3_1_le, hK_need))
  MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.wh(), Mc.M.c(0),
    Cr.Cir.Stmt.seq{MvC.cl.call_rev_stmt(),
      Cr.Cir.Stmt.seq{Mv.Call.frames(),
        Cr.Cir.Stmt.seq{Mc.M.release.all(Mc.R.wenv()),
          Cr.Cir.Stmt.seq{Cr.Cir.Stmt.nop{}, Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.mode(), Mc.M.c(0)), Cr.Cir.Stmt.nop{}}}}}}},
    s3, bud, cb.Q(x, st, s0, cap2, wv, o), Mv.Halt(o), 0, {==}, lt_wh,
    MvC.cl.tot_bind_ex_u(R.Funcs(extra), MvC.cl.call_rev_stmt(),
      Cr.Cir.Stmt.seq{Mv.Call.frames(),
        Cr.Cir.Stmt.seq{Mc.M.release.all(Mc.R.wenv()),
          Cr.Cir.Stmt.seq{Cr.Cir.Stmt.nop{}, Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.mode(), Mc.M.c(0)), Cr.Cir.Stmt.nop{}}}}}},
      s3b, 0n, bud,
      s4 => wh4 => {Hp.H(x, s4, L3, Con{Hp.Rt{cn, 0n, t_end}, []}, fs, [Hp.Ch{wh4, ys_rev}, Hp.Ch{cwenv, e}]) &&
        I.Mb.is(Lg.Reg(s4, Mc.R.wh()), wh4) && R.Same(s3b, s4, MvC.cl.call_rev_scr()) &&
        U32.is_eq(Lg.St.next(s4), Lg.St.next(s3b)) && Nat.is_le(Me.Stat(s4), Me.Stat(s3b)) == True{} : Bool},
      cb.Q(x, st, s0, cap2, wv, o), Mv.Halt(o), MvC.cl.le_zero(bud), trev,
      +s4 => +wh4 => +hq4 =>
        +p1 = Hp.H(x, s4, L3, Con{Hp.Rt{cn, 0n, t_end}, []}, fs, [Hp.Ch{wh4, ys_rev}, Hp.Ch{cwenv, e}])
        +p2 = I.Mb.is(Lg.Reg(s4, Mc.R.wh()), wh4)
        +p3 = R.Same(s3b, s4, MvC.cl.call_rev_scr())
        +p4 = U32.is_eq(Lg.St.next(s4), Lg.St.next(s3b))
        +p5 = Nat.is_le(Me.Stat(s4), Me.Stat(s3b))
        +h14 = K.bool.and_l(p1 && p2 && p3 && p4, p5, hq4)
        +h5 = K.bool.and_r(p1 && p2 && p3 && p4, p5, hq4)
        +h13 = K.bool.and_l(p1 && p2 && p3, p4, h14)
        +h4 = K.bool.and_r(p1 && p2 && p3, p4, h14)
        +h12 = K.bool.and_l(p1 && p2, p3, h13)
        +h3 = K.bool.and_r(p1 && p2, p3, h13)
        +hH4 = K.bool.and_l(p1, p2, h12)
        +hrwh4 = MvC.cl.reg_of_mb(s4, Mc.R.wh(), wh4, K.bool.and_r(p1, p2, h12))
        +hrn4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.n()), Lg.Reg(s3b, Mc.R.n()), Some{cn}, MvC.cl.same_reg(s3b, s4, MvC.cl.call_rev_scr(), Mc.R.n(), h3, {==}), hrn3b)
        +hrwe4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wenv()), Lg.Reg(s3b, Mc.R.wenv()), Some{cwenv}, MvC.cl.same_reg(s3b, s4, MvC.cl.call_rev_scr(), Mc.R.wenv(), h3, {==}), hrwe3b)
        +ef4 = Equal.trans(U32, Lg.St.first(s4), Lg.St.first(s3b), Lg.St.first(st), MvC.cl.same_first(s3b, s4, MvC.cl.call_rev_scr(), h3), ef3b)
        +hhw4 = MvC.cl.hw_trans(sh, s3b, s4, Hp.Cx.fi(x), Kpk, Kpk, Kpk, hhw3b,
          MvC.cl.hw_of_eq_next(s3b, s4, Hp.Cx.fi(x), Kpk, MvC.cl.u32_eq_ok(Lg.St.next(s4), Lg.St.next(s3b), h4)), MvC.cl.le_refl(Kpk), MvC.cl.le_refl(Kpk))
        +hstat4 = MvC.cl.le_trans(Me.Stat(s4), Me.Stat(s3b), Me.Stat(st), h5, hstat3b)
        +hsame4 = MvC.cl.same_trans(sc, s3b, s4, cb.scr(), hsame3b, MvC.cl.same_sub(s3b, s4, MvC.cl.call_rev_scr(), cb.scr(), h3, {==}))
        tfr = Mv.call.frames(R.Funcs(extra), x, s4, L3, Con{Hp.Rt{cn, 0n, t_end}, []}, fs, [Hp.Ch{cwenv, e}], wh4, ys_rev, hH4, hrwh4)
        MvC.cl.tot_bind_ex(R.Funcs(extra), Mv.Call.frames(),
          Cr.Cir.Stmt.seq{Mc.M.release.all(Mc.R.wenv()),
            Cr.Cir.Stmt.seq{Cr.Cir.Stmt.nop{}, Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.mode(), Mc.M.c(0)), Cr.Cir.Stmt.nop{}}}}},
          s4, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L3)), bud,
          s5 => L5 => {Hp.H(x, s5, L5, Con{Hp.Rt{cn, 0n, t_end}, []}, Mv.Call.fs(ys_rev, fs), [Hp.Ch{cwenv, e}]) &&
            I.Mb.is(Lg.Reg(s5, Mc.R.wh()), 0) && R.Same(s4, s5, Mv.Call.frames.scr()) &&
            Nat.is_le(List.length(&2, U32, L5), List.length(&2, U32, L3)) &&
            R.Hw(s4, s5, Hp.Cx.fi(x), 1n+List.length(&2, U32, L3)) && Nat.is_le(Me.Stat(s5), Me.Stat(s4)) == True{} : Bool},
          cb.Q(x, st, s0, cap2, wv, o), Mv.Halt(o), hbud_fr, tfr,
          +s5 => +L5 => +hq5 =>
            +q1 = Hp.H(x, s5, L5, Con{Hp.Rt{cn, 0n, t_end}, []}, Mv.Call.fs(ys_rev, fs), [Hp.Ch{cwenv, e}])
            +q2 = I.Mb.is(Lg.Reg(s5, Mc.R.wh()), 0)
            +q3 = R.Same(s4, s5, Mv.Call.frames.scr())
            +q4 = Nat.is_le(List.length(&2, U32, L5), List.length(&2, U32, L3))
            +q5 = R.Hw(s4, s5, Hp.Cx.fi(x), 1n+List.length(&2, U32, L3))
            +q6 = Nat.is_le(Me.Stat(s5), Me.Stat(s4))
            +hq15 = K.bool.and_l(q1 && q2 && q3 && q4 && q5, q6, hq5)
            +hq6 = K.bool.and_r(q1 && q2 && q3 && q4 && q5, q6, hq5)
            +hq14 = K.bool.and_l(q1 && q2 && q3 && q4, q5, hq15)
            +hq5_hw = K.bool.and_r(q1 && q2 && q3 && q4, q5, hq15)
            +hq13 = K.bool.and_l(q1 && q2 && q3, q4, hq14)
            +hq12 = K.bool.and_l(q1 && q2, q3, hq13)
            +hq3 = K.bool.and_r(q1 && q2, q3, hq13)
            +hH5_raw = K.bool.and_l(q1, q2, hq12)
            +hH5 = {(%MvC.cl.call_fs_rev_go(ys, [], fs) : {Hp.H(x, s5, L5, Con{Hp.Rt{cn, 0n, t_end}, []}, _, [Hp.Ch{cwenv, e}]) == True{} : Bool}; hH5_raw) :
              {Hp.H(x, s5, L5, Con{Hp.Rt{cn, 0n, t_end}, []}, fs_end, [Hp.Ch{cwenv, e}]) == True{} : Bool}}
            +hrn5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.n()), Lg.Reg(s4, Mc.R.n()), Some{cn}, MvC.cl.same_reg(s4, s5, Mv.Call.frames.scr(), Mc.R.n(), hq3, {==}), hrn4)
            +hrwe5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.wenv()), Lg.Reg(s4, Mc.R.wenv()), Some{cwenv}, MvC.cl.same_reg(s4, s5, Mv.Call.frames.scr(), Mc.R.wenv(), hq3, {==}), hrwe4)
            +ef5 = Equal.trans(U32, Lg.St.first(s5), Lg.St.first(s4), Lg.St.first(st), MvC.cl.same_first(s4, s5, Mv.Call.frames.scr(), hq3), ef4)
            +hhw5 = MvC.cl.hw_trans(sh, s4, s5, Hp.Cx.fi(x), Kpk, 1n+List.length(&2, U32, L3), Kpk, hhw4, hq5_hw, MvC.cl.le_refl(Kpk), MvC.cl.fromT(Nat.is_le(1n+List.length(&2, U32, L3), Kpk), hL3_1_le))
            +hstat5 = MvC.cl.le_trans(Me.Stat(s5), Me.Stat(s4), Me.Stat(st), hq6, hstat4)
            +hsame5 = MvC.cl.same_trans(sc, s4, s5, cb.scr(), hsame4, MvC.cl.same_sub(s4, s5, Mv.Call.frames.scr(), cb.scr(), hq3, {==}))
            cb.leaf_after_frames(extra, x, st, s0, sh, N, b, cap2, wv, sc, s5, L5, fs, u, e, ys, cn, cwenv, extra_sz, ef1, hhw0, hK, hbud, hwok, ef5, hhw5, hstat5, hsame5, hrn5, hrwe5, hH5, hdone))))

def cb.leaf_run(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +sh: Cr.Cir.State, +N: Nat, +b: Nat, +cap2: Nat, +wv: U32, +sc: Cr.Cir.State, +s2: Cr.Cir.State,
  +Lc: List<&2, U32>, +L2: List<&2, U32>, +fs: List<&2, A.AF>,
  +v: Bk.Term, +u: Bk.Term, +e: List<&2, A.Ag>, +ys: List<&2, A.Ag>, +extra_sz: Nat,
  +hv_bg: N.Le(Pg.Term.size(v), Me.Defs.big(Hp.Cx.ds(x))),
  +hu_v: N.Le(Pg.Term.size(u), Pg.Term.size(v)),
  +hrs_le: {Nat.is_le(List.length(&2, Hp.Rt, []), 64n) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hhw0: {R.Hw(st, sh, Hp.Cx.fi(x), cap2) == True{} : Bool},
  +hK: {Nat.is_le(Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x)))))), cap2) == True{} : Bool},
  +hbud: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x))))))), b) == True{} : Bool},
  +hwok: {Lg.Reg(sc, Mc.R.wok()) == Some{wv} : Maybe<&2, U32>},
  +efc: {Lg.St.first(sc) == Lg.St.first(st) : U32},
  +hlc: N.Le(List.length(&2, U32, Lc), Nat.add(N, extra_sz)),
  +hhwc: {R.Hw(sh, sc, Hp.Cx.fi(x), Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(3n, Me.Defs.big(Hp.Cx.ds(x))))))) == True{} : Bool},
  +hstatc: {Nat.is_le(Me.Stat(sc), Me.Stat(st)) == True{} : Bool},
  +hpost: {R.Walk.post(x, sc, s2, Lc, L2, [], fs, [], v, e, ys, A.AW.leaf{u, e, ys}) == True{} : Bool},
  hdone: @+sd: Cr.Cir.State -> @+Ld: List<&2, U32> -> @+cn: U32 ->
    @+hHd: {Hp.H(x, sd, Ld, Con{Hp.Rt{cn, 0n, A.AM.copy(u, e)}, []}, A.AM.frames(ys, fs), []) == True{} : Bool} ->
    @+hrnd: {Lg.Reg(sd, Mc.R.n()) == Some{cn} : Maybe<&2, U32>} ->
    @+hsamed: {R.Same(sc, sd, cb.scr()) == True{} : Bool} ->
    Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.nop{}, sd, 0n,
      st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, [Hp.Rt{cn, 0n, A.AM.copy(u, e)}], A.AM.frames(ys, fs), []) &&
        I.Mb.is(Lg.Reg(st2, Mc.R.n()), cn) && U32.is_eq(Lg.St.first(st2), Lg.St.first(sd)) &&
        U32.is_eq(Lg.St.next(st2), Lg.St.next(sd)) && Nat.is_le(Me.Stat(st2), Me.Stat(sd)) == True{} : Bool}, Lg.No)) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([
      Mc.M.set(Mc.R.cenv(), Mc.M.g(Mc.R.wenv())),
      Mc.M.set(Mc.R.clen(), Mc.M.g(Mc.R.wn())),
      Mc.M.copy(Mc.R.n(), Mc.R.wt()),
      Mc.M.set(Mc.R.wh(), Mc.M.c(0)),
      MvC.cl.call_rev_stmt(),
      Mv.Call.frames(),
      Mc.M.release.all(Mc.R.wenv()),
      Cr.Cir.Stmt.nop{},
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())),
      Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s2, b,
    cb.Q(x, st, s0, cap2, wv, A.AO.next{A.AS{False{}, A.AM.copy(u, e), A.AM.frames(ys, fs)}}),
    Mv.Halt(A.AO.next{A.AS{False{}, A.AM.copy(u, e), A.AM.frames(ys, fs)}})):
  +bud = b
  +t_end = A.AM.copy(u, e)
  +fs_end = A.AM.frames(ys, fs)
  +o = {A.AO.next{A.AS{False{}, t_end, fs_end}} : A.AO}
  +bg = Me.Defs.big(Hp.Cx.ds(x))
  +Kpk = Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(3n, bg))))
  +Kpk4 = Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(4n, bg))))
  +hK34 = MvC.cl.le_add_r(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(3n, bg))), Nat.add(1n, Nat.add(extra_sz, Nat.mul(4n, bg))),
    MvC.cl.le_add_r(1n, Nat.add(extra_sz, Nat.mul(3n, bg)), Nat.add(extra_sz, Nat.mul(4n, bg)),
      MvC.cl.le_add_r(extra_sz, Nat.mul(3n, bg), Nat.mul(4n, bg), N.le_add_l(bg, Nat.mul(3n, bg)))))
  +hK_need = MvC.cl.live_plus_need(x, st, s0, 1n, extra_sz, Nat.mul(4n, bg), iv, N.toLe(1n, 16n, {==}), hsz, N.le_refl(Nat.mul(4n, bg)))
  +cwenv = Lg.St.reg(s2, Mc.R.wenv())
  +cwargs = Lg.St.reg(s2, Mc.R.wargs())
  +cwt = Lg.St.reg(s2, Mc.R.wt())
  +p1 = Hp.H(x, s2, L2, [], fs, [Hp.Ch{cwenv, e}, Hp.Ch{cwargs, ys}])
  +p2 = R.Same(sc, s2, R.Walk.scr())
  +p3 = Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v))))
  +p4 = R.Hw(sc, s2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v))))
  +p5 = Nat.is_le(Me.Stat(s2), Me.Stat(sc))
  +p6 = I.Mb.is(Lg.Reg(s2, Mc.R.wn()), U32.from_nat(List.length(&2, A.Ag, e)))
  +p7 = R.Walk.res(x, s2, e, ys, A.AW.leaf{u, e, ys})
  +h16 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, hpost)
  +h7 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, hpost)
  +h15 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, h16)
  +h6 = K.bool.and_r(p1 && p2 && p3 && p4 && p5, p6, h16)
  +h14 = K.bool.and_l(p1 && p2 && p3 && p4, p5, h15)
  +h5 = K.bool.and_r(p1 && p2 && p3 && p4, p5, h15)
  +h13 = K.bool.and_l(p1 && p2 && p3, p4, h14)
  +h4 = K.bool.and_r(p1 && p2 && p3, p4, h14)
  +h12 = K.bool.and_l(p1 && p2, p3, h13)
  +h3 = K.bool.and_r(p1 && p2, p3, h13)
  +hH2 = K.bool.and_l(p1, p2, h12)
  +hsame2_c = K.bool.and_r(p1, p2, h12)
  +r1 = I.Mb.is(Lg.Reg(s2, Mc.R.wres()), 1) && R.Ags.is_eq(e, e) && R.Ags.is_eq(ys, ys)
  +r2 = Hp.V.img(x, Lg.St.cells(s2), cwt)
  +r3 = Hp.V.is(Hp.V.at(x, s2, cwt, 0n), u)
  +r4 = Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cwt), x)
  +hr13 = K.bool.and_l(r1 && r2 && r3, r4, h7)
  +hwithin = K.bool.and_r(r1 && r2 && r3, r4, h7)
  +hr12 = K.bool.and_l(r1 && r2, r3, hr13)
  +hat = K.bool.and_r(r1 && r2, r3, hr13)
  +himg_wt = K.bool.and_r(r1, r2, hr12)
  +hfix2 = MvC.cl.h_fix(x, s2, L2, [], fs, [Hp.Ch{cwenv, e}, Hp.Ch{cwargs, ys}], hH2)
  +hn2 = MvC.cl.fix_nregs(x, s2, hfix2)
  +lt_cenv = MvC.cl.reg_lt(x, s2, Mc.R.cenv(), hfix2, {==})
  +s2a = Lg.St.set(s2, Mc.R.cenv(), cwenv)
  +hn2a = Equal.trans(Nat, Lg.St.nregs(s2a), Lg.St.nregs(s2), Mc.Mach.regs(), Lg.nregs.set(s2, Mc.R.cenv(), cwenv), hn2)
  +lt_clen = {(%Equal.sym(Nat, Lg.St.nregs(s2a), Mc.Mach.regs(), hn2a) : {Nat.is_lt(Mc.R.clen(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.clen(), Lg.St.nregs(s2a)) == True{} : Bool}}
  +wn_v = U32.from_nat(List.length(&2, A.Ag, e))
  +s2b = Lg.St.set(s2a, Mc.R.clen(), wn_v)
  +hrwe2 = MvC.cl.reg_get_some(s2, Mc.R.wenv(), MvC.cl.reg_lt(x, s2, Mc.R.wenv(), hfix2, {==}))
  +hrwa2 = MvC.cl.reg_get_some(s2, Mc.R.wargs(), MvC.cl.reg_lt(x, s2, Mc.R.wargs(), hfix2, {==}))
  +hrwt2 = MvC.cl.reg_get_some(s2, Mc.R.wt(), MvC.cl.reg_lt(x, s2, Mc.R.wt(), hfix2, {==}))
  +hrwn2 = MvC.cl.reg_of_mb(s2, Mc.R.wn(), wn_v, h6)
  +hrwn2a = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2a, Mc.R.wn()), Lg.Reg(s2, Mc.R.wn()), Some{wn_v}, MvC.cl.reg_set_ne(s2, Mc.R.cenv(), cwenv, Mc.R.wn(), lt_cenv, {==}), hrwn2)
  +hrce2b = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2b, Mc.R.cenv()), Lg.Reg(s2a, Mc.R.cenv()), Some{cwenv},
    MvC.cl.reg_set_ne(s2a, Mc.R.clen(), wn_v, Mc.R.cenv(), lt_clen, {==}), MvC.cl.reg_set_eq(s2, Mc.R.cenv(), cwenv, lt_cenv))
  +hrcl2b = MvC.cl.reg_set_eq(s2a, Mc.R.clen(), wn_v, lt_clen)
  +hrwt2b = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2b, Mc.R.wt()), Lg.Reg(s2a, Mc.R.wt()), Some{cwt},
    MvC.cl.reg_set_ne(s2a, Mc.R.clen(), wn_v, Mc.R.wt(), lt_clen, {==}),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s2a, Mc.R.wt()), Lg.Reg(s2, Mc.R.wt()), Some{cwt}, MvC.cl.reg_set_ne(s2, Mc.R.cenv(), cwenv, Mc.R.wt(), lt_cenv, {==}), hrwt2))
  +hrwe2b = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2b, Mc.R.wenv()), Lg.Reg(s2a, Mc.R.wenv()), Some{cwenv},
    MvC.cl.reg_set_ne(s2a, Mc.R.clen(), wn_v, Mc.R.wenv(), lt_clen, {==}),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s2a, Mc.R.wenv()), Lg.Reg(s2, Mc.R.wenv()), Some{cwenv}, MvC.cl.reg_set_ne(s2, Mc.R.cenv(), cwenv, Mc.R.wenv(), lt_cenv, {==}), hrwe2))
  +hrwa2b = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2b, Mc.R.wargs()), Lg.Reg(s2a, Mc.R.wargs()), Some{cwargs},
    MvC.cl.reg_set_ne(s2a, Mc.R.clen(), wn_v, Mc.R.wargs(), lt_clen, {==}),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s2a, Mc.R.wargs()), Lg.Reg(s2, Mc.R.wargs()), Some{cwargs}, MvC.cl.reg_set_ne(s2, Mc.R.cenv(), cwenv, Mc.R.wargs(), lt_cenv, {==}), hrwa2))
  +hH2b = Hp.h.set(x, s2a, L2, [], fs, [Hp.Ch{cwenv, e}, Hp.Ch{cwargs, ys}], Mc.R.clen(), wn_v,
    Hp.h.set(x, s2, L2, [], fs, [Hp.Ch{cwenv, e}, Hp.Ch{cwargs, ys}], Mc.R.cenv(), cwenv, hH2, {==}), {==})
  +ecells2b = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2b), Lg.St.cells(s2a), Lg.St.cells(s2), Lg.cells.set(s2a, Mc.R.clen(), wn_v), Lg.cells.set(s2, Mc.R.cenv(), cwenv))
  +enx2b = Equal.trans(U32, Lg.St.next(s2b), Lg.St.next(s2a), Lg.St.next(s2), Lg.next.set(s2a, Mc.R.clen(), wn_v), Lg.next.set(s2, Mc.R.cenv(), cwenv))
  +him_le = MvC.cl.imgok_im_le(x, Lg.St.cells(s2), MvC.cl.fix_img(x, s2, hfix2))
  +eat_some = MvC.cl.v_is_eq(Hp.V.at(x, s2, cwt, 0n), u, hat)
  +hst_wt = K.bool.and_r(Bool.not(U32.is_zero(cwt)) && U32.is_le(cwt, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(s2), cwt, Mc.F.static()), himg_wt)
  +hall_wt2 = MvC.cl.within_to_all_in(Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cwt), x, s2, L2,
    U32.to_nat(Lg.St.next(s2)), cwt, 0n, u, him_le, hwithin, eat_some, hst_wt,
    MvC.cl.live_sub_refl(Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cwt)))
  +hc_copy = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2b), Lg.St.cells(s2), ecells2b) :
      {I.Mb.is(Lg.Reg(s2b, Mc.R.wt()), cwt) && ((K.Mem(L2, cwt) || Hp.V.img(x, _, cwt)) && Hp.V.is(Hp.V.tm(U32.to_nat(Lg.St.next(s2b)), x, _, cwt, 0n), u)) &&
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s2b)), _, cwt), x, s2b, L2) &&
        (Nat.is_le(List.length(&2, A.Ag, e), 0n) || Hp.Fl(_, cwt, Mc.F.static())) == True{} : Bool};
    (%Equal.sym(U32, Lg.St.next(s2b), Lg.St.next(s2), enx2b) :
      {I.Mb.is(Lg.Reg(s2b, Mc.R.wt()), cwt) && (Hp.V.in(x, s2, L2, cwt) && Hp.V.is(Hp.V.tm(U32.to_nat(_), x, Lg.St.cells(s2), cwt, 0n), u)) &&
        Hp.V.all.in(Hp.V.cells(U32.to_nat(_), Lg.St.cells(s2), cwt), x, s2b, L2) &&
        (Nat.is_le(List.length(&2, A.Ag, e), 0n) || Hp.Fl(Lg.St.cells(s2), cwt, Mc.F.static())) == True{} : Bool};
    K.bool.and_i(I.Mb.is(Lg.Reg(s2b, Mc.R.wt()), cwt) && Hp.V.Held(x, s2, L2, cwt, 0n, u) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cwt), x, s2b, L2),
      Nat.is_le(List.length(&2, A.Ag, e), 0n) || Hp.Fl(Lg.St.cells(s2), cwt, Mc.F.static()),
      K.bool.and_i(I.Mb.is(Lg.Reg(s2b, Mc.R.wt()), cwt) && Hp.V.Held(x, s2, L2, cwt, 0n, u),
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cwt), x, s2b, L2),
        K.bool.and_i(I.Mb.is(Lg.Reg(s2b, Mc.R.wt()), cwt), Hp.V.Held(x, s2, L2, cwt, 0n, u),
          (%Equal.sym(Maybe<&2, U32>, Lg.Reg(s2b, Mc.R.wt()), Some{cwt}, hrwt2b) : {I.Mb.is(_, cwt) == True{} : Bool}; MvC.cl.u32_eq_refl(cwt)),
          K.bool.and_i(Hp.V.in(x, s2, L2, cwt), Hp.V.is(Hp.V.at(x, s2, cwt, 0n), u), K.bool.or_r(K.Mem(L2, cwt), Hp.V.img(x, Lg.St.cells(s2), cwt), himg_wt), hat)),
        MvC.cl.v_all_in_cells_eq(Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cwt), x, s2, s2b, L2, Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2b), Lg.St.cells(s2), ecells2b), hall_wt2)),
      K.bool.or_r(Nat.is_le(List.length(&2, A.Ag, e), 0n), Hp.Fl(Lg.St.cells(s2), cwt, Mc.F.static()), hst_wt)))) :
    {I.Mb.is(Lg.Reg(s2b, R.Copy.src(True{})), cwt) && Hp.V.Held(x, s2b, L2, cwt, R.Copy.depth(True{}), u) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s2b)), Lg.St.cells(s2b), cwt), x, s2b, L2) &&
      (Nat.is_le(List.length(&2, A.Ag, e), R.Copy.depth(True{})) || Hp.Fl(Lg.St.cells(s2b), cwt, Mc.F.static())) == True{} : Bool}}
  +he_copy = K.bool.and_i(I.Mb.is(Lg.Reg(s2b, Mc.R.cenv()), cwenv), I.Mb.is(Lg.Reg(s2b, Mc.R.clen()), wn_v),
    (%Equal.sym(Maybe<&2, U32>, Lg.Reg(s2b, Mc.R.cenv()), Some{cwenv}, hrce2b) : {I.Mb.is(_, cwenv) == True{} : Bool}; MvC.cl.u32_eq_refl(cwenv)),
    (%Equal.sym(Maybe<&2, U32>, Lg.Reg(s2b, Mc.R.clen()), Some{wn_v}, hrcl2b) : {I.Mb.is(_, wn_v) == True{} : Bool}; MvC.cl.u32_eq_refl(wn_v)))
  # Arithmetic for Copy.budget and Walk.hw
  +h2v_2bg = MvC.cl.le_mul_l_n(2n, Pg.Term.size(v), bg, hv_bg)
  +hL2_le = N.le_trans(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v))),
    Nat.add(N, Nat.add(extra_sz, Nat.mul(2n, bg))),
    N.toLe(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v))), h3),
    (%MvC.cl.add_assoc(N, extra_sz, Nat.mul(2n, bg)) :
      N.Le(Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v))), _);
      MvC.cl.le_add_both(List.length(&2, U32, Lc), Nat.add(N, extra_sz), Nat.mul(2n, Pg.Term.size(v)), Nat.mul(2n, bg), hlc, h2v_2bg)))
  +hu_bg = N.le_trans(Pg.Term.size(u), Pg.Term.size(v), bg, hu_v, hv_bg)
  +cu = R.Copy.cells(u)
  +hL2_u_le = MvC.cl.call_l2_plus_cells(List.length(&2, U32, L2), N, extra_sz, cu, bg, hL2_le, MvC.cl.copy_cells_le2(u, bg, hu_bg))
  +hL2_1u_le = {(%Equal.sym(Nat, Nat.add(N, 1n+Nat.add(extra_sz, Nat.mul(4n, bg))),
      1n+Nat.add(N, Nat.add(extra_sz, Nat.mul(4n, bg))),
      MvC.cl.add_succ_r(N, Nat.add(extra_sz, Nat.mul(4n, bg)))) :
      N.Le(Nat.add(List.length(&2, U32, L2), 1n+cu), _);
    (%Equal.sym(Nat, Nat.add(List.length(&2, U32, L2), 1n+cu), 1n+Nat.add(List.length(&2, U32, L2), cu), MvC.cl.add_succ_r(List.length(&2, U32, L2), cu)) :
      N.Le(_, 1n+Nat.add(N, Nat.add(extra_sz, Nat.mul(4n, bg))));
      hL2_u_le)) :
    N.Le(Nat.add(List.length(&2, U32, L2), 1n+cu), Kpk4)}
  +hbud_cp = MvC.cl.bytes_le_budget(x, st, s0, Nat.add(List.length(&2, U32, L2), 1n+cu),
    N.le_trans(Nat.add(List.length(&2, U32, L2), 1n+cu), Kpk4, Me.Need(Hp.Cx.ds(x), st, s0), hL2_1u_le, hK_need))
  +hwk_le = N.le_trans(Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v))),
    Nat.add(N, Nat.add(extra_sz, Nat.mul(2n, bg))), Kpk,
    (%MvC.cl.add_assoc(N, extra_sz, Nat.mul(2n, bg)) :
      N.Le(Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v))), _);
      MvC.cl.le_add_both(List.length(&2, U32, Lc), Nat.add(N, extra_sz), Nat.mul(2n, Pg.Term.size(v)), Nat.mul(2n, bg), hlc, h2v_2bg)),
    MvC.cl.le_add_r(N, Nat.add(extra_sz, Nat.mul(2n, bg)), 1n+Nat.add(extra_sz, Nat.mul(3n, bg)),
      MvC.cl.le_step(Nat.add(extra_sz, Nat.mul(2n, bg)), Nat.add(extra_sz, Nat.mul(3n, bg)),
        MvC.cl.le_add_r(extra_sz, Nat.mul(2n, bg), Nat.mul(3n, bg), MvC.cl.mul2_le_mul3(bg)))))
  +hhw2 = MvC.cl.hw_trans(sh, sc, s2, Hp.Cx.fi(x), Kpk, Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v))), Kpk4,
    hhwc, h4, MvC.cl.fromT(Nat.is_le(Kpk, Kpk4), hK34),
    MvC.cl.fromT(Nat.is_le(Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v))), Kpk4),
      N.le_trans(Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v))), Kpk, Kpk4, hwk_le, hK34)))
  +hhw2b = MvC.cl.hw_trans(sh, s2, s2b, Hp.Cx.fi(x), Kpk4, Kpk4, Kpk4, hhw2, MvC.cl.hw_of_eq_next(s2, s2b, Hp.Cx.fi(x), Kpk4, enx2b), MvC.cl.le_refl(Kpk4), MvC.cl.le_refl(Kpk4))
  +ef2 = Equal.trans(U32, Lg.St.first(s2), Lg.St.first(sc), Lg.St.first(st), MvC.cl.same_first(sc, s2, R.Walk.scr(), hsame2_c), efc)
  +ef2b = Equal.trans(U32, Lg.St.first(s2b), Lg.St.first(s2a), Lg.St.first(st), MvC.cl.st_first_set(s2a, Mc.R.clen(), wn_v),
    Equal.trans(U32, Lg.St.first(s2a), Lg.St.first(s2), Lg.St.first(st), MvC.cl.st_first_set(s2, Mc.R.cenv(), cwenv), ef2))
  +hstat2 = MvC.cl.le_trans(Me.Stat(s2), Me.Stat(sc), Me.Stat(st), h5, hstatc)
  +estat2b = Equal.trans(Nat, Me.Stat(s2b), Me.Stat(s2a), Me.Stat(s2), MvC.cl.st_stat_set(s2a, Mc.R.clen(), wn_v), MvC.cl.st_stat_set(s2, Mc.R.cenv(), cwenv))
  +hstat2b = {(%Equal.sym(Nat, Me.Stat(s2b), Me.Stat(s2), estat2b) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstat2) : {Nat.is_le(Me.Stat(s2b), Me.Stat(st)) == True{} : Bool}}
  +hsame2b = MvC.cl.same_trans(sc, s2, s2b, cb.scr(), MvC.cl.same_sub(sc, s2, R.Walk.scr(), cb.scr(), hsame2_c, {==}),
    MvC.cl.same_trans(s2, s2a, s2b, cb.scr(), MvC.cl.same_set(s2, Mc.R.cenv(), cwenv, cb.scr(), {==}), MvC.cl.same_set(s2a, Mc.R.clen(), wn_v, cb.scr(), {==})))
  tcopy = R.copy.spec(extra, x, s2b, L2, [], fs, [Hp.Ch{cwargs, ys}], True{}, cwt, u, cwenv, e, hH2b, hc_copy, he_copy, hrs_le)
  MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.cenv(), Mc.M.g(Mc.R.wenv()),
    Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.clen(), Mc.M.g(Mc.R.wn())),
      Cr.Cir.Stmt.seq{Mc.M.copy(Mc.R.n(), Mc.R.wt()),
        Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.c(0)),
          Cr.Cir.Stmt.seq{MvC.cl.call_rev_stmt(),
            Cr.Cir.Stmt.seq{Mv.Call.frames(),
              Cr.Cir.Stmt.seq{Mc.M.release.all(Mc.R.wenv()),
                Cr.Cir.Stmt.seq{Cr.Cir.Stmt.nop{}, Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.mode(), Mc.M.c(0)), Cr.Cir.Stmt.nop{}}}}}}}}}},
    s2, bud, cb.Q(x, st, s0, cap2, wv, o), Mv.Halt(o), cwenv, hrwe2, lt_cenv,
    MvC.cl.tot_seq_set(R.Funcs(extra), Mc.R.clen(), Mc.M.g(Mc.R.wn()),
      Cr.Cir.Stmt.seq{Mc.M.copy(Mc.R.n(), Mc.R.wt()),
        Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.c(0)),
          Cr.Cir.Stmt.seq{MvC.cl.call_rev_stmt(),
            Cr.Cir.Stmt.seq{Mv.Call.frames(),
              Cr.Cir.Stmt.seq{Mc.M.release.all(Mc.R.wenv()),
                Cr.Cir.Stmt.seq{Cr.Cir.Stmt.nop{}, Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.mode(), Mc.M.c(0)), Cr.Cir.Stmt.nop{}}}}}}}}},
      s2a, bud, cb.Q(x, st, s0, cap2, wv, o), Mv.Halt(o), wn_v, hrwn2a, lt_clen,
      MvC.cl.tot_bind_ex2(R.Funcs(extra), Mc.M.copy(Mc.R.n(), Mc.R.wt()),
        Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wh(), Mc.M.c(0)),
          Cr.Cir.Stmt.seq{MvC.cl.call_rev_stmt(),
            Cr.Cir.Stmt.seq{Mv.Call.frames(),
              Cr.Cir.Stmt.seq{Mc.M.release.all(Mc.R.wenv()),
                Cr.Cir.Stmt.seq{Cr.Cir.Stmt.nop{}, Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.mode(), Mc.M.c(0)), Cr.Cir.Stmt.nop{}}}}}}}},
        s2b, R.Copy.budget(x, L2, u, e), bud,
        s3 => cn => L3 => {I.Mb.is(Lg.Reg(s3, Mc.R.n()), cn) &&
          Hp.H(x, s3, L3, Con{Hp.Rt{cn, 0n, t_end}, []}, fs, [Hp.Ch{cwenv, e}, Hp.Ch{cwargs, ys}]) &&
          R.Kept(s2b, s3, L2, [Mc.R.n()]) &&
          Nat.is_le(List.length(&2, U32, L3), Nat.add(List.length(&2, U32, L2), cu)) &&
          R.Hw(s2b, s3, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L2), 1n+cu)) &&
          Nat.is_le(Me.Stat(s3), Me.Stat(s2b)) == True{} : Bool},
        cb.Q(x, st, s0, cap2, wv, o), Mv.Halt(o), hbud_cp, tcopy,
        +s3 => +cn => +L3 => +hq3 =>
          +q1 = I.Mb.is(Lg.Reg(s3, Mc.R.n()), cn)
          +q2 = Hp.H(x, s3, L3, Con{Hp.Rt{cn, 0n, t_end}, []}, fs, [Hp.Ch{cwenv, e}, Hp.Ch{cwargs, ys}])
          +q3 = R.Kept(s2b, s3, L2, [Mc.R.n()])
          +q4 = Nat.is_le(List.length(&2, U32, L3), Nat.add(List.length(&2, U32, L2), cu))
          +q5 = R.Hw(s2b, s3, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L2), 1n+cu))
          +q6 = Nat.is_le(Me.Stat(s3), Me.Stat(s2b))
          +hq15 = K.bool.and_l(q1 && q2 && q3 && q4 && q5, q6, hq3)
          +hq6 = K.bool.and_r(q1 && q2 && q3 && q4 && q5, q6, hq3)
          +hq14 = K.bool.and_l(q1 && q2 && q3 && q4, q5, hq15)
          +hq5 = K.bool.and_r(q1 && q2 && q3 && q4, q5, hq15)
          +hq13 = K.bool.and_l(q1 && q2 && q3, q4, hq14)
          +hq4 = K.bool.and_r(q1 && q2 && q3, q4, hq14)
          +hq12 = K.bool.and_l(q1 && q2, q3, hq13)
          +hq3_k = K.bool.and_r(q1 && q2, q3, hq13)
          +hrn3 = MvC.cl.reg_of_mb(s3, Mc.R.n(), cn, K.bool.and_l(q1, q2, hq12))
          +hH3 = K.bool.and_r(q1, q2, hq12)
          +hsame3_2b = K.bool.and_r(Hp.Agree(L2, Lg.St.cells(s2b), Lg.St.cells(s3)), R.Same(s2b, s3, [Mc.R.n()]), hq3_k)
          +hrwe3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.wenv()), Lg.Reg(s2b, Mc.R.wenv()), Some{cwenv},
            MvC.cl.same_reg(s2b, s3, [Mc.R.n()], Mc.R.wenv(), hsame3_2b, {==}), hrwe2b)
          +hrwa3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.wargs()), Lg.Reg(s2b, Mc.R.wargs()), Some{cwargs},
            MvC.cl.same_reg(s2b, s3, [Mc.R.n()], Mc.R.wargs(), hsame3_2b, {==}), hrwa2b)
          +ef3 = Equal.trans(U32, Lg.St.first(s3), Lg.St.first(s2b), Lg.St.first(st), MvC.cl.same_first(s2b, s3, [Mc.R.n()], hsame3_2b), ef2b)
          +hl3 = N.le_trans(List.length(&2, U32, L3), Nat.add(List.length(&2, U32, L2), cu),
            Nat.add(N, Nat.add(extra_sz, Nat.mul(4n, bg))),
            N.toLe(List.length(&2, U32, L3), Nat.add(List.length(&2, U32, L2), cu), hq4), hL2_u_le)
          +hhw3 = MvC.cl.hw_trans(sh, s2b, s3, Hp.Cx.fi(x), Kpk4, Nat.add(List.length(&2, U32, L2), 1n+cu), Kpk4,
            hhw2b, hq5, MvC.cl.le_refl(Kpk4), MvC.cl.fromT(Nat.is_le(Nat.add(List.length(&2, U32, L2), 1n+cu), Kpk4), hL2_1u_le))
          +hstat3 = MvC.cl.le_trans(Me.Stat(s3), Me.Stat(s2b), Me.Stat(st), hq6, hstat2b)
          +hsame3 = MvC.cl.same_trans(sc, s2b, s3, cb.scr(), hsame2b, MvC.cl.same_sub(s2b, s3, [Mc.R.n()], cb.scr(), hsame3_2b, {==}))
          cb.leaf_after_copy(extra, x, st, s0, sh, N, b, cap2, wv, sc, s3, L3, fs, u, e, ys, cn, cwenv, cwargs, extra_sz, ef1, hhw0, hK, hbud, hwok, ef3, hl3, hhw3, hstat3, hsame3, hrn3, hrwe3, hrwa3, hH3,
            +sd => +Ld => +hHd => +hrnd => +hsamed => hdone(sd, Ld, cn, hHd, hrnd, hsamed)))))

def cb.call_dispatch(+extra: List<&2, Cr.Cir.Func>, w: A.AW, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +sh: Cr.Cir.State, +N: Nat, +b: Nat, +cap2: Nat, +wv: U32, +sc: Cr.Cir.State, +s2: Cr.Cir.State,
  +Lc: List<&2, U32>, +L2: List<&2, U32>, +fs: List<&2, A.AF>,
  +v: Bk.Term, +xs: List<&2, A.Ag>, +e2: List<&2, A.Ag>, +ys2: List<&2, A.Ag>, +p_as: A.AS, +extra_sz: Nat,
  +partial: Cr.Cir.Stmt,
  +ew: {A.AM.walk(Hp.Cx.ds(x), v, [], xs) == w : A.AW},
  +hv_bg: N.Le(Pg.Term.size(v), Me.Defs.big(Hp.Cx.ds(x))),
  +hrs_le: {Nat.is_le(List.length(&2, Hp.Rt, []), 64n) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hhw0: {R.Hw(st, sh, Hp.Cx.fi(x), cap2) == True{} : Bool},
  +hK: {Nat.is_le(Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x)))))), cap2) == True{} : Bool},
  +hbud: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x))))))), b) == True{} : Bool},
  +hwok: {Lg.Reg(sc, Mc.R.wok()) == Some{wv} : Maybe<&2, U32>},
  +efc: {Lg.St.first(sc) == Lg.St.first(st) : U32},
  +hlc: N.Le(List.length(&2, U32, Lc), Nat.add(N, extra_sz)),
  +hhwc: {R.Hw(sh, sc, Hp.Cx.fi(x), Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(3n, Me.Defs.big(Hp.Cx.ds(x))))))) == True{} : Bool},
  +hstatc: {Nat.is_le(Me.Stat(sc), Me.Stat(st)) == True{} : Bool},
  +hpost: {R.Walk.post(x, sc, s2, Lc, L2, [], fs, [], v, e2, ys2, w) == True{} : Bool},
  hdone: @+u: Bk.Term -> @+e: List<&2, A.Ag> -> @+ys: List<&2, A.Ag> -> @+sd: Cr.Cir.State -> @+Ld: List<&2, U32> -> @+cn: U32 ->
    @+hHd: {Hp.H(x, sd, Ld, Con{Hp.Rt{cn, 0n, A.AM.copy(u, e)}, []}, A.AM.frames(ys, fs), []) == True{} : Bool} ->
    @+hrnd: {Lg.Reg(sd, Mc.R.n()) == Some{cn} : Maybe<&2, U32>} ->
    @+hsamed: {R.Same(sc, sd, cb.scr()) == True{} : Bool} ->
    Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.nop{}, sd, 0n,
      st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, [Hp.Rt{cn, 0n, A.AM.copy(u, e)}], A.AM.frames(ys, fs), []) &&
        I.Mb.is(Lg.Reg(st2, Mc.R.n()), cn) && U32.is_eq(Lg.St.first(st2), Lg.St.first(sd)) &&
        U32.is_eq(Lg.St.next(st2), Lg.St.next(sd)) && Nat.is_le(Me.Stat(st2), Me.Stat(sd)) == True{} : Bool}, Lg.No),
  hpart: @+ew: {A.AM.walk(Hp.Cx.ds(x), v, [], xs) == A.AW.waits{} : A.AW} ->
    @+s4: Cr.Cir.State -> @+L4: List<&2, U32> ->
    @+hH4: {Hp.H(x, s4, L4, [], fs, []) == True{} : Bool} ->
    @+hsame4: {R.Same(sc, s4, MvC.cl.call_waits_scr()) == True{} : Bool} ->
    @+ef4: {Lg.St.first(s4) == Lg.St.first(st) : U32} ->
    @+hl4: N.Le(List.length(&2, U32, L4), Nat.add(N, Nat.add(extra_sz, Nat.mul(2n, Me.Defs.big(Hp.Cx.ds(x)))))) ->
    @+hhw4: {R.Hw(sh, s4, Hp.Cx.fi(x), Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(3n, Me.Defs.big(Hp.Cx.ds(x))))))) == True{} : Bool} ->
    @+hstat4: {Nat.is_le(Me.Stat(s4), Me.Stat(st)) == True{} : Bool} ->
    Lg.Tot.with(R.Funcs(extra), partial, s4, b, cb.Q(x, st, s0, cap2, wv, A.AO.next{p_as}), Mv.Halt(A.AO.next{p_as}))) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(1)),
      Mc.M.do([
        Mc.M.set(Mc.R.cenv(), Mc.M.g(Mc.R.wenv())),
        Mc.M.set(Mc.R.clen(), Mc.M.g(Mc.R.wn())),
        Mc.M.copy(Mc.R.n(), Mc.R.wt()),
        Mc.M.set(Mc.R.wh(), Mc.M.c(0)),
        MvC.cl.call_rev_stmt(),
        Mv.Call.frames(),
        Mc.M.release.all(Mc.R.wenv()),
        Cr.Cir.Stmt.nop{},
        Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())),
        Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
      Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(2)),
        Mc.M.do([Mc.M.release.all(Mc.R.wargs()), Mc.M.release.all(Mc.R.wenv()), partial]),
        Mc.M.halt(2))),
    s2, b, cb.Q(x, st, s0, cap2, wv, A.AM.call(w, p_as, fs)), Mv.Halt(A.AM.call(w, p_as, fs))):
  match w:
    case A.AW.leaf{+u, +e, +ys}:
      +bud = b
      +st_leaf = {Mc.M.do([Mc.M.set(Mc.R.cenv(), Mc.M.g(Mc.R.wenv())), Mc.M.set(Mc.R.clen(), Mc.M.g(Mc.R.wn())),
        Mc.M.copy(Mc.R.n(), Mc.R.wt()), Mc.M.set(Mc.R.wh(), Mc.M.c(0)), MvC.cl.call_rev_stmt(), Mv.Call.frames(),
        Mc.M.release.all(Mc.R.wenv()), Cr.Cir.Stmt.nop{}, Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]) : Cr.Cir.Stmt}
      +st_else = {Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(2)),
        Mc.M.do([Mc.M.release.all(Mc.R.wargs()), Mc.M.release.all(Mc.R.wenv()), partial]), Mc.M.halt(2)) : Cr.Cir.Stmt}
      +p_pre = Hp.H(x, s2, L2, [], fs, [Hp.Ch{Lg.St.reg(s2, Mc.R.wenv()), e2}, Hp.Ch{Lg.St.reg(s2, Mc.R.wargs()), ys2}]) && R.Same(sc, s2, R.Walk.scr()) &&
        Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v)))) &&
        R.Hw(sc, s2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v)))) &&
        Nat.is_le(Me.Stat(s2), Me.Stat(sc)) && I.Mb.is(Lg.Reg(s2, Mc.R.wn()), U32.from_nat(List.length(&2, A.Ag, e2)))
      +hres = K.bool.and_r(p_pre, R.Walk.res(x, s2, e2, ys2, A.AW.leaf{u, e, ys}), hpost)
      +r1 = I.Mb.is(Lg.Reg(s2, Mc.R.wres()), 1) && R.Ags.is_eq(e2, e) && R.Ags.is_eq(ys2, ys)
      +hr1 = K.bool.and_l(r1, Hp.V.img(x, Lg.St.cells(s2), Lg.St.reg(s2, Mc.R.wt())),
        K.bool.and_l(r1 && Hp.V.img(x, Lg.St.cells(s2), Lg.St.reg(s2, Mc.R.wt())), Hp.V.is(Hp.V.at(x, s2, Lg.St.reg(s2, Mc.R.wt()), 0n), u),
          K.bool.and_l(r1 && Hp.V.img(x, Lg.St.cells(s2), Lg.St.reg(s2, Mc.R.wt())) && Hp.V.is(Hp.V.at(x, s2, Lg.St.reg(s2, Mc.R.wt()), 0n), u),
            Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), Lg.St.reg(s2, Mc.R.wt())), x), hres)))
      +hr1a = K.bool.and_l(I.Mb.is(Lg.Reg(s2, Mc.R.wres()), 1) && R.Ags.is_eq(e2, e), R.Ags.is_eq(ys2, ys), hr1)
      +hys = MvC.cl.ags_eq_ok(ys2, ys, K.bool.and_r(I.Mb.is(Lg.Reg(s2, Mc.R.wres()), 1) && R.Ags.is_eq(e2, e), R.Ags.is_eq(ys2, ys), hr1))
      +hwres = MvC.cl.reg_of_mb(s2, Mc.R.wres(), 1, K.bool.and_l(I.Mb.is(Lg.Reg(s2, Mc.R.wres()), 1), R.Ags.is_eq(e2, e), hr1a))
      +he = MvC.cl.ags_eq_ok(e2, e, K.bool.and_r(I.Mb.is(Lg.Reg(s2, Mc.R.wres()), 1), R.Ags.is_eq(e2, e), hr1a))
      +hpost2 = {(%he : {R.Walk.post(x, sc, s2, Lc, L2, [], fs, [], v, _, ys, A.AW.leaf{u, e, ys}) == True{} : Bool};
        (%hys : {R.Walk.post(x, sc, s2, Lc, L2, [], fs, [], v, e2, _, A.AW.leaf{u, e, ys}) == True{} : Bool}; hpost)) :
        {R.Walk.post(x, sc, s2, Lc, L2, [], fs, [], v, e, ys, A.AW.leaf{u, e, ys}) == True{} : Bool}}
      +he_eq1 = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.wres()), Mc.M.c(1), s2, 1, 1, hwres, {==})
      +hu_v = MvC.cl.walk_leaf_size_le(Hp.Cx.ds(x), v, [], xs, u, e, ys, ew)
      MvC.cl.tot_if_t(R.Funcs(extra), Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(1)), st_leaf, st_else, s2, bud,
        cb.Q(x, st, s0, cap2, wv, A.AO.next{A.AS{False{}, A.AM.copy(u, e), A.AM.frames(ys, fs)}}),
        Mv.Halt(A.AO.next{A.AS{False{}, A.AM.copy(u, e), A.AM.frames(ys, fs)}}), 1, he_eq1, {==},
        cb.leaf_run(extra, x, st, s0, sh, N, b, cap2, wv, sc, s2, Lc, L2, fs, v, u, e, ys, extra_sz, hv_bg, hu_v, hrs_le, ef1, hhw0, hK, hbud, hwok, efc, hlc, hhwc, hstatc, hpost2,
          +sd => +Ld => +cn => +hHd => +hrnd => +hsamed => hdone(u, e, ys, sd, Ld, cn, hHd, hrnd, hsamed)))
    case A.AW.waits{}:
      +bud = b
      +st_leaf = {Mc.M.do([Mc.M.set(Mc.R.cenv(), Mc.M.g(Mc.R.wenv())), Mc.M.set(Mc.R.clen(), Mc.M.g(Mc.R.wn())),
        Mc.M.copy(Mc.R.n(), Mc.R.wt()), Mc.M.set(Mc.R.wh(), Mc.M.c(0)), MvC.cl.call_rev_stmt(), Mv.Call.frames(),
        Mc.M.release.all(Mc.R.wenv()), Cr.Cir.Stmt.nop{}, Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]) : Cr.Cir.Stmt}
      +st_else = {Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(2)),
        Mc.M.do([Mc.M.release.all(Mc.R.wargs()), Mc.M.release.all(Mc.R.wenv()), partial]), Mc.M.halt(2)) : Cr.Cir.Stmt}
      +p_pre = Hp.H(x, s2, L2, [], fs, [Hp.Ch{Lg.St.reg(s2, Mc.R.wenv()), e2}, Hp.Ch{Lg.St.reg(s2, Mc.R.wargs()), ys2}]) && R.Same(sc, s2, R.Walk.scr()) &&
        Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v)))) &&
        R.Hw(sc, s2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v)))) &&
        Nat.is_le(Me.Stat(s2), Me.Stat(sc)) && I.Mb.is(Lg.Reg(s2, Mc.R.wn()), U32.from_nat(List.length(&2, A.Ag, e2)))
      +hres = K.bool.and_r(p_pre, R.Walk.res(x, s2, e2, ys2, A.AW.waits{}), hpost)
      +hwres = MvC.cl.reg_of_mb(s2, Mc.R.wres(), 2, K.bool.and_l(I.Mb.is(Lg.Reg(s2, Mc.R.wres()), 2), U32.is_zero(Lg.St.reg(s2, Mc.R.wargs())), hres))
      +he_eq1 = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.wres()), Mc.M.c(1), s2, 2, 1, hwres, {==})
      +he_eq2 = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.wres()), Mc.M.c(2), s2, 2, 2, hwres, {==})
      MvC.cl.tot_if_f(R.Funcs(extra), Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(1)), st_leaf, st_else, s2, bud,
        cb.Q(x, st, s0, cap2, wv, A.AO.next{p_as}), Mv.Halt(A.AO.next{p_as}), 0, he_eq1, {==},
        MvC.cl.tot_if_t(R.Funcs(extra), Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(2)),
          Mc.M.do([Mc.M.release.all(Mc.R.wargs()), Mc.M.release.all(Mc.R.wenv()), partial]), Mc.M.halt(2),
          s2, bud, cb.Q(x, st, s0, cap2, wv, A.AO.next{p_as}), Mv.Halt(A.AO.next{p_as}), 1, he_eq2, {==},
          MvC.cl.call_waits_run(extra, x, st, s0, sh, N, b, cap2, wv, sc, s2, Lc, L2, [], fs, v, e2, ys2, p_as, extra_sz, partial, hsz, hv_bg, efc, hlc, hhwc, hstatc, hpost, hpart(ew))))
    case A.AW.none{}:
      +bud = b
      +st_leaf = {Mc.M.do([Mc.M.set(Mc.R.cenv(), Mc.M.g(Mc.R.wenv())), Mc.M.set(Mc.R.clen(), Mc.M.g(Mc.R.wn())),
        Mc.M.copy(Mc.R.n(), Mc.R.wt()), Mc.M.set(Mc.R.wh(), Mc.M.c(0)), MvC.cl.call_rev_stmt(), Mv.Call.frames(),
        Mc.M.release.all(Mc.R.wenv()), Cr.Cir.Stmt.nop{}, Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]) : Cr.Cir.Stmt}
      +st_else = {Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(2)),
        Mc.M.do([Mc.M.release.all(Mc.R.wargs()), Mc.M.release.all(Mc.R.wenv()), partial]), Mc.M.halt(2)) : Cr.Cir.Stmt}
      +p_pre = Hp.H(x, s2, L2, [], fs, [Hp.Ch{Lg.St.reg(s2, Mc.R.wenv()), e2}, Hp.Ch{Lg.St.reg(s2, Mc.R.wargs()), ys2}]) && R.Same(sc, s2, R.Walk.scr()) &&
        Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v)))) &&
        R.Hw(sc, s2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v)))) &&
        Nat.is_le(Me.Stat(s2), Me.Stat(sc)) && I.Mb.is(Lg.Reg(s2, Mc.R.wn()), U32.from_nat(List.length(&2, A.Ag, e2)))
      +hres = K.bool.and_r(p_pre, R.Walk.res(x, s2, e2, ys2, A.AW.none{}), hpost)
      +hwres = MvC.cl.reg_of_mb(s2, Mc.R.wres(), 3, hres)
      +he_eq1 = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.wres()), Mc.M.c(1), s2, 3, 1, hwres, {==})
      +he_eq2 = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.wres()), Mc.M.c(2), s2, 3, 2, hwres, {==})
      MvC.cl.tot_if_f(R.Funcs(extra), Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(1)), st_leaf, st_else, s2, bud,
        cb.Q(x, st, s0, cap2, wv, A.AO.halt{2, []}), Mv.Halt(A.AO.halt{2, []}), 0, he_eq1, {==},
        MvC.cl.tot_if_f(R.Funcs(extra), Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(2)),
          Mc.M.do([Mc.M.release.all(Mc.R.wargs()), Mc.M.release.all(Mc.R.wenv()), partial]), Mc.M.halt(2),
          s2, bud, cb.Q(x, st, s0, cap2, wv, A.AO.halt{2, []}), Mv.Halt(A.AO.halt{2, []}), 0, he_eq2, {==},
          MvC.cl.halt2(R.Funcs(extra), x, st, s0, s2)))

def cb.call_spec(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +sh: Cr.Cir.State, +N: Nat, +b: Nat, +cap2: Nat, +wv: U32, +sc: Cr.Cir.State, +Lc: List<&2, U32>,
  +fs: List<&2, A.AF>, +cwt: U32, +v: Bk.Term, +ca: U32, +xs: List<&2, A.Ag>,
  +p_as: A.AS, +extra_sz: Nat, +partial: Cr.Cir.Stmt,
  +hv_bg: N.Le(Pg.Term.size(v), Me.Defs.big(Hp.Cx.ds(x))),
  +hrs_le: {Nat.is_le(List.length(&2, Hp.Rt, []), 64n) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hhw0: {R.Hw(st, sh, Hp.Cx.fi(x), cap2) == True{} : Bool},
  +hK: {Nat.is_le(Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x)))))), cap2) == True{} : Bool},
  +hbud: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x))))))), b) == True{} : Bool},
  +hwok: {Lg.Reg(sc, Mc.R.wok()) == Some{wv} : Maybe<&2, U32>},
  +efc: {Lg.St.first(sc) == Lg.St.first(st) : U32},
  +hlc: N.Le(List.length(&2, U32, Lc), Nat.add(N, extra_sz)),
  +hhwc: {R.Hw(sh, sc, Hp.Cx.fi(x), Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(3n, Me.Defs.big(Hp.Cx.ds(x))))))) == True{} : Bool},
  +hstatc: {Nat.is_le(Me.Stat(sc), Me.Stat(st)) == True{} : Bool},
  +hHc: {Hp.H(x, sc, Lc, [], fs, [Hp.Ch{ca, xs}]) == True{} : Bool},
  +hwk: {I.Mb.is(Lg.Reg(sc, Mc.R.wt()), cwt) && I.Mb.is(Lg.Reg(sc, Mc.R.wargs()), ca) && Hp.V.img(x, Lg.St.cells(sc), cwt) &&
    Hp.V.is(Hp.V.at(x, sc, cwt, 0n), v) && Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(sc)), Lg.St.cells(sc), cwt), x) == True{} : Bool},
  hdone: @+u: Bk.Term -> @+e: List<&2, A.Ag> -> @+ys: List<&2, A.Ag> -> @+sd: Cr.Cir.State -> @+Ld: List<&2, U32> -> @+cn: U32 ->
    @+hHd: {Hp.H(x, sd, Ld, Con{Hp.Rt{cn, 0n, A.AM.copy(u, e)}, []}, A.AM.frames(ys, fs), []) == True{} : Bool} ->
    @+hrnd: {Lg.Reg(sd, Mc.R.n()) == Some{cn} : Maybe<&2, U32>} ->
    @+hsamed: {R.Same(sc, sd, cb.scr()) == True{} : Bool} ->
    Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.nop{}, sd, 0n,
      st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, [Hp.Rt{cn, 0n, A.AM.copy(u, e)}], A.AM.frames(ys, fs), []) &&
        I.Mb.is(Lg.Reg(st2, Mc.R.n()), cn) && U32.is_eq(Lg.St.first(st2), Lg.St.first(sd)) &&
        U32.is_eq(Lg.St.next(st2), Lg.St.next(sd)) && Nat.is_le(Me.Stat(st2), Me.Stat(sd)) == True{} : Bool}, Lg.No),
  hpart: @+ew: {A.AM.walk(Hp.Cx.ds(x), v, [], xs) == A.AW.waits{} : A.AW} ->
    @+s4: Cr.Cir.State -> @+L4: List<&2, U32> ->
    @+hH4: {Hp.H(x, s4, L4, [], fs, []) == True{} : Bool} ->
    @+hsame4: {R.Same(sc, s4, MvC.cl.call_waits_scr()) == True{} : Bool} ->
    @+ef4: {Lg.St.first(s4) == Lg.St.first(st) : U32} ->
    @+hl4: N.Le(List.length(&2, U32, L4), Nat.add(N, Nat.add(extra_sz, Nat.mul(2n, Me.Defs.big(Hp.Cx.ds(x)))))) ->
    @+hhw4: {R.Hw(sh, s4, Hp.Cx.fi(x), Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(3n, Me.Defs.big(Hp.Cx.ds(x))))))) == True{} : Bool} ->
    @+hstat4: {Nat.is_le(Me.Stat(s4), Me.Stat(st)) == True{} : Bool} ->
    Lg.Tot.with(R.Funcs(extra), partial, s4, b, cb.Q(x, st, s0, cap2, wv, A.AO.next{p_as}), Mv.Halt(A.AO.next{p_as}))) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.call(partial, Cr.Cir.Stmt.nop{}), sc, b,
    cb.Q(x, st, s0, cap2, wv, A.AM.call(A.AM.walk(Hp.Cx.ds(x), v, [], xs), p_as, fs)),
    Mv.Halt(A.AM.call(A.AM.walk(Hp.Cx.ds(x), v, [], xs), p_as, fs))):
  +bud = b
  +w = A.AM.walk(Hp.Cx.ds(x), v, [], xs)
  +o = A.AM.call(w, p_as, fs)
  +bg = Me.Defs.big(Hp.Cx.ds(x))
  +Kpk = Nat.add(N, Nat.add(1n, Nat.add(extra_sz, Nat.mul(3n, bg))))
  +hK_need = MvC.cl.live_plus_need(x, st, s0, 1n, extra_sz, Nat.mul(3n, bg), iv, N.toLe(1n, 16n, {==}), hsz, N.le_add_l(bg, Nat.mul(3n, bg)))
  +hwk_le = N.le_trans(Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v))),
    Nat.add(N, Nat.add(extra_sz, Nat.mul(2n, bg))), Kpk,
    (%MvC.cl.add_assoc(N, extra_sz, Nat.mul(2n, bg)) :
      N.Le(Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v))), _);
      MvC.cl.le_add_both(List.length(&2, U32, Lc), Nat.add(N, extra_sz), Nat.mul(2n, Pg.Term.size(v)), Nat.mul(2n, bg), hlc, MvC.cl.le_mul_l_n(2n, Pg.Term.size(v), bg, hv_bg))),
    MvC.cl.le_add_r(N, Nat.add(extra_sz, Nat.mul(2n, bg)), 1n+Nat.add(extra_sz, Nat.mul(3n, bg)),
      MvC.cl.le_step(Nat.add(extra_sz, Nat.mul(2n, bg)), Nat.add(extra_sz, Nat.mul(3n, bg)),
        MvC.cl.le_add_r(extra_sz, Nat.mul(2n, bg), Nat.mul(3n, bg), MvC.cl.mul2_le_mul3(bg)))))
  +hbud_wk = MvC.cl.bytes_le_budget(x, st, s0, Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v))),
    N.le_trans(Nat.add(List.length(&2, U32, Lc), Nat.mul(2n, Pg.Term.size(v))), Kpk, Me.Need(Hp.Cx.ds(x), st, s0), hwk_le, hK_need))
  twalk = R.walk.spec(extra, x, sc, Lc, [], fs, [], cwt, v, ca, xs, hHc, hwk, hrs_le)
  MvC.cl.tot_bind_ex3(R.Funcs(extra), R.Walk.call(),
    Cr.Cir.Stmt.seq{Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(1)),
      Mc.M.do([
        Mc.M.set(Mc.R.cenv(), Mc.M.g(Mc.R.wenv())),
        Mc.M.set(Mc.R.clen(), Mc.M.g(Mc.R.wn())),
        Mc.M.copy(Mc.R.n(), Mc.R.wt()),
        Mc.M.set(Mc.R.wh(), Mc.M.c(0)),
        MvC.cl.call_rev_stmt(),
        Mv.Call.frames(),
        Mc.M.release.all(Mc.R.wenv()),
        Cr.Cir.Stmt.nop{},
        Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())),
        Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
      Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(2)),
        Mc.M.do([Mc.M.release.all(Mc.R.wargs()), Mc.M.release.all(Mc.R.wenv()), partial]),
        Mc.M.halt(2))), Cr.Cir.Stmt.nop{}},
    sc, R.Walk.budget(x, Lc, v), bud,
    s2 => L2 => e2 => ys2 => {R.Walk.post(x, sc, s2, Lc, L2, [], fs, [], v, e2, ys2, w) == True{} : Bool},
    cb.Q(x, st, s0, cap2, wv, o), Mv.Halt(o), hbud_wk, twalk,
    +s2 => +L2 => +e2 => +ys2 => +hpost =>
      MvC.cl.tot_seq_nop(R.Funcs(extra),
        Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(1)),
          Mc.M.do([
            Mc.M.set(Mc.R.cenv(), Mc.M.g(Mc.R.wenv())),
            Mc.M.set(Mc.R.clen(), Mc.M.g(Mc.R.wn())),
            Mc.M.copy(Mc.R.n(), Mc.R.wt()),
            Mc.M.set(Mc.R.wh(), Mc.M.c(0)),
            MvC.cl.call_rev_stmt(),
            Mv.Call.frames(),
            Mc.M.release.all(Mc.R.wenv()),
            Cr.Cir.Stmt.nop{},
            Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())),
            Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
          Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(2)),
            Mc.M.do([Mc.M.release.all(Mc.R.wargs()), Mc.M.release.all(Mc.R.wenv()), partial]),
            Mc.M.halt(2))),
        s2, bud, cb.Q(x, st, s0, cap2, wv, o), Mv.Halt(o),
        cb.call_dispatch(extra, w, x, st, s0, sh, N, b, cap2, wv, sc, s2, Lc, L2, fs, v, xs, e2, ys2, p_as, extra_sz, partial,
          {==}, hnw, hv_bg, hrs_le, ef1, hhw0, hK, hbud, hwok, efc, hlc, hhwc, hstatc, hpost)))
