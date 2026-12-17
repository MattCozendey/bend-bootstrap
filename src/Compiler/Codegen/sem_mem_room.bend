# compiler: room for new cells of compiled code under Bound.fin (memroom)
# =======================================================================
#
# The live cells of a heap state are at most its STATIC ones and 3/2 of the
# nodes of the terms that its roots and frames hold (mr.live.hp, Me.live.le
# for many roots). With SS.FRoom at a compiled function's entry, this gives
# room for SS.CgNeed new cells at each entry and loop iteration (mr.entry).
# See the memroom entries of INTERFACES.txt.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/logic/impl.bend as LgP
import ../Machine/canon/spec.bend as C
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/routines/spec.bend as R
import ../Machine/memory/spec.bend as Me
import ../Machine/memory/impl.bend as MeI
import ./sem_spec.bend as SS

import ./sem_vm.bend as VM
import ./sem_prims.bend as SP
import ./sem_vm_dec.bend as VD
import ./sem_vm_make.bend as VMK

# The room that mr.entry gives: |L| + CgNeed <= cap
def mr.Room(+x: Hp.Cx, +L: List<&2, U32>, bd: SS.Bound) -> Type:
  match bd:
    case SS.Bound.any{}:
      Unit
    case SS.Bound.fin{_, _, +cap}:
      {Nat.is_le(Nat.add(List.length(&2, U32, L), SS.CgNeed(Hp.Cx.ds(x))), cap) == True{} : Bool}

# the nodes of the arguments' terms
def mr.args.size(args: List<&2, El.Arg>) -> Nat:
  match args:
    case Nil{}:
      0n
    case Con{El.Arg{_, t}, rest}:
      Nat.add(Pg.Term.size(t), mr.args.size(rest))

# Live cells bound
# ----------------

def mr.dbl_le3(+n: Nat, +s: Nat, h: N.Le(1n+Nat.double(n), Nat.mul(3n, s))) -> N.Le(Nat.double(n), Nat.mul(3n, s)):
  N.weaken(Nat.double(n), Nat.mul(3n, s), h)

def mr.mul3_add(+a: Nat, +b: Nat) -> {Nat.mul(3n, Nat.add(a, b)) == Nat.add(Nat.mul(3n, a), Nat.mul(3n, b)) : Nat}:
  MeI.lv.mul3_add(a, b)

def mr.rts.len(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Rts(rs, x, st) == True{} : Bool}) ->
  N.Le(Nat.double(List.length(&2, U32, Hp.Rts.cells(rs, st))), Nat.mul(3n, SS.RtsSize(rs))):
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
        Nat.double(List.length(&2, U32, ys)), Nat.mul(3n, SS.RtsSize(rest)), ha, hb)
      +e1 = Equal.trans(Nat, Nat.double(List.length(&2, U32, List.append(&2, U32, xs, ys))),
        Nat.double(Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys))),
        Nat.add(Nat.double(List.length(&2, U32, xs)), Nat.double(List.length(&2, U32, ys))),
        Equal.cong(Nat, Nat, z => Nat.double(z), List.length(&2, U32, List.append(&2, U32, xs, ys)),
          Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys)), MeI.lv.len_app(U32, xs, ys)),
        N.double_add(List.length(&2, U32, xs), List.length(&2, U32, ys)))
      +h4 = N.le_rw_l(Nat.add(Nat.double(List.length(&2, U32, xs)), Nat.double(List.length(&2, U32, ys))),
        Nat.double(List.length(&2, U32, List.append(&2, U32, xs, ys))),
        Nat.add(Nat.mul(3n, Pg.Term.size(t)), Nat.mul(3n, SS.RtsSize(rest))),
        Equal.sym(Nat, Nat.double(List.length(&2, U32, List.append(&2, U32, xs, ys))),
          Nat.add(Nat.double(List.length(&2, U32, xs)), Nat.double(List.length(&2, U32, ys))), e1), hs)
      N.le_rw_r(Nat.double(List.length(&2, U32, List.append(&2, U32, xs, ys))),
        Nat.add(Nat.mul(3n, Pg.Term.size(t)), Nat.mul(3n, SS.RtsSize(rest))),
        Nat.mul(3n, Nat.add(Pg.Term.size(t), SS.RtsSize(rest))),
        Equal.sym(Nat, Nat.mul(3n, Nat.add(Pg.Term.size(t), SS.RtsSize(rest))),
          Nat.add(Nat.mul(3n, Pg.Term.size(t)), Nat.mul(3n, SS.RtsSize(rest))), mr.mul3_add(Pg.Term.size(t), SS.RtsSize(rest))),
        h4)

def mr.frs.len(+fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +h: {Hp.Frs.go(fs, x, st, c) == True{} : Bool}) ->
  N.Le(Nat.double(List.length(&2, U32, Hp.Frs.cells(fs, st, c))), Nat.mul(3n, SS.FrsSize(fs))):
  N.weaken(Nat.double(List.length(&2, U32, Hp.Frs.cells(fs, st, c))), Nat.mul(3n, SS.FrsSize(fs)),
    MeI.lv.frs.le(fs, x, st, c, Bk.Term.Rfl{}, 0n, h, Unit{}))

def mr.len_app(+xs: List<&2, U32>, +ys: List<&2, U32>) ->
  {Nat.double(List.length(&2, U32, List.append(&2, U32, xs, ys))) == Nat.add(Nat.double(List.length(&2, U32, xs)), Nat.double(List.length(&2, U32, ys))) : Nat}:
  Equal.trans(Nat, Nat.double(List.length(&2, U32, List.append(&2, U32, xs, ys))),
    Nat.double(Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys))),
    Nat.add(Nat.double(List.length(&2, U32, xs)), Nat.double(List.length(&2, U32, ys))),
    Equal.cong(Nat, Nat, z => Nat.double(z), List.length(&2, U32, List.append(&2, U32, xs, ys)),
      Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys)), MeI.lv.len_app(U32, xs, ys)),
    N.double_add(List.length(&2, U32, xs), List.length(&2, U32, ys)))

# 2 |L| <= 2 * 6144 + 3 (nodes of the roots' terms + nodes of the frames)
def mr.live.hp(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +hh: {Hp.H(x, st, L, rs, fs, []) == True{} : Bool}) ->
  N.Le(Nat.double(List.length(&2, U32, L)),
    Nat.add(Nat.double(6144n), Nat.mul(3n, Nat.add(SS.RtsSize(rs), SS.FrsSize(fs))))):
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
  +hf : N.Le(Nat.double(List.length(&2, U32, fc)), Nat.mul(3n, SS.FrsSize(fs))) =
    %Equal.sym(List<&2, U32>, fc, fc0, ef) : N.Le(Nat.double(List.length(&2, U32, _)), Nat.mul(3n, SS.FrsSize(fs)))
    hf0
  +hsum = N.add_mono(Nat.double(List.length(&2, U32, rc)), Nat.mul(3n, SS.RtsSize(rs)),
    Nat.double(List.length(&2, U32, fc)), Nat.mul(3n, SS.FrsSize(fs)), hr, hf)
  +hheld1 = N.le_rw_l(Nat.add(Nat.double(List.length(&2, U32, rc)), Nat.double(List.length(&2, U32, fc))),
    Nat.double(List.length(&2, U32, hs)), Nat.add(Nat.mul(3n, SS.RtsSize(rs)), Nat.mul(3n, SS.FrsSize(fs))),
    Equal.sym(Nat, Nat.double(List.length(&2, U32, hs)), Nat.add(Nat.double(List.length(&2, U32, rc)), Nat.double(List.length(&2, U32, fc))),
      mr.len_app(rc, fc)), hsum)
  +hheld = N.le_rw_r(Nat.double(List.length(&2, U32, hs)), Nat.add(Nat.mul(3n, SS.RtsSize(rs)), Nat.mul(3n, SS.FrsSize(fs))),
    Nat.mul(3n, Nat.add(SS.RtsSize(rs), SS.FrsSize(fs))),
    Equal.sym(Nat, Nat.mul(3n, Nat.add(SS.RtsSize(rs), SS.FrsSize(fs))), Nat.add(Nat.mul(3n, SS.RtsSize(rs)), Nat.mul(3n, SS.FrsSize(fs))),
      mr.mul3_add(SS.RtsSize(rs), SS.FrsSize(fs))), hheld1)
  +sl = Hp.V.stat(L, m)
  +hd = N.double_mono(List.length(&2, U32, L), Nat.add(sl, List.length(&2, U32, hs)), hpig)
  +hd2 = N.le_rw_r(Nat.double(List.length(&2, U32, L)), Nat.double(Nat.add(sl, List.length(&2, U32, hs))),
    Nat.add(Nat.double(sl), Nat.double(List.length(&2, U32, hs))), N.double_add(sl, List.length(&2, U32, hs)), hd)
  +hstat = N.toLe(sl, 6144n, K.bool.and_r(Hp.Cov.go(L, m, hs) && Hp.V.all.in(hs, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov))
  N.le_trans(Nat.double(List.length(&2, U32, L)), Nat.add(Nat.double(sl), Nat.double(List.length(&2, U32, hs))),
    Nat.add(Nat.double(6144n), Nat.mul(3n, Nat.add(SS.RtsSize(rs), SS.FrsSize(fs)))), hd2,
    N.add_mono(Nat.double(sl), Nat.double(6144n), Nat.double(List.length(&2, U32, hs)), Nat.mul(3n, Nat.add(SS.RtsSize(rs), SS.FrsSize(fs))),
      N.double_mono(sl, 6144n, hstat), hheld))

# the same from SS.CgH (through the bridge VD.vmd.cgh.fwd)
def mr.live.cg(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +mp: VM.MetaPrimOk(x, meta), +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  N.Le(Nat.double(List.length(&2, U32, L)),
    Nat.add(Nat.double(6144n), Nat.mul(3n, Nat.add(SS.RtsSize(rs), SS.FrsSize(fs))))):
  +crg = VM.CallerRegs(sp)
  mr.live.hp(x, SP.HSt(crg, st), L, rs, fs,
    VD.vmd.cgh.fwd(x, meta, nregs, crg, st, L, rs, sp, fs, [], mp, hic, VM.vm.caller_regs_len(sp), VMK.vmk.hst_reg_sp(sp, st), hh))

# Arithmetic
# ----------

def mr.add_assoc(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), mr.add_assoc(p, b, c))

# (a + b) + c = (a + c) + b
def mr.add_swap(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(Nat.add(a, c), b) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, c), b),
    mr.add_assoc(a, b, c),
    Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(a, Nat.add(c, b)), Nat.add(Nat.add(a, c), b),
      Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(b, c), Nat.add(c, b), LgP.lg.add_comm(b, c)),
      Equal.sym(Nat, Nat.add(Nat.add(a, c), b), Nat.add(a, Nat.add(c, b)), mr.add_assoc(a, c, b))))

def mr.mul2(+x: Nat) -> {Nat.mul(2n, x) == Nat.double(x) : Nat}:
  Equal.trans(Nat, Nat.add(x, Nat.add(x, 0n)), Nat.add(Nat.double(x), 0n), Nat.double(x),
    N.add_double(x, 0n), N.add_zero(Nat.double(x)))

def mr.half(a: Nat, b: Nat, h: N.Le(Nat.double(a), Nat.double(b))) -> N.Le(a, b):
  match a b:
    case 0n _:
      N.le_zero(b)
    case 1n+p 0n:
      Empty.absurd(N.Le(1n+p, 0n), h)
    case 1n+p 1n+q:
      mr.half(p, q, h)

# Sizes
# -----

def mr.prts.size(+st: Cr.Cir.State, args: List<&2, El.Arg>, +i: Nat) ->
  {SS.RtsSize(SS.ParamRts.go(st, args, i)) == mr.args.size(args) : Nat}:
  match args:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +t}, +rest}:
      Equal.cong(Nat, Nat, z => Nat.add(Pg.Term.size(t), z), SS.RtsSize(SS.ParamRts.go(st, rest, 1n+i)), mr.args.size(rest),
        mr.prts.size(st, rest, 1n+i))

def mr.rts.app(rs: List<&2, Hp.Rt>, +ys: List<&2, Hp.Rt>) ->
  {SS.RtsSize(List.append(&2, Hp.Rt, rs, ys)) == Nat.add(SS.RtsSize(rs), SS.RtsSize(ys)) : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      Equal.trans(Nat, Nat.add(Pg.Term.size(t), SS.RtsSize(List.append(&2, Hp.Rt, rest, ys))),
        Nat.add(Pg.Term.size(t), Nat.add(SS.RtsSize(rest), SS.RtsSize(ys))),
        Nat.add(Nat.add(Pg.Term.size(t), SS.RtsSize(rest)), SS.RtsSize(ys)),
        Equal.cong(Nat, Nat, z => Nat.add(Pg.Term.size(t), z), SS.RtsSize(List.append(&2, Hp.Rt, rest, ys)),
          Nat.add(SS.RtsSize(rest), SS.RtsSize(ys)), mr.rts.app(rest, ys)),
        Equal.sym(Nat, Nat.add(Nat.add(Pg.Term.size(t), SS.RtsSize(rest)), SS.RtsSize(ys)),
          Nat.add(Pg.Term.size(t), Nat.add(SS.RtsSize(rest), SS.RtsSize(ys))), mr.add_assoc(Pg.Term.size(t), SS.RtsSize(rest), SS.RtsSize(ys))))

# the arguments and the head fit in the spine
def mr.spine.size(args: List<&2, El.Arg>, +t: Bk.Term) ->
  N.Le(Nat.add(mr.args.size(args), Pg.Term.size(t)), Pg.Term.size(El.Term.spine(args, t))):
  match args:
    case Nil{}:
      N.le_refl(Pg.Term.size(t))
    case Con{El.Arg{+q, +a}, +rest}:
      +sa = Pg.Term.size(a)
      +st = Pg.Term.size(t)
      +ra = mr.args.size(rest)
      +ih = mr.spine.size(rest, Bk.Term.App{q, t, a})
      # (sa + ra) + st = ra + (st + sa) <= ra + (1 + (st + sa))
      +e1 = Equal.trans(Nat, Nat.add(Nat.add(sa, ra), st), Nat.add(Nat.add(ra, sa), st), Nat.add(ra, Nat.add(sa, st)),
        Equal.cong(Nat, Nat, z => Nat.add(z, st), Nat.add(sa, ra), Nat.add(ra, sa), LgP.lg.add_comm(sa, ra)),
        mr.add_assoc(ra, sa, st))
      +e2 = Equal.trans(Nat, Nat.add(Nat.add(sa, ra), st), Nat.add(ra, Nat.add(sa, st)), Nat.add(ra, Nat.add(st, sa)), e1,
        Equal.cong(Nat, Nat, z => Nat.add(ra, z), Nat.add(sa, st), Nat.add(st, sa), LgP.lg.add_comm(sa, st)))
      +h1 = N.add_mono(ra, ra, Nat.add(st, sa), 1n+Nat.add(st, sa), N.le_refl(ra), N.le_succ(Nat.add(st, sa), Nat.add(st, sa), N.le_refl(Nat.add(st, sa))))
      +h2 = N.le_rw_l(Nat.add(ra, Nat.add(st, sa)), Nat.add(Nat.add(sa, ra), st), Nat.add(ra, 1n+Nat.add(st, sa)),
        Equal.sym(Nat, Nat.add(Nat.add(sa, ra), st), Nat.add(ra, Nat.add(st, sa)), e2), h1)
      N.le_trans(Nat.add(Nat.add(sa, ra), st), Nat.add(ra, 1n+Nat.add(st, sa)), Pg.Term.size(El.Term.spine(rest, Bk.Term.App{q, t, a})), h2, ih)

def mr.peak.size(+ds: List<&2, Bk.Def>, k: Nat, +t: Bk.Term, +u: Bk.Term, +s: Nat,
  +h: {SS.Eval.peak(ds, k, t, u, s) == True{} : Bool}) -> N.Le(Pg.Term.size(t), s):
  match k:
    case 0n:
      N.toLe(Pg.Term.size(t), s, K.bool.and_l(Nat.is_le(Pg.Term.size(t), s), C.Term.is_eq(t, u), h))
    case 1n+p:
      N.toLe(Pg.Term.size(t), s, K.bool.and_l(Nat.is_le(Pg.Term.size(t), s),
        SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, p, t2, u, s)), h))

def mr.tb.size(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +s: Nat, +cap: Nat,
  tb: SS.TermBound(ds, t, SS.Bound.fin{n, s, cap})) -> N.Le(Pg.Term.size(t), s):
  (+k, p1) = tb
  (+u, hp) = p1
  +h12 = K.bool.and_l(Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, u, s), El.Eval.vals(ds, u, False{}), hp)
  mr.peak.size(ds, k, t, u, s, K.bool.and_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, t, u, s), h12))

# Entry room
# ----------

# at a compiled function's entry (and at each loop iteration): the live cells
# and CgNeed new cells fit in cap
def mr.entry(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +k: List<&2, Word(8n)>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  bd: SS.Bound,
  +mp: VM.MetaPrimOk(x, meta), +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(k, p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd)) -> mr.Room(x, L, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{+n, +s, +cap}:
      +ds = Hp.Cx.ds(x)
      +Nd = SS.CgNeed(ds)
      +l = List.length(&2, U32, L)
      +PR = SS.ParamRts(st, p_args)
      +A0 = mr.args.size(p_args)
      +R0 = SS.RtsSize(rs_caller)
      +F0 = SS.FrsSize(fs)
      +d6 = Nat.double(6144n)
      +dN = Nat.double(Nd)
      +hl0 = mr.live.cg(x, meta, nregs, st, L, List.append(&2, Hp.Rt, PR, rs_caller), sp, fs, mp, hic, hh)
      +eR = Equal.trans(Nat, SS.RtsSize(List.append(&2, Hp.Rt, PR, rs_caller)), Nat.add(SS.RtsSize(PR), R0), Nat.add(A0, R0),
        mr.rts.app(PR, rs_caller),
        Equal.cong(Nat, Nat, z => Nat.add(z, R0), SS.RtsSize(PR), A0, mr.prts.size(st, p_args, 0n)))
      +hl = N.le_rw_r(Nat.double(l), Nat.add(d6, Nat.mul(3n, Nat.add(SS.RtsSize(List.append(&2, Hp.Rt, PR, rs_caller)), F0))),
        Nat.add(d6, Nat.mul(3n, Nat.add(Nat.add(A0, R0), F0))),
        Equal.cong(Nat, Nat, z => Nat.add(d6, Nat.mul(3n, Nat.add(z, F0))), SS.RtsSize(List.append(&2, Hp.Rt, PR, rs_caller)), Nat.add(A0, R0), eR),
        hl0)
      +hsp = mr.spine.size(p_args, Bk.Term.Ref{k})
      +hA = N.le_trans(A0, Nat.add(A0, 1n), s, N.le_add_r(A0, 1n),
        N.le_trans(Nat.add(A0, 1n), Pg.Term.size(SS.CallTerm(k, p_args)), s, hsp, mr.tb.size(ds, SS.CallTerm(k, p_args), n, s, cap, tb)))
      +RF = Nat.add(R0, F0)
      +ein = Equal.trans(Nat, Nat.add(Nat.add(A0, R0), F0), Nat.add(A0, RF), Nat.add(RF, A0),
        mr.add_assoc(A0, R0, F0), LgP.lg.add_comm(A0, RF))
      +hin = N.le_rw_l(Nat.add(RF, A0), Nat.add(Nat.add(A0, R0), F0), Nat.add(RF, s),
        Equal.sym(Nat, Nat.add(Nat.add(A0, R0), F0), Nat.add(RF, A0), ein),
        N.add_mono(RF, RF, A0, s, N.le_refl(RF), hA))
      +M3 = Nat.mul(3n, Nat.add(Nat.add(A0, R0), F0))
      +M3b = Nat.mul(3n, Nat.add(RF, s))
      +hM = N.mul_mono_r(3n, Nat.add(Nat.add(A0, R0), F0), Nat.add(RF, s), hin)
      +h2 = N.add_mono(Nat.double(l), Nat.add(d6, M3), dN, dN, hl, N.le_refl(dN))
      +e3 = mr.add_swap(d6, M3, dN)
      +Y2 = Nat.mul(2n, Nat.add(6144n, Nd))
      +e6 = Equal.trans(Nat, Nat.add(d6, dN), Nat.double(Nat.add(6144n, Nd)), Y2,
        Equal.sym(Nat, Nat.double(Nat.add(6144n, Nd)), Nat.add(d6, dN), N.double_add(6144n, Nd)),
        Equal.sym(Nat, Y2, Nat.double(Nat.add(6144n, Nd)), mr.mul2(Nat.add(6144n, Nd))))
      +h4 = N.add_mono(Nat.add(d6, dN), Y2, M3, M3b,
        N.le_rw_r(Nat.add(d6, dN), Nat.add(d6, dN), Y2, e6, N.le_refl(Nat.add(d6, dN))), hM)
      +c1 = N.le_rw_l(Nat.add(Nat.double(l), dN), Nat.double(Nat.add(l, Nd)), Nat.add(Nat.add(d6, M3), dN),
        Equal.sym(Nat, Nat.double(Nat.add(l, Nd)), Nat.add(Nat.double(l), dN), N.double_add(l, Nd)), h2)
      +c2 = N.le_rw_r(Nat.double(Nat.add(l, Nd)), Nat.add(Nat.add(d6, M3), dN), Nat.add(Nat.add(d6, dN), M3), e3, c1)
      +c3 = N.le_trans(Nat.double(Nat.add(l, Nd)), Nat.add(Nat.add(d6, dN), M3), Nat.add(Y2, M3b), c2, h4)
      +c4 = N.le_trans(Nat.double(Nat.add(l, Nd)), Nat.add(Y2, M3b), Nat.mul(2n, cap), c3,
        N.toLe(Nat.add(Y2, M3b), Nat.mul(2n, cap), SS.FRoom.fin(x, rs_caller, fs, n, s, cap, hfr)))
      +c5 = N.le_rw_r(Nat.double(Nat.add(l, Nd)), Nat.mul(2n, cap), Nat.double(cap), mr.mul2(cap), c4)
      MeI.me.fromT(Nat.is_le(Nat.add(l, Nd), cap), mr.half(Nat.add(l, Nd), cap, c5))

# Dispatch room
# -------------

# at FN.cg_dispatch (no caller roots), with cap >= Peak(ds, 6144, S) and the
# frames within the largest term S
def mr.froom.disp(+x: Hp.Cx, +fs: List<&2, A.AF>, +n: Nat, +S: Nat, +cap: Nat,
  +hpk: {Nat.is_le(Me.Peak(Hp.Cx.ds(x), 6144n, S), cap) == True{} : Bool},
  hF: N.Le(SS.FrsSize(fs), S)) -> SS.FRoom(x, [], fs, SS.Bound.fin{n, S, cap}):
  +ds = Hp.Cx.ds(x)
  +B4 = Nat.mul(4n, Me.Defs.big(ds))
  +Nd = SS.CgNeed(ds)
  +F0 = SS.FrsSize(fs)
  +S3 = Nat.mul(3n, S)
  +H0 = Me.Half(S)
  +a = Nat.add(6144n, Nd)
  +P = Me.Peak(ds, 6144n, S)
  # 3 (F + S) <= 2 (3 S)
  +h3 = N.mul_mono_r(3n, Nat.add(F0, S), Nat.add(S, S), N.add_mono(F0, S, S, S, hF, N.le_refl(S)))
  +e3 = Equal.trans(Nat, Nat.mul(3n, Nat.add(S, S)), Nat.add(S3, S3), Nat.double(S3),
    LgP.lg.mul_add_r(3n, S, S), Equal.trans(Nat, Nat.add(S3, S3), Nat.mul(6n, S), Nat.double(S3),
      LgP.lg.mul_add_l(3n, 3n, S), N.mul_double(3n, S)))
  +h3b = N.le_rw_r(Nat.mul(3n, Nat.add(F0, S)), Nat.mul(3n, Nat.add(S, S)), Nat.double(S3), e3, h3)
  # LHS <= 2 (a + 3 S)
  +h1 = N.add_mono(Nat.mul(2n, a), Nat.double(a), Nat.mul(3n, Nat.add(F0, S)), Nat.double(S3),
    N.le_rw_r(Nat.mul(2n, a), Nat.mul(2n, a), Nat.double(a), mr.mul2(a), N.le_refl(Nat.mul(2n, a))), h3b)
  +h2 = N.le_rw_r(Nat.add(Nat.mul(2n, a), Nat.mul(3n, Nat.add(F0, S))), Nat.add(Nat.double(a), Nat.double(S3)),
    Nat.double(Nat.add(a, S3)), Equal.sym(Nat, Nat.double(Nat.add(a, S3)), Nat.add(Nat.double(a), Nat.double(S3)), N.double_add(a, S3)), h1)
  # a + 3 S <= Peak
  +eN = Equal.trans(Nat, Nat.add(Nd, S3), Nat.add(16n, Nat.add(B4, S3)), Nat.add(16n, Nat.add(S3, B4)),
    Equal.trans(Nat, Nat.add(Nat.add(B4, 16n), S3), Nat.add(Nat.add(16n, B4), S3), Nat.add(16n, Nat.add(B4, S3)),
      Equal.cong(Nat, Nat, z => Nat.add(z, S3), Nat.add(B4, 16n), Nat.add(16n, B4), LgP.lg.add_comm(B4, 16n)),
      mr.add_assoc(16n, B4, S3)),
    Equal.cong(Nat, Nat, z => Nat.add(16n, z), Nat.add(B4, S3), Nat.add(S3, B4), LgP.lg.add_comm(B4, S3)))
  +hN = N.le_rw_l(Nat.add(16n, Nat.add(S3, B4)), Nat.add(Nd, S3), Nat.add(16n, Nat.add(Nat.add(S3, H0), B4)),
    Equal.sym(Nat, Nat.add(Nd, S3), Nat.add(16n, Nat.add(S3, B4)), eN),
    N.add_mono(16n, 16n, Nat.add(S3, B4), Nat.add(Nat.add(S3, H0), B4), N.le_refl(16n),
      N.add_mono(S3, Nat.add(S3, H0), B4, B4, N.le_add_r(S3, H0), N.le_refl(B4))))
  +hP = N.le_rw_l(Nat.add(6144n, Nat.add(Nd, S3)), Nat.add(a, S3), P,
    Equal.sym(Nat, Nat.add(a, S3), Nat.add(6144n, Nat.add(Nd, S3)), mr.add_assoc(6144n, Nd, S3)),
    N.add_mono(6144n, 6144n, Nat.add(Nd, S3), Nat.add(16n, Nat.add(Nat.add(S3, H0), B4)), N.le_refl(6144n), hN))
  +hc = N.double_mono(Nat.add(a, S3), cap, N.le_trans(Nat.add(a, S3), P, cap, hP, N.toLe(P, cap, hpk)))
  +h5 = N.le_trans(Nat.add(Nat.mul(2n, a), Nat.mul(3n, Nat.add(F0, S))), Nat.double(Nat.add(a, S3)), Nat.double(cap), h2, hc)
  MeI.me.fromT(Nat.is_le(Nat.add(Nat.mul(2n, a), Nat.mul(3n, Nat.add(F0, S))), Nat.mul(2n, cap)),
    N.le_rw_r(Nat.add(Nat.mul(2n, a), Nat.mul(3n, Nat.add(F0, S))), Nat.double(cap), Nat.mul(2n, cap),
      Equal.sym(Nat, Nat.mul(2n, cap), Nat.double(cap), mr.mul2(cap)), h5))

def mr.plug.mono(fr: A.AF, +t1: Bk.Term, +t2: Bk.Term, h: N.Le(Pg.Term.size(t1), Pg.Term.size(t2))) ->
  N.Le(Pg.Term.size(A.AF.plug(fr, t1)), Pg.Term.size(A.AF.plug(fr, t2))):
  match fr:
    case A.AF{A.FK.arg{}, _, _, +a, _}:
      N.add_mono(Pg.Term.size(t1), Pg.Term.size(t2), Pg.Term.size(a), Pg.Term.size(a), h, N.le_refl(Pg.Term.size(a)))
    case A.AF{A.FK.val{}, _, _, +a, _}:
      N.add_mono(Pg.Term.size(t1), Pg.Term.size(t2), Pg.Term.size(a), Pg.Term.size(a), h, N.le_refl(Pg.Term.size(a)))
    case A.AF{A.FK.fun{}, _, _, +a, _}:
      N.add_mono(Pg.Term.size(a), Pg.Term.size(a), Pg.Term.size(t1), Pg.Term.size(t2), N.le_refl(Pg.Term.size(a)), h)
    case A.AF{A.FK.let{}, _, _, +a, _}:
      N.add_mono(Pg.Term.size(t1), Pg.Term.size(t2), Pg.Term.size(a), Pg.Term.size(a), h, N.le_refl(Pg.Term.size(a)))
    case A.AF{A.FK.tupb{}, _, _, +a, _}:
      N.add_mono(Pg.Term.size(t1), Pg.Term.size(t2), Pg.Term.size(a), Pg.Term.size(a), h, N.le_refl(Pg.Term.size(a)))
    case A.AF{A.FK.tupa{}, _, _, +a, _}:
      N.add_mono(Pg.Term.size(a), Pg.Term.size(a), Pg.Term.size(t1), Pg.Term.size(t2), N.le_refl(Pg.Term.size(a)), h)
    case A.AF{A.FK.rwt{}, _, _, +a, +b}:
      N.add_mono(Pg.Term.size(t1), Pg.Term.size(t2), Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Nat.add(Pg.Term.size(a), Pg.Term.size(b)),
        h, N.le_refl(Nat.add(Pg.Term.size(a), Pg.Term.size(b))))
    case A.AF{A.FK.minb{}, _, _, +a, _}:
      N.add_mono(Pg.Term.size(t1), Pg.Term.size(t2), Pg.Term.size(a), Pg.Term.size(a), h, N.le_refl(Pg.Term.size(a)))
    case A.AF{A.FK.mina{}, _, _, +a, _}:
      N.add_mono(Pg.Term.size(a), Pg.Term.size(a), Pg.Term.size(t1), Pg.Term.size(t2), N.le_refl(Pg.Term.size(a)), h)

def mr.plugs.mono(fs: List<&2, A.AF>, +t1: Bk.Term, +t2: Bk.Term, h: N.Le(Pg.Term.size(t1), Pg.Term.size(t2))) ->
  N.Le(Pg.Term.size(A.AF.plugs(fs, t1)), Pg.Term.size(A.AF.plugs(fs, t2))):
  match fs:
    case Nil{}:
      h
    case Con{+fr, +rest}:
      mr.plugs.mono(rest, A.AF.plug(fr, t1), A.AF.plug(fr, t2), mr.plug.mono(fr, t1, t2, h))

# the frames of a redex within S, from the TermBound of the whole term
def mr.frs.disp(+ds: List<&2, Bk.Def>, +fs: List<&2, A.AF>, +q: Bk.Quan, +g: Bk.Term, +a: Bk.Term,
  +n: Nat, +S: Nat, +cap: Nat,
  tb: SS.TermBound(ds, A.AF.plugs(fs, Bk.Term.App{q, g, a}), SS.Bound.fin{n, S, cap})) -> N.Le(SS.FrsSize(fs), S):
  N.le_trans(SS.FrsSize(fs), Pg.Term.size(A.AF.plugs(fs, Bk.Term.App{q, g, a})), S,
    mr.plugs.mono(fs, Bk.Term.Rfl{}, Bk.Term.App{q, g, a}, N.le_zero(Nat.add(Pg.Term.size(g), Pg.Term.size(a)))),
    mr.tb.size(ds, A.AF.plugs(fs, Bk.Term.App{q, g, a}), n, S, cap, tb))

# Shrink
# ------
# A child run under SS.BdShrink(bd, k) gives a run under bd: the budget and the
# cap only grow, TermBound and the Steps bounds do not look at the cap.

def mr.max_l(+a: Nat, +b: Nat) -> N.Le(a, Nat.max(a, b)):
  match a b:
    case 0n _:
      N.le_zero(b)
    case 1n+p 0n:
      N.le_refl(1n+p)
    case 1n+p 1n+q:
      mr.max_l(p, q)

def mr.max_r(+a: Nat, +b: Nat) -> N.Le(b, Nat.max(a, b)):
  match a b:
    case 0n _:
      N.le_refl(b)
    case 1n+p 0n:
      N.le_zero(1n+p)
    case 1n+p 1n+q:
      mr.max_r(p, q)

def mr.max_le(+a: Nat, +b: Nat, +c: Nat, ha: N.Le(a, c), hb: N.Le(b, c)) -> N.Le(Nat.max(a, b), c):
  match a b c:
    case 0n _ _:
      hb
    case 1n+p 0n _:
      ha
    case 1n+p 1n+q 0n:
      Empty.absurd(N.Le(Nat.max(1n+p, 1n+q), 0n), ha)
    case 1n+p 1n+q 1n+r:
      mr.max_le(p, q, r, ha, hb)

def mr.max_mono_r(+a: Nat, +b: Nat, +d: Nat, h2: N.Le(b, d)) -> N.Le(Nat.max(a, b), Nat.max(a, d)):
  mr.max_le(a, b, Nat.max(a, d), mr.max_l(a, d), N.le_trans(b, d, Nat.max(a, d), h2, mr.max_r(a, d)))

def mr.sub_le(+a: Nat, +k: Nat) -> N.Le(Nat.sub(a, k), a):
  match a k:
    case 0n _:
      N.le_refl(0n)
    case 1n+p 0n:
      N.le_refl(1n+p)
    case 1n+p 1n+q:
      N.le_succ(Nat.sub(p, q), p, mr.sub_le(p, q))

def mr.lt_le(a: Nat, b: Nat, c: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}, h2: N.Le(b, c)) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case _ 0n _:
      K.bool.ff({Nat.is_lt(a, c) == True{} : Bool}, h)
    case 0n 1n+q 0n:
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool}, h2)
    case 0n 1n+q 1n+r:
      {==}
    case 1n+p 1n+q 0n:
      Empty.absurd({Nat.is_lt(1n+p, 0n) == True{} : Bool}, h2)
    case 1n+p 1n+q 1n+r:
      mr.lt_le(p, q, r, h, h2)

def mr.bytes.le(+fi: U32, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(I.Cells.bytes(fi, a), I.Cells.bytes(fi, b)):
  N.mul_mono_r(16n, Nat.add(U32.to_nat(fi), a), Nat.add(U32.to_nat(fi), b),
    N.add_mono(U32.to_nat(fi), U32.to_nat(fi), a, b, N.le_refl(U32.to_nat(fi)), h))

def mr.safe.wk(o: Cr.Cir.Out, -Q1: Cr.Cir.State -> Type, -Q2: Cr.Cir.State -> Type,
  f: @st:Cr.Cir.State -> Q1(st) -> Q2(st), h: SS.Safe.ok(o, Q1)) -> SS.Safe.ok(o, Q2):
  match o:
    case Cr.Cir.Out.next{st}:
      f(st, h)
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      h
    case Cr.Cir.Out.halt{_, _}:
      h
    case Cr.Cir.Out.trap{}:
      h

def mr.exec.shrink(+x: Hp.Cx, bd: SS.Bound, +k: Nat, +funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt,
  +st: Cr.Cir.State, -Q1: Cr.Cir.State -> Type, -Q2: Cr.Cir.State -> Type,
  f: @st2:Cr.Cir.State -> Q1(st2) -> Q2(st2), h: SS.Exec(x, SS.BdShrink(bd, k), funcs, s, st, Q1)) ->
  SS.Exec(x, bd, funcs, s, st, Q2):
  match bd:
    case SS.Bound.any{}:
      fuel => mr.safe.wk(Cr.Cir.exec.go(fuel, funcs, True{}, s, st), Q1, Q2, f, h(fuel))
    case SS.Bound.fin{_, _, +cap}:
      +fi = Hp.Cx.fi(x)
      Lg.tot.wk.go(funcs, True{}, s, st, I.Cells.bytes(fi, Nat.sub(cap, k)), I.Cells.bytes(fi, cap),
        Q1, Q2, Lg.No, Lg.No,
        MeI.me.fromT(Nat.is_le(I.Cells.bytes(fi, Nat.sub(cap, k)), I.Cells.bytes(fi, cap)),
          mr.bytes.le(fi, Nat.sub(cap, k), cap, mr.sub_le(cap, k))),
        f, _ => _ => e => e, h)

def mr.tb.shrink(+ds: List<&2, Bk.Def>, +t: Bk.Term, bd: SS.Bound, +k: Nat, tb: SS.TermBound(ds, t, bd)) ->
  SS.TermBound(ds, t, SS.BdShrink(bd, k)):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, _}:
      tb

def mr.s0.wk(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, bd: SS.Bound, +k: Nat, h: SS.Steps0B(ds, t, u, SS.BdShrink(bd, k))) ->
  SS.Steps0B(ds, t, u, bd):
  match bd:
    case SS.Bound.any{}:
      h
    case SS.Bound.fin{_, _, _}:
      h

def mr.s1.wk(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, bd: SS.Bound, +k: Nat, h: SS.Steps1B(ds, t, u, SS.BdShrink(bd, k))) ->
  SS.Steps1B(ds, t, u, bd):
  match bd:
    case SS.Bound.any{}:
      h
    case SS.Bound.fin{_, _, _}:
      h

def mr.oom.wk(+x: Hp.Cx, +st: Cr.Cir.State, bd: SS.Bound, +k: Nat, h: SS.OomOk(x, st, SS.BdShrink(bd, k))) -> SS.OomOk(x, st, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      mr.lt_le(Lg.Lim(st), I.Cells.bytes(Hp.Cx.fi(x), Nat.sub(cap, k)), I.Cells.bytes(Hp.Cx.fi(x), cap), h,
        mr.bytes.le(Hp.Cx.fi(x), Nat.sub(cap, k), cap, mr.sub_le(cap, k)))

def mr.mem.wk(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +L2: List<&2, U32>, bd: SS.Bound, +k: Nat,
  +h: {SS.MemOk(x, st, st2, L2, SS.BdShrink(bd, k)) == True{} : Bool}) -> {SS.MemOk(x, st, st2, L2, bd) == True{} : Bool}:
  match bd:
    case SS.Bound.any{}:
      h
    case SS.Bound.fin{_, _, +cap}:
      +fi = Hp.Cx.fi(x)
      +c2 = Nat.sub(cap, k)
      +l2 = List.length(&2, U32, L2)
      +b1 = Nat.is_le(l2, c2)
      +b2 = R.Hw(st, st2, fi, c2)
      +b3 = Nat.is_le(R.Stat(st2), R.Stat(st))
      +h12 = K.bool.and_l(b1 && b2, b3, h)
      +h3 = K.bool.and_r(b1 && b2, b3, h)
      +h1 = K.bool.and_l(b1, b2, h12)
      +h2 = K.bool.and_r(b1, b2, h12)
      +hc = mr.sub_le(cap, k)
      +n1 = MeI.me.fromT(Nat.is_le(l2, cap), N.le_trans(l2, c2, cap, N.toLe(l2, c2, h1), hc))
      +nx = U32.to_nat(Lg.St.next(st))
      +nx2 = U32.to_nat(Lg.St.next(st2))
      +f0 = U32.to_nat(fi)
      +n2 = MeI.me.fromT(R.Hw(st, st2, fi, cap),
        N.le_trans(nx2, Nat.max(nx, Nat.add(f0, c2)), Nat.max(nx, Nat.add(f0, cap)), N.toLe(nx2, Nat.max(nx, Nat.add(f0, c2)), h2),
          mr.max_mono_r(nx, Nat.add(f0, c2), Nat.add(f0, cap), N.add_mono(f0, f0, c2, cap, N.le_refl(f0), hc))))
      K.bool.and_i(Nat.is_le(l2, cap) && R.Hw(st, st2, fi, cap), b3, K.bool.and_i(Nat.is_le(l2, cap), R.Hw(st, st2, fi, cap), n1, n2), h3)

# Body room
# ---------

def mr.def.body(m: Maybe<Bk.Def>) -> Bk.Term:
  match m:
    case Some{Bk.Def{_, _, v, _}}:
      v
    case None{}:
      Bk.Term.Rfl{}

def mr.is_some(m: Maybe<Bk.Def>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def mr.body.if(b: Bool, +n0: List<&2, Word(8n)>, +T0: Bk.Term, +v0: Bk.Term, +o0: Bool,
  -r: Maybe<Bk.Def>, +n: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, +B: Nat,
  +h: {El.Book.get.if(b, Bk.Def{n0, T0, v0, o0}, r) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>},
  ih: @+h2:{r == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} -> N.Le(Pg.Term.size(v), B)) ->
  N.Le(Pg.Term.size(v), Nat.max(Pg.Term.size(v0), B)):
  match b:
    case True{}:
      +e = Equal.cong(Maybe<Bk.Def>, Bk.Term, mr.def.body, Some{Bk.Def{n0, T0, v0, o0}}, Some{Bk.Def{n, T, v, o}}, h)
      %e : N.Le(Pg.Term.size(_), Nat.max(Pg.Term.size(v0), B))
      mr.max_l(Pg.Term.size(v0), B)
    case False{}:
      N.le_trans(Pg.Term.size(v), B, Nat.max(Pg.Term.size(v0), B), ih(h), mr.max_r(Pg.Term.size(v0), B))

# a def's body is within Defs.big
def mr.body.le(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +h: {El.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}) -> N.Le(Pg.Term.size(v), Me.Defs.big(ds)):
  match ds:
    case Nil{}:
      K.bool.ff(N.Le(Pg.Term.size(v), 0n),
        Equal.cong(Maybe<Bk.Def>, Bool, mr.is_some, None{}, Some{Bk.Def{n, T, v, o}}, h))
    case Con{Bk.Def{+n0, +T0, +v0, +o0}, +rest}:
      mr.body.if(Sd.Name.is_eq(n0, k), n0, T0, v0, o0, El.Book.get(rest, k), n, T, v, o, Me.Defs.big(rest), h,
        +h2 => mr.body.le(rest, k, n, T, v, o, h2))

# at a def's entry (and each loop iteration): room for its body
def mr.eroom.entry(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, bd: SS.Bound,
  +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +mp: VM.MetaPrimOk(x, meta), +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd)) -> SS.ERoom(L, sbody, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{+n0, +s0, +cap}:
      hr = mr.entry(x, meta, nregs, st, L, sk, p_args, rs_caller, sp, fs, SS.Bound.fin{n0, s0, cap}, mp, hic, hh, tb, hfr)
      +l = List.length(&2, U32, L)
      +B4 = Nat.mul(4n, Me.Defs.big(Hp.Cx.ds(x)))
      +h4 = N.mul_mono_r(4n, Pg.Term.size(sbody), Me.Defs.big(Hp.Cx.ds(x)), mr.body.le(Hp.Cx.ds(x), sk, n, T, sbody, o, hdef))
      +h5 = N.add_mono(l, l, Nat.mul(4n, Pg.Term.size(sbody)), SS.CgNeed(Hp.Cx.ds(x)), N.le_refl(l),
        N.le_trans(Nat.mul(4n, Pg.Term.size(sbody)), B4, Nat.add(B4, 16n), h4, N.le_add_r(B4, 16n)))
      MeI.me.fromT(Nat.is_le(Nat.add(l, Nat.mul(4n, Pg.Term.size(sbody))), cap),
        N.le_trans(Nat.add(l, Nat.mul(4n, Pg.Term.size(sbody))), Nat.add(l, SS.CgNeed(Hp.Cx.ds(x))), cap, h5,
          N.toLe(Nat.add(l, SS.CgNeed(Hp.Cx.ds(x))), cap, hr)))
