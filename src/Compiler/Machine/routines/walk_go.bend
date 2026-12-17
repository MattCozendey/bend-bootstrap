# compiler: layer B4, the proof of walk.spec: the dispatcher and the fill
# ======================================================================
#
# wg.go proves wk.Rec for every case tree, by recursion on a fuel above its
# size: each case of walk.bend, walk_cases.bend, walk_app.bend and
# walk_prj.bend gets wg.go on the smaller trees as its induction hypothesis.
# The fill of R.walk.spec is wk.walk_top on wg.go.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ./spec.bend as R
import ./dec.bend as Dc
import ./unpack.bend as Up
import ./walk.bend as Wk
import ./walk_cases.bend as Wc
import ./walk_app.bend as Wa
import ./walk_prj.bend as Wp
import ./walk_appv.bend as Wv
import ./walk_prj_con.bend as Wfc
import ./walk_prj_nat.bend as Wfn
import ./walk_prj_word.bend as Wfw

# The premises of the cases
# -------------------------

def wg.dec_fn() -> Wk.wk.DecSpec():
  extra => x => st => L => rs => fs => chs => r => c => d => t => hs => hr =>
    R.dec.spec(extra, x, st, L, rs, fs, chs, r, c, d, t, hs, hr)

# a register below Mach.regs and not dx is no scratch register of
# release.arg
def wg.rel_hw(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +r: Nat, +c: U32,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hns: {Nat.is_eq(r, Mc.R.dx()) == False{} : Bool}) ->
  {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(K.Has(R.Release_arg.scr(), r)) == True{} : Bool}:
  +hlt0 = Lg.reg.lt(st, r, c, hr)
  +hnr = Wk.wk.fix_nregs(x, st, Wk.wk.h_fix(x, st, L, rs, fs, chs, hs))
  +hlt = {(%hnr : {Nat.is_lt(r, _) == True{} : Bool}; hlt0) : {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool}}
  +he = Wk.wk.nat_is_eq_sym_f(r, Mc.R.dx(), hns)
  %Equal.sym(Bool, Nat.is_eq(Mc.R.dx(), r), False{}, he) :
    {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(_ || False{}) == True{} : Bool}
  Equal.trans(Bool, Nat.is_lt(r, Mc.Mach.regs()) && True{}, Nat.is_lt(r, Mc.Mach.regs()), True{},
    Wk.wk.and_r_true(Nat.is_lt(r, Mc.Mach.regs())), hlt)

def wg.rel_fn() -> Wk.wk.RelSpec():
  extra => x => st => L => rs => fs => chs => r => c => ag => as => hs => hr => hns =>
    R.release_arg.spec(extra, x, st, L, rs, fs, chs, r, c, ag, as, hs, hr,
      wg.rel_hw(x, st, L, rs, fs, Con{Hp.Ch{c, Con{ag, as}}, chs}, r, c, hs, hr, hns))

def wg.unpack_fn() -> Wp.wp.UnpackSpec():
  extra => in_func => x => st => sv => L => rs => fs => chs => s => o1 => o2 => o3 => o4 => c => t =>
    hs => hr => hn => ho => hb =>
      R.unpack.spec(extra, in_func, x, st, sv, L, rs, fs, chs, s, o1, o2, o3, o4, c, t, hs, hr, hn, ho, hb)

def wg.fast_con() -> Wp.wp.FastCon():
  unpack_fn => dec_fn => rel_fn => extra => x => cregs => rs => fs => chs => st0 => N => h => ih => hb => q => k => ax => rest => ca => M => L => tc => ce => e => b8 => b9 => b10 => b11 => b12 => b13 => b14 => hs => himg => hat => hwin => hn => hhw => hst => hfx => hout => houtn => hzF => htg =>
    Wfc.wfc.fast_con(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, htg)

def wg.fast_nat() -> Wp.wp.FastNat():
  unpack_fn => dec_fn => rel_fn => extra => x => cregs => rs => fs => chs => st0 => N => h => ih => hb => q => k => ax => rest => ca => M => L => tc => ce => e => b8 => b9 => b10 => b11 => b12 => b13 => b14 => hs => himg => hat => hwin => hn => hhw => hst => hfx => hout => houtn => hzF => htg =>
    Wfn.wfn.fast_nat(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, htg)

def wg.fast_word() -> Wp.wp.FastWord():
  unpack_fn => dec_fn => rel_fn => extra => x => cregs => rs => fs => chs => st0 => N => h => ih => hb => q => k => ax => rest => ca => M => L => tc => ce => e => b8 => b9 => b10 => b11 => b12 => b13 => b14 => hs => himg => hat => hwin => hn => hhw => hst => hfx => hout => houtn => hzF => htg =>
    Wfw.wfw.fast_word(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, htg)

# The dispatcher
# --------------

# size(s) < size(sub) < 1 + k: size(s) < k
def wg.lt_step(+a: Nat, +b: Nat, +k: Nat,
  +hab: {Nat.is_lt(a, b) == True{} : Bool}, +hbk: {Nat.is_lt(b, 1n+k) == True{} : Bool}) ->
  {Nat.is_lt(a, k) == True{} : Bool}:
  +h1 = Wk.wk.nat_le_succ_of_lt(a, b, hab)
  +h2 = Wk.wk.nat_le_succ_of_lt(b, 1n+k, hbk)
  Wk.wk.nat_lt_of_le_succ(a, k, N.le_trans(1n+a, b, k, h1, h2))

# the walk of every case tree sub whose size is below n
def wg.go(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat,
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool}, n: Nat, sub: Bk.Term,
  +hlt: {Nat.is_lt(Pg.Term.size(sub), n) == True{} : Bool}) ->
  Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, sub):
  match n:
    case 0n:
      K.bool.ff(Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, sub),
        Equal.trans(Bool, False{}, Nat.is_lt(Pg.Term.size(sub), 0n), True{},
          Equal.sym(Bool, Nat.is_lt(Pg.Term.size(sub), 0n), False{}, Wk.wk.nat_lt_0_f(Pg.Term.size(sub))), hlt))
    case 1n++k:
      match sub:
        case Bk.Term.Var{+v}:
          Wk.wk.walk_tag(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Var{v}, 0, {==}, {==}, {==})
        case Bk.Term.Ref{+r}:
          Wk.wk.walk_tag(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Ref{r}, 1, {==}, {==}, {==})
        case Bk.Term.Ann{+a, +b}:
          Wk.wk.walk_tag(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Ann{a, b}, 2, {==}, {==}, {==})
        case Bk.Term.Let{+p, +a, +b}:
          Wk.wk.walk_tag(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Let{p, a, b}, 3, {==}, {==}, {==})
        case Bk.Term.Typ{+a}:
          Wk.wk.walk_tag(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Typ{a}, 4, {==}, {==}, {==})
        case Bk.Term.Min{+a, +b}:
          Wk.wk.walk_tag(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Min{a, b}, 5, {==}, {==}, {==})
        case Bk.Term.All{+p, +a, +b}:
          Wk.wk.walk_tag(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.All{p, a, b}, 6, {==}, {==}, {==})
        case Bk.Term.Lam{+p, +f}:
          Wc.wc.walk_lam(extra, x, cregs, rs, fs, chs, st0, N, p, f,
            s => hs0 => wg.go(extra, x, cregs, rs, fs, chs, st0, N, hb, k, s, wg.lt_step(Pg.Term.size(s), Pg.Term.size(Bk.Term.Lam{p, f}), k, hs0, hlt)))
        case Bk.Term.App{+q, +f, +b}:
          Wv.wv.walk_app(extra, x, cregs, rs, fs, chs, st0, N, q, f, b, hb,
            s => hs0 => wg.go(extra, x, cregs, rs, fs, chs, st0, N, hb, k, s, wg.lt_step(Pg.Term.size(s), Pg.Term.size(Bk.Term.App{q, f, b}), k, hs0, hlt)))
        case Bk.Term.Sig{+p, +a, +b}:
          Wk.wk.walk_tag(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Sig{p, a, b}, 9, {==}, {==}, {==})
        case Bk.Term.Tup{+q, +a, +b}:
          Wk.wk.walk_tup(extra, x, cregs, rs, fs, chs, st0, N, q, a, b)
        case Bk.Term.Prj{+h}:
          Wp.wp.walk_prj(wg.unpack_fn(), wg.dec_fn(), wg.rel_fn(), wg.fast_con(), wg.fast_nat(), wg.fast_word(), extra, x, cregs, rs, fs, chs, st0, N, h,
            s => hs0 => wg.go(extra, x, cregs, rs, fs, chs, st0, N, hb, k, s, wg.lt_step(Pg.Term.size(s), Pg.Term.size(Bk.Term.Prj{h}), k, hs0, hlt)), hb)
        case Bk.Term.Enu{+a}:
          Wk.wk.walk_tag(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Enu{a}, 12, {==}, {==}, {==})
        case Bk.Term.Lab{+j}:
          Wk.wk.walk_tag(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Lab{j}, 13, {==}, {==}, {==})
        case Bk.Term.Mat{+k0, +h, +m}:
          Wc.wc.walk_mat(wg.dec_fn(), wg.rel_fn(), extra, x, cregs, rs, fs, chs, st0, N, k0, h, m,
            s => hs0 => wg.go(extra, x, cregs, rs, fs, chs, st0, N, hb, k, s, wg.lt_step(Pg.Term.size(s), Pg.Term.size(Bk.Term.Mat{k0, h, m}), k, hs0, hlt)))
        case Bk.Term.Efq{}:
          M => L => tc => ce => e => ca => ys => sc => hs => hsc => himg => hat => hwin => hn => hhw => hst => hfx => hout => houtn =>
            Wk.wk.walk_efq(extra, x, cregs, rs, fs, chs, st0, N, M, L, tc, ce, e, ca, ys, sc, hs, hsc, himg, hat, hn, hhw, hst,
              hfx, hout, houtn)
        case Bk.Term.Eql{+a, +b, +c}:
          Wk.wk.walk_tag(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Eql{a, b, c}, 16, {==}, {==}, {==})
        case Bk.Term.Rfl{}:
          Wk.wk.walk_tag(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Rfl{}, 17, {==}, {==}, {==})
        case Bk.Term.Rwt{+a, +b, +c}:
          Wk.wk.walk_tag(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Rwt{a, b, c}, 18, {==}, {==}, {==})

# The fill
# --------

def wg.lt_self(+n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  Wk.wk.nat_lt_of_le_succ(n, 1n+n, N.le_refl(1n+n))

def R.walk.spec(extra, x, st, L, rs, fs, chs, tc, tt, ca, xs, hs, hw, hb):
  Wk.wk.walk_top(extra, x, st, L, rs, fs, chs, tc, tt, ca, xs, hs, hw,
    wg.go(extra, x, Lg.St.regs(st), rs, fs, chs, st, Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt))), hb,
      1n+Pg.Term.size(tt), tt, wg.lt_self(Pg.Term.size(tt))))
